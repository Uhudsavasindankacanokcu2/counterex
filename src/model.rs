//! Exhaustive BFS finite-state & multi-actor interleaving model checker with
//! shortest counterexample trace reconstruction and Tarjan SCC liveness checking.

use std::collections::{BTreeMap, HashMap, VecDeque};
#[cfg(not(target_arch = "wasm32"))]
use std::time::Instant;

#[cfg(not(target_arch = "wasm32"))]
struct Timer(Instant);
#[cfg(not(target_arch = "wasm32"))]
impl Timer {
    fn now() -> Self {
        Self(Instant::now())
    }
    fn elapsed_ms(&self) -> f64 {
        self.0.elapsed().as_secs_f64() * 1000.0
    }
}

#[cfg(target_arch = "wasm32")]
struct Timer;
#[cfg(target_arch = "wasm32")]
impl Timer {
    fn now() -> Self {
        Self
    }
    fn elapsed_ms(&self) -> f64 {
        0.0
    }
}

#[derive(Debug, Clone)]
pub struct VarDecl {
    pub name: String,
    pub min: i64,
    pub max: i64,
    pub init: i64,
}

#[derive(Debug, Clone)]
pub struct Assign {
    pub var_idx: usize,
    pub expr: MExpr,
}

#[derive(Debug, Clone)]
pub struct Action {
    pub name: String,
    pub actor: String,
    pub guard: MExpr,
    pub updates: Vec<Assign>,
}

#[derive(Debug, Clone)]
pub struct Prop {
    pub name: String,
    pub expr: MExpr,
}

#[derive(Debug, Clone)]
pub struct SymmetryGroup {
    pub name: String,
    pub slots: Vec<Vec<usize>>, // each slot holds the ordered variable indices belonging to one symmetric actor
}

#[derive(Debug, Clone)]
pub struct ModelSpec {
    pub name: String,
    pub vars: Vec<VarDecl>,
    pub actions: Vec<Action>,
    pub terminal: Option<MExpr>,
    pub invariants: Vec<Prop>,
    pub eventually: Vec<Prop>,
    pub symmetry_groups: Vec<SymmetryGroup>,
}

#[derive(Debug, Clone)]
pub enum MExpr {
    Const(i64),
    Var(usize),
    Unary {
        op: MUnOp,
        rhs: Box<MExpr>,
    },
    Binary {
        op: MBinOp,
        lhs: Box<MExpr>,
        rhs: Box<MExpr>,
    },
}

#[derive(Debug, Clone, Copy)]
pub enum MUnOp {
    Not,
    Neg,
}

#[derive(Debug, Clone, Copy)]
pub enum MBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Implies,
}

#[derive(Debug, Clone)]
pub struct TraceStep {
    pub step: usize,
    pub actor: String,
    pub action: String,
    pub state: BTreeMap<String, i64>,
    pub changes: Vec<String>,
    pub is_cycle_entry: bool,
}

#[derive(Debug, Clone)]
pub struct Violation {
    pub kind: String, // "INVARIANT" | "DEADLOCK" | "LIVENESS" | "DOMAIN_OVERFLOW"
    pub property: String,
    pub detail: String,
    pub trace: Vec<TraceStep>,
}

#[derive(Debug, Clone)]
pub struct CheckReport {
    pub model_name: String,
    pub verdict: String, // "VERIFIED" | "COUNTEREXAMPLE" | "BOUND_REACHED"
    pub states_explored: usize,
    pub transitions_explored: usize,
    pub max_depth: usize,
    pub symmetry_groups: usize,
    pub elapsed_ms: f64,
    pub violation: Option<Violation>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    Ident(String),
    Num(i64),
    LBrace,
    RBrace,
    LParen,
    RParen,
    Colon,
    Comma,
    Semi,
    DotDot,
    Eq,
    EqEq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    AndAnd,
    OrOr,
    Implies,
    Bang,
}

fn lex_spec(src: &str) -> Result<Vec<Tok>, String> {
    let b = src.as_bytes();
    let mut i = 0;
    let mut out = Vec::new();
    while i < b.len() {
        let c = b[i];
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // Comments: // or #
        if c == b'#' || (c == b'/' && b.get(i + 1) == Some(&b'/')) {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if c.is_ascii_alphabetic() || c == b'_' {
            let start = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            let ident = &src[start..i];
            match ident {
                "true" => out.push(Tok::Num(1)),
                "false" => out.push(Tok::Num(0)),
                _ => out.push(Tok::Ident(ident.to_string())),
            }
            continue;
        }
        if c.is_ascii_digit() {
            let start = i;
            while i < b.len() && (b[i].is_ascii_digit() || b[i] == b'_') {
                i += 1;
            }
            let v = src[start..i]
                .replace('_', "")
                .parse::<i64>()
                .map_err(|_| format!("invalid integer '{}'", &src[start..i]))?;
            out.push(Tok::Num(v));
            continue;
        }
        let next = b.get(i + 1).copied();
        match (c, next) {
            (b'.', Some(b'.')) => {
                out.push(Tok::DotDot);
                i += 2;
            }
            (b'=', Some(b'=')) => {
                out.push(Tok::EqEq);
                i += 2;
            }
            (b'=', Some(b'>')) => {
                out.push(Tok::Implies);
                i += 2;
            }
            (b'!', Some(b'=')) => {
                out.push(Tok::Ne);
                i += 2;
            }
            (b'<', Some(b'=')) => {
                out.push(Tok::Le);
                i += 2;
            }
            (b'>', Some(b'=')) => {
                out.push(Tok::Ge);
                i += 2;
            }
            (b'&', Some(b'&')) => {
                out.push(Tok::AndAnd);
                i += 2;
            }
            (b'|', Some(b'|')) => {
                out.push(Tok::OrOr);
                i += 2;
            }
            (b'{', _) => {
                out.push(Tok::LBrace);
                i += 1;
            }
            (b'}', _) => {
                out.push(Tok::RBrace);
                i += 1;
            }
            (b'(', _) => {
                out.push(Tok::LParen);
                i += 1;
            }
            (b')', _) => {
                out.push(Tok::RParen);
                i += 1;
            }
            (b':', _) => {
                out.push(Tok::Colon);
                i += 1;
            }
            (b',', _) => {
                out.push(Tok::Comma);
                i += 1;
            }
            (b';', _) => {
                out.push(Tok::Semi);
                i += 1;
            }
            (b'=', _) => {
                out.push(Tok::Eq);
                i += 1;
            }
            (b'<', _) => {
                out.push(Tok::Lt);
                i += 1;
            }
            (b'>', _) => {
                out.push(Tok::Gt);
                i += 1;
            }
            (b'+', _) => {
                out.push(Tok::Plus);
                i += 1;
            }
            (b'-', _) => {
                out.push(Tok::Minus);
                i += 1;
            }
            (b'*', _) => {
                out.push(Tok::Star);
                i += 1;
            }
            (b'/', _) => {
                out.push(Tok::Slash);
                i += 1;
            }
            (b'%', _) => {
                out.push(Tok::Percent);
                i += 1;
            }
            (b'!', _) => {
                out.push(Tok::Bang);
                i += 1;
            }
            _ => {
                return Err(format!(
                    "unexpected character '{}' in model spec",
                    c as char
                ))
            }
        }
    }
    Ok(out)
}

struct SpecParser {
    toks: Vec<Tok>,
    pos: usize,
    var_map: HashMap<String, usize>,
}

impl SpecParser {
    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos)
    }

    fn next(&mut self) -> Option<Tok> {
        if self.pos < self.toks.len() {
            let t = self.toks[self.pos].clone();
            self.pos += 1;
            Some(t)
        } else {
            None
        }
    }

    fn expect(&mut self, want: Tok) -> Result<(), String> {
        let got = self.next();
        if got.as_ref() == Some(&want) {
            Ok(())
        } else {
            Err(format!("expected {:?}, got {:?}", want, got))
        }
    }

    fn expect_ident(&mut self) -> Result<String, String> {
        match self.next() {
            Some(Tok::Ident(s)) => Ok(s),
            other => Err(format!("expected identifier, got {:?}", other)),
        }
    }

    fn parse_signed_num(&mut self) -> Result<i64, String> {
        let neg = if self.peek() == Some(&Tok::Minus) {
            self.next();
            true
        } else {
            false
        };
        match self.next() {
            Some(Tok::Num(n)) => Ok(if neg { -n } else { n }),
            other => Err(format!("expected integer literal, got {:?}", other)),
        }
    }

    fn parse_model(&mut self) -> Result<ModelSpec, String> {
        let kw = self.expect_ident()?;
        if kw != "model" {
            return Err(format!("expected 'model' keyword, got '{}'", kw));
        }
        let name = self.expect_ident()?;
        self.expect(Tok::LBrace)?;

        let mut vars = Vec::new();
        let mut actions = Vec::new();
        let mut terminal = None;
        let mut invariants = Vec::new();
        let mut eventually = Vec::new();
        let mut symmetry_groups = Vec::new();

        while let Some(tok) = self.peek() {
            if *tok == Tok::RBrace {
                self.next();
                break;
            }
            if *tok == Tok::Semi {
                self.next();
                continue;
            }
            let item_kw = self.expect_ident()?;
            match item_kw.as_str() {
                "var" => {
                    let vname = self.expect_ident()?;
                    self.expect(Tok::Colon)?;
                    let (min, max) = if matches!(self.peek(), Some(Tok::Ident(s)) if s == "bool") {
                        self.next();
                        (0, 1)
                    } else {
                        let lo = self.parse_signed_num()?;
                        self.expect(Tok::DotDot)?;
                        let hi = self.parse_signed_num()?;
                        (lo, hi)
                    };
                    self.expect(Tok::Eq)?;
                    let init = self.parse_signed_num()?;
                    if self.peek() == Some(&Tok::Semi) {
                        self.next();
                    }
                    let idx = vars.len();
                    self.var_map.insert(vname.clone(), idx);
                    vars.push(VarDecl {
                        name: vname,
                        min,
                        max,
                        init,
                    });
                }
                "action" => {
                    let aname = self.expect_ident()?;
                    let mut actor = "system".to_string();
                    if matches!(self.peek(), Some(Tok::Ident(s)) if s == "actor") {
                        self.next();
                        actor = self.expect_ident()?;
                    }
                    let guard = if matches!(self.peek(), Some(Tok::Ident(s)) if s == "when") {
                        self.next();
                        self.parse_expr()?
                    } else {
                        MExpr::Const(1)
                    };
                    self.expect(Tok::LBrace)?;
                    let mut updates = Vec::new();
                    while self.peek() != Some(&Tok::RBrace) && self.peek().is_some() {
                        if self.peek() == Some(&Tok::Semi) {
                            self.next();
                            continue;
                        }
                        let lhs = self.expect_ident()?;
                        let &vidx = self.var_map.get(&lhs).ok_or_else(|| {
                            format!("unknown variable '{}' in action '{}'", lhs, aname)
                        })?;
                        self.expect(Tok::Eq)?;
                        let rhs = self.parse_expr()?;
                        if self.peek() == Some(&Tok::Semi) {
                            self.next();
                        }
                        updates.push(Assign {
                            var_idx: vidx,
                            expr: rhs,
                        });
                    }
                    self.expect(Tok::RBrace)?;
                    actions.push(Action {
                        name: aname,
                        actor,
                        guard,
                        updates,
                    });
                }
                "terminal" => {
                    if matches!(self.peek(), Some(Tok::Ident(s)) if s == "when") {
                        self.next();
                    }
                    let expr = self.parse_expr()?;
                    if self.peek() == Some(&Tok::Semi) {
                        self.next();
                    }
                    terminal = Some(expr);
                }
                "invariant" => {
                    let pname = self.expect_ident()?;
                    self.expect(Tok::Colon)?;
                    let expr = self.parse_expr()?;
                    if self.peek() == Some(&Tok::Semi) {
                        self.next();
                    }
                    invariants.push(Prop { name: pname, expr });
                }
                "eventually" => {
                    let pname = self.expect_ident()?;
                    self.expect(Tok::Colon)?;
                    let expr = self.parse_expr()?;
                    if self.peek() == Some(&Tok::Semi) {
                        self.next();
                    }
                    eventually.push(Prop { name: pname, expr });
                }
                "symmetry" => {
                    let gname = self.expect_ident()?;
                    self.expect(Tok::LBrace)?;
                    let mut prefixes = Vec::new();
                    while self.peek() != Some(&Tok::RBrace) && self.peek().is_some() {
                        if matches!(self.peek(), Some(Tok::Comma | Tok::Semi)) {
                            self.next();
                            continue;
                        }
                        prefixes.push(self.expect_ident()?);
                    }
                    self.expect(Tok::RBrace)?;
                    if let Some(grp) = build_symmetry_group(&gname, &prefixes, &vars) {
                        symmetry_groups.push(grp);
                    } else {
                        return Err(format!(
                            "symmetry group '{}' requires >=2 actor prefixes with matching variable schemas",
                            gname
                        ));
                    }
                }
                other => return Err(format!("unexpected directive '{}' inside model", other)),
            }
        }

        if vars.is_empty() {
            return Err("model must declare at least one variable".to_string());
        }
        Ok(ModelSpec {
            name,
            vars,
            actions,
            terminal,
            invariants,
            eventually,
            symmetry_groups,
        })
    }

    fn parse_expr(&mut self) -> Result<MExpr, String> {
        self.parse_implies()
    }

    fn parse_implies(&mut self) -> Result<MExpr, String> {
        let mut lhs = self.parse_or()?;
        while self.peek() == Some(&Tok::Implies) {
            self.next();
            let rhs = self.parse_or()?;
            lhs = MExpr::Binary {
                op: MBinOp::Implies,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_or(&mut self) -> Result<MExpr, String> {
        let mut lhs = self.parse_and()?;
        while self.peek() == Some(&Tok::OrOr) {
            self.next();
            let rhs = self.parse_and()?;
            lhs = MExpr::Binary {
                op: MBinOp::Or,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<MExpr, String> {
        let mut lhs = self.parse_cmp()?;
        while self.peek() == Some(&Tok::AndAnd) {
            self.next();
            let rhs = self.parse_cmp()?;
            lhs = MExpr::Binary {
                op: MBinOp::And,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<MExpr, String> {
        let lhs = self.parse_add()?;
        let op = match self.peek() {
            Some(Tok::EqEq) => Some(MBinOp::Eq),
            Some(Tok::Ne) => Some(MBinOp::Ne),
            Some(Tok::Lt) => Some(MBinOp::Lt),
            Some(Tok::Le) => Some(MBinOp::Le),
            Some(Tok::Gt) => Some(MBinOp::Gt),
            Some(Tok::Ge) => Some(MBinOp::Ge),
            _ => None,
        };
        if let Some(op) = op {
            self.next();
            let rhs = self.parse_add()?;
            return Ok(MExpr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            });
        }
        Ok(lhs)
    }

    fn parse_add(&mut self) -> Result<MExpr, String> {
        let mut lhs = self.parse_mul()?;
        loop {
            let op = match self.peek() {
                Some(Tok::Plus) => Some(MBinOp::Add),
                Some(Tok::Minus) => Some(MBinOp::Sub),
                _ => None,
            };
            let Some(op) = op else { break };
            self.next();
            let rhs = self.parse_mul()?;
            lhs = MExpr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<MExpr, String> {
        let mut lhs = self.parse_unary()?;
        loop {
            let op = match self.peek() {
                Some(Tok::Star) => Some(MBinOp::Mul),
                Some(Tok::Slash) => Some(MBinOp::Div),
                Some(Tok::Percent) => Some(MBinOp::Mod),
                _ => None,
            };
            let Some(op) = op else { break };
            self.next();
            let rhs = self.parse_unary()?;
            lhs = MExpr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<MExpr, String> {
        match self.peek() {
            Some(Tok::Bang) => {
                self.next();
                Ok(MExpr::Unary {
                    op: MUnOp::Not,
                    rhs: Box::new(self.parse_unary()?),
                })
            }
            Some(Tok::Minus) => {
                self.next();
                Ok(MExpr::Unary {
                    op: MUnOp::Neg,
                    rhs: Box::new(self.parse_unary()?),
                })
            }
            _ => self.parse_atom(),
        }
    }

    fn parse_atom(&mut self) -> Result<MExpr, String> {
        match self.next() {
            Some(Tok::Num(n)) => Ok(MExpr::Const(n)),
            Some(Tok::Ident(name)) => {
                let &idx = self
                    .var_map
                    .get(&name)
                    .ok_or_else(|| format!("unknown variable '{}' in expression", name))?;
                Ok(MExpr::Var(idx))
            }
            Some(Tok::LParen) => {
                let e = self.parse_expr()?;
                self.expect(Tok::RParen)?;
                Ok(e)
            }
            other => Err(format!("unexpected token {:?} in expression", other)),
        }
    }
}

pub fn parse_model_spec(src: &str) -> Result<ModelSpec, String> {
    let toks = lex_spec(src)?;
    let mut p = SpecParser {
        toks,
        pos: 0,
        var_map: HashMap::new(),
    };
    p.parse_model()
}

fn eval_expr(e: &MExpr, state: &[i64]) -> i64 {
    match e {
        MExpr::Const(c) => *c,
        MExpr::Var(i) => state[*i],
        MExpr::Unary { op, rhs } => {
            let v = eval_expr(rhs, state);
            match op {
                MUnOp::Not => i64::from(v == 0),
                MUnOp::Neg => v.wrapping_neg(),
            }
        }
        MExpr::Binary { op, lhs, rhs } => {
            let a = eval_expr(lhs, state);
            match op {
                MBinOp::And => {
                    if a == 0 {
                        0
                    } else {
                        i64::from(eval_expr(rhs, state) != 0)
                    }
                }
                MBinOp::Or => {
                    if a != 0 {
                        1
                    } else {
                        i64::from(eval_expr(rhs, state) != 0)
                    }
                }
                MBinOp::Implies => {
                    if a == 0 {
                        1
                    } else {
                        i64::from(eval_expr(rhs, state) != 0)
                    }
                }
                _ => {
                    let b = eval_expr(rhs, state);
                    match op {
                        MBinOp::Add => a.wrapping_add(b),
                        MBinOp::Sub => a.wrapping_sub(b),
                        MBinOp::Mul => a.wrapping_mul(b),
                        MBinOp::Div => {
                            if b == 0 {
                                0
                            } else {
                                a.wrapping_div(b)
                            }
                        }
                        MBinOp::Mod => {
                            if b == 0 {
                                0
                            } else {
                                a.wrapping_rem(b)
                            }
                        }
                        MBinOp::Eq => i64::from(a == b),
                        MBinOp::Ne => i64::from(a != b),
                        MBinOp::Lt => i64::from(a < b),
                        MBinOp::Le => i64::from(a <= b),
                        MBinOp::Gt => i64::from(a > b),
                        MBinOp::Ge => i64::from(a >= b),
                        MBinOp::And | MBinOp::Or | MBinOp::Implies => unreachable!(),
                    }
                }
            }
        }
    }
}

struct Node {
    state: Vec<i64>,
    parent: Option<(usize, usize)>, // (parent_node_idx, action_idx)
    depth: usize,
}

/// Exhaustively explores the model state space via BFS, returning the guaranteed
/// shortest counterexample for invariant, domain, deadlock, or liveness violations.
pub fn check_model(spec: &ModelSpec, max_states: usize, check_deadlock: bool) -> CheckReport {
    check_model_with_symmetry(spec, max_states, check_deadlock, false)
}

/// Exhaustively explores the model state space via BFS with optional automatic
/// homogeneous actor-pool symmetry reduction (in addition to any declared `symmetry` blocks).
pub fn check_model_with_symmetry(
    spec: &ModelSpec,
    max_states: usize,
    check_deadlock: bool,
    auto_symmetry: bool,
) -> CheckReport {
    let start = Timer::now();
    let mut active_groups = spec.symmetry_groups.clone();
    if auto_symmetry && active_groups.is_empty() {
        active_groups = detect_auto_symmetry_groups(&spec.vars);
    }
    let sym_count = active_groups.len();

    let init_state: Vec<i64> = spec.vars.iter().map(|v| v.init).collect();
    let mut nodes: Vec<Node> = vec![Node {
        state: init_state.clone(),
        parent: None,
        depth: 0,
    }];
    let mut visited: HashMap<Vec<i64>, usize> = HashMap::new();
    visited.insert(canonicalize_state(&init_state, &active_groups), 0);

    let need_edges = !spec.eventually.is_empty();
    let mut adj: Vec<Vec<(usize, usize)>> = if need_edges {
        vec![Vec::new()]
    } else {
        Vec::new()
    };

    let mut queue = VecDeque::new();
    queue.push_back(0usize);
    let mut transitions = 0usize;
    let mut max_depth = 0usize;
    let mut bound_hit = false;

    // Check initial state invariants first.
    if let Some(prop) = first_violated_invariant(spec, &nodes[0].state) {
        return CheckReport {
            model_name: spec.name.clone(),
            verdict: "COUNTEREXAMPLE".to_string(),
            states_explored: 1,
            transitions_explored: 0,
            max_depth: 0,
            symmetry_groups: sym_count,
            elapsed_ms: start.elapsed_ms(),
            violation: Some(Violation {
                kind: "INVARIANT".to_string(),
                property: prop.name.clone(),
                detail: format!("Invariant '{}' fails in initial state.", prop.name),
                trace: reconstruct_trace(spec, &nodes, 0, None),
            }),
        };
    }

    while let Some(u) = queue.pop_front() {
        let cur_state = nodes[u].state.clone();
        let cur_depth = nodes[u].depth;
        if cur_depth > max_depth {
            max_depth = cur_depth;
        }

        let mut enabled_any = false;
        for (aidx, act) in spec.actions.iter().enumerate() {
            if eval_expr(&act.guard, &cur_state) == 0 {
                continue;
            }
            enabled_any = true;
            transitions += 1;

            let mut next_state = cur_state.clone();
            for upd in &act.updates {
                next_state[upd.var_idx] = eval_expr(&upd.expr, &cur_state);
            }

            // Domain overflow check.
            for (vi, vd) in spec.vars.iter().enumerate() {
                let val = next_state[vi];
                if val < vd.min || val > vd.max {
                    let bad_id = nodes.len();
                    nodes.push(Node {
                        state: next_state,
                        parent: Some((u, aidx)),
                        depth: cur_depth + 1,
                    });
                    return CheckReport {
                        model_name: spec.name.clone(),
                        verdict: "COUNTEREXAMPLE".to_string(),
                        states_explored: nodes.len(),
                        transitions_explored: transitions,
                        max_depth: max_depth.max(cur_depth + 1),
                        symmetry_groups: sym_count,
                        elapsed_ms: start.elapsed_ms(),
                        violation: Some(Violation {
                            kind: "DOMAIN_OVERFLOW".to_string(),
                            property: vd.name.clone(),
                            detail: format!(
                                "Variable '{}' reached {} outside declared domain {}..{} via action '{}'.",
                                vd.name, val, vd.min, vd.max, act.name
                            ),
                            trace: reconstruct_trace(spec, &nodes, bad_id, None),
                        }),
                    };
                }
            }

            // Safety invariant check immediately on child creation (BFS guarantees shortest trace).
            if let Some(prop) = first_violated_invariant(spec, &next_state) {
                let bad_id = nodes.len();
                nodes.push(Node {
                    state: next_state,
                    parent: Some((u, aidx)),
                    depth: cur_depth + 1,
                });
                return CheckReport {
                    model_name: spec.name.clone(),
                    verdict: "COUNTEREXAMPLE".to_string(),
                    states_explored: nodes.len(),
                    transitions_explored: transitions,
                    max_depth: max_depth.max(cur_depth + 1),
                    symmetry_groups: sym_count,
                    elapsed_ms: start.elapsed_ms(),
                    violation: Some(Violation {
                        kind: "INVARIANT".to_string(),
                        property: prop.name.clone(),
                        detail: format!(
                            "Invariant '{}' violated in {} step(s) via action '{}'.",
                            prop.name,
                            cur_depth + 1,
                            act.name
                        ),
                        trace: reconstruct_trace(spec, &nodes, bad_id, None),
                    }),
                };
            }

            let canon = canonicalize_state(&next_state, &active_groups);
            if let Some(&existing) = visited.get(&canon) {
                if need_edges {
                    adj[u].push((existing, aidx));
                }
            } else {
                if nodes.len() >= max_states {
                    bound_hit = true;
                    continue;
                }
                let nid = nodes.len();
                visited.insert(canon, nid);
                nodes.push(Node {
                    state: next_state,
                    parent: Some((u, aidx)),
                    depth: cur_depth + 1,
                });
                if need_edges {
                    adj.push(Vec::new());
                    adj[u].push((nid, aidx));
                }
                queue.push_back(nid);
            }
        }

        if !enabled_any && check_deadlock {
            let is_expected_terminal = spec
                .terminal
                .as_ref()
                .map(|t| eval_expr(t, &cur_state) != 0)
                .unwrap_or(false);
            if !is_expected_terminal {
                return CheckReport {
                    model_name: spec.name.clone(),
                    verdict: "COUNTEREXAMPLE".to_string(),
                    states_explored: nodes.len(),
                    transitions_explored: transitions,
                    max_depth,
                    symmetry_groups: sym_count,
                    elapsed_ms: start.elapsed_ms(),
                    violation: Some(Violation {
                        kind: "DEADLOCK".to_string(),
                        property: "deadlock_free".to_string(),
                        detail: format!(
                            "Non-terminal deadlock reached in {} step(s): 0 enabled actions.",
                            cur_depth
                        ),
                        trace: reconstruct_trace(spec, &nodes, u, None),
                    }),
                };
            }
        }
    }

    // Liveness check: for each `eventually P`, look for a reachable cycle (Tarjan SCC)
    // or terminal state where P never holds.
    if !bound_hit {
        for prop in &spec.eventually {
            if let Some(viol) = check_eventually_tarjan(spec, &nodes, &adj, prop) {
                return CheckReport {
                    model_name: spec.name.clone(),
                    verdict: "COUNTEREXAMPLE".to_string(),
                    states_explored: nodes.len(),
                    transitions_explored: transitions,
                    max_depth,
                    symmetry_groups: sym_count,
                    elapsed_ms: start.elapsed_ms(),
                    violation: Some(viol),
                };
            }
        }
    }

    CheckReport {
        model_name: spec.name.clone(),
        verdict: if bound_hit {
            "BOUND_REACHED".to_string()
        } else {
            "VERIFIED".to_string()
        },
        states_explored: nodes.len(),
        transitions_explored: transitions,
        max_depth,
        symmetry_groups: sym_count,
        elapsed_ms: start.elapsed_ms(),
        violation: None,
    }
}

fn build_symmetry_group(
    name: &str,
    prefixes: &[String],
    vars: &[VarDecl],
) -> Option<SymmetryGroup> {
    if prefixes.len() < 2 {
        return None;
    }
    let mut slots: Vec<Vec<usize>> = Vec::with_capacity(prefixes.len());
    let mut expected_schema: Option<Vec<(String, i64, i64, i64)>> = None;

    for pref in prefixes {
        let under = format!("{}_", pref);
        let mut pairs: Vec<(String, usize)> = Vec::new();
        for (i, vd) in vars.iter().enumerate() {
            if vd.name == *pref {
                pairs.push((String::new(), i));
            } else if let Some(suf) = vd.name.strip_prefix(&under) {
                pairs.push((suf.to_string(), i));
            }
        }
        if pairs.is_empty() {
            return None;
        }
        pairs.sort_by(|a, b| a.0.cmp(&b.0));
        let schema: Vec<(String, i64, i64, i64)> = pairs
            .iter()
            .map(|(suf, idx)| (suf.clone(), vars[*idx].min, vars[*idx].max, vars[*idx].init))
            .collect();
        match &expected_schema {
            None => expected_schema = Some(schema),
            Some(exp) if exp != &schema => return None,
            _ => {}
        }
        slots.push(pairs.into_iter().map(|(_, idx)| idx).collect());
    }
    Some(SymmetryGroup {
        name: name.to_string(),
        slots,
    })
}

/// Automatically detect homogeneous indexed actor variable families such as
/// `(w1, w2, w3, w4)` or `(p1_pc, p1_lock)` / `(p2_pc, p2_lock)`.
pub fn detect_auto_symmetry_groups(vars: &[VarDecl]) -> Vec<SymmetryGroup> {
    // Group actor prefixes by stem (alphabetic prefix before trailing digits, e.g. "w1" -> stem "w").
    let mut stems: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for vd in vars {
        let head = vd.name.split('_').next().unwrap_or(&vd.name);
        let digit_start = head
            .bytes()
            .rposition(|b| !b.is_ascii_digit())
            .map(|i| i + 1)
            .unwrap_or(0);
        if digit_start > 0 && digit_start < head.len() {
            let stem = head[..digit_start].to_string();
            let list = stems.entry(stem).or_default();
            if !list.iter().any(|p| p == head) {
                list.push(head.to_string());
            }
        }
    }

    let mut groups = Vec::new();
    for (stem, mut prefixes) in stems {
        prefixes.sort();
        if prefixes.len() >= 2 {
            if let Some(grp) = build_symmetry_group(&stem, &prefixes, vars) {
                groups.push(grp);
            }
        }
    }
    groups
}

fn canonicalize_state(state: &[i64], groups: &[SymmetryGroup]) -> Vec<i64> {
    if groups.is_empty() {
        return state.to_vec();
    }
    let mut canon = state.to_vec();
    for grp in groups {
        let mut tuples: Vec<Vec<i64>> = grp
            .slots
            .iter()
            .map(|idxs| idxs.iter().map(|&i| canon[i]).collect())
            .collect();
        tuples.sort();
        for (slot_idxs, vals) in grp.slots.iter().zip(tuples) {
            for (&var_idx, v) in slot_idxs.iter().zip(vals) {
                canon[var_idx] = v;
            }
        }
    }
    canon
}

fn first_violated_invariant<'a>(spec: &'a ModelSpec, state: &[i64]) -> Option<&'a Prop> {
    spec.invariants
        .iter()
        .find(|p| eval_expr(&p.expr, state) == 0)
}

fn check_eventually_tarjan(
    spec: &ModelSpec,
    nodes: &[Node],
    adj: &[Vec<(usize, usize)>],
    prop: &Prop,
) -> Option<Violation> {
    let n = nodes.len();
    let bad: Vec<bool> = nodes
        .iter()
        .map(|nd| eval_expr(&prop.expr, &nd.state) == 0)
        .collect();

    // Check for any terminal bad state first.
    for u in 0..n {
        if bad[u] && adj[u].is_empty() {
            return Some(Violation {
                kind: "LIVENESS".to_string(),
                property: prop.name.clone(),
                detail: format!(
                    "Liveness '{}' failed: reached terminal state where property never holds.",
                    prop.name
                ),
                trace: reconstruct_trace(spec, nodes, u, None),
            });
        }
    }

    // Iterative Tarjan SCC restricted to bad states (states where !P).
    let mut index = 0u32;
    let mut indices = vec![u32::MAX; n];
    let mut lowlink = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack = Vec::new();
    let mut sccs: Vec<Vec<usize>> = Vec::new();

    for start in 0..n {
        if !bad[start] || indices[start] != u32::MAX {
            continue;
        }
        // Call stack frames: (node, next_edge_idx)
        let mut call_stack: Vec<(usize, usize)> = vec![(start, 0)];
        indices[start] = index;
        lowlink[start] = index;
        index += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;

        while let Some((v, ei)) = call_stack.last_mut() {
            let v_node = *v;
            if *ei < adj[v_node].len() {
                let (w, _) = adj[v_node][*ei];
                *ei += 1;
                if !bad[w] {
                    continue;
                }
                if indices[w] == u32::MAX {
                    indices[w] = index;
                    lowlink[w] = index;
                    index += 1;
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    call_stack.push((w, 0));
                } else if on_stack[w] {
                    lowlink[v_node] = lowlink[v_node].min(indices[w]);
                }
            } else {
                if lowlink[v_node] == indices[v_node] {
                    let mut comp = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v_node {
                            break;
                        }
                    }
                    sccs.push(comp);
                }
                let finished = v_node;
                call_stack.pop();
                if let Some((parent, _)) = call_stack.last() {
                    lowlink[*parent] = lowlink[*parent].min(lowlink[finished]);
                }
            }
        }
    }

    // Any SCC with size > 1 or a self-loop is a reachable livelock lasso cycle where !P forever.
    for comp in sccs {
        let has_cycle = if comp.len() > 1 {
            true
        } else {
            let u = comp[0];
            adj[u].iter().any(|&(w, _)| w == u)
        };
        if has_cycle {
            let entry = *comp.iter().min_by_key(|&&u| nodes[u].depth).unwrap();
            let cycle_edges = find_shortest_cycle(entry, &comp, adj);
            let mut trace = reconstruct_trace(spec, nodes, entry, Some(entry));
            let mut prev = nodes[entry].state.clone();
            for (next_node, aidx) in cycle_edges {
                let step_no = trace.len();
                let act = &spec.actions[aidx];
                let next_s = &nodes[next_node].state;
                trace.push(TraceStep {
                    step: step_no,
                    actor: act.actor.clone(),
                    action: act.name.clone(),
                    state: state_map(spec, next_s),
                    changes: diff_state(spec, &prev, next_s),
                    is_cycle_entry: next_node == entry,
                });
                prev = next_s.clone();
            }
            return Some(Violation {
                kind: "LIVENESS".to_string(),
                property: prop.name.clone(),
                detail: format!(
                    "Liveness '{}' failed: infinite livelock/starvation cycle detected ({} states in SCC).",
                    prop.name,
                    comp.len()
                ),
                trace,
            });
        }
    }
    None
}

fn find_shortest_cycle(
    entry: usize,
    comp: &[usize],
    adj: &[Vec<(usize, usize)>],
) -> Vec<(usize, usize)> {
    let mut in_comp = HashMap::new();
    for &c in comp {
        in_comp.insert(c, true);
    }
    let mut parent: HashMap<usize, (usize, usize)> = HashMap::new();
    let mut q = VecDeque::new();
    for &(w, aidx) in &adj[entry] {
        if in_comp.contains_key(&w) {
            if w == entry {
                return vec![(entry, aidx)];
            }
            if let std::collections::hash_map::Entry::Vacant(e) = parent.entry(w) {
                e.insert((entry, aidx));
                q.push_back(w);
            }
        }
    }
    while let Some(u) = q.pop_front() {
        for &(w, aidx) in &adj[u] {
            if !in_comp.contains_key(&w) {
                continue;
            }
            if w == entry {
                let mut rev = vec![(entry, aidx)];
                let mut cur = u;
                while cur != entry {
                    let (p, pa) = parent[&cur];
                    rev.push((cur, pa));
                    cur = p;
                }
                rev.reverse();
                return rev;
            }
            if let std::collections::hash_map::Entry::Vacant(e) = parent.entry(w) {
                e.insert((u, aidx));
                q.push_back(w);
            }
        }
    }
    Vec::new()
}

fn reconstruct_trace(
    spec: &ModelSpec,
    nodes: &[Node],
    target: usize,
    cycle_entry: Option<usize>,
) -> Vec<TraceStep> {
    let mut chain = Vec::new();
    let mut cur = target;
    while let Some((p, aidx)) = nodes[cur].parent {
        chain.push((cur, aidx));
        cur = p;
    }
    chain.reverse();

    let mut steps = Vec::with_capacity(chain.len() + 1);
    steps.push(TraceStep {
        step: 0,
        actor: "init".to_string(),
        action: "INIT".to_string(),
        state: state_map(spec, &nodes[0].state),
        changes: Vec::new(),
        is_cycle_entry: cycle_entry == Some(0),
    });

    let mut prev = &nodes[0].state;
    for (idx, (nid, aidx)) in chain.into_iter().enumerate() {
        let act = &spec.actions[aidx];
        let cur_s = &nodes[nid].state;
        steps.push(TraceStep {
            step: idx + 1,
            actor: act.actor.clone(),
            action: act.name.clone(),
            state: state_map(spec, cur_s),
            changes: diff_state(spec, prev, cur_s),
            is_cycle_entry: cycle_entry == Some(nid),
        });
        prev = cur_s;
    }
    steps
}

fn state_map(spec: &ModelSpec, state: &[i64]) -> BTreeMap<String, i64> {
    let mut m = BTreeMap::new();
    for (i, vd) in spec.vars.iter().enumerate() {
        m.insert(vd.name.clone(), state[i]);
    }
    m
}

fn diff_state(spec: &ModelSpec, old: &[i64], new: &[i64]) -> Vec<String> {
    let mut out = Vec::new();
    for (i, vd) in spec.vars.iter().enumerate() {
        if old[i] != new[i] {
            out.push(format!("{}: {} -> {}", vd.name, old[i], new[i]));
        }
    }
    out
}

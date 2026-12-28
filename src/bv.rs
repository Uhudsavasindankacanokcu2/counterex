//! Bit-exact modular integer & bitvector theorem prover via CDCL bit-blasting.
//!
//! Compiles arithmetic, bitwise, shift, comparison, and overflow predicates over
//! u8/u16/u32/u64 or i8/i16/i32/i64 into Tseitin CNF and proves either:
//! - UNSAT: mathematically verified across all 2^(width * vars) inputs
//! - SAT: exact concrete counterexample assignment in decimal and hex

use std::collections::BTreeMap;
#[cfg(not(target_arch = "wasm32"))]
use std::time::Instant;

use crate::sat::{CdclSolver, Lit, SolveResult};

#[derive(Debug, Clone)]
pub struct BvCheckResult {
    pub verdict: String, // "VERIFIED" | "COUNTEREXAMPLE" | "UNKNOWN"
    pub width: u32,
    pub signed: bool,
    pub assumptions: Vec<String>,
    pub assertion: String,
    pub assignment: BTreeMap<String, u64>,
    pub sat_vars: usize,
    pub sat_clauses: usize,
    pub conflicts: u64,
    pub elapsed_ms: f64,
    pub explanation: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    Ident(String),
    Num(u64),
    LParen,
    RParen,
    Comma,
    Plus,
    Minus,
    Star,
    Amp,
    Pipe,
    Caret,
    Tilde,
    Bang,
    Shl,
    Shr,
    AndAnd,
    OrOr,
    Implies,
    EqEq,
    NotEq,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Debug, Clone)]
enum Expr {
    Var(String),
    Const(u64),
    Unary {
        op: UnOp,
        rhs: Box<Expr>,
    },
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    Call {
        name: String,
        args: Vec<Expr>,
    },
}

#[derive(Debug, Clone, Copy)]
enum UnOp {
    Not,
    BitNot,
    Neg,
}

#[derive(Debug, Clone, Copy)]
enum BinOp {
    Add,
    Sub,
    Mul,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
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

fn tokenize(s: &str) -> Result<Vec<Tok>, String> {
    let b = s.as_bytes();
    let mut i = 0;
    let mut out = Vec::new();
    while i < b.len() {
        let c = b[i];
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if c.is_ascii_alphabetic() || c == b'_' {
            let start = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            out.push(Tok::Ident(s[start..i].to_string()));
            continue;
        }
        if c.is_ascii_digit() {
            let start = i;
            if c == b'0' && i + 1 < b.len() && matches!(b[i + 1], b'x' | b'X') {
                i += 2;
                let hs = i;
                while i < b.len() && (b[i].is_ascii_hexdigit() || b[i] == b'_') {
                    i += 1;
                }
                let cleaned = s[hs..i].replace('_', "");
                let v = u64::from_str_radix(&cleaned, 16)
                    .map_err(|_| format!("invalid hex literal '0x{}'", cleaned))?;
                out.push(Tok::Num(v));
            } else {
                while i < b.len() && (b[i].is_ascii_digit() || b[i] == b'_') {
                    i += 1;
                }
                let cleaned = s[start..i].replace('_', "");
                let v = cleaned
                    .parse::<u64>()
                    .map_err(|_| format!("invalid integer literal '{}'", cleaned))?;
                out.push(Tok::Num(v));
            }
            continue;
        }
        let next = b.get(i + 1).copied();
        match (c, next) {
            (b'&', Some(b'&')) => {
                out.push(Tok::AndAnd);
                i += 2;
            }
            (b'|', Some(b'|')) => {
                out.push(Tok::OrOr);
                i += 2;
            }
            (b'=', Some(b'>')) => {
                out.push(Tok::Implies);
                i += 2;
            }
            (b'=', Some(b'=')) => {
                out.push(Tok::EqEq);
                i += 2;
            }
            (b'!', Some(b'=')) => {
                out.push(Tok::NotEq);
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
            (b'<', Some(b'<')) => {
                out.push(Tok::Shl);
                i += 2;
            }
            (b'>', Some(b'>')) => {
                out.push(Tok::Shr);
                i += 2;
            }
            (b'(', _) => {
                out.push(Tok::LParen);
                i += 1;
            }
            (b')', _) => {
                out.push(Tok::RParen);
                i += 1;
            }
            (b',', _) => {
                out.push(Tok::Comma);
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
            (b'&', _) => {
                out.push(Tok::Amp);
                i += 1;
            }
            (b'|', _) => {
                out.push(Tok::Pipe);
                i += 1;
            }
            (b'^', _) => {
                out.push(Tok::Caret);
                i += 1;
            }
            (b'~', _) => {
                out.push(Tok::Tilde);
                i += 1;
            }
            (b'!', _) => {
                out.push(Tok::Bang);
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
            _ => {
                return Err(format!(
                    "unexpected character '{}' in expression",
                    c as char
                ))
            }
        }
    }
    Ok(out)
}

struct ExprParser {
    toks: Vec<Tok>,
    pos: usize,
}

impl ExprParser {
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

    fn parse_implies(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_or()?;
        while self.peek() == Some(&Tok::Implies) {
            self.next();
            let rhs = self.parse_or()?;
            lhs = Expr::Binary {
                op: BinOp::Implies,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_or(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_and()?;
        while self.peek() == Some(&Tok::OrOr) {
            self.next();
            let rhs = self.parse_and()?;
            lhs = Expr::Binary {
                op: BinOp::Or,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_cmp()?;
        while self.peek() == Some(&Tok::AndAnd) {
            self.next();
            let rhs = self.parse_cmp()?;
            lhs = Expr::Binary {
                op: BinOp::And,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<Expr, String> {
        let lhs = self.parse_bitor()?;
        let op = match self.peek() {
            Some(Tok::EqEq) => Some(BinOp::Eq),
            Some(Tok::NotEq) => Some(BinOp::Ne),
            Some(Tok::Lt) => Some(BinOp::Lt),
            Some(Tok::Le) => Some(BinOp::Le),
            Some(Tok::Gt) => Some(BinOp::Gt),
            Some(Tok::Ge) => Some(BinOp::Ge),
            _ => None,
        };
        if let Some(op) = op {
            self.next();
            let rhs = self.parse_bitor()?;
            return Ok(Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            });
        }
        Ok(lhs)
    }

    fn parse_bitor(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_bitxor()?;
        while self.peek() == Some(&Tok::Pipe) {
            self.next();
            let rhs = self.parse_bitxor()?;
            lhs = Expr::Binary {
                op: BinOp::BitOr,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_bitxor(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_bitand()?;
        while self.peek() == Some(&Tok::Caret) {
            self.next();
            let rhs = self.parse_bitand()?;
            lhs = Expr::Binary {
                op: BinOp::BitXor,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_bitand(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_shift()?;
        while self.peek() == Some(&Tok::Amp) {
            self.next();
            let rhs = self.parse_shift()?;
            lhs = Expr::Binary {
                op: BinOp::BitAnd,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_add()?;
        loop {
            let op = match self.peek() {
                Some(Tok::Shl) => Some(BinOp::Shl),
                Some(Tok::Shr) => Some(BinOp::Shr),
                _ => None,
            };
            let Some(op) = op else { break };
            self.next();
            let rhs = self.parse_add()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_add(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_mul()?;
        loop {
            let op = match self.peek() {
                Some(Tok::Plus) => Some(BinOp::Add),
                Some(Tok::Minus) => Some(BinOp::Sub),
                _ => None,
            };
            let Some(op) = op else { break };
            self.next();
            let rhs = self.parse_mul()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_unary()?;
        while self.peek() == Some(&Tok::Star) {
            self.next();
            let rhs = self.parse_unary()?;
            lhs = Expr::Binary {
                op: BinOp::Mul,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<Expr, String> {
        match self.peek() {
            Some(Tok::Bang) => {
                self.next();
                Ok(Expr::Unary {
                    op: UnOp::Not,
                    rhs: Box::new(self.parse_unary()?),
                })
            }
            Some(Tok::Tilde) => {
                self.next();
                Ok(Expr::Unary {
                    op: UnOp::BitNot,
                    rhs: Box::new(self.parse_unary()?),
                })
            }
            Some(Tok::Minus) => {
                self.next();
                Ok(Expr::Unary {
                    op: UnOp::Neg,
                    rhs: Box::new(self.parse_unary()?),
                })
            }
            _ => self.parse_atom(),
        }
    }

    fn parse_atom(&mut self) -> Result<Expr, String> {
        match self.next() {
            Some(Tok::Num(n)) => Ok(Expr::Const(n)),
            Some(Tok::Ident(name)) => {
                if self.peek() == Some(&Tok::LParen) {
                    self.next();
                    let mut args = Vec::new();
                    if self.peek() != Some(&Tok::RParen) {
                        loop {
                            args.push(self.parse_implies()?);
                            if self.peek() == Some(&Tok::Comma) {
                                self.next();
                            } else {
                                break;
                            }
                        }
                    }
                    if self.next() != Some(Tok::RParen) {
                        return Err(format!("missing ')' in call to {}", name));
                    }
                    Ok(Expr::Call { name, args })
                } else {
                    Ok(Expr::Var(name))
                }
            }
            Some(Tok::LParen) => {
                let e = self.parse_implies()?;
                if self.next() != Some(Tok::RParen) {
                    return Err("missing closing ')'".to_string());
                }
                Ok(e)
            }
            other => Err(format!("unexpected token {:?}", other)),
        }
    }
}

fn parse_expr(s: &str) -> Result<Expr, String> {
    let toks = tokenize(s)?;
    if toks.is_empty() {
        return Err("empty expression".to_string());
    }
    let mut p = ExprParser { toks, pos: 0 };
    let e = p.parse_implies()?;
    if p.pos != p.toks.len() {
        return Err(format!("trailing token {:?} in '{}'", p.toks[p.pos], s));
    }
    Ok(e)
}

struct BvCompiler {
    solver: CdclSolver,
    width: usize,
    signed: bool,
    lit_true: Lit,
    lit_false: Lit,
    vars: BTreeMap<String, Vec<Lit>>,
}

impl BvCompiler {
    fn new(width: u32, signed: bool) -> Self {
        let mut solver = CdclSolver::new();
        let lit_true = solver.new_var();
        solver.add_unit(lit_true);
        let lit_false = lit_true.not();
        Self {
            solver,
            width: width as usize,
            signed,
            lit_true,
            lit_false,
            vars: BTreeMap::new(),
        }
    }

    fn const_bv(&self, val: u64) -> Vec<Lit> {
        (0..self.width)
            .map(|i| {
                if (val >> i) & 1 == 1 {
                    self.lit_true
                } else {
                    self.lit_false
                }
            })
            .collect()
    }

    fn get_or_create_var(&mut self, name: &str) -> Vec<Lit> {
        if let Some(bits) = self.vars.get(name) {
            return bits.clone();
        }
        let bits: Vec<Lit> = (0..self.width).map(|_| self.solver.new_var()).collect();
        self.vars.insert(name.to_string(), bits.clone());
        bits
    }

    fn bv_add(&mut self, a: &[Lit], b: &[Lit]) -> (Vec<Lit>, Lit) {
        let mut res = Vec::with_capacity(self.width);
        let mut carry = self.lit_false;
        for i in 0..self.width {
            let (s, c) = if i == 0 {
                self.solver.gate_half_add(a[0], b[0])
            } else {
                self.solver.gate_full_add(a[i], b[i], carry)
            };
            res.push(s);
            carry = c;
        }
        (res, carry)
    }

    fn bv_sub(&mut self, a: &[Lit], b: &[Lit]) -> (Vec<Lit>, Lit) {
        // a - b = a + (~b) + 1; borrow = !carry_out
        let mut res = Vec::with_capacity(self.width);
        let mut carry = self.lit_true;
        for i in 0..self.width {
            let (s, c) = self.solver.gate_full_add(a[i], b[i].not(), carry);
            res.push(s);
            carry = c;
        }
        (res, carry.not())
    }

    fn bv_mul_const(&mut self, a: &[Lit], c: u64) -> (Vec<Lit>, Lit) {
        let mut acc = self.const_bv(0);
        let mut overflow = self.lit_false;
        let mask_bits = self.width;
        for bit in 0..mask_bits {
            if (c >> bit) & 1 == 0 {
                continue;
            }
            // Any bit of `a` shifted past `width - 1` overflows.
            for &ab in &a[mask_bits - bit..] {
                overflow = self.solver.gate_or(overflow, ab);
            }
            let mut shifted = Vec::with_capacity(mask_bits);
            for _ in 0..bit {
                shifted.push(self.lit_false);
            }
            shifted.extend_from_slice(&a[..mask_bits - bit]);
            let (next_acc, carry) = self.bv_add(&acc, &shifted);
            overflow = self.solver.gate_or(overflow, carry);
            acc = next_acc;
        }
        (acc, overflow)
    }

    fn bv_mul_general(&mut self, a: &[Lit], b: &[Lit]) -> Result<(Vec<Lit>, Lit), String> {
        if self.width > 32 {
            return Err("general var * var multiplication is supported up to 32-bit width; for 64-bit use var * const or --width 32".to_string());
        }
        let mut acc = self.const_bv(0);
        let mut overflow = self.lit_false;
        for bit in 0..self.width {
            // Partial product: b[bit] ? (a << bit) : 0
            for &ab in &a[self.width - bit..] {
                let ov_bit = self.solver.gate_and(b[bit], ab);
                overflow = self.solver.gate_or(overflow, ov_bit);
            }
            let mut pp = Vec::with_capacity(self.width);
            for _ in 0..bit {
                pp.push(self.lit_false);
            }
            for &ab in &a[..self.width - bit] {
                pp.push(self.solver.gate_and(b[bit], ab));
            }
            let (next_acc, carry) = self.bv_add(&acc, &pp);
            overflow = self.solver.gate_or(overflow, carry);
            acc = next_acc;
        }
        Ok((acc, overflow))
    }

    fn bv_eq(&mut self, a: &[Lit], b: &[Lit]) -> Lit {
        let mut acc = self.lit_true;
        for i in 0..self.width {
            let eq = self.solver.gate_eq(a[i], b[i]);
            acc = self.solver.gate_and(acc, eq);
        }
        acc
    }

    fn bv_ult(&mut self, a: &[Lit], b: &[Lit]) -> Lit {
        // Unsigned a < b iff borrow out of (a - b) is 1.
        let (_, borrow) = self.bv_sub(a, b);
        borrow
    }

    fn bv_slt(&mut self, a: &[Lit], b: &[Lit]) -> Lit {
        // Flip MSB of both operands, then compare unsigned.
        let mut af = a.to_vec();
        let mut bf = b.to_vec();
        let msb = self.width - 1;
        af[msb] = af[msb].not();
        bf[msb] = bf[msb].not();
        self.bv_ult(&af, &bf)
    }

    fn bv_lt(&mut self, a: &[Lit], b: &[Lit]) -> Lit {
        if self.signed {
            self.bv_slt(a, b)
        } else {
            self.bv_ult(a, b)
        }
    }

    fn compile_bv(&mut self, e: &Expr) -> Result<Vec<Lit>, String> {
        match e {
            Expr::Const(n) => Ok(self.const_bv(*n)),
            Expr::Var(name) => Ok(self.get_or_create_var(name)),
            Expr::Unary { op, rhs } => {
                let r = self.compile_bv(rhs)?;
                match op {
                    UnOp::BitNot => Ok(r.into_iter().map(|l| l.not()).collect()),
                    UnOp::Neg => {
                        let z = self.const_bv(0);
                        Ok(self.bv_sub(&z, &r).0)
                    }
                    UnOp::Not => Err("logical '!' cannot be used as an integer value".to_string()),
                }
            }
            Expr::Binary { op, lhs, rhs } => match op {
                BinOp::Add => {
                    let a = self.compile_bv(lhs)?;
                    let b = self.compile_bv(rhs)?;
                    Ok(self.bv_add(&a, &b).0)
                }
                BinOp::Sub => {
                    let a = self.compile_bv(lhs)?;
                    let b = self.compile_bv(rhs)?;
                    Ok(self.bv_sub(&a, &b).0)
                }
                BinOp::Mul => {
                    if let Expr::Const(c) = rhs.as_ref() {
                        let a = self.compile_bv(lhs)?;
                        return Ok(self.bv_mul_const(&a, *c).0);
                    }
                    if let Expr::Const(c) = lhs.as_ref() {
                        let b = self.compile_bv(rhs)?;
                        return Ok(self.bv_mul_const(&b, *c).0);
                    }
                    let a = self.compile_bv(lhs)?;
                    let b = self.compile_bv(rhs)?;
                    Ok(self.bv_mul_general(&a, &b)?.0)
                }
                BinOp::BitAnd => {
                    let a = self.compile_bv(lhs)?;
                    let b = self.compile_bv(rhs)?;
                    Ok((0..self.width)
                        .map(|i| self.solver.gate_and(a[i], b[i]))
                        .collect())
                }
                BinOp::BitOr => {
                    let a = self.compile_bv(lhs)?;
                    let b = self.compile_bv(rhs)?;
                    Ok((0..self.width)
                        .map(|i| self.solver.gate_or(a[i], b[i]))
                        .collect())
                }
                BinOp::BitXor => {
                    let a = self.compile_bv(lhs)?;
                    let b = self.compile_bv(rhs)?;
                    Ok((0..self.width)
                        .map(|i| self.solver.gate_xor(a[i], b[i]))
                        .collect())
                }
                BinOp::Shl => {
                    let a = self.compile_bv(lhs)?;
                    let Expr::Const(sh) = rhs.as_ref() else {
                        return Err("shift amount must be a constant".to_string());
                    };
                    let s = (*sh as usize).min(self.width);
                    let mut out = vec![self.lit_false; s];
                    out.extend_from_slice(&a[..self.width - s]);
                    Ok(out)
                }
                BinOp::Shr => {
                    let a = self.compile_bv(lhs)?;
                    let Expr::Const(sh) = rhs.as_ref() else {
                        return Err("shift amount must be a constant".to_string());
                    };
                    let s = (*sh as usize).min(self.width);
                    let fill = if self.signed {
                        a[self.width - 1]
                    } else {
                        self.lit_false
                    };
                    let mut out = a[s..].to_vec();
                    out.resize(self.width, fill);
                    Ok(out)
                }
                _ => Err("comparison or boolean operator used where integer expected".to_string()),
            },
            Expr::Call { name, .. } => {
                Err(format!("predicate '{}()' returns bool, not integer", name))
            }
        }
    }

    fn compile_bool(&mut self, e: &Expr) -> Result<Lit, String> {
        match e {
            Expr::Unary { op: UnOp::Not, rhs } => Ok(self.compile_bool(rhs)?.not()),
            Expr::Binary { op, lhs, rhs } => match op {
                BinOp::And => {
                    let a = self.compile_bool(lhs)?;
                    let b = self.compile_bool(rhs)?;
                    Ok(self.solver.gate_and(a, b))
                }
                BinOp::Or => {
                    let a = self.compile_bool(lhs)?;
                    let b = self.compile_bool(rhs)?;
                    Ok(self.solver.gate_or(a, b))
                }
                BinOp::Implies => {
                    let a = self.compile_bool(lhs)?;
                    let b = self.compile_bool(rhs)?;
                    Ok(self.solver.gate_or(a.not(), b))
                }
                BinOp::Eq => {
                    let a = self.compile_bv(lhs)?;
                    let b = self.compile_bv(rhs)?;
                    Ok(self.bv_eq(&a, &b))
                }
                BinOp::Ne => {
                    let a = self.compile_bv(lhs)?;
                    let b = self.compile_bv(rhs)?;
                    Ok(self.bv_eq(&a, &b).not())
                }
                BinOp::Lt => {
                    let a = self.compile_bv(lhs)?;
                    let b = self.compile_bv(rhs)?;
                    Ok(self.bv_lt(&a, &b))
                }
                BinOp::Gt => {
                    let a = self.compile_bv(lhs)?;
                    let b = self.compile_bv(rhs)?;
                    Ok(self.bv_lt(&b, &a))
                }
                BinOp::Le => {
                    let a = self.compile_bv(lhs)?;
                    let b = self.compile_bv(rhs)?;
                    Ok(self.bv_lt(&b, &a).not())
                }
                BinOp::Ge => {
                    let a = self.compile_bv(lhs)?;
                    let b = self.compile_bv(rhs)?;
                    Ok(self.bv_lt(&a, &b).not())
                }
                _ => Err("arithmetic operator cannot be used directly as boolean".to_string()),
            },
            Expr::Call { name, args } => {
                if args.len() != 2 {
                    return Err(format!("{} expects 2 arguments", name));
                }
                match name.as_str() {
                    "uadd_overflow" => {
                        let a = self.compile_bv(&args[0])?;
                        let b = self.compile_bv(&args[1])?;
                        Ok(self.bv_add(&a, &b).1)
                    }
                    "no_uadd_overflow" => {
                        let a = self.compile_bv(&args[0])?;
                        let b = self.compile_bv(&args[1])?;
                        Ok(self.bv_add(&a, &b).1.not())
                    }
                    "usub_underflow" => {
                        let a = self.compile_bv(&args[0])?;
                        let b = self.compile_bv(&args[1])?;
                        Ok(self.bv_sub(&a, &b).1)
                    }
                    "umul_overflow" => {
                        let ov = if let Expr::Const(c) = &args[1] {
                            let a = self.compile_bv(&args[0])?;
                            self.bv_mul_const(&a, *c).1
                        } else if let Expr::Const(c) = &args[0] {
                            let b = self.compile_bv(&args[1])?;
                            self.bv_mul_const(&b, *c).1
                        } else {
                            let a = self.compile_bv(&args[0])?;
                            let b = self.compile_bv(&args[1])?;
                            self.bv_mul_general(&a, &b)?.1
                        };
                        Ok(ov)
                    }
                    "no_umul_overflow" => {
                        let ov = if let Expr::Const(c) = &args[1] {
                            let a = self.compile_bv(&args[0])?;
                            self.bv_mul_const(&a, *c).1
                        } else if let Expr::Const(c) = &args[0] {
                            let b = self.compile_bv(&args[1])?;
                            self.bv_mul_const(&b, *c).1
                        } else {
                            let a = self.compile_bv(&args[0])?;
                            let b = self.compile_bv(&args[1])?;
                            self.bv_mul_general(&a, &b)?.1
                        };
                        Ok(ov.not())
                    }
                    _ => Err(format!("unknown predicate '{}'", name)),
                }
            }
            _ => Err("expected boolean predicate (comparison or logical expression)".to_string()),
        }
    }
}

/// Proves whether `assumptions => assertion` holds across all modular inputs of `width` bits.
pub fn check_bitvector(
    width: u32,
    signed: bool,
    assumptions: &[String],
    assertion: &str,
) -> Result<BvCheckResult, String> {
    if !matches!(width, 8 | 16 | 32 | 64) {
        return Err(format!("width must be 8, 16, 32, or 64 (got {})", width));
    }
    #[cfg(not(target_arch = "wasm32"))]
    let start = Instant::now();
    let mut comp = BvCompiler::new(width, signed);

    for raw in assumptions {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        let expr = parse_expr(trimmed)?;
        let lit = comp.compile_bool(&expr)?;
        comp.solver.add_unit(lit);
    }

    let assert_expr = parse_expr(assertion)?;
    let assert_lit = comp.compile_bool(&assert_expr)?;
    // Search for counterexample: Assumptions AND NOT(Assertion)
    comp.solver.add_unit(assert_lit.not());

    let res = comp.solver.solve(200_000);
    #[cfg(not(target_arch = "wasm32"))]
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    #[cfg(target_arch = "wasm32")]
    let elapsed_ms = 0.0;
    let stats = comp.solver.stats();

    match res {
        SolveResult::Unsat => Ok(BvCheckResult {
            verdict: "VERIFIED".to_string(),
            width,
            signed,
            assumptions: assumptions.to_vec(),
            assertion: assertion.to_string(),
            assignment: BTreeMap::new(),
            sat_vars: stats.vars,
            sat_clauses: stats.clauses,
            conflicts: stats.conflicts,
            elapsed_ms,
            explanation: format!(
                "UNSAT: mathematically verified across all 2^{} combinations ({} vars, {} clauses, {:.2} ms).",
                width as usize * comp.vars.len().max(1),
                stats.vars,
                stats.clauses,
                elapsed_ms
            ),
        }),
        SolveResult::Sat(model) => {
            let mut assignment = BTreeMap::new();
            for (name, bits) in &comp.vars {
                let mut val = 0u64;
                for (i, lit) in bits.iter().enumerate() {
                    let b = model[lit.var()];
                    let bit = if lit.is_neg() { !b } else { b };
                    if bit {
                        val |= 1u64 << i;
                    }
                }
                assignment.insert(name.clone(), val);
            }
            let pairs: Vec<String> = assignment
                .iter()
                .map(|(k, v)| format!("{}={} (0x{:x})", k, v, v))
                .collect();
            Ok(BvCheckResult {
                verdict: "COUNTEREXAMPLE".to_string(),
                width,
                signed,
                assumptions: assumptions.to_vec(),
                assertion: assertion.to_string(),
                assignment,
                sat_vars: stats.vars,
                sat_clauses: stats.clauses,
                conflicts: stats.conflicts,
                elapsed_ms,
                explanation: format!(
                    "SAT counterexample found in {:.2} ms ({} vars, {} clauses): {}",
                    elapsed_ms,
                    stats.vars,
                    stats.clauses,
                    pairs.join(", ")
                ),
            })
        }
        SolveResult::Unknown => Ok(BvCheckResult {
            verdict: "UNKNOWN".to_string(),
            width,
            signed,
            assumptions: assumptions.to_vec(),
            assertion: assertion.to_string(),
            assignment: BTreeMap::new(),
            sat_vars: stats.vars,
            sat_clauses: stats.clauses,
            conflicts: stats.conflicts,
            elapsed_ms,
            explanation: format!(
                "Conflict budget reached after {:.2} ms ({} conflicts).",
                elapsed_ms, stats.conflicts
            ),
        }),
    }
}

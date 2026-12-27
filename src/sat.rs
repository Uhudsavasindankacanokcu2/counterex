//! Clean-room Conflict-Driven Clause Learning (CDCL) SAT solver.
//!
//! Features:
//! - 2-watched literal Boolean Constraint Propagation (BCP)
//! - 1-UIP conflict analysis with non-chronological backjumping
//! - VSIDS-lite activity heuristic with geometric decay
//! - Phase saving and Luby restarts
//! - Zero external crates

/// Literal encoded as `var * 2 + (neg ? 1 : 0)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Lit(pub u32);

impl Lit {
    #[inline]
    pub fn pos(var: u32) -> Self {
        Lit(var << 1)
    }

    #[inline]
    pub fn neg(var: u32) -> Self {
        Lit((var << 1) | 1)
    }

    #[inline]
    pub fn var(self) -> usize {
        (self.0 >> 1) as usize
    }

    #[inline]
    pub fn is_neg(self) -> bool {
        (self.0 & 1) == 1
    }

    #[inline]
    #[allow(clippy::should_implement_trait)]
    pub fn not(self) -> Self {
        Lit(self.0 ^ 1)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SolveResult {
    Sat(Vec<bool>),
    Unsat,
    Unknown,
}

#[derive(Debug, Clone)]
pub struct SolverStats {
    pub vars: usize,
    pub clauses: usize,
    pub conflicts: u64,
    pub decisions: u64,
    pub propagations: u64,
}

#[derive(Debug, Clone)]
struct Clause {
    lits: Vec<Lit>,
}

pub struct CdclSolver {
    num_vars: usize,
    clauses: Vec<Clause>,
    watches: Vec<Vec<usize>>, // indexed by lit.0
    assigns: Vec<i8>,         // 0 = undef, 1 = true, -1 = false
    phase: Vec<bool>,         // phase saving
    level: Vec<u32>,
    reason: Vec<Option<usize>>,
    trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    qhead: usize,
    activity: Vec<f64>,
    var_inc: f64,
    unsat: bool,
    pub conflicts: u64,
    pub decisions: u64,
    pub propagations: u64,
}

impl Default for CdclSolver {
    fn default() -> Self {
        Self::new()
    }
}

impl CdclSolver {
    pub fn new() -> Self {
        Self {
            num_vars: 0,
            clauses: Vec::new(),
            watches: Vec::new(),
            assigns: Vec::new(),
            phase: Vec::new(),
            level: Vec::new(),
            reason: Vec::new(),
            trail: Vec::new(),
            trail_lim: Vec::new(),
            qhead: 0,
            activity: Vec::new(),
            var_inc: 1.0,
            unsat: false,
            conflicts: 0,
            decisions: 0,
            propagations: 0,
        }
    }

    pub fn new_var(&mut self) -> Lit {
        let v = self.num_vars as u32;
        self.num_vars += 1;
        self.watches.push(Vec::new());
        self.watches.push(Vec::new());
        self.assigns.push(0);
        self.phase.push(false);
        self.level.push(0);
        self.reason.push(None);
        self.activity.push(0.0);
        Lit::pos(v)
    }

    pub fn stats(&self) -> SolverStats {
        SolverStats {
            vars: self.num_vars,
            clauses: self.clauses.len(),
            conflicts: self.conflicts,
            decisions: self.decisions,
            propagations: self.propagations,
        }
    }

    #[inline]
    fn lit_val(&self, l: Lit) -> i8 {
        let v = self.assigns[l.var()];
        if l.is_neg() {
            -v
        } else {
            v
        }
    }

    #[inline]
    fn current_level(&self) -> u32 {
        self.trail_lim.len() as u32
    }

    pub fn add_clause(&mut self, mut lits: Vec<Lit>) {
        if self.unsat {
            return;
        }
        // Remove duplicates and check tautologies.
        lits.sort_unstable_by_key(|l| l.0);
        lits.dedup();
        let mut i = 0;
        while i + 1 < lits.len() {
            if lits[i] == lits[i + 1].not() {
                return; // tautology
            }
            i += 1;
        }
        // Simplify against level-0 assignments.
        let mut filtered = Vec::with_capacity(lits.len());
        for l in lits {
            match self.lit_val(l) {
                1 => return, // already satisfied at root
                -1 => continue,
                _ => filtered.push(l),
            }
        }
        if filtered.is_empty() {
            self.unsat = true;
            return;
        }
        if filtered.len() == 1 {
            if !self.enqueue(filtered[0], None) {
                self.unsat = true;
            }
            return;
        }
        let cid = self.clauses.len();
        let w0 = filtered[0].not().0 as usize;
        let w1 = filtered[1].not().0 as usize;
        self.clauses.push(Clause { lits: filtered });
        self.watches[w0].push(cid);
        self.watches[w1].push(cid);
    }

    pub fn add_unit(&mut self, a: Lit) {
        self.add_clause(vec![a]);
    }

    pub fn add_binary(&mut self, a: Lit, b: Lit) {
        self.add_clause(vec![a, b]);
    }

    pub fn add_ternary(&mut self, a: Lit, b: Lit, c: Lit) {
        self.add_clause(vec![a, b, c]);
    }

    /// Tseitin gate: out == (a & b)
    pub fn gate_and(&mut self, a: Lit, b: Lit) -> Lit {
        let out = self.new_var();
        self.add_binary(out.not(), a);
        self.add_binary(out.not(), b);
        self.add_ternary(a.not(), b.not(), out);
        out
    }

    /// Tseitin gate: out == (a | b)
    pub fn gate_or(&mut self, a: Lit, b: Lit) -> Lit {
        let out = self.new_var();
        self.add_binary(a.not(), out);
        self.add_binary(b.not(), out);
        self.add_ternary(a, b, out.not());
        out
    }

    /// Tseitin gate: out == (a ^ b)
    pub fn gate_xor(&mut self, a: Lit, b: Lit) -> Lit {
        let out = self.new_var();
        self.add_ternary(a.not(), b.not(), out.not());
        self.add_ternary(a, b, out.not());
        self.add_ternary(a.not(), b, out);
        self.add_ternary(a, b.not(), out);
        out
    }

    /// Tseitin gate: out == (a == b)
    pub fn gate_eq(&mut self, a: Lit, b: Lit) -> Lit {
        self.gate_xor(a, b).not()
    }

    /// Tseitin mux: out == (cond ? t : f)
    pub fn gate_ite(&mut self, cond: Lit, t: Lit, f: Lit) -> Lit {
        let out = self.new_var();
        self.add_ternary(cond.not(), t.not(), out);
        self.add_ternary(cond.not(), t, out.not());
        self.add_ternary(cond, f.not(), out);
        self.add_ternary(cond, f, out.not());
        out
    }

    /// Half adder: (sum, carry)
    pub fn gate_half_add(&mut self, a: Lit, b: Lit) -> (Lit, Lit) {
        (self.gate_xor(a, b), self.gate_and(a, b))
    }

    /// Full adder: (sum, carry_out)
    pub fn gate_full_add(&mut self, a: Lit, b: Lit, cin: Lit) -> (Lit, Lit) {
        let axb = self.gate_xor(a, b);
        let sum = self.gate_xor(axb, cin);
        let c1 = self.gate_and(a, b);
        let c2 = self.gate_and(axb, cin);
        let cout = self.gate_or(c1, c2);
        (sum, cout)
    }

    fn enqueue(&mut self, l: Lit, reason: Option<usize>) -> bool {
        let cur = self.lit_val(l);
        if cur != 0 {
            return cur == 1;
        }
        let v = l.var();
        self.assigns[v] = if l.is_neg() { -1 } else { 1 };
        self.phase[v] = !l.is_neg();
        self.level[v] = self.current_level();
        self.reason[v] = reason;
        self.trail.push(l);
        true
    }

    fn propagate(&mut self) -> Option<usize> {
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            self.propagations += 1;

            let w_idx = p.0 as usize;
            let mut i = 0;
            while i < self.watches[w_idx].len() {
                let cid = self.watches[w_idx][i];
                let false_lit = p.not();

                // Ensure false_lit is at lits[1].
                if self.clauses[cid].lits[0] == false_lit {
                    self.clauses[cid].lits.swap(0, 1);
                }
                let first = self.clauses[cid].lits[0];
                if self.lit_val(first) == 1 {
                    i += 1;
                    continue;
                }

                // Look for a replacement watch among lits[2..].
                let mut found_idx = None;
                for k in 2..self.clauses[cid].lits.len() {
                    if self.lit_val(self.clauses[cid].lits[k]) != -1 {
                        found_idx = Some(k);
                        break;
                    }
                }
                if let Some(k) = found_idx {
                    self.clauses[cid].lits.swap(1, k);
                    let new_watch = self.clauses[cid].lits[1].not().0 as usize;
                    self.watches[w_idx].swap_remove(i);
                    self.watches[new_watch].push(cid);
                    continue;
                }

                // No replacement watch: clause is unit or conflicting.
                if self.lit_val(first) == -1 {
                    return Some(cid);
                } else {
                    self.enqueue(first, Some(cid));
                    i += 1;
                }
            }
        }
        None
    }

    fn bump_var(&mut self, v: usize) {
        self.activity[v] += self.var_inc;
        if self.activity[v] > 1e100 {
            for a in &mut self.activity {
                *a *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
    }

    fn decay_activity(&mut self) {
        self.var_inc /= 0.95;
    }

    fn backtrack(&mut self, target_level: u32) {
        while self.current_level() > target_level {
            let lim = self.trail_lim.pop().unwrap();
            while self.trail.len() > lim {
                let l = self.trail.pop().unwrap();
                let v = l.var();
                self.assigns[v] = 0;
                self.reason[v] = None;
                self.level[v] = 0;
            }
        }
        self.qhead = self.trail.len();
    }

    /// 1-UIP conflict analysis returning (learned_clause, backtrack_level).
    fn analyze(&mut self, mut confl_cid: usize) -> (Vec<Lit>, u32) {
        let cur_lvl = self.current_level();
        let mut seen = vec![false; self.num_vars];
        let mut learned = vec![Lit(0)]; // slot 0 reserved for asserting literal
        let mut path_c = 0usize;
        let mut p: Option<Lit> = None;
        let mut trail_idx = self.trail.len();

        loop {
            let lits = self.clauses[confl_cid].lits.clone();
            let start = if p.is_some() { 1 } else { 0 };
            for &q in &lits[start..] {
                let v = q.var();
                if !seen[v] && self.level[v] > 0 {
                    seen[v] = true;
                    self.bump_var(v);
                    if self.level[v] == cur_lvl {
                        path_c += 1;
                    } else {
                        learned.push(q);
                    }
                }
            }

            // Pick next seen literal on trail.
            let next_lit = loop {
                trail_idx -= 1;
                let l = self.trail[trail_idx];
                if seen[l.var()] {
                    break l;
                }
            };
            p = Some(next_lit);
            let pv = next_lit.var();
            seen[pv] = false;
            path_c -= 1;
            if path_c == 0 {
                break;
            }
            confl_cid = self.reason[pv].expect("non-decision literal must have reason");
        }

        let uip = p.unwrap().not();
        learned[0] = uip;

        // Find backtrack level (highest level among learned[1..]).
        let mut bt_level = 0u32;
        if learned.len() > 1 {
            let mut max_i = 1usize;
            for (i, lit) in learned.iter().enumerate().skip(1) {
                let lv = self.level[lit.var()];
                if lv > bt_level {
                    bt_level = lv;
                    max_i = i;
                }
            }
            learned.swap(1, max_i);
        }
        self.decay_activity();
        (learned, bt_level)
    }

    fn pick_branch_lit(&self) -> Option<Lit> {
        let mut best_var: Option<usize> = None;
        let mut best_act = -1.0f64;
        for v in 0..self.num_vars {
            if self.assigns[v] == 0 && self.activity[v] > best_act {
                best_act = self.activity[v];
                best_var = Some(v);
            }
        }
        best_var.map(|v| {
            if self.phase[v] {
                Lit::pos(v as u32)
            } else {
                Lit::neg(v as u32)
            }
        })
    }

    pub fn solve(&mut self, max_conflicts: u64) -> SolveResult {
        if self.unsat {
            return SolveResult::Unsat;
        }
        let mut restart_limit = 100u64;
        let mut luby_idx = 1u32;
        let mut confl_since_restart = 0u64;

        loop {
            if let Some(confl) = self.propagate() {
                self.conflicts += 1;
                confl_since_restart += 1;
                if self.current_level() == 0 {
                    self.unsat = true;
                    return SolveResult::Unsat;
                }
                if self.conflicts > max_conflicts {
                    return SolveResult::Unknown;
                }
                let (learned, bt_level) = self.analyze(confl);
                self.backtrack(bt_level);
                if learned.len() == 1 {
                    self.enqueue(learned[0], None);
                } else {
                    let cid = self.clauses.len();
                    let w0 = learned[0].not().0 as usize;
                    let w1 = learned[1].not().0 as usize;
                    let asserting = learned[0];
                    self.clauses.push(Clause { lits: learned });
                    self.watches[w0].push(cid);
                    self.watches[w1].push(cid);
                    self.enqueue(asserting, Some(cid));
                }
            } else {
                if confl_since_restart >= restart_limit {
                    self.backtrack(0);
                    confl_since_restart = 0;
                    luby_idx += 1;
                    restart_limit = 100 * luby(luby_idx);
                    continue;
                }
                let Some(branch) = self.pick_branch_lit() else {
                    let model = self.assigns.iter().map(|&a| a == 1).collect();
                    return SolveResult::Sat(model);
                };
                self.decisions += 1;
                self.trail_lim.push(self.trail.len());
                self.enqueue(branch, None);
            }
        }
    }
}

fn luby(mut i: u32) -> u64 {
    let mut size = 1u32;
    let mut seq = 0u32;
    while size < i + 1 {
        seq += 1;
        size = 2 * size + 1;
    }
    while size - 1 != i {
        size = (size - 1) >> 1;
        seq -= 1;
        i %= size;
    }
    1u64 << seq
}

//! Eight real-world concurrency, security, and integer-overflow templates baked into counterex.

#[derive(Debug, Clone)]
pub struct BuiltinTemplate {
    pub id: &'static str,
    pub category: &'static str,
    pub summary: &'static str,
    pub spec: &'static str,
    pub fixed_spec: &'static str,
}

pub fn all_templates() -> &'static [BuiltinTemplate] {
    TEMPLATES
}

pub fn find_template(id: &str) -> Option<&'static BuiltinTemplate> {
    TEMPLATES
        .iter()
        .find(|t| t.id.eq_ignore_ascii_case(id.trim()))
}

const TEMPLATES: &[BuiltinTemplate] = &[
    BuiltinTemplate {
        id: "double-spend-toctou",
        category: "concurrency",
        summary: "Parallel wallet withdrawals reading balance before writing allow a 4-step double spend",
        spec: r#"model double_spend_toctou {
  var balance: 0..200 = 100
  var paid_a: 0..200 = 0
  var paid_b: 0..200 = 0
  var pc_a: 0..2 = 0
  var pc_b: 0..2 = 0
  var reg_a: 0..200 = 0
  var reg_b: 0..200 = 0

  action a_read actor worker_a when pc_a == 0 && balance >= 80 {
    reg_a = balance;
    pc_a = 1;
  }
  action a_write actor worker_a when pc_a == 1 {
    balance = reg_a - 80;
    paid_a = 80;
    pc_a = 2;
  }
  action b_read actor worker_b when pc_b == 0 && balance >= 80 {
    reg_b = balance;
    pc_b = 1;
  }
  action b_write actor worker_b when pc_b == 1 {
    balance = reg_b - 80;
    paid_b = 80;
    pc_b = 2;
  }

  terminal when pc_a == 2 || pc_b == 2
  invariant conservation: balance + paid_a + paid_b == 100
}"#,
        fixed_spec: r#"model double_spend_atomic_cas {
  var balance: 0..200 = 100
  var paid_a: 0..200 = 0
  var paid_b: 0..200 = 0
  var done_a: bool = 0
  var done_b: bool = 0

  action a_debit actor worker_a when done_a == 0 && balance >= 80 {
    balance = balance - 80;
    paid_a = 80;
    done_a = 1;
  }
  action a_reject actor worker_a when done_a == 0 && balance < 80 {
    done_a = 1;
  }
  action b_debit actor worker_b when done_b == 0 && balance >= 80 {
    balance = balance - 80;
    paid_b = 80;
    done_b = 1;
  }
  action b_reject actor worker_b when done_b == 0 && balance < 80 {
    done_b = 1;
  }

  terminal when done_a == 1 && done_b == 1
  invariant conservation: balance + paid_a + paid_b == 100
}"#,
    },
    BuiltinTemplate {
        id: "oauth-refresh-race",
        category: "auth",
        summary: "Concurrent OAuth refresh token rotation and user logout revocation leaves a fresh token alive after logout",
        spec: r#"model oauth_refresh_race {
  var session_revoked: bool = 0
  var token_v1_valid: bool = 1
  var token_v2_valid: bool = 0
  var refresh_checked: bool = 0

  action refresh_read actor client when refresh_checked == 0 && token_v1_valid == 1 {
    refresh_checked = 1;
  }
  action logout_revoke actor user when session_revoked == 0 {
    session_revoked = 1;
    token_v1_valid = 0;
  }
  action refresh_issue actor client when refresh_checked == 1 && token_v2_valid == 0 {
    token_v1_valid = 0;
    token_v2_valid = 1;
  }

  terminal when session_revoked == 1 && token_v2_valid == 0
  invariant no_token_after_logout: session_revoked == 1 => (token_v1_valid == 0 && token_v2_valid == 0)
}"#,
        fixed_spec: r#"model oauth_refresh_atomic {
  var session_revoked: bool = 0
  var token_v1_valid: bool = 1
  var token_v2_valid: bool = 0

  action refresh_atomic actor client when session_revoked == 0 && token_v1_valid == 1 {
    token_v1_valid = 0;
    token_v2_valid = 1;
  }
  action logout_revoke actor user when session_revoked == 0 {
    session_revoked = 1;
    token_v1_valid = 0;
    token_v2_valid = 0;
  }

  terminal when session_revoked == 1
  invariant no_token_after_logout: session_revoked == 1 => (token_v1_valid == 0 && token_v2_valid == 0)
}"#,
    },
    BuiltinTemplate {
        id: "fencing-token-lock",
        category: "distributed",
        summary: "Paused lock holder writes stale data after lease expiry when storage skips fencing token monotonicity",
        spec: r#"model fencing_token_missing {
  var lease_owner: 0..2 = 0
  var fence_gen: 0..3 = 0
  var a_has_lease: bool = 0
  var a_token: 0..3 = 0
  var b_wrote: bool = 0
  var corrupted: bool = 0

  action a_acquire actor node_a when lease_owner == 0 && fence_gen == 0 {
    lease_owner = 1;
    fence_gen = 1;
    a_has_lease = 1;
    a_token = 1;
  }
  action lease_expire actor clock when lease_owner == 1 {
    lease_owner = 0;
  }
  action b_acquire_and_write actor node_b when lease_owner == 0 && fence_gen == 1 {
    lease_owner = 2;
    fence_gen = 2;
    b_wrote = 1;
  }
  action a_resumes_stale_write actor node_a when a_has_lease == 1 && b_wrote == 1 && corrupted == 0 {
    corrupted = 1;
  }

  terminal when b_wrote == 1
  invariant no_split_brain_write: corrupted == 0
}"#,
        fixed_spec: r#"model fencing_token_enforced {
  var lease_owner: 0..2 = 0
  var fence_gen: 0..3 = 0
  var storage_max_token: 0..3 = 0
  var a_token: 0..3 = 0
  var b_wrote: bool = 0
  var corrupted: bool = 0

  action a_acquire actor node_a when lease_owner == 0 && fence_gen == 0 {
    lease_owner = 1;
    fence_gen = 1;
    a_token = 1;
  }
  action lease_expire actor clock when lease_owner == 1 {
    lease_owner = 0;
  }
  action b_acquire_and_write actor node_b when lease_owner == 0 && fence_gen == 1 {
    lease_owner = 2;
    fence_gen = 2;
    storage_max_token = 2;
    b_wrote = 1;
  }
  action a_write_checked actor node_a when a_token > 0 && a_token >= storage_max_token && b_wrote == 1 {
    corrupted = 1;
  }

  terminal when b_wrote == 1
  invariant no_split_brain_write: corrupted == 0
}"#,
    },
    BuiltinTemplate {
        id: "ab-ba-deadlock",
        category: "concurrency",
        summary: "Two threads acquiring mutex A and mutex B in opposite orders deadlock in 2 steps",
        spec: r#"model ab_ba_deadlock {
  var lock_a: 0..2 = 0
  var lock_b: 0..2 = 0
  var t1: 0..3 = 0
  var t2: 0..3 = 0

  action t1_lock_a actor thread_1 when t1 == 0 && lock_a == 0 {
    lock_a = 1;
    t1 = 1;
  }
  action t1_lock_b actor thread_1 when t1 == 1 && lock_b == 0 {
    lock_b = 1;
    t1 = 2;
  }
  action t1_release actor thread_1 when t1 == 2 {
    lock_a = 0;
    lock_b = 0;
    t1 = 3;
  }
  action t2_lock_b actor thread_2 when t2 == 0 && lock_b == 0 {
    lock_b = 2;
    t2 = 1;
  }
  action t2_lock_a actor thread_2 when t2 == 1 && lock_a == 0 {
    lock_a = 2;
    t2 = 2;
  }
  action t2_release actor thread_2 when t2 == 2 {
    lock_a = 0;
    lock_b = 0;
    t2 = 3;
  }

  terminal when t1 == 3 && t2 == 3
  invariant mutual_exclusion: !(t1 == 2 && t2 == 2)
}"#,
        fixed_spec: r#"model ordered_locks_safe {
  var lock_a: 0..2 = 0
  var lock_b: 0..2 = 0
  var t1: 0..3 = 0
  var t2: 0..3 = 0

  action t1_lock_a actor thread_1 when t1 == 0 && lock_a == 0 {
    lock_a = 1;
    t1 = 1;
  }
  action t1_lock_b actor thread_1 when t1 == 1 && lock_b == 0 {
    lock_b = 1;
    t1 = 2;
  }
  action t1_release actor thread_1 when t1 == 2 {
    lock_a = 0;
    lock_b = 0;
    t1 = 3;
  }
  action t2_lock_a actor thread_2 when t2 == 0 && lock_a == 0 {
    lock_a = 2;
    t2 = 1;
  }
  action t2_lock_b actor thread_2 when t2 == 1 && lock_b == 0 {
    lock_b = 2;
    t2 = 2;
  }
  action t2_release actor thread_2 when t2 == 2 {
    lock_a = 0;
    lock_b = 0;
    t2 = 3;
  }

  terminal when t1 == 3 && t2 == 3
  invariant mutual_exclusion: !(t1 == 2 && t2 == 2)
}"#,
    },
    BuiltinTemplate {
        id: "two-phase-commit",
        category: "distributed",
        summary: "Coordinator crash after participant prepares leaves transaction blocked without timeout abort",
        spec: r#"model two_phase_commit_blocking {
  var coord: 0..3 = 0
  var part: 0..3 = 0

  action prepare actor participant when coord == 0 && part == 0 {
    part = 1;
  }
  action coord_crash actor coordinator when coord == 0 && part == 1 {
    coord = 3;
  }
  action coord_commit actor coordinator when coord == 0 && part == 1 {
    coord = 1;
  }
  action part_commit actor participant when coord == 1 && part == 1 {
    part = 2;
  }

  terminal when part == 2
  invariant consistent_commit: part == 2 => coord == 1
}"#,
        fixed_spec: r#"model two_phase_commit_recoverable {
  var coord: 0..3 = 0
  var part: 0..3 = 0

  action prepare actor participant when coord == 0 && part == 0 {
    part = 1;
  }
  action coord_commit actor coordinator when coord == 0 && part == 1 {
    coord = 1;
  }
  action coord_abort actor coordinator when coord == 0 && part == 1 {
    coord = 2;
  }
  action part_commit actor participant when coord == 1 && part == 1 {
    part = 2;
  }
  action part_abort actor participant when coord == 2 && part == 1 {
    part = 3;
  }

  terminal when part == 2 || part == 3
  invariant consistent_commit: part == 2 => coord == 1
}"#,
    },
    BuiltinTemplate {
        id: "u64-dma-wrap",
        category: "memory-safety",
        summary: "Unchecked offset + len <= buf_len wraps past 32-bit/64-bit MAX while bypassing bounds check",
        spec: r#"model u8_ring_wrap_bug {
  var offset: 0..255 = 250
  var len: 0..255 = 16
  var wrapped_sum: 0..255 = 0
  var checked: bool = 0
  var oob_read: bool = 0

  action naive_check actor kernel when checked == 0 {
    wrapped_sum = (offset + len) % 256;
    checked = 1;
  }
  action copy_out actor kernel when checked == 1 && wrapped_sum <= 64 && oob_read == 0 {
    oob_read = 1;
  }

  terminal when checked == 1 && oob_read == 0
  invariant no_oob_read: oob_read == 0
}"#,
        fixed_spec: r#"model u8_ring_checked_safe {
  var offset: 0..255 = 250
  var len: 0..255 = 16
  var checked: bool = 0
  var oob_read: bool = 0

  action safe_check actor kernel when checked == 0 {
    checked = 1;
  }
  action copy_out actor kernel when checked == 1 && offset <= 64 && len <= 64 - offset {
    oob_read = 1;
  }

  terminal when checked == 1 && oob_read == 0
  invariant no_oob_read: oob_read == 0
}"#,
    },
    BuiltinTemplate {
        id: "sliding-window-burst",
        category: "security",
        summary: "Fixed-window rate limiter resets counter at epoch boundary allowing 2x burst across boundary",
        spec: r#"model fixed_window_burst {
  var epoch: 0..1 = 0
  var win_count: 0..10 = 0
  var total_recent: 0..10 = 0

  action req_epoch0 actor client when epoch == 0 && win_count < 3 {
    win_count = win_count + 1;
    total_recent = total_recent + 1;
  }
  action tick_epoch actor clock when epoch == 0 && win_count == 3 {
    epoch = 1;
    win_count = 0;
  }
  action req_epoch1 actor client when epoch == 1 && win_count < 3 {
    win_count = win_count + 1;
    total_recent = total_recent + 1;
  }

  terminal when epoch == 1 && win_count == 3
  invariant burst_cap: total_recent <= 3
}"#,
        fixed_spec: r#"model token_bucket_capped {
  var tokens: 0..3 = 3
  var total_recent: 0..10 = 0

  action allow_req actor client when tokens > 0 {
    tokens = tokens - 1;
    total_recent = total_recent + 1;
  }

  terminal when tokens == 0
  invariant burst_cap: total_recent <= 3
}"#,
    },
    BuiltinTemplate {
        id: "webhook-idempotency",
        category: "payments",
        summary: "Duplicate payment webhook delivery credits ledger twice when idempotency key is not recorded",
        spec: r#"model webhook_duplicate_credit {
  var credits: 0..200 = 0
  var deliveries: 0..2 = 0

  action deliver_webhook actor gateway when deliveries < 2 {
    credits = credits + 50;
    deliveries = deliveries + 1;
  }

  terminal when deliveries == 2
  invariant exactly_once_credit: credits <= 50
}"#,
        fixed_spec: r#"model webhook_idempotent_ledger {
  var credits: 0..200 = 0
  var deliveries: 0..2 = 0
  var seen_key: bool = 0

  action deliver_first actor gateway when deliveries < 2 && seen_key == 0 {
    credits = credits + 50;
    seen_key = 1;
    deliveries = deliveries + 1;
  }
  action deliver_dedup actor gateway when deliveries < 2 && seen_key == 1 {
    deliveries = deliveries + 1;
  }

  terminal when deliveries == 2
  invariant exactly_once_credit: credits <= 50
}"#,
    },
];

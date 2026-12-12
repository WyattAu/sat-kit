//! Deterministic instruction-count gate for the RUP checker.
//!
//! Audit 2026-12-09 wave 2: tests/drat_perf.rs asserted a wall-clock
//! throughput band (>1000 clauses/sec), which measured machine load
//! (950-1113 clauses/sec on the same binary), not the checker. This
//! bench replays the same PHP(8,7) DRAT certificate through
//! `RupChecker::check_and_add` under Callgrind: instruction counts are
//! load-independent, so the budget below only trips on a real
//! algorithmic regression.
//!
//! Measured 92_323_981_438 Ir on the reference run (2026-12-11); the
//! hard limit is +10% headroom. Update both numbers together when an
//! intentional optimization lands.

use std::hint::black_box;

use iai_callgrind::{
    library_benchmark, library_benchmark_group, main, Callgrind, EventKind, LibraryBenchmarkConfig,
};
use sat_kit::rup::RupChecker;
use sat_kit::{Answer, Solver};

/// Instruction budget: measured 92_323_981_438 Ir + 10% headroom.
const RUP_IR_BUDGET: u64 = 101_556_379_582;

/// PHP(8,7) formula + its DRAT certificate, checked by a fresh
/// `RupChecker` preloaded with the formula clauses. Built exactly like
/// tests/drat_perf.rs builds it.
fn php87_case() -> (RupChecker, Vec<Vec<i32>>) {
    let pigeons = 8u32;
    let holes = 7u32;
    let var = |p: u32, h: u32| ((p - 1) * holes + h) as i32;
    let mut ph: Vec<Vec<i32>> = Vec::new();
    for p in 1..=pigeons {
        ph.push((1..=holes).map(|h| var(p, h)).collect());
    }
    for h in 1..=holes {
        for p1 in 1..=pigeons {
            for p2 in (p1 + 1)..=pigeons {
                ph.push(vec![-var(p1, h), -var(p2, h)]);
            }
        }
    }
    let mut s = Solver::new((pigeons * holes) as usize);
    for c in &ph {
        s.add_clause(c.clone());
    }
    assert_eq!(s.solve(), Answer::Unsat);

    let mut chk = RupChecker::new((pigeons * holes) as usize);
    for c in &ph {
        chk.add(c.clone());
    }
    let cert: Vec<Vec<i32>> = s
        .drat
        .lines()
        .map(|line| {
            let mut lits: Vec<i32> = line
                .split_whitespace()
                .filter_map(|t| t.parse().ok())
                .collect();
            assert_eq!(lits.last(), Some(&0));
            lits.pop();
            lits
        })
        .collect();
    (chk, cert)
}

// Validation loop only: the fixture (formula build, solve, certificate
// parse) is constructed once at bench-definition time and handed to the
// measured function, so it runs outside the measured region.
#[library_benchmark]
#[benches::fixed(php87_case())]
fn bench_rup_php87(case: (RupChecker, Vec<Vec<i32>>)) -> usize {
    let (mut chk, cert) = case;
    let mut validated = 0usize;
    for lits in cert {
        assert!(
            chk.check_and_add(black_box(lits)),
            "certificate clause failed RUP"
        );
        validated += 1;
    }
    black_box(validated)
}

library_benchmark_group!(
    name = bench_rup;
    benchmarks = bench_rup_php87
);
main!(
    config = LibraryBenchmarkConfig::default()
        .tool(Callgrind::default().hard_limits([(EventKind::Ir, RUP_IR_BUDGET)]));
    library_benchmark_groups = bench_rup
);

# sat-kit

A CDCL (Conflict-Driven Clause Learning) SAT solver in Rust.

Part of the [WyattAu](https://github.com/WyattAu) `-kit` leaf family.

## Scope (M0)

- DIMACS parsing
- Two-watched-literal unit propagation
- 1UIP clause learning
- VSIDS-style activity heuristic
- Geometric restarts

Correctness is held to brute-force agreement on a random 3-SAT corpus plus
known encodings (pigeonhole, cardinality-limited colorings). Literals follow
the DIMACS convention: `1..=n` positive, `-n..=-1` negative.

## Example

```rust
use sat_kit::Solver;

let mut solver = Solver::new();
solver.add_clause(&[1, 2]);
solver.add_clause(&[-1, 3]);
let model = solver.solve().unwrap(); // Ok(model) for satisfiable input
```

## Status

M0. DRAT certificate emission lands in M1. API may evolve before 1.0.

License: MIT OR Apache-2.0.

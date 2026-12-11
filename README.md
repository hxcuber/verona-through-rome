Verona through Rome
---
A continuation of my final year project from Imperial, 25-26: an alternative Lean4 formalisation of a Verona's region-based memory model.

Changes from the report are logged in [CHANGELOG.md](CHANGELOG.md).

Layout
---
- `lean/gc/` - the Lean code.
  - `Gc/Model/` - the runtime model (`Types`, `Helpers`), the `ValidConfig` invariants (`Validity`), operations in `Mutation/`, and their preservation proofs in `Preservation/`.
  - `Gc/Reachability/Reachable/` - reachability semantics and theorems, shared proofs in `Lemmas/`.
- `writeup/` - the new write-up (`main.tex`) and human-readable preservation proofs (`notes/preservation.tex`) (massive WIP).
- `report.pdf`, `slides.pdf` - the original FYP report and slides.

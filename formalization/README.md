# Lean formalization of the resonant corner-layer results

This project contains 12 principal and 29 supporting results from the frozen 59-page paper. See [THEOREMS.tsv](THEOREMS.tsv) for each exact theorem declaration and source correspondence; the assumptions, conclusions and canonical types of the independent R2 statement review are unchanged.

- `Challenge.lean`, `SupportChallenge.lean` and `Standalone/`: frozen comparison statements (intentional proof placeholders for protected comparison).
- `Solution.lean`, `Support.lean`, `Resonant/`: actual proof terms, independent of the open comparison statements.
- `comparators/`, `metadata/` and `Verification/`: split official CI targets, covering all 41 results without repeated oversized aggregate exports.
- [PROVENANCE.md](PROVENANCE.md): code and paper license scope and upstream attribution.

Local Lean, Con-Ron and NanoDa checks accepted all 41 results. The protected comparison and hosted CI status are tracked separately by the root README badge. Only the three standard axioms `propext`, `Quot.sound` and `Classical.choice` occur in the verified proof dependencies.

Pinned toolchain: Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

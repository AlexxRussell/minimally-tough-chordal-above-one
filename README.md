# No noncomplete chordal graph is minimally t-tough for t > 1

**Author:** Alexander J. D. Russell ([ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460))  
**Date:** 30 December 2026  
**GitHub Release:** [v1.0.0](https://github.com/AlexxRussell/minimally-tough-chordal-above-one/releases/tag/v1.0.0)  
**Zenodo DOI:** [`10.5281/zenodo.25807417`](https://doi.org/10.5281/zenodo.25807417)

## Summary

Complete self-contained proof and stock Lean `v4.37.1` `module`-mode (`Std`-only, zero Mathlib dependency) formalization proving that every finite simple noncomplete `t`-tough chordal graph with real `t > 1` has a leaf-separator edge `xy` in any clique tree such that `G - xy` remains `t`-tough. Consequently, no finite simple noncomplete chordal graph is minimally `t`-tough for any real `t > 1`, resolving the conjecture of Dallard, Fernandez, Katona, Milanic, and Varga (arXiv:2210.00383v4; Gollin, Milanic, and Ogrin, arXiv:2603.05100; `FormalConjectures` `Arxiv/2603.05100/MinimallyToughChordal.lean`).

The standalone Lean `v4.37.1` build proves `ChordalTough.removable_leaf_separator_edge`, `ChordalTough.leaf_separator_edge` (for every rooted clique tree), `ChordalTough.no_minimally_tough_chordal_above_one`, the ordered-field formulation `ChordalTough.no_minimally_tough_chordal_field` (without assuming attainment), `ChordalTough.hypotheses_satisfiable` (`K_5 - e`, toughness `3/2`), and `AuditChordalTough.audit_target_unfolded`. All sixteen audited theorems depend strictly on `propext`, `Classical.choice`, and `Quot.sound` (with `Tree.maximal_bag` axiom-free), pass `leanchecker -v --fresh` on both roots, and pass independent second-kernel checking via `nanoda` (4,667 declarations, zero errors).

## Repository Layout

- `paper/minimally-tough-chordal-above-one.tex` and `paper/minimally-tough-chordal-above-one.pdf`: archival manuscript (30 December 2026).
- `CITATION.cff`, `ZENODO_METADATA.json`, `SHA256SUMS`, `LICENSE`: citation metadata and digests.
- `lean/`: standalone stock Lean 4.37.1 `module`-mode formalization (`Std` only, `build.sh`, `crosscheck.sh`, `frozen-type.txt`, `axioms.txt`, `receipt.json`).
- `verify/`: deterministic dual-mode (`-B` and `-B -O`) exact Python verifier and `report.json`.

## Reproducing

- Formal proof: `bash lean/build.sh` and `bash lean/crosscheck.sh` (requires stock Lean `v4.37.1`; `leanexport` and `nanoda_bin` for `crosscheck.sh`).
- Finite sanity checks: `python3 -B verify/check.py` and `python3 -B -O verify/check.py`.

## Acknowledgements and Use of Automated Tools

Automated reasoning tools and large language models were used to assist with proof search, computational verification, manuscript preparation, and formalization. All mathematical definitions, arguments, and statements remain the sole responsibility of the author. The full theorem has been formally verified in stock Lean 4.37.1 (with independent kernel replay via `leanchecker` and `nanoda`), and the finite sanity checks are reproduced by the accompanying exact Python verifier.

## Licensing

The manuscript and explanatory prose are licensed under CC-BY-4.0. Original Lean formalizations, verification scripts, and companion code are licensed under the MIT License (see `LICENSE`).

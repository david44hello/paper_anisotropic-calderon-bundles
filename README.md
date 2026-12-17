# One Boundary Patch Solves Calderón's (1980) Inverse Problem for Smooth Bundles, Connections, and Potentials

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source with figures, and Lean 4 formalization companion (`lean/` and `comparator/`) for *One Boundary Patch Solves Calderón's (1980) Inverse Problem for Smooth Bundles, Connections, and Potentials*.

## Summary

We prove global one-patch uniqueness for the smooth (`C^∞`) anisotropic Calderón problem in every dimension `n ≥ 3`. The operators are connection Laplacians `L_{g,A,Q} = d_A^* d_A + Q` on Hermitian vector bundles `(E, h) → (M, g)` of arbitrary rank, possibly topologically nontrivial. We do not assume real-analyticity, conformally transversally anisotropic geometry, Yang–Mills equations, or positivity of `Q`. Four settings remove the single-frequency conformal–potential gauge. First, at `Q = 0` and `λ = 0`, one-patch measurements recover the unknown manifold `M`, metric `g`, Hermitian or Euclidean bundle `(E, h)`, and unitary or orthogonal connection `A` simultaneously. Second, on any fixed smooth manifold `(M, g)`, single-frequency one-patch data determine `(E, h, A, Q)`. In rank one, this settles the smooth scalar and magnetic Schrödinger problems. Third, a common constant normalized trace `(1/r) tr Q = c_0` (for example, smooth anisotropic Helmholtz operators) gives single-frequency recovery of all five objects. Fourth, two distinct real non-Dirichlet frequencies recover an unrestricted unknown `(M, g, E, h, A, Q)`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/anisotropic_calderon_bundles_v1.pdf` | Frozen `v1` manuscript PDF (34 pages) |
| `paper/anisotropic_calderon_bundles.tex` | Public LaTeX source for `v1` |
| `paper/figures/` | Two vector figure PDFs |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`AnisoCalderon`, `18` unconditional `PROVED` + `1` conditional `PROVED GIVEN` = `19` mapped declarations across `16` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`18` unconditional `PROVED` + `1` conditional `PROVED GIVEN` = `19` mapped declarations, `0` custom axioms; Theorems 1.1–1.4, elliptic boundary-value theory, and Lemma 7.2 kept in paper):** The local algebra on which the proofs rest is verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`: the splitting (2.5) of the boundary symbol identity (2.2), the two-frequency identity (2.9) at the level of values, the matrix bookkeeping (6.11)–(6.12) and Remark 6.4, the vanishing of homogeneous cubic conformal Killing fields in Lemma 6.5, the drift step (6.18) given the spanning of Lemma 6.1, the identities (7.11), (7.13)–(7.14) and the exponential step of (7.15), the passage from (7.16) to (7.5), the contractions (7.17), the identities (7.19)–(7.21) from the Ricci difference formula, and the elimination of the conformal factor in Proposition 7.3 (in Case 1 from (7.5) given open-set unique continuation, and in Case 3 from (7.27) once (7.30) holds). Theorems 1.1–1.4 as stated, the elliptic boundary-value theory behind them, and Lemma 7.2 remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

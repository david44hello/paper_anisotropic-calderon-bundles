# One Boundary Patch Solves Calderón's (1980) Inverse Problem for Smooth Bundles, Connections, and Potentials

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/HFKRK.PKTRS  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25550683  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25324514  
**Preprint (Hexagon):** https://hexagonmath.org/2612.04546

This repository contains the manuscript, its LaTeX source, and the Lean 4 formalization (`lean/`, `comparator/`).

## Summary

We prove global one-patch uniqueness for the smooth (`C^∞`) anisotropic Calderón problem in every dimension `n ≥ 3`. The operators are connection Laplacians `L_{g,A,Q} = d_A^* d_A + Q` on Hermitian vector bundles `(E, h) → (M, g)` of arbitrary rank, possibly topologically nontrivial. We do not assume real-analyticity, conformally transversally anisotropic geometry, Yang–Mills equations, or positivity of `Q`. Four settings remove the single-frequency conformal–potential gauge. First, at `Q = 0` and `λ = 0`, one-patch measurements recover the unknown manifold `M`, metric `g`, Hermitian or Euclidean bundle `(E, h)`, and unitary or orthogonal connection `A` simultaneously. Second, on any fixed smooth manifold `(M, g)`, single-frequency one-patch data determine `(E, h, A, Q)`. In rank one, this settles the smooth scalar and magnetic Schrödinger problems. Third, a common constant normalized trace `(1/r) tr Q = c_0` (for example, smooth anisotropic Helmholtz operators) gives single-frequency recovery of all five objects. Fourth, two distinct real non-Dirichlet frequencies recover an unrestricted unknown `(M, g, E, h, A, Q)`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/anisotropic_calderon_bundles_v2.pdf` | Manuscript PDF (`v2`, 34 pages) |
| `paper/anisotropic_calderon_bundles_v2.tex` | LaTeX source (`v2`) |
| `paper/figures/` | Two vector figure PDFs |
| `lean/` | Lean 4 formalization, statement by statement in `lean/CLAIM_MAP.tsv` |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_anisotropic-calderon-bundles/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 8 of 19 checked statements are proved unconditionally (Equation 6.11, the algebra of Remark 6.4, the claim on cubic fields in the proof of Lemma 6.5, Equations 7.11 and 7.25, a step of Equation 7.15, and the contractions after Equation 7.17), and 11 (Equations 2.5, 6.12, 7.13, 7.14, 7.19–7.21, 7.24, and 7.31, the values in Equation 2.9, the last step after Equation 6.18, the step from Equation 7.16 to 7.5, and the vanishing of the conformal exponent in Cases 1 and 3 of Proposition 7.3) are proved from identities that this paper proves by hand in Sections 2, 6, and 7, such as Equations 2.2, 6.3, 7.5, 7.16, 7.27, and 7.30, the first-order identity before Equation 7.13, the difference formula for Ricci tensors, and Lemma 6.1, and in Case 1 also from unique continuation, cited from Hörmander, 1985, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The theorems, corollaries, lemmas, and propositions are not formalized as stated.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:29:16 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

# Lean proofs: one-patch Calderón uniqueness for smooth bundles, connections and potentials

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_anisotropic-calderon-bundles).

This folder proves in Lean 4, with Lean's mathematical library, the boundary-symbol, matrix-bookkeeping, conformal-Killing, curvature-algebra and conformal-factor-elimination steps of Sections 2, 6 and 7 of the paper, each in the paper's chart coordinates and local frames. For Section 2: the splitting (2.5) of the boundary symbol identity (2.2) and the two-frequency algebra (2.9). For Section 6: the real dimension 2r² − 1 of V₀ and the splitting D = d I + W, the formula (6.12), the rank-one case of Remark 6.4, the claim in the proof of Lemma 6.5 that a homogeneous cubic conformal-Killing field vanishes in dimension n ≥ 3, and the drift step (6.18). For Section 7: the identity (7.11), the gauge steps (7.13)–(7.14), the scalar exponential step of (7.15) and the step from (7.16) to (7.5) in Lemma 7.1, the curvature algebra (7.17) and (7.19)–(7.21) in the proof of Lemma 7.2, the steps (7.24), (7.25) and (7.31), and the elimination of the conformal factor in Proposition 7.3: in Case 1 from (7.5), taking open-set unique continuation for Δ_g + m as given, and in Case 3 from (7.27) once one base map is shared, with possibly different invertible fiber maps. Theorems 1.1–1.4 and Corollaries 1.5–1.6 themselves are not formalized: they concern Dirichlet-to-Neumann maps of connection Laplacians on manifolds with boundary and rest on elliptic boundary-value theory, which is not formalized in this project. No cited result is assumed as an axiom.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 19 distinct declarations across 19 mapped rows (29 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).

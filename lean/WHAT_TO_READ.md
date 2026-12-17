# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), the boundary-symbol, matrix-bookkeeping, conformal-Killing, curvature-algebra and conformal-factor-elimination steps of the paper *One Boundary Patch Solves Calderón's (1980) Inverse Problem for Smooth Bundles, Connections, and Potentials*.

Theorems 1.1–1.4 and Corollaries 1.5–1.6 themselves are not formalized. They concern the Dirichlet-to-Neumann form of a connection Laplacian on a compact Riemannian manifold with boundary, and their proofs rest on elliptic boundary-value theory: the Dirichlet realization and the Fredholm alternative, elliptic regularity, Sobolev spaces on manifolds, exterior Green matrices and boundary jet determination by symbol calculus. Lean's library has Riemannian metrics on vector bundles, but the full boundary-value theory used here is not formalized in this project.

The rows below state the paper's computations in one coordinate chart. A point is `x : Fin n → ℝ`, a metric is a matrix-valued function `g`, and bundle endomorphisms in a local frame are `r × r` complex matrices. The coordinate Laplace–Beltrami operator is `lapLB g φ = g^{ij}(∂ᵢ∂ⱼφ − Γᵏ_{ij}∂ₖφ)`, the analyst's nonpositive operator `Δ_g = div_g ∇_g` of the paper.

One result is taken as given, as an explicit hypothesis of one theorem and never as an axiom: open-set unique continuation for `Δ_g + m` with smooth `m`, on a connected open chart set with a smooth positive-definite metric (`EllipticUCP g U`). The paper cites it from L. Hörmander, *The Analysis of Linear Partial Differential Operators IV*, Chapter XXVIII. No other cited result is assumed, the Lean files contain no axioms of their own, and no computer check is taken as given.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv), each with its Lean theorem or the reason it is outside the formalization. The statements are in [AnisoCalderon/Paper/Statements.lean](AnisoCalderon/Paper/Statements.lean), the definitions in [AnisoCalderon/Defs.lean](AnisoCalderon/Defs.lean).

## Proved

Section 2 (boundary determination):

- `eq_2_5_symbol_split` (Lemma 2.1 and (2.5)): if `¼(tr_k T − T(v,v)) I − i B(v) + C = 0` for every unit tangential vector `v`, with `k` positive definite, `T` symmetric and boundary dimension `m ≥ 2`, then `B = 0`, `T = θ k` and `C = −((m − 1)/4) θ I` for one real `θ`, and `θ = 0` when `C = 0`.
- `eq_2_9_two_frequency` ((2.7) and (2.9), at the level of values): the two normalized potentials differ by `(λ₂ − λ₁) e^{−2u} I`, so equal normalized potentials at two distinct frequencies force equal conformal exponents. The paper applies the same algebra to every finite jet.

Section 6 (arbitrary-rank bookkeeping and finite type):

- `eq_6_11_finrank_V0` ((6.11)): `V₀ = {Z ∈ ℂ^{r×r} : Re tr Z = 0}` has real dimension `2r² − 1` for every `r ≥ 1`.
- `eq_6_11_q_split` ((6.11), Lemma 6.3): `q(Z) = Z − (1/r) Re tr(Z) I` is a real-linear projection onto `V₀` that kills real multiples of `I`, and every matrix splits uniquely as `d I + W` with `d` real and `W ∈ V₀`.
- `eq_6_12_d_formula` ((6.12)): on an open set where `(1/r) Re tr X̂ⱼˡ(y) = yˡ`, the entries of `X̂₁ˡ` are differentiable, and (6.3) holds with `Dⁱ = dⁱ I + Wⁱ`, one has `dˡ = −(1/r) Re tr(Σᵢ Wⁱ ∂ᵢX̂₁ˡ)`.
- `rem_6_4_rank_one` (Remark 6.4): for `r = 1`, `q(z) = i Im z`, `V₀ = iℝ` has real dimension one, and `V₀` contains no nonzero real scalar.
- `lem_6_5_cubic_vanishes` (the claim in the proof of Lemma 6.5): for `n ≥ 3`, a homogeneous cubic vector field `Z` with `∂ᵢZⱼ + ∂ⱼZᵢ = 2 δᵢⱼ σ`, `σ = (1/n) div Z`, vanishes.
- `eq_6_18_drift` ((6.18)): if the gradients of the selected columns span `(ℂʳ)ⁿ` and `(B₂ⁱ − B₁ⁱ) ∂ᵢv = 0` for each of them, then `B₂ = B₁`. The spanning is Lemma 6.1, which is not formalized; it enters as a hypothesis.

Section 7 (elimination of the conformal factor):

- `eq_7_11_christoffel_trace` ((7.11)): under `g₂ = e^{2ω} g₁`, `g₂^{ab} Γᵏ_{ab}(g₂) = e^{−2ω}(g₁^{ab} Γᵏ_{ab}(g₁) − (n − 2) g₁^{kl} ∂ₗω)`.
- `eq_7_13_7_14_gauge` ((7.13)–(7.14), at a point): equal first-order coefficients give `C₂ = C₁ − dφ I`, and then `K = e^{−φ} I` solves `dK + C₁K − KC₂ = 0`.
- `eq_7_15_exp_laplacian` (the scalar step of (7.15)): `Δ_g e^φ = e^φ (Δ_g φ + |dφ|²_g)`.
- `eq_7_16_to_7_5` ((7.16) implies (7.5)): if `F₁ = f J F₂` with `f` real, conjugating (7.16) by `F₂` gives (7.5).
- `eq_7_17_contractions` ((7.17) and the quadratic contractions in the proof of Lemma 7.2): `Cᵏ_{ks} = n αₛ`, `Cᵏ_{ks}Cˢ_{jm} = 2n αⱼαₘ − n|α|²g_{jm}` and `Cᵏ_{js}Cˢ_{km} = (n + 2) αⱼαₘ − 2|α|²g_{jm}`.
- `eq_7_19_to_7_21` ((7.19)–(7.21)): from the contracted difference formula for the Ricci tensors, with `∇α` symmetric, the new Ricci tensor, its `g`-trace and the difference of the Schouten tensors are as printed (`n ≥ 3`). The difference formula itself is taken as the definition of the new Ricci tensor.
- `eq_7_24_trace_equation` ((7.24), at a point) and `eq_7_25_integral` ((7.25)).
- `eq_7_31_omega_zero` ((7.31), at a point): with one pulled-back potential, one exponent and one scalar correction at two distinct frequencies, `ω = 0`, even when the two fiber maps differ.
- `prop_7_3_case1` (Proposition 7.3, Case 1, from (7.5)): on a connected open chart set containing a nonempty open set where `ω = 0`, if the normalized real traces of `Q₁` and `Q₂` equal one constant `c₀` and (7.5) holds with `f = e^{(n−2)ω/2}`, then `ω ≡ 0` and `Q₂ = J⁻¹ Q₁ J`, for every value of `c₀ − λ`, including `0`. Given: open-set unique continuation for `Δ_g + m` (above).
- `prop_7_3_case3` (Proposition 7.3, Case 3, from (7.27)): on an open chart set, if (7.27) holds at two distinct frequencies with one base map (one pulled-back metric and potential, one exponent) but possibly different fiber maps, then `ω ≡ 0` and `Q₂ = Jₖ⁻¹ Q₁ Jₖ` for both `k`. That the two base maps and exponents agree is (7.30), which comes from Lemma 7.2 and is not formalized.

## Not formalized

- Theorems 1.1–1.4, Corollaries 1.5–1.6, and the propositions and lemmas of Sections 2–8 around the rows above: the symbol recursion giving (2.2), the normalization of Lemma 2.2, the exterior Green data of Section 3, the frontier construction of Section 4, the analytic estimates of Sections 5 and 6, the connection Laplacians and parallel transport in Lemma 7.1, Lemma 7.2 itself (it needs curvature tensors on manifolds and uniqueness for ordinary differential equations along curves), Case 2 and parts (2)–(3) of Proposition 7.3, and Section 8.
- The reduction of Lemma 6.5 to its cubic claim (freezing the metric and the left inverse).

## Where the Lean proofs take another route

- (6.12): Lean differentiates the real trace of each coordinate matrix entry by entry before taking the trace of the displacement equation.
- (7.11): Lean first computes the change of each Christoffel symbol, then contracts with the inverse metric.
- Proposition 7.3, Case 1: Lean obtains the smoothness of the coefficient `m₀` from the analytic divided difference of `t ↦ t^{(n+2)/(n−2)} − t` at `t = 1`, instead of the integral (7.25); the integral identity (7.25) is proved as its own row.
- Proposition 7.3, Case 3: Lean subtracts the real traces of (7.27) at the two frequencies, so the two fiber maps need not agree; once `ω` vanishes on the open set, the Laplacian correction vanishes because both coordinate derivatives are local.

## How this release was checked

We built the library from a clean checkout with Lean 4.35.0 and checked the axioms of all 19 theorems: each depends only on `propext`, `Classical.choice` and `Quot.sound`. Lean replayed the declarations of all 14 modules that introduce them; the root module only imports other modules. All runs on the declaration export passed, using Lean's default checker, Lean's paranoid checker, lean4lean, con-leche, con-ron, the bundled NanoDa and standalone NanoDa 0.4.32. The two NanoDa runs used different versions of the same checker.

Lake Comparator matched all 19 proofs to the challenge statements in both standard and paranoid modes. Each mode passed with the bundled NanoDa and with NanoDa 0.4.32 explicitly selected.

## Comparing the statements

The folder [comparator](../comparator) includes these two inputs:

- `Challenge.lean`, which states the 19 theorems of `AnisoCalderon/Paper/Statements.lean` with their proofs left open;
- `comparator.json`, which lists those theorems and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`.

`lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement, using only those axioms. It does not check that these statements match the paper; [CLAIM_MAP.tsv](CLAIM_MAP.tsv) and this guide describe that correspondence. [comparator/README.md](../comparator/README.md) gives the commands.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).

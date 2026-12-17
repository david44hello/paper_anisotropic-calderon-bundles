-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AnisoCalderon.Defs
public import AnisoCalderon.Proofs.SchoutenAlgebra
public import AnisoCalderon.Proofs.SymbolSplit
public import AnisoCalderon.Proofs.FrequencyGauge
public import AnisoCalderon.Proofs.ConformalDerivatives
public import AnisoCalderon.Proofs.Christoffel
public import AnisoCalderon.Proofs.CubicCK
public import AnisoCalderon.Proofs.TraceSplit
public import AnisoCalderon.Proofs.TraceElimination
public import AnisoCalderon.Proofs.Integral
public import AnisoCalderon.Proofs.CoordinateTrace
public import AnisoCalderon.Proofs.ConformalMatrix
public import AnisoCalderon.Proofs.ChartElimination
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Paper statements for "One Boundary Patch Solves Calderón's (1980) Inverse Problem for Smooth
Bundles, Connections, and Potentials"

One declaration per formalized claim, named by the paper's numbering. Theorems 1.1–1.4 and
Corollaries 1.5–1.6 are not stated here: they concern Dirichlet-to-Neumann maps of connection
Laplacians on compact Riemannian manifolds with boundary and rest on elliptic boundary-value theory,
which Lean's library does not provide. The rows below are the boundary-symbol, matrix-bookkeeping,
conformal-Killing, curvature-algebra and conformal-factor-elimination steps of §2, §6 and §7, each
in the paper's own chart coordinates and local frames.
-/

@[expose] public section

namespace AnisoCalderon

open Matrix MvPolynomial
open scoped ContDiff

/-! ## §2. Boundary determination -/

/-- Lemma 2.1 and (2.5): at a boundary point, let `k` be the boundary metric (`m = n - 1 ≥ 2`),
`T = δ∂ₛʲk` (symmetric), `B(v) = Σₐ vᵃ Bₐ` with `Bₐ = δ∂ₛʲ⁻¹Aₐ`, and `C = δ∂ₛʲ⁻²V`. If (2.2)
`¼(tr_k T − T(v,v)) I_r − i B(v) + C = 0` holds for every tangential `k`-unit vector `v`, then
`B = 0`, and `T = θ k`, `C = −((m − 1)/4) θ I_r` for one real `θ`; if `C = 0` (the case `j = 1`),
then `θ = 0`. -/
theorem eq_2_5_symbol_split {m r : ℕ} (hm : 2 ≤ m) (hr : 0 < r)
    (k T : Matrix (Fin m) (Fin m) ℝ) (hk : k.PosDef) (hT : T.IsSymm)
    (B : Fin m → Matrix (Fin r) (Fin r) ℂ) (C : Matrix (Fin r) (Fin r) ℂ)
    (h22 : ∀ v : Fin m → ℝ, v ⬝ᵥ (k *ᵥ v) = 1 →
      ((((k⁻¹ * T).trace - v ⬝ᵥ (T *ᵥ v)) / 4 : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)
        - Complex.I • (∑ a, (v a : ℂ) • B a) + C = 0) :
    B = 0 ∧ ∃ θ : ℝ, T = θ • k ∧
      C = ((-(((m : ℝ) - 1) / 4 * θ) : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) ∧
      (C = 0 → θ = 0) :=
  eq_2_5_symbol_split_proof hm hr k T hk hT B C h22

/-- (2.7) and (2.9), value level: the normalized shifted potentials
`V̂_λ = e^{−2u}(Q − λ I_r − s I_r)` (`s = F⁻¹ Δ_g F`) satisfy
`V̂_{λ₁} − V̂_{λ₂} = (λ₂ − λ₁) e^{−2u} I_r`; so if the two sides have equal normalized potentials at
two distinct frequencies, their conformal exponents agree, `u₁ = u₂`, and `Q₁ − s₁ I_r = Q₂ − s₂ I_r`.
(The paper applies this to every finite jet; this row is the value-level algebra.) -/
theorem eq_2_9_two_frequency {r : ℕ} (hr : 0 < r)
    (Q₁ Q₂ : Matrix (Fin r) (Fin r) ℂ) (u₁ u₂ s₁ s₂ lam₁ lam₂ : ℝ) (hne : lam₁ ≠ lam₂)
    (h₁ : Real.exp (-2 * u₁) • (Q₁ - lam₁ • (1 : Matrix (Fin r) (Fin r) ℂ) - s₁ • 1) =
      Real.exp (-2 * u₂) • (Q₂ - lam₁ • (1 : Matrix (Fin r) (Fin r) ℂ) - s₂ • 1))
    (h₂ : Real.exp (-2 * u₁) • (Q₁ - lam₂ • (1 : Matrix (Fin r) (Fin r) ℂ) - s₁ • 1) =
      Real.exp (-2 * u₂) • (Q₂ - lam₂ • (1 : Matrix (Fin r) (Fin r) ℂ) - s₂ • 1)) :
    Real.exp (-2 * u₁) • (Q₁ - lam₁ • (1 : Matrix (Fin r) (Fin r) ℂ) - s₁ • 1) -
        Real.exp (-2 * u₁) • (Q₁ - lam₂ • (1 : Matrix (Fin r) (Fin r) ℂ) - s₁ • 1) =
      ((lam₂ - lam₁) * Real.exp (-2 * u₁)) • (1 : Matrix (Fin r) (Fin r) ℂ) ∧
    u₁ = u₂ ∧ Q₁ - s₁ • (1 : Matrix (Fin r) (Fin r) ℂ) = Q₂ - s₂ • 1 :=
  eq_2_9_two_frequency_proof hr Q₁ Q₂ u₁ u₂ s₁ s₂ lam₁ lam₂ hne h₁ h₂

/-! ## §6. Arbitrary-rank matrix bookkeeping and finite type -/

/-- (6.11): `dim_ℝ V₀ = 2r² − 1` for every rank `r ≥ 1`. -/
theorem eq_6_11_finrank_V0 (r : ℕ) (hr : 0 < r) : Module.finrank ℝ (V0 r) = 2 * r ^ 2 - 1 :=
  eq_6_11_finrank_V0_proof r hr

/-- (6.11) and the splitting `Dⁱ = dⁱ I_r + Wⁱ` of Lemma 6.3: `q` is real-linear, maps into `V₀`,
fixes `V₀` and kills real multiples of `I_r`; every `D ∈ ℂ^{r×r}` splits uniquely as `d I_r + W`
with `d ∈ ℝ` and `W ∈ V₀`, namely `d = (1/r) Re tr D` and `W = q(D)`. -/
theorem eq_6_11_q_split (r : ℕ) (hr : 0 < r) :
    IsLinearMap ℝ (qProj r) ∧ (∀ Z, qProj r Z ∈ V0 r) ∧ (∀ W ∈ V0 r, qProj r W = W) ∧
      (∀ d : ℝ, qProj r (d • (1 : Matrix (Fin r) (Fin r) ℂ)) = 0) ∧
      ∀ D : Matrix (Fin r) (Fin r) ℂ,
        D = ((D.trace).re / r) • (1 : Matrix (Fin r) (Fin r) ℂ) + qProj r D ∧
        ∃! p : ℝ × Matrix (Fin r) (Fin r) ℂ,
          p.2 ∈ V0 r ∧ D = p.1 • (1 : Matrix (Fin r) (Fin r) ℂ) + p.2 :=
  eq_6_11_q_split_proof r hr

/-- (6.12) in Lemma 6.3: let `X̂ⱼˡ` (`j = 1, 2`, `1 ≤ l ≤ n`) be matrix-valued functions on an open
set `Y` with `(1/r) Re tr X̂ⱼˡ(y) = yˡ`, the entries of `X̂₁ˡ` differentiable on `Y`, and let
`Dⁱ = dⁱ I_r + Wⁱ` (`dⁱ` real, `Wⁱ ∈ V₀`) solve (6.3), `X̂₂ˡ − X̂₁ˡ = Σᵢ Dⁱ ∂ᵢX̂₁ˡ`. Then
`dˡ = −(1/r) Re tr(Σᵢ Wⁱ ∂ᵢX̂₁ˡ)`. -/
theorem eq_6_12_d_formula {n r : ℕ} (hr : 0 < r) (Y : Set (Pt n)) (hY : IsOpen Y)
    (X₁ X₂ : Fin n → Pt n → Matrix (Fin r) (Fin r) ℂ)
    (hX₁ : ∀ l a b, DifferentiableOn ℝ (fun z => X₁ l z a b) Y)
    (htr₁ : ∀ l, ∀ y ∈ Y, (X₁ l y).trace.re / r = y l)
    (htr₂ : ∀ l, ∀ y ∈ Y, (X₂ l y).trace.re / r = y l)
    (d : Pt n → Fin n → ℝ) (W : Pt n → Fin n → Matrix (Fin r) (Fin r) ℂ)
    (hW : ∀ y ∈ Y, ∀ i, W y i ∈ V0 r)
    (h63 : ∀ y ∈ Y, ∀ l, X₂ l y - X₁ l y =
      ∑ i, (d y i • (1 : Matrix (Fin r) (Fin r) ℂ) + W y i) * mpd i (X₁ l) y) :
    ∀ y ∈ Y, ∀ l, d y l = -((∑ i, W y i * mpd i (X₁ l) y).trace.re / r) :=
  eq_6_12_d_formula_proof hr Y hY X₁ X₂ hX₁ htr₁ htr₂ d W hW h63

/-- Remark 6.4 (rank one): for `r = 1`, `q(z) = i Im z`, `V₀ = iℝ` has real dimension one, and
`V₀` contains no nonzero real scalar (in the real scalar subcase `q` restricted to real scalars has
range `{0}`, so `W ≡ 0`). -/
theorem rem_6_4_rank_one :
    (∀ Z : Matrix (Fin 1) (Fin 1) ℂ,
      qProj 1 Z = (((Z 0 0).im : ℂ) * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ∧
    (∀ Z : Matrix (Fin 1) (Fin 1) ℂ, Z ∈ V0 1 ↔ (Z 0 0).re = 0) ∧
    Module.finrank ℝ (V0 1) = 1 ∧
    (∀ Z ∈ V0 1, (Z 0 0).im = 0 → Z = 0) :=
  rem_6_4_rank_one_proof

/-- Lemma 6.5, the claim in its proof: for `n ≥ 3`, a homogeneous cubic vector field
`Z = (Z₁, …, Zₙ)` on `ℝⁿ` with `∂ᵢZⱼ + ∂ⱼZᵢ = 2 δᵢⱼ σ`, `σ = (1/n) div Z`, vanishes. -/
theorem lem_6_5_cubic_vanishes {n : ℕ} (hn : 3 ≤ n) (Z : Fin n → MvPolynomial (Fin n) ℝ)
    (hZ : ∀ k, (Z k).IsHomogeneous 3)
    (hCK : ∀ i j, pderiv i (Z j) + pderiv j (Z i) =
      if i = j then 2 * (C ((n : ℝ)⁻¹) * ∑ k, pderiv k (Z k)) else 0) :
    Z = 0 :=
  lem_6_5_cubic_vanishes_proof hn Z hZ hCK

/-- (6.18) in Proposition 6.7: if the gradients `pᵥ = (∂₁v₁,ᵥ, …, ∂ₙv₁,ᵥ) ∈ (ℂʳ)ⁿ` span all of
`(ℂʳ)ⁿ` over `ℂ` (the gradient projection in Lemma 6.1) and `(B₂ⁱ − B₁ⁱ) ∂ᵢv₁,ᵥ = 0` for every `ν`,
then `B₂ = B₁`. -/
theorem eq_6_18_drift {n r N : ℕ} (B₁ B₂ : Fin n → Matrix (Fin r) (Fin r) ℂ)
    (p : Fin N → Fin n → Fin r → ℂ) (hspan : Submodule.span ℂ (Set.range p) = ⊤)
    (h : ∀ ν, ∑ i, (B₂ i - B₁ i) *ᵥ p ν i = 0) :
    B₂ = B₁ :=
  eq_6_18_drift_proof B₁ B₂ p hspan h

/-! ## §7. Exact local identification and elimination of the conformal factor -/

/-- (7.11): under `g₂ = e^{2ω} g₁`,
`g₂^{ab} Γᵏ_{ab}(g₂) = e^{−2ω} (g₁^{ab} Γᵏ_{ab}(g₁) − (n − 2) g₁^{kl} ∂ₗω)`. -/
theorem eq_7_11_christoffel_trace {n : ℕ} (g₁ : Pt n → Matrix (Fin n) (Fin n) ℝ) (w : Pt n → ℝ)
    (x : Pt n) (hpos : (g₁ x).PosDef) (hg : ∀ a b, DifferentiableAt ℝ (fun y => g₁ y a b) x)
    (hw : DifferentiableAt ℝ w x) (k : Fin n) :
    ∑ a, ∑ b, (Real.exp (2 * w x) • g₁ x)⁻¹ a b *
        christoffel (fun y => Real.exp (2 * w y) • g₁ y) k a b x =
      Real.exp (-2 * w x) * (∑ a, ∑ b, (g₁ x)⁻¹ a b * christoffel g₁ k a b x -
        ((n : ℝ) - 2) * ∑ l, (g₁ x)⁻¹ k l * pd l w x) :=
  eq_7_11_christoffel_trace_proof g₁ w x hpos hg hw k

/-- (7.13) and (7.14): at a point, if the first-order coefficients of the two normalized operators
agree, `2 g₁^{il}(C₂,ᵢ + (∂ᵢφ) I_r) − Γˡ I_r = 2 g₁^{il} C₁,ᵢ − Γˡ I_r` for every `l` (`g₁`
invertible), then `C₂ = C₁ − dφ I_r`; and then `K = e^{−φ} I_r`, whose derivative is
`∂ᵢK = −e^{−φ} (∂ᵢφ) I_r`, solves `∂ᵢK + C₁,ᵢ K − K C₂,ᵢ = 0`. -/
theorem eq_7_13_7_14_gauge {n r : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : IsUnit G.det)
    (C₁ C₂ : Fin n → Matrix (Fin r) (Fin r) ℂ) (dφ Γ : Fin n → ℝ) (φ : ℝ)
    (h : ∀ l, (∑ i, G⁻¹ i l • (2 • (C₂ i + dφ i • (1 : Matrix (Fin r) (Fin r) ℂ)))) -
        Γ l • (1 : Matrix (Fin r) (Fin r) ℂ) =
      (∑ i, G⁻¹ i l • (2 • C₁ i)) - Γ l • (1 : Matrix (Fin r) (Fin r) ℂ)) :
    (∀ i, C₂ i = C₁ i - dφ i • (1 : Matrix (Fin r) (Fin r) ℂ)) ∧
    ∀ i, (-(Real.exp (-φ) * dφ i)) • (1 : Matrix (Fin r) (Fin r) ℂ) +
        C₁ i * (Real.exp (-φ) • (1 : Matrix (Fin r) (Fin r) ℂ)) -
        (Real.exp (-φ) • (1 : Matrix (Fin r) (Fin r) ℂ)) * C₂ i = 0 :=
  eq_7_13_7_14_gauge_proof G hG C₁ C₂ dφ Γ φ h

/-- (7.15), last step: `Δ_g(e^φ) = e^φ (Δ_g φ + |dφ|²_g)`, with `|dφ|²_g = g^{ij} ∂ᵢφ ∂ⱼφ`. -/
theorem eq_7_15_exp_laplacian {n : ℕ} (g : Pt n → Matrix (Fin n) (Fin n) ℝ) (φ : Pt n → ℝ)
    (x : Pt n) (hφ : ContDiffAt ℝ 2 φ x) :
    lapLB g (fun y => Real.exp (φ y)) x =
      Real.exp (φ x) * (lapLB g φ x + ∑ i, ∑ j, (g x)⁻¹ i j * pd i φ x * pd j φ x) :=
  eq_7_15_exp_laplacian_proof g φ x hφ

/-- (7.16) ⇒ (7.5) in Lemma 7.1: if `F₁ = f J F₂` (`f` real) and
`a F₂⁻¹ V₂ F₂ = F₁⁻¹ V₁ F₁ − b I_r`, then `a V₂ = J⁻¹ V₁ J − b I_r`. -/
theorem eq_7_16_to_7_5 {r : ℕ} (F₁ F₂ J : (Matrix (Fin r) (Fin r) ℂ)ˣ)
    (V₁ V₂ : Matrix (Fin r) (Fin r) ℂ) (a f b : ℝ)
    (hJ : F₁.val = f • (J.val * F₂.val))
    (hV : a • (F₂⁻¹.val * V₂ * F₂.val) =
      F₁⁻¹.val * V₁ * F₁.val - b • (1 : Matrix (Fin r) (Fin r) ℂ)) :
    a • V₂ = J⁻¹.val * V₁ * J.val - b • (1 : Matrix (Fin r) (Fin r) ℂ) :=
  eq_7_16_to_7_5_proof F₁ F₂ J V₁ V₂ a f b hJ hV

/-- (7.17) and the quadratic contractions in the proof of Lemma 7.2: for
`Cᵏ_{ij} = δᵏᵢ αⱼ + δᵏⱼ αᵢ − g_{ij} αᵏ` (`αᵏ = g^{kl} αₗ`, `|α|² = αₖ αᵏ`):
`Cᵏ_{ks} = n αₛ`, `Cᵏ_{ks} Cˢ_{jm} = 2n αⱼ αₘ − n |α|² g_{jm}`, and
`Cᵏ_{js} Cˢ_{km} = (n + 2) αⱼ αₘ − 2 |α|² g_{jm}`. -/
theorem eq_7_17_contractions {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (hg : g.PosDef)
    (α : Fin n → ℝ) :
    (∀ s, ∑ k, confDiff g α k k s = n * α s) ∧
    (∀ j m, ∑ k, ∑ s, confDiff g α k k s * confDiff g α s j m =
      2 * n * α j * α m - n * (α ⬝ᵥ (g⁻¹ *ᵥ α)) * g j m) ∧
    (∀ j m, ∑ k, ∑ s, confDiff g α k j s * confDiff g α s k m =
      (n + 2) * α j * α m - 2 * (α ⬝ᵥ (g⁻¹ *ᵥ α)) * g j m) :=
  eq_7_17_contractions_proof g hg α

/-- (7.19)–(7.21) in the proof of Lemma 7.2, at a point. Let `H = ∇α` (symmetric, as `α = du` is
closed), so `Δ_g u = g^{jm} H_{jm}`, and let `R̃ic` be given by the contracted difference formula
`R̃ic_{jm} = Ric_{jm} + ∇ₖCᵏ_{jm} − ∇ⱼCᵏ_{km} + Cᵏ_{ks}Cˢ_{jm} − Cᵏ_{js}Cˢ_{km}`. Then (7.19)
`R̃ic = Ric − (n−2)(H − α⊗α) − (Δ_g u + (n−2)|α|²) g`; (7.20) the `g`-trace of `R̃ic` (which is
`e^{2u} R̃`) equals `R − 2(n−1) Δ_g u − (n−1)(n−2)|α|²`; and (7.21), for `n ≥ 3`, the Schouten
tensors `P = (Ric − R g/(2(n−1)))/(n−2)` of the two sides satisfy `P̃ − P = −H + α⊗α − ½|α|² g`. -/
theorem eq_7_19_to_7_21 {n : ℕ} (hn : 3 ≤ n) (g : Matrix (Fin n) (Fin n) ℝ) (hg : g.PosDef)
    (α : Fin n → ℝ) (H Ric Ric' : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsSymm)
    (hRic' : ∀ j m, Ric' j m = Ric j m
      + ∑ k, nablaConfDiff g H k k j m - ∑ k, nablaConfDiff g H j k k m
      + ∑ k, ∑ s, confDiff g α k k s * confDiff g α s j m
      - ∑ k, ∑ s, confDiff g α k j s * confDiff g α s k m) :
    (∀ j m, Ric' j m = Ric j m - ((n : ℝ) - 2) * (H j m - α j * α m) -
      ((g⁻¹ * H).trace + ((n : ℝ) - 2) * (α ⬝ᵥ (g⁻¹ *ᵥ α))) * g j m) ∧
    (g⁻¹ * Ric').trace = (g⁻¹ * Ric).trace - 2 * ((n : ℝ) - 1) * (g⁻¹ * H).trace -
      ((n : ℝ) - 1) * ((n : ℝ) - 2) * (α ⬝ᵥ (g⁻¹ *ᵥ α)) ∧
    ∀ j m, (Ric' j m - (g⁻¹ * Ric').trace / (2 * ((n : ℝ) - 1)) * g j m) / ((n : ℝ) - 2) -
        (Ric j m - (g⁻¹ * Ric).trace / (2 * ((n : ℝ) - 1)) * g j m) / ((n : ℝ) - 2) =
      -H j m + α j * α m - (1 / 2) * (α ⬝ᵥ (g⁻¹ *ᵥ α)) * g j m :=
  eq_7_19_to_7_21_proof hn g hg α H Ric Ric' hH hRic'

/-- (7.24) in Proposition 7.3, Case 1, at a point: if `(1/r) Re tr Q₁ = (1/r) Re tr Q₂ = c₀`,
`f = e^{(n−2)ω/2}`, and (7.5) `e^{2ω}(Q₂ − λ I_r) = J⁻¹(Q₁ − λ I_r)J − f⁻¹ L I_r` with `L = Δ_g f`,
then `L + (c₀ − λ)(f^{(n+2)/(n−2)} − f) = 0`. -/
theorem eq_7_24_trace_equation {n r : ℕ} (hn : 3 ≤ n) (hr : 0 < r)
    (J : (Matrix (Fin r) (Fin r) ℂ)ˣ) (Q₁ Q₂ : Matrix (Fin r) (Fin r) ℂ) (w f L c₀ lam : ℝ)
    (hf : f = Real.exp (((n : ℝ) - 2) / 2 * w))
    (h₁ : Q₁.trace.re = c₀ * r) (h₂ : Q₂.trace.re = c₀ * r)
    (h : Real.exp (2 * w) • (Q₂ - lam • (1 : Matrix (Fin r) (Fin r) ℂ)) =
      J⁻¹.val * (Q₁ - lam • (1 : Matrix (Fin r) (Fin r) ℂ)) * J.val -
        (f⁻¹ * L) • (1 : Matrix (Fin r) (Fin r) ℂ)) :
    L + (c₀ - lam) * (f ^ (((n : ℝ) + 2) / ((n : ℝ) - 2)) - f) = 0 :=
  eq_7_24_trace_equation_proof hn hr J Q₁ Q₂ w f L c₀ lam hf h₁ h₂ h

/-- (7.25): for `1 + ψ > 0` and real `q`, `(1+ψ)^q − (1+ψ) = ψ ∫₀¹ (q (1 + tψ)^{q−1} − 1) dt`. -/
theorem eq_7_25_integral (q ψ : ℝ) (hψ : 0 < 1 + ψ) :
    (1 + ψ) ^ q - (1 + ψ) = ψ * ∫ t in (0 : ℝ)..1, (q * (1 + t * ψ) ^ (q - 1) - 1) :=
  eq_7_25_integral_proof q ψ hψ

/-- (7.31) in Proposition 7.3, Case 3, at a point: if (7.27) holds for `k = 1, 2` with one
pulled-back potential `Q₁`, one exponent `ω` and one scalar correction `b`, but possibly different
fiber maps `J₁`, `J₂`, and `λ₁ ≠ λ₂`, then `ω = 0`. -/
theorem eq_7_31_omega_zero {r : ℕ} (hr : 0 < r) (J₁ J₂ : (Matrix (Fin r) (Fin r) ℂ)ˣ)
    (Q₁ Q₂ : Matrix (Fin r) (Fin r) ℂ) (w b lam₁ lam₂ : ℝ) (hne : lam₁ ≠ lam₂)
    (h₁ : Real.exp (2 * w) • (Q₂ - lam₁ • (1 : Matrix (Fin r) (Fin r) ℂ)) =
      J₁⁻¹.val * (Q₁ - lam₁ • (1 : Matrix (Fin r) (Fin r) ℂ)) * J₁.val -
        b • (1 : Matrix (Fin r) (Fin r) ℂ))
    (h₂ : Real.exp (2 * w) • (Q₂ - lam₂ • (1 : Matrix (Fin r) (Fin r) ℂ)) =
      J₂⁻¹.val * (Q₁ - lam₂ • (1 : Matrix (Fin r) (Fin r) ℂ)) * J₂.val -
        b • (1 : Matrix (Fin r) (Fin r) ℂ)) :
    w = 0 :=
  eq_7_31_omega_zero_proof hr J₁ J₂ Q₁ Q₂ w b lam₁ lam₂ hne h₁ h₂

/-- Proposition 7.3, Case 1 (Theorems 1.1 and 1.3), from (7.5) to `ω ≡ 0`. On a connected open
chart set `U` containing a nonempty open `U₋` where `ω = 0`, let `g` (the chart expression of
`Φ_loc^* g₁`) be smooth and positive definite, `Q₁` (that of `Φ_loc^* Q₁`) and `Q₂` have
`(1/r) Re tr Q₁ = (1/r) Re tr Q₂ = c₀`, and let (7.5)
`e^{2ω}(Q₂ − λ I_r) = J⁻¹(Q₁ − λ I_r)J − f⁻¹(Δ_g f) I_r`, `f = e^{(n−2)ω/2}`, hold on `U`. Then
`ω ≡ 0` and `Q₂ = J⁻¹ Q₁ J` on `U`, for every value of `c₀ − λ` (including `0`).
Given: open-set unique continuation for `Δ_g + m` on `U` (`EllipticUCP g U`). -/
theorem prop_7_3_case1 {n r : ℕ} (hn : 3 ≤ n) (hr : 0 < r)
    (U U₀ : Set (Pt n)) (hU : IsOpen U) (hUc : IsConnected U) (hU₀ : IsOpen U₀)
    (hne : U₀.Nonempty) (hsub : U₀ ⊆ U)
    (g : Pt n → Matrix (Fin n) (Fin n) ℝ) (hg : ∀ a b, ContDiffOn ℝ ∞ (fun y => g y a b) U)
    (hgpos : ∀ x ∈ U, (g x).PosDef) (hUC : EllipticUCP g U)
    (w : Pt n → ℝ) (hw : ContDiffOn ℝ ∞ w U) (hw₀ : ∀ x ∈ U₀, w x = 0)
    (J : Pt n → (Matrix (Fin r) (Fin r) ℂ)ˣ) (Q₁ Q₂ : Pt n → Matrix (Fin r) (Fin r) ℂ)
    (c₀ lam : ℝ)
    (htr₁ : ∀ x ∈ U, (Q₁ x).trace.re = c₀ * r) (htr₂ : ∀ x ∈ U, (Q₂ x).trace.re = c₀ * r)
    (h75 : ∀ x ∈ U, Real.exp (2 * w x) • (Q₂ x - lam • (1 : Matrix (Fin r) (Fin r) ℂ)) =
      (J x)⁻¹.val * (Q₁ x - lam • (1 : Matrix (Fin r) (Fin r) ℂ)) * (J x).val -
        ((Real.exp (((n : ℝ) - 2) / 2 * w x))⁻¹ *
          lapLB g (fun y => Real.exp (((n : ℝ) - 2) / 2 * w y)) x) •
          (1 : Matrix (Fin r) (Fin r) ℂ)) :
    ∀ x ∈ U, w x = 0 ∧ Q₂ x = (J x)⁻¹.val * Q₁ x * (J x).val :=
  prop_7_3_case1_proof hn hr U U₀ hU hUc hU₀ hne hsub g hg hgpos hUC w hw hw₀ J Q₁ Q₂ c₀ lam htr₁ htr₂ h75

/-- Proposition 7.3, Case 3 (Theorem 1.4), from (7.27) after the alignment (7.30). On an open
chart set `U`, let (7.27) hold for `k = 1, 2` with one base map (one pulled-back metric `g`, one
pulled-back potential `Q₁` and one conformal exponent `ω`, as (7.30) provides via Lemma 7.2, which
is not formalized here) but possibly different fiber maps `J₁`, `J₂`. If `λ₁ ≠ λ₂`, then `ω ≡ 0`
and `Q₂ = Jₖ⁻¹ Q₁ Jₖ` on `U` for both `k`. -/
theorem prop_7_3_case3 {n r : ℕ} (hr : 0 < r) (U : Set (Pt n)) (hU : IsOpen U)
    (g : Pt n → Matrix (Fin n) (Fin n) ℝ) (w : Pt n → ℝ)
    (J₁ J₂ : Pt n → (Matrix (Fin r) (Fin r) ℂ)ˣ) (Q₁ Q₂ : Pt n → Matrix (Fin r) (Fin r) ℂ)
    (lam₁ lam₂ : ℝ) (hne : lam₁ ≠ lam₂)
    (h₁ : ∀ x ∈ U, Real.exp (2 * w x) • (Q₂ x - lam₁ • (1 : Matrix (Fin r) (Fin r) ℂ)) =
      (J₁ x)⁻¹.val * (Q₁ x - lam₁ • (1 : Matrix (Fin r) (Fin r) ℂ)) * (J₁ x).val -
        ((Real.exp (((n : ℝ) - 2) / 2 * w x))⁻¹ *
          lapLB g (fun y => Real.exp (((n : ℝ) - 2) / 2 * w y)) x) •
          (1 : Matrix (Fin r) (Fin r) ℂ))
    (h₂ : ∀ x ∈ U, Real.exp (2 * w x) • (Q₂ x - lam₂ • (1 : Matrix (Fin r) (Fin r) ℂ)) =
      (J₂ x)⁻¹.val * (Q₁ x - lam₂ • (1 : Matrix (Fin r) (Fin r) ℂ)) * (J₂ x).val -
        ((Real.exp (((n : ℝ) - 2) / 2 * w x))⁻¹ *
          lapLB g (fun y => Real.exp (((n : ℝ) - 2) / 2 * w y)) x) •
          (1 : Matrix (Fin r) (Fin r) ℂ)) :
    ∀ x ∈ U, w x = 0 ∧ Q₂ x = (J₁ x)⁻¹.val * Q₁ x * (J₁ x).val ∧
      Q₂ x = (J₂ x)⁻¹.val * Q₁ x * (J₂ x).val :=
  prop_7_3_case3_proof hr U hU g w J₁ J₂ Q₁ Q₂ lam₁ lam₂ hne h₁ h₂

end AnisoCalderon

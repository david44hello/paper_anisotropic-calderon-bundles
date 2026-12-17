-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AnisoCalderon.Proofs.TraceSplit
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Complex.Basic

/-! # Coordinate derivatives, displacement, and drift recovery -/

public section
namespace AnisoCalderon

open scoped Topology
open Matrix

/-- Differentiating the trace coordinate on a neighborhood gives the
Kronecker delta in every coordinate direction. -/
theorem sec6_coordinate_trace_proof {n r : ℕ} (l : Fin n) (y : Pt n)
    (X : Pt n → Matrix (Fin r) (Fin r) ℂ)
    (hreg : ∀ a : Fin r, DifferentiableAt ℝ (fun z => X z a a) y)
    (hc : ∀ᶠ z in 𝓝 y, (X z).trace.re = (r : ℝ) * z l) :
    ∀ i, (mpd i X y).trace.re = if i = l then (r : ℝ) else 0 := by
  let F := fun a : Fin r => fun z : Pt n => X z a a
  have hd : HasFDerivAt (fun z => ∑ a, F a z)
      (∑ a, fderiv ℝ (F a) y) y :=
    HasFDerivAt.fun_sum fun a _ => (hreg a).hasFDerivAt
  have hd' := Complex.reCLM.hasFDerivAt.comp y hd
  have he : (fun z : Pt n => (r : ℝ) * z l) =ᶠ[𝓝 y]
      (Complex.reCLM ∘ (fun z => ∑ a, F a z)) := by
    filter_upwards [hc] with z hz
    exact hz.symm
  have hl := (hasFDerivAt_apply (𝕜 := ℝ) l y).const_mul (r : ℝ)
  have h := (hd'.congr_of_eventuallyEq he).unique hl
  intro i
  have hi := DFunLike.congr_fun h (Pi.single i 1)
  simpa [mpd, Matrix.trace, F, _root_.sum_apply, Pi.single_apply, eq_comm]
    using hi

/-- Direct form of (6.12) for one coordinate pair, with (6.3) and the
two coordinate identities as input. -/
theorem sec6_coordinate_split_proof {n r : ℕ} (hr : 0 < r) (l : Fin n) (y : Pt n)
    (X₁ X₂ : Pt n → Matrix (Fin r) (Fin r) ℂ)
    (D : Fin n → Matrix (Fin r) (Fin r) ℂ)
    (hreg : ∀ a : Fin r, DifferentiableAt ℝ (fun z => X₁ z a a) y)
    (hc₁ : ∀ᶠ z in 𝓝 y, (X₁ z).trace.re = (r : ℝ) * z l)
    (hc₂ : (X₂ y).trace.re = (r : ℝ) * y l)
    (hD : X₂ y - X₁ y = ∑ i, D i * mpd i X₁ y) :
    (D l).trace.re / r = - (∑ i, qProj r (D i) * mpd i X₁ y).trace.re / r := by
  apply sec6_displacement_proof hr l D (fun i => mpd i X₁ y)
    (sec6_coordinate_trace_proof l y X₁ hreg hc₁)
  rw [← hD, Matrix.trace_sub, Complex.sub_re, hc₁.self_of_nhds, hc₂, sub_self]

/-- The gradient-spanning consequence of (6.2) and the tested identities
(6.18) determine every entry of each drift matrix. -/
theorem eq_6_18_drift_proof {n r N : ℕ} (B₁ B₂ : Fin n → Matrix (Fin r) (Fin r) ℂ)
    (p : Fin N → Fin n → Fin r → ℂ) (hspan : Submodule.span ℂ (Set.range p) = ⊤)
    (h : ∀ ν, ∑ i, (B₂ i - B₁ i) *ᵥ p ν i = 0) :
    B₂ = B₁ := by
  have hall (v : Fin n → Fin r → ℂ) : ∑ i, (B₂ i - B₁ i) *ᵥ v i = 0 := by
    have hp : v ∈ Submodule.span ℂ (Set.range p) := by rw [hspan]; trivial
    induction hp using Submodule.span_induction with
    | mem x hx => obtain ⟨k, rfl⟩ := hx; exact h k
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, mulVec_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul c x _ hx => simp only [Pi.smul_apply, mulVec_smul, ← Finset.smul_sum, hx, smul_zero]
  funext i
  apply sub_eq_zero.mp
  apply Matrix.mulVec_injective
  funext v
  simpa [Pi.single_apply, apply_ite, Matrix.mulVec_zero] using hall (Pi.single i v)

/-- Equation (6.12) on the open chart, with the given decomposition. -/
theorem eq_6_12_d_formula_proof {n r : ℕ} (hr : 0 < r) (Y : Set (Pt n)) (hY : IsOpen Y)
    (X₁ X₂ : Fin n → Pt n → Matrix (Fin r) (Fin r) ℂ)
    (hX₁ : ∀ l a b, DifferentiableOn ℝ (fun z => X₁ l z a b) Y)
    (htr₁ : ∀ l, ∀ y ∈ Y, (X₁ l y).trace.re / r = y l)
    (htr₂ : ∀ l, ∀ y ∈ Y, (X₂ l y).trace.re / r = y l)
    (d : Pt n → Fin n → ℝ) (W : Pt n → Fin n → Matrix (Fin r) (Fin r) ℂ)
    (hW : ∀ y ∈ Y, ∀ i, W y i ∈ V0 r)
    (h63 : ∀ y ∈ Y, ∀ l, X₂ l y - X₁ l y =
      ∑ i, (d y i • (1 : Matrix (Fin r) (Fin r) ℂ) + W y i) * mpd i (X₁ l) y) :
    ∀ y ∈ Y, ∀ l, d y l = -((∑ i, W y i * mpd i (X₁ l) y).trace.re / r) := by
  intro y hy l
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  let D := fun i => d y i • (1 : Matrix (Fin r) (Fin r) ℂ) + W y i
  have hd (i : Fin n) := (sec6_projection_proof hr (D i)).2.2
    (d y i) (W y i) (hW y hy i) rfl
  have hc (z : Pt n) (hz : z ∈ Y) : (X₁ l z).trace.re = (r : ℝ) * z l :=
    (div_eq_iff hr').mp (htr₁ l z hz) |>.trans (mul_comm _ _)
  have he := sec6_coordinate_split_proof hr l y (X₁ l) (X₂ l) D
    (fun a => (hX₁ l a a y hy).differentiableAt (hY.mem_nhds hy))
    (Filter.eventually_of_mem (hY.mem_nhds hy) (fun {z} hz => hc z hz))
    (((div_eq_iff hr').mp (htr₂ l y hy)).trans (mul_comm _ _)) (h63 y hy l)
  have hq (i : Fin n) : qProj r (D i) = W y i := (hd i).2.symm
  rw [(hd l).1]
  simpa only [hq, neg_div] using he

end AnisoCalderon

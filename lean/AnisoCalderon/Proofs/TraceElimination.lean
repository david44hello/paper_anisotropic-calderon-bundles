-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AnisoCalderon.Proofs.ConformalMatrix
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Tactic.FieldSimp

/-!
# Elimination of the conformal factor at constant normalized trace

We use the analytic divided difference of the scalar nonlinearity to
linearize at 1. Only the one-variable function is analytic. The fields
on the chart may be merely smooth. Unique continuation is an explicit
hypothesis on the supplied operator.
-/

public section
namespace AnisoCalderon

open scoped ContDiff

/-- The removable singularity of the divided difference at 1, for every
real exponent. This also handles the zero coefficient case. -/
theorem sec7_divided_difference_proof (q : ℝ) :
    ∃ m : ℝ → ℝ, (∀ t > 0, AnalyticAt ℝ m t) ∧
      ∀ t > 0, t ^ q - t = (t - 1) * m t := by
  let g : ℝ → ℝ := fun t => Real.exp (Real.log t * q) - t
  have hg (t : ℝ) (ht : 0 < t) : AnalyticAt ℝ g t :=
    ((analyticAt_log ht).mul analyticAt_const).rexp.sub analyticAt_id
  refine ⟨dslope g 1, ?_, ?_⟩
  · intro t ht
    rcases eq_or_ne t 1 with rfl | hne
    · obtain ⟨p, hp⟩ := hg 1 one_pos
      exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
    · apply AnalyticAt.congr _ (dslope_eventuallyEq_slope_of_ne g hne).symm
      change AnalyticAt ℝ (slope g 1) t
      rw [show slope g 1 = (g - fun _ => g 1) / (id - fun _ => (1 : ℝ)) from
        funext (slope_def_field g 1)]
      exact ((hg t ht).sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
        (sub_ne_zero.mpr hne)
  · intro t ht
    have h1 : g 1 = 0 := by simp [g]
    rw [← smul_eq_mul, sub_smul_dslope, h1, sub_zero, Real.rpow_def_of_pos ht]

/-- The scalar trace identity in (7.5) implies the semilinear
equation (7.24). No division by the shifted trace occurs. -/
theorem eq_7_24_trace_equation_proof {n r : ℕ} (hn : 3 ≤ n) (hr : 0 < r)
    (J : (Matrix (Fin r) (Fin r) ℂ)ˣ) (Q₁ Q₂ : Matrix (Fin r) (Fin r) ℂ) (w f L c₀ lam : ℝ)
    (hf : f = Real.exp (((n : ℝ) - 2) / 2 * w))
    (h₁ : Q₁.trace.re = c₀ * r) (h₂ : Q₂.trace.re = c₀ * r)
    (h : Real.exp (2 * w) • (Q₂ - lam • (1 : Matrix (Fin r) (Fin r) ℂ)) =
      J⁻¹.val * (Q₁ - lam • (1 : Matrix (Fin r) (Fin r) ℂ)) * J.val -
        (f⁻¹ * L) • (1 : Matrix (Fin r) (Fin r) ℂ)) :
    L + (c₀ - lam) * (f ^ (((n : ℝ) + 2) / ((n : ℝ) - 2)) - f) = 0 := by
  have ht := sec7_trace_proof J Q₁ Q₂ _ _ _ h
  rw [h₁, h₂] at ht
  have hn' : (n : ℝ) - 2 ≠ 0 := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hp : 0 < f := hf.symm ▸ Real.exp_pos _
  have hpow : f ^ (((n : ℝ) + 2) / ((n : ℝ) - 2)) = Real.exp (2 * w) * f := by
    rw [Real.rpow_def_of_pos hp, hf, Real.log_exp, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hpow]
  field_simp at ht
  linear_combination ht

/-- Case 1 of local elimination, including zero potential and zero
frequency. The hypotheses start with (7.5) on a common chart. The
operator needs scalar unique continuation on the specified open patch
and the shift law only for the displayed conformal multiplier. -/
theorem sec7_constant_trace_proof {n r : ℕ} (hn : 3 ≤ n) (hr : 0 < r)
    (U U₀ : Set (Fin n → ℝ))
    (Δ : ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ)
    (hUC : ∀ u m : (Fin n → ℝ) → ℝ, ContDiffOn ℝ ∞ u U → ContDiffOn ℝ ∞ m U →
      (∀ x ∈ U, Δ u x + m x * u x = 0) → (∀ x ∈ U₀, u x = 0) → ∀ x ∈ U, u x = 0)
    (J : (Fin n → ℝ) → (Matrix (Fin r) (Fin r) ℂ)ˣ)
    (Q₁ Q₂ : (Fin n → ℝ) → Matrix (Fin r) (Fin r) ℂ)
    (w f : (Fin n → ℝ) → ℝ) (c lam : ℝ)
    (hwreg : ContDiffOn ℝ ∞ w U) (h₀ : ∀ x ∈ U₀, w x = 0)
    (hf : f = fun x => Real.exp (((n : ℝ) - 2) / 2 * w x))
    (hShift : ∀ x ∈ U, Δ (fun y => f y - 1) x = Δ f x)
    (h₁ : ∀ x ∈ U, (Q₁ x).trace.re = c * r)
    (h₂ : ∀ x ∈ U, (Q₂ x).trace.re = c * r)
    (h : ∀ x ∈ U, Real.exp (2 * w x) • (Q₂ x - lam • 1) =
      (J x)⁻¹.val * (Q₁ x - lam • 1) * (J x).val - ((f x)⁻¹ * Δ f x) • 1) :
    ∀ x ∈ U, w x = 0 ∧ Q₂ x = (J x)⁻¹.val * Q₁ x * (J x).val := by
  let q := ((n : ℝ) + 2) / ((n : ℝ) - 2)
  obtain ⟨m, hm, hdiff⟩ := sec7_divided_difference_proof q
  have hs : ContDiffOn ℝ ∞ f U := by rw [hf]; exact (contDiffOn_const.mul hwreg).exp
  have hp (x) : 0 < f x := by rw [hf]; exact Real.exp_pos _
  have heq (x) (hx : x ∈ U) : Δ f x + (c - lam) * ((f x) ^ q - f x) = 0 :=
    eq_7_24_trace_equation_proof hn hr (J x) (Q₁ x) (Q₂ x) (w x) (f x) (Δ f x) c lam
      (congrFun hf x) (h₁ x hx) (h₂ x hx) (h x hx)
  have hm' : ContDiffOn ℝ ∞ (m ∘ f) U := fun x hx =>
    (hm (f x) (hp x)).contDiffAt.comp_contDiffWithinAt x (hs x hx)
  have hz := hUC (fun x => f x - 1) (fun x => (c - lam) * m (f x))
    (hs.sub contDiffOn_const) (contDiffOn_const.mul hm') (by
      intro x hx
      rw [hShift x hx, mul_assoc, mul_comm (m (f x)), ← hdiff _ (hp x)]
      exact heq x hx) (by intro x hx; simp [hf, h₀ x hx])
  intro x hx
  have hx1 := sub_eq_zero.mp (hz x hx)
  have hw : w x = 0 := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have he := (Real.exp_eq_one_iff _).mp ((congrFun hf x).symm.trans hx1)
    exact (mul_eq_zero.mp he).resolve_left (by linarith)
  have hl := heq x hx
  simp [hx1] at hl
  refine ⟨hw, sec7_unshift_proof (J x) (Q₁ x) (Q₂ x) lam ?_⟩
  simpa only [hw, mul_zero, Real.exp_zero, one_smul, hl, zero_smul, sub_zero] using h x hx

end AnisoCalderon

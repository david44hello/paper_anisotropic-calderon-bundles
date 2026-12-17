-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# Conformal change and the two-frequency obstruction

All matrices act in local frames. The first potential is already pulled
back to the comparison domain. The two-frequency calculation uses the real
trace, so the two changes of frame may be different.
-/

public section
namespace AnisoCalderon

/-- Passing from the harmonic frames to the original frames in (7.16).
The scalar relating the frames cancels even for noncommuting matrices. -/
theorem eq_7_16_to_7_5_proof {r : ℕ} (F₁ F₂ J : (Matrix (Fin r) (Fin r) ℂ)ˣ)
    (V₁ V₂ : Matrix (Fin r) (Fin r) ℂ) (a f b : ℝ)
    (hJ : F₁.val = f • (J.val * F₂.val))
    (hV : a • (F₂⁻¹.val * V₂ * F₂.val) =
      F₁⁻¹.val * V₁ * F₁.val - b • (1 : Matrix (Fin r) (Fin r) ℂ)) :
    a • V₂ = J⁻¹.val * V₁ * J.val - b • (1 : Matrix (Fin r) (Fin r) ℂ) := by
  have hconj : F₁⁻¹.val * V₁ * F₁.val =
      F₂⁻¹.val * (J⁻¹.val * V₁ * J.val) * F₂.val := by
    apply (Units.mul_right_inj F₁).mp
    rw [mul_assoc F₁⁻¹.val, Units.mul_inv_cancel_left, hJ]
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, Units.mul_inv_cancel_left]
  rw [hconj] at hV
  have h := congrArg (fun Z => F₂.val * Z * F₂⁻¹.val) hV
  simpa only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc,
    Units.mul_inv, Units.mul_inv_cancel_left, mul_one, one_mul] using h

/-- Taking the real trace of (7.5) cancels the conjugation. -/
theorem sec7_trace_proof {r : ℕ} (J : (Matrix (Fin r) (Fin r) ℂ)ˣ)
    (Q₁ Q₂ : Matrix (Fin r) (Fin r) ℂ) (a b lam : ℝ)
    (h : a • (Q₂ - lam • 1) = J⁻¹.val * (Q₁ - lam • 1) * J.val - b • 1) :
    a * (Q₂.trace.re - lam * r) = Q₁.trace.re - lam * r - b * r := by
  have he := congrArg (fun Z => (Matrix.trace Z).re) h
  simpa only [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_units_conj',
    Matrix.trace_one, Fintype.card_fin, Complex.natCast_re, Complex.smul_re,
    Complex.sub_re, smul_eq_mul] using he

/-- In (7.5), once the multiplier is one and the correction is zero,
the original potentials are conjugate. -/
theorem sec7_unshift_proof {r : ℕ} (J : (Matrix (Fin r) (Fin r) ℂ)ˣ)
    (Q₁ Q₂ : Matrix (Fin r) (Fin r) ℂ) (lam : ℝ)
    (h : Q₂ - lam • 1 = J⁻¹.val * (Q₁ - lam • 1) * J.val) :
    Q₂ = J⁻¹.val * Q₁ * J.val := by
  rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, Units.inv_mul] at h
  exact sub_left_injective h

/-- After identifying the two base maps and scalar corrections, subtraction
of traces at distinct frequencies forces the real conformal exponent to vanish.
No relation between the two fiber maps is required. -/
theorem eq_7_31_omega_zero_proof {r : ℕ} (hr : 0 < r) (J₁ J₂ : (Matrix (Fin r) (Fin r) ℂ)ˣ)
    (Q₁ Q₂ : Matrix (Fin r) (Fin r) ℂ) (w b lam₁ lam₂ : ℝ) (hne : lam₁ ≠ lam₂)
    (h₁ : Real.exp (2 * w) • (Q₂ - lam₁ • (1 : Matrix (Fin r) (Fin r) ℂ)) =
      J₁⁻¹.val * (Q₁ - lam₁ • (1 : Matrix (Fin r) (Fin r) ℂ)) * J₁.val -
        b • (1 : Matrix (Fin r) (Fin r) ℂ))
    (h₂ : Real.exp (2 * w) • (Q₂ - lam₂ • (1 : Matrix (Fin r) (Fin r) ℂ)) =
      J₂⁻¹.val * (Q₁ - lam₂ • (1 : Matrix (Fin r) (Fin r) ℂ)) * J₂.val -
        b • (1 : Matrix (Fin r) (Fin r) ℂ)) :
    w = 0 := by
  have t₁ := sec7_trace_proof J₁ Q₁ Q₂ _ _ _ h₁
  have t₂ := sec7_trace_proof J₂ Q₁ Q₂ _ _ _ h₂
  have hprod : (Real.exp (2 * w) - 1) * ((lam₂ - lam₁) * (r : ℝ)) = 0 := by
    linear_combination t₁ - t₂
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hz := (mul_eq_zero.mp hprod).resolve_right (mul_ne_zero (sub_ne_zero.mpr hne.symm) hr')
  linarith [(Real.exp_eq_one_iff _).mp (sub_eq_zero.mp hz)]

end AnisoCalderon

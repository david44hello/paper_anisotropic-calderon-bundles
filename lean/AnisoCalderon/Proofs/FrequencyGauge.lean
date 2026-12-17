-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AnisoCalderon.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

/-! # Two-frequency boundary subtraction and harmonic-frame gauge algebra -/

public section
namespace AnisoCalderon

private theorem freq_subtract {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℂ)
    (u s lam₁ lam₂ : ℝ) :
    Real.exp (-2 * u) • (Q - lam₁ • 1 - s • 1) -
      Real.exp (-2 * u) • (Q - lam₂ • 1 - s • 1) =
      ((lam₂ - lam₁) * Real.exp (-2 * u)) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
  rw [← smul_sub, mul_comm (lam₂ - lam₁), mul_smul, sub_smul]
  congr 1
  abel

/-- Two-frequency normalization at the level of the boundary values. -/
theorem eq_2_9_two_frequency_proof {r : ℕ} (hr : 0 < r)
    (Q₁ Q₂ : Matrix (Fin r) (Fin r) ℂ) (u₁ u₂ s₁ s₂ lam₁ lam₂ : ℝ) (hne : lam₁ ≠ lam₂)
    (h₁ : Real.exp (-2 * u₁) • (Q₁ - lam₁ • (1 : Matrix (Fin r) (Fin r) ℂ) - s₁ • 1) =
      Real.exp (-2 * u₂) • (Q₂ - lam₁ • (1 : Matrix (Fin r) (Fin r) ℂ) - s₂ • 1))
    (h₂ : Real.exp (-2 * u₁) • (Q₁ - lam₂ • (1 : Matrix (Fin r) (Fin r) ℂ) - s₁ • 1) =
      Real.exp (-2 * u₂) • (Q₂ - lam₂ • (1 : Matrix (Fin r) (Fin r) ℂ) - s₂ • 1)) :
    Real.exp (-2 * u₁) • (Q₁ - lam₁ • (1 : Matrix (Fin r) (Fin r) ℂ) - s₁ • 1) -
        Real.exp (-2 * u₁) • (Q₁ - lam₂ • (1 : Matrix (Fin r) (Fin r) ℂ) - s₁ • 1) =
      ((lam₂ - lam₁) * Real.exp (-2 * u₁)) • (1 : Matrix (Fin r) (Fin r) ℂ) ∧
    u₁ = u₂ ∧ Q₁ - s₁ • (1 : Matrix (Fin r) (Fin r) ℂ) = Q₂ - s₂ • 1 := by
  have hfirst := freq_subtract Q₁ u₁ s₁ lam₁ lam₂
  refine ⟨hfirst, ?_⟩
  rw [h₁, h₂, freq_subtract] at hfirst
  let i : Fin r := ⟨0, hr⟩
  have hreal := congrArg (fun Z => (Z i i).re) hfirst
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, Complex.smul_re, Complex.one_re,
    smul_eq_mul, mul_one] at hreal
  have hu : u₁ = u₂ := by
    have ht := Real.exp_injective (mul_left_cancel₀ (sub_ne_zero.mpr hne.symm) hreal)
    linarith
  refine ⟨hu, ?_⟩
  rw [hu] at h₁
  have he := smul_right_injective _ (Real.exp_pos (-2 * u₂)).ne' h₁
  rw [sub_right_comm Q₁, sub_right_comm Q₂] at he
  exact sub_left_injective he

private theorem gauge_recover {n r : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : IsUnit G.det)
    (M : Fin n → Matrix (Fin r) (Fin r) ℂ) (i : Fin n) :
    ∑ l, G l i • (∑ k, G⁻¹ k l • M k) = M i := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, mul_comm (G _ i), ← Matrix.mul_apply,
    Matrix.nonsing_inv_mul G hG]
  simp [Matrix.one_apply, ite_smul]

/-- The inverse metric can be canceled before solving for the scalar gauge.
Matrix multiplication order is preserved throughout. -/
theorem eq_7_13_7_14_gauge_proof {n r : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : IsUnit G.det)
    (C₁ C₂ : Fin n → Matrix (Fin r) (Fin r) ℂ) (dφ Γ : Fin n → ℝ) (φ : ℝ)
    (h : ∀ l, (∑ i, G⁻¹ i l • (2 • (C₂ i + dφ i • (1 : Matrix (Fin r) (Fin r) ℂ)))) -
        Γ l • (1 : Matrix (Fin r) (Fin r) ℂ) =
      (∑ i, G⁻¹ i l • (2 • C₁ i)) - Γ l • (1 : Matrix (Fin r) (Fin r) ℂ)) :
    (∀ i, C₂ i = C₁ i - dφ i • (1 : Matrix (Fin r) (Fin r) ℂ)) ∧
    ∀ i, (-(Real.exp (-φ) * dφ i)) • (1 : Matrix (Fin r) (Fin r) ℂ) +
        C₁ i * (Real.exp (-φ) • (1 : Matrix (Fin r) (Fin r) ℂ)) -
        (Real.exp (-φ) • (1 : Matrix (Fin r) (Fin r) ℂ)) * C₂ i = 0 := by
  have he (l : Fin n) := sub_left_injective (h l)
  have hc (i) : C₂ i = C₁ i - dφ i • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    have hd : (2 : ℕ) • (C₂ i + dφ i • (1 : Matrix (Fin r) (Fin r) ℂ)) =
        (2 : ℕ) • C₁ i := by
      rw [← gauge_recover G hG (fun k => (2 : ℕ) • (C₂ k + dφ k • 1)) i,
          ← gauge_recover G hG (fun k => (2 : ℕ) • C₁ k) i]
      exact Finset.sum_congr rfl fun l _ => congrArg (fun Z => G l i • Z) (he l)
    apply eq_sub_iff_add_eq.mpr
    ext a b
    have hab := congrArg (fun Z => Z a b) hd
    simp only [two_smul, Matrix.add_apply] at hab
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by simpa only [two_mul, Matrix.add_apply] using hab)
  refine ⟨hc, fun i => ?_⟩
  rw [hc, mul_smul_comm, mul_one, smul_mul_assoc, one_mul, smul_sub, smul_smul, neg_smul]
  abel

end AnisoCalderon

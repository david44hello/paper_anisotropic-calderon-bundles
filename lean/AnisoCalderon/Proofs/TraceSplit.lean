-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AnisoCalderon.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.Abel

/-!
# The real trace splitting in Lemma 6.3

The real part is essential. Even at rank one, this projection retains
the imaginary part of the displacement.
-/

public section
namespace AnisoCalderon

/-- The real trace imposes exactly one real linear constraint. -/
theorem eq_6_11_finrank_V0_proof (r : ℕ) (hr : 0 < r) : Module.finrank ℝ (V0 r) = 2 * r ^ 2 - 1 := by
  let L := Complex.reLm.comp ((Matrix.traceLinearMap (Fin r) ℂ ℂ).restrictScalars ℝ)
  have h1 : L 1 = (r : ℝ) := by
    change (Matrix.trace (1 : Matrix (Fin r) (Fin r) ℂ)).re = _
    simp only [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  have hL : L ≠ 0 := by
    intro hz
    rw [hz, LinearMap.zero_apply] at h1
    exact (Nat.cast_ne_zero.mpr hr.ne') h1.symm
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hL
  rw [Module.finrank_matrix, Fintype.card_fin, Complex.finrank_real_complex,
    mul_comm _ 2, ← pow_two] at hd
  change Module.finrank ℝ (LinearMap.ker L) = _
  rw [← hd, Nat.add_sub_cancel]

private theorem qProj_real {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) :
    qProj r Z = Z - (Z.trace.re / (r : ℝ)) • 1 := by
  ext a b
  simp only [qProj, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

/-- Characterization of the projection, including uniqueness of the
decomposition into a real multiple of the identity and a member of V₀. -/
theorem sec6_projection_proof {r : ℕ} (hr : 0 < r)
    (Z : Matrix (Fin r) (Fin r) ℂ) :
    qProj r Z ∈ V0 r ∧ qProj r (qProj r Z) = qProj r Z ∧
    ∀ (d : ℝ) (W : Matrix (Fin r) (Fin r) ℂ), W ∈ V0 r → Z = d • 1 + W →
      d = Z.trace.re / r ∧ W = qProj r Z := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hz : (qProj r Z).trace.re = 0 := by
    rw [qProj_real, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Complex.sub_re, Complex.smul_re, Complex.natCast_re, smul_eq_mul, div_mul_cancel₀ _ hr',
      sub_self]
  refine ⟨hz, ?_, ?_⟩
  · rw [qProj_real (qProj r Z), hz, zero_div, zero_smul, sub_zero]
  · intro d W hw he
    change W.trace.re = 0 at hw
    have hd : d = Z.trace.re / r := by
      rw [he, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        Complex.add_re, Complex.smul_re, Complex.natCast_re, smul_eq_mul, hw, add_zero,
        mul_div_cancel_right₀ _ hr']
    exact ⟨hd, by rw [qProj_real, ← hd, he, add_sub_cancel_left]⟩

/-- Real-line cancellation at rank one. -/
theorem sec6_line_proof (Z : Matrix (Fin 1) (Fin 1) ℂ) :
    qProj 1 Z 0 0 = (Z 0 0).im * Complex.I := by
  simp only [qProj, Matrix.trace_fin_one, Nat.cast_one, div_one, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  exact sub_eq_iff_eq_add'.mpr (Complex.re_add_im _).symm

/-- Equation (6.12) from the coordinate displacement constraint (6.3)
and the prescribed traces of the coordinate derivatives. -/
theorem sec6_displacement_proof {n r : ℕ} (hr : 0 < r) (l : Fin n)
    (D P : Fin n → Matrix (Fin r) (Fin r) ℂ)
    (hp : ∀ i, (P i).trace.re = if i = l then (r : ℝ) else 0)
    (hzero : (∑ i, D i * P i).trace.re = 0) :
    (D l).trace.re / r = - (∑ i, qProj r (D i) * P i).trace.re / r := by
  have he : (∑ i, qProj r (D i) * P i) =
      (∑ i, D i * P i) - ∑ i, ((D i).trace.re / (r : ℝ)) • P i := by
    simp only [qProj_real, sub_mul, smul_mul_assoc, one_mul, Finset.sum_sub_distrib]
  rw [he, Matrix.trace_sub, Complex.sub_re, hzero, Matrix.trace_sum, Complex.re_sum]
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  simp [Matrix.trace_smul, hp, mul_ite, hr']

/-- Linearity, image, and the direct sum decomposition in (6.11). -/
theorem eq_6_11_q_split_proof (r : ℕ) (hr : 0 < r) :
    IsLinearMap ℝ (qProj r) ∧ (∀ Z, qProj r Z ∈ V0 r) ∧ (∀ W ∈ V0 r, qProj r W = W) ∧
      (∀ d : ℝ, qProj r (d • (1 : Matrix (Fin r) (Fin r) ℂ)) = 0) ∧
      ∀ D : Matrix (Fin r) (Fin r) ℂ,
        D = ((D.trace).re / r) • (1 : Matrix (Fin r) (Fin r) ℂ) + qProj r D ∧
        ∃! p : ℝ × Matrix (Fin r) (Fin r) ℂ,
          p.2 ∈ V0 r ∧ D = p.1 • (1 : Matrix (Fin r) (Fin r) ℂ) + p.2 := by
  have hi (Z : Matrix (Fin r) (Fin r) ℂ) : qProj r Z ∈ V0 r :=
    (sec6_projection_proof hr Z).1
  have hdec (D : Matrix (Fin r) (Fin r) ℂ) :
      D = (D.trace.re / (r : ℝ)) • 1 + qProj r D := by
    rw [qProj_real]; abel
  refine ⟨⟨?_, ?_⟩, hi, ?_, ?_, ?_⟩
  · intro X Y
    simp only [qProj_real, Matrix.trace_add, Complex.add_re, add_div, add_smul]
    abel
  · intro a X
    simp only [qProj_real, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, smul_sub,
      smul_smul, mul_div_assoc]
  · intro W hw
    change W.trace.re = 0 at hw
    rw [qProj_real, hw, zero_div, zero_smul, sub_zero]
  · intro d
    exact ((sec6_projection_proof hr (d • 1)).2.2 d 0 (Submodule.zero_mem _)
      (add_zero _).symm).2.symm
  · intro D
    refine ⟨hdec D, ⟨(D.trace.re / r, qProj r D), ⟨hi D, hdec D⟩, ?_⟩⟩
    rintro ⟨d,W⟩ ⟨hw,hd⟩
    exact Prod.ext ((sec6_projection_proof hr D).2.2 d W hw hd).1
      ((sec6_projection_proof hr D).2.2 d W hw hd).2

/-- The imaginary axis, including the purely real subcase. -/
theorem rem_6_4_rank_one_proof :
    (∀ Z : Matrix (Fin 1) (Fin 1) ℂ,
      qProj 1 Z = (((Z 0 0).im : ℂ) * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ∧
    (∀ Z : Matrix (Fin 1) (Fin 1) ℂ, Z ∈ V0 1 ↔ (Z 0 0).re = 0) ∧
    Module.finrank ℝ (V0 1) = 1 ∧
    (∀ Z ∈ V0 1, (Z 0 0).im = 0 → Z = 0) := by
  have hm (Z : Matrix (Fin 1) (Fin 1) ℂ) : Z ∈ V0 1 ↔ (Z 0 0).re = 0 := by
    change Z.trace.re = 0 ↔ _
    rw [Matrix.trace_fin_one]
  refine ⟨?_, hm, eq_6_11_finrank_V0_proof 1 one_pos, ?_⟩
  · intro Z
    ext i j
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      using sec6_line_proof Z
  · intro Z hz him
    ext i j
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    exact Complex.ext ((hm Z).mp hz) him

end AnisoCalderon

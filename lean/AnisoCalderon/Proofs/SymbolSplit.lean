-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AnisoCalderon.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith

/-!
# Lemma 2.1 and (2.5): the symbol split at a boundary point

The real quadratic form `v ↦ vᵀ M v` scales quadratically, positive definite matrices give a
positive form on nonzero vectors, and a symmetric matrix with vanishing quadratic form is zero
(polarization). From these, `eq_2_5_symbol_split_proof` derives `B = 0`, `T = θ k`, and the
formula for `C`.
-/

@[expose] public section

namespace AnisoCalderon
open Matrix

/-- The quadratic form `v ↦ v ⬝ᵥ (M *ᵥ v)` is homogeneous of degree two. -/
theorem H1_quad_smul {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (v : Fin m → ℝ) :
    (c • v) ⬝ᵥ (M *ᵥ (c • v)) = c * c * (v ⬝ᵥ (M *ᵥ v)) := by
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Normalizing a vector with positive `k`-norm gives a `k`-unit vector. -/
theorem H1_unit_of_pos {m : ℕ} (k : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ)
    (hq : 0 < v ⬝ᵥ (k *ᵥ v)) :
    ((Real.sqrt (v ⬝ᵥ (k *ᵥ v)))⁻¹ • v) ⬝ᵥ (k *ᵥ ((Real.sqrt (v ⬝ᵥ (k *ᵥ v)))⁻¹ • v)) = 1 := by
  rw [H1_quad_smul, ← mul_inv, Real.mul_self_sqrt hq.le, inv_mul_cancel₀ hq.ne']

/-- A real positive definite matrix gives a positive quadratic form on nonzero vectors. -/
theorem H1_posDef_pos {m : ℕ} {k : Matrix (Fin m) (Fin m) ℝ} (hk : k.PosDef) {v : Fin m → ℝ}
    (hv : v ≠ 0) : 0 < v ⬝ᵥ (k *ᵥ v) := by
  have h := hk.dotProduct_mulVec_pos hv
  rwa [star_trivial] at h

/-- Polarization: a symmetric real matrix whose quadratic form vanishes is zero. -/
theorem H1_symm_eq_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : ∀ i j, M i j = M j i)
    (h : ∀ v : Fin m → ℝ, v ⬝ᵥ (M *ᵥ v) = 0) : M = 0 := by
  have hdiag : ∀ i, M i i = 0 := by
    intro i
    have hi := h (Pi.single i 1)
    simpa only [mulVec_single_one, single_dotProduct, col_apply, one_mul] using hi
  ext i j
  have hij := h (Pi.single i 1 + Pi.single j 1)
  simp only [mulVec_add, dotProduct_add, add_dotProduct, mulVec_single_one, single_dotProduct,
    col_apply, one_mul] at hij
  rw [Matrix.zero_apply]
  linarith [hdiag i, hdiag j, hM i j]

/-- Scaling `v` by a real `c` scales `∑ₐ vᵃ Bₐ` by `c`. -/
theorem H1_sum_smul {m r : ℕ} (B : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (v : Fin m → ℝ) :
    ∑ a, (((c • v) a : ℝ) : ℂ) • B a = (c : ℂ) • ∑ a, ((v a : ℝ) : ℂ) • B a := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul]

/-- Evaluating `∑ₐ vᵃ Bₐ` at the coordinate vector `e_a` gives `B a`. -/
theorem H1_sum_single {m r : ℕ} (B : Fin m → Matrix (Fin r) (Fin r) ℂ) (a : Fin m) :
    ∑ b, (((Pi.single a (1 : ℝ) : Fin m → ℝ) b : ℝ) : ℂ) • B b = B a := by
  rw [Fintype.sum_eq_single a (fun b hb => by simp [hb])]
  simp

/-- Step (i): `∑ₐ vᵃ Bₐ = 0` for every `k`-unit `v` (compare `v` with `-v`). -/
theorem H1_sum_unit_zero {m r : ℕ} (k T : Matrix (Fin m) (Fin m) ℝ)
    (B : Fin m → Matrix (Fin r) (Fin r) ℂ) (C : Matrix (Fin r) (Fin r) ℂ)
    (h22 : ∀ v : Fin m → ℝ, v ⬝ᵥ (k *ᵥ v) = 1 →
      ((((k⁻¹ * T).trace - v ⬝ᵥ (T *ᵥ v)) / 4 : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)
        - Complex.I • (∑ a, (v a : ℂ) • B a) + C = 0)
    (v : Fin m → ℝ) (hv : v ⬝ᵥ (k *ᵥ v) = 1) : ∑ a, ((v a : ℝ) : ℂ) • B a = 0 := by
  have hv' : (-v) ⬝ᵥ (k *ᵥ (-v)) = 1 := by
    rw [mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, hv]
  have hTneg : (-v) ⬝ᵥ (T *ᵥ (-v)) = v ⬝ᵥ (T *ᵥ v) := by
    rw [mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  have hSneg : ∑ a, (((-v) a : ℝ) : ℂ) • B a = -∑ a, ((v a : ℝ) : ℂ) • B a := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.neg_apply, Complex.ofReal_neg, neg_smul]
  have e1 := h22 v hv
  have e2 := h22 (-v) hv'
  rw [hTneg, hSneg] at e2
  have h2 : ((2 : ℂ) * Complex.I) • ∑ a, ((v a : ℝ) : ℂ) • B a = 0 := by
    linear_combination (norm := module) e2 - e1
  rcases smul_eq_zero.mp h2 with h | h
  · exact absurd h (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · exact h

/-- Step (i), continued: by homogeneity, `∑ₐ vᵃ Bₐ = 0` for every `v`, hence `B = 0`. -/
theorem H1_B_zero {m r : ℕ} (k : Matrix (Fin m) (Fin m) ℝ) (hk : k.PosDef)
    (B : Fin m → Matrix (Fin r) (Fin r) ℂ)
    (hunit : ∀ v : Fin m → ℝ, v ⬝ᵥ (k *ᵥ v) = 1 → ∑ a, ((v a : ℝ) : ℂ) • B a = 0) :
    B = 0 := by
  have hS : ∀ v : Fin m → ℝ, ∑ a, ((v a : ℝ) : ℂ) • B a = 0 := by
    intro v
    by_cases hv0 : v = 0
    · subst hv0
      simp
    · have hq := H1_posDef_pos hk hv0
      have hw := hunit _ (H1_unit_of_pos k v hq)
      rw [H1_sum_smul] at hw
      rcases smul_eq_zero.mp hw with h | h
      · exact absurd h (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hq).ne'))
      · exact h
  funext a
  rw [Pi.zero_apply, ← H1_sum_single B a]
  exact hS _

/-- Step (ii): if `v ⬝ᵥ (T *ᵥ v)` takes the same value `θ` on all `k`-unit vectors, then
`T = θ • k`. -/
theorem H1_T_eq_smul {m : ℕ} (k T : Matrix (Fin m) (Fin m) ℝ) (hk : k.PosDef) (hT : T.IsSymm)
    (θ : ℝ) (hθ : ∀ v : Fin m → ℝ, v ⬝ᵥ (k *ᵥ v) = 1 → v ⬝ᵥ (T *ᵥ v) = θ) : T = θ • k := by
  have hquad : ∀ v : Fin m → ℝ, v ⬝ᵥ (T *ᵥ v) = θ * (v ⬝ᵥ (k *ᵥ v)) := by
    intro v
    by_cases hv0 : v = 0
    · subst hv0
      simp
    · have hq := H1_posDef_pos hk hv0
      have hw := hθ _ (H1_unit_of_pos k v hq)
      rw [H1_quad_smul, ← mul_inv, Real.mul_self_sqrt hq.le] at hw
      rw [← hw, mul_comm (v ⬝ᵥ (k *ᵥ v))⁻¹, mul_assoc, inv_mul_cancel₀ hq.ne', mul_one]
  have hsymm : ∀ i j, (T - θ • k) i j = (T - θ • k) j i := by
    intro i j
    have hTij := hT.apply i j
    have hkij := hk.isHermitian.apply i j
    rw [star_trivial] at hkij
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hTij, hkij]
  have hzero := H1_symm_eq_zero (T - θ • k) hsymm (fun v => by
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, hquad, sub_self])
  exact sub_eq_zero.mp hzero

/-- Lemma 2.1 and (2.5). -/
theorem eq_2_5_symbol_split_proof {m r : ℕ} (hm : 2 ≤ m) (hr : 0 < r)
    (k T : Matrix (Fin m) (Fin m) ℝ) (hk : k.PosDef) (hT : T.IsSymm)
    (B : Fin m → Matrix (Fin r) (Fin r) ℂ) (C : Matrix (Fin r) (Fin r) ℂ)
    (h22 : ∀ v : Fin m → ℝ, v ⬝ᵥ (k *ᵥ v) = 1 →
      ((((k⁻¹ * T).trace - v ⬝ᵥ (T *ᵥ v)) / 4 : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)
        - Complex.I • (∑ a, (v a : ℂ) • B a) + C = 0) :
    B = 0 ∧ ∃ θ : ℝ, T = θ • k ∧
      C = ((-(((m : ℝ) - 1) / 4 * θ) : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) ∧
      (C = 0 → θ = 0) := by
  have hunit := H1_sum_unit_zero k T B C h22
  have hB : B = 0 := H1_B_zero k hk B hunit
  -- With `∑ₐ vᵃ Bₐ = 0`, (2.2) reads `¼(tr_k T − T(v,v)) I_r + C = 0` for `k`-unit `v`.
  have h22' : ∀ v : Fin m → ℝ, v ⬝ᵥ (k *ᵥ v) = 1 →
      ((((k⁻¹ * T).trace - v ⬝ᵥ (T *ᵥ v)) / 4 : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)
        + C = 0 := by
    intro v hv
    have e := h22 v hv
    rwa [hunit v hv, smul_zero, sub_zero] at e
  -- Read the `(i₀, i₀)` entry: `T(v,v)` is the same for all `k`-unit `v`.
  let i0 : Fin r := ⟨0, hr⟩
  have hentry : ∀ v : Fin m → ℝ, v ⬝ᵥ (k *ᵥ v) = 1 →
      ((((k⁻¹ * T).trace - v ⬝ᵥ (T *ᵥ v)) / 4 : ℝ) : ℂ) = -C i0 i0 := by
    intro v hv
    have e := congrFun (congrFun (h22' v hv) i0) i0
    simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at e
    exact eq_neg_of_add_eq_zero_left e
  obtain ⟨u0, hu0⟩ : ∃ u : Fin m → ℝ, u ⬝ᵥ (k *ᵥ u) = 1 := by
    have he0 : (Pi.single (⟨0, by omega⟩ : Fin m) (1 : ℝ) : Fin m → ℝ) ≠ 0 := by
      intro h
      have h0 := congrFun h ⟨0, by omega⟩
      simp at h0
    exact ⟨_, H1_unit_of_pos k _ (H1_posDef_pos hk he0)⟩
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = u0 ⬝ᵥ (T *ᵥ u0) := ⟨_, rfl⟩
  have hθ : ∀ v : Fin m → ℝ, v ⬝ᵥ (k *ᵥ v) = 1 → v ⬝ᵥ (T *ᵥ v) = θ := by
    intro v hv
    have e := Complex.ofReal_inj.mp ((hentry v hv).trans (hentry u0 hu0).symm)
    rw [hθdef]
    linarith
  have hTθ : T = θ • k := H1_T_eq_smul k T hk hT θ hθ
  -- Step (iii): `tr(k⁻¹ T) = θ m`, which gives `C`.
  have hkinv : k⁻¹ * k = 1 :=
    Matrix.nonsing_inv_mul k ((Matrix.isUnit_iff_isUnit_det k).mp hk.isUnit)
  have htr : (k⁻¹ * T).trace = θ * m := by
    rw [hTθ, Matrix.mul_smul, hkinv, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul]
  have hC : C = ((-(((m : ℝ) - 1) / 4 * θ) : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    have e := h22' u0 hu0
    rw [htr, hθ u0 hu0] at e
    have hscal : ((-(((m : ℝ) - 1) / 4 * θ) : ℝ) : ℂ) = -(((θ * m - θ) / 4 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hscal, neg_smul]
    exact eq_neg_of_add_eq_zero_right e
  refine ⟨hB, θ, hTθ, hC, fun hC0 => ?_⟩
  -- Step (iv): `C = 0` forces `(m - 1) θ / 4 = 0`, and `m ≥ 2`.
  have e := congrFun (congrFun (hC.symm.trans hC0) i0) i0
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply] at e
  have e' : -(((m : ℝ) - 1) / 4 * θ) = 0 := Complex.ofReal_eq_zero.mp e
  have hm1 : (0 : ℝ) < ((m : ℝ) - 1) / 4 := by
    have h2m : (2 : ℝ) ≤ m := by exact_mod_cast hm
    apply div_pos <;> linarith
  have hprod : ((m : ℝ) - 1) / 4 * θ = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h | h
  · linarith
  · exact h

end AnisoCalderon

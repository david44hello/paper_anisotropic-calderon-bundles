-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AnisoCalderon.Defs
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

/-!
# Lemma 6.5: a homogeneous cubic conformal-Killing field on `ℝⁿ`, `n ≥ 3`, vanishes

Route (paper, proof of Lemma 6.5): with `σ = (1/n) div Z`, the cyclic combination of derivatives of
`∂ᵢZⱼ + ∂ⱼZᵢ = 2δᵢⱼσ` gives `∂ᵢ∂ⱼZₖ = δⱼₖ∂ᵢσ + δᵢₖ∂ⱼσ - δᵢⱼ∂ₖσ`; its divergence in `k` gives
`n ∂ᵢ∂ⱼσ = 2 ∂ᵢ∂ⱼσ - δᵢⱼ Δσ`; the trace gives `(2n - 2) Δσ = 0`, hence `Δσ = 0` and `∂ᵢ∂ⱼσ = 0`, so
all third partials of every `Zₖ` vanish. Euler's identity for homogeneous polynomials
(`IsHomogeneous.sum_X_mul_pderiv`), applied in degrees 1, 2, 3, then forces `Zₖ = 0`.
-/

@[expose] public section

namespace AnisoCalderon
open Matrix MvPolynomial

/-- A homogeneous polynomial of positive degree all of whose first partials vanish is zero
(Euler's identity `∑ Xᵢ ∂ᵢp = d • p`, characteristic zero). -/
theorem H2_eq_zero_of_pderiv_eq_zero {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) (hd : d ≠ 0) (h : ∀ i, pderiv i p = 0) : p = 0 := by
  have e := hp.sum_X_mul_pderiv
  simp only [h, mul_zero, Finset.sum_const_zero] at e
  rw [nsmul_eq_mul, ← map_natCast (C : ℝ →+* MvPolynomial (Fin n) ℝ)] at e
  rcases mul_eq_zero.mp e.symm with h' | h'
  · exact absurd (Nat.cast_eq_zero.mp (C_eq_zero.mp h')) hd
  · exact h'

/-- A partial derivative commutes with a guarded value `if c then a else 0`. -/
theorem H2_pderiv_ite {n : ℕ} (l : Fin n) (c : Prop) [Decidable c] (a : MvPolynomial (Fin n) ℝ) :
    pderiv l (if c then a else 0) = if c then pderiv l a else 0 := by
  split_ifs <;> simp

theorem lem_6_5_cubic_vanishes_proof {n : ℕ} (hn : 3 ≤ n) (Z : Fin n → MvPolynomial (Fin n) ℝ)
    (hZ : ∀ k, (Z k).IsHomogeneous 3)
    (hCK : ∀ i j, pderiv i (Z j) + pderiv j (Z i) =
      if i = j then 2 * (C ((n : ℝ)⁻¹) * ∑ k, pderiv k (Z k)) else 0) :
    Z = 0 := by
  set s := ∑ k, pderiv k (Z k) with hs_def
  set σ := C ((n : ℝ)⁻¹) * s with hσ_def
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hsσ : s = C (n : ℝ) * σ := by
    rw [hσ_def, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hn0, C_1, one_mul]
  have h2ne : (2 : MvPolynomial (Fin n) ℝ) ≠ 0 := by
    rw [← map_ofNat (C : ℝ →+* MvPolynomial (Fin n) ℝ) 2, Ne, C_eq_zero]
    norm_num
  -- Step 1: `∂ᵢ∂ⱼZₖ = δⱼₖ ∂ᵢσ + δᵢₖ ∂ⱼσ - δᵢⱼ ∂ₖσ`.
  have h1 : ∀ i j k, pderiv i (pderiv j (Z k)) =
      (if j = k then pderiv i σ else 0) + (if i = k then pderiv j σ else 0)
        - (if i = j then pderiv k σ else 0) := by
    intro i j k
    have e : (2 : MvPolynomial (Fin n) ℝ) * pderiv i (pderiv j (Z k)) =
        pderiv i (pderiv j (Z k) + pderiv k (Z j)) + pderiv j (pderiv i (Z k) + pderiv k (Z i))
          - pderiv k (pderiv i (Z j) + pderiv j (Z i)) := by
      simp only [map_add]
      rw [pderiv_comm j i (Z k), pderiv_comm k i (Z j), pderiv_comm k j (Z i)]
      ring
    have h2d : ∀ l, pderiv l (2 : MvPolynomial (Fin n) ℝ) = 0 := fun l => by
      rw [← map_ofNat (C : ℝ →+* MvPolynomial (Fin n) ℝ) 2, pderiv_C]
    rw [hCK j k, hCK i k, hCK i j] at e
    simp only [H2_pderiv_ite, Derivation.leibniz, smul_eq_mul, h2d, mul_zero, add_zero] at e
    apply mul_left_cancel₀ h2ne
    rw [e]
    split_ifs <;> ring
  -- Step 2: `n ∂ᵢ∂ⱼσ = 2 ∂ᵢ∂ⱼσ - δᵢⱼ Δσ`.
  set Δ := ∑ k, pderiv k (pderiv k σ) with hΔ_def
  have h2 : ∀ i j, C (n : ℝ) * pderiv i (pderiv j σ) =
      2 * pderiv i (pderiv j σ) - (if i = j then Δ else 0) := by
    intro i j
    have e1 : C (n : ℝ) * pderiv i (pderiv j σ) = ∑ k, pderiv k (pderiv i (pderiv j (Z k))) := by
      rw [← pderiv_C_mul, ← pderiv_C_mul, ← hsσ, hs_def, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pderiv_comm j k, pderiv_comm i k]
    rw [e1]
    simp only [h1, map_add, map_sub, H2_pderiv_ite, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, ← hΔ_def]
      ring
    · simp only [hij, ite_false, Finset.sum_const_zero]
      rw [pderiv_comm j i σ]
      ring
  -- Step 3: the trace gives `(2n - 2) Δσ = 0`, hence `Δσ = 0`.
  have hΔ : Δ = 0 := by
    have e : ∑ i, C (n : ℝ) * pderiv i (pderiv i σ) = ∑ i, (2 * pderiv i (pderiv i σ) - Δ) :=
      Finset.sum_congr rfl fun i _ => by rw [h2 i i]; simp
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← hΔ_def, nsmul_eq_mul,
      ← map_natCast (C : ℝ →+* MvPolynomial (Fin n) ℝ)] at e
    have e2 : C (2 * (n : ℝ) - 2) * Δ = 0 := by
      rw [map_sub, map_mul, map_ofNat]
      linear_combination e
    rcases mul_eq_zero.mp e2 with h | h
    · exfalso
      rw [C_eq_zero] at h
      linarith
    · exact h
  -- Step 4: every second partial of `σ` vanishes.
  have hσ2 : ∀ i j, pderiv i (pderiv j σ) = 0 := by
    intro i j
    have e := h2 i j
    rw [hΔ, ite_self, sub_zero] at e
    have e2 : C ((n : ℝ) - 2) * pderiv i (pderiv j σ) = 0 := by
      rw [map_sub, map_ofNat]
      linear_combination e
    rcases mul_eq_zero.mp e2 with h | h
    · exfalso
      rw [C_eq_zero] at h
      linarith
    · exact h
  -- Step 5: every third partial of every `Zₖ` vanishes.
  have h3 : ∀ l i j k, pderiv l (pderiv i (pderiv j (Z k))) = 0 := by
    intro l i j k
    rw [h1]
    simp only [map_add, map_sub, H2_pderiv_ite, hσ2, ite_self, add_zero, sub_zero]
  -- Step 6: Euler's identity in degrees 1, 2, 3.
  funext k
  have hk3 := hZ k
  have hD2 : ∀ i j, pderiv i (pderiv j (Z k)) = 0 := fun i j =>
    H2_eq_zero_of_pderiv_eq_zero (hk3.pderiv.pderiv) (by norm_num) (fun l => h3 l i j k)
  have hD1 : ∀ j, pderiv j (Z k) = 0 := fun j =>
    H2_eq_zero_of_pderiv_eq_zero hk3.pderiv (by norm_num) (fun i => hD2 i j)
  rw [Pi.zero_apply]
  exact H2_eq_zero_of_pderiv_eq_zero hk3 (by norm_num) hD1

end AnisoCalderon

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AnisoCalderon.Proofs.ConformalDerivatives
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.FieldSimp

/-!
# Conformal change of Christoffel symbols

Differentiate the rescaled metric entry by entry. The two inverse-metric
contractions of its derivative give the two Kronecker delta terms.
Contracting the last metric term gives the dimension.
-/

public section
namespace AnisoCalderon

private theorem rescale_inv {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hg : G.PosDef)
    (w : ℝ) : (Real.exp (2 * w) • G)⁻¹ = Real.exp (-2 * w) • G⁻¹ := by
  let := invertibleOfNonzero (Real.exp_pos (2 * w)).ne'
  rw [Matrix.inv_smul G _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'), invOf_eq_inv,
    neg_mul, Real.exp_neg]

private theorem metric_contraction {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hg : G.PosDef) (a b : Fin n) :
    (∑ l, G⁻¹ a l * G l b) = if a = b then (1 : ℝ) else 0 := by
  rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),
    Matrix.one_apply]

private theorem pd_scaled_metric {n : ℕ} (g : Pt n → Matrix (Fin n) (Fin n) ℝ)
    (w : Pt n → ℝ) (x : Pt n) (hg : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x)
    (hw : DifferentiableAt ℝ w x) (i a b : Fin n) :
    pd i (fun y => Real.exp (2 * w y) * g y a b) x =
      Real.exp (2 * w x) * (pd i (fun y => g y a b) x + 2 * pd i w x * g x a b) := by
  have h2 := hw.const_mul (2 : ℝ)
  have hd : pd i (fun y => 2 * w y) x = 2 * pd i w x := by
    simp only [pd, fderiv_const_mul hw, _root_.smul_apply, smul_eq_mul]
  rw [pd_real_mul i h2.exp (hg a b), pd_real_exp i h2, hd]
  ring

/-- Coordinate form of the conformal connection difference (7.17). -/
theorem conformal_christoffel_diff {n : ℕ} (g : Pt n → Matrix (Fin n) (Fin n) ℝ)
    (w : Pt n → ℝ) (x : Pt n) (hpos : (g x).PosDef)
    (hg : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x)
    (hw : DifferentiableAt ℝ w x) (k a b : Fin n) :
    christoffel (fun y => Real.exp (2 * w y) • g y) k a b x =
      christoffel g k a b x + (if k = b then 1 else 0) * pd a w x +
        (if k = a then 1 else 0) * pd b w x -
        g x a b * (∑ l, (g x)⁻¹ k l * pd l w x) := by
  unfold christoffel
  rw [rescale_inv _ hpos, ← metric_contraction _ hpos k b, ← metric_contraction _ hpos k a]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pd_scaled_metric g w x hg hw, pd_scaled_metric g w x hg hw,
    pd_scaled_metric g w x hg hw, neg_mul, Real.exp_neg]
  have hne := (Real.exp_pos (2 * w x)).ne'
  field_simp
  ring

private theorem contracted_metric {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hg : G.PosDef) :
    ∑ a, ∑ b, G⁻¹ a b * G a b = (n : ℝ) := by
  have h (a : Fin n) : ∑ b, G⁻¹ a b * G a b = 1 := by
    convert metric_contraction G hg a a using 1
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [hg.isHermitian.isSymm.apply a b]
    · simp
  simp [h]

/-- The contracted Christoffel transformation (7.11). -/
theorem eq_7_11_christoffel_trace_proof {n : ℕ} (g₁ : Pt n → Matrix (Fin n) (Fin n) ℝ) (w : Pt n → ℝ)
    (x : Pt n) (hpos : (g₁ x).PosDef) (hg : ∀ a b, DifferentiableAt ℝ (fun y => g₁ y a b) x)
    (hw : DifferentiableAt ℝ w x) (k : Fin n) :
    ∑ a, ∑ b, (Real.exp (2 * w x) • g₁ x)⁻¹ a b *
        christoffel (fun y => Real.exp (2 * w y) • g₁ y) k a b x =
      Real.exp (-2 * w x) * (∑ a, ∑ b, (g₁ x)⁻¹ a b * christoffel g₁ k a b x -
        ((n : ℝ) - 2) * ∑ l, (g₁ x)⁻¹ k l * pd l w x) := by
  let d := fun i => pd i w x
  let G := g₁ x
  have h₁ : (∑ a, ∑ b, G⁻¹ a b * ((if k = b then 1 else 0) * d a)) =
      ∑ l, G⁻¹ k l * d l := by
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [ite_mul, mul_ite, hpos.inv.isHermitian.isSymm.apply k l, G]
  have h₂ : (∑ a, ∑ b, G⁻¹ a b * ((if k = a then 1 else 0) * d b)) =
      ∑ l, G⁻¹ k l * d l := by
    rw [Finset.sum_comm]
    simp [ite_mul, mul_ite]
  have h₃ (u : ℝ) : (∑ a, ∑ b, G⁻¹ a b * (G a b * u)) = n * u := by
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    rw [contracted_metric G hpos]
  rw [rescale_inv _ hpos]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [conformal_christoffel_diff g₁ w x hpos hg hw, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h₁, h₂, h₃]
  dsimp only [d, G]
  ring

end AnisoCalderon

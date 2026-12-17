-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AnisoCalderon.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Ring

/-! # Coordinate chain and product rules in a harmonic frame -/

public section
namespace AnisoCalderon
open scoped Topology ContDiff

theorem pd_real_exp {n : ℕ} (i : Fin n) {x : Pt n} {φ : Pt n → ℝ}
    (hφ : DifferentiableAt ℝ φ x) :
    pd i (fun y => Real.exp (φ y)) x = Real.exp (φ x) * pd i φ x := by
  simp only [pd, hφ.hasFDerivAt.exp.fderiv, _root_.smul_apply, smul_eq_mul]

theorem pd_real_mul {n : ℕ} (i : Fin n) {x : Pt n} {u v : Pt n → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    pd i (fun y => u y * v y) x = u x * pd i v x + v x * pd i u x := by
  simp only [pd, fderiv_fun_mul hu hv, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]

private theorem pd_pd_exp {n : ℕ} (i j : Fin n) {x : Pt n} {φ : Pt n → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) :
    pd i (pd j (fun y => Real.exp (φ y))) x =
      Real.exp (φ x) * (pd i (pd j φ) x + pd i φ x * pd j φ x) := by
  have hf := hφ.differentiableAt (by decide)
  have he : pd j (fun y => Real.exp (φ y)) =ᶠ[𝓝 x] fun y => Real.exp (φ y) * pd j φ y := by
    filter_upwards [hφ.eventually (by simp)] with y hy
    exact pd_real_exp j (hy.differentiableAt (by decide))
  have hd : ContDiffAt ℝ 1 (fderiv ℝ φ) x := hφ.fderiv_right (by exact le_refl 2)
  have hj : DifferentiableAt ℝ (pd j φ) x :=
    (hd.clm_apply (contDiffAt_const (c := Pi.single j 1))).differentiableAt_one
  have hs : pd i (pd j (fun y => Real.exp (φ y))) x =
      pd i (fun y => Real.exp (φ y) * pd j φ y) x := by
    exact DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) (Pi.single i 1)
  rw [hs, pd_real_mul i hf.exp hj, pd_real_exp i hf]
  ring

/-- The exponential change of dependent variable in (7.15). -/
theorem eq_7_15_exp_laplacian_proof {n : ℕ} (g : Pt n → Matrix (Fin n) (Fin n) ℝ) (φ : Pt n → ℝ)
    (x : Pt n) (hφ : ContDiffAt ℝ 2 φ x) :
    lapLB g (fun y => Real.exp (φ y)) x =
      Real.exp (φ x) * (lapLB g φ x + ∑ i, ∑ j, (g x)⁻¹ i j * pd i φ x * pd j φ x) := by
  have hf := hφ.differentiableAt (by decide)
  have hc (i j : Fin n) :
      (∑ k, christoffel g k i j x * pd k (fun y => Real.exp (φ y)) x) =
      Real.exp (φ x) * ∑ k, christoffel g k i j x * pd k φ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [pd_real_exp k hf]; ring
  unfold lapLB
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hc, pd_pd_exp i j hφ]
  ring

end AnisoCalderon

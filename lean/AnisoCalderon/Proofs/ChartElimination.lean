-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AnisoCalderon.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import AnisoCalderon.Proofs.TraceElimination
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Local elimination with the coordinate Laplace–Beltrami operator

The identities are imposed after pullback to a single chart. In particular,
the two-frequency statement begins after the base maps have been identified.
-/

public section
namespace AnisoCalderon

open scoped ContDiff Topology

/-- Constant shifts disappear under both partial differentiations. -/
theorem sec7_lap_shift_proof {n : ℕ} (g : Pt n → Matrix (Fin n) (Fin n) ℝ)
    (u : Pt n → ℝ) (c : ℝ) :
    lapLB g (fun y => u y - c) = lapLB g u := by
  have he (i : Fin n) : pd i (fun y => u y - c) = pd i u := by
    funext x
    simp only [pd, fderiv_sub_const]
  funext x
  simp only [lapLB, he]

/-- The correction vanishes at points where the multiplier is constant
on a neighborhood. Pointwise equality alone would not suffice. -/
theorem sec7_lap_local_const_proof {n : ℕ} (g : Pt n → Matrix (Fin n) (Fin n) ℝ)
    (u : Pt n → ℝ) (x : Pt n) (c : ℝ) (hu : ∀ᶠ y in 𝓝 x, u y = c) :
    lapLB g u x = 0 := by
  have h : u =ᶠ[𝓝 x] fun _ => c := hu
  have hd (i : Fin n) : pd i u =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    simp only [pd, hy, fderiv_const_apply, zero_apply]
  have hdd (i j : Fin n) : pd i (pd j u) x = 0 := by
    simp only [pd, (hd j).fderiv_eq (𝕜 := ℝ), fderiv_const_apply,
      zero_apply]
  have hv (i : Fin n) : pd i u x = 0 := (hd i).eq_of_nhds
  simp [lapLB, hdd, hv]

/-- Constant normalized trace in an actual coordinate metric. The sole
continuation input is the scalar property of this Laplacian. -/
theorem sec7_chart_constant_trace_proof {n r : ℕ} (hn : 3 ≤ n) (hr : 0 < r)
    (g : Pt n → Matrix (Fin n) (Fin n) ℝ) (U V : Set (Pt n))
    (hUC : EllipticUCP g U) (hV : IsOpen V) (hVne : V.Nonempty) (hsub : V ⊆ U)
    (J : Pt n → (Matrix (Fin r) (Fin r) ℂ)ˣ)
    (Q₁ Q₂ : Pt n → Matrix (Fin r) (Fin r) ℂ)
    (w f : Pt n → ℝ) (c lam : ℝ)
    (hw : ContDiffOn ℝ ∞ w U) (h₀ : ∀ x ∈ V, w x = 0)
    (hf : f = fun x => Real.exp (((n : ℝ) - 2) / 2 * w x))
    (h₁ : ∀ x ∈ U, (Q₁ x).trace.re = c * r)
    (h₂ : ∀ x ∈ U, (Q₂ x).trace.re = c * r)
    (h : ∀ x ∈ U, Real.exp (2 * w x) • (Q₂ x - lam • 1) =
      (J x)⁻¹.val * (Q₁ x - lam • 1) * (J x).val - ((f x)⁻¹ * lapLB g f x) • 1) :
    ∀ x ∈ U, w x = 0 ∧ Q₂ x = (J x)⁻¹.val * Q₁ x * (J x).val := by
  exact sec7_constant_trace_proof hn hr U V (lapLB g)
    (fun u m hu hm he => hUC m u hm hu he V hV hVne hsub)
    J Q₁ Q₂ w f c lam hw h₀ hf
    (fun x _ => congrFun (sec7_lap_shift_proof g f 1) x) h₁ h₂ h

/-- Case 3 on the common chart after base alignment. Traces eliminate
the factor first. Local constancy then removes the Laplacian and gives
conjugacy for both independent choices of the fiber identification. -/
theorem sec7_chart_two_frequency_proof {n r : ℕ} (hr : 0 < r)
    (g : Pt n → Matrix (Fin n) (Fin n) ℝ) (U : Set (Pt n)) (hU : IsOpen U)
    (J₁ J₂ : Pt n → (Matrix (Fin r) (Fin r) ℂ)ˣ)
    (Q₁ Q₂ : Pt n → Matrix (Fin r) (Fin r) ℂ)
    (w f : Pt n → ℝ) (lam₁ lam₂ : ℝ) (hne : lam₁ ≠ lam₂)
    (hf : ∀ x ∈ U, f x = Real.exp (((n : ℝ) - 2) / 2 * w x))
    (h₁ : ∀ x ∈ U, Real.exp (2 * w x) • (Q₂ x - lam₁ • 1) =
      (J₁ x)⁻¹.val * (Q₁ x - lam₁ • 1) * (J₁ x).val - ((f x)⁻¹ * lapLB g f x) • 1)
    (h₂ : ∀ x ∈ U, Real.exp (2 * w x) • (Q₂ x - lam₂ • 1) =
      (J₂ x)⁻¹.val * (Q₁ x - lam₂ • 1) * (J₂ x).val - ((f x)⁻¹ * lapLB g f x) • 1) :
    ∀ x ∈ U, w x = 0 ∧ Q₂ x = (J₁ x)⁻¹.val * Q₁ x * (J₁ x).val ∧
      Q₂ x = (J₂ x)⁻¹.val * Q₁ x * (J₂ x).val := by
  have hw (x) (hx : x ∈ U) : w x = 0 :=
    eq_7_31_omega_zero_proof hr (J₁ x) (J₂ x) (Q₁ x) (Q₂ x) (w x) _ _ _
      hne (h₁ x hx) (h₂ x hx)
  intro x hx
  have hl : lapLB g f x = 0 := by
    apply sec7_lap_local_const_proof g f x 1
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [hf y hy, hw y hy, mul_zero, Real.exp_zero]
  refine ⟨hw x hx, sec7_unshift_proof (J₁ x) (Q₁ x) (Q₂ x) lam₁ ?_,
    sec7_unshift_proof (J₂ x) (Q₁ x) (Q₂ x) lam₂ ?_⟩
  · simpa [hw x hx, hl] using h₁ x hx
  · simpa [hw x hx, hl] using h₂ x hx

-- These hypotheses record the geometric scope of the given continuation
-- theorem. The algebraic deduction works whenever that theorem holds.
set_option linter.unusedVariables false in
/-- Geometric chart instance of the constant-trace argument. Smooth
positive definite metrics on connected open sets are the intended setting
of the separate scalar continuation input. -/
theorem prop_7_3_case1_proof {n r : ℕ} (hn : 3 ≤ n) (hr : 0 < r)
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
    ∀ x ∈ U, w x = 0 ∧ Q₂ x = (J x)⁻¹.val * Q₁ x * (J x).val := by
  exact sec7_chart_constant_trace_proof hn hr g U U₀ hUC hU₀ hne hsub
    J Q₁ Q₂ w _ c₀ lam hw hw₀ rfl htr₁ htr₂ h75

/-- The two-frequency conclusion with the exponential multiplier. -/
theorem prop_7_3_case3_proof {n r : ℕ} (hr : 0 < r) (U : Set (Pt n)) (hU : IsOpen U)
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
      Q₂ x = (J₂ x)⁻¹.val * Q₁ x * (J₂ x).val := by
  exact sec7_chart_two_frequency_proof hr g U hU J₁ J₂ Q₁ Q₂ w
    (fun y => Real.exp (((n : ℝ) - 2) / 2 * w y)) lam₁ lam₂ hne
    (fun _ _ => rfl) h₁ h₂

end AnisoCalderon

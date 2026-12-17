-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith

/-! # The scalar linearization formula by integration along a line -/

public section
namespace AnisoCalderon

/-- Fundamental theorem of calculus on the segment from 1 to 1 + ψ.
The argument applies also at ψ = 0. -/
theorem eq_7_25_integral_proof (q ψ : ℝ) (hψ : 0 < 1 + ψ) :
    (1 + ψ) ^ q - (1 + ψ) = ψ * ∫ t in (0 : ℝ)..1, (q * (1 + t * ψ) ^ (q - 1) - 1) := by
  have hp (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : 0 < 1 + t * ψ := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    nlinarith [ht.1, ht.2, mul_nonneg hψ.le ht.1]
  let g := fun t : ℝ => (1 + t * ψ) ^ q - (1 + t * ψ)
  let D := fun t : ℝ => ψ * (q * (1 + t * ψ) ^ (q - 1) - 1)
  have hd (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : HasDerivAt g (D t) t := by
    have h : HasDerivAt (fun x : ℝ => 1 + x * ψ) ψ t := by
      simpa using ((hasDerivAt_id' t).mul_const ψ).const_add 1
    convert ((h.rpow_const (p := q) (Or.inl (hp t ht).ne')).sub h) using 1
    dsimp only [D]
    ring
  have hcont : ContinuousOn D (Set.uIcc (0 : ℝ) 1) := by
    have ha : ContinuousOn (fun t : ℝ => 1 + t * ψ) (Set.uIcc (0 : ℝ) 1) :=
      continuousOn_const.add (continuousOn_id.mul continuousOn_const)
    exact continuousOn_const.mul ((continuousOn_const.mul
      (ha.rpow_const (p := q - 1) fun t ht => Or.inl (hp t ht).ne')).sub continuousOn_const)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  rw [← intervalIntegral.integral_const_mul]
  simpa [D, g] using hi.symm

end AnisoCalderon

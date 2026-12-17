-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AnisoCalderon.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Pointwise tensor algebra of the conformal change in the proof of Lemma 7.2

The contractions (7.17) of the difference tensor `Cᵏ_{ij} = δᵏᵢ αⱼ + δᵏⱼ αᵢ − g_{ij} αᵏ` and the
resulting formulas (7.19)–(7.21) for the Ricci tensor, scalar curvature and Schouten tensor of a
conformal metric, at a single point (all objects are matrices / vectors over `ℝ`).
-/

@[expose] public section

namespace AnisoCalderon
open Matrix

/-! ## Helper facts about the metric -/

/-- A positive definite real matrix is symmetric, entrywise. -/
theorem H3_symm {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (i j : Fin n) :
    g j i = g i j := by
  simpa using hg.isHermitian.apply i j

/-- A positive definite matrix has unit determinant. -/
theorem H3_det {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) : IsUnit g.det :=
  (Matrix.isUnit_iff_isUnit_det g).mp hg.isUnit

/-- Lowering the raised index: `g_{ik} αᵏ = αᵢ`. -/
theorem H3_g_raise {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (α : Fin n → ℝ)
    (i : Fin n) : ∑ k, g i k * (g⁻¹ *ᵥ α) k = α i := by
  have h : g *ᵥ (g⁻¹ *ᵥ α) = α := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (H3_det hg), one_mulVec]
  exact congrFun h i

/-- Lowering the raised index, transposed form: `g_{ki} αᵏ = αᵢ`. -/
theorem H3_g_raise' {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (α : Fin n → ℝ)
    (i : Fin n) : ∑ k, g k i * (g⁻¹ *ᵥ α) k = α i := by
  rw [← H3_g_raise hg α i]
  exact Finset.sum_congr rfl fun k _ => by rw [H3_symm hg i k]

/-- `g_{km} g^{kp} = δₘᵖ`. -/
theorem H3_ginv {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (m p : Fin n) :
    ∑ k, g k m * g⁻¹ k p = if m = p then 1 else 0 := by
  have h := congrFun (congrFun (mul_nonsing_inv g (H3_det hg)) m) p
  rw [mul_apply, one_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun k _ => by rw [H3_symm hg m k]

/-- `|α|² = αₛ αˢ` as a sum. -/
theorem H3_dot {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (α : Fin n → ℝ) :
    α ⬝ᵥ (g⁻¹ *ᵥ α) = ∑ s, α s * (g⁻¹ *ᵥ α) s := rfl

/-! ## Contractions of the difference tensor `C` -/

/-- Contraction of the upper index of `C` with a covector `x`:
`xₛ Cˢ_{km} = x_k α_m + x_m α_k − g_{km} xₛ αˢ`. -/
theorem H3_upper {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (α x : Fin n → ℝ) (k m : Fin n) :
    ∑ s, x s * confDiff g α s k m =
      x k * α m + x m * α k - g k m * ∑ s, x s * (g⁻¹ *ᵥ α) s := by
  simp only [confDiff, mul_add, mul_sub, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

/-- Contraction of the last lower index of `C` with a vector `y`:
`Cᵏ_{js} yˢ = δᵏⱼ αₛ yˢ + αⱼ yᵏ − αᵏ g_{js} yˢ`. -/
theorem H3_lower {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (α y : Fin n → ℝ) (k j : Fin n) :
    ∑ s, confDiff g α k j s * y s =
      (if k = j then ∑ s, α s * y s else 0) + α j * y k
        - (g⁻¹ *ᵥ α) k * ∑ s, g j s * y s := by
  simp only [confDiff, add_mul, sub_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

/-- (7.17) trace: `Cᵏ_{ks} = n αₛ`. -/
theorem H3_trace {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (α : Fin n → ℝ)
    (s : Fin n) : ∑ k, confDiff g α k k s = n * α s := by
  have h := H3_g_raise' hg α s
  simp only [confDiff, ↓reduceIte, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, h]
  ring

/-- First quadratic contraction: `Cᵏ_{ks} Cˢ_{jm} = 2n αⱼ αₘ − n |α|² g_{jm}`. -/
theorem H3_contr2 {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (α : Fin n → ℝ)
    (j m : Fin n) : ∑ k, ∑ s, confDiff g α k k s * confDiff g α s j m =
      2 * n * α j * α m - n * (α ⬝ᵥ (g⁻¹ *ᵥ α)) * g j m := by
  calc ∑ k, ∑ s, confDiff g α k k s * confDiff g α s j m
      = ∑ s, ∑ k, confDiff g α k k s * confDiff g α s j m := Finset.sum_comm
    _ = ∑ s, (n : ℝ) * (α s * confDiff g α s j m) :=
        Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_mul, H3_trace hg]; ring
    _ = n * (α j * α m + α m * α j - g j m * ∑ s, α s * (g⁻¹ *ᵥ α) s) := by
        rw [← Finset.mul_sum, H3_upper]
    _ = 2 * n * α j * α m - n * (α ⬝ᵥ (g⁻¹ *ᵥ α)) * g j m := by
        rw [H3_dot]; ring

/-- An auxiliary contraction: `αᵏ (g_{jk} αₘ + g_{jm} αₖ − g_{km} αⱼ) = |α|² g_{jm}`. -/
theorem H3_aux {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (α : Fin n → ℝ)
    (j m : Fin n) :
    ∑ k, (g⁻¹ *ᵥ α) k * (g j k * α m + g j m * α k - g k m * α j) =
      (∑ s, α s * (g⁻¹ *ᵥ α) s) * g j m := by
  have hsplit : ∑ k, (g⁻¹ *ᵥ α) k * (g j k * α m + g j m * α k - g k m * α j) =
      α m * ∑ k, g j k * (g⁻¹ *ᵥ α) k + g j m * ∑ k, α k * (g⁻¹ *ᵥ α) k
        - α j * ∑ k, g k m * (g⁻¹ *ᵥ α) k := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit, H3_g_raise hg α j, H3_g_raise' hg α m]
  ring

/-- Second quadratic contraction: `Cᵏ_{js} Cˢ_{km} = (n + 2) αⱼ αₘ − 2 |α|² g_{jm}`. -/
theorem H3_contr3 {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) (α : Fin n → ℝ)
    (j m : Fin n) : ∑ k, ∑ s, confDiff g α k j s * confDiff g α s k m =
      (n + 2) * α j * α m - 2 * (α ⬝ᵥ (g⁻¹ *ᵥ α)) * g j m := by
  have hinner : ∀ k, ∑ s, confDiff g α k j s * confDiff g α s k m =
      (if k = j then α k * α m + α m * α k - g k m * ∑ s, α s * (g⁻¹ *ᵥ α) s else 0)
        + α j * confDiff g α k k m
        - (g⁻¹ *ᵥ α) k * (g j k * α m + g j m * α k - g k m * α j) := by
    intro k
    rw [H3_lower, H3_upper, H3_upper, H3_g_raise hg α j]
  calc ∑ k, ∑ s, confDiff g α k j s * confDiff g α s k m
      = ∑ k, ((if k = j then α k * α m + α m * α k
            - g k m * ∑ s, α s * (g⁻¹ *ᵥ α) s else 0)
          + α j * confDiff g α k k m
          - (g⁻¹ *ᵥ α) k * (g j k * α m + g j m * α k - g k m * α j)) :=
        Finset.sum_congr rfl fun k _ => hinner k
    _ = (α j * α m + α m * α j - g j m * ∑ s, α s * (g⁻¹ *ᵥ α) s) + α j * (n * α m)
          - (∑ s, α s * (g⁻¹ *ᵥ α) s) * g j m := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [← Finset.mul_sum, H3_trace hg, H3_aux hg]
    _ = (n + 2) * α j * α m - 2 * (α ⬝ᵥ (g⁻¹ *ᵥ α)) * g j m := by
        rw [H3_dot]; ring

/-! ## Contractions of `∇C` -/

/-- `tr(g⁻¹ H) = g^{kp} H_{kp}` for symmetric `H`. -/
theorem H3_trace_inv_mul {n : ℕ} (g H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsSymm) :
    (g⁻¹ * H).trace = ∑ k, ∑ p, g⁻¹ k p * H k p := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by rw [hH.apply k p]

/-- `∇ₖ Cᵏ_{jm} = 2 H_{jm} − (g^{kp} H_{kp}) g_{jm}` for symmetric `H`. -/
theorem H3_nabla1 {n : ℕ} (g H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsSymm) (j m : Fin n) :
    ∑ k, nablaConfDiff g H k k j m = 2 * H j m - g j m * (g⁻¹ * H).trace := by
  rw [H3_trace_inv_mul g H hH]
  simp only [nablaConfDiff, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hH.apply j m]
  ring

/-- `∇ⱼ Cᵏ_{km} = n H_{jm}`. -/
theorem H3_nabla2 {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef)
    (H : Matrix (Fin n) (Fin n) ℝ) (j m : Fin n) :
    ∑ k, nablaConfDiff g H j k k m = n * H j m := by
  have hx : ∑ k, g k m * ∑ p, g⁻¹ k p * H j p = H j m := by
    calc ∑ k, g k m * ∑ p, g⁻¹ k p * H j p
        = ∑ p, ∑ k, g k m * (g⁻¹ k p * H j p) := by
          simp only [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ p, (∑ k, g k m * g⁻¹ k p) * H j p := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = H j m := by
          simp only [H3_ginv hg, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
  simp only [nablaConfDiff, ↓reduceIte, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, hx]
  ring

/-- `tr(g⁻¹ (α ⊗ α)) = |α|²`. -/
theorem H3_trace_vv {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (α : Fin n → ℝ) :
    (g⁻¹ * vecMulVec α α).trace = α ⬝ᵥ (g⁻¹ *ᵥ α) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ## The rows -/

theorem eq_7_17_contractions_proof {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (hg : g.PosDef)
    (α : Fin n → ℝ) :
    (∀ s, ∑ k, confDiff g α k k s = n * α s) ∧
    (∀ j m, ∑ k, ∑ s, confDiff g α k k s * confDiff g α s j m =
      2 * n * α j * α m - n * (α ⬝ᵥ (g⁻¹ *ᵥ α)) * g j m) ∧
    (∀ j m, ∑ k, ∑ s, confDiff g α k j s * confDiff g α s k m =
      (n + 2) * α j * α m - 2 * (α ⬝ᵥ (g⁻¹ *ᵥ α)) * g j m) :=
  ⟨fun s => H3_trace hg α s, fun j m => H3_contr2 hg α j m, fun j m => H3_contr3 hg α j m⟩

theorem eq_7_19_to_7_21_proof {n : ℕ} (hn : 3 ≤ n) (g : Matrix (Fin n) (Fin n) ℝ) (hg : g.PosDef)
    (α : Fin n → ℝ) (H Ric Ric' : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsSymm)
    (hRic' : ∀ j m, Ric' j m = Ric j m
      + ∑ k, nablaConfDiff g H k k j m - ∑ k, nablaConfDiff g H j k k m
      + ∑ k, ∑ s, confDiff g α k k s * confDiff g α s j m
      - ∑ k, ∑ s, confDiff g α k j s * confDiff g α s k m) :
    (∀ j m, Ric' j m = Ric j m - ((n : ℝ) - 2) * (H j m - α j * α m) -
      ((g⁻¹ * H).trace + ((n : ℝ) - 2) * (α ⬝ᵥ (g⁻¹ *ᵥ α))) * g j m) ∧
    (g⁻¹ * Ric').trace = (g⁻¹ * Ric).trace - 2 * ((n : ℝ) - 1) * (g⁻¹ * H).trace -
      ((n : ℝ) - 1) * ((n : ℝ) - 2) * (α ⬝ᵥ (g⁻¹ *ᵥ α)) ∧
    ∀ j m, (Ric' j m - (g⁻¹ * Ric').trace / (2 * ((n : ℝ) - 1)) * g j m) / ((n : ℝ) - 2) -
        (Ric j m - (g⁻¹ * Ric).trace / (2 * ((n : ℝ) - 1)) * g j m) / ((n : ℝ) - 2) =
      -H j m + α j * α m - (1 / 2) * (α ⬝ᵥ (g⁻¹ *ᵥ α)) * g j m := by
  -- (7.19), entrywise
  have ha : ∀ j m, Ric' j m = Ric j m - ((n : ℝ) - 2) * (H j m - α j * α m) -
      ((g⁻¹ * H).trace + ((n : ℝ) - 2) * (α ⬝ᵥ (g⁻¹ *ᵥ α))) * g j m := by
    intro j m
    rw [hRic', H3_nabla1 g H hH, H3_nabla2 hg, H3_contr2 hg, H3_contr3 hg]
    ring
  -- (7.19) as a matrix identity
  have hmat : Ric' = Ric - ((n : ℝ) - 2) • (H - vecMulVec α α) -
      ((g⁻¹ * H).trace + ((n : ℝ) - 2) * (α ⬝ᵥ (g⁻¹ *ᵥ α))) • g := by
    ext j m
    rw [ha j m]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
  -- (7.20), the `g`-trace
  have hb : (g⁻¹ * Ric').trace = (g⁻¹ * Ric).trace - 2 * ((n : ℝ) - 1) * (g⁻¹ * H).trace -
      ((n : ℝ) - 1) * ((n : ℝ) - 2) * (α ⬝ᵥ (g⁻¹ *ᵥ α)) := by
    rw [hmat]
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      nonsing_inv_mul _ (H3_det hg), Matrix.trace_one, Fintype.card_fin, H3_trace_vv g α]
    ring
  refine ⟨ha, hb, ?_⟩
  -- (7.21), the Schouten tensors
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hn2 : (n : ℝ) - 2 ≠ 0 := ne_of_gt (by linarith)
  intro j m
  rw [ha j m, hb]
  field_simp
  ring

end AnisoCalderon

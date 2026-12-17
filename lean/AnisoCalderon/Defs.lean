-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Connected.Basic

/-!
# Definitions for "One Boundary Patch Solves Calderón's (1980) Inverse Problem for Smooth Bundles,
Connections, and Potentials"

Everything here lives in one coordinate chart: points are `x : Fin n → ℝ`, a Riemannian metric is
a matrix-valued function `g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ`, and bundle endomorphisms in a
local frame are `r × r` complex matrices.

* `V0 r`, `qProj r`: the real subspace `V₀ = {Z ∈ ℂ^{r×r} : Re tr Z = 0}` and the real-linear map
  `q(Z) = Z - (1/r) Re tr(Z) I_r` of (6.11).
* `pd i φ x`, `mpd i X y`: coordinate partial derivatives of a real function and (entrywise) of a
  matrix-valued function.
* `confDiff g α k i j`: the difference tensor (7.17) of two conformal Levi-Civita connections.
* `christoffel g k a b x`: the Christoffel symbol `Γᵏ_{ab}(g)` of the coordinate metric `g` at `x`.
* `lapLB g φ x`: the analyst's (nonpositive) Laplace–Beltrami operator
  `Δ_g φ = div_g ∇_g φ = g^{ij} (∂ᵢ ∂ⱼ φ - Γᵏ_{ij} ∂ₖ φ)` in coordinates (§1.2, §7).
* `EllipticUCP g U`: open-set unique continuation for `Δ_g + m` on `U`, the property of the
  smooth metric Laplacian that §7 cites from Hörmander, Chapter XXVIII. It is NOT proved here; rows
  that use it take it as an explicit hypothesis.
-/

@[expose] public section

namespace AnisoCalderon

open Matrix
open scoped ContDiff

/-- Points of a coordinate chart in `ℝⁿ`. -/
abbrev Pt (n : ℕ) := Fin n → ℝ

/-- (6.11): the real subspace `V₀ = {Z ∈ ℂ^{r×r} : Re tr Z = 0}`. -/
noncomputable def V0 (r : ℕ) : Submodule ℝ (Matrix (Fin r) (Fin r) ℂ) :=
  LinearMap.ker (Complex.reLm.comp ((Matrix.traceLinearMap (Fin r) ℂ ℂ).restrictScalars ℝ))

/-- (6.11): the real-linear map `q(Z) = Z - (1/r) Re tr(Z) I_r`. -/
noncomputable def qProj (r : ℕ) (Z : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Z - (((Z.trace).re / r : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)

/-- The coordinate partial derivative `∂ᵢ φ (x) = Dφ(x) eᵢ`. -/
noncomputable def pd {n : ℕ} (i : Fin n) (φ : Pt n → ℝ) (x : Pt n) : ℝ :=
  fderiv ℝ φ x (Pi.single i 1)

/-- The entrywise coordinate partial derivative `∂ᵢ X (y)` of a matrix-valued function. -/
noncomputable def mpd {n r : ℕ} (i : Fin n) (X : Pt n → Matrix (Fin r) (Fin r) ℂ) (y : Pt n) :
    Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun a b => fderiv ℝ (fun z => X z a b) y (Pi.single i 1)

/-- (7.17): the difference tensor `Cᵏ_{ij} = δᵏᵢ αⱼ + δᵏⱼ αᵢ - g_{ij} αᵏ` of the Levi-Civita
connections of `e^{2u} g` and `g` at a point, where `α = du` and `αᵏ = g^{kl} αₗ`. -/
noncomputable def confDiff {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (α : Fin n → ℝ)
    (k i j : Fin n) : ℝ :=
  (if k = i then α j else 0) + (if k = j then α i else 0) - g i j * (g⁻¹ *ᵥ α) k

/-- The covariant derivative `∇ₗ Cᵏ_{jm} = δᵏⱼ H_{lm} + δᵏₘ H_{lj} - g_{jm} g^{kp} H_{lp}` of the
tensor (7.17) at a point, where `H_{lp} = ∇ₗ αₚ` (metric compatibility `∇g = 0`). -/
noncomputable def nablaConfDiff {n : ℕ} (g H : Matrix (Fin n) (Fin n) ℝ) (l k j m : Fin n) : ℝ :=
  (if k = j then H l m else 0) + (if k = m then H l j else 0) - g j m * ∑ p, g⁻¹ k p * H l p

/-- The Christoffel symbol `Γᵏ_{ab}(g) = ½ g^{kl} (∂_a g_{lb} + ∂_b g_{la} - ∂_l g_{ab})` of a
coordinate metric `g` at `x` (`g^{kl}` = entries of the inverse matrix). -/
noncomputable def christoffel {n : ℕ} (g : Pt n → Matrix (Fin n) (Fin n) ℝ) (k a b : Fin n)
    (x : Pt n) : ℝ :=
  (1 / 2) * ∑ l, (g x)⁻¹ k l *
    (pd a (fun y => g y l b) x + pd b (fun y => g y l a) x - pd l (fun y => g y a b) x)

/-- The analyst's Laplace–Beltrami operator `Δ_g φ = div_g ∇_g φ = g^{ij} (∂ᵢ ∂ⱼ φ - Γᵏ_{ij} ∂ₖ φ)`
in coordinates (nonpositive sign convention, as in §1.2). -/
noncomputable def lapLB {n : ℕ} (g : Pt n → Matrix (Fin n) (Fin n) ℝ) (φ : Pt n → ℝ)
    (x : Pt n) : ℝ :=
  ∑ i, ∑ j, (g x)⁻¹ i j * (pd i (pd j φ) x - ∑ k, christoffel g k i j x * pd k φ x)

/-- Open-set unique continuation for `Δ_g + m` on `U` (§7, citing Hörmander, Chapter XXVIII):
every function `ψ` smooth on `U` with `Δ_g ψ + m ψ = 0` on `U`, for some `m` smooth on `U`, that
vanishes on a nonempty open subset of `U`, vanishes on all of `U`. For a connected open `U` and a
metric `g` smooth and positive definite on `U` this is a classical theorem (Aronszajn–Cordes;
Hörmander, Chapter XXVIII); it is not proved in this library and enters rows only as an explicit
hypothesis. -/
def EllipticUCP {n : ℕ} (g : Pt n → Matrix (Fin n) (Fin n) ℝ) (U : Set (Pt n)) : Prop :=
  ∀ m ψ : Pt n → ℝ, ContDiffOn ℝ ∞ m U → ContDiffOn ℝ ∞ ψ U →
    (∀ x ∈ U, lapLB g ψ x + m x * ψ x = 0) →
    ∀ V : Set (Pt n), IsOpen V → V.Nonempty → V ⊆ U → (∀ x ∈ V, ψ x = 0) →
      ∀ x ∈ U, ψ x = 0

end AnisoCalderon

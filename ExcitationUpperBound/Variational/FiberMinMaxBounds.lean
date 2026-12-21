import ExcitationUpperBound.Fiber.HamiltonianForm
import ExcitationUpperBound.Variational.MinMaxTrialBounds

/-!
# SpatialVariational upper bounds for the physical fiber form

The physical lower bound is discharged here. The trial-map norm and energy
estimates remain explicit hypotheses until their physical constructions are
proved. The first target index is zero and therefore uses dimension `n+1`.
-/

namespace Spatial.Bosons

open scoped InnerProductSpace
variable {J : Type*}

/-- A physical form-domain trial space bounds the nth variational value.
Normalization is by the actual ambient Fock norm. -/
theorem fiberHamiltonian_minmax_le_of_trial_space
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3)
    (n : ℕ) (W : Submodule ℂ (jointMomentumNumber b).domain)
    (hW : W ∈ SpatialVariational.trialSubspaces (E := (jointMomentumNumber b).domain) (n + 1))
    (upper : ℝ)
    (hupper : ∀ u : W,
      SpatialVariational.energy (fiberHamiltonianForm b α hα P) (u : (jointMomentumNumber b).domain) ≤
        upper * ‖((u : (jointMomentumNumber b).domain) : Spatial.Bosons.BosonicFockSpace)‖ ^ 2) :
    SpatialVariational.minmaxValue (fiberHamiltonianForm b α hα P) (n + 1) ≤ upper := by
  let : FiniteDimensional ℂ W := hW.1
  let : Nontrivial W := Module.nontrivial_of_finrank_pos (by rw [hW.2]; omega)
  apply (SpatialVariational.minmaxValue_le_rayleighSup _
    (fiberHamiltonianForm_semibounded b α hα P) (by omega) hW).trans
  apply SpatialVariational.rayleighSup_le_of_unit_bound
  intro u hu
  have huFock : ‖((u : (jointMomentumNumber b).domain) : Spatial.Bosons.BosonicFockSpace)‖ = 1 := hu
  simpa only [huFock, one_pow, mul_one] using hupper u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- The physical min-max bound from a norm estimate and a centered numerator
estimate, with no abstract lower-bound hypothesis left to supply. -/
theorem fiberHamiltonian_minmax_le_of_trialMap_bounds
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3)
    (n : ℕ) (hdimension : Module.finrank ℂ E = n + 1)
    (S : E →ₗ[ℂ] (jointMomentumNumber b).domain)
    {c leading error : ℝ} (hc : 0 < c) (herror : 0 ≤ error)
    (hnorm : ∀ x : E, c * ‖x‖ ^ 2 ≤ ‖(S x).val‖ ^ 2)
    (henergy : ∀ x : E,
      SpatialVariational.energy (fiberHamiltonianForm b α hα P) (S x) ≤
        leading * ‖(S x).val‖ ^ 2 + error * ‖x‖ ^ 2) :
    SpatialVariational.minmaxValue (fiberHamiltonianForm b α hα P) (n + 1) ≤
      leading + error / c := by
  have hpositive : 0 < Module.finrank ℂ E := by rw [hdimension]; omega
  have h := Spatial.minmaxValue_le_of_trialMap_bounds
    (fiberHamiltonianForm b α hα P) S hpositive
    (fiberHamiltonianForm_semibounded b α hα P) hc herror hnorm henergy
  simpa only [hdimension] using h

/-- Polarized Gram control and the physical centered-energy estimate imply
the upper bound at the true physical variational value. -/
theorem fiberHamiltonian_minmax_le_of_trialMap_gram_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3)
    (n : ℕ) (hdimension : Module.finrank ℂ E = n + 1)
    (S : E →ₗ[ℂ] (jointMomentumNumber b).domain)
    {c δ leading error : ℝ} (hgap : δ < c) (herror : 0 ≤ error)
    (hgram : ∀ x y : E,
      ‖⟪(S x).val, (S y).val⟫_ℂ - (c : ℂ) * ⟪x, y⟫_ℂ‖ ≤ δ * ‖x‖ * ‖y‖)
    (henergy : ∀ x : E,
      SpatialVariational.energy (fiberHamiltonianForm b α hα P) (S x) ≤
        leading * ‖(S x).val‖ ^ 2 + error * ‖x‖ ^ 2) :
    SpatialVariational.minmaxValue (fiberHamiltonianForm b α hα P) (n + 1) ≤
      leading + error / (c - δ) := by
  have hpositive : 0 < Module.finrank ℂ E := by rw [hdimension]; omega
  have h := Spatial.minmaxValue_le_of_trialMap_gram_bound
    (fiberHamiltonianForm b α hα P) S hpositive
    (fiberHamiltonianForm_semibounded b α hα P) hgap herror hgram henergy
  simpa only [hdimension] using h

/-- Unit-vector physical estimates are enough for the final variational
assembly; the general helper supplies their homogeneous extensions. -/
theorem fiberHamiltonian_minmax_le_of_unit_trial_estimates
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3)
    (n : ℕ) (hdimension : Module.finrank ℂ E = n + 1)
    (S : E →ₗ[ℂ] (jointMomentumNumber b).domain)
    {c δ leading error : ℝ} (hgap : δ < c) (herror : 0 ≤ error)
    (hgram : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 →
      ‖⟪(S x).val, (S y).val⟫_ℂ - (c : ℂ) * ⟪x, y⟫_ℂ‖ ≤ δ)
    (henergy : ∀ x : E, ‖x‖ = 1 →
      SpatialVariational.energy (fiberHamiltonianForm b α hα P) (S x) ≤
        leading * ‖(S x).val‖ ^ 2 + error) :
    SpatialVariational.minmaxValue (fiberHamiltonianForm b α hα P) (n + 1) ≤
      leading + error / (c - δ) := by
  have hpositive : 0 < Module.finrank ℂ E := by rw [hdimension]; omega
  have h := Spatial.minmaxValue_le_of_unit_trial_estimates
    (fiberHamiltonianForm b α hα P) S hpositive
    (fiberHamiltonianForm_semibounded b α hα P) hgap herror hgram henergy
  simpa only [hdimension] using h

end Spatial.Bosons

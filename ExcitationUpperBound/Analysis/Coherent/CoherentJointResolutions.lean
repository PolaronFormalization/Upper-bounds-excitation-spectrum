import ExcitationUpperBound.Analysis.Coherent.CoherentCutoffSections
import StrongCoupling.Spatial.Fock.NumberConjugation

/-! Gaussian resolution for the actual finite coherent graph components,
including the original unscaled number-half map. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- The exact finite Gaussian mass resolution with blueprint alpha normalization. -/
theorem finiteCoherentExpansion_resolution_scaled {d : ℕ}
    (α : ℝ) (hα : 0 < α) (F : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → E) :
    Integrable (fun z : Fin d → ℂ => ‖finiteCoherentExpansion F v (α • z)‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, ‖finiteCoherentExpansion F v (α • z)‖^2) =
        ∑ h ∈ F, ‖v h‖^2 := by
  let f : (Fin d → ℂ) → ℝ := fun w => ‖finiteCoherentExpansion F v w‖^2
  have hb : Integrable f volume ∧ (∫ w : Fin d → ℂ, f w) = Real.pi^d * ∑ h ∈ F, ‖v h‖^2 := by
    simpa only [pow_zero,one_mul,Finset.range_zero,Finset.prod_empty] using
      finiteCoherentExpansion_radial_moments 0 F v
  refine ⟨(integrable_comp_smul_iff volume f hα.ne').mpr hb.1,?_⟩
  have hd : Module.finrank ℝ (Fin d → ℂ) = 2*d := by
    simp [Module.finrank_pi_fintype,Complex.finrank_real_complex,Nat.mul_comm]
  have hdil := Measure.integral_comp_smul_of_nonneg
    (volume : Measure (Fin d → ℂ)) f α (hR := hα.le)
  rw [hd,smul_eq_mul] at hdil
  change (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, f (α • z)) = _
  rw [hdil,hb.2,div_pow,pow_mul]
  have hπ : Real.pi^d ≠ 0 := pow_ne_zero d Real.pi_ne_zero
  have ha : (α^2)^d ≠ 0 := pow_ne_zero d (pow_ne_zero 2 hα.ne')
  field_simp

/-- Finite coherent expansion commutes with each actual graph-output CLM. -/
theorem map_finiteCoherentExpansion {d : ℕ} (A : E →L[ℂ] S)
    (F : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → E) (w : Fin d → ℂ) :
    A (finiteCoherentExpansion F v w) = finiteCoherentExpansion F (fun h => A (v h)) w := by
  simp only [finiteCoherentExpansion,map_sum,map_smul]

theorem finiteCoherentExpansion_operator_resolution_scaled {d : ℕ}
    (α : ℝ) (hα : 0 < α) (F : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → E) (A : E →L[ℂ] S) :
    Integrable (fun z : Fin d → ℂ => ‖A (finiteCoherentExpansion F v (α • z))‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, ‖A (finiteCoherentExpansion F v (α • z))‖^2) =
        ∑ h ∈ F, ‖A (v h)‖^2 := by
  simp_rw [map_finiteCoherentExpansion]
  exact finiteCoherentExpansion_resolution_scaled α hα F (fun h => A (v h))

open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- The mass and each weak electron derivative of the actual finite section
have exact Gaussian resolution at every localization center. -/
theorem finiteLocalizedCoherentGraphSection_component_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L α : ℝ) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) (y : Spatial.EuclideanSpace3)
    (β : SobolevMultiIndex 1) :
    Integrable (fun z : Fin d → ℂ =>
      ‖(finiteLocalizedCoherentGraphSection b L α N G (y,z)).val β‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ,
        ‖(finiteLocalizedCoherentGraphSection b L α N G (y,z)).val β‖^2) =
        ∑ h ∈ finiteModeHardOccupations d N, ‖(localizedFiniteModeElectronGraph b L G y h).val β‖^2 := by
  have h := finiteCoherentExpansion_operator_resolution_scaled α hα (finiteModeHardOccupations d N)
    (localizedFiniteModeElectronGraph b L G y) (residualElectronComponentCLM β)
  exact h

/-- This uses the existing bounded map of the original complete number graph,
so the number operator and its unscaled normalization are unchanged. -/
theorem finiteCoherentNumberHalfGraph_resolution_scaled {m : ℕ}
    (α : ℝ) (hα : 0 < α) (F : Finset (Fin m → ℕ))
    (v : (Fin m → ℕ) → PhononNumberFormGraph) :
    Integrable (fun z : Fin m → ℂ => ‖numberHalfMap (finiteCoherentExpansion F v (α • z))‖^2) ∧
      (α^2/Real.pi)^m * (∫ z : Fin m → ℂ,
        ‖numberHalfMap (finiteCoherentExpansion F v (α • z))‖^2) = ∑ h ∈ F, ‖numberHalfMap (v h)‖^2 :=
  finiteCoherentExpansion_operator_resolution_scaled α hα F v numberHalfMap

end Spatial.Analysis

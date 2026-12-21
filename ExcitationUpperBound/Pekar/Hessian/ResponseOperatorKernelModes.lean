import ExcitationUpperBound.Pekar.Hessian.ResponseOperatorZeroModes
import ExcitationUpperBound.Pekar.Orbit.OrbitGramOrthogonality
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The three literal field modes are independent and span a rank-three
subspace of ker(I−K). Reverse inclusion requires the separate Choquard
nondegeneracy proof; it is not inferred from orbit uniqueness. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace Spatial.Analysis
local notation "F" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

private lemma kernel_mode_real_inner_eq_re (x y : Spatial.OnePhonon) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

/-- Independence is witnessed by the actual response images, whose electron
L² Gram matrix has the strictly positive kinetic diagonal. -/
theorem pekarChosenFieldSpatialGenerators_linearIndependent :
    LinearIndependent ℝ pekarChosenFieldRealSpatialGenerator := by
  let v : Fin 3 → Spatial.OnePhonon := fun j =>
    -(pekarOrbitSpatialGenerator j).val (SobolevMultiIndex.zero 1)
  have hT : 0 < sobolevGradientNorm pekarCenteredMinimizer ^ 2 / 3 := by
    rw [pekar_minimizer_kinetic_energy pekarCenteredMinimizer
      pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy]
    linarith [pekarMassEnergy_one_neg]
  have hv : LinearIndependent ℝ v := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ)
    · intro j hz
      have hn : ‖v j‖ ^ 2 = sobolevGradientNorm pekarCenteredMinimizer ^ 2 / 3 := by
        dsimp [v]
        rw [norm_neg]
        exact pekarOrbitSpatialGenerator_norm_sq j
      rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hn
      linarith
    · intro i j hij
      change ⟪-(pekarOrbitSpatialGenerator i).val (SobolevMultiIndex.zero 1),
        -(pekarOrbitSpatialGenerator j).val (SobolevMultiIndex.zero 1)⟫_ℝ = 0
      rw [inner_neg_neg, kernel_mode_real_inner_eq_re]
      have hc := pekarOrbitGenerator_spatial_inner_eq_zero hij
      change ⟪(pekarOrbitSpatialGenerator i).val (SobolevMultiIndex.zero 1),
        (pekarOrbitSpatialGenerator j).val (SobolevMultiIndex.zero 1)⟫_ℂ = 0 at hc
      rw [hc, Complex.zero_re]
  let L : F →L[ℝ] Spatial.OnePhonon :=
    ((sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).restrictScalars ℝ).comp electronResponse
  have hL (j : Fin 3) : L (pekarChosenFieldRealSpatialGenerator j) = v j := by
    change (electronResponse (pekarChosenFieldRealSpatialGenerator j)).val
      (SobolevMultiIndex.zero 1) = _
    rw [electronResponse_spatialGenerator]
    rfl
  apply LinearIndependent.of_comp L.toLinearMap
  change LinearIndependent ℝ (fun j => L (pekarChosenFieldRealSpatialGenerator j))
  simpa only [hL] using hv

/-- The actual three-dimensional translation subspace of the real field. -/
def hessianTranslationSpace : Submodule ℝ F :=
  Submodule.span ℝ (Set.range pekarChosenFieldRealSpatialGenerator)

lemma finrank_hessianTranslationSpace :
    Module.finrank ℝ hessianTranslationSpace = 3 := by
  change Module.finrank ℝ
    (Submodule.span ℝ (Set.range pekarChosenFieldRealSpatialGenerator)) = 3
  exact finrank_span_eq_card pekarChosenFieldSpatialGenerators_linearIndependent

/-- Only the proved inclusion is claimed: the reverse is the independent
constrained Choquard nondegeneracy obligation. -/
theorem hessianTranslationSpace_le_kernel :
    hessianTranslationSpace ≤
      (ContinuousLinearMap.id ℝ F - responseOperator).ker := by
  apply Submodule.span_le.mpr
  rintro η ⟨j, rfl⟩
  change (ContinuousLinearMap.id ℝ F - responseOperator) (pekarChosenFieldRealSpatialGenerator j) = 0
  exact hessian_spatial_zero_mode j

lemma responseOperator_eq_self_on_translationSpace (η : F)
    (hη : η ∈ hessianTranslationSpace) : responseOperator η = η := by
  have hz := hessianTranslationSpace_le_kernel hη
  change η - responseOperator η = 0 at hz
  exact (sub_eq_zero.mp hz).symm

end Spatial.Analysis

import ExcitationUpperBound.Pekar.Hessian.ResponseOperatorSquare
import ExcitationUpperBound.Pekar.Orbit.OrbitQuadraticZero
import ExcitationUpperBound.Pekar.ModulationReferenceOrthogonality

/-! The three literal translation generators are fixed by the actual K.
The proof uses the actual orbit quadratic variation, electron square and
proved coercivity; no spectral zero-mode assumption is introduced. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
local notation "F" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

private lemma mode_real_inner_eq_re (x y : Spatial.OnePhonon) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

lemma pekarOrbitSpatialGenerator_mem_orthogonal (j : Fin 3) :
    pekarOrbitSpatialGenerator j ∈ pekarElectronOrthogonal pekarCenteredMinimizer := by
  apply (mem_pekarElectronOrthogonal pekarCenteredMinimizer _).mpr
  have hc : ⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
      (pekarOrbitSpatialGenerator j).val (SobolevMultiIndex.zero 1)⟫_ℂ = 0 := by
    rw [pekarOrbitSpatialGenerator_zeroth, inner_neg_right,
      pekarCenteredMinimizer_value_gradient_inner_eq_zero, neg_zero]
  exact inner_eq_zero_symm.mp hc

/-- The zero orbit quadratic value forces the completed electron square
to vanish; the actual gap then identifies its response exactly. -/
theorem electronResponse_spatialGenerator (j : Fin 3) :
    electronResponse (pekarChosenFieldRealSpatialGenerator j) =
      -pekarOrbitSpatialGenerator j := by
  let h := pekarOrbitSpatialGenerator j
  let η := pekarChosenFieldRealSpatialGenerator j
  have hm : h ∈ pekarElectronOrthogonal pekarCenteredMinimizer :=
    pekarOrbitSpatialGenerator_mem_orthogonal j
  have hs := hessian_electron_square h hm η
  have hη : hessianRealFieldInclusion η =
      (2 : ℝ) • sobolevCrossDensityField pekarCenteredMinimizer h := by
    rw [pekarChosenFieldRealSpatialGenerator_inclusion]
    rfl
  rw [hη, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hs
  have hq : pekarElectronVariationQuadratic pekarCenteredMinimizer h -
      3 * pekarMassEnergy 1 * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 0 :=
    pekarOrbitSpatialGenerator_quadratic_zero j
  rw [hq] at hs
  have ha := pekarElectronForm_nonneg pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy (h + electronResponse η)
  have hk := responseOperator_quadratic_le_norm η
  have hz : pekarElectronForm pekarCenteredMinimizer (h + electronResponse η) = 0 := by
    linarith
  obtain ⟨c, C, hc, hC, hco⟩ := exists_pekarElectronForm_h1_equivalence
    pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
    pekarHessianRealProfile pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae
  have hsum : h + electronResponse η ∈ pekarElectronOrthogonal pekarCenteredMinimizer :=
    (pekarElectronOrthogonal pekarCenteredMinimizer).add_mem hm (electronResponse_mem η)
  have hb := (hco (h + electronResponse η)
    ((mem_pekarElectronOrthogonal pekarCenteredMinimizer _).mp hsum)).1
  rw [hz] at hb
  have hp : c * ‖h + electronResponse η‖ ^ 2 = 0 :=
    le_antisymm hb (mul_nonneg hc.le (sq_nonneg _))
  have hnorm : ‖h + electronResponse η‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hp).resolve_left hc.ne'
  have he : h + electronResponse η = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  apply eq_neg_iff_add_eq_zero.mpr
  rwa [add_comm] at he

private lemma chosen_mode_sesq_re_symm (x y : SobolevWeakSpace 1) :
    (pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy x y).re =
      (pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy y x).re := by
  have hs := congrArg Complex.re (pekarElectronSesq_conj_symm pekarCenteredMinimizer
    pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy y x)
  exact hs

private lemma chosen_mode_sesq_neg_left (x y : SobolevWeakSpace 1) :
    pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy (-x) y =
      -pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy x y := by
  simpa only [neg_one_smul, star_neg, star_one, neg_mul, one_mul] using
    pekarElectronSesq_smul_left pekarCenteredMinimizer pekarCenteredMinimizer_mass
      pekarCenteredMinimizer_energy x y (-1 : ℂ)

private lemma chosen_mode_response_spec (h : SobolevWeakSpace 1)
    (hh : h ∈ pekarElectronOrthogonal pekarCenteredMinimizer) (ζ : F) :
    pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
      h (electronResponse ζ) =
      ⟪h.val (SobolevMultiIndex.zero 1), responseOperatorForcing ζ⟫_ℂ :=
  pekarReducedInverseH1_spec pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae (responseOperatorForcing ζ) h hh

/-- The actual three real L² translation generators satisfy Kη=η. -/
theorem responseOperator_spatial_zero_mode (j : Fin 3) :
    responseOperator (pekarChosenFieldRealSpatialGenerator j) = pekarChosenFieldRealSpatialGenerator j := by
  apply ext_inner_left ℝ
  intro ζ
  let h := pekarOrbitSpatialGenerator j
  let η := pekarChosenFieldRealSpatialGenerator j
  have hη : hessianRealFieldInclusion η =
      (2 : ℝ) • sobolevCrossDensityField pekarCenteredMinimizer h := by
    rw [pekarChosenFieldRealSpatialGenerator_inclusion]
    rfl
  change ⟪ζ, responseOperator η⟫_ℝ = ⟪ζ, η⟫_ℝ
  calc
    _ = (pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
        (electronResponse ζ) (electronResponse η)).re := responseOperator_gram ζ η
    _ = (pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
        (electronResponse η) (electronResponse ζ)).re := chosen_mode_sesq_re_symm _ _
    _ = -(pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
        h (electronResponse ζ)).re := by
      rw [electronResponse_spatialGenerator, chosen_mode_sesq_neg_left, Complex.neg_re]
    _ = -(⟪h.val (SobolevMultiIndex.zero 1), responseOperatorForcing ζ⟫_ℂ).re := by
      rw [chosen_mode_response_spec h (pekarOrbitSpatialGenerator_mem_orthogonal j) ζ]
    _ = -⟪responseOperatorForcing ζ, h.val (SobolevMultiIndex.zero 1)⟫_ℝ := by
      rw [mode_real_inner_eq_re]
      exact congrArg (fun a : ℝ => -a) (inner_re_symm (𝕜 := ℂ) _ _)
    _ = 2 * ⟪hessianRealFieldInclusion ζ, sobolevCrossDensityField pekarCenteredMinimizer h⟫_ℝ := by
      rw [responseOperatorForcing_pairing]
      ring
    _ = ⟪hessianRealFieldInclusion ζ, hessianRealFieldInclusion η⟫_ℝ := by
      rw [hη, real_inner_smul_right]
    _ = ⟪ζ, η⟫_ℝ := hessianRealFieldIsometry.inner_map_map ζ η

/-- Equivalently the actual complement I−K annihilates each translation mode. -/
lemma hessian_spatial_zero_mode (j : Fin 3) :
    (ContinuousLinearMap.id ℝ F - responseOperator) (pekarChosenFieldRealSpatialGenerator j) = 0 := by
  change pekarChosenFieldRealSpatialGenerator j - responseOperator (pekarChosenFieldRealSpatialGenerator j) = 0
  rw [responseOperator_spatial_zero_mode, sub_self]

end Spatial.Analysis

import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundSource
import ExcitationUpperBound.Analysis.Potential.CoulombPairingSymmetry

/-! Absolute mixed-mode Coulomb integrability for the reflected half-space kernel. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

private def groundTrialDensity (n : Spatial.EuclideanSpace3)
    (φ : HalfSpaceCompactTest n) (x : Spatial.EuclideanSpace3) : ℝ :=
  (pekarUnitChoquardRepresentative x).re *
    positiveHalfSpaceGroundSquareFunction n φ x

private theorem groundTrialDensity_memLp_one (n : Spatial.EuclideanSpace3)
    (φ : HalfSpaceCompactTest n) :
    MemLp (groundTrialDensity n φ) 1 volume := by
  have hc : Continuous (groundTrialDensity n φ) :=
    (Complex.continuous_re.comp pekarUnitChoquardRepresentative_contDiff.continuous).mul
      (positiveHalfSpaceGroundSquareFunction_smooth n φ).continuous
  exact hc.memLp_of_hasCompactSupport
    (positiveHalfSpaceGroundSquareFunction_compact n φ).mul_left

private theorem groundReflectedMixedPair_integrable
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (τ : Spatial.EuclideanSpace3 → ℝ) (hτ : MemLp τ 1 volume) :
    Integrable (fun t : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      τ t.1 * (‖t.1 - normalReflection n t.2‖⁻¹ *
        positiveHalfSpaceModeRealDensity n t.2))
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  have hi : Integrable (fun t : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      τ t.1 * (‖t.1 - t.2‖⁻¹ * positiveHalfSpaceModeRealDensity n t.2))
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) :=
    integrable_real_coulombPairing hτ
      (positiveHalfSpaceModeRealDensity_memLp_one n)
      (positiveHalfSpaceModeRealDensity_memLp_three n)
  have hm := ((MeasurePreserving.id
    (volume : Measure Spatial.EuclideanSpace3)).prod
      (measurePreserving_halfSpaceReflection n 0)).integrable_comp_of_integrable hi
  apply hm.neg.congr
  filter_upwards [] with t
  have hs (y : Spatial.EuclideanSpace3) :
      halfSpaceReflection n 0 y = normalReflection n y := by
    rw [halfSpaceReflection_apply]
    simp only [zero_smul, sub_zero, add_zero]
  change -(τ t.1 * (‖t.1 - halfSpaceReflection n 0 t.2‖⁻¹ *
    positiveHalfSpaceModeRealDensity n (halfSpaceReflection n 0 t.2))) = _
  rw [hs, positiveHalfSpaceModeRealDensity_odd n hn]
  ring

private theorem groundMixedKernelPair_integrable
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    Integrable (fun t : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      positiveHalfSpaceModeKernel n t.1 t.2 *
        positiveHalfSpaceGroundSquareFunction n φ t.1 *
          (positiveHalfSpaceModeRepresentative n t.2).re)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  let τ := groundTrialDensity n φ
  let ρ := positiveHalfSpaceModeRealDensity n
  have hτ : MemLp τ 1 volume := groundTrialDensity_memLp_one n φ
  have hdirect : Integrable (fun t : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      τ t.1 * (‖t.1 - t.2‖⁻¹ * ρ t.2))
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) :=
    integrable_real_coulombPairing hτ
      (positiveHalfSpaceModeRealDensity_memLp_one n)
      (positiveHalfSpaceModeRealDensity_memLp_three n)
  have hreflected : Integrable (fun t : Spatial.EuclideanSpace3 ×
      Spatial.EuclideanSpace3 =>
      τ t.1 * (‖t.1 - normalReflection n t.2‖⁻¹ * ρ t.2))
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) :=
    groundReflectedMixedPair_integrable n hn τ hτ
  apply ((hdirect.sub hreflected).const_mul 2).congr
  filter_upwards [] with t
  dsimp only [Pi.sub_apply, τ, ρ, groundTrialDensity,
    positiveHalfSpaceModeRealDensity, positiveHalfSpaceModeKernel]
  rw [pekarUnitChoquardRepresentative_radial_profile,
    pekarUnitChoquardRepresentative_radial_profile]
  simp only [Complex.ofReal_re]
  ring

theorem positiveHalfSpaceGround_source_pair_integrable
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    IntegrableOn (fun t : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      positiveHalfSpaceModeKernel n t.1 t.2 *
        positiveHalfSpaceGroundSquareFunction n φ t.1 *
          (positiveHalfSpaceModeRepresentative n t.2).re)
      (positiveNormalHalfSpace n ×ˢ positiveNormalHalfSpace n)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) :=
  (groundMixedKernelPair_integrable n hn φ).integrableOn

end Spatial.Analysis

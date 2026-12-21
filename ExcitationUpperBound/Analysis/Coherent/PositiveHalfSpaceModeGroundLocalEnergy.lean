import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundIntegrated

/-! The local ground-state identity after the compact Euler-test
integration by parts in one actual coordinate. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_local_coordinate_energy
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n)
    (j : Fin 3) :
    (∫ x in positiveNormalHalfSpace n,
      (fderiv ℝ (fun y => (φ.val.val y).re) x (momentumAxis j)) ^ 2) +
      (∫ x in positiveNormalHalfSpace n,
        positiveHalfSpaceGroundSquareFunction n φ x *
          fderiv ℝ (fun y =>
            fderiv ℝ (fun w => (positiveHalfSpaceModeRepresentative n w).re)
              y (momentumAxis j)) x (momentumAxis j)) =
      ∫ x in positiveNormalHalfSpace n,
        ((positiveHalfSpaceModeRepresentative n x).re) ^ 2 *
          (fderiv ℝ (positiveHalfSpaceGroundRatioFunction n φ) x
            (momentumAxis j)) ^ 2 := by
  let f : Spatial.EuclideanSpace3 → ℝ := fun x => (φ.val.val x).re
  let p : Spatial.EuclideanSpace3 → ℝ := fun x =>
    (positiveHalfSpaceModeRepresentative n x).re
  let q := positiveHalfSpaceGroundSquareFunction n φ
  have hf : ContDiff ℝ ∞ f :=
    Complex.reCLM.contDiff.comp (φ.val.val.smooth (⊤ : ℕ∞))
  have hp : ContDiff ℝ ∞ p :=
    Complex.reCLM.contDiff.comp (positiveHalfSpaceModeRepresentative_contDiff n)
  have hq : ContDiff ℝ ∞ q := positiveHalfSpaceGroundSquareFunction_smooth n φ
  have hfs : HasCompactSupport f :=
    φ.val.property.comp_left (g := Complex.re) (by simp)
  have hqs : HasCompactSupport q := positiveHalfSpaceGroundSquareFunction_compact n φ
  have hdf : Continuous (fun x => fderiv ℝ f x (momentumAxis j)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdp : Continuous (fun x => fderiv ℝ p x (momentumAxis j)) :=
    (hp.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdq : Continuous (fun x => fderiv ℝ q x (momentumAxis j)) :=
    (hq.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi_f : Integrable (fun x => (fderiv ℝ f x (momentumAxis j)) ^ 2) volume := by
    have hi_f' : Integrable (fun x =>
        fderiv ℝ f x (momentumAxis j) * fderiv ℝ f x (momentumAxis j)) volume :=
      (hdf.mul hdf).integrable_of_hasCompactSupport
        ((hfs.fderiv_apply ℝ (momentumAxis j)).mul_right)
    simpa only [pow_two] using hi_f'
  have hi_pq : Integrable (fun x =>
      fderiv ℝ p x (momentumAxis j) * fderiv ℝ q x (momentumAxis j)) volume :=
    (hdp.mul hdq).integrable_of_hasCompactSupport
      ((hqs.fderiv_apply ℝ (momentumAxis j)).mul_left)
  have hdir := positiveHalfSpaceGround_integrated_directional n φ j
  change (∫ x in positiveNormalHalfSpace n,
    (fderiv ℝ f x (momentumAxis j)) ^ 2 -
    fderiv ℝ p x (momentumAxis j) * fderiv ℝ q x (momentumAxis j)) = _ at hdir
  rw [integral_sub hi_f.integrableOn hi_pq.integrableOn] at hdir
  have hibp := positiveHalfSpaceGroundSquare_coordinate_ibp n φ j
  dsimp only at hibp
  have hcomm : (∫ x in positiveNormalHalfSpace n,
      fderiv ℝ q x (momentumAxis j) * fderiv ℝ p x (momentumAxis j)) =
      ∫ x in positiveNormalHalfSpace n,
        fderiv ℝ p x (momentumAxis j) * fderiv ℝ q x (momentumAxis j) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => mul_comm _ _)
  rw [hcomm] at hibp
  linear_combination hdir + hibp

end Spatial.Analysis

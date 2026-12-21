import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundEqualityProductLimit

/-! Measurability of the literal singular reflected Coulomb weight and
of both compact and limiting weighted ratio-difference kernels. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

private theorem positiveHalfSpaceGround_kernel_measurable
    (n : Spatial.EuclideanSpace3) :
    Measurable (fun t : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      positiveHalfSpaceModeKernel n t.1 t.2) := by
  have hρ : Measurable pekarUnitChoquardRadialProfile :=
    pekarUnitChoquardRadialProfile_continuous.measurable
  have hx : Measurable (fun t : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      ‖t.1‖) := measurable_norm.comp measurable_fst
  have hy : Measurable (fun t : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      ‖t.2‖) := measurable_norm.comp measurable_snd
  have hd : Measurable (fun t : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      ‖t.1 - t.2‖) := measurable_norm.comp (measurable_fst.sub measurable_snd)
  have hr : Measurable (fun t : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      ‖t.1 - normalReflection n t.2‖) :=
    measurable_norm.comp (measurable_fst.sub
      ((normalReflection n).continuous.measurable.comp measurable_snd))
  change Measurable (fun t : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
    2 * pekarUnitChoquardRadialProfile ‖t.1‖ *
      pekarUnitChoquardRadialProfile ‖t.2‖ *
      (‖t.1 - t.2‖⁻¹ - ‖t.1 - normalReflection n t.2‖⁻¹))
  exact (((measurable_const.mul (hρ.comp hx)).mul (hρ.comp hy)).mul
    (hd.inv.sub hr.inv))

theorem positiveHalfSpaceGround_differenceKernel_measurable
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n) :
    Measurable (positiveHalfSpaceGroundDifferenceKernel n φ) := by
  have hK := positiveHalfSpaceGround_kernel_measurable n
  have hp : Measurable (fun x : Spatial.EuclideanSpace3 =>
      (positiveHalfSpaceModeRepresentative n x).re) :=
    Complex.continuous_re.measurable.comp
      (positiveHalfSpaceModeRepresentative_contDiff n).continuous.measurable
  have hz : Measurable (positiveHalfSpaceGroundRatioFunction n φ) :=
    (positiveHalfSpaceGroundRatioFunction_smooth n φ).continuous.measurable
  change Measurable (fun t : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
    positiveHalfSpaceModeKernel n t.1 t.2 *
      (positiveHalfSpaceModeRepresentative n t.1).re *
      (positiveHalfSpaceModeRepresentative n t.2).re *
      (positiveHalfSpaceGroundRatioFunction n φ t.1 -
        positiveHalfSpaceGroundRatioFunction n φ t.2) ^ 2)
  exact (((hK.mul (hp.comp measurable_fst)).mul (hp.comp measurable_snd)).mul
    (((hz.comp measurable_fst).sub (hz.comp measurable_snd)).pow_const (2 : ℕ)))

theorem positiveHalfSpaceGround_limitKernel_measurable
    (n : Spatial.EuclideanSpace3) (F : Spatial.EuclideanSpace3 → ℂ)
    (hF : Measurable F) :
    Measurable (positiveHalfSpaceGroundLimitKernel n F) := by
  have hK := positiveHalfSpaceGround_kernel_measurable n
  have hp : Measurable (fun x : Spatial.EuclideanSpace3 =>
      (positiveHalfSpaceModeRepresentative n x).re) :=
    Complex.continuous_re.measurable.comp
      (positiveHalfSpaceModeRepresentative_contDiff n).continuous.measurable
  have hq : Measurable (fun x : Spatial.EuclideanSpace3 =>
      (F x).re / (positiveHalfSpaceModeRepresentative n x).re) :=
    (Complex.continuous_re.measurable.comp hF).div hp
  change Measurable (fun t : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
    positiveHalfSpaceModeKernel n t.1 t.2 *
      (positiveHalfSpaceModeRepresentative n t.1).re *
      (positiveHalfSpaceModeRepresentative n t.2).re *
      ((F t.1).re / (positiveHalfSpaceModeRepresentative n t.1).re -
        (F t.2).re / (positiveHalfSpaceModeRepresentative n t.2).re) ^ 2)
  exact (((hK.mul (hp.comp measurable_fst)).mul (hp.comp measurable_snd)).mul
    (((hq.comp measurable_fst).sub (hq.comp measurable_snd)).pow_const (2 : ℕ)))

end Spatial.Analysis

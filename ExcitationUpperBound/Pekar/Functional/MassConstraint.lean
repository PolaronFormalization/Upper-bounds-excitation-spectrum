import ExcitationUpperBound.Pekar.Functional.Functional
import ExcitationUpperBound.Analysis.CompactTestProfiles
import ExcitationUpperBound.Analysis.NullSetRepresentatives

/-! A fixed actual compact test makes every nonnegative-mass constraint
nonempty. No minimizer, negative energy, or normalization hypothesis is assumed. -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

lemma compactSpatialCutoff_toLp_ne_zero : CompactSchwartzTest.toLp 2 compactSpatialCutoff ≠ 0 := by
  intro hz
  have ha := CompactSchwartzTest.toLp_ae 2 compactSpatialCutoff
  rw [hz] at ha
  have he : compactSpatialCutoff.val = (0 : Spatial.EuclideanSpace3 → ℂ) :=
    continuous_eq_of_ae_eq_volume compactSpatialCutoff.val.continuous continuous_const
      (ha.symm.trans (Lp.coeFn_zero ℂ 2 volume))
  have h0 := congrFun he (0 : Spatial.EuclideanSpace3)
  have hc : compactSpatialCutoff.val (0 : Spatial.EuclideanSpace3) = 1 := by
    rw [compactSpatialCutoff_apply, unitSpatialCutoff_eq_one (by simp)]
    norm_num
  rw [hc] at h0
  exact one_ne_zero h0

def pekarUnitTrial : SobolevWeakSpace 1 :=
  (‖CompactSchwartzTest.toLp 2 compactSpatialCutoff‖⁻¹ : ℝ) •
    compactTestToSobolev 1 compactSpatialCutoff

lemma pekarUnitTrial_mass_norm : ‖pekarUnitTrial.val (SobolevMultiIndex.zero 1)‖ = 1 := by
  change ‖(‖CompactSchwartzTest.toLp 2 compactSpatialCutoff‖⁻¹ : ℝ) •
    (compactTestToSobolev 1 compactSpatialCutoff).val (SobolevMultiIndex.zero 1)‖ = 1
  rw [compactTestToSobolev_zeroth, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr compactSpatialCutoff_toLp_ne_zero)

theorem pekarMassConstraint_nonempty {m : ℝ} (hm : 0 ≤ m) :
    {u : SobolevWeakSpace 1 | ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = m}.Nonempty := by
  refine ⟨(Real.sqrt m : ℝ) • pekarUnitTrial, ?_⟩
  change ‖(Real.sqrt m : ℝ) • pekarUnitTrial.val (SobolevMultiIndex.zero 1)‖ ^ 2 = m
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    pekarUnitTrial_mass_norm, mul_one, Real.sq_sqrt hm]

end Spatial.Analysis

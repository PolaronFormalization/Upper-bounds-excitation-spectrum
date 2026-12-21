import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundEqualityRatioPair

/-! Fubini turns the almost everywhere pairwise ratio equality into one
real scalar, and the original H¹₀ zeroth coordinate equals that scalar
times the literal positive translation mode almost everywhere on H. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_realForm_eq_zero_iff_mode_ae
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n)
    (hv : positiveHalfSpaceGround_realForm n hn v = 0) :
    ∃ c : ℝ,
      v.val.val (SobolevMultiIndex.zero 1) =ᵐ[
        (volume : Measure Spatial.EuclideanSpace3).restrict
          (positiveNormalHalfSpace n)]
        (fun x => c • positiveHalfSpaceModeRepresentative n x) := by
  obtain ⟨F, hF, hFae, hpair⟩ :=
    positiveHalfSpaceGround_equality_ratio_pair_ae n hn v hv
  let H := positiveNormalHalfSpace n
  let ν : Measure Spatial.EuclideanSpace3 := volume.restrict H
  have hnm : n ∈ H := by
    change 0 < ⟪n, n⟫_ℝ
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num
  have hνpos : (0 : ℝ≥0∞) < volume H :=
    IsOpen.measure_pos volume (isOpen_affinePositiveHalfSpace n 0) ⟨n, hnm⟩
  haveI : (ae ν).NeBot := (ae_restrict_neBot).mpr hνpos.ne'
  let r : Spatial.EuclideanSpace3 → ℝ := fun x =>
    (F x).re / (positiveHalfSpaceModeRepresentative n x).re
  have hiter : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, r x = r y :=
    Measure.ae_ae_of_ae_prod hpair
  obtain ⟨x₀, hx₀⟩ := hiter.exists
  let c : ℝ := r x₀
  have hr : ∀ᵐ x ∂ν, r x = c := hx₀.mono (fun x hx => hx.symm)
  have hmem : ∀ᵐ x ∂ν, x ∈ H :=
    ae_restrict_mem (isOpen_affinePositiveHalfSpace n 0).measurableSet
  have hvreal := halfSpaceRealZeroBoundary_coordinate_ae n v
    (SobolevMultiIndex.zero 1)
  refine ⟨c, ?_⟩
  filter_upwards [hr, hmem, hFae, hvreal] with x hx hH hF' hv'
  have hp : 0 < (positiveHalfSpaceModeRepresentative n x).re :=
    positiveHalfSpaceModeRepresentative_pos n hH
  have hFre : (F x).re = c * (positiveHalfSpaceModeRepresentative n x).re := by
    have he : (F x).re / (positiveHalfSpaceModeRepresentative n x).re = c := hx
    exact (div_eq_iff hp.ne').mp he
  rw [← hF']
  apply Complex.ext
  · change (F x).re = ((c : ℂ) * positiveHalfSpaceModeRepresentative n x).re
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact hFre
  · have hFim : (F x).im = 0 := by rw [hF']; exact hv'
    change (F x).im = ((c : ℂ) * positiveHalfSpaceModeRepresentative n x).im
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      positiveHalfSpaceModeRepresentative_im, mul_zero, zero_mul, add_zero]
    exact hFim

end Spatial.Analysis

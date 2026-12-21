import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeReflectionOddNullHalf

/-! The original real odd weak-form kernel vector is a scalar multiple of
the actual full-space translation-mode Sobolev vector. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_realOddNull_full_mode
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (h : SobolevRealWeakSpace 1)
    (hodd : sobolevRealOrthogonalIsometry (normalReflection n) h = -h)
    (hnull : ∀ k : SobolevRealWeakSpace 1, unitLinearizedRealForm h k = 0) :
    ∃ c : ℝ, SobolevRealWeakSpace.toComplex h =
      c • positiveHalfSpaceModeSobolev n := by
  obtain ⟨c, hhalf⟩ :=
    positiveHalfSpaceGround_realOddNull_half_mode_ae n hn h hodd hnull
  let H := positiveNormalHalfSpace n
  let ν : Measure Spatial.EuclideanSpace3 := volume.restrict H
  have hhalf' : halfSpaceL2Restriction n (h.val (SobolevMultiIndex.zero 1)) =ᵐ[ν]
      (fun x => c • positiveHalfSpaceModeRepresentative n x) := by
    exact hhalf
  have hmode : halfSpaceL2Restriction n
      ((positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1)) =ᵐ[ν]
        positiveHalfSpaceModeRepresentative n := by
    have hr := LpToLpRestrictCLM_coeFn ℂ H
      ((positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1))
    have hm := ae_restrict_of_ae (s := H)
      (positiveHalfSpaceModeSobolev_zeroth_ae n)
    exact hr.trans hm
  have hres : halfSpaceL2Restriction n (h.val (SobolevMultiIndex.zero 1)) =
      c • halfSpaceL2Restriction n
        ((positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1)) := by
    apply Lp.ext
    filter_upwards [hhalf', hmode,
      Lp.coeFn_smul c (halfSpaceL2Restriction n
        ((positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1)))]
      with x hh hm hs
    rw [hh, hs]
    simp only [Pi.smul_apply]
    rw [hm]
  have hoddcomplex : sobolevOrthogonalIsometry (normalReflection n)
      (SobolevRealWeakSpace.toComplex h) =
      -SobolevRealWeakSpace.toComplex h := by
    apply Subtype.ext
    change (sobolevRealOrthogonalIsometry (normalReflection n) h).val = (-h).val
    exact congrArg (fun w : SobolevRealWeakSpace 1 => w.val) hodd
  have hoddmode : sobolevOrthogonalIsometry (normalReflection n)
      (c • positiveHalfSpaceModeSobolev n) =
      -(c • positiveHalfSpaceModeSobolev n) := by
    change (sobolevOrthogonalIsometry (normalReflection n)).toLinearIsometry.toContinuousLinearMap
      (c • positiveHalfSpaceModeSobolev n) = _
    rw [ContinuousLinearMap.map_smul_of_tower]
    change c • sobolevOrthogonalIsometry (normalReflection n)
      (positiveHalfSpaceModeSobolev n) = _
    rw [positiveHalfSpaceModeSobolev_odd n hn, smul_neg]
  have hres' : halfSpaceL2Restriction n
      ((SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1)) =
      halfSpaceL2Restriction n
        ((c • positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1)) := by
    change halfSpaceL2Restriction n (h.val (SobolevMultiIndex.zero 1)) =
      halfSpaceL2Restriction n
        (c • (positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1))
    rw [(halfSpaceL2Restriction n).map_smul_of_tower]
    exact hres
  exact ⟨c, positiveHalfSpaceGround_odd_eq_of_restricted_zeroth_eq
    n hn _ _ hoddcomplex hoddmode hres'⟩

end Spatial.Analysis

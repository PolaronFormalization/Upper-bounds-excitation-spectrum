import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeReflectionOddRealLinearity

/-! Exact blueprint ReflectionOddKernel: the original real weak-form kernel
inside the reflection-odd H¹ graph is the real line of the literal
directional translation derivative. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

def positiveHalfSpaceGround_realDerivativeMode
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    SobolevRealWeakSpace 1 :=
  -positiveHalfSpaceGround_realMode n hn

theorem positiveHalfSpaceGround_realDerivativeMode_zeroth_ae
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    (SobolevRealWeakSpace.toComplex
      (positiveHalfSpaceGround_realDerivativeMode n hn)).val
        (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (fun x => fderiv ℝ pekarUnitChoquardRepresentative x n) := by
  change (-SobolevRealWeakSpace.toComplex
    (positiveHalfSpaceGround_realMode n hn)).val (SobolevMultiIndex.zero 1) =ᵐ[volume] _
  rw [positiveHalfSpaceGround_realMode_toComplex n hn]
  have hm := positiveHalfSpaceModeSobolev_zeroth_ae n
  filter_upwards [Lp.coeFn_neg
    ((positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1)), hm]
    with x hneg hm
  change ((-((positiveHalfSpaceModeSobolev n).val
      (SobolevMultiIndex.zero 1)) : Spatial.OnePhonon) x) = _
  rw [hneg]
  simp only [Pi.neg_apply, hm, neg_neg]

theorem positiveHalfSpaceGround_reflectionOddKernel_iff
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (h : SobolevRealWeakSpace 1) :
    (sobolevRealOrthogonalIsometry (normalReflection n) h = -h ∧
      ∀ k : SobolevRealWeakSpace 1, unitLinearizedRealForm h k = 0) ↔
    ∃ c : ℝ, h = c • positiveHalfSpaceGround_realDerivativeMode n hn := by
  constructor
  · rintro ⟨hodd, hnull⟩
    obtain ⟨c, hc⟩ := positiveHalfSpaceGround_realOddNull_full_mode n hn h hodd hnull
    have hr : h = c • positiveHalfSpaceGround_realMode n hn := by
      apply Subtype.ext
      have he := congrArg (fun w : SobolevWeakSpace 1 => w.val) hc
      rw [← positiveHalfSpaceGround_realMode_toComplex n hn] at he
      change h.val = (c • positiveHalfSpaceGround_realMode n hn).val at he
      exact he
    refine ⟨-c, ?_⟩
    change h = (-c) • (-positiveHalfSpaceGround_realMode n hn)
    simpa only [neg_smul, smul_neg, neg_neg] using hr
  · rintro ⟨c, rfl⟩
    let m := positiveHalfSpaceGround_realMode n hn
    have hoddm := positiveHalfSpaceGround_realMode_odd n hn
    have hoddneg : sobolevRealOrthogonalIsometry (normalReflection n) (-m) = -(-m) := by
      rw [map_neg, hoddm]
    constructor
    · change sobolevRealOrthogonalIsometry (normalReflection n) (c • (-m)) =
        -(c • (-m))
      rw [map_smul, hoddneg, smul_neg]
    · intro k
      have hneg : unitLinearizedRealForm (-m) k = 0 := by
        have hs := positiveHalfSpaceGround_realForm_smul_left (-1) m k
        have hz : unitLinearizedRealForm m k = 0 := by
          dsimp only [m]
          exact positiveHalfSpaceGround_realMode_form_null n hn k
        rw [neg_one_smul, hz, mul_zero] at hs
        exact hs
      change unitLinearizedRealForm (c • (-m)) k = 0
      rw [positiveHalfSpaceGround_realForm_smul_left, hneg, mul_zero]

end Spatial.Analysis

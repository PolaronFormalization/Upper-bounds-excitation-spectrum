import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeTranslationLinearity
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeTranslationCovariance
import ExcitationUpperBound.Pekar.Orbit.OrbitGramOrthogonality

/-! Orthogonal covariance and the L² Gram matrix of the literal normalized
translation derivatives. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace Spatial.Analysis

private theorem translation_realDerivativeMode_congr
    {n m : Spatial.EuclideanSpace3} (he : n = m)
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) :
    positiveHalfSpaceGround_realDerivativeMode n hn =
      positiveHalfSpaceGround_realDerivativeMode m hm := by
  subst m
  rfl

private lemma translation_profile_orthogonal
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (n x : Spatial.EuclideanSpace3) :
    positiveHalfSpaceModeProfile n (U x) =
      positiveHalfSpaceModeProfile (U.symm n) x := by
  have hi := U.inner_map_map (U.symm n) x
  simp only [U.apply_symm_apply] at hi
  unfold positiveHalfSpaceModeProfile
  rw [U.norm_map, ← hi]

theorem positiveHalfSpaceGround_mode_orthogonal
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (n : Spatial.EuclideanSpace3) :
    sobolevOrthogonalIsometry U (positiveHalfSpaceModeSobolev n) =
      positiveHalfSpaceModeSobolev (U.symm n) := by
  apply sobolevWeakSpace_zeroth_injective 1
  change (sobolevOrthogonalIsometry U (positiveHalfSpaceModeSobolev n)).val
    (SobolevMultiIndex.zero 1) =
    (positiveHalfSpaceModeSobolev (U.symm n)).val
      (SobolevMultiIndex.zero 1)
  rw [sobolevOrthogonalIsometry_zero]
  apply Lp.ext
  have ha := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae
    (positiveHalfSpaceModeSobolev_zeroth_ae n)
  have hne : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [orthogonalPullback_ae U
      ((positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1)),
    ha, positiveHalfSpaceModeSobolev_zeroth_ae (U.symm n), hne]
      with x hp hn hx hx0
  rw [hp, hn, hx]
  have hUx : U x ≠ 0 := by
    intro he
    have hz := congrArg (fun y : Spatial.EuclideanSpace3 => ‖y‖) he
    rw [U.norm_map] at hz
    exact hx0 (norm_eq_zero.mp (by simpa only [norm_zero] using hz))
  rw [← positiveHalfSpaceModeProfile_eq_neg_derivative n hUx,
    ← positiveHalfSpaceModeProfile_eq_neg_derivative (U.symm n) hx0,
    translation_profile_orthogonal U n x]

theorem positiveHalfSpaceGround_realDerivative_zeroth_ne_zero
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    (positiveHalfSpaceGround_realDerivativeMode n hn).val
      (SobolevMultiIndex.zero 1) ≠ 0 := by
  intro hz
  have hae := positiveHalfSpaceGround_realDerivativeMode_zeroth_ae n hn
  change (positiveHalfSpaceGround_realDerivativeMode n hn).val
    (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (fun x => fderiv ℝ pekarUnitChoquardRepresentative x n) at hae
  rw [hz] at hae
  have hzero : (fun x : Spatial.EuclideanSpace3 =>
      fderiv ℝ pekarUnitChoquardRepresentative x n) =ᵐ[volume]
      (fun _ => (0 : ℂ)) := by
    filter_upwards [hae.symm] with x hx
    simpa using hx
  have hcont : Continuous (fun x : Spatial.EuclideanSpace3 =>
      fderiv ℝ pekarUnitChoquardRepresentative x n) := by
    have hd : ContDiff ℝ ∞ (fderiv ℝ pekarUnitChoquardRepresentative) :=
      (contDiff_infty_iff_fderiv.mp pekarUnitChoquardRepresentative_contDiff).2
    exact (hd.clm_apply contDiff_const).continuous
  have he := congrFun (continuous_eq_of_ae_eq_volume hcont continuous_const hzero) n
  have hnH : n ∈ positiveNormalHalfSpace n := by
    change 0 < ⟪n, n⟫_ℝ
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num
  have hp := positiveHalfSpaceModeRepresentative_pos n hnH
  change 0 < (-fderiv ℝ pekarUnitChoquardRepresentative n n).re at hp
  rw [he] at hp
  norm_num at hp

theorem positiveHalfSpaceGround_realDerivative_toComplex
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    SobolevRealWeakSpace.toComplex
      (positiveHalfSpaceGround_realDerivativeMode n hn) =
        -positiveHalfSpaceModeSobolev n := by
  have he : SobolevRealWeakSpace.toComplex
      (-positiveHalfSpaceGround_realMode n hn) =
        -SobolevRealWeakSpace.toComplex
          (positiveHalfSpaceGround_realMode n hn) := by
    apply Subtype.ext
    rfl
  change SobolevRealWeakSpace.toComplex
    (-positiveHalfSpaceGround_realMode n hn) = _
  rw [he, positiveHalfSpaceGround_realMode_toComplex]

theorem positiveHalfSpaceGround_realDerivative_orthogonal
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    sobolevRealOrthogonalIsometry U
        (positiveHalfSpaceGround_realDerivativeMode n hn) =
      positiveHalfSpaceGround_realDerivativeMode (U.symm n)
        (by simpa only [U.symm.norm_map] using hn) := by
  apply Subtype.ext
  have hcomm (g : SobolevRealWeakSpace 1) :
      SobolevRealWeakSpace.toComplex (sobolevRealOrthogonalIsometry U g) =
        sobolevOrthogonalIsometry U (SobolevRealWeakSpace.toComplex g) := by
    apply Subtype.ext
    rfl
  have he : SobolevRealWeakSpace.toComplex
      (sobolevRealOrthogonalIsometry U
        (positiveHalfSpaceGround_realDerivativeMode n hn)) =
      SobolevRealWeakSpace.toComplex
        (positiveHalfSpaceGround_realDerivativeMode (U.symm n)
          (by simpa only [U.symm.norm_map] using hn)) := by
    rw [hcomm, positiveHalfSpaceGround_realDerivative_toComplex,
      map_neg, positiveHalfSpaceGround_mode_orthogonal,
      positiveHalfSpaceGround_realDerivative_toComplex]
  exact congrArg (fun g : SobolevWeakSpace 1 => g.val) he

private lemma translation_axis_reflection (i j : Fin 3) :
    normalReflection (momentumAxis i) (momentumAxis j) =
      if j = i then -momentumAxis j else momentumAxis j := by
  rw [normalReflection_apply _ (momentumAxis_norm i)]
  have hi : ⟪momentumAxis i, momentumAxis j⟫_ℝ =
      if j = i then 1 else 0 := by
    simp [momentumAxis, EuclideanSpace.inner_single_left,
      EuclideanSpace.single, PiLp.single_apply, eq_comm]
  rw [hi]
  by_cases h : j = i
  · subst j
    simp only [ite_true]
    module
  · simp [h]

private lemma translation_axis_reflection_symm (i j : Fin 3) :
    (normalReflection (momentumAxis i)).symm (momentumAxis j) =
      if j = i then -momentumAxis j else momentumAxis j := by
  rw [normalReflection, Submodule.reflection_symm]
  exact translation_axis_reflection i j

theorem positiveHalfSpaceGround_translationGram_offDiagonal
    {i j : Fin 3} (hij : i ≠ j) :
    ⟪(positiveHalfSpaceGround_realDerivativeMode (momentumAxis i)
        (momentumAxis_norm i)).val (SobolevMultiIndex.zero 1),
      (positiveHalfSpaceGround_realDerivativeMode (momentumAxis j)
        (momentumAxis_norm j)).val (SobolevMultiIndex.zero 1)⟫_ℂ = 0 := by
  let U := normalReflection (momentumAxis i)
  let gi := positiveHalfSpaceGround_realDerivativeMode (momentumAxis i)
    (momentumAxis_norm i)
  let gj := positiveHalfSpaceGround_realDerivativeMode (momentumAxis j)
    (momentumAxis_norm j)
  have hUj : U.symm (momentumAxis j) = momentumAxis j := by
    simpa only [U, translation_axis_reflection_symm, Ne.symm hij, ite_false]
  have hi : sobolevRealOrthogonalIsometry U gi = -gi := by
    have hodd := (positiveHalfSpaceGround_reflectionOddKernel_iff
      (momentumAxis i) (momentumAxis_norm i) gi).mpr
        ⟨1, by change gi = (1 : ℝ) • gi; simp⟩
    exact hodd.1
  have hj : sobolevRealOrthogonalIsometry U gj = gj := by
    have he := positiveHalfSpaceGround_realDerivative_orthogonal U
      (momentumAxis j) (momentumAxis_norm j)
    exact he.trans (translation_realDerivativeMode_congr hUj _ _)
  have he := (orthogonalPullback U).inner_map_map
    (gi.val (SobolevMultiIndex.zero 1))
    (gj.val (SobolevMultiIndex.zero 1))
  rw [← sobolevRealOrthogonalIsometry_zero U gi,
    ← sobolevRealOrthogonalIsometry_zero U gj, hi, hj,
    Submodule.coe_neg] at he
  change ⟪-gi.val (SobolevMultiIndex.zero 1),
    gj.val (SobolevMultiIndex.zero 1)⟫_ℂ = _ at he
  rw [inner_neg_left] at he
  change ⟪gi.val (SobolevMultiIndex.zero 1),
    gj.val (SobolevMultiIndex.zero 1)⟫_ℂ = 0
  linear_combination (-1 / 2 : ℂ) * he

theorem positiveHalfSpaceGround_translationGram_norm_eq (i j : Fin 3) :
    ‖(positiveHalfSpaceGround_realDerivativeMode (momentumAxis i)
        (momentumAxis_norm i)).val (SobolevMultiIndex.zero 1)‖ =
      ‖(positiveHalfSpaceGround_realDerivativeMode (momentumAxis j)
        (momentumAxis_norm j)).val (SobolevMultiIndex.zero 1)‖ := by
  classical
  let U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3 :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have haxis : U (momentumAxis j) = momentumAxis i := by
    simpa only [U, momentumAxis, Equiv.swap_apply_right] using
      EuclideanSpace.piLpCongrLeft_single (Equiv.swap i j) j (1 : ℝ)
  have haxis' : U.symm (momentumAxis i) = momentumAxis j := by
    have he := congrArg U.symm haxis
    simpa only [U.symm_apply_apply] using he.symm
  have he := congrArg
    (fun g : SobolevRealWeakSpace 1 => ‖g.val (SobolevMultiIndex.zero 1)‖)
    (positiveHalfSpaceGround_realDerivative_orthogonal U
      (momentumAxis i) (momentumAxis_norm i))
  have hm : positiveHalfSpaceGround_realDerivativeMode (U.symm (momentumAxis i))
      (by simpa only [U.symm.norm_map] using (momentumAxis_norm i)) =
      positiveHalfSpaceGround_realDerivativeMode (momentumAxis j)
        (momentumAxis_norm j) :=
    translation_realDerivativeMode_congr haxis' _ _
  rw [hm, sobolevRealOrthogonalIsometry_zero,
    (orthogonalPullback U).norm_map] at he
  exact he

def positiveHalfSpaceGround_translationGramConstant : ℝ :=
  ‖(positiveHalfSpaceGround_realDerivativeMode (momentumAxis 0)
    (momentumAxis_norm 0)).val (SobolevMultiIndex.zero 1)‖ ^ 2

theorem positiveHalfSpaceGround_translationGramConstant_pos :
    0 < positiveHalfSpaceGround_translationGramConstant := by
  unfold positiveHalfSpaceGround_translationGramConstant
  exact sq_pos_of_pos (norm_pos_iff.mpr
    (positiveHalfSpaceGround_realDerivative_zeroth_ne_zero
      (momentumAxis 0) (momentumAxis_norm 0)))

theorem positiveHalfSpaceGround_translationGram_eq_diagonal (i j : Fin 3) :
    (⟪(positiveHalfSpaceGround_realDerivativeMode (momentumAxis i)
        (momentumAxis_norm i)).val (SobolevMultiIndex.zero 1),
      (positiveHalfSpaceGround_realDerivativeMode (momentumAxis j)
        (momentumAxis_norm j)).val (SobolevMultiIndex.zero 1)⟫_ℂ).re =
      if i = j then positiveHalfSpaceGround_translationGramConstant else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖(positiveHalfSpaceGround_realDerivativeMode (momentumAxis i)
      (momentumAxis_norm i)).val (SobolevMultiIndex.zero 1)‖ : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re,
      positiveHalfSpaceGround_translationGram_norm_eq i 0]
    rfl
  · simp only [hij, ite_false,
      positiveHalfSpaceGround_translationGram_offDiagonal hij, Complex.zero_re]

end Spatial.Analysis

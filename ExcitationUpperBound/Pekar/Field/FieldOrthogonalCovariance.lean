import ExcitationUpperBound.Analysis.Riesz.RieszTranslationCovariance
import ExcitationUpperBound.Pekar.Orbit.OrbitRadialCovariance
import ExcitationUpperBound.Pekar.Density.DensityTranslation
import ExcitationUpperBound.Pekar.Field.ChosenFieldTranslationDerivative
import ExcitationUpperBound.Pekar.Hessian.ResponseOperatorKernelModes

/-! Orthogonal covariance needed for the literal Pekar field translation Gram.
Only the existing density exponent L^(6/5) and the original L² field occur. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace
namespace Spatial.Analysis
private lemma orthogonal_sixFifths_coe :
    ((6/5 : ℝ≥0) : ℝ≥0∞) = (6/5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (6/5 : ℝ≥0∞)) := ⟨by
  rw [← orthogonal_sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6/5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6/5 by norm_num))⟩

/-- Pullback of the actual Coulomb density class at its required exponent. -/
def rieszDensityOrthogonalPullback
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3) :
    Lp ℂ (6/5) (volume : Measure Spatial.EuclideanSpace3) →ₗᵢ[ℂ]
      Lp ℂ (6/5) (volume : Measure Spatial.EuclideanSpace3) :=
  Lp.compMeasurePreservingₗᵢ ℂ U (measurePreserving_spatialOrthogonal U)

lemma rieszDensityOrthogonalPullback_ae
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (f : Lp ℂ (6/5) (volume : Measure Spatial.EuclideanSpace3)) :
    rieszDensityOrthogonalPullback U f =ᵐ[volume] (fun x => f (U x)) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_spatialOrthogonal U)

lemma rieszTestConvolution_orthogonal
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (φ : CompactSchwartzTest) (x : Spatial.EuclideanSpace3) :
    rieszTestConvolution (CompactSchwartzTest.compOrthogonal φ U) x =
      rieszTestConvolution φ (U x) := by
  rw [rieszTestConvolution_apply,rieszTestConvolution_apply]
  have he := (measurePreserving_spatialOrthogonal U).integral_comp
    U.toHomeomorph.measurableEmbedding
    (fun y : Spatial.EuclideanSpace3 => rieszKernelOne y • φ.val (U x-y))
  calc
    _ = ∫ y : Spatial.EuclideanSpace3, rieszKernelOne (U y) • φ.val (U x-U y) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => by
        simp only [CompactSchwartzTest.compOrthogonal_apply,map_sub,rieszKernelOne,U.norm_map])
    _ = _ := he

private lemma densityOrthogonalPullback_test
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (φ : CompactSchwartzTest) :
    rieszDensityOrthogonalPullback U (CompactSchwartzTest.toLp (6/5) φ) =
      CompactSchwartzTest.toLp (6/5) (CompactSchwartzTest.compOrthogonal φ U) := by
  apply Lp.ext
  have hp := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae
    (CompactSchwartzTest.toLp_ae (6/5) φ)
  filter_upwards [rieszDensityOrthogonalPullback_ae U (CompactSchwartzTest.toLp (6/5) φ),hp,
    CompactSchwartzTest.toLp_ae (6/5) (CompactSchwartzTest.compOrthogonal φ U)] with x ha hb hc
  exact ha.trans (hb.trans hc.symm)

private lemma rieszDual_orthogonal_test
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (φ : CompactSchwartzTest) :
    rieszDualSobolevOperator (rieszDensityOrthogonalPullback U (CompactSchwartzTest.toLp (6/5) φ)) =
      orthogonalPullback U (rieszDualSobolevOperator (CompactSchwartzTest.toLp (6/5) φ)) := by
  rw [densityOrthogonalPullback_test]
  apply Lp.ext
  have hp := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae
    (rieszDualSobolevOperator_test_ae φ)
  filter_upwards [rieszDualSobolevOperator_test_ae (CompactSchwartzTest.compOrthogonal φ U),
    orthogonalPullback_ae U (rieszDualSobolevOperator (CompactSchwartzTest.toLp (6/5) φ)),hp]
    with x ha hb hc
  rw [ha,hb,hc,rieszTestConvolution_orthogonal]

/-- The original dual Riesz extension commutes with genuine orthogonal pullback. -/
theorem rieszDualSobolevOperator_orthogonal
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (f : Lp ℂ (6/5) (volume : Measure Spatial.EuclideanSpace3)) :
    rieszDualSobolevOperator (rieszDensityOrthogonalPullback U f) =
      orthogonalPullback U (rieszDualSobolevOperator f) := by
  have hp : (6/5 : ℝ≥0∞) ≠ ⊤ := by
    rw [← orthogonal_sixFifths_coe]
    exact ENNReal.coe_ne_top
  have he : (fun f : Lp ℂ (6/5) (volume : Measure Spatial.EuclideanSpace3) =>
      rieszDualSobolevOperator (rieszDensityOrthogonalPullback U f)) =
      (fun f : Lp ℂ (6/5) (volume : Measure Spatial.EuclideanSpace3) =>
        orthogonalPullback U (rieszDualSobolevOperator f)) := by
    apply Continuous.ext_on (CompactSchwartzTest.denseRange_toLp (6/5) hp)
      (rieszDualSobolevOperator.continuous.comp (rieszDensityOrthogonalPullback U).continuous)
      ((orthogonalPullback U).continuous.comp rieszDualSobolevOperator.continuous)
    rintro f ⟨φ,rfl⟩
    exact rieszDual_orthogonal_test U φ
  exact congrFun he f

lemma sobolevCoulombDensity_orthogonal_ae
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (u : SobolevWeakSpace 1) :
    sobolevCoulombDensity (sobolevOrthogonalPullback U u) =ᵐ[volume]
      (fun x => sobolevCoulombDensity u (U x)) := by
  filter_upwards [orthogonalPullback_ae U (u.val (SobolevMultiIndex.zero 1))] with x hx
  change ‖(sobolevOrthogonalPullback U u).val (SobolevMultiIndex.zero 1) x‖ ^ 2 =
    ‖u.val (SobolevMultiIndex.zero 1) (U x)‖ ^ 2
  rw [sobolevOrthogonalPullback_zero,hx]

/-- The exact density field is covariant on the original electron H¹ graph. -/
theorem pekarDensityField_orthogonal
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (u : SobolevWeakSpace 1) :
    pekarDensityField (sobolevOrthogonalPullback U u) = orthogonalPullback U (pekarDensityField u) := by
  let A := ((sobolevCoulombDensity_memLp_sixFifths (sobolevOrthogonalPullback U u)).ofReal (K := ℂ)).toLp
    (fun x => (sobolevCoulombDensity (sobolevOrthogonalPullback U u) x : ℂ))
  let B := ((sobolevCoulombDensity_memLp_sixFifths u).ofReal (K := ℂ)).toLp
    (fun x => (sobolevCoulombDensity u x : ℂ))
  have hA : A =ᵐ[volume] (fun x => (sobolevCoulombDensity (sobolevOrthogonalPullback U u) x : ℂ)) :=
    MemLp.coeFn_toLp _
  have hB : B =ᵐ[volume] (fun x => (sobolevCoulombDensity u x : ℂ)) := MemLp.coeFn_toLp _
  have hclass : A = rieszDensityOrthogonalPullback U B := by
    apply Lp.ext
    have hp := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae hB
    filter_upwards [hA,rieszDensityOrthogonalPullback_ae U B,hp,
      sobolevCoulombDensity_orthogonal_ae U u] with x ha ht hb hρ
    change A x = (sobolevCoulombDensity (sobolevOrthogonalPullback U u) x : ℂ) at ha
    change rieszDensityOrthogonalPullback U B x = B (U x) at ht
    change B (U x) = (sobolevCoulombDensity u (U x) : ℂ) at hb
    rw [ha,ht,hb]
    exact congrArg (fun r : ℝ => (r : ℂ)) hρ
  change rieszDualSobolevOperator A = orthogonalPullback U (rieszDualSobolevOperator B)
  rw [hclass,rieszDualSobolevOperator_orthogonal]

/-- The single centered Pekar field is invariant under every orthogonal map. -/
theorem pekarChosenField_orthogonal
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3) :
    orthogonalPullback U pekarChosenField = pekarChosenField := by
  have h := pekarDensityField_orthogonal U pekarCenteredMinimizer
  rw [pekarCenteredMinimizer_orthogonal] at h
  exact h.symm

/-- The exact x−a translation convention under orthogonal pullback. -/
lemma orthogonalPullback_translation
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (a : Spatial.EuclideanSpace3) (f : Spatial.OnePhonon) :
    orthogonalPullback U (lpTranslation 2 (U a) f) =
      lpTranslation 2 a (orthogonalPullback U f) := by
  apply Lp.ext
  have hU := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae
    (lpTranslation_ae 2 (U a) f)
  have hT := (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) a).quasiMeasurePreserving.ae (orthogonalPullback_ae U f)
  filter_upwards [orthogonalPullback_ae U (lpTranslation 2 (U a) f),hU,
    lpTranslation_ae 2 a (orthogonalPullback U f),hT] with x ha hb hc hd
  rw [ha,hb,hc,hd,map_sub]

/-- Differentiating the actual field orbit gives axis covariance, including
reflection signs. No pointwise field regularity is assumed. -/
theorem pekarChosenFieldSpatialGenerator_axis_covariance
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (j k : Fin 3) (c : ℝ) (haxis : U (momentumAxis j) = c • momentumAxis k) :
    orthogonalPullback U (c • pekarChosenFieldSpatialGenerator k) =
      pekarChosenFieldSpatialGenerator j := by
  have hk := pekarChosenField_translation_axis_hasDerivAt_zero k
  have hs := hk.scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_mul c) (by simp)
  have hscale : HasDerivAt
      (fun t : ℝ => lpTranslation 2 ((c*t) • momentumAxis k) pekarChosenField)
      (c • pekarChosenFieldSpatialGenerator k) 0 := by
    with_unfolding_all simpa only [Function.comp_def,mul_one,id_eq] using hs
  have hd := ((orthogonalPullback U).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hscale
  have hfun : (fun t : ℝ => orthogonalPullback U
      (lpTranslation 2 ((c*t) • momentumAxis k) pekarChosenField)) =
      (fun t : ℝ => lpTranslation 2 (t • momentumAxis j) pekarChosenField) := by
    funext t
    have he := orthogonalPullback_translation U (t • momentumAxis j) pekarChosenField
    rw [map_smul,haxis,smul_smul,pekarChosenField_orthogonal] at he
    simpa only [mul_comm] using he
  change HasDerivAt (fun t : ℝ => orthogonalPullback U
    (lpTranslation 2 ((c*t) • momentumAxis k) pekarChosenField))
    (orthogonalPullback U (c • pekarChosenFieldSpatialGenerator k)) 0 at hd
  rw [hfun] at hd
  exact hd.unique (pekarChosenField_translation_axis_hasDerivAt_zero j)

private lemma field_axis_reflection (i l : Fin 3) :
    normalReflection (momentumAxis i) (momentumAxis l) =
      if l = i then -momentumAxis l else momentumAxis l := by
  rw [normalReflection_apply _ (momentumAxis_norm i)]
  have hi : ⟪momentumAxis i,momentumAxis l⟫_ℝ = if l = i then 1 else 0 := by
    simp [momentumAxis,EuclideanSpace.inner_single_left,
      EuclideanSpace.single,PiLp.single_apply,eq_comm]
  rw [hi]
  by_cases h : l = i
  · subst l
    simp only [ite_true]
    module
  · simp [h]

lemma pekarChosenFieldSpatialGenerator_norm_eq (j k : Fin 3) :
    ‖pekarChosenFieldSpatialGenerator j‖ = ‖pekarChosenFieldSpatialGenerator k‖ := by
  let U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3 :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j k)
  have haxis : U (momentumAxis j) = (1 : ℝ) • momentumAxis k := by
    simpa only [U,momentumAxis,Equiv.swap_apply_left,one_smul] using
      EuclideanSpace.piLpCongrLeft_single (Equiv.swap j k) j (1 : ℝ)
  have h := pekarChosenFieldSpatialGenerator_axis_covariance U j k 1 haxis
  rw [one_smul] at h
  have hn := congrArg norm h
  rw [(orthogonalPullback U).norm_map] at hn
  exact hn.symm

lemma pekarChosenFieldSpatialGenerator_inner_eq_zero {j k : Fin 3} (hjk : j ≠ k) :
    ⟪pekarChosenFieldSpatialGenerator j,pekarChosenFieldSpatialGenerator k⟫_ℂ = 0 := by
  let U := normalReflection (momentumAxis j)
  have hj := pekarChosenFieldSpatialGenerator_axis_covariance U j j (-1) (by
    simp only [U,field_axis_reflection,ite_true,neg_one_smul])
  have hk := pekarChosenFieldSpatialGenerator_axis_covariance U k k 1 (by
    simp only [U,field_axis_reflection,Ne.symm hjk,ite_false,one_smul])
  have hj' : orthogonalPullback U (pekarChosenFieldSpatialGenerator j) =
      -pekarChosenFieldSpatialGenerator j := by
    apply neg_eq_iff_eq_neg.mp
    simpa only [neg_one_smul,map_neg] using hj
  rw [one_smul] at hk
  have he := (orthogonalPullback U).inner_map_map
    (pekarChosenFieldSpatialGenerator j) (pekarChosenFieldSpatialGenerator k)
  rw [hj',hk,inner_neg_left] at he
  linear_combination (-1/2 : ℂ) * he

lemma pekarChosenFieldRealSpatialGenerator_norm_eq (j k : Fin 3) :
    ‖pekarChosenFieldRealSpatialGenerator j‖ = ‖pekarChosenFieldRealSpatialGenerator k‖ := by
  rw [← norm_hessianRealFieldInclusion (pekarChosenFieldRealSpatialGenerator j),
    ← norm_hessianRealFieldInclusion (pekarChosenFieldRealSpatialGenerator k),
    pekarChosenFieldRealSpatialGenerator_inclusion,pekarChosenFieldRealSpatialGenerator_inclusion]
  exact pekarChosenFieldSpatialGenerator_norm_eq j k

/-- The literal derivative Gram constant; generators use −∂φ, which leaves G unchanged. -/
def pekarFieldTranslationGramConstant : ℝ := ‖pekarChosenFieldRealSpatialGenerator 0‖ ^ 2

lemma pekarFieldTranslationGramConstant_pos : 0 < pekarFieldTranslationGramConstant :=
  sq_pos_of_pos (norm_pos_iff.mpr (pekarChosenFieldSpatialGenerators_linearIndependent.ne_zero 0))

/-- Exact diagonal Gram identity for the original real L² field derivatives. -/
theorem pekarChosenFieldRealSpatialGenerator_gram (j k : Fin 3) :
    ⟪pekarChosenFieldRealSpatialGenerator j,pekarChosenFieldRealSpatialGenerator k⟫_ℝ =
      if j = k then pekarFieldTranslationGramConstant else 0 := by
  by_cases hjk : j = k
  · subst k
    rw [if_pos rfl,real_inner_self_eq_norm_sq,pekarChosenFieldRealSpatialGenerator_norm_eq j 0]
    rfl
  · rw [if_neg hjk]
    have h := hessianRealFieldInclusion_inner (pekarChosenFieldRealSpatialGenerator j)
      (pekarChosenFieldRealSpatialGenerator k)
    rw [pekarChosenFieldRealSpatialGenerator_inclusion,pekarChosenFieldRealSpatialGenerator_inclusion,
      pekarChosenFieldSpatialGenerator_inner_eq_zero hjk] at h
    have hr := congrArg Complex.re h
    simpa only [Complex.zero_re,Complex.ofReal_re] using hr.symm

/-- The source τ=G^(-1/2)∂φ: the established x−a generator is −∂φ,
so the minus sign is essential. These are the original real L² classes. -/
def pekarFieldTranslationMode (j : Fin 3) :
    Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (-(Real.sqrt pekarFieldTranslationGramConstant)⁻¹) • pekarChosenFieldRealSpatialGenerator j

lemma pekarFieldTranslationMode_orthonormal : Orthonormal ℝ pekarFieldTranslationMode := by
  classical
  apply orthonormal_iff_ite.mpr
  intro j k
  have hG := pekarFieldTranslationGramConstant_pos
  have hs := Real.sq_sqrt hG.le
  have hr : Real.sqrt pekarFieldTranslationGramConstant ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hG)
  simp only [pekarFieldTranslationMode,real_inner_smul_left,real_inner_smul_right,
    pekarChosenFieldRealSpatialGenerator_gram]
  by_cases hjk : j = k
  · simp only [if_pos hjk]
    field_simp [hr]
    nlinarith [hs]
  · simp only [if_neg hjk]
    ring

/-- Normalization preserves exactly the original translation subspace. -/
lemma span_pekarFieldTranslationMode :
    Submodule.span ℝ (Set.range pekarFieldTranslationMode) = hessianTranslationSpace := by
  have hc : (-(Real.sqrt pekarFieldTranslationGramConstant)⁻¹) ≠ 0 :=
    neg_ne_zero.mpr (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr pekarFieldTranslationGramConstant_pos)))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨j,rfl⟩
    exact hessianTranslationSpace.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro x ⟨j,rfl⟩
    have he : pekarChosenFieldRealSpatialGenerator j =
        (-(Real.sqrt pekarFieldTranslationGramConstant)⁻¹)⁻¹ • pekarFieldTranslationMode j := by
      rw [pekarFieldTranslationMode,smul_smul,inv_mul_cancel₀ hc,one_smul]
    rw [he]
    exact (Submodule.span ℝ (Set.range pekarFieldTranslationMode)).smul_mem _
      (Submodule.subset_span ⟨j,rfl⟩)

end Spatial.Analysis

import ExcitationUpperBound.Pekar.Field.FieldOrthogonalCovariance
import ExcitationUpperBound.Pekar.Orbit.OrbitL2TranslationDerivative
import ExcitationUpperBound.Pekar.Hessian.InternalResponseEigenbasis

/-! The negative x−a orbit generators are the literal compact-test weak
spatial derivatives of the original chosen field. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

private lemma field_translation_pairing (a : Spatial.EuclideanSpace3)
    (u v : Spatial.OnePhonon) :
    ⟪u,lpTranslation 2 a v⟫_ℂ = ⟪lpTranslation 2 (-a) u,v⟫_ℂ := by
  have h := (lpTranslation 2 a).inner_map_map (lpTranslation 2 (-a) u) v
  rw [lpTranslation_add,add_neg_cancel,lpTranslation_zero] at h
  exact h

/-- Exact first weak derivative equation, with its translation sign fixed. -/
theorem pekarChosenField_weakDerivative (j : Fin 3) (φ : CompactSchwartzTest) :
    ⟪CompactSchwartzTest.toLp 2 φ,-pekarChosenFieldSpatialGenerator j⟫_ℂ =
      -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ),pekarChosenField⟫_ℂ := by
  let tφ := CompactSchwartzTest.toLp 2 φ
  let dφ := CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)
  have ht := lpTranslation_sobolev_axis_hasDerivAt (compactTestToSobolev 1 φ) j 0
  have hz : (compactTestToSobolev 1 φ).val (SobolevMultiIndex.zero 1) = tφ := by
    change CompactSchwartzTest.toLp 2 (sobolevTestDerivative (SobolevMultiIndex.zero 1) φ) = tφ
    rw [sobolevTestDerivative_zero]
  have hj : (compactTestToSobolev 1 φ).val (sobolevFirstIndex j) = dφ := by
    change CompactSchwartzTest.toLp 2 (sobolevTestDerivative (sobolevFirstIndex j) φ) = dφ
    rw [sobolevTestDerivative_firstIndex]
  rw [hz,hj] at ht
  simp only [zero_add,lpTranslation_zero] at ht
  have hneg := ht.scomp_of_eq 0 (hasDerivAt_id (0 : ℝ)).neg (by simp)
  have htneg : HasDerivAt (fun t : ℝ => lpTranslation 2 (-(t • momentumAxis j)) tφ) dφ 0 := by
    with_unfolding_all simpa only [Function.comp_def,Pi.neg_apply,id_eq,neg_smul,neg_one_smul,one_smul,neg_neg] using hneg
  let L := (innerSL ℂ tφ).restrictScalars ℝ
  have hf := L.hasFDerivAt.comp_hasDerivAt 0 (pekarChosenField_translation_axis_hasDerivAt_zero j)
  let J : Spatial.OnePhonon →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ pekarChosenField).restrictScalars ℝ)
  have hg := J.hasFDerivAt.comp_hasDerivAt 0 htneg
  have hfun : (fun t : ℝ => L (lpTranslation 2 (t • momentumAxis j) pekarChosenField)) =
      (fun t : ℝ => J (lpTranslation 2 (-(t • momentumAxis j)) tφ)) := by
    funext t
    change ⟪tφ,lpTranslation 2 (t • momentumAxis j) pekarChosenField⟫_ℂ =
      starRingEnd ℂ ⟪pekarChosenField,lpTranslation 2 (-(t • momentumAxis j)) tφ⟫_ℂ
    rw [field_translation_pairing,inner_conj_symm]
  simp only [Function.comp_def] at hf hg
  rw [hfun] at hf
  have he := hf.unique hg
  have he' : ⟪tφ,pekarChosenFieldSpatialGenerator j⟫_ℂ = ⟪dφ,pekarChosenField⟫_ℂ := by
    change ⟪tφ,pekarChosenFieldSpatialGenerator j⟫_ℂ = starRingEnd ℂ ⟪pekarChosenField,dφ⟫_ℂ at he
    simpa only [inner_conj_symm] using he
  rw [inner_neg_right,he']

/-- The normalized real mode is precisely G^(-1/2) times the original weak
field derivative, with no phase or arbitrary translation-basis replacement. -/
theorem pekarFieldTranslationMode_weakDerivative (j : Fin 3) :
    hessianRealFieldInclusion (pekarFieldTranslationMode j) =
      (Real.sqrt pekarFieldTranslationGramConstant)⁻¹ • (-pekarChosenFieldSpatialGenerator j) := by
  rw [pekarFieldTranslationMode,map_smul,pekarChosenFieldRealSpatialGenerator_inclusion]
  simp only [neg_smul,smul_neg]

/-- The literal three normalized derivative modes and all internal modes are
jointly orthonormal on the original real L² field. -/
theorem pekarHessian_translation_internal_orthonormal :
    Orthonormal ℝ (Sum.elim pekarFieldTranslationMode
      (fun n => (internalModeBasis n).val)) := by
  constructor
  · rintro (j|n)
    · exact pekarFieldTranslationMode_orthonormal.norm_eq_one j
    · exact internalModeBasis_orthonormal.norm_eq_one n
  · rintro (i|i) (j|j) hne
    · exact pekarFieldTranslationMode_orthonormal.inner_eq_zero
        (fun h => hne (congrArg Sum.inl h))
    · exact internalModeBasis_translation_orthogonal i j
    · have hc : ⟪(internalModeBasis i).val,pekarFieldTranslationMode j⟫_ℝ =
          ⟪pekarFieldTranslationMode j,(internalModeBasis i).val⟫_ℝ := real_inner_comm _ _
      exact hc.trans (internalModeBasis_translation_orthogonal j i)
    · exact internalModeBasis_orthonormal.inner_eq_zero
        (fun h => hne (congrArg Sum.inr h))

end Spatial.Analysis

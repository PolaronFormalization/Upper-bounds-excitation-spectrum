import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffResponseReal

/-! A literal real and complex field eigenbasis for the cutoff response,
with the three original translations and every internal kernel direction. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
namespace Spatial.Analysis
local notation "F" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

def PekarCutoffFieldModeIndex (L : ℝ) := Fin 3 ⊕ PekarCutoffInternalModeIndex L

def pekarCutoffRealFamily (L : ℝ) : PekarCutoffFieldModeIndex L → F :=
  Sum.elim pekarFieldTranslationMode (fun i => (pekarCutoffInternalBasis L i).val)

theorem pekarCutoffInternalBasis_translation_orthogonal (L : ℝ)
    (j : Fin 3) (i : PekarCutoffInternalModeIndex L) :
    ⟪pekarFieldTranslationMode j,(pekarCutoffInternalBasis L i).val⟫_ℝ = 0 :=
  (mem_pekarInternalFieldSpace_iff _).1 (pekarCutoffInternalBasis L i).property j

theorem pekarCutoffRealFamily_orthonormal (L : ℝ) :
    Orthonormal ℝ (pekarCutoffRealFamily L) := by
  constructor
  · intro i
    rcases i with j|i
    · exact pekarFieldTranslationMode_orthonormal.norm_eq_one j
    · exact (pekarCutoffInternalBasis L).orthonormal.norm_eq_one i
  · intro i j hij
    rcases i with i|i <;> rcases j with j|j
    · exact pekarFieldTranslationMode_orthonormal.inner_eq_zero
        (fun h => hij (congrArg Sum.inl h))
    · exact pekarCutoffInternalBasis_translation_orthogonal L i j
    · change ⟪(pekarCutoffInternalBasis L i).val,pekarFieldTranslationMode j⟫_ℝ=0
      rw [real_inner_comm]
      exact pekarCutoffInternalBasis_translation_orthogonal L j i
    · exact (pekarCutoffInternalBasis L).orthonormal.inner_eq_zero
        (fun h => hij (congrArg Sum.inr h))

theorem pekarCutoffRealFamily_total (L : ℝ) (x : F)
    (hx : ∀ i, ⟪pekarCutoffRealFamily L i,x⟫_ℝ = 0) : x=0 := by
  have hmem : x ∈ pekarInternalFieldSpace :=
    (mem_pekarInternalFieldSpace_iff x).2 (fun j => hx (Sum.inl j))
  let y : pekarInternalFieldSpace := ⟨x,hmem⟩
  have hy : y=0 := by
    apply (pekarCutoffInternalBasis L).repr.injective
    ext i
    rw [(pekarCutoffInternalBasis L).repr_apply_apply]
    have h : ⟪pekarCutoffInternalBasis L i,y⟫_ℝ = 0 := hx (Sum.inr i)
    simpa using h
  exact congrArg Subtype.val hy

def pekarCutoffRealBasis (L : ℝ) : HilbertBasis (PekarCutoffFieldModeIndex L) ℝ F :=
  HilbertBasis.mkOfOrthogonalEqBot (pekarCutoffRealFamily_orthonormal L) (by
    apply le_antisymm ?_ bot_le
    intro x hx
    change x=0
    apply pekarCutoffRealFamily_total L x
    intro i
    exact (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span ⟨i,rfl⟩))

@[simp] theorem pekarCutoffRealBasis_apply (L : ℝ) (i : PekarCutoffFieldModeIndex L) :
    pekarCutoffRealBasis L i = pekarCutoffRealFamily L i :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) i

def pekarCutoffComplexFamily (L : ℝ) (i : PekarCutoffFieldModeIndex L) : Spatial.OnePhonon :=
  hessianRealFieldInclusion (pekarCutoffRealFamily L i)

theorem pekarCutoffComplexFamily_orthonormal (L : ℝ) :
    Orthonormal ℂ (pekarCutoffComplexFamily L) :=
  orthonormal_hessianRealFieldInclusion _ (pekarCutoffRealFamily_orthonormal L)

theorem pekarCutoffComplexFamily_total (L : ℝ) (x : Spatial.OnePhonon)
    (hx : ∀ i, ⟪pekarCutoffComplexFamily L i,x⟫_ℂ=0) : x=0 :=
  realFieldFamily_complex_total _ (pekarCutoffRealFamily_total L) x hx

def pekarCutoffComplexBasis (L : ℝ) :
    HilbertBasis (PekarCutoffFieldModeIndex L) ℂ Spatial.OnePhonon :=
  HilbertBasis.mkOfOrthogonalEqBot (pekarCutoffComplexFamily_orthonormal L) (by
    apply le_antisymm ?_ bot_le
    intro x hx
    change x=0
    apply pekarCutoffComplexFamily_total L x
    intro i
    exact (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span ⟨i,rfl⟩))

@[simp] theorem pekarCutoffComplexBasis_apply (L : ℝ) (i : PekarCutoffFieldModeIndex L) :
    pekarCutoffComplexBasis L i = hessianRealFieldInclusion (pekarCutoffRealBasis L i) := by
  rw [pekarCutoffRealBasis_apply]
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) i

def pekarCutoffResponseWeight (L : ℝ) : PekarCutoffFieldModeIndex L → ℝ :=
  Sum.elim (fun _ => 0) (pekarCutoffInternalEigenvalue L)

theorem pekarCutoffRealResponseOperator_translation (L : ℝ) (j : Fin 3) :
    pekarCutoffRealResponseOperator L (pekarFieldTranslationMode j)=0 := by
  have hp : pekarRealInternalProjection (pekarFieldTranslationMode j)=0 := by
    simp only [pekarRealInternalProjection_apply, pekarFieldTranslationProjection_mode, sub_self]
  simp only [pekarCutoffRealResponseOperator, ContinuousLinearMap.comp_apply, hp, map_zero]

theorem pekarCutoffRealBasis_eigenvector (L : ℝ) (i : PekarCutoffFieldModeIndex L) :
    pekarCutoffRealResponseOperator L (pekarCutoffRealBasis L i) =
      pekarCutoffResponseWeight L i • pekarCutoffRealBasis L i := by
  rcases i with j|i
  · simpa [pekarCutoffRealFamily, pekarCutoffResponseWeight] using
      pekarCutoffRealResponseOperator_translation L j
  · simpa [pekarCutoffRealFamily, pekarCutoffResponseWeight] using
      pekarCutoffInternalBasis_eigenvector L i

theorem pekarCutoffComplexBasis_eigenvector (L : ℝ) (i : PekarCutoffFieldModeIndex L) :
    pekarCutoffResponseOperator L (pekarCutoffComplexBasis L i) =
      (pekarCutoffResponseWeight L i : ℂ) • pekarCutoffComplexBasis L i := by
  rw [pekarCutoffComplexBasis_apply, ← pekarCutoffRealResponseOperator_inclusion,
    pekarCutoffRealBasis_eigenvector]
  exact hessianRealFieldInclusion.map_smul _ _

theorem pekarCutoffResponseWeight_nonneg (L : ℝ) (i : PekarCutoffFieldModeIndex L) :
    0 ≤ pekarCutoffResponseWeight L i := by
  rcases i with j|i
  · exact le_rfl
  · exact pekarCutoffInternalEigenvalue_nonneg L i

end Spatial.Analysis

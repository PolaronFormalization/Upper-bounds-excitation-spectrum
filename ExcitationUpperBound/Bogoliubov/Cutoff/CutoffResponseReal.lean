import ExcitationUpperBound.Analysis.SharpFourierCutoffReality
import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffResponseGap
import ExcitationUpperBound.Analysis.CompactResponseEigenbasis

/-! The actual cutoff response on the real internal field space, with a
complete compact-operator eigenbasis. Kernel eigenspaces are retained. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

namespace Spatial.Analysis
local notation "F" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

/-- Orthogonal projection onto the real complement of translations. -/
def pekarRealInternalProjection : F →L[ℝ] F :=
  ContinuousLinearMap.id ℝ F - pekarFieldTranslationProjection

@[simp] theorem pekarRealInternalProjection_apply (f : F) :
    pekarRealInternalProjection f = f - pekarFieldTranslationProjection f := rfl

theorem pekarRealInternalProjection_mem (f : F) :
    pekarRealInternalProjection f ∈ pekarInternalFieldSpace :=
  sub_pekarFieldTranslationProjection_mem f

theorem pekarRealInternalProjection_eq_self (f : F) (hf : f ∈ pekarInternalFieldSpace) :
    pekarRealInternalProjection f = f := by
  have hz : pekarFieldTranslationProjection f = 0 := by
    change f ∈ pekarFieldTranslationProjection.ker
    rwa [pekarFieldTranslationProjection_kernel]
  simp [hz]

theorem pekarRealInternalProjection_inclusion (f : F) :
    hessianRealFieldInclusion (pekarRealInternalProjection f) =
      pekarComplexInternalProjection (hessianRealFieldInclusion f) := by
  rw [pekarComplexInternalProjection_eq_sub_translation]
  simp only [pekarRealInternalProjection_apply, map_sub, sub_apply,
    ContinuousLinearMap.id_apply, realFieldOperatorComplexification_inclusion]

theorem pekarComplexInternalProjection_adjoint :
    pekarComplexInternalProjection.adjoint = pekarComplexInternalProjection :=
  pekarComplexInternalProjection_isPositive.isSymmetric.clm_adjoint_eq

theorem pekarCutoffResponseOperator_eq_compression (L : ℝ) :
    pekarCutoffResponseOperator L =
      pekarComplexInternalProjection.comp ((sharpFourierCutoff L).comp
        (complexResponseOperator.comp ((sharpFourierCutoff L).comp
          pekarComplexInternalProjection))) := by
  unfold pekarCutoffResponseOperator pekarCutoffResponseFactor
  simp only [ContinuousLinearMap.adjoint_comp, sharpFourierCutoff_adjoint,
    pekarComplexInternalProjection_adjoint]
  apply ContinuousLinearMap.ext
  intro f
  simp only [ContinuousLinearMap.comp_apply]
  exact congrArg (fun x => pekarComplexInternalProjection (sharpFourierCutoff L x))
    (congrArg (fun T : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon =>
      T (sharpFourierCutoff L (pekarComplexInternalProjection f)))
      pekarCenteredResponseFactor_adjoint_comp_self)

/-- The real compression Π₁ C_L D C_L Π₁, with the physical Fourier cutoff. -/
def pekarCutoffRealResponseOperator (L : ℝ) : F →L[ℝ] F :=
  pekarRealInternalProjection.comp ((sharpFourierCutoffReal L).comp
    (responseOperator.comp ((sharpFourierCutoffReal L).comp pekarRealInternalProjection)))

theorem pekarCutoffRealResponseOperator_inclusion (L : ℝ) (f : F) :
    hessianRealFieldInclusion (pekarCutoffRealResponseOperator L f) =
      pekarCutoffResponseOperator L (hessianRealFieldInclusion f) := by
  rw [pekarCutoffResponseOperator_eq_compression]
  simp only [pekarCutoffRealResponseOperator, ContinuousLinearMap.comp_apply]
  rw [← pekarRealInternalProjection_inclusion f, ← sharpFourierCutoffReal_inclusion,
    complexResponseOperator, realFieldOperatorComplexification_inclusion,
    ← sharpFourierCutoffReal_inclusion, ← pekarRealInternalProjection_inclusion]

theorem pekarCutoffRealResponseOperator_isPositive (L : ℝ) :
    (pekarCutoffRealResponseOperator L).IsPositive := by
  constructor
  · intro f g
    have h := (pekarCutoffResponseOperator_isPositive L).isSymmetric
      (hessianRealFieldInclusion f) (hessianRealFieldInclusion g)
    change ⟪pekarCutoffResponseOperator L (hessianRealFieldInclusion f),
        hessianRealFieldInclusion g⟫_ℂ =
      ⟪hessianRealFieldInclusion f,
        pekarCutoffResponseOperator L (hessianRealFieldInclusion g)⟫_ℂ at h
    rw [← pekarCutoffRealResponseOperator_inclusion,
      ← pekarCutoffRealResponseOperator_inclusion,
      hessianRealFieldInclusion_inner, hessianRealFieldInclusion_inner] at h
    exact Complex.ofReal_injective h
  · intro f
    have h := (pekarCutoffResponseOperator_isPositive L).re_inner_nonneg_left
      (hessianRealFieldInclusion f)
    rw [← pekarCutoffRealResponseOperator_inclusion,
      hessianRealFieldInclusion_inner] at h
    exact h

theorem pekarCutoffRealResponseOperator_isCompact (L : ℝ) :
    IsCompactOperator (pekarCutoffRealResponseOperator L) :=
  ((responseOperator_traceEstimate.1.comp_clm
    ((sharpFourierCutoffReal L).comp pekarRealInternalProjection)).clm_comp
      (sharpFourierCutoffReal L)).clm_comp pekarRealInternalProjection

theorem pekarCutoffRealResponseOperator_mem (L : ℝ) (f : F) :
    pekarCutoffRealResponseOperator L f ∈ pekarInternalFieldSpace :=
  pekarRealInternalProjection_mem _

/-- The real cutoff response restricted to the actual translation complement. -/
def pekarCutoffInternalResponse (L : ℝ) :
    pekarInternalFieldSpace →L[ℝ] pekarInternalFieldSpace :=
  (pekarCutoffRealResponseOperator L).restrict (fun f _ => pekarCutoffRealResponseOperator_mem L f)

theorem pekarCutoffInternalResponse_isPositive (L : ℝ) :
    (pekarCutoffInternalResponse L).IsPositive :=
  ⟨(pekarCutoffRealResponseOperator_isPositive L).isSymmetric.restrict_invariant
    (fun f _ => pekarCutoffRealResponseOperator_mem L f),
    fun f => (pekarCutoffRealResponseOperator_isPositive L).2 f.val⟩

theorem pekarCutoffInternalResponse_isCompact (L : ℝ) :
    IsCompactOperator (pekarCutoffInternalResponse L) :=
  (pekarCutoffRealResponseOperator_isCompact L).restrict'
    (fun f _ => pekarCutoffRealResponseOperator_mem L f)

def PekarCutoffInternalModeIndex (L : ℝ) :=
  CompactResponseEigenbasisIndex (pekarCutoffInternalResponse L)

/-- Every real internal direction, including the cutoff kernel, is represented. -/
def pekarCutoffInternalBasis (L : ℝ) :
    HilbertBasis (PekarCutoffInternalModeIndex L) ℝ pekarInternalFieldSpace :=
  compactResponseEigenbasis (pekarCutoffInternalResponse L)
    (pekarCutoffInternalResponse_isCompact L) (pekarCutoffInternalResponse_isPositive L).isSymmetric

def pekarCutoffInternalEigenvalue (L : ℝ) (i : PekarCutoffInternalModeIndex L) : ℝ := i.1

theorem pekarCutoffInternalBasis_eigenvector (L : ℝ) (i : PekarCutoffInternalModeIndex L) :
    pekarCutoffRealResponseOperator L (pekarCutoffInternalBasis L i).val =
      pekarCutoffInternalEigenvalue L i • (pekarCutoffInternalBasis L i).val :=
  congrArg Subtype.val (compactResponseEigenbasis_eigenvector (pekarCutoffInternalResponse L)
    (pekarCutoffInternalResponse_isCompact L) (pekarCutoffInternalResponse_isPositive L).isSymmetric i)

theorem pekarCutoffInternalEigenvalue_nonneg (L : ℝ) (i : PekarCutoffInternalModeIndex L) :
    0 ≤ pekarCutoffInternalEigenvalue L i :=
  compactResponseEigenbasis_eigenvalue_nonneg (pekarCutoffInternalResponse L)
    (pekarCutoffInternalResponse_isCompact L) (pekarCutoffInternalResponse_isPositive L) i

theorem pekarCutoffInternalEigenvalue_uniform_gap :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      ∀ i : PekarCutoffInternalModeIndex L,
        internalHessianFrequency ^ 2 / 2 ≤ 1 - pekarCutoffInternalEigenvalue L i := by
  obtain ⟨L₀,hL₀,hgap⟩ := pekarCutoffResponseOperator_uniform_internal_gap
  refine ⟨L₀,hL₀,fun L hL i => ?_⟩
  let e := pekarCutoffInternalBasis L i
  have hi : pekarComplexInternalProjection (hessianRealFieldInclusion e.val) =
      hessianRealFieldInclusion e.val := by
    rw [← pekarRealInternalProjection_inclusion,
      pekarRealInternalProjection_eq_self _ e.property]
  have h := hgap L hL (hessianRealFieldInclusion e.val) hi
  have hn : ‖hessianRealFieldInclusion e.val‖ = 1 := by
    rw [norm_hessianRealFieldInclusion]
    exact (pekarCutoffInternalBasis L).orthonormal.norm_eq_one i
  rw [hn, ← pekarCutoffRealResponseOperator_inclusion,
    hessianRealFieldInclusion_inner] at h
  change internalHessianFrequency ^ 2 / 2 * 1 ^ 2 ≤
    1 ^ 2 - ⟪e.val, pekarCutoffRealResponseOperator L e.val⟫_ℝ at h
  rw [pekarCutoffInternalBasis_eigenvector, inner_smul_right,
    real_inner_self_eq_norm_sq] at h
  have he : ‖e.val‖ = 1 := (pekarCutoffInternalBasis L).orthonormal.norm_eq_one i
  simpa [he] using h

end Spatial.Analysis

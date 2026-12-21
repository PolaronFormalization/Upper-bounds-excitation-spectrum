import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffModeMomentum
import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffResponseTrace
import ExcitationUpperBound.Pekar.Field.FieldOrdinaryWeakIdentification
import ExcitationUpperBound.Bogoliubov.Modes.FiniteModeSelection

/-! Concrete finite selections of the actual cutoff response eigenbasis.
The original translation modes and the complete cutoff kernel remain in
the unsqueezed complement. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
namespace Spatial.Analysis
open Spatial.Bosons

abbrev PekarSelectedCutoffComplement (L : ℝ) (s : Finset (PekarCutoffFieldModeIndex L)) :=
  FiniteModeComplement s

def pekarSelectedCutoffBasis (L : ℝ) (s : Finset (PekarCutoffFieldModeIndex L)) :
    HilbertBasis (Fin s.card ⊕ PekarSelectedCutoffComplement L s) ℂ Spatial.OnePhonon :=
  finiteModeSelectedBasis (pekarCutoffComplexBasis L) s

def pekarSelectedCutoffWeight (L : ℝ) (s : Finset (PekarCutoffFieldModeIndex L))
    (i : Fin s.card) : ℝ := pekarCutoffResponseWeight L (s.equivFin.symm i).val

def pekarSelectedCutoffFullWeight (L : ℝ) (s : Finset (PekarCutoffFieldModeIndex L))
    (i : Fin s.card ⊕ PekarSelectedCutoffComplement L s) : ℝ :=
  pekarCutoffResponseWeight L (finiteModeSelectionEquiv s i)

@[simp] theorem pekarSelectedCutoffBasis_inl (L : ℝ) (s : Finset (PekarCutoffFieldModeIndex L))
    (i : Fin s.card) :
    pekarSelectedCutoffBasis L s (Sum.inl i)=pekarCutoffComplexBasis L (s.equivFin.symm i).val :=
  finiteModeSelectedBasis_inl _ _ _

@[simp] theorem pekarSelectedCutoffFullWeight_inl (L : ℝ)
    (s : Finset (PekarCutoffFieldModeIndex L)) (i : Fin s.card) :
    pekarSelectedCutoffFullWeight L s (Sum.inl i)=pekarSelectedCutoffWeight L s i := rfl

theorem pekarSelectedCutoffWeight_nonneg (L : ℝ) (s : Finset (PekarCutoffFieldModeIndex L))
    (i : Fin s.card) : 0≤pekarSelectedCutoffWeight L s i :=
  pekarCutoffResponseWeight_nonneg L _

theorem pekarSelectedCutoffWeight_trace_bound (L : ℝ) (s : Finset (PekarCutoffFieldModeIndex L)) :
    (∑ i, pekarSelectedCutoffWeight L s i)≤pekarResponseTraceBound := by
  unfold pekarSelectedCutoffWeight
  rw [finiteModeSelection_sum]
  exact pekarCutoffResponseWeight_sum_le L s

theorem pekarPositiveCutoffMode_uniform_gap :
    ∃ L₀ : ℝ, 0<L₀ ∧ ∀ L : ℝ, L₀≤L → ∀ i : PekarPositiveCutoffModeIndex L,
      internalHessianFrequency^2/2≤1-pekarCutoffResponseWeight L i.val := by
  obtain ⟨L₀,hL₀,hgap⟩ := pekarCutoffInternalEigenvalue_uniform_gap
  refine ⟨L₀,hL₀,fun L hL i => ?_⟩
  rcases i with ⟨j|k,hpos⟩
  · exact False.elim (lt_irrefl 0 hpos)
  · exact hgap L hL k

def pekarSelectedCutoffPositiveMode (L : ℝ) (s : Finset (PekarCutoffFieldModeIndex L))
    (hs : ∀ i∈s, 0<pekarCutoffResponseWeight L i) (i : Fin s.card) :
    PekarPositiveCutoffModeIndex L :=
  ⟨(s.equivFin.symm i).val,hs _ (s.equivFin.symm i).property⟩

theorem pekarSelectedCutoffPositiveMode_injective (L : ℝ)
    (s : Finset (PekarCutoffFieldModeIndex L)) (hs : ∀ i∈s, 0<pekarCutoffResponseWeight L i) :
    Function.Injective (pekarSelectedCutoffPositiveMode L s hs) := by
  intro i j hij
  apply finiteModeSelection_injective s
  exact congrArg (fun z : PekarPositiveCutoffModeIndex L => z.val) hij

theorem pekarPositiveCutoffMode_translation_orthogonal (L : ℝ)
    (i : PekarPositiveCutoffModeIndex L) (j : Fin 3) :
    ⟪pekarCutoffComplexBasis L i.val,hessianRealFieldInclusion (pekarFieldTranslationMode j)⟫_ℂ=0 := by
  rcases i with ⟨k|k,hpos⟩
  · exact False.elim (lt_irrefl 0 hpos)
  · rw [pekarCutoffComplexBasis_apply,pekarCutoffRealBasis_apply]
    change ⟪hessianRealFieldInclusion (pekarCutoffInternalBasis L k).val,
      hessianRealFieldInclusion (pekarFieldTranslationMode j)⟫_ℂ=0
    rw [hessianRealFieldInclusion_inner,real_inner_comm,
      pekarCutoffInternalBasis_translation_orthogonal,Complex.ofReal_zero]

theorem pekarPositiveCutoffMode_derivative_orthogonal (L : ℝ)
    (i : PekarPositiveCutoffModeIndex L) (j : Fin 3) :
    ⟪pekarCutoffComplexBasis L i.val,hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [j])⟫_ℂ=0 := by
  have ht := pekarPositiveCutoffMode_translation_orthogonal L i j
  rw [pekarFieldTranslationMode_weakDerivative,← pekarFieldOrdinaryDerivative_inclusion,
    RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right] at ht
  have hn : (((Real.sqrt pekarFieldTranslationGramConstant)⁻¹ : ℝ) : ℂ)≠0 := by
    exact_mod_cast inv_ne_zero (Real.sqrt_pos.2 pekarFieldTranslationGramConstant_pos).ne'
  exact (mul_eq_zero.mp ht).resolve_left hn

theorem pekarSelectedCutoffBasis_derivative_orthogonal (L : ℝ)
    (s : Finset (PekarCutoffFieldModeIndex L)) (hs : ∀ i∈s, 0<pekarCutoffResponseWeight L i)
    (i : Fin s.card) (j : Fin 3) :
    ⟪pekarSelectedCutoffBasis L s (Sum.inl i),
      hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [j])⟫_ℂ=0 := by
  rw [pekarSelectedCutoffBasis_inl]
  exact pekarPositiveCutoffMode_derivative_orthogonal L (pekarSelectedCutoffPositiveMode L s hs i) j

end Spatial.Analysis

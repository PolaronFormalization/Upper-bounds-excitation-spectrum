import ExcitationUpperBound.Analysis.OneSidedResponseModeSelection
import ExcitationUpperBound.Pekar.SelectedCutoffModes

/-! Concrete one-sided comparison of the finitely many needed cutoff modes
with the original ordered internal response modes. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators Classical
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Spatial.Analysis
local notation "F" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

def pekarInternalRealResponseOperator : F →L[ℝ] F :=
  pekarRealInternalProjection.comp (responseOperator.comp pekarRealInternalProjection)

theorem pekarInternalResponseOperator_eq_compression :
    pekarInternalResponseOperator=pekarComplexInternalProjection.comp
      (complexResponseOperator.comp pekarComplexInternalProjection) := by
  unfold pekarInternalResponseOperator pekarInternalResponseFactor
  simp only [ContinuousLinearMap.adjoint_comp,pekarComplexInternalProjection_adjoint]
  apply ContinuousLinearMap.ext
  intro f
  simp only [ContinuousLinearMap.comp_apply]
  exact congrArg pekarComplexInternalProjection
    (congrArg (fun T : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon => T (pekarComplexInternalProjection f))
      pekarCenteredResponseFactor_adjoint_comp_self)

theorem pekarInternalRealResponseOperator_inclusion (f : F) :
    hessianRealFieldInclusion (pekarInternalRealResponseOperator f)=
      pekarInternalResponseOperator (hessianRealFieldInclusion f) := by
  have hD (g : F) : hessianRealFieldInclusion (responseOperator g)=
      complexResponseOperator (hessianRealFieldInclusion g) :=
    (realFieldOperatorComplexification_inclusion responseOperator g).symm
  calc
    _ = pekarComplexInternalProjection
        (hessianRealFieldInclusion (responseOperator (pekarRealInternalProjection f))) :=
      pekarRealInternalProjection_inclusion _
    _ = pekarComplexInternalProjection (complexResponseOperator
        (hessianRealFieldInclusion (pekarRealInternalProjection f))) :=
      congrArg pekarComplexInternalProjection (hD _)
    _ = pekarComplexInternalProjection (complexResponseOperator
        (pekarComplexInternalProjection (hessianRealFieldInclusion f))) :=
      congrArg (fun z => pekarComplexInternalProjection (complexResponseOperator z))
        (pekarRealInternalProjection_inclusion f)
    _ = _ := (congrArg (fun T : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon =>
      T (hessianRealFieldInclusion f)) pekarInternalResponseOperator_eq_compression).symm

theorem pekarInternalRealResponseOperator_eigenvector (j : ℕ) :
    pekarInternalRealResponseOperator (internalModeBasis j).val=
      internalResponseEigenvalue j • (internalModeBasis j).val := by
  have hp := pekarRealInternalProjection_eq_self _ (internalModeBasis j).property
  have he := internalModeBasis_eigenvector j
  calc
    _ = pekarRealInternalProjection (responseOperator
        (pekarRealInternalProjection (internalModeBasis j).val)) := rfl
    _ = pekarRealInternalProjection (responseOperator (internalModeBasis j).val) :=
      congrArg (fun f => pekarRealInternalProjection (responseOperator f)) hp
    _ = pekarRealInternalProjection
        (internalResponseEigenvalue j • (internalModeBasis j).val) :=
      congrArg pekarRealInternalProjection he
    _ = _ := (pekarRealInternalProjection.map_smul _ _).trans
      (congrArg (fun f : F => internalResponseEigenvalue j • f) hp)

theorem pekarCutoffRealResponseOperator_opNorm_difference :
    ∃ C : ℝ, 0≤C ∧ ∀ L : ℝ, 0<L →
      ‖pekarInternalRealResponseOperator-pekarCutoffRealResponseOperator L‖≤C/Real.sqrt L := by
  obtain ⟨C,hC,h⟩ := pekarCutoffResponseOperator_opNorm_difference
  refine ⟨C,hC,fun L hL => ?_⟩
  have he (f : F) : hessianRealFieldInclusion
      ((pekarInternalRealResponseOperator-pekarCutoffRealResponseOperator L) f)=
        (pekarInternalResponseOperator-pekarCutoffResponseOperator L) (hessianRealFieldInclusion f) := by
    change hessianRealFieldInclusion
      (pekarInternalRealResponseOperator f-pekarCutoffRealResponseOperator L f)=_
    calc
      _ = hessianRealFieldInclusion (pekarInternalRealResponseOperator f)-
          hessianRealFieldInclusion (pekarCutoffRealResponseOperator L f) :=
        hessianRealFieldInclusion.map_sub _ _
      _ = pekarInternalResponseOperator (hessianRealFieldInclusion f)-
          pekarCutoffResponseOperator L (hessianRealFieldInclusion f) :=
        congrArg₂ (fun x y : Spatial.OnePhonon => x-y)
          (pekarInternalRealResponseOperator_inclusion f) (pekarCutoffRealResponseOperator_inclusion L f)
      _ = _ := rfl
  have hb : ‖pekarInternalRealResponseOperator-pekarCutoffRealResponseOperator L‖≤
      ‖pekarInternalResponseOperator-pekarCutoffResponseOperator L‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    calc
      _ = ‖hessianRealFieldInclusion
          ((pekarInternalRealResponseOperator-pekarCutoffRealResponseOperator L) f)‖ :=
        (norm_hessianRealFieldInclusion _).symm
      _ = ‖(pekarInternalResponseOperator-pekarCutoffResponseOperator L) (hessianRealFieldInclusion f)‖ :=
        congrArg norm (he f)
      _ ≤ ‖pekarInternalResponseOperator-pekarCutoffResponseOperator L‖*‖hessianRealFieldInclusion f‖ :=
        (pekarInternalResponseOperator-pekarCutoffResponseOperator L).le_opNorm _
      _ = _ := congrArg (fun r : ℝ =>
        ‖pekarInternalResponseOperator-pekarCutoffResponseOperator L‖*r) (norm_hessianRealFieldInclusion f)
  exact hb.trans ((norm_sub_rev _ _).le.trans (h L hL))

/-- Finitely many distinct interacting cutoff modes have the required
one-sided response approximation and a fixed positive response lower bound. -/
theorem pekarCutoff_modes_oneSided_comparison :
    ∃ C : ℝ, 0<C ∧ ∀ q : ℕ, ∃ L₀ : ℝ, 1≤L₀ ∧ ∀ L : ℝ, L₀≤L →
      ∃ e : Fin q → PekarPositiveCutoffModeIndex L, Function.Injective e ∧
        ∀ j : Fin q,
          internalResponseEigenvalue j.val-C/Real.sqrt L≤pekarCutoffResponseWeight L (e j).val ∧
          internalResponseEigenvalue q/2≤pekarCutoffResponseWeight L (e j).val := by
  obtain ⟨C,hC,hCbound⟩ := pekarCutoffRealResponseOperator_opNorm_difference
  let B := C+1
  have hB : 0<B := by dsimp [B];linarith
  refine ⟨2*B,by positivity,fun q => ?_⟩
  let a := internalResponseEigenvalue q
  have ha : 0<a := internalResponseEigenvalue_pos q
  let L₀ := max 1 ((4*B/a)^2)
  refine ⟨L₀,le_max_left _ _,fun L hL => ?_⟩
  have hLpos : 0<L := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hL)
  have hroot : 0<Real.sqrt L := Real.sqrt_pos.2 hLpos
  have hrootsq : (4*B/a)^2≤L := (le_max_right _ _).trans hL
  have hrootlower : 4*B/a≤Real.sqrt L := Real.le_sqrt_of_sq_le hrootsq
  have hmul : 4*B≤a*Real.sqrt L := by
    have he := (div_le_iff₀ ha).mp hrootlower
    nlinarith
  let ε := B/Real.sqrt L
  have hε : 0<ε := div_pos hB hroot
  have hεsmall : ε≤a/4 := by
    apply (div_le_iff₀ hroot).2
    nlinarith
  have hnorm : ‖pekarInternalRealResponseOperator-pekarCutoffRealResponseOperator L‖≤ε :=
    (hCbound L hLpos).trans (div_le_div_of_nonneg_right (by dsimp [B];linarith) hroot.le)
  obtain ⟨e,he,hebound⟩ := exists_oneSided_response_mode_selection
    (fun j => (internalModeBasis j).val) internalModeBasis_orthonormal
    pekarInternalRealResponseOperator (pekarCutoffRealResponseOperator L)
    internalResponseEigenvalue pekarInternalRealResponseOperator_eigenvector
    internalResponseEigenvalue_antitone (pekarCutoffRealBasis L)
    (pekarCutoffRealResponseOperator_isPositive L).isSymmetric (pekarCutoffResponseWeight L)
    (pekarCutoffRealBasis_eigenvector L) (pekarCutoffResponseWeight_trace_bound L).1
    q hε hnorm (by change 2*ε<a;linarith)
  have hlower (j : Fin q) : a/2≤pekarCutoffResponseWeight L (e j) := by
    have hj := hebound j
    have hmono := internalResponseEigenvalue_antitone (Nat.le_of_lt j.isLt)
    change a ≤ internalResponseEigenvalue j.val at hmono
    linarith
  let f : Fin q → PekarPositiveCutoffModeIndex L := fun j =>
    ⟨e j,lt_of_lt_of_le (by positivity : 0<a/2) (hlower j)⟩
  refine ⟨f,fun i j hij => he (congrArg Subtype.val hij),fun j => ⟨?_,hlower j⟩⟩
  have hj := hebound j
  change internalResponseEigenvalue j.val-(2*B)/Real.sqrt L≤pekarCutoffResponseWeight L (e j)
  exact (by simpa only [ε,mul_div_assoc] using hj)

end Spatial.Analysis

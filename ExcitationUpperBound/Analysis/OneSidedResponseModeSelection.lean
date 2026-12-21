import ExcitationUpperBound.Analysis.ResponseThresholdDimension
import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingTail
import Mathlib.Data.Fin.Tuple.Basic

/-! Distinct cutoff modes with the one-sided eigenvalue comparison actually
needed by the upper bound. No cutoff eigenvalue enumeration is constructed. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical
set_option maxHeartbeats 800000
namespace Spatial.Analysis
variable {I : Type*}

theorem exists_injective_finite_threshold_choice (q : ℕ) (s : Fin q → Finset I)
    (hs : ∀ j, j.val+1≤(s j).card) :
    ∃ e : Fin q → I, Function.Injective e ∧ ∀ j, e j∈s j := by
  induction q with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun j => Fin.elim0 j⟩
  | succ q ih =>
    obtain ⟨e,he,hmem⟩ := ih (fun j => s j.castSucc) (fun j => hs j.castSucc)
    have hcard : (Finset.univ.image e).card<(s (Fin.last q)).card := by
      rw [Finset.card_image_of_injective _ he,Finset.card_univ,Fintype.card_fin]
      exact hs (Fin.last q)
    obtain ⟨z,hz,hzne⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hzrange : z∉Set.range e := by
      rintro ⟨j,rfl⟩
      exact hzne (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩)
    refine ⟨Fin.snoc e z,Fin.snoc_injective_of_injective he hzrange,?_⟩
    intro j
    induction j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hz
    | cast j => simpa only [Fin.snoc_castSucc] using hmem j

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The first q original modes can be replaced by distinct genuine cutoff
eigenvectors with response weights decreased by at most 2ε. -/
theorem exists_oneSided_response_mode_selection
    (u : ℕ → H) (hu : Orthonormal ℝ u) (A E : H →L[ℝ] H)
    (a : ℕ → ℝ) (ha : ∀ j, A (u j)=a j • u j) (hamono : Antitone a)
    (b : HilbertBasis I ℝ H) (hE : E.IsSymmetric)
    (d : I → ℝ) (hd : ∀ i, E (b i)=d i • b i) (hds : Summable d)
    (q : ℕ) {ε : ℝ} (hεpos : 0<ε) (hε : ‖A-E‖≤ε) (hsmall : 2*ε<a q) :
    ∃ e : Fin q → I, Function.Injective e ∧ ∀ j, a j.val-2*ε≤d (e j) := by
  have hp (j : Fin q) : 0<a j.val-2*ε := by
    have hmono := hamono (Nat.le_of_lt j.isLt)
    linarith
  let s : Fin q → Finset I := fun j =>
    (Spatial.Bosons.response_spectral_threshold_finite d hds (hp j)).toFinset
  have hs (j : Fin q) : j.val+1≤(s j).card := by
    apply response_threshold_card_ge
      (fun i : Fin (j.val+1) => u i.val) (hu.comp _ Fin.val_injective)
      A E (fun i => a i.val) (fun i => ha i.val) b hE d hd (r := a j.val-2*ε) (t := a j.val) hε
      (fun i => hamono (by omega)) (by linarith) (s j)
    intro i hi
    have hnot : ¬a j.val-2*ε≤d i := by
      simpa only [s,Set.Finite.mem_toFinset,Set.mem_setOf_eq] using hi
    exact le_of_lt (lt_of_not_ge hnot)
  obtain ⟨e,he,hemem⟩ := exists_injective_finite_threshold_choice q s hs
  refine ⟨e,he,fun j => ?_⟩
  simpa only [s,Set.Finite.mem_toFinset,Set.mem_setOf_eq] using hemem j

end Spatial.Analysis

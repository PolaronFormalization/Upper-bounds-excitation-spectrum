import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingTrials
import Mathlib.Data.Fintype.EquivFin

/-! Relabel a finite subset of an existing Hilbert basis as the selected
oscillator modes, retaining every complementary direction. -/

noncomputable section
open scoped InnerProductSpace Classical

namespace HilbertBasis
variable {𝕜 I J H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

def reindexEquivalence (b : HilbertBasis I 𝕜 H) (e : J ≃ I) : HilbertBasis J 𝕜 H :=
  HilbertBasis.mkOfOrthogonalEqBot (b.orthonormal.comp e e.injective) (by
    apply le_antisymm ?_ bot_le
    intro u hu
    change u=0
    apply b.repr.injective
    ext i
    rw [b.repr_apply_apply,map_zero]
    change ⟪b i,u⟫_𝕜=0
    obtain ⟨j,rfl⟩ := e.surjective i
    exact (Submodule.mem_orthogonal _ _).1 hu _ (Submodule.subset_span ⟨j,rfl⟩))

@[simp] theorem reindexEquivalence_apply (b : HilbertBasis I 𝕜 H) (e : J ≃ I) (j : J) :
    b.reindexEquivalence e j=b (e j) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) j

end HilbertBasis

namespace Spatial.Bosons
variable {I : Type*}

abbrev FiniteModeComplement (s : Finset I) := {i : I // i∉s}

/-- The complement is retained literally; no kernel or translation mode is
discarded by the relabelling. -/
def finiteModeSelectionEquiv (s : Finset I) : Fin s.card ⊕ FiniteModeComplement s ≃ I :=
  (Equiv.sumCongr s.equivFin.symm (Equiv.refl _)).trans (Equiv.sumCompl (fun i => i∈s))

@[simp] theorem finiteModeSelectionEquiv_inl (s : Finset I) (i : Fin s.card) :
    finiteModeSelectionEquiv s (Sum.inl i)=(s.equivFin.symm i).val := rfl

@[simp] theorem finiteModeSelectionEquiv_inr (s : Finset I) (i : FiniteModeComplement s) :
    finiteModeSelectionEquiv s (Sum.inr i)=i.val := rfl

def finiteModeSelectedBasis (b : HilbertBasis I ℂ Spatial.Bosons.OneBoson) (s : Finset I) :
    HilbertBasis (Fin s.card ⊕ FiniteModeComplement s) ℂ Spatial.Bosons.OneBoson :=
  b.reindexEquivalence (finiteModeSelectionEquiv s)

@[simp] theorem finiteModeSelectedBasis_inl (b : HilbertBasis I ℂ Spatial.Bosons.OneBoson)
    (s : Finset I) (i : Fin s.card) :
    finiteModeSelectedBasis b s (Sum.inl i)=b (s.equivFin.symm i).val :=
  HilbertBasis.reindexEquivalence_apply _ _ _

@[simp] theorem finiteModeSelectedBasis_inr (b : HilbertBasis I ℂ Spatial.Bosons.OneBoson)
    (s : Finset I) (i : FiniteModeComplement s) :
    finiteModeSelectedBasis b s (Sum.inr i)=b i.val :=
  HilbertBasis.reindexEquivalence_apply _ _ _

theorem finiteModeSelection_sum (s : Finset I) (f : I → ℝ) :
    (∑ i : Fin s.card, f (s.equivFin.symm i).val)=∑ i∈s, f i := by
  rw [← Finset.sum_coe_sort s]
  exact s.equivFin.symm.sum_comp (fun i : s => f i.val)

theorem finiteModeSelection_injective (s : Finset I) :
    Function.Injective (fun i : Fin s.card => (s.equivFin.symm i).val) :=
  Subtype.val_injective.comp s.equivFin.symm.injective

end Spatial.Bosons

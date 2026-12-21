import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingTrials
import Mathlib.Algebra.BigOperators.Finsupp.Fin

/-! Transport finitely supported occupations into a finite selected family
of physical modes, preserving their particle number and distinctness. -/

noncomputable section
open scoped BigOperators Classical
namespace Spatial.Bosons
variable {q M : ℕ} {K : Type*}

def restrictedOccupation (q : ℕ) (m : ℕ →₀ ℕ) : Fin q →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => m j.val)

@[simp] theorem restrictedOccupation_apply (m : ℕ →₀ ℕ) (j : Fin q) :
    restrictedOccupation q m j=m j.val := rfl

theorem occupation_sum_first_modes {R : Type*} [AddCommMonoid R]
    (m : ℕ →₀ ℕ) (hm : m.support⊆Finset.range q) (f : ℕ → ℕ → R)
    (hf : ∀ j, f j 0=0) :
    (∑ j : Fin q, f j.val (m j.val))=m.sum f := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f j (m j))]
  exact (Finsupp.sum_of_support_subset m hm f (fun j _ => hf j)).symm

def transportedFiniteOccupation (e : Fin q ↪ Fin M) (m : ℕ →₀ ℕ) : Fin M ⊕ K →₀ ℕ :=
  (finiteModeOccupationEquiv M K).symm (Finsupp.embDomain e (restrictedOccupation q m),0)

@[simp] theorem transportedFiniteOccupation_complement (e : Fin q ↪ Fin M) (m : ℕ →₀ ℕ) :
    (finiteModeOccupationEquiv M K (transportedFiniteOccupation e m)).2=0 := by
  simp only [transportedFiniteOccupation,Equiv.apply_symm_apply]

@[simp] theorem transportedFiniteOccupation_mode (e : Fin q ↪ Fin M) (m : ℕ →₀ ℕ) (j : Fin q) :
    transportedFiniteOccupation (K := K) e m (Sum.inl (e j))=m j.val := by
  rw [transportedFiniteOccupation,finiteModeOccupationEquiv_symm_inl,Finsupp.embDomain_apply_self]
  rfl

theorem transportedFiniteOccupation_unoccupied (e : Fin q ↪ Fin M) (m : ℕ →₀ ℕ)
    (i : Fin M) (hi : i∉Set.range e) :
    transportedFiniteOccupation (K := K) e m (Sum.inl i)=0 := by
  rw [transportedFiniteOccupation,finiteModeOccupationEquiv_symm_inl]
  exact Finsupp.embDomain_of_notMem_range e _ i hi

theorem transportedFiniteOccupation_injective_on_support
    (e : Fin q ↪ Fin M) (m p : ℕ →₀ ℕ)
    (hm : m.support⊆Finset.range q) (hp : p.support⊆Finset.range q)
    (heq : transportedFiniteOccupation (K := K) e m=transportedFiniteOccupation e p) : m=p := by
  ext j
  by_cases hj : j<q
  · have h := congrArg (fun x : Fin M ⊕ K →₀ ℕ => x (Sum.inl (e ⟨j,hj⟩))) heq
    simpa only [transportedFiniteOccupation_mode] using h
  · have hmj : j∉m.support := fun h => hj (Finset.mem_range.mp (hm h))
    have hpj : j∉p.support := fun h => hj (Finset.mem_range.mp (hp h))
    rw [Finsupp.notMem_support_iff.mp hmj,Finsupp.notMem_support_iff.mp hpj]

theorem transportedFiniteOccupation_number (e : Fin q ↪ Fin M) (m : ℕ →₀ ℕ)
    (hm : m.support⊆Finset.range q) :
    (transportedFiniteOccupation (K := K) e m).sum (fun _ k => k)=m.sum (fun _ k => k) := by
  rw [transportedFiniteOccupation,finiteModeOccupation_particle_number,Finsupp.sum_zero_index,add_zero,
    ← Finsupp.sum_fintype _ (fun _ k => k) (fun _ => rfl),Finsupp.sum_embDomain,
    Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact occupation_sum_first_modes m hm (fun _ k => k) (fun _ => rfl)

theorem transportedFiniteOccupation_frequency_sum
    (e : Fin q ↪ Fin M) (m : ℕ →₀ ℕ) (ν : Fin M → ℝ) :
    (∑ i : Fin M, ν i *
      ((finiteModeOccupationEquiv M K (transportedFiniteOccupation e m)).1 i : ℝ))=
      ∑ j : Fin q, ν (e j)*(m j.val : ℝ) := by
  simp only [transportedFiniteOccupation,Equiv.apply_symm_apply]
  rw [← Finsupp.sum_fintype (Finsupp.embDomain e (restrictedOccupation q m)) (fun i (k : ℕ) => ν i*(k : ℝ)) (fun _ => by simp),Finsupp.sum_embDomain,
    Finsupp.sum_fintype _ _ (fun _ => by simp)]
  rfl

end Spatial.Bosons

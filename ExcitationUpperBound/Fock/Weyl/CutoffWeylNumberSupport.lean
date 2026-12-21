import ExcitationUpperBound.Fock.Weyl.CutoffWeylNumberCompression
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Bosons

theorem cutoff_eq_self_iff (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)]
    [∀ n, NormedSpace ℂ (E n)] (N : ℕ) (u : lp E 2) :
    cutoff E N u=u ↔ ∀ n : ℕ, N < n → u n=0 := by
  constructor
  · intro h n hn
    have he := congrArg (fun v : lp E 2 => v n) h
    rw [cutoff_apply,ite_eq_right (by omega : ¬n ≤ N)] at he
    exact he.symm
  · intro h
    apply lp.ext
    funext n
    rw [cutoff_apply]
    by_cases hn : n ≤ N
    · rw [ite_eq_left hn]
    · rw [ite_eq_right hn,h n (by omega)]

theorem cutoff_fixed_of_le (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)]
    [∀ n, NormedSpace ℂ (E n)] (N M : ℕ) (hNM : N ≤ M) (u : lp E 2)
    (hu : cutoff E N u=u) : cutoff E M u=u := by
  apply (cutoff_eq_self_iff E M u).mpr
  intro n hn
  exact (cutoff_eq_self_iff E N u).mp hu n (lt_of_le_of_lt hNM hn)

/-- The original linear field changes the particle number by at most one. -/
theorem ordinaryField_cutoff_succ (f : Spatial.Bosons.OneBoson) (N : ℕ) (u : (Spatial.Bosons.ordinaryField f).domain)
    (hu : cutoff Spatial.Bosons.Sector N u.val=u.val) :
    cutoff Spatial.Bosons.Sector (N+1) (Spatial.Bosons.ordinaryField f u)=Spatial.Bosons.ordinaryField f u := by
  have hz := (cutoff_eq_self_iff Spatial.Bosons.Sector N u.val).mp hu
  apply (cutoff_eq_self_iff Spatial.Bosons.Sector (N+1) (Spatial.Bosons.ordinaryField f u)).mpr
  intro n hn
  have ha : Spatial.Bosons.ordinaryAnnihilation f (Spatial.Bosons.ordinaryAnnihilationRootInput f u) n=0 := by
    rw [Spatial.Bosons.ordinaryAnnihilation_apply]
    change Spatial.Bosons.sectorAnnihilation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n (u.val (n+1))=0
    rw [hz (n+1) (by omega),map_zero]
  have hc : Spatial.Bosons.ordinaryCreation f (Spatial.Bosons.ordinaryCreationRootInput f u) n=0 := by
    cases n with
    | zero => exact Spatial.Bosons.ordinaryCreation_zero f _
    | succ n =>
      rw [Spatial.Bosons.ordinaryCreation_succ]
      change Spatial.Bosons.sectorCreation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n (u.val n)=0
      rw [hz n (by omega),map_zero]
  rw [Spatial.Bosons.ordinaryField_action]
  change Spatial.Bosons.ordinaryAnnihilation f (Spatial.Bosons.ordinaryAnnihilationRootInput f u) n+
    Spatial.Bosons.ordinaryCreation f (Spatial.Bosons.ordinaryCreationRootInput f u) n=0
  rw [ha,hc,zero_add]

theorem numberOperator_cutoff_fixed (N : ℕ) (u : Spatial.Bosons.numberOperator.domain)
    (hu : cutoff Spatial.Bosons.Sector N u.val=u.val) : cutoff Spatial.Bosons.Sector N (Spatial.Bosons.numberOperator u)=Spatial.Bosons.numberOperator u := by
  have hz := (cutoff_eq_self_iff Spatial.Bosons.Sector N u.val).mp hu
  apply (cutoff_eq_self_iff Spatial.Bosons.Sector N (Spatial.Bosons.numberOperator u)).mpr
  intro n hn
  rw [Spatial.Bosons.numberDiagonal_apply,hz n hn,smul_zero]

theorem numberConjugationFieldInput_val (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.numberOperator.domain) :
    (numberConjugationFieldInput f (numberConjugationGraphInput u)).val=u.val := by
  have h := numberConjugationGraphInput_embedding u
  rw [numberDomainEmbedding_apply] at h
  exact h

/-- Strong Weyl conjugation gives the actual enlarged cutoff support of the
conjugated-number action. The displaced vector itself need not have a cutoff. -/
theorem weyl_number_conjugation_cutoff (f : Spatial.Bosons.OneBoson) (N : ℕ) (u : Spatial.Bosons.numberOperator.domain)
    (hu : cutoff Spatial.Bosons.Sector N u.val=u.val) :
    cutoff Spatial.Bosons.Sector (N+1) ((Spatial.Bosons.weylUnitary f).symm (Spatial.Bosons.numberOperator (weylNumberInput f u)))=
      (Spatial.Bosons.weylUnitary f).symm (Spatial.Bosons.numberOperator (weylNumberInput f u)) := by
  have hN := cutoff_fixed_of_le Spatial.Bosons.Sector N (N+1) (by omega) (Spatial.Bosons.numberOperator u) (numberOperator_cutoff_fixed N u hu)
  have hU := cutoff_fixed_of_le Spatial.Bosons.Sector N (N+1) (by omega) u.val hu
  have hfield := ordinaryField_cutoff_succ f N (numberConjugationFieldInput f (numberConjugationGraphInput u))
    (by rw [numberConjugationFieldInput_val]; exact hu)
  rw [weyl_number_conjugation,map_add,map_add,map_smul,hN,hfield,hU]

/-- On the original hard-cutoff input the bounded compression is exactly the
full conjugated-number action, with the source's single enlarged sector. -/
theorem cutoffWeylNumberCompression_on_cutoff (f : Spatial.Bosons.OneBoson) (N : ℕ) (u : Spatial.Bosons.numberOperator.domain)
    (hu : cutoff Spatial.Bosons.Sector N u.val=u.val) :
    cutoffWeylNumberCompression f (N+1) u.val=(Spatial.Bosons.weylUnitary f).symm (Spatial.Bosons.numberOperator (weylNumberInput f u)) := by
  have he : numberCutoffStrongInput (N+1) u.val=u :=
    Subtype.ext (cutoff_fixed_of_le Spatial.Bosons.Sector N (N+1) (by omega) u.val hu)
  rw [cutoffWeylNumberCompression_action,he,weyl_number_conjugation_cutoff f N u hu]

end Spatial.Bosons

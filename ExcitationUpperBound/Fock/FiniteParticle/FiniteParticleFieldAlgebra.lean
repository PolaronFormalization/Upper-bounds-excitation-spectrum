import StrongCoupling.Spatial.Fock.CanonicalCommutationRelations

/-! The existing original field operators preserve the original finite-sector
subspace. Their restrictions support the blueprint's finite CCR expansion. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Bosons

theorem ccrFiniteCreationOutput_mem (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    ccrFiniteCreationOutput f u ∈ Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector := by
  obtain ⟨m,hm⟩ := (Spatial.Bosons.finiteSectorDomain_iff Spatial.Bosons.Sector u.val).mp u.property
  apply (Spatial.Bosons.finiteSectorDomain_iff Spatial.Bosons.Sector _).mpr
  refine ⟨m+1,fun n hn => ?_⟩
  change Spatial.Bosons.maximalSectorCreation (Spatial.Bosons.sectorCreation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f))
    (ccrFiniteCreationInput f u) n = 0
  cases n with
  | zero => exact Spatial.Bosons.maximalSectorCreation_zero _ _
  | succ n =>
    calc
      _ = Spatial.Bosons.sectorCreation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n (u.val n) :=
        Spatial.Bosons.maximalSectorCreation_succ _ (ccrFiniteCreationInput f u) n
      _ = 0 := by rw [hm n (by omega),map_zero]

theorem ccrFiniteAnnihilationOutput_mem (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    ccrFiniteAnnihilationOutput f u ∈ Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector := by
  obtain ⟨m,hm⟩ := (Spatial.Bosons.finiteSectorDomain_iff Spatial.Bosons.Sector u.val).mp u.property
  apply (Spatial.Bosons.finiteSectorDomain_iff Spatial.Bosons.Sector _).mpr
  refine ⟨m,fun n hn => ?_⟩
  change Spatial.Bosons.maximalSectorAnnihilation (Spatial.Bosons.sectorAnnihilation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f))
    (ccrFiniteAnnihilationInput f u) n = 0
  calc
    _ = Spatial.Bosons.sectorAnnihilation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n (u.val (n+1)) :=
      Spatial.Bosons.maximalSectorAnnihilation_apply _ (ccrFiniteAnnihilationInput f u) n
    _ = 0 := by rw [hm (n+1) (by omega),map_zero]

/-- Restriction of the ORIGINAL maximal creation operator to finite particles. -/
def finiteParticleCreation (f : Spatial.Bosons.OneBoson) : Module.End ℂ (Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :=
  (ccrFiniteCreationOutput f).codRestrict _ (ccrFiniteCreationOutput_mem f)

/-- Restriction of the ORIGINAL maximal annihilator to finite particles. -/
def finiteParticleAnnihilation (f : Spatial.Bosons.OneBoson) : Module.End ℂ (Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :=
  (ccrFiniteAnnihilationOutput f).codRestrict _ (ccrFiniteAnnihilationOutput_mem f)

theorem finiteParticleCreation_graph (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    (u.val,(finiteParticleCreation f u).val) ∈ (Spatial.Bosons.ordinaryCreation f).graph :=
  (Spatial.Bosons.ordinaryCreation f).mem_graph_iff.mpr ⟨ccrFiniteCreationInput f u,rfl,rfl⟩

theorem finiteParticleAnnihilation_graph (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    (u.val,(finiteParticleAnnihilation f u).val) ∈ (Spatial.Bosons.ordinaryAnnihilation f).graph :=
  (Spatial.Bosons.ordinaryAnnihilation f).mem_graph_iff.mpr ⟨ccrFiniteAnnihilationInput f u,rfl,rfl⟩

/-- The mixed CCR on the invariant ORIGINAL finite-particle subspace. -/
theorem finiteParticle_mixed_commutation (f g : Spatial.Bosons.OneBoson) :
    (finiteParticleAnnihilation f).comp (finiteParticleCreation g) =
      (finiteParticleCreation g).comp (finiteParticleAnnihilation f) +
        ⟪f,g⟫_ℂ • LinearMap.id := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  let v := ccrFiniteNumberInput u
  have hc : (finiteParticleCreation g u).val = ccrOneOutput true g v :=
    (Spatial.Bosons.ordinaryCreation g).mem_graph_snd_inj (finiteParticleCreation_graph g u)
      (ccrOneOutput_graph true g v) rfl
  have ha : (finiteParticleAnnihilation f u).val = ccrOneOutput false f v :=
    (Spatial.Bosons.ordinaryAnnihilation f).mem_graph_snd_inj (finiteParticleAnnihilation_graph f u)
      (ccrOneOutput_graph false f v) rfl
  have hac : (finiteParticleAnnihilation f (finiteParticleCreation g u)).val =
      ccrTwoOutput false true f g v :=
    (Spatial.Bosons.ordinaryAnnihilation f).mem_graph_snd_inj
      (finiteParticleAnnihilation_graph f (finiteParticleCreation g u))
      (ccrTwoOutput_outer_graph false true f g v) hc
  have hca : (finiteParticleCreation g (finiteParticleAnnihilation f u)).val =
      ccrTwoOutput true false g f v :=
    (Spatial.Bosons.ordinaryCreation g).mem_graph_snd_inj
      (finiteParticleCreation_graph g (finiteParticleAnnihilation f u))
      (ccrTwoOutput_outer_graph true false g f v) ha
  change (finiteParticleAnnihilation f (finiteParticleCreation g u)).val =
    (finiteParticleCreation g (finiteParticleAnnihilation f u)).val + ⟪f,g⟫_ℂ • u.val
  rw [hac,hca]
  simpa only [v,ccrFiniteNumberInput,add_comm] using ccrTwoOutput_mixed f g v

/-- The existing same-type CCR on the invariant original finite-particle subspace. -/
theorem finiteParticle_annihilation_commutation (f g : Spatial.Bosons.OneBoson) :
    (finiteParticleAnnihilation f).comp (finiteParticleAnnihilation g) =
      (finiteParticleAnnihilation g).comp (finiteParticleAnnihilation f) := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  let v := ccrFiniteNumberInput u
  have hone (h : Spatial.Bosons.OneBoson) : (finiteParticleAnnihilation h u).val = ccrOneOutput false h v :=
    (Spatial.Bosons.ordinaryAnnihilation h).mem_graph_snd_inj (finiteParticleAnnihilation_graph h u)
      (ccrOneOutput_graph false h v) rfl
  have htwo (h l : Spatial.Bosons.OneBoson) : (finiteParticleAnnihilation h (finiteParticleAnnihilation l u)).val =
      ccrTwoOutput false false h l v :=
    (Spatial.Bosons.ordinaryAnnihilation h).mem_graph_snd_inj
      (finiteParticleAnnihilation_graph h (finiteParticleAnnihilation l u))
      (ccrTwoOutput_outer_graph false false h l v) (hone l)
  change (finiteParticleAnnihilation f (finiteParticleAnnihilation g u)).val =
    (finiteParticleAnnihilation g (finiteParticleAnnihilation f u)).val
  rw [htwo,htwo]
  exact ccrTwoOutput_annihilation_commute f g v

/-- The existing same-type CCR on the invariant original finite-particle subspace. -/
theorem finiteParticle_creation_commutation (f g : Spatial.Bosons.OneBoson) :
    (finiteParticleCreation f).comp (finiteParticleCreation g) =
      (finiteParticleCreation g).comp (finiteParticleCreation f) := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  let v := ccrFiniteNumberInput u
  have hone (h : Spatial.Bosons.OneBoson) : (finiteParticleCreation h u).val = ccrOneOutput true h v :=
    (Spatial.Bosons.ordinaryCreation h).mem_graph_snd_inj (finiteParticleCreation_graph h u)
      (ccrOneOutput_graph true h v) rfl
  have htwo (h l : Spatial.Bosons.OneBoson) : (finiteParticleCreation h (finiteParticleCreation l u)).val =
      ccrTwoOutput true true h l v :=
    (Spatial.Bosons.ordinaryCreation h).mem_graph_snd_inj
      (finiteParticleCreation_graph h (finiteParticleCreation l u))
      (ccrTwoOutput_outer_graph true true h l v) (hone l)
  change (finiteParticleCreation f (finiteParticleCreation g u)).val =
    (finiteParticleCreation g (finiteParticleCreation f u)).val
  rw [htwo,htwo]
  exact ccrTwoOutput_creation_commute f g v


/-- A creator word acting on the invariant ORIGINAL finite-particle space. -/
def finiteParticleCreationWord : List Spatial.Bosons.OneBoson → Module.End ℂ (Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector)
  | [] => 1
  | g::gs => finiteParticleCreation g * finiteParticleCreationWord gs

/-- All ways of contracting one annihilator with a creator word. The
uncontracted creator order is retained exactly as in the source CCR proof. -/
def finiteParticleSingleContractions (f : Spatial.Bosons.OneBoson) :
    List Spatial.Bosons.OneBoson → Module.End ℂ (Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector)
  | [] => 0
  | g::gs => ⟪f,g⟫_ℂ • finiteParticleCreationWord gs +
      finiteParticleCreation g * finiteParticleSingleContractions f gs

/-- Moving one annihilator past an arbitrary finite creator word, with
EVERY single contraction retained, on the original finite-particle domain. -/
theorem finiteParticle_annihilation_creationWord (f : Spatial.Bosons.OneBoson) (gs : List Spatial.Bosons.OneBoson) :
    finiteParticleAnnihilation f * finiteParticleCreationWord gs =
      finiteParticleCreationWord gs * finiteParticleAnnihilation f + finiteParticleSingleContractions f gs := by
  induction gs with
  | nil => simp [finiteParticleCreationWord,finiteParticleSingleContractions]
  | cons g gs ih =>
    change finiteParticleAnnihilation f * (finiteParticleCreation g * finiteParticleCreationWord gs) =
      (finiteParticleCreation g * finiteParticleCreationWord gs) * finiteParticleAnnihilation f +
        (⟪f,g⟫_ℂ • finiteParticleCreationWord gs + finiteParticleCreation g * finiteParticleSingleContractions f gs)
    have hm : finiteParticleAnnihilation f * finiteParticleCreation g =
        finiteParticleCreation g * finiteParticleAnnihilation f + ⟪f,g⟫_ℂ • 1 :=
      finiteParticle_mixed_commutation f g
    calc
      _ = (finiteParticleAnnihilation f * finiteParticleCreation g) * finiteParticleCreationWord gs := (mul_assoc _ _ _).symm
      _ = (finiteParticleCreation g * finiteParticleAnnihilation f + ⟪f,g⟫_ℂ • 1) * finiteParticleCreationWord gs := by rw [hm]
      _ = finiteParticleCreation g * (finiteParticleAnnihilation f * finiteParticleCreationWord gs) +
          ⟪f,g⟫_ℂ • finiteParticleCreationWord gs := by rw [add_mul,smul_mul_assoc,one_mul,mul_assoc]
      _ = _ := by rw [ih,mul_add]; noncomm_ring

open scoped BigOperators

/-- Each creator POSITION contributes once, even when mode labels repeat. -/
theorem finiteParticleSingleContractions_eq_sum (f : Spatial.Bosons.OneBoson) (gs : List Spatial.Bosons.OneBoson) :
    finiteParticleSingleContractions f gs =
      ∑ i : Fin gs.length, ⟪f,gs.get i⟫_ℂ • finiteParticleCreationWord (gs.eraseIdx i.val) := by
  induction gs with
  | nil => simp [finiteParticleSingleContractions]
  | cons g gs ih =>
    simp [finiteParticleSingleContractions,finiteParticleCreationWord,
      Fin.sum_univ_succ,ih,Finset.mul_sum,mul_smul_comm]

/-- The annihilator order is reversed, exactly as in the source Wick word. -/
def finiteParticleAnnihilationWord : List Spatial.Bosons.OneBoson → Module.End ℂ (Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector)
  | [] => 1
  | f::fs => finiteParticleAnnihilationWord fs * finiteParticleAnnihilation f

/-- The finite CCR contraction expansion in normal order. The recursion
retains every positional contraction; its terms consist solely of creators
followed by annihilators. Grouping them is a separate symmetric-tensor step. -/
def finiteParticleNormalOrdering :
    List Spatial.Bosons.OneBoson → List Spatial.Bosons.OneBoson → Module.End ℂ (Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector)
  | [],gs => finiteParticleCreationWord gs
  | f::fs,gs => finiteParticleNormalOrdering fs gs * finiteParticleAnnihilation f +
      ∑ i : Fin gs.length, ⟪f,gs.get i⟫_ℂ • finiteParticleNormalOrdering fs (gs.eraseIdx i.val)

/-- The full finite-word normal-ordering identity on the ORIGINAL invariant
finite-particle domain, before equal contractions are grouped into partial traces. -/
theorem finiteParticle_normal_ordering (fs gs : List Spatial.Bosons.OneBoson) :
    finiteParticleAnnihilationWord fs * finiteParticleCreationWord gs =
      finiteParticleNormalOrdering fs gs := by
  induction fs generalizing gs with
  | nil => simp [finiteParticleAnnihilationWord,finiteParticleNormalOrdering]
  | cons f fs ih =>
    change (finiteParticleAnnihilationWord fs * finiteParticleAnnihilation f) * finiteParticleCreationWord gs =
      finiteParticleNormalOrdering fs gs * finiteParticleAnnihilation f +
        ∑ i : Fin gs.length, ⟪f,gs.get i⟫_ℂ • finiteParticleNormalOrdering fs (gs.eraseIdx i.val)
    calc
      _ = finiteParticleAnnihilationWord fs * (finiteParticleAnnihilation f * finiteParticleCreationWord gs) := mul_assoc _ _ _
      _ = finiteParticleAnnihilationWord fs *
          (finiteParticleCreationWord gs * finiteParticleAnnihilation f + finiteParticleSingleContractions f gs) := by
        rw [finiteParticle_annihilation_creationWord]
      _ = (finiteParticleAnnihilationWord fs * finiteParticleCreationWord gs) * finiteParticleAnnihilation f +
          ∑ i : Fin gs.length, ⟪f,gs.get i⟫_ℂ •
            (finiteParticleAnnihilationWord fs * finiteParticleCreationWord (gs.eraseIdx i.val)) := by
        rw [finiteParticleSingleContractions_eq_sum]
        simp only [mul_add,Finset.mul_sum,mul_smul_comm,mul_assoc]
      _ = _ := by simp_rw [ih]

end Spatial.Bosons

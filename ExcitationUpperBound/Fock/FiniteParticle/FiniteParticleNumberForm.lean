import ExcitationUpperBound.Fock.FiniteParticle.FiniteParticleFieldAlgebra
import ExcitationUpperBound.Fock.Number.NumberQuadraticVariational

/-! Actual finite-particle operators and their full number-form pairings. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical

namespace Spatial.Bosons

/-- The canonical lift of the existing finite-sector subspace to the number graph. -/
def finiteParticleNumberFormGraph : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector →ₗ[ℂ] PhononNumberFormGraph :=
  numberFormDomainGraphMap.comp
    (Submodule.inclusion (Spatial.Bosons.finiteSectorDomain_le Spatial.Bosons.Sector (Spatial.Bosons.numberPowerCoefficient (1/2))))

@[simp] theorem finiteParticleNumberFormGraph_embedding (u : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    numberDomainEmbedding (1/2) (by norm_num) (finiteParticleNumberFormGraph u) = u.val :=
  numberFormDomainGraphMap_embedding _

/-- The number operator preserves finite particle support. -/
def finiteParticleNumber : Module.End ℂ (Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :=
  ((Spatial.Bosons.numberOperator.toFun).comp
    (Submodule.inclusion (Spatial.Bosons.finiteSectorDomain_le Spatial.Bosons.Sector (fun n => (n : ℝ))))).codRestrict _ (by
      intro u
      obtain ⟨m, hm⟩ := (Spatial.Bosons.finiteSectorDomain_iff Spatial.Bosons.Sector u.val).1 u.property
      apply (Spatial.Bosons.finiteSectorDomain_iff Spatial.Bosons.Sector _).2
      refine ⟨m, ?_⟩
      intro n hn
      change (n : ℂ) • u.val n = 0
      rw [hm n hn, smul_zero])

@[simp] theorem finiteParticleNumber_sector (u : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (n : ℕ) :
    (finiteParticleNumber u).val n = (n : ℂ) • u.val n := rfl

/-- The ordinary physical field restricted to its invariant finite-particle domain. -/
def finiteParticleField (f : Spatial.Bosons.OneBoson) : Module.End ℂ (Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :=
  finiteParticleAnnihilation f + finiteParticleCreation f

theorem finiteParticleAnnihilation_form_value (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    (finiteParticleAnnihilation f u).val = ordinaryAnnihilationHalfMap f (finiteParticleNumberFormGraph u) := by
  apply (Spatial.Bosons.ordinaryAnnihilation f).mem_graph_snd_inj (finiteParticleAnnihilation_graph f u)
    ((Spatial.Bosons.ordinaryAnnihilation f).mem_graph
      (Spatial.Bosons.ordinaryAnnihilationRootInput f (numberHalfWeightedInput (finiteParticleNumberFormGraph u))))
  exact (finiteParticleNumberFormGraph_embedding u).symm

theorem finiteParticleCreation_form_value (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    (finiteParticleCreation f u).val =
      Spatial.Bosons.ordinaryCreation f (Spatial.Bosons.ordinaryCreationRootInput f (numberHalfWeightedInput (finiteParticleNumberFormGraph u))) := by
  apply (Spatial.Bosons.ordinaryCreation f).mem_graph_snd_inj (finiteParticleCreation_graph f u)
    ((Spatial.Bosons.ordinaryCreation f).mem_graph
      (Spatial.Bosons.ordinaryCreationRootInput f (numberHalfWeightedInput (finiteParticleNumberFormGraph u))))
  exact (finiteParticleNumberFormGraph_embedding u).symm

theorem finiteParticleField_form_value (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    (finiteParticleField f u).val = ordinaryFieldHalfMap f (finiteParticleNumberFormGraph u) := by
  change (finiteParticleAnnihilation f u).val + (finiteParticleCreation f u).val = _
  rw [finiteParticleAnnihilation_form_value, finiteParticleCreation_form_value]
  rfl

/-- Number-form pairing with a finite-particle vector is the actual strong-number pairing. -/
theorem numberHalf_pairing_finiteParticle (u : PhononNumberFormGraph)
    (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    inner ℂ (numberHalfMap u) (numberHalfMap (finiteParticleNumberFormGraph v)) =
      inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u) (finiteParticleNumber v).val := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  change inner ℂ (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (numberHalfWeightedInput u) n)
    (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (numberHalfWeightedInput (finiteParticleNumberFormGraph v)) n) = _
  rw [Spatial.Bosons.numberPower_apply Spatial.Bosons.Sector (1/2) (by norm_num), Spatial.Bosons.numberPower_apply Spatial.Bosons.Sector (1/2) (by norm_num)]
  have hv := congrArg (fun z : Spatial.Bosons.BosonicFockSpace => z n) (finiteParticleNumberFormGraph_embedding v)
  change (numberHalfWeightedInput (finiteParticleNumberFormGraph v)).val n = v.val n at hv
  rw [hv, finiteParticleNumber_sector, inner_smul_left, inner_smul_right,
    inner_smul_right, Complex.conj_ofReal]
  have hs : (((n : ℝ) ^ (1/2 : ℝ) : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
    rw [← Real.sqrt_eq_rpow]
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n)
  have hu : (numberHalfWeightedInput u).val = numberDomainEmbedding (1/2) (by norm_num) u := rfl
  rw [hu]
  calc
    _ = ((((n : ℝ) ^ (1/2 : ℝ) : ℝ) : ℂ) ^ 2) *
        inner ℂ ((numberDomainEmbedding (1/2) (by norm_num) u) n) (v.val n) := by ring
    _ = _ := by rw [hs]

/-- Modal number pairing, with the creator moved to the finite-particle input. -/
theorem annihilationHalf_pairing_finiteParticle (f : Spatial.Bosons.OneBoson)
    (u : PhononNumberFormGraph) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    inner ℂ (ordinaryAnnihilationHalfMap f u)
      (ordinaryAnnihilationHalfMap f (finiteParticleNumberFormGraph v)) =
      inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u)
        (finiteParticleCreation f (finiteParticleAnnihilation f v)).val := by
  have h := creation_annihilation_pairing
    (Spatial.Bosons.sectorCreation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f))
    (Spatial.Bosons.sectorAnnihilation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f))
    (Spatial.Bosons.sectorCreation_pairing ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f))
    (ccrFiniteCreationInput f (finiteParticleAnnihilation f v))
    (Spatial.Bosons.ordinaryAnnihilationRootInput f (numberHalfWeightedInput u))
  have hc := congrArg (starRingEnd ℂ) h
  simp only [inner_conj_symm] at hc
  change inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u)
      (finiteParticleCreation f (finiteParticleAnnihilation f v)).val =
    inner ℂ (ordinaryAnnihilationHalfMap f u) (finiteParticleAnnihilation f v).val at hc
  rw [finiteParticleAnnihilation_form_value] at hc
  exact hc.symm

/-- Squared-field form pairing, without assuming a strong field-square domain for u. -/
theorem fieldHalf_pairing_finiteParticle (f : Spatial.Bosons.OneBoson)
    (u : PhononNumberFormGraph) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    inner ℂ (ordinaryFieldHalfMap f u) (ordinaryFieldHalfMap f (finiteParticleNumberFormGraph v)) =
      inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u)
        (finiteParticleField f (finiteParticleField f v)).val := by
  have h := Spatial.Bosons.ordinaryField_symmetric f (ordinaryFieldHalfInput f u)
    (ordinaryFieldHalfInput f (finiteParticleNumberFormGraph (finiteParticleField f v)))
  change inner ℂ (ordinaryFieldHalfMap f u)
      (numberDomainEmbedding (1/2) (by norm_num) (finiteParticleNumberFormGraph (finiteParticleField f v))) =
    inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u)
      (ordinaryFieldHalfMap f (finiteParticleNumberFormGraph (finiteParticleField f v))) at h
  rw [finiteParticleNumberFormGraph_embedding, ← finiteParticleField_form_value,
    finiteParticleField_form_value f v] at h
  exact h

/-- The weak number-form representation determines the maximal strong number graph. -/
theorem number_graph_of_form_pairing (u : PhononNumberFormGraph) (z : Spatial.Bosons.BosonicFockSpace)
    (hz : ∀ v : PhononNumberFormGraph,
      inner ℂ (numberHalfMap v) (numberHalfMap u) =
        inner ℂ (numberDomainEmbedding (1/2) (by norm_num) v) z) :
    (numberDomainEmbedding (1/2) (by norm_num) u, z) ∈ Spatial.Bosons.numberOperator.graph := by
  apply (Spatial.Bosons.scalarDiagonal_graph_iff Spatial.Bosons.Sector (fun n => (n : ℝ)) _).2
  intro n
  apply ext_inner_left ℂ
  intro η
  let v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector :=
    ⟨lp.single 2 n η, by
      apply (Spatial.Bosons.finiteSectorDomain_iff Spatial.Bosons.Sector _).2
      exact ⟨n, fun k hk => lp.single_apply_ne _ _ _ (by omega)⟩⟩
  have h := hz (finiteParticleNumberFormGraph v)
  have hp := numberHalf_pairing_finiteParticle u v
  have hc := congrArg (starRingEnd ℂ) hp
  simp only [inner_conj_symm] at hc
  rw [hc, finiteParticleNumberFormGraph_embedding] at h
  have hn : (finiteParticleNumber v).val = lp.single 2 n ((n : ℂ) • η) := by
    exact Spatial.Bosons.scalarDiagonal_single_apply Spatial.Bosons.Sector (fun n => (n : ℝ)) n η
  rw [hn, lp.inner_single_left, inner_smul_left, Complex.conj_natCast] at h
  change _ = inner ℂ (lp.single 2 n η) z at h
  rw [lp.inner_single_left] at h
  rw [inner_smul_right]
  exact h.symm

end Spatial.Bosons

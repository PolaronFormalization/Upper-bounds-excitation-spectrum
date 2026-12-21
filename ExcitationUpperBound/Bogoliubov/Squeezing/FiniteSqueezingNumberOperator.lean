import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingFieldCovariance
import ExcitationUpperBound.Fock.FiniteParticle.FiniteParticleNumberForm

/-! The exact conjugated number operator on the invariant finite-particle core.

The formula is derived from the actual squeezing and field identities.  Its
right-hand side preserves finite particle support up to a shift by two.
-/

noncomputable section
open scoped InnerProductSpace BigOperators Classical

namespace Spatial.Bosons
variable {K : Type*} {M : ℕ}

/-- The finite oscillator expression obtained by conjugating the original number operator. -/
def finiteSqueezingNumberOperator (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) : Module.End ℂ (Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :=
  finiteParticleNumber +
    (∑ i, ((Real.sqrt (1 - d i) - 1 : ℝ) : ℂ) •
      (finiteParticleCreation (b (Sum.inl i))).comp (finiteParticleAnnihilation (b (Sum.inl i)))) +
    (((1/2 : ℝ) * ∑ i, (Real.sqrt (1 - d i) - 1) : ℝ) : ℂ) • LinearMap.id +
    (1/4 : ℂ) • ∑ i, ((d i / Real.sqrt (1 - d i) : ℝ) : ℂ) •
      (finiteParticleField (b (Sum.inl i))).comp (finiteParticleField (b (Sum.inl i)))

/-- The shifted expression is the conjugate of N+1. -/
def finiteSqueezingShiftedNumberOperator (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) : Module.End ℂ (Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :=
  finiteSqueezingNumberOperator b d + LinearMap.id

/-- The finite expression represents the pulled-back number form on its complete graph. -/
theorem finiteSqueezingNumberOperator_pairing
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1)
    (u : PhononNumberFormGraph) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    inner ℂ (numberHalfMap (finiteModeDilationGraphMap b d hd u))
      (numberHalfMap (finiteModeDilationGraphMap b d hd (finiteParticleNumberFormGraph v))) =
      inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u)
        (finiteSqueezingNumberOperator b d v).val := by
  rw [finiteSqueezing_number_pairing, finiteModeDiagonalPairing_apply,
    numberHalf_pairing_finiteParticle, finiteParticleNumberFormGraph_embedding]
  simp_rw [annihilationHalf_pairing_finiteParticle, fieldHalf_pairing_finiteParticle]
  simp only [finiteSqueezingNumberOperator, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply, Submodule.coe_add,
    Submodule.coe_sum, Submodule.coe_smul, inner_add_right, inner_sum, inner_smul_right]

/-- The physical squeezing is onto the full original number-form domain. -/
theorem finiteModeDilationGraphMap_surjective
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1) :
    Function.Surjective (finiteModeDilationGraphMap b d hd) := by
  intro w
  let v := (finiteModePhysicalDilation b d hd).symm (numberDomainEmbedding (1/2) (by norm_num) w)
  have hv : v ∈ (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain := by
    apply (finiteModePhysicalDilation_number_domain b d hd v).mp
    change finiteModePhysicalDilation b d hd
      ((finiteModePhysicalDilation b d hd).symm (numberDomainEmbedding (1/2) (by norm_num) w)) ∈ _
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (numberHalfWeightedInput w).property
  refine ⟨numberHalfGraphInput ⟨v,hv⟩, ?_⟩
  have he : numberDomainEmbedding (1/2) (by norm_num)
      (finiteModeDilationGraphMap b d hd (numberHalfGraphInput ⟨v,hv⟩)) =
      numberDomainEmbedding (1/2) (by norm_num) w := by
    change numberDomainEmbedding (1/2) (by norm_num)
      (finiteModeDilationGraphLinear b d hd (numberHalfGraphInput ⟨v,hv⟩)) = _
    rw [finiteModeDilationGraph_embedding, numberHalfGraphInput_embedding]
    exact (finiteModePhysicalDilation b d hd).apply_symm_apply _
  apply Subtype.ext
  exact (numberDomainEmbedding_apply (1/2) (by norm_num) _).symm.trans
    (he.trans (numberDomainEmbedding_apply (1/2) (by norm_num) w))

/-- Strong-number domain membership and exact conjugation are proved together.
No regularity of a squeezed state is assumed in this theorem. -/
theorem finiteSqueezingNumberOperator_graph
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    (finiteModePhysicalDilation b d hd v.val,
      finiteModePhysicalDilation b d hd (finiteSqueezingNumberOperator b d v).val) ∈
        Spatial.Bosons.numberOperator.graph := by
  let w := finiteModeDilationGraphMap b d hd (finiteParticleNumberFormGraph v)
  have hw : numberDomainEmbedding (1/2) (by norm_num) w =
      finiteModePhysicalDilation b d hd v.val := by
    change numberDomainEmbedding (1/2) (by norm_num)
      (finiteModeDilationGraphLinear b d hd (finiteParticleNumberFormGraph v)) = _
    rw [finiteModeDilationGraph_embedding, finiteParticleNumberFormGraph_embedding]
  rw [← hw]
  apply number_graph_of_form_pairing
  intro z
  obtain ⟨u, rfl⟩ := finiteModeDilationGraphMap_surjective b d hd z
  rw [finiteSqueezingNumberOperator_pairing]
  change _ = inner ℂ (numberDomainEmbedding (1/2) (by norm_num)
    (finiteModeDilationGraphLinear b d hd u)) _
  rw [finiteModeDilationGraph_embedding, LinearIsometryEquiv.inner_map_map]

/-- Sectorwise N+1 conjugation, suitable for iteration on finite particle vectors. -/
theorem finiteSqueezingShiftedNumberOperator_sector
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (n : ℕ) :
    (finiteModePhysicalDilation b d hd (finiteSqueezingShiftedNumberOperator b d v).val) n =
      ((n : ℂ) + 1) • (finiteModePhysicalDilation b d hd v.val) n := by
  have h := (Spatial.Bosons.scalarDiagonal_graph_iff Spatial.Bosons.Sector (fun n => (n : ℝ)) _).1
    (finiteSqueezingNumberOperator_graph b d hd v) n
  change (finiteModePhysicalDilation b d hd
    ((finiteSqueezingNumberOperator b d v).val + v.val)) n = _
  rw [map_add, lp.coeFn_add, Pi.add_apply, h]
  simp only [add_smul, one_smul, Complex.ofReal_natCast]

end Spatial.Bosons

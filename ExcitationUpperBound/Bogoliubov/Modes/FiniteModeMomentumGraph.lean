import ExcitationUpperBound.Fock.Number.NumberWeightedFieldMaps
import ExcitationUpperBound.Fock.OccupationNumberOperatorGraph
import ExcitationUpperBound.Bogoliubov.Modes.FiniteModeOccupationMomentum

/-! The original maximal phonon momentum on states supported in finitely many
one-particle modes. The formula is extended in the complete number-operator
graph, so it applies to squeezed states with infinitely many particles. -/

noncomputable section
open Filter
open scoped InnerProductSpace Topology BigOperators Classical
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Spatial.Bosons
variable {K : Type*} {M : ℕ}

theorem numberAnnihilationGraphValue_ambient (f : Spatial.Bosons.OneBoson) (u : PhononNumberGraph) :
    numberDomainEmbedding (1/2) (by norm_num) (numberFieldChoiceGraphValue false f u) =
      ordinaryAnnihilationHalfMap f (numberGraphToFormGraph u) := by
  rw [numberDomainEmbedding_apply]
  apply lp.ext
  funext n
  change Spatial.Bosons.maximalSectorAnnihilation (Spatial.Bosons.sectorAnnihilation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f))
    (weightedAnnihilationSectorInput ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) (1/2)
      (by norm_num) (ordinaryTwoInput u)) n =
    Spatial.Bosons.maximalSectorAnnihilation (Spatial.Bosons.sectorAnnihilation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f))
      (Spatial.Bosons.ordinaryAnnihilationRootInput f (numberHalfWeightedInput (numberGraphToFormGraph u))) n
  rw [Spatial.Bosons.maximalSectorAnnihilation_apply, Spatial.Bosons.maximalSectorAnnihilation_apply]
  apply congrArg (Spatial.Bosons.sectorAnnihilation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n)
  exact congrArg (fun z : Spatial.Bosons.BosonicFockSpace => z (n+1))
    ((numberDomainEmbedding_apply 1 zero_le_one u).symm.trans
      (numberGraphToFormGraph_embedding u).symm)

private def numberAnnihilationGraphLinear (f : Spatial.Bosons.OneBoson) :
    PhononNumberGraph →ₗ[ℂ] PhononNumberFormGraph where
  toFun := numberFieldChoiceGraphValue false f
  map_add' u v := by
    apply numberFormGraph_embedding_injective
    simp only [map_add, numberAnnihilationGraphValue_ambient,
      ← numberGraphFormInclusion_apply]
  map_smul' c u := by
    apply numberFormGraph_embedding_injective
    simp only [map_smul, numberAnnihilationGraphValue_ambient,
      ← numberGraphFormInclusion_apply, RingHom.id_apply]

/-- The genuine annihilator, continuously from D(N+1) to D((N+1)^(1/2)). -/
def numberAnnihilationGraphMap (f : Spatial.Bosons.OneBoson) :
    PhononNumberGraph →L[ℂ] PhononNumberFormGraph :=
  (numberAnnihilationGraphLinear f).mkContinuous (Real.sqrt 2 * ‖f‖)
    (numberFieldChoiceGraphValue_norm_le false f)

theorem numberAnnihilationGraphMap_ambient (f : Spatial.Bosons.OneBoson) (u : PhononNumberGraph) :
    numberDomainEmbedding (1/2) (by norm_num) (numberAnnihilationGraphMap f u) =
      ordinaryAnnihilationHalfMap f (numberGraphToFormGraph u) :=
  numberAnnihilationGraphValue_ambient f u

/-- The actual finite-rank infinitesimal operator, on the complete number graph. -/
def finiteModeInfinitesimalGraphMap (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (h : Fin M → Spatial.Bosons.OneBoson) : PhononNumberGraph →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  ∑ i : Fin M, (ordinaryCreationHalfMap (h i)).comp
    (numberAnnihilationGraphMap (b (Sum.inl i)))

def finiteParticleNumberOperatorGraph (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) : PhononNumberGraph :=
  show (Spatial.Bosons.numberWeightedGraph Spatial.Bosons.Sector 1 zero_le_one).domain from
    ⟨v.val, Spatial.Bosons.finiteSectorDomain_le Spatial.Bosons.Sector (fun n => ((n : ℝ)+1)^1) v.property⟩

@[simp] theorem finiteParticleNumberOperatorGraph_embedding (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    numberDomainEmbedding 1 zero_le_one (finiteParticleNumberOperatorGraph v)=v.val := by
  rw [numberDomainEmbedding_apply]
  rfl

theorem numberGraphToFormGraph_finiteParticle (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    numberGraphToFormGraph (finiteParticleNumberOperatorGraph v)=finiteParticleNumberFormGraph v := by
  apply numberFormGraph_embedding_injective
  rw [numberGraphToFormGraph_embedding, finiteParticleNumberOperatorGraph_embedding,
    finiteParticleNumberFormGraph_embedding]

theorem numberAnnihilationGraphMap_finiteParticle (f : Spatial.Bosons.OneBoson)
    (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    numberAnnihilationGraphMap f (finiteParticleNumberOperatorGraph v)=
      finiteParticleNumberFormGraph (finiteParticleAnnihilation f v) := by
  apply numberFormGraph_embedding_injective
  rw [numberAnnihilationGraphMap_ambient, numberGraphToFormGraph_finiteParticle,
    finiteParticleNumberFormGraph_embedding, finiteParticleAnnihilation_form_value]

theorem finiteModeInfinitesimalGraphMap_finiteParticle
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (h : Fin M → Spatial.Bosons.OneBoson)
    (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    finiteModeInfinitesimalGraphMap b h (finiteParticleNumberOperatorGraph v)=
      (finiteModeInfinitesimalOperator b h v).val := by
  simp only [finiteModeInfinitesimalGraphMap, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, numberAnnihilationGraphMap_finiteParticle,
    finiteModeInfinitesimalOperator, LinearMap.sum_apply, mul_apply_eq_comp,
    Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (finiteParticleCreation_form_value _ _).symm

theorem finiteModeInfinitesimalGraphMap_occupation
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (h : Fin M → Spatial.Bosons.OneBoson)
    (x : Fin M ⊕ K →₀ ℕ) :
    finiteModeInfinitesimalGraphMap b h (occupationNumberOperatorGraphVector b x)=
      (finiteModeInfinitesimalOperator b h (occupationFiniteParticleVector b x)).val := by
  have he : occupationNumberOperatorGraphVector b x=
      finiteParticleNumberOperatorGraph (occupationFiniteParticleVector b x) := by
    apply numberDomainEmbedding_injective 1 zero_le_one
    rw [occupationNumberOperatorGraphVector_embedding, finiteParticleNumberOperatorGraph_embedding]
    rfl
  rw [he, finiteModeInfinitesimalGraphMap_finiteParticle]

/-- The exact physical momentum graph formula for arbitrary number-operator
domain states with vacuum outside the selected finite modes. -/
theorem finiteMode_momentum_graph
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (j : Fin 3) (h : Fin M → Spatial.Bosons.OneBoson)
    (hmode : ∀ i, HasDerivAt (fun t : ℝ => oneBosonTranslation
      (t • EuclideanSpace.single j (1 : ℝ)) (b (Sum.inl i))) (h i) 0)
    (u : PhononNumberGraph) (hu : HasVacuumComplement b (numberGraphToFormGraph u)) :
    (numberDomainEmbedding 1 zero_le_one u, Complex.I • finiteModeInfinitesimalGraphMap b h u) ∈
      (phononMomentum b j).graph := by
  let T := (numberDomainEmbedding 1 zero_le_one).prod
    (Complex.I • finiteModeInfinitesimalGraphMap b h)
  let S := (phononMomentum b j).graph.comap T.toLinearMap
  have hclosed : IsClosed (S : Set PhononNumberGraph) :=
    (phononMomentum_closed b j).preimage T.continuous
  have hterm (x : Fin M ⊕ K →₀ ℕ) :
      (occupationFockHilbertBasis b).repr (numberDomainEmbedding 1 zero_le_one u) x •
        occupationNumberOperatorGraphVector b x ∈ S := by
    by_cases hx : ∀ k, x (Sum.inr k)=0
    · apply S.smul_mem
      change (numberDomainEmbedding 1 zero_le_one (occupationNumberOperatorGraphVector b x),
        Complex.I • finiteModeInfinitesimalGraphMap b h (occupationNumberOperatorGraphVector b x)) ∈
          (phononMomentum b j).graph
      rw [occupationNumberOperatorGraphVector_embedding, finiteModeInfinitesimalGraphMap_occupation]
      exact finiteModeOccupation_momentum_graph b j h hmode x hx
    · have hz := hu.occupation_coordinate_eq_zero b (numberGraphToFormGraph u) x (not_forall.mp hx)
      rw [numberGraphToFormGraph_embedding] at hz
      rw [hz, zero_smul]
      exact S.zero_mem
  have hm : u ∈ S := hclosed.mem_of_tendsto
    (occupationNumberOperatorGraph_hasSum b u) (Filter.Eventually.of_forall
      (fun s : Finset (Fin M ⊕ K →₀ ℕ) => S.sum_mem (fun x _ => hterm x)))
  exact hm

end Spatial.Bosons

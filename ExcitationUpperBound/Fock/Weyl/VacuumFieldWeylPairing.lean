import ExcitationUpperBound.Fock.Weyl.VacuumComplementWeyl
import ExcitationUpperBound.Fock.Number.NumberDampedField

/-! Exact ordinary field matrix elements in a vacuum direction. -/

noncomputable section

namespace Spatial.Bosons

open scoped InnerProductSpace

theorem ordinaryAnnihilationCreationHalf_pairing (f : Spatial.Bosons.OneBoson) (u v : PhononNumberFormGraph) :
    ⟪numberDomainEmbedding (1/2) (by norm_num) u, ordinaryCreationHalfMap f v⟫_ℂ =
      ⟪ordinaryAnnihilationHalfMap f u, numberDomainEmbedding (1/2) (by norm_num) v⟫_ℂ := by
  exact (annihilation_creation_pairing
    (Spatial.Bosons.sectorCreation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f))
    (Spatial.Bosons.sectorAnnihilation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f))
    (Spatial.Bosons.sectorCreation_pairing ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f))
    (Spatial.Bosons.ordinaryAnnihilationRootInput f (numberHalfWeightedInput u))
    (Spatial.Bosons.ordinaryCreationRootInput f (numberHalfWeightedInput v))).symm

/-- The field acting on the right of the inner product has one exact
coherent scalar when both vectors are vacuum in its direction. -/
theorem vacuumDirection_field_weyl_pairing (f w : Spatial.Bosons.OneBoson)
    (u v : PhononNumberFormGraph)
    (hu : ordinaryAnnihilationHalfMap f u = 0)
    (hv : ordinaryAnnihilationHalfMap f v = 0) :
    ⟪numberDomainEmbedding (1/2) (by norm_num) u,
      ordinaryFieldHalfMap f (weylWeightedMap (1/2) (by norm_num) (by norm_num) w v)⟫_ℂ =
      ⟪f,w⟫_ℂ * ⟪numberDomainEmbedding (1/2) (by norm_num) u,
        Spatial.Bosons.weylUnitary w (numberDomainEmbedding (1/2) (by norm_num) v)⟫_ℂ := by
  rw [ordinaryFieldHalfMap_eq_sum, inner_add_right,
    ordinaryAnnihilationCreationHalf_pairing, hu, inner_zero_left, add_zero,
    weylWeightedMap_annihilation_intertwine, hv, zero_add, map_smul, inner_smul_right]

theorem HasVacuumComplement.field_weyl_pairing {K : Type*} {M : ℕ}
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (u v : PhononNumberFormGraph)
    (hu : HasVacuumComplement b u) (hv : HasVacuumComplement b v)
    (f w : Spatial.Bosons.OneBoson) (hf : ∀ i : Fin M, ⟪b (Sum.inl i),f⟫_ℂ = 0) :
    ⟪numberDomainEmbedding (1/2) (by norm_num) u,
      ordinaryFieldHalfMap f (weylWeightedMap (1/2) (by norm_num) (by norm_num) w v)⟫_ℂ =
      ⟪f,w⟫_ℂ * ⟪numberDomainEmbedding (1/2) (by norm_num) u,
        Spatial.Bosons.weylUnitary w (numberDomainEmbedding (1/2) (by norm_num) v)⟫_ℂ :=
  vacuumDirection_field_weyl_pairing f w u v
    (hu.annihilation_eq_zero_of_orthogonal b u f hf)
    (hv.annihilation_eq_zero_of_orthogonal b v f hf)

end Spatial.Bosons

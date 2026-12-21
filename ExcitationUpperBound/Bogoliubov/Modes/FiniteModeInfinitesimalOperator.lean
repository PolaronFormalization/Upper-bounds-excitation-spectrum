import ExcitationUpperBound.Fock.FiniteParticle.FiniteParticleBounds

/-! The literal finite-rank second-quantized infinitesimal operator on the
existing finite-particle domain. Its creator commutator is proved from CCR. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical
namespace Spatial.Bosons
variable {K : Type*} {M : ℕ}

/-- Sum of the actual original a†(hᵢ)a(uᵢ), without a replacement Fock carrier. -/
def finiteModeInfinitesimalOperator (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (h : Fin M → Spatial.Bosons.OneBoson) : Module.End ℂ (Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :=
  ∑ i : Fin M, finiteParticleCreation (h i) * finiteParticleAnnihilation (b (Sum.inl i))

theorem finiteParticleCreationAnnihilation_sector (f g : Spatial.Bosons.OneBoson)
    (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (n : ℕ) :
    (finiteParticleCreation f (finiteParticleAnnihilation g v)).val (n+1) =
      Spatial.Bosons.sectorCreation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n
        (Spatial.Bosons.sectorAnnihilation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel g) n (v.val (n+1))) := by
  calc
    _ = Spatial.Bosons.sectorCreation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n
        ((finiteParticleAnnihilation g v).val n) :=
      Spatial.Bosons.maximalSectorCreation_succ _ (ccrFiniteCreationInput f (finiteParticleAnnihilation g v)) n
    _ = _ := congrArg (Spatial.Bosons.sectorCreation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n)
      (Spatial.Bosons.maximalSectorAnnihilation_apply _ (ccrFiniteAnnihilationInput g v) n)

theorem finiteParticleCreationAnnihilation_support (f g : Spatial.Bosons.OneBoson)
    (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (m : ℕ) (hv : HasParticleNumberAtMost m v.val) :
    HasParticleNumberAtMost m (finiteParticleCreation f (finiteParticleAnnihilation g v)).val := by
  intro n hn
  cases n with
  | zero => omega
  | succ n => rw [finiteParticleCreationAnnihilation_sector, hv _ hn, map_zero, map_zero]

theorem finiteModeInfinitesimalOperator_support
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (h : Fin M → Spatial.Bosons.OneBoson)
    (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (m : ℕ) (hv : HasParticleNumberAtMost m v.val) :
    HasParticleNumberAtMost m (finiteModeInfinitesimalOperator b h v).val := by
  intro n hn
  simp only [finiteModeInfinitesimalOperator, LinearMap.sum_apply, mul_apply_eq_comp]
  simp only [Submodule.coe_sum, lp.coeFn_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero (fun i _ =>
    finiteParticleCreationAnnihilation_support (h i) (b (Sum.inl i)) v m hv n hn)

theorem finiteModeInfinitesimalOperator_creator
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (h : Fin M → Spatial.Bosons.OneBoson) (k : Fin M) :
    finiteModeInfinitesimalOperator b h * finiteParticleCreation (b (Sum.inl k)) =
      finiteParticleCreation (b (Sum.inl k)) * finiteModeInfinitesimalOperator b h +
        finiteParticleCreation (h k) := by
  have hterm (i : Fin M) :
      (finiteParticleCreation (h i) * finiteParticleAnnihilation (b (Sum.inl i))) *
          finiteParticleCreation (b (Sum.inl k)) =
        finiteParticleCreation (b (Sum.inl k)) *
          (finiteParticleCreation (h i) * finiteParticleAnnihilation (b (Sum.inl i))) +
        ⟪b (Sum.inl i),b (Sum.inl k)⟫_ℂ • finiteParticleCreation (h i) := by
    have hmix : finiteParticleAnnihilation (b (Sum.inl i)) * finiteParticleCreation (b (Sum.inl k)) =
        finiteParticleCreation (b (Sum.inl k)) * finiteParticleAnnihilation (b (Sum.inl i)) +
          ⟪b (Sum.inl i),b (Sum.inl k)⟫_ℂ • 1 :=
      finiteParticle_mixed_commutation _ _
    have hcomm : finiteParticleCreation (h i) * finiteParticleCreation (b (Sum.inl k)) =
        finiteParticleCreation (b (Sum.inl k)) * finiteParticleCreation (h i) :=
      finiteParticle_creation_commutation _ _
    rw [mul_assoc, hmix, mul_add, mul_smul_comm, mul_one, ← mul_assoc,
      hcomm, mul_assoc]
  unfold finiteModeInfinitesimalOperator
  rw [Finset.sum_mul]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single k]
  · have hself := orthonormal_iff_ite.mp b.orthonormal (Sum.inl k) (Sum.inl k)
    rw [if_pos rfl] at hself
    rw [hself, one_smul]
  · intro i _ hik
    rw [b.orthonormal.inner_eq_zero (fun he => hik (Sum.inl.inj he)), zero_smul]
  · simp

end Spatial.Bosons

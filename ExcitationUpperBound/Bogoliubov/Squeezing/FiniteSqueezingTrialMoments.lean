import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingMomentBounds
import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingTrials

/-! All number moments on an entire finite complex squeezed trial space. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical

namespace Spatial.Bosons
variable {J K : Type*} {M q : ℕ}

theorem occupationFockVector_particle_support (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (x : J →₀ ℕ) :
    HasParticleNumberAtMost (x.sum (fun _ k => k)) (occupationFockVector b x) := by
  intro n hn
  change lp.single 2 (x.sum (fun _ k => k)) (occupationSectorVector b _ ⟨x,rfl⟩) n = 0
  exact lp.single_apply_ne _ _ _ (by omega)

/-- A canonical occupation vector as an element of the actual finite-particle core. -/
def occupationFiniteParticleVector (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (x : J →₀ ℕ) :
    Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector :=
  ⟨occupationFockVector b x, (Spatial.Bosons.finiteSectorDomain_iff Spatial.Bosons.Sector _).2
    ⟨x.sum (fun _ k => k), occupationFockVector_particle_support b x⟩⟩

/-- The same arbitrary complex trial coefficients, on the finite-particle core. -/
def finiteOccupationCoreMap (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (x : Fin q → (J →₀ ℕ)) :
    (Fin q → ℂ) →ₗ[ℂ] Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector where
  toFun c := ∑ i, c i • occupationFiniteParticleVector b (x i)
  map_add' c e := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c e := by simp [mul_smul, Finset.smul_sum]

theorem finiteOccupationCoreMap_value
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (x : Fin q → (J →₀ ℕ)) (c : Fin q → ℂ) :
    (finiteOccupationCoreMap b x c).val = ∑ i, c i • occupationFockVector b (x i) := by
  simp only [finiteOccupationCoreMap, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.coe_sum, Submodule.coe_smul, occupationFiniteParticleVector]

theorem finiteOccupationCoreMap_support
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (x : Fin q → (J →₀ ℕ))
    (m : ℕ) (hm : ∀ i, (x i).sum (fun _ k => k) ≤ m) (c : Fin q → ℂ) :
    HasParticleNumberAtMost m (finiteOccupationCoreMap b x c).val := by
  rw [finiteOccupationCoreMap_value]
  exact HasParticleNumberAtMost.sum _ _ (fun i _ =>
    ((occupationFockVector_particle_support b (x i)).mono (hm i)).smul (c i))

theorem finiteSqueezedTrialMap_core_value
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ)) (c : Fin q → ℂ) :
    numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd x c) =
      finiteModePhysicalDilation b d hd (finiteOccupationCoreMap b x c).val := by
  rw [finiteSqueezedTrialMap_embedding, finiteOccupationCoreMap_value]

/-- Every vector in the finite trial space has every strong integer number moment. -/
theorem finiteSqueezedTrialMap_mem_numberPower
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ)) (c : Fin q → ℂ) (r : ℕ) :
    numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd x c) ∈
      (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (r : ℝ)).domain := by
  rw [finiteSqueezedTrialMap_core_value]
  exact finiteSqueezing_mem_numberPower b d hd r _

/-- Uniform all-number moments for every complex linear combination, relative
to its actual physical norm rather than a basis-dependent coefficient bound. -/
theorem finiteSqueezedTrialMap_numberPower_norm_le
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd1 : ∀ i, d i < 1) {β T : ℝ} (hβ : 0 < β)
    (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, β ≤ 1-d i) (htrace : ∑ i, d i ≤ T)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ))
    (m : ℕ) (hm : ∀ i, (x i).sum (fun _ k => k) ≤ m) (c : Fin q → ℂ) (r : ℕ) :
    ‖Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (r : ℝ)
      ⟨numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x c),
        finiteSqueezedTrialMap_mem_numberPower b d hd1 x c r⟩‖ ≤
      (2 * finiteSqueezingMomentConstant β T * ((m : ℝ)+1))^r * (r.factorial : ℝ) *
        ‖numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x c)‖ := by
  have h := finiteSqueezing_numberPower_norm_le b d hd1 hβ hd hgap htrace r m
    (finiteOccupationCoreMap b x c) (finiteOccupationCoreMap_support b x m hm c)
  have hu : (⟨numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x c),
        finiteSqueezedTrialMap_mem_numberPower b d hd1 x c r⟩ : (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (r : ℝ)).domain) =
      ⟨finiteModePhysicalDilation b d hd1 (finiteOccupationCoreMap b x c).val,
        finiteSqueezing_mem_numberPower b d hd1 r _⟩ :=
    Subtype.ext (finiteSqueezedTrialMap_core_value b d hd1 x c)
  rw [hu, finiteSqueezedTrialMap_core_value, LinearIsometryEquiv.norm_map]
  exact h

end Spatial.Bosons

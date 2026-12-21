import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingMomentumBounds
import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingTrialBounds

/-! Actual maximal-momentum regularity and uniform bounds for every complex
linear combination in the finite squeezed trial space. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Spatial.Bosons
variable {J K : Type*} {M q : ℕ}

theorem phononMomentum_basis_independent (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (c : HilbertBasis K ℂ Spatial.Bosons.OneBoson) (j : Fin 3) :
    phononMomentum b j=phononMomentum c j := by
  unfold phononMomentum fockPhysicalFourier
  rw [secondQuantization_basis_independent b c]

theorem finiteOccupationCoreMap_annihilation_zero
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ)) (c : Fin q → ℂ)
    (i : Fin M) (hi : ∀ k, x k (Sum.inl i)=0) :
    finiteParticleAnnihilation (b (Sum.inl i)) (finiteOccupationCoreMap b x c)=0 := by
  simp only [finiteOccupationCoreMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    occupationFiniteParticleVector_annihilation_zero b _ _ (hi _),smul_zero,Finset.sum_const_zero]

theorem finiteSqueezedTrialMap_momentum_graph
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd : ∀ i, d i<1) (j : Fin 3) (h : Fin M → Spatial.Bosons.OneBoson)
    (hmode : ∀ i, HasDerivAt (fun t : ℝ => oneBosonTranslation
      (t • EuclideanSpace.single j (1 : ℝ)) (b (Sum.inl i))) (h i) 0)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ))
    (hx : ∀ i, (finiteModeOccupationEquiv M K (x i)).2=0) (c : Fin q → ℂ) :
    (numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd x c),
      Complex.I • finiteModeInfinitesimalGraphMap b h
        (finiteSqueezedNumberOperatorGraph b d hd (finiteOccupationCoreMap b x c))) ∈
      (phononMomentum b₀ j).graph := by
  have he : numberGraphToFormGraph
      (finiteSqueezedNumberOperatorGraph b d hd (finiteOccupationCoreMap b x c))=
        finiteSqueezedTrialMap b d hd x c := by
    rw [numberGraphToFormGraph_finiteSqueezed, ← finiteOccupationTrialMap_eq_core]
    rfl
  have hvac : HasVacuumComplement b (numberGraphToFormGraph
      (finiteSqueezedNumberOperatorGraph b d hd (finiteOccupationCoreMap b x c))) := by
    rw [he]
    exact finiteSqueezedTrialMap_vacuum_complement b d hd x hx c
  have hg := finiteMode_momentum_graph b j h hmode
    (finiteSqueezedNumberOperatorGraph b d hd (finiteOccupationCoreMap b x c)) hvac
  rw [finiteSqueezedNumberOperatorGraph_embedding, ← finiteSqueezedTrialMap_core_value,
    phononMomentum_basis_independent b b₀ j] at hg
  exact hg

theorem finiteSqueezedTrialMap_mem_phononMomentum
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd : ∀ i, d i<1) (j : Fin 3) (h : Fin M → Spatial.Bosons.OneBoson)
    (hmode : ∀ i, HasDerivAt (fun t : ℝ => oneBosonTranslation
      (t • EuclideanSpace.single j (1 : ℝ)) (b (Sum.inl i))) (h i) 0)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ))
    (hx : ∀ i, (finiteModeOccupationEquiv M K (x i)).2=0) (c : Fin q → ℂ) :
    numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd x c) ∈
      (phononMomentum b₀ j).domain := by
  obtain ⟨u,hu,_⟩ := (phononMomentum b₀ j).mem_graph_iff.mp
    (finiteSqueezedTrialMap_momentum_graph b₀ b d hd j h hmode x hx c)
  change u.val=numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd x c) at hu
  rw [← hu]
  exact u.property

/-- The coefficient space has a genuine common momentum domain, and the
bound is relative to the physical Fock norm of each superposition. -/
theorem finiteSqueezedTrialMap_momentum_bound
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd1 : ∀ i, d i<1) {β T δ H : ℝ} (hβ : 0<β)
    (hd : ∀ i, 0≤d i) (hgap : ∀ i, β≤1-d i) (htrace : ∑ i, d i≤T)
    (h : Fin 3 → Fin M → Spatial.Bosons.OneBoson)
    (hmode : ∀ j i, HasDerivAt (fun t : ℝ => oneBosonTranslation
      (t • EuclideanSpace.single j (1 : ℝ)) (b (Sum.inl i))) (h j i) 0)
    (hmoment : ∀ j, ∑ i, d i*‖h j i‖^2≤H)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ))
    (hx : ∀ i, (finiteModeOccupationEquiv M K (x i)).2=0)
    (m : ℕ) (hm : ∀ i, (x i).sum (fun _ k => k)≤m)
    (s : Finset (Fin M)) (hs : ∀ i∉s, ∀ k, x k (Sum.inl i)=0)
    (hδ : 0<δ) (hsδ : ∀ i∈s, δ≤d i) (c : Fin q → ℂ) :
    ∃ hdom : ∀ j : Fin 3,
      numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x c) ∈
        (phononMomentum b₀ j).domain,
      (∑ j : Fin 3, ‖phononMomentum b₀ j
        ⟨numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x c),hdom j⟩‖) ≤
        (3*finiteSqueezingMomentumCoefficient β T m *
          (Real.sqrt ((s.card : ℝ)/δ)+Real.sqrt T)*Real.sqrt H)*
          ‖numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x c)‖ := by
  let v := finiteOccupationCoreMap b x c
  have hv := finiteOccupationCoreMap_support b x m hm c
  have hdom (j : Fin 3) := finiteSqueezedTrialMap_mem_phononMomentum b₀ b d hd1 j
    (h j) (hmode j) x hx c
  refine ⟨hdom,?_⟩
  have hb (j : Fin 3) : ‖phononMomentum b₀ j
      ⟨numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x c),hdom j⟩‖ ≤
      finiteSqueezingMomentumCoefficient β T m *
        (Real.sqrt ((s.card : ℝ)/δ)+Real.sqrt T)*Real.sqrt H*‖v.val‖ := by
    have he := (phononMomentum b₀ j).mem_graph_snd_inj
      ((phononMomentum b₀ j).mem_graph
        ⟨numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x c),hdom j⟩)
      (finiteSqueezedTrialMap_momentum_graph b₀ b d hd1 j (h j) (hmode j) x hx c) rfl
    rw [he,norm_smul,Complex.norm_I,one_mul]
    exact finiteSqueezing_infinitesimal_norm_le b d hd1 hβ hd hgap htrace m v hv s
      (fun i hi => finiteOccupationCoreMap_annihilation_zero b x c i (hs i hi))
      hδ hsδ (h j) (hmoment j)
  have hall := Finset.sum_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin 3))) => hb j)
  have hn : ‖numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x c)‖=‖v.val‖ := by
    rw [finiteSqueezedTrialMap_core_value,LinearIsometryEquiv.norm_map]
  rw [hn]
  exact hall.trans_eq (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring)

end Spatial.Bosons

import ExcitationUpperBound.Fock.FiniteParticle.FiniteParticleTranslationDerivative
import ExcitationUpperBound.Bogoliubov.Modes.FiniteModeInfinitesimalOperator
import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingTrialMoments

/-! Physical translation derivatives and maximal momentum graph witnesses
for finite occupations of modes with genuine one-particle derivatives. -/

noncomputable section
open Filter
open scoped InnerProductSpace Topology BigOperators Classical
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Spatial.Bosons
variable {K : Type*} {M : ℕ}

theorem occupationFiniteParticleVector_creation
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (x : Fin M ⊕ K →₀ ℕ) (i : Fin M ⊕ K) :
    finiteParticleCreation (b i) (occupationFiniteParticleVector b x) =
      (Real.sqrt (x i+1 : ℕ) : ℂ) • occupationFiniteParticleVector b (x+Finsupp.single i 1) := by
  apply Subtype.ext
  exact (Spatial.Bosons.ordinaryCreation (b i)).mem_graph_snd_inj
    (finiteParticleCreation_graph (b i) (occupationFiniteParticleVector b x))
    (occupationFock_creation_graph b x i) rfl

theorem occupationFiniteParticleVector_annihilation_zero
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (x : Fin M ⊕ K →₀ ℕ) (i : Fin M ⊕ K) (hx : x i=0) :
    finiteParticleAnnihilation (b i) (occupationFiniteParticleVector b x)=0 := by
  apply Subtype.ext
  exact (Spatial.Bosons.ordinaryAnnihilation (b i)).mem_graph_snd_inj
    (finiteParticleAnnihilation_graph (b i) (occupationFiniteParticleVector b x))
    (occupationFock_annihilation_unoccupied_graph b x i hx) rfl

theorem finiteModeInfinitesimalOperator_vacuum
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (h : Fin M → Spatial.Bosons.OneBoson) :
    finiteModeInfinitesimalOperator b h (occupationFiniteParticleVector b 0)=0 := by
  simp only [finiteModeInfinitesimalOperator, LinearMap.sum_apply, mul_apply_eq_comp,
    occupationFiniteParticleVector_annihilation_zero b 0 _ rfl,
    map_zero, Finset.sum_const_zero]

theorem finiteModeOccupation_translation_hasDerivAt
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (j : Fin 3) (h : Fin M → Spatial.Bosons.OneBoson)
    (hmode : ∀ i, HasDerivAt (fun t : ℝ => oneBosonTranslation
      (t • EuclideanSpace.single j (1 : ℝ)) (b (Sum.inl i))) (h i) 0)
    (x : Fin M ⊕ K →₀ ℕ) (hx : ∀ k, x (Sum.inr k)=0) :
    HasDerivAt (fun t : ℝ => fockTranslation b (t • EuclideanSpace.single j (1 : ℝ))
      (occupationFockVector b x))
      (finiteModeInfinitesimalOperator b h (occupationFiniteParticleVector b x)).val 0 := by
  have hall (n : ℕ) : ∀ x : Fin M ⊕ K →₀ ℕ, x.sum (fun _ k => k)=n →
      (∀ k, x (Sum.inr k)=0) →
      HasDerivAt (fun t : ℝ => fockTranslation b (t • EuclideanSpace.single j (1 : ℝ))
        (occupationFockVector b x))
        (finiteModeInfinitesimalOperator b h (occupationFiniteParticleVector b x)).val 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hcount hcomp
      by_cases hz : x=0
      · subst x
        have hg := hasDerivAt_const (0 : ℝ) (occupationFockVector b 0)
        simpa only [fockTranslation, secondQuantization_vacuum,
          finiteModeInfinitesimalOperator_vacuum, ZeroMemClass.coe_zero] using hg
      obtain ⟨i,hi⟩ : ∃ i, x i≠0 := by
        by_contra hn
        apply hz
        ext i
        exact not_not.mp (not_exists.mp hn i)
      rcases i with i|k
      · have hle : (Finsupp.single (Sum.inl i) 1 : Fin M ⊕ K →₀ ℕ)≤x := by
          intro l
          by_cases hl : l=Sum.inl i
          · subst l
            simpa using Nat.one_le_iff_ne_zero.mpr hi
          · simp [Finsupp.single_apply,hl]
        let y := x-Finsupp.single (Sum.inl i) 1
        have hyx : y+Finsupp.single (Sum.inl i) 1=x := tsub_add_cancel_of_le hle
        have hycount : y.sum (fun _ k => k)+1=n := by
          rw [← hcount, ← hyx, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
          simp
        have hycomp : ∀ k, y (Sum.inr k)=0 := by
          intro k
          simp [y,Finsupp.coe_tsub,hcomp k]
        let v := occupationFiniteParticleVector b y
        let w := finiteModeInfinitesimalOperator b h v
        have hv : HasParticleNumberAtMost (y.sum (fun _ k => k)) v.val :=
          occupationFockVector_particle_support b y
        have hw := finiteModeInfinitesimalOperator_support b h v _ hv
        have hder := finiteParticleCreation_translation_hasDerivAt b j (b (Sum.inl i)) (h i)
          (hmode i) v w _ hv hw (ih _ (by omega) y rfl hycomp)
        have hcomm : (finiteParticleCreation (h i) v).val+
            (finiteParticleCreation (b (Sum.inl i)) w).val =
          (finiteModeInfinitesimalOperator b h (finiteParticleCreation (b (Sum.inl i)) v)).val := by
          have he := congrArg (fun T : Module.End ℂ (Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) => (T v).val)
            (finiteModeInfinitesimalOperator_creator b h i)
          simpa only [mul_apply_eq_comp, LinearMap.add_apply, Submodule.coe_add,
            w, add_comm] using he.symm
        rw [hcomm] at hder
        have hc : finiteParticleCreation (b (Sum.inl i)) v =
            (Real.sqrt (y (Sum.inl i)+1 : ℕ) : ℂ) • occupationFiniteParticleVector b x := by
          rw [show v=occupationFiniteParticleVector b y from rfl,
            occupationFiniteParticleVector_creation, hyx]
        rw [hc, map_smul] at hder
        have hne : (Real.sqrt (y (Sum.inl i)+1 : ℕ) : ℂ)≠0 := by
          exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by positivity : (0 : ℝ)<(y (Sum.inl i)+1 : ℕ))))
        have hfinal := hder.const_smul (Real.sqrt (y (Sum.inl i)+1 : ℕ) : ℂ)⁻¹
        simpa only [Submodule.coe_smul, Pi.smul_def, Pi.smul_apply, map_smul,
          occupationFiniteParticleVector, smul_smul, inv_mul_cancel₀ hne, one_smul] using hfinal
      · exact False.elim (hi (hcomp k))
  exact hall _ x rfl hx

theorem phononMomentum_graph_of_translation_derivative
    {J : Type*} (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (j : Fin 3)
    (u v : Spatial.Bosons.BosonicFockSpace)
    (hv : HasDerivAt (fun t : ℝ => fockTranslation b
      (t • EuclideanSpace.single j (1 : ℝ)) u) v 0) :
    (u,Complex.I • v) ∈ (phononMomentum b j).graph := by
  have hs := hasDerivAt_iff_tendsto_slope_zero.mp hv
  have hlim : Tendsto (fun t : ℝ => phononTranslationSlope b j t u)
      (𝓝[≠] 0) (𝓝 v) := by
    simpa only [phononTranslationSlope, zero_add, zero_smul, fockTranslation_zero,
      LinearIsometryEquiv.coe_refl, id_eq, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_inv] using hs
  obtain ⟨hu,he⟩ := phononTranslationSlope_limit_eq b j u v hlim
  apply (phononMomentum b j).mem_graph_iff.mpr
  refine ⟨⟨u,hu⟩,rfl,?_⟩
  rw [he,smul_smul]
  simp

theorem finiteModeOccupation_momentum_graph
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (j : Fin 3) (h : Fin M → Spatial.Bosons.OneBoson)
    (hmode : ∀ i, HasDerivAt (fun t : ℝ => oneBosonTranslation
      (t • EuclideanSpace.single j (1 : ℝ)) (b (Sum.inl i))) (h i) 0)
    (x : Fin M ⊕ K →₀ ℕ) (hx : ∀ k, x (Sum.inr k)=0) :
    (occupationFockVector b x,
      Complex.I • (finiteModeInfinitesimalOperator b h (occupationFiniteParticleVector b x)).val) ∈
        (phononMomentum b j).graph :=
  phononMomentum_graph_of_translation_derivative b j _ _
    (finiteModeOccupation_translation_hasDerivAt b j h hmode x hx)

end Spatial.Bosons

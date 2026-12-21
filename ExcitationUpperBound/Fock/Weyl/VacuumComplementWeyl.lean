import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingVacuum
import ExcitationUpperBound.Fock.Weyl.VacuumModeWeylPairing
import StrongCoupling.Spatial.Fock.MomentumCommutators
import ExcitationUpperBound.Analysis.SmoothConvolution

/-! Vacuum in the entire unsqueezed one-particle complement, and exact
Gaussian factors for the finite squeezed trial spaces. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical

namespace Spatial.Bosons
variable {K : Type*} {M q : ℕ}

/-- Vanishing on the complementary basis implies vanishing on the entire
orthogonal complement of the squeezed one-particle modes. -/
theorem HasVacuumComplement.annihilation_eq_zero_of_orthogonal
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph)
    (hu : HasVacuumComplement b u) (f : Spatial.Bosons.OneBoson)
    (hf : ∀ i : Fin M, inner ℂ (b (Sum.inl i)) f = 0) :
    ordinaryAnnihilationHalfMap f u = 0 := by
  have hs := (b.hasSum_repr f).mapL (commutatorAnnihilatorCoefficientMap u)
  have hterm : ∀ j : Fin M ⊕ K,
      commutatorAnnihilatorCoefficientMap u (b.repr f j • b j) = 0 := by
    intro j
    change fiberOrdinaryAnnihilator (b.repr f j • b j) u = 0
    rw [commutatorAnnihilator_smul_coefficient, fiberOrdinaryAnnihilator_eq_half]
    rcases j with i | k
    · rw [b.repr_apply_apply, hf i, map_zero, zero_smul]
    · rw [hu k, smul_zero]
  simp only [hterm] at hs
  have hz : fiberOrdinaryAnnihilator f u = 0 := hs.unique hasSum_zero
  simpa only [fiberOrdinaryAnnihilator_eq_half] using hz

/-- Exact translation-vacuum Gaussian factors for the whole finite squeezed
trial span, whenever the chosen direction is orthogonal to its selected modes. -/
theorem finiteSqueezedTrialMap_weyl_pairing_split
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ))
    (hx : ∀ i, (finiteModeOccupationEquiv M K (x i)).2 = 0)
    (c e : Fin q → ℂ) (f g : Spatial.Bosons.OneBoson)
    (hf : ∀ i : Fin M, inner ℂ (b (Sum.inl i)) f = 0)
    (hfg : inner ℂ f g = 0) :
    inner ℂ (numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd x c))
      (Spatial.Bosons.weylUnitary (f+g) (numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd x e))) =
      (Real.exp (-‖f‖^2/2) : ℂ) *
        inner ℂ (numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd x c))
          (Spatial.Bosons.weylUnitary g (numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd x e))) := by
  exact vacuumMode_weyl_pairing_split f g hfg _ _
    ((finiteSqueezedTrialMap_vacuum_complement b d hd x hx c).annihilation_eq_zero_of_orthogonal b _ f hf)
    ((finiteSqueezedTrialMap_vacuum_complement b d hd x hx e).annihilation_eq_zero_of_orthogonal b _ f hf)

end Spatial.Bosons

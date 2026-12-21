import ExcitationUpperBound.Trial.Gram.LeadingGramEstimate
import ExcitationUpperBound.Trial.Squeezing.FiniteSqueezedTrialLocalization
import ExcitationUpperBound.Fock.PhononTranslationBounds

/-!
# Physical leading Gram estimate for finite squeezed trial spaces

Every electron, phase, field, number-moment and Gaussian-localization input
is discharged for the actual finite squeezed coefficient map. The momentum
premise refers to the original maximal phonon momentum operator; supplying
the cutoff-mode momentum estimate completes this part of the application.
-/

noncomputable section
universe u

namespace Spatial

open Analysis Bosons
open scoped InnerProductSpace BigOperators

/-- A single Gaussian rate works uniformly over finite squeezing spaces.
The conclusion concerns the original physical projected vectors and
their off-diagonal norm pairings. -/
theorem finiteSqueezedLeadingFiberProjection_gram_estimate {J : Type*}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) {β T p : ℝ}
    (hβ : 0 < β) (hT : 0 ≤ T) (hp : 0 ≤ p) (hp1 : p < 1) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (M q : ℕ) (K : Type u)
      (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
      (hd1 : ∀ i, d i < 1), (∀ i, 0 ≤ d i) → (∀ i, β ≤ 1 - d i) → (∑ i, d i ≤ T) →
      (∀ i : Fin M, ∀ j : Fin 3, ⟪b (Sum.inl i), pekarDerivativeField [j]⟫_ℂ = 0) →
      ∀ (x : Fin q → (Fin M ⊕ K →₀ ℕ)),
      (∀ i, (finiteModeOccupationEquiv M K (x i)).2 = 0) →
      (∀ i, (x i).sum (fun _ k => k) ≤ m) →
      let Γ := fun v : Fin q → ℂ => numberDomainEmbedding (1/2) (by norm_num)
        (finiteSqueezedTrialMap b d hd1 x v)
      ∀ (v w : Fin q → ℂ) (α : ℝ), 0 < α → ∀ (P : Spatial.EuclideanSpace3),
      ‖P‖ ≤ Real.sqrt (2 * landauPekarMass) * α → ∀ (A : ℝ), 0 ≤ A →
      ∀ (hdom : ∀ j : Fin 3, Γ v ∈ (phononMomentum b₀ j).domain),
      (∑ j : Fin 3, ‖phononMomentum b₀ j ⟨Γ v, hdom j⟩‖) ≤ A * ‖Γ v‖ →
      ‖⟪pekarLeadingFiberProjection b₀ α P (Γ v), pekarLeadingFiberProjection b₀ α P (Γ w)⟫_ℂ -
        ((pekarGaussianNormalization / α ^ 3 : ℝ) : ℂ) * ⟪Γ v, Γ w⟫_ℂ‖ ≤
        pekarLeadingGramErrorBound c (finiteSqueezedTrialNumberHalfConstant β T m) A p α *
          (‖Γ v‖ * ‖Γ w‖) := by
  obtain ⟨c, hc, hglobal⟩ := finiteSqueezedTrialMap_translated_kernel_bound b₀ hβ hT m
  refine ⟨c, hc, ?_⟩
  intro M q K b d hd1 hd hgap htrace hb x hx hm
  dsimp only
  intro v w α hα P hP A hA hdom hmomentum
  apply pekarLeadingFiberProjection_gram_estimate b₀ b hb
    (finiteSqueezedTrialMap b d hd1 x v) (finiteSqueezedTrialMap b d hd1 x w)
    (finiteSqueezedTrialMap_vacuum_complement b d hd1 x hx v)
    (finiteSqueezedTrialMap_vacuum_complement b d hd1 x hx w)
    hα hc hA (finiteSqueezedTrialNumberHalfConstant_nonneg β T m) hp hp1 P hP
  · exact finiteSqueezedTrialMap_numberHalf_norm_le b d hd1 hβ hd hgap htrace x m hm w
  · intro y
    exact (fockTranslation_momentum_norm_sub_le b₀ _ hdom y).trans
      ((mul_le_mul_of_nonneg_right hmomentum (norm_nonneg y)).trans_eq (by ring))
  · intro y z
    exact hglobal M q K b d hd1 hd hgap htrace x hm v w α P y z

end Spatial

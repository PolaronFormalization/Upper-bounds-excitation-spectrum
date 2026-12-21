import ExcitationUpperBound.Trial.Squeezing.FiniteSqueezedCorrectedGram
import ExcitationUpperBound.Trial.Squeezing.FiniteSqueezedTrialBounds

/-! Unconditional Gram control for the actual selected Pekar trial spaces.
Every number, momentum, vacuum and cutoff hypothesis is discharged by
the concrete spectral selection. -/

noncomputable section
set_option maxHeartbeats 500000

namespace Spatial

open Analysis Bosons
open scoped InnerProductSpace BigOperators

namespace Analysis.PekarCutoffTrialSelection

variable {n : ℕ} {L ε η : ℝ} (a : PekarCutoffTrialSelection n L ε η)

/-- The selected physical coefficients, in the original strong number graph. -/
def numberTrialMap : (Fin (n+1) → ℂ) →ₗ[ℂ] PhononNumberGraph :=
  finiteSqueezedNumberTrialMap a.basis a.weight a.weight_lt_one a.occupation

/-- The actual corrected physical trial in the original Hamiltonian form domain. -/
def correctedTrialMap {I J : Type*} (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (α : ℝ) (P : Spatial.EuclideanSpace3)
    (R : ℝ) (hR : 0<R) (hL : 0<L) :=
  (correctedPekarTrialMap b₀ bF α P R hR L hL).comp a.numberTrialMap

end Analysis.PekarCutoffTrialSelection

/-- Uniform complete physical Gram estimate with no momentum or vacuum premises.
The constants are fixed before the ultraviolet cutoff and finite vacuum tail. -/
theorem pekarSelectedCorrectedTrial_gram_estimate {I J : Type*}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) {p : ℝ} (hp : 0≤p) (hp1 : p<1) :
    ∃ c₀ : ℝ, 0<c₀ ∧ ∃ c₁ : ℝ, 0<c₁ ∧ ∃ A : ℝ, 0≤A ∧
      ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0<L), 1≤L →
      ∀ (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η)
      (α : ℝ), 0<α → ∀ P : Spatial.EuclideanSpace3,
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      ∀ (R : ℝ) (hR : 0<R), 1≤R → ∀ v w : Fin (n+1) → ℂ,
      ‖⟪(a.correctedTrialMap b₀ bF α P R hR hL v).val,
        (a.correctedTrialMap b₀ bF α P R hR hL w).val⟫_ℂ -
        ((pekarGaussianNormalization/α^3 : ℝ):ℂ)*⟪a.physicalVector v,a.physicalVector w⟫_ℂ‖ ≤
      pekarCorrectedGramErrorBound c₀ c₁
        (finiteSqueezedTrialNumberHalfConstant pekarTrialSqueezingGap pekarResponseTraceBound
          (pekarTrialParticleBound n)) (A*Real.sqrt L) p
        (finiteSqueezingFieldDamping pekarTrialSqueezingGap pekarResponseTraceBound
          (pekarTrialParticleBound n)) α R * (‖a.physicalVector v‖*‖a.physicalVector w‖) := by
  obtain ⟨c₀,hc₀,c₁,hc₁,hgram⟩ := finiteSqueezedCorrectedTrial_gram_estimate (I := I)
    b₀ pekarTrialSqueezingGap_pos pekarResponseTraceBound_nonneg hp hp1 (pekarTrialParticleBound n)
  obtain ⟨A,hA,hmomentum⟩ := pekarFiniteSqueezedTrial_momentum_bound n
  refine ⟨c₀,hc₀,c₁,hc₁,A,hA,?_⟩
  intro bF L hL hL1 ε η a α hα P hP R hR hR1 v w
  exact hgram bF a.squeezedModes.card (n+1) a.Complement a.basis a.weight a.weight_lt_one
    a.weight_nonneg a.weight_gap a.weight_trace a.basis_derivative_orthogonal a.occupation
    a.occupation_vacuum a.occupation_number α hα P hP R hR hR1 L hL hL1
    (A*Real.sqrt L) (mul_nonneg hA (Real.sqrt_nonneg _))
    (a.physicalVector_mem_phononMomentum b₀) (hmomentum L hL1 ε η a b₀) v w

end Spatial

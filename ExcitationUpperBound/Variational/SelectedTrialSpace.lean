import ExcitationUpperBound.Trial.Gram.SelectedCorrectedGram
import ExcitationUpperBound.Variational.FiberMinMaxBounds

/-! Euclidean coefficients for the actual selected physical trial spaces.
The coefficient norm is the Hilbert ℓ² norm, identified exactly with the
original squeezed Fock norm before applying the physical projection. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical
set_option maxRecDepth 4000
set_option maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
namespace Spatial
open Analysis Bosons

abbrev PekarTrialCoefficientSpace (n : ℕ) := EuclideanSpace ℂ (Fin (n+1))

def pekarTrialCoefficientValues (n : ℕ) : PekarTrialCoefficientSpace n →ₗ[ℂ] (Fin (n+1) → ℂ) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n+1) => ℂ)).toLinearMap

@[simp] theorem pekarTrialCoefficientValues_apply (n : ℕ) (v : PekarTrialCoefficientSpace n)
    (k : Fin (n+1)) : pekarTrialCoefficientValues n v k=v k := rfl

theorem pekarTrialCoefficientSpace_finrank (n : ℕ) :
    Module.finrank ℂ (PekarTrialCoefficientSpace n)=n+1 := by simp [PekarTrialCoefficientSpace]

namespace Analysis.PekarCutoffTrialSelection
variable {n : ℕ} {L ε η : ℝ} (a : PekarCutoffTrialSelection n L ε η)

/-- Euclidean coefficient vectors map isometrically into the original
physical Fock space through the finite squeezed occupation construction. -/
def squeezedCoefficientIsometry : PekarTrialCoefficientSpace n →ₗᵢ[ℂ] Spatial.Bosons.BosonicFockSpace where
  toLinearMap := (numberDomainEmbedding (1/2) (by norm_num)).toLinearMap.comp
    (a.trialMap.comp (pekarTrialCoefficientValues n))
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖a.physicalVector (pekarTrialCoefficientValues n v)‖^2=‖v‖^2
    rw [a.physicalVector_norm_sq,EuclideanSpace.norm_sq_eq]
    rfl

@[simp] theorem squeezedCoefficientIsometry_apply (v : PekarTrialCoefficientSpace n) :
    a.squeezedCoefficientIsometry v=a.physicalVector (pekarTrialCoefficientValues n v) := rfl

/-- The concrete corrected trial map with the correct Hilbert coefficient norm. -/
def euclideanTrialMap {I J : Type*} (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (α : ℝ) (P : Spatial.EuclideanSpace3)
    (R : ℝ) (hR : 0<R) (hL : 0<L) :
    PekarTrialCoefficientSpace n →ₗ[ℂ] (jointMomentumNumber b₀).domain :=
  (a.correctedTrialMap b₀ bF α P R hR hL).comp (pekarTrialCoefficientValues n)

@[simp] theorem euclideanTrialMap_apply {I J : Type*} (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (α : ℝ) (P : Spatial.EuclideanSpace3)
    (R : ℝ) (hR : 0<R) (hL : 0<L) (v : PekarTrialCoefficientSpace n) :
    a.euclideanTrialMap b₀ bF α P R hR hL v=
      a.correctedTrialMap b₀ bF α P R hR hL (pekarTrialCoefficientValues n v) := rfl

end Analysis.PekarCutoffTrialSelection

/-- The physical polarized Gram bound on an actual Euclidean coefficient
space, with no coefficient-norm conversion left implicit. -/
theorem pekarSelectedEuclideanTrial_gram_estimate {I J : Type*}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) {p : ℝ} (hp : 0≤p) (hp1 : p<1) :
    ∃ c₀ : ℝ, 0<c₀ ∧ ∃ c₁ : ℝ, 0<c₁ ∧ ∃ A : ℝ, 0≤A ∧
      ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0<L), 1≤L →
      ∀ (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η)
      (α : ℝ), 0<α → ∀ P : Spatial.EuclideanSpace3,
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      ∀ (R : ℝ) (hR : 0<R), 1≤R → ∀ v w : PekarTrialCoefficientSpace n,
      ‖⟪(a.euclideanTrialMap b₀ bF α P R hR hL v).val,
        (a.euclideanTrialMap b₀ bF α P R hR hL w).val⟫_ℂ -
        ((pekarGaussianNormalization/α^3 : ℝ):ℂ)*⟪v,w⟫_ℂ‖ ≤
      pekarCorrectedGramErrorBound c₀ c₁
        (finiteSqueezedTrialNumberHalfConstant pekarTrialSqueezingGap pekarResponseTraceBound
          (pekarTrialParticleBound n)) (A*Real.sqrt L) p
        (finiteSqueezingFieldDamping pekarTrialSqueezingGap pekarResponseTraceBound
          (pekarTrialParticleBound n)) α R * ‖v‖*‖w‖ := by
  obtain ⟨c₀,hc₀,c₁,hc₁,A,hA,h⟩ := pekarSelectedCorrectedTrial_gram_estimate (I := I) b₀ n hp hp1
  refine ⟨c₀,hc₀,c₁,hc₁,A,hA,fun bF L hL hL1 ε η a α hα P hP R hR hR1 v w => ?_⟩
  have hh := h bF L hL hL1 ε η a α hα P hP R hR hR1
    (pekarTrialCoefficientValues n v) (pekarTrialCoefficientValues n w)
  change ‖⟪(a.euclideanTrialMap b₀ bF α P R hR hL v).val,
      (a.euclideanTrialMap b₀ bF α P R hR hL w).val⟫_ℂ-
      ((pekarGaussianNormalization/α^3 : ℝ):ℂ)*
        ⟪a.squeezedCoefficientIsometry v,a.squeezedCoefficientIsometry w⟫_ℂ‖≤
    _*(‖a.squeezedCoefficientIsometry v‖*‖a.squeezedCoefficientIsometry w‖) at hh
  rw [LinearIsometry.inner_map_map,LinearIsometry.norm_map,LinearIsometry.norm_map] at hh
  exact hh.trans_eq (by ring)

end Spatial

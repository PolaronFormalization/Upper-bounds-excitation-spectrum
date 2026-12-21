import ExcitationUpperBound.Trial.Correction.SelectedCorrectionFreezing

/-! The complete leading centered-electron correction kernel, specialized
to the actual selected squeezed vectors, with no vacuum or number premises. -/
noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial
open Analysis Bosons
variable {I J : Type*} [Countable I]

namespace Analysis.PekarCutoffTrialSelection
theorem trialMap_translation_vacuum {n : ℕ} {L ε η : ℝ}
    (a : PekarCutoffTrialSelection n L ε η) (v : Fin (n+1) → ℂ)
    (c : ℂ) (f : Spatial.Bosons.OneBoson) :
    ordinaryAnnihilationHalfMap (c • pekarComplexTranslationProjection f) (a.trialMap v)=0 := by
  apply (a.trialMap_vacuum v).annihilation_eq_zero_of_orthogonal a.basis (a.trialMap v)
  intro i
  rw [inner_smul_right,pekarComplexTranslationProjection_orthogonal_of_derivatives
    _ _ (a.basis_derivative_orthogonal i),mul_zero]
end Analysis.PekarCutoffTrialSelection

def pekarCorrectionLocalGaussianConstant (n : ℕ) : ℝ :=
  4*pekarCenteredElectronFormBound*(pekarCorrectionNumberBound (pekarTrialNumberDamping n))^2

def pekarCorrectionResponseCoefficientBound (n : ℕ) : ℝ :=
  pekarCorrectionElectronCoefficientConstant*
    (finiteSqueezedTrialNumberHalfConstant pekarTrialSqueezingGap pekarResponseTraceBound
      (pekarTrialParticleBound n))^2

theorem pekarCorrectionLocalGaussianConstant_nonneg (n : ℕ) :
    0≤pekarCorrectionLocalGaussianConstant n := by
  unfold pekarCorrectionLocalGaussianConstant
  positivity [pekarCenteredElectronFormBound_nonneg]

theorem pekarCorrectionResponseCoefficientBound_nonneg (n : ℕ) :
    0≤pekarCorrectionResponseCoefficientBound n := by
  unfold pekarCorrectionResponseCoefficientBound
  positivity [pekarCorrectionElectronCoefficientConstant_nonneg]

def pekarCorrectionResponseGaussian (α L : ℝ) (Γ : PhononNumberGraph) (y : Spatial.EuclideanSpace3) : ℝ :=
  Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)*
    ((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis L)
      (pekarCutoffResponseWeight L) (numberGraphToFormGraph Γ))

theorem pekarSelectedCorrectionWeyl_response_error
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (n : ℕ)
    (L : ℝ) (hL : 0<L) (hL1 : 1≤L) (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η)
    (v : Fin (n+1) → ℂ) (R : ℝ) (hR : 0<R) (hR1 : 1≤R)
    {α : ℝ} (hα : 0<α) (P y : Spatial.EuclideanSpace3)
    (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α) (hy : ‖y‖≤pekarTranslationVacuumRadius) :
    ‖pekarCorrectionElectronWeylCoefficient bF R hR L hL (a.numberTrialMap v) α P y-
      (pekarCorrectionResponseGaussian α L (a.numberTrialMap v) y:ℂ)‖≤
    (pekarCorrectionLocalGaussianConstant n*pekarLocalWeylErrorPolynomial α y*
        Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)+
      pekarCorrectionResponseCoefficientBound n*Real.sqrt L*(R⁻¹+‖y‖)*
        Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2))*‖a.physicalVector v‖^2 := by
  let r := pekarTrialNumberDamping n
  have hr0 : 0<r := pekarTrialNumberDamping_pos n
  have hr1 : r<1 := pekarTrialNumberDamping_lt_one n
  obtain ⟨z,hz,hn⟩ := a.physicalVector_damping_preimage v
  have hΓ : numberDomainEmbedding 1 zero_le_one (a.numberTrialMap v)=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) z := by
    rw [a.numberTrialMap_embedding]
    exact hz
  have hform : numberGraphToFormGraph (a.numberTrialMap v)=a.trialMap v :=
    finiteSqueezedNumberTrialMap_form a.basis a.weight a.weight_lt_one a.occupation v
  have hΓvac : ordinaryAnnihilationHalfMap
      ((α:ℂ) • pekarComplexTranslationProjection (pekarRelativeField α P y))
      (numberGraphToFormGraph (a.numberTrialMap v))=0 := by
    rw [hform]
    exact a.trialMap_translation_vacuum v _ _
  have h := pekarCorrectionElectronWeylCoefficient_response_error bF R hR hR1 L hL hL1
    r hr0 hr1 z (a.numberTrialMap v) hΓ hα P y hP hy hΓvac
  have hn2 : ‖z‖^2≤4*‖a.physicalVector v‖^2 := by nlinarith [norm_nonneg z,norm_nonneg (a.physicalVector v)]
  let N := finiteSqueezedTrialNumberHalfConstant pekarTrialSqueezingGap pekarResponseTraceBound
    (pekarTrialParticleBound n)
  have hhalf : ‖numberGraphToFormGraph (a.numberTrialMap v)‖^2≤N^2*‖a.physicalVector v‖^2 := by
    rw [hform,← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr
      (a.trialMap_numberHalf_norm_le v)
  unfold pekarCorrectionResponseGaussian
  rw [Complex.ofReal_mul]
  apply h.trans
  have h1 := mul_le_mul_of_nonneg_left hn2
    (show 0≤pekarCenteredElectronFormBound*(pekarCorrectionNumberBound r)^2*
      pekarLocalWeylErrorPolynomial α y*Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2) by
      positivity [pekarCenteredElectronFormBound_nonneg,pekarLocalWeylErrorPolynomial_nonneg hα.le y])
  have h2 := mul_le_mul_of_nonneg_left hhalf
    (show 0≤Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)*
      pekarCorrectionElectronCoefficientConstant*Real.sqrt L*(R⁻¹+‖y‖) by
      positivity [pekarCorrectionElectronCoefficientConstant_nonneg])
  calc
    _ = (pekarCenteredElectronFormBound*(pekarCorrectionNumberBound r)^2*
        pekarLocalWeylErrorPolynomial α y*Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2))*‖z‖^2+
      (Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)*pekarCorrectionElectronCoefficientConstant*
        Real.sqrt L*(R⁻¹+‖y‖))*‖numberGraphToFormGraph (a.numberTrialMap v)‖^2 := by ring
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by dsimp only [pekarCorrectionLocalGaussianConstant,pekarCorrectionResponseCoefficientBound,r,N]; ring

theorem pekarSelectedCorrectionElectron_response_error
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n r : ℕ) (hr : 0<r)
    {q : ℝ} (hq : 0≤q) (hq1 : q≤1) :
    ∃ c : ℝ,0<c ∧ ∃ C : ℝ,0≤C ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (L : ℝ) (hL : 0<L),1≤L → ∀ (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η)
      (v : Fin (n+1) → ℂ) (R : ℝ) (hR : 0<R),1≤R →
      ∀ (α : ℝ),0<α → ∀ P y : Spatial.EuclideanSpace3,
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α → ‖y‖≤pekarTranslationVacuumRadius →
      ‖pekarCorrectionElectronCoefficient b bF R hR L hL (a.numberTrialMap v) α P y-
        (pekarCorrectionResponseGaussian α L (a.numberTrialMap v) y:ℂ)‖≤
      (pekarCenteredElectronFormBound*
        pekarWeylFreezingBound c C (pekarSelectedCorrectionGaussianConstant n)
          (1-(1/2:ℝ)/(r:ℝ)) q L α P y+
        pekarCorrectionLocalGaussianConstant n*pekarLocalWeylErrorPolynomial α y*
          Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)+
        pekarCorrectionResponseCoefficientBound n*Real.sqrt L*(R⁻¹+‖y‖)*
          Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2))*‖a.physicalVector v‖^2 := by
  obtain ⟨c,hc,C,hC,h⟩ := pekarSelectedCorrectionElectron_freezing (I := I) b n r hr hq hq1
  refine ⟨c,hc,C,hC,?_⟩
  intro bF L hL hL1 ε η a v R hR hR1 α hα P y hP hy
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (pekarCorrectionElectronWeylCoefficient bF R hR L hL (a.numberTrialMap v) α P y) _).trans
      ((add_le_add (h bF L hL hL1 ε η a v R hR hR1 α hα P y)
        (pekarSelectedCorrectionWeyl_response_error bF n L hL hL1 ε η a v R hR hR1 hα P y hP hy)).trans_eq (by ring))

end Spatial

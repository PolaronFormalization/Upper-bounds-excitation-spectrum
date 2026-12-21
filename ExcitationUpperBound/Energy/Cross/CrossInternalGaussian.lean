import ExcitationUpperBound.Energy.Cross.CrossFieldFreezing
import ExcitationUpperBound.Energy.Cross.CrossInternalCoefficient
import ExcitationUpperBound.Trial.FrozenEnergyScale

/-! Local Gaussian comparison of the genuine internal mixed field kernel.
Only the exact translation-vacuum directions are used. -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Spatial
open Analysis Bosons
variable {I : Type*} [Countable I]

def pekarCrossInternalGaussianConstant (n : ℕ) : ℝ :=
  2*Real.sqrt pekarResponseTraceBound*
    finiteSqueezedTrialNumberHalfConstant pekarTrialSqueezingGap pekarResponseTraceBound
      (pekarTrialParticleBound n)*
    ((pekarTrialNumberDamping n+(pekarTrialNumberDamping n)⁻¹)*
      pekarLocalizedSquareRootFieldConstant pekarComplexInternalProjection*
      (numberDampingHalfConstant (pekarTrialNumberDamping n))^2)

theorem pekarCrossInternalGaussianConstant_nonneg (n : ℕ) :
    0≤pekarCrossInternalGaussianConstant n := by
  unfold pekarCrossInternalGaussianConstant
  have hN : 0≤finiteSqueezedTrialNumberHalfConstant pekarTrialSqueezingGap pekarResponseTraceBound
      (pekarTrialParticleBound n) := Real.sqrt_nonneg _
  positivity [pekarTrialNumberDamping_pos n,
    pekarLocalizedSquareRootFieldConstant_nonneg pekarComplexInternalProjection]

theorem pekarSelectedCrossInternal_gaussian_error
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (n : ℕ)
    (L : ℝ) (hL : 0<L) (hL1 : 1≤L) (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η)
    (v : Fin (n+1) → ℂ) (R : ℝ) (hR : 0<R) (hR1 : 1≤R)
    (M : ℝ) (hM : 0<M) (hM1 : 1≤M) {α : ℝ} (hα : 0<α)
    (P y : Spatial.EuclideanSpace3) (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α)
    (hy : ‖y‖≤pekarTranslationVacuumRadius) :
    ‖pekarFrozenCrossFieldKernel bF pekarComplexInternalProjection α P R hR L hL M hM
      (a.numberTrialMap v) y-
      (Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2):ℂ)*
        pekarCrossInternalCoefficient bF R hR L hL M hM (a.numberTrialMap v) y‖≤
      pekarCrossInternalGaussianConstant n*pekarLocalWeylErrorPolynomial α y*
        Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)*‖a.physicalVector v‖^2 := by
  let Γ := a.numberTrialMap v
  let r := pekarTrialNumberDamping n
  have hr0 : 0<r := pekarTrialNumberDamping_pos n
  have hr1 : r<1 := pekarTrialNumberDamping_lt_one n
  let f := (α:ℂ) • pekarComplexTranslationProjection (pekarRelativeField α P (-y))
  have hform : numberGraphToFormGraph Γ=a.trialMap v :=
    finiteSqueezedNumberTrialMap_form a.basis a.weight a.weight_lt_one a.occupation v
  have hvac : ordinaryAnnihilationHalfMap f (numberGraphToFormGraph Γ)=0 := by
    rw [hform]
    apply (a.trialMap_vacuum v).annihilation_eq_zero_of_orthogonal a.basis (a.trialMap v) f
    intro i
    rw [show f=(α:ℂ) • pekarComplexTranslationProjection (pekarRelativeField α P (-y)) from rfl,
      inner_smul_right,pekarComplexTranslationProjection_orthogonal_of_derivatives _ _
        (a.basis_derivative_orthogonal i),mul_zero]
  have hf : pekarComplexInternalProjection f=0 :=
    pekarComplexInternalProjection_translation_direction (α:ℂ) _
  let U := pekarSquareRootResponseSection bF L hL Γ
  let V := pekarLocalizedSquareRootFieldSection bF pekarComplexInternalProjection R hR (-y) 0 M hM Γ
  have hU := pekarSquareRootResponseSection_vacuum_ae bF L hL f hf Γ hvac
  have hV := pekarLocalizedSquareRootInternalSection_vacuum_ae bF R hR (-y) 0 M hM f hf Γ hvac
  have hg := pekarElectronWeyl_local_gaussian_error U V hα P (-y) hP (by simpa using hy) hU hV
  dsimp only at hg
  rw [pekarSquareRootResponseSection_ambient,pekarLocalizedSquareRootFieldSection_ambient] at hg
  simp only [pekarLocalWeylErrorPolynomial,norm_neg] at hg
  have hconj :
      ‖pekarFrozenCrossFieldKernel bF pekarComplexInternalProjection α P R hR L hL M hM Γ y-
        (Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2):ℂ)*
          pekarCrossInternalCoefficient bF R hR L hL M hM Γ y‖=
      ‖electronUnitaryPairing (Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P (-y)))
        (pekarSquareRootResponse bF L hL Γ)
        (pekarLocalizedSquareRootField bF pekarComplexInternalProjection R hR (-y) 0 M hM
          (numberGraphToFormGraph Γ))-
        (Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2):ℂ)*
          ⟪pekarSquareRootResponse bF L hL Γ,
            pekarLocalizedSquareRootField bF pekarComplexInternalProjection R hR (-y) 0 M hM
              (numberGraphToFormGraph Γ)⟫_ℂ‖ := by
    rw [← Complex.norm_conj]
    simp only [map_sub,map_mul,Complex.conj_ofReal,
      pekarFrozenCrossFieldKernel,pekarCrossInternalCoefficient,
      starRingEnd_self_apply,inner_conj_symm]
  rw [hconj]
  obtain ⟨z,hz,hnz⟩ := a.physicalVector_damping_preimage v
  have hΓ : numberDomainEmbedding 1 zero_le_one Γ=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) z := by
    rw [a.numberTrialMap_embedding]
    exact hz
  have hnU : ‖pekarSquareRootResponse bF L hL Γ‖≤
      Real.sqrt pekarResponseTraceBound*
        (finiteSqueezedTrialNumberHalfConstant pekarTrialSqueezingGap pekarResponseTraceBound
          (pekarTrialParticleBound n)*‖a.physicalVector v‖) :=
    (pekarSquareRootResponse_norm bF L hL Γ).trans
      (mul_le_mul_of_nonneg_left (by rw [hform]; exact a.trialMap_numberHalf_norm_le v)
        (Real.sqrt_nonneg pekarResponseTraceBound))
  have hnV := (pekarLocalizedSquareRootFieldSection_norm bF pekarComplexInternalProjection
    R hR hR1 (-y) 0 M hM hM1 r hr0 hr1 z Γ hΓ).trans
    (mul_le_mul_of_nonneg_left hnz (by
      positivity [pekarLocalizedSquareRootFieldConstant_nonneg pekarComplexInternalProjection]))
  apply hg.trans
  have hQ : 0≤pekarLocalWeylErrorPolynomial α y := pekarLocalWeylErrorPolynomial_nonneg hα.le y
  have hN : 0≤finiteSqueezedTrialNumberHalfConstant pekarTrialSqueezingGap pekarResponseTraceBound
      (pekarTrialParticleBound n) := Real.sqrt_nonneg _
  have h := mul_le_mul (mul_le_mul_of_nonneg_left hnU
      (mul_nonneg hQ (Real.exp_pos (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)).le)) hnV (norm_nonneg V)
      (by positivity)
  convert h using 1 <;> dsimp only [pekarLocalWeylErrorPolynomial,
    pekarCrossInternalGaussianConstant,r,V] <;> ring

end Spatial

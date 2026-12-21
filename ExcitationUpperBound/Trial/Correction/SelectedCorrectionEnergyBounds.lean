import ExcitationUpperBound.Trial.Correction.SelectedCorrectionFreezing
import ExcitationUpperBound.Energy.Correction.CorrectionShiftedFieldKernel

/-! Uniform global Gaussian bounds for all three original correction
energy terms on the actual selected squeezed trial spaces. -/
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial
open Analysis Bosons
variable {I J : Type*} [Countable I]
local notation "cv" => dilationAmplitude (2*Real.pi)
local notation "Vψ" => pekarPotentialCLM pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy

def pekarCorrectionNumberDamping (n : ℕ) : ℝ := Real.sqrt (pekarTrialNumberDamping n)

theorem pekarCorrectionNumberDamping_pos (n : ℕ) : 0<pekarCorrectionNumberDamping n :=
  Real.sqrt_pos.mpr (pekarTrialNumberDamping_pos n)

theorem pekarCorrectionNumberDamping_lt_one (n : ℕ) : pekarCorrectionNumberDamping n<1 := by
  exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa only [one_pow] using pekarTrialNumberDamping_lt_one n)

theorem pekarCorrectionNumberDamping_square (n : ℕ) :
    pekarCorrectionNumberDamping n*pekarCorrectionNumberDamping n=pekarTrialNumberDamping n :=
  Real.mul_self_sqrt (pekarTrialNumberDamping_pos n).le

theorem pekarSelectedCorrection_damping_preimage {n : ℕ} {L ε η : ℝ}
    (a : PekarCutoffTrialSelection n L ε η) (v : Fin (n+1) → ℂ) :
    let r := pekarCorrectionNumberDamping n
    ∃ z : Spatial.Bosons.BosonicFockSpace,numberDomainEmbedding 1 zero_le_one (a.numberTrialMap v)=
      numberDamping ((r*r)*(r*r)) (by
        rw [pekarCorrectionNumberDamping_square,abs_mul,abs_of_pos (pekarTrialNumberDamping_pos n)]
        nlinarith [pekarTrialNumberDamping_pos n,pekarTrialNumberDamping_lt_one n]) z ∧
      ‖z‖≤2*‖a.physicalVector v‖ := by
  dsimp only
  obtain ⟨z,hz,hn⟩ := a.physicalVector_damping_preimage v
  refine ⟨z,?_,hn⟩
  rw [a.numberTrialMap_embedding]
  simpa only [pekarCorrectionNumberDamping_square] using hz

def pekarDressedFieldUniformBound : ℝ := ‖pekarChosenField‖+1

theorem pekarDressedFieldUniformBound_nonneg : 0≤pekarDressedFieldUniformBound := by
  unfold pekarDressedFieldUniformBound
  positivity

theorem momentumDressedPekarField_uniform_norm {α : ℝ} (hα : 1≤α) (P : Spatial.EuclideanSpace3)
    (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α) :
    ‖momentumDressedPekarField α P‖≤pekarDressedFieldUniformBound := by
  have hα0 : 0<α := by linarith
  have hmass : 0≤2*landauPekarMass := by positivity [landauPekarMass_pos]
  have hP2 : ‖P‖^2≤2*landauPekarMass*α^2 := by
    have h := (sq_le_sq₀ (norm_nonneg P)
      (mul_nonneg (Real.sqrt_nonneg _) hα0.le)).mpr hP
    simpa only [mul_pow,Real.sq_sqrt hmass] using h
  have hden : 0<2*α^4*landauPekarMass := by positivity [landauPekarMass_pos]
  have hα2 : α^2≤α^4 := by
    have h1 : 1≤α^2 := one_le_pow₀ hα
    nlinarith [sq_nonneg (α^2-1)]
  have hratio : ‖P‖^2/(2*α^4*landauPekarMass)≤1 := by
    apply (div_le_one hden).mpr
    have hh := mul_le_mul_of_nonneg_left hα2 hmass
    nlinarith only [hP2,hh]
  have hn := momentumDressedPekarField_norm_sq α hα0.ne' P
  unfold pekarDressedFieldUniformBound
  nlinarith [norm_nonneg (momentumDressedPekarField α P),norm_nonneg pekarChosenField]

def pekarSelectedCorrectionNumberConstant (n : ℕ) : ℝ :=
  4*numberDampingHalfConstant (pekarCorrectionNumberDamping n)*
    (pekarCorrectionDampingBound (pekarTrialNumberDamping n))^2

def pekarSelectedCorrectionFieldConstant (n : ℕ) : ℝ :=
  4*(electronSingularGaussianConstant (pekarCorrectionNumberDamping n) (-cv)+
    numberDampedFieldConstant (pekarCorrectionNumberDamping n)*pekarDressedFieldUniformBound)*
    (pekarCorrectionDampingBound (pekarTrialNumberDamping n))^2

theorem pekarSelectedCorrectionNumberConstant_nonneg (n : ℕ) :
    0≤pekarSelectedCorrectionNumberConstant n := by
  unfold pekarSelectedCorrectionNumberConstant
  positivity [numberDampingHalfConstant_nonneg (pekarCorrectionNumberDamping n)]

theorem pekarSelectedCorrectionFieldConstant_nonneg (n : ℕ) :
    0≤pekarSelectedCorrectionFieldConstant n := by
  unfold pekarSelectedCorrectionFieldConstant
  positivity [electronSingularGaussianConstant_nonneg (pekarCorrectionNumberDamping_pos n).le (-cv),
    numberDampedFieldConstant_nonneg (pekarCorrectionNumberDamping_pos n).le,
    pekarDressedFieldUniformBound_nonneg]

theorem pekarSelectedCorrectionNumber_gaussian_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ c : ℝ,0<c ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (L : ℝ) (hL : 0<L),1≤L → ∀ (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η)
      (v : Fin (n+1) → ℂ) (R : ℝ) (hR : 0<R),1≤R →
      ∀ (α : ℝ) (P y : Spatial.EuclideanSpace3),
      ‖pekarCorrectionNumberCoefficient b bF R hR L hL (a.numberTrialMap v) α P y‖≤
        pekarSelectedCorrectionNumberConstant n*Real.exp (-c*α^2*min (‖y‖^2) 1)*‖a.physicalVector v‖^2 := by
  let r := pekarCorrectionNumberDamping n
  obtain ⟨c,hc,h⟩ := pekarCorrectionNumberCoefficient_gaussian_bound (I := I) b r
    (pekarCorrectionNumberDamping_pos n) (pekarCorrectionNumberDamping_lt_one n)
  refine ⟨c,hc,?_⟩
  intro bF L hL hL1 ε η a v R hR hR1 α P y
  obtain ⟨z,hz,hn⟩ := pekarSelectedCorrection_damping_preimage a v
  have hb := h bF R hR hR1 L hL hL1 z (a.numberTrialMap v) hz α P y
  have hn2 : ‖z‖^2≤4*‖a.physicalVector v‖^2 := by nlinarith [norm_nonneg z,norm_nonneg (a.physicalVector v)]
  exact hb.trans ((mul_le_mul_of_nonneg_left hn2
    (show 0≤numberDampingHalfConstant r*(pekarCorrectionDampingBound (r*r))^2*
      Real.exp (-c*α^2*min (‖y‖^2) 1) by positivity [numberDampingHalfConstant_nonneg r])).trans_eq
      (by dsimp only [r]; rw [pekarCorrectionNumberDamping_square];
          unfold pekarSelectedCorrectionNumberConstant; ring))

theorem pekarSelectedCorrectionField_gaussian_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ c : ℝ,0<c ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (L : ℝ) (hL : 0<L),1≤L → ∀ (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η)
      (v : Fin (n+1) → ℂ) (R : ℝ) (hR : 0<R),1≤R →
      ∀ (α : ℝ) (hα : 1≤α) (P y : Spatial.EuclideanSpace3),
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      ‖pekarCorrectionShiftedFieldCoefficient b bF R hR L hL (a.numberTrialMap v) α hα P y
        (momentumDressedPekarField α P)‖≤
        α⁻¹*pekarSelectedCorrectionFieldConstant n*
          Real.exp (-c*α^2*min (‖y‖^2) 1)*‖a.physicalVector v‖^2 := by
  let r := pekarCorrectionNumberDamping n
  obtain ⟨c,hc,h⟩ := pekarCorrectionShiftedFieldCoefficient_gaussian_bound (I := I) b r
    (pekarCorrectionNumberDamping_pos n) (pekarCorrectionNumberDamping_lt_one n)
  refine ⟨c,hc,?_⟩
  intro bF L hL hL1 ε η a v R hR hR1 α hα P y hP
  obtain ⟨z,hz,hn⟩ := pekarSelectedCorrection_damping_preimage a v
  have hb := h bF R hR hR1 L hL hL1 z (a.numberTrialMap v) hz α hα P y (momentumDressedPekarField α P)
  have hn2 : ‖z‖^2≤4*‖a.physicalVector v‖^2 := by nlinarith [norm_nonneg z,norm_nonneg (a.physicalVector v)]
  have hα0 : 0≤α := by linarith
  apply hb.trans
  calc
    _ ≤ α⁻¹*(electronSingularGaussianConstant r (-cv)+numberDampedFieldConstant r*pekarDressedFieldUniformBound)*
        (pekarCorrectionDampingBound (r*r))^2*Real.exp (-c*α^2*min (‖y‖^2) 1)*(4*‖a.physicalVector v‖^2) := by
      gcongr
      all_goals first
        | positivity [electronSingularGaussianConstant_nonneg (pekarCorrectionNumberDamping_pos n).le (-cv),
            numberDampedFieldConstant_nonneg (pekarCorrectionNumberDamping_pos n).le,
            pekarDressedFieldUniformBound_nonneg]
        | exact hn2
        | exact momentumDressedPekarField_uniform_norm hα P hP
    _ = _ := by dsimp only [r]; rw [pekarCorrectionNumberDamping_square]
                unfold pekarSelectedCorrectionFieldConstant; ring

theorem pekarSelectedCorrectionElectron_gaussian_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ c : ℝ,0<c ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (L : ℝ) (hL : 0<L),1≤L → ∀ (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η)
      (v : Fin (n+1) → ℂ) (R : ℝ) (hR : 0<R),1≤R →
      ∀ (α : ℝ) (P y : Spatial.EuclideanSpace3),
      ‖pekarCorrectionElectronCoefficient b bF R hR L hL (a.numberTrialMap v) α P y‖≤
        pekarCenteredElectronFormBound*pekarSelectedCorrectionGaussianConstant n*
          Real.exp (-c*α^2*min (‖y‖^2) 1)*‖a.physicalVector v‖^2 := by
  obtain ⟨c,hc,h⟩ := pekarSelectedCorrection_component_gaussian_bound (I := I) b n
  refine ⟨c,hc,?_⟩
  intro bF L hL hL1 ε η a v R hR hR1 α P y
  let G := pekarCorrectionPhysicalSobolev bF R hR L hL (a.numberTrialMap v)
  let H := pekarSelectedCorrectionGaussianConstant n*Real.exp (-c*α^2*min (‖y‖^2) 1)*‖a.physicalVector v‖^2
  have hH : 0≤H := by dsimp only [H]; positivity [pekarSelectedCorrectionGaussianConstant_nonneg n]
  have hp (A : OnePhonon →L[ℂ] OnePhonon) (β γ : SobolevMultiIndex 1) :
      ‖pekarPhysicalElectronPairing b α P y (electronOperatorAmplification bF A (G.val β))
        (electronTranslationL2 y (G.val γ))‖≤‖A‖*H := by
    rw [pekarPhysicalElectronPairing_formula,norm_mul,pekarRelativePhase_scalar_norm,one_mul]
    exact (h bF A L hL hL1 ε η a v R hR hR1 β γ α P y (-y) y).trans_eq
      (by dsimp only [H]; ring)
  have hf := pekarElectronFrameCoefficient_error_bound bF
    (relativeFiberTranslation b P (pekarCoherentDisplacement α P) y) G
    (electronSobolevTranslation bF y G) 0 (H := H) ?_ ?_
  · simp only [zero_mul,sub_zero] at hf
    exact hf.trans_eq (by dsimp only [H]; ring)
  · intro β
    simp only [zero_mul,sub_zero,electronSobolevTranslation_component]
    have hb := hp (ContinuousLinearMap.id ℂ OnePhonon) β β
    simp only [electronOperatorAmplification_id] at hb
    exact hb.trans (mul_le_of_le_one_left hH ContinuousLinearMap.norm_id_le)
  · simp only [zero_mul,sub_zero,electronSobolevTranslation_component]
    exact hp Vψ _ _

end Spatial

import ExcitationUpperBound.Trial.SelectedNumberLocalization
import ExcitationUpperBound.Trial.Squeezing.FiniteSqueezedTranslation
import ExcitationUpperBound.Trial.EnergyCoefficientBounds
import ExcitationUpperBound.Fock.FieldSmearingTranslation

/-! Actual translation errors after number and field insertions on the
selected trial spaces. Only a small Hölder loss is used; every domain and
moment estimate comes from the physical finite squeezed construction. -/

noncomputable section
set_option maxHeartbeats 500000

namespace Spatial

open Analysis Bosons
open scoped BigOperators

theorem local_radial_le_scaled_rpow {L r p : ℝ} (hL : 1≤L) (hr : 0≤r) (hr1 : r≤1)
    (hp : 0≤p) (hp1 : p≤1) : r≤(Real.sqrt L*r)^p := by
  have hs : 1≤Real.sqrt L := by
    have h := Real.sqrt_le_sqrt hL
    simpa only [Real.sqrt_one] using h
  exact (Real.self_le_rpow_of_le_one hr hr1 hp1).trans
    (Real.rpow_le_rpow hr (by nlinarith) hp)

theorem trialTranslationExponent_nonneg (r : ℕ) (hr : 0<r) :
    0≤1-(1:ℝ)/(r:ℝ) ∧ 0≤1-(1/2:ℝ)/(r:ℝ) := by
  have hr1 : (1:ℝ)≤(r:ℝ) := by exact_mod_cast hr
  have h1 : (1:ℝ)/(r:ℝ)≤1 := (div_le_one (by positivity)).mpr hr1
  have hh : (1/2:ℝ)/(r:ℝ)≤1 := (div_le_one (by positivity)).mpr (by linarith)
  constructor <;> linarith

theorem numberDomainNumber_norm_le_twice (u : PhononNumberGraph) :
    ‖numberDomainNumber u‖≤2*‖u‖ := by
  rw [numberDomainNumber_eq_coordinates_sub]
  exact ((norm_sub_le _ _).trans (add_le_add (by rw [LinearIsometryEquiv.norm_map])
    (numberDomainEmbedding_norm 1 zero_le_one u))).trans_eq (by ring)

/-- The actual number action has the required almost-Lipschitz orbit. -/
theorem pekarSelectedTrial_number_translation_bound (n r : ℕ) (hr : 0<r) :
    ∃ C : ℝ, 0≤C ∧ ∀ L : ℝ, 1≤L → ∀ (ε η : ℝ)
      (a : PekarCutoffTrialSelection n L ε η) {J : Type*} (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
      (v : Fin (n+1) → ℂ) (y : Spatial.EuclideanSpace3),
      ‖fockTranslation b₀ y (numberDomainNumber (a.numberTrialMap v))-
        numberDomainNumber (a.numberTrialMap v)‖≤
      C*(Real.sqrt L*‖y‖)^(1-(1:ℝ)/(r:ℝ))*‖a.physicalVector v‖ := by
  obtain ⟨C,hC,h⟩ := pekarFiniteSqueezedTrial_translation_numberGraph_bound n r hr
  refine ⟨2*C,mul_nonneg (by norm_num) hC,?_⟩
  intro L hL ε η a J b₀ v y
  have he : fockTranslation b₀ y (numberDomainNumber (a.numberTrialMap v))-
      numberDomainNumber (a.numberTrialMap v) = numberDomainNumber
        (secondQuantizationNumberOperatorGraph b₀ (oneBosonTranslation y) (a.numberTrialMap v)-a.numberTrialMap v) := by
    rw [map_sub,secondQuantizationNumberOperatorGraph_number]
    rfl
  rw [he]
  exact (numberDomainNumber_norm_le_twice _).trans
    ((mul_le_mul_of_nonneg_left (h L hL ε η a b₀ v y) (by norm_num)).trans_eq (by ring))

/-- Translation of Φ(l_y)Γ retains one full power of |y|. -/
theorem pekarSelectedTrial_contractedField_translation_bound (n r : ℕ) (hr : 0<r) :
    ∃ C : ℝ, 0≤C ∧ ∀ L : ℝ, 1≤L → ∀ (ε η : ℝ)
      (a : PekarCutoffTrialSelection n L ε η) {J : Type*} (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
      (v : Fin (n+1) → ℂ) (y : Spatial.EuclideanSpace3), ‖y‖≤1 →
      ‖fockTranslation b₀ y (ordinaryFieldHalfMap (pekarContractedField y) (a.trialMap v))-
        ordinaryFieldHalfMap (pekarContractedField y) (a.trialMap v)‖≤
      C*‖y‖*(Real.sqrt L*‖y‖)^(1-(1/2:ℝ)/(r:ℝ))*‖a.physicalVector v‖ := by
  obtain ⟨D,hD,htrans⟩ := pekarFiniteSqueezedTrial_translation_numberHalf_bound n r hr
  let B := finiteSqueezedTrialNumberHalfConstant pekarTrialSqueezingGap pekarResponseTraceBound
    (pekarTrialParticleBound n)
  have hB : 0≤B := finiteSqueezedTrialNumberHalfConstant_nonneg _ _ _
  refine ⟨2*pekarContractedFieldLocalConstant*D+2*pekarContractedFieldTranslationConstant*B,
    by positivity [pekarContractedFieldLocalConstant_nonneg,pekarContractedFieldTranslationConstant_nonneg],?_⟩
  intro L hL ε η a J b₀ v y hy
  let t := (Real.sqrt L*‖y‖)^(1-(1/2:ℝ)/(r:ℝ))
  have ht : 0≤t := Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) _
  have hyr : ‖y‖≤t := local_radial_le_scaled_rpow hL (norm_nonneg _) hy
    (trialTranslationExponent_nonneg r hr).2 (sub_le_self _ (by positivity))
  have hsmear : ‖oneBosonTranslation y (pekarContractedField y)-pekarContractedField y‖≤
      pekarContractedFieldTranslationConstant*‖y‖^2 := pekarContractedField_translation_norm y
  have h := ordinaryFieldHalfMap_translation_norm b₀ y (pekarContractedField y) (a.trialMap v)
  apply h.trans
  have h1 := mul_le_mul
    (mul_le_mul_of_nonneg_left (pekarContractedField_local_norm y hy) (by norm_num : (0:ℝ)≤2))
    (htrans L hL ε η a b₀ v y) (norm_nonneg _)
    (mul_nonneg (by norm_num) (mul_nonneg pekarContractedFieldLocalConstant_nonneg (norm_nonneg y)))
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hsmear (by norm_num : (0:ℝ)≤2))
    (a.trialMap_numberHalf_norm_le v) (norm_nonneg _) (by positivity [pekarContractedFieldTranslationConstant_nonneg])
  have h3 := mul_le_mul_of_nonneg_left hyr
    (show 0≤2*pekarContractedFieldTranslationConstant*B*‖y‖*‖a.physicalVector v‖ by
      positivity [pekarContractedFieldTranslationConstant_nonneg])
  change _≤_*‖y‖*t*‖a.physicalVector v‖
  change _≤(2*(pekarContractedFieldLocalConstant*‖y‖))*(D*t*‖a.physicalVector v‖) at h1
  change _≤(2*(pekarContractedFieldTranslationConstant*‖y‖^2))*(B*‖a.physicalVector v‖) at h2
  nlinarith only [h1,h2,h3]

/-- The imaginary field insertion gains α⁻¹ uniformly in the physical momentum ball. -/
theorem pekarSelectedTrial_imaginaryField_translation_bound (n r : ℕ) (hr : 0<r) :
    ∃ C : ℝ, 0≤C ∧ ∀ L : ℝ, 1≤L → ∀ (ε η : ℝ)
      (a : PekarCutoffTrialSelection n L ε η) {J : Type*} (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
      (v : Fin (n+1) → ℂ) (α : ℝ), 0<α → ∀ P y : Spatial.EuclideanSpace3,
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α → ‖y‖≤1 →
      let f := Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y)
      ‖fockTranslation b₀ y (ordinaryFieldHalfMap f (a.trialMap v))-
        ordinaryFieldHalfMap f (a.trialMap v)‖≤
      C*α⁻¹*(Real.sqrt L*‖y‖)^(1-(1/2:ℝ)/(r:ℝ))*‖a.physicalVector v‖ := by
  obtain ⟨D,hD,htrans⟩ := pekarFiniteSqueezedTrial_translation_numberHalf_bound n r hr
  let B := finiteSqueezedTrialNumberHalfConstant pekarTrialSqueezingGap pekarResponseTraceBound
    (pekarTrialParticleBound n)
  have hB : 0≤B := finiteSqueezedTrialNumberHalfConstant_nonneg _ _ _
  refine ⟨2*D+2*pekarMomentumTranslationNormConstant*B,
    by positivity [pekarMomentumTranslationNormConstant_nonneg],?_⟩
  intro L hL ε η a J b₀ v α hα P y hP hy
  dsimp only
  let f := Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y)
  let t := (Real.sqrt L*‖y‖)^(1-(1/2:ℝ)/(r:ℝ))
  have hyr : ‖y‖≤t := local_radial_le_scaled_rpow hL (norm_nonneg _) hy
    (trialTranslationExponent_nonneg r hr).2 (sub_le_self _ (by positivity))
  apply (ordinaryFieldHalfMap_translation_norm b₀ y f (a.trialMap v)).trans
  have h1 := mul_le_mul
    (mul_le_mul_of_nonneg_left (pekarImaginaryFieldCoefficient_physical_norm hα P y hP)
      (by norm_num : (0:ℝ)≤2))
    (htrans L hL ε η a b₀ v y) (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul
    (mul_le_mul_of_nonneg_left (pekarImaginaryFieldCoefficient_translation_norm hα P y hP)
      (by norm_num : (0:ℝ)≤2))
    (a.trialMap_numberHalf_norm_le v) (norm_nonneg _)
    (by positivity [pekarMomentumTranslationNormConstant_nonneg])
  have h3 := mul_le_mul_of_nonneg_left hyr
    (show 0≤2*pekarMomentumTranslationNormConstant*B*α⁻¹*‖a.physicalVector v‖ by
      positivity [pekarMomentumTranslationNormConstant_nonneg])
  dsimp only [f] at h1 h2 ⊢
  change _≤(2*α⁻¹)*(D*t*‖a.physicalVector v‖) at h1
  change _≤(2*(pekarMomentumTranslationNormConstant/α*‖y‖))*(B*‖a.physicalVector v‖) at h2
  conv at h2 => rhs; rw [div_eq_mul_inv]
  change _≤_*α⁻¹*t*‖a.physicalVector v‖
  nlinarith only [h1,h2,h3]

end Spatial

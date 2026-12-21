import ExcitationUpperBound.Energy.Product.ProductFrozenEnergy

/-! All frozen physical energy errors have density O(α⁻³) in the
rescaled coordinate αy, with a degree-six Gaussian envelope. -/

noncomputable section
set_option maxHeartbeats 600000

namespace Spatial
open Analysis Bosons

def pekarLocalWeylScaleConstant : ℝ :=
  2*pekarDerivativeNormSum 2 []+2*pekarMomentumTranslationNormConstant+
    pekarMomentumTranslationNormConstant^2/2+pekarSqueezedQuarticConstant

theorem pekarLocalWeylScaleConstant_nonneg : 0≤pekarLocalWeylScaleConstant := by
  unfold pekarLocalWeylScaleConstant
  positivity [pekarDerivativeNormSum_nonneg 2 [],pekarMomentumTranslationNormConstant_nonneg,
    pekarSqueezedQuarticConstant_nonneg]

theorem pekarLocalWeylErrorPolynomial_scale {α : ℝ} (hα : 1≤α) (y : Spatial.EuclideanSpace3) :
    pekarLocalWeylErrorPolynomial α y≤pekarLocalWeylScaleConstant*α⁻¹*(1+α*‖y‖)^4 := by
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  let s := α⁻¹
  let x := α*‖y‖
  let X := 1+x
  have hs : 0≤s := inv_nonneg.mpr hα0.le
  have hs1 : s≤1 := (inv_le_one₀ hα0).mpr hα
  have hs2 : s^2≤s := by nlinarith
  have hx : 0≤x := mul_nonneg hα0.le (norm_nonneg _)
  have hx1 : x≤X^4 := by simpa only [pow_one] using radial_power_le_shifted_power hx (k:=1) (m:=4) (by omega)
  have hx2 : x^2≤X^4 := radial_power_le_shifted_power hx (by omega : 2≤4)
  have hx4 : x^4≤X^4 := radial_power_le_shifted_power hx le_rfl
  have he : pekarLocalWeylErrorPolynomial α y=
      2*pekarDerivativeNormSum 2 []*s*x^2+2*pekarMomentumTranslationNormConstant*s*x+
      (pekarMomentumTranslationNormConstant^2/2)*s^2*x^2+pekarSqueezedQuarticConstant*s^2*x^4 := by
    dsimp only [pekarLocalWeylErrorPolynomial,s,x]
    field_simp
    <;> ring
  have h1 := mul_le_mul_of_nonneg_left hx2
    (show 0≤2*pekarDerivativeNormSum 2 []*s by positivity [pekarDerivativeNormSum_nonneg 2 []])
  have h2 := mul_le_mul_of_nonneg_left hx1
    (show 0≤2*pekarMomentumTranslationNormConstant*s by positivity [pekarMomentumTranslationNormConstant_nonneg])
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul hs2 hx2 (sq_nonneg x) hs)
    (show 0≤pekarMomentumTranslationNormConstant^2/2 by positivity)
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul hs2 hx4 (pow_nonneg hx 4) hs)
    pekarSqueezedQuarticConstant_nonneg
  rw [he]
  change _≤pekarLocalWeylScaleConstant*s*X^4
  unfold pekarLocalWeylScaleConstant
  nlinarith only [h1,h2,h3,h4]

def pekarFrozenEnergyScaleConstant (n : ℕ) : ℝ :=
  (2*numberDampingHalfConstant (pekarTrialNumberDamping n))*
    pekarSelectedNumberHalfConstant n*pekarLocalWeylScaleConstant+
  pekarElectronTranslationConstant*(pekarSelectedNumberHalfConstant n)^2+
  (4*numberDampedFieldConstant (pekarTrialNumberDamping n))*pekarContractedFieldTaylorConstant+
  (pekarContractedFieldLocalConstant*pekarRelativeFieldLocalConstant+pekarRelativeFieldLocalConstant)*
    pekarSelectedNumberHalfConstant n*pekarLocalWeylScaleConstant+
  pekarTranslationVacuumEnergyCubicConstant+pekarMomentumTranslationNormConstant^2/2

theorem pekarFrozenEnergyScaleConstant_nonneg (n : ℕ) : 0≤pekarFrozenEnergyScaleConstant n := by
  unfold pekarFrozenEnergyScaleConstant
  positivity [numberDampingHalfConstant_nonneg (pekarTrialNumberDamping n),
    numberDampedFieldConstant_nonneg (pekarTrialNumberDamping_pos n).le,
    pekarSelectedNumberHalfConstant_nonneg n,pekarLocalWeylScaleConstant_nonneg,
    pekarElectronTranslationConstant_nonneg,pekarContractedFieldTaylorConstant_nonneg,
    pekarContractedFieldLocalConstant_nonneg,pekarRelativeFieldLocalConstant_nonneg,
    pekarTranslationVacuumEnergyCubicConstant_nonneg]

theorem pekarFrozenEnergyErrorPolynomial_scale (n : ℕ) {α : ℝ} (hα : 1≤α)
    (y : Spatial.EuclideanSpace3) :
    pekarFrozenEnergyErrorPolynomial n α y≤pekarFrozenEnergyScaleConstant n*α⁻¹^3*(1+α*‖y‖)^6 := by
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  let s := α⁻¹
  let x := α*‖y‖
  let X := 1+x
  let B := pekarSelectedNumberHalfConstant n
  let D := 2*numberDampingHalfConstant (pekarTrialNumberDamping n)
  let F := 4*numberDampedFieldConstant (pekarTrialNumberDamping n)
  let Q := pekarLocalWeylScaleConstant
  let U := pekarContractedFieldLocalConstant*pekarRelativeFieldLocalConstant+
    pekarRelativeFieldLocalConstant
  have hs : 0≤s := inv_nonneg.mpr hα0.le
  have hs1 : s≤1 := (inv_le_one₀ hα0).mpr hα
  have hx : 0≤x := mul_nonneg hα0.le (norm_nonneg _)
  have hX : 1≤X := by dsimp only [X]; linarith
  have hB : 0≤B := pekarSelectedNumberHalfConstant_nonneg n
  have hD : 0≤D := by dsimp only [D]; positivity [numberDampingHalfConstant_nonneg (pekarTrialNumberDamping n)]
  have hF : 0≤F := by dsimp only [F]; positivity [numberDampedFieldConstant_nonneg (pekarTrialNumberDamping_pos n).le]
  have hQ : 0≤Q := pekarLocalWeylScaleConstant_nonneg
  have hU : 0≤U := by dsimp only [U]; positivity [pekarContractedFieldLocalConstant_nonneg,pekarRelativeFieldLocalConstant_nonneg]
  have hW : pekarLocalWeylErrorPolynomial α y≤Q*s*X^4 := pekarLocalWeylErrorPolynomial_scale hα y
  have hx1 : x≤X^6 := by simpa only [pow_one] using radial_power_le_shifted_power hx (k:=1) (m:=6) (by omega)
  have hx2 : x^2≤X^6 := radial_power_le_shifted_power hx (by omega : 2≤6)
  have hx3 : x^3≤X^6 := radial_power_le_shifted_power hx (by omega : 3≤6)
  have hX4 : X^4≤X^6 := pow_le_pow_right₀ hX (by omega)
  have h1 : s^2*D*B*pekarLocalWeylErrorPolynomial α y≤D*B*Q*s^3*X^6 := by
    have hw := mul_le_mul_of_nonneg_left hW (show 0≤s^2*D*B by positivity)
    have hg := mul_le_mul_of_nonneg_left hX4 (show 0≤D*B*Q*s^3 by positivity)
    nlinarith only [hw,hg]
  have h2 : s^2*pekarElectronTranslationConstant*‖y‖*B^2≤
      pekarElectronTranslationConstant*B^2*s^3*X^6 := by
    have h := mul_le_mul_of_nonneg_left hx1 (show 0≤pekarElectronTranslationConstant*B^2*s^3 by
      positivity [pekarElectronTranslationConstant_nonneg])
    convert! h using 1 <;> dsimp only [s,x] <;> field_simp <;> ring
  have h3 : s*F*pekarContractedFieldTaylorConstant*‖y‖^2≤
      F*pekarContractedFieldTaylorConstant*s^3*X^6 := by
    have h := mul_le_mul_of_nonneg_left hx2 (show 0≤F*pekarContractedFieldTaylorConstant*s^3 by
      positivity [pekarContractedFieldTaylorConstant_nonneg])
    convert! h using 1 <;> dsimp only [s,x] <;> field_simp <;> ring
  have hcoef : pekarContractedFieldLocalConstant*pekarRelativeFieldLocalConstant*‖y‖^2+
      s*pekarRelativeFieldLocalConstant*‖y‖≤U*s^2*X^2 := by
    have h1 := mul_le_mul_of_nonneg_left (radial_power_le_shifted_power hx (show 2≤2 by omega))
      (show 0≤pekarContractedFieldLocalConstant*pekarRelativeFieldLocalConstant*s^2 by
        positivity [pekarContractedFieldLocalConstant_nonneg,pekarRelativeFieldLocalConstant_nonneg])
    have h2 := mul_le_mul_of_nonneg_left (radial_power_le_shifted_power hx (show 1≤2 by omega))
      (show 0≤pekarRelativeFieldLocalConstant*s^2 by positivity [pekarRelativeFieldLocalConstant_nonneg])
    have he : pekarContractedFieldLocalConstant*pekarRelativeFieldLocalConstant*‖y‖^2+
        s*pekarRelativeFieldLocalConstant*‖y‖=
        pekarContractedFieldLocalConstant*pekarRelativeFieldLocalConstant*s^2*x^2+
          pekarRelativeFieldLocalConstant*s^2*x := by dsimp only [s,x]; field_simp <;> ring
    rw [he]
    dsimp only [U]
    nlinarith only [h1,h2]
  have h4 : (pekarContractedFieldLocalConstant*pekarRelativeFieldLocalConstant*‖y‖^2+
      s*pekarRelativeFieldLocalConstant*‖y‖)*B*pekarLocalWeylErrorPolynomial α y≤U*B*Q*s^3*X^6 := by
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hcoef hB) hW
      (pekarLocalWeylErrorPolynomial_nonneg hα0.le y) (by positivity)).trans_eq (by ring)
  have h5 : pekarTranslationVacuumEnergyCubicConstant*‖y‖^3≤
      pekarTranslationVacuumEnergyCubicConstant*s^3*X^6 := by
    have h := mul_le_mul_of_nonneg_left hx3 (show 0≤pekarTranslationVacuumEnergyCubicConstant*s^3 by
      positivity [pekarTranslationVacuumEnergyCubicConstant_nonneg])
    convert! h using 1 <;> dsimp only [s,x] <;> field_simp <;> ring
  have h6 : pekarMomentumTranslationNormConstant^2/(2*α^2)*‖y‖^2≤
      (pekarMomentumTranslationNormConstant^2/2)*s^3*X^6 := by
    have hs4 : s^4≤s^3 := by nlinarith only [mul_le_mul_of_nonneg_right hs1 (pow_nonneg hs 3)]
    have h := mul_le_mul_of_nonneg_left (mul_le_mul hs4 hx2 (sq_nonneg _) (pow_nonneg hs 3))
      (show 0≤pekarMomentumTranslationNormConstant^2/2 by positivity)
    convert! h using 1 <;> dsimp only [s,x] <;> field_simp <;> ring
  change _≤pekarFrozenEnergyScaleConstant n*s^3*X^6
  unfold pekarFrozenEnergyErrorPolynomial pekarFrozenEnergyScaleConstant
  change s^2*D*B*pekarLocalWeylErrorPolynomial α y+
    s^2*pekarElectronTranslationConstant*‖y‖*B^2+
    s*F*pekarContractedFieldTaylorConstant*‖y‖^2+
    (pekarContractedFieldLocalConstant*pekarRelativeFieldLocalConstant*‖y‖^2+
      s*pekarRelativeFieldLocalConstant*‖y‖)*B*pekarLocalWeylErrorPolynomial α y+
    pekarTranslationVacuumEnergyCubicConstant*‖y‖^3+
    pekarMomentumTranslationNormConstant^2/(2*α^2)*‖y‖^2≤
    (D*B*Q+pekarElectronTranslationConstant*B^2+F*pekarContractedFieldTaylorConstant+
      U*B*Q+pekarTranslationVacuumEnergyCubicConstant+pekarMomentumTranslationNormConstant^2/2)*s^3*X^6
  nlinarith only [h1,h2,h3,h4,h5,h6]

end Spatial

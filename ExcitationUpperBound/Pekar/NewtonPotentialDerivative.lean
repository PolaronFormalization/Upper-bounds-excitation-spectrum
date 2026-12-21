import ExcitationUpperBound.Pekar.NewtonProfile

/-! The actual centered Pekar potential has Newton coefficient 2, its exact
origin value, and a strictly negative derivative at every positive radius. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Interval
namespace Spatial.Analysis

lemma pekarRadialPotentialProfile_continuous (u : SobolevRealWeakSpace 1) :
    Continuous (pekarRadialPotentialProfile u) := by
  have hp : Continuous (fun r : ℝ => r • momentumAxis 2 + pekarMinimizerBarycenter u) :=
    (continuous_id.smul continuous_const).add continuous_const
  exact Complex.continuous_re.comp
    ((pekarCoulombPotential_continuous (SobolevRealWeakSpace.toComplex u)).comp hp)

theorem pekarRadialPotentialProfile_eq_scaled_coulomb (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) :
    pekarRadialPotentialProfile u = fun r : ℝ =>
      (1 / (2 * Real.pi) : ℝ) *
        (coulombPotential (fun x => (pekarRadialDensityProfile u ‖x‖ : ℂ)) (r • momentumAxis 2)).re := by
  funext r
  unfold pekarRadialPotentialProfile
  rw [pekarCoulombPotential_centered_radial u hmass henergy hpos]
  have hpref : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hpref, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem pekarRadialPotentialProfile_zero (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) :
    pekarRadialPotentialProfile u 0 =
      2 * ∫ s in Ioi (0 : ℝ), s * pekarRadialDensityProfile u s := by
  have ht := congrFun (pekarRadialPotentialProfile_eq_scaled_coulomb u hmass henergy hpos) 0
  rw [zero_smul, coulombPotential_radial_zero _
    (pekarRadialDensityProfile_memLp_one u hmass henergy hpos)
    (pekarRadialDensityProfile_memLp_three u hmass henergy hpos), Complex.ofReal_re] at ht
  rw [ht]
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem pekarRadialPotentialProfile_hasDerivAt (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (pekarRadialPotentialProfile u)
      (-2 * (∫ s in (0 : ℝ)..r, s ^ 2 * pekarRadialDensityProfile u s) / r ^ 2) r := by
  have hd := (coulombPotential_radial_hasDerivAt
    (pekarRadialDensityProfile_continuous u)
    (fun s _ => pekarRadialDensityProfile_nonneg u s)
    (pekarRadialDensityProfile_memLp_one u hmass henergy hpos)
    (pekarRadialDensityProfile_memLp_three u hmass henergy hpos) hr).const_mul
      (1 / (2 * Real.pi) : ℝ)
  rw [pekarRadialPotentialProfile_eq_scaled_coulomb u hmass henergy hpos]
  convert hd using 1
  <;> first | rfl | (field_simp [Real.pi_ne_zero, hr.ne']; ring)

theorem pekarRadialPotentialProfile_deriv_neg (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    {r : ℝ} (hr : 0 < r) : deriv (pekarRadialPotentialProfile u) r < 0 := by
  rw [(pekarRadialPotentialProfile_hasDerivAt u hmass henergy hpos hr).deriv]
  have hJ : 0 < ∫ s in (0 : ℝ)..r, s ^ 2 * pekarRadialDensityProfile u s := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (((continuous_id.pow 2).mul (pekarRadialDensityProfile_continuous u)).intervalIntegrable 0 r)
    · intro s hs
      exact mul_pos (sq_pos_of_pos hs.1) (sq_pos_of_pos (pekarRadialElectronProfile_pos u hmass hpos s))
    · exact hr
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0) hJ)
    (sq_pos_of_pos hr)

end Spatial.Analysis

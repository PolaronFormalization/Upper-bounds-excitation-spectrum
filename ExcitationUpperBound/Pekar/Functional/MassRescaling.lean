import ExcitationUpperBound.Pekar.Functional.Dilation
import ExcitationUpperBound.Pekar.ScalarScaling

/-! The source's mass-rescaling map uses the inverse parameter of the existing
unitary dilation: sqrt(m) D_(1/m)u(x)=m²u(mx), for m>0. -/
noncomputable section
namespace Spatial.Analysis

def pekarMassRescale (m : ℝ) (hm : 0 < m) (u : SobolevWeakSpace 1) : SobolevWeakSpace 1 :=
  (Real.sqrt m : ℝ) • sobolevDilation m⁻¹ (inv_pos.mpr hm) u

lemma pekarMassRescale_mass (m : ℝ) (hm : 0 < m) (u : SobolevWeakSpace 1) :
    ‖(pekarMassRescale m hm u).val (SobolevMultiIndex.zero 1)‖ ^ 2 =
      m * ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 := by
  change ‖(Real.sqrt m : ℝ) •
    (sobolevDilation m⁻¹ (inv_pos.mpr hm) u).val (SobolevMultiIndex.zero 1)‖^2 = _
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hm.le, sobolevDilation_mass]

lemma pekarMassRescale_energy (m : ℝ) (hm : 0 < m) (u : SobolevWeakSpace 1) :
    pekarElectronEnergy (pekarMassRescale m hm u) = m ^ 3 * pekarElectronEnergy u := by
  have hT : sobolevGradientNorm (sobolevDilation m⁻¹ (inv_pos.mpr hm) u)^2 =
      m^2 * sobolevGradientNorm u^2 := by
    have h := pekarElectronEnergy_dilation m⁻¹ (inv_pos.mpr hm) u
    unfold pekarElectronEnergy at h
    rw [pekarDensityField_dilation_norm_sq, inv_inv] at h
    linarith
  have h4 : Real.sqrt m ^ 4 = m ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hm.le]
  unfold pekarMassRescale
  rw [pekarElectronEnergy_real_smul, Real.sq_sqrt hm.le, h4, hT,
    pekarDensityField_dilation_norm_sq, inv_inv]
  unfold pekarElectronEnergy
  ring

end Spatial.Analysis

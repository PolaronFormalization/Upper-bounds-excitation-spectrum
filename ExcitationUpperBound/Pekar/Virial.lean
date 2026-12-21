import ExcitationUpperBound.Pekar.Functional.Dilation
import ExcitationUpperBound.Pekar.Functional.MassScaling
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Exact virial identities for every actual normalized Pekar minimizer.
The source parameter t corresponds to the existing dilation parameter a=1/t;
no differentiability of a Sobolev-valued dilation curve is needed. -/
noncomputable section
open Filter
open scoped Topology
namespace Spatial.Analysis

/-- Scalar minimality of t²T−tD gives the source virial identity. -/
theorem pekar_minimizer_virial (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    2 * sobolevGradientNorm u ^ 2 = ‖pekarDensityField u‖ ^ 2 := by
  let F : ℝ → ℝ := fun t => t ^ 2 * sobolevGradientNorm u ^ 2 -
    t * ‖pekarDensityField u‖ ^ 2
  have hF : F 1 = pekarMassEnergy 1 := by
    simpa only [F, one_pow, one_mul, pekarElectronEnergy] using henergy
  have hmin : IsLocalMin F 1 := by
    change ∀ᶠ t in 𝓝 (1 : ℝ), F 1 ≤ F t
    filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    have hm : ‖(sobolevDilation t⁻¹ (inv_pos.mpr ht) u).val
        (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 := by
      rw [sobolevDilation_mass, hmass]
    have h := pekarMassEnergy_le hm
    rw [pekarElectronEnergy_dilation, inv_inv] at h
    rw [hF]
    exact h
  have hd : HasDerivAt F
      (2 * sobolevGradientNorm u ^ 2 - ‖pekarDensityField u‖ ^ 2) 1 := by
    convert (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (sobolevGradientNorm u ^ 2)).sub
      ((hasDerivAt_id (1 : ℝ)).mul_const (‖pekarDensityField u‖ ^ 2)) using 1 <;>
      simp only [F, Pi.sub_apply, Nat.cast_ofNat, one_pow, mul_one, one_mul]
    all_goals first | rfl | norm_num
  have hz := hmin.hasDerivAt_eq_zero hd
  linarith

theorem pekar_minimizer_kinetic_energy (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    sobolevGradientNorm u ^ 2 = -pekarMassEnergy 1 := by
  have hv := pekar_minimizer_virial u hmass henergy
  unfold pekarElectronEnergy at henergy
  linarith

theorem pekar_minimizer_interaction_energy (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    ‖pekarDensityField u‖ ^ 2 = -2 * pekarMassEnergy 1 := by
  have hv := pekar_minimizer_virial u hmass henergy
  have hT := pekar_minimizer_kinetic_energy u hmass henergy
  linarith

/-- This is the exact multiplier that the weak Euler equation must identify. -/
theorem pekar_minimizer_multiplier (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    sobolevGradientNorm u ^ 2 - 2 * ‖pekarDensityField u‖ ^ 2 = 3 * pekarMassEnergy 1 ∧
      sobolevGradientNorm u ^ 2 - 2 * ‖pekarDensityField u‖ ^ 2 < 0 := by
  have hT := pekar_minimizer_kinetic_energy u hmass henergy
  have hD := pekar_minimizer_interaction_energy u hmass henergy
  constructor <;> linarith [pekarMassEnergy_one_neg]

lemma pekar_multiplier_mu_pos : 0 < -3 * pekarMassEnergy 1 := by
  linarith [pekarMassEnergy_one_neg]

end Spatial.Analysis

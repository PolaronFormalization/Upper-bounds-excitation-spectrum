import ExcitationUpperBound.Pekar.FirstVariation
import ExcitationUpperBound.Pekar.EulerPotential
import ExcitationUpperBound.Pekar.Virial
import ExcitationUpperBound.Pekar.Minimizers.MinimizerCompactness
import ExcitationUpperBound.Pekar.ModulusMinimizer

/-! The exact weak Pekar Euler equation, and existence of a nonnegative real
minimizer, on the original H¹ and L² carriers. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- The complex weak equation −Δu−U_u u=3e(1)u. Inner products are linear
in the test vector, and U has the source coefficient 1/(2π). -/
theorem pekar_minimizer_weak_euler (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) (h : SobolevWeakSpace 1) :
    ⟪sobolevGradientCLM u, sobolevGradientCLM h⟫_ℂ -
      ⟪pekarPotentialElectron u, h.val (SobolevMultiIndex.zero 1)⟫_ℂ =
      ((3 * pekarMassEnergy 1 : ℝ) : ℂ) *
        ⟪u.val (SobolevMultiIndex.zero 1), h.val (SobolevMultiIndex.zero 1)⟫_ℂ := by
  have hreal (g : SobolevWeakSpace 1) :
      (⟪sobolevGradientCLM u, sobolevGradientCLM g⟫_ℂ).re -
        (⟪pekarPotentialElectron u, g.val (SobolevMultiIndex.zero 1)⟫_ℂ).re =
        3 * pekarMassEnergy 1 *
          (⟪u.val (SobolevMultiIndex.zero 1), g.val (SobolevMultiIndex.zero 1)⟫_ℂ).re := by
    have ht := pekar_minimizer_first_variation u g hmass henergy
    rw [pekarEulerPotential_pairing] at ht
    exact ht
  have hi := hreal (Complex.I • h)
  have hcoord : (Complex.I • h).val (SobolevMultiIndex.zero 1) =
      Complex.I • h.val (SobolevMultiIndex.zero 1) := rfl
  rw [map_smul, hcoord] at hi
  simp only [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub] at hi
  apply Complex.ext
  · simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using hreal h
  · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    linarith [hi]

/-- The variational existence theorem supplies an actual nonnegative real
minimizer; taking its modulus is already proved to preserve kinetic energy. -/
theorem exists_real_nonnegative_pekar_minimizer : ∃ v : SobolevRealWeakSpace 1,
    (∀ᵐ x ∂volume, 0 ≤ (v.val (SobolevMultiIndex.zero 1) x).re) ∧
      ‖v.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 ∧
      pekarElectronEnergy (SobolevRealWeakSpace.toComplex v) = pekarMassEnergy 1 := by
  obtain ⟨u, hm, he⟩ := exists_pekar_minimizer
  obtain ⟨v, hv, hpos, hmass, henergy, hkin⟩ := exists_pekar_modulus_minimizer u hm he
  exact ⟨v, hpos, hmass, henergy.trans he⟩

end Spatial.Analysis

import ExcitationUpperBound.Analysis.Sobolev.SobolevCoulombDensity
import ExcitationUpperBound.Analysis.Riesz.RieszCoulombPolarization

/-! The exact electron Pekar functional of the blueprint on the original H¹
graph. The established Riesz identity fixes the Coulomb coefficient 1/(4π). -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

/-- I₁ applied to the actual squared-modulus electron density. -/
def pekarDensityField (u : SobolevWeakSpace 1) : Spatial.OnePhonon :=
  rieszRealDensityValue (sobolevCoulombDensity u)
    (sobolevCoulombDensity_memLp_one u) (sobolevCoulombDensity_memLp_three u)

def pekarElectronEnergy (u : SobolevWeakSpace 1) : ℝ :=
  sobolevGradientNorm u ^ 2 - ‖pekarDensityField u‖ ^ 2

/-- The source's constrained infimum; its finiteness is a subsequent theorem. -/
def pekarMassEnergy (m : ℝ) : ℝ :=
  sInf (pekarElectronEnergy '' {u : SobolevWeakSpace 1 |
    ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = m})

lemma pekarElectronEnergy_eq_coulomb (u : SobolevWeakSpace 1) :
    pekarElectronEnergy u = sobolevGradientNorm u ^ 2 -
      (1 / (4 * Real.pi)) * ∫ x, sobolevCoulombDensity u x *
        ∫ y, ‖x - y‖⁻¹ * sobolevCoulombDensity u y := by
  unfold pekarElectronEnergy pekarDensityField
  rw [rieszRealDensityValue_norm_sq]
  rfl

end Spatial.Analysis

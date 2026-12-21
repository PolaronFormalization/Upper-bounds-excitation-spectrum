import ExcitationUpperBound.Pekar.Orbit.OrbitInvariance
import ExcitationUpperBound.Analysis.Sobolev.SobolevTranslations

/-! The concrete phase-translation action on the original Sobolev graph. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

def pekarOrbitAction (y : ℝ × Spatial.EuclideanSpace3) (u : SobolevWeakSpace 1) :
    SobolevWeakSpace 1 :=
  Complex.exp ((y.1 : ℂ) * Complex.I) • sobolevTranslation 1 y.2 u

theorem continuous_pekarOrbitAction_orbit (u : SobolevWeakSpace 1) :
    Continuous (fun y : ℝ × Spatial.EuclideanSpace3 => pekarOrbitAction y u) := by
  unfold pekarOrbitAction
  have hphase : Continuous (fun y : ℝ × Spatial.EuclideanSpace3 =>
      Complex.exp ((y.1 : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  exact hphase.smul ((continuous_sobolevTranslation_orbit 1 u).comp continuous_snd)

theorem pekarOrbitAction_norm (y : ℝ × Spatial.EuclideanSpace3)
    (u : SobolevWeakSpace 1) : ‖pekarOrbitAction y u‖ = ‖u‖ := by
  unfold pekarOrbitAction
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul,
    sobolevTranslation_norm]

theorem pekarOrbitAction_energy (y : ℝ × Spatial.EuclideanSpace3)
    (u : SobolevWeakSpace 1) :
    pekarElectronEnergy (pekarOrbitAction y u) = pekarElectronEnergy u := by
  unfold pekarOrbitAction
  rw [pekarElectronEnergy_unit_smul _ (Complex.norm_exp_ofReal_mul_I _),
    pekarElectronEnergy_translation]

end Spatial.Analysis

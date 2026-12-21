import ExcitationUpperBound.Pekar.Minimizers.ChosenMinimizer
import ExcitationUpperBound.Pekar.Radial.RadialUniqueness
import ExcitationUpperBound.Analysis.Sobolev.SobolevRealTranslations
import ExcitationUpperBound.Pekar.Translations.Translation

/-!
# Centered Pekar minimizer

The barycenter agrees for both representations. We can therefore use the
same centered electron and read off its properties from the shared theory.
-/

noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

theorem pekarMinimizerBarycenter_eq (u : SobolevRealWeakSpace 1) :
    pekarMinimizerBarycenter u = StrongCoupling.Pekar.minimizerBarycenter u :=
  congrArg (fun f : Spatial.EuclideanSpace3 → ℂ =>
    ∫ x, ‖f x‖ ^ 2 • x) (pekarMinimizerRepresentative_eq (SobolevRealWeakSpace.toComplex u))

def pekarCenteredRealMinimizer : SobolevRealWeakSpace 1 :=
  StrongCoupling.Pekar.centeredRealMinimizer

def pekarCenteredMinimizer : SobolevWeakSpace 1 :=
  StrongCoupling.Pekar.centeredMinimizer

theorem pekarCenteredMinimizer_eq :
    pekarCenteredMinimizer = StrongCoupling.Pekar.centeredMinimizer := rfl

def pekarCenteredRepresentative : Spatial.EuclideanSpace3 → ℂ :=
  pekarMinimizerRepresentative pekarCenteredMinimizer

theorem pekarCenteredRepresentative_eq :
    pekarCenteredRepresentative = StrongCoupling.Pekar.centeredRepresentative :=
  pekarMinimizerRepresentative_eq _

lemma pekarChosenRealMinimizer_nonneg_ae :
    ∀ᵐ x ∂volume, 0 ≤ (pekarChosenRealMinimizer.val (SobolevMultiIndex.zero 1) x).re :=
  StrongCoupling.Pekar.referenceMinimizer_nonneg_ae

lemma pekarCenteredRealMinimizer_mass :
    ‖pekarCenteredRealMinimizer.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 :=
  StrongCoupling.Pekar.centeredRealMinimizer_mass

lemma pekarCenteredMinimizer_mass :
    ‖pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 :=
  StrongCoupling.Pekar.centeredMinimizer_mass

lemma pekarCenteredMinimizer_energy : pekarElectronEnergy pekarCenteredMinimizer = pekarMassEnergy 1 :=
  (ExcitationUpperBound.electronEnergy_eq pekarCenteredMinimizer).trans
    (StrongCoupling.Pekar.centeredMinimizer_energy.trans
      (ExcitationUpperBound.massEnergy_eq 1).symm)

lemma pekarCenteredRepresentative_ae :
    pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1) =ᵐ[volume] pekarCenteredRepresentative := by
  rw [pekarCenteredRepresentative_eq]
  exact StrongCoupling.Pekar.centeredRepresentative_ae

lemma pekarCenteredRepresentative_translate (x : Spatial.EuclideanSpace3) :
    pekarCenteredRepresentative x =
      pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex pekarChosenRealMinimizer)
        (x + pekarMinimizerBarycenter pekarChosenRealMinimizer) := by
  rw [pekarCenteredRepresentative_eq, pekarMinimizerRepresentative_eq, pekarMinimizerBarycenter_eq]
  exact StrongCoupling.Pekar.centeredRepresentative_translate x

lemma pekarCenteredRepresentative_pos (x : Spatial.EuclideanSpace3) :
    0 < (pekarCenteredRepresentative x).re := by
  rw [pekarCenteredRepresentative_eq]
  exact StrongCoupling.Pekar.centeredRepresentative_pos x

lemma pekarCenteredRealMinimizer_nonneg_ae :
    ∀ᵐ x ∂volume, 0 ≤ (pekarCenteredRealMinimizer.val (SobolevMultiIndex.zero 1) x).re :=
  StrongCoupling.Pekar.centeredRealMinimizer_nonneg_ae

lemma pekarCenteredRepresentative_im (x : Spatial.EuclideanSpace3) :
    (pekarCenteredRepresentative x).im = 0 := by
  rw [pekarCenteredRepresentative_eq]
  exact StrongCoupling.Pekar.centeredRepresentative_im x

lemma pekarCenteredRepresentative_radial (x y : Spatial.EuclideanSpace3)
    (hxy : ‖x‖ = ‖y‖) : pekarCenteredRepresentative x = pekarCenteredRepresentative y := by
  rw [pekarCenteredRepresentative_eq]
  exact StrongCoupling.Pekar.centeredRepresentative_radial x y hxy

lemma pekarCenteredRealMinimizer_barycenter : pekarMinimizerBarycenter pekarCenteredRealMinimizer = 0 :=
  (pekarMinimizerBarycenter_eq _).trans StrongCoupling.Pekar.centeredRealMinimizer_barycenter

end Spatial.Analysis

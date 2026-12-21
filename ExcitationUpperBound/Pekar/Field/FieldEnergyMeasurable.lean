import ExcitationUpperBound.Pekar.CountableVariationalCore
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Borel measurability of the literal classical field-energy infimum. -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩

theorem continuous_pekarJointEnergy_field (u : SobolevWeakSpace 1) :
    Continuous (fun η : Spatial.OnePhonon => pekarJointEnergy u η) := by
  have h : Continuous (fun η : Spatial.OnePhonon =>
      pekarElectronEnergy u + ‖η - pekarDensityField u‖ ^ 2) :=
    continuous_const.add ((continuous_id.sub continuous_const).norm.pow 2)
  simpa only [pekarJointEnergy_square] using h

theorem measurable_pekarJointEnergy_infimum :
    Measurable (fun η : Spatial.OnePhonon =>
      sInf ((fun u : SobolevWeakSpace 1 => pekarJointEnergy u η) '' pekarNormalizedSet)) := by
  obtain ⟨D, hDc, -, hD⟩ := exists_countable_pekar_variational_core
  have hm : Measurable (fun η : Spatial.OnePhonon =>
      sInf ((fun u : SobolevWeakSpace 1 => pekarJointEnergy u η) '' D)) :=
    Measurable.sInf hDc (fun u _ => (continuous_pekarJointEnergy_field u).measurable)
  have heq : (fun η : Spatial.OnePhonon =>
      sInf ((fun u : SobolevWeakSpace 1 => pekarJointEnergy u η) '' pekarNormalizedSet)) =
      (fun η : Spatial.OnePhonon =>
        sInf ((fun u : SobolevWeakSpace 1 => pekarJointEnergy u η) '' D)) := by
    funext η
    exact (hD η).symm
  rw [heq]
  exact hm

end Spatial.Analysis

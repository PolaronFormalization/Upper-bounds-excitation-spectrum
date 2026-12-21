import ExcitationUpperBound.Pekar.Density.DensityMapBounds

/-! The exact classical field-energy envelope, before any countable-core
measurability construction. -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

/-- The actual normalized-electron field infimum lies between the Pekar
minimum and the chosen-orbit quadratic trial value. -/
theorem pekarJointEnergy_infimum_envelope (η : Spatial.OnePhonon) :
    pekarMassEnergy 1 ≤
      sInf ((fun u : SobolevWeakSpace 1 => pekarJointEnergy u η) ''
        {u | ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1}) ∧
      sInf ((fun u : SobolevWeakSpace 1 => pekarJointEnergy u η) ''
        {u | ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1}) ≤
        pekarMassEnergy 1 + ‖η - pekarChosenField‖ ^ 2 := by
  constructor
  · exact le_trans (le_max_left _ _) (pekarJointEnergy_infimum_lower_bound η)
  · calc
      _ ≤ pekarJointEnergy pekarCenteredMinimizer η :=
        pekarJointEnergy_infimum_upper_bound η
      _ = _ := by
        rw [pekarJointEnergy_square, pekarCenteredMinimizer_energy]
        rfl

end Spatial.Analysis

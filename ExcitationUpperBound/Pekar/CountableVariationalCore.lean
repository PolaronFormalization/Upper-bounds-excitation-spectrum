import ExcitationUpperBound.Pekar.NormalizedCountableCore

/-! The exact classical normalized-electron infimum can be taken over a
countable dense original H¹ core. -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

theorem continuous_pekarJointEnergy_fixedField (η : Spatial.OnePhonon) :
    Continuous (fun u : SobolevWeakSpace 1 => pekarJointEnergy u η) := by
  have h : Continuous (fun u : SobolevWeakSpace 1 =>
      pekarElectronEnergy u + ‖η - pekarDensityField u‖ ^ 2) :=
    continuous_pekarElectronEnergy.add
      ((continuous_const.sub continuous_pekarDensityField).norm.pow 2)
  simpa only [pekarJointEnergy_square] using h

/-- A countable set of genuine normalized complex H¹ vectors computes the
literal original field-energy infimum for every field simultaneously. -/
theorem exists_countable_pekar_variational_core :
    ∃ D : Set (SobolevWeakSpace 1), D.Countable ∧ D ⊆ pekarNormalizedSet ∧
      ∀ η : Spatial.OnePhonon,
        sInf ((fun u : SobolevWeakSpace 1 => pekarJointEnergy u η) '' D) =
          sInf ((fun u : SobolevWeakSpace 1 => pekarJointEnergy u η) '' pekarNormalizedSet) := by
  obtain ⟨D, hDc, hDS, hDense⟩ := exists_countable_dense_pekarNormalizedSet
  refine ⟨D, hDc, hDS, ?_⟩
  have hDne : D.Nonempty := by
    by_contra h
    have hE : D = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hψ : pekarCenteredMinimizer ∈ pekarNormalizedSet := pekarCenteredMinimizer_mass
    have := hDense hψ
    simp [hE] at this
  intro η
  let G : SobolevWeakSpace 1 → ℝ := fun u => pekarJointEnergy u η
  let S := pekarNormalizedSet
  have hbdS : BddBelow (G '' S) := bddBelow_pekarJointEnergy_values η
  have hSval : (G '' S).Nonempty := pekarJointEnergy_values_nonempty η
  have hbdD : BddBelow (G '' D) := by
    obtain ⟨b, hb⟩ := hbdS
    refine ⟨b, ?_⟩
    rintro y ⟨u, hu, rfl⟩
    exact hb ⟨u, hDS hu, rfl⟩
  have hDval : (G '' D).Nonempty := hDne.image G
  have hclosed : IsClosed {u : SobolevWeakSpace 1 | sInf (G '' D) ≤ G u} :=
    isClosed_Ici.preimage (continuous_pekarJointEnergy_fixedField η)
  have hDsub : D ⊆ {u : SobolevWeakSpace 1 | sInf (G '' D) ≤ G u} := by
    intro u hu
    exact csInf_le hbdD ⟨u, hu, rfl⟩
  have hSsub : S ⊆ {u : SobolevWeakSpace 1 | sInf (G '' D) ≤ G u} :=
    hDense.trans (closure_minimal hDsub hclosed)
  apply le_antisymm
  · apply le_csInf hSval
    rintro y ⟨u, hu, rfl⟩
    exact hSsub hu
  · apply le_csInf hDval
    rintro y ⟨u, hu, rfl⟩
    exact csInf_le hbdS ⟨u, hDS hu, rfl⟩

end Spatial.Analysis

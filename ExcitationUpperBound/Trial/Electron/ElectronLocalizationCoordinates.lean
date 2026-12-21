import ExcitationUpperBound.Trial.Electron.ElectronLocalizationKineticFullIMS

/-! The three actual electron momentum-coordinate IMS identities, aggregated
with one common almost-everywhere set of localization centers. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The exact outer integrated three-coordinate kinetic IMS on the original
electron–phonon free-form domain. -/
theorem electronLocalization_form_center_kinetic_coordinates (L : ℝ) (hL : 0 < L)
    (u : Spatial.Bosons.FreeFormDomain) :
    ∃ d : Fin 3 → Lp Spatial.Bosons.ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3),
      (∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
        ∀ j : Fin 3,
          (electronLocalization L y u.val, (-Complex.I) • d j y) ∈
            (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph) ∧
      (∑ j : Fin 3, ‖d j‖ ^ 2) =
        (∑ j : Fin 3,
          ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
            ⟨u.val, (electronLocalization_form_momentum_domination j u).choose⟩‖ ^ 2) +
        (L⁻¹ ^ 2 * ∑ j : Fin 3,
          ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u.val‖ ^ 2 := by
  classical
  have h (j : Fin 3) := electronLocalization_form_center_kinetic_IMS_any L hL j u
    (electronLocalization_form_momentum_domination j u).choose
  choose d hgraph hnorm using h
  refine ⟨d, ae_all_iff.mpr hgraph, ?_⟩
  calc
    (∑ j : Fin 3, ‖d j‖ ^ 2) =
        ∑ j : Fin 3,
          (‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
            ⟨u.val, (electronLocalization_form_momentum_domination j u).choose⟩‖ ^ 2 +
           (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u.val‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro j _
      exact hnorm j
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1
      rw [← Finset.mul_sum]

end Spatial.Analysis

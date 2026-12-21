import ExcitationUpperBound.Trial.Electron.ElectronLocalizationRadialNorm

/-! Averaged exact radial electron kinetic energy after localization, with
the genuine physical radial operator and its actual domain. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Radial kinetic energy of the localized original vector, defined as zero
outside its radial operator domain (a null set for free-form inputs). -/
def electronLocalizationRadialEnergy (L : ℝ) (y : Spatial.EuclideanSpace3)
    (u : Spatial.Bosons.FreeFormDomain) : ℝ := by
  classical
  exact if hr : electronLocalization L y u.val ∈ freeMomentumModulus.domain then
    ‖freeMomentumModulus ⟨electronLocalization L y u.val, hr⟩‖ ^ 2 else 0

/-- The radial kinetic energy is integrable in the center variable and has
the exact source IMS error. -/
theorem electronLocalization_form_radial_integral (L : ℝ) (hL : 0 < L)
    (u : Spatial.Bosons.FreeFormDomain) :
    Integrable (fun y => electronLocalizationRadialEnergy L y u) volume ∧
    (∫ y : Spatial.EuclideanSpace3, electronLocalizationRadialEnergy L y u ∂volume) =
      ‖freeMomentumModulus
        ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 +
      (L⁻¹ ^ 2 * ∑ j : Fin 3,
        ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u.val‖ ^ 2 := by
  obtain ⟨d, hgraph, hsum⟩ := electronLocalization_form_center_kinetic_coordinates L hL u
  have hpoint : (fun y => electronLocalizationRadialEnergy L y u) =ᵐ[volume]
      (fun y => ∑ j : Fin 3, ‖d j y‖ ^ 2) := by
    filter_upwards [hgraph, electronLocalization_form_radial_domain_ae L hL u] with y hy hr
    rw [electronLocalizationRadialEnergy, dif_pos hr]
    exact freeMomentumModulus_norm_sq_of_coordinate_graph
      (electronLocalization L y u.val) hr (fun j => d j y) hy
  have hDi (j : Fin 3) : Integrable (fun y => ‖d j y‖ ^ 2) volume :=
    (Lp.memLp (d j)).integrable_norm_pow (p := 2) (by norm_num)
  have hsumI : Integrable (fun y => ∑ j : Fin 3, ‖d j y‖ ^ 2) volume :=
    integrable_finsetSum Finset.univ (fun j _ => hDi j)
  have hEi : Integrable (fun y => electronLocalizationRadialEnergy L y u) volume :=
    hsumI.congr hpoint.symm
  refine ⟨hEi, ?_⟩
  rw [integral_congr_ae hpoint]
  rw [integral_finsetSum Finset.univ (fun j _ => hDi j)]
  have hsumD : (∑ j : Fin 3, ∫ y, ‖d j y‖ ^ 2 ∂volume) =
      ∑ j : Fin 3, ‖d j‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro j _
    exact (l2_norm_sq (𝕜 := ℂ) (d j)).symm
  rw [hsumD, hsum]
  have hbase : ‖freeMomentumModulus
      ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 =
      ∑ j : Fin 3,
        ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
          ⟨u.val, (electronLocalization_form_momentum_domination j u).choose⟩‖ ^ 2 := by
    apply freeMomentumModulus_norm_sq_of_graph u.val
      (freeForm_momentum_mem (show freeFormOperator.domain from u))
    intro j
    exact (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph
      ⟨u.val, (electronLocalization_form_momentum_domination j u).choose⟩
  rw [hbase]

end Spatial.Analysis

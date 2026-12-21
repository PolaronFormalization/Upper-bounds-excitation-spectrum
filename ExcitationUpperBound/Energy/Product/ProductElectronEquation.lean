import ExcitationUpperBound.Energy.Product.ProductKineticPairing
import ExcitationUpperBound.Pekar.RieszPotentialL1
import ExcitationUpperBound.Pekar.ClassicalEuler

/-! The genuine Pekar electron equation in the Bochner L¹ trial section. -/

noncomputable section
set_option autoImplicit false

namespace Spatial

open MeasureTheory Filter Bosons Analysis

theorem pekarNegativeLaplacianProductL1_ae (Γ : Spatial.Bosons.BosonicFockSpace) :
    pekarNegativeLaplacianProductL1 Γ =ᵐ[volume]
      fun x => (-(∑ j : Fin 3, coordinateWordDerivative [j, j]
        pekarCenteredRepresentative x)) • Γ := by
  have hwords := ae_all_iff.mpr (fun j : Fin 3 => pekarElectronProductL1_ae [j, j] Γ)
  filter_upwards [Lp.coeFn_neg (∑ j : Fin 3, pekarElectronProductL1 [j, j] Γ),
    Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 3 => pekarElectronProductL1 [j, j] Γ),
    hwords] with x hn hs hw
  change (-(∑ j : Fin 3, pekarElectronProductL1 [j, j] Γ)) x = _
  rw [hn, Pi.neg_apply, hs]
  simp only [hw, ← Finset.sum_smul, neg_smul]

/-- The unbounded electron kinetic action is identified with the actual
Coulomb potential and the fixed multiplier 3e_Pek. -/
theorem pekarNegativeLaplacianProductL1_eq (Γ : Spatial.Bosons.BosonicFockSpace) :
    pekarNegativeLaplacianProductL1 Γ =
      (((3 * pekarMassEnergy 1 : ℝ) : ℂ) • pekarElectronProductL1 [] Γ) +
        (2 : ℂ) • bochnerTensorL1 (pekarRieszProductL1 pekarChosenField) Γ := by
  apply Lp.ext
  filter_upwards [pekarNegativeLaplacianProductL1_ae Γ,
    Lp.coeFn_add
      (((3 * pekarMassEnergy 1 : ℝ) : ℂ) • pekarElectronProductL1 [] Γ)
      ((2 : ℂ) • bochnerTensorL1 (pekarRieszProductL1 pekarChosenField) Γ),
    Lp.coeFn_smul (((3 * pekarMassEnergy 1 : ℝ) : ℂ)) (pekarElectronProductL1 [] Γ),
    Lp.coeFn_smul (2 : ℂ) (bochnerTensorL1 (pekarRieszProductL1 pekarChosenField) Γ),
    pekarElectronProductL1_ae [] Γ,
    bochnerTensorL1_ae (pekarRieszProductL1 pekarChosenField) Γ,
    pekarRieszProductL1_ae pekarChosenField, pekarChosenField_riesz_potential]
      with x hl ha h3 h2 hψ ht hr hφ
  rw [hl, ha, Pi.add_apply, h3, h2, Pi.smul_apply, Pi.smul_apply, hψ, ht, hr,
    smul_smul, smul_smul, ← add_smul]
  congr 1
  have he := pekar_real_minimizer_classical_euler pekarCenteredMinimizer
    pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
    (SobolevRealWeakSpace.coordinate_ae_real pekarCenteredRealMinimizer
      (SobolevMultiIndex.zero 1)) x
  change -(∑ j : Fin 3, coordinateWordDerivative [j, j] pekarCenteredRepresentative x) +
    (((-3 * pekarMassEnergy 1 : ℝ) : ℂ)) * pekarCenteredRepresentative x =
      pekarCoulombPotential pekarCenteredMinimizer x * pekarCenteredRepresentative x at he
  rw [← hφ] at he
  change -(∑ j : Fin 3, coordinateWordDerivative [j, j] pekarCenteredRepresentative x) =
    (((3 * pekarMassEnergy 1 : ℝ) : ℂ)) * pekarCenteredRepresentative x +
      (2 : ℂ) * (pekarCenteredRepresentative x * rieszSobolevOperator pekarChosenField x)
  push_cast at he ⊢
  linear_combination he

end Spatial

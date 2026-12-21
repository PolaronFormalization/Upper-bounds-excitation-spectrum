import ExcitationUpperBound.Trial.Residual.ResidualElectronForm
import ExcitationUpperBound.Fiber.PhysicalElectronGradientControl
import ExcitationUpperBound.Analysis.SmoothRieszDensityIdentification
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The residual density field depends on the actual zeroth component, not
on a choice of complete photon coordinates. -/
theorem pekarPhysicalResidualDensityField_basis_independent {I J R : Type*}
    [Countable I] [Countable J] [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    (b : HilbertBasis I ℂ R) (c : HilbertBasis J ℂ R) (G : ResidualElectronSobolevSpace R) :
    pekarPhysicalResidualDensityField b G = pekarPhysicalResidualDensityField c G := by
  obtain ⟨h1, h3, hb⟩ := pekarPhysicalResidualDensityField_eq_riesz b G
  obtain ⟨h1', h3', hc⟩ := pekarPhysicalResidualDensityField_eq_riesz c G
  rw [hb, hc]

/-- The original physical density is invariant under a unitary change of
photon frame, on the actual weak graph. -/
theorem pekarPhysicalResidualDensityField_frame {I R : Type*} [Countable I]
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    (b : HilbertBasis I ℂ R) (T : R ≃ₗᵢ[ℂ] R) (G : ResidualElectronSobolevSpace R) :
    pekarPhysicalResidualDensityField b (residualElectronSobolevFrame T G) =
      pekarPhysicalResidualDensityField b G := by
  obtain ⟨h1, h3, hb⟩ := pekarPhysicalResidualDensityField_eq_riesz b
    (residualElectronSobolevFrame T G)
  obtain ⟨k1, k3, hc⟩ := pekarPhysicalResidualDensityField_eq_riesz b G
  rw [hb, hc]
  apply rieszRealDensityValue_congr_ae _ _ h1 h3 k1 k3
  have ha := T.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
    (G.val (SobolevMultiIndex.zero 1))
  change (residualElectronSobolevFrame T G).val (SobolevMultiIndex.zero 1) =ᵐ[volume]
    (fun x => T (G.val (SobolevMultiIndex.zero 1) x)) at ha
  filter_upwards [ha] with x hx
  unfold residualElectronDensity
  rw [hx, LinearIsometryEquiv.norm_map]

theorem pekarPhysicalElectronForm_basis_independent {I J R : Type*}
    [Countable I] [Countable J] [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    (b : HilbertBasis I ℂ R) (c : HilbertBasis J ℂ R) (u : SobolevWeakSpace 1)
    (G : ResidualElectronSobolevSpace R) :
    pekarPhysicalElectronForm b u G = pekarPhysicalElectronForm c u G := by
  unfold pekarPhysicalElectronForm
  rw [pekarPhysicalResidualDensityField_basis_independent b c G]

/-- Native form expression with the actual weak gradient norm. -/
theorem pekarPhysicalElectronForm_eq_gradient {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (u : SobolevWeakSpace 1)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) :
    pekarPhysicalElectronForm b u G = residualElectronGradientNorm G ^ 2 -
      3 * pekarMassEnergy 1 * ‖G.val (SobolevMultiIndex.zero 1)‖ ^ 2 -
      2 * inner ℝ (pekarDensityField u) (pekarPhysicalResidualDensityField b G) := by
  unfold pekarPhysicalElectronForm residualElectronGradientNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]

end Spatial.Analysis

import ExcitationUpperBound.Fiber.PhysicalElectronSobolevGraph
import ExcitationUpperBound.Trial.Electron.ElectronLocalizationRadialNorm
import ExcitationUpperBound.Fiber.PhysicalEnergyWindowKinetic
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Gradient norm on the original vector-valued weak H1 graph. -/
def residualElectronGradientNorm (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) : ℝ :=
  Real.sqrt (∑ j : Fin 3, ‖G.val (sobolevFirstIndex j)‖ ^ 2)

/-- The actual form state has a genuine weak derivative graph, whose gradient
norm equals its original radial kinetic norm exactly. -/
theorem exists_freeForm_electronGradient (u : Spatial.Bosons.FreeFormDomain) :
    ∃ G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace,
      G.val (SobolevMultiIndex.zero 1) = u.val ∧
      residualElectronGradientNorm G =
        ‖freeMomentumModulus ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ := by
  obtain ⟨G, hzero, hder⟩ := exists_freeForm_electronSobolevGraph u
  refine ⟨G, hzero, ?_⟩
  have hg (j : Fin 3) : (u.val, (-Complex.I) • G.val (sobolevFirstIndex j)) ∈
      (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph := by
    obtain ⟨hj, he⟩ := hder j
    rw [he]
    simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using
      (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph ⟨u.val, hj⟩
  have hn := freeMomentumModulus_norm_sq_of_coordinate_graph u.val
    (freeForm_momentum_mem (show freeFormOperator.domain from u))
    (fun j => G.val (sobolevFirstIndex j)) hg
  unfold residualElectronGradientNorm
  rw [← hn, Real.sqrt_sq (norm_nonneg _)]

/-- Constant photon displacement preserves the exact weak gradient norm. -/
theorem residualElectronGradientNorm_frame (f : Spatial.Bosons.OneBoson)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) :
    residualElectronGradientNorm (residualElectronSobolevFrame (Spatial.Bosons.weylUnitary f) G) =
      residualElectronGradientNorm G := by
  unfold residualElectronGradientNorm
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  change ‖amplify volume (Spatial.Bosons.weylUnitary f : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace)
    (G.val (sobolevFirstIndex j))‖ ^ 2 = _
  rw [← fiberWeyl_const_eq_amplify, LinearIsometryEquiv.norm_map]

/-- Source gradient conclusion on the actual displaced physical state; the
constant is fixed before coupling, state, and photon displacement. -/
theorem physicalEnergyWindow_displaced_weakGradient (e D α : ℝ) (ha : 1 ≤ α)
    (u : Spatial.Bosons.FreeFormDomain) (hunit : ‖u.val‖ ^ 2 = 1)
    (henergy : (fullSpacePhysicalForm α ha (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re ≤ e + D * α⁻¹ ^ 2) (f : Spatial.Bosons.OneBoson) :
    ∃ H : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace,
      H.val (SobolevMultiIndex.zero 1) =
        fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u.val ∧
      residualElectronGradientNorm H ≤ physicalEnergyWindowKineticConstant e D := by
  obtain ⟨G, hz, hn⟩ := exists_freeForm_electronGradient u
  refine ⟨residualElectronSobolevFrame (Spatial.Bosons.weylUnitary f) G, ?_, ?_⟩
  · change amplify volume (Spatial.Bosons.weylUnitary f : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace)
      (G.val (SobolevMultiIndex.zero 1)) = _
    rw [hz, fiberWeyl_const_eq_amplify]
  · rw [residualElectronGradientNorm_frame, hn]
    exact physicalEnergyWindow_kinetic e D α ha u hunit henergy

end Spatial.Analysis

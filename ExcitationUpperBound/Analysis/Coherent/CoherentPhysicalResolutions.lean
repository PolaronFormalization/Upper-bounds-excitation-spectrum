import ExcitationUpperBound.Analysis.Coherent.CoherentJointResolutions
import ExcitationUpperBound.Analysis.Coherent.CoherentCutoffParseval

/-! Exact physical mass and kinetic resolutions: finite Gaussian integration
and cutoff Parseval, followed by the original electron localization identity. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

theorem finiteLocalizedCoherentGraphSection_physical_component_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L α : ℝ) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace)
    (hG : (cutoff Spatial.Bosons.Sector N).compLp (G.val (SobolevMultiIndex.zero 1)) = G.val (SobolevMultiIndex.zero 1))
    (y : Spatial.EuclideanSpace3) (β : SobolevMultiIndex 1) :
    Integrable (fun z : Fin d → ℂ => ‖(finiteLocalizedCoherentGraphSection b L α N G (y,z)).val β‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ,
        ‖(finiteLocalizedCoherentGraphSection b L α N G (y,z)).val β‖^2) =
        ‖(localizedElectronSobolevGraph L G y).val β‖^2 := by
  have hbase := finiteLocalizedCoherentGraphSection_component_resolution b L α hα N G y β
  have hzero : (cutoff Spatial.Bosons.Sector N).compLpL 2 volume
      ((inverseFrameLocalizedElectronGraph b L G y).val (SobolevMultiIndex.zero 1)) =
      (inverseFrameLocalizedElectronGraph b L G y).val (SobolevMultiIndex.zero 1) := by
    rw [inverseFrameLocalizedElectronGraph_zero]
    exact inverseFrameLocalizedElectronState_cutoff b L N _ hG y
  have hβ := residualElectronSobolev_cutoff_components b N (inverseFrameLocalizedElectronGraph b L G y) hzero β
  refine ⟨hbase.1,hbase.2.trans ?_⟩
  change (∑ h ∈ finiteModeHardOccupations d N, ‖(finiteModeElectronCoefficientCLM b h).compLpL 2 volume
    ((inverseFrameLocalizedElectronGraph b L G y).val β)‖^2) = _
  rw [finiteModeElectronCoefficient_cutoff_norm_sq b N _ hβ,
    inverseFrameLocalizedElectronGraph_component_norm]

theorem originalLocalizedCoherentSection_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L α : ℝ) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace)
    (hG : (cutoff Spatial.Bosons.Sector N).compLp (G.val (SobolevMultiIndex.zero 1)) = G.val (SobolevMultiIndex.zero 1))
    (y : Spatial.EuclideanSpace3) :
    Integrable (fun z : Fin d → ℂ => ‖originalLocalizedCoherentSection b L α (G.val (SobolevMultiIndex.zero 1)) y z‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ,
        ‖originalLocalizedCoherentSection b L α (G.val (SobolevMultiIndex.zero 1)) y z‖^2) =
        ‖electronLocalization L y (G.val (SobolevMultiIndex.zero 1))‖^2 := by
  have h := finiteLocalizedCoherentGraphSection_physical_component_resolution b L α hα N G hG y (SobolevMultiIndex.zero 1)
  simpa only [finiteLocalizedCoherentGraphSection_zero_eq_original b L α N G hG y,
    localizedElectronSobolevGraph_zero] using h

theorem finiteLocalizedCoherentGraphSection_kinetic_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L α : ℝ) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace)
    (hG : (cutoff Spatial.Bosons.Sector N).compLp (G.val (SobolevMultiIndex.zero 1)) = G.val (SobolevMultiIndex.zero 1))
    (y : Spatial.EuclideanSpace3) :
    Integrable (fun z : Fin d → ℂ => ∑ j : Fin 3,
      ‖(finiteLocalizedCoherentGraphSection b L α N G (y,z)).val (sobolevFirstIndex j)‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, ∑ j : Fin 3,
        ‖(finiteLocalizedCoherentGraphSection b L α N G (y,z)).val (sobolevFirstIndex j)‖^2) =
        ∑ j : Fin 3, ‖(localizedElectronSobolevGraph L G y).val (sobolevFirstIndex j)‖^2 := by
  have h (j : Fin 3) := finiteLocalizedCoherentGraphSection_physical_component_resolution b L α hα N G hG y (sobolevFirstIndex j)
  refine ⟨integrable_finsetSum _ (fun j _ => (h j).1),?_⟩
  rw [integral_finsetSum _ (fun j _ => (h j).1),Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => (h j).2)

theorem continuous_originalLocalizedCoherentSection_on_cutoff
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L α : ℝ) (N : ℕ)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace)
    (hG : (cutoff Spatial.Bosons.Sector N).compLp (G.val (SobolevMultiIndex.zero 1)) = G.val (SobolevMultiIndex.zero 1)) :
    Continuous (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) =>
      originalLocalizedCoherentSection b L α (G.val (SobolevMultiIndex.zero 1)) p.1 p.2) := by
  have hc := (residualElectronComponentCLM (SobolevMultiIndex.zero 1)).continuous.comp
    (continuous_finiteLocalizedCoherentGraphSection b L α N G)
  exact hc.congr (fun p => by
    change (finiteLocalizedCoherentGraphSection b L α N G p).val (SobolevMultiIndex.zero 1) = _
    exact finiteLocalizedCoherentGraphSection_zero_eq_original b L α N G hG p.1 p.2)

/-- The original two-parameter coherent mass is genuinely integrable, and its
normalized integral is the original physical electron–phonon mass. -/
theorem originalLocalizedCoherentSection_joint_mass_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace)
    (hG : (cutoff Spatial.Bosons.Sector N).compLp (G.val (SobolevMultiIndex.zero 1)) = G.val (SobolevMultiIndex.zero 1)) :
    Integrable (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) =>
      ‖originalLocalizedCoherentSection b L α (G.val (SobolevMultiIndex.zero 1)) p.1 p.2‖^2)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) ∧
      (α^2/Real.pi)^d * (∫ p : Spatial.EuclideanSpace3 × (Fin d → ℂ),
        ‖originalLocalizedCoherentSection b L α (G.val (SobolevMultiIndex.zero 1)) p.1 p.2‖^2
          ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) = ‖G.val (SobolevMultiIndex.zero 1)‖^2 := by
  let C : ℝ := (α^2/Real.pi)^d
  let f (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) : ℝ :=
    ‖originalLocalizedCoherentSection b L α (G.val (SobolevMultiIndex.zero 1)) p.1 p.2‖^2
  have hC : 0 < C := by dsimp [C]; positivity
  have hg (y) := originalLocalizedCoherentSection_resolution b L α hα N G hG y
  have hinner (y : Spatial.EuclideanSpace3) : (∫ z : Fin d → ℂ, f (y,z)) =
      C⁻¹ * ‖electronLocalization L y (G.val (SobolevMultiIndex.zero 1))‖^2 :=
    ((inv_mul_eq_iff_eq_mul₀ hC.ne').mpr (hg y).2.symm).symm
  have hnorm (y : Spatial.EuclideanSpace3) : (∫ z : Fin d → ℂ, ‖f (y,z)‖) =
      C⁻¹ * ‖electronLocalization L y (G.val (SobolevMultiIndex.zero 1))‖^2 := by
    simpa only [f,Real.norm_eq_abs,abs_pow,abs_norm] using hinner y
  have hmass := electronLocalization_mass_resolution L hL (G.val (SobolevMultiIndex.zero 1))
  have hfc : Continuous f := (continuous_originalLocalizedCoherentSection_on_cutoff b L α N G hG).norm.pow 2
  have hi : Integrable f ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
    apply (integrable_prod_iff hfc.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun y => (hg y).1),?_⟩
    simp_rw [hnorm]
    exact hmass.1.const_mul _
  refine ⟨hi,?_⟩
  change C * (∫ p, f p ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) = _
  rw [integral_prod _ hi]
  simp_rw [hinner]
  rw [integral_const_mul,← mul_assoc,mul_inv_cancel₀ hC.ne',one_mul,hmass.2]

end Spatial.Analysis

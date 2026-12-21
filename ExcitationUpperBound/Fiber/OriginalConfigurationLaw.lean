import ExcitationUpperBound.Analysis.L2DensityMeasure
import StrongCoupling.Spatial.Fock.HilbertValuedSectors
import StrongCoupling.Spatial.Fock.Bochner
import Mathlib.MeasureTheory.Measure.Sum
noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- The ORIGINAL particle-configuration carrier, including its empty product. -/
abbrev OriginalConfiguration := Sigma Spatial.Bosons.Coordinates

theorem originalConfiguration_sigmaMk_measurable (n : ℕ) :
    Measurable (Sigma.mk n : Spatial.Bosons.Coordinates n → OriginalConfiguration) := by
  apply Measurable.of_le_map
  exact iInf_le _ n

/-- The previously verified physical-sector / Fubini unitary; no new Fock
carrier or domain is introduced. The coefficient is the ORIGINAL electron L2. -/
def originalConfigurationKernel (u : Spatial.Bosons.ElectronPhononSpace) (n : ℕ) : Spatial.Bosons.KernelSector ElectronL2 n :=
  (physicalSectorKernel n ((Spatial.Bosons.electronBosonUnitary.symm u) n) : Spatial.Bosons.KernelSector ElectronL2 n)

theorem originalConfigurationKernel_norm (u : Spatial.Bosons.ElectronPhononSpace) (n : ℕ) :
    ‖originalConfigurationKernel u n‖ = ‖(Spatial.Bosons.electronBosonUnitary.symm u) n‖ :=
  (physicalSectorKernel n).norm_map _

theorem originalConfigurationKernel_sq_summable (u : Spatial.Bosons.ElectronPhononSpace) :
    Summable (fun n => ‖originalConfigurationKernel u n‖^2) := by
  have hs := (memℓp_two_iff_sq _).mp (lp.memℓp (Spatial.Bosons.electronBosonUnitary.symm u))
  simpa only [originalConfigurationKernel_norm] using hs

theorem originalConfigurationKernel_sq_sum (u : Spatial.Bosons.ElectronPhononSpace) :
    (∑' n, ‖originalConfigurationKernel u n‖^2) = ‖u‖^2 := by
  calc
    _ = ∑' n, ‖(Spatial.Bosons.electronBosonUnitary.symm u) n‖^2 :=
      tsum_congr (fun n => by rw [originalConfigurationKernel_norm])
    _ = ‖Spatial.Bosons.electronBosonUnitary.symm u‖^2 := (lp_norm_sq _).symm
    _ = ‖u‖^2 := by rw [LinearIsometryEquiv.norm_map]

def originalConfigurationSectorMeasure (u : Spatial.Bosons.ElectronPhononSpace) (n : ℕ) : Measure (Spatial.Bosons.Coordinates n) :=
  l2DensityMeasure (sectorMeasure n) (originalConfigurationKernel u n)

def originalConfigurationMeasure (u : Spatial.Bosons.ElectronPhononSpace) : Measure OriginalConfiguration :=
  Measure.sum (fun n => Measure.map (Sigma.mk n) (originalConfigurationSectorMeasure u n))

theorem originalConfigurationSectorMap_univ (u : Spatial.Bosons.ElectronPhononSpace) (n : ℕ) :
    (Measure.map (Sigma.mk n : Spatial.Bosons.Coordinates n → OriginalConfiguration)
      (originalConfigurationSectorMeasure u n)) univ = ENNReal.ofReal (‖originalConfigurationKernel u n‖^2) := by
  rw [Measure.map_apply (originalConfiguration_sigmaMk_measurable n) MeasurableSet.univ,preimage_univ]
  exact l2DensityMeasure_univ _ _

theorem originalConfigurationMeasure_univ (u : Spatial.Bosons.ElectronPhononSpace) :
    originalConfigurationMeasure u univ = ENNReal.ofReal (‖u‖^2) := by
  rw [originalConfigurationMeasure,Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [originalConfigurationSectorMap_univ]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg ‖originalConfigurationKernel u n‖)
    (originalConfigurationKernel_sq_summable u),originalConfigurationKernel_sq_sum]

instance (u : Spatial.Bosons.ElectronPhononSpace) : IsFiniteMeasure (originalConfigurationMeasure u) where
  measure_univ_lt_top := by rw [originalConfigurationMeasure_univ]; exact ENNReal.ofReal_lt_top

theorem originalConfigurationMeasure_isProbability (u : Spatial.Bosons.ElectronPhononSpace) (hu : ‖u‖ = 1) :
    IsProbabilityMeasure (originalConfigurationMeasure u) where
  measure_univ := by rw [originalConfigurationMeasure_univ,hu,one_pow,ENNReal.ofReal_one]

theorem originalConfigurationKernel_of_cutoff (u : Spatial.Bosons.ElectronPhononSpace) (N : ℕ)
    (hu : (cutoff Spatial.Bosons.Sector N).compLp u = u) (n : ℕ) (hn : N < n) : originalConfigurationKernel u n = 0 := by
  have he := congrArg (bochnerCoordinate volume Spatial.Bosons.Sector n) hu
  rw [bochnerCoordinate_cutoff,if_neg (Nat.not_le.mpr hn)] at he
  have hγ : (Spatial.Bosons.electronBosonUnitary.symm u) n = 0 :=
    (bochnerUnitary_symm_coordinate volume Spatial.Bosons.Sector u n).trans he.symm
  simp only [originalConfigurationKernel,hγ,map_zero,ZeroMemClass.coe_zero]

theorem originalConfigurationMeasure_cutoff (u : Spatial.Bosons.ElectronPhononSpace) (N : ℕ)
    (hu : (cutoff Spatial.Bosons.Sector N).compLp u = u) :
    originalConfigurationMeasure u {c | N < c.1} = 0 := by
  have hs : MeasurableSet {c : OriginalConfiguration | N < c.1} := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    change MeasurableSet {Y : Spatial.Bosons.Coordinates n | N < n}
    by_cases hn : N < n <;> simp [hn]
  rw [originalConfigurationMeasure,Measure.sum_apply _ hs]
  apply tsum_eq_zero_iff.mpr
  intro n
  rw [Measure.map_apply (originalConfiguration_sigmaMk_measurable n) hs]
  by_cases hn : N < n
  · rw [originalConfigurationSectorMeasure,originalConfigurationKernel_of_cutoff u N hu n hn,
      l2DensityMeasure_zero]
    rfl
  · have he : (Sigma.mk n : Spatial.Bosons.Coordinates n → OriginalConfiguration) ⁻¹' {c | N < c.1} = ∅ := by
      ext Y
      simp [hn]
    rw [he,measure_empty]

end Spatial.Analysis

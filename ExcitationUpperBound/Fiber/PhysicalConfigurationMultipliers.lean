import ExcitationUpperBound.Fiber.OriginalConfigurationLaw
import StrongCoupling.Spatial.Fock.FiberFields
import StrongCoupling.Spatial.Fourier.PhononMomentum
import StrongCoupling.Spatial.Fourier.Multipliers
import ExcitationUpperBound.Analysis.LpTranslations
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

def originalKernelSectorMap (n : ℕ) : Spatial.Bosons.ElectronSector n →L[ℂ] Spatial.Bosons.KernelSector ElectronL2 n :=
  (kernelFixedInclusion (E := ElectronL2) n).toContinuousLinearMap.comp
    (physicalSectorKernel n).toContinuousLinearEquiv.toContinuousLinearMap

def originalKernelMultiplier (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (hm : ∀ n, Measurable (m n))
    (C : ℝ) (hb : ∀ n Y, |m n Y| ≤ C) (n : ℕ) :
    Spatial.Bosons.KernelSector ElectronL2 n →L[ℂ] Spatial.Bosons.KernelSector ElectronL2 n :=
  boundedMultiplier (E := ElectronL2) (μ := sectorMeasure n) (fun Y => (m n Y:ℂ))
    (Complex.continuous_ofReal.measurable.comp (hm n))
    (ae_of_all _ (fun Y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb n Y))

theorem originalKernelMultiplier_ae (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (hm : ∀ n, Measurable (m n))
    (C : ℝ) (hb : ∀ n Y, |m n Y| ≤ C) (n : ℕ) (v : Spatial.Bosons.KernelSector ElectronL2 n) :
    (fun Y => (m n Y:ℂ) • v Y) =ᵐ[sectorMeasure n] originalKernelMultiplier m hm C hb n v :=
  boundedMultiplier_ae _ _ _ _

theorem originalKernelSectorMap_tensor (n : ℕ) (γ : ElectronL2) (u : Spatial.Bosons.Sector n) :
    originalKernelSectorMap n (tensorEmbedding volume γ u) =
      tensorEmbedding (sectorMeasure n) (SpatialInteraction.physicalSector n u) γ := by
  change (physicalSectorKernel n ((ContinuousLinearMap.toSpanSingleton ℂ u).compLp γ) : Spatial.Bosons.KernelSector ElectronL2 n) = _
  simpa only [ordinarySectorKernel_physicalSector] using fiberPhysicalSectorKernel_tensor n γ u

theorem originalKernelMultiplier_tensor (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (hm : ∀ n, Measurable (m n))
    (C : ℝ) (hb : ∀ n Y, |m n Y| ≤ C)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, m n (fun i => Y (τ i)) = m n Y)
    (n : ℕ) (γ : ElectronL2) (u : Spatial.Bosons.Sector n) :
    originalKernelMultiplier m hm C hb n (tensorEmbedding (sectorMeasure n) (SpatialInteraction.physicalSector n u) γ) =
      tensorEmbedding (sectorMeasure n) (SpatialInteraction.physicalSector n (SpatialInteraction.boundedFockSector m hm C hb hp n u)) γ := by
  apply Lp.ext
  filter_upwards [originalKernelMultiplier_ae m hm C hb n
      (tensorEmbedding (sectorMeasure n) (SpatialInteraction.physicalSector n u) γ),
    tensorEmbedding_ae (sectorMeasure n) (SpatialInteraction.physicalSector n u) γ,
    SpatialInteraction.boundedFockSector_ae m hm C hb hp n u,
    tensorEmbedding_ae (sectorMeasure n) (SpatialInteraction.physicalSector n (SpatialInteraction.boundedFockSector m hm C hb hp n u)) γ]
    with Y hM hIn hPhys hOut
  calc
    _ = (m n Y:ℂ) • (tensorEmbedding (sectorMeasure n) (SpatialInteraction.physicalSector n u) γ) Y := hM.symm
    _ = (m n Y:ℂ) • ((SpatialInteraction.physicalSector n u) Y • γ) := congrArg (fun z => (m n Y:ℂ) • z) hIn
    _ = ((m n Y:ℂ) • (SpatialInteraction.physicalSector n u) Y) • γ := by simp only [smul_smul,smul_eq_mul]
    _ = (SpatialInteraction.physicalSector n (SpatialInteraction.boundedFockSector m hm C hb hp n u)) Y • γ :=
      congrArg (fun z : ℂ => z • γ) hPhys
    _ = _ := hOut.symm

theorem originalKernelSectorMap_multiplier_tensor (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (hm : ∀ n, Measurable (m n))
    (C : ℝ) (hb : ∀ n Y, |m n Y| ≤ C)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, m n (fun i => Y (τ i)) = m n Y)
    (n : ℕ) (γ : ElectronL2) (u : Spatial.Bosons.Sector n) :
    originalKernelSectorMap n (amplify volume (SpatialInteraction.boundedFockSector m hm C hb hp n)
      (tensorEmbedding volume γ u)) =
      originalKernelMultiplier m hm C hb n (originalKernelSectorMap n (tensorEmbedding volume γ u)) := by
  calc
    _ = originalKernelSectorMap n (tensorEmbedding volume γ (SpatialInteraction.boundedFockSector m hm C hb hp n u)) :=
      congrArg (originalKernelSectorMap n) (amplify_tensor volume (SpatialInteraction.boundedFockSector m hm C hb hp n) γ u)
    _ = tensorEmbedding (sectorMeasure n) (SpatialInteraction.physicalSector n (SpatialInteraction.boundedFockSector m hm C hb hp n u)) γ :=
      originalKernelSectorMap_tensor n γ _
    _ = originalKernelMultiplier m hm C hb n (tensorEmbedding (sectorMeasure n) (SpatialInteraction.physicalSector n u) γ) :=
      (originalKernelMultiplier_tensor m hm C hb hp n γ u).symm
    _ = _ := congrArg (originalKernelMultiplier m hm C hb n) (originalKernelSectorMap_tensor n γ u).symm

/-- Exact covariance on EVERY original electron-sector vector. Pure tensors
are an intermediate proof step discharged by the original Lp induction. -/
theorem originalKernelSectorMap_multiplier (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (hm : ∀ n, Measurable (m n))
    (C : ℝ) (hb : ∀ n Y, |m n Y| ≤ C)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, m n (fun i => Y (τ i)) = m n Y)
    (n : ℕ) (v : Spatial.Bosons.ElectronSector n) :
    originalKernelSectorMap n (amplify volume (SpatialInteraction.boundedFockSector m hm C hb hp n) v) =
      originalKernelMultiplier m hm C hb n (originalKernelSectorMap n v) := by
  let A : Spatial.Bosons.ElectronSector n →L[ℂ] Spatial.Bosons.KernelSector ElectronL2 n := (originalKernelSectorMap n).comp (amplify volume (SpatialInteraction.boundedFockSector m hm C hb hp n))
  let B : Spatial.Bosons.ElectronSector n →L[ℂ] Spatial.Bosons.KernelSector ElectronL2 n := (originalKernelMultiplier m hm C hb n).comp (originalKernelSectorMap n)
  have ht (γ : ElectronL2) (u : Spatial.Bosons.Sector n) :
      A (tensorEmbedding volume γ u) = B (tensorEmbedding volume γ u) :=
    originalKernelSectorMap_multiplier_tensor m hm C hb hp n γ u
  change A v = B v
  apply Lp.induction (p := 2) (μ := (volume : Measure Spatial.EuclideanSpace3)) (by norm_num)
    (fun v => A v = B v) ?_ ?_ (isClosed_eq A.continuous B.continuous) v
  · intro u S hS hSf
    change A (indicatorConstLp 2 hS hSf.ne u) = B (indicatorConstLp 2 hS hSf.ne u)
    have he : tensorEmbedding volume (indicatorConstLp 2 hS hSf.ne (1:ℂ)) u =
        indicatorConstLp 2 hS hSf.ne u := by
      rw [tensorEmbedding_apply,compLp_indicatorConst]
      simp
    calc
      _ = A (tensorEmbedding volume (indicatorConstLp 2 hS hSf.ne (1:ℂ)) u) := congrArg A he.symm
      _ = B (tensorEmbedding volume (indicatorConstLp 2 hS hSf.ne (1:ℂ)) u) := ht _ u
      _ = _ := congrArg B he
  · intro f g hfm hgm _ hf hg
    exact (A.map_add (hfm.toLp f) (hgm.toLp g)).trans
      ((congrArg₂ (fun (a b : Spatial.Bosons.KernelSector ElectronL2 n) => a+b) hf hg).trans
        (B.map_add (hfm.toLp f) (hgm.toLp g)).symm)

end Spatial.Analysis

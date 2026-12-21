import ExcitationUpperBound.Analysis.Riesz.RieszSobolevOperator
import Mathlib.MeasureTheory.Function.Holder

/-! The spatial factor of the response operator, using the original Riesz
extension and the exact inverse-square-root Fourier multiplier. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : ENNReal.HolderTriple 3 6 2 := ⟨by
  have h3 : ((3 : ℝ≥0) : ℝ≥0∞) = 3 := by norm_num
  have h6 : ((6 : ℝ≥0) : ℝ≥0∞) = 6 := by norm_num
  have h2 : ((2 : ℝ≥0) : ℝ≥0∞) = 2 := by norm_num
  calc
    (3 : ℝ≥0∞)⁻¹ + (6 : ℝ≥0∞)⁻¹ =
        (((3 : ℝ≥0)⁻¹ + (6 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      simp only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (3 : ℝ≥0) ≠ 0),
        ENNReal.coe_inv (by norm_num : (6 : ℝ≥0) ≠ 0), h3, h6]
    _ = (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by congr 1; norm_num
    _ = (2 : ℝ≥0∞)⁻¹ := by rw [ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), h2]⟩

/-- The genuine L² class of ψ I₁η, bundled as a bounded complex-linear map. -/
def hessianRieszProduct (ψ : E → ℂ) (hψ3 : MemLp ψ 3 (volume : Measure E)) :
    Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  (((ContinuousLinearMap.mul ℂ ℂ).holderL (volume : Measure E) 3 6 2) (hψ3.toLp ψ)).comp
    rieszSobolevOperator

lemma hessianRieszProduct_ae (ψ : E → ℂ) (hψ3 : MemLp ψ 3 (volume : Measure E))
    (η : Spatial.OnePhonon) :
    hessianRieszProduct ψ hψ3 η =ᵐ[volume] (fun x : E => ψ x * rieszSobolevOperator η x) := by
  have hh := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    (hψ3.toLp ψ) (rieszSobolevOperator η)
  change hessianRieszProduct ψ hψ3 η =ᵐ[volume]
    (fun x : E => hψ3.toLp ψ x * rieszSobolevOperator η x) at hh
  filter_upwards [hh, hψ3.coeFn_toLp] with x hx hψx
  exact hx.trans (congrArg (fun z : ℂ => z * rieszSobolevOperator η x) hψx)

lemma memLp_hessianRieszProduct (ψ : E → ℂ) (hψ3 : MemLp ψ 3 (volume : Measure E))
    (η : Spatial.OnePhonon) :
    MemLp (fun x : E => ψ x * rieszSobolevOperator η x) 2 (volume : Measure E) :=
  (Lp.memLp (hessianRieszProduct ψ hψ3 η)).ae_eq (hessianRieszProduct_ae ψ hψ3 η)

def hessianSmoothingWeight (p : E) : ℝ := (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹

lemma hessianSmoothingWeight_nonneg (p : E) : 0 ≤ hessianSmoothingWeight p :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

lemma hessianSmoothingWeight_le_one (p : E) : hessianSmoothingWeight p ≤ 1 := by
  have hs : (1 : ℝ) ≤ Real.sqrt (1 + ‖p‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])
  change (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ ≤ (1 : ℝ)
  simpa only [inv_one] using inv_anti₀ (by norm_num : (0 : ℝ) < 1) hs

private lemma measurable_hessianSmoothingSymbol :
    Measurable (fun p : E => (hessianSmoothingWeight p : ℂ)) := by
  unfold hessianSmoothingWeight
  fun_prop

private lemma hessianSmoothingSymbol_bound (p : E) : ‖(hessianSmoothingWeight p : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (hessianSmoothingWeight_nonneg p)]
  exact hessianSmoothingWeight_le_one p

def hessianFourierSmoothing : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  boundedMultiplier («E» := ℂ) (μ := (volume : Measure E))
    (fun p => (hessianSmoothingWeight p : ℂ)) measurable_hessianSmoothingSymbol
      (Eventually.of_forall hessianSmoothingSymbol_bound)

lemma hessianFourierSmoothing_ae (f : Spatial.OnePhonon) :
    hessianFourierSmoothing f =ᵐ[volume] (fun p : E => hessianSmoothingWeight p • f p) := by
  have hh := boundedMultiplier_ae (fun p : E => (hessianSmoothingWeight p : ℂ))
    measurable_hessianSmoothingSymbol (Eventually.of_forall hessianSmoothingSymbol_bound) f
  filter_upwards [hh] with p hp
  exact hp.symm.trans (RCLike.real_smul_eq_coe_smul (K := ℂ) («E» := ℂ)
    (hessianSmoothingWeight p) (f p)).symm

/-- The Fourier image of the spatial factor B=(1−Δ)^(-1/2) Mψ I₁. -/
def hessianFourierFactor (ψ : E → ℂ) (hψ3 : MemLp ψ 3 (volume : Measure E)) :
    Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  hessianFourierSmoothing.comp (((physicalFourierUnitary (H := ℂ)).toLinearIsometry.toContinuousLinearMap).comp
    (hessianRieszProduct ψ hψ3))

/-- The actual bounded spatial operator, on the original one-phonon space. -/
def hessianSpatialFactor (ψ : E → ℂ) (hψ3 : MemLp ψ 3 (volume : Measure E)) :
    Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  ((physicalFourierUnitary (H := ℂ)).symm.toLinearIsometry.toContinuousLinearMap).comp
    (hessianFourierFactor ψ hψ3)

lemma physicalFourier_hessianSpatialFactor (ψ : E → ℂ)
    (hψ3 : MemLp ψ 3 (volume : Measure E)) (η : Spatial.OnePhonon) :
    physicalFourierUnitary (H := ℂ) (hessianSpatialFactor ψ hψ3 η) = hessianFourierFactor ψ hψ3 η := by
  change physicalFourierUnitary (H := ℂ)
    ((physicalFourierUnitary (H := ℂ)).symm (hessianFourierFactor ψ hψ3 η)) = _
  exact LinearIsometryEquiv.apply_symm_apply _ _

end Spatial.Analysis

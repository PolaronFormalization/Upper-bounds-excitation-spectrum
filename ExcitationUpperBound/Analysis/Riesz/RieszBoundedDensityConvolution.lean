import ExcitationUpperBound.Analysis.Riesz.RieszKernelUnitSplit
import Mathlib.Analysis.Convolution
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

def rieszBoundedDensityConvolution (ρ : Spatial.EuclideanSpace3 → ℝ)
    (y : Spatial.EuclideanSpace3) : ℝ := ∫ z, rieszKernelOne z*ρ (y-z)

theorem integrable_rieszBoundedDensityConvolution
    (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : Integrable ρ volume)
    (A : ℝ) (hA : ∀ x, |ρ x| ≤ A) (y : Spatial.EuclideanSpace3) :
    Integrable (fun z => rieszKernelOne z*ρ (y-z)) volume := by
  have ht := ((volume : Measure Spatial.EuclideanSpace3).measurePreserving_sub_left y).integrable_comp_of_integrable hρ
  change Integrable (fun z => ρ (y-z)) volume at ht
  have hn : Integrable (fun z => rieszKernelOneNear z*ρ (y-z)) volume :=
    integrable_rieszKernelOneNear.mul_bdd ht.aestronglyMeasurable
      (Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using hA (y-z)))
  have hf : Integrable (fun z => rieszKernelOneFar z*ρ (y-z)) volume :=
    ht.bdd_mul measurable_rieszKernelOneFar.aestronglyMeasurable
      (Eventually.of_forall rieszKernelOneFar_norm_bound)
  have he : (fun z => rieszKernelOne z*ρ (y-z))=
      (fun z => rieszKernelOneNear z*ρ (y-z))+(fun z => rieszKernelOneFar z*ρ (y-z)) := by
    funext z
    rw [Pi.add_apply,rieszKernelOne_unit_split,add_mul]
  rw [he]
  exact hn.add hf

end Spatial.Analysis

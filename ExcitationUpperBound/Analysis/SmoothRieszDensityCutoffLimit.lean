import ExcitationUpperBound.Analysis.SmoothRieszDensityCutoff
import ExcitationUpperBound.Analysis.Riesz.RieszBoundedDensityConvolution
import ExcitationUpperBound.Analysis.Riesz.RieszTestConvolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff
namespace Spatial.Analysis

theorem smoothRieszDensityCutoff_asRepresentative (ρ : Spatial.EuclideanSpace3 → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (R : ℝ) (hR : 0 < R) (x : Spatial.EuclideanSpace3) :
    (smoothRieszDensityCutoff ρ hρ R hR).val x=cutoffRepresentative R (fun z => (ρ z:ℂ)) x := by
  rw [smoothRieszDensityCutoff_apply,cutoffRepresentative,Complex.ofReal_mul]

theorem tendsto_smoothRieszDensityCutoff_convolution (ρ : Spatial.EuclideanSpace3 → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hiρ : Integrable ρ volume) (A : ℝ) (hA : ∀ x, |ρ x| ≤ A)
    (y : Spatial.EuclideanSpace3) :
    Tendsto (fun n : ℕ => rieszTestConvolution (smoothRieszDensityCutoff ρ hρ ((n:ℝ)+1) (by positivity)) y)
      atTop (𝓝 ((rieszBoundedDensityConvolution ρ y:ℝ):ℂ)) := by
  let F (n : ℕ) (z : Spatial.EuclideanSpace3) : ℂ :=
    rieszKernelOne z • (smoothRieszDensityCutoff ρ hρ ((n:ℝ)+1) (by positivity)).val (y-z)
  let f (z : Spatial.EuclideanSpace3) : ℂ := ((rieszKernelOne z*ρ (y-z):ℝ):ℂ)
  have he (n : ℕ) (z : Spatial.EuclideanSpace3) : F n z=
      (spatialCutoff ((n:ℝ)+1) (y-z):ℂ)*f z := by
    dsimp only [F,f]
    rw [smoothRieszDensityCutoff_apply,Complex.real_smul]
    push_cast
    ring
  have hb (n : ℕ) : ∀ᵐ z ∂volume, ‖F n z‖ ≤ ‖rieszKernelOne z*ρ (y-z)‖ := by
    filter_upwards [] with z
    rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (spatialCutoff_nonneg _ _)]
    change spatialCutoff ((n:ℝ)+1) (y-z)*‖f z‖ ≤ _
    have hf : ‖f z‖=‖rieszKernelOne z*ρ (y-z)‖ := Complex.norm_real _
    rw [hf]
    exact (mul_le_mul_of_nonneg_right (spatialCutoff_le_one _ _) (norm_nonneg _)).trans_eq (one_mul _)
  have hl : ∀ᵐ z ∂volume, Tendsto (fun n => F n z) atTop (𝓝 (f z)) := by
    filter_upwards [] with z
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoffRepresentative_eventually_eq (fun x => (ρ x:ℂ)) (y-z)] with n hn
    dsimp only [F,f]
    rw [smoothRieszDensityCutoff_asRepresentative,hn,Complex.real_smul,←Complex.ofReal_mul]
  have hd := tendsto_integral_of_dominated_convergence
    (fun z => ‖rieszKernelOne z*ρ (y-z)‖)
    (fun n => (integrable_rieszTestConvolution_integrand
      (smoothRieszDensityCutoff ρ hρ ((n:ℝ)+1) (by positivity)) y).aestronglyMeasurable)
    (integrable_rieszBoundedDensityConvolution ρ hiρ A hA y).norm hb hl
  have hi : (∫ z, f z)=((rieszBoundedDensityConvolution ρ y:ℝ):ℂ) := integral_complex_ofReal
  rw [hi] at hd
  convert hd using 1 <;> rfl

end Spatial.Analysis

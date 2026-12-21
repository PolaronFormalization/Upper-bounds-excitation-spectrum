import ExcitationUpperBound.Analysis.CutoffLpApproximation
import ExcitationUpperBound.Analysis.CompactTestProfiles
noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff ENNReal
namespace Spatial.Analysis

def smoothRieszDensityCutoff (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (R : ℝ) (hR : 0 < R) : CompactSchwartzTest :=
  CompactSchwartzTest.ofRealFunction (fun x => spatialCutoff R x*ρ x)
    ((spatialCutoff_contDiff R).mul hρ) (spatialCutoff_hasCompactSupport hR).mul_right

theorem smoothRieszDensityCutoff_apply (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (R : ℝ) (hR : 0 < R) (x : Spatial.EuclideanSpace3) :
    (smoothRieszDensityCutoff ρ hρ R hR).val x=((spatialCutoff R x*ρ x:ℝ):ℂ) := rfl

theorem smoothRieszDensityCutoff_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (ρ : Spatial.EuclideanSpace3 → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hp : MemLp ρ p volume) (R : ℝ) (hR : 0 < R) :
    CompactSchwartzTest.toLp p (smoothRieszDensityCutoff ρ hρ R hR)=
      cutoffLp p R ((hp.ofReal (K := ℂ)).toLp (fun x => (ρ x:ℂ))) := by
  apply Lp.ext
  filter_upwards [CompactSchwartzTest.toLp_ae p (smoothRieszDensityCutoff ρ hρ R hR),
    cutoffLp_ae p R ((hp.ofReal (K := ℂ)).toLp (fun x => (ρ x:ℂ))),
    (hp.ofReal (K := ℂ)).coeFn_toLp] with x ht hc hu
  rw [ht,hc,smoothRieszDensityCutoff_apply,cutoffRepresentative,Complex.ofReal_mul]
  exact congrArg (fun z : ℂ => (spatialCutoff R x:ℂ)*z) hu.symm

theorem smoothRieszDensityCutoff_toLp_tendsto (p : ℝ≥0∞) [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hp : MemLp ρ p volume) :
    Tendsto (fun n : ℕ => CompactSchwartzTest.toLp p
      (smoothRieszDensityCutoff ρ hρ ((n:ℝ)+1) (by positivity))) atTop
      (𝓝 ((hp.ofReal (K := ℂ)).toLp (fun x => (ρ x:ℂ)))) := by
  have he : (fun n : ℕ => CompactSchwartzTest.toLp p
      (smoothRieszDensityCutoff ρ hρ ((n:ℝ)+1) (by positivity)))=
      (fun n : ℕ => cutoffLp p ((n:ℝ)+1) ((hp.ofReal (K := ℂ)).toLp (fun x => (ρ x:ℂ)))) :=
    funext (fun n => smoothRieszDensityCutoff_toLp p ρ hρ hp _ _)
  rw [he]
  exact cutoffLp_tendsto p hptop _

end Spatial.Analysis

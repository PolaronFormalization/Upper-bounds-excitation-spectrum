import ExcitationUpperBound.Trial.Electron.ElectronLocalizationFiniteFormCenter
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! Cauchy completion of the exact finite-form center derivative in the
original center-indexed L² space. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons

/-- Any convergent finite-form core approximation has a center-L² derivative
limit. The proof uses the exact finite-form IMS difference estimate. -/
theorem electronLocalizationFiniteFormCenterDerivative_limit (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (v : ℕ → Spatial.Bosons.FreeFormDomain) (u : Spatial.Bosons.FreeFormDomain)
    (hv : ∀ n, v n ∈ smoothFiniteFormCore)
    (hlim : Tendsto v atTop (𝓝 u)) :
    ∃ d : Lp Spatial.Bosons.ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3),
      Tendsto (fun n => electronLocalizationFiniteFormCenterDerivative L hL j (v n) (hv n))
        atTop (𝓝 d) := by
  let C : ℝ := L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume
  let K : ℝ := 1+C
  have hK : 0 ≤ K := by
    have hC : 0 ≤ C := mul_nonneg (sq_nonneg _)
      (integral_nonneg (fun z => sq_nonneg _))
    dsimp only [K]
    linarith
  obtain ⟨b, hb0, hb, hbt⟩ := cauchySeq_iff_le_tendsto_0.mp hlim.cauchySeq
  have hdc : CauchySeq (fun n =>
      electronLocalizationFiniteFormCenterDerivative L hL j (v n) (hv n)) := by
    apply cauchySeq_iff_le_tendsto_0.mpr
    refine ⟨fun n => K * b n, ?_, ?_, ?_⟩
    · intro n
      exact mul_nonneg hK (hb0 n)
    · intro n m N hn hm
      have hd := electronLocalizationFiniteFormCenterDerivative_sub_bound
        L hL j (v n) (v m) (hv n) (hv m)
      have hdist : dist (electronLocalizationFiniteFormCenterDerivative L hL j (v n) (hv n))
          (electronLocalizationFiniteFormCenterDerivative L hL j (v m) (hv m)) ≤
          K * dist (v n) (v m) := by
        simpa only [K, C, dist_eq_norm] using hd
      exact hdist.trans (mul_le_mul_of_nonneg_left (hb n m N hn hm) hK)
    · simpa only [mul_zero] using hbt.const_mul K
  exact cauchySeq_tendsto_of_complete hdc

end Spatial.Analysis

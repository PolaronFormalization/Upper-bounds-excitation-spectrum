import ExcitationUpperBound.Analysis.CutoffDerivativeMultipliers
import ExcitationUpperBound.Analysis.Sobolev.SobolevLeibnizIndices

/-! Norm convergence of the actual finite Leibniz sums for spatial cutoffs.
This statement needs no assumed Sobolev multiplier theorem. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology
namespace Spatial.Analysis

/-- The literal finite sum of actual bounded cutoff-derivative multipliers. -/
def cutoffLeibnizCoordinate {m : ℕ} (β : SobolevMultiIndex m)
    (R : ℝ) (hR : 0 < R) (g : SobolevAmbient m) : Spatial.OnePhonon :=
  ∑ γ ∈ β.lowerBox, β.chooseCoeff γ •
    spatialCutoffDerivativeMultiplier γ R hR (g (β.subIndex γ))

lemma cutoffLeibnizCoordinate_tendsto {m : ℕ} (β : SobolevMultiIndex m)
    (g : SobolevAmbient m) :
    Tendsto (fun n : ℕ => cutoffLeibnizCoordinate β ((n : ℝ) + 1) (by positivity) g)
      atTop (𝓝 (g β)) := by
  classical
  let T (γ : SobolevMultiIndex m) (n : ℕ) : Spatial.OnePhonon :=
    β.chooseCoeff γ • spatialCutoffDerivativeMultiplier γ ((n : ℝ) + 1)
      (by positivity) (g (β.subIndex γ))
  let L (γ : SobolevMultiIndex m) : Spatial.OnePhonon :=
    if γ = SobolevMultiIndex.zero m then g β else 0
  have hlim (γ : SobolevMultiIndex m) : Tendsto (T γ) atTop (𝓝 (L γ)) := by
    by_cases hγ : γ = SobolevMultiIndex.zero m
    · subst γ
      simpa only [T, L, ite_true, SobolevMultiIndex.chooseCoeff_zero, one_smul,
        SobolevMultiIndex.subIndex_zero, spatialCutoffDerivativeMultiplier_zero] using
        cutoffLp_tendsto 2 (by norm_num) (g β)
    · have hd : 0 < γ.degree := by
        by_contra hn
        exact hγ (γ.eq_zero_of_degree_eq_zero (Nat.eq_zero_of_not_pos hn))
      have hz : Tendsto (fun n : ℕ =>
          spatialCutoffDerivativeMultiplier γ ((n : ℝ) + 1) (by positivity)
            (g (β.subIndex γ))) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr
          (spatialCutoffDerivativeMultiplier_norm_tendsto_zero γ hd (g (β.subIndex γ)))
      simpa only [T, L, ite_eq_right hγ, smul_zero] using hz.const_smul (β.chooseCoeff γ)
  have hsum (s : Finset (SobolevMultiIndex m)) :
      Tendsto (fun n => ∑ γ ∈ s, T γ n) atTop (𝓝 (∑ γ ∈ s, L γ)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Spatial.OnePhonon)) atTop (𝓝 0))
    | @insert γ s hγ ih =>
      simpa only [Finset.sum_insert hγ] using (hlim γ).add ih
  have he : (∑ γ ∈ β.lowerBox, L γ) = g β := by
    simp [L, β.zero_mem_lowerBox]
  simpa only [he, T, cutoffLeibnizCoordinate] using hsum β.lowerBox

end Spatial.Analysis

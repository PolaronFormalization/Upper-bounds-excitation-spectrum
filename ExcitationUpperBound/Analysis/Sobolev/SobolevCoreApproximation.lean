import ExcitationUpperBound.Analysis.Sobolev.SobolevCutoff
import ExcitationUpperBound.Analysis.Sobolev.SobolevCompactMollification
import Mathlib.Analysis.SpecificLimits.Basic

/-! The explicit complex Sobolev core sequence, with the fixed cutoff and fixed radial mollifier.
The Sobolev space and compact-test inclusion are the existing verified carriers. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Spatial.Analysis

/-- The chosen compact representative at the fixed radius `n + 1`. -/
def sobolevCoreCutoffRepresentative (m n : ℕ) (g : SobolevWeakSpace m) :
    Spatial.EuclideanSpace3 → ℂ :=
  cutoffRepresentative ((n : ℝ) + 1) (g.val (SobolevMultiIndex.zero m))

lemma sobolevCoreCutoffRepresentative_integrable (m n : ℕ) (g : SobolevWeakSpace m) :
    Integrable (sobolevCoreCutoffRepresentative m n g) volume :=
  cutoffRepresentative_integrable 2 (by norm_num) (by positivity) _

lemma sobolevCoreCutoffRepresentative_hasCompactSupport (m n : ℕ) (g : SobolevWeakSpace m) :
    HasCompactSupport (sobolevCoreCutoffRepresentative m n g) :=
  cutoffRepresentative_hasCompactSupport (show 0 < (n : ℝ) + 1 by positivity) _

lemma sobolevCoreCutoffRepresentative_ae (m n : ℕ) (g : SobolevWeakSpace m) :
    (sobolevCutoff m ((n : ℝ) + 1) (by positivity) g).val (SobolevMultiIndex.zero m)
      =ᵐ[volume] sobolevCoreCutoffRepresentative m n g := by
  rw [sobolevCutoff_zeroth]
  exact cutoffLp_ae 2 ((n : ℝ) + 1) _

/-- The actual compact test used at radius `n + 1` and positive mollifier scale `ε`. -/
def sobolevCoreMollifiedTest (m n : ℕ) (ε : ℝ) (hε : 0 < ε) (g : SobolevWeakSpace m) :
    CompactSchwartzTest :=
  compactMollification ε hε (sobolevCoreCutoffRepresentative m n g)
    (sobolevCoreCutoffRepresentative_integrable m n g)
    (sobolevCoreCutoffRepresentative_hasCompactSupport m n g)

@[simp] lemma sobolevCoreMollifiedTest_apply (m n : ℕ) (ε : ℝ) (hε : 0 < ε)
    (g : SobolevWeakSpace m) (x : Spatial.EuclideanSpace3) :
    (sobolevCoreMollifiedTest m n ε hε g).val x =
      smoothConvolution (spatialMollifier ε)
        (cutoffRepresentative ((n : ℝ) + 1) (g.val (SobolevMultiIndex.zero m))) x := rfl

lemma sobolevCoreMollifiedTest_support (m n : ℕ) (ε : ℝ) (hε : 0 < ε)
    (g : SobolevWeakSpace m) :
    tsupport (sobolevCoreMollifiedTest m n ε hε g).val ⊆
      Metric.closedBall 0 (2 * ((n : ℝ) + 1) + ε) := by
  change tsupport (smoothConvolution (spatialMollifier ε)
    (sobolevCoreCutoffRepresentative m n g)) ⊆ _
  simpa only [add_comm] using compactMollification_support_closedBall ε hε
    (sobolevCoreCutoffRepresentative m n g)
    (sobolevCoreCutoffRepresentative_hasCompactSupport m n g)
    (2 * ((n : ℝ) + 1))
    (cutoffRepresentative_support (show 0 < (n : ℝ) + 1 by positivity) _)

/-- One explicitly constructed compact test sequence approximates the full weak derivative graph.
The mollifier scales and the error relative to the fixed cutoffs satisfy the source's strict bounds. -/
theorem exists_sobolevCore_approximation (m : ℕ) (g : SobolevWeakSpace m) :
    ∃ ε : ℕ → ℝ, ∃ hε : ∀ n, 0 < ε n, ∃ f : ℕ → CompactSchwartzTest,
      (∀ n, f n = sobolevCoreMollifiedTest m n (ε n) (hε n) g) ∧
      (∀ n, ε n < 1 / ((n : ℝ) + 1)) ∧
      (∀ n, ‖compactTestToSobolev m (f n) -
        sobolevCutoff m ((n : ℝ) + 1) (by positivity) g‖ < 1 / ((n : ℝ) + 1)) ∧
      Tendsto (fun n => compactTestToSobolev m (f n)) atTop (𝓝 g) := by
  classical
  have hex (n : ℕ) : ∃ ε : ℝ, ∃ hε : 0 < ε,
      ε < 1 / ((n : ℝ) + 1) ∧
      ‖compactTestToSobolev m (sobolevCoreMollifiedTest m n ε hε g) -
        sobolevCutoff m ((n : ℝ) + 1) (by positivity) g‖ ≤ (1 / ((n : ℝ) + 1)) / 2 := by
    have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact exists_compactMollification_sobolev_approximation m
      (sobolevCutoff m ((n : ℝ) + 1) (by positivity) g)
      (sobolevCoreCutoffRepresentative m n g)
      (sobolevCoreCutoffRepresentative_integrable m n g)
      (sobolevCoreCutoffRepresentative_hasCompactSupport m n g)
      (sobolevCoreCutoffRepresentative_ae m n g)
      ((1 / ((n : ℝ) + 1)) / 2) (1 / ((n : ℝ) + 1)) (half_pos hr) hr
  choose ε hε hscale herror using hex
  let f (n : ℕ) := sobolevCoreMollifiedTest m n (ε n) (hε n) g
  have herr (n : ℕ) : ‖compactTestToSobolev m (f n) -
      sobolevCutoff m ((n : ℝ) + 1) (by positivity) g‖ < 1 / ((n : ℝ) + 1) :=
    (herror n).trans_lt (half_lt_self (by positivity))
  refine ⟨ε, hε, f, fun _ => rfl, hscale, herr, ?_⟩
  have hb (n : ℕ) : ‖compactTestToSobolev m (f n) - g‖ ≤
      1 / ((n : ℝ) + 1) + ‖sobolevCutoff m ((n : ℝ) + 1) (by positivity) g - g‖ := by
    let G := sobolevCutoff m ((n : ℝ) + 1) (by positivity) g
    calc
      ‖compactTestToSobolev m (f n) - g‖ =
          ‖(compactTestToSobolev m (f n) - G) + (G - g)‖ := by congr 1; abel
      _ ≤ ‖compactTestToSobolev m (f n) - G‖ + ‖G - g‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (herr n).le le_rfl
  have hbound : Tendsto (fun n : ℕ =>
      1 / ((n : ℝ) + 1) + ‖sobolevCutoff m ((n : ℝ) + 1) (by positivity) g - g‖)
      atTop (𝓝 0) := by
    simpa only [zero_add] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add (norm_sobolevCutoff_sub_tendsto m g)
  have hnorm := squeeze_zero (fun n => norm_nonneg (compactTestToSobolev m (f n) - g)) hb hbound
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_eq_norm] using hnorm

/-- The existing inclusion of canonical compact tests has dense range in the complex Sobolev graph. -/
theorem denseRange_compactTestToSobolev (m : ℕ) : DenseRange (compactTestToSobolev m) := by
  intro g
  obtain ⟨_, _, f, _, _, _, ht⟩ := exists_sobolevCore_approximation m g
  exact mem_closure_of_tendsto ht (Eventually.of_forall (fun n => Set.mem_range_self (f n)))

end Spatial.Analysis

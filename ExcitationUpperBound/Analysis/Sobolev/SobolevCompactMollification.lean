import ExcitationUpperBound.Analysis.Sobolev.SobolevCompactTests
import ExcitationUpperBound.Analysis.Sobolev.SobolevWeakDerivatives
import ExcitationUpperBound.Analysis.Sobolev.SobolevMollification
import ExcitationUpperBound.Analysis.CompactMollification

/-! The fixed-kernel smoothing of a compactly supported Sobolev function is
an actual compact test, with the same derivative tuple in the weak graph. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

lemma compactTestToSobolev_zeroth (m : ℕ) (φ : CompactSchwartzTest) :
    (compactTestToSobolev m φ).val (SobolevMultiIndex.zero m) =
      CompactSchwartzTest.toLp 2 φ := by
  change CompactSchwartzTest.toLp 2 (sobolevTestDerivative (SobolevMultiIndex.zero m) φ) = _
  rw [sobolevTestDerivative_zero]

/-- The ordinary smooth convolution and graph-valued convolution agree as
Sobolev vectors, by the already proved uniqueness of weak derivatives. -/
lemma compactMollification_toSobolev (m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (g : SobolevWeakSpace m) (v : Spatial.EuclideanSpace3 → ℂ)
    (hv : Integrable v volume) (hc : HasCompactSupport v)
    (hrep : g.val (SobolevMultiIndex.zero m) =ᵐ[volume] v) :
    compactTestToSobolev m (compactMollification ε hε v hv hc) =
      sobolevMollification m ε hε g := by
  have h2 : MemLp v 2 volume := (Lp.memLp (g.val (SobolevMultiIndex.zero m))).ae_eq hrep
  have hclass : h2.toLp v = g.val (SobolevMultiIndex.zero m) := by
    apply Lp.ext
    exact h2.coeFn_toLp.trans hrep.symm
  apply sobolevWeakSpace_zeroth_injective m
  dsimp only
  rw [compactTestToSobolev_zeroth, sobolevMollification_coordinate,
    compactMollification_toLp 2 (by norm_num) ε hε v hv hc h2, hclass]

/-- A compactly supported representative admits actual compact smooth
approximants in graph norm, at an arbitrarily small positive mollifier scale. -/
theorem exists_compactMollification_sobolev_approximation (m : ℕ)
    (g : SobolevWeakSpace m) (v : Spatial.EuclideanSpace3 → ℂ)
    (hv : Integrable v volume) (hc : HasCompactSupport v)
    (hrep : g.val (SobolevMultiIndex.zero m) =ᵐ[volume] v)
    (δ r : ℝ) (hδ : 0 < δ) (hr : 0 < r) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ε < r ∧
      ‖compactTestToSobolev m (compactMollification ε hε v hv hc) - g‖ ≤ δ := by
  obtain ⟨η, hη, hbound⟩ := sobolevMollification_approximates m g δ hδ
  let ε := min η (r / 2)
  have hε : 0 < ε := lt_min hη (half_pos hr)
  refine ⟨ε, hε, (min_le_right _ _).trans_lt (half_lt_self hr), ?_⟩
  rw [compactMollification_toSobolev m ε hε g v hv hc hrep]
  exact hbound ε hε (min_le_left _ _)

end Spatial.Analysis

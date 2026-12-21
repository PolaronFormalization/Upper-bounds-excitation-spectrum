import ExcitationUpperBound.Analysis.HalfSpaceReflection
import ExcitationUpperBound.Analysis.CompactSchwartzTests
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Group.Bounded

/-! A compact C¹ odd function vanishes on the reflection plane and grows at
most linearly in the normal coordinate. This is the actual pointwise estimate
for the later shrinking-boundary cutoff argument; no trace assertion is used. -/
noncomputable section
open Set
open scoped InnerProductSpace NNReal
namespace Spatial.Analysis

/-- Oddness under the actual reflection forces the ordinary plane value zero. -/
lemma odd_normalReflection_vanishes_on_plane (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (f : Spatial.EuclideanSpace3 → ℂ)
    (hodd : ∀ x, f (normalReflection n x) = -f x)
    (x : Spatial.EuclideanSpace3) (hx : ⟪n, x⟫_ℝ = 0) : f x = 0 := by
  have he := hodd x
  rw [normalReflection_apply n hn, hx, mul_zero, zero_smul, sub_zero] at he
  exact CharZero.eq_neg_self_iff.mp he

/-- An actual compact C¹ odd function satisfies the required global linear
normal-coordinate bound, with a genuine finite constant. -/
theorem compactOdd_normalCoordinate_bound (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (f : Spatial.EuclideanSpace3 → ℂ) (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (hodd : ∀ x, f (normalReflection n x) = -f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Spatial.EuclideanSpace3, ‖f x‖ ≤ C * |⟪n, x⟫_ℝ| := by
  obtain ⟨C, hC⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg (fderiv ℝ f 0)).trans (hC 0)
  let bound : ℝ≥0 := ⟨C, hC0⟩
  have hLip : LipschitzWith bound f :=
    lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable (by simp))
      (fun x => by exact_mod_cast hC x)
  refine ⟨C, hC0, ?_⟩
  intro x
  let y := x - ⟪n, x⟫_ℝ • n
  have hy : ⟪n, y⟫_ℝ = 0 := by
    dsimp [y]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
    ring
  have hfy : f y = 0 := odd_normalReflection_vanishes_on_plane n hn f hodd y hy
  have hdist : dist x y = |⟪n, x⟫_ℝ| := by
    rw [dist_eq_norm]
    have he : x - y = ⟪n, x⟫_ℝ • n := by dsimp [y]; abel
    rw [he, norm_smul, Real.norm_eq_abs, hn, mul_one]
  have hb := hLip.dist_le_mul x y
  have hcoe : (bound : ℝ) = C := rfl
  rw [hcoe] at hb
  simpa only [hfy, dist_zero_right, hdist] using hb

/-- The source's compact smooth odd approximants have this actual bound. -/
theorem compactTestOdd_normalCoordinate_bound (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : CompactSchwartzTest) (hodd : ∀ x, φ.val (normalReflection n x) = -φ.val x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Spatial.EuclideanSpace3, ‖φ.val x‖ ≤ C * |⟪n, x⟫_ℝ| :=
  compactOdd_normalCoordinate_bound n hn φ.val (φ.val.smooth 1) φ.property hodd

end Spatial.Analysis

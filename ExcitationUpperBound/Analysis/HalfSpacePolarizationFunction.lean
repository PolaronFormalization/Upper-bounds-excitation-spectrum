import ExcitationUpperBound.Analysis.HalfSpaceReflection

/-! The source's actual pointwise polarization across an affine plane. -/
noncomputable section
open Classical
open Set
namespace Spatial.Analysis

def halfSpacePolarization (n : Spatial.EuclideanSpace3) (b : ℝ)
    (u : Spatial.EuclideanSpace3 → ℝ) (x : Spatial.EuclideanSpace3) : ℝ :=
  if x ∈ affinePositiveHalfSpace n b then max (u x) (u (halfSpaceReflection n b x))
    else min (u x) (u (halfSpaceReflection n b x))

lemma halfSpacePolarization_nonneg (n : Spatial.EuclideanSpace3) (b : ℝ)
    (u : Spatial.EuclideanSpace3 → ℝ) (hu : ∀ x, 0 ≤ u x) (x : Spatial.EuclideanSpace3) :
    0 ≤ halfSpacePolarization n b u x := by
  unfold halfSpacePolarization
  split_ifs
  · exact le_max_of_le_left (hu x)
  · exact le_min (hu x) (hu _)

lemma halfSpacePolarization_reflected_pair_sq (n : Spatial.EuclideanSpace3)
    (hn : ‖n‖ = 1) (b : ℝ) (u : Spatial.EuclideanSpace3 → ℝ)
    (x : Spatial.EuclideanSpace3) (hx : x ∈ affinePositiveHalfSpace n b) :
    halfSpacePolarization n b u x ^ 2 +
      halfSpacePolarization n b u (halfSpaceReflection n b x) ^ 2 =
      u x ^ 2 + u (halfSpaceReflection n b x) ^ 2 := by
  have hs := (halfSpaceReflection_mem_negative_iff n hn b x).mpr hx
  have hs' : halfSpaceReflection n b x ∉ affinePositiveHalfSpace n b := by
    change ¬ b < inner ℝ n (halfSpaceReflection n b x)
    change inner ℝ n (halfSpaceReflection n b x) < b at hs
    exact not_lt_of_gt hs
  simp only [halfSpacePolarization, if_pos hx, if_neg hs',
    halfSpaceReflection_involutive n b x]
  rcases le_total (u x) (u (halfSpaceReflection n b x)) with h | h
  · rw [max_eq_right h, min_eq_right h]
    ring
  · rw [max_eq_left h, min_eq_left h]

end Spatial.Analysis

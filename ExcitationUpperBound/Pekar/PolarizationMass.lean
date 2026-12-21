import ExcitationUpperBound.Analysis.Sobolev.SobolevPolarizationCoordinates
import ExcitationUpperBound.Analysis.HalfSpaceReflectionIntegral
import StrongCoupling.Spatial.Analysis.L2Quotient

/-! Actual affine pointwise polarization: measurability, square integrability,
paired density difference and mass. The final result specializes the mass
identity to the existing original Sobolev polarization graph. -/
noncomputable section
open Classical
open MeasureTheory Filter Set
namespace Spatial.Analysis

lemma measurable_halfSpacePolarization (n : Spatial.EuclideanSpace3) (b : ℝ)
    {u : Spatial.EuclideanSpace3 → ℝ} (hu : Measurable u) :
    Measurable (halfSpacePolarization n b u) := by
  have hr := hu.comp (halfSpaceReflection n b).toHomeomorph.measurable
  exact Measurable.ite (isOpen_affinePositiveHalfSpace n b).measurableSet
    (hu.max hr) (hu.min hr)

lemma halfSpacePolarization_sq_le (n : Spatial.EuclideanSpace3) (b : ℝ)
    (u : Spatial.EuclideanSpace3 → ℝ) (x : Spatial.EuclideanSpace3) :
    halfSpacePolarization n b u x ^ 2 ≤ u x ^ 2 + u (halfSpaceReflection n b x) ^ 2 := by
  unfold halfSpacePolarization
  split_ifs
  · rcases le_total (u x) (u (halfSpaceReflection n b x)) with h | h
    · rw [max_eq_right h]
      nlinarith [sq_nonneg (u x)]
    · rw [max_eq_left h]
      nlinarith [sq_nonneg (u (halfSpaceReflection n b x))]
  · rcases le_total (u x) (u (halfSpaceReflection n b x)) with h | h
    · rw [min_eq_left h]
      nlinarith [sq_nonneg (u (halfSpaceReflection n b x))]
    · rw [min_eq_right h]
      nlinarith [sq_nonneg (u x)]

lemma integrable_halfSpacePolarization_sq (n : Spatial.EuclideanSpace3) (b : ℝ)
    {u : Spatial.EuclideanSpace3 → ℝ} (hu : Measurable u)
    (h2 : Integrable (fun x => u x ^ 2) volume) :
    Integrable (fun x => halfSpacePolarization n b u x ^ 2) volume := by
  have hr := integrable_halfSpaceReflection_comp n b h2
  apply (h2.add hr).mono' ((measurable_halfSpacePolarization n b hu).pow_const 2).aestronglyMeasurable
  filter_upwards [] with x
  change ‖halfSpacePolarization n b u x ^ 2‖ ≤ u x ^ 2 + u (halfSpaceReflection n b x) ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact halfSpacePolarization_sq_le n b u x

theorem integral_halfSpacePolarization_sq (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (b : ℝ) {u : Spatial.EuclideanSpace3 → ℝ} (hu : Measurable u)
    (h2 : Integrable (fun x => u x ^ 2) volume) :
    (∫ x, halfSpacePolarization n b u x ^ 2) = ∫ x, u x ^ 2 := by
  rw [integral_halfSpaceReflection_pair n hn b (integrable_halfSpacePolarization_sq n b hu h2),
    integral_halfSpaceReflection_pair n hn b h2]
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n b).measurableSet
  intro x hx
  exact halfSpacePolarization_reflected_pair_sq n hn b u x hx

lemma halfSpacePolarization_density_difference (n : Spatial.EuclideanSpace3)
    (hn : ‖n‖ = 1) (b : ℝ) (u : Spatial.EuclideanSpace3 → ℝ)
    (hu : ∀ x, 0 ≤ u x) (x : Spatial.EuclideanSpace3)
    (hx : x ∈ affinePositiveHalfSpace n b) :
    halfSpacePolarization n b u x ^ 2 -
      halfSpacePolarization n b u (halfSpaceReflection n b x) ^ 2 =
        |u x ^ 2 - u (halfSpaceReflection n b x) ^ 2| := by
  have hs := (halfSpaceReflection_mem_negative_iff n hn b x).mpr hx
  have hnot : halfSpaceReflection n b x ∉ affinePositiveHalfSpace n b := by
    change ¬ b < inner ℝ n (halfSpaceReflection n b x)
    change inner ℝ n (halfSpaceReflection n b x) < b at hs
    linarith
  simp only [halfSpacePolarization, if_pos hx, if_neg hnot,
    halfSpaceReflection_involutive n b x]
  rcases le_total (u x) (u (halfSpaceReflection n b x)) with h | h
  · have hsq := (sq_le_sq₀ (hu x) (hu (halfSpaceReflection n b x))).mpr h
    rw [max_eq_right h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr hsq)]
    ring
  · have hsq := (sq_le_sq₀ (hu (halfSpaceReflection n b x)) (hu x)).mpr h
    rw [max_eq_left h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr hsq)]

/-- Exact preservation of mass on the existing real H¹ graph. -/
theorem sobolevNormalPolarization_mass (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (u : SobolevRealWeakSpace 1) :
    ‖(sobolevNormalPolarization n hn u).val (SobolevMultiIndex.zero 1)‖ ^ 2 =
      ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 := by
  let f : Spatial.EuclideanSpace3 → ℝ := fun x => (u.val (SobolevMultiIndex.zero 1) x).re
  have hf : Measurable f := Complex.measurable_re.comp
    (Lp.stronglyMeasurable (u.val (SobolevMultiIndex.zero 1))).measurable
  have h2 : Integrable (fun x => f x ^ 2) volume :=
    ((Lp.memLp (u.val (SobolevMultiIndex.zero 1))).re).integrable_sq
  rw [l2_norm_sq (𝕜 := ℂ), l2_norm_sq (𝕜 := ℂ)]
  calc
    (∫ x, ‖(sobolevNormalPolarization n hn u).val (SobolevMultiIndex.zero 1) x‖ ^ 2) =
        ∫ x, halfSpacePolarization n 0 f x ^ 2 := by
      apply integral_congr_ae
      filter_upwards [sobolevNormalPolarization_zeroth_ae n hn u] with x hx
      rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ = ∫ x, f x ^ 2 := integral_halfSpacePolarization_sq n hn 0 hf h2
    _ = ∫ x, ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [SobolevRealWeakSpace.coordinate_ae_real u (SobolevMultiIndex.zero 1)] with x hx
      have he : u.val (SobolevMultiIndex.zero 1) x =
          ((u.val (SobolevMultiIndex.zero 1) x).re : ℂ) := by
        apply Complex.ext <;> simp [hx]
      rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end Spatial.Analysis

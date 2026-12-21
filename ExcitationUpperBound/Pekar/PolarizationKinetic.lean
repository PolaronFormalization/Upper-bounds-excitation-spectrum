import ExcitationUpperBound.Pekar.PolarizationMass
import ExcitationUpperBound.Analysis.OrthogonalGradientEnergy
import ExcitationUpperBound.Analysis.Riesz.HomogeneousSobolevCompletion

/-! Kinetic preservation of the original Sobolev polarization. Reflection
acts on the whole gradient by its verified orthogonal coordinate mixing;
no assertion of parity of individual derivatives is used. -/
noncomputable section
open Classical
open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma halfSpacePolarization_reflected_pair_sum (n : Spatial.EuclideanSpace3)
    (hn : ‖n‖ = 1) (b : ℝ) (u : Spatial.EuclideanSpace3 → ℝ)
    (x : Spatial.EuclideanSpace3) :
    halfSpacePolarization n b u x + halfSpacePolarization n b u (halfSpaceReflection n b x) =
      u x + u (halfSpaceReflection n b x) := by
  by_cases hx : x ∈ affinePositiveHalfSpace n b
  · have hs := (halfSpaceReflection_mem_negative_iff n hn b x).mpr hx
    have hnot : halfSpaceReflection n b x ∉ affinePositiveHalfSpace n b := by
      change ¬ b < inner ℝ n (halfSpaceReflection n b x)
      change inner ℝ n (halfSpaceReflection n b x) < b at hs
      linarith
    simp only [halfSpacePolarization, if_pos hx, if_neg hnot,
      halfSpaceReflection_involutive n b x]
    rw [min_comm]
    exact max_add_min _ _
  · by_cases hs : halfSpaceReflection n b x ∈ affinePositiveHalfSpace n b
    · simp only [halfSpacePolarization, if_neg hx, if_pos hs,
        halfSpaceReflection_involutive n b x]
      rw [max_comm]
      exact min_add_max _ _
    · have hplane : x ∈ affineReflectionPlane n b := by
        have hneg : x ∉ affineNegativeHalfSpace n b :=
          fun h => hs ((halfSpaceReflection_mem_positive_iff n hn b x).mpr h)
        change ¬ b < inner ℝ n x at hx
        change ¬ inner ℝ n x < b at hneg
        change inner ℝ n x = b
        linarith
      have hfix := (halfSpaceReflection_fixed_iff n hn b x).mpr hplane
      rw [hfix]
      simp [halfSpacePolarization, hx, hfix]

private lemma normal_eq_affine_zero (n x : Spatial.EuclideanSpace3) :
    halfSpaceReflection n 0 x = normalReflection n x := by
  simp only [halfSpaceReflection_apply, zero_smul, sub_zero, add_zero]

/-- Reflection exchanges the two complementary polarized graph elements.
This equality of actual H¹ elements is proved through their zeroth classes. -/
theorem sobolevNormalPolarization_reflection (n : Spatial.EuclideanSpace3)
    (hn : ‖n‖ = 1) (u : SobolevRealWeakSpace 1) :
    sobolevRealOrthogonalIsometry (normalReflection n) (sobolevNormalPolarization n hn u) =
      u + sobolevRealOrthogonalIsometry (normalReflection n) u - sobolevNormalPolarization n hn u := by
  let R := sobolevRealOrthogonalIsometry (normalReflection n)
  let P := sobolevNormalPolarization n hn u
  let U := normalReflection n
  have hp := sobolevNormalPolarization_zeroth_ae n hn u
  have hpr := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae hp
  have he : SobolevRealWeakSpace.toComplex (R P) =
      SobolevRealWeakSpace.toComplex (u + R u - P) := by
    apply sobolevWeakSpace_zeroth_injective 1
    apply Lp.ext
    have hRP : (R P).val (SobolevMultiIndex.zero 1) =ᵐ[volume]
        fun x => P.val (SobolevMultiIndex.zero 1) (U x) := by
      rw [sobolevRealOrthogonalIsometry_zero]
      exact orthogonalPullback_ae U _
    have hRu : (R u).val (SobolevMultiIndex.zero 1) =ᵐ[volume]
        fun x => u.val (SobolevMultiIndex.zero 1) (U x) := by
      rw [sobolevRealOrthogonalIsometry_zero]
      exact orthogonalPullback_ae U _
    filter_upwards [hRP, hRu, hp, hpr,
      Lp.coeFn_sub (u.val (SobolevMultiIndex.zero 1) + (R u).val (SobolevMultiIndex.zero 1))
        (P.val (SobolevMultiIndex.zero 1)),
      Lp.coeFn_add (u.val (SobolevMultiIndex.zero 1)) ((R u).val (SobolevMultiIndex.zero 1)),
      SobolevRealWeakSpace.coordinate_ae_real u (SobolevMultiIndex.zero 1),
      (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae
        (SobolevRealWeakSpace.coordinate_ae_real u (SobolevMultiIndex.zero 1))]
        with x hRP hRu hp hpr hs ht hi hj
    change (R P).val (SobolevMultiIndex.zero 1) x =
      (u.val (SobolevMultiIndex.zero 1) + (R u).val (SobolevMultiIndex.zero 1) -
        P.val (SobolevMultiIndex.zero 1)) x
    simp only [Pi.sub_apply, Pi.add_apply] at hs ht
    change P.val (SobolevMultiIndex.zero 1) (U x) = _ at hpr
    rw [hs, ht, hRP, hRu, hp, hpr]
    have hv : u.val (SobolevMultiIndex.zero 1) x =
        ((u.val (SobolevMultiIndex.zero 1) x).re : ℂ) := by
      apply Complex.ext <;> simp [hi]
    have hw : u.val (SobolevMultiIndex.zero 1) (U x) =
        ((u.val (SobolevMultiIndex.zero 1) (U x)).re : ℂ) := by
      apply Complex.ext <;> simp [hj]
    have hsum := congrArg (fun r : ℝ => (r : ℂ))
      (halfSpacePolarization_reflected_pair_sum n hn 0
        (fun y => (u.val (SobolevMultiIndex.zero 1) y).re) x)
    simp only [Complex.ofReal_add, normal_eq_affine_zero] at hsum
    rw [hv, hw]
    simp only [Complex.ofReal_re]
    linear_combination hsum
  exact Subtype.ext (congrArg (fun g : SobolevWeakSpace 1 => g.val) he)

private def gradientEnergy (g : SobolevRealWeakSpace 1) : ℝ :=
  ∑ j : Fin 3, ‖g.val (sobolevFirstIndex j)‖ ^ 2

private def gradientDensity (g : SobolevRealWeakSpace 1) (x : Spatial.EuclideanSpace3) : ℝ :=
  ∑ j : Fin 3, ‖g.val (sobolevFirstIndex j) x‖ ^ 2

private lemma gradientDensity_integrable (g : SobolevRealWeakSpace 1) :
    Integrable (gradientDensity g) volume := by
  unfold gradientDensity
  apply integrable_finsetSum Finset.univ
  intro j _
  exact (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (g.val (sobolevFirstIndex j)))).mp
      (Lp.memLp (g.val (sobolevFirstIndex j)))

private lemma gradientEnergy_eq_integral (g : SobolevRealWeakSpace 1) :
    gradientEnergy g = ∫ x, gradientDensity g x := by
  unfold gradientEnergy gradientDensity
  rw [integral_finsetSum _ (fun j _ =>
    (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (g.val (sobolevFirstIndex j)))).mp
        (Lp.memLp (g.val (sobolevFirstIndex j))))]
  apply Finset.sum_congr rfl
  intro j _
  exact l2_norm_sq (𝕜 := ℂ) _

lemma sobolevRealOrthogonal_gradient_energy
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (u : SobolevRealWeakSpace 1) :
    (∑ j : Fin 3, ‖(sobolevRealOrthogonalIsometry U u).val (sobolevFirstIndex j)‖ ^ 2) =
      ∑ j : Fin 3, ‖u.val (sobolevFirstIndex j)‖ ^ 2 := by
  simp_rw [sobolevRealOrthogonalIsometry_first]
  rw [l2_sum_norm_sq_orthogonal_gradient_mix]
  apply Finset.sum_congr rfl
  intro j _
  rw [(orthogonalPullback U).norm_map]

theorem sobolevNormalPolarization_gradient_energy (n : Spatial.EuclideanSpace3)
    (hn : ‖n‖ = 1) (u : SobolevRealWeakSpace 1) :
    (∑ j : Fin 3, ‖(sobolevNormalPolarization n hn u).val (sobolevFirstIndex j)‖ ^ 2) =
      ∑ j : Fin 3, ‖u.val (sobolevFirstIndex j)‖ ^ 2 := by
  let R := sobolevRealOrthogonalIsometry (normalReflection n)
  let P := sobolevNormalPolarization n hn u
  let C := u + R u - P
  let M := sobolevMax u (R u)
  let m := sobolevMin u (R u)
  have hsum : u + R u = M + m := by
    dsimp only [M, m, sobolevMax, sobolevMin]
    abel
  have hC : R P = C := sobolevNormalPolarization_reflection n hn u
  have hcoords (β : SobolevMultiIndex 1) : C.val β =ᵐ[volume]
      fun x => M.val β x + m.val β x - P.val β x := by
    have he : C.val β = M.val β + m.val β - P.val β := by
      change (u + R u - P).val β = _
      rw [hsum]
      rfl
    rw [he]
    filter_upwards [Lp.coeFn_sub (M.val β + m.val β) (P.val β),
      Lp.coeFn_add (M.val β) (m.val β)] with x hs ht
    simp only [Pi.sub_apply, Pi.add_apply] at hs ht
    rw [hs, ht]
  have hpoint : ∀ᵐ x ∂volume,
      gradientDensity P x + gradientDensity C x = gradientDensity u x + gradientDensity (R u) x := by
    have hall : ∀ᵐ x ∂volume, ∀ j : Fin 3,
        P.val (sobolevFirstIndex j) x =
          (if x ∈ positiveNormalHalfSpace n then M.val (sobolevFirstIndex j) x
            else m.val (sobolevFirstIndex j) x) ∧
        C.val (sobolevFirstIndex j) x = M.val (sobolevFirstIndex j) x +
          m.val (sobolevFirstIndex j) x - P.val (sobolevFirstIndex j) x := by
      rw [ae_all_iff]
      intro j
      filter_upwards [sobolevNormalPolarization_coordinate_ae n hn u (sobolevFirstIndex j),
        hcoords (sobolevFirstIndex j)] with x hp hc
      exact ⟨hp, hc⟩
    filter_upwards [hall, sobolevMaxMin_gradient_energy_ae u (R u)] with x hx he
    change gradientDensity P x + gradientDensity C x = _
    change gradientDensity M x + gradientDensity m x =
      gradientDensity u x + gradientDensity (R u) x at he
    rw [← he]
    unfold gradientDensity
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [(hx j).2, (hx j).1]
    split_ifs <;> simp <;> ring
  have hi := integral_congr_ae hpoint
  rw [integral_add (gradientDensity_integrable P) (gradientDensity_integrable C),
    integral_add (gradientDensity_integrable u) (gradientDensity_integrable (R u)),
    ← gradientEnergy_eq_integral, ← gradientEnergy_eq_integral,
    ← gradientEnergy_eq_integral, ← gradientEnergy_eq_integral] at hi
  have hRP : gradientEnergy (R P) = gradientEnergy P :=
    sobolevRealOrthogonal_gradient_energy (normalReflection n) P
  have hRu : gradientEnergy (R u) = gradientEnergy u :=
    sobolevRealOrthogonal_gradient_energy (normalReflection n) u
  rw [hC] at hRP
  change gradientEnergy P = gradientEnergy u
  linarith

theorem sobolevNormalPolarization_gradientNorm (n : Spatial.EuclideanSpace3)
    (hn : ‖n‖ = 1) (u : SobolevRealWeakSpace 1) :
    sobolevGradientNorm (SobolevRealWeakSpace.toComplex (sobolevNormalPolarization n hn u)) =
      sobolevGradientNorm (SobolevRealWeakSpace.toComplex u) := by
  unfold sobolevGradientNorm
  congr 1
  exact sobolevNormalPolarization_gradient_energy n hn u

end Spatial.Analysis

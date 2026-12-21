import ExcitationUpperBound.Pekar.UnitChoquardWeakEquation

/-! Actual Q-testing of a homogeneous equation with an L² Volterra term.
Cross-testing uses the verified weak elliptic pairing theorem; it does not
assume classical integration by parts on a noncompact test. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma pekarUnitChoquardPotential_im (x : Spatial.EuclideanSpace3) :
    (pekarUnitChoquardPotential x).im = 0 := by
  unfold pekarUnitChoquardPotential
  have hρ : (fun y : Spatial.EuclideanSpace3 => (‖pekarUnitChoquardRepresentative y‖ ^ 2 : ℂ)) =
      (fun y => ((‖pekarUnitChoquardRepresentative y‖ ^ 2 : ℝ) : ℂ)) := by
    funext y
    norm_cast
  rw [hρ]
  exact coulombPotential_ofReal_im (fun y => ‖pekarUnitChoquardRepresentative y‖ ^ 2) x

/-- The homogeneous equation implies ⟨Q,Wv⟩=0. The source and Wv are
actual L² vectors, and the equation is the original compact-test predicate. -/
theorem pekarUnitChoquard_homogeneous_cross_test
    (v f w : Spatial.OnePhonon)
    (hf : f =ᵐ[volume] (fun x => pekarUnitChoquardPotential x * v x - w x))
    (hv : WeakLaplacianEquation 1 v f) :
    ⟪pekarUnitChoquard.val (SobolevMultiIndex.zero 1), w⟫_ℂ = 0 := by
  obtain ⟨g, hg, hQ⟩ := exists_pekarUnitChoquard_weak_solution
  let Q : Spatial.OnePhonon := pekarUnitChoquard.val (SobolevMultiIndex.zero 1)
  have hc := weakLaplacianEquation_cross_inner 1 Q v g f hQ hv
  have he : ⟪Q, w⟫_ℂ = ⟪g, v⟫_ℂ - ⟪Q, f⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def, L2.inner_def,
      ← integral_sub (L2.integrable_inner (𝕜 := ℂ) g v)
        (L2.integrable_inner (𝕜 := ℂ) Q f)]
    apply integral_congr_ae
    filter_upwards [hg, hf, pekarUnitChoquard_zeroth_ae] with x hx hy hqx
    have hstar : star (pekarUnitChoquardPotential x) = pekarUnitChoquardPotential x := by
      apply Complex.ext
      · simp only [Complex.star_def, Complex.conj_re]
      · simp only [Complex.star_def, Complex.conj_im, pekarUnitChoquardPotential_im, neg_zero]
    change ⟪Q x, w x⟫_ℂ = ⟪g x, v x⟫_ℂ - ⟪Q x, f x⟫_ℂ
    change Q x = pekarUnitChoquardRepresentative x at hqx
    rw [hx, hy, hqx]
    simp only [RCLike.inner_apply', starRingEnd_apply, star_mul, hstar]
    ring
  rw [he, hc, sub_self]

end Spatial.Analysis

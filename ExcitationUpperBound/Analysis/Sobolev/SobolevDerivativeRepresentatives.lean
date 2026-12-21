import ExcitationUpperBound.Analysis.InverseFourierCoordinateDerivative
import ExcitationUpperBound.Analysis.Sobolev.SobolevFourierMoments
import ExcitationUpperBound.Analysis.CoordinateDerivativeWords

/-! Classical coordinate derivatives of the actual inverse integral, and their
continuous vanishing representatives on the existing weak Sobolev graph.
-/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology
namespace Spatial.Analysis

def fourierCoordinateWord (w : List (Fin 3)) (k : Spatial.EuclideanSpace3) : ℂ :=
  (w.map (fun j => Complex.I * (k j : ℂ))).prod

@[simp] lemma fourierCoordinateWord_nil (k : Spatial.EuclideanSpace3) :
    fourierCoordinateWord [] k = 1 := rfl

@[simp] lemma fourierCoordinateWord_cons (j : Fin 3) (w : List (Fin 3))
    (k : Spatial.EuclideanSpace3) :
    fourierCoordinateWord (j :: w) k = Complex.I * (k j : ℂ) * fourierCoordinateWord w k := rfl

lemma continuous_fourierCoordinateWord (w : List (Fin 3)) : Continuous (fourierCoordinateWord w) := by
  induction w with
  | nil => exact continuous_const
  | cons j w ih =>
    change Continuous (fun k : Spatial.EuclideanSpace3 =>
      Complex.I * (k j : ℂ) * fourierCoordinateWord w k)
    have hc : Continuous (fun k : Spatial.EuclideanSpace3 => Complex.I * (k j : ℂ)) := by fun_prop
    exact hc.mul ih

lemma norm_fourierCoordinateWord_le (w : List (Fin 3)) (k : Spatial.EuclideanSpace3) :
    ‖fourierCoordinateWord w k‖ ≤ ‖k‖ ^ w.length := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [fourierCoordinateWord_cons, norm_mul, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, List.length_cons, pow_succ]
    exact (mul_le_mul (PiLp.norm_apply_le k j) ih (norm_nonneg _) (norm_nonneg k)).trans_eq
      (mul_comm _ _)

lemma integrable_fourierCoordinateWord_normMoment (w : List (Fin 3)) (p : ℕ)
    (f : Spatial.EuclideanSpace3 → ℂ) (hf : Integrable f volume)
    (hm : Integrable (fun k => ‖k‖ ^ (w.length + p) * ‖f k‖) volume) :
    Integrable (fun k => ‖k‖ ^ p * ‖fourierCoordinateWord w k * f k‖) volume := by
  have hmeas : AEStronglyMeasurable
      (fun k => ‖k‖ ^ p * ‖fourierCoordinateWord w k * f k‖) volume :=
    (continuous_norm.pow p).aestronglyMeasurable.mul
      ((continuous_fourierCoordinateWord w).aestronglyMeasurable.mul hf.aestronglyMeasurable).norm
  apply hm.mono' hmeas
  exact Eventually.of_forall (fun k => by
    change ‖‖k‖ ^ p * ‖fourierCoordinateWord w k * f k‖‖ ≤ ‖k‖ ^ (w.length + p) * ‖f k‖
    rw [Real.norm_of_nonneg (by positivity), norm_mul]
    calc
      _ ≤ ‖k‖ ^ p * (‖k‖ ^ w.length * ‖f k‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_fourierCoordinateWord_le w k) (norm_nonneg _))
          (pow_nonneg (norm_nonneg _) _)
      _ = _ := by rw [pow_add]; ring)

lemma integrable_fourierCoordinateWord (w : List (Fin 3))
    (f : Spatial.EuclideanSpace3 → ℂ) (hf : Integrable f volume)
    (hm : Integrable (fun k => ‖k‖ ^ w.length * ‖f k‖) volume) :
    Integrable (fun k => fourierCoordinateWord w k * f k) volume := by
  have hi := integrable_fourierCoordinateWord_normMoment w 0 f hf (by simpa using hm)
  have hword : AEStronglyMeasurable (fourierCoordinateWord w)
      (volume : Measure Spatial.EuclideanSpace3) :=
    (continuous_fourierCoordinateWord w).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun k : Spatial.EuclideanSpace3 => fourierCoordinateWord w k * f k)
      (volume : Measure Spatial.EuclideanSpace3) :=
    hword.mul hf.aestronglyMeasurable
  apply (integrable_norm_iff (μ := (volume : Measure Spatial.EuclideanSpace3)) hmeas).mp
  simpa only [pow_zero, one_mul] using hi

/-- Repeated ordinary coordinate differentiation has precisely the ordered physical
frequency product. Differentiability of the intermediate inverses is proved from moments. -/
theorem coordinateWordDerivative_physicalFourierInvIntegral (w : List (Fin 3))
    (f : Spatial.EuclideanSpace3 → ℂ) (hf : Integrable f volume)
    (hm : ∀ p : ℕ, p ≤ w.length → Integrable (fun k => ‖k‖ ^ p * ‖f k‖) volume) :
    coordinateWordDerivative w (physicalFourierInvIntegral f) =
      physicalFourierInvIntegral (fun k => fourierCoordinateWord w k * f k) := by
  induction w generalizing f with
  | nil => simp [coordinateWordDerivative, ContDiff.directionWordDerivative]
  | cons j w ih =>
    have hmt : ∀ p : ℕ, p ≤ w.length → Integrable (fun k => ‖k‖ ^ p * ‖f k‖) volume :=
      fun p hp => hm p (by simp only [List.length_cons]; omega)
    have ht := ih f hf hmt
    have hreg : ContDiff ℝ (j :: w).length (physicalFourierInvIntegral f) :=
      physicalFourierInvIntegral_contDiff _ f hm
    have htail : ContDiff ℝ 1
        (physicalFourierInvIntegral (fun k => fourierCoordinateWord w k * f k)) := by
      rw [← ht]
      exact coordinateWordDerivative_contDiff hreg w 1 (by simp)
    have hi := integrable_fourierCoordinateWord w f hf (hmt w.length le_rfl)
    have hi1 : Integrable (fun k => ‖k‖ * ‖fourierCoordinateWord w k * f k‖) volume := by
      simpa only [pow_one] using integrable_fourierCoordinateWord_normMoment w 1 f hf
        (hm (w.length + 1) (by simp))
    change (fun x => fderiv ℝ (coordinateWordDerivative w (physicalFourierInvIntegral f)) x
      (momentumAxis j)) = _
    rw [ht]
    funext x
    rw [← ((htail.differentiable (by norm_num)) x).lineDeriv_eq_fderiv,
      lineDeriv_physicalFourierInvIntegral _ hi hi1]
    apply congrArg (fun q : Spatial.EuclideanSpace3 → ℂ => physicalFourierInvIntegral q x)
    funext k
    rw [fourierCoordinateWord_cons]
    ring

theorem coordinateWordDerivative_inverse_continuous_vanishes (w : List (Fin 3))
    (f : Spatial.EuclideanSpace3 → ℂ) (hf : Integrable f volume)
    (hm : ∀ p : ℕ, p ≤ w.length → Integrable (fun k => ‖k‖ ^ p * ‖f k‖) volume) :
    Continuous (coordinateWordDerivative w (physicalFourierInvIntegral f)) ∧
      Tendsto (coordinateWordDerivative w (physicalFourierInvIntegral f))
        (cocompact Spatial.EuclideanSpace3) (𝓝 0) := by
  rw [coordinateWordDerivative_physicalFourierInvIntegral w f hf hm]
  exact physicalFourierInvIntegral_continuous_vanishes _
    (integrable_fourierCoordinateWord w f hf (hm w.length le_rfl))

lemma fourierCoordinateWord_sobolev {m : ℕ} (β : SobolevMultiIndex m)
    (k : Spatial.EuclideanSpace3) : fourierCoordinateWord β.word k = sobolevFourierMonomial β k := by
  simp [fourierCoordinateWord, SobolevMultiIndex.word, sobolevFourierMonomial,
    Fin.prod_univ_three, mul_assoc]

/-- The chosen classical representative is always the actual positive-phase inverse integral. -/
def sobolevClassicalRepresentative {m : ℕ} (g : SobolevWeakSpace m) :
    Spatial.EuclideanSpace3 → ℂ :=
  physicalFourierInvIntegral (physicalFourierUnitary (g.val (SobolevMultiIndex.zero m)))

/-- Every admitted derivative through r has a continuous vanishing representative,
and this is the ordinary derivative of the single chosen classical representative. -/
theorem sobolevClassicalRepresentative_derivative {r : ℕ} (g : SobolevWeakSpace (r + 2))
    (β : SobolevMultiIndex (r + 2)) (hβ : β.degree ≤ r) :
    Continuous (coordinateWordDerivative β.word (sobolevClassicalRepresentative g)) ∧
      Tendsto (coordinateWordDerivative β.word (sobolevClassicalRepresentative g))
        (cocompact Spatial.EuclideanSpace3) (𝓝 0) ∧
      coordinateWordDerivative β.word (sobolevClassicalRepresentative g)
        =ᵐ[volume] (g.val β : Spatial.EuclideanSpace3 → ℂ) := by
  let F := physicalFourierUnitary (g.val (SobolevMultiIndex.zero (r + 2)))
  have hF : Integrable F volume := by
    apply (integrable_norm_iff (Lp.memLp F).aestronglyMeasurable).mp
    simpa only [pow_zero, one_mul] using integrable_fourier_norm_moment (Nat.zero_le r) g
  have hm : ∀ p : ℕ, p ≤ β.word.length → Integrable (fun k => ‖k‖ ^ p * ‖F k‖) volume := by
    intro p hp
    exact integrable_fourier_norm_moment ((hp.trans_eq β.word_length).trans hβ) g
  have hcv := coordinateWordDerivative_inverse_continuous_vanishes β.word F hF hm
  refine ⟨hcv.1, hcv.2, ?_⟩
  change coordinateWordDerivative β.word (physicalFourierInvIntegral F) =ᵐ[volume] _
  rw [coordinateWordDerivative_physicalFourierInvIntegral β.word F hF hm]
  have he : (fun k => fourierCoordinateWord β.word k * F k) =
      (fun k => sobolevFourierMonomial β k * F k) :=
    funext (fun k => by rw [fourierCoordinateWord_sobolev])
  rw [he]
  have hi : Integrable (fun k => sobolevFourierMonomial β k * F k) volume := by
    rw [← he]
    exact integrable_fourierCoordinateWord β.word F hF (hm β.word.length le_rfl)
  have h2 : MemLp (fun k => sobolevFourierMonomial β k * F k) 2 volume :=
    memLp_sobolevFourierMonomial g β
  have hclass : h2.toLp (fun k => sobolevFourierMonomial β k * F k) =
      physicalFourierUnitary (g.val β) := by
    apply Lp.ext
    exact h2.coeFn_toLp.trans (sobolevWeakSpace_fourier_ae g β).symm
  have hrep := physicalFourierInvIntegral_compat _ hi h2
  rw [hclass, LinearIsometryEquiv.symm_apply_apply] at hrep
  exact hrep

theorem sobolevClassicalRepresentative_contDiff {r : ℕ} (g : SobolevWeakSpace (r + 2)) :
    ContDiff ℝ r (sobolevClassicalRepresentative g) :=
  physicalFourierInvIntegral_contDiff r _
    (fun p hp => integrable_fourier_norm_moment hp g)

theorem sobolevClassicalRepresentative_ae {r : ℕ} (g : SobolevWeakSpace (r + 2)) :
    sobolevClassicalRepresentative g =ᵐ[volume]
      (g.val (SobolevMultiIndex.zero (r + 2)) : Spatial.EuclideanSpace3 → ℂ) := by
  have hi : Integrable (physicalFourierUnitary (g.val (SobolevMultiIndex.zero (r + 2)))) volume := by
    apply (integrable_norm_iff (Lp.memLp _).aestronglyMeasurable).mp
    simpa only [pow_zero, one_mul] using integrable_fourier_norm_moment (Nat.zero_le r) g
  have he := physicalFourierInvIntegral_compat _ hi
    (Lp.memLp (physicalFourierUnitary (g.val (SobolevMultiIndex.zero (r + 2)))))
  rw [Lp.toLp_coeFn, LinearIsometryEquiv.symm_apply_apply] at he
  exact he

end Spatial.Analysis

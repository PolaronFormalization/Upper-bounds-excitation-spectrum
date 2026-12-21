import ExcitationUpperBound.Analysis.Sobolev.SobolevFourierNormBounds
import ExcitationUpperBound.Analysis.Sobolev.SobolevFourierMoments

/-! Elliptic gain from an explicit equation on the actual physical Fourier
classes. Identification of a weak PDE with that equation is separate.
-/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

def sobolevResolventFactor (μ : ℝ) : ℝ := max 1 μ⁻¹

lemma one_le_sobolevResolventFactor (μ : ℝ) : 1 ≤ sobolevResolventFactor μ :=
  le_max_left _ _

lemma sobolevResolventFactor_nonneg (μ : ℝ) : 0 ≤ sobolevResolventFactor μ :=
  zero_le_one.trans (one_le_sobolevResolventFactor μ)

lemma spatial_resolvent_ratio_le (μ : ℝ) (hμ : 0 < μ) (k : Spatial.EuclideanSpace3) :
    (1 + ‖k‖ ^ 2) / (‖k‖ ^ 2 + μ) ≤ sobolevResolventFactor μ := by
  have hden : 0 < ‖k‖ ^ 2 + μ := add_pos_of_nonneg_of_pos (sq_nonneg _) hμ
  apply (div_le_iff₀ hden).mpr
  have hμC : 1 ≤ sobolevResolventFactor μ * μ := by
    have h := mul_le_mul_of_nonneg_right (le_max_right 1 μ⁻¹) hμ.le
    simpa only [inv_mul_cancel₀ hμ.ne', sobolevResolventFactor] using h
  have ht := mul_le_mul_of_nonneg_right (one_le_sobolevResolventFactor μ)
    (sq_nonneg ‖k‖)
  dsimp only [sobolevResolventFactor] at *
  nlinarith

/-- The two gained powers are controlled at the representative level by the actual
Fourier equation. No pointwise inversion of arbitrary `L²` functions is used. -/
lemma sobolevWeightedFourier_resolvent_bound {m : ℕ} (μ : ℝ) (hμ : 0 < μ)
    (u : Spatial.OnePhonon) (f : SobolevWeakSpace m)
    (heq : (fun k => ((‖k‖ ^ 2 + μ : ℝ) : ℂ) * physicalFourierUnitary u k)
      =ᵐ[volume] physicalFourierUnitary (f.val (SobolevMultiIndex.zero m))) :
    ∀ᵐ k ∂volume, ‖sobolevWeightedFourier (m + 2) u k‖ ≤
      sobolevResolventFactor μ *
        ‖sobolevWeightedFourier m (f.val (SobolevMultiIndex.zero m)) k‖ := by
  filter_upwards [heq] with k hk
  have hden : 0 < ‖k‖ ^ 2 + μ := add_pos_of_nonneg_of_pos (sq_nonneg _) hμ
  have hn := congrArg norm hk
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hden.le] at hn
  have hr : 1 + ‖k‖ ^ 2 ≤ sobolevResolventFactor μ * (‖k‖ ^ 2 + μ) :=
    (div_le_iff₀ hden).mp (spatial_resolvent_ratio_le μ hμ k)
  have hb : (1 + ‖k‖ ^ 2) * ‖physicalFourierUnitary u k‖ ≤
      sobolevResolventFactor μ *
        ‖physicalFourierUnitary (f.val (SobolevMultiIndex.zero m)) k‖ := by
    calc
      _ ≤ (sobolevResolventFactor μ * (‖k‖ ^ 2 + μ)) *
          ‖physicalFourierUnitary u k‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)
      _ = _ := by rw [mul_assoc, hn]
  simp only [sobolevWeightedFourier, norm_mul, Complex.norm_real]
  rw [Real.norm_of_nonneg (sobolevPolynomialWeight_nonneg (m + 2) k),
    Real.norm_of_nonneg (sobolevPolynomialWeight_nonneg m k), sobolevPolynomialWeight_add_two]
  calc
    _ = sobolevPolynomialWeight m k *
        ((1 + ‖k‖ ^ 2) * ‖physicalFourierUnitary u k‖) := by ring
    _ ≤ sobolevPolynomialWeight m k * (sobolevResolventFactor μ *
        ‖physicalFourierUnitary (f.val (SobolevMultiIndex.zero m)) k‖) :=
      mul_le_mul_of_nonneg_left hb (sobolevPolynomialWeight_nonneg m k)
    _ = _ := by ring

lemma memLp_sobolevWeightedFourier_of_resolvent {m : ℕ} (μ : ℝ) (hμ : 0 < μ)
    (u : Spatial.OnePhonon) (f : SobolevWeakSpace m)
    (heq : (fun k => ((‖k‖ ^ 2 + μ : ℝ) : ℂ) * physicalFourierUnitary u k)
      =ᵐ[volume] physicalFourierUnitary (f.val (SobolevMultiIndex.zero m))) :
    MemLp (sobolevWeightedFourier (m + 2) u) 2 volume :=
  (memLp_sobolevWeightedFourier_of_graph f).of_le_mul
    (aestronglyMeasurable_sobolevWeightedFourier (m + 2) u)
    (sobolevWeightedFourier_resolvent_bound μ hμ u f heq)

/-- An explicit finite norm constant, using the already proved polynomial norm comparisons. -/
def sobolevResolventGainConstant (m : ℕ) (μ : ℝ) : ℝ :=
  Real.sqrt ((Fintype.card (SobolevMultiIndex (m + 2)) : ℝ) *
    sobolevResolventFactor μ ^ 2 * (4 : ℝ) ^ m)

lemma sobolevResolventGainConstant_pos (m : ℕ) (μ : ℝ) :
    0 < sobolevResolventGainConstant m μ := by
  haveI : Nonempty (SobolevMultiIndex (m + 2)) := ⟨SobolevMultiIndex.zero _⟩
  apply Real.sqrt_pos.mpr
  have hc : (0 : ℝ) < Fintype.card (SobolevMultiIndex (m + 2)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hfactor : 0 < sobolevResolventFactor μ :=
    zero_lt_one.trans_le (one_le_sobolevResolventFactor μ)
  exact mul_pos (mul_pos hc (sq_pos_of_pos hfactor)) (by positivity)

/-- Fourier-equation elliptic gain, with the original `L²` class as zeroth coordinate
and an explicit bound in the actual weak Sobolev graph norms. -/
theorem exists_sobolevWeakSpace_of_fourier_resolvent {m : ℕ} (μ : ℝ) (hμ : 0 < μ)
    (u : Spatial.OnePhonon) (f : SobolevWeakSpace m)
    (heq : (fun k => ((‖k‖ ^ 2 + μ : ℝ) : ℂ) * physicalFourierUnitary u k)
      =ᵐ[volume] physicalFourierUnitary (f.val (SobolevMultiIndex.zero m))) :
    ∃ g : SobolevWeakSpace (m + 2),
      g.val (SobolevMultiIndex.zero (m + 2)) = u ∧
      ‖g‖ ≤ sobolevResolventGainConstant m μ * ‖f‖ := by
  obtain ⟨g, hg⟩ := (exists_sobolevWeakSpace_iff_weightedFourier (m + 2) u).mpr
    (memLp_sobolevWeightedFourier_of_resolvent μ hμ u f heq)
  have hweighted : ‖sobolevWeightedFourierClass g‖ ^ 2 ≤
      sobolevResolventFactor μ ^ 2 * ‖sobolevWeightedFourierClass f‖ ^ 2 := by
    rw [sobolevWeightedFourierClass_norm_sq, sobolevWeightedFourierClass_norm_sq, hg,
      ← integral_const_mul]
    apply integral_mono_ae
      (by simpa only [hg] using integrable_sq_sobolevWeightedFourier g)
      ((integrable_sq_sobolevWeightedFourier f).const_mul _)
    filter_upwards [sobolevWeightedFourier_resolvent_bound μ hμ u f heq] with k hk
    exact (pow_le_pow_left₀ (norm_nonneg _) hk 2).trans_eq (mul_pow _ _ _)
  let K : ℝ := (Fintype.card (SobolevMultiIndex (m + 2)) : ℝ) *
    sobolevResolventFactor μ ^ 2 * (4 : ℝ) ^ m
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hbound : ‖g‖ ^ 2 ≤ K * ‖f‖ ^ 2 := by
    calc
      ‖g‖ ^ 2 ≤ (Fintype.card (SobolevMultiIndex (m + 2)) : ℝ) *
          ‖sobolevWeightedFourierClass g‖ ^ 2 := sobolev_norm_sq_le_weightedFourierClass g
      _ ≤ (Fintype.card (SobolevMultiIndex (m + 2)) : ℝ) *
          (sobolevResolventFactor μ ^ 2 * ‖sobolevWeightedFourierClass f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hweighted (Nat.cast_nonneg _)
      _ ≤ (Fintype.card (SobolevMultiIndex (m + 2)) : ℝ) *
          (sobolevResolventFactor μ ^ 2 * ((4 : ℝ) ^ m * ‖f‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (weightedFourierClass_norm_sq_le_sobolev f) (sq_nonneg _))
          (Nat.cast_nonneg _)
      _ = K * ‖f‖ ^ 2 := by dsimp [K]; ring
  refine ⟨g, hg, ?_⟩
  have hsquare : (Real.sqrt K * ‖f‖) ^ 2 = K * ‖f‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK]
  change ‖g‖ ≤ Real.sqrt K * ‖f‖
  nlinarith [norm_nonneg g, mul_nonneg (Real.sqrt_nonneg K) (norm_nonneg f)]

end Spatial.Analysis

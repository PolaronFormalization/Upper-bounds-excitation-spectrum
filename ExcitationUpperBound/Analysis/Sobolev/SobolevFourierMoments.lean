import ExcitationUpperBound.Analysis.Sobolev.SobolevFourierL1
import ExcitationUpperBound.Analysis.InverseFourierSmoothness

/-! Integrable frequency moments and classical representatives of the actual weak graph. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

lemma norm_pow_le_sobolevPolynomialWeight {j n : ℕ} (hjn : j ≤ n)
    (k : Spatial.EuclideanSpace3) : ‖k‖ ^ j ≤ sobolevPolynomialWeight n k := by
  have hB : 1 ≤ 1 + ‖k‖ ^ 2 := by nlinarith [sq_nonneg ‖k‖]
  have hpow : (‖k‖ ^ j) ^ 2 ≤ (1 + ‖k‖ ^ 2) ^ n := by
    calc
      _ = (‖k‖ ^ 2) ^ j := by ring
      _ ≤ (1 + ‖k‖ ^ 2) ^ j := pow_le_pow_left₀ (sq_nonneg _) (by linarith) j
      _ ≤ _ := pow_le_pow_right₀ hB hjn
  rw [← sobolevPolynomialWeight_sq] at hpow
  nlinarith [pow_nonneg (norm_nonneg k) j, sobolevPolynomialWeight_nonneg n k]

lemma sobolevPolynomialWeight_add_two (n : ℕ) (k : Spatial.EuclideanSpace3) :
    sobolevPolynomialWeight (n + 2) k = (1 + ‖k‖ ^ 2) * sobolevPolynomialWeight n k := by
  unfold sobolevPolynomialWeight
  have he : ((n + 2 : ℕ) : ℝ) / 2 = 1 + (n : ℝ) / 2 := by push_cast; ring
  rw [he, Real.rpow_add (by positivity : 0 < 1 + ‖k‖ ^ 2), Real.rpow_one]

lemma quadraticWeight_mul_weightedFourier_norm (n : ℕ) (u : Spatial.OnePhonon)
    (k : Spatial.EuclideanSpace3) :
    inverseQuadraticFourierWeight k * ‖sobolevWeightedFourier (n + 2) u k‖ =
      sobolevPolynomialWeight n k * ‖physicalFourierUnitary u k‖ := by
  rw [sobolevWeightedFourier, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sobolevPolynomialWeight_nonneg _ _), sobolevPolynomialWeight_add_two]
  unfold inverseQuadraticFourierWeight
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by positivity : (1 + ‖k‖ ^ 2 : ℝ) ≠ 0), one_mul]

/-- Every radial moment through n is integrable for the actual H^(n+2) Fourier representative. -/
theorem integrable_fourier_norm_moment {n j : ℕ} (hjn : j ≤ n)
    (g : SobolevWeakSpace (n + 2)) :
    Integrable (fun k => ‖k‖ ^ j *
      ‖physicalFourierUnitary (g.val (SobolevMultiIndex.zero (n + 2))) k‖) volume := by
  let u := g.val (SobolevMultiIndex.zero (n + 2))
  have hw : MemLp (sobolevWeightedFourier (n + 2) u) 2 volume :=
    (exists_sobolevWeakSpace_iff_weightedFourier (n + 2) u).mp ⟨g, rfl⟩
  have hp : MemLp (fun k => inverseQuadraticFourierWeight k *
      ‖sobolevWeightedFourier (n + 2) u k‖) 1 volume :=
    inverseQuadraticFourierWeight_memLp.fun_mul hw.norm
  apply (memLp_one_iff_integrable.mp hp).mono'
    ((continuous_norm.pow j).aestronglyMeasurable.mul (Lp.memLp (physicalFourierUnitary u)).norm.aestronglyMeasurable)
  exact Eventually.of_forall (fun k => by
    change ‖‖k‖ ^ j * ‖physicalFourierUnitary u k‖‖ ≤
      inverseQuadraticFourierWeight k * ‖sobolevWeightedFourier (n + 2) u k‖
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖k‖ ^ j * ‖physicalFourierUnitary u k‖),
      quadraticWeight_mul_weightedFourier_norm]
    exact mul_le_mul_of_nonneg_right (norm_pow_le_sobolevPolynomialWeight hjn k) (norm_nonneg _))

/-- The ordinary inverse integral is a C^n representative, with no pointwise inversion assumption. -/
theorem sobolev_contDiff_representative (n : ℕ) (g : SobolevWeakSpace (n + 2)) :
    ∃ f : Spatial.EuclideanSpace3 → ℂ, ContDiff ℝ n f ∧
      Tendsto f (cocompact Spatial.EuclideanSpace3) (𝓝 0) ∧
      f =ᵐ[volume] (g.val (SobolevMultiIndex.zero (n + 2)) : Spatial.EuclideanSpace3 → ℂ) := by
  let u := g.val (SobolevMultiIndex.zero (n + 2))
  have hm := fun j hj => integrable_fourier_norm_moment (n := n) (j := j) hj g
  have hi : Integrable (physicalFourierUnitary u) volume := by
    apply (integrable_norm_iff (Lp.memLp (physicalFourierUnitary u)).aestronglyMeasurable).mp
    simpa only [pow_zero, one_mul] using hm 0 (Nat.zero_le n)
  refine ⟨physicalFourierInvIntegral (physicalFourierUnitary u),
    physicalFourierInvIntegral_contDiff n _ hm,
    (physicalFourierInvIntegral_continuous_vanishes _ hi).2, ?_⟩
  have he := physicalFourierInvIntegral_compat (physicalFourierUnitary u) hi
    (Lp.memLp (physicalFourierUnitary u))
  rw [Lp.toLp_coeFn, LinearIsometryEquiv.symm_apply_apply] at he
  exact he

end Spatial.Analysis

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! The actual regularized complex modulus and its real differential. The
singular limiting differential is totalized to zero only at the origin. -/
noncomputable section
open Filter
open scoped Topology ContDiff InnerProductSpace
namespace Spatial.Analysis

/-- Positive denominator in the regularized modulus. -/
def regularizedModulusRadius (ε : ℝ) (z : ℂ) : ℝ :=
  Real.sqrt (Complex.normSq z + ε^2)

/-- The source's real-valued map, regarded as an actual complex-valued function. -/
def regularizedModulus (ε : ℝ) (z : ℂ) : ℂ :=
  ((regularizedModulusRadius ε z - ε : ℝ) : ℂ)

lemma regularizedModulusRadius_pos {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    0 < regularizedModulusRadius ε z :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (sq_pos_of_pos hε))

lemma regularizedModulusRadius_norm_le (ε : ℝ) (z : ℂ) :
    ‖z‖ ≤ regularizedModulusRadius ε z := by
  rw [Complex.norm_def]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))

lemma regularizedModulus_contDiff {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (regularizedModulus ε) := by
  have hn : ContDiff ℝ ∞ (fun z : ℂ => Complex.normSq z + ε^2) := by
    simpa only [Complex.normSq_eq_norm_sq] using (contDiff_norm_sq ℝ).add contDiff_const
  exact Complex.ofRealCLM.contDiff.comp
    ((hn.sqrt (fun z => (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z)
      (sq_pos_of_pos hε)).ne')).sub contDiff_const)

@[simp] lemma regularizedModulus_zero {ε : ℝ} (hε : 0 < ε) : regularizedModulus ε 0 = 0 := by
  simp [regularizedModulus, regularizedModulusRadius, Real.sqrt_sq hε.le]

lemma regularizedModulus_im (ε : ℝ) (z : ℂ) : (regularizedModulus ε z).im = 0 := rfl

lemma regularizedModulus_re_nonneg {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    0 ≤ (regularizedModulus ε z).re := by
  change 0 ≤ regularizedModulusRadius ε z - ε
  have he : ε ≤ regularizedModulusRadius ε z := by
    calc
      ε = Real.sqrt (ε^2) := (Real.sqrt_sq hε.le).symm
      _ ≤ regularizedModulusRadius ε z :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_left (Complex.normSq_nonneg z))
  linarith

lemma norm_regularizedModulus_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖regularizedModulus ε z‖ ≤ ‖z‖ := by
  change ‖((regularizedModulusRadius ε z - ε : ℝ) : ℂ)‖ ≤ ‖z‖
  rw [Complex.norm_real]
  have hnonneg : 0 ≤ regularizedModulusRadius ε z - ε := regularizedModulus_re_nonneg hε z
  rw [Real.norm_of_nonneg hnonneg]
  have hle : regularizedModulusRadius ε z ≤ ‖z‖ + ε := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg (norm_nonneg z) hε.le, ?_⟩
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [mul_nonneg (norm_nonneg z) hε.le]
  linarith

private lemma regularizedModulus_real_inner (z w : ℂ) :
    ⟪z, w⟫_ℝ = (star z * w).re := by
  have hi := real_inner_eq_re_inner (𝕜 := ℂ) z w
  change ⟪z, w⟫_ℝ = (inner ℂ z w).re at hi
  rw [RCLike.inner_apply'] at hi
  exact hi

/-- Exact real differential of the actual complex-valued map. -/
theorem fderiv_regularizedModulus_apply {ε : ℝ} (hε : 0 < ε) (z w : ℂ) :
    fderiv ℝ (regularizedModulus ε) z w =
      (((star z * w).re / regularizedModulusRadius ε z : ℝ) : ℂ) := by
  have hn : HasFDerivAt (fun y : ℂ => Complex.normSq y + ε^2)
      (2 • innerSL ℝ z) z := by
    simpa only [Complex.normSq_eq_norm_sq] using
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const (ε^2)
  have hs := hn.sqrt (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) (sq_pos_of_pos hε)).ne'
  have hc := Complex.ofRealCLM.hasFDerivAt.comp z (hs.sub_const ε)
  have he := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) hc.fderiv
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at he
  change fderiv ℝ (regularizedModulus ε) z w =
    (((1 / (2 * regularizedModulusRadius ε z)) * (2 * ⟪z, w⟫_ℝ) : ℝ) : ℂ) at he
  rw [he, regularizedModulus_real_inner]
  congr 1
  field_simp [(regularizedModulusRadius_pos hε z).ne']
  <;> ring

/-- Uniform differential bound one, using genuine complex Cauchy--Schwarz. -/
theorem norm_fderiv_regularizedModulus_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖fderiv ℝ (regularizedModulus ε) z‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  rw [one_mul, fderiv_regularizedModulus_apply hε, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_of_pos (regularizedModulusRadius_pos hε z)]
  apply (div_le_iff₀ (regularizedModulusRadius_pos hε z)).mpr
  have hi : |(star z * w).re| ≤ ‖z‖ * ‖w‖ := by
    rw [← regularizedModulus_real_inner]
    exact abs_real_inner_le_norm z w
  exact hi.trans ((mul_le_mul_of_nonneg_right (regularizedModulusRadius_norm_le ε z)
    (norm_nonneg w)).trans_eq (mul_comm _ _))

lemma tendsto_regularizedModulusRadius (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (z : ℂ) :
    Tendsto (fun n => regularizedModulusRadius (ε n) z) atTop (𝓝 ‖z‖) := by
  have hin : Tendsto (fun n => Complex.normSq z + ε n ^ 2) atTop (𝓝 (Complex.normSq z)) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] using
      (tendsto_const_nhds (x := Complex.normSq z)).add (hε.pow 2)
  simpa only [Function.comp_def, regularizedModulusRadius, Complex.norm_def] using
    (Real.continuous_sqrt.tendsto (Complex.normSq z)).comp hin

/-- Pointwise value limit is the actual complex embedding of the modulus. -/
theorem tendsto_regularizedModulus (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (z : ℂ) :
    Tendsto (fun n => regularizedModulus (ε n) z) atTop (𝓝 (‖z‖ : ℂ)) := by
  have ht := (tendsto_regularizedModulusRadius ε hε z).sub hε
  simpa only [Function.comp_def, regularizedModulus, sub_zero] using
    (Complex.continuous_ofReal.tendsto (‖z‖ - 0)).comp ht

/-- Differential limit on every vector, totalized to zero at z=0. -/
theorem tendsto_fderiv_regularizedModulus_apply (ε : ℕ → ℝ)
    (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) (z w : ℂ) :
    Tendsto (fun n => fderiv ℝ (regularizedModulus (ε n)) z w) atTop
      (𝓝 (if z = 0 then (0 : ℂ) else (((star z * w).re / ‖z‖ : ℝ) : ℂ))) := by
  by_cases hz : z = 0
  · subst z
    have he (n : ℕ) : fderiv ℝ (regularizedModulus (ε n)) 0 w = 0 := by
      rw [fderiv_regularizedModulus_apply (hεpos n)]
      simp
    simp only [he, ite_true]
    exact tendsto_const_nhds
  · simp only [hz, ite_false]
    have ht : Tendsto (fun n => (star z * w).re / regularizedModulusRadius (ε n) z)
        atTop (𝓝 ((star z * w).re / ‖z‖)) :=
      tendsto_const_nhds.div (tendsto_regularizedModulusRadius ε hε z) (norm_ne_zero_iff.mpr hz)
    have hc := (Complex.continuous_ofReal.tendsto ((star z * w).re / ‖z‖)).comp ht
    simpa only [Function.comp_def, fderiv_regularizedModulus_apply (hεpos _)] using hc

end Spatial.Analysis

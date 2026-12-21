import ExcitationUpperBound.Pekar.Decay.ExponentialBarrier
import ExcitationUpperBound.Analysis.CompactDifferentiableSobolev
import ExcitationUpperBound.Analysis.Radial.RadialSpatialIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The blueprint barrier belongs to the original weak H¹ graph, with its
actual classical first derivatives. No exterior comparison is assumed. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

lemma integrable_spatial_exp_neg_norm {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Spatial.EuclideanSpace3 => Real.exp (-a * ‖x‖)) volume := by
  have hi : IntegrableOn (fun r : ℝ => r ^ 2 * Real.exp (-a * r)) (Ioi 0) volume := by
    simpa only [Real.rpow_two, Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := (2 : ℝ)) (p := (1 : ℝ))
        (b := a) (by norm_num) (by norm_num) ha
  refine ⟨(by fun_prop), ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
    (fun x : Spatial.EuclideanSpace3 => (Real.exp_pos (-a * ‖x‖)).le))).mpr
  rw [lintegral_radial_spatial (fun r : ℝ => ENNReal.ofReal (Real.exp (-a * r)))
    (by fun_prop)]
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun r => r ^ 2 * Real.exp (-a * r)) :=
    Eventually.of_forall (fun r => mul_nonneg (sq_nonneg r) (Real.exp_pos _).le)
  have he : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
      ENNReal.ofReal (Real.exp (-a * r))) =
      ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r ^ 2 * Real.exp (-a * r)) := by
    simp_rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    exact (ofReal_integral_eq_lintegral_ofReal hi hn).symm
  rw [he]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma spatial_exp_neg_norm_memLp_two {a : ℝ} (ha : 0 < a) :
    MemLp (fun x : Spatial.EuclideanSpace3 => Real.exp (-a * ‖x‖)) 2 volume := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  have hi := integrable_spatial_exp_neg_norm (show 0 < 2 * a by positivity)
  apply hi.congr
  filter_upwards [] with x
  simp only [pow_two, ← Real.exp_add]
  congr 1
  ring

lemma pekarExponentialBarrier_memLp_two (A : ℝ) {a : ℝ} (ha : 0 < a) :
    MemLp (pekarExponentialBarrier A a) 2 (volume : Measure Spatial.EuclideanSpace3) := by
  apply ((spatial_exp_neg_norm_memLp_two ha).const_mul |A|).mono'
    (pekarExponentialBarrier_contDiff A a).continuous.aestronglyMeasurable
  filter_upwards [] with x
  change ‖pekarExponentialBarrier A a x‖ ≤ |A| * Real.exp (-a * ‖x‖)
  simp only [pekarExponentialBarrier, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg A)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (norm_le_pekarBarrierRadius x) (neg_nonpos.mpr ha.le)

lemma norm_fderiv_pekarExponentialBarrier_axis_le (A a : ℝ)
    (x : Spatial.EuclideanSpace3) (j : Fin 3) :
    ‖fderiv ℝ (pekarExponentialBarrier A a) x (momentumAxis j)‖ ≤
      |a| * ‖pekarExponentialBarrier A a x‖ := by
  rw [fderiv_pekarExponentialBarrier_apply]
  have hinner : |⟪x, momentumAxis j⟫_ℝ| ≤ pekarBarrierRadius x := by
    calc
      _ ≤ ‖x‖ * ‖momentumAxis j‖ := abs_real_inner_le_norm _ _
      _ = ‖x‖ := by rw [momentumAxis_norm, mul_one]
      _ ≤ _ := norm_le_pekarBarrierRadius x
  have hratio : ‖⟪x, momentumAxis j⟫_ℝ / pekarBarrierRadius x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pekarBarrierRadius_pos x)]
    exact (div_le_one (pekarBarrierRadius_pos x)).mpr hinner
  rw [norm_mul, norm_mul, norm_neg, Real.norm_eq_abs a]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg a) (norm_nonneg _)) hratio

lemma pekarExponentialBarrier_axis_memLp_two (A : ℝ) {a : ℝ} (ha : 0 < a)
    (j : Fin 3) :
    MemLp (fun x : Spatial.EuclideanSpace3 =>
      fderiv ℝ (pekarExponentialBarrier A a) x (momentumAxis j)) 2 volume := by
  have hc : Continuous (fun x : Spatial.EuclideanSpace3 =>
      fderiv ℝ (pekarExponentialBarrier A a) x (momentumAxis j)) :=
    ((pekarExponentialBarrier_contDiff A a).continuous_fderiv (by simp)).clm_apply continuous_const
  exact (((pekarExponentialBarrier_memLp_two A ha).norm).const_mul |a|).mono'
    hc.aestronglyMeasurable (Eventually.of_forall
      (fun x => norm_fderiv_pekarExponentialBarrier_axis_le A a x j))

def pekarBarrierComplex (A a : ℝ) (x : Spatial.EuclideanSpace3) : ℂ :=
  (pekarExponentialBarrier A a x : ℂ)

lemma pekarBarrierComplex_contDiff (A a : ℝ) : ContDiff ℝ ∞ (pekarBarrierComplex A a) :=
  Complex.ofRealCLM.contDiff.comp (pekarExponentialBarrier_contDiff A a)

lemma pekarBarrierComplex_memLp_two (A : ℝ) {a : ℝ} (ha : 0 < a) :
    MemLp (pekarBarrierComplex A a) 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (pekarExponentialBarrier_memLp_two A ha).ofReal

lemma pekarBarrierComplex_axis (A a : ℝ) (x : Spatial.EuclideanSpace3) (j : Fin 3) :
    fderiv ℝ (pekarBarrierComplex A a) x (momentumAxis j) =
      (fderiv ℝ (pekarExponentialBarrier A a) x (momentumAxis j) : ℂ) := by
  have hf := (pekarExponentialBarrier_contDiff A a).differentiable (by simp) x
  exact congrArg (fun T : Spatial.EuclideanSpace3 →L[ℝ] ℂ => T (momentumAxis j))
    (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

lemma pekarBarrierComplex_axis_memLp_two (A : ℝ) {a : ℝ} (ha : 0 < a) (j : Fin 3) :
    MemLp (fun x : Spatial.EuclideanSpace3 =>
      fderiv ℝ (pekarBarrierComplex A a) x (momentumAxis j)) 2 volume := by
  apply (memLp_congr_ae (Eventually.of_forall
    (fun x => pekarBarrierComplex_axis A a x j))).mpr
  exact (pekarExponentialBarrier_axis_memLp_two A ha j).ofReal

lemma pekarBarrierComplex_weakDerivative_inner (A : ℝ) {a : ℝ} (ha : 0 < a)
    (j : Fin 3) (φ : CompactSchwartzTest) :
    ⟪CompactSchwartzTest.toLp 2 φ,
      (pekarBarrierComplex_axis_memLp_two A ha j).toLp
        (fun x => fderiv ℝ (pekarBarrierComplex A a) x (momentumAxis j))⟫_ℂ =
      -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ),
        (pekarBarrierComplex_memLp_two A ha).toLp (pekarBarrierComplex A a)⟫_ℂ := by
  let f := pekarBarrierComplex A a
  let ψ := CompactSchwartzTest.conj φ
  have hf : ContDiff ℝ 1 f := (pekarBarrierComplex_contDiff A a).of_le (by simp)
  have hcψ : Continuous (fun x => fderiv ℝ ψ.val x (momentumAxis j)) :=
    ((ψ.val.smooth 1).continuous_fderiv (by simp)).clm_apply continuous_const
  have hcf : Continuous (fun x => fderiv ℝ f x (momentumAxis j)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi₁ : Integrable (fun x => fderiv ℝ ψ.val x (momentumAxis j) * f x) volume :=
    (hcψ.mul hf.continuous).integrable_of_hasCompactSupport
      ((ψ.property.fderiv_apply ℝ (momentumAxis j)).mul_right)
  have hi₂ : Integrable (fun x => ψ.val x * fderiv ℝ f x (momentumAxis j)) volume :=
    (ψ.val.continuous.mul hcf).integrable_of_hasCompactSupport ψ.property.mul_right
  have hi₀ : Integrable (fun x => ψ.val x * f x) volume :=
    (ψ.val.continuous.mul hf.continuous).integrable_of_hasCompactSupport ψ.property.mul_right
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₀
    (fun x _ => (ψ.val.smooth 1).differentiable (by simp) x)
    (fun x _ => hf.differentiable (by simp) x)
  have hstar (x : Spatial.EuclideanSpace3) :
      fderiv ℝ ψ.val x (momentumAxis j) = star (fderiv ℝ φ.val x (momentumAxis j)) := by
    change fderiv ℝ (fun y => star (φ.val y)) x (momentumAxis j) = _
    exact congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] ℂ => L (momentumAxis j))
      (fderiv_star (𝕜 := ℝ) (f := (φ.val : Spatial.EuclideanSpace3 → ℂ)) (x := x))
  have hl : ⟪CompactSchwartzTest.toLp 2 φ,
      (pekarBarrierComplex_axis_memLp_two A ha j).toLp
        (fun x => fderiv ℝ (pekarBarrierComplex A a) x (momentumAxis j))⟫_ℂ =
      ∫ x, ψ.val x * fderiv ℝ f x (momentumAxis j) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [CompactSchwartzTest.toLp_ae 2 φ,
      (pekarBarrierComplex_axis_memLp_two A ha j).coeFn_toLp] with x hφ hd
    rw [hφ, hd]
    exact RCLike.inner_apply' _ _
  have hr : ⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ),
      (pekarBarrierComplex_memLp_two A ha).toLp (pekarBarrierComplex A a)⟫_ℂ =
      ∫ x, fderiv ℝ ψ.val x (momentumAxis j) * f x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.coordinateDerivative j φ),
      (pekarBarrierComplex_memLp_two A ha).coeFn_toLp] with x hφ hd
    rw [hφ, hd, hstar]
    exact RCLike.inner_apply' _ _
  rw [hl, hr]
  exact hibp

/-- The actual exponential barrier as an element of the original weak graph. -/
def pekarExponentialBarrierSobolev (A : ℝ) {a : ℝ} (ha : 0 < a) : SobolevWeakSpace 1 :=
  sobolevOrderOneOfWeakDerivatives
    ((pekarBarrierComplex_memLp_two A ha).toLp (pekarBarrierComplex A a))
    (fun j => (pekarBarrierComplex_axis_memLp_two A ha j).toLp
      (fun x => fderiv ℝ (pekarBarrierComplex A a) x (momentumAxis j)))
    (pekarBarrierComplex_weakDerivative_inner A ha)

lemma pekarExponentialBarrierSobolev_zeroth_ae (A : ℝ) {a : ℝ} (ha : 0 < a) :
    (pekarExponentialBarrierSobolev A ha).val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      pekarBarrierComplex A a := by
  simp only [pekarExponentialBarrierSobolev, sobolevOrderOneOfWeakDerivatives,
    sobolevOrderOneCoordinates_zero]
  exact (pekarBarrierComplex_memLp_two A ha).coeFn_toLp

lemma pekarExponentialBarrierSobolev_first_ae (A : ℝ) {a : ℝ} (ha : 0 < a) (j : Fin 3) :
    (pekarExponentialBarrierSobolev A ha).val (sobolevFirstIndex j) =ᵐ[volume]
      fun x => (fderiv ℝ (pekarExponentialBarrier A a) x (momentumAxis j) : ℂ) := by
  simp only [pekarExponentialBarrierSobolev, sobolevOrderOneOfWeakDerivatives,
    sobolevOrderOneCoordinates_first]
  filter_upwards [(pekarBarrierComplex_axis_memLp_two A ha j).coeFn_toLp] with x hx
  rw [hx, pekarBarrierComplex_axis]

lemma pekarExponentialBarrierSobolev_coordinate_real (A : ℝ) {a : ℝ} (ha : 0 < a)
    (β : SobolevMultiIndex 1) :
    ∀ᵐ x ∂volume, ((pekarExponentialBarrierSobolev A ha).val β x).im = 0 := by
  obtain ⟨o, rfl⟩ := sobolevOrderOneIndexEquiv.surjective β
  cases o with
  | none =>
    change ∀ᵐ x ∂volume,
      ((pekarExponentialBarrierSobolev A ha).val (SobolevMultiIndex.zero 1) x).im = 0
    filter_upwards [pekarExponentialBarrierSobolev_zeroth_ae A ha] with x hx
    rw [hx]
    rfl
  | some j =>
    change ∀ᵐ x ∂volume,
      ((pekarExponentialBarrierSobolev A ha).val (sobolevFirstIndex j) x).im = 0
    filter_upwards [pekarExponentialBarrierSobolev_first_ae A ha j] with x hx
    rw [hx]
    rfl

/-- The same graph element in the existing real fixed-conjugation subspace,
ready for the actual positive-part operation. -/
def pekarExponentialBarrierRealSobolev (A : ℝ) {a : ℝ} (ha : 0 < a) :
    SobolevRealWeakSpace 1 := by
  refine ⟨(pekarExponentialBarrierSobolev A ha).val, ?_⟩
  apply (mem_sobolevRealWeakGraph_iff _).mpr
  refine ⟨(pekarExponentialBarrierSobolev A ha).property, ?_⟩
  intro β
  apply Lp.ext
  filter_upwards [sobolevL2Conjugation_ae ((pekarExponentialBarrierSobolev A ha).val β),
    pekarExponentialBarrierSobolev_coordinate_real A ha β] with x hx hi
  rw [hx]
  apply Complex.ext <;> simp [hi]

end Spatial.Analysis

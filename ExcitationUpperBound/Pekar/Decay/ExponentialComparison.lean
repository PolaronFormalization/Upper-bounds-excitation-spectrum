import ExcitationUpperBound.Pekar.Decay.ExponentialSupersolution
import ExcitationUpperBound.Pekar.Decay.ExponentialBarrierSobolev
import ExcitationUpperBound.Pekar.EllipticTesting

/-! Global weak testing of the blueprint barrier. The Laplacian is actually
in L², so the compact-test identity extends by graph-core density. This is the
analytic justification for testing against an exterior positive part: no
exterior trace theorem or assumed residual is used. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

lemma one_le_pekarBarrierRadius (x : Spatial.EuclideanSpace3) :
    1 ≤ pekarBarrierRadius x := by
  have hp := pekarBarrierRadius_pos x
  have hs := pekarBarrierRadius_sq x
  nlinarith [sq_nonneg ‖x‖]

lemma pekarBarrierRadius_laplacian_le_three (x : Spatial.EuclideanSpace3) :
    pekarBarrierLaplacian pekarBarrierRadius x ≤ 3 := by
  rw [pekarBarrierRadius_laplacian]
  apply (div_le_iff₀ (pow_pos (pekarBarrierRadius_pos x) 3)).mpr
  have hs := pekarBarrierRadius_sq x
  have h1 := one_le_pekarBarrierRadius x
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (pekarBarrierRadius x))]

lemma norm_pekarExponentialBarrier_laplacian_le (A : ℝ) {a : ℝ} (ha : 0 < a)
    (x : Spatial.EuclideanSpace3) :
    ‖pekarBarrierLaplacian (pekarExponentialBarrier A a) x‖ ≤
      (a ^ 2 + 3 * a) * ‖pekarExponentialBarrier A a x‖ := by
  rw [pekarExponentialBarrier_laplacian, norm_mul]
  have hr : 0 ≤ ‖x‖ ^ 2 / pekarBarrierRadius x ^ 2 := by positivity
  have hr1 : ‖x‖ ^ 2 / pekarBarrierRadius x ^ 2 ≤ 1 := by
    apply (div_le_one (pow_pos (pekarBarrierRadius_pos x) 2)).mpr
    rw [pekarBarrierRadius_sq]
    linarith
  have hb : ‖a ^ 2 * (‖x‖ ^ 2 / pekarBarrierRadius x ^ 2) -
      a * pekarBarrierLaplacian pekarBarrierRadius x‖ ≤ a ^ 2 + 3 * a := by
    calc
      _ ≤ ‖a ^ 2 * (‖x‖ ^ 2 / pekarBarrierRadius x ^ 2)‖ +
          ‖a * pekarBarrierLaplacian pekarBarrierRadius x‖ := norm_sub_le _ _
      _ = a ^ 2 * (‖x‖ ^ 2 / pekarBarrierRadius x ^ 2) +
          a * pekarBarrierLaplacian pekarBarrierRadius x := by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg a) hr),
          Real.norm_of_nonneg (mul_nonneg ha.le (pekarBarrierRadius_laplacian_pos x).le)]
      _ ≤ _ := by
        have hd := mul_le_mul_of_nonneg_left (pekarBarrierRadius_laplacian_le_three x) ha.le
        nlinarith [hd, mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hr1)]
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (mul_comm _ _)

lemma pekarExponentialBarrier_laplacian_continuous (A a : ℝ) :
    Continuous (pekarBarrierLaplacian (pekarExponentialBarrier A a)) := by
  have he : pekarBarrierLaplacian (pekarExponentialBarrier A a) =
      fun x => pekarExponentialBarrier A a x *
        (a ^ 2 * (‖x‖ ^ 2 / pekarBarrierRadius x ^ 2) -
          a * ((3 + 2 * ‖x‖ ^ 2) / pekarBarrierRadius x ^ 3)) := by
    funext x
    rw [pekarExponentialBarrier_laplacian, pekarBarrierRadius_laplacian]
  rw [he]
  have hs := pekarBarrierRadius_contDiff.continuous
  exact (pekarExponentialBarrier_contDiff A a).continuous.mul
    ((continuous_const.mul ((continuous_norm.pow 2).div (hs.pow 2)
      (fun x => pow_ne_zero 2 (pekarBarrierRadius_pos x).ne'))).sub
      (continuous_const.mul ((continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).div
        (hs.pow 3) (fun x => pow_ne_zero 3 (pekarBarrierRadius_pos x).ne'))))

lemma pekarExponentialBarrier_laplacian_memLp_two (A : ℝ) {a : ℝ} (ha : 0 < a) :
    MemLp (pekarBarrierLaplacian (pekarExponentialBarrier A a)) 2
      (volume : Measure Spatial.EuclideanSpace3) :=
  (((pekarExponentialBarrier_memLp_two A ha).norm).const_mul (a ^ 2 + 3 * a)).mono'
    (pekarExponentialBarrier_laplacian_continuous A a).aestronglyMeasurable
    (Eventually.of_forall (norm_pekarExponentialBarrier_laplacian_le A ha))

lemma pekarExponentialBarrier_laplacian_complex_memLp_two (A : ℝ) {a : ℝ}
    (ha : 0 < a) : MemLp (fun x : Spatial.EuclideanSpace3 =>
      (pekarBarrierLaplacian (pekarExponentialBarrier A a) x : ℂ)) 2
      (volume : Measure Spatial.EuclideanSpace3) :=
  (pekarExponentialBarrier_laplacian_memLp_two A ha).ofReal

def pekarBarrierLaplacianClass (A : ℝ) {a : ℝ} (ha : 0 < a) : Spatial.OnePhonon :=
  (pekarExponentialBarrier_laplacian_complex_memLp_two A ha).toLp
    (fun x : Spatial.EuclideanSpace3 =>
      (pekarBarrierLaplacian (pekarExponentialBarrier A a) x : ℂ))

lemma pekarBarrierLaplacianClass_ae (A : ℝ) {a : ℝ} (ha : 0 < a) :
    pekarBarrierLaplacianClass A ha =ᵐ[volume]
      fun x => (pekarBarrierLaplacian (pekarExponentialBarrier A a) x : ℂ) := by
  unfold pekarBarrierLaplacianClass
  exact (pekarExponentialBarrier_laplacian_complex_memLp_two A ha).coeFn_toLp

private def barrierFirst (A a : ℝ) (j : Fin 3) (x : Spatial.EuclideanSpace3) : ℝ :=
  fderiv ℝ (pekarExponentialBarrier A a) x (momentumAxis j)

private lemma barrierFirst_contDiff (A a : ℝ) (j : Fin 3) :
    ContDiff ℝ ∞ (barrierFirst A a j) := by
  have he : barrierFirst A a j = fun x : Spatial.EuclideanSpace3 =>
      -a * pekarExponentialBarrier A a x * (x j / pekarBarrierRadius x) := by
    funext x
    unfold barrierFirst
    rw [fderiv_pekarExponentialBarrier_apply]
    simp [momentumAxis, EuclideanSpace.inner_single_right]
  rw [he]
  have hc : ContDiff ℝ ∞ (fun x : Spatial.EuclideanSpace3 => x j) :=
    (EuclideanSpace.proj j : Spatial.EuclideanSpace3 →L[ℝ] ℝ).contDiff
  exact (contDiff_const.mul (pekarExponentialBarrier_contDiff A a)).mul
    (hc.div pekarBarrierRadius_contDiff (fun x => (pekarBarrierRadius_pos x).ne'))

private lemma barrierFirst_complex_fderiv (A a : ℝ) (j : Fin 3)
    (x : Spatial.EuclideanSpace3) :
    fderiv ℝ (fun y => (barrierFirst A a j y : ℂ)) x (momentumAxis j) =
      (fderiv ℝ (barrierFirst A a j) x (momentumAxis j) : ℂ) := by
  have hf := (barrierFirst_contDiff A a j).differentiable (by simp) x
  exact congrArg (fun T : Spatial.EuclideanSpace3 →L[ℝ] ℂ => T (momentumAxis j))
    (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

private lemma barrierFirst_complex_contDiff (A a : ℝ) (j : Fin 3) :
    ContDiff ℝ ∞ (fun x => (barrierFirst A a j x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (barrierFirst_contDiff A a j)

private lemma barrier_compact_ibp (A a : ℝ) (j : Fin 3) (φ : CompactSchwartzTest) :
    (∫ x : Spatial.EuclideanSpace3,
      (barrierFirst A a j x : ℂ) * fderiv ℝ φ.val x (momentumAxis j)) =
      -∫ x : Spatial.EuclideanSpace3,
        (fderiv ℝ (barrierFirst A a j) x (momentumAxis j) : ℂ) * φ.val x := by
  let f : Spatial.EuclideanSpace3 → ℂ := fun x => (barrierFirst A a j x : ℂ)
  have hf : ContDiff ℝ ∞ f := barrierFirst_complex_contDiff A a j
  have hdf := (hf.continuous_fderiv (by simp)).clm_apply
    (continuous_const : Continuous (fun _ : Spatial.EuclideanSpace3 => momentumAxis j))
  have hdφ := ((φ.val.smooth 1).continuous_fderiv (by simp)).clm_apply
    (continuous_const : Continuous (fun _ : Spatial.EuclideanSpace3 => momentumAxis j))
  have hi₁ : Integrable (fun x => fderiv ℝ f x (momentumAxis j) * φ.val x) volume :=
    (hdf.mul φ.val.continuous).integrable_of_hasCompactSupport φ.property.mul_left
  have hi₂ : Integrable (fun x => f x * fderiv ℝ φ.val x (momentumAxis j)) volume :=
    (hf.continuous.mul hdφ).integrable_of_hasCompactSupport
      ((φ.property.fderiv_apply ℝ (momentumAxis j)).mul_left)
  have hi₀ : Integrable (fun x => f x * φ.val x) volume :=
    (hf.continuous.mul φ.val.continuous).integrable_of_hasCompactSupport φ.property.mul_left
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₀
    (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => (φ.val.smooth 1).differentiable (by simp) x)
  simpa only [f, barrierFirst_complex_fderiv] using he

theorem pekarExponentialBarrier_compact_weak_laplacian (A : ℝ) {a : ℝ}
    (ha : 0 < a) (φ : CompactSchwartzTest) :
    ⟪sobolevGradientCLM (pekarExponentialBarrierSobolev A ha),
      sobolevGradientCLM (compactTestToSobolev 1 φ)⟫_ℂ =
      -⟪pekarBarrierLaplacianClass A ha, CompactSchwartzTest.toLp 2 φ⟫_ℂ := by
  have hpair (j : Fin 3) :
      ⟪(pekarExponentialBarrierSobolev A ha).val (sobolevFirstIndex j),
        CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)⟫_ℂ =
        ∫ x, (barrierFirst A a j x : ℂ) * fderiv ℝ φ.val x (momentumAxis j) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [pekarExponentialBarrierSobolev_first_ae A ha j,
      CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.coordinateDerivative j φ)] with x hx hy
    rw [hx, hy]
    simp only [RCLike.inner_apply', Complex.star_def, Complex.conj_ofReal]
    rfl
  have hlap : ⟪pekarBarrierLaplacianClass A ha, CompactSchwartzTest.toLp 2 φ⟫_ℂ =
      ∫ x, (pekarBarrierLaplacian (pekarExponentialBarrier A a) x : ℂ) * φ.val x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [pekarBarrierLaplacianClass_ae A ha,
      CompactSchwartzTest.toLp_ae 2 φ] with x hx hy
    rw [hx, hy]
    simp only [RCLike.inner_apply', Complex.star_def, Complex.conj_ofReal]
  rw [PiLp.inner_apply]
  simp_rw [sobolevGradientCLM_apply, compactTestToSobolev_first_coordinate, hpair,
    barrier_compact_ibp]
  rw [hlap, Finset.sum_neg_distrib]
  congr 1
  have hi (j : Fin 3) : Integrable (fun x : Spatial.EuclideanSpace3 =>
      (fderiv ℝ (barrierFirst A a j) x (momentumAxis j) : ℂ) * φ.val x) volume := by
    have hc : Continuous (fun x : Spatial.EuclideanSpace3 =>
        (fderiv ℝ (barrierFirst A a j) x (momentumAxis j) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (((barrierFirst_contDiff A a j).continuous_fderiv (by simp)).clm_apply
          (continuous_const : Continuous (fun _ : Spatial.EuclideanSpace3 => momentumAxis j)))
    exact (hc.mul φ.val.continuous).integrable_of_hasCompactSupport φ.property.mul_left
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [pekarBarrierLaplacian, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rfl

/-- Equality extends to every actual H¹ test by continuity of both L²
pairings and density of the original compact core. -/
theorem pekarExponentialBarrier_weak_laplacian (A : ℝ) {a : ℝ} (ha : 0 < a)
    (h : SobolevWeakSpace 1) :
    ⟪sobolevGradientCLM (pekarExponentialBarrierSobolev A ha), sobolevGradientCLM h⟫_ℂ =
      -⟪pekarBarrierLaplacianClass A ha, h.val (SobolevMultiIndex.zero 1)⟫_ℂ := by
  have he := (denseRange_compactTestToSobolev 1).equalizer
    (((innerSL ℂ (sobolevGradientCLM (pekarExponentialBarrierSobolev A ha))).comp
      sobolevGradientCLM).continuous)
    ((((innerSL ℂ (pekarBarrierLaplacianClass A ha)).comp
      (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1))).continuous).neg)
    (funext fun φ => by
      change ⟪sobolevGradientCLM (pekarExponentialBarrierSobolev A ha),
        sobolevGradientCLM (compactTestToSobolev 1 φ)⟫_ℂ =
        -⟪pekarBarrierLaplacianClass A ha,
          (compactTestToSobolev 1 φ).val (SobolevMultiIndex.zero 1)⟫_ℂ
      rw [compactTestToSobolev_zeroth]
      exact pekarExponentialBarrier_compact_weak_laplacian A ha φ)
  exact congrFun he h

end Spatial.Analysis

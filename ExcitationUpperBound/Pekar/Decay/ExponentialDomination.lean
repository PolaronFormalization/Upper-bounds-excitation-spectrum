import ExcitationUpperBound.Pekar.Decay.ExponentialPositivePart
import ExcitationUpperBound.Pekar.ExteriorThreshold

/-! Actual positive-part comparison. The interior domination and exterior
potential bound are the two explicit geometric conditions in the source's
choice of barrier. All weak identities and L² products are derived. -/
noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace Spatial.Analysis

private lemma scalar_barrier_comparison {p w U μ a d : ℝ} (ha : 0 < a)
    (hU : U ≤ μ - a ^ 2) (hd : d ≤ (μ - U) * w) :
    (U * p + d - μ * p) * max (p - w) 0 ≤
      -(a ^ 2) * (max (p - w) 0) ^ 2 := by
  by_cases hp : 0 ≤ p - w
  · rw [max_eq_left hp]
    have ht := mul_nonneg (sub_nonneg.mpr hd) hp
    have ht' := mul_nonneg (show 0 ≤ μ - U - a ^ 2 by linarith) (sq_nonneg (p - w))
    nlinarith [ht, ht']
  · rw [max_eq_right (le_of_not_ge hp)]
    simp

private lemma l2_inner_re_integral (v w : Spatial.OnePhonon) :
    (⟪v, w⟫_ℂ).re = ∫ x, (⟪v x, w x⟫_ℂ).re := by
  rw [L2.inner_def]
  exact (integral_re (L2.integrable_inner (𝕜 := ℂ) v w)).symm

/-- The source comparison before the elementary choice of the amplitude.
There are no exterior trace, residual integrability, or weak-testing premises:
the actual Euler equation and the proved global barrier identity supply them. -/
theorem pekar_exponential_domination_of_inside_bound
    (f : SobolevRealWeakSpace 1)
    (hmass : ‖f.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex f) = pekarMassEnergy 1)
    {A a R : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (hU : ∀ x : Spatial.EuclideanSpace3, R < ‖x‖ →
      (pekarCoulombPotential (SobolevRealWeakSpace.toComplex f) x).re ≤
        -3 * pekarMassEnergy 1 - a ^ 2)
    (hinside : ∀ᵐ x ∂volume, ‖x‖ ≤ R →
      (f.val (SobolevMultiIndex.zero 1) x).re ≤ pekarExponentialBarrier A a x) :
    ∀ᵐ x ∂volume, (f.val (SobolevMultiIndex.zero 1) x).re ≤
      pekarExponentialBarrier A a x := by
  let u := SobolevRealWeakSpace.toComplex f
  let b := pekarExponentialBarrierRealSobolev A ha
  let d := f - b
  let z := sobolevPositivePart d
  let h := SobolevRealWeakSpace.toComplex z
  let μ : ℝ := -3 * pekarMassEnergy 1
  let Q : Spatial.OnePhonon := pekarPotentialElectron u + pekarBarrierLaplacianClass A ha -
    (μ : ℂ) • u.val (SobolevMultiIndex.zero 1)
  have hzrep : z.val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      fun x => ((max ((f.val (SobolevMultiIndex.zero 1) x).re -
        pekarExponentialBarrier A a x) 0 : ℝ) : ℂ) := by
    filter_upwards [sobolevPositivePart_zeroth_ae d,
      Lp.coeFn_sub (f.val (SobolevMultiIndex.zero 1)) (b.val (SobolevMultiIndex.zero 1)),
      pekarExponentialBarrierSobolev_zeroth_ae A ha] with x hz hd hb
    change z.val (SobolevMultiIndex.zero 1) x = _
    change d.val (SobolevMultiIndex.zero 1) x =
      f.val (SobolevMultiIndex.zero 1) x - b.val (SobolevMultiIndex.zero 1) x at hd
    change b.val (SobolevMultiIndex.zero 1) x = pekarBarrierComplex A a x at hb
    rw [hz, hd, hb]
    rfl
  have hQrep : Q =ᵐ[volume] fun x =>
      pekarCoulombPotential u x * u.val (SobolevMultiIndex.zero 1) x +
        (pekarBarrierLaplacian (pekarExponentialBarrier A a) x : ℂ) -
        (μ : ℂ) * u.val (SobolevMultiIndex.zero 1) x := by
    filter_upwards [Lp.coeFn_sub (pekarPotentialElectron u + pekarBarrierLaplacianClass A ha)
        ((μ : ℂ) • u.val (SobolevMultiIndex.zero 1)),
      Lp.coeFn_add (pekarPotentialElectron u) (pekarBarrierLaplacianClass A ha),
      Lp.coeFn_smul (μ : ℂ) (u.val (SobolevMultiIndex.zero 1)),
      pekarPotentialMul_ae u (u.val (SobolevMultiIndex.zero 1)),
      pekarBarrierLaplacianClass_ae A ha] with x hs ht hm hp hl
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs ht hm
    change Q x = _
    change Q x = _ at hs
    change pekarPotentialElectron u x =
      pekarCoulombPotential u x * u.val (SobolevMultiIndex.zero 1) x at hp
    rw [hs, ht, hm, hp, hl]
  have hpoint : ∀ᵐ x ∂volume,
      (⟪Q x, h.val (SobolevMultiIndex.zero 1) x⟫_ℂ).re ≤
        -(a ^ 2) * (⟪h.val (SobolevMultiIndex.zero 1) x,
          h.val (SobolevMultiIndex.zero 1) x⟫_ℂ).re := by
    filter_upwards [hQrep, hzrep, hinside,
      SobolevRealWeakSpace.coordinate_ae_real f (SobolevMultiIndex.zero 1)] with x hq hz hi hf
    change (⟪Q x, z.val (SobolevMultiIndex.zero 1) x⟫_ℂ).re ≤
      -(a ^ 2) * (⟪z.val (SobolevMultiIndex.zero 1) x,
        z.val (SobolevMultiIndex.zero 1) x⟫_ℂ).re
    rw [hq, hz]
    have hu : (u.val (SobolevMultiIndex.zero 1) x).im = 0 := hf
    simp only [RCLike.inner_apply', Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, hu, mul_zero, zero_mul, sub_zero, add_zero]
    change ((pekarCoulombPotential u x).re * (f.val (SobolevMultiIndex.zero 1) x).re +
      pekarBarrierLaplacian (pekarExponentialBarrier A a) x -
      μ * (f.val (SobolevMultiIndex.zero 1) x).re) *
        max ((f.val (SobolevMultiIndex.zero 1) x).re - pekarExponentialBarrier A a x) 0 ≤ _
    by_cases hx : (f.val (SobolevMultiIndex.zero 1) x).re ≤ pekarExponentialBarrier A a x
    · rw [max_eq_right (sub_nonpos.mpr hx)]
      simp
    · have hext : R < ‖x‖ := lt_of_not_ge (fun hin => hx (hi hin))
      have hthreshold := hU x hext
      have hsuper := pekarExponentialBarrier_supersolution hA ha
        (fun y => (pekarCoulombPotential u y).re) x hthreshold
      have hl : pekarBarrierLaplacian (pekarExponentialBarrier A a) x ≤
          (μ - (pekarCoulombPotential u x).re) * pekarExponentialBarrier A a x := by
        dsimp only [μ] at *
        linarith
      simpa only [pow_two] using scalar_barrier_comparison ha hthreshold hl
  have hpair : (⟪Q, h.val (SobolevMultiIndex.zero 1)⟫_ℂ).re ≤
      -(a ^ 2) * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 := by
    have hi := (L2.integrable_inner (𝕜 := ℂ) Q (h.val (SobolevMultiIndex.zero 1))).re
    have hj := (L2.integrable_inner (𝕜 := ℂ)
      (h.val (SobolevMultiIndex.zero 1)) (h.val (SobolevMultiIndex.zero 1))).re
    have hh := integral_mono_ae hi (hj.const_mul (-(a ^ 2))) hpoint
    rw [integral_const_mul] at hh
    change (∫ x, (⟪Q x, h.val (SobolevMultiIndex.zero 1) x⟫_ℂ).re) ≤
      -(a ^ 2) * ∫ x, (⟪h.val (SobolevMultiIndex.zero 1) x,
        h.val (SobolevMultiIndex.zero 1) x⟫_ℂ).re at hh
    rw [← l2_inner_re_integral, ← l2_inner_re_integral] at hh
    have hself : (⟪h.val (SobolevMultiIndex.zero 1),
        h.val (SobolevMultiIndex.zero 1)⟫_ℂ).re =
        ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ)
        (h.val (SobolevMultiIndex.zero 1) : Spatial.OnePhonon)
    rw [hself] at hh
    exact hh
  have heuler := pekar_minimizer_weak_euler u hmass henergy h
  have hbarrier := pekarExponentialBarrier_weak_laplacian A ha h
  have hgrad : sobolevGradientCLM (SobolevRealWeakSpace.toComplex d) =
      sobolevGradientCLM u - sobolevGradientCLM (pekarExponentialBarrierSobolev A ha) := by
    change sobolevGradientCLM (u - pekarExponentialBarrierSobolev A ha) = _
    exact map_sub sobolevGradientCLM _ _
  have heq : ⟪sobolevGradientCLM (SobolevRealWeakSpace.toComplex d),
      sobolevGradientCLM h⟫_ℂ = ⟪Q, h.val (SobolevMultiIndex.zero 1)⟫_ℂ := by
    rw [hgrad, inner_sub_left, hbarrier]
    change _ = ⟪pekarPotentialElectron u + pekarBarrierLaplacianClass A ha -
      (μ : ℂ) • u.val (SobolevMultiIndex.zero 1), h.val (SobolevMultiIndex.zero 1)⟫_ℂ
    rw [inner_sub_left, inner_add_left, inner_smul_left]
    simp only [Complex.conj_ofReal]
    dsimp only [μ]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat] at heuler ⊢
    linear_combination heuler
  have hnorm : ‖sobolevGradientCLM h‖ ^ 2 ≤
      -(a ^ 2) * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 := by
    rw [← sobolevPositivePart_gradient_inner_re d]
    exact (congrArg Complex.re heq).trans_le hpair
  have hz0 : h.val (SobolevMultiIndex.zero 1) = 0 := by
    have hs : 0 < a ^ 2 := sq_pos_of_pos ha
    have hn := sq_nonneg ‖sobolevGradientCLM h‖
    have hz := sq_nonneg ‖h.val (SobolevMultiIndex.zero 1)‖
    have hsq : ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 0 := by
      by_contra hne
      have ht : 0 < ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 :=
        lt_of_le_of_ne hz (Ne.symm hne)
      have hp := mul_pos hs ht
      nlinarith [hnorm, hp]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hzero := Lp.eq_zero_iff_ae_eq_zero.mp hz0
  filter_upwards [hzrep, hzero] with x hp hz
  change z.val (SobolevMultiIndex.zero 1) x = 0 at hz
  rw [hp] at hz
  have hm : max ((f.val (SobolevMultiIndex.zero 1) x).re -
      pekarExponentialBarrier A a x) 0 = 0 := Complex.ofReal_eq_zero.mp hz
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hm)

end Spatial.Analysis

import ExcitationUpperBound.Pekar.LinearizedFormScaling
import ExcitationUpperBound.Pekar.TangentChartRealParts

/-! Real/imaginary splitting of the actual electron Hessian. This is the
complex-tangent interface needed for the reverse chosen-Hessian kernel. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma pekarCenteredPotential_real_on_real (h : SobolevRealWeakSpace 1) :
    ∀ᵐ x ∂volume, (pekarPotentialCLM pekarCenteredMinimizer pekarCenteredMinimizer_mass
      pekarCenteredMinimizer_energy (h.val (SobolevMultiIndex.zero 1)) x).im = 0 := by
  rw [pekarPotentialCLM_apply]
  filter_upwards [pekarPotentialMul_ae pekarCenteredMinimizer (h.val (SobolevMultiIndex.zero 1)),
    SobolevRealWeakSpace.coordinate_ae_real h (SobolevMultiIndex.zero 1)] with x hp hr
  rw [hp]
  simp only [Complex.mul_im, pekarCoulombPotential_im, hr, mul_zero, zero_mul, add_zero]

lemma sobolevReal_gradient_inner_im (h k : SobolevRealWeakSpace 1) :
    (⟪sobolevGradientCLM (SobolevRealWeakSpace.toComplex h),
      sobolevGradientCLM (SobolevRealWeakSpace.toComplex k)⟫_ℂ).im = 0 := by
  rw [PiLp.inner_apply]
  change Complex.imCLM (∑ j : Fin 3,
    ⟪h.val (sobolevFirstIndex j), k.val (sobolevFirstIndex j)⟫_ℂ) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  exact L2.inner_im_eq_zero_of_ae_real _ _
    (SobolevRealWeakSpace.coordinate_ae_real h (sobolevFirstIndex j))
    (SobolevRealWeakSpace.coordinate_ae_real k (sobolevFirstIndex j))

/-- The original Hermitian electron form is real on actual real H¹ tests. -/
theorem pekarElectronSesq_real (h k : SobolevRealWeakSpace 1) :
    (pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass
      pekarCenteredMinimizer_energy (SobolevRealWeakSpace.toComplex h)
        (SobolevRealWeakSpace.toComplex k)).im = 0 := by
  have hg := sobolevReal_gradient_inner_im h k
  have hm := L2.inner_im_eq_zero_of_ae_real (h.val (SobolevMultiIndex.zero 1))
    (k.val (SobolevMultiIndex.zero 1))
    (SobolevRealWeakSpace.coordinate_ae_real h (SobolevMultiIndex.zero 1))
    (SobolevRealWeakSpace.coordinate_ae_real k (SobolevMultiIndex.zero 1))
  have hp := L2.inner_im_eq_zero_of_ae_real
    (pekarPotentialCLM pekarCenteredMinimizer pekarCenteredMinimizer_mass
      pekarCenteredMinimizer_energy (h.val (SobolevMultiIndex.zero 1)))
    (k.val (SobolevMultiIndex.zero 1)) (pekarCenteredPotential_real_on_real h)
    (SobolevRealWeakSpace.coordinate_ae_real k (SobolevMultiIndex.zero 1))
  change (⟪(SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1),
    (SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1)⟫_ℂ).im = 0 at hm
  change (⟪pekarPotentialCLM pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy
      ((SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1)),
    (SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1)⟫_ℂ).im = 0 at hp
  unfold pekarElectronSesq
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, hg, hm, hp, mul_zero, sub_zero]

private lemma electron_add_right (h k l : SobolevWeakSpace 1) :
    pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass
      pekarCenteredMinimizer_energy h (k+l) =
      pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy h k +
      pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy h l := by
  rw [← pekarElectronSesq_conj_symm, pekarElectronSesq_add_left, star_add,
    pekarElectronSesq_conj_symm, pekarElectronSesq_conj_symm]

private lemma electron_smul_right (h k : SobolevWeakSpace 1) (c : ℂ) :
    pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass
      pekarCenteredMinimizer_energy h (c • k) =
      c * pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy h k := by
  rw [← pekarElectronSesq_conj_symm, pekarElectronSesq_smul_left, star_mul, star_star,
    pekarElectronSesq_conj_symm]
  exact mul_comm
    (pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy h k) c

/-- The electron quadratic splits exactly, not merely by a norm bound. -/
theorem pekarElectronForm_real_imag_split (h k : SobolevRealWeakSpace 1) :
    pekarElectronForm pekarCenteredMinimizer
      (SobolevRealWeakSpace.toComplex h + Complex.I • SobolevRealWeakSpace.toComplex k) =
      pekarElectronForm pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex h) +
      pekarElectronForm pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex k) := by
  let B := pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
  let u := SobolevRealWeakSpace.toComplex h
  let v := SobolevRealWeakSpace.toComplex k
  have hi := pekarElectronSesq_real h k
  change (B u v).im = 0 at hi
  have hs : B v u = B u v := by
    have hc := pekarElectronSesq_conj_symm pekarCenteredMinimizer pekarCenteredMinimizer_mass
      pekarCenteredMinimizer_energy v u
    have hstar : star (B u v) = B u v := by
      apply Complex.ext <;>
        simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, hi, neg_zero]
    exact hc.symm.trans hstar
  have he : B (u + Complex.I • v) (u + Complex.I • v) = B u u + B v v := by
    dsimp only [B]
    rw [pekarElectronSesq_add_left, electron_add_right, electron_add_right,
      electron_smul_right, pekarElectronSesq_smul_left, pekarElectronSesq_smul_left,
      electron_smul_right]
    change B u u + Complex.I * B u v +
      ((star Complex.I) * B v u + (star Complex.I) * (Complex.I * B v v)) = _
    rw [hs]
    norm_num only [Complex.star_def, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    dsimp only [B]
    ring
  have hr := congrArg Complex.re he
  simp only [Complex.add_re] at hr
  change pekarElectronForm pekarCenteredMinimizer (u + Complex.I • v) =
    pekarElectronForm pekarCenteredMinimizer u + pekarElectronForm pekarCenteredMinimizer v
  rw [← pekarElectronSesq_re_self pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy (u + Complex.I • v),
    ← pekarElectronSesq_re_self pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy u,
    ← pekarElectronSesq_re_self pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy v]
  exact hr

private local instance : Fact (1 ≤ (6 / 5 : ENNReal)) := ⟨by
  have he : ENNReal.ofReal (6/5 : ℝ) = (6/5 : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [← he]
  simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 6/5 by norm_num)⟩

/-- The source real cross field ignores the imaginary tangent exactly. -/
theorem pekarCrossDensityField_real_imag (h k : SobolevRealWeakSpace 1) :
    sobolevCrossDensityField pekarCenteredMinimizer
      (SobolevRealWeakSpace.toComplex h + Complex.I • SobolevRealWeakSpace.toComplex k) =
      sobolevCrossDensityField pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex h) := by
  let u := SobolevRealWeakSpace.toComplex h
  let v := SobolevRealWeakSpace.toComplex k
  let z := u + Complex.I • v
  have hz : z.val (SobolevMultiIndex.zero 1) = u.val (SobolevMultiIndex.zero 1) +
      Complex.I • v.val (SobolevMultiIndex.zero 1) := by
    have ha := (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).map_add u (Complex.I • v)
    have hs := (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).map_smul Complex.I v
    exact ha.trans (congrArg (fun w : Spatial.OnePhonon => u.val (SobolevMultiIndex.zero 1) + w) hs)
  have hd : sobolevCrossDensity pekarCenteredMinimizer z =ᵐ[volume]
      sobolevCrossDensity pekarCenteredMinimizer u := by
    filter_upwards [SobolevRealWeakSpace.coordinate_ae_real pekarCenteredRealMinimizer
        (SobolevMultiIndex.zero 1),
      SobolevRealWeakSpace.coordinate_ae_real k (SobolevMultiIndex.zero 1),
      Lp.coeFn_add (u.val (SobolevMultiIndex.zero 1)) (Complex.I • v.val (SobolevMultiIndex.zero 1)),
      Lp.coeFn_smul Complex.I (v.val (SobolevMultiIndex.zero 1))] with x hψ hk ha hs
    change (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1) x).im = 0 at hψ
    change (v.val (SobolevMultiIndex.zero 1) x).im = 0 at hk
    unfold sobolevCrossDensity
    rw [hz, ha]
    simp only [Pi.add_apply]
    rw [hs]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.star_def, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, hψ, hk, zero_mul, mul_zero, one_mul,
      sub_zero, add_zero, zero_add, neg_zero]
  let hA := (sobolevCrossDensity_memLp_sixFifths pekarCenteredMinimizer z).ofReal (K := ℂ)
  let hB := (sobolevCrossDensity_memLp_sixFifths pekarCenteredMinimizer u).ofReal (K := ℂ)
  have he : hA.toLp (fun x => (sobolevCrossDensity pekarCenteredMinimizer z x : ℂ)) =
      hB.toLp (fun x => (sobolevCrossDensity pekarCenteredMinimizer u x : ℂ)) := by
    apply Lp.ext
    filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp, hd] with x ha hb hx
    with_unfolding_all exact
      (ha.trans ((congrArg (fun r : ℝ => (r : ℂ)) hx).trans hb.symm))
  change rieszDualSobolevOperator
      (hA.toLp (fun x => (sobolevCrossDensity pekarCenteredMinimizer z x : ℂ))) =
    rieszDualSobolevOperator
      (hB.toLp (fun x => (sobolevCrossDensity pekarCenteredMinimizer u x : ℂ)))
  exact congrArg rieszDualSobolevOperator he

/-- The exact real/imaginary Hessian decomposition Q(h+ik)=ℓ[h]+a[k]. -/
theorem pekarQuarticQ_real_imag_split (h k : SobolevRealWeakSpace 1) :
    pekarQuarticQ (SobolevRealWeakSpace.toComplex h + Complex.I • SobolevRealWeakSpace.toComplex k) =
      pekarPhysicalLinearizedRealForm h h +
        pekarElectronForm pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex k) := by
  rw [pekarPhysicalLinearizedRealForm_self]
  unfold pekarQuarticQ pekarQuarticLinearField
  rw [pekarElectronForm_real_imag_split, pekarCrossDensityField_real_imag]
  ring

end Spatial.Analysis

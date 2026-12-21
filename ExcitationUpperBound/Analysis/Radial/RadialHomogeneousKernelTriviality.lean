import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelWeakFlux
import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelPositive
import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelContinuation

/-! No smooth radial H¹ weak solution of the actual homogeneous Volterra
operator survives. Zero initial data use finite subdivision; either nonzero
sign contradicts the strictly positive Q-pairing. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Interval InnerProductSpace
namespace Spatial.Analysis

private lemma homogeneous_term_neg (q v : ℝ → ℝ) (r : ℝ) :
    radialHomogeneousVolterraTerm q (fun s => -v s) r =
      -radialHomogeneousVolterraTerm q v r := by
  have he : (fun s => radialVolterraKernel r s * q s * (-v s)) =
      (fun s => -(radialVolterraKernel r s * q s * v s)) := by
    funext s
    ring
  unfold radialHomogeneousVolterraTerm
  rw [he, intervalIntegral.integral_neg]
  ring

/-- Exact source homogeneous-kernel theorem for the actual unit-Choquard Q.
The weak equation and its source use only the original H¹/L² carriers.
Smooth real radiality is precisely the explicit source hypothesis. -/
theorem radialHomogeneousKernel_trivial
    (P : Spatial.EuclideanSpace3 → ℝ) (hP : ContDiff ℝ ∞ P)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → P x = P y)
    (h : SobolevWeakSpace 1)
    (hh : h.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (P x : ℂ)))
    (f : Spatial.OnePhonon)
    (hf : f =ᵐ[volume] (fun x => pekarUnitChoquardPotential x *
      h.val (SobolevMultiIndex.zero 1) x -
      (radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile (radialHomogeneousProfile P) ‖x‖ : ℂ)))
    (hweak : WeakLaplacianEquation 1 (h.val (SobolevMultiIndex.zero 1)) f) :
    (∀ x, P x = 0) ∧ h = 0 := by
  let v := radialHomogeneousProfile P
  have hv : ContDiff ℝ ∞ v := radialHomogeneousProfile_contDiff P hP
  have hradial : ∀ x, P x = v ‖x‖ := radialHomogeneousProfile_radial P hrad
  have hh' : h.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (v ‖x‖ : ℂ)) := by
    filter_upwards [hh] with x hx
    rw [hx, hradial x]
  have hflux : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv v t)
      (r ^ 2 * ((1 - (pekarUnitChoquardPotential (r • momentumAxis 2)).re) * v r +
        radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v r)) r := by
    intro r hr
    exact radialHomogeneous_weak_flux P hP hrad h hh f hf hweak hr
  have hvzero : v 0 = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · let Pm : Spatial.EuclideanSpace3 → ℝ := fun x => -P x
      let vm := radialHomogeneousProfile Pm
      have hPm : ContDiff ℝ ∞ Pm := hP.neg
      have hmr : ∀ x y, ‖x‖ = ‖y‖ → Pm x = Pm y := by
        intro x y hxy
        exact congrArg Neg.neg (hrad x y hxy)
      have hhm : (-h).val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (Pm x : ℂ)) := by
        filter_upwards [hh, Lp.coeFn_neg (h.val (SobolevMultiIndex.zero 1))] with x hx hn
        change (-h.val (SobolevMultiIndex.zero 1)) x = _
        rw [hn]
        change -(h.val (SobolevMultiIndex.zero 1) x) = (Pm x : ℂ)
        rw [hx]
        simp only [Pm, Complex.ofReal_neg]
      have hfm : (-f) =ᵐ[volume] (fun x => pekarUnitChoquardPotential x *
          (-h).val (SobolevMultiIndex.zero 1) x -
          (radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile vm ‖x‖ : ℂ)) := by
        filter_upwards [hf, Lp.coeFn_neg f, Lp.coeFn_neg (h.val (SobolevMultiIndex.zero 1))]
          with x hx hfn hhn
        rw [hfn]
        change -(f x) =
          pekarUnitChoquardPotential x * (-h.val (SobolevMultiIndex.zero 1)) x -
            (radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile (fun s => -v s) ‖x‖ : ℂ)
        rw [hhn]
        change -(f x) =
          pekarUnitChoquardPotential x * (-(h.val (SobolevMultiIndex.zero 1) x)) -
            (radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile (fun s => -v s) ‖x‖ : ℂ)
        rw [hx, homogeneous_term_neg, Complex.ofReal_neg]
        ring
      have hwm : WeakLaplacianEquation 1 ((-h).val (SobolevMultiIndex.zero 1)) (-f) := by
        intro φ
        change ⟪-(h.val (SobolevMultiIndex.zero 1)),
          sobolevEllipticTestOperator 1 (compactTestToSobolev 2 φ)⟫_ℂ =
          ⟪-f, CompactSchwartzTest.toLp 2 φ⟫_ℂ
        rw [inner_neg_left, inner_neg_left, hweak φ]
      have hhm' : (-h).val (SobolevMultiIndex.zero 1) =ᵐ[volume]
          (fun x => (vm ‖x‖ : ℂ)) := by
        filter_upwards [hhm] with x hx
        rw [hx, radialHomogeneousProfile_radial Pm hmr x]
      exact radialHomogeneous_no_positive_initial vm (radialHomogeneousProfile_contDiff Pm hPm)
        (-h) hhm' (-f) hfm hwm
        (fun r hr => radialHomogeneous_weak_flux Pm hPm hmr (-h) hhm (-f) hfm hwm hr)
        (show 0 < vm 0 from neg_pos.mpr hneg)
    · exact radialHomogeneous_no_positive_initial v hv h hh' f hf hweak hflux hpos
  have haxis : Continuous (fun r : ℝ => r • momentumAxis 2) := by fun_prop
  have hV : Continuous (fun r : ℝ => (pekarUnitChoquardPotential (r • momentumAxis 2)).re) :=
    Complex.continuous_re.comp (pekarUnitChoquardPotential_continuous.comp haxis)
  have hzero : EqOn v (fun _ => 0) (Ici 0) := by
    apply radialHomogeneousVolterra_zero pekarUnitChoquardRadialProfile
      (fun r => (pekarUnitChoquardPotential (r • momentumAxis 2)).re) v
      pekarUnitChoquardRadialProfile_continuous hV hv.continuous hvzero
    intro r hr
    have hi := radialHomogeneous_integral_equation_of_flux v hv hflux hr
    simpa only [hvzero, zero_add] using hi
  have hPzero : ∀ x, P x = 0 := fun x => (hradial x).trans (hzero (norm_nonneg x))
  refine ⟨hPzero, ?_⟩
  apply sobolevWeakSpace_zeroth_injective 1
  apply Lp.ext
  filter_upwards [hh] with x hx
  rw [hx, hPzero]
  simp

end Spatial.Analysis

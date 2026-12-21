import ExcitationUpperBound.Pekar.Decay.ExponentialDomination
import ExcitationUpperBound.Pekar.RealSmoothness

/-! The all-point order-zero exponential bound in `lem:v4-exponential`.
The radius, amplitude, actual H¹ comparison and continuous representative
are all constructed from the original normalized nonnegative minimizer. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Spatial.Analysis

theorem pekar_real_minimizer_exponential_bound (f : SobolevRealWeakSpace 1)
    (hmass : ‖f.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex f) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (f.val (SobolevMultiIndex.zero 1) x).re)
    {a : ℝ} (ha : 0 < a) (halt : a < Real.sqrt (-3 * pekarMassEnergy 1)) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : Spatial.EuclideanSpace3,
      ‖pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex f) x‖ ≤
        A * Real.exp (-a * ‖x‖) := by
  let u := SobolevRealWeakSpace.toComplex f
  have hu : ∀ᵐ x ∂volume, (u.val (SobolevMultiIndex.zero 1) x).im = 0 :=
    SobolevRealWeakSpace.coordinate_ae_real f (SobolevMultiIndex.zero 1)
  have hreg := pekar_real_minimizer_smooth u hmass henergy hu
  have hb := (hreg.2.1 []).2.2
  change Bornology.IsBounded (range (pekarMinimizerRepresentative u)) at hb
  obtain ⟨B, hBpos, hB⟩ := hb.exists_pos_norm_le
  have ha2 : a ^ 2 < -3 * pekarMassEnergy 1 := (Real.lt_sqrt ha.le).mp halt
  obtain ⟨R, hRpos, hR⟩ := exists_pekarCoulombPotential_exterior_threshold u ha2
  let S : ℝ := Real.sqrt (1 + R ^ 2)
  let A : ℝ := (2 * B) * Real.exp (a * S)
  have hA : 0 < A := mul_pos (by positivity) (Real.exp_pos _)
  have hinterior (x : Spatial.EuclideanSpace3) (hx : ‖x‖ ≤ R) :
      (pekarMinimizerRepresentative u x).re ≤ pekarExponentialBarrier A a x := by
    have hs : pekarBarrierRadius x ≤ S := by
      apply Real.sqrt_le_sqrt
      simpa only [add_comm] using
        add_le_add_left ((sq_le_sq₀ (norm_nonneg x) hRpos.le).mpr hx) 1
    have hexp : 1 ≤ Real.exp (a * S + -a * pekarBarrierRadius x) := by
      apply Real.one_le_exp_iff.mpr
      nlinarith
    have hw : 2 * B ≤ pekarExponentialBarrier A a x := by
      change 2 * B ≤ ((2 * B) * Real.exp (a * S)) *
        Real.exp (-a * pekarBarrierRadius x)
      rw [mul_assoc, ← Real.exp_add]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hexp (show 0 ≤ 2 * B by positivity)
    have hψ : (pekarMinimizerRepresentative u x).re ≤ B :=
      (Complex.re_le_norm _).trans (hB _ (mem_range_self x))
    exact hψ.trans ((by linarith : B ≤ 2 * B).trans hw)
  have hrep := pekarMinimizerRepresentative_ae u hmass henergy
  have hinside : ∀ᵐ x ∂volume, ‖x‖ ≤ R →
      (f.val (SobolevMultiIndex.zero 1) x).re ≤ pekarExponentialBarrier A a x := by
    filter_upwards [hrep] with x hx
    change f.val (SobolevMultiIndex.zero 1) x = pekarMinimizerRepresentative u x at hx
    rw [hx]
    exact hinterior x
  have hdom := pekar_exponential_domination_of_inside_bound f hmass henergy hA.le ha
    (R := R) (fun x hx => hR x hx.le) hinside
  have hmaxae : (fun x : Spatial.EuclideanSpace3 =>
      max ((pekarMinimizerRepresentative u x).re - pekarExponentialBarrier A a x) 0)
      =ᵐ[volume] (fun _ => (0 : ℝ)) := by
    filter_upwards [hrep, hdom] with x hx hd
    change f.val (SobolevMultiIndex.zero 1) x = pekarMinimizerRepresentative u x at hx
    rw [hx] at hd
    exact max_eq_right (sub_nonpos.mpr hd)
  have hmaxcont : Continuous (fun x : Spatial.EuclideanSpace3 =>
      max ((pekarMinimizerRepresentative u x).re - pekarExponentialBarrier A a x) 0) :=
    ((Complex.continuous_re.comp (continuous_pekarMinimizerRepresentative u)).sub
      (pekarExponentialBarrier_contDiff A a).continuous).max continuous_const
  have heq := continuous_eq_of_ae_eq_volume hmaxcont continuous_const hmaxae
  have hpoint (x : Spatial.EuclideanSpace3) :
      (pekarMinimizerRepresentative u x).re ≤ pekarExponentialBarrier A a x := by
    have hz := congrFun heq x
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq hz)
  refine ⟨A, hA, ?_⟩
  intro x
  have him := pekarMinimizerRepresentative_im u hmass hu hpos x
  have hpositive := pekarMinimizerRepresentative_re_pos u hmass hu hpos x
  have hreal : pekarMinimizerRepresentative u x =
      ((pekarMinimizerRepresentative u x).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  calc
    ‖pekarMinimizerRepresentative u x‖ = (pekarMinimizerRepresentative u x).re := by
      conv_lhs => rw [hreal]
      rw [Complex.norm_real, Real.norm_of_nonneg hpositive.le]
    _ ≤ pekarExponentialBarrier A a x := hpoint x
    _ ≤ A * Real.exp (-a * ‖x‖) := pekarExponentialBarrier_le hA.le ha.le x

end Spatial.Analysis

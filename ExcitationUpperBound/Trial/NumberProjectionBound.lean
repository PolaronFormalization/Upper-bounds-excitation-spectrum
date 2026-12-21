import ExcitationUpperBound.Trial.Gram.LeadingGramIdentity
import ExcitationUpperBound.Trial.SelectedNumberLocalization
import ExcitationUpperBound.Analysis.Gaussian.GaussianLocalization

/-! The actual projected number insertion has the same α⁻³ norm-square scale. -/

noncomputable section
set_option autoImplicit false

namespace Spatial

open MeasureTheory Filter Bosons Analysis
open scoped InnerProductSpace

variable {J : Type*}

def pekarDampedProductGramBound (c α : ℝ) : ℝ :=
  (α ^ 3)⁻¹ * gaussianMoment (V := Spatial.EuclideanSpace3) 0 c +
    Real.exp (-c * α ^ 2) * ∫ y, ‖pekarElectronAutocorrelation y‖

theorem pekarDampedProductGramBound_nonneg (c α : ℝ) (hα : 0 ≤ α) :
    0 ≤ pekarDampedProductGramBound c α := by
  unfold pekarDampedProductGramBound
  exact add_nonneg
    (mul_nonneg (inv_nonneg.mpr (pow_nonneg hα _)) (gaussianMoment_nonneg 0 c))
    (mul_nonneg (Real.exp_pos _).le (integral_nonneg (fun _ => norm_nonneg _)))

theorem pekarLeadingFiberProjection_damped_norm_sq
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr : |r| < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (α : ℝ), 0 < α → ∀ (P : Spatial.EuclideanSpace3) (z : Spatial.Bosons.BosonicFockSpace),
      ‖pekarLeadingFiberProjection b α P (numberDamping r hr.le z)‖ ^ 2 ≤
        pekarDampedProductGramBound c α * ‖z‖ ^ 2 := by
  obtain ⟨c,hc,hkernel⟩ := pekarRelativeWeylKernel_gaussian_bound b r hr
  refine ⟨c,hc,?_⟩
  intro α hα P z
  let U := numberDamping r hr.le z
  let K := pekarLeadingGramKernel b α P U U
  have hK : Integrable K := pekarLeadingGramKernel_integrable b α P U U
  have hb (y : Spatial.EuclideanSpace3) :
      ‖K y‖ ≤ (‖pekarElectronAutocorrelation y‖ * ‖z‖ ^ 2) *
        Real.exp (-(α ^ 2 * (c * min (‖y‖ ^ 2) 1))) := by
    have h := hkernel α P y z z
    change ‖pekarElectronAutocorrelation y * pekarPhysicalWeylPairing b α P y U U‖ ≤ _
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq
    rw [show -c * α ^ 2 * min (‖y‖ ^ 2) 1 =
      -(α ^ 2 * (c * min (‖y‖ ^ 2) 1)) by ring]
    ring
  have h := gaussian_localized_integrable_and_integral_bound K hK.aestronglyMeasurable
    (fun y => c * min (‖y‖ ^ 2) 1)
    (fun y => ‖pekarElectronAutocorrelation y‖ * ‖z‖ ^ 2) 0 hc hα (sq_nonneg ‖z‖)
    (fun _ => le_rfl)
    (fun y => ⟨mul_nonneg (norm_nonneg _) (sq_nonneg _),
      mul_le_of_le_one_left (sq_nonneg _) (pekarElectronAutocorrelation_norm_le y)⟩)
    (by simpa only [pow_zero, one_mul] using
      pekarElectronAutocorrelation_integrable.norm.mul_const (‖z‖ ^ 2))
    (Eventually.of_forall (fun y => by simpa only [pow_zero, one_mul] using hb y))
  have he : ‖pekarLeadingFiberProjection b α P U‖ ^ 2 = ‖∫ y, K y‖ := by
    rw [← pekarLeadingFiberProjection_inner, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_norm]
  rw [he]
  apply h.2.trans_eq
  simp only [Spatial.EuclideanSpace3, finrank_euclideanSpace, Fintype.card_fin, add_zero,
    pow_zero, one_mul, integral_mul_const, pekarDampedProductGramBound]
  ring

theorem pekarSelectedNumberProjection_norm_sq
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η)
      (v : Fin (n+1) → ℂ) (α : ℝ), 0 < α → ∀ (P : Spatial.EuclideanSpace3),
      ‖pekarLeadingFiberProjection b α P (numberDomainNumber (a.numberTrialMap v))‖ ^ 2 ≤
        (pekarDampedProductGramBound c α *
          (2 * numberDampingHalfConstant (pekarTrialNumberDamping n)) ^ 2) *
            ‖a.physicalVector v‖ ^ 2 := by
  have hr : |pekarTrialNumberDamping n| < 1 := by
    rw [abs_of_pos (pekarTrialNumberDamping_pos n)]
    exact pekarTrialNumberDamping_lt_one n
  obtain ⟨c,hc,h⟩ := pekarLeadingFiberProjection_damped_norm_sq b _ hr
  refine ⟨c,hc,?_⟩
  intro L ε η a v α hα P
  obtain ⟨z,hz,hn⟩ := a.numberAction_damping_preimage v
  rw [← hz]
  exact (h α hα P z).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hn 2)
      (pekarDampedProductGramBound_nonneg c α hα.le)).trans_eq (by ring))

end Spatial

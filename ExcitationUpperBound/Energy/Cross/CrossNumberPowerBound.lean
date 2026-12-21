import ExcitationUpperBound.Energy.Cross.CrossNumberBound
import ExcitationUpperBound.Variational.GramPowerBounds

/-! Matched-cutoff decay of the actual cross number term. The projected
number insertion and correction each have the Gaussian norm-square scale,
so their pairing is O(α⁻³) and its energy contribution is O(α⁻⁶). -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
set_option maxRecDepth 4000
set_option maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
namespace Spatial
open Analysis Bosons

/-- A common nonnegative scale factors out of two square-root bounds. -/
theorem sqrt_product_le_common_scale {x y a b z : ℝ}
    (hx : x≤a*z) (hy : y≤b*z) (ha : 0≤a) (hb : 0≤b) (hz : 0≤z) :
    Real.sqrt x*Real.sqrt y≤(Real.sqrt a*Real.sqrt b)*z := by
  have hx' := (Real.sqrt_le_sqrt hx).trans_eq (Real.sqrt_mul ha z)
  have hy' := (Real.sqrt_le_sqrt hy).trans_eq (Real.sqrt_mul hb z)
  calc
    _ ≤ (Real.sqrt a*Real.sqrt z)*(Real.sqrt b*Real.sqrt z) :=
      mul_le_mul hx' hy' (Real.sqrt_nonneg _) (by positivity)
    _ = (Real.sqrt a*Real.sqrt b)*(Real.sqrt z)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hz]

/-- The actual projected damping bound has a uniform Gaussian scale. -/
theorem pekarDampedProductGramBound_power_bound {c : ℝ} (hc : 0<c) :
    ∃ C : ℝ, 0≤C ∧ ∀ α : ℝ, 1≤α →
      pekarDampedProductGramBound c α≤C*α^(-3:ℝ) := by
  obtain ⟨G,hG,hgauss⟩ := exists_gaussian_inverse_power_bound 3 hc
  let H := ∫ y : Spatial.EuclideanSpace3, ‖pekarElectronAutocorrelation y‖
  have hH : 0≤H := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨gaussianMoment (V := Spatial.EuclideanSpace3) 0 c+G*H,
    add_nonneg (gaussianMoment_nonneg _ _) (mul_nonneg hG hH),fun α hα => ?_⟩
  have hαpos := zero_lt_one.trans_le hα
  have hg : Real.exp (-c*α^2)≤G*α^(-3:ℝ) := by simpa using hgauss α hαpos
  have hh := mul_le_mul_of_nonneg_right hg hH
  unfold pekarDampedProductGramBound
  rw [inverse_nat_power_eq_rpow α hαpos 3]
  norm_num only [Nat.cast_ofNat]
  change α^(-3:ℝ)*gaussianMoment (V := Spatial.EuclideanSpace3) 0 c+
    Real.exp (-c*α^2)*H≤_
  nlinarith only [hh]

/-- Actual cross-number pairing bound, uniform over all selected finite
squeezing spaces and all momenta. -/
theorem pekarSelectedCrossNumber_matched_bound {I J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (α : ℝ) (hα : 1≤α) (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η)
      (v : Fin (n+1) → ℂ) (P : Spatial.EuclideanSpace3),
      ‖⟪pekarLeadingFiberProjection b α P (numberDomainNumber (a.numberTrialMap v)),
        (pekarCorrectionFiberFormInput b bF α P α (zero_lt_one.trans_le hα)
          α (zero_lt_one.trans_le hα) (a.numberTrialMap v)).val⟫_ℂ‖≤
        C*α^(-3:ℝ)*‖a.physicalVector v‖^2 := by
  obtain ⟨c₀,hc₀,c₁,hc₁,hcross⟩ := pekarSelectedCrossNumber_bound (I := I) b n
  obtain ⟨C₀,hC₀,hprod⟩ := pekarDampedProductGramBound_power_bound hc₀
  obtain ⟨C₁,hC₁,hcorr⟩ := pekarCorrectionGramBound_matched_bound hc₁ (pekarTrialNumberDamping n)
  let Q := (2*numberDampingHalfConstant (pekarTrialNumberDamping n))^2
  have hQ : 0≤Q := sq_nonneg _
  let C := Real.sqrt (C₀*Q)*Real.sqrt (4*C₁)
  refine ⟨C,by dsimp [C]; positivity,fun bF α hα ε η a v P => ?_⟩
  have hαpos := zero_lt_one.trans_le hα
  have hx : pekarDampedProductGramBound c₀ α*Q≤(C₀*Q)*α^(-3:ℝ) :=
    (mul_le_mul_of_nonneg_right (hprod α hα) hQ).trans_eq (by ring)
  have hy : 4*pekarCorrectionGramBound c₁ (pekarTrialNumberDamping n) α α≤
      (4*C₁)*α^(-3:ℝ) :=
    (mul_le_mul_of_nonneg_left (hcorr α hα) (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)
  have hs := sqrt_product_le_common_scale hx hy (mul_nonneg hC₀ hQ)
    (mul_nonneg (by norm_num) hC₁) (Real.rpow_nonneg hαpos.le (-3))
  exact (hcross bF α ε η a v α hαpos P α hαpos hα hαpos hα).trans
    (mul_le_mul_of_nonneg_right hs (sq_nonneg _))

/-- Including the literal −2α⁻³ cross-energy factor yields the stronger
α⁻⁶ remainder, without a momentum-ball restriction. -/
theorem pekarSelectedCrossNumber_energy_bound {I J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (α : ℝ) (hα : 1≤α) (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η)
      (v : Fin (n+1) → ℂ) (P : Spatial.EuclideanSpace3),
      |(-2*α^(-3:ℝ))*
        (⟪pekarLeadingFiberProjection b α P (numberDomainNumber (a.numberTrialMap v)),
          (pekarCorrectionFiberFormInput b bF α P α (zero_lt_one.trans_le hα)
            α (zero_lt_one.trans_le hα) (a.numberTrialMap v)).val⟫_ℂ).re|≤
        C*α^(-6:ℝ)*‖a.physicalVector v‖^2 := by
  obtain ⟨C,hC,hcross⟩ := pekarSelectedCrossNumber_matched_bound (I := I) b n
  refine ⟨2*C,by positivity,fun bF α hα ε η a v P => ?_⟩
  have hαpos := zero_lt_one.trans_le hα
  have h := (Complex.abs_re_le_norm _).trans (hcross bF α hα ε η a v P)
  have hh := mul_le_mul_of_nonneg_left h (show 0≤2*α^(-3:ℝ) by positivity)
  rw [abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg hαpos.le (-3))]
  rw [show |(-2:ℝ)|=2 by norm_num]
  apply hh.trans_eq
  have hp : α^(-3:ℝ)*α^(-3:ℝ)=α^(-6:ℝ) := by rw [← Real.rpow_add hαpos]; norm_num
  calc
    _ = (2*C)*(α^(-3:ℝ)*α^(-3:ℝ))*‖a.physicalVector v‖^2 := by ring
    _ = _ := by rw [hp]

end Spatial

import ExcitationUpperBound.Energy.Cross.DressingCrossLocalization
import ExcitationUpperBound.Energy.Cross.DressingCrossIdentity

/-! The constant-dressing contribution to the physical mixed energy is
O(α⁻⁶), uniformly on the actual finite-dimensional selected trial space. -/

noncomputable section
set_option maxHeartbeats 700000
namespace Spatial
open MeasureTheory Analysis Bosons
open scoped InnerProductSpace
variable {I J : Type*}

theorem pekarSelectedDressingCross_integral_bound [Countable I]
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (α : ℝ) (hα : 1≤α) (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η)
      (v : Fin (n+1)→ℂ) (P : Spatial.EuclideanSpace3),
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      ‖∫ y,pekarDressingCrossKernel b bF α P α (lt_of_lt_of_le zero_lt_one hα)
        α (lt_of_lt_of_le zero_lt_one hα) (a.numberTrialMap v) y‖≤
        C*α^(-4:ℝ)*‖a.physicalVector v‖^2 := by
  obtain ⟨c,hc,hlocal⟩ := pekarSelectedDressingCross_local_bound (I:=I) b n
  obtain ⟨e,he,D,hD,hexterior⟩ := pekarSelectedDressingCross_exterior_bound (I:=I) b n
  let T : Spatial.EuclideanSpace3→ℝ := fun y=>D*Real.exp (-(pekarElectronDecayRate/2)*‖y‖)
  have hT (y : Spatial.EuclideanSpace3) : 0≤T y := by dsimp only[T];positivity
  have hTi : Integrable T :=
    (integrable_spatial_exp_neg_norm (half_pos pekarElectronDecayRate_pos)).const_mul D
  obtain ⟨C,hC,h⟩ := gaussian_local_exterior_integral_bound 1 (ρ:=pekarTranslationVacuumRadius)
    (t:=2) hc he (pekarDressingCrossLocalConstant_nonneg n) (by norm_num) T hT hTi
  refine ⟨C,hC,fun bF α hα ε η a v P hP => ?_⟩
  have hh:=h α hα (‖a.physicalVector v‖^2) (sq_nonneg _) 
    (pekarDressingCrossKernel b bF α P α (lt_of_lt_of_le zero_lt_one hα)
      α (lt_of_lt_of_le zero_lt_one hα) (a.numberTrialMap v))
    (fun y hy=>by
      simpa only [show -(2:ℝ)/2=(-1:ℝ) by norm_num,Real.rpow_neg_one] using
        hlocal bF α hα ε η a v P y hP hy)
    (fun y hy=>by
      have ht:=hexterior bF α hα ε η a v P y hP hy
      convert ht using 1 <;> (try dsimp only[T]) <;> ring)
  simpa only [show (-3:ℝ)-2/2=(-4:ℝ) by norm_num] using hh

/-- The actual constant-dressing part of the `-2 α⁻¹` mixed energy, after
its field factor `α⁻¹`, is smaller than the required remainder. -/
theorem pekarSelectedDressingCross_energy_bound [Countable I]
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (α : ℝ) (hα : 1≤α) (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η)
      (v : Fin (n+1)→ℂ) (P : Spatial.EuclideanSpace3),
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      |(-2*α⁻¹^2)*(∫ y,pekarDressingCrossKernel b bF α P
        α (lt_of_lt_of_le zero_lt_one hα) α (lt_of_lt_of_le zero_lt_one hα)
          (a.numberTrialMap v) y).re|≤C*α^(-6:ℝ)*‖a.physicalVector v‖^2 := by
  obtain ⟨C,hC,h⟩ := pekarSelectedDressingCross_integral_bound (I:=I) b n
  refine ⟨2*C,by positivity,fun bF α hα ε η a v P hP => ?_⟩
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  let z:=∫ y,pekarDressingCrossKernel b bF α P α hα0 α hα0 (a.numberTrialMap v) y
  have hz : |z.re|≤C*α^(-4:ℝ)*‖a.physicalVector v‖^2 :=
    (Complex.abs_re_le_norm z).trans (h bF α hα ε η a v P hP)
  have hp : α⁻¹^2*α^(-4:ℝ)=α^(-6:ℝ) := by
    rw [inv_pow,mul_comm]
    convert rpow_mul_inverse_nat_power α (-4) hα0 2 using 1 <;> norm_num
  change |(-2*α⁻¹^2)*z.re|≤_
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
    abs_of_nonneg (sq_nonneg α⁻¹)]
  exact (mul_le_mul_of_nonneg_left hz (by positivity : 0≤2*α⁻¹^2)).trans_eq (by
    calc
      _ = (2*C)*(α⁻¹^2*α^(-4:ℝ))*‖a.physicalVector v‖^2 := by ring
      _ = _ := by rw [hp])

end Spatial

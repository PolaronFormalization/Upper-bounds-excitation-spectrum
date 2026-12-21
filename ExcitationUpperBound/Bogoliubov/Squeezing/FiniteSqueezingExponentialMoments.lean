import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingMomentBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-! A genuine exponential-number domain from the proved factorial moments.

The exponential vector is constructed as a norm-convergent series of actual
number powers. Sector evaluation identifies it with exp(κ N) of the squeezed
vector. No exponential-domain or number-tail estimate is assumed.
-/

noncomputable section
open scoped InnerProductSpace BigOperators Classical

namespace Spatial.Bosons
variable {K : Type*} {M : ℕ}

def finiteSqueezingExponentialTerm
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd1 : ∀ i, d i < 1) (κ : ℝ)
    (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (r : ℕ) : Spatial.Bosons.BosonicFockSpace :=
  (((κ^r/(r.factorial : ℝ)) : ℝ) : ℂ) •
    finiteModePhysicalDilation b d hd1 (((finiteSqueezingShiftedNumberOperator b d)^r) v).val

def finiteSqueezingExponentialLift
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd1 : ∀ i, d i < 1) (κ : ℝ)
    (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) : Spatial.Bosons.BosonicFockSpace :=
  (Real.exp (-κ) : ℂ) • ∑' r, finiteSqueezingExponentialTerm b d hd1 κ v r

theorem finiteSqueezingExponentialTerm_norm_le
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd1 : ∀ i, d i < 1) {β T κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ)
    (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, β ≤ 1-d i) (htrace : ∑ i, d i ≤ T)
    (m : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (hv : HasParticleNumberAtMost m v.val) (r : ℕ) :
    ‖finiteSqueezingExponentialTerm b d hd1 κ v r‖ ≤
      (κ * (2*finiteSqueezingMomentConstant β T*((m : ℝ)+1)))^r * ‖v.val‖ := by
  rw [finiteSqueezingExponentialTerm, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), LinearIsometryEquiv.norm_map]
  have h := finiteSqueezingShiftedNumberOperator_pow_norm_le b d hβ hd hgap htrace r m v hv
  calc
    _ ≤ (κ^r/(r.factorial : ℝ)) *
        ((2*finiteSqueezingMomentConstant β T*((m : ℝ)+1))^r*(r.factorial : ℝ)*‖v.val‖) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      have hr : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
      rw [mul_pow]
      field_simp
      simp only [mul_pow]
      ring

theorem finiteSqueezingExponentialTerm_summable
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd1 : ∀ i, d i < 1) {β T κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ)
    (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, β ≤ 1-d i) (htrace : ∑ i, d i ≤ T)
    (m : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (hv : HasParticleNumberAtMost m v.val)
    (hsmall : κ * (2*finiteSqueezingMomentConstant β T*((m : ℝ)+1)) < 1) :
    Summable (finiteSqueezingExponentialTerm b d hd1 κ v) := by
  have hT : 0 ≤ T := (Finset.sum_nonneg (fun i _ => hd i)).trans htrace
  have hC := finiteSqueezingMomentConstant_nonneg hβ hT
  have hr : ‖κ * (2*finiteSqueezingMomentConstant β T*((m : ℝ)+1))‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact hsmall
  exact ((summable_geometric_of_norm_lt_one hr).mul_right ‖v.val‖).of_norm_bounded
    (finiteSqueezingExponentialTerm_norm_le b d hd1 hβ hκ hd hgap htrace m v hv)

/-- Sector identification of the actual norm-convergent exponential series. -/
theorem finiteSqueezingExponentialLift_sector
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd1 : ∀ i, d i < 1) {β T κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ)
    (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, β ≤ 1-d i) (htrace : ∑ i, d i ≤ T)
    (m : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (hv : HasParticleNumberAtMost m v.val)
    (hsmall : κ * (2*finiteSqueezingMomentConstant β T*((m : ℝ)+1)) < 1) (n : ℕ) :
    finiteSqueezingExponentialLift b d hd1 κ v n =
      (Real.exp (κ*(n : ℝ)) : ℂ) • (finiteModePhysicalDilation b d hd1 v.val) n := by
  have hs := finiteSqueezingExponentialTerm_summable b d hd1 hβ hκ hd hgap htrace m v hv hsmall
  have heval := (lp.evalCLM ℂ Spatial.Bosons.Sector 2 n).map_tsum hs
  change (∑' r, finiteSqueezingExponentialTerm b d hd1 κ v r) n =
    ∑' r, finiteSqueezingExponentialTerm b d hd1 κ v r n at heval
  have hexp : HasSum (fun r : ℕ =>
      (((κ : ℂ)*((n : ℂ)+1))^r/(r.factorial : ℂ)))
        (Complex.exp ((κ : ℂ)*((n : ℂ)+1))) := by
    simpa only [Complex.exp_eq_exp_ℂ] using
      NormedSpace.expSeries_div_hasSum_exp ((κ : ℂ)*((n : ℂ)+1))
  have hsector : (∑' r, finiteSqueezingExponentialTerm b d hd1 κ v r n) =
      Complex.exp ((κ : ℂ)*((n : ℂ)+1)) • (finiteModePhysicalDilation b d hd1 v.val) n := by
    rw [← (hexp.smul_const ((finiteModePhysicalDilation b d hd1 v.val) n)).tsum_eq]
    apply tsum_congr
    intro r
    change (((κ^r/(r.factorial : ℝ)) : ℝ) : ℂ) •
      (finiteModePhysicalDilation b d hd1 (((finiteSqueezingShiftedNumberOperator b d)^r) v).val) n = _
    rw [finiteSqueezingShiftedNumberOperator_pow_sector, smul_smul]
    congr 1
    push_cast
    rw [mul_pow]
    ring
  change (Real.exp (-κ) : ℂ) • (∑' r, finiteSqueezingExponentialTerm b d hd1 κ v r) n = _
  rw [heval, hsector, smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem finiteSqueezingExponentialLift_norm_le
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd1 : ∀ i, d i < 1) {β T κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ)
    (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, β ≤ 1-d i) (htrace : ∑ i, d i ≤ T)
    (m : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (hv : HasParticleNumberAtMost m v.val)
    (hsmall : κ * (2*finiteSqueezingMomentConstant β T*((m : ℝ)+1)) < 1) :
    ‖finiteSqueezingExponentialLift b d hd1 κ v‖ ≤
      (1-κ*(2*finiteSqueezingMomentConstant β T*((m : ℝ)+1)))⁻¹ * ‖v.val‖ := by
  have hT : 0 ≤ T := (Finset.sum_nonneg (fun i _ => hd i)).trans htrace
  have hC := finiteSqueezingMomentConstant_nonneg hβ hT
  have hr : ‖κ * (2*finiteSqueezingMomentConstant β T*((m : ℝ)+1))‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact hsmall
  have hnorm := tsum_of_norm_bounded
    ((hasSum_geometric_of_norm_lt_one hr).mul_right ‖v.val‖)
    (finiteSqueezingExponentialTerm_norm_le b d hd1 hβ hκ hd hgap htrace m v hv)
  unfold finiteSqueezingExponentialLift
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hκ))
    (norm_nonneg _)).trans (by simpa only [one_mul] using hnorm)

end Spatial.Bosons

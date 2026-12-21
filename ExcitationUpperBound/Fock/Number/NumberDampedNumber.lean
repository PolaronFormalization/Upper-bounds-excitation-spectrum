import ExcitationUpperBound.Fock.Number.NumberDampingSmoothing
import ExcitationUpperBound.Fock.Number.NumberOperatorGraphCovariance
import ExcitationUpperBound.Fock.Weyl.VacuumComplementWeyl

/-! Number insertions on actual exponentially damped Fock vectors.
The construction supplies the original number-half domain, bounded damping
preimages, and preservation of every vacuum direction. -/

noncomputable section

namespace Spatial.Bosons

open Spatial.HilbertSpace

private theorem numberDampingNumber_coefficient (r : ℝ) (hr0 : 0≤r) (hr1 : r<1) (n : ℕ) :
    0≤(n : ℝ)*r^n ∧ (n : ℝ)*r^n≤numberDampingHalfConstant r := by
  have hs : HasSum (fun k : ℕ => ((k:ℝ)+1)*r^k) (numberDampingHalfConstant r) := by
    simpa only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, numberDampingHalfConstant] using
      hasSum_choose_mul_geometric_of_norm_lt_one 1
        (show ‖r‖<1 by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
  refine ⟨mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr0 n),?_⟩
  calc
    _ ≤ ((n:ℝ)+1)*r^n := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr0 n)
    _ ≤ ∑' k : ℕ, ((k:ℝ)+1)*r^k :=
      hs.summable.le_tsum n (fun k _ => mul_nonneg (by positivity) (pow_nonneg hr0 k))
    _ = _ := hs.tsum_eq

private theorem numberDampingNumber_fiber_bound (r : ℝ) (hr0 : 0≤r) (hr1 : r<1) (n : ℕ) :
    ‖(((n:ℝ)*r^n : ℝ):ℂ) • ContinuousLinearMap.id ℂ (Spatial.Bosons.Sector n)‖≤numberDampingHalfConstant r := by
  have hn := numberDampingNumber_coefficient r hr0 hr1 n
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn.1]
  exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := Spatial.Bosons.Sector n)) hn.1).trans
    (by simpa only [mul_one] using hn.2)

/-- The bounded literal multiplier N rᴺ. -/
def numberDampingNumberMap (r : ℝ) (hr0 : 0≤r) (hr1 : r<1) :
    Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  diagonalMap (fun n => (((n:ℝ)*r^n : ℝ):ℂ) • ContinuousLinearMap.id ℂ (Spatial.Bosons.Sector n))
    (numberDampingHalfConstant_nonneg r) (numberDampingNumber_fiber_bound r hr0 hr1)

theorem numberDampingNumberMap_sector (r : ℝ) (hr0 : 0≤r) (hr1 : r<1)
    (z : Spatial.Bosons.BosonicFockSpace) (n : ℕ) :
    numberDampingNumberMap r hr0 hr1 z n = (((n:ℝ)*r^n : ℝ):ℂ) • z n := rfl

theorem numberDampingNumberMap_norm (r : ℝ) (hr0 : 0≤r) (hr1 : r<1) (z : Spatial.Bosons.BosonicFockSpace) :
    ‖numberDampingNumberMap r hr0 hr1 z‖≤numberDampingHalfConstant r*‖z‖ :=
  diagonal_norm_bound _ (numberDampingHalfConstant_nonneg r)
    (numberDampingNumber_fiber_bound r hr0 hr1) z

theorem numberDomainNumber_sector (u : PhononNumberGraph) (n : ℕ) :
    numberDomainNumber u n = (n:ℂ) • (numberDomainEmbedding 1 zero_le_one u) n := by
  rw [numberDomainNumber_apply, Spatial.Bosons.numberDiagonal_apply]
  rw [numberDomainEmbedding_apply]
  rfl

/-- Strict damping constructs NΓ in the original complete half-number graph. -/
def numberDampedNumberHalf (r : ℝ) (hr0 : 0≤r) (hr1 : r<1) (z : Spatial.Bosons.BosonicFockSpace) :
    PhononNumberFormGraph :=
  numberDampingHalfMap r hr0 hr1 (numberDampingNumberMap r hr0 hr1 z)

theorem numberDampedNumberHalf_norm (r : ℝ) (hr0 : 0≤r) (hr1 : r<1) (z : Spatial.Bosons.BosonicFockSpace) :
    ‖numberDampedNumberHalf r hr0 hr1 z‖≤numberDampingHalfConstant r^2*‖z‖ := by
  exact (numberDampingHalfMap_norm r hr0 hr1 _).trans
    ((mul_le_mul_of_nonneg_left (numberDampingNumberMap_norm r hr0 hr1 z)
      (numberDampingHalfConstant_nonneg r)).trans_eq (by ring))

/-- The constructed vector is exactly the original maximal number action. -/
theorem numberDampedNumberHalf_identity (r : ℝ) (hr0 : 0<r) (hr1 : r<1)
    (z : Spatial.Bosons.BosonicFockSpace) (u : PhononNumberGraph)
    (hu : numberDomainEmbedding 1 zero_le_one u =
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) z) :
    numberDomainEmbedding (1/2) (by norm_num) (numberDampedNumberHalf r hr0.le hr1 z) =
      numberDomainNumber u := by
  rw [numberDampedNumberHalf, numberDampingHalfMap_ambient]
  apply lp.ext
  funext n
  rw [numberDamping_sector, numberDampingNumberMap_sector, numberDomainNumber_sector,
    hu, numberDamping_sector, smul_smul, smul_smul, mul_pow, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  ring

/-- The same literal number action has a bounded damping preimage. -/
theorem numberDampedNumberPreimage_identity (r : ℝ) (hr0 : 0<r) (hr1 : r<1)
    (z : Spatial.Bosons.BosonicFockSpace) (u : PhononNumberGraph)
    (hu : numberDomainEmbedding 1 zero_le_one u =
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) z) :
    numberDamping r (by rw [abs_of_pos hr0]; exact hr1.le)
      (numberDampingNumberMap r hr0.le hr1 z) = numberDomainNumber u := by
  rw [← numberDampingHalfMap_ambient]
  exact numberDampedNumberHalf_identity r hr0 hr1 z u hu

/-- Multiplying sectors by their particle number preserves every annihilation
vacuum direction, independently of any basis or squeezing construction. -/
theorem annihilation_vacuum_number_action (f : Spatial.Bosons.OneBoson)
    (u v : PhononNumberFormGraph)
    (hv : ∀ n : ℕ, (numberDomainEmbedding (1/2) (by norm_num) v) n =
      (n:ℂ) • (numberDomainEmbedding (1/2) (by norm_num) u) n)
    (hu : ordinaryAnnihilationHalfMap f u=0) : ordinaryAnnihilationHalfMap f v=0 := by
  apply lp.ext
  funext n
  have hz := congrArg (fun z : Spatial.Bosons.BosonicFockSpace => z n) hu
  simp only [ordinaryAnnihilationHalfMap_apply, Spatial.Bosons.ordinaryAnnihilation_apply] at hz ⊢
  change Spatial.Bosons.sectorAnnihilation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n
    ((numberDomainEmbedding (1/2) (by norm_num) v) (n+1))=0
  rw [hv, map_smul]
  change Spatial.Bosons.sectorAnnihilation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n
    ((numberDomainEmbedding (1/2) (by norm_num) u) (n+1))=0 at hz
  rw [hz, smul_zero]

theorem HasVacuumComplement.number_action {M : ℕ} {K : Type*}
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (u v : PhononNumberFormGraph)
    (hv : ∀ n : ℕ, (numberDomainEmbedding (1/2) (by norm_num) v) n =
      (n:ℂ) • (numberDomainEmbedding (1/2) (by norm_num) u) n)
    (hu : HasVacuumComplement b u) : HasVacuumComplement b v :=
  fun k => annihilation_vacuum_number_action (b (Sum.inr k)) u v hv (hu k)

end Spatial.Bosons

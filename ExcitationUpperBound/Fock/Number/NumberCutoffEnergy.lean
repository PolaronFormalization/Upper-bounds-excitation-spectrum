import ExcitationUpperBound.Fock.NumberCutoffFormLift
noncomputable section
open scoped InnerProductSpace ENNReal
namespace Spatial.Bosons
open Spatial.Analysis

/-- The original maximal strong number input of an actual particle cutoff. -/
def numberCutoffStrongInput (N : ℕ) (u : Spatial.Bosons.BosonicFockSpace) : Spatial.Bosons.numberOperator.domain :=
  ⟨cutoff Spatial.Bosons.Sector N u,Spatial.Bosons.scalarDiagonal_cutoff_mem Spatial.Bosons.Sector (fun n => (n:ℝ)) N u⟩

theorem numberCutoffStrongInput_val (N : ℕ) (u : Spatial.Bosons.BosonicFockSpace) :
    (numberCutoffStrongInput N u).val=cutoff Spatial.Bosons.Sector N u := rfl

/-- Sharp unshifted number-half cutoff norm: sqrt N, without an extra one. -/
theorem numberHalfMap_numberCutoffFormLift_bound (N : ℕ) (u : Spatial.Bosons.BosonicFockSpace) :
    ‖numberHalfMap (numberCutoffFormLift N u)‖ ≤ Real.sqrt (N:ℝ)*‖u‖ := by
  let v := numberHalfWeightedInput (numberCutoffFormLift N u)
  have hv : v.val=cutoff Spatial.Bosons.Sector N u := numberCutoffFormLift_embedding N u
  have h : ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) v‖ ≤ ‖(Real.sqrt (N:ℝ):ℂ) • u‖ := by
    apply lp.norm_mono (by norm_num : (2:ℝ≥0∞) ≠ 0)
    intro n
    rw [Spatial.Bosons.numberPower_apply Spatial.Bosons.Sector (1/2) (by norm_num),hv,cutoff_apply]
    change ‖(((n:ℝ)^(1/2:ℝ):ℝ):ℂ) • (if n ≤ N then u n else 0)‖ ≤
      ‖(Real.sqrt (N:ℝ):ℂ) • u n‖
    by_cases hn : n ≤ N
    · rw [if_pos hn]
      simp only [norm_smul,Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (1/2:ℝ)),
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg (u n))
      rw [←Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (Nat.cast_le.mpr hn)
    · rw [if_neg hn,smul_zero,norm_zero]
      exact norm_nonneg _
  change ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) v‖ ≤ _
  simpa only [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)] using h

/-- The original number square-root pairing on strong number inputs.
Both series are absolutely convergent native Hilbert inner products. -/
theorem number_half_pairing_on_number (u v : Spatial.Bosons.numberOperator.domain) :
    inner ℂ (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (numberConjugationHalfInput u))
      (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (numberConjugationHalfInput v))=
      inner ℂ u.val (Spatial.Bosons.numberOperator v) := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  rw [Spatial.Bosons.numberPower_apply Spatial.Bosons.Sector (1/2) (by norm_num),Spatial.Bosons.numberPower_apply Spatial.Bosons.Sector (1/2) (by norm_num),Spatial.Bosons.numberDiagonal_apply]
  let s : ℝ := (n:ℝ)^(1/2:ℝ)
  change inner ℂ ((s:ℂ) • u.val n)
    ((s:ℂ) • v.val n)=inner ℂ (u.val n) ((n:ℂ) • v.val n)
  simp only [inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  have hr : s^2=(n:ℝ) := by
    dsimp only [s]
    rw [←Real.sqrt_eq_rpow,Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  have hc : (s:ℂ)^2=(n:ℂ) := by exact_mod_cast hr
  calc
    _ = (s:ℂ)^2*inner ℂ (u.val n) (v.val n) := by ring
    _ = _ := by rw [hc]

end Spatial.Bosons

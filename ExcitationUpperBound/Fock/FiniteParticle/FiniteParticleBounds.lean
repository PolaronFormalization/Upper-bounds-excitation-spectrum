import ExcitationUpperBound.Fock.FiniteParticle.FiniteParticleNumberForm
import ExcitationUpperBound.Fock.NumberCutoffFormLift

/-! Support and norm estimates for the original finite-particle operators. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical ENNReal

namespace Spatial.Bosons
open Spatial.Analysis

/-- The actual particle sectors above m vanish. -/
def HasParticleNumberAtMost (m : ℕ) (u : Spatial.Bosons.BosonicFockSpace) : Prop :=
  ∀ n, m < n → u n = 0

theorem HasParticleNumberAtMost.mono {m n : ℕ} {u : Spatial.Bosons.BosonicFockSpace}
    (hu : HasParticleNumberAtMost m u) (hmn : m ≤ n) : HasParticleNumberAtMost n u :=
  fun k hk => hu k (lt_of_le_of_lt hmn hk)

theorem HasParticleNumberAtMost.cutoff {m : ℕ} {u : Spatial.Bosons.BosonicFockSpace}
    (hu : HasParticleNumberAtMost m u) : cutoff Spatial.Bosons.Sector m u = u := by
  apply lp.ext
  funext n
  rw [cutoff_apply]
  by_cases hn : n ≤ m
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn, hu n (lt_of_not_ge hn)]

theorem finiteParticleNumberFormGraph_norm_le (m : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector)
    (hv : HasParticleNumberAtMost m v.val) :
    ‖finiteParticleNumberFormGraph v‖ ≤ Real.sqrt ((m : ℝ) + 1) * ‖v.val‖ := by
  have h := numberCutoffFormLift_of_cutoff m (finiteParticleNumberFormGraph v)
    (by simpa only [finiteParticleNumberFormGraph_embedding] using hv.cutoff)
  rw [finiteParticleNumberFormGraph_embedding] at h
  rw [← h]
  simpa only [Nat.cast_add, Nat.cast_one] using numberCutoffFormLift_bound m v.val

theorem finiteParticleNumber_support (m : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector)
    (hv : HasParticleNumberAtMost m v.val) :
    HasParticleNumberAtMost m (finiteParticleNumber v).val := by
  intro n hn
  rw [finiteParticleNumber_sector, hv n hn, smul_zero]

theorem finiteParticleAnnihilation_support (f : Spatial.Bosons.OneBoson) (m : ℕ)
    (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (hv : HasParticleNumberAtMost m v.val) :
    HasParticleNumberAtMost m (finiteParticleAnnihilation f v).val := by
  intro n hn
  change Spatial.Bosons.maximalSectorAnnihilation (Spatial.Bosons.sectorAnnihilation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f))
    (ccrFiniteAnnihilationInput f v) n = 0
  calc
    _ = Spatial.Bosons.sectorAnnihilation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n (v.val (n+1)) :=
      Spatial.Bosons.maximalSectorAnnihilation_apply _ (ccrFiniteAnnihilationInput f v) n
    _ = 0 := by rw [hv (n+1) (by omega), map_zero]

theorem finiteParticleCreation_support (f : Spatial.Bosons.OneBoson) (m : ℕ)
    (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (hv : HasParticleNumberAtMost m v.val) :
    HasParticleNumberAtMost (m+1) (finiteParticleCreation f v).val := by
  intro n hn
  change Spatial.Bosons.maximalSectorCreation (Spatial.Bosons.sectorCreation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f))
    (ccrFiniteCreationInput f v) n = 0
  cases n with
  | zero => omega
  | succ n =>
    calc
      _ = Spatial.Bosons.sectorCreation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n (v.val n) :=
        Spatial.Bosons.maximalSectorCreation_succ _ (ccrFiniteCreationInput f v) n
      _ = 0 := by rw [hv n (by omega), map_zero]

theorem finiteParticleField_support (f : Spatial.Bosons.OneBoson) (m : ℕ)
    (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (hv : HasParticleNumberAtMost m v.val) :
    HasParticleNumberAtMost (m+1) (finiteParticleField f v).val := by
  intro n hn
  change (finiteParticleAnnihilation f v).val n + (finiteParticleCreation f v).val n = 0
  rw [finiteParticleAnnihilation_support f m v hv n (by omega),
    finiteParticleCreation_support f m v hv n hn, add_zero]

theorem finiteParticleNumber_norm_le (m : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector)
    (hv : HasParticleNumberAtMost m v.val) :
    ‖(finiteParticleNumber v).val‖ ≤ (m : ℝ) * ‖v.val‖ := by
  have h : ‖(finiteParticleNumber v).val‖ ≤ ‖(m : ℂ) • v.val‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro n
    change ‖(finiteParticleNumber v).val n‖ ≤ ‖(m : ℂ) • v.val n‖
    rw [finiteParticleNumber_sector]
    by_cases hn : n ≤ m
    · simp only [norm_smul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (norm_nonneg _)
    · simp only [hv n (lt_of_not_ge hn), smul_zero, norm_zero, le_refl]
  simpa only [norm_smul, Complex.norm_natCast] using h

theorem finiteParticleAnnihilation_norm_le (f : Spatial.Bosons.OneBoson) (m : ℕ)
    (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (hv : HasParticleNumberAtMost m v.val) :
    ‖(finiteParticleAnnihilation f v).val‖ ≤
      ‖f‖ * Real.sqrt ((m : ℝ) + 1) * ‖v.val‖ := by
  rw [finiteParticleAnnihilation_form_value]
  have h := ordinaryAnnihilationHalfLinear_norm f (finiteParticleNumberFormGraph v)
  change ‖ordinaryAnnihilationHalfMap f (finiteParticleNumberFormGraph v)‖ ≤ _ at h
  exact h.trans (by
    have hb := mul_le_mul_of_nonneg_left (finiteParticleNumberFormGraph_norm_le m v hv) (norm_nonneg f)
    simpa only [mul_assoc] using hb)

theorem finiteParticleCreation_norm_le (f : Spatial.Bosons.OneBoson) (m : ℕ)
    (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (hv : HasParticleNumberAtMost m v.val) :
    ‖(finiteParticleCreation f v).val‖ ≤
      ‖f‖ * Real.sqrt ((m : ℝ) + 1) * ‖v.val‖ := by
  let g := finiteParticleNumberFormGraph v
  have h : ‖(finiteParticleCreation f v).val‖ ≤ ‖f‖ * ‖g‖ := by
    rw [finiteParticleCreation_form_value]
    have h' := creation_root_norm ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f)
      (show (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (1/2)).domain from g)
    rw [ordinaryKernel_opNorm] at h'
    convert! h' using 1
    congr 1
    congr 1
    exact Subtype.ext (numberDomainEmbedding_apply (1/2) (by norm_num) g)
  exact h.trans (by
    have hb := mul_le_mul_of_nonneg_left (finiteParticleNumberFormGraph_norm_le m v hv) (norm_nonneg f)
    simpa only [g, mul_assoc] using hb)

theorem finiteParticleField_norm_le (f : Spatial.Bosons.OneBoson) (m : ℕ)
    (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (hv : HasParticleNumberAtMost m v.val) :
    ‖(finiteParticleField f v).val‖ ≤
      2 * ‖f‖ * Real.sqrt ((m : ℝ) + 1) * ‖v.val‖ := by
  rw [finiteParticleField_form_value]
  have h := ordinaryFieldHalfLinear_norm f (finiteParticleNumberFormGraph v)
  change ‖ordinaryFieldHalfMap f (finiteParticleNumberFormGraph v)‖ ≤ _ at h
  exact h.trans (by
    have hb := mul_le_mul_of_nonneg_left (finiteParticleNumberFormGraph_norm_le m v hv)
      (show 0 ≤ 2 * ‖f‖ by positivity)
    simpa only [mul_assoc] using hb)

theorem finiteParticleModalNumber_norm_le (f : Spatial.Bosons.OneBoson) (m : ℕ)
    (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (hv : HasParticleNumberAtMost m v.val) :
    ‖(finiteParticleCreation f (finiteParticleAnnihilation f v)).val‖ ≤
      ‖f‖ ^ 2 * ((m : ℝ) + 1) * ‖v.val‖ := by
  have hA := finiteParticleAnnihilation_norm_le f m v hv
  have hC := finiteParticleCreation_norm_le f m (finiteParticleAnnihilation f v)
    (finiteParticleAnnihilation_support f m v hv)
  calc
    _ ≤ ‖f‖ * Real.sqrt ((m : ℝ) + 1) *
        (‖f‖ * Real.sqrt ((m : ℝ) + 1) * ‖v.val‖) :=
      hC.trans (mul_le_mul_of_nonneg_left hA (by positivity))
    _ = _ := by
      calc
        _ = ‖f‖ ^ 2 * (Real.sqrt ((m : ℝ) + 1)) ^ 2 * ‖v.val‖ := by ring
        _ = _ := by rw [Real.sq_sqrt (by positivity : 0 ≤ (m : ℝ) + 1)]

theorem finiteParticleFieldSquare_norm_le (f : Spatial.Bosons.OneBoson) (m : ℕ)
    (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (hv : HasParticleNumberAtMost m v.val) :
    ‖(finiteParticleField f (finiteParticleField f v)).val‖ ≤
      4 * ‖f‖ ^ 2 * ((m : ℝ) + 2) * ‖v.val‖ := by
  have hF := finiteParticleField_norm_le f m v hv
  have hFF := finiteParticleField_norm_le f (m+1) (finiteParticleField f v)
    (finiteParticleField_support f m v hv)
  have hs : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt ((m : ℝ) + 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hFs : ‖(finiteParticleField f v).val‖ ≤
      2 * ‖f‖ * Real.sqrt ((m : ℝ) + 2) * ‖v.val‖ := by
    exact hF.trans (by gcongr)
  have hm : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
  rw [hm] at hFF
  calc
    _ ≤ 2 * ‖f‖ * Real.sqrt ((m : ℝ) + 2) *
        (2 * ‖f‖ * Real.sqrt ((m : ℝ) + 2) * ‖v.val‖) :=
      hFF.trans (mul_le_mul_of_nonneg_left hFs (by positivity))
    _ = _ := by
      calc
        _ = 4 * ‖f‖ ^ 2 * (Real.sqrt ((m : ℝ) + 2)) ^ 2 * ‖v.val‖ := by ring
        _ = _ := by rw [Real.sq_sqrt (by positivity : 0 ≤ (m : ℝ) + 2)]

end Spatial.Bosons

import ExcitationUpperBound.Analysis.ScaledCompactTests
import StrongCoupling.Spatial.Analysis.L2Domination
import ExcitationUpperBound.Analysis.LpTranslations
import StrongCoupling.Spatial.Analysis.Fourier

/-! Actual density of the annular compact Fourier domain. The removed piece
is the literal scaled spatial cutoff product in the same compact test carrier. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3

/-- Remove an actual smooth cutoff neighborhood of zero from a canonical test. -/
def hessianAnnularTest (φ : CompactSchwartzTest) (ε : ℝ) (hε : 0 < ε) : CompactSchwartzTest :=
  CompactSchwartzTest.add φ (CompactSchwartzTest.smul (-1)
    (CompactSchwartzTest.mul (compactScaledCutoff ε hε) φ))

lemma hessianAnnularTest_apply (φ : CompactSchwartzTest) (ε : ℝ) (hε : 0 < ε) (x : E) :
    (hessianAnnularTest φ ε hε).val x = (1 - spatialCutoff ε x) • φ.val x := by
  change φ.val x + (-1 : ℂ) * ((compactScaledCutoff ε hε).val x * φ.val x) = _
  rw [compactScaledCutoff_apply, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

lemma hessianAnnularTest_zero (φ : CompactSchwartzTest) (ε : ℝ) (hε : 0 < ε)
    (x : E) (hx : ‖x‖ < ε) : (hessianAnnularTest φ ε hε).val x = 0 := by
  rw [hessianAnnularTest_apply, spatialCutoff_eq_one hε hx.le, sub_self, zero_smul]

private lemma annularTest_norm_le (φ : CompactSchwartzTest) (ε : ℝ) (hε : 0 < ε) (x : E) :
    ‖(hessianAnnularTest φ ε hε).val x‖ ≤ ‖φ.val x‖ := by
  rw [hessianAnnularTest_apply, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr (spatialCutoff_le_one ε x))]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [spatialCutoff_nonneg ε x])

/-- The cutoff is removed in the original canonical L² norm. -/
theorem hessianAnnularTest_tendsto (φ : CompactSchwartzTest) :
    Tendsto (fun n : ℕ => CompactSchwartzTest.toLp 2
      (hessianAnnularTest φ (1 / (n + 1 : ℝ)) (by positivity))) atTop
        (𝓝 (CompactSchwartzTest.toLp 2 φ)) := by
  let ε : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hε (n : ℕ) : 0 < ε n := by positivity
  let v : ℕ → CompactSchwartzTest := fun n => hessianAnnularTest φ (ε n) (hε n)
  have htε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hm (n : ℕ) : AEStronglyMeasurable (v n).val (volume : Measure E) :=
    (v n).val.continuous.aestronglyMeasurable
  have hl : ∀ᵐ x : E ∂volume, Tendsto (fun n => (v n).val x) atTop (𝓝 (φ.val x)) := by
    have hn : ∀ᵐ x : E ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hn] with x hx
    have hpos : 0 < ‖x‖ / 2 := half_pos (norm_pos_iff.mpr hx)
    have he := htε.eventually (gt_mem_nhds hpos)
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    change φ.val x = (hessianAnnularTest φ (ε n) (hε n)).val x
    rw [hessianAnnularTest_apply, spatialCutoff_eq_zero (hε n) (by linarith), sub_zero, one_smul]
  have hi : Integrable (fun x : E => ‖φ.val x‖ ^ 2) (volume : Measure E) :=
    (memLp_two_iff_integrable_sq_norm φ.val.continuous.aestronglyMeasurable).mp (φ.val.memLp 2)
  have hb (n : ℕ) : ∀ᵐ x : E ∂volume, ‖(v n).val x‖ ≤ ‖φ.val x‖ :=
    Eventually.of_forall (annularTest_norm_le φ (ε n) (hε n))
  obtain ⟨hs, hf, hconv⟩ := dominated_l2_convergence (𝕜 := ℂ) hm hl
    φ.val.continuous.norm.measurable hi hb
  have hclass (n : ℕ) : (hs n).toLp (v n).val = CompactSchwartzTest.toLp 2 (v n) :=
    Lp.ext ((hs n).coeFn_toLp.trans (CompactSchwartzTest.toLp_ae 2 (v n)).symm)
  have hlimit : hf.toLp φ.val = CompactSchwartzTest.toLp 2 φ :=
    Lp.ext (hf.coeFn_toLp.trans (CompactSchwartzTest.toLp_ae 2 φ).symm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [hclass, hlimit] using hconv

/-- Actual original L² frequency classes represented by canonical compact
tests that vanish on a positive-radius ball. -/
def annularFourierCore : Set Spatial.OnePhonon :=
  {f | ∃ φ : CompactSchwartzTest, ∃ δ : ℝ, 0 < δ ∧
    (∀ k : E, ‖k‖ < δ → φ.val k = 0) ∧ CompactSchwartzTest.toLp 2 φ = f}

theorem dense_annularFourierCore : Dense annularFourierCore := by
  intro f
  refine (CompactSchwartzTest.denseRange_toLp 2 (by norm_num)).induction_on f isClosed_closure ?_
  intro φ
  apply mem_closure_of_tendsto (hessianAnnularTest_tendsto φ)
  apply Eventually.of_forall
  intro n
  refine ⟨hessianAnnularTest φ (1 / (n + 1 : ℝ)) (by positivity),
    1 / (n + 1 : ℝ), by positivity, ?_, rfl⟩
  exact fun x hx => hessianAnnularTest_zero φ _ _ x hx

/-- Plancherel transfers the actual dense frequency core to the original
input space, without assuming a dense initial domain. -/
theorem dense_hessianAnnularInputCore :
    Dense ((physicalFourierUnitary (H := ℂ)) ⁻¹' annularFourierCore) :=
  dense_annularFourierCore.preimage (physicalFourierUnitary (H := ℂ)).toHomeomorph.isOpenMap

end Spatial.Analysis

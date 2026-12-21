import ExcitationUpperBound.Pekar.Coercivity
import ExcitationUpperBound.Analysis.LpConjugatePairing
import ExcitationUpperBound.Analysis.Riesz.HomogeneousSobolevCompletion
import ExcitationUpperBound.Analysis.FiniteLpRestriction

/-! Concrete uniform-density and compact-test estimates for the source's
weak remainder-field argument. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Spatial.Analysis

private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩
private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The canonical density classes are uniformly L^(6/5)-bounded under the
source's actual H¹ bound. No weak duality assumption is used. -/
theorem exists_sobolevDensityLp65_norm_bound
    (r : ℕ → SobolevWeakSpace 1) (M : ℝ) (hb : ∀ k, ‖r k‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k,
      ‖((sobolevCoulombDensity_memLp_sixFifths (r k)).ofReal (K := ℂ)
        |>.toLp (fun x => (sobolevCoulombDensity (r k) x : ℂ)))‖ ≤ C := by
  have hM : 0 ≤ M := (norm_nonneg (r 0)).trans (hb 0)
  let A := ‖sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)‖ * M
  let B := (4 / Real.sqrt 3) * ‖sobolevGradientCLM‖ * M
  have hA : 0 ≤ A := mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hM
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨1 + A ^ 3 * B, by positivity, ?_⟩
  intro k
  have hz : ‖(r k).val (SobolevMultiIndex.zero 1)‖ ≤ A :=
    ((sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).le_opNorm (r k)).trans
      (mul_le_mul_of_nonneg_left (hb k) (ContinuousLinearMap.opNorm_nonneg _))
  have hg : sobolevGradientNorm (r k) ≤ ‖sobolevGradientCLM‖ * M := by
    rw [← sobolevGradientCLM_norm]
    exact (sobolevGradientCLM.le_opNorm (r k)).trans
      (mul_le_mul_of_nonneg_left (hb k) (ContinuousLinearMap.opNorm_nonneg _))
  have hs : ‖sobolevToLpSix (r k)‖ ≤ B := by
    apply (sobolevToLpSix_norm_le (r k)).trans
    dsimp [B]
    nlinarith [mul_le_mul_of_nonneg_left hg
      (show (0 : ℝ) ≤ 4 / Real.sqrt 3 by positivity)]
  let ρ := sobolevCoulombDensity (r k)
  have hρ := sobolevCoulombDensity_memLp_sixFifths (r k)
  have he : eLpNorm (fun x => (ρ x : ℂ)) (6 / 5) volume = eLpNorm ρ (6 / 5) volume :=
    eLpNorm_congr_norm_ae hρ.ofReal.aestronglyMeasurable hρ.aestronglyMeasurable
      (Eventually.of_forall (fun x => by simp))
  have hsq : ‖(hρ.ofReal (K := ℂ)).toLp (fun x => (ρ x : ℂ))‖ ^ 2 ≤ A ^ 3 * B := by
    rw [Lp.norm_toLp, he]
    exact (sobolevDensity_norm_sq_le (r k)).trans
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz 3) hs
        (norm_nonneg _) (pow_nonneg hA 3))
  have hnon := norm_nonneg ((hρ.ofReal (K := ℂ)).toLp (fun x => (ρ x : ℂ)))
  have hK : 0 ≤ A ^ 3 * B := mul_nonneg (pow_nonneg hA 3) hB
  nlinarith [sq_nonneg (‖(hρ.ofReal (K := ℂ)).toLp (fun x => (ρ x : ℂ))‖ - 1)]

private lemma restriction_norm_sq (u : Spatial.OnePhonon)
    (s : Set Spatial.EuclideanSpace3) :
    ‖LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 s u‖ ^ 2 =
      ∫ x in s, ‖u x‖ ^ 2 := by
  rw [l2_norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ s u] with x hx
  rw [hx]

/-- A compact smooth test bounds the actual density pairing by the local
L² mass, with a fixed ball and constant independent of the input vector. -/
theorem exists_compactTest_density_pairing_bound (φ : CompactSchwartzTest) :
    ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Spatial.OnePhonon,
      ‖∫ x, ((‖u x‖ ^ 2 : ℝ) : ℂ) * φ.val x‖ ≤
        C * ‖LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2
          (Metric.closedBall 0 R) u‖ ^ 2 := by
  obtain ⟨R₀, hR₀⟩ := φ.property.isCompact.isBounded.subset_closedBall (0 : Spatial.EuclideanSpace3)
  let R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsupp : tsupport φ.val ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨C, hC⟩ := φ.property.exists_bound_of_continuous φ.val.continuous
  have hC0 : 0 ≤ C := (norm_nonneg (φ.val 0)).trans (hC 0)
  refine ⟨R, hR, C, hC0, ?_⟩
  intro u
  let s := Metric.closedBall (0 : Spatial.EuclideanSpace3) R
  have hs : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
  have hi : Integrable (fun x => C * ‖u x‖ ^ 2) volume :=
    ((Lp.memLp u).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul C
  have hnorm : ‖∫ x, ((‖u x‖ ^ 2 : ℝ) : ℂ) * φ.val x‖ ≤
      ∫ x, s.indicator (fun x => C * ‖u x‖ ^ 2) x := by
    apply norm_integral_le_of_norm_le (hi.indicator hs)
    exact Eventually.of_forall (fun x => by
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul_of_nonneg_left (hC x) (sq_nonneg _)).trans_eq (mul_comm _ _)
      · have hz : φ.val x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hsupp ht))
        rw [Set.indicator_of_notMem hx, hz, mul_zero, norm_zero])
  rw [integral_indicator hs, integral_const_mul, ← restriction_norm_sq u s] at hnorm
  exact hnorm

/-- The compact-test pairing tends to zero for actual locally L²-null vectors. -/
theorem compactTest_density_pairing_tendsto_zero
    (r : ℕ → Spatial.OnePhonon)
    (hr : ∀ R : ℝ, 0 < R → Tendsto (fun k =>
      LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (Metric.closedBall 0 R) (r k))
        atTop (𝓝 0)) (φ : CompactSchwartzTest) :
    Tendsto (fun k => ∫ x, ((‖r k x‖ ^ 2 : ℝ) : ℂ) * φ.val x) atTop (𝓝 0) := by
  obtain ⟨R, hR, C, hC, hb⟩ := exists_compactTest_density_pairing_bound φ
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply squeeze_zero (fun k : ℕ => norm_nonneg _) (fun k => hb (r k))
  simpa only [norm_zero, pow_two, zero_mul, mul_zero] using ((hr R hR).norm.pow 2).const_mul C

open scoped InnerProductSpace

private local instance : ENNReal.HolderConjugate (6 / 5) 6 := by
  constructor
  rw [← sixFifths_coe, ← ENNReal.coe_inv (by norm_num : (6 / 5 : ℝ≥0) ≠ 0)]
  have h6 : ((6 : ℝ≥0) : ℝ≥0∞) = 6 := by norm_num
  rw [← h6, ← ENNReal.coe_inv (by norm_num : (6 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
  norm_num

private lemma pairing_tail_arithmetic (x a b e δ : ℝ)
    (hx : x ≤ a + b) (ha : a ≤ e) (hb : b < δ / 2) (he : e + δ / 2 < δ) :
    x < δ := by linarith

private lemma pairing_tendsto_zero_of_compact_tests
    (F : ℕ → Lp ℂ 6 (volume : Measure Spatial.EuclideanSpace3) →L[ℂ] ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ k, ‖F k‖ ≤ C)
    (ht : ∀ φ : CompactSchwartzTest,
      Tendsto (fun k => F k (CompactSchwartzTest.toLp 6 φ)) atTop (𝓝 0))
    (v : Lp ℂ 6 (volume : Measure Spatial.EuclideanSpace3)) :
    Tendsto (fun k => F k v) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun k => ha.trans_le (norm_nonneg _))
  · intro δ hδ
    let η := δ / (2 * (C + 1))
    have hη : 0 < η := div_pos hδ (by positivity)
    obtain ⟨φ, hφ⟩ := (CompactSchwartzTest.denseRange_toLp 6 (by norm_num)).exists_dist_lt v hη
    have hdist : ‖v - CompactSchwartzTest.toLp 6 φ‖ < η := by
      simpa only [dist_eq_norm] using hφ
    have hsmall : η * C + δ / 2 < δ := by
      have he : η * (C + 1) = δ / 2 := by
        dsimp [η]
        field_simp [(show C + 1 ≠ 0 by linarith)]
        <;> ring
      nlinarith
    have hφlim : ∀ᶠ k in atTop, ‖F k (CompactSchwartzTest.toLp 6 φ)‖ < δ / 2 := by
      simpa only [norm_zero] using (ht φ).norm.eventually
        (gt_mem_nhds (by simpa only [norm_zero] using half_pos hδ))
    filter_upwards [hφlim] with k hk
    have hrest : ‖F k (v - CompactSchwartzTest.toLp 6 φ)‖ ≤ η * C := by
      have hh := ((F k).le_opNorm (v - CompactSchwartzTest.toLp 6 φ)).trans
        (mul_le_mul (hb k) hdist.le (norm_nonneg _) hC)
      simpa only [mul_comm] using hh
    have hsplit : F k v = F k (v - CompactSchwartzTest.toLp 6 φ) +
        F k (CompactSchwartzTest.toLp 6 φ) := by
      rw [map_sub]
      abel
    have htriangle : ‖F k v‖ ≤ ‖F k (v - CompactSchwartzTest.toLp 6 φ)‖ +
        ‖F k (CompactSchwartzTest.toLp 6 φ)‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    exact pairing_tail_arithmetic ‖F k v‖ ‖F k (v - CompactSchwartzTest.toLp 6 φ)‖
      ‖F k (CompactSchwartzTest.toLp 6 φ)‖ (η * C) δ htriangle hrest hk hsmall

/-- The actual density pairings vanish against every L⁶ class, by the uniform
L^(6/5) bound and the verified compact-core approximation. -/
theorem pekarDensity_pairing_zero_of_local_l2
    (r : ℕ → SobolevWeakSpace 1) (M : ℝ) (hb : ∀ k, ‖r k‖ ≤ M)
    (hr : ∀ R : ℝ, 0 < R → Tendsto (fun k =>
      LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (Metric.closedBall 0 R)
        ((r k).val (SobolevMultiIndex.zero 1))) atTop (𝓝 0))
    (v : Lp ℂ 6 (volume : Measure Spatial.EuclideanSpace3)) :
    Tendsto (fun k => Lp.conjugatePairing (q := 6)
      ((sobolevCoulombDensity_memLp_sixFifths (r k)).ofReal (K := ℂ)
        |>.toLp (fun x => (sobolevCoulombDensity (r k) x : ℂ))) v) atTop (𝓝 0) := by
  let d (k : ℕ) : Lp ℂ (6 / 5) (volume : Measure Spatial.EuclideanSpace3) :=
    ((sobolevCoulombDensity_memLp_sixFifths (r k)).ofReal (K := ℂ)
      |>.toLp (fun x => (sobolevCoulombDensity (r k) x : ℂ)))
  obtain ⟨C, hC, hbound⟩ := exists_sobolevDensityLp65_norm_bound r M hb
  have hF (k : ℕ) : ‖Lp.conjugatePairing (q := 6) (d k)‖ ≤ C :=
    (Lp.norm_conjugatePairing_le (d k)).trans (hbound k)
  apply pairing_tendsto_zero_of_compact_tests (fun k => Lp.conjugatePairing (q := 6) (d k)) C hC hF
  intro φ
  have he (k : ℕ) : Lp.conjugatePairing (q := 6) (d k) (CompactSchwartzTest.toLp 6 φ) =
      ∫ x, ((‖(r k).val (SobolevMultiIndex.zero 1) x‖ ^ 2 : ℝ) : ℂ) * φ.val x := by
    rw [Lp.conjugatePairing_apply]
    apply integral_congr_ae
    filter_upwards [((sobolevCoulombDensity_memLp_sixFifths (r k)).ofReal (K := ℂ)).coeFn_toLp,
      CompactSchwartzTest.toLp_ae 6 φ] with x hρ hφ
    change d k x = (sobolevCoulombDensity (r k) x : ℂ) at hρ
    change star (d k x) * CompactSchwartzTest.toLp 6 φ x =
      ((‖(r k).val (SobolevMultiIndex.zero 1) x‖ ^ 2 : ℝ) : ℂ) * φ.val x
    rw [hρ, hφ]
    simp only [Complex.star_def, Complex.conj_ofReal]
    rfl
  simpa only [he] using compactTest_density_pairing_tendsto_zero
    (fun k => (r k).val (SobolevMultiIndex.zero 1)) hr φ

/-- The exact weak remainder-field conclusion used in Pekar energy splitting,
on the original OnePhonon carrier and the original explicit weak predicate. -/
theorem pekarDensityField_weak_zero_of_local_l2
    (r : ℕ → SobolevWeakSpace 1) (M : ℝ) (hb : ∀ k, ‖r k‖ ≤ M)
    (hr : ∀ R : ℝ, 0 < R → Tendsto (fun k =>
      LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (Metric.closedBall 0 R)
        ((r k).val (SobolevMultiIndex.zero 1))) atTop (𝓝 0)) :
    ∀ f : Spatial.OnePhonon,
      Tendsto (fun k => ⟪pekarDensityField (r k), f⟫_ℂ) atTop (𝓝 0) := by
  intro f
  have ht := pekarDensity_pairing_zero_of_local_l2 r M hb hr (rieszSobolevOperator f)
  have he (k : ℕ) : ⟪pekarDensityField (r k), f⟫_ℂ = Lp.conjugatePairing (q := 6)
      ((sobolevCoulombDensity_memLp_sixFifths (r k)).ofReal (K := ℂ)
        |>.toLp (fun x => (sobolevCoulombDensity (r k) x : ℂ))) (rieszSobolevOperator f) := by
    rw [Lp.conjugatePairing_apply]
    exact rieszDualSobolevOperator_pairing _ f
  exact ht.congr' (Eventually.of_forall (fun k => (he k).symm))

end Spatial.Analysis

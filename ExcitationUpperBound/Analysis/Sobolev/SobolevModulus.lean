import ExcitationUpperBound.Analysis.Sobolev.SobolevSmoothChainRule
import ExcitationUpperBound.Analysis.RegularizedModulus
import ExcitationUpperBound.Analysis.Sobolev.SobolevRealCoordinates

/-! The actual modulus in the existing real weak H¹ graph. Both the value and
explicit radial differential are obtained by strong L² dominated convergence
of the actual regularizations, followed by the original weak identities. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace
namespace Spatial.Analysis

/-- The radial real differential, with its singular value totalized to zero. -/
def modulusDifferential (z w : ℂ) : ℂ :=
  if z = 0 then 0 else (((star z * w).re / ‖z‖ : ℝ) : ℂ)

lemma modulusDifferential_im (z w : ℂ) : (modulusDifferential z w).im = 0 := by
  unfold modulusDifferential
  split_ifs <;> simp

lemma norm_modulusDifferential_le (z w : ℂ) : ‖modulusDifferential z w‖ ≤ ‖w‖ := by
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have ht := tendsto_fderiv_regularizedModulus_apply ε hε
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) z w
  apply le_of_tendsto ht.norm
  apply Eventually.of_forall
  intro n
  exact ((fderiv ℝ (regularizedModulus (ε n)) z).le_opNorm w).trans
    ((mul_le_mul_of_nonneg_right (norm_fderiv_regularizedModulus_le (hε n) z)
      (norm_nonneg w)).trans_eq (one_mul _))

private lemma conjugation_fixed_of_ae_im_zero (u : Spatial.OnePhonon)
    (hu : ∀ᵐ x ∂volume, (u x).im = 0) : sobolevL2Conjugation u = u := by
  apply Lp.ext
  filter_upwards [sobolevL2Conjugation_ae u, hu] with x hx him
  rw [hx]
  apply Complex.ext <;> simp [him]

/-- Actual H¹ modulus, its exact AE derivative formula, and the pointwise
squared-gradient contraction, all on the existing real graph carrier. -/
theorem exists_sobolev_modulus (g : SobolevWeakSpace 1) :
    ∃ v : SobolevRealWeakSpace 1,
      v.val (SobolevMultiIndex.zero 1) =ᵐ[volume]
        (fun x => (‖g.val (SobolevMultiIndex.zero 1) x‖ : ℂ)) ∧
      (∀ j : Fin 3, v.val (sobolevFirstIndex j) =ᵐ[volume]
        (fun x => modulusDifferential (g.val (SobolevMultiIndex.zero 1) x)
          (g.val (sobolevFirstIndex j) x))) ∧
      (∀ᵐ x : Spatial.EuclideanSpace3 ∂volume,
        (∑ j : Fin 3, ‖v.val (sobolevFirstIndex j) x‖^2) ≤
          ∑ j : Fin 3, ‖g.val (sobolevFirstIndex j) x‖^2) := by
  classical
  let u := g.val (SobolevMultiIndex.zero 1)
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let F := fun n => regularizedModulus (ε n)
  have hF (n : ℕ) : ContDiff ℝ 1 (F n) := (regularizedModulus_contDiff (hε n)).of_le (by simp)
  have hex (n : ℕ) := exists_sobolev_smoothComposition (F n) (hF n)
    (regularizedModulus_zero (hε n)) (1 : ℝ≥0) (norm_fderiv_regularizedModulus_le (hε n)) g
  choose v hv0 hvd using hex
  have hq : ∃ q : Spatial.OnePhonon, q =ᵐ[volume] (fun x => (‖u x‖ : ℂ)) ∧
      Tendsto (fun n => (v n).val (SobolevMultiIndex.zero 1)) atTop (𝓝 q) := by
    have hm (n : ℕ) : AEStronglyMeasurable (fun x => F n (u x)) volume :=
      (hF n).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
    have hl : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume,
        Tendsto (fun n => F n (u x)) atTop (𝓝 (‖u x‖ : ℂ)) :=
      Eventually.of_forall (fun x => tendsto_regularizedModulus ε hεlim (u x))
    have hg : Measurable (fun x => ‖u x‖) := (Lp.stronglyMeasurable u).norm.measurable
    have hi : Integrable (fun x => ‖u x‖^2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
    obtain ⟨hs, hf, ht⟩ := dominated_l2_convergence (𝕜 := ℂ) hm hl hg hi
      (fun n => Eventually.of_forall (fun x => norm_regularizedModulus_le (hε n) (u x)))
    refine ⟨hf.toLp (fun x => (‖u x‖ : ℂ)), hf.coeFn_toLp, ?_⟩
    have he (n : ℕ) : (hs n).toLp (fun x => F n (u x)) =
        (v n).val (SobolevMultiIndex.zero 1) :=
      Lp.ext ((hs n).coeFn_toLp.trans (hv0 n).symm)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [he] using ht
  obtain ⟨q, hqrep, hqt⟩ := hq
  have hdlim (j : Fin 3) : ∃ d : Spatial.OnePhonon,
      d =ᵐ[volume] (fun x => modulusDifferential (u x) (g.val (sobolevFirstIndex j) x)) ∧
      Tendsto (fun n => (v n).val (sobolevFirstIndex j)) atTop (𝓝 d) := by
    let D := fun n (x : Spatial.EuclideanSpace3) =>
      fderiv ℝ (F n) (u x) (g.val (sobolevFirstIndex j) x)
    have hA (n : ℕ) : AEStronglyMeasurable (fun x => fderiv ℝ (F n) (u x)) volume :=
      ((hF n).continuous_fderiv (by simp)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
    have hm (n : ℕ) : AEStronglyMeasurable (D n) volume :=
      (memLp_operatorField_apply (fun x => fderiv ℝ (F n) (u x)) (hA n) (1 : ℝ≥0)
        (Eventually.of_forall (fun x => norm_fderiv_regularizedModulus_le (hε n) (u x)))
        (g.val (sobolevFirstIndex j))).aestronglyMeasurable
    have hl : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, Tendsto (fun n => D n x) atTop
        (𝓝 (modulusDifferential (u x) (g.val (sobolevFirstIndex j) x))) :=
      Eventually.of_forall (fun x => tendsto_fderiv_regularizedModulus_apply ε hε hεlim
        (u x) (g.val (sobolevFirstIndex j) x))
    have hg : Measurable (fun x : Spatial.EuclideanSpace3 => ‖g.val (sobolevFirstIndex j) x‖) :=
      (Lp.stronglyMeasurable (g.val (sobolevFirstIndex j))).norm.measurable
    have hi : Integrable (fun x => ‖g.val (sobolevFirstIndex j) x‖^2) volume := by
      have hm' : MemLp (g.val (sobolevFirstIndex j)) 2 volume := Lp.memLp _
      exact (memLp_two_iff_integrable_sq_norm hm'.aestronglyMeasurable).mp hm'
    have hb (n : ℕ) : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume,
        ‖D n x‖ ≤ ‖g.val (sobolevFirstIndex j) x‖ := by
      apply Eventually.of_forall
      intro x
      exact ((fderiv ℝ (F n) (u x)).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right (norm_fderiv_regularizedModulus_le (hε n) (u x))
          (norm_nonneg _)).trans_eq (one_mul _))
    obtain ⟨hs, hf, ht⟩ := dominated_l2_convergence (𝕜 := ℂ) hm hl hg hi hb
    refine ⟨hf.toLp _, hf.coeFn_toLp, ?_⟩
    have he (n : ℕ) : (hs n).toLp (D n) = (v n).val (sobolevFirstIndex j) :=
      Lp.ext ((hs n).coeFn_toLp.trans (hvd n j).symm)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [he] using ht
  choose d hdrep hdt using hdlim
  have hweak (j : Fin 3) (φ : CompactSchwartzTest) :
      ⟪CompactSchwartzTest.toLp 2 φ, d j⟫_ℂ =
        -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ), q⟫_ℂ := by
    have he (n : ℕ) : ⟪CompactSchwartzTest.toLp 2 φ, (v n).val (sobolevFirstIndex j)⟫_ℂ =
        -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ),
          (v n).val (SobolevMultiIndex.zero 1)⟫_ℂ :=
      sobolevWeakSpace_adjacent_identity (v n) (SobolevMultiIndex.zero 1) j
        (by simp [SobolevMultiIndex.degree, SobolevMultiIndex.zero]) φ
    have hl : Tendsto (fun n => ⟪CompactSchwartzTest.toLp 2 φ, (v n).val (sobolevFirstIndex j)⟫_ℂ)
        atTop (𝓝 ⟪CompactSchwartzTest.toLp 2 φ, d j⟫_ℂ) := tendsto_const_nhds.inner (hdt j)
    have hr : Tendsto (fun n =>
        -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ),
          (v n).val (SobolevMultiIndex.zero 1)⟫_ℂ) atTop
        (𝓝 (-⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ), q⟫_ℂ)) :=
      (tendsto_const_nhds.inner hqt).neg
    rw [funext he] at hl
    exact tendsto_nhds_unique hl hr
  let w := sobolevOrderOneOfWeakDerivatives q d hweak
  have hqfix : sobolevL2Conjugation q = q := by
    apply conjugation_fixed_of_ae_im_zero
    filter_upwards [hqrep] with x hx
    exact congrArg Complex.im hx
  have hdfix (j : Fin 3) : sobolevL2Conjugation (d j) = d j := by
    apply conjugation_fixed_of_ae_im_zero
    filter_upwards [hdrep j] with x hx
    rw [hx]
    exact modulusDifferential_im _ _
  have hwreal : w.val ∈ sobolevRealWeakGraph 1 := by
    apply (mem_sobolevRealWeakGraph_iff _).mpr
    refine ⟨w.property, ?_⟩
    intro β
    obtain ⟨o, rfl⟩ := sobolevOrderOneIndexEquiv.surjective β
    cases o with
    | none =>
      change sobolevL2Conjugation (sobolevOrderOneCoordinates q d (SobolevMultiIndex.zero 1)) =
        sobolevOrderOneCoordinates q d (SobolevMultiIndex.zero 1)
      rw [sobolevOrderOneCoordinates_zero]
      exact hqfix
    | some j =>
      change sobolevL2Conjugation (sobolevOrderOneCoordinates q d (sobolevFirstIndex j)) =
        sobolevOrderOneCoordinates q d (sobolevFirstIndex j)
      rw [sobolevOrderOneCoordinates_first]
      exact hdfix j
  let r : SobolevRealWeakSpace 1 := ⟨w.val, hwreal⟩
  have hr0 : r.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (‖u x‖ : ℂ)) := by
    change sobolevOrderOneCoordinates q d (SobolevMultiIndex.zero 1) =ᵐ[volume] _
    rw [sobolevOrderOneCoordinates_zero]
    exact hqrep
  have hrd (j : Fin 3) : r.val (sobolevFirstIndex j) =ᵐ[volume]
      (fun x => modulusDifferential (u x) (g.val (sobolevFirstIndex j) x)) := by
    change sobolevOrderOneCoordinates q d (sobolevFirstIndex j) =ᵐ[volume] _
    rw [sobolevOrderOneCoordinates_first]
    exact hdrep j
  refine ⟨r, hr0, hrd, ?_⟩
  have hall : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, ∀ j : Fin 3,
      r.val (sobolevFirstIndex j) x = modulusDifferential (u x) (g.val (sobolevFirstIndex j) x) := by
    rw [ae_all_iff]
    intro j
    filter_upwards [hrd j] with x hx
    exact hx
  filter_upwards [hall] with x hx
  apply Finset.sum_le_sum
  intro j _
  rw [hx j]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_modulusDifferential_le _ _) 2

end Spatial.Analysis

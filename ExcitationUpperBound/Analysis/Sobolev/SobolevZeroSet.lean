import ExcitationUpperBound.Analysis.Sobolev.SobolevSmoothChainRule
import ExcitationUpperBound.Analysis.Oscillator.RealLineTruncation
import ExcitationUpperBound.Analysis.Sobolev.SobolevRealCoordinates

/-! Weak first derivatives of an actual real H¹ graph vanish on its value's
zero set. Actual smooth truncations have value limit zero and derivative limit
the zero-set indicator; uniqueness of the original weak graph finishes the proof. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal InnerProductSpace ContDiff
namespace Spatial.Analysis

/-- Every actual first weak coordinate vanishes AE where the real value is zero. -/
theorem SobolevRealWeakSpace.first_coordinate_zero_on_zeroSet
    (g : SobolevRealWeakSpace 1) (j : Fin 3) :
    ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume,
      g.val (SobolevMultiIndex.zero 1) x = 0 → g.val (sobolevFirstIndex j) x = 0 := by
  classical
  let u := g.val (SobolevMultiIndex.zero 1)
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let F := fun n => RealLineTestFunctions.complexTruncation (ε n)
  have hFs (n : ℕ) : ContDiff ℝ ∞ (F n) := RealLineTestFunctions.complexTruncation_contDiff _
  have hF (n : ℕ) : ContDiff ℝ 1 (F n) := (hFs n).of_le (by simp)
  obtain ⟨C, hC, hbound⟩ := RealLineTestFunctions.exists_complexTruncation_fderiv_bound
  let derivativeBound : ℝ≥0 := ⟨C, hC⟩
  have hex (n : ℕ) := exists_sobolev_smoothComposition (F n) (hF n)
    (RealLineTestFunctions.complexTruncation_zero _) derivativeBound (hbound _ (hε n))
    (SobolevRealWeakSpace.toComplex g)
  choose v hv0 hvd using hex
  have hv0' (n : ℕ) : (v n).val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (fun x => F n (u x)) := hv0 n
  have hvd' (n : ℕ) (k : Fin 3) : (v n).val (sobolevFirstIndex k) =ᵐ[volume]
      (fun x => fderiv ℝ (F n) (u x) (g.val (sobolevFirstIndex k) x)) := hvd n k
  have hval : Tendsto (fun n => (v n).val (SobolevMultiIndex.zero 1)) atTop
      (𝓝 (0 : Spatial.OnePhonon)) := by
    have hm (n : ℕ) : AEStronglyMeasurable (fun x => F n (u x)) volume :=
      (hF n).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
    have hl : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume,
        Tendsto (fun n => F n (u x)) atTop (𝓝 (0 : ℂ)) := by
      apply Eventually.of_forall
      intro x
      have ht := RealLineTestFunctions.tendsto_scaledTruncation_zero ε hε hεlim (u x).re
      simpa only [Function.comp_def, F, RealLineTestFunctions.complexTruncation,
        Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp ht
    have hg : Measurable (fun x => ‖u x‖) := (Lp.stronglyMeasurable u).norm.measurable
    have hi : Integrable (fun x => ‖u x‖^2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
    have hb (n : ℕ) : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, ‖F n (u x)‖ ≤ ‖u x‖ := by
      apply Eventually.of_forall
      intro x
      change ‖(RealLineTestFunctions.scaledTruncation (ε n) (u x).re : ℂ)‖ ≤ ‖u x‖
      rw [Complex.norm_real]
      exact (RealLineTestFunctions.norm_scaledTruncation_le _ _ (hε n).ne').trans
        (by simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm (u x))
    obtain ⟨hs, hz, ht⟩ := dominated_l2_convergence (𝕜 := ℂ) hm hl hg hi hb
    have he (n : ℕ) : (hs n).toLp (fun x => F n (u x)) =
        (v n).val (SobolevMultiIndex.zero 1) :=
      Lp.ext ((hs n).coeFn_toLp.trans (hv0' n).symm)
    have he0 : hz.toLp (fun _ : Spatial.EuclideanSpace3 => (0 : ℂ)) = 0 := by
      apply Lp.ext
      exact hz.coeFn_toLp.trans (Lp.coeFn_zero ℂ 2 volume).symm
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [he, he0] using ht
  let Z := fun k (x : Spatial.EuclideanSpace3) =>
    if u x = 0 then g.val (sobolevFirstIndex k) x else 0
  have hdlim (k : Fin 3) : ∃ d : Spatial.OnePhonon, d =ᵐ[volume] Z k ∧
      Tendsto (fun n => (v n).val (sobolevFirstIndex k)) atTop (𝓝 d) := by
    let D := fun n (x : Spatial.EuclideanSpace3) =>
      fderiv ℝ (F n) (u x) (g.val (sobolevFirstIndex k) x)
    have hfield (n : ℕ) : AEStronglyMeasurable (fun x => fderiv ℝ (F n) (u x)) volume :=
      ((hF n).continuous_fderiv (by simp)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
    have hm (n : ℕ) : AEStronglyMeasurable (D n) volume :=
      (memLp_operatorField_apply (fun x => fderiv ℝ (F n) (u x)) (hfield n) derivativeBound
        (Eventually.of_forall (fun x => hbound _ (hε n) (u x)))
        (g.val (sobolevFirstIndex k))).aestronglyMeasurable
    have hl : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume,
        Tendsto (fun n => D n x) atTop (𝓝 (Z k x)) := by
      filter_upwards [SobolevRealWeakSpace.coordinate_ae_real g (SobolevMultiIndex.zero 1),
        SobolevRealWeakSpace.coordinate_ae_real g (sobolevFirstIndex k)] with x hu hd
      change (u x).im = 0 at hu
      have hu' : (u x).re = 0 ↔ u x = 0 := by
        constructor
        · intro h
          apply Complex.ext <;> simp [h, hu]
        · intro h
          rw [h]
          rfl
      have hd' : ((g.val (sobolevFirstIndex k) x).re : ℂ) = g.val (sobolevFirstIndex k) x := by
        apply Complex.ext <;> simp [hd]
      have ht := RealLineTestFunctions.tendsto_deriv_scaledTruncation ε hε hεlim (u x).re
      have hprod := ((Complex.continuous_ofReal.tendsto _).comp ht).mul
        (tendsto_const_nhds (x := ((g.val (sobolevFirstIndex k) x).re : ℂ)))
      have he (n : ℕ) : D n x =
          ((deriv (RealLineTestFunctions.scaledTruncation (ε n)) (u x).re : ℝ) : ℂ) *
            ((g.val (sobolevFirstIndex k) x).re : ℂ) := by
        change fderiv ℝ (RealLineTestFunctions.complexTruncation (ε n)) (u x)
          (g.val (sobolevFirstIndex k) x) = _
        rw [RealLineTestFunctions.fderiv_complexTruncation_apply, Complex.ofReal_mul]
      simp only [Function.comp_def] at hprod
      simp_rw [← he] at hprod
      simp only [hu', hd'] at hprod
      change Tendsto (fun n => D n x) atTop
        (𝓝 (if u x = 0 then g.val (sobolevFirstIndex k) x else 0))
      by_cases hx : u x = 0
      · simpa only [hx, ite_true, Complex.ofReal_one, one_mul] using hprod
      · simpa only [hx, ite_false, Complex.ofReal_zero, zero_mul] using hprod
    have hnorm : Measurable (fun x : Spatial.EuclideanSpace3 =>
        ‖g.val (sobolevFirstIndex k) x‖) :=
      (Lp.stronglyMeasurable (g.val (sobolevFirstIndex k))).norm.measurable
    have hg : Measurable (fun x => C * ‖g.val (sobolevFirstIndex k) x‖) :=
      measurable_const.mul hnorm
    have hi : Integrable (fun x => (C * ‖g.val (sobolevFirstIndex k) x‖)^2) volume := by
      have hm' : MemLp (g.val (sobolevFirstIndex k)) 2 volume := Lp.memLp _
      have hs := (memLp_two_iff_integrable_sq_norm hm'.aestronglyMeasurable).mp hm'
      simpa only [mul_pow] using hs.const_mul (C^2)
    have hb (n : ℕ) : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume,
        ‖D n x‖ ≤ C * ‖g.val (sobolevFirstIndex k) x‖ := by
      apply Eventually.of_forall
      intro x
      exact ((fderiv ℝ (F n) (u x)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hbound _ (hε n) (u x)) (norm_nonneg _))
    obtain ⟨hs, hz, ht⟩ := dominated_l2_convergence (𝕜 := ℂ) hm hl hg hi hb
    refine ⟨hz.toLp (Z k), hz.coeFn_toLp, ?_⟩
    have he (n : ℕ) : (hs n).toLp (D n) = (v n).val (sobolevFirstIndex k) :=
      Lp.ext ((hs n).coeFn_toLp.trans (hvd' n k).symm)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [he] using ht
  choose d hdrep hdt using hdlim
  have hweak (k : Fin 3) (φ : CompactSchwartzTest) :
      ⟪CompactSchwartzTest.toLp 2 φ, d k⟫_ℂ =
        -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative k φ),
          (0 : Spatial.OnePhonon)⟫_ℂ := by
    have he (n : ℕ) : ⟪CompactSchwartzTest.toLp 2 φ, (v n).val (sobolevFirstIndex k)⟫_ℂ =
        -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative k φ),
          (v n).val (SobolevMultiIndex.zero 1)⟫_ℂ :=
      sobolevWeakSpace_adjacent_identity (v n) (SobolevMultiIndex.zero 1) k
        (by simp [SobolevMultiIndex.degree, SobolevMultiIndex.zero]) φ
    have hl : Tendsto (fun n =>
        ⟪CompactSchwartzTest.toLp 2 φ, (v n).val (sobolevFirstIndex k)⟫_ℂ) atTop
        (𝓝 ⟪CompactSchwartzTest.toLp 2 φ, d k⟫_ℂ) := tendsto_const_nhds.inner (hdt k)
    have hr : Tendsto (fun n =>
        -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative k φ),
          (v n).val (SobolevMultiIndex.zero 1)⟫_ℂ) atTop
        (𝓝 (-⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative k φ),
          (0 : Spatial.OnePhonon)⟫_ℂ)) := (tendsto_const_nhds.inner hval).neg
    have heq := funext he
    rw [heq] at hl
    exact tendsto_nhds_unique hl hr
  let w := sobolevOrderOneOfWeakDerivatives (0 : Spatial.OnePhonon) d hweak
  have hw0 : w.val (SobolevMultiIndex.zero 1) = 0 := sobolevOrderOneCoordinates_zero _ _
  have hw : w = 0 := sobolevWeakSpace_zero_of_zeroth_zero w hw0
  have hd0 : d j = 0 := by
    calc
      d j = w.val (sobolevFirstIndex j) := (sobolevOrderOneCoordinates_first _ _ _).symm
      _ = 0 := by rw [hw]; rfl
  have hz := Lp.eq_zero_iff_ae_eq_zero.mp hd0
  filter_upwards [hdrep j, hz] with x hx hx0
  intro hux
  have he : Z j x = 0 := hx.symm.trans hx0
  simpa only [Z, u, hux, ite_true] using he

end Spatial.Analysis

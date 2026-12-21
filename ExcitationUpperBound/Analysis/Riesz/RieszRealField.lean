import ExcitationUpperBound.Analysis.Riesz.RieszRealDensity
import ExcitationUpperBound.Pekar.Hessian.HessianRealFieldCoordinates

/-! Reality of the primary L²→L⁶ Riesz map on every actual real field,
proved by the existing real compact approximation and genuine continuity. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Spatial.Analysis

private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

private def primaryImaginaryLp :
    Lp ℂ 6 (volume : Measure Spatial.EuclideanSpace3) →L[ℝ]
      Lp ℝ 6 (volume : Measure Spatial.EuclideanSpace3) :=
  Complex.imCLM.compLpL 6 volume

private lemma primaryImaginaryLp_test_zero (φ : CompactSchwartzTest)
    (hreal : ∀ x, (φ.val x).im = 0) :
    primaryImaginaryLp (rieszSobolevOperator (CompactSchwartzTest.toLp 2 φ)) = 0 := by
  apply Lp.ext
  filter_upwards [Complex.imCLM.coeFn_compLpL (p := 6)
      (μ := (volume : Measure Spatial.EuclideanSpace3))
      (rieszSobolevOperator (CompactSchwartzTest.toLp 2 φ)),
    rieszSobolevOperator_test_ae φ,
    Lp.coeFn_zero ℝ 6 (volume : Measure Spatial.EuclideanSpace3)] with x hi hr hz
  change primaryImaginaryLp (rieszSobolevOperator (CompactSchwartzTest.toLp 2 φ)) x =
    (0 : Lp ℝ 6 volume) x
  change primaryImaginaryLp (rieszSobolevOperator (CompactSchwartzTest.toLp 2 φ)) x =
    (rieszSobolevOperator (CompactSchwartzTest.toLp 2 φ) x).im at hi
  rw [hi, hr, hz]
  exact rieszTestConvolution_im_eq_zero φ hreal x

/-- The exact existing real approximation theorem supplies the input core. -/
lemma exists_real_field_compact_approximation
    (f : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ∃ φ : ℕ → CompactSchwartzTest, (∀ n x, ((φ n).val x).im = 0) ∧
      Tendsto (fun n => CompactSchwartzTest.toLp 2 (φ n)) atTop (𝓝 (hessianRealFieldInclusion f)) := by
  obtain ⟨φ, hreal, ht⟩ := exists_real_simultaneous_compactSchwartzTest_approximation
    (fun _ : Fin 1 => (2 : ℝ≥0∞)) (fun _ => by norm_num) f (fun _ => Lp.memLp f)
  have hc : ((Lp.memLp f).ofReal (K := ℂ)).toLp (fun x => (f x : ℂ)) =
      hessianRealFieldInclusion f := by
    apply Lp.ext
    exact ((Lp.memLp f).ofReal (K := ℂ)).coeFn_toLp.trans (hessianRealFieldInclusion_ae f).symm
  refine ⟨φ, hreal, ?_⟩
  simpa only [hc] using ht (0 : Fin 1)

/-- The actual primary Riesz extension preserves real values for every real
L² input, with no L¹ hypothesis and no assumed conjugation identity. -/
theorem rieszSobolevOperator_realField_im_ae
    (f : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      (rieszSobolevOperator (hessianRealFieldInclusion f) x).im = 0 := by
  obtain ⟨φ, hreal, ht⟩ := exists_real_field_compact_approximation f
  let v := rieszSobolevOperator (hessianRealFieldInclusion f)
  have hlim := (primaryImaginaryLp.continuous.tendsto v).comp
    ((rieszSobolevOperator.continuous.tendsto _).comp ht)
  have heq : (fun n => primaryImaginaryLp (rieszSobolevOperator
      (CompactSchwartzTest.toLp 2 (φ n)))) =
      (fun _ : ℕ => (0 : Lp ℝ 6 (volume : Measure Spatial.EuclideanSpace3))) :=
    funext (fun n => primaryImaginaryLp_test_zero (φ n) (hreal n))
  simp only [Function.comp_def] at hlim
  rw [heq] at hlim
  have hz : primaryImaginaryLp v = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have hi := Complex.imCLM.coeFn_compLpL (p := 6)
    (μ := (volume : Measure Spatial.EuclideanSpace3)) v
  change primaryImaginaryLp v =ᵐ[volume] (fun x => (v x).im) at hi
  rw [hz] at hi
  exact hi.symm.trans (Lp.coeFn_zero ℝ 6 volume)

end Spatial.Analysis

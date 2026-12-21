import ExcitationUpperBound.Analysis.Potential.CoulombDensityApproximation
import ExcitationUpperBound.Analysis.Riesz.RieszTestCompatibility

/-! Reality of the actual dual Riesz extension on signed real densities. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Spatial.Analysis

private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩

theorem rieszTestConvolution_im_eq_zero (φ : CompactSchwartzTest)
    (hreal : ∀ x, (φ.val x).im = 0) (x : Spatial.EuclideanSpace3) :
    (rieszTestConvolution φ x).im = 0 := by
  have he := Complex.imCLM.integral_comp_comm (integrable_rieszTestConvolution_integrand φ x)
  change (∫ a, (rieszKernelOne a • φ.val (x - a)).im) =
    (∫ a, rieszKernelOne a • φ.val (x - a)).im at he
  rw [rieszTestConvolution_apply, ← he]
  simp only [Complex.smul_im, hreal, smul_zero, integral_zero]

private def imaginaryLp : Spatial.OnePhonon →L[ℝ]
    Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3) :=
  Complex.imCLM.compLpL 2 volume

private lemma imaginaryLp_dual_test_zero (φ : CompactSchwartzTest)
    (hreal : ∀ x, (φ.val x).im = 0) :
    imaginaryLp (rieszDualSobolevOperator (CompactSchwartzTest.toLp (6 / 5) φ)) = 0 := by
  apply Lp.ext
  filter_upwards [Complex.imCLM.coeFn_compLpL (p := 2) (μ := volume)
      (rieszDualSobolevOperator (CompactSchwartzTest.toLp (6 / 5) φ)),
    rieszDualSobolevOperator_test_ae φ,
    Lp.coeFn_zero ℝ 2 (volume : Measure Spatial.EuclideanSpace3)] with x hi hr hz
  change imaginaryLp (rieszDualSobolevOperator (CompactSchwartzTest.toLp (6 / 5) φ)) x =
    (0 : Lp ℝ 2 volume) x
  change imaginaryLp (rieszDualSobolevOperator (CompactSchwartzTest.toLp (6 / 5) φ)) x =
    (rieszDualSobolevOperator (CompactSchwartzTest.toLp (6 / 5) φ) x).im at hi
  rw [hi, hr, hz]
  exact rieszTestConvolution_im_eq_zero φ hreal x

/-- Reality is obtained by continuity from actual real test convolutions, rather
than assuming a conjugation identity for the extension. -/
theorem rieszDual_realDensity_im_ae {ρ : Spatial.EuclideanSpace3 → ℝ}
    (h1 : MemLp ρ 1 volume) (h3 : MemLp ρ 3 volume) :
    ∀ᵐ x ∂volume, (rieszDualSobolevOperator
      ((memLp_sixFifths_of_one_three h1 h3).ofReal (K := ℂ)
        |>.toLp (fun y => (ρ y : ℂ))) x).im = 0 := by
  obtain ⟨φ, hreal, _, _, ht⟩ := exists_real_coulombDensity_approximation ρ h1 h3
  let u := rieszDualSobolevOperator
    ((memLp_sixFifths_of_one_three h1 h3).ofReal (K := ℂ)
      |>.toLp (fun y => (ρ y : ℂ)))
  have hlim := (imaginaryLp.continuous.tendsto u).comp
    ((rieszDualSobolevOperator.continuous.tendsto _).comp ht)
  have heq : (fun n => imaginaryLp (rieszDualSobolevOperator
      (CompactSchwartzTest.toLp (6 / 5) (φ n)))) =
      (fun _ : ℕ => (0 : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3))) :=
    funext (fun n => imaginaryLp_dual_test_zero (φ n) (hreal n))
  simp only [Function.comp_def] at hlim
  rw [heq] at hlim
  have hz : imaginaryLp u = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have hi := Complex.imCLM.coeFn_compLpL (p := 2) (μ := volume) u
  change imaginaryLp u =ᵐ[volume] (fun x => (u x).im) at hi
  rw [hz] at hi
  exact hi.symm.trans (Lp.coeFn_zero ℝ 2 volume)

end Spatial.Analysis

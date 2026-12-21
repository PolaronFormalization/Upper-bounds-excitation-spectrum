import ExcitationUpperBound.Analysis.Riesz.RieszTestConvolution
import ExcitationUpperBound.Analysis.Riesz.RieszCutoffMultiplierConvergence
import ExcitationUpperBound.Analysis.LpRepresentativeLimits
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The actual singular convolution is the L² inverse physical Fourier image
of the inverse-radius multiplier on a compact test. Spatial and L² limits are
identified by an actual almost-everywhere subsequence of the same cutoffs. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Spatial.Analysis

lemma truncatedRieszHeatKernel_nonneg {ε R : ℝ} (hε : 0 < ε)
    (x : Spatial.EuclideanSpace3) : 0 ≤ truncatedRieszHeatKernel ε R x := by
  unfold truncatedRieszHeatKernel
  apply mul_nonneg (by positivity)
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact mul_nonneg (Real.rpow_nonneg (hε.trans_le ht.1).le _)
    (spatialHeatKernel_nonneg (hε.trans_le ht.1) x)

/-- Domination is asserted away from the totalized singular point only. -/
lemma truncatedRieszHeatKernel_le_rieszKernelOne {ε R : ℝ} (hε : 0 < ε)
    {x : Spatial.EuclideanSpace3} (hx : x ≠ 0) :
    truncatedRieszHeatKernel ε R x ≤ rieszKernelOne x := by
  rw [rieszKernelOne_eq_heat hx]
  change (1 / Real.sqrt Real.pi) *
    (∫ t in Icc ε R, t ^ (-(1 : ℝ) / 2) * spatialHeatKernel t x) ≤ _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply setIntegral_mono_set (spatialHeatKernel_weighted_time_integrable hx)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (spatialHeatKernel_nonneg ht x)
  · exact Eventually.of_forall (fun t ht => hε.trans_le ht.1)

/-- The exact source time cutoffs converge to the singular kernel off zero. -/
theorem tendsto_truncatedRieszHeatKernel {x : Spatial.EuclideanSpace3} (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => truncatedRieszHeatKernel (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) x)
      atTop (𝓝 (rieszKernelOne x)) := by
  have ht := tendsto_setIntegral_positiveTimeCutoff
    (fun t : ℝ => t ^ (-(1 : ℝ) / 2) * spatialHeatKernel t x)
    (spatialHeatKernel_weighted_time_integrable hx)
  have hn := (tendsto_const_nhds (x := 1 / Real.sqrt Real.pi)).mul ht
  rw [← rieszKernelOne_eq_heat hx] at hn
  exact hn

/-- The literal spatial cutoff convolutions for the same explicit time sequence. -/
def rieszTestCutoffFunction (n : ℕ) (φ : CompactSchwartzTest)
    (x : Spatial.EuclideanSpace3) : ℂ :=
  ∫ a, (truncatedRieszHeatKernel (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) a : ℂ) * φ.val (x - a)

/-- The actual L² cutoff classes on that sequence. -/
def rieszTestCutoffClass (n : ℕ) (φ : CompactSchwartzTest) : Spatial.OnePhonon :=
  truncatedRieszTestConvolutionLp (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (by positivity) φ

lemma rieszTestCutoffClass_ae (n : ℕ) (φ : CompactSchwartzTest) :
    rieszTestCutoffClass n φ =ᵐ[volume] rieszTestCutoffFunction n φ :=
  truncatedRieszTestConvolutionLp_ae _ _ (by positivity) φ

private lemma integrable_rieszTestConvolution_norm (φ : CompactSchwartzTest)
    (x : Spatial.EuclideanSpace3) :
    Integrable (fun a => rieszKernelOne a * ‖φ.val (x - a)‖) volume := by
  have hi := (integrable_rieszTestConvolution_integrand φ x).norm
  have he : (fun a => ‖rieszKernelOne a • φ.val (x - a)‖) =
      (fun a => rieszKernelOne a * ‖φ.val (x - a)‖) := by
    funext a
    rw [norm_smul, Real.norm_of_nonneg (rieszKernelOne_nonneg a)]
  rw [he] at hi
  exact hi

/-- The spatial integral converges at every point by absolute singular-kernel domination. -/
theorem tendsto_rieszTestCutoffFunction (φ : CompactSchwartzTest)
    (x : Spatial.EuclideanSpace3) :
    Tendsto (fun n : ℕ => rieszTestCutoffFunction n φ x) atTop (𝓝 (rieszTestConvolution φ x)) := by
  rw [rieszTestConvolution_apply]
  change Tendsto (fun n : ℕ => ∫ a,
    (truncatedRieszHeatKernel (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) a : ℂ) * φ.val (x - a))
    atTop (𝓝 (∫ a, rieszKernelOne a • φ.val (x - a)))
  apply tendsto_integral_of_dominated_convergence (fun a => rieszKernelOne a * ‖φ.val (x - a)‖)
  · intro n
    exact (integrable_truncatedRieszTestConvolution_integrand _ _ (by positivity) φ x).aestronglyMeasurable
  · exact integrable_rieszTestConvolution_norm φ x
  · intro n
    have hn : ∀ᵐ a : Spatial.EuclideanSpace3 ∂volume, a ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hn] with a ha
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (truncatedRieszHeatKernel_nonneg (by positivity) a)]
    exact mul_le_mul_of_nonneg_right (truncatedRieszHeatKernel_le_rieszKernelOne (by positivity) ha)
      (norm_nonneg _)
  · have hn : ∀ᵐ a : Spatial.EuclideanSpace3 ∂volume, a ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hn] with a ha
    have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_truncatedRieszHeatKernel ha)).mul (tendsto_const_nhds (x := φ.val (x - a)))
    simpa only [Function.comp_def, Complex.real_smul] using ht

private lemma rieszSpatialTime_order (n : ℕ) :
    1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]

lemma physicalFourier_rieszTestCutoffClass (n : ℕ) (φ : CompactSchwartzTest) :
    physicalFourierUnitary (rieszTestCutoffClass n φ) =
      (memLp_rieszCutoffFourierTest n φ).toLp (rieszCutoffFourierTest n φ) := by
  have he : physicalFourierUnitary (rieszTestCutoffClass n φ) =ᵐ[volume]
      rieszCutoffFourierTest n φ :=
    physicalFourier_truncatedRieszTestConvolutionLp_ae (by positivity) (rieszSpatialTime_order n) φ
  apply Lp.ext
  exact he.trans (memLp_rieszCutoffFourierTest n φ).coeFn_toLp.symm

/-- The inverse unitary image of the proved square-integrable test multiplier. -/
def rieszTestConvolutionLp (φ : CompactSchwartzTest) : Spatial.OnePhonon :=
  physicalFourierUnitary.symm
    ((memLp_inverse_radius_physicalFourier_test φ).toLp (rieszInverseRadiusFourierTest φ))

lemma tendsto_rieszTestCutoffClass (φ : CompactSchwartzTest) :
    Tendsto (fun n : ℕ => rieszTestCutoffClass n φ) atTop (𝓝 (rieszTestConvolutionLp φ)) := by
  have he (n : ℕ) : physicalFourierUnitary.symm
      ((memLp_rieszCutoffFourierTest n φ).toLp (rieszCutoffFourierTest n φ)) =
      rieszTestCutoffClass n φ := by
    rw [← physicalFourier_rieszTestCutoffClass, physicalFourierUnitary.symm_apply_apply]
  have ht := (physicalFourierUnitary.symm.continuous.tendsto
    ((memLp_inverse_radius_physicalFourier_test φ).toLp (rieszInverseRadiusFourierTest φ))).comp
      (tendsto_rieszCutoffFourierTest_toLp φ)
  simpa only [Function.comp_def, he, rieszTestConvolutionLp] using ht

/-- An actual AE subsequence identifies the L² limit with the already continuous
ordinary singular convolution. -/
theorem rieszTestConvolutionLp_ae (φ : CompactSchwartzTest) :
    rieszTestConvolutionLp φ =ᵐ[volume] rieszTestConvolution φ := by
  obtain ⟨σ, hσ, hsub⟩ := exists_strictMono_tendsto_ae_representatives
    (tendsto_rieszTestCutoffClass φ) (fun n => (rieszTestCutoffClass_ae n φ).symm)
    (Eventually.of_forall (fun _ => rfl))
  filter_upwards [hsub] with x hx
  exact tendsto_nhds_unique hx ((tendsto_rieszTestCutoffFunction φ x).comp hσ.tendsto_atTop)

theorem memLp_rieszTestConvolution (φ : CompactSchwartzTest) :
    MemLp (rieszTestConvolution φ) 2 volume :=
  (Lp.memLp (rieszTestConvolutionLp φ)).ae_eq (rieszTestConvolutionLp_ae φ)

/-- The actual L² class of v*φ has exactly the inverse-radius physical Fourier image. -/
theorem physicalFourier_rieszTestConvolution (φ : CompactSchwartzTest) :
    physicalFourierUnitary ((memLp_rieszTestConvolution φ).toLp (rieszTestConvolution φ)) =
      (memLp_inverse_radius_physicalFourier_test φ).toLp (rieszInverseRadiusFourierTest φ) := by
  have he : (memLp_rieszTestConvolution φ).toLp (rieszTestConvolution φ) = rieszTestConvolutionLp φ := by
    apply Lp.ext
    exact (memLp_rieszTestConvolution φ).coeFn_toLp.trans (rieszTestConvolutionLp_ae φ).symm
  rw [he, rieszTestConvolutionLp, physicalFourierUnitary.apply_symm_apply]

end Spatial.Analysis

import StrongCoupling.Spatial.Analysis.L2Quotient
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Square-integrable kernels on the original Euclidean space define bounded
operators by absolutely convergent sections almost everywhere. Global L¹
integrability of the kernel times the input is never required. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

local notation "E" => Spatial.EuclideanSpace3

/-- The totalized ordinary section integral; its a.e. sections are integrable. -/
def kernelSection (L : E × E → ℂ) (f : E → ℂ) (p : E) : ℂ :=
  ∫ q, L (p, q) * f q

lemma kernelSection_congr_ae {L M : E × E → ℂ} {f g : E → ℂ}
    (hL : L =ᵐ[(volume : Measure E).prod (volume : Measure E)] M) (hf : f =ᵐ[(volume : Measure E)] g) :
    kernelSection L f =ᵐ[(volume : Measure E)] kernelSection M g := by
  filter_upwards [Measure.ae_ae_of_ae_prod hL] with p hp
  apply integral_congr_ae
  filter_upwards [hp, hf] with q hq hfg
  rw [hq, hfg]

lemma kernelSection_stronglyMeasurable {L : E × E → ℂ} {f : E → ℂ}
    (hL : StronglyMeasurable L) (hf : StronglyMeasurable f) :
    StronglyMeasurable (kernelSection L f) := by
  exact (hL.mul (hf.comp_measurable measurable_snd)).integral_prod_right'

/-- Slicing the integrable squared norm, rather than the kernel-input product. -/
lemma kernel_rows_memLp (L : Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E))) :
    ∀ᵐ p ∂(volume : Measure E), MemLp (fun q => L (p, q)) 2 (volume : Measure E) := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable L)).mp
    (Lp.memLp L)
  filter_upwards [hi.prod_right_ae] with p hp
  exact (memLp_two_iff_integrable_sq_norm
    ((Lp.stronglyMeasurable L).comp_measurable measurable_prodMk_left).aestronglyMeasurable).mpr hp

lemma kernel_product_integrable_ae (L : Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E))) (f : Spatial.OnePhonon) :
    ∀ᵐ p ∂(volume : Measure E), Integrable (fun q => L (p, q) * f q) (volume : Measure E) := by
  filter_upwards [kernel_rows_memLp L] with p hp
  exact hp.integrable_mul (Lp.memLp f)

private lemma kernelSection_sq_bound {l : E → ℂ} (hl : MemLp l 2 (volume : Measure E))
    (f : Spatial.OnePhonon) :
    ‖∫ q, l q * f q‖ ^ 2 ≤ (∫ q, ‖l q‖ ^ 2) * ‖f‖ ^ 2 := by
  have hln : MemLp (fun q => ‖l q‖) (ENNReal.ofReal 2) (volume : Measure E) := by simpa using hl.norm
  have hfn : MemLp (fun q => ‖f q‖) (ENNReal.ofReal 2) (volume : Measure E) := by
    simpa using (Lp.memLp f).norm
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure E)) Real.HolderConjugate.two_two
    (Eventually.of_forall fun q => norm_nonneg (l q))
    (Eventually.of_forall fun q => norm_nonneg (f q)) hln hfn
  have hc' : (∫ q, ‖l q‖ * ‖f q‖) ≤
      Real.sqrt (∫ q, ‖l q‖ ^ 2) * Real.sqrt (∫ q, ‖f q‖ ^ 2) := by
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using hc
  have hn : ‖∫ q, l q * f q‖ ≤
      Real.sqrt (∫ q, ‖l q‖ ^ 2) * Real.sqrt (∫ q, ‖f q‖ ^ 2) := by
    calc
      _ ≤ ∫ q, ‖l q * f q‖ := norm_integral_le_integral_norm _
      _ = ∫ q, ‖l q‖ * ‖f q‖ := by simp only [norm_mul]
      _ ≤ _ := hc'
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun q => sq_nonneg ‖l q‖),
    Real.sq_sqrt (integral_nonneg fun q => sq_nonneg ‖f q‖), ← l2_norm_sq (𝕜 := ℂ) f] at hs
  exact hs

lemma kernelSection_memLp (L : Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E))) (f : Spatial.OnePhonon) :
    MemLp (kernelSection L f) 2 (volume : Measure E) := by
  have hm := kernelSection_stronglyMeasurable (Lp.stronglyMeasurable L)
    (Lp.stronglyMeasurable f)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable L)).mp
    (Lp.memLp L)
  apply (hi.integral_prod_left.mul_const (‖f‖ ^ 2)).mono'
    (hm.norm.pow 2).aestronglyMeasurable
  filter_upwards [kernel_rows_memLp L] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact kernelSection_sq_bound hp f

/-- The canonical output lies in the original one-phonon L² space. -/
def kernelSectionValue (L : Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E))) (f : Spatial.OnePhonon) :
    Spatial.OnePhonon :=
  (kernelSection_memLp L f).toLp (kernelSection L f)

lemma kernelSectionValue_ae (L : Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E))) (f : Spatial.OnePhonon) :
    kernelSectionValue L f =ᵐ[(volume : Measure E)] kernelSection L f :=
  (kernelSection_memLp L f).coeFn_toLp

lemma kernelSectionValue_norm_le (L : Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E))) (f : Spatial.OnePhonon) :
    ‖kernelSectionValue L f‖ ≤ ‖L‖ * ‖f‖ := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable L)).mp
    (Lp.memLp L)
  have hout := (memLp_two_iff_integrable_sq_norm
    (kernelSection_memLp L f).aestronglyMeasurable).mp (kernelSection_memLp L f)
  have he : ‖kernelSectionValue L f‖ ^ 2 = ∫ p, ‖kernelSection L f p‖ ^ 2 := by
    rw [l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [kernelSectionValue_ae L f] with p hp
    rw [hp]
  have hb : (∫ p, ‖kernelSection L f p‖ ^ 2) ≤
      ∫ p, (∫ q, ‖L (p, q)‖ ^ 2) * ‖f‖ ^ 2 := by
    apply integral_mono_ae hout (hi.integral_prod_left.mul_const _)
    filter_upwards [kernel_rows_memLp L] with p hp
    exact kernelSection_sq_bound hp f
  rw [integral_mul_const, ← integral_prod _ hi, ← l2_norm_sq (𝕜 := ℂ) L] at hb
  rw [← he] at hb
  have hn : 0 ≤ ‖L‖ * ‖f‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [sq_nonneg (‖kernelSectionValue L f‖ - ‖L‖ * ‖f‖)]

/-- The bounded complex-linear operator supplied by a square-integrable kernel. -/
def kernelSectionOperator (L : Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E))) :
    Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  LinearMap.mkContinuous
    { toFun := kernelSectionValue L
      map_add' := by
        intro f g
        apply Lp.ext
        have hr := kernelSection_congr_ae (Filter.EventuallyEq.rfl :
          (L : E × E → ℂ) =ᵐ[(volume : Measure E).prod (volume : Measure E)] L) (Lp.coeFn_add f g)
        filter_upwards [kernelSectionValue_ae L (f + g), kernelSectionValue_ae L f,
          kernelSectionValue_ae L g, Lp.coeFn_add (kernelSectionValue L f)
            (kernelSectionValue L g), hr, kernel_product_integrable_ae L f,
          kernel_product_integrable_ae L g] with p hs hf hg ha hr hi hj
        simp only [Pi.add_apply] at ha
        rw [hs, hr, ha, hf, hg]
        unfold kernelSection
        simp only [Pi.add_apply, mul_add]
        exact integral_add hi hj
      map_smul' := by
        intro c f
        apply Lp.ext
        have hr := kernelSection_congr_ae (Filter.EventuallyEq.rfl :
          (L : E × E → ℂ) =ᵐ[(volume : Measure E).prod (volume : Measure E)] L) (Lp.coeFn_smul c f)
        filter_upwards [kernelSectionValue_ae L (c • f), kernelSectionValue_ae L f,
          Lp.coeFn_smul c (kernelSectionValue L f), hr] with p hs hf ha hr
        simp only [Pi.smul_apply] at ha
        change kernelSectionValue L (c • f) p = (c • kernelSectionValue L f) p
        rw [hs, hr, ha, hf]
        unfold kernelSection
        simp only [Pi.smul_apply, smul_eq_mul]
        calc
          (∫ q, L (p, q) * (c * f q)) = ∫ q, c * (L (p, q) * f q) := by
            apply integral_congr_ae
            filter_upwards [] with q
            ring
          _ = c * ∫ q, L (p, q) * f q := integral_const_mul c _ }
    ‖L‖ (kernelSectionValue_norm_le L)

lemma kernelSectionOperator_ae (L : Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E))) (f : Spatial.OnePhonon) :
    kernelSectionOperator L f =ᵐ[(volume : Measure E)] kernelSection L f := kernelSectionValue_ae L f

lemma kernelSectionOperator_norm_le (L : Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E))) (f : Spatial.OnePhonon) :
    ‖kernelSectionOperator L f‖ ≤ ‖L‖ * ‖f‖ := kernelSectionValue_norm_le L f

lemma kernelSectionOperator_opNorm_le (L : Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E))) :
    ‖kernelSectionOperator L‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) (kernelSectionOperator_norm_le L)

/-- Independence of arbitrary representatives, with absolute convergence of
the same literal section integrals almost everywhere. -/
theorem kernelSectionOperator_representatives (L : Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E)))
    (f : Spatial.OnePhonon) {L₀ : E × E → ℂ} {f₀ : E → ℂ}
    (hL : L₀ =ᵐ[(volume : Measure E).prod (volume : Measure E)] L) (hf : f₀ =ᵐ[(volume : Measure E)] f) :
    (kernelSectionOperator L f =ᵐ[(volume : Measure E)] kernelSection L₀ f₀) ∧
      ∀ᵐ p ∂(volume : Measure E), Integrable (fun q => L₀ (p, q) * f₀ q) (volume : Measure E) := by
  refine ⟨(kernelSectionOperator_ae L f).trans
    (kernelSection_congr_ae hL hf).symm, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hL, kernel_product_integrable_ae L f] with p hp hi
  apply hi.congr
  filter_upwards [hp, hf] with q hq hfg
  rw [hq, hfg]

end Spatial.Analysis

module
public import ExcitationUpperBound.Analysis.LpTranslations
public import ExcitationUpperBound.Analysis.FiniteLpRestriction
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]
variable (k : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3))
variable (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3))

/-- The ordinary scalar integrand, using the canonical measurable `Lp` representatives. -/
def convolutionIntegrand (z : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) : ℂ :=
  k z.1 * u (z.2 - z.1)

lemma stronglyMeasurable_convolutionIntegrand :
    StronglyMeasurable (convolutionIntegrand p k u) :=
  ((Lp.stronglyMeasurable k).comp_measurable measurable_fst).mul
    ((Lp.stronglyMeasurable u).comp_measurable (measurable_snd.sub measurable_fst))

/-- The actual translated `Lp` vector represents each spatial slice. -/
lemma translationConvolution_slice_ae (a : Spatial.EuclideanSpace3) :
    (k a • lpTranslation p a u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3))
      =ᵐ[volume] fun x => convolutionIntegrand p k u (a, x) := by
  filter_upwards [Lp.coeFn_smul (k a) (lpTranslation p a u), lpTranslation_ae p a u]
    with x hsmul htranslation
  simpa only [convolutionIntegrand, Pi.smul_apply, smul_eq_mul, htranslation] using hsmul

variable (hp : p ≠ ⊤) (s : Set Spatial.EuclideanSpace3)
variable [IsFiniteMeasure ((volume : Measure Spatial.EuclideanSpace3).restrict s)]

include hp in
lemma integrable_convolutionIntegrand_slice (a : Spatial.EuclideanSpace3) :
    Integrable (fun x => convolutionIntegrand p k u (a, x)) (volume.restrict s) :=
  (Lp.integrableOn_of_finiteRestriction volume p hp s (k a • lpTranslation p a u)).congr
    (ae_restrict_of_ae (translationConvolution_slice_ae p k u a))

lemma integral_norm_convolutionIntegrand_slice_le (a : Spatial.EuclideanSpace3) :
    (∫ x in s, ‖convolutionIntegrand p k u (a, x)‖) ≤
      (‖Lp.finiteRestrictionToL1CLM volume p hp s‖ * ‖u‖) * ‖k a‖ := by
  calc
    (∫ x in s, ‖convolutionIntegrand p k u (a, x)‖) =
        ∫ x in s, ‖(k a • lpTranslation p a u :
          Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) x‖ :=
      by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae (translationConvolution_slice_ae p k u a)] with x hx
        exact congrArg norm hx.symm
    _ ≤ ‖Lp.finiteRestrictionToL1CLM volume p hp s‖ * ‖k a • lpTranslation p a u‖ :=
      Lp.integral_norm_finiteRestriction_le volume p hp s _
    _ = _ := by rw [norm_smul, (lpTranslation p a).norm_map]; ring

include hp in
/-- The local product-space integrability needed for Fubini; no point evaluation of an
`Lp`-valued integral is used. -/
lemma integrable_convolutionIntegrand_restrict :
    Integrable (convolutionIntegrand p k u)
      ((volume : Measure Spatial.EuclideanSpace3).prod (volume.restrict s)) := by
  apply (integrable_prod_iff
    (stronglyMeasurable_convolutionIntegrand p k u).aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall (integrable_convolutionIntegrand_slice p k u hp s)
  · apply ((L1.integrable_coeFn k).norm.const_mul
      (‖Lp.finiteRestrictionToL1CLM volume p hp s‖ * ‖u‖)).mono'
      ((stronglyMeasurable_convolutionIntegrand p k u).norm.integral_prod_right').aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro a
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
    exact integral_norm_convolutionIntegrand_slice_le p k u hp s a

/-- Ordinary scalar convolution, prior to identifying its class with the vector integral. -/
def ordinaryConvolution (x : Spatial.EuclideanSpace3) : ℂ :=
  ∫ a, convolutionIntegrand p k u (a, x)

include hp in
lemma integrableOn_ordinaryConvolution : IntegrableOn (ordinaryConvolution p k u) s volume :=
  (integrable_convolutionIntegrand_restrict p k u hp s).integral_prod_right

include hp in
lemma ordinaryConvolution_integrable_slice_ae :
    ∀ᵐ x ∂(volume.restrict s), Integrable (fun a => convolutionIntegrand p k u (a, x)) volume :=
  (integrable_convolutionIntegrand_restrict p k u hp s).prod_left_ae

end Spatial.Analysis

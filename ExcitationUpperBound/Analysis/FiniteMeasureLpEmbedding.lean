module
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The Hölder constant for the finite-measure inclusion from `Lᵖ` into `L¹`. -/
def finiteMeasureToL1Constant : ℝ :=
  ((μ univ) ^ (1 - 1 / p.toReal)).toReal

lemma finiteMeasureToL1Constant_nonneg : 0 ≤ finiteMeasureToL1Constant μ p :=
  ENNReal.toReal_nonneg

lemma finiteMeasureToL1_exponent_nonneg (hp : p ≠ ⊤) : 0 ≤ 1 - 1 / p.toReal := by
  have hreal : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p)
  exact sub_nonneg.mpr ((div_le_one (lt_of_lt_of_le zero_lt_one hreal)).mpr hreal)

lemma finiteMeasureToL1_factor_ne_top (hp : p ≠ ⊤) :
    (μ univ) ^ (1 - 1 / p.toReal) ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (finiteMeasureToL1_exponent_nonneg p hp)
    (measure_ne_top μ univ)

/-- The actual inclusion of almost-everywhere classes, before adding its norm bound. -/
def finiteMeasureToL1ₗ : Lp ℂ p μ →ₗ[ℂ] Lp ℂ 1 μ where
  toFun f := ((Lp.memLp f).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p)).toLp f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).mono_exponent
      (Fact.out : (1 : ℝ≥0∞) ≤ p)), Lp.coeFn_add f g,
      Lp.coeFn_add
        (((Lp.memLp f).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p)).toLp f)
        (((Lp.memLp g).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p)).toLp g),
      MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p)),
      MemLp.coeFn_toLp ((Lp.memLp g).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p))]
      with x hleft hadd hright hf hg
    exact hleft.trans (hadd.trans (by simpa only [Pi.add_apply, hf, hg] using hright.symm))
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).mono_exponent
      (Fact.out : (1 : ℝ≥0∞) ≤ p)), Lp.coeFn_smul c f,
      Lp.coeFn_smul c (((Lp.memLp f).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p)).toLp f),
      MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p))]
      with x hleft hsmul hright hf
    exact hleft.trans (hsmul.trans (by simpa only [Pi.smul_apply, RingHom.id_apply, hf] using hright.symm))

lemma finiteMeasureToL1ₗ_ae (f : Lp ℂ p μ) :
    finiteMeasureToL1ₗ μ p f =ᵐ[μ] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p))

lemma finiteMeasureToL1ₗ_norm_le (hp : p ≠ ⊤) (f : Lp ℂ p μ) :
    ‖finiteMeasureToL1ₗ μ p f‖ ≤ finiteMeasureToL1Constant μ p * ‖f‖ := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (Fact.out : (1 : ℝ≥0∞) ≤ p) (Lp.memLp f).aestronglyMeasurable
  have hfactor := finiteMeasureToL1_factor_ne_top μ p hp
  have hrhs : eLpNorm f p μ * (μ univ) ^ (1 - 1 / p.toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top (Lp.memLp f).eLpNorm_ne_top hfactor
  have hreal := ENNReal.toReal_mono hrhs (by simpa using h)
  rw [Lp.norm_def, eLpNorm_congr_ae (finiteMeasureToL1ₗ_ae μ p f)]
  simpa only [finiteMeasureToL1Constant, Lp.norm_def, ENNReal.toReal_mul, mul_comm]
    using hreal

/-- The finite-measure Hölder inclusion as a complex continuous linear map. -/
def finiteMeasureToL1CLM (hp : p ≠ ⊤) : Lp ℂ p μ →L[ℂ] Lp ℂ 1 μ :=
  (finiteMeasureToL1ₗ μ p).mkContinuous (finiteMeasureToL1Constant μ p)
    (finiteMeasureToL1ₗ_norm_le μ p hp)

lemma finiteMeasureToL1CLM_ae (hp : p ≠ ⊤) (f : Lp ℂ p μ) :
    finiteMeasureToL1CLM μ p hp f =ᵐ[μ] f :=
  finiteMeasureToL1ₗ_ae μ p f

lemma finiteMeasureToL1CLM_norm_le (hp : p ≠ ⊤) (f : Lp ℂ p μ) :
    ‖finiteMeasureToL1CLM μ p hp f‖ ≤ finiteMeasureToL1Constant μ p * ‖f‖ :=
  finiteMeasureToL1ₗ_norm_le μ p hp f

lemma finiteMeasureToL1CLM_opNorm_le (hp : p ≠ ⊤) :
    ‖finiteMeasureToL1CLM μ p hp‖ ≤ finiteMeasureToL1Constant μ p :=
  LinearMap.mkContinuous_norm_le _ (finiteMeasureToL1Constant_nonneg μ p) _

/-- Passing through the inclusion preserves all almost-everywhere equalities. -/
lemma finiteMeasureToL1CLM_injective (hp : p ≠ ⊤) :
    Function.Injective (finiteMeasureToL1CLM μ p hp) := by
  intro f g h
  apply Lp.ext
  exact (finiteMeasureToL1CLM_ae μ p hp f).symm.trans
    ((Filter.EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 1 μ => (u : α → ℂ)) h)).trans
      (finiteMeasureToL1CLM_ae μ p hp g))

end MeasureTheory.Lp

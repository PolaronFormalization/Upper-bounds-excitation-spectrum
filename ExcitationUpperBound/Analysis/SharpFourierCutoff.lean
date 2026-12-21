import ExcitationUpperBound.Pekar.Hessian.HessianKernelOperatorIdentity

/-! Sharp momentum cutoffs on the actual physical L² space, and the
literal kernel identity for composing an integral operator with a bounded
momentum multiplier. -/

noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3
local notation "μ₂" => Measure.prod (volume : Measure Spatial.EuclideanSpace3)
  (volume : Measure Spatial.EuclideanSpace3)

def momentumBallIndicator (L : ℝ) (k : E) : ℂ :=
  if ‖k‖ ≤ L then 1 else 0

theorem momentumBallIndicator_measurable (L : ℝ) :
    Measurable (momentumBallIndicator L) := by
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
    measurable_const measurable_const

theorem momentumBallIndicator_norm_le (L : ℝ) (k : E) :
    ‖momentumBallIndicator L k‖ ≤ 1 := by
  unfold momentumBallIndicator
  split_ifs <;> norm_num

def momentumBallProjection (L : ℝ) : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  boundedMultiplier (momentumBallIndicator L) (momentumBallIndicator_measurable L)
    (Eventually.of_forall (momentumBallIndicator_norm_le L))

theorem momentumBallProjection_ae (L : ℝ) (f : Spatial.OnePhonon) :
    momentumBallProjection L f =ᵐ[volume]
      (fun k => momentumBallIndicator L k * f k) :=
  (boundedMultiplier_ae _ _ _ f).symm

theorem momentumBallProjection_norm_le (L : ℝ) :
    ‖momentumBallProjection L‖ ≤ 1 :=
  boundedMultiplier_opNorm_le _ _ (by norm_num) _

/-- The physical-space ultraviolet cutoff C_L, with |k|≤L in Fourier space. -/
def sharpFourierCutoff (L : ℝ) : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  (physicalFourierUnitary (H := ℂ)).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((momentumBallProjection L).comp
      (physicalFourierUnitary (H := ℂ)).toLinearIsometry.toContinuousLinearMap)

theorem physicalFourier_sharpFourierCutoff (L : ℝ) (f : Spatial.OnePhonon) :
    physicalFourierUnitary (H := ℂ) (sharpFourierCutoff L f) =
      momentumBallProjection L (physicalFourierUnitary (H := ℂ) f) :=
  (physicalFourierUnitary (H := ℂ)).apply_symm_apply _

theorem sharpFourierCutoff_norm_le (L : ℝ) : ‖sharpFourierCutoff L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  rw [← (physicalFourierUnitary (H := ℂ)).norm_map (sharpFourierCutoff L f),
    physicalFourier_sharpFourierCutoff]
  exact ((momentumBallProjection L).le_opNorm _).trans
    (by simpa using (mul_le_mul_of_nonneg_right (momentumBallProjection_norm_le L)
      (norm_nonneg (physicalFourierUnitary (H := ℂ) f))))

theorem momentumBallProjection_idempotent (L : ℝ) (f : Spatial.OnePhonon) :
    momentumBallProjection L (momentumBallProjection L f) = momentumBallProjection L f := by
  apply Lp.ext
  filter_upwards [momentumBallProjection_ae L (momentumBallProjection L f),
    momentumBallProjection_ae L f] with k h₁ h₂
  rw [h₁, h₂]
  unfold momentumBallIndicator
  split_ifs <;> simp

theorem sharpFourierCutoff_idempotent (L : ℝ) (f : Spatial.OnePhonon) :
    sharpFourierCutoff L (sharpFourierCutoff L f) = sharpFourierCutoff L f := by
  apply (physicalFourierUnitary (H := ℂ)).injective
  simp only [physicalFourier_sharpFourierCutoff, momentumBallProjection_idempotent]

def momentumOutsideIndicator (L : ℝ) (k : E) : ℂ :=
  if L < ‖k‖ then 1 else 0

theorem momentumOutsideIndicator_measurable (L : ℝ) :
    Measurable (momentumOutsideIndicator L) := by
  exact Measurable.ite (measurableSet_lt measurable_const measurable_norm)
    measurable_const measurable_const

theorem momentumOutsideIndicator_norm_le (L : ℝ) (k : E) :
    ‖momentumOutsideIndicator L k‖ ≤ 1 := by
  unfold momentumOutsideIndicator
  split_ifs <;> norm_num

def momentumOutsideProjection (L : ℝ) : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  boundedMultiplier (momentumOutsideIndicator L) (momentumOutsideIndicator_measurable L)
    (Eventually.of_forall (momentumOutsideIndicator_norm_le L))

theorem momentumOutsideProjection_eq_sub (L : ℝ) (f : Spatial.OnePhonon) :
    momentumOutsideProjection L f = f - momentumBallProjection L f := by
  apply Lp.ext
  filter_upwards [boundedMultiplier_ae (momentumOutsideIndicator L)
    (momentumOutsideIndicator_measurable L)
    (Eventually.of_forall (momentumOutsideIndicator_norm_le L)) f,
    momentumBallProjection_ae L f, Lp.coeFn_sub f (momentumBallProjection L f)]
      with k ho hi hs
  change momentumOutsideIndicator L k • f k = momentumOutsideProjection L f k at ho
  rw [← ho, hs]
  simp only [Pi.sub_apply, smul_eq_mul]
  rw [hi]
  by_cases h : ‖k‖ ≤ L
  · simp [momentumOutsideIndicator, momentumBallIndicator, h, not_lt.mpr h]
  · simp [momentumOutsideIndicator, momentumBallIndicator, h, lt_of_not_ge h]

theorem physicalFourier_sub_sharpFourierCutoff (L : ℝ) (f : Spatial.OnePhonon) :
    physicalFourierUnitary (H := ℂ) (f - sharpFourierCutoff L f) =
      momentumOutsideProjection L (physicalFourierUnitary (H := ℂ) f) := by
  rw [map_sub, physicalFourier_sharpFourierCutoff, momentumOutsideProjection_eq_sub]

/-- A bounded real momentum modulus with sharp ultraviolet cutoff. -/
def momentumModulusCutoffFunction (L : ℝ) (k : E) : ℂ :=
  if ‖k‖ ≤ L then (‖k‖ : ℂ) else 0

theorem momentumModulusCutoffFunction_measurable (L : ℝ) :
    Measurable (momentumModulusCutoffFunction L) := by
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (Complex.continuous_ofReal.measurable.comp measurable_norm) measurable_const

theorem momentumModulusCutoffFunction_norm_le (L : ℝ) (k : E) :
    ‖momentumModulusCutoffFunction L k‖ ≤ |L| := by
  unfold momentumModulusCutoffFunction
  split_ifs with hk
  · simpa using hk.trans (le_abs_self L)
  · simp

def momentumModulusCutoff (L : ℝ) : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  boundedMultiplier (momentumModulusCutoffFunction L)
    (momentumModulusCutoffFunction_measurable L)
    (Eventually.of_forall (momentumModulusCutoffFunction_norm_le L))

/-- The actual bounded operator |p| C_L in physical Fourier coordinates. -/
def sharpFourierMomentumModulus (L : ℝ) : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  (physicalFourierUnitary (H := ℂ)).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((momentumModulusCutoff L).comp
      (physicalFourierUnitary (H := ℂ)).toLinearIsometry.toContinuousLinearMap)

theorem physicalFourier_sharpFourierMomentumModulus (L : ℝ) (f : Spatial.OnePhonon) :
    physicalFourierUnitary (H := ℂ) (sharpFourierMomentumModulus L f) =
      momentumModulusCutoff L (physicalFourierUnitary (H := ℂ) f) :=
  (physicalFourierUnitary (H := ℂ)).apply_symm_apply _

/-- Multiplication of the input variable of a genuine L² kernel. -/
def kernelInputMultiplierClass (m : E → ℂ) (hm : Measurable m)
    {C : ℝ} (hb : ∀ q, ‖m q‖ ≤ C) (K : Lp ℂ 2 μ₂) : Lp ℂ 2 μ₂ :=
  boundedMultiplier (fun z : E × E => m z.2) (hm.comp measurable_snd)
    (Eventually.of_forall (fun z => hb z.2)) K

theorem kernelInputMultiplierClass_ae (m : E → ℂ) (hm : Measurable m)
    {C : ℝ} (hb : ∀ q, ‖m q‖ ≤ C) (K : Lp ℂ 2 μ₂) :
    kernelInputMultiplierClass m hm hb K =ᵐ[μ₂]
      (fun z => m z.2 * K z) :=
  (boundedMultiplier_ae _ _ _ K).symm

/-- Multiplication in the input momentum is literal operator composition. -/
theorem kernelSectionOperator_comp_multiplier
    (m : E → ℂ) (hm : Measurable m) {C : ℝ} (hb : ∀ q, ‖m q‖ ≤ C)
    (K : Lp ℂ 2 μ₂) (f : Spatial.OnePhonon) :
    kernelSectionOperator (kernelInputMultiplierClass m hm hb K) f =
      kernelSectionOperator K (boundedMultiplier m hm (Eventually.of_forall hb) f) := by
  apply Lp.ext
  have hl := (kernelSectionOperator_representatives
    (kernelInputMultiplierClass m hm hb K) f
    (kernelInputMultiplierClass_ae m hm hb K).symm (EventuallyEq.refl _ _)).1
  have hr := (kernelSectionOperator_representatives K
    (boundedMultiplier m hm (Eventually.of_forall hb) f) (EventuallyEq.refl _ _)
    (boundedMultiplier_ae m hm (Eventually.of_forall hb) f)).1
  filter_upwards [hl, hr] with p hp hq
  rw [hp, hq]
  unfold kernelSection
  apply integral_congr_ae
  exact Eventually.of_forall (fun q => by change (m q * K (p, q)) * f q = _; ring)

end Spatial.Analysis

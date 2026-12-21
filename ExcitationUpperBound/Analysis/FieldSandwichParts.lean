import ExcitationUpperBound.Analysis.FieldSandwichUniformBounds

/-! Uniform strong bounds for the annihilation and creation parts separately.
These permit number damping to be commuted through the actual correction. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators
variable {I : Type*}
private theorem halfExponent_nonneg : (0 : ℝ) ≤ 1/2 := by norm_num
local notation "NG" => PhysicalNumberWeightedDomain
  (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2) halfExponent_nonneg
variable (m : ∀ n, Spatial.Bosons.Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)
variable (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3)
  (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
  (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1)

include hr in
private theorem smoothedFieldPart_regular_norm (g : Spatial.Bosons.OneBoson)
    (F : NG →L[ℂ] Spatial.Bosons.ElectronPhononSpace) (hF : ‖F‖ ≤ (‖A‖ * ‖g‖) * r) :
    ‖(electronOperatorAmplification b (electronSobolevValueOperator T).adjoint).comp
      (F.comp (electronNumberGraphAmplification b (electronSobolevValueOperator S)))‖ ≤
        ‖electronSobolevValueOperator T‖ * ‖electronSobolevValueOperator S‖ * ‖A‖ * ‖g‖ * r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have hl := electronOperatorAmplification_apply_norm_le b
    (electronSobolevValueOperator T).adjoint
    (F (electronNumberGraphAmplification b (electronSobolevValueOperator S) u))
  simp only [LinearIsometryEquiv.norm_map] at hl
  exact (hl.trans (mul_le_mul_of_nonneg_left
    ((F.le_opNorm _).trans (mul_le_mul hF
      (electronNumberGraphAmplification_apply_norm_le b (electronSobolevValueOperator S) u)
      (norm_nonneg _) (by positivity))) (norm_nonneg _))).trans (le_of_eq (by ring))

theorem transformedSmoothedAnnihilation_regular_norm (g : Spatial.Bosons.OneBoson) :
    ‖transformedSmoothedAnnihilation m hm hr hb hp A y b T S g‖ ≤
      ‖electronSobolevValueOperator T‖ * ‖electronSobolevValueOperator S‖ * ‖A‖ * ‖g‖ * r :=
  smoothedFieldPart_regular_norm hr A b T S g _
    (transformedTranslatedAnnihilation_norm m hm hr hb hp A y g)

theorem transformedSmoothedCreation_regular_norm (g : Spatial.Bosons.OneBoson) :
    ‖transformedSmoothedCreation m hm hr hb hp A y b T S g‖ ≤
      ‖electronSobolevValueOperator T‖ * ‖electronSobolevValueOperator S‖ * ‖A‖ * ‖g‖ * r :=
  smoothedFieldPart_regular_norm hr A b T S g _
    (transformedTranslatedCreation_norm m hm hr hb hp A y g)

include hr in
private theorem smoothedFieldPart_cutoff_norm
    (F : Spatial.Bosons.OneBoson → NG →L[ℂ] Spatial.Bosons.ElectronPhononSpace)
    (hsub : ∀ g h, F (g-h) = F g - F h)
    (hregular : ∀ g, ‖F g‖ ≤
      ‖electronSobolevValueOperator T‖ * ‖electronSobolevValueOperator S‖ * ‖A‖ * ‖g‖ * r)
    (hband : ∀ c M (hM : 1 ≤ M) (v : NG),
      ‖F (physicalInverseNormCutoffSmearing c M (zero_lt_one.trans_le hM) -
        physicalInverseNormCutoffSmearing c 1 zero_lt_one) v‖ ≤
        (‖A‖ * (Real.sqrt (14 * unitBallVolume) * |c|)) * r *
          (∑ j : Fin 3, electronSandwichDerivativeSize T S j) * ‖v‖)
    (c : ℝ) (ℓ : PositiveCutoff) (hℓ : 1 ≤ ℓ.val) :
    ‖F (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)‖ ≤
      fieldSandwichUniformConstant T S r c A := by
  have hD : 0 ≤ ∑ j : Fin 3, electronSandwichDerivativeSize T S j :=
    Finset.sum_nonneg (fun j _ => electronSandwichDerivativeSize_nonneg T S j)
  have hunit : ‖F (physicalInverseNormCutoffSmearing c 1 zero_lt_one)‖ ≤
      ‖electronSobolevValueOperator T‖ * ‖electronSobolevValueOperator S‖ *
        ‖A‖ * (Real.sqrt (7 * unitBallVolume) * |c|) * r := by
    have hg := physicalInverseNormCutoffSmearing_norm c 1 zero_lt_one
    simp only [Real.sqrt_one, mul_one] at hg
    exact (hregular _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg (by positivity)) hr)
  have hdiff : ‖F (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) -
      F (physicalInverseNormCutoffSmearing c 1 zero_lt_one)‖ ≤
      (‖A‖ * (Real.sqrt (14 * unitBallVolume) * |c|)) * r *
        (∑ j : Fin 3, electronSandwichDerivativeSize T S j) := by
    rw [← hsub]
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hband c ℓ.val hℓ)
  have htriangle := norm_le_norm_sub_add
    (F (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property))
    (F (physicalInverseNormCutoffSmearing c 1 zero_lt_one))
  refine htriangle.trans ((add_le_add hdiff hunit).trans ?_)
  unfold fieldSandwichUniformConstant fieldSandwichUltravioletConstant
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg A)
    (mul_nonneg (Real.sqrt_nonneg (14 * unitBallVolume)) (abs_nonneg c))) hr) hD,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg (electronSobolevValueOperator T))
      (norm_nonneg (electronSobolevValueOperator S))) (norm_nonneg A))
      (mul_nonneg (Real.sqrt_nonneg (7 * unitBallVolume)) (abs_nonneg c))) hr]

theorem transformedSmoothedAnnihilation_cutoff_norm (c : ℝ) (ℓ : PositiveCutoff) (hℓ : 1 ≤ ℓ.val) :
    ‖transformedSmoothedAnnihilation m hm hr hb hp A y b T S
      (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)‖ ≤
      fieldSandwichUniformConstant T S r c A := by
  apply smoothedFieldPart_cutoff_norm hr A T S
    (transformedSmoothedAnnihilation m hm hr hb hp A y b T S) ?_
    (transformedSmoothedAnnihilation_regular_norm m hm hr hb hp A y b T S) ?_ c ℓ hℓ
  · intro g h
    apply ContinuousLinearMap.ext
    intro v
    simp only [transformedSmoothedAnnihilation, ContinuousLinearMap.comp_apply,
      transformedTranslatedAnnihilation_sub, sub_apply, map_sub]
  · intro d M hM v
    simpa only [Real.sqrt_one, div_one] using
      transformedSmoothedAnnihilation_band_bound m hm hr hb hp A y b T S d 1 M zero_lt_one hM v

theorem transformedSmoothedCreation_cutoff_norm (c : ℝ) (ℓ : PositiveCutoff) (hℓ : 1 ≤ ℓ.val) :
    ‖transformedSmoothedCreation m hm hr hb hp A y b T S
      (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)‖ ≤
      fieldSandwichUniformConstant T S r c A := by
  apply smoothedFieldPart_cutoff_norm hr A T S
    (transformedSmoothedCreation m hm hr hb hp A y b T S) ?_
    (transformedSmoothedCreation_regular_norm m hm hr hb hp A y b T S) ?_ c ℓ hℓ
  · intro g h
    apply ContinuousLinearMap.ext
    intro v
    simp only [transformedSmoothedCreation, ContinuousLinearMap.comp_apply,
      transformedTranslatedCreation_sub, sub_apply, map_sub]
  · intro d M hM v
    simpa only [Real.sqrt_one, div_one] using
      transformedSmoothedCreation_band_bound m hm hr hb hp A y b T S d 1 M zero_lt_one hM v

end Spatial.Analysis

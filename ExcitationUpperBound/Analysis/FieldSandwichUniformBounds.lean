import ExcitationUpperBound.Analysis.SingularFieldSandwichLimit

/-! Uniform finite-cutoff and singular field bounds. Every constant is
independent of the translated electron center and the upper cutoff. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators
variable {I : Type*}
local notation "NG" => PhysicalNumberWeightedDomain
  (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2) (by norm_num)
variable (m : ∀ n, Spatial.Bosons.Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)
variable (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3)
  (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
  (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1)

theorem transformedSmoothedField_regular_norm (g : Spatial.Bosons.OneBoson) :
    ‖transformedSmoothedField m hm hr hb hp A y b T S g‖ ≤
      2 * ‖electronSobolevValueOperator T‖ * ‖electronSobolevValueOperator S‖ *
        ‖A‖ * ‖g‖ * r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have hF (F : NG →L[ℂ] Spatial.Bosons.ElectronPhononSpace) (hF : ‖F‖ ≤ (‖A‖ * ‖g‖) * r) :
      ‖electronOperatorAmplification b (electronSobolevValueOperator T).adjoint
        (F (electronNumberGraphAmplification b (electronSobolevValueOperator S) u))‖ ≤
      ‖electronSobolevValueOperator T‖ *
        (((‖A‖ * ‖g‖) * r) * (‖electronSobolevValueOperator S‖ * ‖u‖)) := by
    have hl := electronOperatorAmplification_apply_norm_le b
      (electronSobolevValueOperator T).adjoint
      (F (electronNumberGraphAmplification b (electronSobolevValueOperator S) u))
    simp only [LinearIsometryEquiv.norm_map] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left
      ((F.le_opNorm _).trans (mul_le_mul hF
        (electronNumberGraphAmplification_apply_norm_le b (electronSobolevValueOperator S) u)
        (norm_nonneg _) (by positivity))) (norm_nonneg _))
  change ‖electronOperatorAmplification b (electronSobolevValueOperator T).adjoint
      (transformedTranslatedAnnihilation m hm hr hb hp A y g
        (electronNumberGraphAmplification b (electronSobolevValueOperator S) u)) +
    electronOperatorAmplification b (electronSobolevValueOperator T).adjoint
      (transformedTranslatedCreation m hm hr hb hp A y g
        (electronNumberGraphAmplification b (electronSobolevValueOperator S) u))‖ ≤ _
  exact (norm_add_le _ _).trans ((add_le_add
    (hF _ (transformedTranslatedAnnihilation_norm m hm hr hb hp A y g))
    (hF _ (transformedTranslatedCreation_norm m hm hr hb hp A y g))).trans (le_of_eq (by ring)))

def fieldSandwichUniformConstant
    (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (r c : ℝ)
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) : ℝ :=
  fieldSandwichUltravioletConstant T S r c A +
    2 * ‖electronSobolevValueOperator T‖ * ‖electronSobolevValueOperator S‖ *
      ‖A‖ * (Real.sqrt (7 * unitBallVolume) * |c|) * r

include hr in
theorem fieldSandwichUniformConstant_nonneg (c : ℝ) :
    0 ≤ fieldSandwichUniformConstant T S r c A := by
  unfold fieldSandwichUniformConstant
  exact add_nonneg (fieldSandwichUltravioletConstant_nonneg hr A T S c) (by positivity)

theorem cutoffFieldSandwich_unit_norm (c : ℝ) :
    ‖cutoffFieldSandwich m hm hr hb hp A y b T S c ⟨1,zero_lt_one⟩‖ ≤
      2 * ‖electronSobolevValueOperator T‖ * ‖electronSobolevValueOperator S‖ *
        ‖A‖ * (Real.sqrt (7 * unitBallVolume) * |c|) * r := by
  have hg := physicalInverseNormCutoffSmearing_norm c 1 zero_lt_one
  simp only [Real.sqrt_one, mul_one] at hg
  exact (transformedSmoothedField_regular_norm m hm hr hb hp A y b T S _).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg (by positivity)) hr)

theorem cutoffFieldSandwich_uniform_norm (c : ℝ) (ℓ : PositiveCutoff) (hℓ : 1 ≤ ℓ.val) :
    ‖cutoffFieldSandwich m hm hr hb hp A y b T S c ℓ‖ ≤
      fieldSandwichUniformConstant T S r c A := by
  have he := cutoffFieldSandwich_difference m hm hr hb hp A y b T S c 1 zero_lt_one
    ℓ ⟨1,zero_lt_one⟩ hℓ le_rfl
  simp only [Real.sqrt_one, div_one] at he
  calc
    _ = ‖(cutoffFieldSandwich m hm hr hb hp A y b T S c ℓ -
          cutoffFieldSandwich m hm hr hb hp A y b T S c ⟨1,zero_lt_one⟩) +
          cutoffFieldSandwich m hm hr hb hp A y b T S c ⟨1,zero_lt_one⟩‖ := by rw [sub_add_cancel]
    _ ≤ ‖cutoffFieldSandwich m hm hr hb hp A y b T S c ℓ -
          cutoffFieldSandwich m hm hr hb hp A y b T S c ⟨1,zero_lt_one⟩‖ +
          ‖cutoffFieldSandwich m hm hr hb hp A y b T S c ⟨1,zero_lt_one⟩‖ :=
      norm_add_le
        (cutoffFieldSandwich m hm hr hb hp A y b T S c ℓ -
          cutoffFieldSandwich m hm hr hb hp A y b T S c ⟨1,zero_lt_one⟩)
        (cutoffFieldSandwich m hm hr hb hp A y b T S c ⟨1,zero_lt_one⟩)
    _ ≤ _ := add_le_add he (cutoffFieldSandwich_unit_norm m hm hr hb hp A y b T S c)

theorem singularFieldSandwich_uniform_norm (c : ℝ) :
    ‖singularFieldSandwich m hm hr hb hp A y b T S c‖ ≤
      fieldSandwichUniformConstant T S r c A := by
  have he := singularFieldSandwich_error m hm hr hb hp A y b T S c 1 zero_lt_one
    ⟨1,zero_lt_one⟩ le_rfl
  simp only [Real.sqrt_one, div_one] at he
  rw [norm_sub_rev (cutoffFieldSandwich m hm hr hb hp A y b T S c ⟨1,zero_lt_one⟩)
    (singularFieldSandwich m hm hr hb hp A y b T S c)] at he
  calc
    _ = ‖(singularFieldSandwich m hm hr hb hp A y b T S c -
          cutoffFieldSandwich m hm hr hb hp A y b T S c ⟨1,zero_lt_one⟩) +
          cutoffFieldSandwich m hm hr hb hp A y b T S c ⟨1,zero_lt_one⟩‖ := by rw [sub_add_cancel]
    _ ≤ ‖singularFieldSandwich m hm hr hb hp A y b T S c -
          cutoffFieldSandwich m hm hr hb hp A y b T S c ⟨1,zero_lt_one⟩‖ +
          ‖cutoffFieldSandwich m hm hr hb hp A y b T S c ⟨1,zero_lt_one⟩‖ :=
      norm_add_le
        (singularFieldSandwich m hm hr hb hp A y b T S c -
          cutoffFieldSandwich m hm hr hb hp A y b T S c ⟨1,zero_lt_one⟩)
        (cutoffFieldSandwich m hm hr hb hp A y b T S c ⟨1,zero_lt_one⟩)
    _ ≤ _ := add_le_add he (cutoffFieldSandwich_unit_norm m hm hr hb hp A y b T S c)

end Spatial.Analysis

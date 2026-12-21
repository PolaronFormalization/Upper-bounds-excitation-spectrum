import ExcitationUpperBound.Trial.Electron.ElectronNumberGraphAmplification
import StrongCoupling.Spatial.Energy.HermitianCutoffForms

/-! Strong ultraviolet bounds between actual smoothing electron operators.
The physical field acts from the original number-half graph to the ambient
electron--Fock Hilbert space. The creation pairing removes the spurious
number weight from the left test vector in the full-space form estimate. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis
open Spatial.Bosons
variable {I : Type*}
local notation "NG" => PhysicalNumberWeightedDomain
  (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2) (by norm_num)

def electronSobolevValueOperator (T : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) :
    Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).comp T

def electronSobolevDerivativeOperator (T : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1)
    (j : Fin 3) : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  (sobolevCoordinateCLM 1 (sobolevFirstIndex j)).comp T

def electronSandwichDerivativeSize
    (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (j : Fin 3) : ℝ :=
  ‖electronSobolevDerivativeOperator T j‖ * ‖electronSobolevValueOperator S‖ +
    ‖electronSobolevValueOperator T‖ * ‖electronSobolevDerivativeOperator S j‖

theorem electronSandwichDerivativeSize_nonneg
    (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (j : Fin 3) :
    0 ≤ electronSandwichDerivativeSize T S j := by
  unfold electronSandwichDerivativeSize
  positivity

theorem electronOperatorAmplification_apply_norm_le
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (A : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon) (u : Spatial.Bosons.ElectronPhononSpace) :
    ‖electronOperatorAmplification b A u‖ ≤ ‖A‖ * ‖u‖ :=
  ((electronOperatorAmplification b A).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (electronOperatorAmplification_norm_le b A) (norm_nonneg u))

theorem electronNumberGraphAmplification_apply_norm_le
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (A : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon) (u : NG) :
    ‖electronNumberGraphAmplification b A u‖ ≤ ‖A‖ * ‖u‖ :=
  ((electronNumberGraphAmplification b A).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (electronNumberGraphAmplification_norm_le b A) (norm_nonneg u))

variable (m : ∀ n, Spatial.Bosons.Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

theorem translatedField_creation_annihilation_pairing (g : Spatial.Bosons.OneBoson) (s t : NG) :
    ⟪configurationWeightedTranslatedCreation m hm hr hb hp g s,
      (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from t).val⟫_ℂ =
    ⟪(show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from s).val,
      configurationWeightedTranslatedAnnihilation m hm hr hb hp g t⟫_ℂ := by
  unfold configurationWeightedTranslatedCreation configurationWeightedTranslatedAnnihilation
  exact configurationWeightedFull_pairing m hm hr hb hp _ _ _ s t

/-- T₀* a(g(x)) S₀ on the original number graph. -/
def electronSmoothedAnnihilation (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (g : Spatial.Bosons.OneBoson) :
    NG →L[ℂ] Spatial.Bosons.ElectronPhononSpace :=
  (electronOperatorAmplification b (electronSobolevValueOperator T).adjoint).comp
    ((configurationWeightedTranslatedAnnihilation m hm hr hb hp g).comp
      (electronNumberGraphAmplification b (electronSobolevValueOperator S)))

theorem electronSmoothedAnnihilation_pairing
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (g : Spatial.Bosons.OneBoson) (v u : NG) :
    ⟪(show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from v).val,
      electronSmoothedAnnihilation m hm hr hb hp b T S g u⟫_ℂ =
    weightedFullAnnihilationForm m hm hr hb hp g
      (electronSobolevFreeFormInput b T v) (electronSobolevFreeFormInput b S u) := by
  rw [weightedFullAnnihilationForm_apply, electronSobolevFreeFormInput_ambient,
    electronSobolevFreeFormInput_number]
  exact (electronOperatorAmplification_inner_adjoint b (electronSobolevValueOperator T)
    (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from v).val
    (configurationWeightedTranslatedAnnihilation m hm hr hb hp g
      (electronNumberGraphAmplification b (electronSobolevValueOperator S) u))).symm

theorem smoothedMomentumForm_bound
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (g : Spatial.Bosons.OneBoson)
    (j : Fin 3) (v u : NG) :
    ‖weightedFullMomentumForm m hm hr hb hp g j
      (electronSobolevFreeFormInput b T v) (electronSobolevFreeFormInput b S u)‖ ≤
    ‖g‖ * r * electronSandwichDerivativeSize T S j *
      ‖(show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from v).val‖ * ‖u‖ := by
  let V := (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from v).val
  have hA (A : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon) :
      ‖configurationWeightedTranslatedAnnihilation m hm hr hb hp g
        (electronNumberGraphAmplification b A u)‖ ≤ (‖g‖ * r) * (‖A‖ * ‖u‖) := by
    exact ((configurationWeightedTranslatedAnnihilation m hm hr hb hp g).le_opNorm _).trans
      (mul_le_mul (configurationWeightedTranslatedAnnihilation_norm m hm hr hb hp g)
        (electronNumberGraphAmplification_apply_norm_le b A u) (norm_nonneg _) (by positivity))
  rw [weightedFullMomentumForm_apply,
    electronSobolevFreeFormInput_momentum_number b S u j,
    translatedField_creation_annihilation_pairing,
    freeFormNumberMap_ambient, electronSobolevFreeFormInput_ambient,
    electronSobolevFreeFormInput_number, electronSobolevFreeFormInput_momentum,
    map_smul, inner_smul_left, inner_smul_right]
  simp only [map_neg, Complex.conj_I, neg_neg]
  calc
    _ ≤ ‖Complex.I * ⟪electronOperatorAmplification b (electronSobolevDerivativeOperator T j) V,
        configurationWeightedTranslatedAnnihilation m hm hr hb hp g
          (electronNumberGraphAmplification b (electronSobolevValueOperator S) u)⟫_ℂ‖ +
      ‖(-Complex.I) * ⟪electronOperatorAmplification b (electronSobolevValueOperator T) V,
        configurationWeightedTranslatedAnnihilation m hm hr hb hp g
          (electronNumberGraphAmplification b (electronSobolevDerivativeOperator S j) u)⟫_ℂ‖ :=
      norm_sub_le _ _
    _ = ‖⟪electronOperatorAmplification b (electronSobolevDerivativeOperator T j) V,
        configurationWeightedTranslatedAnnihilation m hm hr hb hp g
          (electronNumberGraphAmplification b (electronSobolevValueOperator S) u)⟫_ℂ‖ +
      ‖⟪electronOperatorAmplification b (electronSobolevValueOperator T) V,
        configurationWeightedTranslatedAnnihilation m hm hr hb hp g
          (electronNumberGraphAmplification b (electronSobolevDerivativeOperator S j) u)⟫_ℂ‖ := by
      simp only [norm_mul, norm_neg, Complex.norm_I, one_mul]
    _ ≤ (‖electronSobolevDerivativeOperator T j‖ * ‖V‖) *
        ((‖g‖ * r) * (‖electronSobolevValueOperator S‖ * ‖u‖)) +
      (‖electronSobolevValueOperator T‖ * ‖V‖) *
        ((‖g‖ * r) * (‖electronSobolevDerivativeOperator S j‖ * ‖u‖)) := by
      exact add_le_add
        ((norm_inner_le_norm _ _).trans (mul_le_mul
          (electronOperatorAmplification_apply_norm_le b _ V) (hA _)
          (norm_nonneg _) (by positivity)))
        ((norm_inner_le_norm _ _).trans (mul_le_mul
          (electronOperatorAmplification_apply_norm_le b _ V) (hA _)
          (norm_nonneg _) (by positivity)))
    _ = _ := by unfold electronSandwichDerivativeSize; dsimp [V]; ring

theorem inverseNormDivergenceField_norm_bound (c L M : ℝ) (hL : 0 < L) (j : Fin 3) :
    ‖inverseNormCutoffDivergenceField c L M hL j‖ ≤
      Real.sqrt (14 * unitBallVolume) * |c| / Real.sqrt L := by
  have hc : 0 ≤ 14 * unitBallVolume := mul_nonneg (by norm_num) unitBallVolume_pos.le
  have h := Real.sqrt_le_sqrt (inverseNormCutoffDivergenceField_norm_sq c L M hL j)
  simpa only [Real.sqrt_sq_eq_abs, abs_norm,
    Real.sqrt_div (mul_nonneg hc (sq_nonneg c)), Real.sqrt_mul hc] using h

/-- A strong number-half-to-ambient ultraviolet estimate, uniform in the
upper interaction cutoff, proved from the actual full-space field form. -/
theorem electronSmoothedAnnihilation_band_bound
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1)
    (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M) (u : NG) :
    ‖electronSmoothedAnnihilation m hm hr hb hp b T S
      (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM) -
        physicalInverseNormCutoffSmearing c L hL) u‖ ≤
      (Real.sqrt (14 * unitBallVolume) * |c| / Real.sqrt L) * r *
        (∑ j : Fin 3, electronSandwichDerivativeSize T S j) * ‖u‖ := by
  have hD : 0 ≤ ∑ j : Fin 3, electronSandwichDerivativeSize T S j :=
    Finset.sum_nonneg (fun j _ => electronSandwichDerivativeSize_nonneg T S j)
  apply norm_le_of_physicalNumberGraph_inner_bound _ (by positivity)
  intro v
  rw [electronSmoothedAnnihilation_pairing]
  have he := congrArg (fun B : BoundedForm Spatial.Bosons.FreeFormDomain =>
    B (electronSobolevFreeFormInput b T v) (electronSobolevFreeFormInput b S u))
    (weightedFullAnnihilationForm_band m hm hr hb hp c L M hL hLM)
  change weightedFullAnnihilationForm m hm hr hb hp
    (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM) - physicalInverseNormCutoffSmearing c L hL)
    (electronSobolevFreeFormInput b T v) (electronSobolevFreeFormInput b S u) =
      (-Complex.I) * ∑ j : Fin 3, weightedFullMomentumForm m hm hr hb hp
        (inverseNormCutoffDivergenceField c L M hL j) j
        (electronSobolevFreeFormInput b T v) (electronSobolevFreeFormInput b S u) at he
  rw [he, norm_mul, norm_neg, Complex.norm_I, one_mul]
  calc
    _ ≤ ∑ j : Fin 3, ‖weightedFullMomentumForm m hm hr hb hp
        (inverseNormCutoffDivergenceField c L M hL j) j
        (electronSobolevFreeFormInput b T v) (electronSobolevFreeFormInput b S u)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, ‖inverseNormCutoffDivergenceField c L M hL j‖ * r *
        electronSandwichDerivativeSize T S j *
        ‖(show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from v).val‖ * ‖u‖ :=
      Finset.sum_le_sum (fun j _ => smoothedMomentumForm_bound m hm hr hb hp b T S _ j v u)
    _ ≤ ∑ j : Fin 3, (Real.sqrt (14 * unitBallVolume) * |c| / Real.sqrt L) * r *
        electronSandwichDerivativeSize T S j *
        ‖(show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from v).val‖ * ‖u‖ := by
      apply Finset.sum_le_sum
      intro j _
      gcongr
      · exact electronSandwichDerivativeSize_nonneg T S j
      · exact inverseNormDivergenceField_norm_bound c L M hL j
    _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum]; ring

end Spatial.Analysis

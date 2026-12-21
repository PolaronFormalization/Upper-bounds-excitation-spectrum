import ExcitationUpperBound.Trial.Electron.ElectronFieldSandwich
import ExcitationUpperBound.Fiber.TransformedElectronFields

/-! Strong singular-field sandwich bounds after any bounded one-phonon
map, uniformly in the electron translation center. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis
open Spatial.Bosons
variable {I : Type*}
local notation "NG" => PhysicalNumberWeightedDomain
  (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2) (by norm_num)

variable (m : ∀ n, Spatial.Bosons.Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

variable (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3)

/-- T₀* a(g(x)) S₀ on the original number graph. -/
def transformedSmoothedAnnihilation (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (g : Spatial.Bosons.OneBoson) :
    NG →L[ℂ] Spatial.Bosons.ElectronPhononSpace :=
  (electronOperatorAmplification b (electronSobolevValueOperator T).adjoint).comp
    ((transformedTranslatedAnnihilation m hm hr hb hp A y g).comp
      (electronNumberGraphAmplification b (electronSobolevValueOperator S)))

theorem transformedSmoothedAnnihilation_pairing
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (g : Spatial.Bosons.OneBoson) (v u : NG) :
    ⟪(show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from v).val,
      transformedSmoothedAnnihilation m hm hr hb hp A y b T S g u⟫_ℂ =
    transformedAnnihilationForm m hm hr hb hp A y g
      (electronSobolevFreeFormInput b T v) (electronSobolevFreeFormInput b S u) := by
  rw [transformedAnnihilationForm_apply, electronSobolevFreeFormInput_ambient,
    electronSobolevFreeFormInput_number]
  exact (electronOperatorAmplification_inner_adjoint b (electronSobolevValueOperator T)
    (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from v).val
    (transformedTranslatedAnnihilation m hm hr hb hp A y g
      (electronNumberGraphAmplification b (electronSobolevValueOperator S) u))).symm

theorem transformedSmoothedMomentumForm_bound
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (g : Spatial.Bosons.OneBoson)
    (j : Fin 3) (v u : NG) :
    ‖transformedMomentumForm m hm hr hb hp A y g j
      (electronSobolevFreeFormInput b T v) (electronSobolevFreeFormInput b S u)‖ ≤
    (‖A‖ * ‖g‖) * r * electronSandwichDerivativeSize T S j *
      ‖(show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from v).val‖ * ‖u‖ := by
  let V := (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from v).val
  have hA (B : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon) :
      ‖transformedTranslatedAnnihilation m hm hr hb hp A y g
        (electronNumberGraphAmplification b B u)‖ ≤ ((‖A‖ * ‖g‖) * r) * (‖B‖ * ‖u‖) := by
    exact ((transformedTranslatedAnnihilation m hm hr hb hp A y g).le_opNorm _).trans
      (mul_le_mul (transformedTranslatedAnnihilation_norm m hm hr hb hp A y g)
        (electronNumberGraphAmplification_apply_norm_le b B u) (norm_nonneg _) (by positivity))
  rw [transformedMomentumForm_apply,
    electronSobolevFreeFormInput_momentum_number b S u j,
    transformedTranslatedField_pairing,
    freeFormNumberMap_ambient, electronSobolevFreeFormInput_ambient,
    electronSobolevFreeFormInput_number, electronSobolevFreeFormInput_momentum,
    map_smul, inner_smul_left, inner_smul_right]
  simp only [map_neg, Complex.conj_I, neg_neg]
  calc
    _ ≤ ‖Complex.I * ⟪electronOperatorAmplification b (electronSobolevDerivativeOperator T j) V,
        transformedTranslatedAnnihilation m hm hr hb hp A y g
          (electronNumberGraphAmplification b (electronSobolevValueOperator S) u)⟫_ℂ‖ +
      ‖(-Complex.I) * ⟪electronOperatorAmplification b (electronSobolevValueOperator T) V,
        transformedTranslatedAnnihilation m hm hr hb hp A y g
          (electronNumberGraphAmplification b (electronSobolevDerivativeOperator S j) u)⟫_ℂ‖ :=
      norm_sub_le _ _
    _ = ‖⟪electronOperatorAmplification b (electronSobolevDerivativeOperator T j) V,
        transformedTranslatedAnnihilation m hm hr hb hp A y g
          (electronNumberGraphAmplification b (electronSobolevValueOperator S) u)⟫_ℂ‖ +
      ‖⟪electronOperatorAmplification b (electronSobolevValueOperator T) V,
        transformedTranslatedAnnihilation m hm hr hb hp A y g
          (electronNumberGraphAmplification b (electronSobolevDerivativeOperator S j) u)⟫_ℂ‖ := by
      simp only [norm_mul, norm_neg, Complex.norm_I, one_mul]
    _ ≤ (‖electronSobolevDerivativeOperator T j‖ * ‖V‖) *
        (((‖A‖ * ‖g‖) * r) * (‖electronSobolevValueOperator S‖ * ‖u‖)) +
      (‖electronSobolevValueOperator T‖ * ‖V‖) *
        (((‖A‖ * ‖g‖) * r) * (‖electronSobolevDerivativeOperator S j‖ * ‖u‖)) := by
      exact add_le_add
        ((norm_inner_le_norm _ _).trans (mul_le_mul
          (electronOperatorAmplification_apply_norm_le b _ V) (hA _)
          (norm_nonneg _) (by positivity)))
        ((norm_inner_le_norm _ _).trans (mul_le_mul
          (electronOperatorAmplification_apply_norm_le b _ V) (hA _)
          (norm_nonneg _) (by positivity)))
    _ = _ := by unfold electronSandwichDerivativeSize; dsimp [V]; ring

/-- A strong number-half-to-ambient ultraviolet estimate, uniform in the
upper interaction cutoff, proved from the actual full-space field form. -/
theorem transformedSmoothedAnnihilation_band_bound
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1)
    (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M) (u : NG) :
    ‖transformedSmoothedAnnihilation m hm hr hb hp A y b T S
      (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM) -
        physicalInverseNormCutoffSmearing c L hL) u‖ ≤
      (‖A‖ * (Real.sqrt (14 * unitBallVolume) * |c| / Real.sqrt L)) * r *
        (∑ j : Fin 3, electronSandwichDerivativeSize T S j) * ‖u‖ := by
  have hD : 0 ≤ ∑ j : Fin 3, electronSandwichDerivativeSize T S j :=
    Finset.sum_nonneg (fun j _ => electronSandwichDerivativeSize_nonneg T S j)
  apply norm_le_of_physicalNumberGraph_inner_bound _ (by positivity)
  intro v
  rw [transformedSmoothedAnnihilation_pairing]
  have he := congrArg (fun B : BoundedForm Spatial.Bosons.FreeFormDomain =>
    B (electronSobolevFreeFormInput b T v) (electronSobolevFreeFormInput b S u))
    (transformedAnnihilationForm_band m hm hr hb hp A y c L M hL hLM)
  change transformedAnnihilationForm m hm hr hb hp A y
    (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM) - physicalInverseNormCutoffSmearing c L hL)
    (electronSobolevFreeFormInput b T v) (electronSobolevFreeFormInput b S u) =
      (-Complex.I) * ∑ j : Fin 3, transformedMomentumForm m hm hr hb hp A y
        (inverseNormCutoffDivergenceField c L M hL j) j
        (electronSobolevFreeFormInput b T v) (electronSobolevFreeFormInput b S u) at he
  rw [he, norm_mul, norm_neg, Complex.norm_I, one_mul]
  calc
    _ ≤ ∑ j : Fin 3, ‖transformedMomentumForm m hm hr hb hp A y
        (inverseNormCutoffDivergenceField c L M hL j) j
        (electronSobolevFreeFormInput b T v) (electronSobolevFreeFormInput b S u)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, (‖A‖ * ‖inverseNormCutoffDivergenceField c L M hL j‖) * r *
        electronSandwichDerivativeSize T S j *
        ‖(show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from v).val‖ * ‖u‖ :=
      Finset.sum_le_sum (fun j _ => transformedSmoothedMomentumForm_bound m hm hr hb hp A y b T S _ j v u)
    _ ≤ ∑ j : Fin 3, (‖A‖ * (Real.sqrt (14 * unitBallVolume) * |c| / Real.sqrt L)) * r *
        electronSandwichDerivativeSize T S j *
        ‖(show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from v).val‖ * ‖u‖ := by
      apply Finset.sum_le_sum
      intro j _
      gcongr
      · exact electronSandwichDerivativeSize_nonneg T S j
      · exact inverseNormDivergenceField_norm_bound c L M hL j
    _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum]; ring

end Spatial.Analysis

import ExcitationUpperBound.Fiber.TransformedElectronFields

/-! The adjoint creation identity on the original full form domain. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis
open Spatial.Bosons
local notation "NG" => PhysicalNumberWeightedDomain
  (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2) (by norm_num)
variable (m : ∀ n, Spatial.Bosons.Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

theorem transformedTranslatedAnnihilation_creation_pairing
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (s t : NG) :
    ⟪transformedTranslatedAnnihilation m hm hr hb hp A y g s,
      (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from t).val⟫_ℂ =
    ⟪(show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from s).val,
      transformedTranslatedCreation m hm hr hb hp A y g t⟫_ℂ := by
  have h := congrArg star (transformedTranslatedField_pairing m hm hr hb hp A y g t s)
  simpa only [← starRingEnd_apply, inner_conj_symm] using h.symm

def transformedCreationForm (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) : BoundedForm Spatial.Bosons.FreeFormDomain :=
  Spatial.Operators.operatorBoundedForm
    (Spatial.Bosons.freeFormDomainInclusion.adjoint.comp
      ((transformedTranslatedCreation m hm hr hb hp A y g).comp freeFormNumberMap))

@[simp] theorem transformedCreationForm_apply (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (s t : Spatial.Bosons.FreeFormDomain) :
    transformedCreationForm m hm hr hb hp A y g s t =
      ⟪Spatial.Bosons.freeFormDomainInclusion s,
        transformedTranslatedCreation m hm hr hb hp A y g (freeFormNumberMap t)⟫_ℂ := by
  rw [transformedCreationForm, Spatial.Operators.operatorBoundedForm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rfl

def transformedCreationMomentumForm (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (j : Fin 3) : BoundedForm Spatial.Bosons.FreeFormDomain :=
  Spatial.Operators.operatorBoundedForm
    ((freeFormMomentumMap j).adjoint.comp
      ((transformedTranslatedCreation m hm hr hb hp A y g).comp freeFormNumberMap) -
    ((transformedTranslatedAnnihilation m hm hr hb hp A y g).comp freeFormNumberMap).adjoint.comp
      (freeFormMomentumMap j))

@[simp] theorem transformedCreationMomentumForm_apply (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (j : Fin 3) (s t : Spatial.Bosons.FreeFormDomain) :
    transformedCreationMomentumForm m hm hr hb hp A y g j s t =
      ⟪freeFormMomentumMap j s,
        transformedTranslatedCreation m hm hr hb hp A y g (freeFormNumberMap t)⟫_ℂ -
      ⟪transformedTranslatedAnnihilation m hm hr hb hp A y g (freeFormNumberMap s),
        freeFormMomentumMap j t⟫_ℂ := by
  rw [transformedCreationMomentumForm, Spatial.Operators.operatorBoundedForm_apply,
    sub_apply, inner_sub_right]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

theorem transformedCreationForm_conjugate (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (s t : Spatial.Bosons.FreeFormDomain) :
    transformedCreationForm m hm hr hb hp A y g s t =
      star (transformedAnnihilationForm m hm hr hb hp A y g t s) := by
  rw [transformedCreationForm_apply, transformedAnnihilationForm_apply]
  change _ = starRingEnd ℂ _
  rw [inner_conj_symm]
  rw [← freeFormNumberMap_ambient s, ← freeFormNumberMap_ambient t]
  exact (transformedTranslatedAnnihilation_creation_pairing m hm hr hb hp A y g
    (freeFormNumberMap s) (freeFormNumberMap t)).symm

theorem transformedCreationMomentumForm_conjugate (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (j : Fin 3) (s t : Spatial.Bosons.FreeFormDomain) :
    transformedCreationMomentumForm m hm hr hb hp A y g j s t =
      -star (transformedMomentumForm m hm hr hb hp A y g j t s) := by
  rw [transformedCreationMomentumForm_apply, transformedMomentumForm_apply, star_sub]
  simp only [← starRingEnd_apply, inner_conj_symm]
  ring

theorem transformedCreationForm_band (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M) :
    transformedCreationForm m hm hr hb hp A y
      (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM) - physicalInverseNormCutoffSmearing c L hL) =
    (-Complex.I) • ∑ j : Fin 3, transformedCreationMomentumForm m hm hr hb hp A y
      (inverseNormCutoffDivergenceField c L M hL j) j := by
  ext s t
  rw [transformedCreationForm_conjugate,
    transformedAnnihilationForm_band m hm hr hb hp A y c L M hL hLM]
  simp only [smul_apply, sum_apply, smul_eq_mul, star_mul, star_neg, Complex.star_def,
    Complex.conj_I, neg_neg, map_sum, transformedCreationMomentumForm_conjugate,
    Finset.sum_neg_distrib]
  ring

end Spatial.Analysis

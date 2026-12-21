import ExcitationUpperBound.Fiber.TransformedFieldSandwich
import ExcitationUpperBound.Fiber.TransformedCreationSandwich

/-! The genuine field sandwich and its norm limit as the ultraviolet
cutoff tends to infinity. No singular smearing is asserted to lie in L². -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace BigOperators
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

theorem transformedTranslatedAnnihilation_sub (g h : Spatial.Bosons.OneBoson) :
    transformedTranslatedAnnihilation m hm hr hb hp A y (g-h) =
      transformedTranslatedAnnihilation m hm hr hb hp A y g -
        transformedTranslatedAnnihilation m hm hr hb hp A y h := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [configurationWeightedFullAnnihilation_ae m hm hr hb hp
      (transformedTranslatedSmearing A y (g-h))
      (transformedTranslatedSmearing_continuous A y (g-h)).aestronglyMeasurable
      (transformedTranslatedSmearing_bound A y (g-h)) u,
    configurationWeightedFullAnnihilation_ae m hm hr hb hp
      (transformedTranslatedSmearing A y g)
      (transformedTranslatedSmearing_continuous A y g).aestronglyMeasurable
      (transformedTranslatedSmearing_bound A y g) u,
    configurationWeightedFullAnnihilation_ae m hm hr hb hp
      (transformedTranslatedSmearing A y h)
      (transformedTranslatedSmearing_continuous A y h).aestronglyMeasurable
      (transformedTranslatedSmearing_bound A y h) u,
    Lp.coeFn_sub (transformedTranslatedAnnihilation m hm hr hb hp A y g u)
      (transformedTranslatedAnnihilation m hm hr hb hp A y h u)] with x hgh hg hh hs
  change transformedTranslatedAnnihilation m hm hr hb hp A y (g-h) u x = _ at hgh
  change transformedTranslatedAnnihilation m hm hr hb hp A y g u x = _ at hg
  change transformedTranslatedAnnihilation m hm hr hb hp A y h u x = _ at hh
  change transformedTranslatedAnnihilation m hm hr hb hp A y (g-h) u x =
    (transformedTranslatedAnnihilation m hm hr hb hp A y g u -
      transformedTranslatedAnnihilation m hm hr hb hp A y h u) x
  simp only [Pi.sub_apply] at hs
  rw [hgh, hs, hg, hh]
  simp only [transformedTranslatedSmearing, map_sub]
  have hmap : configurationWeightedAnnihilationHalfMap m hm hr hb hp
      (A (lpTranslation 2 (x+y) g) - A (lpTranslation 2 (x+y) h)) =
    configurationWeightedAnnihilationHalfMap m hm hr hb hp (A (lpTranslation 2 (x+y) g)) -
      configurationWeightedAnnihilationHalfMap m hm hr hb hp (A (lpTranslation 2 (x+y) h)) :=
    (configurationAnnihilationParameterLinear m hm hb hp hr).map_sub
      (A (lpTranslation 2 (x+y) g)) (A (lpTranslation 2 (x+y) h))
  rw [hmap, sub_apply]

theorem transformedTranslatedCreation_sub (g h : Spatial.Bosons.OneBoson) :
    transformedTranslatedCreation m hm hr hb hp A y (g-h) =
      transformedTranslatedCreation m hm hr hb hp A y g -
        transformedTranslatedCreation m hm hr hb hp A y h := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [configurationWeightedFullCreation_ae m hm hr hb hp
      (transformedTranslatedSmearing A y (g-h))
      (transformedTranslatedSmearing_continuous A y (g-h)).aestronglyMeasurable
      (transformedTranslatedSmearing_bound A y (g-h)) u,
    configurationWeightedFullCreation_ae m hm hr hb hp
      (transformedTranslatedSmearing A y g)
      (transformedTranslatedSmearing_continuous A y g).aestronglyMeasurable
      (transformedTranslatedSmearing_bound A y g) u,
    configurationWeightedFullCreation_ae m hm hr hb hp
      (transformedTranslatedSmearing A y h)
      (transformedTranslatedSmearing_continuous A y h).aestronglyMeasurable
      (transformedTranslatedSmearing_bound A y h) u,
    Lp.coeFn_sub (transformedTranslatedCreation m hm hr hb hp A y g u)
      (transformedTranslatedCreation m hm hr hb hp A y h u)] with x hgh hg hh hs
  change transformedTranslatedCreation m hm hr hb hp A y (g-h) u x = _ at hgh
  change transformedTranslatedCreation m hm hr hb hp A y g u x = _ at hg
  change transformedTranslatedCreation m hm hr hb hp A y h u x = _ at hh
  change transformedTranslatedCreation m hm hr hb hp A y (g-h) u x =
    (transformedTranslatedCreation m hm hr hb hp A y g u -
      transformedTranslatedCreation m hm hr hb hp A y h u) x
  simp only [Pi.sub_apply] at hs
  rw [hgh, hs, hg, hh]
  simp only [transformedTranslatedSmearing, map_sub]
  have hmap : configurationWeightedCreationHalfMap m hm hr hb hp
      (A (lpTranslation 2 (x+y) g) - A (lpTranslation 2 (x+y) h)) =
    configurationWeightedCreationHalfMap m hm hr hb hp (A (lpTranslation 2 (x+y) g)) -
      configurationWeightedCreationHalfMap m hm hr hb hp (A (lpTranslation 2 (x+y) h)) :=
    (configurationWeightedCreationParameterMap m hm hb hp hr).map_sub
      (A (lpTranslation 2 (x+y) g)) (A (lpTranslation 2 (x+y) h))
  rw [hmap, sub_apply]

def transformedSmoothedField (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (g : Spatial.Bosons.OneBoson) :
    NG →L[ℂ] Spatial.Bosons.ElectronPhononSpace :=
  transformedSmoothedAnnihilation m hm hr hb hp A y b T S g +
    transformedSmoothedCreation m hm hr hb hp A y b T S g

def fieldSandwichUltravioletConstant
    (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (r c : ℝ)
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) : ℝ :=
  2 * Real.sqrt (14 * unitBallVolume) * |c| * ‖A‖ * r *
    ∑ j : Fin 3, electronSandwichDerivativeSize T S j

include hr in
theorem fieldSandwichUltravioletConstant_nonneg
    (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (c : ℝ) :
    0 ≤ fieldSandwichUltravioletConstant T S r c A := by
  have hD : 0 ≤ ∑ j : Fin 3, electronSandwichDerivativeSize T S j :=
    Finset.sum_nonneg (fun j _ => electronSandwichDerivativeSize_nonneg T S j)
  unfold fieldSandwichUltravioletConstant
  positivity

theorem transformedSmoothedField_band_norm
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1)
    (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M) :
    ‖transformedSmoothedField m hm hr hb hp A y b T S
      (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM) -
        physicalInverseNormCutoffSmearing c L hL)‖ ≤
      fieldSandwichUltravioletConstant T S r c A / Real.sqrt L := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg (fieldSandwichUltravioletConstant_nonneg hr A T S c) (Real.sqrt_nonneg _))
  intro u
  calc
    _ ≤ ‖transformedSmoothedAnnihilation m hm hr hb hp A y b T S
        (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM) - physicalInverseNormCutoffSmearing c L hL) u‖ +
      ‖transformedSmoothedCreation m hm hr hb hp A y b T S
        (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM) - physicalInverseNormCutoffSmearing c L hL) u‖ :=
      norm_add_le _ _
    _ ≤ ((‖A‖ * (Real.sqrt (14 * unitBallVolume) * |c| / Real.sqrt L)) * r *
        (∑ j : Fin 3, electronSandwichDerivativeSize T S j) * ‖u‖) +
      ((‖A‖ * (Real.sqrt (14 * unitBallVolume) * |c| / Real.sqrt L)) * r *
        (∑ j : Fin 3, electronSandwichDerivativeSize T S j) * ‖u‖) :=
      add_le_add
        (transformedSmoothedAnnihilation_band_bound m hm hr hb hp A y b T S c L M hL hLM u)
        (transformedSmoothedCreation_band_bound m hm hr hb hp A y b T S c L M hL hLM u)
    _ = _ := by unfold fieldSandwichUltravioletConstant; ring

end Spatial.Analysis

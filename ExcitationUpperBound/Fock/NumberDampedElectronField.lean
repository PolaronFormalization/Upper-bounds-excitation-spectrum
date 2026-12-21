import ExcitationUpperBound.Fock.Number.NumberDampedField
import ExcitationUpperBound.Fock.UnitConfigurationCreation
import ExcitationUpperBound.Fiber.TransformedElectronFields

/-! Pointwise ordinary fields and their damping preimages on the actual
electron--phonon L² carrier. -/

noncomputable section

namespace Spatial.Analysis

open MeasureTheory Bosons

private theorem unitWeight_nonneg : (0 : ℝ) ≤ 1 := zero_le_one
private theorem half_nonneg : (0 : ℝ) ≤ 1/2 := by norm_num

variable (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (g f : Spatial.Bosons.OneBoson)

/-- The actual translated ordinary annihilation applied to an electron product. -/
def electronAnnihilationProduct (Γ : PhononNumberFormGraph) : Spatial.Bosons.ElectronPhononSpace :=
  transformedTranslatedAnnihilation unitConfigurationWeight unitConfigurationWeight_measurable
    unitWeight_nonneg unitConfigurationWeight_bound unitConfigurationWeight_permutation A y g
      (weightedSimpleTensor volume Spatial.Bosons.Sector (1/2) half_nonneg f Γ)

/-- The actual translated ordinary creation applied to an electron product. -/
def electronCreationProduct (Γ : PhononNumberFormGraph) : Spatial.Bosons.ElectronPhononSpace :=
  transformedTranslatedCreation unitConfigurationWeight unitConfigurationWeight_measurable
    unitWeight_nonneg unitConfigurationWeight_bound unitConfigurationWeight_permutation A y g
      (weightedSimpleTensor volume Spatial.Bosons.Sector (1/2) half_nonneg f Γ)

theorem electronAnnihilationProduct_ae (Γ : PhononNumberFormGraph) :
    electronAnnihilationProduct A y g f Γ =ᵐ[volume] fun x =>
      f x • ordinaryAnnihilationHalfMap (transformedTranslatedSmearing A y g x) Γ := by
  have h := configurationWeightedFullAnnihilation_product_ae
    unitConfigurationWeight unitConfigurationWeight_measurable unitWeight_nonneg
    unitConfigurationWeight_bound unitConfigurationWeight_permutation
    (transformedTranslatedSmearing A y g) (transformedTranslatedSmearing_continuous A y g).aestronglyMeasurable
    (transformedTranslatedSmearing_bound A y g) f Γ
  exact h.mono (fun x hx => hx.trans (by
    simpa only using congrArg (fun v : Spatial.Bosons.BosonicFockSpace => f x • v)
      (unitConfigurationAnnihilationHalfMap_eq (transformedTranslatedSmearing A y g x) Γ)))

theorem electronCreationProduct_ae (Γ : PhononNumberFormGraph) :
    electronCreationProduct A y g f Γ =ᵐ[volume] fun x =>
      f x • ordinaryCreationHalfMap (transformedTranslatedSmearing A y g x) Γ := by
  filter_upwards [configurationWeightedFullCreation_ae
    unitConfigurationWeight unitConfigurationWeight_measurable unitWeight_nonneg
    unitConfigurationWeight_bound unitConfigurationWeight_permutation
    (transformedTranslatedSmearing A y g) (transformedTranslatedSmearing_continuous A y g).aestronglyMeasurable
    (transformedTranslatedSmearing_bound A y g) (numberGraphProductInput f Γ),
    numberGraphProductInput_fiber_ae f Γ] with x hx hΓ
  change electronCreationProduct A y g f Γ x = _ at hx
  rw [hx, hΓ, map_smul, unitConfigurationCreationHalfMap_apply]

theorem electronFieldProduct_ae (Γ : PhononNumberFormGraph) :
    electronAnnihilationProduct A y g f Γ + electronCreationProduct A y g f Γ =ᵐ[volume]
      fun x => f x • ordinaryFieldHalfMap (transformedTranslatedSmearing A y g x) Γ := by
  filter_upwards [Lp.coeFn_add (electronAnnihilationProduct A y g f Γ) (electronCreationProduct A y g f Γ),
    electronAnnihilationProduct_ae A y g f Γ, electronCreationProduct_ae A y g f Γ] with x ha hA hC
  rw [ha, Pi.add_apply, hA, hC, ordinaryFieldHalfMap_eq_sum, smul_add]

/-- The actual L² section whose number damping is the field insertion. -/
def numberDampedElectronFieldPreimage (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (z : Spatial.Bosons.BosonicFockSpace) : Spatial.Bosons.ElectronPhononSpace :=
  (r : ℂ) • electronAnnihilationProduct A y g f (numberDampingHalfMap r hr0 hr1 z) +
    ((r⁻¹ : ℝ) : ℂ) • electronCreationProduct A y g f (numberDampingHalfMap r hr0 hr1 z)

theorem numberDampedElectronFieldPreimage_ae (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (z : Spatial.Bosons.BosonicFockSpace) :
    numberDampedElectronFieldPreimage A y g f r hr0 hr1 z =ᵐ[volume] fun x =>
      f x • numberDampedFieldPreimage r hr0 hr1 (transformedTranslatedSmearing A y g x) z := by
  let X := numberDampingHalfMap r hr0 hr1 z
  filter_upwards [Lp.coeFn_add ((r : ℂ) • electronAnnihilationProduct A y g f X)
      (((r⁻¹ : ℝ) : ℂ) • electronCreationProduct A y g f X),
    Lp.coeFn_smul (r : ℂ) (electronAnnihilationProduct A y g f X),
    Lp.coeFn_smul ((r⁻¹ : ℝ) : ℂ) (electronCreationProduct A y g f X),
    electronAnnihilationProduct_ae A y g f X, electronCreationProduct_ae A y g f X]
    with x ha hs ht hA hC
  change ( (r : ℂ) • electronAnnihilationProduct A y g f X +
    ((r⁻¹ : ℝ) : ℂ) • electronCreationProduct A y g f X) x = _
  rw [ha, Pi.add_apply, hs, ht, Pi.smul_apply, Pi.smul_apply, hA, hC]
  simp only [numberDampedFieldPreimage, smul_add, smul_smul, X]
  congr 1 <;> congr 1 <;> ring

/-- Damping of the explicit L² preimage is exactly the original sum of
creation and annihilation, including every sector and vacuum contribution. -/
theorem numberDampedElectronFieldPreimage_identity (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (z : Spatial.Bosons.BosonicFockSpace) (Γ : PhononNumberFormGraph)
    (hΓ : numberDomainEmbedding (1/2) (by norm_num) Γ =
      numberDamping (r*r) (by rw [abs_mul, abs_of_pos hr0]; nlinarith) z) :
    (numberDamping r (by rw [abs_of_pos hr0]; exact hr1.le)).compLpL 2 volume
      (numberDampedElectronFieldPreimage A y g f r hr0.le hr1 z) =
        electronAnnihilationProduct A y g f Γ + electronCreationProduct A y g f Γ := by
  apply Lp.ext
  filter_upwards [(numberDamping r (by rw [abs_of_pos hr0]; exact hr1.le)).coeFn_compLpL
    (numberDampedElectronFieldPreimage A y g f r hr0.le hr1 z),
    numberDampedElectronFieldPreimage_ae A y g f r hr0.le hr1 z,
    electronFieldProduct_ae A y g f Γ] with x hd hp hf
  rw [hd, hp, map_smul, numberDampedFieldPreimage_identity r hr0 hr1 _ z Γ hΓ, hf]

end Spatial.Analysis

import ExcitationUpperBound.Fock.Number.NumberWeightedFieldMaps
import ExcitationUpperBound.Fiber.TransformedElectronFields

/-!
# Number-weighted electron sections of the cutoff field

The section is the actual pointwise vector ψ(x) Φ(A T_(x+y) g) Γ.
It belongs to the original Bochner L² space over the complete number
graph, and depends linearly and continuously on Γ.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Spatial.Analysis

open MeasureTheory Filter Bosons

variable (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
  (y : Spatial.EuclideanSpace3) (g f : Spatial.Bosons.OneBoson)

private theorem numberWeightedElectronField_pointwise_bound
    (u : PhononNumberGraph) (x : Spatial.EuclideanSpace3) :
    ‖f x • numberFieldGraphMap (transformedTranslatedSmearing A y g x) u‖ ≤
      ((2 * Real.sqrt 2) * ‖A‖ * ‖g‖ * ‖u‖) * ‖f x‖ := by
  have hs : ‖transformedTranslatedSmearing A y g x‖ ≤ ‖A‖ * ‖g‖ := by
    simpa only [transformedTranslatedSmearing, LinearIsometry.norm_map] using
      A.le_opNorm (lpTranslation 2 (x + y) g)
  rw [norm_smul]
  calc
    _ ≤ ‖f x‖ * ((2 * Real.sqrt 2) *
        ‖transformedTranslatedSmearing A y g x‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left (numberFieldGraphMap_apply_norm_le _ u) (norm_nonneg _)
    _ ≤ ‖f x‖ * ((2 * Real.sqrt 2) * (‖A‖ * ‖g‖) * ‖u‖) := by gcongr
    _ = _ := by ring

theorem numberWeightedElectronField_memLp
    (u : PhononNumberGraph) :
    MemLp (fun x => f x •
      numberFieldGraphMap (transformedTranslatedSmearing A y g x) u) 2 volume := by
  have hp : Continuous (fun x : Spatial.EuclideanSpace3 =>
      (transformedTranslatedSmearing A y g x, u)) :=
    (transformedTranslatedSmearing_continuous A y g).prodMk continuous_const
  have hc := numberFieldGraphMap_joint_continuous.comp hp
  dsimp only [Function.comp_def] at hc
  apply (Lp.memLp f).of_le_mul
    ((Lp.aestronglyMeasurable f).smul hc.aestronglyMeasurable)
  exact Eventually.of_forall (numberWeightedElectronField_pointwise_bound A y g f u)

def numberWeightedElectronFieldValue
    (u : PhononNumberGraph) :
    Lp (PhononNumberFormGraph) 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (numberWeightedElectronField_memLp A y g f u).toLp (fun x =>
    f x • numberFieldGraphMap (transformedTranslatedSmearing A y g x) u)

theorem numberWeightedElectronFieldValue_ae
    (u : PhononNumberGraph) :
    numberWeightedElectronFieldValue A y g f u =ᵐ[volume] fun x =>
      f x • numberFieldGraphMap (transformedTranslatedSmearing A y g x) u :=
  MemLp.coeFn_toLp _

theorem numberWeightedElectronFieldValue_norm_le
    (u : PhononNumberGraph) :
    ‖numberWeightedElectronFieldValue A y g f u‖ ≤
      ((2 * Real.sqrt 2) * ‖A‖ * ‖g‖ * ‖f‖) * ‖u‖ := by
  have h : ‖numberWeightedElectronFieldValue A y g f u‖ ≤
      ((2 * Real.sqrt 2) * ‖A‖ * ‖g‖ * ‖u‖) * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [numberWeightedElectronFieldValue_ae A y g f u] with x hx
    rw [hx]
    exact numberWeightedElectronField_pointwise_bound A y g f u x
  convert h using 1; ring

private def numberWeightedElectronFieldLinear :
    PhononNumberGraph →ₗ[ℂ]
      Lp (PhononNumberFormGraph) 2 (volume : Measure Spatial.EuclideanSpace3) where
  toFun := numberWeightedElectronFieldValue A y g f
  map_add' u v := by
    apply Lp.ext
    filter_upwards [numberWeightedElectronFieldValue_ae A y g f (u + v),
      numberWeightedElectronFieldValue_ae A y g f u,
      numberWeightedElectronFieldValue_ae A y g f v,
      Lp.coeFn_add (numberWeightedElectronFieldValue A y g f u)
        (numberWeightedElectronFieldValue A y g f v)] with x hs hu hv ha
    rw [hs, ha, Pi.add_apply, hu, hv, map_add, smul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [numberWeightedElectronFieldValue_ae A y g f (c • u),
      numberWeightedElectronFieldValue_ae A y g f u,
      Lp.coeFn_smul c (numberWeightedElectronFieldValue A y g f u)] with x hs hu ha
    simp only [RingHom.id_apply]
    rw [hs, ha, Pi.smul_apply, hu, map_smul]
    exact smul_comm _ _ _

/-- The concrete field section as a continuous linear map in the Fock input. -/
def numberWeightedElectronField :
    PhononNumberGraph →L[ℂ]
      Lp (PhononNumberFormGraph) 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (numberWeightedElectronFieldLinear A y g f).mkContinuous
    ((2 * Real.sqrt 2) * ‖A‖ * ‖g‖ * ‖f‖)
    (numberWeightedElectronFieldValue_norm_le A y g f)

theorem numberWeightedElectronField_ae
    (u : PhononNumberGraph) :
    numberWeightedElectronField A y g f u =ᵐ[volume] fun x =>
      f x • numberFieldGraphMap (transformedTranslatedSmearing A y g x) u :=
  numberWeightedElectronFieldValue_ae A y g f u

theorem numberWeightedElectronField_ambient_ae
    (u : PhononNumberGraph) :
    (numberDomainEmbedding (1 / 2) (by norm_num)).compLpL 2 volume
      (numberWeightedElectronField A y g f u) =ᵐ[volume] fun x =>
        f x • ordinaryFieldHalfMap (transformedTranslatedSmearing A y g x)
          (numberGraphToFormGraph u) := by
  filter_upwards [(numberDomainEmbedding (1 / 2) (by norm_num)).coeFn_compLpL
      (numberWeightedElectronField A y g f u),
    numberWeightedElectronField_ae A y g f u] with x hm hf
  rw [hm, hf, map_smul, numberFieldGraphMap_ambient]

end Spatial.Analysis

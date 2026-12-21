import ExcitationUpperBound.Analysis.Translation.SpatialAffineMeasure
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! Actual orthogonal and affine reflections on E3. The offset convention is
⟪n,x⟫=b; the positive half-space is ⟪n,x⟫>b. This module is pure geometry
and volume, without an H¹ transport or odd-extension assertion. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- Mathlib's actual reflection across the orthogonal complement of the normal. -/
def normalReflection (n : Spatial.EuclideanSpace3) :
    Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3 :=
  (ℝ ∙ n)ᗮ.reflection

/-- The actual affine isometry obtained by conjugating the orthogonal reflection
with translation to the point b n. -/
def halfSpaceReflection (n : Spatial.EuclideanSpace3) (b : ℝ) :
    Spatial.EuclideanSpace3 ≃ᵃⁱ[ℝ] Spatial.EuclideanSpace3 :=
  ((AffineIsometryEquiv.vaddConst ℝ (b • n)).symm.trans
    (normalReflection n).toAffineIsometryEquiv).trans
      (AffineIsometryEquiv.vaddConst ℝ (b • n))

def affineReflectionPlane (n : Spatial.EuclideanSpace3) (b : ℝ) : Set Spatial.EuclideanSpace3 :=
  {x | ⟪n, x⟫_ℝ = b}

def affinePositiveHalfSpace (n : Spatial.EuclideanSpace3) (b : ℝ) : Set Spatial.EuclideanSpace3 :=
  {x | b < ⟪n, x⟫_ℝ}

def affineNegativeHalfSpace (n : Spatial.EuclideanSpace3) (b : ℝ) : Set Spatial.EuclideanSpace3 :=
  {x | ⟪n, x⟫_ℝ < b}

lemma halfSpaceReflection_apply (n x : Spatial.EuclideanSpace3) (b : ℝ) :
    halfSpaceReflection n b x = normalReflection n (x - b • n) + b • n := rfl

lemma normalReflection_apply (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (x : Spatial.EuclideanSpace3) :
    normalReflection n x = x - (2 * ⟪n, x⟫_ℝ) • n := by
  rw [normalReflection, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [hn, one_pow, div_one, two_smul, neg_sub]
  module

lemma halfSpaceReflection_apply_of_unit (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (b : ℝ) (x : Spatial.EuclideanSpace3) :
    halfSpaceReflection n b x = x - (2 * (⟪n, x⟫_ℝ - b)) • n := by
  rw [halfSpaceReflection_apply, normalReflection_apply n hn, inner_sub_right,
    inner_smul_right, real_inner_self_eq_norm_sq, hn]
  simp only [one_pow, mul_one]
  module

lemma halfSpaceReflection_normalCoordinate (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (b : ℝ) (x : Spatial.EuclideanSpace3) :
    ⟪n, halfSpaceReflection n b x⟫_ℝ = 2 * b - ⟪n, x⟫_ℝ := by
  rw [halfSpaceReflection_apply_of_unit n hn, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, hn]
  ring

lemma halfSpaceReflection_involutive (n : Spatial.EuclideanSpace3) (b : ℝ) :
    Function.Involutive (halfSpaceReflection n b) := by
  intro x
  rw [halfSpaceReflection_apply, halfSpaceReflection_apply]
  simp only [add_sub_cancel_right]
  rw [normalReflection, Submodule.reflection_reflection]
  exact sub_add_cancel _ _

lemma halfSpaceReflection_fixed_iff (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (b : ℝ) (x : Spatial.EuclideanSpace3) :
    halfSpaceReflection n b x = x ↔ x ∈ affineReflectionPlane n b := by
  constructor
  · intro hx
    have he := halfSpaceReflection_normalCoordinate n hn b x
    rw [hx] at he
    change ⟪n, x⟫_ℝ = b
    linarith
  · intro hx
    change ⟪n, x⟫_ℝ = b at hx
    rw [halfSpaceReflection_apply_of_unit n hn, hx, sub_self, mul_zero, zero_smul, sub_zero]

lemma halfSpaceReflection_mem_positive_iff (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (b : ℝ) (x : Spatial.EuclideanSpace3) :
    halfSpaceReflection n b x ∈ affinePositiveHalfSpace n b ↔ x ∈ affineNegativeHalfSpace n b := by
  change b < ⟪n, halfSpaceReflection n b x⟫_ℝ ↔ ⟪n, x⟫_ℝ < b
  rw [halfSpaceReflection_normalCoordinate n hn]
  constructor <;> intro h <;> linarith

lemma halfSpaceReflection_mem_negative_iff (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (b : ℝ) (x : Spatial.EuclideanSpace3) :
    halfSpaceReflection n b x ∈ affineNegativeHalfSpace n b ↔ x ∈ affinePositiveHalfSpace n b := by
  change ⟪n, halfSpaceReflection n b x⟫_ℝ < b ↔ b < ⟪n, x⟫_ℝ
  rw [halfSpaceReflection_normalCoordinate n hn]
  constructor <;> intro h <;> linarith

lemma halfSpaceReflection_image_positive (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (b : ℝ) :
    halfSpaceReflection n b '' affinePositiveHalfSpace n b = affineNegativeHalfSpace n b := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (halfSpaceReflection_mem_negative_iff n hn b y).mpr hy
  · intro hx
    exact ⟨halfSpaceReflection n b x, (halfSpaceReflection_mem_positive_iff n hn b x).mpr hx,
      halfSpaceReflection_involutive n b x⟩

lemma measurePreserving_halfSpaceReflection (n : Spatial.EuclideanSpace3) (b : ℝ) :
    MeasurePreserving (halfSpaceReflection n b) (volume : Measure Spatial.EuclideanSpace3) volume := by
  have hp := (measurePreserving_add_right (volume : Measure Spatial.EuclideanSpace3) (b • n)).comp
    ((measurePreserving_spatialOrthogonal (normalReflection n)).comp
      (measurePreserving_spatialTranslation (b • n)))
  convert hp using 1
  funext x
  rfl

lemma isClosed_affineReflectionPlane (n : Spatial.EuclideanSpace3) (b : ℝ) :
    IsClosed (affineReflectionPlane n b) :=
  isClosed_eq ((innerSL ℝ n).continuous) continuous_const

lemma isOpen_affinePositiveHalfSpace (n : Spatial.EuclideanSpace3) (b : ℝ) :
    IsOpen (affinePositiveHalfSpace n b) :=
  isOpen_lt continuous_const ((innerSL ℝ n).continuous)

lemma isOpen_affineNegativeHalfSpace (n : Spatial.EuclideanSpace3) (b : ℝ) :
    IsOpen (affineNegativeHalfSpace n b) :=
  isOpen_lt ((innerSL ℝ n).continuous) continuous_const

/-- The actual boundary plane is null, proved from a proper coordinate kernel. -/
lemma volume_affineReflectionPlane (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (b : ℝ) :
    (volume : Measure Spatial.EuclideanSpace3) (affineReflectionPlane n b) = 0 := by
  let T : Spatial.EuclideanSpace3 →L[ℝ] ℝ := innerSL ℝ n
  have hproper : T.toLinearMap.ker ≠ ⊤ := by
    intro htop
    have hv : n ∈ T.toLinearMap.ker := by rw [htop]; trivial
    have he := LinearMap.mem_ker.mp hv
    have hz : (1 : ℝ) = 0 := by simpa [T, real_inner_self_eq_norm_sq, hn] using he
    exact one_ne_zero hz
  have hnull := MeasureTheory.Measure.addHaar_submodule
    (volume : Measure Spatial.EuclideanSpace3) T.toLinearMap.ker hproper
  have he : affineReflectionPlane n b =
      (fun x : Spatial.EuclideanSpace3 => x - b • n) ⁻¹' (T.toLinearMap.ker : Set _) := by
    ext x
    change ⟪n, x⟫_ℝ = b ↔ ⟪n, x - b • n⟫_ℝ = 0
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
    simp only [one_pow, mul_one, sub_eq_zero]
  rw [he, (measurePreserving_spatialTranslation (b • n)).measure_preimage
    T.isClosed_ker.measurableSet.nullMeasurableSet]
  exact hnull

end Spatial.Analysis

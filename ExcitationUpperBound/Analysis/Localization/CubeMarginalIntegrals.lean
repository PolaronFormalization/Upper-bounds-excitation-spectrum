import ExcitationUpperBound.Analysis.Localization.CubeCoordinatePoincare
import ExcitationUpperBound.Analysis.ProductHilbertInterfaces
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! Exact coordinate transport for the cube marginals in `lem:v4-local-rellich`.
All restricted measures below are actual Lebesgue restrictions, and the spatial
carrier remains E3. The arbitrary-coordinate split is the common measure
interface for the three line-energy marginals; this module does not yet assert
their mixed `C × C` evaluations or the integrated cube Poincaré bound. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Spatial.Analysis

/-- Split the selected real coordinate from the other two coordinates of actual E3. -/
def euclideanCoordinateSplit (j : Fin 3) :
    Spatial.EuclideanSpace3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j)

@[simp] lemma euclideanCoordinateSplit_symm_selected (j : Fin 3) (r : ℝ) (v : Fin 2 → ℝ) :
    (euclideanCoordinateSplit j).symm (r, v) j = r := by
  change Fin.insertNth (α := fun _ : Fin 3 => ℝ) j r v j = r
  exact Fin.insertNth_apply_same (α := fun _ : Fin 3 => ℝ) j r v

@[simp] lemma euclideanCoordinateSplit_symm_complement (j : Fin 3) (r : ℝ)
    (v : Fin 2 → ℝ) (k : Fin 2) :
    (euclideanCoordinateSplit j).symm (r, v) (j.succAbove k) = v k := by
  change Fin.insertNth (α := fun _ : Fin 3 => ℝ) j r v (j.succAbove k) = v k
  exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 => ℝ) j r v k

lemma toLp_preimage_coordinateCube (a b : ℝ) :
    (WithLp.toLp 2 : (Fin 3 → ℝ) → Spatial.EuclideanSpace3) ⁻¹' coordinateCube a b =
      Set.univ.pi (fun _ : Fin 3 => Icc a b) := by
  ext x
  change (∀ j : Fin 3, x j ∈ Icc a b) ↔ x ∈ Set.univ.pi (fun _ : Fin 3 => Icc a b)
  simp only [mem_pi, mem_univ, forall_const]

/-- The canonical PiLp volume transport restricted to the literal coordinate cube. -/
lemma measurePreserving_toLp_coordinateCube (a b : ℝ) :
    MeasurePreserving (WithLp.toLp 2 : (Fin 3 → ℝ) → Spatial.EuclideanSpace3)
      (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ).restrict (Icc a b)))
      ((volume : Measure Spatial.EuclideanSpace3).restrict (coordinateCube a b)) := by
  have hp := (PiLp.volume_preserving_toLp (Fin 3)).restrict_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding (coordinateCube a b)
  rw [toLp_preimage_coordinateCube, volume_pi, Measure.restrict_pi_pi] at hp
  exact hp

/-- Reconstructing a selected coordinate and its complement preserves the exact
cube-restricted spatial volume, with each scalar coordinate restricted to `[a,b]`. -/
lemma measurePreserving_coordinateCube_reconstruction (a b : ℝ) (j : Fin 3) :
    MeasurePreserving (euclideanCoordinateSplit j).symm
      (((volume : Measure ℝ).restrict (Icc a b)).prod
        (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ).restrict (Icc a b))))
      ((volume : Measure Spatial.EuclideanSpace3).restrict (coordinateCube a b)) := by
  let ν : Measure ℝ := volume.restrict (Icc a b)
  letI : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have hs := MeasurePreserving.symm
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => ν) j)
  convert (measurePreserving_toLp_coordinateCube a b).comp hs using 1
  funext p
  rfl

/-- Integrability transports to the selected-coordinate product without adding
an analytic assumption or replacing any spatial class. -/
theorem integrable_coordinateCube_split_iff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : ℝ) (j : Fin 3) (G : Spatial.EuclideanSpace3 → F) :
    Integrable (fun p : ℝ × (Fin 2 → ℝ) => G ((euclideanCoordinateSplit j).symm p))
      (((volume : Measure ℝ).restrict (Icc a b)).prod
        (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ).restrict (Icc a b)))) ↔
      IntegrableOn G (coordinateCube a b) volume :=
  (measurePreserving_coordinateCube_reconstruction a b j).integrable_comp_emb
    (euclideanCoordinateSplit j).symm.measurableEmbedding

/-- Fubini with any selected coordinate first, on the actual spatial cube. -/
theorem integral_coordinateCube_split
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : ℝ) (j : Fin 3) (G : Spatial.EuclideanSpace3 → F)
    (hG : IntegrableOn G (coordinateCube a b) volume) :
    (∫ x in coordinateCube a b, G x) =
      ∫ r in Icc a b, ∫ v : Fin 2 → ℝ,
        G ((euclideanCoordinateSplit j).symm (r, v))
          ∂Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ).restrict (Icc a b)) := by
  let ν : Measure ℝ := volume.restrict (Icc a b)
  letI : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have hp := measurePreserving_coordinateCube_reconstruction a b j
  have hi := (integrable_coordinateCube_split_iff a b j G).mpr hG
  calc
    (∫ x in coordinateCube a b, G x) =
        ∫ p : ℝ × (Fin 2 → ℝ), G ((euclideanCoordinateSplit j).symm p)
          ∂ν.prod (Measure.pi (fun _ : Fin 2 => ν)) :=
      (hp.integral_comp (euclideanCoordinateSplit j).symm.measurableEmbedding G).symm
    _ = _ := integral_prod _ hi

end Spatial.Analysis

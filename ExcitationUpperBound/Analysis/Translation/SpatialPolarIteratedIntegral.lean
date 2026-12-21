import ExcitationUpperBound.Analysis.Translation.SpatialPolarIntegration
import ExcitationUpperBound.Analysis.EuclideanTripleCoordinates
import Mathlib.MeasureTheory.Integral.Prod

/-! The ordinary iterated `(r,u,θ)` integrals in `lem:v5-lib-polar`.
The sole coordinate transport is the standard `PiLp` volume equivalence
followed by finite-coordinate product equivalences. No new spatial measure
or carrier is introduced. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace Spatial.Analysis

/-- The chart domain becomes exactly the product of the three source intervals. -/
lemma spatialPolarTuple_preimage_domain :
    euclideanTripleEquiv ⁻¹' spatialPolarDomain =
      Ioi (0 : ℝ) ×ˢ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
  ext t
  change (0 < t.1 ∧ -1 < t.2.1 ∧ t.2.1 < 1 ∧ -Real.pi < t.2.2 ∧ t.2.2 < Real.pi) ↔
    (0 < t.1 ∧ ((-1 < t.2.1 ∧ t.2.1 < 1) ∧ (-Real.pi < t.2.2 ∧ t.2.2 < Real.pi)))
  simp only [and_assoc]

private lemma spatialPolarTuple_restrict_volume :
    (volume : Measure (ℝ × (ℝ × ℝ))).restrict
      (euclideanTripleEquiv ⁻¹' spatialPolarDomain) =
      ((volume : Measure ℝ).restrict (Ioi 0)).prod
        (((volume : Measure ℝ).restrict (Ioo (-1) 1)).prod
          ((volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi))) := by
  rw [spatialPolarTuple_preimage_domain]
  simp only [Measure.prod_restrict]
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod ℝ ℝ]

/-- Fubini on the actual chart domain, in the specified scalar coordinate order. -/
theorem integral_spatialPolarDomain_eq_iterated
    (H : Spatial.EuclideanSpace3 → ℂ) (hH : IntegrableOn H spatialPolarDomain volume) :
    (∫ p in spatialPolarDomain, H p) =
      ∫ r in Ioi (0 : ℝ), ∫ u in Ioo (-1 : ℝ) 1,
        ∫ θ in Ioo (-Real.pi) Real.pi, H (euclideanTripleEquiv (r, u, θ)) := by
  have hmp := measurePreserving_euclideanTripleEquiv
  have he := hmp.setIntegral_preimage_emb euclideanTripleEquiv.measurableEmbedding
    H spatialPolarDomain
  have ht := (hmp.integrableOn_comp_preimage
    euclideanTripleEquiv.measurableEmbedding).mpr hH
  change Integrable (fun t => H (euclideanTripleEquiv t))
    ((volume : Measure (ℝ × (ℝ × ℝ))).restrict
      (euclideanTripleEquiv ⁻¹' spatialPolarDomain)) at ht
  rw [spatialPolarTuple_restrict_volume] at ht
  rw [← he]
  change (∫ t, H (euclideanTripleEquiv t)
    ∂(volume : Measure (ℝ × (ℝ × ℝ))).restrict
      (euclideanTripleEquiv ⁻¹' spatialPolarDomain)) = _
  rw [spatialPolarTuple_restrict_volume, integral_prod _ ht]
  apply integral_congr_ae
  filter_upwards [ht.prod_right_ae] with r hr
  exact integral_prod _ hr

/-- Tonelli on the same domain for a nonnegative measurable integrand. -/
theorem lintegral_spatialPolarDomain_eq_iterated
    (H : Spatial.EuclideanSpace3 → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ p in spatialPolarDomain, H p) =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ u in Ioo (-1 : ℝ) 1,
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, H (euclideanTripleEquiv (r, u, θ)) := by
  have hmp := measurePreserving_euclideanTripleEquiv
  have he := hmp.setLIntegral_comp_preimage_emb euclideanTripleEquiv.measurableEmbedding
    H spatialPolarDomain
  rw [← he]
  change (∫⁻ t, H (euclideanTripleEquiv t)
    ∂(volume : Measure (ℝ × (ℝ × ℝ))).restrict
      (euclideanTripleEquiv ⁻¹' spatialPolarDomain)) = _
  rw [spatialPolarTuple_restrict_volume]
  have hm : Measurable (fun t : ℝ × (ℝ × ℝ) => H (euclideanTripleEquiv t)) :=
    hH.comp euclideanTripleEquiv.measurable
  rw [lintegral_prod (fun t : ℝ × (ℝ × ℝ) => H (euclideanTripleEquiv t))
    hm.aemeasurable]
  apply lintegral_congr
  intro r
  have hmr : Measurable (fun t : ℝ × ℝ => H (euclideanTripleEquiv (r, t))) :=
    hm.comp (measurable_const.prodMk measurable_id)
  exact lintegral_prod (fun t : ℝ × ℝ => H (euclideanTripleEquiv (r, t)))
    hmr.aemeasurable

/-- The source spatial point is the already constructed chart on `(r,u,θ)`. -/
def spatialPolarPoint (r u θ : ℝ) : Spatial.EuclideanSpace3 :=
  spatialPolarChart (euclideanTripleEquiv (r, u, θ))

private lemma measurable_spatialPolarChart : Measurable spatialPolarChart := by
  apply Continuous.measurable
  unfold spatialPolarChart
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> fun_prop

/-- The nonnegative three-dimensional polar formula, with ordinary scalar measures. -/
theorem lintegral_spatialPolarChart_eq_iterated
    (F : Spatial.EuclideanSpace3 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F x ∂(volume : Measure Spatial.EuclideanSpace3)) =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ u in Ioo (-1 : ℝ) 1,
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (r ^ 2) * F (spatialPolarPoint r u θ) := by
  rw [lintegral_spatialPolarChart]
  have hm : Measurable (fun p : Spatial.EuclideanSpace3 =>
      ENNReal.ofReal ((p 0) ^ 2) * F (spatialPolarChart p)) :=
    ((ENNReal.continuous_ofReal.comp ((EuclideanSpace.proj 0 :
      Spatial.EuclideanSpace3 →L[ℝ] ℝ).continuous.pow 2)).measurable).mul
      (hF.comp measurable_spatialPolarChart)
  exact lintegral_spatialPolarDomain_eq_iterated _ hm

/-- The integrable complex three-dimensional polar formula in source coordinate order. -/
theorem integral_spatialPolarChart_eq_iterated
    (F : Spatial.EuclideanSpace3 → ℂ) (hF : Integrable F volume) :
    (∫ x, F x ∂(volume : Measure Spatial.EuclideanSpace3)) =
      ∫ r in Ioi (0 : ℝ), ∫ u in Ioo (-1 : ℝ) 1,
        ∫ θ in Ioo (-Real.pi) Real.pi, (r ^ 2 : ℝ) • F (spatialPolarPoint r u θ) := by
  rw [integral_spatialPolarChart]
  exact integral_spatialPolarDomain_eq_iterated _ ((integrable_spatialPolarChart_iff F).mp hF)

end Spatial.Analysis

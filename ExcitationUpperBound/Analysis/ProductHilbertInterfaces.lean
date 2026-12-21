import StrongCoupling.Spatial.Analysis.SeriesDomination
import StrongCoupling.Spatial.Fock.Sectors
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Continuity

/-! Concrete product-measure and Hilbert-sum interfaces for blueprint
`ProductMeasuresAndHilbertSums`. The carriers remain `Measure.pi`,
`Measure.prod`, and the existing `lp` spaces.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace Spatial.Analysis

/-- Binary spatial volume has its ordinary iterated Bochner integral. -/
theorem spatialProduct_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 → F)
    (hf : Integrable f ((volume : Measure Spatial.EuclideanSpace3).prod volume)) :
    (∫ z, f z ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) =
      ∫ x, ∫ y, f (x, y) ∂volume ∂volume :=
  integral_prod f hf

theorem spatialProduct_lintegral
    (f : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 → ℝ≥0∞)
    (hf : AEMeasurable f ((volume : Measure Spatial.EuclideanSpace3).prod volume)) :
    (∫⁻ z, f z ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) =
      ∫⁻ x, ∫⁻ y, f (x, y) ∂volume ∂volume :=
  lintegral_prod f hf

/-- Slicing only asserts almost every slice, without fixing an exceptional coordinate. -/
theorem spatialProduct_ae_slices {P : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 → Prop}
    (hP : ∀ᵐ z ∂((volume : Measure Spatial.EuclideanSpace3).prod volume), P z) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ∀ᵐ y ∂volume, P (x, y) :=
  Measure.ae_ae_of_ae_prod hP

/-- The converse explicitly retains the necessary measurable-predicate condition. -/
theorem spatialProduct_ae_iff {P : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 → Prop}
    (hP : MeasurableSet {z | P z}) :
    (∀ᵐ z ∂((volume : Measure Spatial.EuclideanSpace3).prod volume), P z) ↔
      ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ∀ᵐ y ∂volume, P (x, y) :=
  Measure.ae_prod_iff_ae_ae hP

/-- The exact second-coordinate shear used in the blueprint. -/
theorem spatialProduct_shear_preserving :
    MeasurePreserving (fun z : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      (z.1, z.1 + z.2))
      ((volume : Measure Spatial.EuclideanSpace3).prod volume)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) :=
  measurePreserving_prod_add volume volume

end Spatial.Analysis

namespace MeasureTheory

/-- The base case for finite-product induction is the unit-mass measure on
the unique empty tuple. -/
theorem finiteProduct_empty_measure {α : Fin 0 → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) :
    Measure.pi μ = Measure.dirac (fun i => Fin.elim0 i) :=
  Measure.pi_of_empty μ _

/-- Splitting off any chosen coordinate gives a genuine iterated integral for
finite indexed products, including finite probability and spatial products. -/
theorem finiteProduct_integral_split {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin (n + 1)) (f : (∀ j, α j) → F) (hf : Integrable f (Measure.pi μ)) :
    (∫ z, f z ∂Measure.pi μ) =
      ∫ x, ∫ y, f ((MeasurableEquiv.piFinSuccAbove α i).symm (x, y))
        ∂Measure.pi (fun j => μ (i.succAbove j)) ∂μ i := by
  let e := MeasurableEquiv.piFinSuccAbove α i
  have hmp := (measurePreserving_piFinSuccAbove μ i).symm
  have hg : Integrable (fun z => f (e.symm z))
      ((μ i).prod (Measure.pi (fun j => μ (i.succAbove j)))) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  calc
    (∫ z, f z ∂Measure.pi μ) =
        ∫ z, f (e.symm z) ∂((μ i).prod (Measure.pi (fun j => μ (i.succAbove j)))) :=
      (hmp.integral_comp e.symm.measurableEmbedding f).symm
    _ = _ := integral_prod _ hg

/-- The corresponding Tonelli split applies to every nonnegative measurable
finite-product integrand, without an integrability assumption. -/
theorem finiteProduct_lintegral_split {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (i : Fin (n + 1)) (f : (∀ j, α j) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂Measure.pi μ) =
      ∫⁻ x, ∫⁻ y, f ((MeasurableEquiv.piFinSuccAbove α i).symm (x, y))
        ∂Measure.pi (fun j => μ (i.succAbove j)) ∂μ i := by
  let e := MeasurableEquiv.piFinSuccAbove α i
  have hmp := (measurePreserving_piFinSuccAbove μ i).symm
  calc
    (∫⁻ z, f z ∂Measure.pi μ) =
        ∫⁻ z, f (e.symm z) ∂((μ i).prod (Measure.pi (fun j => μ (i.succAbove j)))) :=
      (hmp.lintegral_comp_emb e.symm.measurableEmbedding f).symm
    _ = _ := lintegral_prod _ (hf.comp e.symm.measurable).aemeasurable

/-- Product-a.e. statements admit a.e. slices after splitting any finite coordinate. -/
theorem finiteProduct_ae_slices {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (i : Fin (n + 1)) {P : (∀ j, α j) → Prop}
    (hP : ∀ᵐ z ∂Measure.pi μ, P z) :
    ∀ᵐ x ∂μ i, ∀ᵐ y ∂Measure.pi (fun j => μ (i.succAbove j)),
      P ((MeasurableEquiv.piFinSuccAbove α i).symm (x, y)) :=
  Measure.ae_ae_of_ae_prod
    ((measurePreserving_piFinSuccAbove μ i).symm.quasiMeasurePreserving.ae hP)

/-- Monotone exhaustion of a finite measure, with the real-valued conversion
justified at its finite limit rather than at arbitrary infinite masses. -/
theorem tendsto_measure_exhaustion_toReal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (s : ℕ → Set α)
    (hs : Monotone s) (hexhaust : ⋃ n, s n = univ) :
    Tendsto (fun n => (μ (s n)).toReal) atTop (𝓝 (μ univ).toReal) := by
  have h : Tendsto (fun n => μ (s n)) atTop (𝓝 (μ univ)) := by
    simpa only [hexhaust, Function.comp_def] using tendsto_measure_iUnion_atTop (μ := μ) hs
  exact (ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp h

theorem tendsto_measure_exhaustion {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : ℕ → Set α) (hs : Monotone s) (hexhaust : ⋃ n, s n = univ) :
    Tendsto (fun n => μ (s n)) atTop (𝓝 (μ univ)) := by
  simpa only [hexhaust, Function.comp_def] using tendsto_measure_iUnion_atTop (μ := μ) hs

end MeasureTheory

namespace lp

/-- The exact square-sum norm on the existing countable Hilbert carrier. -/
theorem hilbert_norm_sq {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
    (u : lp H 2) : ‖u‖ ^ 2 = ∑' n, ‖u n‖ ^ 2 :=
  Spatial.Analysis.lp_norm_sq u

/-- Finite-coordinate approximants converge in the carrier norm for real or complex
Hilbert fibres; this is the existing canonical `lp` series theorem. -/
theorem hilbert_finite_truncation_tendsto {H : ℕ → Type*}
    [∀ n, NormedAddCommGroup (H n)] (u : lp H 2) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (N + 1), lp.single 2 j (u j))
      atTop (𝓝 u) :=
  (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) u).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)

/-- The canonical inner product is the convergent sum of coordinate inner products. -/
theorem hilbert_inner_hasSum {𝕜 : Type*} [RCLike 𝕜] {H : ℕ → Type*}
    [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace 𝕜 (H n)] (u v : lp H 2) :
    HasSum (fun n => inner 𝕜 (u n) (v n)) (inner 𝕜 u v) :=
  lp.hasSum_inner u v

/-- Completeness is the existing `lp.completeSpace` instance on the same carrier. -/
theorem hilbert_complete {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
    [∀ n, CompleteSpace (H n)] : CompleteSpace (lp H 2) := inferInstance

end lp

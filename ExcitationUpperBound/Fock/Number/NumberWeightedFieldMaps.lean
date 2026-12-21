import StrongCoupling.Spatial.Fock.TwoFields
import StrongCoupling.Spatial.Fock.FiberWeyl
import StrongCoupling.Spatial.Occupation.OccupationActions

/-!
# Ordinary fields from the number graph to the number-form graph

The original field sends D(N+1) continuously to D((N+1)^(1/2)).
This is the exact number regularity used by the physical correction.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Spatial.Bosons

open MeasureTheory Filter
open scoped Topology

/-- The existing complete graph of N+1. -/
abbrev PhononNumberGraph := Spatial.Bosons.NumberWeightedDomain Spatial.Bosons.Sector 1 zero_le_one

/-- The same physical vector viewed in the number-half graph. -/
def numberGraphToFormGraph (u : PhononNumberGraph) : PhononNumberFormGraph :=
  numberHalfGraphInput (numberConjugationFieldInput 0 u)

theorem numberGraphToFormGraph_embedding (u : PhononNumberGraph) :
    numberDomainEmbedding (1 / 2) (by norm_num) (numberGraphToFormGraph u) =
      numberDomainEmbedding 1 zero_le_one u := by
  exact (numberHalfGraphInput_embedding (numberConjugationFieldInput 0 u)).trans
    (numberDomainEmbedding_apply 1 zero_le_one u).symm

/-- The actual inclusion from the number-operator graph to its form graph. -/
def numberGraphFormInclusion : PhononNumberGraph →ₗ[ℂ] PhononNumberFormGraph where
  toFun := numberGraphToFormGraph
  map_add' u v := by
    apply numberDomainEmbedding_injective (1 / 2) (by norm_num)
    simp only [map_add, numberGraphToFormGraph_embedding]
  map_smul' c u := by
    apply numberDomainEmbedding_injective (1 / 2) (by norm_num)
    simp only [map_smul, numberGraphToFormGraph_embedding, RingHom.id_apply]

@[simp] theorem numberGraphFormInclusion_apply (u : PhononNumberGraph) :
    numberGraphFormInclusion u = numberGraphToFormGraph u := rfl

/-- Creation or annihilation with the original weighted graph norm. -/
def numberFieldChoiceGraphValue (a : Bool) (f : Spatial.Bosons.OneBoson) (u : PhononNumberGraph) :
    PhononNumberFormGraph :=
  show (Spatial.Bosons.numberWeightedGraph Spatial.Bosons.Sector (1 / 2) (by norm_num)).domain from
    ordinaryTwoMiddle a f (show (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector 1).domain from u)

/-- The literal field output, as the sum of its two weighted components. -/
def numberFieldGraphValue (f : Spatial.Bosons.OneBoson) (u : PhononNumberGraph) : PhononNumberFormGraph :=
  numberFieldChoiceGraphValue false f u + numberFieldChoiceGraphValue true f u

theorem numberFieldGraphValue_embedding (f : Spatial.Bosons.OneBoson) (u : PhononNumberGraph) :
    numberDomainEmbedding (1 / 2) (by norm_num) (numberFieldGraphValue f u) =
      numberDomainField f u := by
  calc
    _ = (ordinaryFieldCompositionInput 0 f
        (show (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector 1).domain from u)).val := by
      rw [numberFieldGraphValue, map_add, numberDomainEmbedding_apply,
        numberDomainEmbedding_apply]
      rfl
    _ = Spatial.Bosons.ordinaryField f (ordinaryShiftedToField f
        (ordinaryOneToRoot (show (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector 1).domain from u))) :=
      ordinaryFieldCompositionInput_val 0 f _
    _ = numberDomainField f u := by
      rw [numberDomainField_apply]
      congr 1

theorem numberFieldGraphValue_halfMap (f : Spatial.Bosons.OneBoson) (u : PhononNumberGraph) :
    numberDomainEmbedding (1 / 2) (by norm_num) (numberFieldGraphValue f u) =
      ordinaryFieldHalfMap f (numberGraphToFormGraph u) := by
  rw [numberFieldGraphValue_embedding, numberDomainField_apply]
  exact (Spatial.Bosons.ordinaryField f).mem_graph_snd_inj
    ((Spatial.Bosons.ordinaryField f).mem_graph (numberConjugationFieldInput f u))
    (ordinaryFieldHalfMap_graph f (numberGraphToFormGraph u))
    ((numberDomainEmbedding_apply 1 zero_le_one u).symm.trans
      (numberGraphToFormGraph_embedding u).symm)

theorem numberFormGraph_embedding_injective :
    Function.Injective (numberDomainEmbedding (1 / 2) (by norm_num)) := by
  exact numberDomainEmbedding_injective (1 / 2) (by norm_num)

private theorem ordinaryTwoMiddle_weighted_norm (a : Bool) (f : Spatial.Bosons.OneBoson)
    (u : (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector 1).domain) :
    ‖Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (1 / 2) (ordinaryTwoMiddle a f u)‖ ≤
      Real.sqrt 2 * ‖f‖ * ‖Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector 1 u‖ := by
  have h := ordinaryWeightedChoice_norm a f (1 / 2) (by norm_num) (ordinaryTwoInput u)
  have he : Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (1 / 2 + 1 / 2) (ordinaryTwoInput u) =
      Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector 1 u := by
    apply lp.ext
    funext n
    rw [Spatial.Bosons.shiftedNumberPower_apply, Spatial.Bosons.shiftedNumberPower_apply]
    change ((((n : ℝ) + 1) ^ ((1 / 2 : ℝ) + 1 / 2) : ℝ) : ℂ) • u.val n =
      ((((n : ℝ) + 1) ^ (1 : ℝ) : ℝ) : ℂ) • u.val n
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
  rw [he, ← Real.sqrt_eq_rpow] at h
  simpa only [ordinaryTwoMiddle] using h

theorem numberFieldChoiceGraphValue_norm_le (a : Bool) (f : Spatial.Bosons.OneBoson)
    (u : PhononNumberGraph) :
    ‖numberFieldChoiceGraphValue a f u‖ ≤ Real.sqrt 2 * ‖f‖ * ‖u‖ :=
  ordinaryTwoMiddle_weighted_norm a f u

theorem numberFieldGraphValue_norm_le (f : Spatial.Bosons.OneBoson) (u : PhononNumberGraph) :
    ‖numberFieldGraphValue f u‖ ≤ (2 * Real.sqrt 2 * ‖f‖) * ‖u‖ := by
  exact (norm_add_le _ _).trans ((add_le_add
    (numberFieldChoiceGraphValue_norm_le false f u)
    (numberFieldChoiceGraphValue_norm_le true f u)).trans_eq (by ring))

private def numberFieldGraphLinear (f : Spatial.Bosons.OneBoson) :
    PhononNumberGraph →ₗ[ℂ] PhononNumberFormGraph where
  toFun := numberFieldGraphValue f
  map_add' u v := by
    apply numberFormGraph_embedding_injective
    simp only [map_add, numberFieldGraphValue_embedding]
  map_smul' c u := by
    apply numberFormGraph_embedding_injective
    simp only [map_smul, numberFieldGraphValue_embedding, RingHom.id_apply]

/-- The original ordinary field as a bounded map of complete number graphs. -/
def numberFieldGraphMap (f : Spatial.Bosons.OneBoson) : PhononNumberGraph →L[ℂ] PhononNumberFormGraph :=
  (numberFieldGraphLinear f).mkContinuous (2 * Real.sqrt 2 * ‖f‖)
    (numberFieldGraphValue_norm_le f)

theorem numberFieldGraphMap_ambient (f : Spatial.Bosons.OneBoson) (u : PhononNumberGraph) :
    numberDomainEmbedding (1 / 2) (by norm_num) (numberFieldGraphMap f u) =
      ordinaryFieldHalfMap f (numberGraphToFormGraph u) :=
  numberFieldGraphValue_halfMap f u

theorem numberFieldGraphMap_apply_norm_le (f : Spatial.Bosons.OneBoson) (u : PhononNumberGraph) :
    ‖numberFieldGraphMap f u‖ ≤ 2 * Real.sqrt 2 * ‖f‖ * ‖u‖ :=
  numberFieldGraphValue_norm_le f u

theorem numberFieldGraphMap_add_smearing (f g : Spatial.Bosons.OneBoson) (u : PhononNumberGraph) :
    numberFieldGraphMap (f + g) u = numberFieldGraphMap f u + numberFieldGraphMap g u := by
  apply numberFormGraph_embedding_injective
  rw [map_add, numberFieldGraphMap_ambient, numberFieldGraphMap_ambient, numberFieldGraphMap_ambient]
  simp only [← fiberOrdinaryField_eq, fiberOrdinaryAnnihilator_add_kernel,
    fiberOrdinaryCreator_add_kernel]
  abel

theorem numberFieldGraphMap_joint_continuous :
    Continuous (fun p : Spatial.Bosons.OneBoson × PhononNumberGraph => numberFieldGraphMap p.1 p.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro f p hf
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hx := continuous_fst.continuousAt.tendsto.comp hf
  have hy := continuous_snd.continuousAt.tendsto.comp hf
  have hdx := tendsto_iff_norm_sub_tendsto_zero.mp hx
  have hdy := tendsto_iff_norm_sub_tendsto_zero.mp hy
  have ht : Tendsto (fun n =>
      (2 * Real.sqrt 2) * ‖(f n).1 - p.1‖ * ‖(f n).2‖ +
      (2 * Real.sqrt 2) * ‖p.1‖ * ‖(f n).2 - p.2‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, zero_mul, add_zero] using
      (((hdx.const_mul (2 * Real.sqrt 2)).mul hy.norm).add
        (hdy.const_mul ((2 * Real.sqrt 2) * ‖p.1‖)))
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro n
  change ‖numberFieldGraphMap (f n).1 (f n).2 - numberFieldGraphMap p.1 p.2‖ ≤ _
  rw [fiberBilinear_difference (fun f u => numberFieldGraphMap f u)
    numberFieldGraphMap_add_smearing (fun f u v => (numberFieldGraphMap f).map_add u v)]
  exact (norm_add_le _ _).trans (add_le_add
    (numberFieldGraphMap_apply_norm_le _ _) (numberFieldGraphMap_apply_norm_le _ _))

end Spatial.Bosons

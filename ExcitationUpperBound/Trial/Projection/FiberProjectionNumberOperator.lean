import ExcitationUpperBound.Fock.Number.NumberOperatorGraphCovariance
import ExcitationUpperBound.Fock.Density.BoundedDensityNumberInterfaces
import ExcitationUpperBound.Trial.Projection.FiberProjectionNumberDomain

/-!
# The number-operator action of a projected strong-number section

The graph integral is taken in the existing complete maximal number
graph. Its value and its action are identified with the literal physical
projection. This is used for the left Pekar product in the energy pairing.
-/

noncomputable section
set_option autoImplicit false

namespace Spatial

open MeasureTheory Bosons
open scoped InnerProductSpace

variable {J : Type*}

def fiberNumberOperatorTranslation (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P x : Spatial.EuclideanSpace3) : PhononNumberGraph →L[ℂ] PhononNumberGraph :=
  Complex.exp (-Complex.I * (⟪P, x⟫_ℝ : ℂ)) •
    (secondQuantizationNumberOperatorGraph b (oneBosonTranslation (-x))).toContinuousLinearEquiv.toContinuousLinearMap

theorem fiberNumberOperatorTranslation_embedding
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P x : Spatial.EuclideanSpace3) (u : PhononNumberGraph) :
    numberDomainEmbedding 1 zero_le_one (fiberNumberOperatorTranslation b P x u) =
      fiberTranslation b P x (numberDomainEmbedding 1 zero_le_one u) := by
  change numberDomainEmbedding 1 zero_le_one
    (Complex.exp (-Complex.I * (⟪P, x⟫_ℝ : ℂ)) •
      secondQuantizationNumberOperatorGraph b (oneBosonTranslation (-x)) u) = _
  rw [map_smul, secondQuantizationNumberOperatorGraph_embedding]
  rfl

theorem fiberNumberOperatorTranslation_number
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P x : Spatial.EuclideanSpace3) (u : PhononNumberGraph) :
    numberDomainNumber (fiberNumberOperatorTranslation b P x u) =
      fiberTranslation b P x (numberDomainNumber u) := by
  change numberDomainNumber
    (Complex.exp (-Complex.I * (⟪P, x⟫_ℝ : ℂ)) •
      secondQuantizationNumberOperatorGraph b (oneBosonTranslation (-x)) u) = _
  rw [map_smul, secondQuantizationNumberOperatorGraph_number]
  rfl

theorem fiberNumberOperatorTranslation_norm
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P x : Spatial.EuclideanSpace3) (u : PhononNumberGraph) :
    ‖fiberNumberOperatorTranslation b P x u‖ = ‖u‖ := by
  change ‖Complex.exp (-Complex.I * (⟪P, x⟫_ℝ : ℂ)) •
    secondQuantizationNumberOperatorGraph b (oneBosonTranslation (-x)) u‖ = _
  rw [norm_smul, LinearIsometryEquiv.norm_map, Complex.norm_exp]
  simp

theorem fiberNumberOperatorTranslation_continuous
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) :
    Continuous (fun xu : Spatial.EuclideanSpace3 × PhononNumberGraph =>
      fiberNumberOperatorTranslation b P xu.1 xu.2) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1
  · intro x
    exact (LinearIsometry.isometry
      ⟨(fiberNumberOperatorTranslation b P x).toLinearMap,
        fiberNumberOperatorTranslation_norm b P x⟩).lipschitzWith
  · intro u
    have hT : Continuous (fun x : Spatial.EuclideanSpace3 =>
        secondQuantizationNumberOperatorGraph b (oneBosonTranslation (-x)) u) :=
      numberOperatorGraphCoordinates.symm.continuous.comp
        ((fockTranslation_strong_continuous b (numberOperatorGraphCoordinates u)).comp
          continuous_neg)
    change Continuous (fun x : Spatial.EuclideanSpace3 =>
      Complex.exp (-Complex.I * (⟪P, x⟫_ℝ : ℂ)) •
        secondQuantizationNumberOperatorGraph b (oneBosonTranslation (-x)) u)
    exact (by fun_prop : Continuous (fun x : Spatial.EuclideanSpace3 =>
      Complex.exp (-Complex.I * (⟪P, x⟫_ℝ : ℂ)))).smul hT

theorem weylWeightedMap_numberDomainNumber (g : Spatial.Bosons.OneBoson) (u : PhononNumberGraph) :
    numberDomainNumber (weylWeightedMap 1 zero_le_one le_rfl g u) =
      numberConjugationRhs g u :=
  Spatial.Bosons.numberOperator.mem_graph_snd_inj
    (numberWeightedStrong_graph (weylWeightedMap 1 zero_le_one le_rfl g u))
    (weyl_number_graph_extension g u)
    (weylWeightedInput_embedding 1 zero_le_one le_rfl g u)

def conjugatedNumberOperator (g : Spatial.Bosons.OneBoson) : PhononNumberGraph →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  numberDomainNumber + numberDomainField g +
    ((‖g‖ ^ 2 : ℝ) : ℂ) • numberDomainEmbedding 1 zero_le_one

def fiberTrialNumberOperatorIntegrand (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F : Spatial.EuclideanSpace3 → PhononNumberGraph) (x : Spatial.EuclideanSpace3) : PhononNumberGraph :=
  fiberNumberOperatorTranslation b P x (weylWeightedMap 1 zero_le_one le_rfl g (F x))

theorem fiberTrialNumberOperatorIntegrand_integrable
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    {F : Spatial.EuclideanSpace3 → PhononNumberGraph} (hF : Integrable F) :
    Integrable (fiberTrialNumberOperatorIntegrand b P g F) := by
  let W := weylWeightedMap 1 zero_le_one le_rfl g
  have hW := W.integrable_comp hF
  have hm := (fiberNumberOperatorTranslation_continuous b P).comp_aestronglyMeasurable
    (continuous_id.aestronglyMeasurable.prodMk hW.aestronglyMeasurable)
  exact hW.norm.mono' hm (Filter.Eventually.of_forall (fun x => by
    change ‖fiberNumberOperatorTranslation b P x (W (F x))‖ ≤ ‖W (F x)‖
    rw [fiberNumberOperatorTranslation_norm]))

def fiberTrialNumberOperatorProjection (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (F : Spatial.EuclideanSpace3 → PhononNumberGraph) :
    PhononNumberGraph :=
  ∫ x, fiberTrialNumberOperatorIntegrand b P g F x

theorem fiberTrialNumberOperatorProjection_embedding
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    {F : Spatial.EuclideanSpace3 → PhononNumberGraph} (hF : Integrable F) :
    numberDomainEmbedding 1 zero_le_one (fiberTrialNumberOperatorProjection b P g F) =
      fiberTrialProjection b P g (fun x => numberDomainEmbedding 1 zero_le_one (F x)) := by
  rw [fiberTrialNumberOperatorProjection,
    ← (numberDomainEmbedding 1 zero_le_one).integral_comp_comm
      (fiberTrialNumberOperatorIntegrand_integrable b P g hF)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change numberDomainEmbedding 1 zero_le_one
      (fiberNumberOperatorTranslation b P x (weylWeightedMap 1 zero_le_one le_rfl g (F x))) =
        fiberTranslation b P x (Spatial.Bosons.weylUnitary g (numberDomainEmbedding 1 zero_le_one (F x)))
    rw [fiberNumberOperatorTranslation_embedding, weylWeightedMap_ambient])

theorem fiberTrialNumberOperatorProjection_number
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    {F : Spatial.EuclideanSpace3 → PhononNumberGraph} (hF : Integrable F) :
    numberDomainNumber (fiberTrialNumberOperatorProjection b P g F) =
      fiberTrialProjection b P g (fun x => conjugatedNumberOperator g (F x)) := by
  rw [fiberTrialNumberOperatorProjection, ← numberDomainNumber.integral_comp_comm
    (fiberTrialNumberOperatorIntegrand_integrable b P g hF)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change numberDomainNumber
      (fiberNumberOperatorTranslation b P x (weylWeightedMap 1 zero_le_one le_rfl g (F x))) =
        fiberTranslation b P x (Spatial.Bosons.weylUnitary g (conjugatedNumberOperator g (F x)))
    rw [fiberNumberOperatorTranslation_number,
      weylWeightedMap_numberDomainNumber]
    rfl)

end Spatial

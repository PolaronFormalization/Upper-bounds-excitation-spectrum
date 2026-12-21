import ExcitationUpperBound.Trial.Projection.FiberProjection
import ExcitationUpperBound.Fock.Weyl.WeylNumberForms

/-!
# Number-form regularity of the physical fiber projection

The construction integrates in the existing complete number-form graph.
Its embedding is proved equal to the actual physical Bochner projection.
Thus the resulting number-domain membership is not a separately assumed
property of the trial vector.
-/

noncomputable section

namespace Spatial

open MeasureTheory Bosons
open scoped InnerProductSpace

variable {J : Type*}

/-- The same physical translation acting on the original number-form graph. -/
def fiberNumberTranslation (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P x : Spatial.EuclideanSpace3) : PhononNumberFormGraph →L[ℂ] PhononNumberFormGraph :=
  Complex.exp (-Complex.I * (⟪P, x⟫_ℝ : ℂ)) •
    (secondQuantizationNumberGraph b (oneBosonTranslation (-x))).toContinuousLinearEquiv.toContinuousLinearMap

theorem fiberNumberTranslation_apply (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P x : Spatial.EuclideanSpace3) (u : PhononNumberFormGraph) :
    fiberNumberTranslation b P x u =
      Complex.exp (-Complex.I * (⟪P, x⟫_ℝ : ℂ)) •
        secondQuantizationNumberGraph b (oneBosonTranslation (-x)) u := rfl

@[simp] theorem fiberNumberTranslation_norm (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P x : Spatial.EuclideanSpace3) (u : PhononNumberFormGraph) :
    ‖fiberNumberTranslation b P x u‖ = ‖u‖ := by
  rw [fiberNumberTranslation_apply, norm_smul, LinearIsometryEquiv.norm_map,
    Complex.norm_exp]
  simp

theorem fiberNumberTranslation_embedding (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P x : Spatial.EuclideanSpace3) (u : PhononNumberFormGraph) :
    numberDomainEmbedding (1 / 2) (by norm_num) (fiberNumberTranslation b P x u) =
      fiberTranslation b P x (numberDomainEmbedding (1 / 2) (by norm_num) u) := by
  rw [fiberNumberTranslation_apply, map_smul, secondQuantizationNumberGraph_embedding]
  rfl

theorem fiberNumberTranslation_continuous (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) :
    Continuous (fun xu : Spatial.EuclideanSpace3 × PhononNumberFormGraph =>
      fiberNumberTranslation b P xu.1 xu.2) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1
  · intro x
    exact (LinearIsometry.isometry
      ⟨(fiberNumberTranslation b P x).toLinearMap,
        fiberNumberTranslation_norm b P x⟩).lipschitzWith
  · intro u
    have hT : Continuous (fun x : Spatial.EuclideanSpace3 =>
        secondQuantizationNumberGraph b (oneBosonTranslation (-x)) u) :=
      phononNumberFormGraphCoordinates.symm.continuous.comp
        ((fockTranslation_strong_continuous b (phononNumberFormGraphCoordinates u)).comp
          continuous_neg)
    change Continuous (fun x : Spatial.EuclideanSpace3 =>
      Complex.exp (-Complex.I * (⟪P, x⟫_ℝ : ℂ)) •
        secondQuantizationNumberGraph b (oneBosonTranslation (-x)) u)
    exact (by fun_prop : Continuous (fun x : Spatial.EuclideanSpace3 =>
      Complex.exp (-Complex.I * (⟪P, x⟫_ℝ : ℂ)))).smul hT

/-- The physical integrand lifted to its complete number-form graph. -/
def fiberTrialNumberIntegrand (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F : Spatial.EuclideanSpace3 → PhononNumberFormGraph) (x : Spatial.EuclideanSpace3) :
    PhononNumberFormGraph :=
  fiberNumberTranslation b P x (weylWeightedMap (1 / 2) (by norm_num) (by norm_num) g (F x))

theorem fiberTrialNumberIntegrand_integrable
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    {F : Spatial.EuclideanSpace3 → PhononNumberFormGraph} (hF : Integrable F) :
    Integrable (fiberTrialNumberIntegrand b P g F) := by
  let W := weylWeightedMap (1 / 2) (by norm_num) (by norm_num) g
  have hW : Integrable (fun x => W (F x)) := W.integrable_comp hF
  have hi : AEStronglyMeasurable (fun x : Spatial.EuclideanSpace3 => x) volume :=
    continuous_id.aestronglyMeasurable
  have hm := (fiberNumberTranslation_continuous b P).comp_aestronglyMeasurable
    (hi.prodMk hW.aestronglyMeasurable)
  exact hW.norm.mono' hm (Filter.Eventually.of_forall (fun x => by
    change ‖fiberNumberTranslation b P x (W (F x))‖ ≤ ‖W (F x)‖
    rw [fiberNumberTranslation_norm]))

/-- The actual trial projection in the original complete number graph. -/
def fiberTrialNumberProjection (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F : Spatial.EuclideanSpace3 → PhononNumberFormGraph) : PhononNumberFormGraph :=
  ∫ x, fiberTrialNumberIntegrand b P g F x

theorem fiberTrialNumberProjection_embedding
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    {F : Spatial.EuclideanSpace3 → PhononNumberFormGraph} (hF : Integrable F) :
    numberDomainEmbedding (1 / 2) (by norm_num) (fiberTrialNumberProjection b P g F) =
      fiberTrialProjection b P g (fun x => numberDomainEmbedding (1 / 2) (by norm_num) (F x)) := by
  rw [fiberTrialNumberProjection, ← (numberDomainEmbedding (1 / 2) (by norm_num)).integral_comp_comm
    (fiberTrialNumberIntegrand_integrable b P g hF)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change numberDomainEmbedding (1 / 2) (by norm_num)
        (fiberNumberTranslation b P x
          (weylWeightedMap (1 / 2) (by norm_num) (by norm_num) g (F x))) = _
    rw [fiberNumberTranslation_embedding]
    exact congrArg (fiberTranslation b P x)
      (weylWeightedInput_embedding (1 / 2) (by norm_num) (by norm_num) g (F x)))

/-- Number-half domain membership of the actual physical Bochner projection. -/
theorem fiberTrialProjection_number_mem
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    {F : Spatial.EuclideanSpace3 → PhononNumberFormGraph} (hF : Integrable F) :
    fiberTrialProjection b P g
      (fun x => numberDomainEmbedding (1 / 2) (by norm_num) (F x)) ∈
        (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1 / 2)).domain := by
  rw [← fiberTrialNumberProjection_embedding b P g hF]
  exact (numberHalfWeightedInput (fiberTrialNumberProjection b P g F)).property

/-- A finite, explicit bound for the complete number graph norm. -/
theorem fiberTrialNumberProjection_norm_le
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    {F : Spatial.EuclideanSpace3 → PhononNumberFormGraph} (hF : Integrable F) :
    ‖fiberTrialNumberProjection b P g F‖ ≤ (1 + ‖g‖) * ∫ x, ‖F x‖ := by
  calc
    ‖fiberTrialNumberProjection b P g F‖ ≤
        ∫ x, ‖fiberTrialNumberIntegrand b P g F x‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, (1 + ‖g‖) * ‖F x‖ := by
      apply integral_mono
        (fiberTrialNumberIntegrand_integrable b P g hF).norm
        (hF.norm.const_mul (1 + ‖g‖))
      intro x
      change ‖fiberNumberTranslation b P x
        (weylWeightedMap (1 / 2) (by norm_num) (by norm_num) g (F x))‖ ≤ _
      rw [fiberNumberTranslation_norm]
      have h := weylWeightedInput_norm (1 / 2) (by norm_num) (by norm_num) g (F x)
      norm_num only [mul_one_div, mul_div_cancel_left₀, OfNat.ofNat_ne_zero,
        Real.rpow_one] at h
      exact h
    _ = (1 + ‖g‖) * ∫ x, ‖F x‖ := integral_const_mul _ _

end Spatial

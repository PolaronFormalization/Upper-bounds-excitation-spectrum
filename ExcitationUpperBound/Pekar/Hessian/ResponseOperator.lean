import ExcitationUpperBound.Pekar.Hessian.HessianPositiveTrace
import ExcitationUpperBound.Pekar.Minimizers.CenteredReferenceProperties
import ExcitationUpperBound.Pekar.Decay.ExponentialBarrierSobolev
import ExcitationUpperBound.Pekar.Density.DensityMapInterpolation

/-! The response operator K at the centered minimizer and the field Hessian 1 − K.
The positive trace of K is defined by a supremum over finite orthonormal families. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff InnerProductSpace ENNReal
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3
local notation "F" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

/-- The real profile of the same already chosen ordinary electron. -/
def pekarHessianRealProfile (x : E) : ℝ := (pekarCenteredRepresentative x).re

lemma pekarHessianRealProfile_contDiff : ContDiff ℝ ∞ pekarHessianRealProfile := by
  exact Complex.reCLM.contDiff.comp pekarCenteredRepresentative_contDiff

lemma pekarHessianRealProfile_pos (x : E) : 0 < pekarHessianRealProfile x :=
  pekarCenteredRepresentative_pos x

lemma pekarHessianRealProfile_ae :
    pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (fun x => (pekarHessianRealProfile x : ℂ)) := by
  filter_upwards [pekarCenteredRepresentative_ae] with x hx
  rw [hx]
  apply Complex.ext
  · rfl
  · exact pekarCenteredRepresentative_im x

lemma pekarCenteredRepresentative_memLp_two :
    MemLp pekarCenteredRepresentative 2 (volume : Measure E) :=
  (Lp.memLp (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))).ae_eq
    pekarCenteredRepresentative_ae

lemma pekarCenteredRepresentative_memLp_three :
    MemLp pekarCenteredRepresentative 3 (volume : Measure E) :=
  (sobolev_memLp_three pekarCenteredMinimizer).ae_eq pekarCenteredRepresentative_ae

/-- Ordinary L¹ membership comes from the proved positive exponential rate. -/
lemma pekarCenteredRepresentative_integrable : Integrable pekarCenteredRepresentative (volume : Measure E) := by
  have hμ : 0 < -3 * pekarMassEnergy 1 := by linarith [pekarMassEnergy_one_neg]
  have hs : 0 < Real.sqrt (-3 * pekarMassEnergy 1) := Real.sqrt_pos.2 hμ
  let a := Real.sqrt (-3 * pekarMassEnergy 1) / 2
  have ha : 0 < a := half_pos hs
  have haμ : a < Real.sqrt (-3 * pekarMassEnergy 1) := half_lt_self hs
  obtain ⟨B, hB, hb⟩ := (pekarCenteredRepresentative_exponential_decay ha haμ).1 []
  have hm : AEStronglyMeasurable pekarCenteredRepresentative (volume : Measure E) :=
    pekarCenteredRepresentative_contDiff.continuous.aestronglyMeasurable
  apply ((integrable_spatial_exp_neg_norm ha).const_mul B).mono' hm
  exact Eventually.of_forall (fun x => by simpa only [coordinateWordDerivative, List.map_nil, ContDiff.directionWordDerivative] using hb x)

/-- The actual source Tη=RQ(−2ψI₁η), with the prescribed real field input. -/
def electronResponse : F →L[ℝ] SobolevWeakSpace 1 :=
  ((hessianElectronResponse pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae pekarCenteredRepresentative
    pekarCenteredRepresentative_memLp_three).restrictScalars ℝ).comp hessianRealFieldInclusion

lemma electronResponse_apply (η : F) :
    electronResponse η =
      pekarReducedInverseH1 pekarCenteredMinimizer pekarCenteredMinimizer_mass
        pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
        pekarHessianRealProfile_pos pekarHessianRealProfile_ae
        ((-2 : ℂ) • hessianRieszProduct pekarCenteredRepresentative
          pekarCenteredRepresentative_memLp_three (hessianRealFieldInclusion η)) := rfl

/-- The compact real response operator K given by the Gram form of the electronic response. -/
def responseOperator : F →L[ℝ] F :=
  realResponseGramOperator pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae pekarCenteredRepresentative
    pekarCenteredRepresentative_memLp_three

/-- The Pekar field Hessian H = 1 − K, with K the compact response. -/
def hessian : F →L[ℝ] F :=
  ContinuousLinearMap.id ℝ F - responseOperator

theorem hessian_apply (η : F) : hessian η = η - responseOperator η := rfl

theorem hessian_quadratic (η : F) :
    ⟪η, hessian η⟫_ℝ = ‖η‖ ^ 2 - ⟪η, responseOperator η⟫_ℝ := by
  rw [hessian_apply, inner_sub_right, real_inner_self_eq_norm_sq]

lemma responseOperator_gram (η ζ : F) :
    ⟪η, responseOperator ζ⟫_ℝ =
      (pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
        (electronResponse η) (electronResponse ζ)).re :=
  realResponseGramOperator_pairing pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae pekarCenteredRepresentative
    pekarCenteredRepresentative_memLp_three η ζ

lemma responseOperator_diagonal (η : F) :
    ⟪η, responseOperator η⟫_ℝ =
      pekarElectronForm pekarCenteredMinimizer (electronResponse η) :=
  realResponseGramOperator_diagonal pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae pekarCenteredRepresentative
    pekarCenteredRepresentative_memLp_three η

/-- The response operator K is positive, compact and has finite trace. -/
theorem responseOperator_traceEstimate :
    IsCompactOperator responseOperator ∧ responseOperator.IsPositive ∧
      responsePositiveTrace responseOperator ≠ (⊤ : ℝ≥0∞) :=
  responseTraceEstimate pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae pekarCenteredRepresentative
    pekarCenteredRepresentative_memLp_three pekarCenteredRepresentative_integrable
    pekarCenteredRepresentative_memLp_two

/-- Every orthonormal eigenvalue list of the response operator is
summable, counted with its vector multiplicities. The internal κ construction
and its separate three-translation-mode identity are not assumptions here. -/
theorem responseOperator_eigenvalues_summable
    (e : ℕ → F) (he : Orthonormal ℝ e) (lam : ℕ → ℝ)
    (hlam : ∀ j, responseOperator (e j) = lam j • e j) :
    (∀ j, 0 ≤ lam j) ∧ Summable lam ∧ (∑' j, lam j) ≤
      (responsePositiveTrace responseOperator).toReal :=
  realResponseGramOperator_eigenvalues_summable pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae pekarCenteredRepresentative
    pekarCenteredRepresentative_memLp_three pekarCenteredRepresentative_integrable
    pekarCenteredRepresentative_memLp_two e he lam hlam

end Spatial.Analysis

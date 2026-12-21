import ExcitationUpperBound.Pekar.Hessian.ResponseFieldTranslationBounds
import ExcitationUpperBound.Pekar.PhysicalFieldResponse
import ExcitationUpperBound.Trial.Electron.ElectronSobolevAmplificationComposition
import ExcitationUpperBound.Pekar.Field.FieldCorrectionBounds

/-! Phonon translations of the actual compact Pekar correction, including
every electron first derivative. The bound is uniform in both cutoffs. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial
open Analysis Bosons
set_option maxHeartbeats 1000000
variable {I J : Type*}
local notation "S" => pekarReducedInverseSquareRoot pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae
local notation "T" => pekarReducedInverseSquareRootH1 pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae

theorem pekarCorrectionPhysicalField_response_series
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0 < L)
    (u : PhononNumberGraph) :
    electronOperatorAmplification bF S (pekarCorrectionPhysicalField L hL u) =
      (-1/2 : ℂ) • pekarCutoffResponseFieldSeries L
        (fun i => pekarCutoffComplexBasis L i.val) (numberGraphToFormGraph u) := by
  change electronOperatorAmplification bF S
    ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
      (numberWeightedElectronField pekarComplexInternalProjection 0
        (pekarInteractionCutoffSmearing L hL)
        (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) u)) = _
  rw [numberWeightedElectronField_ambient_eq_products]
  exact pekarCutoffField_response_series bF L hL (numberGraphToFormGraph u)

/-- Exact factorization of the original correction through the response
series and the genuine bounded H¹ lift of sqrt(R). -/
theorem pekarCorrectionPhysicalSobolev_response_series
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0 < R) (L : ℝ) (hL : 0 < L) (u : PhononNumberGraph) :
    pekarCorrectionPhysicalSobolev bF R hR L hL u =
      (-1/2 : ℂ) • electronSobolevAmplification bF
        ((sobolevCutoffOperator 1 R hR).comp T)
        (pekarCutoffResponseFieldSeries L (fun i => pekarCutoffComplexBasis L i.val)
          (numberGraphToFormGraph u)) := by
  have hc : ((sobolevCutoffOperator 1 R hR).comp T).comp S =
      (sobolevCutoffOperator 1 R hR).comp pekarReducedElectronInverseSobolev := by
    rw [ContinuousLinearMap.comp_assoc,pekarReducedInverseSquareRootH1_comp_squareRoot]
    rfl
  change electronSobolevAmplification bF
    ((sobolevCutoffOperator 1 R hR).comp pekarReducedElectronInverseSobolev)
      (pekarCorrectionPhysicalField L hL u) = _
  rw [← hc, ← electronSobolevAmplification_comp]
  change electronSobolevAmplification bF ((sobolevCutoffOperator 1 R hR).comp T)
    (electronOperatorAmplification bF S (pekarCorrectionPhysicalField L hL u)) = _
  rw [pekarCorrectionPhysicalField_response_series,map_smul]

private theorem localizedSquareRootAmplification_uniform_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0 < R) (hR1 : 1 ≤ R) :
    ‖electronSobolevAmplification bF ((sobolevCutoffOperator 1 R hR).comp T)‖ ≤
      (Fintype.card (SobolevMultiIndex 1) : ℝ)*sobolevCutoffUniformConstant 1*‖T‖ := by
  apply (electronSobolevAmplification_norm_le bF _).trans
  have hc := ((sobolevCutoffOperator 1 R hR).opNorm_comp_le T).trans
    (mul_le_mul_of_nonneg_right (sobolevCutoffOperator_uniform_norm 1 R hR hR1) (norm_nonneg T))
  exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans_eq (by ring)

private theorem electronSobolevComponent_fiber_difference
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (A : OnePhonon →L[ℂ] SobolevWeakSpace 1) (U : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace)
    (F : Spatial.Bosons.ElectronPhononSpace) (β : SobolevMultiIndex 1) :
    amplify volume U ((electronSobolevAmplification bF A F).val β) -
      (electronSobolevAmplification bF A F).val β =
      (electronSobolevAmplification bF A (amplify volume U F-F)).val β := by
  rw [show amplify volume U = U.compLpL 2 volume from rfl,
    electronSobolevAmplification_component_map bF bF A U F β]
  rw [map_sub]
  rfl

/-- Every actual electron Sobolev component of u_R R Φ(Π₁h_L)ψΓ has
the required phonon-translation modulus. This includes the value and all
three first derivatives, with one constant independent of R and L. -/
theorem pekarCorrectionPhysicalSobolev_translation_bound :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
        (R : ℝ) (hR : 0 < R), 1 ≤ R → ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
      ∀ (u : PhononNumberGraph) (β : SobolevMultiIndex 1) (y : Spatial.EuclideanSpace3),
      ‖amplify volume (fockTranslation b y).toContinuousLinearEquiv.toContinuousLinearMap
        ((pekarCorrectionPhysicalSobolev bF R hR L hL u).val β) -
          (pekarCorrectionPhysicalSobolev bF R hR L hL u).val β‖ ≤
        C*(Real.sqrt L*‖y‖*‖numberGraphToFormGraph u‖ +
          ‖secondQuantizationNumberGraph b (oneBosonTranslation y) (numberGraphToFormGraph u) -
            numberGraphToFormGraph u‖) := by
  obtain ⟨C,hC,hresponse⟩ := pekarCutoffResponseFieldSeries_translation_bound (J := J)
  let K : ℝ := (Fintype.card (SobolevMultiIndex 1) : ℝ)*sobolevCutoffUniformConstant 1*‖T‖
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (sobolevCutoffUniformConstant_nonneg 1)) (norm_nonneg T)
  refine ⟨K*C,mul_nonneg hK hC,fun bF b R hR hR1 L hL hL1 u β y => ?_⟩
  let V := pekarCutoffResponseFieldSeries L (fun i => pekarCutoffComplexBasis L i.val)
    (numberGraphToFormGraph u)
  let A := (sobolevCutoffOperator 1 R hR).comp T
  let U := (fockTranslation b y).toContinuousLinearEquiv.toContinuousLinearMap
  have hnA : ‖electronSobolevAmplification bF A‖ ≤ K :=
    localizedSquareRootAmplification_uniform_norm bF R hR hR1
  have hv := hresponse L hL1 b y (numberGraphToFormGraph u)
  rw [pekarCorrectionPhysicalSobolev_response_series]
  change ‖amplify volume U ((-1/2 : ℂ) • (electronSobolevAmplification bF A V).val β) -
    (-1/2 : ℂ) • (electronSobolevAmplification bF A V).val β‖ ≤ _
  rw [map_smul, ← smul_sub, electronSobolevComponent_fiber_difference, norm_smul]
  calc
    _ ≤ ‖(electronSobolevAmplification bF A (amplify volume U V-V)).val β‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
    _ ≤ ‖electronSobolevAmplification bF A (amplify volume U V-V)‖ :=
      PiLp.norm_apply_le (electronSobolevAmplification bF A (amplify volume U V-V)).val β
    _ ≤ ‖electronSobolevAmplification bF A‖*‖amplify volume U V-V‖ :=
      (electronSobolevAmplification bF A).le_opNorm _
    _ ≤ K*(C*(Real.sqrt L*‖y‖*‖numberGraphToFormGraph u‖ +
        ‖secondQuantizationNumberGraph b (oneBosonTranslation y) (numberGraphToFormGraph u) -
          numberGraphToFormGraph u‖)) :=
      mul_le_mul hnA hv (norm_nonneg _) hK
    _ = _ := by ring

end Spatial

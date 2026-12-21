import ExcitationUpperBound.Pekar.Electron.ElectronIntegrableDerivatives
import ExcitationUpperBound.Pekar.Decay.ExponentialMoments
import ExcitationUpperBound.Trial.Electron.ElectronMultiplierAmplification
import ExcitationUpperBound.Pekar.Electron.ReducedInverseWeakForm

/-! Quantitative spatial localization from the genuine finite position
moment of the Pekar electron. A first moment gives the sufficient R⁻¹
tail; an exponential-tail estimate is unnecessary for the target rate. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

theorem spatialCutoff_complement_norm_le (R : ℝ) (hR : 0<R) (x : Spatial.EuclideanSpace3) :
    ‖((spatialCutoff R x-1 : ℝ) : ℂ)‖≤R⁻¹*‖x‖ := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (spatialCutoff_le_one R x))]
  by_cases hx : ‖x‖≤R
  · rw [spatialCutoff_eq_one hR hx]
    simp only [sub_self,neg_zero]
    exact mul_nonneg (inv_nonneg.mpr hR.le) (norm_nonneg _)
  · have hRnorm : 1≤R⁻¹*‖x‖ := by
      rw [inv_mul_eq_div]
      exact (one_le_div hR).mpr (le_of_not_ge hx)
    linarith [spatialCutoff_nonneg R x]

theorem pekarPositionWeighted_memLp :
    MemLp (fun x : Spatial.EuclideanSpace3 => (‖x‖ : ℂ)*pekarCenteredRepresentative x) 2 volume := by
  obtain ⟨A,hA,hbound⟩ := pekarElectronWord_exponential_bound []
  have hb (x : Spatial.EuclideanSpace3) :
      ‖pekarCenteredRepresentative x‖≤A*Real.exp (-pekarElectronDecayRate*‖x‖) := by
    simpa only [coordinateWordDerivative,List.map_nil,ContDiff.directionWordDerivative] using hbound x
  have hmoment := integrable_spatial_norm_pow_sq_of_exp_bound pekarCenteredRepresentative
    pekarCenteredRepresentative_contDiff.continuous 2 pekarElectronDecayRate_pos hA hb
  apply (memLp_two_iff_integrable_sq_norm
    (((Complex.continuous_ofReal.comp continuous_norm).mul
      pekarCenteredRepresentative_contDiff.continuous).aestronglyMeasurable)).mpr
  apply hmoment.congr
  filter_upwards [] with x
  change ‖x‖^2*‖pekarCenteredRepresentative x‖^2 =
    ‖(‖x‖ : ℂ)*pekarCenteredRepresentative x‖^2
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg x),mul_pow]

/-- The actual L² first position moment of the centered electron. -/
def pekarPositionWeighted : Spatial.OnePhonon :=
  pekarPositionWeighted_memLp.toLp (fun x => (‖x‖ : ℂ)*pekarCenteredRepresentative x)

theorem pekarPositionWeighted_ae :
    pekarPositionWeighted=ᵐ[volume] fun x => (‖x‖ : ℂ)*pekarCenteredRepresentative x :=
  pekarPositionWeighted_memLp.coeFn_toLp

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "EH" => Lp H 2 (volume : Measure Spatial.EuclideanSpace3)

theorem pekarControlledElectron_norm (F : EH) {D : ℝ}
    (hF : ∀ᵐ x ∂volume,‖F x‖≤D*‖pekarCenteredRepresentative x‖) : ‖F‖≤D := by
  have hn : ‖pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)‖=1 := by
    nlinarith [pekarCenteredMinimizer_mass,
      norm_nonneg (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))]
  have h : ‖F‖≤D*‖pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hF,pekarCenteredRepresentative_ae] with x hx hψ
    simpa only [hψ] using hx
  simpa only [hn,mul_one] using h

theorem pekarControlledElectron_cutoff_tail (R : ℝ) (hR : 0<R)
    (F G : EH) {D : ℝ} (hD : 0≤D)
    (hF : ∀ᵐ x ∂volume,‖F x‖≤D*‖pekarCenteredRepresentative x‖)
    (hG : G=ᵐ[volume] fun x => (spatialCutoff R x : ℂ) • F x) :
    ‖G-F‖≤(D*R⁻¹)*‖pekarPositionWeighted‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hF,hG,pekarPositionWeighted_ae,Lp.coeFn_sub G F] with x hfx hgx hpos hsub
  change (G-F) x=G x-F x at hsub
  rw [hsub,hgx]
  have hdiff : (spatialCutoff R x : ℂ) • F x-F x=
      ((spatialCutoff R x-1 : ℝ) : ℂ) • F x := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
  rw [hdiff,norm_smul,hpos,norm_mul]
  have hn : ‖(‖x‖ : ℂ)‖=‖x‖ := by simp
  rw [hn]
  exact (mul_le_mul (spatialCutoff_complement_norm_le R hR x) hfx (norm_nonneg _)
    (mul_nonneg (inv_nonneg.mpr hR.le) (norm_nonneg _))).trans_eq (by ring)

theorem pekarControlledElectron_amplified_cutoff_tail (b : HilbertBasis I ℂ H)
    (R : ℝ) (hR : 0<R) (F : EH) {D : ℝ} (hD : 0≤D)
    (hF : ∀ᵐ x ∂volume,‖F x‖≤D*‖pekarCenteredRepresentative x‖) :
    ‖electronOperatorAmplification b (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR) F-F‖≤
      (D*R⁻¹)*‖pekarPositionWeighted‖ :=
  pekarControlledElectron_cutoff_tail R hR F _ hD hF (electronOperatorAmplification_cutoff_ae b R hR F)

theorem pekarCenteredMinimizer_cutoff_tail (R : ℝ) (hR : 0<R) :
    ‖spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR
      (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) -
      pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)‖≤R⁻¹*‖pekarPositionWeighted‖ := by
  have hψ : ∀ᵐ x ∂volume,
      ‖pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1) x‖≤1*‖pekarCenteredRepresentative x‖ := by
    filter_upwards [pekarCenteredRepresentative_ae] with x hx
    simp [hx]
  have hcut := (spatialCutoffDerivativeMultiplier_ae (SobolevMultiIndex.zero 1) R hR
    (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))).symm
  simpa only [one_mul] using pekarControlledElectron_cutoff_tail R hR
    (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) _ zero_le_one hψ hcut

theorem electronOperatorAmplification_sub (b : HilbertBasis I ℂ H)
    (A B : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon) (F : EH) :
    electronOperatorAmplification b (A-B) F =
      electronOperatorAmplification b A F-electronOperatorAmplification b B F := by
  apply (electronCoefficientUnitary b).symm.injective
  apply lp.ext
  funext i
  simp only [map_sub,lp.coeFn_sub,Pi.sub_apply,electronOperatorAmplification_coordinates,
    ContinuousLinearMap.sub_apply]

theorem electronOperatorAmplification_id (b : HilbertBasis I ℂ H) (F : EH) :
    electronOperatorAmplification b (ContinuousLinearMap.id ℂ _) F=F := by
  apply (electronCoefficientUnitary b).symm.injective
  apply lp.ext
  funext i
  exact electronOperatorAmplification_coordinates b _ F i

theorem pekarGroundProjection_cutoff_tail_norm (R : ℝ) (hR : 0<R) :
    ‖(spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR).comp
      (pekarElectronGroundProjection pekarCenteredMinimizer)-
      pekarElectronGroundProjection pekarCenteredMinimizer‖≤R⁻¹*‖pekarPositionWeighted‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR
    (⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),f⟫_ℂ •
      pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) -
    ⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),f⟫_ℂ •
      pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)‖≤_
  rw [map_smul,← smul_sub,norm_smul]
  have hn : ‖pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)‖=1 := by
    nlinarith [pekarCenteredMinimizer_mass,
      norm_nonneg (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))]
  have hi : ‖⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),f⟫_ℂ‖≤‖f‖ := by
    simpa only [hn,one_mul] using norm_inner_le_norm (𝕜 := ℂ)
      (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) f
  exact (mul_le_mul hi (pekarCenteredMinimizer_cutoff_tail R hR) (norm_nonneg _) (norm_nonneg _)).trans_eq
    (mul_comm _ _)

theorem pekarControlledElectron_excitation_cutoff_tail (b : HilbertBasis I ℂ H)
    (R : ℝ) (hR : 0<R) (F : EH) {D : ℝ} (hD : 0≤D)
    (hF : ∀ᵐ x ∂volume,‖F x‖≤D*‖pekarCenteredRepresentative x‖) :
    ‖electronOperatorAmplification b (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR)
        (electronOperatorAmplification b (pekarElectronExcitationProjection pekarCenteredMinimizer) F) -
      electronOperatorAmplification b (pekarElectronExcitationProjection pekarCenteredMinimizer) F‖≤
      (2*D*R⁻¹)*‖pekarPositionWeighted‖ := by
  let C := spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR
  let P := pekarElectronGroundProjection pekarCenteredMinimizer
  have htail := pekarControlledElectron_amplified_cutoff_tail b R hR F hD hF
  have hproj : ‖electronOperatorAmplification b C (electronOperatorAmplification b P F)-
      electronOperatorAmplification b P F‖≤(R⁻¹*‖pekarPositionWeighted‖)*D := by
    rw [← ContinuousLinearMap.comp_apply,← electronOperatorAmplification_comp,
      ← electronOperatorAmplification_sub]
    exact ((electronOperatorAmplification b (C.comp P-P)).le_opNorm F).trans
      (mul_le_mul ((electronOperatorAmplification_norm_le b _).trans
        (pekarGroundProjection_cutoff_tail_norm R hR)) (pekarControlledElectron_norm F hF)
          (norm_nonneg _) (by positivity))
  have hQ : electronOperatorAmplification b (pekarElectronExcitationProjection pekarCenteredMinimizer) F=
      F-electronOperatorAmplification b P F := by
    rw [pekarElectronExcitationProjection,electronOperatorAmplification_sub,electronOperatorAmplification_id]
  rw [hQ,map_sub]
  have he : electronOperatorAmplification b C F-electronOperatorAmplification b C
      (electronOperatorAmplification b P F)-(F-electronOperatorAmplification b P F) =
      (electronOperatorAmplification b C F-F)-
        (electronOperatorAmplification b C (electronOperatorAmplification b P F)-
          electronOperatorAmplification b P F) := by abel
  change ‖electronOperatorAmplification b C F-electronOperatorAmplification b C
      (electronOperatorAmplification b P F)-(F-electronOperatorAmplification b P F)‖≤_
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add htail hproj).trans_eq (by ring))

end Spatial.Analysis

import ExcitationUpperBound.Trial.Correction.SelectedCorrectionTranslations
import ExcitationUpperBound.Trial.Electron.ElectronPairingFreezing
import ExcitationUpperBound.Trial.Electron.ElectronFrameDifferences

/-! Removal of the physical phase and phonon translation in the original
correction kinetic kernel, uniformly over the concrete selected trial space. -/
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial
open Analysis Bosons
variable {I J : Type*} [Countable I]
local notation "Vψ" => pekarPotentialCLM pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy

def pekarSelectedCorrectionGaussianConstant (n : ℕ) : ℝ :=
  4*(pekarCorrectionDampingBound (pekarTrialNumberDamping n))^2

theorem pekarSelectedCorrectionGaussianConstant_nonneg (n : ℕ) :
    0≤pekarSelectedCorrectionGaussianConstant n := by
  unfold pekarSelectedCorrectionGaussianConstant
  positivity

theorem pekarSelectedCorrection_component_gaussian_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ c : ℝ,0<c ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (A : OnePhonon →L[ℂ] OnePhonon) (L : ℝ) (hL : 0<L),1≤L →
      ∀ (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η) (v : Fin (n+1) → ℂ)
      (R : ℝ) (hR : 0<R),1≤R → ∀ (β γ : SobolevMultiIndex 1)
      (α : ℝ) (P y z t : Spatial.EuclideanSpace3),
      let G := pekarCorrectionPhysicalSobolev bF R hR L hL (a.numberTrialMap v)
      ‖electronUnitaryPairing
        ((Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)).trans (fockTranslation b z))
        (electronOperatorAmplification bF A (G.val β)) (electronTranslationL2 t (G.val γ))‖≤
        ‖A‖*pekarSelectedCorrectionGaussianConstant n*
          Real.exp (-c*α^2*min (‖y‖^2) 1)*‖a.physicalVector v‖^2 := by
  let r := pekarTrialNumberDamping n
  have hr0 : 0<r := pekarTrialNumberDamping_pos n
  have hr1 : r<1 := pekarTrialNumberDamping_lt_one n
  obtain ⟨c,hc,h⟩ := pekarCorrection_component_damping_bound (I := I) b r hr0 hr1
  refine ⟨c,hc,?_⟩
  intro bF A L hL hL1 ε η a v R hR hR1 β γ α P y z t
  obtain ⟨w,hw,hn⟩ := a.physicalVector_damping_preimage v
  have hΓ : numberDomainEmbedding 1 zero_le_one (a.numberTrialMap v)=numberDamping (r*r)
      (by rw [abs_mul,abs_of_pos hr0]; nlinarith) w := by
    rw [a.numberTrialMap_embedding]
    exact hw
  have hb := h bF A R hR hR1 L hL hL1 w (a.numberTrialMap v) hΓ β γ α P y z t
  have hn2 : ‖w‖^2≤4*‖a.physicalVector v‖^2 := by nlinarith [norm_nonneg w,norm_nonneg (a.physicalVector v)]
  exact hb.trans ((mul_le_mul_of_nonneg_left hn2
    (show 0≤‖A‖*(pekarCorrectionDampingBound r)^2*Real.exp (-c*α^2*min (‖y‖^2) 1) by positivity)).trans_eq
      (by dsimp only [pekarSelectedCorrectionGaussianConstant,r]; ring))

theorem pekarSelectedCorrection_component_freezing
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n r : ℕ) (hr : 0<r)
    {q : ℝ} (hq : 0≤q) (hq1 : q≤1) :
    ∃ c : ℝ,0<c ∧ ∃ C : ℝ,0≤C ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (A : OnePhonon →L[ℂ] OnePhonon) (L : ℝ) (hL : 0<L),1≤L →
      ∀ (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η) (v : Fin (n+1) → ℂ)
      (R : ℝ) (hR : 0<R),1≤R → ∀ (β γ : SobolevMultiIndex 1)
      (α : ℝ),0<α → ∀ P y : Spatial.EuclideanSpace3,
      let G := pekarCorrectionPhysicalSobolev bF R hR L hL (a.numberTrialMap v)
      ‖pekarPhysicalElectronPairing b α P y
          (electronOperatorAmplification bF A (G.val β)) (electronTranslationL2 y (G.val γ))-
        electronUnitaryPairing (Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y))
          (electronOperatorAmplification bF A (G.val β)) (electronTranslationL2 y (G.val γ))‖≤
      pekarWeylFreezingBound c C (pekarSelectedCorrectionGaussianConstant n)
        (1-(1/2:ℝ)/(r:ℝ)) q L α P y*‖A‖*‖a.physicalVector v‖^2 := by
  obtain ⟨c,hc,hkernel⟩ := pekarSelectedCorrection_component_gaussian_bound (I := I) b n
  obtain ⟨B,hB,htrans⟩ := pekarSelectedCorrection_translation_bound (I := I) (J := J) n r hr
  let C := B*pekarSelectedCorrectionNormBound n
  have hC : 0≤C := mul_nonneg hB (pekarSelectedCorrectionNormBound_nonneg n)
  refine ⟨c,hc,C,hC,?_⟩
  intro bF A L hL hL1 ε η a v R hR hR1 β γ α hα P y
  dsimp only
  let G := pekarCorrectionPhysicalSobolev bF R hR L hL (a.numberTrialMap v)
  let U := (fockTranslation b y).toContinuousLinearEquiv.toContinuousLinearMap
  have ht := htrans bF b L hL hL1 ε η a v R hR hR1 β y
  have hn := DFunLike.congr_fun (electronOperatorAmplification_naturality bF bF A U) (G.val β)
  change electronOperatorAmplification bF A (U.compLpL 2 volume (G.val β))=
    U.compLpL 2 volume (electronOperatorAmplification bF A (G.val β)) at hn
  have hleft : ‖U.compLpL 2 volume (electronOperatorAmplification bF A (G.val β))-
      electronOperatorAmplification bF A (G.val β)‖≤
      ‖A‖*(B*(Real.sqrt L*‖y‖)^(1-(1/2:ℝ)/(r:ℝ))*‖a.physicalVector v‖) := by
    rw [← hn,← map_sub]
    exact (electronOperatorAmplification_apply_norm_le bF A _).trans
      (mul_le_mul_of_nonneg_left ht (norm_nonneg A))
  have hright : ‖electronTranslationL2 y (G.val γ)‖≤
      pekarSelectedCorrectionNormBound n*‖a.physicalVector v‖ := by
    rw [LinearIsometry.norm_map]
    exact pekarSelectedCorrection_component_norm bF n L hL ε η a v R hR hR1 γ
  have hs : ‖U.compLpL 2 volume (electronOperatorAmplification bF A (G.val β))-
      electronOperatorAmplification bF A (G.val β)‖*‖electronTranslationL2 y (G.val γ)‖≤
      C*(Real.sqrt L*‖y‖)^(1-(1/2:ℝ)/(r:ℝ))*(‖A‖*‖a.physicalVector v‖^2) := by
    exact (mul_le_mul hleft hright (norm_nonneg _)
      (by positivity)).trans_eq (by dsimp only [C]; ring)
  have hf := pekarPhysicalElectronPairing_freezing_bound b
    (L := L) (p := 1-(1/2:ℝ)/(r:ℝ)) hα.ne' hC
    (pekarSelectedCorrectionGaussianConstant_nonneg n) (mul_nonneg (norm_nonneg A) (sq_nonneg _))
    hq hq1 P y (electronOperatorAmplification bF A (G.val β)) (electronTranslationL2 y (G.val γ)) hs
    (fun z => (hkernel bF A L hL hL1 ε η a v R hR hR1 β γ α P y z y).trans_eq (by ring))
  exact hf.trans_eq (by ring)

def pekarCorrectionElectronCoefficient (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L)
    (Γ : PhononNumberGraph) (α : ℝ) (P y : Spatial.EuclideanSpace3) : ℂ :=
  let G := pekarCorrectionPhysicalSobolev bF R hR L hL Γ
  pekarElectronFrameCoefficient bF (relativeFiberTranslation b P (pekarCoherentDisplacement α P) y)
    G (electronSobolevTranslation bF y G)

theorem pekarSelectedCorrectionElectron_freezing
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n r : ℕ) (hr : 0<r)
    {q : ℝ} (hq : 0≤q) (hq1 : q≤1) :
    ∃ c : ℝ,0<c ∧ ∃ C : ℝ,0≤C ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (L : ℝ) (hL : 0<L),1≤L → ∀ (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η)
      (v : Fin (n+1) → ℂ) (R : ℝ) (hR : 0<R),1≤R →
      ∀ (α : ℝ),0<α → ∀ P y : Spatial.EuclideanSpace3,
      ‖pekarCorrectionElectronCoefficient b bF R hR L hL (a.numberTrialMap v) α P y-
        pekarCorrectionElectronWeylCoefficient bF R hR L hL (a.numberTrialMap v) α P y‖≤
      pekarCenteredElectronFormBound*
        pekarWeylFreezingBound c C (pekarSelectedCorrectionGaussianConstant n)
          (1-(1/2:ℝ)/(r:ℝ)) q L α P y*‖a.physicalVector v‖^2 := by
  obtain ⟨c,hc,C,hC,h⟩ := pekarSelectedCorrection_component_freezing (I := I) b n r hr hq hq1
  refine ⟨c,hc,C,hC,?_⟩
  intro bF L hL hL1 ε η a v R hR hR1 α hα P y
  let H := pekarWeylFreezingBound c C (pekarSelectedCorrectionGaussianConstant n)
    (1-(1/2:ℝ)/(r:ℝ)) q L α P y*‖a.physicalVector v‖^2
  have hH : 0≤H := by
    dsimp only [H,pekarWeylFreezingBound]
    positivity [pekarPhaseCubicConstant_nonneg,pekarSelectedCorrectionGaussianConstant_nonneg n]
  have hf := pekarElectronFrameDifference_bound bF
    (relativeFiberTranslation b P (pekarCoherentDisplacement α P) y)
    (Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)).toContinuousLinearEquiv.toContinuousLinearMap
    (pekarCorrectionPhysicalSobolev bF R hR L hL (a.numberTrialMap v))
    (electronSobolevTranslation bF y (pekarCorrectionPhysicalSobolev bF R hR L hL (a.numberTrialMap v)))
    (H := H) ?_ ?_
  · exact hf.trans_eq (by dsimp only [H]; ring)
  · intro β
    rw [electronSobolevTranslation_component]
    have hb := h bF (ContinuousLinearMap.id ℂ OnePhonon) L hL hL1 ε η a v R hR hR1 β β α hα P y
    dsimp only at hb
    simp only [electronOperatorAmplification_id] at hb
    exact hb.trans ((le_of_eq (by dsimp only [H]; ring)).trans
      (mul_le_of_le_one_left hH ContinuousLinearMap.norm_id_le))
  · rw [electronSobolevTranslation_component]
    exact (h bF Vψ L hL hL1 ε η a v R hR hR1
      (SobolevMultiIndex.zero 1) (SobolevMultiIndex.zero 1) α hα P y).trans_eq
        (by dsimp only [H]; ring)

end Spatial

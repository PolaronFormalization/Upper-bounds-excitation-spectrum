import ExcitationUpperBound.Trial.Electron.ElectronDampedOperatorPairings
import ExcitationUpperBound.Fock.NumberWeightedElectronSobolevDomain
import ExcitationUpperBound.Fiber.TransformedCreationForms
import ExcitationUpperBound.Trial.Electron.ElectronFieldSandwich

/-! Exact ultraviolet integration by parts on arbitrary original weighted
H¹ sections. Gaussian localization is retained on both derivatives. -/
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis
open Bosons
local notation "WS" => ResidualElectronSobolevSpace PhononNumberFormGraph
local notation "ES" => ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace
local notation "emb" => numberDomainEmbedding (1/2) (by norm_num)
local notation "annForm" => transformedAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable zero_le_one unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "creForm" => transformedCreationForm unitConfigurationWeight
  unitConfigurationWeight_measurable zero_le_one unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "annMomentum" => transformedMomentumForm unitConfigurationWeight
  unitConfigurationWeight_measurable zero_le_one unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "creMomentum" => transformedCreationMomentumForm unitConfigurationWeight
  unitConfigurationWeight_measurable zero_le_one unitConfigurationWeight_bound unitConfigurationWeight_permutation

theorem electronAnnihilationForm_weightedSobolev
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (G K : WS) :
    annForm A y g (numberWeightedElectronSobolevFormInput G) (numberWeightedElectronSobolevFormInput K)=
      ⟪electronCreationSection A y g (G.val (SobolevMultiIndex.zero 1)),
        numberWeightedElectronSobolevComponent (SobolevMultiIndex.zero 1) K⟫_ℂ := by
  rw [transformedAnnihilationForm_apply,numberWeightedElectronSobolevFormInput_number]
  simpa only [freeFormDomainInclusion_apply,numberWeightedElectronSobolevFormInput_val,
    numberWeightedElectronSobolevComponent_apply,numberWeightedElectronSobolevAmbient_component,
    electronAnnihilationSection] using (electronCreationSection_annihilation_pairing A y g
    (G.val (SobolevMultiIndex.zero 1)) (K.val (SobolevMultiIndex.zero 1))).symm

theorem electronCreationForm_weightedSobolev
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (G K : WS) :
    creForm A y g (numberWeightedElectronSobolevFormInput G) (numberWeightedElectronSobolevFormInput K)=
      ⟪electronAnnihilationSection A y g (G.val (SobolevMultiIndex.zero 1)),
        numberWeightedElectronSobolevComponent (SobolevMultiIndex.zero 1) K⟫_ℂ := by
  rw [transformedCreationForm_apply,numberWeightedElectronSobolevFormInput_number]
  simpa only [freeFormDomainInclusion_apply,numberWeightedElectronSobolevFormInput_val,
    numberWeightedElectronSobolevComponent_apply,numberWeightedElectronSobolevAmbient_component,
    electronCreationSection] using (electronAnnihilationSection_creation_pairing A y g
    (G.val (SobolevMultiIndex.zero 1)) (K.val (SobolevMultiIndex.zero 1))).symm

theorem electronAnnihilationMomentumForm_weightedSobolev
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (j : Fin 3) (G K : WS) :
    annMomentum A y g j (numberWeightedElectronSobolevFormInput G) (numberWeightedElectronSobolevFormInput K)=
      Complex.I*(⟪electronCreationSection A y g (G.val (sobolevFirstIndex j)),
        numberWeightedElectronSobolevComponent (SobolevMultiIndex.zero 1) K⟫_ℂ+
      ⟪electronCreationSection A y g (G.val (SobolevMultiIndex.zero 1)),
        numberWeightedElectronSobolevComponent (sobolevFirstIndex j) K⟫_ℂ) := by
  rw [transformedMomentumForm_apply,numberWeightedElectronSobolevFormInput_momentum,
    numberWeightedElectronSobolevFormInput_momentum,
    numberWeightedElectronSobolevFormInput_number,numberWeightedElectronSobolevFormInput_number,
    inner_smul_left,inner_smul_right]
  change starRingEnd ℂ (-Complex.I)*⟪(emb).compLpL 2 volume (G.val (sobolevFirstIndex j)),
    electronAnnihilationSection A y g (K.val (SobolevMultiIndex.zero 1))⟫_ℂ-
    (-Complex.I)*⟪electronCreationSection A y g (G.val (SobolevMultiIndex.zero 1)),
      numberWeightedElectronSobolevComponent (sobolevFirstIndex j) K⟫_ℂ=_
  rw [← electronCreationSection_annihilation_pairing]
  simp only [map_neg,Complex.conj_I,neg_neg,numberWeightedElectronSobolevComponent_apply,
    numberWeightedElectronSobolevAmbient_component]
  ring

theorem electronCreationMomentumForm_weightedSobolev
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (j : Fin 3) (G K : WS) :
    creMomentum A y g j (numberWeightedElectronSobolevFormInput G) (numberWeightedElectronSobolevFormInput K)=
      Complex.I*(⟪electronAnnihilationSection A y g (G.val (sobolevFirstIndex j)),
        numberWeightedElectronSobolevComponent (SobolevMultiIndex.zero 1) K⟫_ℂ+
      ⟪electronAnnihilationSection A y g (G.val (SobolevMultiIndex.zero 1)),
        numberWeightedElectronSobolevComponent (sobolevFirstIndex j) K⟫_ℂ) := by
  rw [transformedCreationMomentumForm_apply,numberWeightedElectronSobolevFormInput_momentum,
    numberWeightedElectronSobolevFormInput_momentum,
    numberWeightedElectronSobolevFormInput_number,numberWeightedElectronSobolevFormInput_number,
    inner_smul_left,inner_smul_right]
  change starRingEnd ℂ (-Complex.I)*⟪(emb).compLpL 2 volume (G.val (sobolevFirstIndex j)),
    electronCreationSection A y g (K.val (SobolevMultiIndex.zero 1))⟫_ℂ-
    (-Complex.I)*⟪electronAnnihilationSection A y g (G.val (SobolevMultiIndex.zero 1)),
      numberWeightedElectronSobolevComponent (sobolevFirstIndex j) K⟫_ℂ=_
  rw [← electronAnnihilationSection_creation_pairing]
  simp only [map_neg,Complex.conj_I,neg_neg,numberWeightedElectronSobolevComponent_apply,
    numberWeightedElectronSobolevAmbient_component]
  ring

private theorem derivative_pairing_bound
    (G K : WS) (X Y : ES)
    (B : Spatial.Bosons.OneBoson → Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) → Spatial.Bosons.ElectronPhononSpace)
    {C : ℝ} (hC : 0≤C)
    (hb : ∀ (g : Spatial.Bosons.OneBoson) (β γ : SobolevMultiIndex 1),
      ‖⟪B g (G.val β),numberWeightedElectronSobolevComponent γ K⟫_ℂ‖≤C*‖g‖*‖X.val β‖*‖Y.val γ‖)
    (g : Spatial.Bosons.OneBoson) (j : Fin 3) :
    ‖⟪B g (G.val (sobolevFirstIndex j)),numberWeightedElectronSobolevComponent (SobolevMultiIndex.zero 1) K⟫_ℂ+
      ⟪B g (G.val (SobolevMultiIndex.zero 1)),numberWeightedElectronSobolevComponent (sobolevFirstIndex j) K⟫_ℂ‖≤
      2*C*‖g‖*‖X‖*‖Y‖ := by
  have h (β γ : SobolevMultiIndex 1) :
      ‖⟪B g (G.val β),numberWeightedElectronSobolevComponent γ K⟫_ℂ‖≤C*‖g‖*‖X‖*‖Y‖ := by
    apply (hb g β γ).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le X.val β)
      (mul_nonneg hC (norm_nonneg g))) (PiLp.norm_apply_le Y.val γ) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hC (norm_nonneg g)) (norm_nonneg X))
  exact (norm_add_le _ _).trans ((add_le_add (h _ _) (h _ _)).trans_eq (by ring))

theorem electronDamped_annihilation_band_bound {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr0 : 0<r) (hr1 : r<1)
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y t : Spatial.EuclideanSpace3) (f : Spatial.Bosons.OneBoson)
    (G K : WS) (X Y : ES)
    (hG : ∀ β,numberWeightedElectronSobolevComponent β G=
      (numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)).compLpL 2 volume (X.val β))
    (hK : ∀ β,numberWeightedElectronSobolevComponent β K=
      ((Spatial.Bosons.weylUnitary f).trans (fockTranslation b t)).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        ((numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)).compLpL 2 volume (Y.val β)))
    (c L M : ℝ) (hL : 0<L) (hLM : L≤M) :
    ‖annForm A y (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-
      physicalInverseNormCutoffSmearing c L hL)
      (numberWeightedElectronSobolevFormInput G) (numberWeightedElectronSobolevFormInput K)‖≤
      6*numberDampedFieldConstant r*‖A‖*(Real.sqrt (14*unitBallVolume)*|c|/Real.sqrt L)*
        Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2))*‖X‖*‖Y‖ := by
  let C := numberDampedFieldConstant r*‖A‖*Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2))
  have hC : 0≤C := by dsimp only [C]; positivity [numberDampedFieldConstant_nonneg hr0.le]
  have hb (g : Spatial.Bosons.OneBoson) (β γ : SobolevMultiIndex 1) :
      ‖⟪electronCreationSection A y g (G.val β),numberWeightedElectronSobolevComponent γ K⟫_ℂ‖≤
        C*‖g‖*‖X.val β‖*‖Y.val γ‖ := by
    rw [hK γ]
    exact (electronDamped_creation_weyl_bound b r hr0 hr1 A y g f t
      (G.val β) (X.val β) (Y.val γ) (hG β)).trans_eq (by dsimp only [C]; ring)
  rw [transformedAnnihilationForm_band _ _ _ _ _ A y c L M hL hLM]
  simp only [smul_apply,sum_apply,smul_eq_mul,norm_mul,norm_neg,Complex.norm_I,one_mul]
  apply (norm_sum_le _ _).trans
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin 3) _ =>
    derivative_pairing_bound G K X Y (electronCreationSection A y) hC hb
      (inverseNormCutoffDivergenceField c L M hL j) j)
  simp only [electronAnnihilationMomentumForm_weightedSobolev,norm_mul,Complex.norm_I,one_mul]
  apply hs.trans
  calc
    _ ≤ ∑ _j : Fin 3,2*C*(Real.sqrt (14*unitBallVolume)*|c|/Real.sqrt L)*‖X‖*‖Y‖ := by
      apply Finset.sum_le_sum
      intro j _
      gcongr
      exact inverseNormDivergenceField_norm_bound c L M hL j
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      dsimp only [C]
      ring

theorem electronDamped_creation_band_bound {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr0 : 0<r) (hr1 : r<1)
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y t : Spatial.EuclideanSpace3) (f : Spatial.Bosons.OneBoson)
    (G K : WS) (X Y : ES)
    (hG : ∀ β,numberWeightedElectronSobolevComponent β G=
      (numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)).compLpL 2 volume (X.val β))
    (hK : ∀ β,numberWeightedElectronSobolevComponent β K=
      ((Spatial.Bosons.weylUnitary f).trans (fockTranslation b t)).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        ((numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)).compLpL 2 volume (Y.val β)))
    (c L M : ℝ) (hL : 0<L) (hLM : L≤M) :
    ‖creForm A y (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-
      physicalInverseNormCutoffSmearing c L hL)
      (numberWeightedElectronSobolevFormInput G) (numberWeightedElectronSobolevFormInput K)‖≤
      6*numberDampedFieldConstant r*‖A‖*(Real.sqrt (14*unitBallVolume)*|c|/Real.sqrt L)*
        Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2))*‖X‖*‖Y‖ := by
  let C := numberDampedFieldConstant r*‖A‖*Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2))
  have hC : 0≤C := by dsimp only [C]; positivity [numberDampedFieldConstant_nonneg hr0.le]
  have hb (g : Spatial.Bosons.OneBoson) (β γ : SobolevMultiIndex 1) :
      ‖⟪electronAnnihilationSection A y g (G.val β),numberWeightedElectronSobolevComponent γ K⟫_ℂ‖≤
        C*‖g‖*‖X.val β‖*‖Y.val γ‖ := by
    rw [hK γ]
    exact (electronDamped_annihilation_weyl_bound b r hr0 hr1 A y g f t
      (G.val β) (X.val β) (Y.val γ) (hG β)).trans_eq (by dsimp only [C]; ring)
  rw [transformedCreationForm_band _ _ _ _ _ A y c L M hL hLM]
  simp only [smul_apply,sum_apply,smul_eq_mul,norm_mul,norm_neg,Complex.norm_I,one_mul]
  apply (norm_sum_le _ _).trans
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin 3) _ =>
    derivative_pairing_bound G K X Y (electronAnnihilationSection A y) hC hb
      (inverseNormCutoffDivergenceField c L M hL j) j)
  simp only [electronCreationMomentumForm_weightedSobolev,norm_mul,Complex.norm_I,one_mul]
  apply hs.trans
  calc
    _ ≤ ∑ _j : Fin 3,2*C*(Real.sqrt (14*unitBallVolume)*|c|/Real.sqrt L)*‖X‖*‖Y‖ := by
      apply Finset.sum_le_sum
      intro j _
      gcongr
      exact inverseNormDivergenceField_norm_bound c L M hL j
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      dsimp only [C]
      ring

end Spatial.Analysis

import ExcitationUpperBound.Trial.Electron.ElectronDampedSingularLimit
import ExcitationUpperBound.Pekar.PolarizedEnergyCompletion
import ExcitationUpperBound.Trial.DampedEnergyComponents

/-! Gaussian localization of the actual shifted singular interaction
between correction sections. The bound is uniform in both trial cutoffs
and uses the original singular form, with its physical coupling. -/
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial
open Analysis Bosons
local notation "WS" => ResidualElectronSobolevSpace PhononNumberFormGraph
local notation "ES" => ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace
local notation "cv" => dilationAmplitude (2*Real.pi)
local notation "singularForm" => weightedFullAlphaSingularHermitianForm unitConfigurationWeight
  unitConfigurationWeight_measurable zero_le_one unitConfigurationWeight_bound unitConfigurationWeight_permutation
variable {I J : Type*} [Countable I]

theorem pekarShiftedFullSpacePairing_field (α : ℝ) (hα : 1≤α) (φ : Spatial.Bosons.OneBoson) (G K : WS) :
    pekarShiftedFullSpacePairing α hα φ G K=
      singularForm α hα (-cv)
        (alphaFullFormGraphInput α (by linarith) (numberWeightedElectronSobolevFormInput G))
        (alphaFullFormGraphInput α (by linarith) (numberWeightedElectronSobolevFormInput K))+
      ((α⁻¹^2:ℝ):ℂ)*⟪(ordinaryFieldHalfMap ((α:ℂ) • φ)).compLpL 2 volume
        (G.val (SobolevMultiIndex.zero 1)),numberWeightedElectronSobolevComponent (SobolevMultiIndex.zero 1) K⟫_ℂ := by
  rw [numberWeightedElectronSobolevComponent_apply,numberWeightedElectronSobolevAmbient_component,
    electronConstantField_pairing]
  rfl

theorem pekarDamped_shifted_pairing_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr0 : 0<r) (hr1 : r<1)
    (t : Spatial.EuclideanSpace3) (f : Spatial.Bosons.OneBoson) (G K : WS) (X Y : ES)
    (hG : ∀ β,numberWeightedElectronSobolevComponent β G=
      (numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)).compLpL 2 volume (X.val β))
    (hK : ∀ β,numberWeightedElectronSobolevComponent β K=
      ((Spatial.Bosons.weylUnitary f).trans (fockTranslation b t)).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        ((numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)).compLpL 2 volume (Y.val β)))
    (α : ℝ) (hα : 1≤α) (φ : Spatial.Bosons.OneBoson) :
    ‖pekarShiftedFullSpacePairing α hα φ G K‖≤
      α⁻¹*(electronSingularGaussianConstant r (-cv)+numberDampedFieldConstant r*‖φ‖)*
        Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2))*‖X‖*‖Y‖ := by
  have hα0 : 0<α := by linarith
  have hs := electronDamped_original_singular_bound b r hr0 hr1 t f G K X Y hG hK α hα (-cv)
  have hf := electronDamped_constant_field_weyl_bound b r hr0 hr1 ((α:ℂ) • φ) f t
    (G.val (SobolevMultiIndex.zero 1)) (X.val (SobolevMultiIndex.zero 1))
    (Y.val (SobolevMultiIndex.zero 1)) (hG _)
  have hff : ‖⟪(ordinaryFieldHalfMap ((α:ℂ) • φ)).compLpL 2 volume (G.val (SobolevMultiIndex.zero 1)),
      numberWeightedElectronSobolevComponent (SobolevMultiIndex.zero 1) K⟫_ℂ‖≤
      numberDampedFieldConstant r*(α*‖φ‖)*Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2))*‖X‖*‖Y‖ := by
    rw [hK]
    apply hf.trans
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hα0.le]
    have hC : 0≤numberDampedFieldConstant r*(α*‖φ‖)*
        Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2)) := by
      positivity [numberDampedFieldConstant_nonneg hr0.le]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le X.val (SobolevMultiIndex.zero 1)) hC)
      (PiLp.norm_apply_le Y.val (SobolevMultiIndex.zero 1)) (norm_nonneg _)
      (mul_nonneg hC (norm_nonneg X))
  rw [pekarShiftedFullSpacePairing_field]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  apply (add_le_add hs (mul_le_mul_of_nonneg_left hff (sq_nonneg _))).trans_eq
  have hαi : α⁻¹^2*α=α⁻¹ := by field_simp
  calc
    _ = α⁻¹*electronSingularGaussianConstant r (-cv)*
          Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2))*‖X‖*‖Y‖+
        (α⁻¹^2*α)*numberDampedFieldConstant r*‖φ‖*
          Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2))*‖X‖*‖Y‖ := by ring
    _ = _ := by rw [hαi]; ring

def pekarCorrectionShiftedFieldCoefficient (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L)
    (Γ : PhononNumberGraph) (α : ℝ) (hα : 1≤α) (P y : Spatial.EuclideanSpace3) (φ : Spatial.Bosons.OneBoson) : ℂ :=
  let G := pekarCorrectionSobolevSection bF R hR L hL Γ
  pekarShiftedFullSpacePairing α hα φ G
    (electronRelativeNumberSection b (electronNumberGraphBasis bF) P
      (pekarCoherentDisplacement α P) y G)

theorem pekarCorrectionShiftedFieldCoefficient_gaussian_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr0 : 0<r) (hr1 : r<1) :
    ∃ c : ℝ,0<c ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (R : ℝ) (hR : 0<R),1≤R → ∀ (L : ℝ) (hL : 0<L),1≤L →
      ∀ (z : Spatial.Bosons.BosonicFockSpace) (Γ : PhononNumberGraph),
      numberDomainEmbedding 1 zero_le_one Γ=
        numberDamping ((r*r)*(r*r)) (by
          rw [abs_mul,abs_mul,abs_of_pos hr0]
          exact mul_le_one₀ (by nlinarith) (mul_nonneg hr0.le hr0.le) (by nlinarith)) z →
      ∀ (α : ℝ) (hα : 1≤α) (P y : Spatial.EuclideanSpace3) (φ : Spatial.Bosons.OneBoson),
      ‖pekarCorrectionShiftedFieldCoefficient b bF R hR L hL Γ α hα P y φ‖≤
        α⁻¹*(electronSingularGaussianConstant r (-cv)+numberDampedFieldConstant r*‖φ‖)*
          (pekarCorrectionDampingBound (r*r))^2*
          Real.exp (-c*α^2*min (‖y‖^2) 1)*‖z‖^2 := by
  have hr : |r|<1 := by rwa [abs_of_pos hr0]
  obtain ⟨c,hc,hsep⟩ := pekarRelativeField_gaussian_domination (numberDampingGaussianCoefficient_pos hr)
  refine ⟨c,hc,?_⟩
  intro bF R hR hR1 L hL hL1 z Γ hΓ α hα P y φ
  have hrr0 : 0<r*r := mul_pos hr0 hr0
  have hrr1 : r*r<1 := by nlinarith
  let G := pekarCorrectionSobolevSection bF R hR L hL Γ
  let K := electronRelativeNumberSection b (electronNumberGraphBasis bF) P
    (pekarCoherentDisplacement α P) y G
  let X := pekarCorrectionDampingPreimage bF R hR L hL (r*r) hrr0.le hrr1 z
  let Y := pekarDampedRelativeElectronPreimage bF α P y X
  have hG := pekarCorrection_damping_component bF R hR L hL (r*r) hrr0 hrr1 z Γ hΓ
  have hK := electronRelativeNumberSection_damping_component b bF α P y (r*r)
    (by rw [abs_of_pos hrr0]; exact hrr1.le) G X hG
  have h := pekarDamped_shifted_pairing_bound b r hr0 hr1 (-y)
    ((α:ℂ) • pekarRelativeField α P y) G K X Y hG hK α hα φ
  have hX : ‖X‖≤pekarCorrectionDampingBound (r*r)*‖z‖ :=
    pekarCorrectionDampingPreimage_sobolev_norm bF R hR hR1 L hL hL1 (r*r) hrr0.le hrr1 z
  have hY : ‖Y‖≤pekarCorrectionDampingBound (r*r)*‖z‖ := by
    rw [pekarDampedRelativeElectronPreimage_norm]
    exact hX
  apply h.trans
  calc
    _ ≤ α⁻¹*(electronSingularGaussianConstant r (-cv)+numberDampedFieldConstant r*‖φ‖)*
        Real.exp (-c*α^2*min (‖y‖^2) 1)*
        (pekarCorrectionDampingBound (r*r)*‖z‖)*(pekarCorrectionDampingBound (r*r)*‖z‖) := by
      have hα0 : 0≤α := by linarith
      gcongr
      all_goals first
        | positivity [electronSingularGaussianConstant_nonneg hr0.le (-cv),
            numberDampedFieldConstant_nonneg hr0.le,pekarCorrectionDampingBound_nonneg hrr0.le]
        | exact hX
        | exact hY
        | simpa only [neg_mul] using Real.exp_le_exp.mp (hsep α P y)
    _ = _ := by ring

end Spatial

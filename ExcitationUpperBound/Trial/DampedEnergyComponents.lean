import ExcitationUpperBound.Trial.Electron.ElectronDampedOperatorPairings
import ExcitationUpperBound.Trial.Translation.RelativeElectronSobolevBounds
import ExcitationUpperBound.Energy.Correction.CorrectionDamping
import ExcitationUpperBound.Trial.Translation.RelativeFieldBounds
import ExcitationUpperBound.Trial.Electron.ElectronWeylBounds

/-! Exact damped representations of the actual translated correction
sections, and Gaussian control of their original number-form energy. -/
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial
open Analysis Bosons
local notation "ES" => ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace
local notation "WS" => ResidualElectronSobolevSpace PhononNumberFormGraph
variable {I J : Type*} [Countable I]

theorem pekarRelativeField_gaussian_domination {d : ℝ} (hd : 0<d) :
    ∃ c : ℝ,0<c ∧ ∀ (α : ℝ) (P y : Spatial.EuclideanSpace3),
      Real.exp (-d*‖(α:ℂ) • pekarRelativeField α P y‖^2)≤
        Real.exp (-c*α^2*min (‖y‖^2) 1) := by
  obtain ⟨c₀,hc₀,hsep⟩ := pekarRelativeField_global_lower
  refine ⟨d*c₀,mul_pos hd hc₀,fun α P y => ?_⟩
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (hsep α P y) (mul_nonneg hd.le (sq_nonneg α))
  nlinarith only [h]

theorem pekarRelativePhase_scalar_norm (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    ‖Complex.exp (Complex.I*(pekarRelativePhase α P y:ℂ))‖=1 := by
  rw [Complex.norm_exp]
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_self,Real.exp_zero]

theorem relativeFiberTranslation_pekar_compLpL (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (P y : Spatial.EuclideanSpace3) (F : Spatial.Bosons.ElectronPhononSpace) :
    (relativeFiberTranslation b P (pekarCoherentDisplacement α P) y).compLpL 2 volume F=
      ((Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)).trans (fockTranslation b (-y))).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        (Complex.exp (Complex.I*(pekarRelativePhase α P y:ℂ)) • F) := by
  let W := ((Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)).trans (fockTranslation b (-y))).toContinuousLinearEquiv.toContinuousLinearMap
  let ω := Complex.exp (Complex.I*(pekarRelativePhase α P y:ℂ))
  apply Lp.ext
  filter_upwards [(relativeFiberTranslation b P (pekarCoherentDisplacement α P) y).coeFn_compLpL F,
    W.coeFn_compLpL (ω • F),Lp.coeFn_smul ω F] with x hR hW hω
  rw [hR,hW,hω,Pi.smul_apply,map_smul]
  exact relativeFiberTranslation_pekar b α P y (F x)

def pekarDampedRelativeElectronPreimage (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (P y : Spatial.EuclideanSpace3) (X : ES) : ES :=
  Complex.exp (Complex.I*(pekarRelativePhase α P y:ℂ)) • electronSobolevTranslation bF y X

theorem pekarDampedRelativeElectronPreimage_component (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (P y : Spatial.EuclideanSpace3) (X : ES) (β : SobolevMultiIndex 1) :
    (pekarDampedRelativeElectronPreimage bF α P y X).val β=
      Complex.exp (Complex.I*(pekarRelativePhase α P y:ℂ)) • electronTranslationL2 y (X.val β) := by
  change Complex.exp (Complex.I*(pekarRelativePhase α P y:ℂ)) •
    (electronSobolevTranslation bF y X).val β=_
  rw [electronSobolevTranslation_component]

theorem pekarDampedRelativeElectronPreimage_norm (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (P y : Spatial.EuclideanSpace3) (X : ES) :
    ‖pekarDampedRelativeElectronPreimage bF α P y X‖=‖X‖ := by
  rw [pekarDampedRelativeElectronPreimage,norm_smul,pekarRelativePhase_scalar_norm,
    one_mul,electronSobolevTranslation_norm]

theorem electronRelativeNumberSection_damping_component
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (P y : Spatial.EuclideanSpace3) (r : ℝ) (hr : |r|≤1) (G : WS) (X : ES)
    (hG : ∀ β,numberWeightedElectronSobolevComponent β G=
      (numberDamping r hr).compLpL 2 volume (X.val β)) (β : SobolevMultiIndex 1) :
    numberWeightedElectronSobolevComponent β
      (electronRelativeNumberSection b (electronNumberGraphBasis bF) P
        (pekarCoherentDisplacement α P) y G)=
      ((Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)).trans (fockTranslation b (-y))).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        ((numberDamping r hr).compLpL 2 volume
          ((pekarDampedRelativeElectronPreimage bF α P y X).val β)) := by
  rw [electronRelativeNumberSection_ambient_component,hG,
    relativeFiberTranslation_pekar_compLpL,pekarDampedRelativeElectronPreimage_component,
    ← electronTranslationL2_map (numberDamping r hr) y (X.val β)]
  simp only [map_smul]

theorem pekarCorrection_damping_component
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L)
    (r : ℝ) (hr0 : 0<r) (hr1 : r<1) (z : Spatial.Bosons.BosonicFockSpace) (Γ : PhononNumberGraph)
    (hΓ : numberDomainEmbedding 1 zero_le_one Γ=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) z)
    (β : SobolevMultiIndex 1) :
    numberWeightedElectronSobolevComponent β (pekarCorrectionSobolevSection bF R hR L hL Γ)=
      (numberDamping r (by rw [abs_of_pos hr0]; exact hr1.le)).compLpL 2 volume
        ((pekarCorrectionDampingPreimage bF R hR L hL r hr0.le hr1 z).val β) := by
  rw [numberWeightedElectronSobolevComponent_apply,numberWeightedElectronSobolevAmbient_component,
    pekarCorrectionSobolevSection_component_ambient]
  exact (pekarCorrectionDampingPreimage_component bF R hR L hL r hr0 hr1 z Γ hΓ β).symm

def pekarCorrectionNumberCoefficient (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L)
    (Γ : PhononNumberGraph) (α : ℝ) (P y : Spatial.EuclideanSpace3) : ℂ :=
  let G := pekarCorrectionSobolevSection bF R hR L hL Γ
  let K := electronRelativeNumberSection b (electronNumberGraphBasis bF) P
    (pekarCoherentDisplacement α P) y G
  ⟪numberHalfMap.compLpL 2 volume (G.val (SobolevMultiIndex.zero 1)),
    numberHalfMap.compLpL 2 volume (K.val (SobolevMultiIndex.zero 1))⟫_ℂ

theorem pekarCorrectionNumberCoefficient_gaussian_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr0 : 0<r) (hr1 : r<1) :
    ∃ c : ℝ,0<c ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (R : ℝ) (hR : 0<R),1≤R → ∀ (L : ℝ) (hL : 0<L),1≤L →
      ∀ (z : Spatial.Bosons.BosonicFockSpace) (Γ : PhononNumberGraph),
      numberDomainEmbedding 1 zero_le_one Γ=
        numberDamping ((r*r)*(r*r)) (by
          rw [abs_mul,abs_mul,abs_of_pos hr0]
          exact mul_le_one₀ (by nlinarith) (mul_nonneg hr0.le hr0.le) (by nlinarith)) z →
      ∀ (α : ℝ) (P y : Spatial.EuclideanSpace3),
      ‖pekarCorrectionNumberCoefficient b bF R hR L hL Γ α P y‖≤
        numberDampingHalfConstant r*(pekarCorrectionDampingBound (r*r))^2*
          Real.exp (-c*α^2*min (‖y‖^2) 1)*‖z‖^2 := by
  have hr : |r|<1 := by rwa [abs_of_pos hr0]
  obtain ⟨c,hc,hsep⟩ := pekarRelativeField_gaussian_domination (numberDampingGaussianCoefficient_pos hr)
  refine ⟨c,hc,?_⟩
  intro bF R hR hR1 L hL hL1 z Γ hΓ α P y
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
  have h := electronDamped_number_form_weyl_bound b r hr0 hr1
    ((α:ℂ) • pekarRelativeField α P y) (-y)
    (G.val (SobolevMultiIndex.zero 1)) (K.val (SobolevMultiIndex.zero 1))
    (X.val (SobolevMultiIndex.zero 1)) (Y.val (SobolevMultiIndex.zero 1)) (hG _) (hK _)
  have hX : ‖X.val (SobolevMultiIndex.zero 1)‖≤pekarCorrectionDampingBound (r*r)*‖z‖ :=
    (PiLp.norm_apply_le X.val _).trans
      (pekarCorrectionDampingPreimage_sobolev_norm bF R hR hR1 L hL hL1 (r*r) hrr0.le hrr1 z)
  have hY : ‖Y.val (SobolevMultiIndex.zero 1)‖≤pekarCorrectionDampingBound (r*r)*‖z‖ := by
    apply (PiLp.norm_apply_le Y.val _).trans
    change ‖Y‖≤_
    rw [pekarDampedRelativeElectronPreimage_norm]
    exact pekarCorrectionDampingPreimage_sobolev_norm bF R hR hR1 L hL hL1 (r*r) hrr0.le hrr1 z
  apply h.trans
  calc
    _ ≤ numberDampingHalfConstant r*Real.exp (-c*α^2*min (‖y‖^2) 1)*
        (pekarCorrectionDampingBound (r*r)*‖z‖)*(pekarCorrectionDampingBound (r*r)*‖z‖) := by
      gcongr
      all_goals first
        | positivity [numberDampingHalfConstant_nonneg r,pekarCorrectionDampingBound_nonneg (mul_nonneg hr0.le hr0.le)]
        | exact hX
        | exact hY
        | simpa only [neg_mul] using Real.exp_le_exp.mp (hsep α P y)
    _ = _ := by ring

end Spatial

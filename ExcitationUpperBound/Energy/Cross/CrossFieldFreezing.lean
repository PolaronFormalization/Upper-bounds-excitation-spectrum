import ExcitationUpperBound.Trial.Electron.ElectronPairingFreezing
import ExcitationUpperBound.Trial.SquareRootResponseTranslation
import ExcitationUpperBound.Energy.Cross.CrossResponseGraphs
import ExcitationUpperBound.Pekar.LocalizedSquareRootFieldEnvelope

/-! Uniform Gaussian localization and quantitative removal of the relative
phase and phonon translation in the actual mixed field kernel. -/
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Spatial
open Analysis Bosons
variable {I J : Type*}

def pekarCrossLocalizedDampingConstant (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (r : ℝ) : ℝ :=
  (r+r⁻¹)*pekarLocalizedSquareRootFieldConstant A*numberDampingHalfConstant r

theorem pekarCrossLocalizedDampingConstant_nonneg (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    {r : ℝ} (hr : 0≤r) : 0≤pekarCrossLocalizedDampingConstant A r := by
  unfold pekarCrossLocalizedDampingConstant
  positivity [pekarLocalizedSquareRootFieldConstant_nonneg A,numberDampingHalfConstant_nonneg r]

def pekarCrossGaussianConstant (n : ℕ) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) : ℝ :=
  4*pekarSquareRootResponseDampingConstant (pekarTrialNumberDamping n)*
    pekarCrossLocalizedDampingConstant A (pekarTrialNumberDamping n)

theorem pekarCrossGaussianConstant_nonneg (n : ℕ) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) :
    0≤pekarCrossGaussianConstant n A := by
  unfold pekarCrossGaussianConstant
  positivity [pekarSquareRootResponseDampingConstant_nonneg (pekarTrialNumberDamping_pos n).le,
    pekarCrossLocalizedDampingConstant_nonneg A (pekarTrialNumberDamping_pos n).le]

theorem pekarSelectedCrossResponse_gaussian_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) :
    ∃ c : ℝ,0<c ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (L : ℝ) (hL : 0<L),1≤L → ∀ (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η)
      (v : Fin (n+1) → ℂ) (R : ℝ) (hR : 0<R),1≤R →
      ∀ (M : ℝ) (hM : 0<M),1≤M → ∀ (α : ℝ) (P y z t : Spatial.EuclideanSpace3),
      ‖electronUnitaryPairing
        ((Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)).trans (fockTranslation b z))
        (pekarSquareRootResponse bF L hL (a.numberTrialMap v))
        (pekarLocalizedSquareRootField bF A R hR t 0 M hM (a.trialMap v))‖≤
        pekarCrossGaussianConstant n A*Real.exp (-c*α^2*min (‖y‖^2) 1)*‖a.physicalVector v‖^2 := by
  let r := pekarTrialNumberDamping n
  have hr0 : 0<r := pekarTrialNumberDamping_pos n
  have hr1 : r<1 := pekarTrialNumberDamping_lt_one n
  obtain ⟨c,hc,h⟩ := pekarElectronWeyl_damping_bound b r (by rw [abs_of_pos hr0]; exact hr1)
  refine ⟨c,hc,fun bF L hL hL1 ε η a v R hR hR1 M hM hM1 α P y z t => ?_⟩
  obtain ⟨w,hw,hnw⟩ := a.physicalVector_damping_preimage v
  have hΓ : numberDomainEmbedding 1 zero_le_one (a.numberTrialMap v)=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) w := by
    rw [a.numberTrialMap_embedding]
    exact hw
  have hh : numberDomainEmbedding (1/2) (by norm_num) (a.trialMap v)=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) w := hw
  let V := pekarSquareRootResponseDampingPreimage bF L hL r hr0.le hr1 w
  let U := pekarLocalizedSquareRootFieldDampingPreimage bF A R hR t 0 M hM r hr0.le hr1 w
  have hk := h α P y z V U
  rw [pekarSquareRootResponseDampingPreimage_identity bF L hL r hr0 hr1 w _ hΓ,
    pekarLocalizedSquareRootFieldDampingPreimage_identity bF A R hR t 0 M hM r hr0 hr1 w _ hh] at hk
  have hV : ‖V‖≤2*pekarSquareRootResponseDampingConstant r*‖a.physicalVector v‖ :=
    (pekarSquareRootResponseDampingPreimage_norm bF L hL hL1 r hr0.le hr1 w).trans
      ((mul_le_mul_of_nonneg_left hnw (pekarSquareRootResponseDampingConstant_nonneg hr0.le)).trans_eq (by ring))
  have hU : ‖U‖≤2*pekarCrossLocalizedDampingConstant A r*‖a.physicalVector v‖ :=
    (pekarLocalizedSquareRootFieldDampingPreimage_norm bF A R hR hR1 t 0 M hM hM1 r hr0.le hr1 w).trans
      ((mul_le_mul_of_nonneg_left hnw (pekarCrossLocalizedDampingConstant_nonneg A hr0.le)).trans_eq (by ring))
  exact hk.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hV (Real.exp_pos _).le) hU
    (norm_nonneg U) (by positivity [pekarSquareRootResponseDampingConstant_nonneg hr0.le])).trans_eq
      (by dsimp only [pekarCrossGaussianConstant,r]; ring))

/-- The frozen field kernel keeps the exact Weyl displacement and exact
translated electron sandwich, removing only phase and phonon translation. -/
def pekarFrozenCrossFieldKernel
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0<R)
    (L : ℝ) (hL : 0<L) (M : ℝ) (hM : 0<M) (Γ : PhononNumberGraph)
    (y : Spatial.EuclideanSpace3) : ℂ :=
  conj (electronUnitaryPairing (Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P (-y)))
    (pekarSquareRootResponse bF L hL Γ)
    (pekarLocalizedSquareRootField bF A R hR (-y) 0 M hM (numberGraphToFormGraph Γ)))

/-- Fully specialized physical cross-field freezing; no trial momentum,
number or damping assumptions remain. The arbitrary projection includes
both the internal and translation-mode branches. -/
theorem pekarSelectedCrossField_freezing [Countable I]
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n r : ℕ) (hr : 0<r)
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) {q : ℝ} (hq : 0≤q) (hq1 : q≤1) :
    ∃ c : ℝ,0<c ∧ ∃ C : ℝ,0≤C ∧
      ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0<L),1≤L →
      ∀ (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η) (v : Fin (n+1) → ℂ)
      (R : ℝ) (hR : 0<R),1≤R → ∀ (M : ℝ) (hM : 0<M),1≤M →
      ∀ (α : ℝ),0<α → ∀ P y : Spatial.EuclideanSpace3,
      ‖pekarCrossFieldKernel b bF A α P R hR L hL M hM (a.numberTrialMap v) y-
        pekarFrozenCrossFieldKernel bF A α P R hR L hL M hM (a.numberTrialMap v) y‖≤
      pekarWeylFreezingBound c C (pekarCrossGaussianConstant n A)
        (1-(1/2:ℝ)/(r:ℝ)) q L α P y*‖a.physicalVector v‖^2 := by
  obtain ⟨c,hc,hkernel⟩ := pekarSelectedCrossResponse_gaussian_bound (I := I) b n A
  obtain ⟨B,hB,htrans⟩ := pekarSelectedSquareRootResponse_translation_bound (I := I) (J := J) n r hr
  let N := finiteSqueezedTrialNumberHalfConstant pekarTrialSqueezingGap pekarResponseTraceBound
    (pekarTrialParticleBound n)
  have hN : 0≤N := Real.sqrt_nonneg _
  let C := B*pekarLocalizedSquareRootFieldConstant A*N
  have hC : 0≤C := by dsimp only [C]; positivity [pekarLocalizedSquareRootFieldConstant_nonneg A]
  refine ⟨c,hc,C,hC,fun bF L hL hL1 ε η a v R hR hR1 M hM hM1 α hα P y => ?_⟩
  have hform : numberGraphToFormGraph (a.numberTrialMap v)=a.trialMap v :=
    finiteSqueezedNumberTrialMap_form a.basis a.weight a.weight_lt_one a.occupation v
  rw [pekarCrossFieldKernel_reversed,pekarFrozenCrossFieldKernel,← map_sub,Complex.norm_conj,hform]
  have h := pekarPhysicalElectronPairing_freezing_bound b (c := c) (p := 1-(1/2:ℝ)/(r:ℝ))
    (L := L) hα.ne' hC
    (pekarCrossGaussianConstant_nonneg n A) (sq_nonneg ‖a.physicalVector v‖) hq hq1
    P (-y) (pekarSquareRootResponse bF L hL (a.numberTrialMap v))
    (pekarLocalizedSquareRootField bF A R hR (-y) 0 M hM (a.trialMap v))
  have ht := htrans bF b L hL hL1 ε η a v (-y)
  have hu := (pekarLocalizedSquareRootField_norm bF A R hR hR1 (-y) 0 M hM hM1 (a.trialMap v)).trans
    (mul_le_mul_of_nonneg_left (a.trialMap_numberHalf_norm_le v)
      (pekarLocalizedSquareRootFieldConstant_nonneg A))
  have hs : ‖(fockTranslation b (-y)).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
      (pekarSquareRootResponse bF L hL (a.numberTrialMap v))-
        pekarSquareRootResponse bF L hL (a.numberTrialMap v)‖*
      ‖pekarLocalizedSquareRootField bF A R hR (-y) 0 M hM (a.trialMap v)‖≤
      C*(Real.sqrt L*‖-y‖)^(1-(1/2:ℝ)/(r:ℝ))*‖a.physicalVector v‖^2 := by
    exact (mul_le_mul ht hu (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [C,N]; ring)
  exact (h hs (fun z => hkernel bF L hL hL1 ε η a v R hR hR1 M hM hM1 α P (-y) z (-y))).trans_eq
    (by simp only [pekarWeylFreezingBound,norm_neg])

end Spatial

import ExcitationUpperBound.Energy.Correction.CorrectionWeylCoefficients
import ExcitationUpperBound.Energy.Correction.CorrectionGaussianLocalization
import ExcitationUpperBound.Trial.Correction.CorrectionElectronCoefficient
import ExcitationUpperBound.Analysis.LocalizedCoherentGraphs

/-! The actual centered electron form with a physical residual frame.
The local correction kernel has the literal cutoff response as its leading
coefficient after the proved mass Gaussian comparison. -/
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory
open scoped InnerProductSpace BigOperators
namespace Spatial
open Analysis Bosons
variable {I : Type*} [Countable I]
local notation "Vψ" => pekarPotentialCLM pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy

def pekarElectronFrameCoefficient (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (A : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace)
    (G K : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) : ℂ :=
  pekarElectronVectorSesq bF pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy G (residualElectronSobolevMap A K)

def pekarCenteredElectronFormBound : ℝ := 3+|3*pekarMassEnergy 1|+‖Vψ‖

theorem pekarCenteredElectronFormBound_nonneg : 0≤pekarCenteredElectronFormBound := by
  unfold pekarCenteredElectronFormBound
  positivity

theorem pekarElectronFrameCoefficient_error_bound
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (A : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace)
    (G K : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace)
    (c : ℂ) {H : ℝ}
    (hcoord : ∀ β : SobolevMultiIndex 1,
      ‖⟪G.val β,A.compLpL 2 volume (K.val β)⟫_ℂ-c*⟪G.val β,K.val β⟫_ℂ‖≤H)
    (hpotential :
      ‖⟪electronOperatorAmplification bF Vψ (G.val (SobolevMultiIndex.zero 1)),
          A.compLpL 2 volume (K.val (SobolevMultiIndex.zero 1))⟫_ℂ-
        c*⟪electronOperatorAmplification bF Vψ (G.val (SobolevMultiIndex.zero 1)),
          K.val (SobolevMultiIndex.zero 1)⟫_ℂ‖≤‖Vψ‖*H) :
    ‖pekarElectronFrameCoefficient bF A G K-
      c*pekarElectronVectorSesq bF pekarCenteredMinimizer pekarCenteredMinimizer_mass
        pekarCenteredMinimizer_energy G K‖≤pekarCenteredElectronFormBound*H := by
  let d (β : SobolevMultiIndex 1) :=
    ⟪G.val β,A.compLpL 2 volume (K.val β)⟫_ℂ-c*⟪G.val β,K.val β⟫_ℂ
  let p := ⟪electronOperatorAmplification bF Vψ (G.val (SobolevMultiIndex.zero 1)),
      A.compLpL 2 volume (K.val (SobolevMultiIndex.zero 1))⟫_ℂ-
    c*⟪electronOperatorAmplification bF Vψ (G.val (SobolevMultiIndex.zero 1)),
      K.val (SobolevMultiIndex.zero 1)⟫_ℂ
  have he : pekarElectronFrameCoefficient bF A G K-
      c*pekarElectronVectorSesq bF pekarCenteredMinimizer pekarCenteredMinimizer_mass
        pekarCenteredMinimizer_energy G K=
      (∑ j : Fin 3,d (sobolevFirstIndex j))-
        ((3*pekarMassEnergy 1 : ℝ):ℂ)*d (SobolevMultiIndex.zero 1)-p := by
    dsimp only [pekarElectronFrameCoefficient,pekarElectronVectorSesq,
      residualElectronSobolevMap,d,p]
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  rw [he]
  calc
    _ ≤ ‖∑ j : Fin 3,d (sobolevFirstIndex j)‖+
        ‖((3*pekarMassEnergy 1 : ℝ):ℂ)*d (SobolevMultiIndex.zero 1)‖+‖p‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (∑ j : Fin 3,‖d (sobolevFirstIndex j)‖)+
        |3*pekarMassEnergy 1| * ‖d (SobolevMultiIndex.zero 1)‖+‖p‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact add_le_add (add_le_add
        (norm_sum_le Finset.univ (fun j : Fin 3 => d (sobolevFirstIndex j))) le_rfl) le_rfl
    _ ≤ (∑ _j : Fin 3,H)+|3*pekarMassEnergy 1| * H+‖Vψ‖*H :=
      add_le_add (add_le_add (Finset.sum_le_sum (fun j _ => hcoord _))
        (mul_le_mul_of_nonneg_left (hcoord _) (abs_nonneg _))) hpotential
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
                unfold pekarCenteredElectronFormBound
                ring

/-- The literal electron correction coefficient with only the relative Weyl unitary. -/
def pekarCorrectionElectronWeylCoefficient
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph)
    (α : ℝ) (P y : Spatial.EuclideanSpace3) : ℂ :=
  let G := pekarCorrectionPhysicalSobolev bF R hR L hL Γ
  pekarElectronFrameCoefficient bF
    (Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)).toContinuousLinearEquiv.toContinuousLinearMap
    G (electronSobolevTranslation bF y G)

theorem pekarCorrectionElectronWeylCoefficient_gaussian_error
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0<R) (hR1 : 1≤R) (L : ℝ) (hL : 0<L) (hL1 : 1≤L)
    (r : ℝ) (hr0 : 0<r) (hr1 : r<1) (z : Spatial.Bosons.BosonicFockSpace) (Γ : PhononNumberGraph)
    (hΓ : numberDomainEmbedding 1 zero_le_one Γ=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) z)
    {α : ℝ} (hα : 0<α) (P y : Spatial.EuclideanSpace3)
    (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α) (hy : ‖y‖≤pekarTranslationVacuumRadius)
    (hΓvac : ordinaryAnnihilationHalfMap
      ((α:ℂ) • pekarComplexTranslationProjection (pekarRelativeField α P y))
      (numberGraphToFormGraph Γ)=0) :
    let G := pekarCorrectionPhysicalSobolev bF R hR L hL Γ
    ‖pekarCorrectionElectronWeylCoefficient bF R hR L hL Γ α P y-
      (Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2):ℂ)*
        pekarElectronVectorSesq bF pekarCenteredMinimizer pekarCenteredMinimizer_mass
          pekarCenteredMinimizer_energy G (electronSobolevTranslation bF y G)‖≤
      pekarCenteredElectronFormBound*(pekarCorrectionNumberBound r)^2*
        pekarLocalWeylErrorPolynomial α y*
        Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)*‖z‖^2 := by
  dsimp only
  let H := (pekarCorrectionNumberBound r)^2*pekarLocalWeylErrorPolynomial α y*
    Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)*‖z‖^2
  have hH : 0≤H := by dsimp only [H]; positivity [pekarLocalWeylErrorPolynomial_nonneg hα.le y]
  have h := pekarElectronFrameCoefficient_error_bound bF
    (Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)).toContinuousLinearEquiv.toContinuousLinearMap
    (pekarCorrectionPhysicalSobolev bF R hR L hL Γ)
    (electronSobolevTranslation bF y (pekarCorrectionPhysicalSobolev bF R hR L hL Γ))
    (Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)) (H := H) ?_ ?_
  · exact h.trans_eq (by dsimp only [H]; ring)
  · intro β
    have hb := pekarCorrection_component_local_gaussian_error bF (ContinuousLinearMap.id ℂ OnePhonon)
      R hR hR1 L hL hL1 r hr0 hr1 z Γ hΓ β β hα P y hP hy hΓvac
    dsimp only at hb
    simp only [electronOperatorAmplification_id] at hb
    rw [electronSobolevTranslation_component]
    change _≤H
    apply hb.trans
    change ‖ContinuousLinearMap.id ℂ OnePhonon‖*_ * _ * _ * _≤_
    calc
      _ = ‖ContinuousLinearMap.id ℂ OnePhonon‖*H := by dsimp only [H]; ring
      _ ≤ H := mul_le_of_le_one_left hH ContinuousLinearMap.norm_id_le
  · have hb := pekarCorrection_component_local_gaussian_error bF Vψ
      R hR hR1 L hL hL1 r hr0 hr1 z Γ hΓ
      (SobolevMultiIndex.zero 1) (SobolevMultiIndex.zero 1) hα P y hP hy hΓvac
    dsimp only at hb
    rw [electronSobolevTranslation_component]
    exact hb.trans_eq (by dsimp only [H]; ring)

/-- The local leading correction coefficient is the original cutoff response,
with explicit cutoff and electron translation defects. -/
theorem pekarCorrectionElectronWeylCoefficient_response_error
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0<R) (hR1 : 1≤R) (L : ℝ) (hL : 0<L) (hL1 : 1≤L)
    (r : ℝ) (hr0 : 0<r) (hr1 : r<1) (z : Spatial.Bosons.BosonicFockSpace) (Γ : PhononNumberGraph)
    (hΓ : numberDomainEmbedding 1 zero_le_one Γ=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) z)
    {α : ℝ} (hα : 0<α) (P y : Spatial.EuclideanSpace3)
    (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α) (hy : ‖y‖≤pekarTranslationVacuumRadius)
    (hΓvac : ordinaryAnnihilationHalfMap
      ((α:ℂ) • pekarComplexTranslationProjection (pekarRelativeField α P y))
      (numberGraphToFormGraph Γ)=0) :
    ‖pekarCorrectionElectronWeylCoefficient bF R hR L hL Γ α P y-
      (Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2):ℂ)*
        (((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis L)
          (pekarCutoffResponseWeight L) (numberGraphToFormGraph Γ):ℝ):ℂ)‖≤
      pekarCenteredElectronFormBound*(pekarCorrectionNumberBound r)^2*
        pekarLocalWeylErrorPolynomial α y*
        Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)*‖z‖^2+
      Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)*
        (pekarCorrectionElectronCoefficientConstant*Real.sqrt L*(R⁻¹+‖y‖)*
          ‖numberGraphToFormGraph Γ‖^2) := by
  let G := pekarCorrectionPhysicalSobolev bF R hR L hL Γ
  let a := pekarElectronVectorSesq bF pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy G (electronSobolevTranslation bF y G)
  let c : ℂ := (Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2):ℂ)
  have h₁ := pekarCorrectionElectronWeylCoefficient_gaussian_error bF R hR hR1 L hL hL1
    r hr0 hr1 z Γ hΓ hα P y hP hy hΓvac
  have h₂ := pekarCorrection_electron_coefficient_bound bF R hR hR1 L hL hL1 Γ y
  have h₂' := mul_le_mul_of_nonneg_left h₂
    (Real.exp_pos (-pekarGaussianCoefficient*α^2*‖y‖^2)).le
  apply (norm_sub_le_norm_sub_add_norm_sub _ (c*a) _).trans
  apply add_le_add h₁
  rw [← mul_sub,norm_mul]
  simpa only [c,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] using h₂'

/-- Global Gaussian localization of the full centered electron form,
including any additional phonon and electron translation. -/
theorem pekarCorrectionElectronFrame_damping_bound {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr0 : 0<r) (hr1 : r<1) :
    ∃ c : ℝ,0<c ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (R : ℝ) (hR : 0<R),1≤R → ∀ (L : ℝ) (hL : 0<L),1≤L →
      ∀ (z : Spatial.Bosons.BosonicFockSpace) (Γ : PhononNumberGraph),
      numberDomainEmbedding 1 zero_le_one Γ=
        numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) z →
      ∀ (α : ℝ) (P y t v : Spatial.EuclideanSpace3),
      let G := pekarCorrectionPhysicalSobolev bF R hR L hL Γ
      ‖pekarElectronFrameCoefficient bF
        ((Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)).trans (fockTranslation b t)).toContinuousLinearEquiv.toContinuousLinearMap
        G (electronSobolevTranslation bF v G)‖≤
        pekarCenteredElectronFormBound*(pekarCorrectionDampingBound r)^2*
          Real.exp (-c*α^2*min (‖y‖^2) 1)*‖z‖^2 := by
  obtain ⟨c,hc,h⟩ := pekarCorrection_component_damping_bound (I := I) b r hr0 hr1
  refine ⟨c,hc,?_⟩
  intro bF R hR hR1 L hL hL1 z Γ hΓ α P y t v
  dsimp only
  let H := (pekarCorrectionDampingBound r)^2*
    Real.exp (-c*α^2*min (‖y‖^2) 1)*‖z‖^2
  have hH : 0≤H := by dsimp only [H]; positivity
  have he := pekarElectronFrameCoefficient_error_bound bF
    ((Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)).trans (fockTranslation b t)).toContinuousLinearEquiv.toContinuousLinearMap
    (pekarCorrectionPhysicalSobolev bF R hR L hL Γ)
    (electronSobolevTranslation bF v (pekarCorrectionPhysicalSobolev bF R hR L hL Γ))
    0 (H := H) ?_ ?_
  · simp only [zero_mul,sub_zero] at he
    exact he.trans_eq (by dsimp only [H]; ring)
  · intro β
    simp only [zero_mul,sub_zero,electronSobolevTranslation_component]
    have hb := h bF (ContinuousLinearMap.id ℂ OnePhonon) R hR hR1 L hL hL1
      z Γ hΓ β β α P y t v
    dsimp only at hb
    simp only [electronOperatorAmplification_id] at hb
    exact hb.trans ((le_of_eq (by dsimp only [H]; ring)).trans
      (mul_le_of_le_one_left hH ContinuousLinearMap.norm_id_le))
  · simp only [zero_mul,sub_zero,electronSobolevTranslation_component]
    exact (h bF Vψ R hR hR1 L hL hL1 z Γ hΓ
      (SobolevMultiIndex.zero 1) (SobolevMultiIndex.zero 1) α P y t v).trans_eq
        (by dsimp only [H]; ring)

end Spatial

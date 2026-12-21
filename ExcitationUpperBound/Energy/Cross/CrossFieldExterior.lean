import ExcitationUpperBound.Energy.Cross.CrossFieldFreezing
import ExcitationUpperBound.Variational.GramPowerBounds

/-! Integrable exterior bounds for every actual projected cross-field
kernel, including its original relative phase and phonon translation. -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Spatial
open Analysis Bosons
variable {I J : Type*}

theorem pekarPhysicalElectronPairing_norm
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P y : Spatial.EuclideanSpace3)
    (U V : Spatial.Bosons.ElectronPhononSpace) :
    ‖pekarPhysicalElectronPairing b α P y U V‖=
      ‖electronUnitaryPairing
        ((Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)).trans (fockTranslation b (-y))) U V‖ := by
  rw [pekarPhysicalElectronPairing_formula,norm_mul,Complex.norm_exp]
  simp

theorem pekarSelectedCrossField_global_envelope [Countable I]
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) :
    ∃ c : ℝ,0<c ∧ ∃ C : ℝ,0≤C ∧
      ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0<L),1≤L →
      ∀ (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η) (v : Fin (n+1) → ℂ)
      (R : ℝ) (hR : 0<R),1≤R → ∀ (M : ℝ) (hM : 0<M),1≤M →
      ∀ (α : ℝ) (P y : Spatial.EuclideanSpace3),
      ‖pekarCrossFieldKernel b bF A α P R hR L hL M hM (a.numberTrialMap v) y‖≤
        C*Real.exp (-c*α^2*min (‖y‖^2) 1)*Real.exp (pekarElectronDecayRate*R)*
          Real.exp (-(pekarElectronDecayRate/2)*‖y‖)*‖a.physicalVector v‖^2 := by
  let r := pekarTrialNumberDamping n
  have hr0 : 0<r := pekarTrialNumberDamping_pos n
  have hr1 : r<1 := pekarTrialNumberDamping_lt_one n
  obtain ⟨c,hc,hkernel⟩ := pekarElectronWeyl_damping_bound b r (by rw [abs_of_pos hr0]; exact hr1)
  obtain ⟨D,hD,hUbound⟩ := pekarLocalizedSquareRootFieldDampingPreimage_exterior_bound
    (I := I) A r hr0.le hr1
  let C := 4*pekarSquareRootResponseDampingConstant r*D
  have hC : 0≤C := by dsimp only [C]; positivity [pekarSquareRootResponseDampingConstant_nonneg hr0.le]
  refine ⟨c,hc,C,hC,fun bF L hL hL1 ε η a v R hR hR1 M hM hM1 α P y => ?_⟩
  obtain ⟨w,hw,hnw⟩ := a.physicalVector_damping_preimage v
  have hΓ : numberDomainEmbedding 1 zero_le_one (a.numberTrialMap v)=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) w := by
    rw [a.numberTrialMap_embedding]
    exact hw
  have hh : numberDomainEmbedding (1/2) (by norm_num) (numberGraphToFormGraph (a.numberTrialMap v))=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) w := by
    rw [numberGraphToFormGraph_embedding]
    exact hΓ
  let V := pekarSquareRootResponseDampingPreimage bF L hL r hr0.le hr1 w
  let U := pekarLocalizedSquareRootFieldDampingPreimage bF A R hR (-y) 0 M hM r hr0.le hr1 w
  have h := hkernel α P (-y) y V U
  rw [pekarSquareRootResponseDampingPreimage_identity bF L hL r hr0 hr1 w _ hΓ,
    pekarLocalizedSquareRootFieldDampingPreimage_identity bF A R hR (-y) 0 M hM r hr0 hr1 w _ hh,
    norm_neg] at h
  rw [pekarCrossFieldKernel_reversed,Complex.norm_conj]
  change ‖pekarPhysicalElectronPairing b α P (-y) _ _‖≤_
  rw [pekarPhysicalElectronPairing_norm,neg_neg]
  apply h.trans
  have hV : ‖V‖≤2*pekarSquareRootResponseDampingConstant r*‖a.physicalVector v‖ :=
    (pekarSquareRootResponseDampingPreimage_norm bF L hL hL1 r hr0.le hr1 w).trans
      ((mul_le_mul_of_nonneg_left hnw (pekarSquareRootResponseDampingConstant_nonneg hr0.le)).trans_eq (by ring))
  have hU : ‖U‖≤2*D*Real.exp (pekarElectronDecayRate*R)*
      Real.exp (-(pekarElectronDecayRate/2)*‖y‖)*‖a.physicalVector v‖ := by
    have h := hUbound bF R hR hR1 (-y) 0 M hM hM1 w
    rw [norm_neg] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hnw (by positivity :
      0≤D*Real.exp (pekarElectronDecayRate*R)*Real.exp (-(pekarElectronDecayRate/2)*‖y‖))).trans_eq (by ring))
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hV (Real.exp_pos _).le) hU
    (norm_nonneg U) (by positivity [pekarSquareRootResponseDampingConstant_nonneg hr0.le])).trans_eq
    (by dsimp only [C]; ring)

/-- A linear exponential cost is absorbed by half of a genuine Gaussian. -/
theorem exponential_linear_quadratic_bound (a α : ℝ) {b : ℝ} (hb : 0<b) :
    Real.exp (a*α-b*α^2)≤Real.exp (a^2/(2*b))*Real.exp (-(b/2)*α^2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : a*α-(b/2)*α^2≤a^2/(2*b) :=
    (le_div_iff₀ (by positivity : 0<2*b)).mpr (by nlinarith [sq_nonneg (b*α-a)])
  linarith

/-- A single fixed integrable envelope controls the full physical kernel
outside the translation-vacuum neighborhood at R=L=α. -/
theorem pekarSelectedCrossField_exterior_bound [Countable I]
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) :
    ∃ e : ℝ,0<e ∧ ∃ C : ℝ,0≤C ∧
      ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (α : ℝ) (hα : 1≤α)
      (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η) (v : Fin (n+1) → ℂ)
      (M : ℝ) (hM : 0<M),1≤M → ∀ P y : Spatial.EuclideanSpace3,
      pekarTranslationVacuumRadius≤‖y‖ →
      ‖pekarCrossFieldKernel b bF A α P α (lt_of_lt_of_le zero_lt_one hα)
        α (lt_of_lt_of_le zero_lt_one hα) M hM (a.numberTrialMap v) y‖≤
        C*Real.exp (-e*α^2)*Real.exp (-(pekarElectronDecayRate/2)*‖y‖)*‖a.physicalVector v‖^2 := by
  obtain ⟨c,hc,C,hC,h⟩ := pekarSelectedCrossField_global_envelope (I := I) b n A
  let d := c*pekarTranslationVacuumRadius^2
  have hd : 0<d := mul_pos hc (sq_pos_of_pos pekarTranslationVacuumRadius_pos)
  refine ⟨d/2,half_pos hd,C*Real.exp (pekarElectronDecayRate^2/(2*d)),by positivity,?_⟩
  intro bF α hα ε η a v M hM hM1 P y hy
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  have hsq : pekarTranslationVacuumRadius^2≤min (‖y‖^2) 1 := by
    apply le_min
    · nlinarith [pekarTranslationVacuumRadius_pos]
    · nlinarith [pekarTranslationVacuumRadius_pos,pekarTranslationVacuumRadius_le_one]
  have hrate : Real.exp (-c*α^2*min (‖y‖^2) 1)*Real.exp (pekarElectronDecayRate*α)≤
      Real.exp (pekarElectronDecayRate^2/(2*d))*Real.exp (-(d/2)*α^2) := by
    rw [← Real.exp_add]
    apply le_trans _ (exponential_linear_quadratic_bound pekarElectronDecayRate α hd)
    apply Real.exp_le_exp.mpr
    dsimp only [d]
    nlinarith only [mul_le_mul_of_nonneg_left hsq (mul_nonneg hc.le (sq_nonneg α))]
  have hh := h bF α hα0 hα ε η a v α hα0 hα M hM hM1 α P y
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrate hC)
    (show 0≤Real.exp (-(pekarElectronDecayRate/2)*‖y‖)*‖a.physicalVector v‖^2 by positivity)
  apply hh.trans
  convert hs using 1 <;> ring

end Spatial

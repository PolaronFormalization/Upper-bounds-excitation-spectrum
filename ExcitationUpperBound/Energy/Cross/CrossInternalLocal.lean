import ExcitationUpperBound.Energy.Cross.CrossFieldScale
import ExcitationUpperBound.Energy.Cross.CrossInternalGaussian
import ExcitationUpperBound.Pekar.PhysicalFieldResponse

/-! Local comparison of the full physical internal cross kernel with the
literal cutoff-response energy times the translation Gaussian. -/
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial
open Analysis Bosons
variable {I J : Type*}

def pekarCrossInternalGaussianReference (α L : ℝ) (Γ : PhononNumberGraph)
    (y : Spatial.EuclideanSpace3) : ℂ :=
  (Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2):ℂ)*
    (((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis L)
      (pekarCutoffResponseWeight L) (numberGraphToFormGraph Γ):ℝ):ℂ)

theorem pekarSquareRootResponse_norm_sq (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) :
    ‖pekarSquareRootResponse bF L hL Γ‖^2=
      (1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis L)
        (pekarCutoffResponseWeight L) (numberGraphToFormGraph Γ) :=
  pekarCorrectionPhysicalField_response_norm_sq bF L hL Γ

theorem pekarSelectedStrongToHalf_norm_sq {n : ℕ} {L ε η : ℝ}
    (a : PekarCutoffTrialSelection n L ε η) (v : Fin (n+1) → ℂ) :
    ‖numberGraphToFormGraph (a.numberTrialMap v)‖^2≤
      (pekarSelectedNumberHalfConstant n)^2*‖a.physicalVector v‖^2 := by
  have hform : numberGraphToFormGraph (a.numberTrialMap v)=a.trialMap v :=
    finiteSqueezedNumberTrialMap_form a.basis a.weight a.weight_lt_one a.occupation v
  rw [hform]
  exact (pow_le_pow_left₀ (norm_nonneg _) (a.trialMap_numberHalf_norm_le v) 2).trans_eq
    (by dsimp only [pekarSelectedNumberHalfConstant];ring)

theorem pekarCrossInternalGaussianReference_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (n : ℕ)
    (L : ℝ) (hL : 0<L) (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η)
    (v : Fin (n+1) → ℂ) (α : ℝ) (y : Spatial.EuclideanSpace3) :
    ‖pekarCrossInternalGaussianReference α L (a.numberTrialMap v) y‖≤
      (pekarResponseTraceBound*(pekarSelectedNumberHalfConstant n)^2)*
        Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)*‖a.physicalVector v‖^2 := by
  rw [pekarCrossInternalGaussianReference,← pekarSquareRootResponse_norm_sq bF L hL,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (pekarSquareRootResponse_norm bF L hL (a.numberTrialMap v)) 2
  rw [mul_pow,Real.sq_sqrt pekarResponseTraceBound_nonneg] at h
  have hh := h.trans (mul_le_mul_of_nonneg_left (pekarSelectedStrongToHalf_norm_sq a v)
    pekarResponseTraceBound_nonneg)
  exact (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans_eq (by ring)

theorem pekarSelectedCrossInternal_local_bound [Countable I]
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n r : ℕ) (hr : 0<r)
    {q : ℝ} (hq : 0≤q) (hq1 : q<1) :
    ∃ d : ℝ,0<d ∧ ∃ C : ℝ,0≤C ∧
      ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (α : ℝ) (hα : 1≤α)
      (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η) (v : Fin (n+1) → ℂ)
      (M : ℝ) (hM : 0<M),α≤M → ∀ P y : Spatial.EuclideanSpace3,
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α → ‖y‖≤pekarTranslationVacuumRadius →
      ‖pekarCrossFieldKernel b bF pekarComplexInternalProjection α P
          α (lt_of_lt_of_le zero_lt_one hα) α (lt_of_lt_of_le zero_lt_one hα)
          M hM (a.numberTrialMap v) y-
        pekarCrossInternalGaussianReference α α (a.numberTrialMap v) y‖≤
        C*α^(-((1-(1:ℝ)/(r:ℝ))*q)/2)*scaledGaussianEnvelope 6 d α y*‖a.physicalVector v‖^2 := by
  obtain ⟨c,hc,C,hC,hfreeze⟩ := pekarSelectedCrossField_matched_freezing (I := I)
    b n r hr pekarComplexInternalProjection hq hq1
  let d := min c (pekarGaussianCoefficient/2)
  have hd : 0<d := lt_min hc (half_pos pekarGaussianCoefficient_pos)
  let B := pekarCrossInternalGaussianConstant n*pekarLocalWeylScaleConstant
  let D := 2*pekarCrossCoefficientConstant*(pekarSelectedNumberHalfConstant n)^2
  have hB : 0≤B := by dsimp only [B];positivity [pekarCrossInternalGaussianConstant_nonneg n,pekarLocalWeylScaleConstant_nonneg]
  have hD : 0≤D := by dsimp only [D];positivity [pekarCrossCoefficientConstant_nonneg]
  refine ⟨d,hd,C+B+D,by positivity,?_⟩
  intro bF α hα ε η a v M hM hαM P y hP hy
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  have hM1 := hα.trans hαM
  let t := (1-(1:ℝ)/(r:ℝ))*q
  have ht1 : t≤1 := (mul_le_mul (sub_le_self 1 (by positivity)) hq1.le hq zero_le_one).trans_eq (one_mul _)
  let N := ‖a.physicalVector v‖^2
  let Z := α^(-t/2)*scaledGaussianEnvelope 6 d α y
  let K := pekarCrossFieldKernel b bF pekarComplexInternalProjection α P α hα0 α hα0 M hM (a.numberTrialMap v) y
  let F := pekarFrozenCrossFieldKernel bF pekarComplexInternalProjection α P α hα0 α hα0 M hM (a.numberTrialMap v) y
  let A := pekarCrossInternalCoefficient bF α hα0 α hα0 M hM (a.numberTrialMap v) y
  let g := Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)
  let z : ℂ := (((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis α)
    (pekarCutoffResponseWeight α) (numberGraphToFormGraph (a.numberTrialMap v)):ℝ):ℂ)
  have h1 : ‖K-F‖≤C*Z*N := by
    apply (hfreeze bF α hα ε η a v M hM hM1 P y hP hy).trans
    have h := mul_le_mul_of_nonneg_left
      (scaledGaussianEnvelope_mono (show 6≤6 by omega) (min_le_left c (pekarGaussianCoefficient/2)) hα0.le y)
      (show 0≤C*α^(-t/2)*N by dsimp only [N];positivity)
    convert h using 1 <;> dsimp only [Z,N,t,d] <;> ring
  have h2 : ‖F-(g:ℂ)*A‖≤B*Z*N := by
    apply (pekarSelectedCrossInternal_gaussian_error bF n α hα0 hα ε η a v α hα0 hα
      M hM hM1 hα0 P y hP hy).trans
    have h := mul_le_mul_of_nonneg_left
      (crossLocalWeyl_matched_scale hα (ht1.trans (by norm_num)) (min_le_right c (pekarGaussianCoefficient/2)) y)
      (show 0≤pekarCrossInternalGaussianConstant n*N by
        dsimp only [N];positivity [pekarCrossInternalGaussianConstant_nonneg n])
    convert h using 1 <;> dsimp only [B,Z,N,t,d] <;> ring
  have h3 : ‖(g:ℂ)*A-(g:ℂ)*z‖≤D*Z*N := by
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    have ha := pekarCrossInternalCoefficient_bound bF α hα0 hα α hα0 M hM hαM (a.numberTrialMap v) y
    have hh := mul_le_mul_of_nonneg_left (pekarSelectedStrongToHalf_norm_sq a v)
      (show 0≤pekarCrossCoefficientConstant*(1/Real.sqrt α+Real.sqrt α*(α⁻¹+‖y‖)) by
        positivity [pekarCrossCoefficientConstant_nonneg])
    have hcoef := mul_le_mul_of_nonneg_left (ha.trans hh) (Real.exp_pos (-pekarGaussianCoefficient*α^2*‖y‖^2)).le
    apply hcoef.trans
    have h := mul_le_mul_of_nonneg_left
      (crossCoefficientGaussian_matched_scale hα ht1
        ((min_le_right c (pekarGaussianCoefficient/2)).trans (by linarith [pekarGaussianCoefficient_pos])) y)
      (show 0≤pekarCrossCoefficientConstant*(pekarSelectedNumberHalfConstant n)^2*N by
        dsimp only [N];positivity [pekarCrossCoefficientConstant_nonneg])
    convert h using 1 <;> dsimp only [D,Z,N,t,g,d] <;> ring
  have h := (norm_sub_le_norm_sub_add_norm_sub K F ((g:ℂ)*z)).trans
    (add_le_add h1 ((norm_sub_le_norm_sub_add_norm_sub F ((g:ℂ)*A) ((g:ℂ)*z)).trans (add_le_add h2 h3)))
  exact h.trans_eq (by dsimp only [pekarCrossInternalGaussianReference,K,F,g,z,Z,N,t];ring)

end Spatial

import ExcitationUpperBound.Energy.Correction.CorrectionEnergyIdentity
import ExcitationUpperBound.Energy.Cross.CrossInternalExterior

/-! The original compact correction energy has an integrable exterior
Gaussian at the physical choice R=L=α, with constants independent of α. -/
noncomputable section
set_option maxHeartbeats 700000
open MeasureTheory
namespace Spatial
open Analysis Bosons
variable {I J : Type*} [Countable I]

theorem pekarCorrectionCenteredKernel_gaussian_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ c : ℝ,0<c ∧ ∃ C : ℝ,0≤C ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (L : ℝ) (hL : 0<L),1≤L → ∀ (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η)
      (v : Fin (n+1) → ℂ) (R : ℝ) (hR : 0<R),1≤R →
      ∀ (α : ℝ) (hα : 1≤α) (P y : Spatial.EuclideanSpace3),
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      ‖pekarCorrectionCenteredKernel b bF R hR L hL (a.numberTrialMap v) α hα P y‖≤
        C*Real.exp (-c*α^2*min (‖y‖^2) 1)*‖a.physicalVector v‖^2 := by
  obtain ⟨cE,hcE,hE⟩ := pekarSelectedCorrectionElectron_gaussian_bound (I := I) b n
  obtain ⟨cN,hcN,hN⟩ := pekarSelectedCorrectionNumber_gaussian_bound (I := I) b n
  obtain ⟨cV,hcV,hV⟩ := pekarSelectedCorrectionField_gaussian_bound (I := I) b n
  let c := min cE (min cN cV)
  have hc : 0<c := lt_min hcE (lt_min hcN hcV)
  let CE := pekarCenteredElectronFormBound*pekarSelectedCorrectionGaussianConstant n
  let CN := pekarSelectedCorrectionNumberConstant n
  let CV := pekarSelectedCorrectionFieldConstant n
  have hCE : 0≤CE := mul_nonneg pekarCenteredElectronFormBound_nonneg
    (pekarSelectedCorrectionGaussianConstant_nonneg n)
  have hCN : 0≤CN := pekarSelectedCorrectionNumberConstant_nonneg n
  have hCV : 0≤CV := pekarSelectedCorrectionFieldConstant_nonneg n
  refine ⟨c,hc,CE+CN+CV,by positivity,?_⟩
  intro bF L hL hL1 ε η a v R hR hR1 α hα P y hP
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  have hs : 0≤α⁻¹ := inv_nonneg.mpr hα0.le
  have hs1 : α⁻¹≤1 := (inv_le_one₀ hα0).mpr hα
  have hs2 : α⁻¹^2≤1 := by nlinarith
  let Q := ‖a.physicalVector v‖^2
  let E := Real.exp (-c*α^2*min (‖y‖^2) 1)
  have hrate (d : ℝ) (hcd : c≤d) : Real.exp (-d*α^2*min (‖y‖^2) 1)≤E := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcd (sq_nonneg α))
      (le_min (sq_nonneg ‖y‖) zero_le_one)
    nlinarith only [hh]
  have he := (hE bF L hL hL1 ε η a v R hR hR1 α P y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hrate cE (min_le_left _ _)) hCE) (sq_nonneg _))
  have hn0 := (hN bF L hL hL1 ε η a v R hR hR1 α P y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hrate cN ((min_le_right _ _).trans (min_le_left _ _))) hCN) (sq_nonneg _))
  have hn : ‖((α⁻¹^2:ℝ):ℂ)*pekarCorrectionNumberCoefficient b bF R hR L hL
      (a.numberTrialMap v) α P y‖≤CN*E*Q := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg α⁻¹)]
    exact (mul_le_mul_of_nonneg_left hn0 (sq_nonneg α⁻¹)).trans
      (mul_le_of_le_one_left (by dsimp only [Q,E];positivity) hs2)
  have hv0 := (hV bF L hL hL1 ε η a v R hR hR1 α hα P y hP).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hrate cV ((min_le_right _ _).trans (min_le_right _ _))) (mul_nonneg hs hCV)) (sq_nonneg _))
  have hv : ‖pekarCorrectionShiftedFieldCoefficient b bF R hR L hL (a.numberTrialMap v)
      α hα P y (momentumDressedPekarField α P)‖≤CV*E*Q := by
    apply hv0.trans
    have hh := mul_le_of_le_one_left (show 0≤CV*E*Q by dsimp only [Q,E];positivity) hs1
    convert hh using 1 <;> ring
  unfold pekarCorrectionCenteredKernel
  exact ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add he hn)) hv)).trans_eq (by dsimp only [Q];ring)

/-- Compact support converts the exterior α-Gaussian into a product of
an α-Gaussian and an integrable y-Gaussian without a volume loss. -/
theorem compact_gaussian_exterior_split {c α ρ : ℝ} (hc : 0≤c) (hα : 0≤α)
    (hρ : 0≤ρ) (hρ1 : ρ≤1) (y : Spatial.EuclideanSpace3) (hy : ρ≤‖y‖) (hyα : ‖y‖≤4*α) :
    Real.exp (-c*α^2*min (‖y‖^2) 1)≤
      Real.exp (-(c*ρ^2/2)*α^2)*Real.exp (-(c*ρ^2/32)*‖y‖^2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hmin : ρ^2≤min (‖y‖^2) 1 := le_min
    (by nlinarith [norm_nonneg y]) (by nlinarith)
  have hsq : ‖y‖^2≤16*α^2 := by nlinarith [norm_nonneg y]
  have h1 := mul_le_mul_of_nonneg_left hmin (show 0≤c*α^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hsq (show 0≤c*ρ^2/32 by positivity)
  nlinarith only [h1,h2]

theorem pekarCorrectionCenteredKernel_exterior_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ e : ℝ,0<e ∧ ∃ T : Spatial.EuclideanSpace3 → ℝ,(∀ y,0≤T y) ∧ Integrable T ∧
      ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (α : ℝ) (hα : 1≤α)
      (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η) (v : Fin (n+1) → ℂ)
      (P y : Spatial.EuclideanSpace3),‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      pekarTranslationVacuumRadius≤‖y‖ →
      ‖pekarCorrectionCenteredKernel b bF α (lt_of_lt_of_le zero_lt_one hα)
          α (lt_of_lt_of_le zero_lt_one hα) (a.numberTrialMap v) α hα P y-
        (pekarCorrectionResponseGaussian α α (a.numberTrialMap v) y:ℂ)‖≤
        Real.exp (-e*α^2)*T y*‖a.physicalVector v‖^2 := by
  obtain ⟨c,hc,C,hC,hK⟩ := pekarCorrectionCenteredKernel_gaussian_bound (I := I) b n
  let ρ := pekarTranslationVacuumRadius
  let e := min (c*ρ^2/2) (pekarGaussianCoefficient*ρ^2/2)
  have he : 0<e := lt_min (by dsimp only [ρ];positivity [pekarTranslationVacuumRadius_pos])
    (by dsimp only [ρ];positivity [pekarGaussianCoefficient_pos,pekarTranslationVacuumRadius_pos])
  let D := pekarResponseTraceBound*(pekarSelectedNumberHalfConstant n)^2
  have hD : 0≤D := by dsimp only [D];positivity [pekarResponseTraceBound_nonneg]
  let T := fun y : Spatial.EuclideanSpace3 => C*Real.exp (-(c*ρ^2/32)*‖y‖^2)+
    D*Real.exp (-(pekarGaussianCoefficient/2)*‖y‖^2)
  have hT : ∀ y,0≤T y := fun y => by dsimp only [T];positivity
  have hTint : Integrable T := by
    have h1 : Integrable (fun y : Spatial.EuclideanSpace3 => Real.exp (-(c*ρ^2/32)*‖y‖^2)) := by
      simpa only [neg_mul] using gaussian_norm_integrable (V:=Spatial.EuclideanSpace3)
        (show 0<c*ρ^2/32 by dsimp only [ρ];positivity [pekarTranslationVacuumRadius_pos])
    have h2 : Integrable (fun y : Spatial.EuclideanSpace3 => Real.exp (-(pekarGaussianCoefficient/2)*‖y‖^2)) := by
      simpa only [neg_mul] using gaussian_norm_integrable (V:=Spatial.EuclideanSpace3) (half_pos pekarGaussianCoefficient_pos)
    exact (h1.const_mul C).add (h2.const_mul D)
  refine ⟨e,he,T,hT,hTint,?_⟩
  intro bF α hα ε η a v P y hP hy
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  have hrate (d : ℝ) (hed : e≤d) : Real.exp (-d*α^2)≤Real.exp (-e*α^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hed (sq_nonneg α)]
  have hk : ‖pekarCorrectionCenteredKernel b bF α hα0 α hα0 (a.numberTrialMap v) α hα P y‖≤
      Real.exp (-e*α^2)*(C*Real.exp (-(c*ρ^2/32)*‖y‖^2))*‖a.physicalVector v‖^2 := by
    by_cases hyα : ‖y‖≤4*α
    · have hsplit := (compact_gaussian_exterior_split hc.le hα0.le
        pekarTranslationVacuumRadius_pos.le pekarTranslationVacuumRadius_le_one y hy hyα).trans
          (mul_le_mul_of_nonneg_right (hrate _ (min_le_left _ _)) (Real.exp_pos _).le)
      exact (hK bF α hα0 hα ε η a v α hα0 hα α hα P y hP).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsplit hC) (sq_nonneg _)).trans_eq (by ring))
    · rw [pekarCorrectionCenteredKernel_zero b bF α hα0 α hα0 (a.numberTrialMap v) α hα P y (lt_of_not_ge hyα),norm_zero]
      positivity
  have hG := (gaussian_exterior_split pekarGaussianCoefficient_pos.le hα
    pekarTranslationVacuumRadius_pos.le y hy).trans
      (mul_le_mul_of_nonneg_right (hrate _ (min_le_right _ _)) (Real.exp_pos _).le)
  have hg := (pekarCrossInternalGaussianReference_norm bF n α hα0 ε η a v α y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG hD) (sq_nonneg _))
  have href : (pekarCorrectionResponseGaussian α α (a.numberTrialMap v) y:ℂ)=
      pekarCrossInternalGaussianReference α α (a.numberTrialMap v) y := by
    simp only [pekarCorrectionResponseGaussian,pekarCrossInternalGaussianReference,Complex.ofReal_mul]
  rw [href]
  exact ((norm_sub_le _ _).trans (add_le_add hk hg)).trans_eq (by dsimp only [T,D,ρ];ring)

end Spatial

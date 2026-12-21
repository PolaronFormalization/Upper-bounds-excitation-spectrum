import ExcitationUpperBound.Trial.Electron.ElectronWeylBounds
import ExcitationUpperBound.Energy.Correction.CorrectionVacuumDirections
import ExcitationUpperBound.Energy.Correction.CorrectionNumberRegularity

/-! Gaussian matrix elements of the actual correction and every electron
derivative. A bounded scalar electron operator is permitted on the left,+covering the original Pekar potential in the centered kinetic form. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
open Bosons
variable {I : Type*}

theorem electronNumberSection_ambient_norm
    (F : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume F‖≤‖F‖ := by
  have h : ‖(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume F‖≤1*‖F‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL F] with x hx
    rw [hx,one_mul]
    exact numberDomainEmbedding_norm (1/2) (by norm_num) (F x)
  simpa only [one_mul] using h

theorem electronNumberSection_vacuum_map
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : OnePhonon →L[ℂ] OnePhonon)
    (f : Spatial.Bosons.OneBoson) (F : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hF : ∀ᵐ x ∂volume,ordinaryAnnihilationHalfMap f (F x)=0) :
    ∀ᵐ x ∂volume,ordinaryAnnihilationHalfMap f
      (electronOperatorAmplification (electronNumberGraphBasis bF) A F x)=0 := by
  have hz : (ordinaryAnnihilationHalfMap f).compLpL 2 volume F=0 := by
    apply Lp.ext
    filter_upwards [hF,(ordinaryAnnihilationHalfMap f).coeFn_compLpL F,
      Lp.coeFn_zero Spatial.Bosons.BosonicFockSpace 2 (volume : Measure Spatial.EuclideanSpace3)] with x hf hm hz
    rw [hm,hf,hz]
    rfl
  have hn := DFunLike.congr_fun (electronOperatorAmplification_naturality
    (electronNumberGraphBasis bF) bF A (ordinaryAnnihilationHalfMap f)) F
  change electronOperatorAmplification bF A ((ordinaryAnnihilationHalfMap f).compLpL 2 volume F)=
    (ordinaryAnnihilationHalfMap f).compLpL 2 volume
      (electronOperatorAmplification (electronNumberGraphBasis bF) A F) at hn
  rw [hz,map_zero] at hn
  have hm := (ordinaryAnnihilationHalfMap f).coeFn_compLpL
    (electronOperatorAmplification (electronNumberGraphBasis bF) A F)
  rw [← hn] at hm
  filter_upwards [hm,Lp.coeFn_zero Spatial.Bosons.BosonicFockSpace 2 (volume : Measure Spatial.EuclideanSpace3)]
    with x hx hz
  exact hx.symm.trans hz

theorem electronOperatorAmplification_ambient_map
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : OnePhonon →L[ℂ] OnePhonon)
    (F : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
      (electronOperatorAmplification (electronNumberGraphBasis bF) A F)=
    electronOperatorAmplification bF A
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume F) :=
  (DFunLike.congr_fun (electronOperatorAmplification_naturality (electronNumberGraphBasis bF)
    bF A (numberDomainEmbedding (1/2) (by norm_num))) F).symm

end Spatial.Analysis
namespace Spatial
open Analysis Bosons
variable {I : Type*}

def pekarCorrectionNumberBound (r : ℝ) : ℝ :=
  numberDampingHalfConstant r * pekarCorrectionDampingBound r

theorem pekarCorrectionNumberBound_nonneg {r : ℝ} (hr : 0≤r) :
    0≤pekarCorrectionNumberBound r :=
  mul_nonneg (numberDampingHalfConstant_nonneg r) (pekarCorrectionDampingBound_nonneg hr)

theorem pekarCorrection_component_local_gaussian_error
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : OnePhonon →L[ℂ] OnePhonon)
    (R : ℝ) (hR : 0<R) (hR1 : 1≤R) (L : ℝ) (hL : 0<L) (hL1 : 1≤L)
    (r : ℝ) (hr0 : 0<r) (hr1 : r<1) (z : Spatial.Bosons.BosonicFockSpace) (Γ : PhononNumberGraph)
    (hΓ : numberDomainEmbedding 1 zero_le_one Γ=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) z)
    (β γ : SobolevMultiIndex 1) {α : ℝ} (hα : 0<α) (P y : Spatial.EuclideanSpace3)
    (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α) (hy : ‖y‖≤pekarTranslationVacuumRadius)
    (hΓvac : ordinaryAnnihilationHalfMap
      ((α:ℂ) • pekarComplexTranslationProjection (pekarRelativeField α P y))
      (numberGraphToFormGraph Γ)=0) :
    let U := pekarCorrectionPhysicalSobolev bF R hR L hL Γ
    ‖electronUnitaryPairing (Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y))
      (electronOperatorAmplification bF A (U.val β)) (electronTranslationL2 y (U.val γ))-
      (Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2):ℂ)*
        ⟪electronOperatorAmplification bF A (U.val β),electronTranslationL2 y (U.val γ)⟫_ℂ‖≤
      ‖A‖ * (pekarCorrectionNumberBound r)^2 * pekarLocalWeylErrorPolynomial α y *
        Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)*‖z‖^2 := by
  dsimp only
  let G := pekarCorrectionSobolevSection bF R hR L hL Γ
  let U := electronOperatorAmplification (electronNumberGraphBasis bF) A (G.val β)
  let V := electronTranslationL2 y (G.val γ)
  let f := (α:ℂ) • pekarComplexTranslationProjection (pekarRelativeField α P y)
  have hU : ∀ᵐ x ∂volume,ordinaryAnnihilationHalfMap f (U x)=0 :=
    electronNumberSection_vacuum_map bF A f (G.val β)
      (pekarCorrectionSobolevSection_translation_vacuum_ae bF R hR L hL _ _ Γ hΓvac β)
  have hV : ∀ᵐ x ∂volume,ordinaryAnnihilationHalfMap f (V x)=0 := by
    have ht := (measurePreserving_add_right (volume : Measure Spatial.EuclideanSpace3) y).quasiMeasurePreserving.ae
      (pekarCorrectionSobolevSection_translation_vacuum_ae bF R hR L hL _ _ Γ hΓvac γ)
    filter_upwards [ht,electronTranslationL2_ae y (G.val γ)] with x hx hv
    rw [hv]
    exact hx
  have h := pekarElectronWeyl_local_gaussian_error U V hα P y hP hy hU hV
  dsimp only at h
  have hleft : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U=
      electronOperatorAmplification bF A ((pekarCorrectionPhysicalSobolev bF R hR L hL Γ).val β) := by
    rw [electronOperatorAmplification_ambient_map,pekarCorrectionSobolevSection_component_ambient]
  have hright : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume V=
      electronTranslationL2 y ((pekarCorrectionPhysicalSobolev bF R hR L hL Γ).val γ) := by
    rw [electronTranslationL2_map,pekarCorrectionSobolevSection_component_ambient]
  have hAnorm : ‖U‖≤‖A‖*‖G.val β‖ :=
    ((electronOperatorAmplification (electronNumberGraphBasis bF) A).le_opNorm (G.val β)).trans
      (mul_le_mul_of_nonneg_right
        (electronOperatorAmplification_norm_le (electronNumberGraphBasis bF) A) (norm_nonneg _))
  have hUnorm : ‖(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U‖≤
      ‖A‖*(pekarCorrectionNumberBound r*‖z‖) :=
    (electronNumberSection_ambient_norm U).trans
      (hAnorm.trans
        (mul_le_mul_of_nonneg_left
          (pekarCorrectionSobolevSection_component_number_norm bF R hR hR1 L hL hL1
            r hr0 hr1 z Γ hΓ β) (norm_nonneg A)))
  have hVnorm : ‖V‖≤pekarCorrectionNumberBound r*‖z‖ := by
    rw [LinearIsometry.norm_map]
    exact pekarCorrectionSobolevSection_component_number_norm bF R hR hR1 L hL hL1
      r hr0 hr1 z Γ hΓ γ
  rw [hleft,hright] at h
  rw [hleft] at hUnorm
  exact h.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left hUnorm
      (mul_nonneg (pekarLocalWeylErrorPolynomial_nonneg hα.le y) (Real.exp_pos _).le))
    hVnorm (norm_nonneg V)
    (by positivity [pekarLocalWeylErrorPolynomial_nonneg hα.le y,
      pekarCorrectionNumberBound_nonneg hr0.le])).trans_eq (by ring))

end Spatial

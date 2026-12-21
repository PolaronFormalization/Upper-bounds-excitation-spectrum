import ExcitationUpperBound.Analysis.Sobolev.SobolevCutoffOperator
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneIndices
import ExcitationUpperBound.Pekar.Electron.ElectronSesquilinear

/-! The exact H¹ cutoff commutator. Only first derivatives of the fixed
real cutoff occur, so this does not require an H² electron domain. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis
local instance : DecidableEq (SobolevMultiIndex 1) := Classical.decEq _

theorem sobolevFirstIndex_ne_zero (j : Fin 3) :
    sobolevFirstIndex j ≠ SobolevMultiIndex.zero 1 := by
  intro h
  have hh := congrArg (fun β : SobolevMultiIndex 1 => β.val j) h
  simp [SobolevMultiIndex.zero] at hh

theorem sobolevFirstIndex_degree (j : Fin 3) : (sobolevFirstIndex j).degree=1 := by
  unfold sobolevFirstIndex
  rw [SobolevMultiIndex.degree_increment]
  simp [SobolevMultiIndex.degree,SobolevMultiIndex.zero]

theorem sobolevFirstIndex_lowerBox (j : Fin 3) :
    (sobolevFirstIndex j).lowerBox={SobolevMultiIndex.zero 1,sobolevFirstIndex j} := by
  classical
  ext γ
  constructor
  · intro hγ
    obtain ⟨o,rfl⟩ := sobolevOrderOneIndexMap_surjective γ
    cases o with
    | none => simp [sobolevOrderOneIndexMap]
    | some i =>
      have hi := (SobolevMultiIndex.mem_lowerBox _ _).mp hγ i
      change (sobolevFirstIndex i).val i ≤ (sobolevFirstIndex j).val i at hi
      by_cases hij : i=j
      · subst i; simp [sobolevOrderOneIndexMap]
      · simp [hij] at hi
  · intro hγ
    simp only [Finset.mem_insert,Finset.mem_singleton] at hγ
    rcases hγ with rfl|rfl
    · exact SobolevMultiIndex.zero_mem_lowerBox _
    · exact SobolevMultiIndex.mem_lowerBox_self _

theorem sobolevCutoffOperator_first (R : ℝ) (hR : 0<R)
    (g : SobolevWeakSpace 1) (j : Fin 3) :
    (sobolevCutoffOperator 1 R hR g).val (sobolevFirstIndex j) =
      spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR
        (g.val (sobolevFirstIndex j)) +
      spatialCutoffDerivativeMultiplier (sobolevFirstIndex j) R hR
        (g.val (SobolevMultiIndex.zero 1)) := by
  classical
  rw [sobolevCutoffOperator_apply,sobolevCutoff_coordinate]
  simp [cutoffLeibnizCoordinate,sobolevFirstIndex_lowerBox,
    (sobolevFirstIndex_ne_zero j).symm]

theorem spatialCutoffMultiplier_symmetric (R : ℝ) (hR : 0<R)
    (f g : Spatial.OnePhonon) :
    ⟪spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR f,g⟫_ℂ =
      ⟪f,spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR g⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spatialCutoffDerivativeMultiplier_ae (SobolevMultiIndex.zero 1) R hR f,
    spatialCutoffDerivativeMultiplier_ae (SobolevMultiIndex.zero 1) R hR g] with x hf hg
  simp only [sobolevCoefficientDerivative_zero] at hf hg
  rw [← hf,← hg,RCLike.inner_apply',RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  ring

theorem pekarPotentialCLM_cutoff (u : SobolevWeakSpace 1)
    (hm : ‖u.val (SobolevMultiIndex.zero 1)‖^2=1)
    (he : pekarElectronEnergy u=pekarMassEnergy 1)
    (R : ℝ) (hR : 0<R) (f : Spatial.OnePhonon) :
    pekarPotentialCLM u hm he
        (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR f) =
      spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR
        (pekarPotentialCLM u hm he f) := by
  simp only [pekarPotentialCLM_apply]
  apply Lp.ext
  filter_upwards [pekarPotentialMul_ae u
      (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR f),
    spatialCutoffDerivativeMultiplier_ae (SobolevMultiIndex.zero 1) R hR (pekarPotentialMul u f),
    spatialCutoffDerivativeMultiplier_ae (SobolevMultiIndex.zero 1) R hR f,
    pekarPotentialMul_ae u f] with x hp hc hf hv
  rw [hp,← hc,← hf,hv]
  ring

/-- Moving a real cutoff through the actual electron form produces precisely
the first-derivative terms, with complete mass and potential cancellation. -/
theorem pekarElectronSesq_cutoff_commutator (u : SobolevWeakSpace 1)
    (hm : ‖u.val (SobolevMultiIndex.zero 1)‖^2=1)
    (he : pekarElectronEnergy u=pekarMassEnergy 1)
    (R : ℝ) (hR : 0<R) (f g : SobolevWeakSpace 1) :
    pekarElectronSesq u hm he (sobolevCutoffOperator 1 R hR f) g -
      pekarElectronSesq u hm he f (sobolevCutoffOperator 1 R hR g) =
        ∑ j : Fin 3,
          (⟪spatialCutoffDerivativeMultiplier (sobolevFirstIndex j) R hR
              (f.val (SobolevMultiIndex.zero 1)),g.val (sobolevFirstIndex j)⟫_ℂ -
            ⟪f.val (sobolevFirstIndex j),
              spatialCutoffDerivativeMultiplier (sobolevFirstIndex j) R hR
                (g.val (SobolevMultiIndex.zero 1))⟫_ℂ) := by
  simp only [pekarElectronSesq,PiLp.inner_apply,sobolevGradientCLM_apply,
    sobolevCutoffOperator_first,sobolevCutoffOperator_zeroth,
    inner_add_left,inner_add_right,pekarPotentialCLM_cutoff,
    spatialCutoffMultiplier_symmetric,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

/-- A fixed profile constant for the H¹ form commutator. -/
def sobolevCutoffCommutatorConstant : ℝ :=
  2 * ∑ j : Fin 3, spatialCutoffDerivativeConstant (sobolevFirstIndex j)

theorem sobolevCutoffCommutatorConstant_nonneg : 0≤sobolevCutoffCommutatorConstant := by
  unfold sobolevCutoffCommutatorConstant
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
    spatialCutoffDerivativeConstant_nonneg _)

theorem pekarElectronSesq_cutoff_commutator_bound (u : SobolevWeakSpace 1)
    (hm : ‖u.val (SobolevMultiIndex.zero 1)‖^2=1)
    (he : pekarElectronEnergy u=pekarMassEnergy 1)
    (R : ℝ) (hR : 0<R) (f g : SobolevWeakSpace 1) :
    ‖pekarElectronSesq u hm he (sobolevCutoffOperator 1 R hR f) g -
      pekarElectronSesq u hm he f (sobolevCutoffOperator 1 R hR g)‖ ≤
        sobolevCutoffCommutatorConstant * R⁻¹ * ‖f‖ * ‖g‖ := by
  rw [pekarElectronSesq_cutoff_commutator]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j : Fin 3, (2*spatialCutoffDerivativeConstant (sobolevFirstIndex j)*R⁻¹*‖f‖*‖g‖) := by
      apply Finset.sum_le_sum
      intro j _
      apply (norm_sub_le _ _).trans
      have hmul (v : SobolevWeakSpace 1) :
          ‖spatialCutoffDerivativeMultiplier (sobolevFirstIndex j) R hR
            (v.val (SobolevMultiIndex.zero 1))‖ ≤
            spatialCutoffDerivativeConstant (sobolevFirstIndex j)*R⁻¹*‖v‖ := by
        have hh := spatialCutoffDerivativeMultiplier_norm_le (sobolevFirstIndex j) R hR
          (v.val (SobolevMultiIndex.zero 1))
        rw [sobolevFirstIndex_degree,pow_one] at hh
        exact hh.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v.val _)
          (mul_nonneg (spatialCutoffDerivativeConstant_nonneg _) (inv_nonneg.mpr hR.le)))
      have h₁ := (norm_inner_le_norm (𝕜 := ℂ)
        (spatialCutoffDerivativeMultiplier (sobolevFirstIndex j) R hR
          (f.val (SobolevMultiIndex.zero 1))) (g.val (sobolevFirstIndex j))).trans
        (mul_le_mul (hmul f) (PiLp.norm_apply_le g.val _) (norm_nonneg _)
          (mul_nonneg (mul_nonneg (spatialCutoffDerivativeConstant_nonneg _)
            (inv_nonneg.mpr hR.le)) (norm_nonneg _)))
      have h₂ := (norm_inner_le_norm (𝕜 := ℂ) (f.val (sobolevFirstIndex j))
        (spatialCutoffDerivativeMultiplier (sobolevFirstIndex j) R hR
          (g.val (SobolevMultiIndex.zero 1)))).trans
        (mul_le_mul (PiLp.norm_apply_le f.val _) (hmul g) (norm_nonneg _) (norm_nonneg _))
      change _ ≤ spatialCutoffDerivativeConstant (sobolevFirstIndex j)*R⁻¹*‖f‖*‖g‖ at h₁
      change _ ≤ ‖f‖*(spatialCutoffDerivativeConstant (sobolevFirstIndex j)*R⁻¹*‖g‖) at h₂
      nlinarith [h₁,h₂]
    _ = _ := by
      simp only [sobolevCutoffCommutatorConstant,← Finset.sum_mul,← Finset.mul_sum]

end Spatial.Analysis

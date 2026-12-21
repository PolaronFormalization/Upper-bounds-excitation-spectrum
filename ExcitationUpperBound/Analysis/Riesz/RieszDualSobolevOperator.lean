import ExcitationUpperBound.Analysis.Riesz.RieszSobolevOperator
import ExcitationUpperBound.Analysis.LpConjugatePairing
import Mathlib.Analysis.InnerProductSpace.Dual

/-! The actual L^(6/5)→L² Riesz map, defined by conjugate-first Hölder duality
and the existing Hilbert Riesz representation. The two conjugate-linear
operations cancel, giving a genuinely complex-linear bounded map. -/
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace
namespace Spatial.Analysis

private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩
private local instance : ENNReal.HolderConjugate (6 / 5) 6 := by
  constructor
  rw [← sixFifths_coe, ← ENNReal.coe_inv (by norm_num : (6 / 5 : ℝ≥0) ≠ 0)]
  have h6 : ((6 : ℝ≥0) : ℝ≥0∞) = 6 := by norm_num
  rw [← h6, ← ENNReal.coe_inv (by norm_num : (6 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
  norm_num

def rieszDualValue (g : Lp ℂ (6 / 5) (volume : Measure Spatial.EuclideanSpace3)) :
    Spatial.OnePhonon :=
  (InnerProductSpace.toDual ℂ Spatial.OnePhonon).symm
    ((Lp.conjugatePairing (q := 6) g).comp rieszSobolevOperator)

theorem inner_rieszDualValue (g : Lp ℂ (6 / 5) (volume : Measure Spatial.EuclideanSpace3))
    (f : Spatial.OnePhonon) :
    ⟪rieszDualValue g, f⟫_ℂ = ∫ x, star (g x) * rieszSobolevOperator f x := by
  rw [rieszDualValue, InnerProductSpace.toDual_symm_apply]
  exact Lp.conjugatePairing_apply g (rieszSobolevOperator f)

theorem rieszDualValue_norm_le
    (g : Lp ℂ (6 / 5) (volume : Measure Spatial.EuclideanSpace3)) :
    ‖rieszDualValue g‖ ≤ (4 / Real.sqrt 3) * ‖g‖ := by
  unfold rieszDualValue
  rw [(InnerProductSpace.toDual ℂ Spatial.OnePhonon).symm.norm_map]
  calc
    _ ≤ ‖Lp.conjugatePairing (q := 6) g‖ * ‖rieszSobolevOperator‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖g‖ * (4 / Real.sqrt 3) := mul_le_mul (Lp.norm_conjugatePairing_le g)
      norm_rieszSobolevOperator_le (norm_nonneg _) (norm_nonneg _)
    _ = _ := mul_comm _ _

def rieszDualLinear : Lp ℂ (6 / 5) (volume : Measure Spatial.EuclideanSpace3) →ₗ[ℂ]
    Spatial.OnePhonon where
  toFun := rieszDualValue
  map_add' g h := by
    apply ext_inner_right ℂ
    intro f
    rw [inner_add_left, inner_rieszDualValue, inner_rieszDualValue, inner_rieszDualValue]
    calc
      _ = ∫ x, star (g x) * rieszSobolevOperator f x +
          star (h x) * rieszSobolevOperator f x := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add g h] with x hx
        simp only [hx, Pi.add_apply, star_add, add_mul]
      _ = _ := integral_add (Lp.integrable_conjugatePairing g (rieszSobolevOperator f))
        (Lp.integrable_conjugatePairing h (rieszSobolevOperator f))
  map_smul' c g := by
    apply ext_inner_right ℂ
    intro f
    rw [inner_smul_left, inner_rieszDualValue, inner_rieszDualValue]
    calc
      _ = ∫ x, star c * (star (g x) * rieszSobolevOperator f x) := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c g] with x hx
        simp only [hx, Pi.smul_apply, smul_eq_mul, star_mul]
        ring
      _ = _ := integral_const_mul (star c) _

def rieszDualSobolevOperator :
    Lp ℂ (6 / 5) (volume : Measure Spatial.EuclideanSpace3) →L[ℂ] Spatial.OnePhonon :=
  rieszDualLinear.mkContinuous (4 / Real.sqrt 3) rieszDualValue_norm_le

theorem rieszDualSobolevOperator_norm_le
    (g : Lp ℂ (6 / 5) (volume : Measure Spatial.EuclideanSpace3)) :
    ‖rieszDualSobolevOperator g‖ ≤ (4 / Real.sqrt 3) * ‖g‖ := rieszDualValue_norm_le g

theorem rieszDualSobolevOperator_pairing
    (g : Lp ℂ (6 / 5) (volume : Measure Spatial.EuclideanSpace3)) (f : Spatial.OnePhonon) :
    ⟪rieszDualSobolevOperator g, f⟫_ℂ = ∫ x, star (g x) * rieszSobolevOperator f x :=
  inner_rieszDualValue g f

end Spatial.Analysis

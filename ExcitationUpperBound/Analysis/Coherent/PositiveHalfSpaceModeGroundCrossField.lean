import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundRealApproximation
import ExcitationUpperBound.Pekar.Density.DensityMapCrossBound
import ExcitationUpperBound.Pekar.FirstVariation

/-! The actual fixed-Q Riesz cross-density field is a bounded real-linear
map of the original H¹ graph. This is the nonlocal continuity input for the
half-space form, with no separate kernel operator. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
private local instance : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 / 5 : ENNReal)) := ⟨by
  have he : ENNReal.ofReal (6 / 5 : ℝ) = (6 / 5 : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [← he]
  simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 6 / 5 by norm_num)⟩

private lemma groundCrossDensity_add_ae (h k : SobolevWeakSpace 1) :
    sobolevCrossDensity pekarUnitChoquard (h + k) =ᵐ[volume]
      (fun x => sobolevCrossDensity pekarUnitChoquard h x +
        sobolevCrossDensity pekarUnitChoquard k x) := by
  filter_upwards [Lp.coeFn_add (h.val (SobolevMultiIndex.zero 1))
    (k.val (SobolevMultiIndex.zero 1))] with x hx
  change (h + k).val (SobolevMultiIndex.zero 1) x =
    h.val (SobolevMultiIndex.zero 1) x +
      k.val (SobolevMultiIndex.zero 1) x at hx
  simp only [sobolevCrossDensity, hx, mul_add, Complex.add_re]

private lemma groundCrossField_add (h k : SobolevWeakSpace 1) :
    sobolevCrossDensityField pekarUnitChoquard (h + k) =
      sobolevCrossDensityField pekarUnitChoquard h +
        sobolevCrossDensityField pekarUnitChoquard k := by
  let hA := (sobolevCrossDensity_memLp_sixFifths pekarUnitChoquard (h + k)).ofReal
    (K := ℂ)
  let hB := (sobolevCrossDensity_memLp_sixFifths pekarUnitChoquard h).ofReal
    (K := ℂ)
  let hC := (sobolevCrossDensity_memLp_sixFifths pekarUnitChoquard k).ofReal
    (K := ℂ)
  have he : hA.toLp (fun x =>
      (sobolevCrossDensity pekarUnitChoquard (h + k) x : ℂ)) =
      hB.toLp (fun x => (sobolevCrossDensity pekarUnitChoquard h x : ℂ)) +
      hC.toLp (fun x => (sobolevCrossDensity pekarUnitChoquard k x : ℂ)) := by
    apply Lp.ext
    filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp, hC.coeFn_toLp,
      groundCrossDensity_add_ae h k,
      Lp.coeFn_add (hB.toLp (fun x =>
        (sobolevCrossDensity pekarUnitChoquard h x : ℂ)))
        (hC.toLp (fun x =>
          (sobolevCrossDensity pekarUnitChoquard k x : ℂ)))]
      with x ha hb hc hr hs
    simp only [Pi.add_apply] at hs
    calc
      _ = (sobolevCrossDensity pekarUnitChoquard (h + k) x : ℂ) := ha
      _ = (sobolevCrossDensity pekarUnitChoquard h x : ℂ) +
          (sobolevCrossDensity pekarUnitChoquard k x : ℂ) := by rw [hr]; push_cast; ring
      _ = _ := (hs.trans (congrArg₂ (· + ·) hb hc)).symm
  change rieszDualSobolevOperator
      (hA.toLp (fun x => (sobolevCrossDensity pekarUnitChoquard (h + k) x : ℂ))) = _
  rw [he]
  exact rieszDualSobolevOperator.map_add _ _

private def groundCrossFieldLinear : SobolevWeakSpace 1 →ₗ[ℝ] Spatial.OnePhonon where
  toFun := sobolevCrossDensityField pekarUnitChoquard
  map_add' := groundCrossField_add
  map_smul' := fun t h =>
    sobolevCrossDensityField_real_smul_right t pekarUnitChoquard h

def positiveHalfSpaceGroundCrossFieldCLM :
    SobolevWeakSpace 1 →L[ℝ] Spatial.OnePhonon :=
  groundCrossFieldLinear.mkContinuous
    ((4 / Real.sqrt 3) * ‖sobolevToLpThree pekarUnitChoquard‖ *
      ‖sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)‖)
    (fun h => by
      have hb := sobolevCrossDensityField_norm_le_three_two pekarUnitChoquard h
      have hc := (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).le_opNorm h
      change ‖h.val (SobolevMultiIndex.zero 1)‖ ≤
        ‖sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)‖ * ‖h‖ at hc
      have hcoef : 0 ≤ (4 / Real.sqrt 3) *
          ‖sobolevToLpThree pekarUnitChoquard‖ :=
        mul_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _)) (norm_nonneg _)
      calc
        ‖sobolevCrossDensityField pekarUnitChoquard h‖ ≤
            (4 / Real.sqrt 3) * ‖sobolevToLpThree pekarUnitChoquard‖ *
              ‖h.val (SobolevMultiIndex.zero 1)‖ := hb
        _ ≤ (4 / Real.sqrt 3) * ‖sobolevToLpThree pekarUnitChoquard‖ *
              (‖sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)‖ * ‖h‖) :=
          mul_le_mul_of_nonneg_left hc hcoef
        _ = _ := by ring)

@[simp] theorem positiveHalfSpaceGroundCrossFieldCLM_apply (h : SobolevWeakSpace 1) :
    positiveHalfSpaceGroundCrossFieldCLM h =
      sobolevCrossDensityField pekarUnitChoquard h := rfl

end Spatial.Analysis

import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelUnitOrders
import ExcitationUpperBound.Analysis.Sobolev.SobolevProductBilinear
import ExcitationUpperBound.Analysis.Sobolev.SobolevDerivativeRepresentatives

/-! The genuine H³ square density and its first graph coordinate, identified
with the ordinary derivative of Q² before Coulomb differentiation. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

def unitChoquardSquareDensity : SobolevWeakSpace 3 :=
  sobolevProduct (by norm_num) (pekarUnitChoquardOrder 3) (pekarUnitChoquardOrder 3)

def unitChoquardSquareFirstIndex (j : Fin 3) : SobolevMultiIndex 3 :=
  (SobolevMultiIndex.zero 3).increment j (by
    simp [SobolevMultiIndex.degree, SobolevMultiIndex.zero])

lemma unitChoquardSquareDensity_zeroth_ae :
    unitChoquardSquareDensity.val (SobolevMultiIndex.zero 3) =ᵐ[volume]
      (fun x => pekarUnitChoquardRepresentative x * pekarUnitChoquardRepresentative x) := by
  filter_upwards [sobolevProduct_zeroth_ae (by norm_num : 2 ≤ 3)
    (pekarUnitChoquardOrder 3) (pekarUnitChoquardOrder 3),
    pekarUnitChoquardOrder_zeroth_ae 3] with x hx hq
  unfold unitChoquardSquareDensity
  rw [hx, hq]

lemma unitChoquardSquareDensity_first_ae (j : Fin 3) :
    unitChoquardSquareDensity.val (unitChoquardSquareFirstIndex j) =ᵐ[volume]
      (fun x => (2 : ℂ) * pekarUnitChoquardRepresentative x *
        fderiv ℝ pekarUnitChoquardRepresentative x (momentumAxis j)) := by
  have hword : (unitChoquardSquareFirstIndex j).word = [j] := by
    fin_cases j <;> simp [unitChoquardSquareFirstIndex, SobolevMultiIndex.word,
      SobolevMultiIndex.increment, SobolevMultiIndex.zero]
  have hdegree : (unitChoquardSquareFirstIndex j).degree ≤ 1 := by
    rw [← (unitChoquardSquareFirstIndex j).word_length, hword]
    norm_num
  have hrep : sobolevClassicalRepresentative unitChoquardSquareDensity =
      (fun x => pekarUnitChoquardRepresentative x * pekarUnitChoquardRepresentative x) :=
    continuous_eq_of_ae_eq_volume
      (sobolevClassicalRepresentative_contDiff (r := 1) unitChoquardSquareDensity).continuous
      (pekarUnitChoquardRepresentative_contDiff.continuous.mul
        pekarUnitChoquardRepresentative_contDiff.continuous)
      ((sobolevClassicalRepresentative_ae (r := 1) unitChoquardSquareDensity).trans
        unitChoquardSquareDensity_zeroth_ae)
  have hd := (sobolevClassicalRepresentative_derivative (r := 1)
    unitChoquardSquareDensity (unitChoquardSquareFirstIndex j) hdegree).2.2
  rw [hrep, hword] at hd
  filter_upwards [hd] with x hx
  rw [← hx]
  change fderiv ℝ (fun y => pekarUnitChoquardRepresentative y *
    pekarUnitChoquardRepresentative y) x (momentumAxis j) = _
  have hQ := ((pekarUnitChoquardRepresentative_contDiff.differentiable (by simp)) x).hasFDerivAt
  have hp := hQ.mul hQ
  change HasFDerivAt (fun y => pekarUnitChoquardRepresentative y *
    pekarUnitChoquardRepresentative y) _ x at hp
  rw [hp.fderiv]
  change pekarUnitChoquardRepresentative x *
      fderiv ℝ pekarUnitChoquardRepresentative x (momentumAxis j) +
    pekarUnitChoquardRepresentative x * fderiv ℝ pekarUnitChoquardRepresentative x (momentumAxis j) =
      (2 : ℂ) * pekarUnitChoquardRepresentative x *
        fderiv ℝ pekarUnitChoquardRepresentative x (momentumAxis j)
  ring

end Spatial.Analysis

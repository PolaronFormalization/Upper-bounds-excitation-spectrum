import ExcitationUpperBound.Analysis.Sobolev.SobolevCoefficientDerivatives
import ExcitationUpperBound.Analysis.Sobolev.SobolevLeibnizRecurrence
import StrongCoupling.Spatial.Analysis.BoundedMultiplierCongruence

/-! The bounded smooth coefficient action on the existing Sobolev weak graph.
Only the coefficient derivatives in its admitted bounded multiindex set are bounded. -/
noncomputable section
open MeasureTheory Finset
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

variable {m : ℕ}

/-- Literal finite Leibniz coordinates, with natural coefficients and the existing bounded multiplier. -/
def sobolevProductCoordinate (β : SobolevMultiIndex m) (b : Spatial.EuclideanSpace3 → ℂ)
    (hb : ContDiff ℝ ∞ b) (C : SobolevMultiIndex m → ℝ)
    (hC : ∀ γ : SobolevMultiIndex m, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖sobolevCoefficientDerivative γ b x‖ ≤ C γ) (g : SobolevAmbient m) : Spatial.OnePhonon :=
  ∑ γ ∈ β.lowerBox, β.chooseCoeff γ •
    boundedMultiplier (sobolevCoefficientDerivative γ b)
      (contDiff_sobolevCoefficientDerivative γ hb).continuous.measurable (hC γ)
      (g (β.subIndex γ))

def sobolevProductAmbient (b : Spatial.EuclideanSpace3 → ℂ) (hb : ContDiff ℝ ∞ b)
    (C : SobolevMultiIndex m → ℝ)
    (hC : ∀ γ : SobolevMultiIndex m, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖sobolevCoefficientDerivative γ b x‖ ≤ C γ) (g : SobolevAmbient m) : SobolevAmbient m :=
  WithLp.toLp 2 (fun β => sobolevProductCoordinate β b hb C hC g)

/-- First-order weak product identities and the finite-box Pascal recurrence give all
adjacent weak identities; the existing criterion then identifies the original closed graph. -/
theorem sobolevProductAmbient_mem (b : Spatial.EuclideanSpace3 → ℂ) (hb : ContDiff ℝ ∞ b)
    (C : SobolevMultiIndex m → ℝ)
    (hC : ∀ γ : SobolevMultiIndex m, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖sobolevCoefficientDerivative γ b x‖ ≤ C γ)
    {g : SobolevAmbient m} (hg : g ∈ sobolevWeakGraph m) :
    sobolevProductAmbient b hb C hC g ∈ sobolevWeakGraph m := by
  classical
  apply mem_sobolevWeakGraph_of_adjacent_identities
  intro β j horder φ
  let H (γ δ : SobolevMultiIndex m) : Spatial.OnePhonon :=
    boundedMultiplier (sobolevCoefficientDerivative γ b)
      (contDiff_sobolevCoefficientDerivative γ hb).continuous.measurable (hC γ) (g δ)
  let L := innerSL ℂ (CompactSchwartzTest.toLp 2 φ)
  let K := innerSL ℂ (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ))
  have hweak (γ : {γ : SobolevMultiIndex m // γ ∈ β.lowerBox}) :
      L (H γ.val ((β.subIndex γ.val).increment j
          (SobolevMultiIndex.subIndex_increment_admissible β γ.val horder)) +
        H (γ.val.increment j (SobolevMultiIndex.increment_admissible γ.property horder))
          (β.subIndex γ.val)) = -K (H γ.val (β.subIndex γ.val)) := by
    have hcoeff : coordinateCoefficientDerivative (sobolevCoefficientDerivative γ.val b) j =
        sobolevCoefficientDerivative
          (γ.val.increment j (SobolevMultiIndex.increment_admissible γ.property horder)) b :=
      coordinate_sobolevCoefficientDerivative (b := b) γ.val hb j
        (SobolevMultiIndex.increment_admissible γ.property horder)
    have hD : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
        ‖coordinateCoefficientDerivative (sobolevCoefficientDerivative γ.val b) j x‖ ≤
          C (γ.val.increment j (SobolevMultiIndex.increment_admissible γ.property horder)) := by
      filter_upwards [hC
        (γ.val.increment j (SobolevMultiIndex.increment_admissible γ.property horder))] with x hx
      rw [congrFun hcoeff x]
      exact hx
    have hid := weak_coordinate_product_rule j (sobolevCoefficientDerivative γ.val b)
      (contDiff_sobolevCoefficientDerivative γ.val hb) (hC γ.val) hD
      (g (β.subIndex γ.val))
      (g ((β.subIndex γ.val).increment j
        (SobolevMultiIndex.subIndex_increment_admissible β γ.val horder)))
      (sobolevWeakGraph_adjacent_identity hg (β.subIndex γ.val) j
        (SobolevMultiIndex.subIndex_increment_admissible β γ.val horder)) φ
    have hm := boundedMultiplier_congr (E := ℂ)
      (μ := (volume : Measure Spatial.EuclideanSpace3))
      (contDiff_coordinateCoefficientDerivative (sobolevCoefficientDerivative γ.val b)
        (contDiff_sobolevCoefficientDerivative γ.val hb) j).continuous.measurable
      (contDiff_sobolevCoefficientDerivative
        (γ.val.increment j (SobolevMultiIndex.increment_admissible γ.property horder)) hb).continuous.measurable
      hD (hC (γ.val.increment j (SobolevMultiIndex.increment_admissible γ.property horder)))
      (Filter.Eventually.of_forall (fun x => congrFun hcoeff x))
    rw [hm] at hid
    dsimp only [L, K, H]
    simp only [innerSL_apply_apply]
    exact hid
  change L (∑ γ ∈ (β.increment j horder).lowerBox,
      (β.increment j horder).chooseCoeff γ • H γ ((β.increment j horder).subIndex γ)) =
    -K (∑ γ ∈ β.lowerBox, β.chooseCoeff γ • H γ (β.subIndex γ))
  rw [SobolevMultiIndex.sum_chooseCoeff_increment β j horder H]
  rw [← Finset.sum_attach β.lowerBox (fun γ => β.chooseCoeff γ •
    H γ ((β.subIndex γ).increment j
      (SobolevMultiIndex.subIndex_increment_admissible β γ horder)))]
  rw [← Finset.sum_add_distrib]
  simp only [← nsmul_add]
  calc
    _ = ∑ γ ∈ β.lowerBox.attach, β.chooseCoeff γ.val •
        L (H γ.val ((β.subIndex γ.val).increment j
            (SobolevMultiIndex.subIndex_increment_admissible β γ.val horder)) +
          H (γ.val.increment j (SobolevMultiIndex.increment_admissible γ.property horder))
            (β.subIndex γ.val)) := by simp only [map_sum, map_nsmul]
    _ = ∑ γ ∈ β.lowerBox.attach, β.chooseCoeff γ.val • (-K (H γ.val (β.subIndex γ.val))) := by
      apply Finset.sum_congr rfl
      intro γ hγ
      rw [hweak γ]
    _ = _ := by
      rw [← Finset.sum_attach β.lowerBox (fun γ => β.chooseCoeff γ • H γ (β.subIndex γ))]
      simp only [map_sum, map_nsmul]
      simp only [smul_neg, Finset.sum_neg_distrib]

/-- Multiplication by a bounded smooth coefficient, represented in the existing weak Sobolev space. -/
def sobolevMultiplication (b : Spatial.EuclideanSpace3 → ℂ) (hb : ContDiff ℝ ∞ b)
    (C : SobolevMultiIndex m → ℝ)
    (hC : ∀ γ : SobolevMultiIndex m, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖sobolevCoefficientDerivative γ b x‖ ≤ C γ) (g : SobolevWeakSpace m) : SobolevWeakSpace m :=
  ⟨sobolevProductAmbient b hb C hC g.val, sobolevProductAmbient_mem b hb C hC g.property⟩

/-- Each actual graph coordinate is the full admitted-order Leibniz sum. -/
theorem sobolevMultiplication_coordinate (b : Spatial.EuclideanSpace3 → ℂ) (hb : ContDiff ℝ ∞ b)
    (C : SobolevMultiIndex m → ℝ)
    (hC : ∀ γ : SobolevMultiIndex m, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖sobolevCoefficientDerivative γ b x‖ ≤ C γ)
    (g : SobolevWeakSpace m) (β : SobolevMultiIndex m) :
    (sobolevMultiplication b hb C hC g).val β =
      ∑ γ ∈ β.lowerBox, β.chooseCoeff γ •
        boundedMultiplier (sobolevCoefficientDerivative γ b)
          (contDiff_sobolevCoefficientDerivative γ hb).continuous.measurable (hC γ)
          (g.val (β.subIndex γ)) := rfl

/-- The zeroth graph coordinate is the original coefficient multiplier, not a new product class. -/
theorem sobolevMultiplication_zeroth (b : Spatial.EuclideanSpace3 → ℂ) (hb : ContDiff ℝ ∞ b)
    (C : SobolevMultiIndex m → ℝ)
    (hC : ∀ γ : SobolevMultiIndex m, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖sobolevCoefficientDerivative γ b x‖ ≤ C γ) (g : SobolevWeakSpace m) :
    (sobolevMultiplication b hb C hC g).val (SobolevMultiIndex.zero m) =
      boundedMultiplier b hb.continuous.measurable
        (by simpa only [sobolevCoefficientDerivative_zero] using hC (SobolevMultiIndex.zero m))
        (g.val (SobolevMultiIndex.zero m)) := by
  classical
  rw [sobolevMultiplication_coordinate]
  simp only [SobolevMultiIndex.lowerBox_zero, Finset.sum_singleton,
    SobolevMultiIndex.chooseCoeff_self, one_nsmul, SobolevMultiIndex.subIndex_self,
    sobolevCoefficientDerivative_zero]

end Spatial.Analysis

import ExcitationUpperBound.Analysis.FiniteCoulombMultiplier
import ExcitationUpperBound.Analysis.Sobolev.SobolevMultiplication

/-! Finite-C^m bounded coefficients act on the existing H^m weak graph.
The original finite Leibniz/Pascal recurrence is combined with C¹ weak
products; no infinite differentiability assumption is made. -/
noncomputable section
open MeasureTheory Finset
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis
variable {m : ℕ}

lemma finiteContDiff_sobolevCoefficientDerivative {b : Spatial.EuclideanSpace3 → ℂ}
    (hb : ContDiff ℝ m b) (β : SobolevMultiIndex m) (k : ℕ)
    (horder : β.degree + k ≤ m) : ContDiff ℝ k (sobolevCoefficientDerivative β b) := by
  exact coordinateWordDerivative_contDiff hb β.word k
    (by simpa only [SobolevMultiIndex.word_length] using horder)

lemma finiteCoefficient_measurable {b : Spatial.EuclideanSpace3 → ℂ}
    (hb : ContDiff ℝ m b) (β : SobolevMultiIndex m) :
    Measurable (sobolevCoefficientDerivative β b) :=
  (finiteContDiff_sobolevCoefficientDerivative hb β 0
    (by simpa only [Nat.add_zero, SobolevMultiIndex.degree] using β.property)).continuous.measurable

lemma coordinate_sobolevCoefficientDerivative_finite (β : SobolevMultiIndex m)
    {b : Spatial.EuclideanSpace3 → ℂ} (hb : ContDiff ℝ m b) (j : Fin 3)
    (horder : β.degree + 1 ≤ m) :
    coordinateCoefficientDerivative (sobolevCoefficientDerivative β b) j =
      sobolevCoefficientDerivative (β.increment j horder) b := by
  have hp : (β.increment j horder).word.Perm (j :: β.word) :=
    (β.word_increment_perm j horder).trans (by simpa using (List.perm_append_comm β.word [j]))
  have hlen : (β.increment j horder).word.length ≤ m := by
    rw [SobolevMultiIndex.word_length, SobolevMultiIndex.degree_increment]
    exact horder
  exact (coordinateWordDerivative_perm hp hb hlen).symm

/-- Literal finite Leibniz coordinates, with natural coefficients and the existing bounded multiplier. -/
def finiteSobolevProductCoordinate (β : SobolevMultiIndex m) (b : Spatial.EuclideanSpace3 → ℂ)
    (hb : ContDiff ℝ m b) (C : SobolevMultiIndex m → ℝ)
    (hC : ∀ γ : SobolevMultiIndex m, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖sobolevCoefficientDerivative γ b x‖ ≤ C γ) (g : SobolevAmbient m) : Spatial.OnePhonon :=
  ∑ γ ∈ β.lowerBox, β.chooseCoeff γ •
    boundedMultiplier (sobolevCoefficientDerivative γ b)
      (finiteCoefficient_measurable hb γ) (hC γ)
      (g (β.subIndex γ))

def finiteSobolevProductAmbient (b : Spatial.EuclideanSpace3 → ℂ) (hb : ContDiff ℝ m b)
    (C : SobolevMultiIndex m → ℝ)
    (hC : ∀ γ : SobolevMultiIndex m, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖sobolevCoefficientDerivative γ b x‖ ≤ C γ) (g : SobolevAmbient m) : SobolevAmbient m :=
  WithLp.toLp 2 (fun β => finiteSobolevProductCoordinate β b hb C hC g)

/-- First-order weak product identities and the finite-box Pascal recurrence give all
adjacent weak identities; the existing criterion then identifies the original closed graph. -/
theorem finiteSobolevProductAmbient_mem (b : Spatial.EuclideanSpace3 → ℂ) (hb : ContDiff ℝ m b)
    (C : SobolevMultiIndex m → ℝ)
    (hC : ∀ γ : SobolevMultiIndex m, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖sobolevCoefficientDerivative γ b x‖ ≤ C γ)
    {g : SobolevAmbient m} (hg : g ∈ sobolevWeakGraph m) :
    finiteSobolevProductAmbient b hb C hC g ∈ sobolevWeakGraph m := by
  classical
  apply mem_sobolevWeakGraph_of_adjacent_identities
  intro β j horder φ
  let H (γ δ : SobolevMultiIndex m) : Spatial.OnePhonon :=
    boundedMultiplier (sobolevCoefficientDerivative γ b)
      (finiteCoefficient_measurable hb γ) (hC γ) (g δ)
  let L := innerSL ℂ (CompactSchwartzTest.toLp 2 φ)
  let K := innerSL ℂ (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ))
  have hweak (γ : {γ : SobolevMultiIndex m // γ ∈ β.lowerBox}) :
      L (H γ.val ((β.subIndex γ.val).increment j
          (SobolevMultiIndex.subIndex_increment_admissible β γ.val horder)) +
        H (γ.val.increment j (SobolevMultiIndex.increment_admissible γ.property horder))
          (β.subIndex γ.val)) = -K (H γ.val (β.subIndex γ.val)) := by
    have hγ : ContDiff ℝ 1 (sobolevCoefficientDerivative γ.val b) :=
      finiteContDiff_sobolevCoefficientDerivative hb γ.val 1
        (SobolevMultiIndex.increment_admissible γ.property horder)
    have hcoeff : coordinateCoefficientDerivative (sobolevCoefficientDerivative γ.val b) j =
        sobolevCoefficientDerivative
          (γ.val.increment j (SobolevMultiIndex.increment_admissible γ.property horder)) b :=
      coordinate_sobolevCoefficientDerivative_finite (b := b) γ.val hb j
        (SobolevMultiIndex.increment_admissible γ.property horder)
    have hD : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
        ‖coordinateCoefficientDerivative (sobolevCoefficientDerivative γ.val b) j x‖ ≤
          C (γ.val.increment j (SobolevMultiIndex.increment_admissible γ.property horder)) := by
      filter_upwards [hC
        (γ.val.increment j (SobolevMultiIndex.increment_admissible γ.property horder))] with x hx
      rw [congrFun hcoeff x]
      exact hx
    have hid := weak_coordinate_product_rule_c1 j (sobolevCoefficientDerivative γ.val b)
      hγ (hC γ.val) hD
      (g (β.subIndex γ.val))
      (g ((β.subIndex γ.val).increment j
        (SobolevMultiIndex.subIndex_increment_admissible β γ.val horder)))
      (sobolevWeakGraph_adjacent_identity hg (β.subIndex γ.val) j
        (SobolevMultiIndex.subIndex_increment_admissible β γ.val horder)) φ
    have hm := boundedMultiplier_congr (E := ℂ)
      (μ := (volume : Measure Spatial.EuclideanSpace3))
      ((hγ.continuous_fderiv (by simp)).clm_apply continuous_const).measurable
      (finiteCoefficient_measurable hb
        (γ.val.increment j (SobolevMultiIndex.increment_admissible γ.property horder)))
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

/-- A bounded finite-C^m coefficient acts in the original weak Sobolev graph. -/
def finiteSobolevMultiplication (b : Spatial.EuclideanSpace3 → ℂ) (hb : ContDiff ℝ m b)
    (C : SobolevMultiIndex m → ℝ)
    (hC : ∀ γ : SobolevMultiIndex m, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖sobolevCoefficientDerivative γ b x‖ ≤ C γ) (g : SobolevWeakSpace m) : SobolevWeakSpace m :=
  ⟨finiteSobolevProductAmbient b hb C hC g.val, finiteSobolevProductAmbient_mem b hb C hC g.property⟩

/-- Each actual graph coordinate is the full admitted-order Leibniz sum. -/
theorem finiteSobolevMultiplication_coordinate (b : Spatial.EuclideanSpace3 → ℂ) (hb : ContDiff ℝ m b)
    (C : SobolevMultiIndex m → ℝ)
    (hC : ∀ γ : SobolevMultiIndex m, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖sobolevCoefficientDerivative γ b x‖ ≤ C γ)
    (g : SobolevWeakSpace m) (β : SobolevMultiIndex m) :
    (finiteSobolevMultiplication b hb C hC g).val β =
      ∑ γ ∈ β.lowerBox, β.chooseCoeff γ •
        boundedMultiplier (sobolevCoefficientDerivative γ b)
          (finiteCoefficient_measurable hb γ) (hC γ)
          (g.val (β.subIndex γ)) := rfl

/-- The zeroth graph coordinate is the original coefficient multiplier, not a new product class. -/
theorem finiteSobolevMultiplication_zeroth (b : Spatial.EuclideanSpace3 → ℂ) (hb : ContDiff ℝ m b)
    (C : SobolevMultiIndex m → ℝ)
    (hC : ∀ γ : SobolevMultiIndex m, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖sobolevCoefficientDerivative γ b x‖ ≤ C γ) (g : SobolevWeakSpace m) :
    (finiteSobolevMultiplication b hb C hC g).val (SobolevMultiIndex.zero m) =
      boundedMultiplier b hb.continuous.measurable
        (by simpa only [sobolevCoefficientDerivative_zero] using hC (SobolevMultiIndex.zero m))
        (g.val (SobolevMultiIndex.zero m)) := by
  classical
  rw [finiteSobolevMultiplication_coordinate]
  simp only [SobolevMultiIndex.lowerBox_zero, Finset.sum_singleton,
    SobolevMultiIndex.chooseCoeff_self, one_nsmul, SobolevMultiIndex.subIndex_self,
    sobolevCoefficientDerivative_zero]

/-- The constructed value represents the literal coefficient times the
original zeroth L² representative. -/
theorem finiteSobolevMultiplication_zeroth_ae (b : Spatial.EuclideanSpace3 → ℂ)
    (hb : ContDiff ℝ m b) (C : SobolevMultiIndex m → ℝ)
    (hC : ∀ γ : SobolevMultiIndex m, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖sobolevCoefficientDerivative γ b x‖ ≤ C γ) (g : SobolevWeakSpace m) :
    (finiteSobolevMultiplication b hb C hC g).val (SobolevMultiIndex.zero m) =ᵐ[volume]
      (fun x => b x * g.val (SobolevMultiIndex.zero m) x) := by
  rw [finiteSobolevMultiplication_zeroth]
  have hz : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖b x‖ ≤ C (SobolevMultiIndex.zero m) := by
    simpa only [sobolevCoefficientDerivative_zero] using hC (SobolevMultiIndex.zero m)
  filter_upwards [boundedMultiplier_ae b hb.continuous.measurable hz
    (g.val (SobolevMultiIndex.zero m))] with x hx
  exact hx.symm

end Spatial.Analysis

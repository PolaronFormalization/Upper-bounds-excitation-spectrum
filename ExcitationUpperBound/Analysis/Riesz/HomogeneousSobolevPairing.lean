import ExcitationUpperBound.Analysis.Sobolev.SobolevSixEmbedding
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Compact-test duality on actual L⁶ classes, for the weak gradient of the
homogeneous completion. The scalar pairing is conjugate linear in its test. -/
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace
namespace Spatial.Analysis

private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num

private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩
private local instance : ENNReal.HolderTriple (6 / 5) 6 1 := by
  constructor
  rw [← sixFifths_coe, ← ENNReal.coe_inv (by norm_num : (6 / 5 : ℝ≥0) ≠ 0)]
  have h6 : ((6 : ℝ≥0) : ℝ≥0∞) = 6 := by norm_num
  rw [← h6, ← ENNReal.coe_inv (by norm_num : (6 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
  norm_num

lemma integrable_compactTest_pairing_six (φ : CompactSchwartzTest)
    (u : Lp ℂ 6 (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun x => star (φ.val x) * u x) volume := by
  exact (φ.val.memLp (6 / 5) volume).star.integrable_mul (Lp.memLp u)

/-- The ordinary conjugate-first integral on the existing L⁶ carrier. -/
def compactTestPairingSixLinear (φ : CompactSchwartzTest) :
    Lp ℂ 6 (volume : Measure Spatial.EuclideanSpace3) →ₗ[ℂ] ℂ where
  toFun u := ∫ x, star (φ.val x) * u x
  map_add' u v := by
    calc
      (∫ x, star (φ.val x) * (u + v) x) =
          ∫ x, star (φ.val x) * u x + star (φ.val x) * v x := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add u v] with x hx
        simp only [hx, Pi.add_apply, mul_add]
      _ = _ := integral_add (integrable_compactTest_pairing_six φ u)
        (integrable_compactTest_pairing_six φ v)
  map_smul' c u := by
    calc
      (∫ x, star (φ.val x) * (c • u) x) =
          ∫ x, c * (star (φ.val x) * u x) := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c u] with x hx
        simp only [hx, Pi.smul_apply, smul_eq_mul]
        ring
      _ = _ := integral_const_mul c _

lemma compactTestPairingSixLinear_norm_le (φ : CompactSchwartzTest)
    (u : Lp ℂ 6 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖compactTestPairingSixLinear φ u‖ ≤
      ‖CompactSchwartzTest.toLp (6 / 5) φ‖ * ‖u‖ := by
  have hφ := (φ.val.memLp (6 / 5) volume).star
  have hu := Lp.memLp u
  have hh := eLpNorm_smul_le_mul_eLpNorm (p := (6 / 5 : ℝ≥0∞))
    (q := (6 : ℝ≥0∞)) (r := (1 : ℝ≥0∞))
    hφ.aestronglyMeasurable hu.aestronglyMeasurable
  have he : ‖∫ x, star (φ.val x) * u x‖ₑ ≤
      eLpNorm φ.val (6 / 5) volume * eLpNorm u 6 volume := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    change eLpNorm (fun x => star (φ.val x) * u x) 1 volume ≤ _ at hh
    have hOne : eLpNorm (fun x => star (φ.val x) * u x) 1 volume =
        ∫⁻ x, ‖star (φ.val x) * u x‖ₑ := by
      exact eLpNorm_one_eq_lintegral_eNorm
        (f := fun x => star (φ.val x) * u x)
        (hφ.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    rw [hOne, eLpNorm_star] at hh
    exact hh
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (φ.val.memLp (6 / 5) volume).eLpNorm_ne_top hu.eLpNorm_ne_top) he
  have hnorm : ‖CompactSchwartzTest.toLp (6 / 5) φ‖ =
      (eLpNorm φ.val (6 / 5) volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (CompactSchwartzTest.toLp_ae (6 / 5) φ)]
  simpa only [compactTestPairingSixLinear, LinearMap.coe_mk, AddHom.coe_mk,
    toReal_eNorm, ENNReal.toReal_mul, hnorm, Lp.norm_def] using hr

/-- Hölder with exponents 6/5 and 6 makes the actual integral a bounded complex map. -/
def compactTestPairingSix (φ : CompactSchwartzTest) :
    Lp ℂ 6 (volume : Measure Spatial.EuclideanSpace3) →L[ℂ] ℂ :=
  (compactTestPairingSixLinear φ).mkContinuous
    ‖CompactSchwartzTest.toLp (6 / 5) φ‖ (compactTestPairingSixLinear_norm_le φ)

@[simp] lemma compactTestPairingSix_apply (φ : CompactSchwartzTest)
    (u : Lp ℂ 6 (volume : Measure Spatial.EuclideanSpace3)) :
    compactTestPairingSix φ u = ∫ x, star (φ.val x) * u x := rfl

/-- Agreement on L²∩L⁶ uses actual representatives; the first slot is conjugated. -/
lemma compactTestPairingSix_eq_inner (φ : CompactSchwartzTest)
    (u₂ : Spatial.OnePhonon)
    (u₆ : Lp ℂ 6 (volume : Measure Spatial.EuclideanSpace3))
    (hu : u₆ =ᵐ[volume] u₂) :
    compactTestPairingSix φ u₆ = ⟪CompactSchwartzTest.toLp 2 φ, u₂⟫_ℂ := by
  rw [compactTestPairingSix_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, CompactSchwartzTest.toLp_ae 2 φ] with x hx hφ
  simp only [hx, hφ, RCLike.inner_apply', starRingEnd_apply]

/-- The derivative test functional appearing with a minus sign in the weak equation. -/
def compactDerivativePairingSix (j : Fin 3) (φ : CompactSchwartzTest) :
    Lp ℂ 6 (volume : Measure Spatial.EuclideanSpace3) →L[ℂ] ℂ :=
  compactTestPairingSix (CompactSchwartzTest.coordinateDerivative j φ)

lemma compactDerivativePairingSix_eq_inner (j : Fin 3) (φ : CompactSchwartzTest)
    (u₂ : Spatial.OnePhonon)
    (u₆ : Lp ℂ 6 (volume : Measure Spatial.EuclideanSpace3))
    (hu : u₆ =ᵐ[volume] u₂) :
    compactDerivativePairingSix j φ u₆ =
      ⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ), u₂⟫_ℂ :=
  compactTestPairingSix_eq_inner _ _ _ hu

/-- The sign in the weak derivative identity agrees with the existing H¹ graph. -/
lemma sobolev_weak_gradient_pairing_six (g : SobolevWeakSpace 1)
    (j : Fin 3) (φ : CompactSchwartzTest) :
    ⟪CompactSchwartzTest.toLp 2 φ, g.val (sobolevFirstIndex j)⟫_ℂ =
      -compactDerivativePairingSix j φ (sobolevToLpSix g) := by
  rw [compactDerivativePairingSix_eq_inner j φ _ _ (sobolevToLpSix_ae g)]
  exact sobolevWeakGraph_adjacent_identity g.property (SobolevMultiIndex.zero 1) j
    (by simp [SobolevMultiIndex.degree, SobolevMultiIndex.zero]) φ

end Spatial.Analysis

import ExcitationUpperBound.Analysis.Riesz.HomogeneousSobolevPairing
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.Normed.Operator.Extend

/-! The actual gradient range and its sharply bounded L⁶ value map. Its closure
is the concrete gradient completion; extension and weak-gradient identification
are subsequent obligations. No new inhomogeneous Sobolev carrier is introduced. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace
namespace Spatial.Analysis

private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The three actual weak L² derivatives, with their Euclidean product norm. -/
def sobolevGradientCLM : SobolevWeakSpace 1 →L[ℂ]
    PiLp 2 (fun _ : Fin 3 => Spatial.OnePhonon) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => Spatial.OnePhonon)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j => sobolevCoordinateCLM 1 (sobolevFirstIndex j)))

@[simp] lemma sobolevGradientCLM_apply (g : SobolevWeakSpace 1) (j : Fin 3) :
    sobolevGradientCLM g j = g.val (sobolevFirstIndex j) := rfl

lemma sobolevGradientCLM_norm (g : SobolevWeakSpace 1) :
    ‖sobolevGradientCLM g‖ = sobolevGradientNorm g := by
  change ‖sobolevGradientCLM g‖ = Real.sqrt (∑ j : Fin 3, ‖sobolevGradientCLM g j‖ ^ 2)
  rw [← PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => Spatial.OnePhonon) (sobolevGradientCLM g)]
  exact (Real.sqrt_sq (norm_nonneg _)).symm

/-- The existing H¹-to-L⁶ value operation is complex linear on actual AE classes. -/
def sobolevToLpSixLinear : SobolevWeakSpace 1 →ₗ[ℂ]
    Lp ℂ 6 (volume : Measure Spatial.EuclideanSpace3) where
  toFun := sobolevToLpSix
  map_add' g h := by
    apply Lp.ext
    filter_upwards [sobolevToLpSix_ae (g + h), sobolevToLpSix_ae g,
      sobolevToLpSix_ae h, Lp.coeFn_add (sobolevToLpSix g) (sobolevToLpSix h),
      Lp.coeFn_add (g.val (SobolevMultiIndex.zero 1))
        (h.val (SobolevMultiIndex.zero 1))] with x he hg hh hadd hgh
    exact he.trans (hgh.trans (by
      simp only [Pi.add_apply] at hadd ⊢
      rw [← hg, ← hh]
      exact hadd.symm))
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [sobolevToLpSix_ae (c • g), sobolevToLpSix_ae g,
      Lp.coeFn_smul c (sobolevToLpSix g),
      Lp.coeFn_smul c (g.val (SobolevMultiIndex.zero 1))] with x he hg hc hc0
    exact he.trans (hc0.trans (by simpa only [Pi.smul_apply, hg, RingHom.id_apply] using hc.symm))

lemma sobolevGradient_ker_le_value_ker :
    LinearMap.ker sobolevGradientCLM.toLinearMap ≤ LinearMap.ker sobolevToLpSixLinear := by
  intro g hg
  apply LinearMap.mem_ker.mpr
  apply norm_eq_zero.mp
  change ‖sobolevToLpSix g‖ = 0
  have hzero : sobolevGradientCLM g = 0 := LinearMap.mem_ker.mp hg
  have hz : sobolevGradientNorm g = 0 := by
    rw [← sobolevGradientCLM_norm, hzero, norm_zero]
  exact le_antisymm (by simpa only [hz, mul_zero] using sobolevToLpSix_norm_le g)
    (norm_nonneg _)

/-- The actual gradient range before completion, using only the existing H¹ graph. -/
def sobolevGradientRange : Submodule ℂ (PiLp 2 (fun _ : Fin 3 => Spatial.OnePhonon)) :=
  LinearMap.range sobolevGradientCLM.toLinearMap

/-- The L⁶ value descends to actual gradients: the sharp inequality eliminates the kernel. -/
def gradientRangeValueLinear : sobolevGradientRange →ₗ[ℂ]
    Lp ℂ 6 (volume : Measure Spatial.EuclideanSpace3) :=
  (sobolevGradientCLM.toLinearMap.rangeRestrict.liftOfSurjective
    sobolevGradientCLM.toLinearMap.surjective_rangeRestrict)
    ⟨sobolevToLpSixLinear, by
      intro g hg
      apply sobolevGradient_ker_le_value_ker
      exact LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hg))⟩

lemma gradientRangeValueLinear_apply (g : SobolevWeakSpace 1) :
    gradientRangeValueLinear (sobolevGradientCLM.toLinearMap.rangeRestrict g) =
      sobolevToLpSix g := by
  unfold gradientRangeValueLinear
  exact LinearMap.equivOfSurjective_apply
    (f := sobolevGradientCLM.toLinearMap.rangeRestrict)
    (g := sobolevToLpSixLinear)
    sobolevGradientCLM.toLinearMap.surjective_rangeRestrict _

lemma gradientRangeValueLinear_norm_le (q : sobolevGradientRange) :
    ‖gradientRangeValueLinear q‖ ≤ (4 / Real.sqrt 3) * ‖q‖ := by
  obtain ⟨g, hg⟩ := q.property
  have hq : sobolevGradientCLM.toLinearMap.rangeRestrict g = q := Subtype.ext hg
  rw [← hq, gradientRangeValueLinear_apply]
  change ‖sobolevToLpSix g‖ ≤ (4 / Real.sqrt 3) * ‖sobolevGradientCLM g‖
  rw [sobolevGradientCLM_norm]
  exact sobolevToLpSix_norm_le g

/-- The sharply bounded value map on the actual gradient range. -/
def gradientRangeValue : sobolevGradientRange →L[ℂ]
    Lp ℂ 6 (volume : Measure Spatial.EuclideanSpace3) :=
  gradientRangeValueLinear.mkContinuous (4 / Real.sqrt 3) gradientRangeValueLinear_norm_le

/-- The gradient closure equals the closure of actual compact-test gradients.
Thus this closure is precisely the source's gradient completion of the compact core. -/
lemma closure_range_compactTestGradient :
    closure (Set.range (fun φ : CompactSchwartzTest =>
      sobolevGradientCLM (compactTestToSobolev 1 φ))) =
    closure (sobolevGradientRange : Set (PiLp 2 (fun _ : Fin 3 => Spatial.OnePhonon))) := by
  apply le_antisymm
  · apply closure_mono
    rintro _ ⟨φ, rfl⟩
    exact ⟨compactTestToSobolev 1 φ, rfl⟩
  · apply closure_minimal
    · rintro _ ⟨g, rfl⟩
      obtain ⟨_, _, f, _, _, _, ht⟩ := exists_sobolevCore_approximation 1 g
      exact mem_closure_of_tendsto (sobolevGradientCLM.continuous.tendsto g |>.comp ht)
        (Eventually.of_forall (fun n => Set.mem_range_self (f n)))
    · exact isClosed_closure

end Spatial.Analysis

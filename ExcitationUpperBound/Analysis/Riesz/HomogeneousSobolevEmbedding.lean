import ExcitationUpperBound.Analysis.Riesz.HomogeneousSobolevCompletion

/-! The actual gradient completion, its sharp L⁶ embedding, and identification
of its completed L² coordinates as weak derivatives. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace
namespace Spatial.Analysis

private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The complete closed subspace of actual L² gradients. -/
abbrev HomogeneousSobolevSpace := sobolevGradientRange.topologicalClosure

/-- The dense norm-preserving inclusion of the actual gradient range. -/
def homogeneousGradientInclusion : sobolevGradientRange →ₗᵢ[ℂ] HomogeneousSobolevSpace where
  toLinearMap := Submodule.inclusion sobolevGradientRange.le_topologicalClosure
  norm_map' _ := rfl

lemma denseRange_homogeneousGradientInclusion : DenseRange homogeneousGradientInclusion := by
  exact (denseRange_inclusion_iff sobolevGradientRange.le_topologicalClosure).mpr
    (by intro q hq; exact hq)

/-- The closure is exactly the gradient completion of the original compact core. -/
lemma homogeneousSobolevSpace_coe :
    (sobolevGradientRange.topologicalClosure : Set (PiLp 2 (fun _ : Fin 3 => Spatial.OnePhonon))) =
      closure (Set.range (fun φ : CompactSchwartzTest =>
        sobolevGradientCLM (compactTestToSobolev 1 φ))) :=
  closure_range_compactTestGradient.symm

/-- The unique continuous extension of the sharply bounded actual value map. -/
def homogeneousSobolevValue : HomogeneousSobolevSpace →L[ℂ]
    Lp ℂ 6 (volume : Measure Spatial.EuclideanSpace3) :=
  gradientRangeValue.extend homogeneousGradientInclusion.toContinuousLinearMap

lemma homogeneousSobolevValue_inclusion (q : sobolevGradientRange) :
    homogeneousSobolevValue (homogeneousGradientInclusion q) = gradientRangeValue q := by
  exact gradientRangeValue.extend_eq denseRange_homogeneousGradientInclusion
    homogeneousGradientInclusion.isometry.isUniformInducing q

/-- The source constant survives completion in the gradient norm. -/
theorem homogeneousSobolevValue_norm_le (q : HomogeneousSobolevSpace) :
    ‖homogeneousSobolevValue q‖ ≤ (4 / Real.sqrt 3) * ‖q‖ := by
  refine denseRange_homogeneousGradientInclusion.induction_on q
    (isClosed_le homogeneousSobolevValue.continuous.norm
      (continuous_const.mul continuous_norm)) ?_
  intro r
  rw [homogeneousSobolevValue_inclusion, homogeneousGradientInclusion.norm_map]
  exact gradientRangeValueLinear_norm_le r

/-- The completed gradient coordinates, as actual L² classes. -/
def homogeneousSobolevGradientCoordinate (j : Fin 3) :
    HomogeneousSobolevSpace →L[ℂ] Spatial.OnePhonon :=
  (PiLp.proj 2 (fun _ : Fin 3 => Spatial.OnePhonon) j).comp
    sobolevGradientRange.topologicalClosure.subtypeL

@[simp] lemma homogeneousSobolevGradientCoordinate_apply (j : Fin 3)
    (q : HomogeneousSobolevSpace) : homogeneousSobolevGradientCoordinate j q = q.val j := rfl

/-- Completed coordinates are the weak gradient of the actual L⁶ value. Hölder
6/5–6 and L² duality justify passage from the dense range to its completion. -/
theorem homogeneousSobolev_weak_gradient (q : HomogeneousSobolevSpace)
    (j : Fin 3) (φ : CompactSchwartzTest) :
    ⟪CompactSchwartzTest.toLp 2 φ, q.val j⟫_ℂ =
      -compactDerivativePairingSix j φ (homogeneousSobolevValue q) := by
  have hc : IsClosed {q : HomogeneousSobolevSpace |
      ⟪CompactSchwartzTest.toLp 2 φ, homogeneousSobolevGradientCoordinate j q⟫_ℂ =
      -compactDerivativePairingSix j φ (homogeneousSobolevValue q)} :=
    isClosed_eq
      ((innerSL ℂ (CompactSchwartzTest.toLp 2 φ)).continuous.comp
        (homogeneousSobolevGradientCoordinate j).continuous)
      (((compactDerivativePairingSix j φ).continuous.comp homogeneousSobolevValue.continuous).neg)
  refine denseRange_homogeneousGradientInclusion.induction_on q hc ?_
  intro r
  obtain ⟨g, hg⟩ := r.property
  have hr : sobolevGradientCLM.toLinearMap.rangeRestrict g = r := Subtype.ext hg
  rw [homogeneousSobolevValue_inclusion, ← hr]
  change ⟪CompactSchwartzTest.toLp 2 φ, sobolevGradientCLM g j⟫_ℂ =
    -compactDerivativePairingSix j φ
      (gradientRangeValueLinear (sobolevGradientCLM.toLinearMap.rangeRestrict g))
  rw [gradientRangeValueLinear_apply]
  exact sobolev_weak_gradient_pairing_six g j φ

/-- The value map has no invisible constants: a zero L⁶ value has zero actual gradient. -/
theorem homogeneousSobolevValue_injective : Function.Injective homogeneousSobolevValue := by
  intro q r hqr
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext j
  apply (CompactSchwartzTest.denseRange_toLp 2 (by norm_num)).eq_of_inner_right ℂ
  intro φ
  rw [homogeneousSobolev_weak_gradient, homogeneousSobolev_weak_gradient, hqr]

lemma homogeneousSobolevValue_eq_zero_iff (q : HomogeneousSobolevSpace) :
    homogeneousSobolevValue q = 0 ↔ q = 0 := by
  constructor
  · intro h
    apply homogeneousSobolevValue_injective
    simpa only [map_zero] using h
  · rintro rfl
    exact map_zero _

end Spatial.Analysis

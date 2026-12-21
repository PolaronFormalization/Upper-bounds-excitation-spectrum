import ExcitationUpperBound.Analysis.Riesz.RieszGradientOperator
import ExcitationUpperBound.Analysis.Riesz.RieszTestGradient
import ExcitationUpperBound.Analysis.Riesz.HomogeneousSobolevEmbedding

/-! The actual bounded I₁:L²→L⁶ map, obtained by placing the proved isometric
L² gradient field in the existing homogeneous completion. No second completion
or all-L²-to-L² value operator is introduced. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace
namespace Spatial.Analysis

private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

lemma rieszGradientComponent_test (j : Fin 3) (φ : CompactSchwartzTest) :
    rieszGradientComponent j (CompactSchwartzTest.toLp 2 φ) = rieszTestDerivative j φ := by
  apply (physicalFourierUnitary (H := ℂ)).injective
  apply Lp.ext
  filter_upwards [physicalFourier_rieszGradientComponent_ae j (CompactSchwartzTest.toLp 2 φ),
    physicalFourier_rieszTestDerivative_ae j φ] with k hG hD
  rw [hG, hD]
  simp only [rieszGradientSymbol, rieszTestGradientFourier, Complex.real_smul,
    Complex.ofReal_inv, mul_assoc]

/-- The all-L² gradient map agrees with the actual weak gradient on the test domain. -/
lemma rieszGradientOperator_test (φ : CompactSchwartzTest) :
    rieszGradientOperator (CompactSchwartzTest.toLp 2 φ) = sobolevGradientCLM (rieszTestSobolev φ) := by
  apply WithLp.ofLp_injective 2
  funext j
  change rieszGradientComponent j (CompactSchwartzTest.toLp 2 φ) =
    (rieszTestSobolev φ).val (sobolevFirstIndex j)
  rw [rieszTestSobolev_first, rieszGradientComponent_test]

/-- Density places the actual gradient of every original L² vector in the
already verified closed gradient completion. -/
theorem rieszGradientOperator_mem_homogeneous (u : Spatial.OnePhonon) :
    rieszGradientOperator u ∈ sobolevGradientRange.topologicalClosure := by
  have hc : IsClosed {u : Spatial.OnePhonon |
      rieszGradientOperator u ∈ sobolevGradientRange.topologicalClosure} :=
    sobolevGradientRange.isClosed_topologicalClosure.preimage rieszGradientOperator.continuous
  refine (CompactSchwartzTest.denseRange_toLp 2 (by norm_num)).induction_on u hc ?_
  intro φ
  rw [rieszGradientOperator_test]
  exact sobolevGradientRange.le_topologicalClosure ⟨rieszTestSobolev φ, rfl⟩

/-- The actual continuous linear gradient map with codomain restricted to the
original homogeneous Sobolev completion. -/
def rieszHomogeneousGradient : Spatial.OnePhonon →L[ℂ] HomogeneousSobolevSpace :=
  rieszGradientOperator.codRestrict sobolevGradientRange.topologicalClosure
    rieszGradientOperator_mem_homogeneous

@[simp] lemma rieszHomogeneousGradient_val (u : Spatial.OnePhonon) :
    (rieszHomogeneousGradient u).val = rieszGradientOperator u := rfl

lemma rieszHomogeneousGradient_norm (u : Spatial.OnePhonon) :
    ‖rieszHomogeneousGradient u‖ = ‖u‖ := rieszGradientOperator_norm u

/-- The actual bounded L²→L⁶ Riesz extension, composed with the existing
homogeneous value map. Its weak gradient remains in the original L² product. -/
def rieszSobolevOperator : Spatial.OnePhonon →L[ℂ]
    Lp ℂ 6 (volume : Measure Spatial.EuclideanSpace3) :=
  homogeneousSobolevValue.comp rieszHomogeneousGradient

/-- The exact source Sobolev constant is retained for every actual L² input. -/
theorem rieszSobolevOperator_norm_le (u : Spatial.OnePhonon) :
    ‖rieszSobolevOperator u‖ ≤ (4 / Real.sqrt 3) * ‖u‖ := by
  change ‖homogeneousSobolevValue (rieszHomogeneousGradient u)‖ ≤ _
  exact (homogeneousSobolevValue_norm_le _).trans_eq
    (congrArg (fun r : ℝ => (4 / Real.sqrt 3) * r) (rieszHomogeneousGradient_norm u))

lemma norm_rieszSobolevOperator_le : ‖rieszSobolevOperator‖ ≤ 4 / Real.sqrt 3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  exact rieszSobolevOperator_norm_le

/-- The extension has the actual L² weak gradient G, in the ordinary compact-test pairing. -/
theorem rieszSobolevOperator_weak_gradient (u : Spatial.OnePhonon)
    (j : Fin 3) (φ : CompactSchwartzTest) :
    ⟪CompactSchwartzTest.toLp 2 φ, rieszGradientComponent j u⟫_ℂ =
      -compactDerivativePairingSix j φ (rieszSobolevOperator u) := by
  exact homogeneousSobolev_weak_gradient (rieszHomogeneousGradient u) j φ

/-- On the original compact test domain the extension is the already identified
actual singular convolution class. -/
theorem rieszSobolevOperator_test (φ : CompactSchwartzTest) :
    rieszSobolevOperator (CompactSchwartzTest.toLp 2 φ) = rieszTestLpSix φ := by
  let q : sobolevGradientRange := ⟨sobolevGradientCLM (rieszTestSobolev φ),
    ⟨rieszTestSobolev φ, rfl⟩⟩
  have hq : rieszHomogeneousGradient (CompactSchwartzTest.toLp 2 φ) =
      homogeneousGradientInclusion q := by
    apply Subtype.ext
    exact rieszGradientOperator_test φ
  change homogeneousSobolevValue (rieszHomogeneousGradient (CompactSchwartzTest.toLp 2 φ)) = _
  calc
    _ = homogeneousSobolevValue (homogeneousGradientInclusion q) := congrArg homogeneousSobolevValue hq
    _ = gradientRangeValue q := homogeneousSobolevValue_inclusion q
    _ = rieszTestLpSix φ := gradientRangeValueLinear_apply (rieszTestSobolev φ)

lemma rieszSobolevOperator_test_ae (φ : CompactSchwartzTest) :
    rieszSobolevOperator (CompactSchwartzTest.toLp 2 φ) =ᵐ[volume] rieszTestConvolution φ := by
  rw [rieszSobolevOperator_test]
  exact rieszTestLpSix_ae φ

end Spatial.Analysis

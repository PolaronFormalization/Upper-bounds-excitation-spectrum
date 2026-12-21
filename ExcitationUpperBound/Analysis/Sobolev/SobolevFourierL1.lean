import ExcitationUpperBound.Analysis.Sobolev.SobolevFourierWeightedNorms
import ExcitationUpperBound.Analysis.Sobolev.SobolevWeightIntegral
import ExcitationUpperBound.Fiber.PhysicalFourierDecay
import StrongCoupling.Spatial.Analysis.PhysicalFourierRepresentation
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! The exact pi-constant Fourier L1 estimate and continuous vanishing H2 representative. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Spatial.Analysis

def inverseQuadraticFourierWeight (k : Spatial.EuclideanSpace3) : ℝ := (1 + ‖k‖ ^ 2)⁻¹

lemma inverseQuadraticFourierWeight_nonneg (k : Spatial.EuclideanSpace3) :
    0 ≤ inverseQuadraticFourierWeight k := inv_nonneg.mpr (by positivity)

lemma inverseQuadraticFourierWeight_memLp :
    MemLp inverseQuadraticFourierWeight 2 (volume : Measure Spatial.EuclideanSpace3) := by
  have hc : Continuous inverseQuadraticFourierWeight :=
    (continuous_const.add (continuous_norm.pow 2)).inv₀
      (fun k : Spatial.EuclideanSpace3 => by change 1 + ‖k‖ ^ 2 ≠ 0; positivity)
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  apply integrable_inverseQuadraticWeightSq.congr
  exact Eventually.of_forall (fun k => by
    change ((1 + ‖k‖ ^ 2) ^ 2)⁻¹ = ‖(1 + ‖k‖ ^ 2)⁻¹‖ ^ 2
    simp only [Real.norm_eq_abs, sq_abs, inv_pow])

lemma sobolevWeightedFourier_two (u : Spatial.OnePhonon) (k : Spatial.EuclideanSpace3) :
    sobolevWeightedFourier 2 u k = ((1 + ‖k‖ ^ 2 : ℝ) : ℂ) * physicalFourierUnitary u k := by
  unfold sobolevWeightedFourier sobolevPolynomialWeight
  norm_num

lemma norm_fourier_factor_quadraticWeight (u : Spatial.OnePhonon) (k : Spatial.EuclideanSpace3) :
    ‖physicalFourierUnitary u k‖ =
      inverseQuadraticFourierWeight k * ‖sobolevWeightedFourier 2 u k‖ := by
  have hB : 0 < 1 + ‖k‖ ^ 2 := by positivity
  rw [sobolevWeightedFourier_two, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB.le]
  simp only [inverseQuadraticFourierWeight, ← mul_assoc, inv_mul_cancel₀ hB.ne', one_mul]

/-- Cauchy--Schwarz with the actual reciprocal weight gives Fourier integrability. -/
lemma integrable_fourier_of_weighted_two (u : Spatial.OnePhonon)
    (hw : MemLp (sobolevWeightedFourier 2 u) 2 volume) :
    Integrable (physicalFourierUnitary u) volume := by
  have hp : MemLp (fun k => inverseQuadraticFourierWeight k * ‖sobolevWeightedFourier 2 u k‖)
      1 volume := inverseQuadraticFourierWeight_memLp.fun_mul hw.norm
  have hi := memLp_one_iff_integrable.mp hp
  apply hi.mono' (Lp.memLp (physicalFourierUnitary u)).aestronglyMeasurable
  exact Eventually.of_forall (fun k => (norm_fourier_factor_quadraticWeight u k).le)

/-- The source constant is exactly pi, from the verified reciprocal-weight mass pi squared. -/
theorem integral_norm_fourier_le_pi_weighted (u : Spatial.OnePhonon)
    (hw : MemLp (sobolevWeightedFourier 2 u) 2 volume) :
    (∫ k, ‖physicalFourierUnitary u k‖ ∂volume) ≤
      Real.pi * ‖hw.toLp (sobolevWeightedFourier 2 u)‖ := by
  have hK : MemLp inverseQuadraticFourierWeight (ENNReal.ofReal (2 : ℝ)) volume := by
    simpa only [ENNReal.ofReal_ofNat] using inverseQuadraticFourierWeight_memLp
  have hW : MemLp (fun k => ‖sobolevWeightedFourier 2 u k‖)
      (ENNReal.ofReal (2 : ℝ)) volume := by
    simpa only [ENNReal.ofReal_ofNat] using hw.norm
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall inverseQuadraticFourierWeight_nonneg)
    (Eventually.of_forall (fun k => norm_nonneg (sobolevWeightedFourier 2 u k))) hK hW
  simp only [Real.rpow_two] at hh
  have hKi : (∫ k, inverseQuadraticFourierWeight k ^ 2 ∂volume) = Real.pi ^ 2 := by
    simpa only [inverseQuadraticFourierWeight, inv_pow] using integral_inverseQuadraticWeightSq
  have hWi : (∫ k, ‖sobolevWeightedFourier 2 u k‖ ^ 2 ∂volume) =
      ‖hw.toLp (sobolevWeightedFourier 2 u)‖ ^ 2 := by
    rw [l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp] with k hk
    rw [hk]
  rw [hKi, hWi, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_pos Real.pi_pos,
    abs_of_nonneg (norm_nonneg _)] at hh
  calc
    _ = ∫ k, inverseQuadraticFourierWeight k * ‖sobolevWeightedFourier 2 u k‖ ∂volume :=
      integral_congr_ae (Eventually.of_forall (norm_fourier_factor_quadraticWeight u))
    _ ≤ _ := hh

lemma sobolevTwo_fourier_integrable (g : SobolevWeakSpace 2) :
    Integrable (physicalFourierUnitary (g.val (SobolevMultiIndex.zero 2))) volume :=
  integrable_fourier_of_weighted_two _
    ((exists_sobolevWeakSpace_iff_weightedFourier 2 _).mp ⟨g, rfl⟩)

/-- The H2 class has its actual continuous inverse-integral representative vanishing at infinity. -/
theorem sobolevTwo_continuous_representative (g : SobolevWeakSpace 2) :
    ∃ f : Spatial.EuclideanSpace3 → ℂ, Continuous f ∧
      Tendsto f (cocompact Spatial.EuclideanSpace3) (𝓝 0) ∧
      f =ᵐ[volume] (g.val (SobolevMultiIndex.zero 2) : Spatial.EuclideanSpace3 → ℂ) := by
  let u := g.val (SobolevMultiIndex.zero 2)
  let f := physicalFourierInvIntegral (physicalFourierUnitary u)
  have hi := sobolevTwo_fourier_integrable g
  refine ⟨f, (physicalFourierInvIntegral_continuous_vanishes _ hi).1,
    (physicalFourierInvIntegral_continuous_vanishes _ hi).2, ?_⟩
  have he := physicalFourierInvIntegral_compat (physicalFourierUnitary u) hi
    (Lp.memLp (physicalFourierUnitary u))
  rw [Lp.toLp_coeFn, LinearIsometryEquiv.symm_apply_apply] at he
  exact he

end Spatial.Analysis

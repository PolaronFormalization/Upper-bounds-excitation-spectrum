import ExcitationUpperBound.Pekar.UnitChoquardPotential
import ExcitationUpperBound.Pekar.ClassicalEuler
import ExcitationUpperBound.Analysis.Coherent.ClassicalWeakElliptic

/-! The actual unit-Choquard classical equation, derived from the centered
Euler equation with all amplitude and spatial-scaling constants retained. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

private lemma scaled_direction (f : Spatial.EuclideanSpace3 → ℂ)
    (hf : ContDiff ℝ ∞ f) (c : ℂ) (r : ℝ)
    (x v : Spatial.EuclideanSpace3) :
    fderiv ℝ (fun y => c * f (r • y)) x v =
      c * (r : ℂ) * fderiv ℝ f (r • x) v := by
  let L : Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3 :=
    r • ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3
  have hd := ((((hf.differentiable (by simp)) (r • x)).hasFDerivAt).comp x
    L.hasFDerivAt).const_smul c
  have he := congrArg (fun T : Spatial.EuclideanSpace3 →L[ℝ] ℂ => T v) hd.fderiv
  change fderiv ℝ (fun y => c * f (r • y)) x v =
    c • (fderiv ℝ f (r • x) (r • v)) at he
  rw [map_smul] at he
  simpa only [Complex.real_smul, smul_eq_mul, mul_assoc] using he

private lemma scaled_laplacian (f : Spatial.EuclideanSpace3 → ℂ)
    (hf : ContDiff ℝ ∞ f) (c : ℂ) (r : ℝ) (x : Spatial.EuclideanSpace3) :
    spatialClassicalLaplacian (fun y => c * f (r • y)) x =
      (c * (r : ℂ) ^ 2) * spatialClassicalLaplacian f (r • x) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  have he (j : Fin 3) :
      (fun y => fderiv ℝ (fun z => c * f (r • z)) y (momentumAxis j)) =
      (fun y => (c * (r : ℂ)) * fderiv ℝ f (r • y) (momentumAxis j)) := by
    funext y
    exact scaled_direction f hf c r y (momentumAxis j)
  unfold spatialClassicalLaplacian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [he j, scaled_direction _ (hd.clm_apply contDiff_const)]
  ring

/-- The actual ordinary profile satisfies −ΔQ+Q=VQ at every point,
with V the literal unnormalized Coulomb convolution C(|Q|²). -/
theorem pekarUnitChoquard_classical_equation (x : Spatial.EuclideanSpace3) :
    -spatialClassicalLaplacian pekarUnitChoquardRepresentative x +
      pekarUnitChoquardRepresentative x =
        pekarUnitChoquardPotential x * pekarUnitChoquardRepresentative x := by
  let μ : ℝ := -3 * pekarMassEnergy 1
  let a := pekarUnitChoquardScale
  let b := pekarUnitChoquardAmplitude
  have hμ : 0 < μ := by dsimp only [μ]; linarith [pekarMassEnergy_one_neg]
  have hs : (a⁻¹ : ℝ) ^ 2 = μ⁻¹ := by
    change (Real.sqrt μ)⁻¹ ^ 2 = μ⁻¹
    rw [inv_pow, Real.sq_sqrt hμ.le]
  have hsc : ((a⁻¹ : ℝ) : ℂ) ^ 2 = (μ⁻¹ : ℝ) := by
    exact_mod_cast hs
  have he := pekar_real_minimizer_classical_euler pekarCenteredMinimizer
    pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
    (SobolevRealWeakSpace.coordinate_ae_real pekarCenteredRealMinimizer
      (SobolevMultiIndex.zero 1)) (a⁻¹ • x)
  change -spatialClassicalLaplacian pekarCenteredRepresentative (a⁻¹ • x) +
      (μ : ℂ) * pekarCenteredRepresentative (a⁻¹ • x) =
      pekarCoulombPotential pekarCenteredMinimizer (a⁻¹ • x) *
        pekarCenteredRepresentative (a⁻¹ • x) at he
  have hnorm : ((μ⁻¹ : ℝ) : ℂ) * (μ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hμ.ne', Complex.ofReal_one]
  rw [pekarUnitChoquardPotential_eq]
  have hμcast : ((μ⁻¹ : ℝ) : ℂ) = (-3 * (pekarMassEnergy 1 : ℂ))⁻¹ := by
    dsimp only [μ]
    push_cast
    <;> rfl
  rw [← hμcast]
  change -spatialClassicalLaplacian (fun y => (b : ℂ) *
      pekarCenteredRepresentative (a⁻¹ • y)) x +
      (b : ℂ) * pekarCenteredRepresentative (a⁻¹ • x) =
      ((μ⁻¹ : ℝ) : ℂ) * pekarCoulombPotential pekarCenteredMinimizer (a⁻¹ • x) *
        ((b : ℂ) * pekarCenteredRepresentative (a⁻¹ • x))
  rw [scaled_laplacian _ pekarCenteredRepresentative_contDiff, hsc]
  calc
    _ = (b : ℂ) * ((μ⁻¹ : ℝ) : ℂ) *
        (-spatialClassicalLaplacian pekarCenteredRepresentative (a⁻¹ • x) +
          (μ : ℂ) * pekarCenteredRepresentative (a⁻¹ • x)) := by
      rw [mul_add]
      have hcancel : (b : ℂ) * ((μ⁻¹ : ℝ) : ℂ) *
          ((μ : ℂ) * pekarCenteredRepresentative (a⁻¹ • x)) =
          (b : ℂ) * pekarCenteredRepresentative (a⁻¹ • x) := by
        rw [mul_assoc, ← mul_assoc ((μ⁻¹ : ℝ) : ℂ), hnorm, one_mul]
      rw [hcancel]
      ring
    _ = _ := by rw [he]; ring

end Spatial.Analysis

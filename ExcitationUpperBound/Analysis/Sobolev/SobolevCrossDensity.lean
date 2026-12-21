import ExcitationUpperBound.Analysis.Sobolev.SobolevCoulombDensity
import ExcitationUpperBound.Analysis.Riesz.RieszCoulombPolarization

/-! Actual cross densities and quadratic density/Riesz-field expansions on the
existing complex H¹ graph. This is algebra before any variational assumption. -/
noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal
namespace Spatial.Analysis

private local instance : ENNReal.HolderTriple 2 2 1 := ⟨by
  rw [inv_one]
  have h2 : ((2 : ℝ≥0) : ℝ≥0∞) = 2 := by norm_num
  calc
    (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ =
        (((2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      simp only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), h2]
    _ = 1 := by norm_num⟩
private local instance : ENNReal.HolderTriple 6 6 3 := ⟨by
  have h6 : ((6 : ℝ≥0) : ℝ≥0∞) = 6 := by norm_num
  have h3 : ((3 : ℝ≥0) : ℝ≥0∞) = 3 := by norm_num
  calc
    (6 : ℝ≥0∞)⁻¹ + (6 : ℝ≥0∞)⁻¹ =
        (((6 : ℝ≥0)⁻¹ + (6 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      simp only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (6 : ℝ≥0) ≠ 0), h6]
    _ = (((3 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by congr 1; norm_num
    _ = (3 : ℝ≥0∞)⁻¹ := by rw [ENNReal.coe_inv (by norm_num : (3 : ℝ≥0) ≠ 0), h3]⟩
private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  have hc : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
    norm_num
  rw [← hc]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩

/-- The actual real cross density of the original zeroth H¹ representatives. -/
def sobolevCrossDensity (u h : SobolevWeakSpace 1) (x : Spatial.EuclideanSpace3) : ℝ :=
  (star (u.val (SobolevMultiIndex.zero 1) x) * h.val (SobolevMultiIndex.zero 1) x).re

lemma sobolevCrossDensity_memLp_one (u h : SobolevWeakSpace 1) :
    MemLp (sobolevCrossDensity u h) 1 volume := by
  have hp : MemLp (fun x : Spatial.EuclideanSpace3 =>
      star (u.val (SobolevMultiIndex.zero 1) x) * h.val (SobolevMultiIndex.zero 1) x) 1 volume :=
    (Lp.memLp (u.val (SobolevMultiIndex.zero 1))).star.mul
      (Lp.memLp (h.val (SobolevMultiIndex.zero 1)))
  have hr := hp.re
  change MemLp (fun x : Spatial.EuclideanSpace3 =>
    (star (u.val (SobolevMultiIndex.zero 1) x) * h.val (SobolevMultiIndex.zero 1) x).re) 1 volume at hr
  exact hr

lemma sobolevCrossDensity_memLp_three (u h : SobolevWeakSpace 1) :
    MemLp (sobolevCrossDensity u h) 3 volume := by
  have hp : MemLp (fun x : Spatial.EuclideanSpace3 =>
      star (u.val (SobolevMultiIndex.zero 1) x) * h.val (SobolevMultiIndex.zero 1) x) 3 volume :=
    (sobolev_memLp_six u).star.mul (sobolev_memLp_six h)
  have hr := hp.re
  change MemLp (fun x : Spatial.EuclideanSpace3 =>
    (star (u.val (SobolevMultiIndex.zero 1) x) * h.val (SobolevMultiIndex.zero 1) x).re) 3 volume at hr
  exact hr

lemma sobolevCrossDensity_memLp_sixFifths (u h : SobolevWeakSpace 1) :
    MemLp (sobolevCrossDensity u h) (6 / 5) volume :=
  memLp_sixFifths_of_one_three (sobolevCrossDensity_memLp_one u h) (sobolevCrossDensity_memLp_three u h)

/-- I₁ of the genuine cross density, using the existing real-density interface. -/
def sobolevCrossDensityField (u h : SobolevWeakSpace 1) : Spatial.OnePhonon :=
  rieszRealDensityValue (sobolevCrossDensity u h)
    (sobolevCrossDensity_memLp_one u h) (sobolevCrossDensity_memLp_three u h)

/-- Canonical L² representatives need only agree AE with the raw sum. -/
theorem sobolevCoulombDensity_add_ae (u h : SobolevWeakSpace 1) :
    sobolevCoulombDensity (u + h) =ᵐ[volume]
      (fun x => sobolevCoulombDensity u x + 2 * sobolevCrossDensity u h x + sobolevCoulombDensity h x) := by
  filter_upwards [Lp.coeFn_add (u.val (SobolevMultiIndex.zero 1))
    (h.val (SobolevMultiIndex.zero 1))] with x hx
  simp only [Pi.add_apply] at hx
  change (u + h).val (SobolevMultiIndex.zero 1) x = _ at hx
  unfold sobolevCoulombDensity sobolevCrossDensity
  rw [hx]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma rieszRealDensityValue_congr_ae {ρ σ : Spatial.EuclideanSpace3 → ℝ}
    (hρ1 : MemLp ρ 1 volume) (hρ3 : MemLp ρ 3 volume)
    (hσ1 : MemLp σ 1 volume) (hσ3 : MemLp σ 3 volume) (he : ρ =ᵐ[volume] σ) :
    rieszRealDensityValue ρ hρ1 hρ3 = rieszRealDensityValue σ hσ1 hσ3 := by
  unfold rieszRealDensityValue
  apply congrArg rieszDualSobolevOperator
  apply Lp.ext
  filter_upwards [((memLp_sixFifths_of_one_three hρ1 hρ3).ofReal (K := ℂ)).coeFn_toLp,
    ((memLp_sixFifths_of_one_three hσ1 hσ3).ofReal (K := ℂ)).coeFn_toLp, he] with x hρ hσ hx
  exact hρ.trans ((congrArg (fun r : ℝ => (r : ℂ)) hx).trans hσ.symm)

/-- The actual Riesz density field has cross coefficient exactly two. -/
theorem riesz_sobolevCoulombDensity_add (u h : SobolevWeakSpace 1) :
    rieszRealDensityValue (sobolevCoulombDensity (u + h))
      (sobolevCoulombDensity_memLp_one (u + h)) (sobolevCoulombDensity_memLp_three (u + h)) =
    rieszRealDensityValue (sobolevCoulombDensity u)
      (sobolevCoulombDensity_memLp_one u) (sobolevCoulombDensity_memLp_three u) +
      (2 : ℝ) • sobolevCrossDensityField u h +
    rieszRealDensityValue (sobolevCoulombDensity h)
      (sobolevCoulombDensity_memLp_one h) (sobolevCoulombDensity_memLp_three h) := by
  let ρ := sobolevCoulombDensity u
  let σ := sobolevCrossDensity u h
  let τ := sobolevCoulombDensity h
  have hρ1 := sobolevCoulombDensity_memLp_one u
  have hρ3 := sobolevCoulombDensity_memLp_three u
  have hσ1 := sobolevCrossDensity_memLp_one u h
  have hσ3 := sobolevCrossDensity_memLp_three u h
  have hτ1 := sobolevCoulombDensity_memLp_one h
  have hτ3 := sobolevCoulombDensity_memLp_three h
  have he : sobolevCoulombDensity (u + h) =ᵐ[volume] ((ρ + σ) + (σ + τ)) := by
    filter_upwards [sobolevCoulombDensity_add_ae u h] with x hx
    rw [hx]
    change ρ x + 2 * σ x + τ x = (ρ x + σ x) + (σ x + τ x)
    ring
  rw [rieszRealDensityValue_congr_ae (sobolevCoulombDensity_memLp_one (u + h))
    (sobolevCoulombDensity_memLp_three (u + h))
    ((hρ1.add hσ1).add (hσ1.add hτ1)) ((hρ3.add hσ3).add (hσ3.add hτ3)) he]
  rw [rieszRealDensityValue_add (hρ1.add hσ1) (hρ3.add hσ3) (hσ1.add hτ1) (hσ3.add hτ3),
    rieszRealDensityValue_add hρ1 hρ3 hσ1 hσ3,
    rieszRealDensityValue_add hσ1 hσ3 hτ1 hτ3]
  change (rieszRealDensityValue ρ hρ1 hρ3 + rieszRealDensityValue σ hσ1 hσ3) +
      (rieszRealDensityValue σ hσ1 hσ3 + rieszRealDensityValue τ hτ1 hτ3) = _
  change _ = rieszRealDensityValue ρ hρ1 hρ3 +
    (2 : ℝ) • rieszRealDensityValue σ hσ1 hσ3 + rieszRealDensityValue τ hτ1 hτ3
  module

end Spatial.Analysis

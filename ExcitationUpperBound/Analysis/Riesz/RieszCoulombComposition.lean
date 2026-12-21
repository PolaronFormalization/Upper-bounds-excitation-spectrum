import ExcitationUpperBound.Analysis.Riesz.RieszCoulombPolarization
import ExcitationUpperBound.Analysis.Riesz.RieszRealDensity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The actual composition of the two Riesz extensions on real L¹∩L³
densities, identified with the normalized ordinary Coulomb potential. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

namespace MeasureTheory.L2

lemma inner_im_eq_zero_of_ae_real (u v : Spatial.OnePhonon)
    (hu : ∀ᵐ x ∂volume, (u x).im = 0) (hv : ∀ᵐ x ∂volume, (v x).im = 0) :
    (⟪u, v⟫_ℂ).im = 0 := by
  have he := Complex.imCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) u v)
  change (∫ x, (⟪u x, v x⟫_ℂ).im) = (∫ x, ⟪u x, v x⟫_ℂ).im at he
  rw [L2.inner_def, ← he]
  apply integral_eq_zero_of_ae
  filter_upwards [hu, hv] with x hx hy
  rw [RCLike.inner_apply']
  change (starRingEnd ℂ (u x) * v x).im = 0
  simp only [Complex.mul_im, Complex.conj_im, hx, hy, neg_zero, mul_zero, zero_mul, add_zero]

end MeasureTheory.L2

namespace Spatial.Analysis
private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩

/-- The genuine complex pairing has zero imaginary part on actual real densities. -/
theorem inner_rieszRealDensityValue {ρ σ : Spatial.EuclideanSpace3 → ℝ}
    (hρ1 : MemLp ρ 1 volume) (hρ3 : MemLp ρ 3 volume)
    (hσ1 : MemLp σ 1 volume) (hσ3 : MemLp σ 3 volume) :
    ⟪rieszRealDensityValue ρ hρ1 hρ3, rieszRealDensityValue σ hσ1 hσ3⟫_ℂ =
      (((1 / (4 * Real.pi)) * realCoulombPairing ρ σ : ℝ) : ℂ) := by
  apply Complex.ext
  · exact re_inner_rieszRealDensityValue hρ1 hρ3 hσ1 hσ3
  · exact L2.inner_im_eq_zero_of_ae_real _ _
      (rieszDual_realDensity_im_ae hρ1 hρ3) (rieszDual_realDensity_im_ae hσ1 hσ3)

/-- I₁∘I₁ on every real L¹∩L³ density is the actual Coulomb potential
with the source factor 1/(4π), as an AE equality of genuine representatives. -/
theorem rieszSobolevOperator_rieszRealDensityValue_ae
    {ρ : Spatial.EuclideanSpace3 → ℝ}
    (h1 : MemLp ρ 1 volume) (h3 : MemLp ρ 3 volume) :
    rieszSobolevOperator (rieszRealDensityValue ρ h1 h3) =ᵐ[volume]
      (fun x => (1 / (4 * Real.pi) : ℝ) • coulombPotential (fun y => (ρ y : ℂ)) x) := by
  let u := rieszRealDensityValue ρ h1 h3
  let c : ℝ := 1 / (4 * Real.pi)
  have hleft : LocallyIntegrable (rieszSobolevOperator u) volume :=
    (Lp.memLp (rieszSobolevOperator u)).locallyIntegrable (by norm_num)
  have hright : LocallyIntegrable
      (fun x => c • coulombPotential (fun y => (ρ y : ℂ)) x) volume := by
    have hcont : Continuous (fun x : Spatial.EuclideanSpace3 =>
        c • coulombPotential (fun y => (ρ y : ℂ)) x) :=
      (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ) c).continuous.comp
        (coulombPotential_continuous_vanishes h1.ofReal h3.ofReal).1
    exact hcont.locallyIntegrable (μ := volume)
  apply ae_eq_of_integral_contDiff_smul_eq hleft hright
  intro ψ hs hc
  let φ := CompactSchwartzTest.ofRealFunction ψ hs hc
  have hψ1 : MemLp ψ 1 volume := hs.continuous.memLp_of_hasCompactSupport hc
  have hψ3 : MemLp ψ 3 volume := hs.continuous.memLp_of_hasCompactSupport hc
  have htest : CompactSchwartzTest.toLp (6 / 5) φ =
      ((memLp_sixFifths_of_one_three hψ1 hψ3).ofReal (K := ℂ)
        |>.toLp (fun x => (ψ x : ℂ))) := by
    apply Lp.ext
    filter_upwards [CompactSchwartzTest.toLp_ae (6 / 5) φ,
      ((memLp_sixFifths_of_one_three hψ1 hψ3).ofReal (K := ℂ)).coeFn_toLp]
      with x hφ hψ
    exact hφ.trans hψ.symm
  have hd := rieszDualSobolevOperator_pairing (CompactSchwartzTest.toLp (6 / 5) φ) u
  rw [htest] at hd
  change ⟪rieszRealDensityValue ψ hψ1 hψ3, u⟫_ℂ = _ at hd
  calc
    (∫ x, ψ x • rieszSobolevOperator u x) =
        ∫ x, star (CompactSchwartzTest.toLp (6 / 5) φ x) * rieszSobolevOperator u x := by
      apply integral_congr_ae
      filter_upwards [CompactSchwartzTest.toLp_ae (6 / 5) φ] with x hx
      rw [hx]
      change ψ x • rieszSobolevOperator u x = star (ψ x : ℂ) * rieszSobolevOperator u x
      simp only [Complex.real_smul, Complex.star_def, Complex.conj_ofReal]
    _ = ⟪rieszRealDensityValue ψ hψ1 hψ3, u⟫_ℂ := by rw [htest]; exact hd.symm
    _ = ((c * realCoulombPairing ψ ρ : ℝ) : ℂ) :=
      inner_rieszRealDensityValue hψ1 hψ3 h1 h3
    _ = ∫ x, ψ x • (c • coulombPotential (fun y => (ρ y : ℂ)) x) := by
      have hi := (integrable_realCoulombPairing_outer hψ1 h1 h3).const_mul c
      have he := Complex.ofRealCLM.integral_comp_comm hi
      change (∫ x, ((c * (ψ x * ∫ y, ‖x - y‖⁻¹ * ρ y) : ℝ) : ℂ)) =
        ((∫ x, c * (ψ x * ∫ y, ‖x - y‖⁻¹ * ρ y) : ℝ) : ℂ) at he
      rw [integral_const_mul] at he
      change _ = ((c * realCoulombPairing ψ ρ : ℝ) : ℂ) at he
      rw [← he]
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by
        change ((c * (ψ x * ∫ y, ‖x - y‖⁻¹ * ρ y) : ℝ) : ℂ) =
          ψ x • (c • coulombPotential (fun y => (ρ y : ℂ)) x)
        rw [coulombPotential_ofReal]
        simp only [Complex.real_smul, ← Complex.ofReal_mul]
        congr 1
        ring)

end Spatial.Analysis

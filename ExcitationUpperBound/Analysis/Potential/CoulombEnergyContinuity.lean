import ExcitationUpperBound.Analysis.Potential.CoulombPotentialDecay
import Mathlib.MeasureTheory.Function.Holder

/-! Actual Coulomb energy continuity under simultaneous L¹/L³ approximation.
The existing potential estimate gives L∞ convergence; Mathlib's genuine Hölder
pairing then passes the ordinary conjugate-first integrals to the limit. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Spatial.Analysis
private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨by simp⟩

def coulombPotentialLpTop {ρ : Spatial.EuclideanSpace3 → ℂ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    Lp ℂ ∞ (volume : Measure Spatial.EuclideanSpace3) :=
  (coulombPotential_memLp_top h₁ h₃).toLp (coulombPotential ρ)

lemma norm_coulombPotentialLpTop_sub_le {ρ σ : Spatial.EuclideanSpace3 → ℂ}
    (hρ₁ : MemLp ρ 1 volume) (hρ₃ : MemLp ρ 3 volume)
    (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume) :
    ‖coulombPotentialLpTop hρ₁ hρ₃ - coulombPotentialLpTop hσ₁ hσ₃‖ ≤
      (8 * Real.pi / 3) ^ (2 / 3 : ℝ) * ‖hρ₃.toLp ρ - hσ₃.toLp σ‖ +
        ‖hρ₁.toLp ρ - hσ₁.toLp σ‖ := by
  have he : coulombPotentialLpTop hρ₁ hρ₃ - coulombPotentialLpTop hσ₁ hσ₃ =
      coulombPotentialLpTop (hρ₁.sub hσ₁) (hρ₃.sub hσ₃) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (coulombPotentialLpTop hρ₁ hρ₃)
      (coulombPotentialLpTop hσ₁ hσ₃),
      (coulombPotential_memLp_top hρ₁ hρ₃).coeFn_toLp,
      (coulombPotential_memLp_top hσ₁ hσ₃).coeFn_toLp,
      (coulombPotential_memLp_top (hρ₁.sub hσ₁) (hρ₃.sub hσ₃)).coeFn_toLp]
      with x hs hρ hσ hd
    change _ = coulombPotentialLpTop (hρ₁.sub hσ₁) (hρ₃.sub hσ₃) x
    change coulombPotentialLpTop hρ₁ hρ₃ x = coulombPotential ρ x at hρ
    change coulombPotentialLpTop hσ₁ hσ₃ x = coulombPotential σ x at hσ
    change coulombPotentialLpTop (hρ₁.sub hσ₁) (hρ₃.sub hσ₃) x =
      coulombPotential (ρ - σ) x at hd
    rw [hs]
    change coulombPotentialLpTop hρ₁ hρ₃ x - coulombPotentialLpTop hσ₁ hσ₃ x = _
    rw [hρ, hσ, hd, coulombPotential_sub hρ₁ hρ₃ hσ₁ hσ₃]
  rw [he]
  have hb := norm_coulombPotential_top_le (hρ₁.sub hσ₁) (hρ₃.sub hσ₃) 1 (by norm_num)
  rw [MemLp.toLp_sub, MemLp.toLp_sub] at hb
  simpa only [coulombPotentialLpTop, mul_one, inv_one, one_mul] using hb

theorem tendsto_coulombPotentialLpTop {ρₙ : ℕ → Spatial.EuclideanSpace3 → ℂ}
    {ρ : Spatial.EuclideanSpace3 → ℂ}
    (h₁ : ∀ n, MemLp (ρₙ n) 1 volume) (h₃ : ∀ n, MemLp (ρₙ n) 3 volume)
    (hρ₁ : MemLp ρ 1 volume) (hρ₃ : MemLp ρ 3 volume)
    (ht₁ : Tendsto (fun n => (h₁ n).toLp (ρₙ n)) atTop (𝓝 (hρ₁.toLp ρ)))
    (ht₃ : Tendsto (fun n => (h₃ n).toLp (ρₙ n)) atTop (𝓝 (hρ₃.toLp ρ))) :
    Tendsto (fun n => coulombPotentialLpTop (h₁ n) (h₃ n)) atTop
      (𝓝 (coulombPotentialLpTop hρ₁ hρ₃)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := ((tendsto_iff_norm_sub_tendsto_zero.mp ht₃).const_mul
    ((8 * Real.pi / 3) ^ (2 / 3 : ℝ))).add (tendsto_iff_norm_sub_tendsto_zero.mp ht₁)
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun n => norm_coulombPotentialLpTop_sub_le (h₁ n) (h₃ n) hρ₁ hρ₃)
  simpa only [mul_zero, zero_add] using ht

def coulombQuadraticPairing (ρ : Spatial.EuclideanSpace3 → ℂ) : ℂ :=
  ∫ x, star (ρ x) * coulombPotential ρ x

private def conjugateL1 : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3) →L[ℝ]
    Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3) :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 1 volume

private lemma coulombQuadraticPairing_eq {ρ : Spatial.EuclideanSpace3 → ℂ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    coulombQuadraticPairing ρ = (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 1 ∞
      (conjugateL1 (h₁.toLp ρ)) (coulombPotentialLpTop h₁ h₃) := by
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (h₁.toLp ρ),
    h₁.coeFn_toLp, (coulombPotential_memLp_top h₁ h₃).coeFn_toLp]
    with x hc hρ hp
  change star (ρ x) * coulombPotential ρ x = conjugateL1 (h₁.toLp ρ) x *
    coulombPotentialLpTop h₁ h₃ x
  change conjugateL1 (h₁.toLp ρ) x = Complex.conjCLE (h₁.toLp ρ x) at hc
  change coulombPotentialLpTop h₁ h₃ x = coulombPotential ρ x at hp
  rw [hc, hρ, hp]
  rfl

theorem tendsto_coulombQuadraticPairing {ρₙ : ℕ → Spatial.EuclideanSpace3 → ℂ}
    {ρ : Spatial.EuclideanSpace3 → ℂ}
    (h₁ : ∀ n, MemLp (ρₙ n) 1 volume) (h₃ : ∀ n, MemLp (ρₙ n) 3 volume)
    (hρ₁ : MemLp ρ 1 volume) (hρ₃ : MemLp ρ 3 volume)
    (ht₁ : Tendsto (fun n => (h₁ n).toLp (ρₙ n)) atTop (𝓝 (hρ₁.toLp ρ)))
    (ht₃ : Tendsto (fun n => (h₃ n).toLp (ρₙ n)) atTop (𝓝 (hρ₃.toLp ρ))) :
    Tendsto (fun n => coulombQuadraticPairing (ρₙ n)) atTop (𝓝 (coulombQuadraticPairing ρ)) := by
  have hc := (conjugateL1.continuous.tendsto (hρ₁.toLp ρ)).comp ht₁
  have hp := tendsto_coulombPotentialLpTop h₁ h₃ hρ₁ hρ₃ ht₁ ht₃
  have ht := (((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 1 ∞).continuous.tendsto
    (conjugateL1 (hρ₁.toLp ρ))).comp hc
  let E := Lp ℂ ∞ (volume : Measure Spatial.EuclideanSpace3)
  have heval : Continuous (fun z : (E →L[ℂ] ℂ) × E => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hlim := (heval.tendsto _).comp (ht.prodMk_nhds hp)
  simpa only [Function.comp_def, coulombQuadraticPairing_eq (h₁ _) (h₃ _),
    coulombQuadraticPairing_eq hρ₁ hρ₃] using hlim

end Spatial.Analysis

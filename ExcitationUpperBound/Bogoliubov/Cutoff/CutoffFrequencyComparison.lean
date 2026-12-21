import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffModeComparison

/-! The one-sided response comparison gives the required upper frequency
comparison. Only the fixed uncut frequency gap enters the scalar estimate. -/

noncomputable section
open scoped InnerProductSpace BigOperators
namespace Spatial.Bosons

theorem responseFrequency_oneSided_bound {d a γ ε : ℝ}
    (hd : d<1) (ha : a<1) (hγ : 0<γ) (hgap : γ≤responseFrequency a)
    (hε : 0≤ε) (hcomp : a-d≤ε) :
    responseFrequency d≤responseFrequency a+ε/γ := by
  have hd0 : 0≤responseFrequency d := (responseFrequency_pos hd).le
  have ha0 : 0≤responseFrequency a := (responseFrequency_pos ha).le
  have hdsq := responseFrequency_sq hd.le
  have hasq := responseFrequency_sq ha.le
  by_cases hle : responseFrequency d≤responseFrequency a
  · exact hle.trans (le_add_of_nonneg_right (div_nonneg hε hγ.le))
  · have hdiff : 0≤responseFrequency d-responseFrequency a := sub_nonneg.2 (lt_of_not_ge hle).le
    have hsum : γ≤responseFrequency d+responseFrequency a := by linarith
    have hp := mul_le_mul_of_nonneg_left hsum hdiff
    have hprod : (responseFrequency d-responseFrequency a)*γ≤ε := by nlinarith
    have hquot := (le_div_iff₀ hγ).2 hprod
    linarith

end Spatial.Bosons

namespace Spatial.Analysis
open Spatial.Bosons

theorem pekarCutoffResponseWeight_uniform_gap :
    ∃ L₀ : ℝ, 0<L₀ ∧ ∀ L : ℝ, L₀≤L → ∀ i : PekarCutoffFieldModeIndex L,
      internalHessianFrequency^2/2≤1-pekarCutoffResponseWeight L i := by
  obtain ⟨L₀,hL₀,hgap⟩ := pekarCutoffInternalEigenvalue_uniform_gap
  refine ⟨L₀,hL₀,fun L hL i => ?_⟩
  rcases i with j|i
  · change internalHessianFrequency^2/2≤1-0
    have hfreq := pekarInternalModeFrequency_lt_one 0
    rw [pekarInternalModeFrequency_zero] at hfreq
    have hpos := internalHessianFrequency_pos
    nlinarith
  · exact hgap L hL i

/-- Distinct actual cutoff modes approximate the first q original internal
frequencies from above and all have response bounded below by d_q/2. -/
theorem pekarCutoff_modes_frequency_comparison :
    ∃ C : ℝ, 0<C ∧ ∀ q : ℕ, ∃ L₀ : ℝ, 1≤L₀ ∧ ∀ L : ℝ, L₀≤L →
      ∃ e : Fin q → PekarPositiveCutoffModeIndex L, Function.Injective e ∧
        ∀ j : Fin q,
          internalResponseEigenvalue q/2≤pekarCutoffResponseWeight L (e j).val ∧
          responseFrequency (pekarCutoffResponseWeight L (e j).val)≤
            pekarInternalModeFrequency j.val+C/Real.sqrt L := by
  obtain ⟨C,hC,hcomp⟩ := pekarCutoff_modes_oneSided_comparison
  obtain ⟨Lg,hLg,hgap⟩ := pekarPositiveCutoffMode_uniform_gap
  have hγ := internalHessianFrequency_pos
  have hβ : 0 < internalHessianFrequency ^ 2 / 2 := by positivity
  refine ⟨C/internalHessianFrequency,div_pos hC hγ,fun q => ?_⟩
  obtain ⟨L₀,hL₀,hsel⟩ := hcomp q
  refine ⟨max L₀ Lg,hL₀.trans (le_max_left _ _),fun L hL => ?_⟩
  obtain ⟨e,he,heb⟩ := hsel L ((le_max_left _ _).trans hL)
  have hLpos : 0<L := hLg.trans_le ((le_max_right _ _).trans hL)
  refine ⟨e,he,fun j => ⟨(heb j).2,?_⟩⟩
  have hfreqgap := hgap L ((le_max_right _ _).trans hL) (e j)
  have hd1 : pekarCutoffResponseWeight L (e j).val<1 := by linarith
  have hf := responseFrequency_oneSided_bound hd1 (internalResponseEigenvalue_lt_one j.val)
    hγ (pekarInternalModeFrequency_ge_gap j.val)
    (div_nonneg hC.le (Real.sqrt_nonneg L)) (by linarith [(heb j).1])
  change responseFrequency (pekarCutoffResponseWeight L (e j).val)≤
    responseFrequency (internalResponseEigenvalue j.val)+(C/internalHessianFrequency)/Real.sqrt L
  exact hf.trans_eq (by ring)

end Spatial.Analysis

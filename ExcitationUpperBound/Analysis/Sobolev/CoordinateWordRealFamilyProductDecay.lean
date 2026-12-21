import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordFamilyProductDecay
import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordLinearMap
noncomputable section
open scoped ContDiff
namespace Spatial.Analysis
variable {ι : Type*}

theorem coordinateWordDerivative_ofReal_norm
    (f : Spatial.EuclideanSpace3 → ℝ) (hf : ContDiff ℝ ∞ f) (w : List (Fin 3))
    (x : Spatial.EuclideanSpace3) :
    ‖coordinateWordDerivative w (fun y => (f y:ℂ)) x‖=‖coordinateWordDerivative w f x‖ := by
  have he : coordinateWordDerivative w (fun y => (f y:ℂ)) x=((coordinateWordDerivative w f x:ℝ):ℂ) := by
    convert congrFun (coordinateWordDerivative_clm Complex.ofRealCLM f hf w) x using 1 <;> rfl
  rw [he,Complex.norm_real]

theorem exists_coordinateWord_real_family_product_exponential_bound
    (f : ι → Spatial.EuclideanSpace3 → ℝ) (g : Spatial.EuclideanSpace3 → ℝ)
    (hf : ∀ t, ContDiff ℝ ∞ (f t)) (hg : ContDiff ℝ ∞ g)
    (hfb : ∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧ ∀ t x, ‖coordinateWordDerivative w (f t) x‖ ≤ B)
    (a : ℝ) (n : ℕ)
    (hgb : ∀ w : List (Fin 3), w.length ≤ n → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x, ‖coordinateWordDerivative w g x‖ ≤ B*Real.exp (-a*‖x‖))
    (w : List (Fin 3)) (hw : w.length ≤ n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t x,
      ‖coordinateWordDerivative w (fun y => f t y*g y) x‖ ≤ B*Real.exp (-a*‖x‖) := by
  have hfc (t : ι) : ContDiff ℝ ∞ (fun x => (f t x:ℂ)) := by
    convert Complex.ofRealCLM.contDiff.comp (hf t) using 1 <;> rfl
  have hgc : ContDiff ℝ ∞ (fun x => (g x:ℂ)) := by
    convert Complex.ofRealCLM.contDiff.comp hg using 1 <;> rfl
  have hfb' : ∀ v : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧ ∀ t x,
      ‖coordinateWordDerivative v (fun y => (f t y:ℂ)) x‖ ≤ B := by
    intro v
    obtain ⟨B,hB,hBx⟩ := hfb v
    refine ⟨B,hB,?_⟩
    intro t x
    rw [coordinateWordDerivative_ofReal_norm (f t) (hf t) v x]
    exact hBx t x
  have hgb' : ∀ v : List (Fin 3), v.length ≤ n → ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖coordinateWordDerivative v (fun y => (g y:ℂ)) x‖ ≤ B*Real.exp (-a*‖x‖) := by
    intro v hv
    obtain ⟨B,hB,hBx⟩ := hgb v hv
    refine ⟨B,hB,?_⟩
    intro x
    rw [coordinateWordDerivative_ofReal_norm g hg v x]
    exact hBx x
  obtain ⟨B,hB,hBx⟩ := exists_coordinateWord_family_product_exponential_bound
    (fun t x => (f t x:ℂ)) (fun x => (g x:ℂ)) hfc hgc hfb' a n hgb' w hw
  refine ⟨B,hB,?_⟩
  intro t x
  have he : (fun y => (f t y:ℂ)*(g y:ℂ))=(fun y => ((f t y*g y:ℝ):ℂ)) := by
    funext y
    exact (Complex.ofReal_mul _ _).symm
  have hb := hBx t x
  rw [he,coordinateWordDerivative_ofReal_norm (fun y => f t y*g y) ((hf t).mul hg) w x] at hb
  exact hb

end Spatial.Analysis

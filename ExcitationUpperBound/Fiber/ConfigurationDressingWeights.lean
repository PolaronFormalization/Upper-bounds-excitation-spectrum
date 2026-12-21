import ExcitationUpperBound.Fiber.ConfigurationPartitionWeights
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def configurationDressingWeight (a : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (n : ℕ) (K : Spatial.Bosons.Coordinates (n+1)) : ℂ :=
  (a n (fun i => K i.succ):ℂ)*(a (n+1) K:ℂ)

theorem configurationDressingWeight_measurable (a : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
    (ha : ∀ n, Measurable (a n)) (n : ℕ) : Measurable (configurationDressingWeight a n) := by
  have ht : Measurable (fun K : Spatial.Bosons.Coordinates (n+1) => (fun i : Fin n => K i.succ)) :=
    Measurable.of_eval (fun i => measurable_pi_apply i.succ)
  exact (Complex.continuous_ofReal.measurable.comp ((ha n).comp ht)).mul
    (Complex.continuous_ofReal.measurable.comp (ha (n+1)))

theorem configurationDressingWeight_bound (a : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
    (hb : ∀ n Y, |a n Y| ≤ 1) (n : ℕ) :
    ∀ᵐ K ∂sectorMeasure (n+1), ‖configurationDressingWeight a n K‖ ≤ 1 := by
  apply ae_of_all
  intro K
  simp only [configurationDressingWeight,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  simpa only [one_mul] using mul_le_mul (hb n _) (hb (n+1) K) (abs_nonneg _) zero_le_one

theorem configurationDressingWeight_permutation (a : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
    (n : ℕ) (τ : Equiv.Perm (Fin n)) (K : Spatial.Bosons.Coordinates (n+1)) :
    configurationDressingWeight a n (coordinatePermutation (n+1) (extendSpectator n τ) K)=
      configurationDressingWeight a n K := by
  have ht : (fun i : Fin n => coordinatePermutation (n+1) (extendSpectator n τ) K i.succ)=
      (fun i : Fin n => K (τ i).succ) := by
    funext i
    rw [coordinatePermutation_apply,extendSpectator_succ]
  have hn : a (n+1) (coordinatePermutation (n+1) (extendSpectator n τ) K)=a (n+1) K := by
    rw [coordinatePermutation_eq]
    exact hp (n+1) (extendSpectator n τ) K
  unfold configurationDressingWeight
  rw [ht,hp n τ (fun i => K i.succ),hn]

theorem configurationPartitionWeight_decomposition (a b : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
    (n : ℕ) (K : Spatial.Bosons.Coordinates (n+1)) :
    configurationPartitionWeight a b n K+1=configurationDressingWeight a n K+configurationDressingWeight b n K := by
  simp only [configurationPartitionWeight,configurationPartitionDefect,configurationDressingWeight,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one]
  ring

end Spatial.Analysis

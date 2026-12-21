import ExcitationUpperBound.Fiber.ConfigurationPartitionRepresentatives
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFieldDomains
import ExcitationUpperBound.Analysis.LpTranslations
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def configurationPartitionDefect (a b : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
    (n : ℕ) (K : Spatial.Bosons.Coordinates (n+1)) : ℝ :=
  a n (fun i => K i.succ)*a (n+1) K+b n (fun i => K i.succ)*b (n+1) K-1

def configurationPartitionWeight (a b : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
    (n : ℕ) (K : Spatial.Bosons.Coordinates (n+1)) : ℂ := (configurationPartitionDefect a b n K : ℂ)

theorem configurationPartitionDefect_measurable (a b : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
    (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n)) (n : ℕ) :
    Measurable (configurationPartitionDefect a b n) := by
  have ht : Measurable (fun K : Spatial.Bosons.Coordinates (n+1) => (fun i : Fin n => K i.succ)) :=
    Measurable.of_eval (fun i => measurable_pi_apply i.succ)
  exact (((ha n).comp ht).mul (ha (n+1))).add (((hb n).comp ht).mul (hb (n+1))) |>.sub measurable_const

theorem configurationPartitionWeight_measurable (a b : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
    (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n)) (n : ℕ) :
    Measurable (configurationPartitionWeight a b n) :=
  Complex.continuous_ofReal.measurable.comp (configurationPartitionDefect_measurable a b ha hb n)

theorem configurationPartitionWeight_bound (a b : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
    (hpart : ∀ n Y, (a n Y)^2+(b n Y)^2=1) (κ : ℝ)
    (hinc : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1),
      |a (n+1) K-a n (fun i => K i.succ)|^2+|b (n+1) K-b n (fun i => K i.succ)|^2 ≤ κ)
    (n : ℕ) : ∀ᵐ K ∂sectorMeasure (n+1), ‖configurationPartitionWeight a b n K‖ ≤ κ/2 := by
  filter_upwards [hinc n] with K hK
  have he := configuration_partition_defect_bound (a n (fun i => K i.succ)) (b n (fun i => K i.succ))
    (a (n+1) K) (b (n+1) K) κ (hpart n _) (hpart (n+1) K) hK
  simpa only [configurationPartitionWeight,configurationPartitionDefect,Complex.norm_real,Real.norm_eq_abs] using he

theorem configurationPartitionWeight_permutation (a b : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
    (ha : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
    (hb : ∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y)
    (n : ℕ) (τ : Equiv.Perm (Fin n)) (K : Spatial.Bosons.Coordinates (n+1)) :
    configurationPartitionWeight a b n (coordinatePermutation (n+1) (extendSpectator n τ) K)=
      configurationPartitionWeight a b n K := by
  have ht : (fun i : Fin n => coordinatePermutation (n+1) (extendSpectator n τ) K i.succ)=
      (fun i : Fin n => K (τ i).succ) := by
    funext i
    rw [coordinatePermutation_apply,extendSpectator_succ]
  unfold configurationPartitionWeight configurationPartitionDefect
  rw [ht,ha n τ (fun i => K i.succ),hb n τ (fun i => K i.succ)]
  have ha' : a (n+1) (coordinatePermutation (n+1) (extendSpectator n τ) K)=a (n+1) K := by
    rw [coordinatePermutation_eq]
    exact ha (n+1) (extendSpectator n τ) K
  have hb' : b (n+1) (coordinatePermutation (n+1) (extendSpectator n τ) K)=b (n+1) K := by
    rw [coordinatePermutation_eq]
    exact hb (n+1) (extendSpectator n τ) K
  rw [ha',hb']

end Spatial.Analysis

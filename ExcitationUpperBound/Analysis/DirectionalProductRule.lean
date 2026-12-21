import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
open scoped ContDiff
namespace ContDiff

section RealDirections
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {f : E → F}

/-- Repeated evaluation in one real direction is the ordinary derivative of its affine slice.
The hypothesis is precisely global `Cⁿ`, matching the pinned linear-composition endpoint. -/
lemma iteratedFDeriv_const_direction_eq_iteratedDeriv (hf : ContDiff ℝ n f) (x v : E) :
    iteratedFDeriv ℝ n f x (fun _ => v) =
      iteratedDeriv n (fun t : ℝ => f (x + t • v)) 0 := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hs : ContDiff ℝ n (fun y => f (x + y)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have he : (fun t : ℝ => f (x + t • v)) = (fun y => f (x + y)) ∘ L := rfl
  rw [iteratedDeriv_eq_iteratedFDeriv, he,
    L.iteratedFDeriv_comp_right hs (0 : ℝ) (le_refl (n : ℕ∞ω))]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, L,
    iteratedFDeriv_comp_add_left]

end RealDirections

section Product
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {f g : E → ℂ}

/-- The exact binomial product rule in a fixed real direction, under finite-order
`Cⁿ` regularity; the binomial coefficient is an actual complex scalar. -/
lemma iteratedFDeriv_const_direction_mul (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (x v : E) :
    iteratedFDeriv ℝ n (fun y => f y * g y) x (fun _ => v) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) *
        iteratedFDeriv ℝ i f x (fun _ => v) *
        iteratedFDeriv ℝ (n - i) g x (fun _ => v) := by
  have hfs : ContDiff ℝ n (fun t : ℝ => f (x + t • v)) :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hgs : ContDiff ℝ n (fun t : ℝ => g (x + t • v)) :=
    hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  rw [(hf.mul hg).iteratedFDeriv_const_direction_eq_iteratedDeriv x v]
  have hproduct := iteratedDeriv_mul (hfs.contDiffAt (x := 0)) (hgs.contDiffAt (x := 0))
  change iteratedDeriv n
      ((fun t : ℝ => f (x + t • v)) * (fun t : ℝ => g (x + t • v))) 0 = _
  rw [hproduct]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hfi : ContDiff ℝ i f := hf.of_le (by exact_mod_cast hin)
  have hgi : ContDiff ℝ ((n - i : ℕ) : ℕ∞ω) g := hg.of_le (by exact_mod_cast Nat.sub_le n i)
  rw [← hfi.iteratedFDeriv_const_direction_eq_iteratedDeriv x v,
    ← hgi.iteratedFDeriv_const_direction_eq_iteratedDeriv x v]

end Product
end ContDiff

import StrongCoupling.Spatial.Occupation.FiniteModeQuadraticForm
import StrongCoupling.Spatial.Fock.CanonicalCommutationRelations
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Modal number Parseval and the field estimate needed for quadratic coercivity. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Bosons
variable {L : Type*}

private theorem occupation_count_hasSum (m : L →₀ ℕ) :
    HasSum (fun j : L => (m j : ℝ)) (((m.sum (fun _ n => n) : ℕ) : ℝ)) := by
  classical
  have h : HasSum (fun j : L => (m j : ℝ)) (∑ j ∈ m.support, (m j : ℝ)) :=
    hasSum_sum_of_ne_finset_zero (fun j hj => by
      have hz : m j = 0 := by simpa only [Finsupp.mem_support_iff, not_not] using hj
      rw [hz, Nat.cast_zero])
  simpa only [Finsupp.sum, Nat.cast_sum] using h

/-- Modal annihilator norms sum exactly to the original unscaled number form.
The proof uses the actual occupation coefficients and nonnegative Tonelli. -/
theorem occupation_annihilation_sum_hasSum (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    HasSum (fun j : L => ‖Spatial.Bosons.ordinaryAnnihilation (b j) (Spatial.Bosons.ordinaryAnnihilationRootInput (b j) u)‖ ^ 2)
      (‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) u‖ ^ 2) := by
  classical
  let f : (L →₀ ℕ) × L → ℝ := fun p => (p.1 p.2 : ℝ) *
    ‖(occupationFockHilbertBasis b).repr u.val p.1‖ ^ 2
  have hrow (m : L →₀ ℕ) : HasSum (fun j : L => f (m,j))
      ((((m.sum (fun _ n => n) : ℕ) : ℝ)) * ‖(occupationFockHilbertBasis b).repr u.val m‖ ^ 2) :=
    (occupation_count_hasSum m).mul_right _
  have hN := occupationNumberHalf_hasSum b u
  have hs : Summable (fun m : L →₀ ℕ => ∑' j : L, f (m,j)) := by
    have he : (fun m : L →₀ ℕ => ∑' j : L, f (m,j)) =
        (fun m : L →₀ ℕ => (((m.sum (fun _ n => n) : ℕ) : ℝ)) *
          ‖(occupationFockHilbertBasis b).repr u.val m‖ ^ 2) :=
      funext (fun m => (hrow m).tsum_eq)
    rw [he]
    exact hN.summable
  have hf : Summable f :=
    (summable_prod_of_nonneg (fun p => by dsimp [f]; positivity)).mpr
      ⟨fun m => (hrow m).summable, hs⟩
  have he : (∑' p, f p) = ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) u‖ ^ 2 :=
    (hf.hasSum.prod_fiberwise hrow).unique hN
  have hprod : HasSum f (‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) u‖ ^ 2) := by
    rw [← he]
    exact hf.hasSum
  have hswap : HasSum (fun p : L × (L →₀ ℕ) => f p.swap) (‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) u‖ ^ 2) :=
    (Equiv.prodComm L (L →₀ ℕ)).hasSum_iff.mpr hprod
  exact hswap.prod_fiberwise (fun j => occupation_annihilation_number_hasSum b j u)

/-- The source unit-mode field estimate, using the existing maximal-domain CCR norm identity. -/
theorem occupation_field_norm_sq_le (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (j : L) (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    ‖Spatial.Bosons.ordinaryField (b j) u‖ ^ 2 ≤
      4 * ‖Spatial.Bosons.ordinaryAnnihilation (b j) (Spatial.Bosons.ordinaryAnnihilationRootInput (b j) u)‖ ^ 2 +
        2 * ‖u.val‖ ^ 2 := by
  let A := Spatial.Bosons.ordinaryAnnihilation (b j) (Spatial.Bosons.ordinaryAnnihilationRootInput (b j) u)
  let C := Spatial.Bosons.ordinaryCreation (b j) (Spatial.Bosons.ordinaryCreationRootInput (b j) u)
  have hC := ordinaryCreation_norm_identity (b j) (Spatial.Bosons.ordinaryAnnihilationRootInput (b j) u)
    (Spatial.Bosons.ordinaryCreationRootInput (b j) u).property
  change ‖C‖ ^ 2 = ‖A‖ ^ 2 + ‖b j‖ ^ 2 * ‖u.val‖ ^ 2 at hC
  rw [b.orthonormal.norm_eq_one j, one_pow, one_mul] at hC
  have hfield : Spatial.Bosons.ordinaryField (b j) u = A + C := Spatial.Bosons.ordinaryField_action (b j) u
  rw [hfield]
  change ‖A+C‖ ^ 2 ≤ 4 * ‖A‖ ^ 2 + 2 * ‖u.val‖ ^ 2
  have hs := (sq_le_sq₀ (norm_nonneg (A+C))
    (add_nonneg (norm_nonneg A) (norm_nonneg C))).mpr (norm_add_le A C)
  nlinarith [sq_nonneg (‖A‖ - ‖C‖)]

end Spatial.Bosons

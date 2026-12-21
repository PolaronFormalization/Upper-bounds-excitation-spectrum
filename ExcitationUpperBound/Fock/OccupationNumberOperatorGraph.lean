import StrongCoupling.Spatial.Occupation.OccupationActions
import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingVacuum

/-! Occupation expansion in the original full number-operator graph and the
exact vanishing of complementary occupation coefficients for vacuum states. -/

noncomputable section
open Filter
open scoped InnerProductSpace Topology ENNReal Classical
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
namespace Spatial.Bosons
variable {J K : Type*} {M : ℕ}

def numberOperatorGraphCoordinates : Spatial.Bosons.NumberWeightedDomain Spatial.Bosons.Sector 1 zero_le_one ≃ₗᵢ[ℂ] Spatial.Bosons.BosonicFockSpace :=
  (Spatial.Bosons.numberReciprocalIsometry Spatial.Bosons.Sector 1 zero_le_one).symm

def occupationNumberOperatorGraphVector (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (x : J →₀ ℕ) :
    Spatial.Bosons.NumberWeightedDomain Spatial.Bosons.Sector 1 zero_le_one :=
  show (Spatial.Bosons.numberWeightedGraph Spatial.Bosons.Sector 1 zero_le_one).domain from
    ⟨occupationFockVector b x, Spatial.Bosons.scalarDiagonal_single_mem Spatial.Bosons.Sector _ _ _⟩

theorem occupationNumberOperatorGraphVector_embedding (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (x : J →₀ ℕ) :
    numberDomainEmbedding 1 zero_le_one (occupationNumberOperatorGraphVector b x)=occupationFockVector b x := by
  rw [numberDomainEmbedding_apply]
  rfl

def occupationNumberOperatorWeight (x : J →₀ ℕ) : ℝ := ((x.sum (fun _ n => n) : ℕ) : ℝ)+1

theorem occupationNumberOperatorGraphVector_coordinates (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (x : J →₀ ℕ) :
    numberOperatorGraphCoordinates (occupationNumberOperatorGraphVector b x)=
      (occupationNumberOperatorWeight x : ℂ) • occupationFockVector b x := by
  change Spatial.Bosons.scalarDiagonal Spatial.Bosons.Sector (fun n => ((n : ℝ)+1)^1)
    ⟨lp.single 2 (x.sum (fun _ n => n)) (occupationSectorVector b _ ⟨x,rfl⟩),_⟩=_
  rw [Spatial.Bosons.scalarDiagonal_single_apply, lp.single_smul, Real.rpow_one]
  rfl

theorem occupation_numberOperator_coordinate (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (u : Spatial.Bosons.NumberWeightedDomain Spatial.Bosons.Sector 1 zero_le_one) (x : J →₀ ℕ) :
    (occupationFockHilbertBasis b).repr (numberOperatorGraphCoordinates u) x =
      (occupationNumberOperatorWeight x : ℂ) *
        (occupationFockHilbertBasis b).repr (numberDomainEmbedding 1 zero_le_one u) x := by
  rw [(occupationFockHilbertBasis b).repr_apply_apply,
    (occupationFockHilbertBasis b).repr_apply_apply, occupationFockHilbertBasis_apply,
    numberDomainEmbedding_apply]
  change ⟪lp.single 2 (x.sum (fun _ n => n)) (occupationSectorVector b _ ⟨x,rfl⟩),
    Spatial.Bosons.scalarDiagonal Spatial.Bosons.Sector (fun n => ((n : ℝ)+1)^1) (show (Spatial.Bosons.numberWeightedGraph Spatial.Bosons.Sector 1 zero_le_one).domain from u)⟫_ℂ =
      _ * ⟪lp.single 2 (x.sum (fun _ n => n)) (occupationSectorVector b _ ⟨x,rfl⟩),u.val⟫_ℂ
  rw [lp.inner_single_left,lp.inner_single_left,Spatial.Bosons.scalarDiagonal_apply,Real.rpow_one,inner_smul_right]
  rfl

/-- The actual physical occupation coefficients reconstruct the state in the
strong original N+1 graph, not only in the ambient Fock norm. -/
theorem occupationNumberOperatorGraph_hasSum (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (u : Spatial.Bosons.NumberWeightedDomain Spatial.Bosons.Sector 1 zero_le_one) :
    HasSum (fun x : J →₀ ℕ =>
      (occupationFockHilbertBasis b).repr (numberDomainEmbedding 1 zero_le_one u) x •
        occupationNumberOperatorGraphVector b x) u := by
  have hs := ((occupationFockHilbertBasis b).hasSum_repr (numberOperatorGraphCoordinates u)).mapL
    numberOperatorGraphCoordinates.symm.toLinearIsometry.toContinuousLinearMap
  change HasSum (fun x => numberOperatorGraphCoordinates.symm
    ((occupationFockHilbertBasis b).repr (numberOperatorGraphCoordinates u) x • occupationFockHilbertBasis b x))
    (numberOperatorGraphCoordinates.symm (numberOperatorGraphCoordinates u)) at hs
  rw [LinearIsometryEquiv.symm_apply_apply] at hs
  have ht (x : J →₀ ℕ) : numberOperatorGraphCoordinates.symm
      ((occupationFockHilbertBasis b).repr (numberOperatorGraphCoordinates u) x • occupationFockHilbertBasis b x) =
      (occupationFockHilbertBasis b).repr (numberDomainEmbedding 1 zero_le_one u) x •
        occupationNumberOperatorGraphVector b x := by
    apply numberOperatorGraphCoordinates.injective
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul,
      occupationNumberOperatorGraphVector_coordinates, occupation_numberOperator_coordinate,
      occupationFockHilbertBasis_apply, smul_smul, mul_comm]
  simpa only [ht] using hs

/-- Complementary vacuum excludes every occupation with a particle in a
complementary mode, on the full original number-form domain. -/
theorem HasVacuumComplement.occupation_coordinate_eq_zero
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph)
    (hu : HasVacuumComplement b u) (x : Fin M ⊕ K →₀ ℕ)
    (hx : ∃ k, x (Sum.inr k)≠0) :
    (occupationFockHilbertBasis b).repr (numberDomainEmbedding (1/2) (by norm_num) u) x=0 := by
  obtain ⟨k,hk⟩ := hx
  have hs := occupation_annihilation_number_hasSum b (Sum.inr k) (numberHalfWeightedInput u)
  change HasSum (fun y => (y (Sum.inr k) : ℝ) *
    ‖(occupationFockHilbertBasis b).repr (numberDomainEmbedding (1/2) (by norm_num) u) y‖^2)
    (‖ordinaryAnnihilationHalfMap (b (Sum.inr k)) u‖^2) at hs
  have hb := hs.summable.sum_le_tsum {x} (fun y _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  rw [Finset.sum_singleton,hs.tsum_eq,hu k,norm_zero,zero_pow (by decide : (2 : ℕ)≠0)] at hb
  have hp : (0 : ℝ)<x (Sum.inr k) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hz : ‖(occupationFockHilbertBasis b).repr
      (numberDomainEmbedding (1/2) (by norm_num) u) x‖^2=0 := by
    nlinarith [sq_nonneg (‖(occupationFockHilbertBasis b).repr
      (numberDomainEmbedding (1/2) (by norm_num) u) x‖)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

end Spatial.Bosons

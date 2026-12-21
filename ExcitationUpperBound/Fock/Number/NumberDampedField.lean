import ExcitationUpperBound.Fock.Number.NumberDampingSmoothing
import StrongCoupling.Spatial.Occupation.FiniteModeDiagonalForm
import ExcitationUpperBound.Bogoliubov.Modes.FiniteModeMatrixElements

/-!
# Actual number-damping preimages after a field insertion

Sector identities prove the annihilation and creation scaling on the
original number form domain. Two damping factors provide a bounded
preimage for their sum.
-/

noncomputable section

namespace Spatial.Bosons

theorem ordinaryFieldHalfMap_eq_sum (f : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    ordinaryFieldHalfMap f u = ordinaryAnnihilationHalfMap f u + ordinaryCreationHalfMap f u := rfl

theorem ordinaryAnnihilationHalfMap_damping (r : ℝ) (hr : |r| ≤ 1)
    (f : Spatial.Bosons.OneBoson) (u v : PhononNumberFormGraph)
    (hv : numberDomainEmbedding (1/2) (by norm_num) v =
      numberDamping r hr (numberDomainEmbedding (1/2) (by norm_num) u)) :
    ordinaryAnnihilationHalfMap f v =
      (r : ℂ) • numberDamping r hr (ordinaryAnnihilationHalfMap f u) := by
  apply lp.ext
  funext n
  simp only [ordinaryAnnihilationHalfMap_apply, Spatial.Bosons.ordinaryAnnihilation_apply,
    lp.coeFn_smul, Pi.smul_apply, numberDamping_sector]
  change Spatial.Bosons.sectorAnnihilation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n
      ((numberDomainEmbedding (1/2) (by norm_num) v) (n+1)) =
    (r : ℂ) • (((r ^ n : ℝ) : ℂ) •
      Spatial.Bosons.sectorAnnihilation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n
        ((numberDomainEmbedding (1/2) (by norm_num) u) (n+1)))
  rw [hv, numberDamping_sector, map_smul, pow_succ, Complex.ofReal_mul, smul_smul]
  congr 1
  ring

theorem ordinaryCreationHalfMap_damping (r : ℝ) (hr : |r| ≤ 1) (hr0 : r ≠ 0)
    (f : Spatial.Bosons.OneBoson) (u v : PhononNumberFormGraph)
    (hv : numberDomainEmbedding (1/2) (by norm_num) v =
      numberDamping r hr (numberDomainEmbedding (1/2) (by norm_num) u)) :
    ordinaryCreationHalfMap f v =
      ((r⁻¹ : ℝ) : ℂ) • numberDamping r hr (ordinaryCreationHalfMap f u) := by
  apply lp.ext
  funext n
  cases n with
  | zero =>
    simp only [ordinaryCreationHalfMap_apply, Spatial.Bosons.ordinaryCreation_zero,
      lp.coeFn_smul, Pi.smul_apply, numberDamping_sector, smul_zero]
  | succ n =>
    simp only [ordinaryCreationHalfMap_apply, Spatial.Bosons.ordinaryCreation_succ,
      lp.coeFn_smul, Pi.smul_apply, numberDamping_sector]
    change Spatial.Bosons.sectorCreation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n
        ((numberDomainEmbedding (1/2) (by norm_num) v) n) =
      ((r⁻¹ : ℝ) : ℂ) • (((r ^ (n+1) : ℝ) : ℂ) •
        Spatial.Bosons.sectorCreation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n
          ((numberDomainEmbedding (1/2) (by norm_num) u) n))
    rw [hv, numberDamping_sector, map_smul, smul_smul, ← Complex.ofReal_mul]
    congr 1
    congr 1
    rw [pow_succ]
    field_simp

/-- The explicit damping preimage after one ordinary field. -/
def numberDampedFieldPreimage (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : Spatial.Bosons.OneBoson) (z : Spatial.Bosons.BosonicFockSpace) : Spatial.Bosons.BosonicFockSpace :=
  (r : ℂ) • ordinaryAnnihilationHalfMap f (numberDampingHalfMap r hr0 hr1 z) +
    ((r⁻¹ : ℝ) : ℂ) • ordinaryCreationHalfMap f (numberDampingHalfMap r hr0 hr1 z)

/-- No field-domain hypothesis remains on the preimage z: strict damping
supplies the original number-half domain. -/
theorem numberDampedFieldPreimage_identity (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (f : Spatial.Bosons.OneBoson) (z : Spatial.Bosons.BosonicFockSpace) (Γ : PhononNumberFormGraph)
    (hΓ : numberDomainEmbedding (1/2) (by norm_num) Γ =
      numberDamping (r*r) (by rw [abs_mul, abs_of_pos hr0]; exact mul_le_one₀ hr1.le hr0.le hr1.le) z) :
    numberDamping r (by rw [abs_of_pos hr0]; exact hr1.le)
      (numberDampedFieldPreimage r hr0.le hr1 f z) = ordinaryFieldHalfMap f Γ := by
  have hv : numberDomainEmbedding (1/2) (by norm_num) Γ =
      numberDamping r (by rw [abs_of_pos hr0]; exact hr1.le)
        (numberDomainEmbedding (1/2) (by norm_num) (numberDampingHalfMap r hr0.le hr1 z)) := by
    rw [numberDampingHalfMap_ambient, numberDamping_mul]
    exact hΓ
  rw [ordinaryFieldHalfMap_eq_sum,
    ordinaryAnnihilationHalfMap_damping r _ f _ Γ hv,
    ordinaryCreationHalfMap_damping r _ hr0.ne' f _ Γ hv]
  simp only [numberDampedFieldPreimage, map_add, map_smul]

end Spatial.Bosons

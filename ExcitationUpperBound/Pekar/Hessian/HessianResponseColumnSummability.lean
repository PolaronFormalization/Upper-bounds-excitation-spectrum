import ExcitationUpperBound.Pekar.Hessian.HessianElectronFactorDomination
import ExcitationUpperBound.Pekar.Hessian.HessianSpatialColumnSummability

/-! Summable actual electron-response columns, in both energy and original
H¹ norms. These are the tail estimates needed for finite-rank approximation. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3

variable (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (ψ : E → ℂ) (h1 : Integrable ψ (volume : Measure E))
    (h2 : MemLp ψ 2 (volume : Measure E)) (h3 : MemLp ψ 3 (volume : Measure E))
    (c : ℝ) (hc : 0 < c)
    (hco : ∀ h : SobolevWeakSpace 1, h ∈ pekarElectronOrthogonal u →
      c * ‖h‖ ^ 2 ≤ pekarElectronForm u h)

include h1 h2 c hc hco

/-- The finite-family response energy is controlled by the actual kernel. -/
theorem hessianElectronResponse_finiteFamily_bound {n : ℕ}
    (f : Fin n → Spatial.OnePhonon) (hf : Orthonormal ℂ f) :
    (∑ j, pekarElectronForm u
      (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 (f j))) ≤
        (4 / c) * ‖hessianMomentumKernelClass (h2.toLp ψ)‖ ^ 2 := by
  calc
    _ ≤ ∑ j, (4 / c) * ‖hessianSpatialFactor ψ h3 (f j)‖ ^ 2 :=
      Finset.sum_le_sum (fun j _ => hessianElectronResponse_energy_domination
        u hmass henergy r hr hpos hu ψ h3 c hc hco (f j))
    _ = (4 / c) * ∑ j, ‖hessianSpatialFactor ψ h3 (f j)‖ ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hessianSpatialFactor_finiteFamily_bound ψ h1 h2 h3 f hf) (by positivity)

/-- Energy columns are summable, with no assumed trace ideal. -/
theorem hessianElectronResponse_energy_column_summable
    (f : ℕ → Spatial.OnePhonon) (hf : Orthonormal ℂ f) :
    Summable (fun j => pekarElectronForm u
      (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 (f j))) := by
  exact Summable.of_nonneg_of_le
    (fun j => pekarElectronForm_nonneg u hmass henergy _)
    (fun j => hessianElectronResponse_energy_domination
      u hmass henergy r hr hpos hu ψ h3 c hc hco (f j))
    ((hessianSpatialFactor_column_summable ψ h1 h2 h3 f hf).mul_left (4 / c))

/-- The source column sum is finite and has a concrete kernel-norm bound. -/
theorem hessianElectronResponse_energy_column_tsum_le
    (f : ℕ → Spatial.OnePhonon) (hf : Orthonormal ℂ f) :
    (∑' j, pekarElectronForm u
      (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 (f j))) ≤
        (4 / c) * ‖hessianMomentumKernelClass (h2.toLp ψ)‖ ^ 2 := by
  apply Real.tsum_le_of_sum_range_le
    (fun j => pekarElectronForm_nonneg u hmass henergy _)
  intro n
  have hb := hessianElectronResponse_finiteFamily_bound u hmass henergy r hr hpos hu
    ψ h1 h2 h3 c hc hco (fun j : Fin n => f j)
      (hf.comp Fin.val Fin.val_injective)
  exact (Fin.sum_univ_eq_sum_range
    (fun j : ℕ => pekarElectronForm u
      (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 (f j))) n) ▸ hb

/-- Coercivity also makes the original H¹ squared columns summable. -/
theorem hessianElectronResponse_h1_column_summable
    (f : ℕ → Spatial.OnePhonon) (hf : Orthonormal ℂ f) :
    Summable (fun j =>
      ‖hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 (f j)‖ ^ 2) := by
  have he := hessianElectronResponse_energy_column_summable
    u hmass henergy r hr hpos hu ψ h1 h2 h3 c hc hco f hf
  apply Summable.of_nonneg_of_le (fun j => sq_nonneg _) _ (he.mul_left c⁻¹)
  intro j
  have ht := hco _ (hessianElectronResponse_mem u hmass henergy r hr hpos hu ψ h3 (f j))
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hc).2 (by nlinarith [ht])

end Spatial.Analysis

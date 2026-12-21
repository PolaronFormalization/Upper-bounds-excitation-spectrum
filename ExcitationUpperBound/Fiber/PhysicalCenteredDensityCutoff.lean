import ExcitationUpperBound.Fock.FockCenteredDensityCutoff
import ExcitationUpperBound.Fiber.PhysicalBoundedDensityWeyl
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Actual full-space centered density action on the SAME original cutoff.
All pointwise number-domain and action data are derived from original graphs. -/
theorem physicalCenteredDensityCutoff_eq (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (α c : ℝ) (N : ℕ) (U : Spatial.Bosons.physicalNumberOperator.domain)
    (hcut : (cutoff Spatial.Bosons.Sector N).compLp U.val = U.val) :
    (centeredDensityCutoffAction g hg C hC hb α c N).compLp U.val =
      ((α⁻¹ ^ 2 : ℝ) : ℂ) • physicalBoundedDensityOnNumber g hg C hC hb U - (c : ℂ) • U.val := by
  let T := centeredDensityCutoffAction g hg C hC hb α c N
  have hc : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), cutoff Spatial.Bosons.Sector N (U.val x) = U.val x := by
    have h := (cutoff Spatial.Bosons.Sector N).coeFn_compLp U.val
    rw [hcut] at h
    exact Filter.EventuallyEq.symm h
  apply Lp.ext
  filter_upwards [hc, physicalNumberOperator_graph_ae U, T.coeFn_compLp U.val,
    amplify_ae volume (boundedDensityMean g hg C hC hb) (Spatial.Bosons.physicalNumberOperator U),
    Lp.coeFn_sub (((α⁻¹ ^ 2 : ℝ) : ℂ) • physicalBoundedDensityOnNumber g hg C hC hb U) ((c : ℂ) • U.val),
    Lp.coeFn_smul ((α⁻¹ ^ 2 : ℝ) : ℂ) (physicalBoundedDensityOnNumber g hg C hC hb U),
    Lp.coeFn_smul (c : ℂ) U.val] with x hcutx hN hT hD hSub hA hCen
  change physicalBoundedDensityOnNumber g hg C hC hb U x =
    boundedDensityMean g hg C hC hb (Spatial.Bosons.physicalNumberOperator U x) at hD
  rw [hT, hSub, Pi.sub_apply, hA, hCen]
  change T (U.val x) = ((α⁻¹ ^ 2 : ℝ) : ℂ) •
    physicalBoundedDensityOnNumber g hg C hC hb U x - (c : ℂ) • U.val x
  rw [hD]
  let v : Spatial.Bosons.numberOperator.domain := ⟨U.val x, Spatial.Bosons.numberOperator.mem_domain_of_mem_graph hN⟩
  have hv : Spatial.Bosons.numberOperator v = Spatial.Bosons.physicalNumberOperator U x :=
    Spatial.Bosons.numberOperator.mem_graph_snd_inj (Spatial.Bosons.numberOperator.mem_graph v) hN rfl
  have hlocal : boundedDensityOnNumber g hg C hC hb v =
      boundedDensityMean g hg C hC hb (Spatial.Bosons.physicalNumberOperator U x) :=
    congrArg (boundedDensityMean g hg C hC hb) hv
  have h := centeredDensityCutoffAction_on_number g hg C hC hb α c N v hcutx
  rw [hlocal] at h
  exact h

end Spatial.Analysis

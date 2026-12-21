import ExcitationUpperBound.Fiber.PhysicalConfigurationMultipliers
import ExcitationUpperBound.Fiber.OriginalConfigurationIntegrals
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace ENNReal
namespace Spatial.Analysis
open Spatial.Bosons
variable (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (hm : ∀ n, Measurable (m n))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ n Y, |m n Y| ≤ C)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, m n (fun i => Y (τ i)) = m n Y)

private theorem bochnerCoordinate_boundedFockAction (u : Spatial.Bosons.ElectronPhononSpace) (n : ℕ) :
    bochnerCoordinate volume Spatial.Bosons.Sector n ((SpatialInteraction.boundedFockAction m hm C hC hb hp).compLp u) =
      (SpatialInteraction.boundedFockSector m hm C hb hp n).compLp (bochnerCoordinate volume Spatial.Bosons.Sector n u) := by
  let T := SpatialInteraction.boundedFockAction m hm C hC hb hp
  let Tn := SpatialInteraction.boundedFockSector m hm C hb hp n
  apply Lp.ext
  filter_upwards [bochnerCoordinate_ae volume Spatial.Bosons.Sector (T.compLp u),bochnerCoordinate_ae volume Spatial.Bosons.Sector u,
    T.coeFn_compLp u,Tn.coeFn_compLp (bochnerCoordinate volume Spatial.Bosons.Sector n u)] with x hOut hIn hT hTn
  calc
    _ = (T.compLp u) x n := hOut n
    _ = T (u x) n := congrArg (fun v : Spatial.Bosons.BosonicFockSpace => v n) hT
    _ = Tn (u x n) := rfl
    _ = Tn (bochnerCoordinate volume Spatial.Bosons.Sector n u x) := congrArg Tn (hIn n).symm
    _ = _ := hTn.symm

theorem originalConfigurationKernel_boundedFockAction (u : Spatial.Bosons.ElectronPhononSpace) (n : ℕ) :
    originalConfigurationKernel ((SpatialInteraction.boundedFockAction m hm C hC hb hp).compLp u) n =
      originalKernelMultiplier m hm C hb n (originalConfigurationKernel u n) := by
  have he : (Spatial.Bosons.electronBosonUnitary.symm ((SpatialInteraction.boundedFockAction m hm C hC hb hp).compLp u)) n =
      (SpatialInteraction.boundedFockSector m hm C hb hp n).compLp ((Spatial.Bosons.electronBosonUnitary.symm u) n) := by
    calc
      _ = bochnerCoordinate volume Spatial.Bosons.Sector n ((SpatialInteraction.boundedFockAction m hm C hC hb hp).compLp u) :=
        bochnerUnitary_symm_coordinate volume Spatial.Bosons.Sector _ n
      _ = (SpatialInteraction.boundedFockSector m hm C hb hp n).compLp (bochnerCoordinate volume Spatial.Bosons.Sector n u) :=
        bochnerCoordinate_boundedFockAction m hm C hC hb hp u n
      _ = _ := congrArg (fun v : Spatial.Bosons.ElectronSector n => (SpatialInteraction.boundedFockSector m hm C hb hp n).compLp v)
        (bochnerUnitary_symm_coordinate volume Spatial.Bosons.Sector u n).symm
  change originalKernelSectorMap n ((Spatial.Bosons.electronBosonUnitary.symm ((SpatialInteraction.boundedFockAction m hm C hC hb hp).compLp u)) n) =
    originalKernelMultiplier m hm C hb n (originalKernelSectorMap n ((Spatial.Bosons.electronBosonUnitary.symm u) n))
  exact (congrArg (originalKernelSectorMap n) he).trans
    (originalKernelSectorMap_multiplier m hm C hb hp n ((Spatial.Bosons.electronBosonUnitary.symm u) n))

theorem originalConfigurationKernel_boundedFockAction_ae (u : Spatial.Bosons.ElectronPhononSpace) (n : ℕ) :
    (fun Y => (m n Y:ℂ) • originalConfigurationKernel u n Y) =ᵐ[sectorMeasure n]
      originalConfigurationKernel ((SpatialInteraction.boundedFockAction m hm C hC hb hp).compLp u) n := by
  rw [originalConfigurationKernel_boundedFockAction m hm C hC hb hp]
  exact originalKernelMultiplier_ae m hm C hb n _

/-- The original physical multiplier expectation, now identified with the
DERIVED original configuration law. No law/expectation correspondence premise. -/
theorem originalConfigurationMeasure_boundedFockAction_expectation (u : Spatial.Bosons.ElectronPhononSpace) :
    (⟪u,(SpatialInteraction.boundedFockAction m hm C hC hb hp).compLp u⟫_ℂ).re =
      ∫ c, m c.1 c.2 ∂originalConfigurationMeasure u := by
  let V := (SpatialInteraction.boundedFockAction m hm C hC hb hp).compLp u
  have hf : Measurable (fun c : OriginalConfiguration => m c.1 c.2) :=
    originalConfiguration_measurable _ hm
  have hLaw := originalConfigurationMeasure_integral u (fun c => m c.1 c.2) hf C (fun c => hb c.1 c.2)
  rw [hLaw]
  have hsector (n : ℕ) : (⟪(Spatial.Bosons.electronBosonUnitary.symm u) n,(Spatial.Bosons.electronBosonUnitary.symm V) n⟫_ℂ).re =
      ∫ Y : Spatial.Bosons.Coordinates n, ‖originalConfigurationKernel u n Y‖^2*m n Y ∂sectorMeasure n := by
    have hi : ⟪originalConfigurationKernel u n,originalConfigurationKernel V n⟫_ℂ =
        ⟪(Spatial.Bosons.electronBosonUnitary.symm u) n,(Spatial.Bosons.electronBosonUnitary.symm V) n⟫_ℂ :=
      (physicalSectorKernel n).inner_map_map _ _
    rw [← hi,L2.inner_def]
    have hInt := L2.integrable_inner (𝕜 := ℂ) (originalConfigurationKernel u n) (originalConfigurationKernel V n)
    have hRe : (∫ Y : Spatial.Bosons.Coordinates n, (⟪originalConfigurationKernel u n Y,originalConfigurationKernel V n Y⟫_ℂ).re ∂sectorMeasure n) =
        (∫ Y : Spatial.Bosons.Coordinates n, ⟪originalConfigurationKernel u n Y,originalConfigurationKernel V n Y⟫_ℂ ∂sectorMeasure n).re :=
      integral_re hInt
    rw [← hRe]
    apply integral_congr_ae
    filter_upwards [originalConfigurationKernel_boundedFockAction_ae m hm C hC hb hp u n] with Y hY
    change (⟪originalConfigurationKernel u n Y,originalConfigurationKernel V n Y⟫_ℂ).re = _
    rw [← hY,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have hself : (⟪originalConfigurationKernel u n Y,originalConfigurationKernel u n Y⟫_ℂ).re =
        ‖originalConfigurationKernel u n Y‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [hself]
    ring
  change (⟪u,V⟫_ℂ).re = _
  rw [← (Spatial.Bosons.electronBosonUnitary.symm).inner_map_map u V,lp.inner_eq_tsum,
    Complex.re_tsum (lp.summable_inner (Spatial.Bosons.electronBosonUnitary.symm u) (Spatial.Bosons.electronBosonUnitary.symm V))]
  exact tsum_congr hsector

end Spatial.Analysis

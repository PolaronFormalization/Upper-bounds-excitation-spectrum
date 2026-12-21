module
public import ExcitationUpperBound.Analysis.ScalarWeakMomentumIdentity
public import ExcitationUpperBound.Analysis.Sobolev.SobolevWeakGraph

/-! First-order weak derivatives on the actual scalar L2 space are precisely
multiplication by i k_j under the existing normalized physical Fourier unitary. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- The ordinary weak derivative has multiplier `i k_j`, using the independently
verified original momentum graph and its Fourier characterization. -/
theorem weak_coordinate_identity_iff_fourier (j : Fin 3) (u v : Spatial.OnePhonon) :
    (∀ φ : CompactSchwartzTest,
      ⟪CompactSchwartzTest.toLp 2 φ, v⟫_ℂ =
        -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ), u⟫_ℂ) ↔
      (fun k => Complex.I * (k j : ℂ) * physicalFourierUnitary u k)
        =ᵐ[volume] physicalFourierUnitary v := by
  rw [weak_coordinate_identity_iff_weakMomentumIdentity, ← momentum_graph_iff_weak]
  change (u, (-Complex.I) • v) ∈ (fourierMultiplier (fun k => k j)).graph ↔ _
  rw [fourierMultiplier_graph_iff_ae]
  have hs : physicalFourierUnitary ((-Complex.I) • v) =
      (-Complex.I) • physicalFourierUnitary v :=
    (physicalFourierUnitary (H := ℂ)).map_smul (-Complex.I) v
  rw [hs]
  constructor
  · intro h
    filter_upwards [h, Lp.coeFn_smul (-Complex.I) (physicalFourierUnitary v)] with k hk hv
    change (k j : ℂ) * physicalFourierUnitary u k =
      ((-Complex.I) • physicalFourierUnitary v) k at hk
    simp only [Pi.smul_apply, smul_eq_mul] at hv
    rw [hv] at hk
    change Complex.I * (k j : ℂ) * physicalFourierUnitary u k = physicalFourierUnitary v k
    calc
      _ = Complex.I * ((k j : ℂ) * physicalFourierUnitary u k) := by ring
      _ = Complex.I * ((-Complex.I) * physicalFourierUnitary v k) := congrArg _ hk
      _ = physicalFourierUnitary v k := by simp [← mul_assoc]
  · intro h
    filter_upwards [h, Lp.coeFn_smul (-Complex.I) (physicalFourierUnitary v)] with k hk hv
    change (k j : ℂ) * physicalFourierUnitary u k =
      ((-Complex.I) • physicalFourierUnitary v) k
    simp only [Pi.smul_apply, smul_eq_mul] at hv
    rw [hv, ← hk]
    simp [← mul_assoc]

end Spatial.Analysis

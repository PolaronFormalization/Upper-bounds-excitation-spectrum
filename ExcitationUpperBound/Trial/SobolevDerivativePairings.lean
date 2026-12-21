import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneFourierNorm
import StrongCoupling.Spatial.Analysis.WeakDerivatives
import Mathlib.Tactic.LinearCombination

/-!
# Integration by parts on the represented Sobolev graph

The weak derivative is identified with the existing Fourier-defined
momentum operator. Its proved symmetry then gives integration by parts
for all vectors of the actual order-one Sobolev graph. No new derivative
or momentum operator is introduced.
-/


namespace Spatial

open MeasureTheory Analysis
open scoped InnerProductSpace

/-- The represented weak derivative has exactly the Fourier multiplier
momentum `-i ∂j`, on the existing operator graph. -/
theorem sobolev_derivative_momentum_graph (u : SobolevWeakSpace 1) (j : Fin 3) :
    (u.val (SobolevMultiIndex.zero 1),
      (-Complex.I) • u.val (sobolevFirstIndex j)) ∈ (momentumOperator j).graph := by
  apply (fourierMultiplier_graph_iff_ae (fun p : Spatial.EuclideanSpace3 => p j) _ _).mpr
  have hmono (p : Spatial.EuclideanSpace3) :
      sobolevFourierMonomial (sobolevFirstIndex j) p = Complex.I * (p j : ℂ) := by
    classical
    simp [sobolevFourierMonomial, sobolevFirstIndex_apply]
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul (-Complex.I)
    (physicalFourierUnitary (u.val (sobolevFirstIndex j))),
    sobolevWeakSpace_fourier_ae u (sobolevFirstIndex j)] with p hs hd
  rw [hs]
  change (p j : ℂ) * physicalFourierUnitary (u.val (SobolevMultiIndex.zero 1)) p =
    -Complex.I * physicalFourierUnitary (u.val (sobolevFirstIndex j)) p
  rw [hd, hmono]
  ring_nf
  simp [Complex.I_sq]

/-- Integration by parts holds for the original weak Sobolev coordinates,
including noncompact functions. It follows from the already constructed
self-adjoint Fourier momentum operator. -/
theorem sobolev_derivative_inner (u v : SobolevWeakSpace 1) (j : Fin 3) :
    ⟪u.val (SobolevMultiIndex.zero 1), v.val (sobolevFirstIndex j)⟫_ℂ =
      -⟪u.val (sobolevFirstIndex j), v.val (SobolevMultiIndex.zero 1)⟫_ℂ := by
  obtain ⟨s, hs, hsu⟩ := (momentumOperator j).mem_graph_iff.mp
    (sobolev_derivative_momentum_graph u j)
  obtain ⟨t, ht, htv⟩ := (momentumOperator j).mem_graph_iff.mp
    (sobolev_derivative_momentum_graph v j)
  have hsa := momentumOperator_selfadjoint (H := ℂ) j
  have hsym : (momentumOperator (H := ℂ) j).IsFormalAdjoint (momentumOperator j) := by
    simpa only [hsa.2] using LinearPMap.adjoint_isFormalAdjoint hsa.1
  have hp := hsym s t
  rw [hsu, ht, hs, htv] at hp
  simp only [inner_smul_left, inner_smul_right, map_neg, Complex.conj_I, neg_neg] at hp
  have hsum : Complex.I *
      (⟪u.val (SobolevMultiIndex.zero 1), v.val (sobolevFirstIndex j)⟫_ℂ +
        ⟪u.val (sobolevFirstIndex j), v.val (SobolevMultiIndex.zero 1)⟫_ℂ) = 0 := by
    linear_combination hp
  exact add_eq_zero_iff_eq_neg.mp ((mul_eq_zero.mp hsum).resolve_left Complex.I_ne_zero)

end Spatial

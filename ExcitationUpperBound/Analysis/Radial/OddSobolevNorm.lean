import ExcitationUpperBound.Analysis.HalfSpaceL2Norm
import ExcitationUpperBound.Analysis.HalfSpaceSobolevDomain
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrthogonalIsometry

/-! The exact full/half H¹ norm identity for actual odd graph elements.
Individual first derivatives are not assumed odd: the genuine orthogonal
mixing of all three restricted derivatives supplies their total energy. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- Restriction commutes with the actual finite gradient mixing, and that
mixing preserves its total energy in the real Hilbert structure of restricted L². -/
lemma halfSpaceRestriction_orthogonal_gradient_energy
    (n : Spatial.EuclideanSpace3)
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3) (g : SobolevWeakSpace 1) :
    (∑ j : Fin 3, ‖halfSpaceL2Restriction n
      ((sobolevOrthogonalIsometry U g).val (sobolevFirstIndex j))‖^2) =
    ∑ k : Fin 3, ‖halfSpaceL2Restriction n (orthogonalPullback U (g.val (sobolevFirstIndex k)))‖^2 := by
  have he (j : Fin 3) :
      halfSpaceL2Restriction n ((sobolevOrthogonalIsometry U g).val (sobolevFirstIndex j)) =
        ∑ k : Fin 3, (U (momentumAxis j)) k •
          halfSpaceL2Restriction n (orthogonalPullback U (g.val (sobolevFirstIndex k))) := by
    rw [sobolevOrthogonalIsometry_first, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact (halfSpaceL2Restriction n).map_smul_of_tower _ _
  simp_rw [he]
  exact sum_norm_sq_orthogonal_gradient_mix U _

/-- The source's squared full-space norm is twice the actual half-space norm
for an actual odd H¹ vector. No coordinatewise derivative parity is assumed. -/
theorem oddSobolev_norm_sq (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (g : SobolevWeakSpace 1)
    (hodd : sobolevOrthogonalIsometry (normalReflection n) g = -g) :
    ‖g‖^2 = 2 * ‖halfSpaceSobolevRestriction n g‖^2 := by
  let U := normalReflection n
  have hzero : orthogonalPullback U (g.val (SobolevMultiIndex.zero 1)) =
      -g.val (SobolevMultiIndex.zero 1) := by
    calc
      _ = (sobolevOrthogonalIsometry U g).val (SobolevMultiIndex.zero 1) :=
        (sobolevOrthogonalIsometry_zero U g).symm
      _ = (-g).val (SobolevMultiIndex.zero 1) :=
        congrArg (fun h : SobolevWeakSpace 1 => h.val (SobolevMultiIndex.zero 1)) hodd
      _ = _ := rfl
  have hfirst (j : Fin 3) : (sobolevOrthogonalIsometry U g).val (sobolevFirstIndex j) =
      -g.val (sobolevFirstIndex j) :=
    congrArg (fun h : SobolevWeakSpace 1 => h.val (sobolevFirstIndex j)) hodd
  have hgrad :
      (∑ j : Fin 3, ‖halfSpaceL2Restriction n (orthogonalPullback U (g.val (sobolevFirstIndex j)))‖^2) =
        ∑ j : Fin 3, ‖halfSpaceL2Restriction n (g.val (sobolevFirstIndex j))‖^2 := by
    rw [← halfSpaceRestriction_orthogonal_gradient_energy n U g]
    apply Finset.sum_congr rfl
    intro j _
    rw [hfirst, map_neg, norm_neg]
  have hzeroSplit : ‖g.val (SobolevMultiIndex.zero 1)‖^2 =
      2 * ‖halfSpaceL2Restriction n (g.val (SobolevMultiIndex.zero 1))‖^2 := by
    have hs := halfSpaceL2_norm_sq_split n hn (g.val (SobolevMultiIndex.zero 1))
    change ‖g.val (SobolevMultiIndex.zero 1)‖^2 =
      ‖halfSpaceL2Restriction n (g.val (SobolevMultiIndex.zero 1))‖^2 +
        ‖halfSpaceL2Restriction n (orthogonalPullback U (g.val (SobolevMultiIndex.zero 1)))‖^2 at hs
    rw [hzero, map_neg, norm_neg] at hs
    linarith
  have hgradSplit : (∑ j : Fin 3, ‖g.val (sobolevFirstIndex j)‖^2) =
      2 * ∑ j : Fin 3, ‖halfSpaceL2Restriction n (g.val (sobolevFirstIndex j))‖^2 := by
    calc
      _ = ∑ j : Fin 3, (‖halfSpaceL2Restriction n (g.val (sobolevFirstIndex j))‖^2 +
          ‖halfSpaceL2Restriction n (orthogonalPullback U (g.val (sobolevFirstIndex j)))‖^2) :=
        Finset.sum_congr rfl (fun j _ => halfSpaceL2_norm_sq_split n hn (g.val (sobolevFirstIndex j)))
      _ = _ := by rw [Finset.sum_add_distrib, hgrad]; ring
  rw [sobolevWeakSpace_norm_sq, sum_sobolevOrderOneIndex, halfSpaceSobolevAmbient_norm_sq]
  change ‖g.val (SobolevMultiIndex.zero 1)‖^2 + (∑ j : Fin 3, ‖g.val (sobolevFirstIndex j)‖^2) =
    2 * (‖halfSpaceL2Restriction n (g.val (SobolevMultiIndex.zero 1))‖^2 +
      ∑ j : Fin 3, ‖halfSpaceL2Restriction n (g.val (sobolevFirstIndex j))‖^2)
  rw [hzeroSplit, hgradSplit]
  ring

end Spatial.Analysis

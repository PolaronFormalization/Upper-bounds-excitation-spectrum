import ExcitationUpperBound.Analysis.Sobolev.SobolevEllipticTesting

/-! The Fourier image of the actual H² elliptic test operator. -/
noncomputable section
open MeasureTheory Filter Finset
namespace Spatial.Analysis

lemma sobolevFourierMonomial_pureAxis_two (j : Fin 3) (k : Spatial.EuclideanSpace3) :
    sobolevFourierMonomial (SobolevMultiIndex.pureAxis 2 j) k = -(k j : ℂ) ^ 2 := by
  classical
  have he : (∏ i : Fin 3, (Complex.I * (k i : ℂ)) ^ (if i = j then 2 else 0)) =
      (Complex.I * (k j : ℂ)) ^ 2 := by simp
  change (∏ i : Fin 3, (Complex.I * (k i : ℂ)) ^ (if i = j then 2 else 0)) = _
  rw [he, mul_pow, Complex.I_sq]
  ring

/-- The symbol is |k|²+mu on the original physical Fourier unitary. -/
theorem sobolevEllipticTestOperator_fourier_ae (μ : ℝ) (g : SobolevWeakSpace 2) :
    physicalFourierUnitary (sobolevEllipticTestOperator μ g) =ᵐ[volume]
      fun k => ((‖k‖ ^ 2 + μ : ℝ) : ℂ) *
        physicalFourierUnitary (g.val (SobolevMultiIndex.zero 2)) k := by
  let a (j : Fin 3) := physicalFourierUnitary (g.val (SobolevMultiIndex.pureAxis 2 j))
  let z := physicalFourierUnitary (g.val (SobolevMultiIndex.zero 2))
  have he : physicalFourierUnitary (sobolevEllipticTestOperator μ g) =
      -(∑ j : Fin 3, a j) + (μ : ℂ) • z := by
    rw [sobolevEllipticTestOperator_apply]
    simp only [map_add, map_neg, map_sum, map_smul]
    rfl
  rw [he]
  have hcoords : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      ∀ j : Fin 3, a j k = sobolevFourierMonomial (SobolevMultiIndex.pureAxis 2 j) k * z k :=
    ae_all_iff.mpr (fun j => sobolevWeakSpace_fourier_ae g (SobolevMultiIndex.pureAxis 2 j))
  filter_upwards [Lp.coeFn_add (-(∑ j, a j)) ((μ : ℂ) • z),
    Lp.coeFn_neg (∑ j, a j), Lp.coeFn_fun_finsetSum Finset.univ a,
    Lp.coeFn_smul (μ : ℂ) z, hcoords] with k hadd hneg hsum hsmul hc
  change (-(∑ j, a j) + (μ : ℂ) • z) k = _
  rw [hadd, Pi.add_apply, hneg, Pi.neg_apply, hsum, hsmul, Pi.smul_apply, smul_eq_mul]
  simp_rw [hc, sobolevFourierMonomial_pureAxis_two]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three]
  push_cast
  ring

end Spatial.Analysis

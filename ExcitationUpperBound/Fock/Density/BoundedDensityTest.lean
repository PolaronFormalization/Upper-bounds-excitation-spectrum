import ExcitationUpperBound.Fock.Density.BoundedDensityOperators
import StrongCoupling.Spatial.Analysis.BoundedMultiplierCongruence
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Bosons

def boundedDensityTest (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hb : ∀ y, |g y| ≤ C) : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson :=
  Spatial.Analysis.boundedMultiplier (fun y => (g y : ℂ))
    (Complex.continuous_ofReal.measurable.comp hg)
    (ae_of_all _ (fun y => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hb y))

theorem boundedDensityTest_ae (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hb : ∀ y, |g y| ≤ C) (f : Spatial.Bosons.OneBoson) :
    boundedDensityTest g hg C hb f =ᵐ[volume] fun y => (g y : ℂ) • f y :=
  (Spatial.Analysis.boundedMultiplier_ae _ _ _ _).symm

theorem boundedDensityTest_bound (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (f : Spatial.Bosons.OneBoson) :
    ‖boundedDensityTest g hg C hb f‖ ≤ C * ‖f‖ := by
  exact ((boundedDensityTest g hg C hb).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right
      (Spatial.Analysis.boundedMultiplier_opNorm_le _ _ hC _) (norm_nonneg f))

/-- Reality of the test is precisely the one-particle symmetry used in the
strong density Weyl computation. -/
theorem boundedDensityTest_pairing (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hb : ∀ y, |g y| ≤ C) (f t : Spatial.Bosons.OneBoson) :
    ⟪f, boundedDensityTest g hg C hb t⟫_ℂ =
      ⟪boundedDensityTest g hg C hb f, t⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedDensityTest_ae g hg C hb f,
    boundedDensityTest_ae g hg C hb t] with y hf ht
  rw [hf, ht, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

end Spatial.Bosons

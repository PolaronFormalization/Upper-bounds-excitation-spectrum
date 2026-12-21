import StrongCoupling.Spatial.Fourier.ConfigurationTranslations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import ExcitationUpperBound.Analysis.LpTranslations

/-!
# Exact relative Weyl translation

The spatial convention is explicit: `oneBosonTranslation y` acts by
`f(x-y)`, so `fockTranslation b (-y)` is the positive field translation
`exp(i Pf · y)`. The physical momentum phase is kept inside the exact
scalar product; no Taylor remainder is used as a replacement definition.
-/

noncomputable section

namespace Spatial

open Analysis Bosons
open scoped InnerProductSpace

/-- Relative Weyl covariance for the actual induced Fock unitary. -/
theorem weyl_conjugated_secondQuantization {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (U : Spatial.Bosons.OneBoson ≃ₗᵢ[ℂ] Spatial.Bosons.OneBoson)
    (g : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.BosonicFockSpace) :
    (Spatial.Bosons.weylUnitary g).symm (secondQuantization b U (Spatial.Bosons.weylUnitary g u)) =
      Complex.exp (Complex.I * ((⟪g, U g⟫_ℂ).im : ℂ)) •
        secondQuantization b U (Spatial.Bosons.weylUnitary (g - U.symm g) u) := by
  rw [Spatial.Bosons.weylUnitary_symm, secondQuantization_weyl]
  have hm := congrArg (fun T : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace =>
    T (secondQuantization b U u)) (Spatial.Bosons.weylUnitary_mul (-g) (U g))
  change Spatial.Bosons.weylUnitary (-g) (Spatial.Bosons.weylUnitary (U g) (secondQuantization b U u)) =
    Complex.exp (-Complex.I * ((⟪-g, U g⟫_ℂ).im : ℂ)) •
      Spatial.Bosons.weylUnitary (-g + U g) (secondQuantization b U u) at hm
  simp only [inner_neg_left, Complex.neg_im, Complex.ofReal_neg, neg_mul_neg] at hm
  have harg : -g + U g = U (g - U.symm g) := by
    rw [map_sub, U.apply_symm_apply]
    abel
  rw [hm, secondQuantization_weyl, harg]

/-- The exact physical relative-translation kernel. The order of the
translation and the residual Weyl operator, the plus sign in `g-Ty g`, and
the scalar phase all follow from the original Weyl convention. -/
theorem weyl_conjugated_translation {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (g : Spatial.Bosons.OneBoson)
    (P y : Spatial.EuclideanSpace3) (u : Spatial.Bosons.BosonicFockSpace) :
    (Spatial.Bosons.weylUnitary g).symm
      (Complex.exp (-Complex.I * (⟪P, y⟫_ℝ : ℂ)) •
        fockTranslation b (-y) (Spatial.Bosons.weylUnitary g u)) =
      Complex.exp (Complex.I *
        ((-⟪P, y⟫_ℝ + (⟪g, oneBosonTranslation (-y) g⟫_ℂ).im : ℝ) : ℂ)) •
        fockTranslation b (-y) (Spatial.Bosons.weylUnitary (g - oneBosonTranslation y g) u) := by
  have hinv : (oneBosonTranslation (-y)).symm g = oneBosonTranslation y g := by
    apply (oneBosonTranslation (-y)).injective
    rw [LinearIsometryEquiv.apply_symm_apply, oneBosonTranslation_apply,
      oneBosonTranslation_apply, lpTranslation_neg_left]
  have h := weyl_conjugated_secondQuantization b (oneBosonTranslation (-y)) g u
  rw [hinv] at h
  change (Spatial.Bosons.weylUnitary g).symm (fockTranslation b (-y) (Spatial.Bosons.weylUnitary g u)) =
    Complex.exp (Complex.I * ((⟪g, oneBosonTranslation (-y) g⟫_ℂ).im : ℂ)) •
      fockTranslation b (-y) (Spatial.Bosons.weylUnitary (g - oneBosonTranslation y g) u) at h
  have hphase : -Complex.I * (⟪P, y⟫_ℝ : ℂ) +
      Complex.I * ((⟪g, oneBosonTranslation (-y) g⟫_ℂ).im : ℂ) =
      Complex.I *
        ((-⟪P, y⟫_ℝ + (⟪g, oneBosonTranslation (-y) g⟫_ℂ).im : ℝ) : ℂ) := by
    simp only [Complex.ofReal_add, Complex.ofReal_neg]
    ring
  rw [map_smul, h, smul_smul, ← Complex.exp_add, hphase]

end Spatial

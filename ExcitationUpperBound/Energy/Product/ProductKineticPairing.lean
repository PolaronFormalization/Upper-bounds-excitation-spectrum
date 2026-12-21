import ExcitationUpperBound.Energy.Product.ProductFormInput
import ExcitationUpperBound.Trial.Projection.FiberProjectionDerivativePairing

/-! The projected kinetic form with the genuine Pekar electron on the left. -/

noncomputable section
set_option autoImplicit false

namespace Spatial

open Bosons Analysis
open scoped InnerProductSpace

variable {J : Type*}

/-- The literal negative electron Laplacian, as a Bochner L¹ tensor product. -/
def pekarNegativeLaplacianProductL1 (Γ : Spatial.Bosons.BosonicFockSpace) :
    IntegrableElectronPhononSpace :=
  -∑ j : Fin 3, pekarElectronProductL1 [j, j] Γ

theorem pekarProduct_projection_kinetic_pairing
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (Γ : Spatial.Bosons.BosonicFockSpace) (G : IntegrableElectronPhononSpace)
    (E : Fin 3 → IntegrableElectronPhononSpace)
    (hE : ∀ j : Fin 3, HasDerivAt (fun t : ℝ =>
      electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ)) G) (E j) 0) :
    (∑ j : Fin 3,
      ⟪fiberTrialProjectionL1 b P g (pekarElectronProductL1 [j] Γ),
        fiberTrialProjectionL1 b P g (E j)⟫_ℂ) =
      ⟪fiberTrialProjectionL1 b P g (pekarNegativeLaplacianProductL1 Γ),
        fiberTrialProjectionL1 b P g G⟫_ℂ := by
  simp only [pekarNegativeLaplacianProductL1, map_neg, map_sum,
    inner_neg_left, sum_inner, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact fiberTrialProjectionL1_derivative_pairing b P g
    (pekarElectronProductL1 [j] Γ) G (pekarElectronProductL1 [j, j] Γ) (E j) j
    (pekarElectronProductL1_translation_hasDerivAt [j] Γ j) (hE j)

end Spatial

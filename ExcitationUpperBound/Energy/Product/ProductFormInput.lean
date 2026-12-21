import ExcitationUpperBound.Pekar.Electron.ElectronIntegrableDerivatives
import ExcitationUpperBound.Analysis.BochnerTranslationNaturality
import ExcitationUpperBound.Trial.Projection.FiberProjectionFormDomain
import ExcitationUpperBound.Trial.Momentum.MomentumDressing

/-!
# The uncorrected Pekar trial in the physical fiber form domain

The electron is the actual centered Pekar minimizer. All integrability
and translation-derivative hypotheses are discharged for its tensor
product with an arbitrary vector in the original number-half graph.
-/

noncomputable section

namespace Spatial

open MeasureTheory Filter Bosons Analysis

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The actual product of an ordinary electron derivative with a fiber vector. -/
def pekarElectronProductL1 (w : List (Fin 3)) :
    H →L[ℂ] Lp H 1 (volume : Measure Spatial.EuclideanSpace3) :=
  bochnerTensorL1 (pekarElectronWordL1 w)

theorem pekarElectronProductL1_ae (w : List (Fin 3)) (Γ : H) :
    pekarElectronProductL1 w Γ =ᵐ[volume] fun x =>
      coordinateWordDerivative w pekarCenteredRepresentative x • Γ := by
  filter_upwards [bochnerTensorL1_ae (pekarElectronWordL1 w) Γ,
    pekarElectronWordL1_ae w] with x hp he
  change bochnerTensorL1 (pekarElectronWordL1 w) Γ x = _
  rw [hp, he]

theorem pekarElectronProductL1_translation_hasDerivAt
    (w : List (Fin 3)) (Γ : H) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => bochnerTranslationL1 (t • momentumAxis j)
      (pekarElectronProductL1 w Γ)) (pekarElectronProductL1 (j :: w) Γ) 0 :=
  bochnerTensorL1_translation_hasDerivAt _ _ _
    (pekarElectronWordL1_translation_hasDerivAt w j) Γ

theorem pekarElectronProductL1_number_inclusion
    (w : List (Fin 3)) (Γ : PhononNumberFormGraph) :
    electronNumberGraphInclusionL1 (pekarElectronProductL1 w Γ) =
      pekarElectronProductL1 w (numberDomainEmbedding (1 / 2) (by norm_num) Γ) :=
  bochnerTensorL1_map _ _ _

/-- The actual uncorrected fiber trial, in the unchanged Hamiltonian domain. -/
def pekarProductFiberFormInput (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (Γ : PhononNumberFormGraph) :
    (jointMomentumNumber b).domain :=
  fiberTrialFormInput b P (pekarCoherentDisplacement α P)
    (pekarElectronProductL1 [] Γ)
    (fun j => pekarElectronProductL1 [j]
      (numberDomainEmbedding (1 / 2) (by norm_num) Γ))
    (fun j => by
      rw [pekarElectronProductL1_number_inclusion]
      exact pekarElectronProductL1_translation_hasDerivAt [] _ j)

/-- The packaged domain vector is exactly the physical Bochner trial integral. -/
theorem pekarProductFiberFormInput_val (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (Γ : PhononNumberFormGraph) :
    (pekarProductFiberFormInput b α P Γ).val =
      fiberTrialProjection b P (pekarCoherentDisplacement α P)
        (fun x => pekarCenteredRepresentative x •
          numberDomainEmbedding (1 / 2) (by norm_num) Γ) := by
  change fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
    (electronNumberGraphInclusionL1 (pekarElectronProductL1 [] Γ)) = _
  rw [pekarElectronProductL1_number_inclusion, fiberTrialProjectionL1_apply]
  apply fiberTrialProjection_congr
  exact pekarElectronProductL1_ae [] _

end Spatial

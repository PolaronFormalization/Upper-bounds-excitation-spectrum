import ExcitationUpperBound.Trial.CenteredEnergyLimit
import ExcitationUpperBound.Energy.Correction.CorrectionFormInput

/-! The exact centered-energy limits for the two literal physical trial sections. -/

noncomputable section
set_option autoImplicit false

namespace Spatial

open MeasureTheory Filter Bosons Analysis Operators
open scoped Topology InnerProductSpace

variable {I J : Type*}

theorem pekarProductCenteredCutoffPairing_product_tendsto
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3)
    (Γ Δ : PhononNumberGraph) :
    let u := pekarProductFiberFormInput b α P (numberGraphFormInclusion Γ)
    let v := pekarProductFiberFormInput b α P (numberGraphFormInclusion Δ)
    Tendsto (fun n => pekarProductCenteredCutoffPairing b α P Γ v.val (positiveNatCutoff n))
      atTop (𝓝 (fiberHamiltonianForm b α hα P u v -
        ((pekarMassEnergy 1 + ‖P‖ ^ 2 / (2 * α ^ 4 * landauPekarMass) : ℝ) : ℂ) *
          ⟪u.val, v.val⟫_ℂ)) := by
  exact pekarProductCenteredCutoffPairing_tendsto b α hα P Γ
    (pekarElectronProductL1 [] (numberGraphFormInclusion Δ))
    (fun j => pekarElectronProductL1 [j]
      (numberDomainEmbedding (1 / 2) (by norm_num) (numberGraphFormInclusion Δ)))
    (fun j => by
      rw [pekarElectronProductL1_number_inclusion]
      exact pekarElectronProductL1_translation_hasDerivAt [] _ j)

theorem pekarProductCenteredCutoffPairing_correction_tendsto
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0 < R)
    (L : ℝ) (hL : 0 < L) (Γ Δ : PhononNumberGraph) :
    let u := pekarProductFiberFormInput b α P (numberGraphFormInclusion Γ)
    let v := pekarCorrectionFiberFormInput b bF α P R hR L hL Δ
    Tendsto (fun n => pekarProductCenteredCutoffPairing b α P Γ v.val (positiveNatCutoff n))
      atTop (𝓝 (fiberHamiltonianForm b α hα P u v -
        ((pekarMassEnergy 1 + ‖P‖ ^ 2 / (2 * α ^ 4 * landauPekarMass) : ℝ) : ℂ) *
          ⟪u.val, v.val⟫_ℂ)) := by
  exact pekarProductCenteredCutoffPairing_tendsto b α hα P Γ
    (compactElectronNumberSectionL1 (pekarCorrectionSobolevSection bF R hR L hL Δ) (2 * R))
    (compactElectronNumberDerivativeL1 (pekarCorrectionSobolevSection bF R hR L hL Δ) (2 * R))
    (compactElectronNumberSectionL1_translation_hasDerivAt (electronNumberGraphBasis bF)
      (pekarCorrectionSobolevSection bF R hR L hL Δ) (2 * R)
      (pekarCorrectionSobolevSection_support bF R hR L hL Δ))

end Spatial

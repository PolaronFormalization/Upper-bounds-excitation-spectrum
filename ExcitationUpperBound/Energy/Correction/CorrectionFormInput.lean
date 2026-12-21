import ExcitationUpperBound.Fock.NumberWeightedElectronField
import ExcitationUpperBound.Trial.Electron.ElectronMultiplierAmplification
import ExcitationUpperBound.Trial.Electron.ElectronNumberGraphAmplification
import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffResponse
import ExcitationUpperBound.Trial.Projection.CompactElectronFormInput
import ExcitationUpperBound.Energy.Product.ProductFormInput

/-!
# The actual reduced-inverse correction in the physical fiber form domain

The electron section is u_R R Φ(Π₁h_L,x)(ψ⊗Γ), with the original
centered Pekar minimizer, reduced inverse, spatial cutoff and physical
ultraviolet smearing. Its number and electron regularity are established
before applying the unchanged physical fiber projection.
-/

noncomputable section
set_option autoImplicit false

namespace Spatial

open MeasureTheory Bosons Analysis

variable {I J : Type*}

/-- The genuine centered Pekar reduced inverse with its established H¹ lift. -/
def pekarReducedElectronInverseSobolev : OnePhonon →L[ℂ] SobolevWeakSpace 1 :=
  pekarReducedInverseH1 pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae

/-- The negative physical cutoff smearing, with the unitary Fourier normalization. -/
def pekarInteractionCutoffSmearing (L : ℝ) (hL : 0 < L) : Spatial.Bosons.OneBoson :=
  physicalInverseNormCutoffSmearing (-dilationAmplitude (2 * Real.pi)) L hL

/-- The concrete field insertion, in the complete number-half graph over x. -/
def pekarCorrectionFieldSection (L : ℝ) (hL : 0 < L) :
    PhononNumberGraph →L[ℂ]
      Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) :=
  numberWeightedElectronField pekarComplexInternalProjection 0
    (pekarInteractionCutoffSmearing L hL)
    (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))

/-- The actual compact reduced-inverse correction, with number-weighted H¹ regularity. -/
def pekarCorrectionSobolevSection (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0 < R) (L : ℝ) (hL : 0 < L) :
    PhononNumberGraph →L[ℂ] ResidualElectronSobolevSpace PhononNumberFormGraph :=
  (electronSobolevAmplification (electronNumberGraphBasis bF)
    ((sobolevCutoffOperator 1 R hR).comp pekarReducedElectronInverseSobolev)).comp
      (pekarCorrectionFieldSection L hL)

theorem pekarCorrectionSobolevSection_support (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0 < R) (L : ℝ) (hL : 0 < L) (Γ : PhononNumberGraph) :
    ∀ᵐ x ∂volume, 2 * R < ‖x‖ →
      (pekarCorrectionSobolevSection bF R hR L hL Γ).val (SobolevMultiIndex.zero 1) x = 0 :=
  electronSobolevAmplification_cutoff_support (electronNumberGraphBasis bF) R hR
    pekarReducedElectronInverseSobolev (pekarCorrectionFieldSection L hL Γ)

/-- The correction's actual Bochner L¹ number-graph section. -/
def pekarCorrectionElectronL1 (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0 < R) (L : ℝ) (hL : 0 < L) (Γ : PhononNumberGraph) :
    IntegrableElectronNumberGraph :=
  compactElectronNumberSectionL1 (pekarCorrectionSobolevSection bF R hR L hL Γ) (2 * R)

/-- The correction's physical projection lies in the original joint form domain. -/
def pekarCorrectionFiberFormInput
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0 < R)
    (L : ℝ) (hL : 0 < L) (Γ : PhononNumberGraph) :
    (jointMomentumNumber b).domain :=
  compactElectronFiberFormInput b (electronNumberGraphBasis bF)
    P (pekarCoherentDisplacement α P)
    (pekarCorrectionSobolevSection bF R hR L hL Γ) (2 * R)
    (pekarCorrectionSobolevSection_support bF R hR L hL Γ)

theorem pekarCorrectionFiberFormInput_val
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0 < R)
    (L : ℝ) (hL : 0 < L) (Γ : PhononNumberGraph) :
    (pekarCorrectionFiberFormInput b bF α P R hR L hL Γ).val =
      fiberTrialProjection b P (pekarCoherentDisplacement α P) (fun x =>
        numberDomainEmbedding (1 / 2) (by norm_num)
          ((pekarCorrectionSobolevSection bF R hR L hL Γ).val
            (SobolevMultiIndex.zero 1) x)) :=
  compactElectronFiberFormInput_val b (electronNumberGraphBasis bF)
    P (pekarCoherentDisplacement α P)
    (pekarCorrectionSobolevSection bF R hR L hL Γ) (2 * R)
    (pekarCorrectionSobolevSection_support bF R hR L hL Γ)

/-- The full physical trial, including the negative α⁻¹ correction,
as a vector in the unchanged Hamiltonian's form domain. -/
def correctedPekarFiberFormInput
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0 < R)
    (L : ℝ) (hL : 0 < L) (Γ : PhononNumberGraph) :
    (jointMomentumNumber b).domain :=
  pekarProductFiberFormInput b α P (numberGraphFormInclusion Γ) -
    ((α⁻¹ : ℝ) : ℂ) • pekarCorrectionFiberFormInput b bF α P R hR L hL Γ

end Spatial

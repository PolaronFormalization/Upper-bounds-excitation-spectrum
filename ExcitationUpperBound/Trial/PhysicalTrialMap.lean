import ExcitationUpperBound.Energy.Correction.CorrectionIdentification
import ExcitationUpperBound.Variational.TrialEnergyExpansion

/-!
# The actual linear corrected trial map

The range lies in the original fiber Hamiltonian's common form domain.
The embedding into Fock space has precisely the Bochner trial formula.
The final lemmas expand the genuine Hamiltonian energy; no model energy
or Gram form is substituted for the physical one.
-/

noncomputable section
set_option autoImplicit false

namespace Spatial

open MeasureTheory Bosons Analysis

variable {I J : Type*}

private def electronNumberSobolevCoordinate (β : SobolevMultiIndex 1) :
    ResidualElectronSobolevSpace PhononNumberFormGraph →ₗ[ℂ]
      Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) where
  toFun G := G.val β
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The actual compact correction section as a linear map into Bochner L¹. -/
def pekarCorrectionElectronMap (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0 < R) (L : ℝ) (hL : 0 < L) :
    PhononNumberGraph →ₗ[ℂ] IntegrableElectronNumberGraph :=
  (ballL2ToL1 (2 * R + 1)).toLinearMap.comp
    ((electronNumberSobolevCoordinate (SobolevMultiIndex.zero 1)).comp
      (pekarCorrectionSobolevSection bF R hR L hL).toLinearMap)

@[simp] theorem pekarCorrectionElectronMap_apply
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0 < R) (L : ℝ) (hL : 0 < L) (Γ : PhononNumberGraph) :
    pekarCorrectionElectronMap bF R hR L hL Γ =
      pekarCorrectionElectronL1 bF R hR L hL Γ := rfl

/-- The full corrected electron section, with its physical minus sign. -/
def correctedPekarElectronMap (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α R : ℝ) (hR : 0 < R) (L : ℝ) (hL : 0 < L) :
    PhononNumberGraph →ₗ[ℂ] IntegrableElectronNumberGraph :=
  (pekarElectronProductL1 []).toLinearMap.comp numberGraphFormInclusion -
    ((α⁻¹ : ℝ) : ℂ) • pekarCorrectionElectronMap bF R hR L hL

/-- The corrected physical Bochner projection into the original Fock space. -/
def correctedPekarPhysicalTrial
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0 < R) (L : ℝ) (hL : 0 < L) :
    PhononNumberGraph →ₗ[ℂ] Spatial.Bosons.BosonicFockSpace :=
  (fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)).toLinearMap.comp
    (electronNumberGraphInclusionL1.toLinearMap.comp
      (correctedPekarElectronMap bF α R hR L hL))

theorem correctedPekarFiberFormInput_ambient
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0 < R)
    (L : ℝ) (hL : 0 < L) (Γ : PhononNumberGraph) :
    (correctedPekarFiberFormInput b bF α P R hR L hL Γ).val =
      correctedPekarPhysicalTrial b bF α P R hR L hL Γ := by
  change fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
      (electronNumberGraphInclusionL1 (pekarElectronProductL1 [] (numberGraphFormInclusion Γ))) -
    ((α⁻¹ : ℝ) : ℂ) • fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
      (electronNumberGraphInclusionL1 (pekarCorrectionElectronL1 bF R hR L hL Γ)) = _
  simp only [correctedPekarPhysicalTrial, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, correctedPekarElectronMap, LinearMap.sub_apply,
    LinearMap.smul_apply, pekarCorrectionElectronMap_apply, map_sub, map_smul]

/-- The linear trial map into the unchanged physical form domain. -/
def correctedPekarTrialMap
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0 < R) (L : ℝ) (hL : 0 < L) :
    PhononNumberGraph →ₗ[ℂ] (jointMomentumNumber b).domain where
  toFun := correctedPekarFiberFormInput b bF α P R hR L hL
  map_add' u v := by
    apply Subtype.ext
    change (correctedPekarFiberFormInput b bF α P R hR L hL (u + v)).val =
      (correctedPekarFiberFormInput b bF α P R hR L hL u).val +
        (correctedPekarFiberFormInput b bF α P R hR L hL v).val
    simp only [correctedPekarFiberFormInput_ambient, map_add]
  map_smul' c u := by
    apply Subtype.ext
    change (correctedPekarFiberFormInput b bF α P R hR L hL (c • u)).val =
      c • (correctedPekarFiberFormInput b bF α P R hR L hL u).val
    simp only [correctedPekarFiberFormInput_ambient, map_smul]

theorem correctedPekarTrialMap_ambient
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0 < R)
    (L : ℝ) (hL : 0 < L) (Γ : PhononNumberGraph) :
    (correctedPekarTrialMap b bF α P R hR L hL Γ).val =
      correctedPekarPhysicalTrial b bF α P R hR L hL Γ :=
  correctedPekarFiberFormInput_ambient b bF α P R hR L hL Γ

/-- Exact three-term expansion of the original singular Hamiltonian form. -/
theorem correctedPekarTrialMap_energy_expansion
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0 < R)
    (L : ℝ) (hL : 0 < L) (Γ : PhononNumberGraph) :
    SpatialVariational.energy (fiberHamiltonianForm b α hα P)
      (correctedPekarTrialMap b bF α P R hR L hL Γ) =
    SpatialVariational.energy (fiberHamiltonianForm b α hα P)
      (pekarProductFiberFormInput b α P (numberGraphFormInclusion Γ)) -
    2 * α⁻¹ * (fiberHamiltonianForm b α hα P
      (pekarProductFiberFormInput b α P (numberGraphFormInclusion Γ))
      (pekarCorrectionFiberFormInput b bF α P R hR L hL Γ)).re +
    α⁻¹ ^ 2 * SpatialVariational.energy (fiberHamiltonianForm b α hα P)
      (pekarCorrectionFiberFormInput b bF α P R hR L hL Γ) :=
  hermitianForm_energy_sub_real_smul (fiberHamiltonianForm b α hα P)
    (fiberHamiltonianForm_hermitian b α hα P) _ _ α⁻¹

end Spatial

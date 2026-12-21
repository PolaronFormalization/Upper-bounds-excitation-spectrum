import ExcitationUpperBound.Trial.VacuumFieldMatrixElements
import ExcitationUpperBound.Trial.Electron.ElectronWeylBounds
import StrongCoupling.Spatial.Fock.Amplification

/-! Exact translation-vacuum field contractions on the original Bochner
electron carrier. -/

noncomputable section
set_option maxHeartbeats 600000
namespace Spatial.Analysis
open MeasureTheory Bosons
open scoped InnerProductSpace ComplexConjugate
local notation "emb" => numberDomainEmbedding (1/2) (by norm_num)

theorem weylUnitary_symm_eq_negative (f : Spatial.Bosons.OneBoson) :
    (Spatial.Bosons.weylUnitary f).symm=Spatial.Bosons.weylUnitary (-f) := by
  apply LinearIsometryEquiv.ext
  intro u
  exact Spatial.Bosons.weylUnitary_symm f u

theorem electronUnitaryPairing_symm_conj
    (W : Spatial.Bosons.BosonicFockSpace ≃ₗᵢ[ℂ] Spatial.Bosons.BosonicFockSpace) (U V : Spatial.Bosons.ElectronPhononSpace) :
    conj (electronUnitaryPairing W U V)=electronUnitaryPairing W.symm V U := by
  rw [electronUnitaryPairing_integral,electronUnitaryPairing_integral,←integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    dsimp only
    rw [inner_conj_symm]
    have h:=W.inner_map_map (V x) (W.symm (U x))
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact h)

theorem tensorEmbedding_number_ambient (q : OnePhonon) (u : PhononNumberFormGraph) :
    (emb).compLpL 2 volume (tensorEmbedding volume q u)=tensorEmbedding volume q (emb u) :=
  amplify_tensor volume emb q u

theorem tensorEmbedding_vacuum_ae (q f : OnePhonon) (u : PhononNumberFormGraph)
    (hu : ordinaryAnnihilationHalfMap f u=0) :
    ∀ᵐ x ∂volume,ordinaryAnnihilationHalfMap f (tensorEmbedding volume q u x)=0 := by
  filter_upwards [tensorEmbedding_ae volume q u] with x hx
  rw [hx,map_smul,hu,smul_zero]

theorem electronVacuumField_left_pairing (f w q : OnePhonon)
    (u : PhononNumberFormGraph)
    (V : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hu : ordinaryAnnihilationHalfMap f u=0)
    (hV : ∀ᵐ x ∂volume,ordinaryAnnihilationHalfMap f (V x)=0) :
    electronUnitaryPairing (Spatial.Bosons.weylUnitary w)
      (tensorEmbedding volume q (ordinaryFieldHalfMap f u)) ((emb).compLpL 2 volume V)=
      ⟪f,w⟫_ℂ*electronUnitaryPairing (Spatial.Bosons.weylUnitary w)
        (tensorEmbedding volume q (emb u)) ((emb).compLpL 2 volume V) := by
  rw [electronUnitaryPairing_integral,electronUnitaryPairing_integral,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [tensorEmbedding_ae volume q (ordinaryFieldHalfMap f u),
    tensorEmbedding_ae volume q (emb u),(emb).coeFn_compLpL V,hV]
    with x hf he hv hV
  rw [hf,he,hv,inner_smul_left,inner_smul_left,
    vacuumDirection_field_left_weyl_pairing f w u (V x) hu hV]
  ring

end Spatial.Analysis

namespace Spatial
open MeasureTheory Bosons Analysis
open scoped InnerProductSpace ComplexConjugate
local notation "emb" => numberDomainEmbedding (1/2) (by norm_num)

/-- Gaussian replacement for the inverse Weyl displacement. This is the
orientation produced by reversing the physical mixed kernel. -/
theorem pekarElectronInverseWeyl_local_gaussian_error
    (U V : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    {α : ℝ} (hα : 0<α) (P y : Spatial.EuclideanSpace3)
    (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α)
    (hy : ‖y‖≤pekarTranslationVacuumRadius)
    (hU : ∀ᵐ x ∂volume,ordinaryAnnihilationHalfMap
      ((α:ℂ) • pekarComplexTranslationProjection (pekarRelativeField α P y)) (U x)=0)
    (hV : ∀ᵐ x ∂volume,ordinaryAnnihilationHalfMap
      ((α:ℂ) • pekarComplexTranslationProjection (pekarRelativeField α P y)) (V x)=0) :
    ‖electronUnitaryPairing (Spatial.Bosons.weylUnitary (-((α:ℂ) • pekarRelativeField α P y)))
        ((emb).compLpL 2 volume V) ((emb).compLpL 2 volume U)-
      (Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2):ℂ)*
        ⟪(emb).compLpL 2 volume V,(emb).compLpL 2 volume U⟫_ℂ‖≤
      pekarLocalWeylErrorPolynomial α y*
        Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)*
          ‖(emb).compLpL 2 volume U‖*‖V‖ := by
  have h:=pekarElectronWeyl_local_gaussian_error U V hα P y hP hy hU hV
  dsimp only at h
  have he : electronUnitaryPairing (Spatial.Bosons.weylUnitary (-((α:ℂ) • pekarRelativeField α P y)))
      ((emb).compLpL 2 volume V) ((emb).compLpL 2 volume U)-
      (Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2):ℂ)*
        ⟪(emb).compLpL 2 volume V,(emb).compLpL 2 volume U⟫_ℂ=
    conj (electronUnitaryPairing (Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y))
      ((emb).compLpL 2 volume U) ((emb).compLpL 2 volume V)-
      (Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2):ℂ)*
        ⟪(emb).compLpL 2 volume U,(emb).compLpL 2 volume V⟫_ℂ) := by
    rw [map_sub,map_mul,Complex.conj_ofReal,electronUnitaryPairing_symm_conj,
      weylUnitary_symm_eq_negative,inner_conj_symm]
  rw [he,Complex.norm_conj]
  exact h

end Spatial

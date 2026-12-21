import ExcitationUpperBound.Trial.Electron.ElectronPairingBounds
import ExcitationUpperBound.Trial.Translation.TranslationDirectionGaussian
import ExcitationUpperBound.Trial.Gram.LeadingGramEnvelope
import ExcitationUpperBound.Trial.WeylGaussianDamping

/-! Local and global physical Gaussian bounds after the actual electron
integration. The residual vectors remain arbitrary original Bochner sections. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
open Bosons

theorem electronTranslationL2_map {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K) (y : Spatial.EuclideanSpace3)
    (F : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    A.compLpL 2 volume (electronTranslationL2 y F)=
      electronTranslationL2 y (A.compLpL 2 volume F) := by
  apply Lp.ext
  have hp := (measurePreserving_add_right (volume : Measure Spatial.EuclideanSpace3) y).quasiMeasurePreserving
  filter_upwards [A.coeFn_compLpL (electronTranslationL2 y F),electronTranslationL2_ae y F,
    electronTranslationL2_ae y (A.compLpL 2 volume F),hp.ae (A.coeFn_compLpL F)]
    with x hm ht he ha
  rw [hm,ht,he,ha]

def electronUnitaryPairing (W : Spatial.Bosons.BosonicFockSpace ≃ₗᵢ[ℂ] Spatial.Bosons.BosonicFockSpace)
    (U V : Spatial.Bosons.ElectronPhononSpace) : ℂ :=
  ⟪U,W.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume V⟫_ℂ

theorem electronUnitaryPairing_integral
    (W : Spatial.Bosons.BosonicFockSpace ≃ₗᵢ[ℂ] Spatial.Bosons.BosonicFockSpace) (U V : Spatial.Bosons.ElectronPhononSpace) :
    electronUnitaryPairing W U V=∫ x,⟪U x,W (V x)⟫_ℂ := by
  rw [electronUnitaryPairing,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [W.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL V]
    with x hx
  rw [hx]
  rfl

theorem electronUnitaryPairing_integrable
    (W : Spatial.Bosons.BosonicFockSpace ≃ₗᵢ[ℂ] Spatial.Bosons.BosonicFockSpace) (U V : Spatial.Bosons.ElectronPhononSpace) :
    Integrable (fun x => ⟪U x,W (V x)⟫_ℂ) := by
  apply (L2.integrable_inner (𝕜 := ℂ) U
    (W.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume V)).congr
  filter_upwards [W.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL V]
    with x hx
  rw [hx]
  rfl

end Spatial.Analysis
namespace Spatial
open Analysis Bosons

theorem pekarElectronWeyl_local_gaussian_error
    (U V : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    {α : ℝ} (hα : 0<α) (P y : Spatial.EuclideanSpace3)
    (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α) (hy : ‖y‖≤pekarTranslationVacuumRadius)
    (hU : ∀ᵐ x ∂volume,ordinaryAnnihilationHalfMap
      ((α:ℂ) • pekarComplexTranslationProjection (pekarRelativeField α P y)) (U x)=0)
    (hV : ∀ᵐ x ∂volume,ordinaryAnnihilationHalfMap
      ((α:ℂ) • pekarComplexTranslationProjection (pekarRelativeField α P y)) (V x)=0) :
    let E := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
    ‖electronUnitaryPairing (Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)) (E U) (E V)-
      (Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2):ℂ)*⟪E U,E V⟫_ℂ‖≤
      pekarLocalWeylErrorPolynomial α y *
        Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)*‖E U‖*‖V‖ := by
  dsimp only
  let E := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2
    (volume : Measure Spatial.EuclideanSpace3)
  let W := Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)
  let G : ℂ := (Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2):ℂ)
  have he : electronUnitaryPairing W (E U) (E V)-G*⟪E U,E V⟫_ℂ=
      ∫ x,(⟪E U x,W (E V x)⟫_ℂ-G*⟪E U x,E V x⟫_ℂ) := by
    rw [electronUnitaryPairing_integral,L2.inner_def,integral_sub
      (electronUnitaryPairing_integrable W (E U) (E V))
      ((L2.integrable_inner (𝕜 := ℂ) (E U) (E V)).const_mul G),integral_const_mul]
  change ‖electronUnitaryPairing W (E U) (E V)-G*⟪E U,E V⟫_ℂ‖≤_
  rw [he]
  apply electron_pairing_integral_bound (E U) V _
    (mul_nonneg (pekarLocalWeylErrorPolynomial_nonneg hα.le y) (Real.exp_pos _).le)
  filter_upwards [hU,hV,(numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U,
    (numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL V] with x hU hV heU heV
  change E U x=_ at heU
  change E V x=_ at heV
  rw [heU,heV]
  exact pekarRelativeWeyl_translation_direction_gaussian_error (U x) (V x) hα P y hP hy hU hV

/-- Global Gaussian localization on actual electron L², uniform in the
additional phonon translation and in the two electron sections. -/
theorem pekarElectronWeyl_damping_bound {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr : |r|<1) :
    ∃ c : ℝ,0<c ∧ ∀ (α : ℝ) (P y z : Spatial.EuclideanSpace3)
      (U V : Spatial.Bosons.ElectronPhononSpace),
      ‖electronUnitaryPairing
        ((Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)).trans (fockTranslation b z))
        ((numberDamping r hr.le).compLpL 2 volume U)
        ((numberDamping r hr.le).compLpL 2 volume V)‖≤
        Real.exp (-c*α^2*min (‖y‖^2) 1)*‖U‖*‖V‖ := by
  obtain ⟨c,hc,h⟩ := pekarRelativeWeyl_translated_gaussian_bound b r hr
  refine ⟨c,hc,fun α P y z U V => ?_⟩
  rw [electronUnitaryPairing_integral]
  apply electron_pairing_integral_bound U V _ (Real.exp_pos _).le
  filter_upwards [(numberDamping r hr.le).coeFn_compLpL U,
    (numberDamping r hr.le).coeFn_compLpL V] with x hU hV
  rw [hU,hV]
  exact h α P y z (U x) (V x)

end Spatial

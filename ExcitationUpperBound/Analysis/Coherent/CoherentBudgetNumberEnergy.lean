import ExcitationUpperBound.Analysis.Coherent.CoherentPhysicalOrderingMoments
import StrongCoupling.Spatial.Occupation.FiniteModeQuadraticForm
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFieldDomainsClosure

/-! Exact original number energy under localization and the coherent frame.
These identities supply the retained complement in the physical energy budget. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- The L² graph norm is the ORIGINAL ambient mass plus ORIGINAL number energy. -/
theorem electronNumberGraph_norm_energy
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖U‖^2 = ‖(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U‖^2 +
      ‖numberHalfMap.compLpL 2 volume U‖^2 := by
  rw [l2_norm_sq (𝕜 := ℂ),l2_norm_sq (𝕜 := ℂ),l2_norm_sq (𝕜 := ℂ)]
  have he : (fun x : Spatial.EuclideanSpace3 => ‖U x‖^2) =ᵐ[volume]
      (fun x => ‖((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) x‖^2 +
        ‖(numberHalfMap.compLpL 2 volume U) x‖^2) := by
    filter_upwards [(numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U,
      numberHalfMap.coeFn_compLpL U] with x hx hn
    rw [hx,hn]
    exact phononNumberFormGraph_norm_energy (U x)
  rw [integral_congr_ae he,integral_add]
  · exact (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
  · exact (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)

/-- Both graph and ambient frame unitaries preserve the same number energy;
no replacement operator or assumed covariance on an enlarged domain. -/
theorem inverseFrameLocalizedElectronNumberGraph_number_energy {d : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L : ℝ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (y : Spatial.EuclideanSpace3) :
    ‖numberHalfMap.compLpL 2 volume (inverseFrameLocalizedElectronNumberGraph b L U y)‖^2 =
      ‖numberHalfMap.compLpL 2 volume (localizedElectronNumberGraph L U y)‖^2 := by
  have hg := electronNumberGraph_norm_energy (inverseFrameLocalizedElectronNumberGraph b L U y)
  have hl := electronNumberGraph_norm_energy (localizedElectronNumberGraph L U y)
  rw [inverseFrameLocalizedElectronNumberGraph_norm] at hg
  rw [inverseFrameLocalizedElectronNumberGraph_embedding] at hg
  have hm : ‖inverseFrameLocalizedElectronState b L
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) y‖ =
      ‖(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume (localizedElectronNumberGraph L U y)‖ := by
    rw [localizedElectronNumberGraph_embedding]
    exact electron_compLp_unitary_norm (secondQuantization b (oneBosonModulation y)).symm _
  rw [hm] at hg
  linarith

/-- Scalar electron localization commutes with the original unscaled Nhalf. -/
theorem localizedElectronNumberGraph_numberHalf
    (L : ℝ) (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (y : Spatial.EuclideanSpace3) :
    numberHalfMap.compLpL 2 volume (localizedElectronNumberGraph L U y) =
      electronLocalization L y (numberHalfMap.compLpL 2 volume U) := by
  apply Lp.ext
  filter_upwards [numberHalfMap.coeFn_compLpL (localizedElectronNumberGraph L U y),
    localizedElectronNumberGraph_ae L U y,
    electronLocalization_ae L y (numberHalfMap.compLpL 2 volume U),
    numberHalfMap.coeFn_compLpL U] with x ho hl he hu
  rw [ho,hl,map_smul,he,hu]

theorem inverseFrameLocalizedElectronNumberGraph_number_resolution {d : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L : ℝ) (hL : 0 < L)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      ‖numberHalfMap.compLpL 2 volume (inverseFrameLocalizedElectronNumberGraph b L U y)‖^2) ∧
    (∫ y : Spatial.EuclideanSpace3,
      ‖numberHalfMap.compLpL 2 volume (inverseFrameLocalizedElectronNumberGraph b L U y)‖^2) =
      ‖numberHalfMap.compLpL 2 volume U‖^2 := by
  have hm := electronLocalization_mass_resolution L hL (numberHalfMap.compLpL 2 volume U)
  simpa only [inverseFrameLocalizedElectronNumberGraph_number_energy,
    localizedElectronNumberGraph_numberHalf] using hm

/-- Identify the graph representative with the ORIGINAL physical number action
by uniqueness of the existing closed operator graph. -/
theorem electronNumberGraph_numberHalf_physical
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (u : (Spatial.Bosons.physicalNumberPower (1/2 : ℝ)).domain)
    (hu : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U = u.val) :
    numberHalfMap.compLpL 2 volume U = Spatial.Bosons.physicalNumberPower (1/2) u := by
  have he : numberGraphIncludeL2 (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector
      (1/2) (by norm_num) U = u.val := by
    calc
      _ = (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U := by
        apply Lp.ext
        filter_upwards [(numberDomainInclusion Spatial.Bosons.Sector (1/2) (by norm_num)).coeFn_compLpL U,
          (numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U] with x hi he
        change (numberDomainInclusion Spatial.Bosons.Sector (1/2) (by norm_num)).compLpL 2 volume U x = _
        rw [hi,he,numberDomainInclusion_apply,numberDomainEmbedding_apply]
        rfl
      _ = _ := hu
  have hg := numberGraphInclude_numberHalf_graph U
  rw [he] at hg
  exact ((Spatial.Bosons.physicalNumberPower (1/2)).mem_graph_snd_inj
    ((Spatial.Bosons.physicalNumberPower (1/2)).mem_graph u) hg rfl).symm

end Spatial.Analysis

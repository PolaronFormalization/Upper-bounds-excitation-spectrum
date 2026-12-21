import ExcitationUpperBound.Analysis.ResponseKernelCutoffBounds
import ExcitationUpperBound.Analysis.SharpFourierCutoff
import ExcitationUpperBound.Pekar.Hessian.ResponseFactor

/-!
# Quantitative columns of the actual Pekar response factor

The scalar kernel estimates are identified here with the original
operators, then transferred to 2 sqrt(R) psi I₁ by the proved energy
domination. The ultraviolet constant is uniform in the orthonormal family.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace ContDiff
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3
local notation "μ₂" => Measure.prod (volume : Measure Spatial.EuclideanSpace3)
  (volume : Measure Spatial.EuclideanSpace3)

def responseUltravioletKernelClass (ψ : Spatial.OnePhonon) (L : ℝ) : Lp ℂ 2 μ₂ :=
  kernelInputMultiplierClass (momentumOutsideIndicator L)
    (momentumOutsideIndicator_measurable L) (momentumOutsideIndicator_norm_le L)
    (hessianMomentumKernelClass ψ)

def responseMomentumCutoffKernelClass (ψ : Spatial.OnePhonon) (L : ℝ) : Lp ℂ 2 μ₂ :=
  kernelInputMultiplierClass (momentumModulusCutoffFunction L)
    (momentumModulusCutoffFunction_measurable L) (momentumModulusCutoffFunction_norm_le L)
    (hessianMomentumKernelClass ψ)

theorem responseUltravioletKernelClass_ae (ψ : Spatial.OnePhonon) (L : ℝ) :
    responseUltravioletKernelClass ψ L =ᵐ[μ₂] responseUltravioletKernel ψ L := by
  filter_upwards [kernelInputMultiplierClass_ae (momentumOutsideIndicator L)
    (momentumOutsideIndicator_measurable L) (momentumOutsideIndicator_norm_le L)
    (hessianMomentumKernelClass ψ), hessianMomentumKernelClass_ae ψ] with z hz hK
  change responseUltravioletKernelClass ψ L z = _ at hz
  rw [hz, hK]
  by_cases h : L < ‖z.2‖ <;>
    simp [momentumOutsideIndicator, responseUltravioletKernel, h]

theorem responseMomentumCutoffKernelClass_ae (ψ : Spatial.OnePhonon) (L : ℝ) :
    responseMomentumCutoffKernelClass ψ L =ᵐ[μ₂] responseMomentumCutoffKernel ψ L := by
  filter_upwards [kernelInputMultiplierClass_ae (momentumModulusCutoffFunction L)
    (momentumModulusCutoffFunction_measurable L) (momentumModulusCutoffFunction_norm_le L)
    (hessianMomentumKernelClass ψ), hessianMomentumKernelClass_ae ψ] with z hz hK
  change responseMomentumCutoffKernelClass ψ L z = _ at hz
  rw [hz, hK]
  by_cases h : ‖z.2‖ ≤ L <;>
    simp [momentumModulusCutoffFunction, responseMomentumCutoffKernel, h]

theorem responseUltravioletKernelClass_norm_sq (ψ : Spatial.OnePhonon) (L : ℝ) :
    ‖responseUltravioletKernelClass ψ L‖ ^ 2 =
      ∫ z : E × E, ‖responseUltravioletKernel ψ L z‖ ^ 2 ∂μ₂ := by
  rw [l2_norm_sq (𝕜 := ℂ)]
  exact integral_congr_ae ((responseUltravioletKernelClass_ae ψ L).fun_comp
    (fun z : ℂ => ‖z‖ ^ 2))

theorem responseMomentumCutoffKernelClass_norm_sq (ψ : Spatial.OnePhonon) (L : ℝ) :
    ‖responseMomentumCutoffKernelClass ψ L‖ ^ 2 =
      ∫ z : E × E, ‖responseMomentumCutoffKernel ψ L z‖ ^ 2 ∂μ₂ := by
  rw [l2_norm_sq (𝕜 := ℂ)]
  exact integral_congr_ae ((responseMomentumCutoffKernelClass_ae ψ L).fun_comp
    (fun z : ℂ => ‖z‖ ^ 2))

theorem responseUltravioletKernelClass_norm_sq_bound
    (ψ : Spatial.OnePhonon)
    (hψ : Integrable (electronFourierSobolevDensity ψ) volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      ‖responseUltravioletKernelClass ψ L‖ ^ 2 ≤ C / L := by
  obtain ⟨C, hC, h⟩ := responseUltravioletKernel_integrable_sq_bound ψ hψ
  exact ⟨C, hC, fun L hL => (responseUltravioletKernelClass_norm_sq ψ L).trans_le (h L hL).2⟩

theorem responseMomentumCutoffKernelClass_norm_sq_bound
    (ψ : Spatial.OnePhonon)
    (hψ : Integrable (electronFourierSobolevDensity ψ) volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      ‖responseMomentumCutoffKernelClass ψ L‖ ^ 2 ≤ C * L := by
  obtain ⟨C, hC, h⟩ := responseMomentumCutoffKernel_integrable_sq_bound ψ hψ
  exact ⟨C, hC, fun L hL => (responseMomentumCutoffKernelClass_norm_sq ψ L).trans_le (h L hL).2⟩

theorem hessianSpatialFactor_sub_cutoff_norm (ψ : E → ℂ)
    (h1 : Integrable ψ volume) (h2 : MemLp ψ 2 volume) (h3 : MemLp ψ 3 volume)
    (L : ℝ) (f : Spatial.OnePhonon) :
    ‖hessianSpatialFactor ψ h3 (f - sharpFourierCutoff L f)‖ =
      ‖kernelSectionOperator (responseUltravioletKernelClass (h2.toLp ψ) L)
        (physicalFourierUnitary (H := ℂ) f)‖ := by
  rw [← (physicalFourierUnitary (H := ℂ)).norm_map
    (hessianSpatialFactor ψ h3 (f - sharpFourierCutoff L f)),
    physicalFourier_hessianSpatialFactor_eq_kernel ψ h1 h2 h3,
    physicalFourier_sub_sharpFourierCutoff]
  exact congrArg norm (kernelSectionOperator_comp_multiplier
    (momentumOutsideIndicator L) (momentumOutsideIndicator_measurable L)
    (momentumOutsideIndicator_norm_le L) (hessianMomentumKernelClass (h2.toLp ψ))
    (physicalFourierUnitary (H := ℂ) f)).symm

theorem hessianSpatialFactor_momentum_cutoff_norm (ψ : E → ℂ)
    (h1 : Integrable ψ volume) (h2 : MemLp ψ 2 volume) (h3 : MemLp ψ 3 volume)
    (L : ℝ) (f : Spatial.OnePhonon) :
    ‖hessianSpatialFactor ψ h3 (sharpFourierMomentumModulus L f)‖ =
      ‖kernelSectionOperator (responseMomentumCutoffKernelClass (h2.toLp ψ) L)
        (physicalFourierUnitary (H := ℂ) f)‖ := by
  rw [← (physicalFourierUnitary (H := ℂ)).norm_map
    (hessianSpatialFactor ψ h3 (sharpFourierMomentumModulus L f)),
    physicalFourier_hessianSpatialFactor_eq_kernel ψ h1 h2 h3,
    physicalFourier_sharpFourierMomentumModulus]
  exact congrArg norm (kernelSectionOperator_comp_multiplier
    (momentumModulusCutoffFunction L) (momentumModulusCutoffFunction_measurable L)
    (momentumModulusCutoffFunction_norm_le L) (hessianMomentumKernelClass (h2.toLp ψ))
    (physicalFourierUnitary (H := ℂ) f)).symm

theorem hessianSpatialFactor_ultraviolet_columns (ψ : E → ℂ)
    (h1 : Integrable ψ volume) (h2 : MemLp ψ 2 volume) (h3 : MemLp ψ 3 volume)
    (hψ : Integrable (electronFourierSobolevDensity (h2.toLp ψ)) volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      ∀ e : ℕ → Spatial.OnePhonon, Orthonormal ℂ e →
        Summable (fun j => ‖hessianSpatialFactor ψ h3 (e j - sharpFourierCutoff L (e j))‖ ^ 2) ∧
        (∑' j, ‖hessianSpatialFactor ψ h3 (e j - sharpFourierCutoff L (e j))‖ ^ 2) ≤ C / L := by
  obtain ⟨C, hC, h⟩ := responseUltravioletKernelClass_norm_sq_bound (h2.toLp ψ) hψ
  refine ⟨C, hC, fun L hL e he => ?_⟩
  simp_rw [hessianSpatialFactor_sub_cutoff_norm ψ h1 h2 h3]
  exact ⟨kernelSectionOperator_column_summable _ _
      (he.comp_linearIsometryEquiv (physicalFourierUnitary (H := ℂ))),
    (kernelSectionOperator_column_tsum_le _ _
      (he.comp_linearIsometryEquiv (physicalFourierUnitary (H := ℂ)))).trans (h L hL)⟩

theorem hessianSpatialFactor_momentum_cutoff_columns (ψ : E → ℂ)
    (h1 : Integrable ψ volume) (h2 : MemLp ψ 2 volume) (h3 : MemLp ψ 3 volume)
    (hψ : Integrable (electronFourierSobolevDensity (h2.toLp ψ)) volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      ∀ e : ℕ → Spatial.OnePhonon, Orthonormal ℂ e →
        Summable (fun j => ‖hessianSpatialFactor ψ h3 (sharpFourierMomentumModulus L (e j))‖ ^ 2) ∧
        (∑' j, ‖hessianSpatialFactor ψ h3 (sharpFourierMomentumModulus L (e j))‖ ^ 2) ≤ C * L := by
  obtain ⟨C, hC, h⟩ := responseMomentumCutoffKernelClass_norm_sq_bound (h2.toLp ψ) hψ
  refine ⟨C, hC, fun L hL e he => ?_⟩
  simp_rw [hessianSpatialFactor_momentum_cutoff_norm ψ h1 h2 h3]
  exact ⟨kernelSectionOperator_column_summable _ _
      (he.comp_linearIsometryEquiv (physicalFourierUnitary (H := ℂ))),
    (kernelSectionOperator_column_tsum_le _ _
      (he.comp_linearIsometryEquiv (physicalFourierUnitary (H := ℂ)))).trans (h L hL)⟩

section Response
variable (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (ψ : E → ℂ) (h1 : Integrable ψ volume)
    (h2 : MemLp ψ 2 volume) (h3 : MemLp ψ 3 volume)
    (hψ : Integrable (electronFourierSobolevDensity (h2.toLp ψ)) volume)

include h1 h2 hψ

/-- The actual response factor has the quantitative ultraviolet squared-column tail. -/
theorem pekarResponseFactor_ultraviolet_columns :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      ∀ e : ℕ → Spatial.OnePhonon, Orthonormal ℂ e →
        Summable (fun j => ‖pekarResponseFactor u hmass henergy r hr hpos hu ψ h3
          (e j - sharpFourierCutoff L (e j))‖ ^ 2) ∧
        (∑' j, ‖pekarResponseFactor u hmass henergy r hr hpos hu ψ h3
          (e j - sharpFourierCutoff L (e j))‖ ^ 2) ≤ C / L := by
  obtain ⟨c, hc, hdom⟩ := exists_hessianElectronResponse_energy_domination
    u hmass henergy r hr hpos hu
  obtain ⟨C, hC, hB⟩ := hessianSpatialFactor_ultraviolet_columns ψ h1 h2 h3 hψ
  refine ⟨(4 / c) * C, by positivity, fun L hL e he => ?_⟩
  have hbs := (hB L hL e he).1.mul_left (4 / c)
  have hle (j : ℕ) :
      ‖pekarResponseFactor u hmass henergy r hr hpos hu ψ h3
        (e j - sharpFourierCutoff L (e j))‖ ^ 2 ≤
      (4 / c) * ‖hessianSpatialFactor ψ h3 (e j - sharpFourierCutoff L (e j))‖ ^ 2 := by
    rw [pekarResponseFactor_norm_sq_eq_energy]
    exact hdom ψ h3 _
  have hs := Summable.of_nonneg_of_le (fun j => sq_nonneg _) hle hbs
  refine ⟨hs, (hs.tsum_le_tsum hle hbs).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (hB L hL e he).2 (by positivity)).trans_eq (by ring)

/-- The actual response factor has O(L) momentum-weighted squared columns. -/
theorem pekarResponseFactor_momentum_cutoff_columns :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      ∀ e : ℕ → Spatial.OnePhonon, Orthonormal ℂ e →
        Summable (fun j => ‖pekarResponseFactor u hmass henergy r hr hpos hu ψ h3
          (sharpFourierMomentumModulus L (e j))‖ ^ 2) ∧
        (∑' j, ‖pekarResponseFactor u hmass henergy r hr hpos hu ψ h3
          (sharpFourierMomentumModulus L (e j))‖ ^ 2) ≤ C * L := by
  obtain ⟨c, hc, hdom⟩ := exists_hessianElectronResponse_energy_domination
    u hmass henergy r hr hpos hu
  obtain ⟨C, hC, hB⟩ := hessianSpatialFactor_momentum_cutoff_columns ψ h1 h2 h3 hψ
  refine ⟨(4 / c) * C, by positivity, fun L hL e he => ?_⟩
  have hbs := (hB L hL e he).1.mul_left (4 / c)
  have hle (j : ℕ) :
      ‖pekarResponseFactor u hmass henergy r hr hpos hu ψ h3
        (sharpFourierMomentumModulus L (e j))‖ ^ 2 ≤
      (4 / c) * ‖hessianSpatialFactor ψ h3 (sharpFourierMomentumModulus L (e j))‖ ^ 2 := by
    rw [pekarResponseFactor_norm_sq_eq_energy]
    exact hdom ψ h3 _
  have hs := Summable.of_nonneg_of_le (fun j => sq_nonneg _) hle hbs
  refine ⟨hs, (hs.tsum_le_tsum hle hbs).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (hB L hL e he).2 (by positivity)).trans_eq (by ring)

end Response
end Spatial.Analysis

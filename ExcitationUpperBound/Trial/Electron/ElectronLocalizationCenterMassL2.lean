import ExcitationUpperBound.Trial.Electron.ElectronLocalizationKineticCenterLimit
import StrongCoupling.Spatial.Fourier.DistinguishedCoordinate

/-! The original electron localization, as an L² function of centers with
values in ElectronPhononSpace. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

private def centerMassJointValue (L : ℝ) (w : Spatial.Bosons.ElectronPhononSpace)
    (p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) :
    Spatial.Bosons.BosonicFockSpace :=
  (electronLocalizationCoefficient L p.1 p.2 : ℂ) • w p.2

private lemma centerMassJointValue_memLp (L : ℝ) (hL : 0 < L)
    (w : Spatial.Bosons.ElectronPhononSpace) :
    MemLp (centerMassJointValue L w) 2
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  have hc : StronglyMeasurable (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      (electronLocalizationCoefficient L p.1 p.2 : ℂ)) :=
    (Complex.continuous_ofReal.comp (electronLocalizationCoefficient_continuous L)).stronglyMeasurable
  have hw : StronglyMeasurable (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 => w p.2) :=
    (Lp.stronglyMeasurable w).comp_measurable measurable_snd
  have hsm : AEStronglyMeasurable (centerMassJointValue L w)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := (hc.smul hw).aestronglyMeasurable
  have hi : Integrable (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      ‖centerMassJointValue L w p‖ ^ 2)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
    convert electronLocalization_mass_integrable L hL w using 1
    funext p
    simp only [centerMassJointValue, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
  exact (memLp_two_iff_integrable_sq_norm hsm).mpr hi

/-- The actual original-space localized vector as a center-indexed L² class. -/
def electronLocalizationCenterMass (L : ℝ) (hL : 0 < L)
    (w : Spatial.Bosons.ElectronPhononSpace) :
    Lp Spatial.Bosons.ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (Spatial.Bosons.productUnitary
    (E := Spatial.Bosons.BosonicFockSpace)
    (volume : Measure Spatial.EuclideanSpace3)
    (volume : Measure Spatial.EuclideanSpace3)).symm
      ((centerMassJointValue_memLp L hL w).toLp (centerMassJointValue L w))

/-- The center-L² class has precisely the existing localization CLM as its
a.e. fiber. -/
theorem electronLocalizationCenterMass_ae (L : ℝ) (hL : 0 < L)
    (w : Spatial.Bosons.ElectronPhononSpace) :
    ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      electronLocalizationCenterMass L hL w y = electronLocalization L y w := by
  let d := electronLocalizationCenterMass L hL w
  have hsec := Spatial.Bosons.productUnitary_sections
    (E := Spatial.Bosons.BosonicFockSpace)
    (volume : Measure Spatial.EuclideanSpace3)
    (volume : Measure Spatial.EuclideanSpace3) d
  have hjoint := (centerMassJointValue_memLp L hL w).coeFn_toLp
  have hsections := Measure.ae_ae_of_ae_prod hjoint
  filter_upwards [hsec, hsections] with y hy hky
  have hp : Spatial.Bosons.productUnitary
      (E := Spatial.Bosons.BosonicFockSpace)
      (volume : Measure Spatial.EuclideanSpace3)
      (volume : Measure Spatial.EuclideanSpace3) d =
      (centerMassJointValue_memLp L hL w).toLp (centerMassJointValue L w) := by
    exact LinearIsometryEquiv.apply_symm_apply _ _
  apply Lp.ext
  filter_upwards [hy, hky, electronLocalization_ae L y w] with x h₁ h₂ h₃
  rw [hp] at h₁
  exact h₁.symm.trans (h₂.trans h₃.symm)

/-- Original mass resolution makes the center map an isometry in norm. -/
theorem electronLocalizationCenterMass_norm_sq (L : ℝ) (hL : 0 < L)
    (w : Spatial.Bosons.ElectronPhononSpace) :
    ‖electronLocalizationCenterMass L hL w‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [l2_norm_sq (𝕜 := ℂ)]
  have heq := electronLocalizationCenterMass_ae L hL w
  rw [integral_congr_ae (heq.mono (fun y hy => congrArg (fun t : Spatial.Bosons.ElectronPhononSpace => ‖t‖ ^ 2) hy))]
  exact (electronLocalization_mass_resolution L hL w).2

/-- Localization is linear as an L² function of centers. -/
theorem electronLocalizationCenterMass_sub (L : ℝ) (hL : 0 < L)
    (u v : Spatial.Bosons.ElectronPhononSpace) :
    electronLocalizationCenterMass L hL (u-v) =
      electronLocalizationCenterMass L hL u - electronLocalizationCenterMass L hL v := by
  apply Lp.ext
  filter_upwards [electronLocalizationCenterMass_ae L hL (u-v),
    electronLocalizationCenterMass_ae L hL u,
    electronLocalizationCenterMass_ae L hL v,
    Lp.coeFn_sub (electronLocalizationCenterMass L hL u)
      (electronLocalizationCenterMass L hL v)] with y h₁ h₂ h₃ hsub
  rw [h₁, hsub, Pi.sub_apply, h₂, h₃]
  exact (electronLocalization L y).map_sub u v

/-- Norm isometry of the original center-localization map. -/
theorem electronLocalizationCenterMass_norm (L : ℝ) (hL : 0 < L)
    (w : Spatial.Bosons.ElectronPhononSpace) :
    ‖electronLocalizationCenterMass L hL w‖ = ‖w‖ := by
  have h := electronLocalizationCenterMass_norm_sq L hL w
  nlinarith [norm_nonneg (electronLocalizationCenterMass L hL w), norm_nonneg w]

/-- The original center-L² localization respects physical L² limits. -/
theorem electronLocalizationCenterMass_tendsto (L : ℝ) (hL : 0 < L)
    {v : ℕ → Spatial.Bosons.ElectronPhononSpace}
    {u : Spatial.Bosons.ElectronPhononSpace}
    (h : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun n => electronLocalizationCenterMass L hL (v n)) atTop
      (𝓝 (electronLocalizationCenterMass L hL u)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h₀ := tendsto_iff_norm_sub_tendsto_zero.mp h
  convert h₀ using 1
  funext n
  rw [← electronLocalizationCenterMass_sub, electronLocalizationCenterMass_norm]


end Spatial.Analysis

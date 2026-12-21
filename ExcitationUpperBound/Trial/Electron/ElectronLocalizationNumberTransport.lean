import ExcitationUpperBound.Trial.Electron.ElectronLocalizationNumberDomain

/-! Exact transport of the complete physical root-number action through the
electron localization multiplier, followed by its averaged norm identity. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The actual root-number output of a localized free-form vector is the
localization of its original root-number output, at every center. -/
theorem electronLocalization_form_rootNumber_action (L : ℝ)
    (y : Spatial.EuclideanSpace3) (u : Spatial.Bosons.FreeFormDomain)
    (hr : u.val ∈ (Spatial.Bosons.physicalNumberPower (1/2 : ℝ)).domain) :
    Spatial.Bosons.physicalNumberPower (1/2 : ℝ)
      ⟨electronLocalization L y u.val, electronLocalization_form_rootNumber_domain L y u⟩ =
      electronLocalization L y (Spatial.Bosons.physicalNumberPower (1/2 : ℝ) ⟨u.val, hr⟩) := by
  let hloc := electronLocalization_form_rootNumber_domain L y u
  let N := Spatial.Bosons.physicalNumberPower (1/2 : ℝ) ⟨u.val, hr⟩
  let Ny := Spatial.Bosons.physicalNumberPower (1/2 : ℝ)
    ⟨electronLocalization L y u.val, hloc⟩
  have hcoord := bochnerDiagonal_coordinates (volume : Measure Spatial.EuclideanSpace3)
    Spatial.Bosons.Sector (Spatial.Bosons.numberPowerCoefficient (1/2 : ℝ))
    ⟨electronLocalization L y u.val, hloc⟩
  have hbase := bochnerDiagonal_coordinates (volume : Measure Spatial.EuclideanSpace3)
    Spatial.Bosons.Sector (Spatial.Bosons.numberPowerCoefficient (1/2 : ℝ)) ⟨u.val, hr⟩
  apply Lp.ext
  filter_upwards [hcoord, hbase, electronLocalization_ae L y u.val,
    electronLocalization_ae L y N] with x hc hb hu hN
  apply lp.ext
  funext n
  have hc' : Ny x n = (Spatial.Bosons.numberPowerCoefficient (1/2 : ℝ) n : ℂ) •
      (electronLocalization L y u.val) x n := by
    simpa only [Ny, Spatial.Bosons.physicalNumberPower, bochnerNumberPower] using hc n
  have hb' : N x n = (Spatial.Bosons.numberPowerCoefficient (1/2 : ℝ) n : ℂ) • u.val x n := by
    simpa only [N, Spatial.Bosons.physicalNumberPower, bochnerNumberPower] using hb n
  have hu' : (electronLocalization L y u.val) x n =
      (electronLocalizationCoefficient L y x : ℂ) • u.val x n :=
    congrArg (fun z : Spatial.Bosons.BosonicFockSpace => z n) hu
  have hN' : (electronLocalization L y N) x n =
      (electronLocalizationCoefficient L y x : ℂ) • N x n :=
    congrArg (fun z : Spatial.Bosons.BosonicFockSpace => z n) hN
  rw [hc', hu', hN', hb']
  simp only [smul_smul]
  ring

/-- The complete physical root-number energy is exactly preserved after
integrating over all electron-localization centers. -/
theorem electronLocalization_form_rootNumber_integral (L : ℝ) (hL : 0 < L)
    (u : Spatial.Bosons.FreeFormDomain)
    (hr : u.val ∈ (Spatial.Bosons.physicalNumberPower (1/2 : ℝ)).domain) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      ‖Spatial.Bosons.physicalNumberPower (1/2 : ℝ)
        ⟨electronLocalization L y u.val,
          electronLocalization_form_rootNumber_domain L y u⟩‖ ^ 2) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      ‖Spatial.Bosons.physicalNumberPower (1/2 : ℝ)
        ⟨electronLocalization L y u.val,
          electronLocalization_form_rootNumber_domain L y u⟩‖ ^ 2 ∂volume) =
      ‖Spatial.Bosons.physicalNumberPower (1/2 : ℝ) ⟨u.val, hr⟩‖ ^ 2 := by
  let N := Spatial.Bosons.physicalNumberPower (1/2 : ℝ) ⟨u.val, hr⟩
  have heq (y : Spatial.EuclideanSpace3) :
      ‖Spatial.Bosons.physicalNumberPower (1/2 : ℝ)
        ⟨electronLocalization L y u.val,
          electronLocalization_form_rootNumber_domain L y u⟩‖ ^ 2 =
        ‖electronLocalization L y N‖ ^ 2 :=
    congrArg (fun z : Spatial.Bosons.ElectronPhononSpace => ‖z‖ ^ 2)
      (electronLocalization_form_rootNumber_action L y u hr)
  have hm := electronLocalization_mass_resolution L hL N
  constructor
  · simpa only [← heq] using hm.1
  · simp_rw [heq]
    exact hm.2


end Spatial.Analysis

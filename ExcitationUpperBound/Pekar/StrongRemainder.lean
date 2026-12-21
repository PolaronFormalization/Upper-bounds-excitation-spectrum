import ExcitationUpperBound.Pekar.Coercivity

/-! The last strong-convergence step of Pekar minimizer compactness, directly
from the already verified coercivity estimate. -/
noncomputable section
open Filter
open scoped Topology
namespace Spatial.Analysis

/-- Vanishing mass and energy force convergence to zero in the original H¹
norm. This uses coercivity directly and requires no extra boundedness premise. -/
theorem pekar_strong_zero_of_mass_energy_zero (r : ℕ → SobolevWeakSpace 1)
    (hm : Tendsto (fun n => ‖(r n).val (SobolevMultiIndex.zero 1)‖) atTop (𝓝 0))
    (he : Tendsto (fun n => pekarElectronEnergy (r n)) atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 0) := by
  have hb := ((hm.pow 2).add (he.const_mul 2)).add
    ((hm.pow 6).const_mul (pekarCoercivityConstant ^ 2))
  have hsq : Tendsto (fun n => ‖r n‖ ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => sq_nonneg _) (fun n => pekar_sobolev_norm_sq_le (r n))
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_pow (by decide : (6 : ℕ) ≠ 0), mul_zero, add_zero] using hb
  have hn := (Real.continuous_sqrt.tendsto 0).comp hsq
  have hn0 : Tendsto (fun n => ‖r n‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hn
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using hn0)

end Spatial.Analysis

import ExcitationUpperBound.Pekar.Density.DensityMapContinuity
import ExcitationUpperBound.Pekar.FirstVariation
import Mathlib.Analysis.Asymptotics.Lemmas

/-! The actual density derivative along an H¹ differentiable curve.
Local Lipschitz control transfers its o(t) affine-tangent error, so no
unproved Fréchet differentiability packet is required. -/
noncomputable section
open Filter Asymptotics
open scoped Topology
namespace Spatial.Analysis

/-- The affine density derivative remains valid along every actual H¹
curve having that tangent, in the original L² field norm. -/
theorem hasDerivAt_pekarDensityField_curve
    {γ : ℝ → SobolevWeakSpace 1} {u h : SobolevWeakSpace 1}
    (hγ : HasDerivAt γ h 0) (h0 : γ 0 = u) :
    HasDerivAt (fun t : ℝ => pekarDensityField (γ t))
      ((2 : ℝ) • sobolevCrossDensityField u h) 0 := by
  let v : ℝ → SobolevWeakSpace 1 := fun t => u + t • h
  have hv : HasDerivAt v h 0 := by
    simpa only [v, Pi.add_def, Pi.smul_def, id_eq, one_smul, zero_add] using
      (hasDerivAt_const (0 : ℝ) u).add ((hasDerivAt_id (0 : ℝ)).smul_const h)
  have herr : (fun t : ℝ => γ t - v t) =o[𝓝 0] (fun t : ℝ => t) := by
    simpa only [Pi.sub_apply, v, h0, zero_smul, smul_zero, add_zero,
      sub_self, sub_zero] using (hγ.sub hv).isLittleO
  let B : ℝ := ‖u‖ + 1
  have hγB : ∀ᶠ t : ℝ in 𝓝 0, ‖γ t‖ ≤ B := by
    have hb : ‖γ 0‖ < B := by rw [h0]; exact lt_add_one _
    exact (hγ.continuousAt.norm.eventually (gt_mem_nhds hb)).mono (fun t ht => ht.le)
  have hvB : ∀ᶠ t : ℝ in 𝓝 0, ‖v t‖ ≤ B := by
    have hb : ‖v 0‖ < B := by
      simpa only [v, zero_smul, add_zero] using lt_add_one ‖u‖
    exact (hv.continuousAt.norm.eventually (gt_mem_nhds hb)).mono (fun t ht => ht.le)
  have hbig : (fun t : ℝ => pekarDensityField (γ t) - pekarDensityField (v t)) =O[𝓝 0]
      (fun t : ℝ => γ t - v t) := by
    apply Asymptotics.IsBigO.of_bound (2 * pekarDensityMapConstant * B)
    filter_upwards [hγB, hvB] with t ht hu
    exact pekarDensityField_sub_norm_le_h1_of_norm_le (γ t) (v t) ht hu
  have hdiff : HasDerivAt (fun t : ℝ => pekarDensityField (γ t) - pekarDensityField (v t))
      (0 : Spatial.OnePhonon) 0 := by
    apply HasDerivAt.of_isLittleO
    simpa only [v, h0, zero_smul, smul_zero, add_zero, sub_self, sub_zero] using
      hbig.trans_isLittleO herr
  have hsum := hdiff.add (hasDerivAt_pekarDensityField_real_variation u h)
  simpa only [Pi.add_def, Pi.sub_def, v, sub_add_cancel, zero_add] using hsum

end Spatial.Analysis

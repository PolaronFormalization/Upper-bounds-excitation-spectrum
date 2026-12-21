import ExcitationUpperBound.Pekar.Electron.ReducedElectronProperties
import ExcitationUpperBound.Pekar.Electron.ReducedElectronInjectivity

/-! Positivity on actual QL² and the exact source reduced-inverse square completion. -/
noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

private local instance (u : SobolevWeakSpace 1) : CompleteSpace (pekarElectronL2Orthogonal u) :=
  (ContinuousLinearMap.isClosed_ker (innerSL ℂ (u.val (SobolevMultiIndex.zero 1)))).completeSpace_coe

variable (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))

lemma pekarReducedInverse_positive :
    (pekarReducedInverse u hmass henergy r hr hpos hu).IsPositive := by
  refine ⟨?_, ?_⟩
  · intro f g
    exact pekarReducedInverseL2_hermitian u hmass henergy r hr hpos hu f.val g.val
  · intro f
    exact (pekarReducedInverseL2_positive u hmass henergy r hr hpos hu).re_inner_nonneg_left f.val

lemma pekarReducedInverse_selfAdjoint :
    IsSelfAdjoint (pekarReducedInverse u hmass henergy r hr hpos hu) :=
  (pekarReducedInverse_positive u hmass henergy r hr hpos hu).isSelfAdjoint

include r hr hpos hu in
set_option maxHeartbeats 800000 in
/-- The square expansion uses the already proved actual energy core; no
operator square root or functional-calculus assumption is needed. -/
private lemma electron_energy_sub_real (z v : pekarElectronOrthogonal u) (c : ℝ) :
    pekarElectronForm u (z.val - c • v.val) = pekarElectronForm u z.val -
      2 * c * (pekarElectronSesq u hmass henergy z.val v.val).re +
      c ^ 2 * pekarElectronForm u v.val := by
  let N := pekarElectronEnergyNormedGroup u hmass henergy r hr hpos hu
  let I := pekarElectronEnergyInner u hmass henergy r hr hpos hu
  letI : NormedAddCommGroup (pekarElectronOrthogonal u) := N
  letI : SeminormedAddCommGroup (pekarElectronOrthogonal u) := N.toSeminormedAddCommGroup
  letI : Norm (pekarElectronOrthogonal u) := N.toNorm
  letI : Inner ℂ (pekarElectronOrthogonal u) := I.toInner
  letI : InnerProductSpace ℂ (pekarElectronOrthogonal u) := I
  have he := @norm_sub_sq ℂ (pekarElectronOrthogonal u) _ N.toSeminormedAddCommGroup I z ((c : ℂ) • v)
  rw [inner_smul_right, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at he
  rw [pekarElectronEnergy_norm_sq u hmass henergy r hr hpos hu (z - (c : ℂ) • v),
    pekarElectronEnergy_norm_sq u hmass henergy r hr hpos hu z,
    pekarElectronEnergy_norm_sq u hmass henergy r hr hpos hu v,
    pekarElectronEnergy_inner u hmass henergy r hr hpos hu z v] at he
  have hscalar (w : ℂ) : RCLike.re ((c : ℂ) * w) = c * w.re := by
    change Complex.re ((c : ℂ) * w) = c * w.re
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hscalar] at he
  have hcoerce : ((z - (c : ℂ) • v : pekarElectronOrthogonal u) : SobolevWeakSpace 1) =
      z.val - c • v.val := by
    change z.val - (c : ℂ) • v.val = z.val - c • v.val
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (E := SobolevWeakSpace 1) c v.val]
    rfl
  rw [hcoerce] at he
  nlinarith [he]

/-- Exact source square completion in the actual orthogonal H¹ form domain. -/
theorem pekarElectron_square_completion (z : SobolevWeakSpace 1)
    (hz : z ∈ pekarElectronOrthogonal u) (f : Spatial.OnePhonon) (d : ℝ) (hd : 0 < d) :
    d * pekarElectronForm u z - 2 * (⟪f, z.val (SobolevMultiIndex.zero 1)⟫_ℂ).re =
      d * pekarElectronForm u (z - d⁻¹ • pekarReducedInverseH1 u hmass henergy r hr hpos hu f) -
        d⁻¹ * (⟪f, pekarReducedInverseL2 u hmass henergy r hr hpos hu f⟫_ℂ).re := by
  let v := pekarReducedInverseH1 u hmass henergy r hr hpos hu f
  let v' : pekarElectronOrthogonal u :=
    ⟨v, pekarReducedInverseH1_mem u hmass henergy r hr hpos hu f⟩
  let z' : pekarElectronOrthogonal u := ⟨z, hz⟩
  have he := electron_energy_sub_real u hmass henergy r hr hpos hu z' v' d⁻¹
  have hcross : (pekarElectronSesq u hmass henergy z v).re =
      (⟪f, z.val (SobolevMultiIndex.zero 1)⟫_ℂ).re := by
    rw [pekarReducedInverseH1_spec u hmass henergy r hr hpos hu f z hz]
    exact inner_re_symm (𝕜 := ℂ) (z.val (SobolevMultiIndex.zero 1)) f
  have hp : (⟪f, pekarReducedInverseL2 u hmass henergy r hr hpos hu f⟫_ℂ).re =
      pekarElectronForm u v := by
    calc
      _ = (⟪pekarReducedInverseL2 u hmass henergy r hr hpos hu f, f⟫_ℂ).re :=
        inner_re_symm (𝕜 := ℂ) f (pekarReducedInverseL2 u hmass henergy r hr hpos hu f)
      _ = _ := congrArg Complex.re (pekarReducedInverseL2_self_pairing u hmass henergy r hr hpos hu f)
  change pekarElectronForm u (z - d⁻¹ • v) = pekarElectronForm u z -
    2 * d⁻¹ * (pekarElectronSesq u hmass henergy z v).re + d⁻¹ ^ 2 * pekarElectronForm u v at he
  rw [hcross] at he
  change d * pekarElectronForm u z - 2 * (⟪f, z.val (SobolevMultiIndex.zero 1)⟫_ℂ).re =
    d * pekarElectronForm u (z - d⁻¹ • v) -
      d⁻¹ * (⟪f, pekarReducedInverseL2 u hmass henergy r hr hpos hu f⟫_ℂ).re
  rw [he, hp]
  field_simp [hd.ne']
  <;> ring

/-- The corresponding sharp variational lower bound. -/
theorem pekarElectron_square_completion_lower_bound (z : SobolevWeakSpace 1)
    (hz : z ∈ pekarElectronOrthogonal u) (f : Spatial.OnePhonon) (d : ℝ) (hd : 0 < d) :
    -d⁻¹ * (⟪f, pekarReducedInverseL2 u hmass henergy r hr hpos hu f⟫_ℂ).re ≤
      d * pekarElectronForm u z - 2 * (⟪f, z.val (SobolevMultiIndex.zero 1)⟫_ℂ).re := by
  rw [pekarElectron_square_completion u hmass henergy r hr hpos hu z hz f d hd]
  have hh := mul_nonneg hd.le (pekarElectronForm_nonneg u hmass henergy
    (z - d⁻¹ • pekarReducedInverseH1 u hmass henergy r hr hpos hu f))
  linarith

end Spatial.Analysis

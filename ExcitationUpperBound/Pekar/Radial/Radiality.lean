import ExcitationUpperBound.Pekar.AffinePolarizationOrdering
import ExcitationUpperBound.Pekar.Decay.ExponentialMoments

/-! The actual barycenter and centered reflected first-moment identity in
`lem:v4-radiality`, on the original spatial volume. -/
noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace Spatial.Analysis

def pekarMinimizerDensityRepresentative (u : SobolevRealWeakSpace 1)
    (x : Spatial.EuclideanSpace3) : ℝ :=
  ‖pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u) x‖ ^ 2

def pekarMinimizerBarycenter (u : SobolevRealWeakSpace 1) : Spatial.EuclideanSpace3 :=
  ∫ x, pekarMinimizerDensityRepresentative u x • x

lemma pekarMinimizerDensityRepresentative_continuous (u : SobolevRealWeakSpace 1) :
    Continuous (pekarMinimizerDensityRepresentative u) :=
  (continuous_pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u)).norm.pow 2

lemma pekarMinimizerDensityRepresentative_integrable (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) :
    Integrable (pekarMinimizerDensityRepresentative u) volume := by
  change Integrable (fun x : Spatial.EuclideanSpace3 =>
    ‖pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u) x‖ ^ 2) volume
  simpa only [pow_zero, one_mul] using
    integrable_pekar_real_minimizer_polynomial_moment u hmass henergy hpos 0

lemma pekarMinimizerDensityRepresentative_mass (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1) :
    (∫ x, pekarMinimizerDensityRepresentative u x) = 1 := by
  have hnorm := hmass
  rw [l2_norm_sq (𝕜 := ℂ)] at hnorm
  calc
    (∫ x, pekarMinimizerDensityRepresentative u x) =
        ∫ x, ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [pekarMinimizerRepresentative_ae
        (SobolevRealWeakSpace.toComplex u) hmass henergy] with x hx
      change u.val (SobolevMultiIndex.zero 1) x = _ at hx
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hx.symm
    _ = 1 := hnorm

theorem integrable_pekarMinimizer_first_moment (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) :
    Integrable (fun x : Spatial.EuclideanSpace3 =>
      pekarMinimizerDensityRepresentative u x • x) volume := by
  have hm := integrable_pekar_real_minimizer_polynomial_moment u hmass henergy hpos 1
  have hc := (pekarMinimizerDensityRepresentative_continuous u).smul continuous_id
  apply (integrable_norm_iff hc.aestronglyMeasurable).mp
  change Integrable (fun x : Spatial.EuclideanSpace3 =>
    ‖pekarMinimizerDensityRepresentative u x • x‖) volume
  have he : (fun x : Spatial.EuclideanSpace3 =>
      ‖pekarMinimizerDensityRepresentative u x • x‖) =
      fun x => ‖x‖ * pekarMinimizerDensityRepresentative u x := by
    funext x
    rw [norm_smul, Real.norm_of_nonneg
      (show 0 ≤ pekarMinimizerDensityRepresentative u x from sq_nonneg _)]
    exact mul_comm _ _
  rw [he]
  simpa only [pow_one, pekarMinimizerDensityRepresentative] using hm

theorem integrable_pekar_centered_normal_moment (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (n : Spatial.EuclideanSpace3) :
    Integrable (fun x => ⟪n, x - pekarMinimizerBarycenter u⟫_ℝ *
      pekarMinimizerDensityRepresentative u x) volume := by
  have hv := integrable_pekarMinimizer_first_moment u hmass henergy hpos
  have hρ := pekarMinimizerDensityRepresentative_integrable u hmass henergy hpos
  have ht := ((innerSL ℝ n).integrable_comp hv).sub
    (hρ.const_mul ⟪n, pekarMinimizerBarycenter u⟫_ℝ)
  refine ht.congr (Eventually.of_forall ?_)
  intro x
  change ⟪n, pekarMinimizerDensityRepresentative u x • x⟫_ℝ -
    ⟪n, pekarMinimizerBarycenter u⟫_ℝ * pekarMinimizerDensityRepresentative u x =
      ⟪n, x - pekarMinimizerBarycenter u⟫_ℝ * pekarMinimizerDensityRepresentative u x
  simp only [Pi.sub_apply, innerSL_apply_apply, real_inner_smul_right, inner_sub_right]
  ring

set_option maxHeartbeats 800000 in
theorem pekar_centered_normal_moment_eq_zero (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (n : Spatial.EuclideanSpace3) :
    (∫ x, ⟪n, x - pekarMinimizerBarycenter u⟫_ℝ *
      pekarMinimizerDensityRepresentative u x) = 0 := by
  have hv := integrable_pekarMinimizer_first_moment u hmass henergy hpos
  have hρ := pekarMinimizerDensityRepresentative_integrable u hmass henergy hpos
  have ht := (innerSL ℝ n).integral_comp_comm hv
  change (∫ x, ⟪n, pekarMinimizerDensityRepresentative u x • x⟫_ℝ) =
    ⟪n, pekarMinimizerBarycenter u⟫_ℝ at ht
  have he : (fun x : Spatial.EuclideanSpace3 =>
      ⟪n, x - pekarMinimizerBarycenter u⟫_ℝ * pekarMinimizerDensityRepresentative u x) =
      fun x => ⟪n, pekarMinimizerDensityRepresentative u x • x⟫_ℝ -
        ⟪n, pekarMinimizerBarycenter u⟫_ℝ * pekarMinimizerDensityRepresentative u x := by
    funext x
    simp only [inner_sub_right, real_inner_smul_right]
    ring
  have hnvi : Integrable (fun x => ⟪n, pekarMinimizerDensityRepresentative u x • x⟫_ℝ) volume :=
    (innerSL ℝ n).integrable_comp hv
  rw [he, integral_sub hnvi
    (hρ.const_mul ⟪n, pekarMinimizerBarycenter u⟫_ℝ), integral_const_mul, ht,
    pekarMinimizerDensityRepresentative_mass u hmass henergy, mul_one, sub_self]

theorem pekar_centered_reflection_moment_eq_zero (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    (∫ x in affinePositiveHalfSpace n ⟪n, pekarMinimizerBarycenter u⟫_ℝ,
      ⟪n, x - pekarMinimizerBarycenter u⟫_ℝ *
        (pekarMinimizerDensityRepresentative u x - pekarMinimizerDensityRepresentative u
          (halfSpaceReflection n ⟪n, pekarMinimizerBarycenter u⟫_ℝ x))) = 0 := by
  have hi := integrable_pekar_centered_normal_moment u hmass henergy hpos n
  have hz := pekar_centered_normal_moment_eq_zero u hmass henergy hpos n
  rw [integral_halfSpaceReflection_pair n hn ⟪n, pekarMinimizerBarycenter u⟫_ℝ hi] at hz
  calc
    _ = ∫ x in affinePositiveHalfSpace n ⟪n, pekarMinimizerBarycenter u⟫_ℝ,
        ⟪n, x - pekarMinimizerBarycenter u⟫_ℝ * pekarMinimizerDensityRepresentative u x +
          ⟪n, halfSpaceReflection n ⟪n, pekarMinimizerBarycenter u⟫_ℝ x -
            pekarMinimizerBarycenter u⟫_ℝ * pekarMinimizerDensityRepresentative u
              (halfSpaceReflection n ⟪n, pekarMinimizerBarycenter u⟫_ℝ x) := by
      apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n _).measurableSet
      intro x _
      simp only [inner_sub_right, halfSpaceReflection_normalCoordinate n hn]
      ring
    _ = 0 := hz

private lemma pekar_rep_norm_eq_re (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (x : Spatial.EuclideanSpace3) :
    ‖pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u) x‖ =
      (pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u) x).re := by
  let f := SobolevRealWeakSpace.toComplex u
  have hreal := SobolevRealWeakSpace.coordinate_ae_real u (SobolevMultiIndex.zero 1)
  have hi := pekarMinimizerRepresentative_im f hmass hreal hpos x
  have hp := pekarMinimizerRepresentative_re_pos f hmass hreal hpos x
  have he : pekarMinimizerRepresentative f x = ((pekarMinimizerRepresentative f x).re : ℂ) := by
    apply Complex.ext <;> simp [hi]
  change ‖pekarMinimizerRepresentative f x‖ = _
  conv_lhs => rw [he]
  rw [Complex.norm_real, Real.norm_of_nonneg hp.le]

theorem pekarMinimizerRepresentative_barycenter_reflection (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (x : Spatial.EuclideanSpace3) :
    pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u)
      (halfSpaceReflection n ⟪n, pekarMinimizerBarycenter u⟫_ℝ x) =
      pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u) x := by
  let m := pekarMinimizerBarycenter u
  let b := ⟪n, m⟫_ℝ
  let H := affinePositiveHalfSpace n b
  let s := halfSpaceReflection n b
  let ρ := pekarMinimizerDensityRepresentative u
  let F := fun y => ⟪n, y - m⟫_ℝ * ρ y
  let G := fun y => ⟪n, y - m⟫_ℝ * (ρ y - ρ (s y))
  have hF : Integrable F volume := integrable_pekar_centered_normal_moment u hmass henergy hpos n
  have hGfun : G = fun y => F y + F (s y) := by
    funext y
    dsimp only [G, F, s]
    simp only [inner_sub_right, halfSpaceReflection_normalCoordinate n hn]
    dsimp only [b]
    ring
  have hG : Integrable G volume := by
    rw [hGfun]
    exact integrable_halfSpaceReflection_pair n b hF
  have hGzero : (∫ y in H, G y) = 0 :=
    pekar_centered_reflection_moment_eq_zero u hmass henergy hpos n hn
  have hρcont : Continuous ρ := pekarMinimizerDensityRepresentative_continuous u
  have hwcont : Continuous (fun y : Spatial.EuclideanSpace3 => ⟪n, y - m⟫_ℝ) :=
    (innerSL ℝ n).continuous.comp (continuous_id.sub continuous_const)
  have hGcont : Continuous G := hwcont.mul (hρcont.sub (hρcont.comp s.continuous))
  have hw (y : Spatial.EuclideanSpace3) (hy : y ∈ H) : 0 < ⟪n, y - m⟫_ℝ := by
    rw [inner_sub_right]
    change ⟪n, m⟫_ℝ < ⟪n, y⟫_ℝ at hy
    exact sub_pos.mpr hy
  have horder := pekarMinimizerRepresentative_halfSpace_ordering n hn b u hmass henergy hpos
  have hρsign : (∀ y ∈ H, 0 ≤ ρ y - ρ (s y)) ∨ (∀ y ∈ H, ρ y - ρ (s y) ≤ 0) := by
    rcases horder with hleft | hright
    · left
      intro y hy
      have ht := hleft y hy
      rw [← pekar_rep_norm_eq_re u hmass hpos (s y), ← pekar_rep_norm_eq_re u hmass hpos y] at ht
      exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ht)
    · right
      intro y hy
      have ht := hright y hy
      rw [← pekar_rep_norm_eq_re u hmass hpos y, ← pekar_rep_norm_eq_re u hmass hpos (s y)] at ht
      exact sub_nonpos.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ht)
  have hGae : G =ᵐ[volume.restrict H] (fun _ => (0 : ℝ)) := by
    rcases hρsign with hplus | hminus
    · have hnG : 0 ≤ᵐ[volume.restrict H] G := by
        filter_upwards [ae_restrict_mem (isOpen_affinePositiveHalfSpace n b).measurableSet] with y hy
        exact mul_nonneg (hw y hy).le (hplus y hy)
      exact (integral_eq_zero_iff_of_nonneg_ae hnG hG.integrableOn).mp hGzero
    · have hnG : 0 ≤ᵐ[volume.restrict H] (fun y => -G y) := by
        filter_upwards [ae_restrict_mem (isOpen_affinePositiveHalfSpace n b).measurableSet] with y hy
        exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw y hy).le (hminus y hy))
      have hzG : (∫ y in H, -G y) = 0 := by rw [integral_neg, hGzero, neg_zero]
      have hae := (integral_eq_zero_iff_of_nonneg_ae hnG hG.integrableOn.neg).mp hzG
      filter_upwards [hae] with y hy
      exact neg_eq_zero.mp hy
  have hGeq : EqOn G (fun _ => (0 : ℝ)) H :=
    Measure.eqOn_open_of_ae_eq hGae (isOpen_affinePositiveHalfSpace n b)
      hGcont.continuousOn continuous_const.continuousOn
  have hρH (y : Spatial.EuclideanSpace3) (hy : y ∈ H) : ρ (s y) = ρ y := by
    have he : G y = 0 := hGeq hy
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hw y hy).ne')).symm
  have hρeq : ρ (s x) = ρ x := by
    by_cases hx : x ∈ H
    · exact hρH x hx
    by_cases hs : s x ∈ H
    · have he := hρH (s x) hs
      change ρ (halfSpaceReflection n b (halfSpaceReflection n b x)) = ρ (s x) at he
      rw [halfSpaceReflection_involutive n b x] at he
      exact he.symm
    · have hplane : x ∈ affineReflectionPlane n b := by
        have hneg : x ∉ affineNegativeHalfSpace n b :=
          fun h => hs ((halfSpaceReflection_mem_positive_iff n hn b x).mpr h)
        change ¬ b < ⟪n, x⟫_ℝ at hx
        change ¬ ⟪n, x⟫_ℝ < b at hneg
        change ⟪n, x⟫_ℝ = b
        linarith
      exact congrArg ρ ((halfSpaceReflection_fixed_iff n hn b x).mpr hplane)
  have hnorm := (sq_eq_sq₀ (norm_nonneg
      (pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u) (s x)))
    (norm_nonneg (pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u) x))).mp hρeq
  rw [pekar_rep_norm_eq_re u hmass hpos, pekar_rep_norm_eq_re u hmass hpos] at hnorm
  have hreal := SobolevRealWeakSpace.coordinate_ae_real u (SobolevMultiIndex.zero 1)
  apply Complex.ext
  · exact hnorm
  · rw [pekarMinimizerRepresentative_im (SobolevRealWeakSpace.toComplex u) hmass hreal hpos (s x),
      pekarMinimizerRepresentative_im (SobolevRealWeakSpace.toComplex u) hmass hreal hpos x]

end Spatial.Analysis

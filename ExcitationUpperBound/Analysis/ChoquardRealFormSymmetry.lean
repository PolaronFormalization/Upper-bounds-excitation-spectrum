import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundFullFormSource
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeTranslationReconstruction

/-! Symmetry of the literal real Choquard H¹ form. The mixed Coulomb
pairing makes the argument-order convention explicit for the kernel theorem. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

private lemma real_mixed_source_algebra (a b c d e : ℝ) :
    (⟪(a : ℂ) * (b : ℂ) + (2 : ℂ) * ((c : ℂ) * (d : ℂ)),
      (e : ℂ)⟫_ℂ).re =
    (⟪(a : ℂ) * (b : ℂ), (e : ℂ)⟫_ℂ).re + 2 * ((d * e) * c) := by
  have hs : (a : ℂ) * (b : ℂ) + (2 : ℂ) * ((c : ℂ) * (d : ℂ)) =
      ((a * b + 2 * c * d : ℝ) : ℂ) := by push_cast; ring
  rw [hs, RCLike.inner_apply', Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_re, ← Complex.ofReal_mul, RCLike.inner_apply',
    Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- The mixed real source pairing has its literal Coulomb normalization. -/
theorem choquardReal_source_pairing (h k : SobolevRealWeakSpace 1) :
    let g := SobolevRealWeakSpace.toComplex h
    let l := SobolevRealWeakSpace.toComplex k
    (⟪pekarUnitLinearizedSource g, l.val (SobolevMultiIndex.zero 1)⟫_ℂ).re =
      (⟪positiveHalfSpaceGroundPotentialCLM (g.val (SobolevMultiIndex.zero 1)),
        l.val (SobolevMultiIndex.zero 1)⟫_ℂ).re +
      2 * realCoulombPairing (sobolevCrossDensity pekarUnitChoquard l)
        (sobolevCrossDensity pekarUnitChoquard g) := by
  dsimp only
  let g := SobolevRealWeakSpace.toComplex h
  let l := SobolevRealWeakSpace.toComplex k
  let u := g.val (SobolevMultiIndex.zero 1)
  let v := l.val (SobolevMultiIndex.zero 1)
  let ρ := sobolevCrossDensity pekarUnitChoquard g
  let σ := sobolevCrossDensity pekarUnitChoquard l
  have hCi : Integrable (fun x => σ x * ∫ y, ‖x-y‖⁻¹ * ρ y) volume :=
    integrable_realCoulombPairing_outer
      (sobolevCrossDensity_memLp_one pekarUnitChoquard l)
      (sobolevCrossDensity_memLp_one pekarUnitChoquard g)
      (sobolevCrossDensity_memLp_three pekarUnitChoquard g)
  have hVi : Integrable (fun x => (⟪positiveHalfSpaceGroundPotentialCLM u x, v x⟫_ℂ).re)
      volume := Complex.reCLM.integrable_comp
        (L2.integrable_inner (𝕜 := ℂ) (positiveHalfSpaceGroundPotentialCLM u) v)
  have hsrc : (⟪pekarUnitLinearizedSource g, v⟫_ℂ).re =
      ∫ x, (⟪pekarUnitLinearizedSource g x, v x⟫_ℂ).re := by
    rw [L2.inner_def]
    exact (integral_re (L2.integrable_inner (𝕜 := ℂ) (pekarUnitLinearizedSource g) v)).symm
  have hpot : (⟪positiveHalfSpaceGroundPotentialCLM u, v⟫_ℂ).re =
      ∫ x, (⟪positiveHalfSpaceGroundPotentialCLM u x, v x⟫_ℂ).re := by
    rw [L2.inner_def]
    exact (integral_re (L2.integrable_inner (𝕜 := ℂ) (positiveHalfSpaceGroundPotentialCLM u) v)).symm
  have hpoint : (fun x => (⟪pekarUnitLinearizedSource g x, v x⟫_ℂ).re) =ᵐ[volume]
      (fun x => (⟪positiveHalfSpaceGroundPotentialCLM u x, v x⟫_ℂ).re +
        2 * (σ x * ∫ y, ‖x-y‖⁻¹ * ρ y)) := by
    filter_upwards [pekarUnitLinearizedSource_ae g,
      positiveHalfSpaceGroundPotentialCLM_ae u,
      SobolevRealWeakSpace.coordinate_ae_real h (SobolevMultiIndex.zero 1),
      SobolevRealWeakSpace.coordinate_ae_real k (SobolevMultiIndex.zero 1),
      pekarUnitChoquard_zeroth_ae] with x hs hV hu hv hQ
    change (u x).im = 0 at hu
    change (v x).im = 0 at hv
    have hu' : u x = ((u x).re : ℂ) := Complex.ext rfl (by simpa using hu)
    have hv' : v x = ((v x).re : ℂ) := Complex.ext rfl (by simpa using hv)
    have hQ' : pekarUnitChoquardRepresentative x =
        ((pekarUnitChoquardRepresentative x).re : ℂ) :=
      Complex.ext rfl (by simpa using pekarUnitChoquardRepresentative_im x)
    have hV' : pekarUnitChoquardPotential x =
        ((pekarUnitChoquardPotential x).re : ℂ) :=
      Complex.ext rfl (by simpa using pekarUnitChoquardPotential_im x)
    have hσ : σ x = (pekarUnitChoquardRepresentative x).re * (v x).re := by
      dsimp only [σ, sobolevCrossDensity, v, l]
      rw [hQ, hv', hQ']
      simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hC : pekarUnitLinearizedCoulomb g x =
        ((∫ y, ‖x-y‖⁻¹ * ρ y : ℝ) : ℂ) := by
      unfold pekarUnitLinearizedCoulomb
      exact coulombPotential_ofReal (ρ := ρ) x
    rw [hs, ← hV, hC, hu', hv', hQ', hV', hσ]
    exact real_mixed_source_algebra _ _ _ _ _
  rw [hsrc, hpot, integral_congr_ae hpoint,
    integral_add hVi (hCi.const_mul 2), integral_const_mul]
  rfl

private lemma choquardReal_potential_pairing_symm (h k : SobolevRealWeakSpace 1) :
    (⟪positiveHalfSpaceGroundPotentialCLM (h.val (SobolevMultiIndex.zero 1)),
      k.val (SobolevMultiIndex.zero 1)⟫_ℂ).re =
    (⟪positiveHalfSpaceGroundPotentialCLM (k.val (SobolevMultiIndex.zero 1)),
      h.val (SobolevMultiIndex.zero 1)⟫_ℂ).re := by
  let u := h.val (SobolevMultiIndex.zero 1)
  let v := k.val (SobolevMultiIndex.zero 1)
  have hiu := L2.integrable_inner (𝕜 := ℂ) (positiveHalfSpaceGroundPotentialCLM u) v
  have hiv := L2.integrable_inner (𝕜 := ℂ) (positiveHalfSpaceGroundPotentialCLM v) u
  change (⟪positiveHalfSpaceGroundPotentialCLM u, v⟫_ℂ).re =
    (⟪positiveHalfSpaceGroundPotentialCLM v, u⟫_ℂ).re
  have hri : (∫ x, ⟪positiveHalfSpaceGroundPotentialCLM u x, v x⟫_ℂ).re =
      ∫ x, (⟪positiveHalfSpaceGroundPotentialCLM u x, v x⟫_ℂ).re :=
    (integral_re hiu).symm
  have hrj : (∫ x, ⟪positiveHalfSpaceGroundPotentialCLM v x, u x⟫_ℂ).re =
      ∫ x, (⟪positiveHalfSpaceGroundPotentialCLM v x, u x⟫_ℂ).re :=
    (integral_re hiv).symm
  rw [L2.inner_def, L2.inner_def, hri, hrj]
  apply integral_congr_ae
  filter_upwards [positiveHalfSpaceGroundPotentialCLM_ae u,
    positiveHalfSpaceGroundPotentialCLM_ae v,
    SobolevRealWeakSpace.coordinate_ae_real h (SobolevMultiIndex.zero 1),
    SobolevRealWeakSpace.coordinate_ae_real k (SobolevMultiIndex.zero 1)] with x hU hV hu hv
  change (u x).im = 0 at hu
  change (v x).im = 0 at hv
  have hu' : u x = ((u x).re : ℂ) := Complex.ext rfl (by simpa using hu)
  have hv' : v x = ((v x).re : ℂ) := Complex.ext rfl (by simpa using hv)
  have hp : pekarUnitChoquardPotential x = ((pekarUnitChoquardPotential x).re : ℂ) :=
    Complex.ext rfl (by simpa using pekarUnitChoquardPotential_im x)
  rw [← hU, ← hV, hu', hv', hp]
  simp only [← Complex.ofReal_mul, RCLike.inner_apply', Complex.conj_ofReal,
    Complex.ofReal_re]
  ring

/-- Original form symmetry discharges the test-first versus source-first
kernel convention without assuming an operator self-adjointness theorem. -/
theorem unitLinearizedRealForm_symm (h k : SobolevRealWeakSpace 1) :
    unitLinearizedRealForm h k = unitLinearizedRealForm k h := by
  have hs := choquardReal_source_pairing h k
  have ht := choquardReal_source_pairing k h
  dsimp only at hs ht
  have hc := realCoulombPairing_symm
    (sobolevCrossDensity_memLp_one pekarUnitChoquard (SobolevRealWeakSpace.toComplex k))
    (sobolevCrossDensity_memLp_three pekarUnitChoquard (SobolevRealWeakSpace.toComplex k))
    (sobolevCrossDensity_memLp_one pekarUnitChoquard (SobolevRealWeakSpace.toComplex h))
    (sobolevCrossDensity_memLp_three pekarUnitChoquard (SobolevRealWeakSpace.toComplex h))
  unfold unitLinearizedRealForm unitLinearizedTestPairing
  simp only [Complex.sub_re, Complex.add_re]
  have hp := choquardReal_potential_pairing_symm h k
  change (⟪positiveHalfSpaceGroundPotentialCLM
    ((SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1)),
    (SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1)⟫_ℂ).re =
    (⟪positiveHalfSpaceGroundPotentialCLM
    ((SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1)),
    (SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1)⟫_ℂ).re at hp
  rw [hs, ht, hc, hp]
  have hg : (⟪sobolevGradientCLM (SobolevRealWeakSpace.toComplex h),
      sobolevGradientCLM (SobolevRealWeakSpace.toComplex k)⟫_ℂ).re =
      (⟪sobolevGradientCLM (SobolevRealWeakSpace.toComplex k),
      sobolevGradientCLM (SobolevRealWeakSpace.toComplex h)⟫_ℂ).re := inner_re_symm (𝕜 := ℂ)
        (sobolevGradientCLM (SobolevRealWeakSpace.toComplex h))
        (sobolevGradientCLM (SobolevRealWeakSpace.toComplex k))
  have hm : (⟪(SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1),
      (SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1)⟫_ℂ).re =
      (⟪(SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1),
      (SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1)⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ)
      ((SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1))
      ((SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1))
  rw [hg, hm]

/-- Exact test-first real H¹ kernel of the unit Choquard operator, as in
blueprint ChoquardTranslationKernel. The modes' representatives are the
literal coordinate derivatives by realDerivativeMode_zeroth_ae. -/
theorem unitLinearizedRealForm_kernel_iff (h : SobolevRealWeakSpace 1) :
    (∀ g : SobolevRealWeakSpace 1, unitLinearizedRealForm g h = 0) ↔
      ∃ c : Fin 3 → ℝ, h = ∑ j : Fin 3, c j •
        positiveHalfSpaceGround_realDerivativeMode (momentumAxis j) (momentumAxis_norm j) := by
  constructor
  · intro hnull
    exact pekarUnitLinearized_real_null_translation_axis_sum h
      (fun k => (unitLinearizedRealForm_symm h k).trans (hnull k))
  · rintro ⟨c, rfl⟩ g
    rw [unitLinearizedRealForm_symm]
    exact pekarUnitLinearized_real_translation_axis_sum_null c g

end Spatial.Analysis

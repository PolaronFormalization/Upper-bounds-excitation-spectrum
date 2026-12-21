import ExcitationUpperBound.Analysis.SharpFourierCutoff
import ExcitationUpperBound.Analysis.Sobolev.SobolevWeakGraph
import ExcitationUpperBound.Analysis.RealFieldOperatorComplexification

/-! The physical sharp ball cutoff preserves the genuine real L² field.
The Fourier-conjugation identity is proved on the existing compact Schwartz
core and extended by its actual L² density. -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
set_option maxHeartbeats 800000

namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3
local notation "F" => Lp ℝ 2 (volume : Measure E)

theorem physicalPhase_conjugate_neg (p x : E) :
    (starRingEnd ℂ) (physicalPhase (-p) x) = physicalPhase p x := by
  unfold physicalPhase
  rw [inner_neg_right, neg_neg, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem physicalFourierIntegral_conjugate (f : E → ℂ) (p : E) :
    physicalFourierIntegral (fun x => star (f x)) p =
      star (physicalFourierIntegral f (-p)) := by
  change (dilationAmplitude (2*Real.pi) : ℂ) *
    (∫ x : E, physicalPhase p x * star (f x)) =
      (starRingEnd ℂ) ((dilationAmplitude (2*Real.pi) : ℂ) *
        (∫ x : E, physicalPhase (-p) x * f x))
  rw [map_mul, Complex.conj_ofReal, ← integral_conj]
  apply congrArg (fun z : ℂ => (dilationAmplitude (2*Real.pi) : ℂ)*z)
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    dsimp only
    rw [map_mul, physicalPhase_conjugate_neg]
    rfl)

theorem sobolevL2Conjugation_compactTest (φ : CompactSchwartzTest) :
    sobolevL2Conjugation (CompactSchwartzTest.toLp 2 φ) =
      CompactSchwartzTest.toLp 2 φ.conj := by
  apply Lp.ext
  filter_upwards [sobolevL2Conjugation_ae (CompactSchwartzTest.toLp 2 φ),
    CompactSchwartzTest.toLp_ae 2 φ, CompactSchwartzTest.toLp_ae 2 φ.conj]
    with x hc hf hcf
  rw [hc, hf, hcf]
  rfl

/-- Conjugation on physical fields becomes conjugation followed by reflection
on the Fourier side, with the exact existing unitary normalization. -/
theorem physicalFourier_conjugation_reflection (f : Spatial.OnePhonon) :
    physicalFourierUnitary (H := ℂ) (sobolevL2Conjugation f) =
      physicalFourierReflection (sobolevL2Conjugation (physicalFourierUnitary (H := ℂ) f)) := by
  refine (CompactSchwartzTest.denseRange_toLp 2 (by norm_num)).induction_on f
    (isClosed_eq (physicalFourierUnitary.continuous.comp sobolevL2Conjugation.continuous)
      (physicalFourierReflection.continuous.comp
        (sobolevL2Conjugation.continuous.comp physicalFourierUnitary.continuous))) ?_
  intro φ
  rw [sobolevL2Conjugation_compactTest]
  apply Lp.ext
  have hc := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae
    (sobolevL2Conjugation_ae (physicalFourierUnitary (H := ℂ) (CompactSchwartzTest.toLp 2 φ)))
  have hf := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae
    (physicalFourier_schwartz_ae φ.val)
  filter_upwards [physicalFourier_schwartz_ae φ.conj.val,
    physicalFourierReflection_ae
      (sobolevL2Conjugation (physicalFourierUnitary (H := ℂ) (CompactSchwartzTest.toLp 2 φ))),
    hc, hf] with x hleft href hconj hfourier
  simp only [CompactSchwartzTest.toLp, SchwartzMap.toLpCLM_apply] at hleft href hconj hfourier ⊢
  rw [hleft, href, hconj, hfourier]
  exact physicalFourierIntegral_conjugate φ.val x

theorem momentumBallProjection_conjugation_reflection (L : ℝ) (f : Spatial.OnePhonon) :
    physicalFourierReflection (sobolevL2Conjugation (momentumBallProjection L f)) =
      momentumBallProjection L (physicalFourierReflection (sobolevL2Conjugation f)) := by
  apply Lp.ext
  have hc := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae
    (sobolevL2Conjugation_ae (momentumBallProjection L f))
  have hm := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae
    (momentumBallProjection_ae L f)
  have hf := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae
    (sobolevL2Conjugation_ae f)
  filter_upwards [physicalFourierReflection_ae (sobolevL2Conjugation (momentumBallProjection L f)),
    momentumBallProjection_ae L (physicalFourierReflection (sobolevL2Conjugation f)),
    physicalFourierReflection_ae (sobolevL2Conjugation f), hc, hm, hf]
    with x hleft hright href hconj hmul hfconj
  rw [hleft, hconj, hmul, hright, href, hfconj]
  unfold momentumBallIndicator
  simp only [norm_neg]
  split_ifs <;> simp

/-- The actual sharp Fourier cutoff commutes with pointwise complex conjugation. -/
theorem sharpFourierCutoff_conjugation (L : ℝ) (f : Spatial.OnePhonon) :
    sobolevL2Conjugation (sharpFourierCutoff L f) =
      sharpFourierCutoff L (sobolevL2Conjugation f) := by
  apply (physicalFourierUnitary (H := ℂ)).injective
  rw [physicalFourier_conjugation_reflection, physicalFourier_sharpFourierCutoff,
    momentumBallProjection_conjugation_reflection, physicalFourier_sharpFourierCutoff,
    physicalFourier_conjugation_reflection]

theorem sobolevL2Conjugation_realFieldInclusion (f : F) :
    sobolevL2Conjugation (hessianRealFieldInclusion f) = hessianRealFieldInclusion f := by
  apply Lp.ext
  filter_upwards [sobolevL2Conjugation_ae (hessianRealFieldInclusion f),
    hessianRealFieldInclusion_ae f] with x hc hf
  rw [hc, hf]
  exact Complex.conj_ofReal _

theorem realFieldInclusion_realPart_of_conjugation (f : Spatial.OnePhonon)
    (hf : sobolevL2Conjugation f=f) :
    hessianRealFieldInclusion (complexFieldRealPart f)=f := by
  apply Lp.ext
  have hc := sobolevL2Conjugation_ae f
  rw [hf] at hc
  filter_upwards [hessianRealFieldInclusion_ae (complexFieldRealPart f),
    complexFieldRealPart_ae f, hc] with x hi hr hx
  rw [hi, hr]
  have him := congrArg Complex.im hx
  change (f x).im = -(f x).im at him
  have hz : (f x).im=0 := by linarith
  apply Complex.ext <;> simp [hz]

/-- The real sharp cutoff on the actual real field space. -/
def sharpFourierCutoffReal (L : ℝ) : F →L[ℝ] F :=
  complexFieldRealPart.comp ((sharpFourierCutoff L).restrictScalars ℝ |>.comp hessianRealFieldInclusion)

theorem sharpFourierCutoffReal_inclusion (L : ℝ) (f : F) :
    hessianRealFieldInclusion (sharpFourierCutoffReal L f) =
      sharpFourierCutoff L (hessianRealFieldInclusion f) := by
  apply realFieldInclusion_realPart_of_conjugation
  change sobolevL2Conjugation (sharpFourierCutoff L (hessianRealFieldInclusion f)) =
    sharpFourierCutoff L (hessianRealFieldInclusion f)
  rw [sharpFourierCutoff_conjugation, sobolevL2Conjugation_realFieldInclusion]

theorem momentumBallProjection_isSymmetric (L : ℝ) :
    (momentumBallProjection L).IsSymmetric := by
  intro f g
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [momentumBallProjection_ae L f, momentumBallProjection_ae L g]
    with k hf hg
  change ⟪(momentumBallProjection L f) k, g k⟫_ℂ =
    ⟪f k, (momentumBallProjection L g) k⟫_ℂ
  rw [hf, hg]
  unfold momentumBallIndicator
  split_ifs <;> simp

theorem sharpFourierCutoff_isSymmetric (L : ℝ) :
    (sharpFourierCutoff L).IsSymmetric := by
  intro f g
  calc
    ⟪sharpFourierCutoff L f, g⟫_ℂ =
        ⟪physicalFourierUnitary (H := ℂ) (sharpFourierCutoff L f),
          physicalFourierUnitary (H := ℂ) g⟫_ℂ :=
      ((physicalFourierUnitary (H := ℂ)).inner_map_map _ _).symm
    _ = ⟪physicalFourierUnitary (H := ℂ) f,
        physicalFourierUnitary (H := ℂ) (sharpFourierCutoff L g)⟫_ℂ := by
      rw [physicalFourier_sharpFourierCutoff, physicalFourier_sharpFourierCutoff]
      exact momentumBallProjection_isSymmetric L _ _
    _ = ⟪f, sharpFourierCutoff L g⟫_ℂ :=
      (physicalFourierUnitary (H := ℂ)).inner_map_map _ _

theorem sharpFourierCutoff_adjoint (L : ℝ) :
    (sharpFourierCutoff L).adjoint = sharpFourierCutoff L :=
  (sharpFourierCutoff_isSymmetric L).clm_adjoint_eq

theorem sharpFourierCutoffReal_isSymmetric (L : ℝ) :
    (sharpFourierCutoffReal L).IsSymmetric := by
  intro f g
  have h := sharpFourierCutoff_isSymmetric L
    (hessianRealFieldInclusion f) (hessianRealFieldInclusion g)
  change ⟪sharpFourierCutoff L (hessianRealFieldInclusion f), hessianRealFieldInclusion g⟫_ℂ =
    ⟪hessianRealFieldInclusion f, sharpFourierCutoff L (hessianRealFieldInclusion g)⟫_ℂ at h
  rw [← sharpFourierCutoffReal_inclusion, ← sharpFourierCutoffReal_inclusion,
    hessianRealFieldInclusion_inner, hessianRealFieldInclusion_inner] at h
  exact Complex.ofReal_injective h

end Spatial.Analysis

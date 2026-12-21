module

public import StrongCoupling.Spatial.Analysis.L2Quotient
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
The normalized real-line Fourier equivalence, a component of
`lem:v5-osc-fourier` (`RealLineFourierTransform`). All spaces below use
Lebesgue measure on ℝ, whose real dimension is one.

The simultaneous compact-test approximation and the ordinary Fourier-integral
representatives for general L¹ ∩ L² functions remain separate obligations.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open Spatial.Analysis
open scoped Topology InnerProductSpace ENNReal FourierTransform

namespace RealLineFourier

lemma scale_integral (a : ℝ) (ha : a ≠ 0) (f : ℝ → ℝ) (hf : StronglyMeasurable f) :
    (∫ x, f (a • x)) = |a⁻¹| * ∫ x, f x := by
  have hm := Measure.map_addHaar_smul (volume : Measure ℝ) ha
  simp only [Module.finrank_self, pow_one] at hm
  calc
    _ = ∫ x, f x ∂Measure.map (fun x : ℝ => a • x) volume :=
      (integral_map (measurable_const_smul a).aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by rw [hm,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _)];rfl

section Dilation

def dilationAmplitude (a : ℝ) : ℝ := a^(-(1 : ℝ)/2)
def dilationRepresentative (a : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ :=
  fun p => (dilationAmplitude a : ℂ) • v (a⁻¹ • p)

lemma dilationRepresentative_stronglyMeasurable (a : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    StronglyMeasurable (dilationRepresentative a v) := by
  unfold dilationRepresentative
  exact ((Lp.stronglyMeasurable v).comp_measurable
    (measurable_const_smul a⁻¹)).const_smul (dilationAmplitude a : ℂ)

lemma dilationAmplitude_sq (a : ℝ) (ha : 0 < a) :
    dilationAmplitude a ^ 2 * a = 1 := by
  unfold dilationAmplitude
  rw [← Real.rpow_natCast,← Real.rpow_mul ha.le]
  norm_num
  rw [Real.rpow_neg_one]
  exact inv_mul_cancel₀ (ne_of_gt ha)

lemma dilationRepresentative_integrable_sq (a : ℝ) (ha : 0 < a)
    (v : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun p => ‖dilationRepresentative a v p‖^2) := by
  have hv : Integrable (fun p : ℝ => ‖v p‖^2) := by
    have h := (Lp.memLp v).norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,memLp_one_iff_integrable] using h
  have hm := Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero (ne_of_gt ha))
  have hvmap : Integrable (fun p : ℝ => ‖v p‖^2)
      (Measure.map (fun p : ℝ => a⁻¹ • p) volume) := by
    rw [hm]
    exact hv.smul_measure ENNReal.ofReal_ne_top
  have hc := hvmap.comp_aemeasurable (measurable_const_smul a⁻¹).aemeasurable
  have h := hc.const_mul (dilationAmplitude a ^ 2)
  simpa only [dilationRepresentative,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    mul_comm (dilationAmplitude a ^ 2),Function.comp_def] using h

lemma dilationRepresentative_integral_sq (a : ℝ) (ha : 0 < a)
    (v : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ p, ‖dilationRepresentative a v p‖^2) = ∫ p, ‖v p‖^2 := by
  simp only [dilationRepresentative,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [integral_const_mul,scale_integral a⁻¹ (inv_ne_zero (ne_of_gt ha))
    (fun p => ‖v p‖^2) ((Lp.stronglyMeasurable v).norm.pow 2)]
  rw [inv_inv,abs_of_nonneg ha.le,← mul_assoc,dilationAmplitude_sq a ha,one_mul]

def dilationClass (a : ℝ) (ha : 0 < a) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  l2Class (dilationRepresentative_stronglyMeasurable a v).aestronglyMeasurable
    (dilationRepresentative_integrable_sq a ha v)

lemma dilationClass_ae (a : ℝ) (ha : 0 < a) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    dilationClass a ha v =ᵐ[volume] dilationRepresentative a v :=
  l2Class_ae _ _

lemma dilationClass_norm (a : ℝ) (ha : 0 < a) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖dilationClass a ha v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [l2_norm_sq (𝕜 := ℂ),l2_norm_sq (𝕜 := ℂ)]
  exact (integral_congr_ae ((dilationClass_ae a ha v).mono
    (fun _ hx => congrArg (fun v : ℂ => ‖v‖^2) hx))).trans (dilationRepresentative_integral_sq a ha v)

lemma dilationClass_add (a : ℝ) (ha : 0 < a) (u v : Lp ℂ 2 (volume : Measure ℝ)) :
    dilationClass a ha (u+v) = dilationClass a ha u + dilationClass a ha v := by
  apply Lp.ext
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero (ne_of_gt ha))
  filter_upwards [dilationClass_ae a ha (u+v),dilationClass_ae a ha u,dilationClass_ae a ha v,
    Lp.coeFn_add (dilationClass a ha u) (dilationClass a ha v),hq.ae (Lp.coeFn_add u v)] with p hs hu hv hc hsum
  rw [hc,Pi.add_apply,hs,hu,hv]
  change (dilationAmplitude a : ℂ) • (u+v) (a⁻¹ • p) =
    (dilationAmplitude a : ℂ) • u (a⁻¹ • p) + (dilationAmplitude a : ℂ) • v (a⁻¹ • p)
  rw [hsum,Pi.add_apply,smul_add]

lemma dilationClass_smul (a : ℝ) (ha : 0 < a) (c : ℂ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    dilationClass a ha (c • u) = c • dilationClass a ha u := by
  apply Lp.ext
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero (ne_of_gt ha))
  filter_upwards [dilationClass_ae a ha (c • u),dilationClass_ae a ha u,
    Lp.coeFn_smul c (dilationClass a ha u),hq.ae (Lp.coeFn_smul c u)] with p hs hu hc hsmul
  rw [hc,Pi.smul_apply,hs,hu]
  change (dilationAmplitude a : ℂ) • (c • u) (a⁻¹ • p) = c • ((dilationAmplitude a : ℂ) • u (a⁻¹ • p))
  rw [hsmul,Pi.smul_apply,smul_comm]

def dilationIsometry (a : ℝ) (ha : 0 < a) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toLinearMap := {toFun := dilationClass a ha,map_add' := dilationClass_add a ha,map_smul' := dilationClass_smul a ha}
  norm_map' := dilationClass_norm a ha

lemma dilationAmplitude_inv (a : ℝ) (ha : 0 < a) :
    dilationAmplitude a⁻¹ = (dilationAmplitude a)⁻¹ :=
  Real.inv_rpow ha.le _

lemma dilationClass_inverse (a : ℝ) (ha : 0 < a) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    dilationClass a ha (dilationClass a⁻¹ (inv_pos.mpr ha) u) = u := by
  apply Lp.ext
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero (ne_of_gt ha))
  filter_upwards [dilationClass_ae a ha (dilationClass a⁻¹ (inv_pos.mpr ha) u),
    hq.ae (dilationClass_ae a⁻¹ (inv_pos.mpr ha) u)] with p hout hin
  rw [hout]
  change (dilationAmplitude a : ℂ) • dilationClass a⁻¹ (inv_pos.mpr ha) u (a⁻¹ • p) = u p
  rw [hin]
  change (dilationAmplitude a : ℂ) • ((dilationAmplitude a⁻¹ : ℂ) • u ((a⁻¹)⁻¹ • (a⁻¹ • p))) = u p
  have hscale : (a⁻¹)⁻¹ • (a⁻¹ • p) = p := by rw [inv_inv,smul_smul,mul_inv_cancel₀ (ne_of_gt ha),one_smul]
  have hA : dilationAmplitude a ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ha _)
  rw [hscale,smul_smul,dilationAmplitude_inv a ha,← Complex.ofReal_mul,
    mul_inv_cancel₀ hA,Complex.ofReal_one,one_smul]

lemma dilationClass_inverse_right (a : ℝ) (ha : 0 < a) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    dilationClass a⁻¹ (inv_pos.mpr ha) (dilationClass a ha u) = u := by
  simpa only [inv_inv] using dilationClass_inverse a⁻¹ (inv_pos.mpr ha) u

def dilationUnitary (a : ℝ) (ha : 0 < a) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearIsometryEquiv.ofSurjective (dilationIsometry a ha)
    (fun u => ⟨dilationClass a⁻¹ (inv_pos.mpr ha) u,dilationClass_inverse a ha u⟩)

lemma dilationUnitary_symm (a : ℝ) (ha : 0 < a) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (dilationUnitary a ha).symm u = dilationClass a⁻¹ (inv_pos.mpr ha) u := by
  apply (dilationUnitary a ha).injective
  exact ((dilationUnitary a ha).apply_symm_apply u).trans (dilationClass_inverse a ha u).symm

/-- Frequency dilation on the canonical L² space, with the one-dimensional amplitude. -/
lemma dilationUnitary_ae (a : ℝ) (ha : 0 < a)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    dilationUnitary a ha u =ᵐ[volume]
      (fun k => ((a ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) • u (k / a)) := by
  change dilationClass a ha u =ᵐ[volume] _
  filter_upwards [dilationClass_ae a ha u] with k hk
  rw [hk]
  unfold dilationRepresentative dilationAmplitude
  simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]

lemma dilationAmplitude_inv_eq (a : ℝ) (ha : 0 < a) :
    dilationAmplitude a⁻¹ = a ^ ((1 : ℝ) / 2) := by
  rw [dilationAmplitude, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
  congr 1
  norm_num

lemma dilationUnitary_symm_ae (a : ℝ) (ha : 0 < a)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (dilationUnitary a ha).symm u =ᵐ[volume]
      (fun x => ((a ^ ((1 : ℝ) / 2) : ℝ) : ℂ) • u (a * x)) := by
  rw [dilationUnitary_symm]
  filter_upwards [dilationClass_ae a⁻¹ (inv_pos.mpr ha) u] with x hx
  rw [hx]
  unfold dilationRepresentative
  rw [dilationAmplitude_inv_eq a ha, inv_inv]
  rfl

def spatialScale (a : ℝ) (ha : a ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ) (Units.mk0 a ha)

lemma spatialScale_apply (a : ℝ) (ha : a ≠ 0) (p : ℝ) : spatialScale a ha p = a • p := rfl

def schwartzDilation (a : ℝ) (ha : 0 < a) (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  (dilationAmplitude a : ℂ) •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (spatialScale a⁻¹ (inv_ne_zero (ne_of_gt ha)))) f

lemma schwartzDilation_apply (a : ℝ) (ha : 0 < a) (f : SchwartzMap ℝ ℂ) (p : ℝ) :
    schwartzDilation a ha f p = (dilationAmplitude a : ℂ) • f (a⁻¹ • p) := rfl

lemma dilationUnitary_schwartz (a : ℝ) (ha : 0 < a) (f : SchwartzMap ℝ ℂ) :
    dilationUnitary a ha (f.toLp 2) = (schwartzDilation a ha f).toLp 2 := by
  apply Lp.ext
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero (ne_of_gt ha))
  filter_upwards [dilationClass_ae a ha (f.toLp 2),hq.ae (f.coeFn_toLp 2 (volume : Measure ℝ)),
    (schwartzDilation a ha f).coeFn_toLp 2 (volume : Measure ℝ)] with p hd hf hs
  change dilationClass a ha (f.toLp 2) p = _
  rw [hd,hs]
  change (dilationAmplitude a : ℂ) • (f.toLp 2 (volume : Measure ℝ)) (a⁻¹ • p) = _
  rw [hf]
  rfl

lemma scale_integral_vector (a : ℝ) (ha : a ≠ 0) (f : ℝ → ℂ) (hf : StronglyMeasurable f) :
    (∫ x, f (a • x)) = (↑|a⁻¹| : ℂ) • ∫ x, f x := by
  have hm := Measure.map_addHaar_smul (volume : Measure ℝ) ha
  simp only [Module.finrank_self, pow_one] at hm
  calc
    _ = ∫ x, f x ∂Measure.map (fun x : ℝ => a • x) volume :=
      (integral_map (measurable_const_smul a).aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by
      rw [hm,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl

lemma dilationAmplitude_inverse_jacobian (a : ℝ) (ha : 0 < a) :
    dilationAmplitude a⁻¹ * |a⁻¹| = dilationAmplitude a := by
  rw [dilationAmplitude_inv a ha,abs_of_nonneg (inv_nonneg.mpr ha.le)]
  have hA : dilationAmplitude a ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ha _)
  field_simp [hA,ne_of_gt ha]
  nlinarith [dilationAmplitude_sq a ha]

end Dilation
lemma physicalFourierScale_pos : 0 < (2 : ℝ)*Real.pi := mul_pos (by norm_num) Real.pi_pos

def physicalPhase (k x : ℝ) : ℂ := Complex.exp ((↑(-⟪x,k⟫_ℝ) : ℂ)*Complex.I)

section PhysicalFourier

def physicalFourierUnitary : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).trans (dilationUnitary (2*Real.pi) physicalFourierScale_pos)

def schwartzPhysicalFourier (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  schwartzDilation (2*Real.pi) physicalFourierScale_pos (𝓕 f)

def physicalFourierIntegral (f : ℝ → ℂ) (p : ℝ) : ℂ :=
  (dilationAmplitude (2*Real.pi) : ℂ) • ∫ x, physicalPhase p x • f x

lemma physicalFourier_schwartz (f : SchwartzMap ℝ ℂ) :
    physicalFourierUnitary (f.toLp 2) = (schwartzPhysicalFourier f).toLp 2 := by
  change dilationUnitary (2*Real.pi) physicalFourierScale_pos (𝓕 (f.toLp 2)) = _
  rw [SchwartzMap.toLp_fourier_eq,dilationUnitary_schwartz]
  rfl

lemma schwartzPhysicalFourier_apply (f : SchwartzMap ℝ ℂ) (p : ℝ) :
    schwartzPhysicalFourier f p = physicalFourierIntegral f p := by
  rw [schwartzPhysicalFourier,schwartzDilation_apply]
  change (dilationAmplitude (2*Real.pi) : ℂ) • 𝓕 (f : ℝ → ℂ) ((2*Real.pi)⁻¹ • p) = _
  rw [Real.fourier_eq']
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    have he : -2*Real.pi*⟪x,(2*Real.pi)⁻¹ • p⟫_ℝ = -⟪x,p⟫_ℝ := by
      rw [inner_smul_right]
      field_simp
    change Complex.exp ((↑(-2*Real.pi*⟪x,(2*Real.pi)⁻¹ • p⟫_ℝ) : ℂ)*Complex.I) • f x =
      physicalPhase p x • f x
    rw [he]
    rfl)
def schwartzPhysicalFourierInv (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  𝓕⁻ (schwartzDilation (2*Real.pi)⁻¹ (inv_pos.mpr physicalFourierScale_pos) f)

lemma physicalFourierInv_schwartz (f : SchwartzMap ℝ ℂ) :
    physicalFourierUnitary.symm (f.toLp 2) = (schwartzPhysicalFourierInv f).toLp 2 := by
  change (Lp.fourierTransformₗᵢ ℝ ℂ).symm
    ((dilationUnitary (2*Real.pi) physicalFourierScale_pos).symm (f.toLp 2)) = _
  rw [dilationUnitary_symm]
  change 𝓕⁻ (dilationUnitary (2*Real.pi)⁻¹ (inv_pos.mpr physicalFourierScale_pos) (f.toLp 2)) = _
  rw [dilationUnitary_schwartz,SchwartzMap.toLp_fourierInv_eq]
  rfl

def physicalFourierInvIntegral (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (dilationAmplitude (2*Real.pi) : ℂ) • ∫ p, physicalPhase (-x) p • f p

lemma schwartzPhysicalFourierInv_apply (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    schwartzPhysicalFourierInv f x = physicalFourierInvIntegral f x := by
  unfold schwartzPhysicalFourierInv
  rw [SchwartzMap.fourierInv_coe]
  rw [Real.fourierInv_eq']
  have he : (fun p => Complex.exp ((↑(2*Real.pi*⟪p,x⟫_ℝ) : ℂ)*Complex.I) •
      schwartzDilation (2*Real.pi)⁻¹ (inv_pos.mpr physicalFourierScale_pos) f p) =
      fun p => (dilationAmplitude (2*Real.pi)⁻¹ : ℂ) •
        (physicalPhase (-x) ((2*Real.pi) • p) • f ((2*Real.pi) • p)) := by
    funext p
    rw [schwartzDilation_apply,inv_inv]
    simp only [physicalPhase,inner_neg_right,neg_neg,inner_smul_left,conj_trivial]
    exact smul_comm _ _ _
  rw [he,integral_smul,scale_integral_vector (2*Real.pi) (ne_of_gt physicalFourierScale_pos)
    (fun p => physicalPhase (-x) p • f p) (by
      apply Continuous.stronglyMeasurable
      unfold physicalPhase
      fun_prop),
    smul_smul,← Complex.ofReal_mul,dilationAmplitude_inverse_jacobian (2*Real.pi) physicalFourierScale_pos]
  rfl

lemma physicalFourier_schwartz_ae (f : SchwartzMap ℝ ℂ) :
    physicalFourierUnitary (f.toLp 2) =ᵐ[volume] physicalFourierIntegral f := by
  rw [physicalFourier_schwartz]
  filter_upwards [(schwartzPhysicalFourier f).coeFn_toLp 2 (volume : Measure ℝ)] with p hp
  exact hp.trans (schwartzPhysicalFourier_apply f p)

lemma physicalFourierInv_schwartz_ae (f : SchwartzMap ℝ ℂ) :
    physicalFourierUnitary.symm (f.toLp 2) =ᵐ[volume] physicalFourierInvIntegral f := by
  rw [physicalFourierInv_schwartz]
  filter_upwards [(schwartzPhysicalFourierInv f).coeFn_toLp 2 (volume : Measure ℝ)] with x hx
  exact hx.trans (schwartzPhysicalFourierInv_apply f x)

end PhysicalFourier


end RealLineFourier

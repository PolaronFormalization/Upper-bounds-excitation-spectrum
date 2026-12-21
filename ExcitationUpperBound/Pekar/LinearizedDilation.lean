import ExcitationUpperBound.Pekar.UnitChoquardProfile
import ExcitationUpperBound.Analysis.Sobolev.SobolevRealCoordinates

/-! Real weak-test transport for the physical-to-unit Choquard scaling.
This restricts the existing complex Sobolev dilation; no new Sobolev carrier
or assumed linearized equation is introduced. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

private lemma dilation_fixed_conjugation (a : ℝ) (ha : 0 < a)
    (u : Spatial.OnePhonon) (hu : ∀ᵐ x ∂volume, (u x).im = 0) :
    sobolevL2Conjugation (dilationUnitary a ha u) = dilationUnitary a ha u := by
  apply Lp.ext
  have hr := (Measure.quasiMeasurePreserving_smul
    (volume : Measure Spatial.EuclideanSpace3) (inv_ne_zero ha.ne')).ae hu
  filter_upwards [sobolevL2Conjugation_ae (dilationUnitary a ha u),
    dilationClass_ae a ha u, hr] with x hc hd hx
  rw [hc]
  change star (dilationClass a ha u x) = dilationClass a ha u x
  rw [hd]
  change star ((dilationAmplitude a : ℂ) • u (a⁻¹ • x)) =
    (dilationAmplitude a : ℂ) • u (a⁻¹ • x)
  apply Complex.ext <;>
    simp [smul_eq_mul, Complex.mul_im, hx]

private lemma sobolevDilation_mem_realGraph (a : ℝ) (ha : 0 < a)
    (g : SobolevRealWeakSpace 1) :
    (sobolevDilation a ha (SobolevRealWeakSpace.toComplex g)).val ∈
      sobolevRealWeakGraph 1 := by
  apply (mem_sobolevRealWeakGraph_iff _).mpr
  refine ⟨(sobolevDilation a ha (SobolevRealWeakSpace.toComplex g)).property, ?_⟩
  intro β
  have hfix (γ : SobolevMultiIndex 1) := dilation_fixed_conjugation a ha
    (g.val γ) (SobolevRealWeakSpace.coordinate_ae_real g γ)
  obtain ⟨o, rfl⟩ := sobolevOrderOneIndexEquiv.surjective β
  cases o with
  | none =>
    change sobolevL2Conjugation
      ((sobolevDilation a ha (SobolevRealWeakSpace.toComplex g)).val (SobolevMultiIndex.zero 1)) =
      (sobolevDilation a ha (SobolevRealWeakSpace.toComplex g)).val (SobolevMultiIndex.zero 1)
    rw [sobolevDilation_zeroth]
    exact hfix _
  | some j =>
    change sobolevL2Conjugation
      ((sobolevDilation a ha (SobolevRealWeakSpace.toComplex g)).val (sobolevFirstIndex j)) =
      (sobolevDilation a ha (SobolevRealWeakSpace.toComplex g)).val (sobolevFirstIndex j)
    rw [sobolevDilation_first, map_smul]
    exact congrArg (fun v : Spatial.OnePhonon => a⁻¹ • v) (hfix _)

/-- Existing unitary L² dilation on the actual real H¹ graph. -/
def sobolevRealDilation (a : ℝ) (ha : 0 < a)
    (g : SobolevRealWeakSpace 1) : SobolevRealWeakSpace 1 :=
  ⟨(sobolevDilation a ha (SobolevRealWeakSpace.toComplex g)).val,
    sobolevDilation_mem_realGraph a ha g⟩

@[simp] theorem sobolevRealDilation_toComplex (a : ℝ) (ha : 0 < a)
    (g : SobolevRealWeakSpace 1) :
    SobolevRealWeakSpace.toComplex (sobolevRealDilation a ha g) =
      sobolevDilation a ha (SobolevRealWeakSpace.toComplex g) := rfl

private lemma sobolevDilation_real_smul (a : ℝ) (ha : 0 < a)
    (c : ℝ) (g : SobolevWeakSpace 1) :
    sobolevDilation a ha (c • g) = c • sobolevDilation a ha g := by
  apply sobolevWeakSpace_zeroth_injective 1
  simp only [sobolevDilation_zeroth]
  have hcoord (v : SobolevWeakSpace 1) :
      (c • v).val (SobolevMultiIndex.zero 1) =
        c • v.val (SobolevMultiIndex.zero 1) :=
    (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).map_smul_of_tower c v
  rw [hcoord, hcoord, sobolevDilation_zeroth]
  exact (dilationUnitary a ha (H := ℂ)).toLinearIsometry.toContinuousLinearMap.map_smul_of_tower
    c (g.val (SobolevMultiIndex.zero 1))

@[simp] theorem sobolevRealDilation_smul (a : ℝ) (ha : 0 < a)
    (c : ℝ) (g : SobolevRealWeakSpace 1) :
    sobolevRealDilation a ha (c • g) = c • sobolevRealDilation a ha g := by
  apply Subtype.ext
  change (sobolevDilation a ha (c • SobolevRealWeakSpace.toComplex g)).val =
    (c • sobolevDilation a ha (SobolevRealWeakSpace.toComplex g)).val
  exact congrArg (fun v : SobolevWeakSpace 1 => v.val) (sobolevDilation_real_smul a ha c
    (SobolevRealWeakSpace.toComplex g))

@[simp] theorem sobolevRealDilation_inverse (a : ℝ) (ha : 0 < a)
    (g : SobolevRealWeakSpace 1) :
    sobolevRealDilation a ha (sobolevRealDilation a⁻¹ (inv_pos.mpr ha) g) = g := by
  apply Subtype.ext
  change (sobolevDilation a ha (sobolevDilation a⁻¹ (inv_pos.mpr ha)
    (SobolevRealWeakSpace.toComplex g))).val = (SobolevRealWeakSpace.toComplex g).val
  exact congrArg (fun v : SobolevWeakSpace 1 => v.val) (sobolevDilation_inverse a ha
    (SobolevRealWeakSpace.toComplex g))

/-- The literal amplitude converting ψ to Q in the linearized direction. -/
def pekarUnitLinearizedTransportFactor : ℝ :=
  pekarUnitChoquardAmplitude / dilationAmplitude pekarUnitChoquardScale

lemma pekarUnitLinearizedTransportFactor_pos : 0 < pekarUnitLinearizedTransportFactor := by
  exact div_pos pekarUnitChoquardAmplitude_pos
    (Real.rpow_pos_of_pos pekarUnitChoquardScale_pos _)

/-- The same amplitude and length transport used to define Q, on real tests. -/
def pekarUnitLinearizedTransport (h : SobolevRealWeakSpace 1) : SobolevRealWeakSpace 1 :=
  pekarUnitLinearizedTransportFactor •
    sobolevRealDilation pekarUnitChoquardScale pekarUnitChoquardScale_pos h

/-- Explicit inverse, ensuring that the normalized weak tests exhaust H¹. -/
def pekarUnitLinearizedTransportInverse (h : SobolevRealWeakSpace 1) : SobolevRealWeakSpace 1 :=
  pekarUnitLinearizedTransportFactor⁻¹ •
    sobolevRealDilation pekarUnitChoquardScale⁻¹ (inv_pos.mpr pekarUnitChoquardScale_pos) h

theorem pekarUnitLinearizedTransport_left_inverse :
    Function.LeftInverse pekarUnitLinearizedTransportInverse pekarUnitLinearizedTransport := by
  intro h
  unfold pekarUnitLinearizedTransportInverse pekarUnitLinearizedTransport
  rw [sobolevRealDilation_smul, smul_smul,
    inv_mul_cancel₀ pekarUnitLinearizedTransportFactor_pos.ne', one_smul]
  simpa only [inv_inv] using sobolevRealDilation_inverse pekarUnitChoquardScale⁻¹
    (inv_pos.mpr pekarUnitChoquardScale_pos) h

theorem pekarUnitLinearizedTransport_right_inverse :
    Function.RightInverse pekarUnitLinearizedTransportInverse pekarUnitLinearizedTransport := by
  intro h
  unfold pekarUnitLinearizedTransportInverse pekarUnitLinearizedTransport
  rw [sobolevRealDilation_smul, smul_smul,
    mul_inv_cancel₀ pekarUnitLinearizedTransportFactor_pos.ne', one_smul,
    sobolevRealDilation_inverse]

theorem pekarUnitLinearizedTransport_bijective : Function.Bijective pekarUnitLinearizedTransport :=
  ⟨pekarUnitLinearizedTransport_left_inverse.injective,
    pekarUnitLinearizedTransport_right_inverse.surjective⟩

/-- The reference really is sent to the chosen normalized profile. -/
theorem pekarUnitLinearizedTransport_reference :
    SobolevRealWeakSpace.toComplex (pekarUnitLinearizedTransport pekarCenteredRealMinimizer) =
      pekarUnitChoquard := by
  apply Subtype.ext
  rfl

end Spatial.Analysis

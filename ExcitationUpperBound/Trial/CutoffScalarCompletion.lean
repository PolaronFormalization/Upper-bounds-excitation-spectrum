import ExcitationUpperBound.Pekar.RieszPotentialL1
import ExcitationUpperBound.Analysis.CutoffRieszFieldCoefficients
import ExcitationUpperBound.Analysis.CutoffFieldReality
import ExcitationUpperBound.Analysis.SharpFourierCutoffConvergence
import ExcitationUpperBound.Trial.Momentum.MomentumDressing
import StrongCoupling.Spatial.Fock.FieldConjugation
import StrongCoupling.Spatial.Fock.MomentumCommutators

/-!
# The scalar cutoff potential in the dressed Pekar trial

The imaginary momentum dressing contributes no real interaction shift.
The actual cutoff scalar converges in L¹ after multiplication by the
Pekar electron, to the negative Coulomb term in its electron equation.
-/

noncomputable section
set_option autoImplicit false

namespace Spatial

open MeasureTheory Filter Analysis Bosons
open scoped Topology InnerProductSpace

private theorem complex_inner_swap_of_im_zero (f h : Spatial.Bosons.OneBoson)
    (him : (⟪h, f⟫_ℂ).im = 0) : ⟪f, h⟫_ℂ = ⟪h, f⟫_ℂ := by
  calc
    ⟪f, h⟫_ℂ = starRingEnd ℂ ⟪h, f⟫_ℂ := (inner_conj_symm f h).symm
    _ = ⟪h, f⟫_ℂ := by
      apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im, him, neg_zero]

theorem fieldConjugationShift_negative_imaginary
    (a : ℝ) (φ η h : Spatial.Bosons.OneBoson)
    (hφ : (⟪h, φ⟫_ℂ).im = 0) (hη : (⟪h, η⟫_ℂ).im = 0) :
    fieldConjugationShift ((a : ℂ) • (φ - Complex.I • η)) h =
      (2 * (a : ℂ)) * ⟪h, φ⟫_ℂ := by
  simp only [fieldConjugationShift, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, Complex.conj_ofReal, Complex.conj_I,
    complex_inner_swap_of_im_zero φ h hφ, complex_inner_swap_of_im_zero η h hη]
  ring

theorem ordinaryFieldHalfMap_real_smul_smearing (a : ℝ) (f : Spatial.Bosons.OneBoson)
    (u : PhononNumberFormGraph) :
    ordinaryFieldHalfMap ((a : ℂ) • f) u = (a : ℂ) • ordinaryFieldHalfMap f u := by
  simp only [← fiberOrdinaryField_eq, commutatorAnnihilator_smul_coefficient,
    commutatorCreator_smul_coefficient, Complex.conj_ofReal, smul_add]

theorem ordinaryFieldHalfMap_add_smearing (f h : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    ordinaryFieldHalfMap (f + h) u = ordinaryFieldHalfMap f u + ordinaryFieldHalfMap h u := by
  simp only [← fiberOrdinaryField_eq, fiberOrdinaryAnnihilator_add_kernel,
    fiberOrdinaryCreator_add_kernel]
  abel

local notation "cv" => dilationAmplitude (2 * Real.pi)

theorem pekarCutoffDressing_scalar (α : ℝ) (P x : Spatial.EuclideanSpace3)
    (L : ℝ) (hL : 0 < L) :
    fieldConjugationShift (pekarCoherentDisplacement α P)
      (oneBosonTranslation x (physicalInverseNormCutoffSmearing (-cv) L hL)) =
      (-2 * (α : ℂ)) * cutoffPacketPotential L hL (physicalFourierUnitary pekarChosenField) x := by
  let h := lpTranslation 2 x (physicalInverseNormCutoffSmearing (-cv) L hL)
  have hc := lpTranslation_conjugation_of_real _
    (physicalInverseNormCutoffSmearing_conjugation (-cv) L hL) x
  have he := realFieldInclusion_realPart_of_conjugation h hc
  have hφ : (⟪h, pekarChosenField⟫_ℂ).im = 0 := by
    rw [← he, ← pekarFieldOrdinaryWordL2_nil_inclusion, hessianRealFieldInclusion_inner]
    rfl
  have hη : (⟪h, hessianRealFieldInclusion (pekarMomentumCorrection α P)⟫_ℂ).im = 0 := by
    rw [← he, hessianRealFieldInclusion_inner]
    rfl
  change fieldConjugationShift
    ((α : ℂ) • (pekarChosenField - Complex.I •
      hessianRealFieldInclusion (pekarMomentumCorrection α P))) h = _
  rw [fieldConjugationShift_negative_imaginary α _ _ h hφ hη]
  change (2 * (α : ℂ)) * ⟪lpTranslation 2 x
    (physicalInverseNormCutoffSmearing (-cv) L hL), pekarChosenField⟫_ℂ = _
  rw [negativeCutoffSmearing_inner]
  ring

def pekarCutoffPotentialProductL1 (L : ℝ) :
    Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3) :=
  (-2 : ℂ) • pekarRieszProductL1 (sharpFourierCutoff L pekarChosenField)

theorem pekarCutoffPotentialProductL1_ae
    (α : ℝ) (hα : α ≠ 0) (P : Spatial.EuclideanSpace3) (L : ℝ) (hL : 0 < L) :
    pekarCutoffPotentialProductL1 L =ᵐ[volume] fun x =>
      ((α⁻¹ : ℝ) : ℂ) * fieldConjugationShift (pekarCoherentDisplacement α P)
        (oneBosonTranslation x (physicalInverseNormCutoffSmearing (-cv) L hL)) *
          pekarCenteredRepresentative x := by
  filter_upwards [Lp.coeFn_smul (-2 : ℂ)
      (pekarRieszProductL1 (sharpFourierCutoff L pekarChosenField)),
    pekarRieszProductL1_ae (sharpFourierCutoff L pekarChosenField),
    rieszSobolevOperator_sharpCutoff_ae L hL pekarChosenField] with x hs hp hr
  change ((-2 : ℂ) • pekarRieszProductL1 (sharpFourierCutoff L pekarChosenField)) x = _
  rw [hs, Pi.smul_apply, smul_eq_mul, hp, hr, pekarCutoffDressing_scalar]
  have hcancel : ((α⁻¹ : ℝ) : ℂ) * (α : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hα, Complex.ofReal_one]
  linear_combination 2 * cutoffPacketPotential L hL
    (physicalFourierUnitary pekarChosenField) x * pekarCenteredRepresentative x * hcancel

theorem pekarCutoffPotentialProductL1_tendsto :
    Tendsto (fun n : ℕ => pekarCutoffPotentialProductL1 ((n : ℝ) + 1)) atTop
      (𝓝 ((-2 : ℂ) • pekarRieszProductL1 pekarChosenField)) := by
  exact (((pekarRieszProductL1.continuous.tendsto pekarChosenField).comp
    (sharpFourierCutoff_nat_tendsto pekarChosenField)).const_smul (-2 : ℂ))

theorem pekarCutoffPotentialProductL1_scaled_ae
    (α : ℝ) (P : Spatial.EuclideanSpace3) (L : ℝ) (hL : 0 < L) :
    (fun x => (α : ℂ) * pekarCutoffPotentialProductL1 L x) =ᵐ[volume] fun x =>
      fieldConjugationShift (pekarCoherentDisplacement α P)
        (oneBosonTranslation x (physicalInverseNormCutoffSmearing (-cv) L hL)) *
          pekarCenteredRepresentative x := by
  filter_upwards [pekarCutoffPotentialProductL1_ae 1 one_ne_zero P L hL] with x hx
  rw [hx, pekarCutoffDressing_scalar, pekarCutoffDressing_scalar]
  norm_num
  ring

end Spatial

import ExcitationUpperBound.Energy.Cross.CrossFieldIdentification
import ExcitationUpperBound.Analysis.CutoffRieszFieldCoefficients
import ExcitationUpperBound.Analysis.SharpFourierCutoffReality
import ExcitationUpperBound.Analysis.SharpFourierCutoffConvergence

/-! Actual electron contraction of the finite-cutoff interaction.
The Bochner integral is exactly the sharp cutoff of the genuine Riesz
cross-density field, with the physical negative sign. -/

noncomputable section
set_option maxHeartbeats 400000

namespace Spatial

open Analysis Bosons MeasureTheory Filter
open scoped InnerProductSpace Topology

def pekarElectronCrossWeight (y x : Spatial.EuclideanSpace3) : ℝ :=
  (pekarCenteredRepresentative x).re*(pekarCenteredRepresentative (x+y)).re

theorem pekarElectronCrossWeight_complex (y x : Spatial.EuclideanSpace3) :
    (pekarElectronCrossWeight y x : ℂ)=
      ⟪pekarCenteredRepresentative x,pekarCenteredRepresentative (x+y)⟫_ℂ := by
  apply Complex.ext <;>
    simp only [pekarElectronCrossWeight, RCLike.inner_apply', Complex.star_def,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, pekarCenteredRepresentative_im,
      neg_zero, mul_zero, zero_mul, sub_zero, add_zero]

theorem pekarElectronCrossWeight_integrable (y : Spatial.EuclideanSpace3) :
    Integrable (pekarElectronCrossWeight y) volume := by
  have h := (pekarElectronAutocorrelation_integrand_integrable y).re
  apply h.congr
  exact Eventually.of_forall (fun x => by
    change (⟪pekarCenteredRepresentative x,pekarCenteredRepresentative (x+y)⟫_ℂ).re = _
    rw [← pekarElectronCrossWeight_complex]
    rfl)

theorem pekarElectronCrossWeight_continuous (y : Spatial.EuclideanSpace3) :
    Continuous (pekarElectronCrossWeight y) := by
  unfold pekarElectronCrossWeight
  exact (Complex.continuous_re.comp pekarCenteredRepresentative_contDiff.continuous).mul
    (Complex.continuous_re.comp
      (pekarCenteredRepresentative_contDiff.continuous.comp (continuous_id.add continuous_const)))

theorem pekarTranslatedRepresentative_ae (y : Spatial.EuclideanSpace3) :
    lpTranslation 2 (-y) (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) =ᵐ[volume]
      fun x => pekarCenteredRepresentative (x+y) := by
  have hp := (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) (-y)).quasiMeasurePreserving.ae
    pekarCenteredRepresentative_ae
  filter_upwards [lpTranslation_ae 2 (-y) (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)),hp]
    with x ht hp
  rw [ht,hp,sub_neg_eq_add]

/-- Exact scalar coefficient of the original cutoff field, with every
Fourier and Riesz normalization retained. -/
theorem pekarElectronCrossField_cutoff_pairing (L : ℝ) (hL : 0<L)
    (y : Spatial.EuclideanSpace3) (f : OnePhonon) :
    (∫ x, (pekarElectronCrossWeight y x : ℂ)*
      ⟪lpTranslation 2 x (physicalInverseNormCutoffSmearing (-dilationAmplitude (2*Real.pi)) L hL),f⟫_ℂ) =
      -⟪sharpFourierCutoff L (pekarElectronCrossField y),f⟫_ℂ := by
  have hs : ⟪sharpFourierCutoff L (pekarElectronCrossField y),f⟫_ℂ =
      ⟪pekarElectronCrossField y,sharpFourierCutoff L f⟫_ℂ :=
    sharpFourierCutoff_isSymmetric L _ _
  rw [hs, ← pekarElectronCrossField_adjoint y,
    ContinuousLinearMap.adjoint_inner_left, L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [pekarTranslatedRepresentative_ae y,
    hessianRieszProduct_ae pekarCenteredRepresentative pekarCenteredRepresentative_memLp_three
      (sharpFourierCutoff L f), rieszSobolevOperator_sharpCutoff_ae L hL f]
    with x hψ hprod hcut
  rw [negativeCutoffSmearing_inner, hψ, hprod, hcut]
  have hr (z : Spatial.EuclideanSpace3) : pekarCenteredRepresentative z =
      ((pekarCenteredRepresentative z).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simp only [Complex.ofReal_im, pekarCenteredRepresentative_im]
  simp only [RCLike.inner_apply', Complex.star_def, pekarElectronCrossWeight]
  rw [hr x,hr (x+y)]
  simp only [Complex.ofReal_re, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

theorem pekarElectronCutoffCrossField_integrable (L : ℝ) (hL : 0<L) (y : Spatial.EuclideanSpace3) :
    Integrable (fun x => pekarElectronCrossWeight y x •
      lpTranslation 2 x (physicalInverseNormCutoffSmearing (-dilationAmplitude (2*Real.pi)) L hL)) volume := by
  have hmeas : AEStronglyMeasurable (fun x => pekarElectronCrossWeight y x •
      lpTranslation 2 x (physicalInverseNormCutoffSmearing (-dilationAmplitude (2*Real.pi)) L hL)) volume :=
    ((pekarElectronCrossWeight_continuous y).smul
    (continuous_lpTranslation_orbit 2 (by norm_num)
      (physicalInverseNormCutoffSmearing (-dilationAmplitude (2*Real.pi)) L hL))).aestronglyMeasurable
  apply ((pekarElectronCrossWeight_integrable y).norm.mul_const
    ‖physicalInverseNormCutoffSmearing (-dilationAmplitude (2*Real.pi)) L hL‖).mono' hmeas
  exact Eventually.of_forall (fun x => by rw [norm_smul, LinearIsometry.norm_map])

/-- The literal Bochner field contraction equals minus C_L C_y. -/
theorem pekarElectronCutoffCrossField_integral (L : ℝ) (hL : 0<L) (y : Spatial.EuclideanSpace3) :
    (∫ x, pekarElectronCrossWeight y x •
      lpTranslation 2 x (physicalInverseNormCutoffSmearing (-dilationAmplitude (2*Real.pi)) L hL)) =
      -sharpFourierCutoff L (pekarElectronCrossField y) := by
  apply ext_inner_right ℂ
  intro f
  let A : OnePhonon →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap.comp
    ((innerSL ℂ f).restrictScalars ℝ)
  have hA (u : OnePhonon) : A u = ⟪u,f⟫_ℂ := by
    change starRingEnd ℂ ⟪f,u⟫_ℂ=⟪u,f⟫_ℂ
    exact inner_conj_symm _ _
  have hi := A.integral_comp_comm
    (pekarElectronCutoffCrossField_integrable L hL y)
  simp only [hA] at hi
  rw [← hi,inner_neg_left]
  calc
    _ = ∫ x, (pekarElectronCrossWeight y x : ℂ)*
        ⟪lpTranslation 2 x (physicalInverseNormCutoffSmearing (-dilationAmplitude (2*Real.pi)) L hL),f⟫_ℂ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by
        dsimp only
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_left]
        have hc : starRingEnd ℂ (pekarElectronCrossWeight y x : ℂ)=
            (pekarElectronCrossWeight y x : ℂ) := Complex.conj_ofReal _
        exact congrArg (fun c : ℂ => c*
          ⟪lpTranslation 2 x (physicalInverseNormCutoffSmearing (-dilationAmplitude (2*Real.pi)) L hL),f⟫_ℂ) hc)
    _ = _ := pekarElectronCrossField_cutoff_pairing L hL y f

theorem pekarElectronCutoffCrossField_tendsto (y : Spatial.EuclideanSpace3) :
    Tendsto (fun n : ℕ => sharpFourierCutoff ((n:ℝ)+1) (pekarElectronCrossField y))
      atTop (𝓝 (pekarElectronCrossField y)) :=
  sharpFourierCutoff_nat_tendsto _

end Spatial

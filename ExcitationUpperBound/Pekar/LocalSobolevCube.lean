import ExcitationUpperBound.Pekar.VanishingCubes
import ExcitationUpperBound.Analysis.Sobolev.SobolevMultiplication
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneConstruction
import ExcitationUpperBound.Analysis.Sobolev.SobolevSixEmbedding
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The actual cutoff H¹ product and its uniform local kinetic estimate.
The fractional Hölder estimate on the unit cube is a subsequent endpoint. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3
private local instance : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩

def pekarCubeDerivativeBound : ℝ := pekarCubeCutoff_derivative_bound.choose

lemma pekarCubeDerivativeBound_nonneg : 0 ≤ pekarCubeDerivativeBound :=
  pekarCubeCutoff_derivative_bound.choose_spec.1

lemma pekarCubeCutoff_fderiv_bound (a : Fin 3 → ℤ) (x : E) :
    ‖fderiv ℝ (pekarCubeCutoff a) x‖ ≤ pekarCubeDerivativeBound :=
  pekarCubeCutoff_derivative_bound.choose_spec.2 a x

private def cubeCoefficient (a : Fin 3 → ℤ) (x : E) : ℂ := (pekarCubeCutoff a x : ℂ)

private lemma cubeCoefficient_contDiff (a : Fin 3 → ℤ) : ContDiff ℝ ∞ (cubeCoefficient a) :=
  Complex.ofRealCLM.contDiff.comp (pekarCubeCutoff_contDiff a)

private lemma cubeCoefficient_bound (a : Fin 3 → ℤ) :
    ∀ᵐ x ∂(volume : Measure E), ‖cubeCoefficient a x‖ ≤ 1 := by
  filter_upwards [] with x
  simpa only [cubeCoefficient, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pekarCubeCutoff_nonneg a x)] using pekarCubeCutoff_le_one a x

private lemma cubeCoefficient_derivative (a : Fin 3 → ℤ) (j : Fin 3) (x : E) :
    coordinateCoefficientDerivative (cubeCoefficient a) j x =
      (fderiv ℝ (pekarCubeCutoff a) x (momentumAxis j) : ℂ) := by
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x
    ((pekarCubeCutoff_contDiff a).differentiable (by simp)).differentiableAt.hasFDerivAt
  have he := congrArg (fun T : E →L[ℝ] ℂ => T (momentumAxis j)) hd.fderiv
  exact he

private lemma cubeCoefficient_derivative_bound (a : Fin 3 → ℤ) (j : Fin 3) :
    ∀ᵐ x ∂(volume : Measure E),
      ‖coordinateCoefficientDerivative (cubeCoefficient a) j x‖ ≤ pekarCubeDerivativeBound := by
  filter_upwards [] with x
  rw [cubeCoefficient_derivative, Complex.norm_real]
  calc
    _ ≤ ‖fderiv ℝ (pekarCubeCutoff a) x‖ * ‖momentumAxis j‖ :=
      (fderiv ℝ (pekarCubeCutoff a) x).le_opNorm _
    _ ≤ pekarCubeDerivativeBound := by
      rw [momentumAxis_norm, mul_one]
      exact pekarCubeCutoff_fderiv_bound a x

private def cubeMultiplier (a : Fin 3 → ℤ) : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  boundedMultiplier (cubeCoefficient a) (cubeCoefficient_contDiff a).continuous.measurable
    (cubeCoefficient_bound a)

private def cubeDerivativeMultiplier (a : Fin 3 → ℤ) (j : Fin 3) :
    Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  boundedMultiplier (coordinateCoefficientDerivative (cubeCoefficient a) j)
    (contDiff_coordinateCoefficientDerivative _ (cubeCoefficient_contDiff a) j).continuous.measurable
    (cubeCoefficient_derivative_bound a j)

/-- The first-order Leibniz theorem constructs this in the original graph. -/
def pekarCubeSobolevProduct (a : Fin 3 → ℤ) (u : SobolevWeakSpace 1) : SobolevWeakSpace 1 :=
  sobolevOrderOneOfWeakDerivatives
    (cubeMultiplier a (u.val (SobolevMultiIndex.zero 1)))
    (fun j => cubeMultiplier a (u.val (sobolevFirstIndex j)) +
      cubeDerivativeMultiplier a j (u.val (SobolevMultiIndex.zero 1)))
    (fun j => weak_coordinate_product_rule j (cubeCoefficient a) (cubeCoefficient_contDiff a)
      (cubeCoefficient_bound a) (cubeCoefficient_derivative_bound a j) _ _
      (fun φ => sobolevWeakSpace_adjacent_identity u (SobolevMultiIndex.zero 1) j
        (by simp [SobolevMultiIndex.degree, SobolevMultiIndex.zero]) φ))

private lemma cubeProduct_zero (a : Fin 3 → ℤ) (u : SobolevWeakSpace 1) :
    (pekarCubeSobolevProduct a u).val (SobolevMultiIndex.zero 1) =
      cubeMultiplier a (u.val (SobolevMultiIndex.zero 1)) :=
  sobolevOrderOneCoordinates_zero _ _

private lemma cubeProduct_first (a : Fin 3 → ℤ) (u : SobolevWeakSpace 1) (j : Fin 3) :
    (pekarCubeSobolevProduct a u).val (sobolevFirstIndex j) =
      cubeMultiplier a (u.val (sobolevFirstIndex j)) +
        cubeDerivativeMultiplier a j (u.val (SobolevMultiIndex.zero 1)) :=
  sobolevOrderOneCoordinates_first _ _ j

lemma pekarCubeSobolevProduct_zero_ae (a : Fin 3 → ℤ) (u : SobolevWeakSpace 1) :
    (pekarCubeSobolevProduct a u).val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (fun x => (pekarCubeCutoff a x : ℂ) * u.val (SobolevMultiIndex.zero 1) x) :=
  by
    rw [cubeProduct_zero]
    exact (boundedMultiplier_ae (cubeCoefficient a)
      (cubeCoefficient_contDiff a).continuous.measurable (cubeCoefficient_bound a) _).symm

lemma pekarCubeSobolevProduct_first_ae (a : Fin 3 → ℤ) (u : SobolevWeakSpace 1) (j : Fin 3) :
    (pekarCubeSobolevProduct a u).val (sobolevFirstIndex j) =ᵐ[volume]
      (fun x => (pekarCubeCutoff a x : ℂ) * u.val (sobolevFirstIndex j) x +
        (fderiv ℝ (pekarCubeCutoff a) x (momentumAxis j) : ℂ) *
          u.val (SobolevMultiIndex.zero 1) x) := by
  rw [cubeProduct_first]
  filter_upwards [Lp.coeFn_add
    (cubeMultiplier a (u.val (sobolevFirstIndex j)))
    (cubeDerivativeMultiplier a j (u.val (SobolevMultiIndex.zero 1))),
    boundedMultiplier_ae (cubeCoefficient a) (cubeCoefficient_contDiff a).continuous.measurable
      (cubeCoefficient_bound a) (u.val (sobolevFirstIndex j)),
    boundedMultiplier_ae (coordinateCoefficientDerivative (cubeCoefficient a) j)
      (contDiff_coordinateCoefficientDerivative _ (cubeCoefficient_contDiff a) j).continuous.measurable
      (cubeCoefficient_derivative_bound a j) (u.val (SobolevMultiIndex.zero 1))]
    with x ha hb hd
  change (cubeMultiplier a (u.val (sobolevFirstIndex j)) +
    cubeDerivativeMultiplier a j (u.val (SobolevMultiIndex.zero 1))) x = _
  change cubeCoefficient a x * u.val (sobolevFirstIndex j) x =
    cubeMultiplier a (u.val (sobolevFirstIndex j)) x at hb
  change coordinateCoefficientDerivative (cubeCoefficient a) j x *
    u.val (SobolevMultiIndex.zero 1) x =
      cubeDerivativeMultiplier a j (u.val (SobolevMultiIndex.zero 1)) x at hd
  simp only [Pi.add_apply] at ha
  rw [ha, ← hb, ← hd, cubeCoefficient_derivative]
  rfl

private lemma cutoff_tsupport_subset (a : Fin 3 → ℤ) :
    tsupport (pekarCubeCutoff a) ⊆ pekarEnlargedLatticeCube a := by
  let S : Set E := {x | ∀ j, x j - (a j : ℝ) ∈ Icc (-1 / 2 : ℝ) (3 / 2 : ℝ)}
  have hs : IsClosed S := by
    have he : S = ⋂ j : Fin 3,
        (fun x : E => x j - (a j : ℝ)) ⁻¹' Icc (-1 / 2 : ℝ) (3 / 2 : ℝ) := by
      ext x
      simp [S]
    rw [he]
    exact isClosed_iInter fun j => isClosed_Icc.preimage
      ((EuclideanSpace.proj j : E →L[ℝ] ℝ).continuous.sub continuous_const)
  have hsub : Function.support (pekarCubeCutoff a) ⊆ S := by
    intro x hx j
    have ht := pekarUnitCubeCutoff_support hx j
    simpa only [PiLp.sub_apply, pekarLatticeCorner_apply] using ht
  have hc : tsupport (pekarCubeCutoff a) ⊆ S := closure_minimal hsub hs
  intro x hx j
  have ht := hc hx j
  constructor <;> linarith [ht.1, ht.2]

def pekarLocalEnergyDensity (u : SobolevWeakSpace 1) (x : E) : ℝ :=
  ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ 2 + ∑ j : Fin 3, ‖u.val (sobolevFirstIndex j) x‖ ^ 2

lemma pekarLocalEnergyDensity_nonneg (u : SobolevWeakSpace 1) (x : E) :
    0 ≤ pekarLocalEnergyDensity u x :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)

lemma pekarLocalEnergyDensity_integrable (u : SobolevWeakSpace 1) :
    Integrable (pekarLocalEnergyDensity u) volume := by
  have hi (β : SobolevMultiIndex 1) : Integrable (fun x => ‖u.val β x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (u.val β))).mp (Lp.memLp _)
  exact (hi _).add (integrable_finsetSum Finset.univ (fun j _ => hi (sobolevFirstIndex j)))

lemma measurableSet_pekarEnlargedLatticeCube (a : Fin 3 → ℤ) :
    MeasurableSet (pekarEnlargedLatticeCube a) := by
  have he : pekarEnlargedLatticeCube a = ⋂ j : Fin 3,
      (fun x : E => x j) ⁻¹' Ico ((a j : ℝ) - 1) ((a j : ℝ) + 2) := by
    ext x
    simp [pekarEnlargedLatticeCube]
  rw [he]
  exact MeasurableSet.iInter fun j => measurableSet_Ico.preimage
    (EuclideanSpace.proj j : E →L[ℝ] ℝ).continuous.measurable

/-- A uniform pointwise localized energy majorant for each actual derivative. -/
lemma pekarCubeSobolevProduct_first_sq_bound (a : Fin 3 → ℤ)
    (u : SobolevWeakSpace 1) (j : Fin 3) :
    ∀ᵐ x ∂(volume : Measure E),
      ‖(pekarCubeSobolevProduct a u).val (sobolevFirstIndex j) x‖ ^ 2 ≤
        2 * (1 + pekarCubeDerivativeBound ^ 2) *
          (pekarEnlargedLatticeCube a).indicator (pekarLocalEnergyDensity u) x := by
  filter_upwards [pekarCubeSobolevProduct_first_ae a u j] with x hx
  rw [hx]
  by_cases hmem : x ∈ pekarEnlargedLatticeCube a
  · rw [Set.indicator_of_mem hmem]
    have h0 : ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ 2 ≤ pekarLocalEnergyDensity u x :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => sq_nonneg _)
    have hj : ‖u.val (sobolevFirstIndex j) x‖ ^ 2 ≤ pekarLocalEnergyDensity u x := by
      exact (Finset.single_le_sum (fun k _ => sq_nonneg ‖u.val (sobolevFirstIndex k) x‖)
        (Finset.mem_univ j)).trans (le_add_of_nonneg_left (sq_nonneg _))
    have hb : ‖(pekarCubeCutoff a x : ℂ) * u.val (sobolevFirstIndex j) x‖ ≤
        ‖u.val (sobolevFirstIndex j) x‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pekarCubeCutoff_nonneg a x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pekarCubeCutoff_le_one a x)
    have hd : ‖(fderiv ℝ (pekarCubeCutoff a) x (momentumAxis j) : ℂ) *
        u.val (SobolevMultiIndex.zero 1) x‖ ≤
        pekarCubeDerivativeBound * ‖u.val (SobolevMultiIndex.zero 1) x‖ := by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [cubeCoefficient_derivative] using
        (show ‖coordinateCoefficientDerivative (cubeCoefficient a) j x‖ ≤ pekarCubeDerivativeBound from
          (by rw [cubeCoefficient_derivative, Complex.norm_real]
              exact ((fderiv ℝ (pekarCubeCutoff a) x).le_opNorm _).trans
                (by rw [momentumAxis_norm, mul_one]; exact pekarCubeCutoff_fderiv_bound a x)))
    have hn := (norm_add_le
      ((pekarCubeCutoff a x : ℂ) * u.val (sobolevFirstIndex j) x)
      ((fderiv ℝ (pekarCubeCutoff a) x (momentumAxis j) : ℂ) *
        u.val (SobolevMultiIndex.zero 1) x)).trans (add_le_add hb hd)
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hcross := sq_nonneg (‖u.val (sobolevFirstIndex j) x‖ -
      pekarCubeDerivativeBound * ‖u.val (SobolevMultiIndex.zero 1) x‖)
    have hm := mul_le_mul_of_nonneg_left h0 (sq_nonneg pekarCubeDerivativeBound)
    nlinarith [hs]
  · rw [Set.indicator_of_notMem hmem, mul_zero]
    have ht : x ∉ tsupport (pekarCubeCutoff a) := fun hx => hmem (cutoff_tsupport_subset a hx)
    have hz := image_eq_zero_of_notMem_tsupport ht
    have hd := fderiv_of_notMem_tsupport (𝕜 := ℝ) ht
    simp only [hz, hd, ContinuousLinearMap.zero_apply, Complex.ofReal_zero,
      zero_mul, add_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), le_refl]

/-- The cutoff kinetic energy is bounded by the actual enlarged-cube H¹ energy. -/
theorem pekarCubeSobolevProduct_gradient_sq_le (a : Fin 3 → ℤ) (u : SobolevWeakSpace 1) :
    sobolevGradientNorm (pekarCubeSobolevProduct a u) ^ 2 ≤
      6 * (1 + pekarCubeDerivativeBound ^ 2) *
        ∫ x in pekarEnlargedLatticeCube a, pekarLocalEnergyDensity u x := by
  have hm := measurableSet_pekarEnlargedLatticeCube a
  have hi := (pekarLocalEnergyDensity_integrable u).indicator hm
  have hb (j : Fin 3) : ‖(pekarCubeSobolevProduct a u).val (sobolevFirstIndex j)‖ ^ 2 ≤
      2 * (1 + pekarCubeDerivativeBound ^ 2) *
        ∫ x in pekarEnlargedLatticeCube a, pekarLocalEnergyDensity u x := by
    rw [l2_norm_sq (𝕜 := ℂ), ← integral_indicator hm, ← integral_const_mul]
    apply integral_mono_ae
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _))
      (hi.const_mul _)
    exact pekarCubeSobolevProduct_first_sq_bound a u j
  rw [sobolevGradientNorm, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => hb j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  norm_num only [Nat.cast_ofNat] at hs
  nlinarith [hs]

private lemma local_six_norm_le (a : Fin 3 → ℤ) (u : SobolevWeakSpace 1) :
    lpNorm (u.val (SobolevMultiIndex.zero 1)) 6 (volume.restrict (pekarLatticeCube a)) ≤
      ‖sobolevToLpSix (pekarCubeSobolevProduct a u)‖ := by
  have hae : (pekarCubeSobolevProduct a u).val (SobolevMultiIndex.zero 1) =ᵐ[
      volume.restrict (pekarLatticeCube a)] u.val (SobolevMultiIndex.zero 1) := by
    filter_upwards [ae_restrict_of_ae (s := pekarLatticeCube a)
      (pekarCubeSobolevProduct_zero_ae a u),
      ae_restrict_mem (measurableSet_pekarLatticeCube a)] with x hp hx
    rw [hp, pekarCubeCutoff_eq_one a (pekarLatticeCube_subset_closed a hx)]
    simp
  change (eLpNorm (u.val (SobolevMultiIndex.zero 1)) 6
    (volume.restrict (pekarLatticeCube a))).toReal ≤ _
  rw [← eLpNorm_congr_ae hae, sobolevToLpSix, Lp.norm_toLp]
  exact ENNReal.toReal_mono (sobolev_memLp_six (pekarCubeSobolevProduct a u)).eLpNorm_ne_top
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

def pekarLocalSobolevConstant : ℝ :=
  (4 / Real.sqrt 3) ^ 2 * (6 * (1 + pekarCubeDerivativeBound ^ 2))

lemma pekarLocalSobolevConstant_pos : 0 < pekarLocalSobolevConstant := by
  unfold pekarLocalSobolevConstant
  positivity

lemma pekar_local_six_norm_sq_le (a : Fin 3 → ℤ) (u : SobolevWeakSpace 1) :
    lpNorm (u.val (SobolevMultiIndex.zero 1)) 6 (volume.restrict (pekarLatticeCube a)) ^ 2 ≤
      pekarLocalSobolevConstant *
        ∫ x in pekarEnlargedLatticeCube a, pekarLocalEnergyDensity u x := by
  have hl := pow_le_pow_left₀ lpNorm_nonneg (local_six_norm_le a u) 2
  have hs := pow_le_pow_left₀ (norm_nonneg (sobolevToLpSix (pekarCubeSobolevProduct a u)))
    (sobolevToLpSix_norm_le (pekarCubeSobolevProduct a u)) 2
  rw [mul_pow] at hs
  have hk := mul_le_mul_of_nonneg_left (pekarCubeSobolevProduct_gradient_sq_le a u)
    (sq_nonneg (4 / Real.sqrt 3))
  unfold pekarLocalSobolevConstant
  nlinarith [hl, hs, hk]

/-- Restricted Hölder, including actual integrability of the 10/3 power. -/
lemma pekar_cube_interpolation (a : Fin 3 → ℤ) (u : SobolevWeakSpace 1) :
    Integrable (fun x => ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ (10 / 3 : ℝ))
      (volume.restrict (pekarLatticeCube a)) ∧
    (∫ x in pekarLatticeCube a, ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ (10 / 3 : ℝ)) ≤
      (∫ x in pekarLatticeCube a, ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ 2) ^ (2 / 3 : ℝ) *
        lpNorm (u.val (SobolevMultiIndex.zero 1)) 6 (volume.restrict (pekarLatticeCube a)) ^ 2 := by
  let f := u.val (SobolevMultiIndex.zero 1)
  let ν := volume.restrict (pekarLatticeCube a)
  have h2 : MemLp f 2 ν := (Lp.memLp f).restrict _
  have h6 : MemLp f 6 ν := (sobolev_memLp_six u).restrict _
  have hdiv2 : (2 : ENNReal) / ENNReal.ofReal (4 / 3 : ℝ) = ENNReal.ofReal (3 / 2 : ℝ) := by
    calc
      _ = ENNReal.ofReal ((2 : ℝ) / (4 / 3)) := by
        have hc : ENNReal.ofReal (2 : ℝ) = (2 : ENNReal) := by norm_num
        simpa only [hc] using
          (ENNReal.ofReal_div_of_pos (x := (2 : ℝ)) (by norm_num : (0 : ℝ) < 4 / 3)).symm
      _ = _ := congrArg ENNReal.ofReal (show (2 : ℝ) / (4 / 3) = 3 / 2 by norm_num)
  have hdiv6 : (6 : ENNReal) / ENNReal.ofReal (2 : ℝ) = ENNReal.ofReal (3 : ℝ) := by
    calc
      _ = ENNReal.ofReal ((6 : ℝ) / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      _ = _ := by norm_num
  have hf : MemLp (fun x => ‖f x‖ ^ (4 / 3 : ℝ)) (ENNReal.ofReal (3 / 2 : ℝ)) ν := by
    have h := h2.norm_rpow_div (ENNReal.ofReal (4 / 3 : ℝ))
    rw [ENNReal.toReal_ofReal (by norm_num), hdiv2] at h
    exact h
  have hg : MemLp (fun x => ‖f x‖ ^ (2 : ℝ)) (ENNReal.ofReal (3 : ℝ)) ν := by
    have h := h6.norm_rpow_div (ENNReal.ofReal (2 : ℝ))
    rw [ENNReal.toReal_ofReal (by norm_num), hdiv6] at h
    exact h
  have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 := ⟨by norm_num, by norm_num, by norm_num⟩
  letI : ENNReal.HolderConjugate (ENNReal.ofReal (3 / 2 : ℝ)) (ENNReal.ofReal (3 : ℝ)) :=
    hpq.ennrealOfReal
  have hprod : (fun x => (‖f x‖ ^ (4 / 3 : ℝ)) * (‖f x‖ ^ (2 : ℝ))) =
      (fun x => ‖f x‖ ^ (10 / 3 : ℝ)) := by
    funext x
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
    norm_num
  have hi := hf.integrable_mul hg
  change Integrable (fun x => (‖f x‖ ^ (4 / 3 : ℝ)) * (‖f x‖ ^ (2 : ℝ))) ν at hi
  rw [hprod] at hi
  refine ⟨hi, ?_⟩
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) hpq
    (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg (f x)) _)
    (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg (f x)) _) hf hg
  have hp (x : E) : (‖f x‖ ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) = ‖f x‖ ^ (2 : ℕ) := by
    rw [← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hq (x : E) : (‖f x‖ ^ (2 : ℝ)) ^ (3 : ℝ) = ‖f x‖ ^ (6 : ℕ) := by
    rw [← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [hprod] at hc
  simp_rw [hp, hq] at hc
  norm_num at hc
  have hn := lpNorm_eq_integral_norm_rpow_toReal (p := (6 : ENNReal))
    (by norm_num) (by norm_num) h6.aestronglyMeasurable
  have hn' : lpNorm f 6 ν ^ 2 = (∫ x, ‖f x‖ ^ (6 : ℕ) ∂ν) ^ (1 / 3 : ℝ) := by
    rw [hn, ← Real.rpow_mul_natCast (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg (f x)) _)]
    norm_num
  rw [hn']
  convert hc using 1 <;> norm_num

/-- The uniform local estimate used in the lattice nonvanishing argument. -/
theorem pekar_local_tenThirds_bound (a : Fin 3 → ℤ) (u : SobolevWeakSpace 1) :
    (∫ x in pekarLatticeCube a, ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ (10 / 3 : ℝ)) ≤
      pekarLocalSobolevConstant *
        (∫ x in pekarLatticeCube a, ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ 2) ^ (2 / 3 : ℝ) *
          ∫ x in pekarEnlargedLatticeCube a, pekarLocalEnergyDensity u x := by
  have hh := (pekar_cube_interpolation a u).2
  have hmass : 0 ≤ ∫ x in pekarLatticeCube a,
      ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ 2 :=
    integral_nonneg (fun x => sq_nonneg ‖u.val (SobolevMultiIndex.zero 1) x‖)
  have hs := mul_le_mul_of_nonneg_left (pekar_local_six_norm_sq_le a u)
    (Real.rpow_nonneg hmass (2 / 3 : ℝ))
  exact hh.trans (by convert hs using 1 <;> ring)

end Spatial.Analysis

import ExcitationUpperBound.Trial.Electron.ElectronOperatorAmplification
import ExcitationUpperBound.Analysis.Sobolev.SobolevTranslationAxisLipschitz
import ExcitationUpperBound.Analysis.HilbertSumDominatedConvergence

/-!
# Translation derivatives for Hilbert-valued electron functions

Scalar Sobolev derivatives are lifted through the actual complete
coefficient isometry. Square-summable domination proves convergence of
the full vector difference quotient. The result applies to the original
weak electron H¹ graph with arbitrary Hilbert-valued residual states.
-/

noncomputable section

namespace Spatial.Analysis

open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Positive electron translation, represented by `F(x+y)`. -/
def electronTranslationL2 (y : Spatial.EuclideanSpace3) :
    Lp H 2 (volume : Measure Spatial.EuclideanSpace3) →ₗᵢ[ℂ]
      Lp H 2 (volume : Measure Spatial.EuclideanSpace3) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + y) (measurePreserving_add_right volume y)

omit [CompleteSpace H] in
theorem electronTranslationL2_ae (y : Spatial.EuclideanSpace3)
    (F : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    electronTranslationL2 y F =ᵐ[volume] fun x => F (x + y) :=
  Lp.coeFn_compMeasurePreserving F (measurePreserving_add_right volume y)

@[simp] theorem electronTranslationL2_zero (F : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    electronTranslationL2 0 F = F := by
  apply Lp.ext
  simpa only [add_zero] using electronTranslationL2_ae 0 F

theorem electronTranslationL2_coefficient (e : H) (y : Spatial.EuclideanSpace3)
    (F : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    residualElectronBasisCoefficient e (electronTranslationL2 y F) =
      lpTranslation 2 (-y) (residualElectronBasisCoefficient e F) := by
  apply Lp.ext
  have hpull := (measurePreserving_add_right (volume : Measure Spatial.EuclideanSpace3) y).quasiMeasurePreserving.ae
    ((innerSL ℂ e).coeFn_compLpL F)
  filter_upwards [(innerSL ℂ e).coeFn_compLpL (electronTranslationL2 y F),
    electronTranslationL2_ae y F, lpTranslation_ae 2 (-y) (residualElectronBasisCoefficient e F),
    hpull] with x hc ht hs hp
  change residualElectronBasisCoefficient e (electronTranslationL2 y F) x =
    ⟪e, electronTranslationL2 y F x⟫_ℂ at hc
  change residualElectronBasisCoefficient e F (x + y) = ⟪e, F (x + y)⟫_ℂ at hp
  rw [hc, ht, hs, sub_neg_eq_add, hp]

theorem electronCoefficientUnitary_symm_coordinate (b : HilbertBasis I ℂ H)
    (F : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) (i : I) :
    (electronCoefficientUnitary b).symm F i = residualElectronBasisCoefficient (b i) F := by
  have h := residualElectronBasisCoefficient_coordinateIsometry b
    ((electronCoefficientUnitary b).symm F) i
  change residualElectronBasisCoefficient (b i)
      (electronCoefficientUnitary b ((electronCoefficientUnitary b).symm F)) = _ at h
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

theorem electronTranslationL2_coordinates (b : HilbertBasis I ℂ H) (y : Spatial.EuclideanSpace3)
    (F : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) (i : I) :
    (electronCoefficientUnitary b).symm (electronTranslationL2 y F) i =
      lpTranslation 2 (-y) ((electronCoefficientUnitary b).symm F i) := by
  rw [electronCoefficientUnitary_symm_coordinate, electronTranslationL2_coefficient,
    electronCoefficientUnitary_symm_coordinate]

private theorem scalarPositiveTranslation_hasDerivAt (u : SobolevWeakSpace 1) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => lpTranslation 2 (-(t • momentumAxis j))
      (u.val (SobolevMultiIndex.zero 1))) (u.val (sobolevFirstIndex j)) 0 := by
  have h := (lpTranslation_sobolev_axis_hasDerivAt u j 0).scomp (h := fun t : ℝ => -t) 0
    ((hasDerivAt_id (0 : ℝ)).neg)
  simpa only [Function.comp_def, id_eq, neg_zero, zero_add, neg_smul,
    lpTranslation_zero, neg_smul, one_smul, neg_neg] using h

private theorem scalarPositiveTranslationSlope_bound (u : SobolevWeakSpace 1)
    (j : Fin 3) (t : ℝ) :
    ‖(t : ℂ)⁻¹ • (lpTranslation 2 (-(t • momentumAxis j))
      (u.val (SobolevMultiIndex.zero 1)) - u.val (SobolevMultiIndex.zero 1))‖ ≤
        ‖u.val (sobolevFirstIndex j)‖ := by
  by_cases ht : t = 0
  · subst t
    simp
  have hb := (lpTranslation_sobolev_axis_lipschitz u j 0).dist_le_mul (-t) 0
  have hb' : ‖lpTranslation 2 (-(t • momentumAxis j))
      (u.val (SobolevMultiIndex.zero 1)) - u.val (SobolevMultiIndex.zero 1)‖ ≤
        ‖u.val (sobolevFirstIndex j)‖ * |t| := by
    simpa only [zero_add, zero_smul, lpTranslation_zero, neg_smul, coe_nnNorm,
      dist_eq_norm, sub_zero, Real.norm_eq_abs, abs_neg] using hb
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |t|⁻¹ * (‖u.val (sobolevFirstIndex j)‖ * |t|) :=
      mul_le_mul_of_nonneg_left hb' (inv_nonneg.mpr (abs_nonneg _))
    _ = ‖u.val (sobolevFirstIndex j)‖ := by
      rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.mpr ht), mul_one]

/-- The actual vector H¹ graph has its expected strong L² translation
derivative; no pointwise differentiability of its representatives is used. -/
theorem residualElectronSobolev_translation_hasDerivAt
    (b : HilbertBasis I ℂ H) (G : ResidualElectronSobolevSpace H) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => electronTranslationL2 (t • momentumAxis j)
      (G.val (SobolevMultiIndex.zero 1))) (G.val (sobolevFirstIndex j)) 0 := by
  obtain ⟨u, hu⟩ := (residualElectronWeakGraph_iff_coordinates b (fun β => G.val β)).mp
    ((mem_residualElectronSobolevGraph G.val).mp G.property)
  let U := electronCoefficientUnitary b
  let z : ℝ → lp (fun _ : I => OnePhonon) 2 := fun t =>
    U.symm ((t : ℂ)⁻¹ •
      (electronTranslationL2 (t • momentumAxis j) (G.val (SobolevMultiIndex.zero 1)) -
        G.val (SobolevMultiIndex.zero 1)))
  let v : lp (fun _ : I => OnePhonon) 2 := U.symm (G.val (sobolevFirstIndex j))
  have hcoord (β : SobolevMultiIndex 1) (i : I) :
      U.symm (G.val β) i = (u i).val β := by
    rw [← hu β]
    change U.symm (U (pekarResidualSobolevCoordinates u β)) i = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  have hz (t : ℝ) (i : I) : z t i = (t : ℂ)⁻¹ •
      (lpTranslation 2 (-(t • momentumAxis j)) ((u i).val (SobolevMultiIndex.zero 1)) -
        (u i).val (SobolevMultiIndex.zero 1)) := by
    simp only [z, map_smul, map_sub, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sub,
      Pi.sub_apply, U, electronTranslationL2_coordinates]
    rw [hcoord]
  have hv (i : I) : v i = (u i).val (sobolevFirstIndex j) := hcoord _ i
  have hc : Summable (fun i => ‖(u i).val (sobolevFirstIndex j)‖ ^ 2) := by
    have h := lp.memℓp (pekarResidualSobolevCoordinates u (sobolevFirstIndex j))
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, pekarResidualSobolevCoordinates] using
      h.summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
  have hlim : Tendsto z (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
    apply hilbertSum_tendsto_of_dominated_coordinates hc
    · intro t i
      rw [hz]
      exact scalarPositiveTranslationSlope_bound (u i) j t
    · intro i
      rw [hv]
    · intro i
      have h := (scalarPositiveTranslation_hasDerivAt (u i) j).tendsto_slope_zero
      have he (t : ℝ) (f : OnePhonon) : t⁻¹ • f = (t : ℂ)⁻¹ • f := by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
        change ((t⁻¹ : ℝ) : ℂ) • f = (t : ℂ)⁻¹ • f
        rw [Complex.ofReal_inv]
      simpa only [hz, hv, zero_add, zero_smul, neg_zero, lpTranslation_zero, he] using h
  have hlim' := U.continuous.continuousAt.tendsto.comp hlim
  have h : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ •
      (electronTranslationL2 (t • momentumAxis j) (G.val (SobolevMultiIndex.zero 1)) -
        G.val (SobolevMultiIndex.zero 1))) (𝓝[≠] 0) (𝓝 (G.val (sobolevFirstIndex j))) := by
    simpa only [Function.comp_def, z, v, LinearIsometryEquiv.apply_symm_apply] using hlim'
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have he (t : ℝ) (f : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
      t⁻¹ • f = (t : ℂ)⁻¹ • f := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    change ((t⁻¹ : ℝ) : ℂ) • f = (t : ℂ)⁻¹ • f
    rw [Complex.ofReal_inv]
  simpa only [zero_add, zero_smul, electronTranslationL2_zero, he] using h

end Spatial.Analysis

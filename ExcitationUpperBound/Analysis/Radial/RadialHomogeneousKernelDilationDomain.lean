import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelDerivativeDecay
import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelDilationMoment
import ExcitationUpperBound.Analysis.CompactDifferentiableSobolev

/-! The actual dilation response R=2Q+x·∇Q belongs to the original H¹
carrier. Coordinate-weighted derivative moments supply the domain, and
compact-test integration by parts constructs the genuine weak graph. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

private lemma unit_word_memLp_two (w : List (Fin 3)) :
    MemLp (coordinateWordDerivative w pekarUnitChoquardRepresentative) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    (pekarUnitChoquard_word_contDiff w).continuous.aestronglyMeasurable).mpr
  simpa only [pow_zero, one_mul] using integrable_pekarUnitChoquard_word_polynomial_moment w 0

private lemma weighted_word_contDiff (w : List (Fin 3)) (j : Fin 3) :
    ContDiff ℝ ∞ (fun x : Spatial.EuclideanSpace3 => (x j : ℂ) *
      coordinateWordDerivative w pekarUnitChoquardRepresentative x) := by
  have hcoord : ContDiff ℝ ∞ (fun x : Spatial.EuclideanSpace3 => (x j : ℂ)) := by
    change ContDiff ℝ ∞ (Complex.ofRealCLM.comp
      (EuclideanSpace.proj j : Spatial.EuclideanSpace3 →L[ℝ] ℝ))
    exact ContinuousLinearMap.contDiff _
  exact hcoord.mul (pekarUnitChoquard_word_contDiff w)

private lemma weighted_word_memLp_two (w : List (Fin 3)) (j : Fin 3) :
    MemLp (fun x : Spatial.EuclideanSpace3 => (x j : ℂ) *
      coordinateWordDerivative w pekarUnitChoquardRepresentative x) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (weighted_word_contDiff w j).continuous.aestronglyMeasurable).mpr
  apply (integrable_pekarUnitChoquard_word_polynomial_moment w 2).mono'
    ((weighted_word_contDiff w j).continuous.norm.pow 2).aestronglyMeasurable
  exact Eventually.of_forall (fun x => by
    change ‖‖(x j : ℂ) * coordinateWordDerivative w pekarUnitChoquardRepresentative x‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    have hc : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    have hc2 : (x j) ^ 2 ≤ ‖x‖ ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (x j)) (norm_nonneg x)).mpr hc
    exact mul_le_mul_of_nonneg_right hc2 (sq_nonneg _))

private def unit_weighted_derivative (j : Fin 3) (x : Spatial.EuclideanSpace3) : ℂ :=
  (x j : ℂ) * coordinateWordDerivative [j] pekarUnitChoquardRepresentative x

private lemma unit_weighted_derivative_axis (j k : Fin 3) (x : Spatial.EuclideanSpace3) :
    fderiv ℝ (unit_weighted_derivative j) x (momentumAxis k) =
      ((momentumAxis k) j : ℂ) * coordinateWordDerivative [j] pekarUnitChoquardRepresentative x +
        (x j : ℂ) * coordinateWordDerivative [k, j] pekarUnitChoquardRepresentative x := by
  let L : Spatial.EuclideanSpace3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  have hd := L.hasFDerivAt.mul
    ((((pekarUnitChoquard_word_contDiff [j]).differentiable (by simp)) x).hasFDerivAt)
  have he := congrArg (fun T : Spatial.EuclideanSpace3 →L[ℝ] ℂ => T (momentumAxis k)) hd.fderiv
  change fderiv ℝ (unit_weighted_derivative j) x (momentumAxis k) =
    (x j : ℂ) * fderiv ℝ (coordinateWordDerivative [j] pekarUnitChoquardRepresentative) x (momentumAxis k) +
      coordinateWordDerivative [j] pekarUnitChoquardRepresentative x * ((momentumAxis k) j : ℂ) at he
  rw [he]
  change (x j : ℂ) * coordinateWordDerivative [k, j] pekarUnitChoquardRepresentative x +
    coordinateWordDerivative [j] pekarUnitChoquardRepresentative x * ((momentumAxis k) j : ℂ) = _
  ring

private lemma unit_weighted_derivative_axis_memLp (j k : Fin 3) :
    MemLp (fun x => fderiv ℝ (unit_weighted_derivative j) x (momentumAxis k)) 2 volume := by
  have h : MemLp (fun x : Spatial.EuclideanSpace3 =>
      ((momentumAxis k) j : ℂ) * coordinateWordDerivative [j] pekarUnitChoquardRepresentative x +
        (x j : ℂ) * coordinateWordDerivative [k, j] pekarUnitChoquardRepresentative x) 2 volume :=
    ((unit_word_memLp_two [j]).const_mul _).add (weighted_word_memLp_two [k, j] j)
  exact (memLp_congr_ae (Eventually.of_forall (unit_weighted_derivative_axis j k))).mpr h

lemma smooth_memLp_weakDerivative_inner (F : Spatial.EuclideanSpace3 → ℂ)
    (hF : ContDiff ℝ ∞ F) (hF₂ : MemLp F 2 volume)
    (hD : ∀ j : Fin 3, MemLp (fun x => fderiv ℝ F x (momentumAxis j)) 2 volume)
    (j : Fin 3) (φ : CompactSchwartzTest) :
    ⟪CompactSchwartzTest.toLp 2 φ, (hD j).toLp (fun x => fderiv ℝ F x (momentumAxis j))⟫_ℂ =
      -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ), hF₂.toLp F⟫_ℂ := by
  let ψ := CompactSchwartzTest.conj φ
  have hcψ : Continuous (fun x => fderiv ℝ ψ.val x (momentumAxis j)) :=
    ((ψ.val.smooth 1).continuous_fderiv (by simp)).clm_apply continuous_const
  have hcF : Continuous (fun x => fderiv ℝ F x (momentumAxis j)) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have h₁ : Integrable (fun x => fderiv ℝ ψ.val x (momentumAxis j) * F x) volume :=
    (hcψ.mul hF.continuous).integrable_of_hasCompactSupport
      ((ψ.property.fderiv_apply ℝ (momentumAxis j)).mul_right)
  have h₂ : Integrable (fun x => ψ.val x * fderiv ℝ F x (momentumAxis j)) volume :=
    (ψ.val.continuous.mul hcF).integrable_of_hasCompactSupport ψ.property.mul_right
  have h₀ : Integrable (fun x => ψ.val x * F x) volume :=
    (ψ.val.continuous.mul hF.continuous).integrable_of_hasCompactSupport ψ.property.mul_right
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₀
    (fun x _ => (ψ.val.smooth 1).differentiable (by simp) x)
    (fun x _ => hF.differentiable (by simp) x)
  have hstar (x : Spatial.EuclideanSpace3) :
      fderiv ℝ ψ.val x (momentumAxis j) = star ((CompactSchwartzTest.coordinateDerivative j φ).val x) := by
    rw [CompactSchwartzTest.coordinateDerivative_apply]
    change fderiv ℝ (fun y => star (φ.val y)) x (momentumAxis j) =
      star (fderiv ℝ φ.val x (momentumAxis j))
    exact congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] ℂ => L (momentumAxis j))
      (fderiv_star (𝕜 := ℝ) (f := (φ.val : Spatial.EuclideanSpace3 → ℂ)) (x := x))
  have hl : ⟪CompactSchwartzTest.toLp 2 φ,
      (hD j).toLp (fun x => fderiv ℝ F x (momentumAxis j))⟫_ℂ =
      ∫ x, ψ.val x * fderiv ℝ F x (momentumAxis j) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [CompactSchwartzTest.toLp_ae 2 φ, (hD j).coeFn_toLp] with x hx hy
    rw [hx, hy]
    exact RCLike.inner_apply' _ _
  have hr : ⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ), hF₂.toLp F⟫_ℂ =
      ∫ x, fderiv ℝ ψ.val x (momentumAxis j) * F x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.coordinateDerivative j φ), hF₂.coeFn_toLp]
      with x hx hy
    rw [hx, hy, hstar]
    exact RCLike.inner_apply' _ _
  rw [hl, hr]
  exact hi

private def unit_weighted_derivative_sobolev (j : Fin 3) : SobolevWeakSpace 1 :=
  sobolevOrderOneOfWeakDerivatives ((weighted_word_memLp_two [j] j).toLp (unit_weighted_derivative j))
    (fun k => (unit_weighted_derivative_axis_memLp j k).toLp
      (fun x => fderiv ℝ (unit_weighted_derivative j) x (momentumAxis k)))
    (smooth_memLp_weakDerivative_inner (unit_weighted_derivative j) (weighted_word_contDiff [j] j)
      (weighted_word_memLp_two [j] j) (unit_weighted_derivative_axis_memLp j))

/-- The literal R=2Q+x·∇Q, before taking an L² class. -/
def pekarUnitDilationRepresentative (x : Spatial.EuclideanSpace3) : ℂ :=
  2 * pekarUnitChoquardRepresentative x + ∑ j : Fin 3, unit_weighted_derivative j x

lemma pekarUnitDilationRepresentative_apply (x : Spatial.EuclideanSpace3) :
    pekarUnitDilationRepresentative x = 2 * pekarUnitChoquardRepresentative x +
      ∑ j : Fin 3, (x j : ℂ) * fderiv ℝ pekarUnitChoquardRepresentative x (momentumAxis j) := rfl

lemma pekarUnitDilationRepresentative_contDiff : ContDiff ℝ ∞ pekarUnitDilationRepresentative :=
  (contDiff_const.mul pekarUnitChoquardRepresentative_contDiff).add
    (ContDiff.sum (fun j hj => weighted_word_contDiff [j] j))

/-- The response lies in the original H¹ graph, constructed by genuine
weak derivatives of its three weighted coordinate terms. -/
def pekarUnitDilationSobolev : SobolevWeakSpace 1 :=
  (2 : ℂ) • pekarUnitChoquard + ∑ j : Fin 3, unit_weighted_derivative_sobolev j

lemma pekarUnitDilationSobolev_zeroth_ae :
    pekarUnitDilationSobolev.val (SobolevMultiIndex.zero 1) =ᵐ[volume] pekarUnitDilationRepresentative := by
  have hcoord (j : Fin 3) : (unit_weighted_derivative_sobolev j).val (SobolevMultiIndex.zero 1) =
      (weighted_word_memLp_two [j] j).toLp (unit_weighted_derivative j) :=
    sobolevOrderOneCoordinates_zero _ _
  have hz : pekarUnitDilationSobolev.val (SobolevMultiIndex.zero 1) =
      (2 : ℂ) • pekarUnitChoquard.val (SobolevMultiIndex.zero 1) +
        ∑ j : Fin 3, (unit_weighted_derivative_sobolev j).val (SobolevMultiIndex.zero 1) := by
    change (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)) pekarUnitDilationSobolev = _
    simp only [pekarUnitDilationSobolev, map_add, map_smul, map_sum, sobolevCoordinateCLM_apply]
  rw [hz]
  filter_upwards [Lp.coeFn_add ((2 : ℂ) • pekarUnitChoquard.val (SobolevMultiIndex.zero 1))
      (∑ j : Fin 3, (unit_weighted_derivative_sobolev j).val (SobolevMultiIndex.zero 1)),
    Lp.coeFn_smul (2 : ℂ) (pekarUnitChoquard.val (SobolevMultiIndex.zero 1)),
    Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 3 => (unit_weighted_derivative_sobolev j).val (SobolevMultiIndex.zero 1)),
    pekarUnitChoquard_zeroth_ae,
    ae_all_iff.mpr (fun j : Fin 3 => show (unit_weighted_derivative_sobolev j).val
      (SobolevMultiIndex.zero 1) =ᵐ[volume] unit_weighted_derivative j by
      rw [hcoord j]
      exact (weighted_word_memLp_two [j] j).coeFn_toLp)] with x ha hs hsum hq hw
  rw [ha]
  simp only [Pi.add_apply]
  rw [hs, hsum]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hq]
  unfold pekarUnitDilationRepresentative
  rw [show (∑ j : Fin 3, (unit_weighted_derivative_sobolev j).val (SobolevMultiIndex.zero 1) x) =
      ∑ j : Fin 3, unit_weighted_derivative j x from Finset.sum_congr rfl (fun j hj => hw j)]

end Spatial.Analysis

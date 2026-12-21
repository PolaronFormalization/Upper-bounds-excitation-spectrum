import StrongCoupling.Spatial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! The smooth radius and the actual exponential barrier in the proof of
`lem:v4-exponential`. This first component gives their differentials and the
radius gradient estimate; the Laplacian and comparison are separate steps. -/
noncomputable section
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

def pekarBarrierRadius (x : Spatial.EuclideanSpace3) : ℝ :=
  Real.sqrt (1 + ‖x‖ ^ 2)

def pekarExponentialBarrier (A a : ℝ) (x : Spatial.EuclideanSpace3) : ℝ :=
  A * Real.exp (-a * pekarBarrierRadius x)

lemma pekarBarrierRadius_pos (x : Spatial.EuclideanSpace3) :
    0 < pekarBarrierRadius x := by
  exact Real.sqrt_pos.mpr (by positivity)

lemma pekarBarrierRadius_sq (x : Spatial.EuclideanSpace3) :
    pekarBarrierRadius x ^ 2 = 1 + ‖x‖ ^ 2 := by
  exact Real.sq_sqrt (by positivity)

lemma norm_le_pekarBarrierRadius (x : Spatial.EuclideanSpace3) :
    ‖x‖ ≤ pekarBarrierRadius x := by
  calc
    ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ pekarBarrierRadius x := Real.sqrt_le_sqrt (by linarith)

lemma pekarBarrierRadius_contDiff : ContDiff ℝ ∞ pekarBarrierRadius := by
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt
    (fun x => (show 0 < 1 + ‖x‖ ^ 2 by positivity).ne')

lemma pekarExponentialBarrier_contDiff (A a : ℝ) :
    ContDiff ℝ ∞ (pekarExponentialBarrier A a) :=
  contDiff_const.mul ((contDiff_const.mul pekarBarrierRadius_contDiff).exp)

lemma pekarExponentialBarrier_nonneg {A : ℝ} (hA : 0 ≤ A) (a : ℝ)
    (x : Spatial.EuclideanSpace3) : 0 ≤ pekarExponentialBarrier A a x :=
  mul_nonneg hA (Real.exp_pos _).le

lemma pekarExponentialBarrier_le {A a : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a)
    (x : Spatial.EuclideanSpace3) :
    pekarExponentialBarrier A a x ≤ A * Real.exp (-a * ‖x‖) := by
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (norm_le_pekarBarrierRadius x) (neg_nonpos.mpr ha)

lemma hasFDerivAt_pekarBarrierRadius (x : Spatial.EuclideanSpace3) :
    HasFDerivAt pekarBarrierRadius
      ((1 / (2 * pekarBarrierRadius x)) • (2 • innerSL ℝ x)) x := by
  exact ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).sqrt
    (show 1 + ‖x‖ ^ 2 ≠ 0 by positivity)

lemma fderiv_pekarBarrierRadius_apply (x v : Spatial.EuclideanSpace3) :
    fderiv ℝ pekarBarrierRadius x v = ⟪x, v⟫_ℝ / pekarBarrierRadius x := by
  rw [(hasFDerivAt_pekarBarrierRadius x).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [(pekarBarrierRadius_pos x).ne']
  <;> ring

/-- The genuine gradient of the smooth radius, represented in the original
Euclidean Hilbert space. -/
def pekarBarrierRadiusGradient (x : Spatial.EuclideanSpace3) :
    Spatial.EuclideanSpace3 := (pekarBarrierRadius x)⁻¹ • x

lemma fderiv_pekarBarrierRadius_eq_inner (x v : Spatial.EuclideanSpace3) :
    fderiv ℝ pekarBarrierRadius x v = ⟪pekarBarrierRadiusGradient x, v⟫_ℝ := by
  rw [fderiv_pekarBarrierRadius_apply]
  simp only [pekarBarrierRadiusGradient, real_inner_smul_left]
  ring

lemma pekarBarrierRadius_gradient_sq_le_one (x : Spatial.EuclideanSpace3) :
    ‖pekarBarrierRadiusGradient x‖ ^ 2 ≤ 1 := by
  have hs := pekarBarrierRadius_pos x
  have hn : ‖pekarBarrierRadiusGradient x‖ = ‖x‖ / pekarBarrierRadius x := by
    simp only [pekarBarrierRadiusGradient, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hs, div_eq_mul_inv]
    ring
  rw [hn, div_pow]
  apply (div_le_one (sq_pos_of_pos hs)).mpr
  rw [pekarBarrierRadius_sq]
  linarith

lemma fderiv_pekarExponentialBarrier_apply (A a : ℝ)
    (x v : Spatial.EuclideanSpace3) :
    fderiv ℝ (pekarExponentialBarrier A a) x v =
      -a * pekarExponentialBarrier A a x *
        (⟪x, v⟫_ℝ / pekarBarrierRadius x) := by
  have hd := (((hasFDerivAt_pekarBarrierRadius x).const_mul (-a)).exp).const_mul A
  have he := congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] ℝ => L v) hd.fderiv
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply] at he
  change fderiv ℝ (pekarExponentialBarrier A a) x v = _ at he
  rw [he]
  simp only [pekarExponentialBarrier]
  field_simp [(pekarBarrierRadius_pos x).ne']
  <;> ring

end Spatial.Analysis

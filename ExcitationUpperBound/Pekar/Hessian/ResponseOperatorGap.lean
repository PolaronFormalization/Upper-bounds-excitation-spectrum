import ExcitationUpperBound.Pekar.Hessian.ResponseOperatorKernel
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-! Coercivity of the actual Hessian away from its translation modes.
The norm-to-form estimate uses the existing positive-form Cauchy–Schwarz
inequality; compact Fredholm theory supplies the complement lower bound. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace NNReal
namespace Spatial.Analysis
local notation "F" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

/-- The concrete positive complement satisfies its precise norm/form bound. -/
theorem hessian_norm_sq_le (x : F) :
    ‖x - responseOperator x‖ ^ 2 ≤
      ‖ContinuousLinearMap.id ℝ F - responseOperator‖ *
        ⟪x - responseOperator x, x⟫_ℝ := by
  let A := ContinuousLinearMap.id ℝ F - responseOperator
  have hA : A.IsPositive := hessian_positive
  let B : LinearMap.BilinForm ℝ F :=
    { toFun := fun x =>
        { toFun := fun y => ⟪A x,y⟫_ℝ
          map_add' := fun y z => inner_add_right _ _ _
          map_smul' := fun c y => real_inner_smul_right _ _ _ }
      map_add' := by
        intro x y
        ext z
        change ⟪A (x+y),z⟫_ℝ = ⟪A x,z⟫_ℝ + ⟪A y,z⟫_ℝ
        rw [map_add,inner_add_left]
      map_smul' := by
        intro c x
        ext y
        change ⟪A (c • x),y⟫_ℝ = c * ⟪A x,y⟫_ℝ
        rw [map_smul,real_inner_smul_left] }
  have hq : 0 ≤ B x x := hA.inner_nonneg_left x
  have hc := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le B
    (fun y => hA.inner_nonneg_left y) x (A x)
  have hxy : B x (A x) = ‖A x‖ ^ 2 := by
    change ⟪A x,A x⟫_ℝ = ‖A x‖ ^ 2
    exact real_inner_self_eq_norm_sq (A x)
  have hyx : B (A x) x = ‖A x‖ ^ 2 := by
    have hs := hA.isSymmetric (A x) x
    change ⟪A (A x),x⟫_ℝ = ⟪A x,A x⟫_ℝ at hs
    exact hs.trans (real_inner_self_eq_norm_sq _)
  rw [hxy,hyx] at hc
  have hu : B (A x) (A x) ≤ ‖A‖ * ‖A x‖ ^ 2 := by
    calc
      _ ≤ ‖A (A x)‖ * ‖A x‖ := by
        change ⟪A (A x),A x⟫_ℝ ≤ ‖A (A x)‖ * ‖A x‖
        exact (le_abs_self _).trans (norm_inner_le_norm (𝕜 := ℝ) (A (A x)) (A x))
      _ ≤ (‖A‖ * ‖A x‖) * ‖A x‖ := mul_le_mul_of_nonneg_right (A.le_opNorm (A x)) (norm_nonneg _)
      _ = _ := by ring
  have ht := hc.trans (mul_le_mul_of_nonneg_left hu hq)
  change ‖A x‖ ^ 2 ≤ ‖A‖ * B x x
  by_cases hx : A x = 0
  · rw [hx,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (norm_nonneg _) hq
  · have hn : 0 < ‖A x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    by_contra hh
    have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hh)) hn
    nlinarith

private abbrev complementSpace := hessianTranslationSpaceᗮ

private lemma complement_preserved (x : F) (hx : x ∈ complementSpace) :
    responseOperator x ∈ complementSpace := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro w hw
  have hs := responseOperator_traceEstimate.2.1.isSymmetric w x
  change ⟪responseOperator w,x⟫_ℝ = ⟪w,responseOperator x⟫_ℝ at hs
  rw [← hs, responseOperator_eq_self_on_translationSpace w hw]
  exact hx w hw

private def complementRestriction : complementSpace →L[ℝ] complementSpace :=
  responseOperator.restrict complement_preserved

private lemma complementRestriction_compact : IsCompactOperator complementRestriction := by
  change IsCompactOperator (responseOperator.toLinearMap.restrict complement_preserved)
  exact IsCompactOperator.restrict (f := responseOperator.toLinearMap)
    responseOperator_traceEstimate.1 complement_preserved
      hessianTranslationSpace.isClosed_orthogonal

private lemma complementRestriction_no_one :
    ¬ Module.End.HasEigenvalue complementRestriction.toLinearMap (1 : ℝ) := by
  intro he
  obtain ⟨x,hx⟩ := he.exists_hasEigenvector
  have hf := congrArg (fun y : complementSpace => y.val) hx.apply_eq_smul
  change responseOperator x.val = (1 : ℝ) • x.val at hf
  rw [one_smul] at hf
  have hk : x.val ∈ (ContinuousLinearMap.id ℝ F - responseOperator).ker := by
    change x.val - responseOperator x.val = 0
    rw [hf,sub_self]
  rw [hessian_kernel_eq_translationSpace] at hk
  have hh := (hessianTranslationSpace.mem_orthogonal x.val).mp x.property x.val hk
  rw [real_inner_self_eq_norm_sq] at hh
  have hz : x.val = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
  exact hx.2 (Subtype.ext hz)

/-- Strict positivity off the actual translation kernel. The constant is
obtained from the compact restriction, with no supplied spectral gap. -/
theorem hessian_complement_gap :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x : F, x ∈ hessianTranslationSpaceᗮ →
      κ * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 - ⟪x,responseOperator x⟫_ℝ := by
  obtain ⟨C,hC⟩ := IsCompactOperator.antilipschitz_of_not_hasEigenvalue
    complementRestriction_compact (by norm_num : (1 : ℝ) ≠ 0) complementRestriction_no_one
  let A := ContinuousLinearMap.id ℝ F - responseOperator
  let c : ℝ := (C : ℝ) + 1
  let M : ℝ := ‖A‖ + 1
  have hc : 0 < c := by dsimp only [c]; positivity
  have hM : 0 < M := by dsimp only [M]; positivity
  have hden : 0 < c ^ 2 * M := mul_pos (sq_pos_of_pos hc) hM
  refine ⟨(c ^ 2 * M)⁻¹, inv_pos.mpr hden, ?_⟩
  intro y hy
  let x : complementSpace := ⟨y,hy⟩
  have hb : ‖y‖ ≤ (C : ℝ) * ‖A y‖ := by
    have hh := hC.le_mul_dist x 0
    have hh' : ‖x‖ ≤ (C : ℝ) * ‖complementRestriction x - x‖ := by
      simpa using hh
    change ‖y‖ ≤ (C : ℝ) * ‖responseOperator y - y‖ at hh'
    change ‖y‖ ≤ (C : ℝ) * ‖y-responseOperator y‖
    simpa only [norm_sub_rev] using hh'
  have hb' : ‖y‖ ≤ c * ‖A y‖ :=
    hb.trans (mul_le_mul_of_nonneg_right (by dsimp only [c]; linarith) (norm_nonneg _))
  have hs := mul_self_le_mul_self (norm_nonneg y) hb'
  have hs' : ‖y‖ ^ 2 ≤ c ^ 2 * ‖A y‖ ^ 2 := by nlinarith only [hs]
  have hq : 0 ≤ ⟪A y,y⟫_ℝ := hessian_positive.inner_nonneg_left y
  have hn := hessian_norm_sq_le y
  change ‖A y‖ ^ 2 ≤ ‖A‖ * ⟪A y,y⟫_ℝ at hn
  have hn' : ‖A y‖ ^ 2 ≤ M * ⟪A y,y⟫_ℝ :=
    hn.trans (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) hq)
  have ht : ‖y‖ ^ 2 ≤ (c ^ 2 * M) * ⟪A y,y⟫_ℝ := by
    calc
      _ ≤ c ^ 2 * ‖A y‖ ^ 2 := hs'
      _ ≤ c ^ 2 * (M * ⟪A y,y⟫_ℝ) := mul_le_mul_of_nonneg_left hn' (sq_nonneg c)
      _ = _ := by ring
  have he : ⟪A y,y⟫_ℝ = ‖y‖ ^ 2 - ⟪y,responseOperator y⟫_ℝ := by
    change ⟪y-responseOperator y,y⟫_ℝ = _
    rw [inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm (responseOperator y) y]
  rw [← he]
  exact (inv_mul_le_iff₀ hden).mpr ht

end Spatial.Analysis

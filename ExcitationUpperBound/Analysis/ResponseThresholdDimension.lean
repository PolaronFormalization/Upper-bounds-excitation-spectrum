import ExcitationUpperBound.Analysis.Coherent.PositiveResponseCompressionTrace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! One-sided finite spectral comparison. A finite coordinate map proves
that a response threshold contains enough genuine eigenvectors. No ordering
of the cutoff spectrum and no cutoff min--max infrastructure are required. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
namespace Spatial.Analysis
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {n : ℕ}

def finiteOrthonormalSynthesis (u : Fin n → H) : (Fin n → ℝ) →ₗ[ℝ] H where
  toFun c := ∑ i, c i • u i
  map_add' c d := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c d := by simp [mul_smul,Finset.smul_sum]

theorem finiteOrthonormalSynthesis_coordinate (u : Fin n → H) (hu : Orthonormal ℝ u)
    (c : Fin n → ℝ) (i : Fin n) :
    ⟪u i,finiteOrthonormalSynthesis u c⟫_ℝ=c i := hu.inner_right_fintype c i

theorem finiteOrthonormalSynthesis_injective (u : Fin n → H) (hu : Orthonormal ℝ u) :
    Function.Injective (finiteOrthonormalSynthesis u) := by
  intro c d h
  funext i
  have he := congrArg (fun x : H => ⟪u i,x⟫_ℝ) h
  simpa only [finiteOrthonormalSynthesis_coordinate u hu] using he

theorem finiteOrthonormalSynthesis_norm_sq (u : Fin n → H) (hu : Orthonormal ℝ u)
    (c : Fin n → ℝ) : ‖finiteOrthonormalSynthesis u c‖^2=∑ i, (c i)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪∑ i, c i • u i,∑ i, c i • u i⟫_ℝ=_
  rw [hu.inner_sum c c Finset.univ]
  simp only [conj_trivial,← sq]

theorem finiteOrthonormalSynthesis_quadratic (u : Fin n → H) (hu : Orthonormal ℝ u)
    (A : H →L[ℝ] H) (a : Fin n → ℝ) (ha : ∀ i, A (u i)=a i • u i)
    (c : Fin n → ℝ) :
    ⟪finiteOrthonormalSynthesis u c,A (finiteOrthonormalSynthesis u c)⟫_ℝ=
      ∑ i, a i*(c i)^2 := by
  have he : A (finiteOrthonormalSynthesis u c)=∑ i, (a i*c i) • u i := by
    simp only [finiteOrthonormalSynthesis,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,
      ha,smul_smul,mul_comm]
  rw [he]
  change ⟪∑ i, c i • u i,∑ i, (a i*c i) • u i⟫_ℝ=_
  rw [hu.inner_sum c (fun i => a i*c i) Finset.univ]
  apply Finset.sum_congr rfl
  intro i _
  simp only [conj_trivial]
  ring

theorem finiteOrthonormalSynthesis_quadratic_lower
    (u : Fin n → H) (hu : Orthonormal ℝ u) (A : H →L[ℝ] H)
    (a : Fin n → ℝ) (ha : ∀ i, A (u i)=a i • u i) {r : ℝ} (hr : ∀ i, r≤a i)
    (c : Fin n → ℝ) :
    r*‖finiteOrthonormalSynthesis u c‖^2≤
      ⟪finiteOrthonormalSynthesis u c,A (finiteOrthonormalSynthesis u c)⟫_ℝ := by
  rw [finiteOrthonormalSynthesis_norm_sq u hu,finiteOrthonormalSynthesis_quadratic u hu A a ha,
    Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _))

theorem responseEigenbasis_hasSum_norm_sq (b : HilbertBasis I ℝ H) (x : H) :
    HasSum (fun i => ⟪b i,x⟫_ℝ^2) (‖x‖^2) := by
  convert b.hasSum_inner_mul_inner x x using 1
  · funext i
    rw [real_inner_comm x]
    ring
  · exact (real_inner_self_eq_norm_sq x).symm

theorem responseEigenbasis_quadratic_le_off_finite
    (b : HilbertBasis I ℝ H) (E : H →L[ℝ] H) (hE : E.IsSymmetric)
    (d : I → ℝ) (hd : ∀ i, E (b i)=d i • b i) (s : Finset I)
    (r : ℝ) (hr : ∀ i∉s, d i≤r) (x : H) (hx : ∀ i∈s, ⟪b i,x⟫_ℝ=0) :
    ⟪x,E x⟫_ℝ≤r*‖x‖^2 := by
  apply hasSum_le _ (responseEigenbasis_hasSum_quadratic b E hE d hd x)
    ((responseEigenbasis_hasSum_norm_sq b x).mul_left r)
  intro i
  by_cases hi : i∈s
  · simp only [hx i hi,zero_pow (by decide : (2 : ℕ)≠0),mul_zero,le_refl]
  · exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)

theorem quadratic_difference_le_opNorm (A E : H →L[ℝ] H) {ε : ℝ}
    (hε : ‖A-E‖≤ε) (x : H) :
    ⟪x,A x⟫_ℝ-⟪x,E x⟫_ℝ≤ε*‖x‖^2 := by
  rw [← inner_sub_right,← ContinuousLinearMap.sub_apply]
  calc
    _ ≤ ‖⟪x,(A-E) x⟫_ℝ‖ := Real.le_norm_self _
    _ ≤ ‖x‖*‖(A-E) x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖*(ε*‖x‖) := mul_le_mul_of_nonneg_left
      (((A-E).le_opNorm x).trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

def finiteResponseCoordinateMap (u : Fin n → H) (b : HilbertBasis I ℝ H) (s : Finset I) :
    (Fin n → ℝ) →ₗ[ℝ] (s → ℝ) :=
  LinearMap.pi (fun i => (innerSL ℝ (b i.val)).toLinearMap.comp (finiteOrthonormalSynthesis u))

/-- A response threshold has at least the dimension of any spectral test
family which lies strictly above it after the operator perturbation. -/
theorem response_threshold_card_ge
    (u : Fin n → H) (hu : Orthonormal ℝ u) (A E : H →L[ℝ] H)
    (a : Fin n → ℝ) (ha : ∀ i, A (u i)=a i • u i)
    (b : HilbertBasis I ℝ H) (hE : E.IsSymmetric)
    (d : I → ℝ) (hd : ∀ i, E (b i)=d i • b i)
    {ε r t : ℝ} (hε : ‖A-E‖≤ε) (ht : ∀ i, t≤a i) (hsep : r+ε<t)
    (s : Finset I) (hs : ∀ i∉s, d i≤r) : n≤s.card := by
  let F := finiteResponseCoordinateMap u b s
  have hinj : Function.Injective F := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm ?_ bot_le
    intro c hc
    change c=0
    have hz : F c=0 := hc
    let x := finiteOrthonormalSynthesis u c
    have hcoord (i : I) (hi : i∈s) : ⟪b i,x⟫_ℝ=0 := congrFun hz ⟨i,hi⟩
    have hupper := responseEigenbasis_quadratic_le_off_finite b E hE d hd s r hs x hcoord
    have hlower := finiteOrthonormalSynthesis_quadratic_lower u hu A a ha ht c
    have hdiff := quadratic_difference_le_opNorm A E hε x
    have hzero : ‖x‖^2=0 := by
      have hsq := sq_nonneg ‖x‖
      have hmul : (t-(r+ε))*‖x‖^2≤0 := by
        change t*‖x‖^2≤⟪x,A x⟫_ℝ at hlower
        nlinarith
      have hn : ‖x‖^2≤0 := by
        by_contra hn
        have hp := mul_pos (sub_pos.2 hsep) (lt_of_not_ge hn)
        linarith
      exact le_antisymm hn hsq
    have hx : x=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
    apply finiteOrthonormalSynthesis_injective u hu
    simpa only [map_zero] using hx
  have hdim := LinearMap.finrank_le_finrank_of_injective (f := F) hinj
  simpa only [Module.finrank_pi,Module.finrank_self,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,Fintype.card_coe,nsmul_eq_mul,mul_one] using hdim

end Spatial.Analysis

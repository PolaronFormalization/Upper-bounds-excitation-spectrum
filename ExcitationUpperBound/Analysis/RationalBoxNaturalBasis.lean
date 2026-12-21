import ExcitationUpperBound.Analysis.RationalBoxGramSchmidt
import Mathlib.Order.OrderIsoNat
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Infinitely many rational-box residuals survive. Their increasing
natural-number enumeration gives the prescribed real field basis and P_N. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace Topology ENNReal
namespace Spatial.Analysis

private def rationalUnitBoxIndex (n : ℕ) : RationalFieldBoxIndex :=
  ⟨(fun j => if j = 0 then 2 * (n : ℚ) else 0,
    fun j => (if j = 0 then 2 * (n : ℚ) else 0) + 1), by intro j; linarith⟩

private def rationalUnitBoxCorner (n : ℕ) : Spatial.EuclideanSpace3 :=
  WithLp.toLp 2 (fun j : Fin 3 => if j = 0 then 2 * (n : ℝ) else 0)

private lemma rationalUnitBox_eq (n : ℕ) :
    rationalFieldBox (rationalUnitBoxIndex n) =
      halfOpenCoordinateCube (rationalUnitBoxCorner n) 1 := by
  ext x
  simp only [rationalFieldBox, rationalUnitBoxIndex, halfOpenCoordinateCube, rationalUnitBoxCorner,
    Set.mem_setOf_eq]
  apply forall_congr'
  intro j
  by_cases hj : j = 0 <;> simp [hj]

private lemma volume_rationalUnitBox (n : ℕ) :
    (volume : Measure Spatial.EuclideanSpace3) (rationalFieldBox (rationalUnitBoxIndex n)) = 1 := by
  rw [rationalUnitBox_eq,
    measure_congr (halfOpenCoordinateCube_ae_eq_closed (rationalUnitBoxCorner n) 1),
    volume_translatedCoordinateCube _ _ (by norm_num)]
  norm_num

private lemma rationalUnitBox_disjoint {n m : ℕ} (hnm : n ≠ m) :
    rationalFieldBox (rationalUnitBoxIndex n) ∩ rationalFieldBox (rationalUnitBoxIndex m) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hn : (2 : ℝ) * n ≤ x 0 ∧ x 0 < 2 * n + 1 := by
    simpa [rationalUnitBoxIndex] using hx.1 (0 : Fin 3)
  have hm : (2 : ℝ) * m ≤ x 0 ∧ x 0 < 2 * m + 1 := by
    simpa [rationalUnitBoxIndex] using hx.2 (0 : Fin 3)
  rcases lt_or_gt_of_ne hnm with hlt | hlt
  · have hgap : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · have hgap : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith

/-- The source's disjoint unit boxes form an actual real orthonormal sequence. -/
private lemma orthonormal_rationalUnitBoxIndicators :
    Orthonormal ℝ (fun n : ℕ => rationalFieldBoxIndicator (rationalUnitBoxIndex n)) := by
  classical
  rw [orthonormal_iff_ite]
  intro n m
  rw [rationalFieldBoxIndicator_inner]
  by_cases hnm : n = m
  · subst m
    rw [if_pos rfl, Set.inter_self]
    change ((volume : Measure Spatial.EuclideanSpace3)
      (rationalFieldBox (rationalUnitBoxIndex n))).toReal = 1
    rw [volume_rationalUnitBox]
    norm_num
  · rw [if_neg hnm, rationalUnitBox_disjoint hnm]
    simp

private lemma realField_not_finiteDimensional :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) := by
  intro h
  letI := h
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℝ) _
    orthonormal_rationalUnitBoxIndicators.linearIndependent

/-- The least-nonzero-residual procedure cannot stop after finitely many steps. -/
theorem rationalBoxGramSchmidtIndex_infinite : Infinite RationalBoxGramSchmidtIndex := by
  apply not_finite_iff_infinite.mp
  intro hf
  letI := hf
  letI : Fintype RationalBoxGramSchmidtIndex := Fintype.ofFinite _
  have hdim : FiniteDimensional ℝ (Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) :=
    Module.Finite.of_basis rationalBoxHilbertBasis.toOrthonormalBasis.toBasis
  exact realField_not_finiteDimensional hdim

/-- Surviving original enumeration indices, in increasing order. -/
def rationalBoxSurvivingIndex : ℕ ≃o RationalBoxGramSchmidtIndex := by
  letI := rationalBoxGramSchmidtIndex_infinite
  exact Nat.Subtype.orderIsoOfNat {n : ℕ | rationalBoxGramSchmidtVector n ≠ 0}

lemma rationalBoxSurvivingIndex_strictMono :
    StrictMono (fun n : ℕ => (rationalBoxSurvivingIndex n).val) :=
  rationalBoxSurvivingIndex.strictMono

/-- The specified real field basis, indexed by all natural numbers. -/
def rationalFieldBasis (n : ℕ) : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3) :=
  rationalBoxGramSchmidtFamily (rationalBoxSurvivingIndex n)

lemma orthonormal_rationalFieldBasis : Orthonormal ℝ rationalFieldBasis :=
  orthonormal_rationalBoxGramSchmidtFamily.comp rationalBoxSurvivingIndex
    rationalBoxSurvivingIndex.injective

lemma rationalFieldBasis_denseSpan :
    (Submodule.span ℝ (Set.range rationalFieldBasis)).topologicalClosure = ⊤ := by
  have he : Set.range rationalFieldBasis = Set.range rationalBoxGramSchmidtFamily := by
    ext f
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨rationalBoxSurvivingIndex n, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨n, rfl⟩ := rationalBoxSurvivingIndex.surjective i
      exact ⟨n, rfl⟩
  rw [he, rationalBoxGramSchmidtFamily_denseSpan]

def rationalFieldHilbertBasis : HilbertBasis ℕ ℝ
    (Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) :=
  HilbertBasis.mk orthonormal_rationalFieldBasis (by rw [rationalFieldBasis_denseSpan])

@[simp] lemma rationalFieldHilbertBasis_apply (n : ℕ) :
    rationalFieldHilbertBasis n = rationalFieldBasis n :=
  congrFun (HilbertBasis.coe_mk orthonormal_rationalFieldBasis
    (by rw [rationalFieldBasis_denseSpan])) n

/-- Exactly the first-N real projection specified in the blueprint. -/
def rationalFieldProjection (N : ℕ)
    (f : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) :=
  hessianRealFiniteProjection rationalFieldBasis N f

lemma norm_sub_rationalFieldProjection_sq (N : ℕ)
    (f : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖f - rationalFieldProjection N f‖ ^ 2 =
      ‖f‖ ^ 2 - ∑ j ∈ Finset.range N, |⟪rationalFieldBasis j, f⟫_ℝ| ^ 2 := by
  simpa only [rationalFieldProjection, hessianRealFiniteProjection, Real.norm_eq_abs] using
    orthonormal_rationalFieldBasis.norm_sub_sum_inner_smul_sq (Finset.range N) f

/-- These actual finite projections converge strongly to every real field. -/
theorem rationalFieldProjection_tendsto (f : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Filter.Tendsto (fun N => rationalFieldProjection N f) Filter.atTop (𝓝 f) := by
  have ht := (rationalFieldHilbertBasis.hasSum_repr f).tendsto_sum_nat
  simpa only [HilbertBasis.repr_apply_apply, rationalFieldHilbertBasis_apply,
    rationalFieldProjection, hessianRealFiniteProjection] using ht

end Spatial.Analysis

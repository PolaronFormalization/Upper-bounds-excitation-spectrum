import ExcitationUpperBound.Analysis.Translation.MomentumDisplacement
import StrongCoupling.Spatial.Energy.PhysicalVariationalInputs
import Mathlib.Tactic.Linarith

/-!
# The physical fiber form at arbitrary total momentum

The common form domain is the original subspace of physical Fock space. Its
norm is the ambient Fock norm. A complete graph space is used only to define
the singular interaction and prove estimates.
-/

noncomputable section
open scoped InnerProductSpace

namespace Spatial.Bosons

open Spatial.Analysis Spatial.Operators
variable {J : Type*}

local notation "cv" => dilationAmplitude (2 * Real.pi)

/-- The existing singular physical interaction, with its physical negative
coupling and its already scaled number convention. -/
def fiberInteractionGraphForm (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) : BoundedForm (AlphaMomentumNumberGraph b α) :=
  weightedFiberSingularHermitianForm unitConfigurationWeight
    unitConfigurationWeight_measurable (r := 1) (by norm_num)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation b
    unitConfigurationWeight_covariance α hα (-cv)

/-- The joint free action is `(P_f-P, α⁻¹ N^(1/2))` on its original graph. -/
def shiftedFiberFreeAction (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (P : Spatial.EuclideanSpace3) :
    AlphaMomentumNumberGraph b α →L[ℂ]
      PiLp 2 (fun _ : Fin 3 ⊕ Unit => Spatial.Bosons.BosonicFockSpace) :=
  graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) -
    (momentumDisplacement P).comp (alphaFiberAmbient b α)

/-- Graph representation of the physical fiber form at total momentum `P`. -/
def fiberHamiltonianGraphForm (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3) :
    Spatial.Operators.AlgebraicForm (AlphaMomentumNumberGraph b α) := by
  with_reducible exact Spatial.Operators.embeddingForm (shiftedFiberFreeAction b α P) +
    boundedFormAlgebraic (Q := AlphaMomentumNumberGraph b α) (fiberInteractionGraphForm b α hα)

theorem fiberHamiltonianGraphForm_apply (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3)
    (u v : AlphaMomentumNumberGraph b α) :
    fiberHamiltonianGraphForm b α hα P u v =
      ⟪shiftedFiberFreeAction b α P u, shiftedFiberFreeAction b α P v⟫_ℂ +
      fiberInteractionGraphForm b α hα u v := rfl

theorem fiberHamiltonianGraphForm_hermitian (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3)
    (u v : AlphaMomentumNumberGraph b α) :
    fiberHamiltonianGraphForm b α hα P u v =
      star (fiberHamiltonianGraphForm b α hα P v u) := by
  have hV : fiberInteractionGraphForm b α hα u v =
      star (fiberInteractionGraphForm b α hα v u) :=
    weightedFiberSingularHermitianForm_hermitian unitConfigurationWeight
      unitConfigurationWeight_measurable (r := 1) (by norm_num)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation b
      unitConfigurationWeight_covariance α hα (-cv) u v
  rw [fiberHamiltonianGraphForm_apply, fiberHamiltonianGraphForm_apply, star_add, ← hV]
  exact congrArg (fun z : ℂ => z + fiberInteractionGraphForm b α hα u v)
    (inner_conj_symm (𝕜 := ℂ) (shiftedFiberFreeAction b α P u)
      (shiftedFiberFreeAction b α P v)).symm

theorem fiberHamiltonianGraphForm_diagonal (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3)
    (u : AlphaMomentumNumberGraph b α) :
    (fiberHamiltonianGraphForm b α hα P u u).re =
      ‖shiftedFiberFreeAction b α P u‖ ^ 2 +
      (fiberInteractionGraphForm b α hα u u).re := by
  have hinner : (⟪shiftedFiberFreeAction b α P u, shiftedFiberFreeAction b α P u⟫_ℂ).re =
      ‖shiftedFiberFreeAction b α P u‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (shiftedFiberFreeAction b α P u)).symm
  rw [fiberHamiltonianGraphForm_apply, Complex.add_re, hinner]

theorem fiberHamiltonianGraphForm_continuous (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3) :
    Continuous (fun uv : AlphaMomentumNumberGraph b α × AlphaMomentumNumberGraph b α =>
      fiberHamiltonianGraphForm b α hα P uv.1 uv.2) := by
  let K := shiftedFiberFreeAction b α P
  let V := fiberInteractionGraphForm b α hα
  have hK := (K.continuous.comp continuous_fst).inner (𝕜 := ℂ)
    (K.continuous.comp continuous_snd)
  have hV := (V.continuous.comp continuous_fst).clm_apply continuous_snd
  exact hK.add hV

/-- The physical form on `D(P_f) ∩ D(N^(1/2))`, with its ambient Fock norm. -/
def fiberHamiltonianForm (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3) :
    Spatial.Operators.AlgebraicForm (jointMomentumNumber b).domain :=
  ((fiberHamiltonianGraphForm b α hα P).comp (fiberPhysicalGraphLift b α hα)).compl₂
    (fiberPhysicalGraphLift b α hα)

/-- The graph representation covers exactly the original common physical domain. -/
theorem fiberPhysicalGraphLift_bijective (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) : Function.Bijective (fiberPhysicalGraphLift b α hα) := by
  constructor
  · intro u v h
    apply Subtype.ext
    have hamb := congrArg (alphaFiberAmbient b α) h
    simpa only [fiberPhysicalGraphLift_ambient] using hamb
  · intro w
    obtain ⟨v, hv⟩ := (graphLift_bijective (alphaJointMomentumNumber b α)
      (alphaJointMomentumNumber_closed b α)).2 w
    let u : (jointMomentumNumber b).domain :=
      ⟨v.val, (alphaJointMomentumNumber_domain b α (by linarith) v.val).mp v.property⟩
    refine ⟨u, ?_⟩
    rw [← hv]
    change graphLift (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)
      (Submodule.inclusion _ u) = _
    apply congrArg (graphLift (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α))
    exact Subtype.ext rfl

theorem fiberHamiltonianForm_apply (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3)
    (u v : (jointMomentumNumber b).domain) :
    fiberHamiltonianForm b α hα P u v =
      fiberHamiltonianGraphForm b α hα P
        (fiberPhysicalGraphLift b α hα u) (fiberPhysicalGraphLift b α hα v) := rfl

theorem fiberHamiltonianForm_zero_momentum (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) :
    fiberHamiltonianForm b α hα 0 = zeroMomentumPhysicalForm b α hα := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [fiberHamiltonianForm_apply, fiberHamiltonianGraphForm_apply,
    zeroMomentumPhysicalForm_apply, weightedFiberHamiltonianForm_apply]
  simp only [shiftedFiberFreeAction, sub_apply,
    ContinuousLinearMap.comp_apply, momentumDisplacement_zero, sub_zero,
    fiberInteractionGraphForm]

theorem fiberHamiltonianForm_hermitian (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3)
    (u v : (jointMomentumNumber b).domain) :
    fiberHamiltonianForm b α hα P u v =
      star (fiberHamiltonianForm b α hα P v u) :=
  fiberHamiltonianGraphForm_hermitian b α hα P _ _

/-- A fixed interaction remainder at relative graph bound one quarter. -/
def fiberInteractionRemainder (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) : ℝ :=
  (weightedFiberSingularHermitianForm_infinitesimal_graph_bound
    unitConfigurationWeight unitConfigurationWeight_measurable (r := 1) (by norm_num)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation b
    unitConfigurationWeight_covariance (-cv) (1 / 4) (by norm_num)).choose

theorem fiberInteractionRemainder_nonneg (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) :
    0 ≤ fiberInteractionRemainder b :=
  (weightedFiberSingularHermitianForm_infinitesimal_graph_bound
    unitConfigurationWeight unitConfigurationWeight_measurable (r := 1) (by norm_num)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation b
    unitConfigurationWeight_covariance (-cv) (1 / 4) (by norm_num)).choose_spec.1

theorem fiberInteractionRemainder_bound (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (u : AlphaMomentumNumberGraph b α) :
    ‖fiberInteractionGraphForm b α hα u u‖ ≤
      (1 / 4 : ℝ) * ‖u‖ ^ 2 +
      fiberInteractionRemainder b * ‖alphaFiberAmbient b α u‖ ^ 2 :=
  (weightedFiberSingularHermitianForm_infinitesimal_graph_bound
    unitConfigurationWeight unitConfigurationWeight_measurable (r := 1) (by norm_num)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation b
    unitConfigurationWeight_covariance (-cv) (1 / 4) (by norm_num)).choose_spec.2 α hα u

/-- The explicit physical lower-bound constant from the momentum graph comparison. -/
def fiberMomentumRemainder (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) : ℝ :=
  fiberInteractionRemainder b + 1 / 4 + ‖P‖ ^ 2 / 2

theorem fiberMomentumRemainder_nonneg (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) : 0 ≤ fiberMomentumRemainder b P := by
  unfold fiberMomentumRemainder
  nlinarith [fiberInteractionRemainder_nonneg b, sq_nonneg ‖P‖]

theorem fiberGraph_norm_sq_le_shifted_free (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (u : AlphaMomentumNumberGraph b α) :
    ‖u‖ ^ 2 ≤ 2 * ‖shiftedFiberFreeAction b α P u‖ ^ 2 +
      (1 + 2 * ‖P‖ ^ 2) * ‖alphaFiberAmbient b α u‖ ^ 2 := by
  have hgraph := graphDomain_norm_sq (alphaJointMomentumNumber b α)
    (alphaJointMomentumNumber_closed b α) u
  have hshift := norm_sq_le_two_shifted_norm_sq
    (graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u)
    (momentumDisplacement P (alphaFiberAmbient b α u))
  rw [momentumDisplacement_norm_sq] at hshift
  change _ ≤ 2 * ‖shiftedFiberFreeAction b α P u‖ ^ 2 + _ at hshift
  change ‖u‖ ^ 2 = ‖alphaFiberAmbient b α u‖ ^ 2 + _ at hgraph
  nlinarith

/-- Two-sided physical energy bounds, with no spectral or eigenvalue assumption. -/
theorem fiberHamiltonianGraphForm_free_bounds (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3)
    (u : AlphaMomentumNumberGraph b α) :
    (1 / 2 : ℝ) * ‖shiftedFiberFreeAction b α P u‖ ^ 2 -
        fiberMomentumRemainder b P * ‖alphaFiberAmbient b α u‖ ^ 2 ≤
        (fiberHamiltonianGraphForm b α hα P u u).re ∧
    (fiberHamiltonianGraphForm b α hα P u u).re ≤
        (3 / 2 : ℝ) * ‖shiftedFiberFreeAction b α P u‖ ^ 2 +
        fiberMomentumRemainder b P * ‖alphaFiberAmbient b α u‖ ^ 2 := by
  have hgraph := fiberGraph_norm_sq_le_shifted_free b α P u
  have hinteraction := (Complex.abs_re_le_norm (fiberInteractionGraphForm b α hα u u)).trans
    (fiberInteractionRemainder_bound b α hα u)
  obtain ⟨hlower, hupper⟩ := abs_le.mp hinteraction
  rw [fiberHamiltonianGraphForm_diagonal]
  unfold fiberMomentumRemainder
  constructor <;> nlinarith

theorem shiftedFiberFreeAction_norm_sq_bound (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (u : AlphaMomentumNumberGraph b α) :
    ‖shiftedFiberFreeAction b α P u‖ ^ 2 ≤
      2 * (1 + ‖P‖ ^ 2) * ‖u‖ ^ 2 := by
  let K := graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)
  let S := momentumDisplacement P (alphaFiberAmbient b α u)
  have hshift := norm_sq_le_two_shifted_norm_sq (K u - S) (-S)
  simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at hshift
  have hS : ‖S‖ ^ 2 = ‖P‖ ^ 2 * ‖alphaFiberAmbient b α u‖ ^ 2 :=
    momentumDisplacement_norm_sq P _
  have hgraph : ‖u‖ ^ 2 = ‖alphaFiberAmbient b α u‖ ^ 2 + ‖K u‖ ^ 2 :=
    graphDomain_norm_sq (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u
  change ‖K u - S‖ ^ 2 ≤ _
  nlinarith [sq_nonneg ‖alphaFiberAmbient b α u‖,
    mul_nonneg (sq_nonneg ‖P‖) (sq_nonneg ‖K u‖)]

/-- Equivalence of the positive shifted form norm and the original complete
graph norm, with explicit constants depending only on fixed momentum. -/
theorem fiberHamiltonianGraphForm_shift_bounds (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3)
    (u : AlphaMomentumNumberGraph b α) :
    (1 / (5 + 2 * ‖P‖ ^ 2)) * ‖u‖ ^ 2 ≤
        (fiberHamiltonianGraphForm b α hα P u u).re +
          (fiberMomentumRemainder b P + 1) * ‖alphaFiberAmbient b α u‖ ^ 2 ∧
    (fiberHamiltonianGraphForm b α hα P u u).re +
        (fiberMomentumRemainder b P + 1) * ‖alphaFiberAmbient b α u‖ ^ 2 ≤
      (4 + 3 * ‖P‖ ^ 2 + 2 * fiberMomentumRemainder b P) * ‖u‖ ^ 2 := by
  obtain ⟨hlower, hupper⟩ := fiberHamiltonianGraphForm_free_bounds b α hα P u
  have hgraph := fiberGraph_norm_sq_le_shifted_free b α P u
  have hfree := shiftedFiberFreeAction_norm_sq_bound b α P u
  have hnorm := graphDomain_norm_sq (alphaJointMomentumNumber b α)
    (alphaJointMomentumNumber_closed b α) u
  change ‖u‖ ^ 2 = ‖alphaFiberAmbient b α u‖ ^ 2 + _ at hnorm
  have hB := fiberMomentumRemainder_nonneg b P
  have hdenom : 0 < 5 + 2 * ‖P‖ ^ 2 := by nlinarith [sq_nonneg ‖P‖]
  constructor
  · have hmult := mul_le_mul_of_nonneg_left hlower hdenom.le
    have hprod := mul_nonneg (sq_nonneg ‖P‖) (sq_nonneg ‖shiftedFiberFreeAction b α P u‖)
    have hbound : ‖u‖ ^ 2 ≤
        ((fiberHamiltonianGraphForm b α hα P u u).re +
          (fiberMomentumRemainder b P + 1) * ‖alphaFiberAmbient b α u‖ ^ 2) *
          (5 + 2 * ‖P‖ ^ 2) := by
      nlinarith [sq_nonneg ‖shiftedFiberFreeAction b α P u‖,
        sq_nonneg ‖alphaFiberAmbient b α u‖]
    have hdiv := (div_le_iff₀ hdenom).mpr hbound
    simpa only [one_div_mul_eq_div] using hdiv
  · have hprod := mul_nonneg (show 0 ≤ 2 * fiberMomentumRemainder b P + 1 by linarith)
      (sq_nonneg ‖graphAction (alphaJointMomentumNumber b α)
        (alphaJointMomentumNumber_closed b α) u‖)
    nlinarith

/-- Closed-form data for the physical fiber Hamiltonian at arbitrary momentum.
The embedding is the original dense inclusion into physical Fock space. -/
def fiberHamiltonianClosedData (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3) :
    Spatial.Operators.CoerciveFormData (AlphaMomentumNumberGraph b α) Spatial.Bosons.BosonicFockSpace where
  embedding := alphaFiberAmbient b α
  embedding_injective := alphaFiberAmbient_injective b α
  embedding_dense := alphaFiberAmbient_dense b α hα
  form := fiberHamiltonianGraphForm b α hα P
  hermitian := fiberHamiltonianGraphForm_hermitian b α hα P
  continuous_form := fiberHamiltonianGraphForm_continuous b α hα P
  shift := fiberMomentumRemainder b P + 1
  lower := 1 / (5 + 2 * ‖P‖ ^ 2)
  upper := 4 + 3 * ‖P‖ ^ 2 + 2 * fiberMomentumRemainder b P
  lower_pos := by positivity
  lower_le_upper := by
    have hdenom : 0 < 5 + 2 * ‖P‖ ^ 2 := by nlinarith [sq_nonneg ‖P‖]
    have hsmall : 1 / (5 + 2 * ‖P‖ ^ 2) ≤ (1 : ℝ) := by
      apply (div_le_iff₀ hdenom).mpr
      nlinarith [sq_nonneg ‖P‖]
    nlinarith [sq_nonneg ‖P‖, fiberMomentumRemainder_nonneg b P]
  lower_bound u := (fiberHamiltonianGraphForm_shift_bounds b α hα P u).1
  upper_bound u := (fiberHamiltonianGraphForm_shift_bounds b α hα P u).2

theorem fiberHamiltonianGraphForm_closed (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3) :
    CompleteSpace (EnergySpace (fiberHamiltonianClosedData b α hα P)) := inferInstance

theorem fiberHamiltonianForm_semibounded (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3) :
    ∀ u : (jointMomentumNumber b).domain,
      -fiberMomentumRemainder b P * ‖u‖ ^ 2 ≤
        SpatialVariational.energy (fiberHamiltonianForm b α hα P) u := by
  intro u
  have hlower := (fiberHamiltonianGraphForm_free_bounds b α hα P
    (fiberPhysicalGraphLift b α hα u)).1
  rw [fiberPhysicalGraphLift_ambient] at hlower
  change -fiberMomentumRemainder b P * ‖u.val‖ ^ 2 ≤
    (fiberHamiltonianGraphForm b α hα P
      (fiberPhysicalGraphLift b α hα u) (fiberPhysicalGraphLift b α hα u)).re
  nlinarith [sq_nonneg ‖shiftedFiberFreeAction b α P (fiberPhysicalGraphLift b α hα u)‖]

end Spatial.Bosons

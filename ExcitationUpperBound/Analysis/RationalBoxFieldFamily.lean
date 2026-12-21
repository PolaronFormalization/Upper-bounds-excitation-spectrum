import ExcitationUpperBound.Pekar.Hessian.HessianRealFieldCoordinates
import ExcitationUpperBound.Analysis.Gaussian.CubicalPartition
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The literal countable rational-box family specified by the field-basis
construction. Density and Gram--Schmidt enumeration are subsequent steps. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
namespace Spatial.Analysis

/-- Nondegenerate bounded rectangular boxes with rational endpoints. -/
abbrev RationalFieldBoxIndex :=
  {ab : (Fin 3 → ℚ) × (Fin 3 → ℚ) // ∀ j, ab.1 j < ab.2 j}

def rationalFieldBox (q : RationalFieldBoxIndex) : Set Spatial.EuclideanSpace3 :=
  {x | ∀ j : Fin 3, x j ∈ Ico (q.val.1 j : ℝ) (q.val.2 j : ℝ)}

lemma measurableSet_rationalFieldBox (q : RationalFieldBoxIndex) :
    MeasurableSet (rationalFieldBox q) := by
  have he : rationalFieldBox q = ⋂ j : Fin 3,
      (fun x : Spatial.EuclideanSpace3 => x j) ⁻¹' Ico (q.val.1 j : ℝ) (q.val.2 j : ℝ) := by
    ext x
    simp only [rationalFieldBox, mem_setOf_eq, mem_iInter, mem_preimage]
  rw [he]
  exact MeasurableSet.iInter (fun j => measurableSet_Ico.preimage
    (EuclideanSpace.proj j : Spatial.EuclideanSpace3 →L[ℝ] ℝ).continuous.measurable)

/-- Every chosen box has finite actual Euclidean volume. -/
lemma volume_rationalFieldBox_ne_top (q : RationalFieldBoxIndex) :
    (volume : Measure Spatial.EuclideanSpace3) (rationalFieldBox q) ≠ ∞ := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)
  let C : Set (Fin 3 → ℝ) := Set.pi univ (fun j => Icc (q.val.1 j : ℝ) (q.val.2 j : ℝ))
  have hc : IsCompact C := isCompact_univ_pi (fun j => isCompact_Icc)
  have hi : IsCompact (e.symm '' C) := hc.image e.symm.continuous
  have hs : rationalFieldBox q ⊆ e.symm '' C := by
    intro x hx
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    change ∀ j ∈ (univ : Set (Fin 3)), x j ∈ Icc (q.val.1 j : ℝ) (q.val.2 j : ℝ)
    intro j hj
    exact ⟨(hx j).1, (hx j).2.le⟩
  exact ((measure_mono hs).trans_lt hi.measure_lt_top).ne

/-- The source's actual real-L² indicator, with no replacement field carrier. -/
def rationalFieldBoxIndicator (q : RationalFieldBoxIndex) :
    Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3) :=
  indicatorConstLp 2 (measurableSet_rationalFieldBox q)
    (volume_rationalFieldBox_ne_top q) (1 : ℝ)

lemma rationalFieldBoxIndicator_ae (q : RationalFieldBoxIndex) :
    rationalFieldBoxIndicator q =ᵐ[volume]
      (rationalFieldBox q).indicator (fun _ => (1 : ℝ)) :=
  indicatorConstLp_coeFn

lemma memLp_rationalFieldBoxIndicator (q : RationalFieldBoxIndex) :
    MemLp ((rationalFieldBox q).indicator (fun _ => (1 : ℝ))) 2
      (volume : Measure Spatial.EuclideanSpace3) :=
  (Lp.memLp (rationalFieldBoxIndicator q)).ae_eq (rationalFieldBoxIndicator_ae q)

/-- The prescribed indicator family is genuinely countable. -/
lemma rationalFieldBoxIndicator_countable :
    (Set.range rationalFieldBoxIndicator).Countable := Set.countable_range _

lemma rationalFieldBoxIndicator_inner (p q : RationalFieldBoxIndex) :
    ⟪rationalFieldBoxIndicator p, rationalFieldBoxIndicator q⟫_ℝ =
      (volume : Measure Spatial.EuclideanSpace3).real (rationalFieldBox p ∩ rationalFieldBox q) :=
  L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
    (measurableSet_rationalFieldBox p) (measurableSet_rationalFieldBox q)
    (volume_rationalFieldBox_ne_top p) (volume_rationalFieldBox_ne_top q)

end Spatial.Analysis

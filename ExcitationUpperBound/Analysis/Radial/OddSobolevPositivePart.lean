import ExcitationUpperBound.Analysis.Radial.OddSobolevCore
import ExcitationUpperBound.Analysis.CompactOddPositivePart
import StrongCoupling.Spatial.Analysis.L2Quotient

/-! Positive-half-space zero extension of an arbitrary actual odd H¹ vector.
The mask is a genuine complex-linear L² contraction; the all-coordinate
H¹ conclusion follows from the audited compact odd cutoffs and closed graph. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis

private def positiveHalfSpaceSymbol (n : Spatial.EuclideanSpace3) :
    Spatial.EuclideanSpace3 → ℂ :=
  (affinePositiveHalfSpace n 0).indicator (fun _ => 1)

private lemma positiveHalfSpaceSymbol_measurable (n : Spatial.EuclideanSpace3) :
    Measurable (positiveHalfSpaceSymbol n) :=
  measurable_const.indicator (isOpen_affinePositiveHalfSpace n 0).measurableSet

private lemma positiveHalfSpaceSymbol_bound (n : Spatial.EuclideanSpace3) :
    ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, ‖positiveHalfSpaceSymbol n x‖ ≤ (1 : ℝ) := by
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ affinePositiveHalfSpace n 0
  · simp only [positiveHalfSpaceSymbol, Set.indicator_of_mem hx, norm_one, le_refl]
  · simp only [positiveHalfSpaceSymbol, Set.indicator_of_notMem hx, norm_zero, zero_le_one]

/-- Genuine complex-linear mask on the original global OnePhonon carrier. -/
def positiveHalfSpaceCLM (n : Spatial.EuclideanSpace3) : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  boundedMultiplier (E := ℂ) (positiveHalfSpaceSymbol n) (positiveHalfSpaceSymbol_measurable n)
    (positiveHalfSpaceSymbol_bound n)

lemma positiveHalfSpaceCLM_apply (n : Spatial.EuclideanSpace3) (u : Spatial.OnePhonon) :
    positiveHalfSpaceCLM n u = positiveHalfSpaceLp n u := by
  apply Lp.ext
  filter_upwards [boundedMultiplier_ae (E := ℂ) (positiveHalfSpaceSymbol n)
    (positiveHalfSpaceSymbol_measurable n) (positiveHalfSpaceSymbol_bound n) u,
    positiveHalfSpaceLp_ae n u] with x hm hp
  change positiveHalfSpaceCLM n u x = positiveHalfSpaceLp n u x
  change positiveHalfSpaceSymbol n x • u x = positiveHalfSpaceCLM n u x at hm
  change positiveHalfSpaceLp n u x = (affinePositiveHalfSpace n 0).indicator u x at hp
  rw [← hm, hp]
  by_cases hx : x ∈ affinePositiveHalfSpace n 0
  · simp only [positiveHalfSpaceSymbol, Set.indicator_of_mem hx, one_smul]
  · simp only [positiveHalfSpaceSymbol, Set.indicator_of_notMem hx, zero_smul]

lemma positiveHalfSpaceCLM_opNorm_le (n : Spatial.EuclideanSpace3) :
    ‖positiveHalfSpaceCLM n‖ ≤ 1 :=
  boundedMultiplier_opNorm_le _ _ zero_le_one (positiveHalfSpaceSymbol_bound n)

lemma positiveHalfSpaceLp_norm_le (n : Spatial.EuclideanSpace3) (u : Spatial.OnePhonon) :
    ‖positiveHalfSpaceLp n u‖ ≤ ‖u‖ := by
  rw [← positiveHalfSpaceCLM_apply]
  exact ((positiveHalfSpaceCLM n).le_opNorm u).trans
    ((mul_le_mul_of_nonneg_right (positiveHalfSpaceCLM_opNorm_le n) (norm_nonneg u)).trans_eq (one_mul _))

lemma continuous_positiveHalfSpaceLp (n : Spatial.EuclideanSpace3) : Continuous (positiveHalfSpaceLp n) := by
  have he : positiveHalfSpaceLp n = positiveHalfSpaceCLM n :=
    funext (fun u => (positiveHalfSpaceCLM_apply n u).symm)
  rw [he]
  exact (positiveHalfSpaceCLM n).continuous

/-- The zero extension of an actual odd restriction belongs to the original
H¹ graph, with all four coordinates equal to the actual half-space masks. -/
theorem exists_oddSobolev_positiveHalfSpace
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (g : SobolevWeakSpace 1)
    (hodd : sobolevOrthogonalIsometry (normalReflection n) g = -g) :
    ∃ h : SobolevWeakSpace 1, ∀ β : SobolevMultiIndex 1,
      h.val β = positiveHalfSpaceLp n (g.val β) := by
  obtain ⟨φ, hφ, ht⟩ := exists_odd_sobolevCore_approximation n g hodd
  have hex (k : ℕ) := exists_compactOdd_positivePart n hn (φ k) (hφ k)
    (fun m : ℕ => 1 / ((m : ℝ) + 1)) (fun m => by positivity)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose h hh hcutoff using hex
  have hc (β : SobolevMultiIndex 1) :
      Tendsto (fun k => (h k).val β) atTop (𝓝 (positiveHalfSpaceLp n (g.val β))) := by
    have hcoord := ((sobolevCoordinateCLM 1 β).continuous.tendsto g).comp ht
    have hm := ((continuous_positiveHalfSpaceLp n).tendsto (g.val β)).comp hcoord
    change Tendsto (fun k => positiveHalfSpaceLp n ((compactTestToSobolev 1 (φ k)).val β))
      atTop (𝓝 (positiveHalfSpaceLp n (g.val β))) at hm
    simpa only [hh] using hm
  obtain ⟨f, hf, _⟩ := exists_sobolevWeakSpace_coordinate_limit h
    (fun β => positiveHalfSpaceLp n (g.val β)) hc
  exact ⟨f, hf⟩

end Spatial.Analysis

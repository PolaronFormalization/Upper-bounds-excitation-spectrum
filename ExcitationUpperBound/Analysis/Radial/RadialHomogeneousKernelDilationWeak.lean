import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelDilationSpatial

/-! The actual H¹ dilation response satisfies the genuine compact-test
linearized equation with source −2Q. All local/nonlocal source terms are
constructed as L² functions from proved bounded Coulomb potentials. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff ENNReal
namespace Spatial.Analysis

/-- Exact L² packaging of L₊R=−2Q, with no domain or equation packet. -/
theorem exists_pekarUnitDilation_weak_response :
    ∃ f : Spatial.OnePhonon,
      f =ᵐ[volume] (fun x => pekarUnitChoquardPotential x * pekarUnitDilationRepresentative x +
        2 * coulombPotential (fun y => pekarUnitChoquardRepresentative y *
          (pekarUnitDilationRealRepresentative y : ℂ)) x * pekarUnitChoquardRepresentative x -
        2 * pekarUnitChoquardRepresentative x) ∧
      WeakLaplacianEquation 1 (pekarUnitDilationSobolev.val (SobolevMultiIndex.zero 1)) f := by
  let C : Spatial.EuclideanSpace3 → ℂ := coulombPotential (fun y =>
    pekarUnitChoquardRepresentative y * (pekarUnitDilationRealRepresentative y : ℂ))
  have hden : (fun y => pekarUnitChoquardRepresentative y * (pekarUnitDilationRealRepresentative y : ℂ)) =
      (fun y : Spatial.EuclideanSpace3 => ((pekarUnitChoquardRadialProfile ‖y‖ *
        pekarUnitDilationRadialProfile ‖y‖ : ℝ) : ℂ)) := by
    funext y
    rw [pekarUnitChoquardRepresentative_radial_profile, pekarUnitDilationRealRepresentative_radial,
      ← Complex.ofReal_mul]
  have hCtop : MemLp C ∞ (volume : Measure Spatial.EuclideanSpace3) := by
    dsimp only [C]
    rw [hden]
    exact coulombPotential_memLp_top pekarUnitDilation_density_memLp_one.ofReal
      pekarUnitDilation_density_memLp_three.ofReal
  obtain ⟨B, hB, hb⟩ := exists_pekarUnitChoquardPotential_bound
  have hVtop : MemLp pekarUnitChoquardPotential ∞ (volume : Measure Spatial.EuclideanSpace3) :=
    memLp_top_of_bound pekarUnitChoquardPotential_continuous.aestronglyMeasurable B
      (Eventually.of_forall hb)
  have hR₂ : MemLp pekarUnitDilationRepresentative 2 (volume : Measure Spatial.EuclideanSpace3) :=
    (memLp_congr_ae pekarUnitDilationSobolev_zeroth_ae).mp
      (Lp.memLp (pekarUnitDilationSobolev.val (SobolevMultiIndex.zero 1)))
  let F : Spatial.EuclideanSpace3 → ℂ := fun x =>
    pekarUnitChoquardPotential x * pekarUnitDilationRepresentative x +
      2 * C x * pekarUnitChoquardRepresentative x - 2 * pekarUnitChoquardRepresentative x
  have hF₂ : MemLp F 2 (volume : Measure Spatial.EuclideanSpace3) := by
    have hA : MemLp (fun x => pekarUnitChoquardPotential x * pekarUnitDilationRepresentative x) 2 volume :=
      hVtop.mul hR₂
    have hB : MemLp (fun x => 2 * C x * pekarUnitChoquardRepresentative x) 2 volume := by
      have hprod : MemLp (fun x : Spatial.EuclideanSpace3 => C x * pekarUnitChoquardRepresentative x)
          2 (volume : Measure Spatial.EuclideanSpace3) :=
        hCtop.mul pekarUnitChoquardRepresentative_memLp_two
      have h := hprod.const_mul (2 : ℂ)
      convert h using 1
      funext x
      ring
    exact (hA.add hB).sub (pekarUnitChoquardRepresentative_memLp_two.const_mul (2 : ℂ))
  let f : Spatial.OnePhonon := hF₂.toLp F
  have hf : f =ᵐ[volume] F := hF₂.coeFn_toLp
  refine ⟨f, hf, ?_⟩
  apply weakLaplacianEquation_of_classical 1 _ f
    (fun x => (pekarUnitDilationRealRepresentative x : ℂ)) F
    (Complex.ofRealCLM.contDiff.comp pekarUnitDilationRealRepresentative_contDiff)
    pekarUnitDilationSobolev_real_ae hf
  intro x
  have he := pekarUnitDilation_linearized_spatial x
  unfold pekarUnitLinearizedExpression at he
  dsimp only [F, C]
  rw [← pekarUnitDilationRealRepresentative_cast x]
  simp only [Complex.ofReal_one, one_mul]
  linear_combination he

end Spatial.Analysis

import ExcitationUpperBound.Analysis.Sobolev.SobolevSmoothChainRule
import ExcitationUpperBound.Analysis.Sobolev.SobolevRealCoordinates

/-! Real and imaginary parts of the original H¹ graph, needed for the
literal z=h+ik tangent chart. The audited bounded-C¹ chain rule supplies
the real projection and all its actual weak coordinates. -/
noncomputable section
open MeasureTheory Filter
open scoped NNReal
namespace Spatial.Analysis

theorem exists_pekarTangentChart_real_part (g : SobolevWeakSpace 1) :
    ∃ h : SobolevRealWeakSpace 1, ∀ β : SobolevMultiIndex 1,
      h.val β =ᵐ[volume] (fun x => ((g.val β x).re : ℂ)) := by
  let F : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  have hbound (z : ℂ) : ‖fderiv ℝ F z‖ ≤ (‖F‖₊ : ℝ) := by
    have he : fderiv ℝ F z = F := F.hasFDerivAt.fderiv
    rw [he]
    exact le_rfl
  obtain ⟨v, hv₀, hv₁⟩ := exists_sobolev_smoothComposition F F.contDiff (map_zero F) ‖F‖₊ hbound g
  have hv : ∀ β : SobolevMultiIndex 1,
      v.val β =ᵐ[volume] (fun x => ((g.val β x).re : ℂ)) := by
    intro β
    obtain ⟨o, rfl⟩ := sobolevOrderOneIndexEquiv.surjective β
    cases o with
    | none => exact hv₀
    | some j =>
      filter_upwards [hv₁ j] with x hx
      have he : fderiv ℝ F (g.val (SobolevMultiIndex.zero 1) x) = F :=
        F.hasFDerivAt.fderiv
      rw [he] at hx
      exact hx
  have hmem : v.val ∈ sobolevRealWeakGraph 1 := by
    apply (mem_sobolevRealWeakGraph_iff v.val).mpr
    refine ⟨v.property, ?_⟩
    intro β
    apply Lp.ext
    filter_upwards [sobolevL2Conjugation_ae (v.val β), hv β] with x hx hr
    rw [hx, hr]
    simp
  exact ⟨⟨v.val, hmem⟩, hv⟩

theorem exists_pekarTangentChart_imag_part (g : SobolevWeakSpace 1) :
    ∃ k : SobolevRealWeakSpace 1, ∀ β : SobolevMultiIndex 1,
      k.val β =ᵐ[volume] (fun x => ((g.val β x).im : ℂ)) := by
  obtain ⟨k, hk⟩ := exists_pekarTangentChart_real_part ((-Complex.I) • g)
  refine ⟨k, ?_⟩
  intro β
  filter_upwards [hk β, Lp.coeFn_smul (-Complex.I) (g.val β)] with x hx hs
  simp only [Pi.smul_apply] at hs
  change k.val β x = ((((-Complex.I) • g.val β) x).re : ℂ) at hx
  rw [hs] at hx
  simpa [smul_eq_mul, Complex.mul_re] using hx

/-- The actual graph decomposition, with all original coordinates represented. -/
theorem exists_pekarTangentChart_real_imag (g : SobolevWeakSpace 1) :
    ∃ h k : SobolevRealWeakSpace 1,
      g = SobolevRealWeakSpace.toComplex h + Complex.I • SobolevRealWeakSpace.toComplex k ∧
      (∀ β : SobolevMultiIndex 1, h.val β =ᵐ[volume] (fun x => ((g.val β x).re : ℂ))) ∧
      (∀ β : SobolevMultiIndex 1, k.val β =ᵐ[volume] (fun x => ((g.val β x).im : ℂ))) := by
  obtain ⟨h, hh⟩ := exists_pekarTangentChart_real_part g
  obtain ⟨k, hk⟩ := exists_pekarTangentChart_imag_part g
  refine ⟨h, k, ?_, hh, hk⟩
  apply sobolevWeakSpace_zeroth_injective 1
  change g.val (SobolevMultiIndex.zero 1) = h.val (SobolevMultiIndex.zero 1) +
    Complex.I • k.val (SobolevMultiIndex.zero 1)
  apply Lp.ext
  filter_upwards [hh (SobolevMultiIndex.zero 1), hk (SobolevMultiIndex.zero 1),
    Lp.coeFn_add (h.val (SobolevMultiIndex.zero 1)) (Complex.I • k.val (SobolevMultiIndex.zero 1)),
    Lp.coeFn_smul Complex.I (k.val (SobolevMultiIndex.zero 1))] with x hx hy ha hs
  simp only [Pi.add_apply, Pi.smul_apply] at ha hs
  rw [ha, hs, hx, hy]
  change g.val (SobolevMultiIndex.zero 1) x =
    ((g.val (SobolevMultiIndex.zero 1) x).re : ℂ) +
      Complex.I * ((g.val (SobolevMultiIndex.zero 1) x).im : ℂ)
  simpa only [mul_comm] using (Complex.re_add_im (g.val (SobolevMultiIndex.zero 1) x)).symm

end Spatial.Analysis

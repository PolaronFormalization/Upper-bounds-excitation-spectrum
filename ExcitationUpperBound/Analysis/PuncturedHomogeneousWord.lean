import ExcitationUpperBound.Analysis.Riesz.RieszKernelPuncturedSmoothness
import Mathlib.Analysis.Calculus.FDeriv.Congr
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Spatial.Analysis

theorem coordinateWordDerivative_homogeneous_punctured
    (f : Spatial.EuclideanSpace3 → ℝ) (hf : ContDiffOn ℝ ∞ f ({0}ᶜ : Set Spatial.EuclideanSpace3))
    (d : ℕ) (hhom : ∀ r : ℝ, 0 < r → ∀ x : Spatial.EuclideanSpace3, x ≠ 0 → r^d*f (r • x)=f x)
    (w : List (Fin 3)) : ∀ r : ℝ, 0 < r → ∀ x : Spatial.EuclideanSpace3, x ≠ 0 →
      r^(d+w.length)*coordinateWordDerivative w f (r • x)=coordinateWordDerivative w f x := by
  induction w with
  | nil => simpa only [List.length_nil,Nat.add_zero,coordinateWordDerivative,List.map_nil,ContDiff.directionWordDerivative] using hhom
  | cons j w ih =>
    intro r hr x hx
    let g := coordinateWordDerivative w f
    let N : ℕ := d+w.length
    have hopen : IsOpen ({0}ᶜ : Set Spatial.EuclideanSpace3) := isClosed_singleton.isOpen_compl
    have hg : ContDiffOn ℝ ∞ g ({0}ᶜ : Set Spatial.EuclideanSpace3) :=
      coordinateWordDerivative_contDiffOn_open f {0}ᶜ hopen hf w
    have hrx : r • x ≠ 0 := smul_ne_zero hr.ne' hx
    have hdx := (hg.contDiffAt (hopen.mem_nhds (show x ∈ ({0}ᶜ : Set Spatial.EuclideanSpace3) from hx))).differentiableAt (by simp)
    have hdr := (hg.contDiffAt (hopen.mem_nhds (show r • x ∈ ({0}ᶜ : Set Spatial.EuclideanSpace3) from hrx))).differentiableAt (by simp)
    let S : Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3 := r • ContinuousLinearMap.id ℝ _
    have hs : HasFDerivAt (fun z : Spatial.EuclideanSpace3 => r • z) S x := S.hasFDerivAt
    have hl := (hdr.hasFDerivAt.comp x hs).const_smul (r^N)
    have hl' : HasFDerivAt (fun z => r^N*g (r • z))
        ((r^N) • (fderiv ℝ g (r • x)).comp S) x := by
      convert hl using 1 <;> rfl
    have heq : g =ᶠ[𝓝 x] (fun z => r^N*g (r • z)) := by
      filter_upwards [hopen.mem_nhds (show x ∈ ({0}ᶜ : Set Spatial.EuclideanSpace3) from hx)] with z hz
      exact (ih r hr z hz).symm
    have he := congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] ℝ => L (momentumAxis j))
      ((hl'.congr_of_eventuallyEq heq).unique hdx.hasFDerivAt)
    have he' : r^N*(r*fderiv ℝ g (r • x) (momentumAxis j))=fderiv ℝ g x (momentumAxis j) := by
      simpa only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,S,
        ContinuousLinearMap.id_apply,map_smul,smul_eq_mul] using he
    change r^(d+(j::w).length)*fderiv ℝ g (r • x) (momentumAxis j)=fderiv ℝ g x (momentumAxis j)
    have hlen : d+(j::w).length=N+1 := by dsimp only [N]; simp only [List.length_cons,Nat.add_assoc]
    rw [hlen,pow_succ]
    simpa only [mul_assoc] using he'

end Spatial.Analysis

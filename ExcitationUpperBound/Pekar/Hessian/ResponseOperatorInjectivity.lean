import ExcitationUpperBound.Pekar.Hessian.ResponseOperatorSourceKernel
import Mathlib.MeasureTheory.Group.Measure

/-! Injectivity of the reduced inverse and real response operator.
Strict positivity removes the electron weight; infinite Haar volume excludes
a nonzero constant in L⁶; the existing Riesz injection completes the argument. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace Spatial.Analysis
local notation "F" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

/-- The existing reduced L² inverse is injective on its actual QL² domain. -/
theorem pekarChosenReducedInverse_injective :
    Function.Injective (fun f : pekarElectronL2Orthogonal pekarCenteredMinimizer =>
      pekarReducedInverseL2 pekarCenteredMinimizer pekarCenteredMinimizer_mass
        pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
        pekarHessianRealProfile_pos pekarHessianRealProfile_ae f.val) := by
  intro f g he
  let R := pekarReducedInverseL2 pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae
  change R f.val = R g.val at he
  have hm : f.val-g.val ∈ pekarElectronL2Orthogonal pekarCenteredMinimizer := sub_mem f.property g.property
  have hz : R (f.val-g.val) = 0 := by rw [map_sub,he,sub_self]
  have hf := pekarReducedInverseL2_eq_zero pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae _ hm hz
  exact Subtype.ext (sub_eq_zero.mp hf)

/-- The same actual inverse with its original H¹/energy-space output. -/
theorem pekarChosenReducedInverseH1_injective :
    Function.Injective (fun f : pekarElectronL2Orthogonal pekarCenteredMinimizer =>
      pekarReducedInverseH1 pekarCenteredMinimizer pekarCenteredMinimizer_mass
        pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
        pekarHessianRealProfile_pos pekarHessianRealProfile_ae f.val) := by
  intro f g he
  apply pekarChosenReducedInverse_injective
  exact congrArg (fun h : SobolevWeakSpace 1 => h.val (SobolevMultiIndex.zero 1)) he

/-- The real response operator has trivial kernel. -/
theorem responseOperator_eq_zero (η : F) (hK : responseOperator η = 0) : η = 0 := by
  obtain ⟨c,hf⟩ := responseOperator_zero_forcing_ground η hK
  let ψ := pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)
  let v := rieszSobolevOperator (hessianRealFieldInclusion η)
  let P := hessianRieszProduct pekarCenteredRepresentative pekarCenteredRepresentative_memLp_three
    (hessianRealFieldInclusion η)
  change (-2 : ℂ) • P = c • ψ at hf
  have hv : v =ᵐ[volume] (fun _ => c/(-2 : ℂ)) := by
    filter_upwards [Lp.coeFn_smul (-2 : ℂ) P,
      hessianRieszProduct_ae pekarCenteredRepresentative pekarCenteredRepresentative_memLp_three
        (hessianRealFieldInclusion η), Lp.coeFn_smul c ψ,pekarCenteredRepresentative_ae]
      with x hs hp hc hψ
    change ψ x = pekarCenteredRepresentative x at hψ
    have he := congrArg (fun w : Spatial.OnePhonon => w x) hf
    rw [hs,hc] at he
    change (-2 : ℂ) * P x = c * ψ x at he
    change P x = pekarCenteredRepresentative x * v x at hp
    rw [hp,hψ] at he
    change (-2 : ℂ) * (pekarCenteredRepresentative x * v x) = c * pekarCenteredRepresentative x at he
    have hψne : pekarCenteredRepresentative x ≠ 0 := by
      intro hz
      have hh := pekarCenteredRepresentative_pos x
      rw [hz] at hh
      norm_num at hh
    have hval : (-2 : ℂ) * v x = c := by
      apply mul_left_cancel₀ hψne
      calc
        _ = (-2 : ℂ) * (pekarCenteredRepresentative x * v x) := by ring
        _ = c * pekarCenteredRepresentative x := he
        _ = _ := mul_comm _ _
    apply (eq_div_iff (by norm_num : (-2 : ℂ) ≠ 0)).mpr
    simpa only [mul_comm] using hval
  have hconst : MemLp (fun _ : Spatial.EuclideanSpace3 => c/(-2 : ℂ)) 6 volume :=
    (Lp.memLp v).ae_eq hv
  have hvol : (volume : Measure Spatial.EuclideanSpace3) univ = ⊤ :=
    measure_univ_of_isAddLeftInvariant volume
  have hc0 : c/(-2 : ℂ) = 0 :=
    ((memLp_const_iff (by norm_num : (6 : ENNReal) ≠ 0)
      (by norm_num : (6 : ENNReal) ≠ ⊤)).mp hconst).resolve_right (by simp only [hvol,lt_self_iff_false,not_false_eq_true])
  have hv0 : v = 0 := by
    apply Lp.ext
    filter_upwards [hv,Lp.coeFn_zero ℂ 6 (volume : Measure Spatial.EuclideanSpace3)] with x hx hz
    exact hx.trans (hc0.trans hz.symm)
  have hη : hessianRealFieldInclusion η = 0 := by
    apply rieszSobolevOperator_injective
    simpa only [map_zero] using hv0
  apply norm_eq_zero.mp
  rw [← norm_hessianRealFieldInclusion,hη,norm_zero]

theorem responseOperator_injective : Function.Injective responseOperator := by
  intro η ζ hEq
  have hz : responseOperator (η-ζ) = 0 := by rw [map_sub,hEq,sub_self]
  exact sub_eq_zero.mp (responseOperator_eq_zero (η-ζ) hz)

end Spatial.Analysis

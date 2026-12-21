import ExcitationUpperBound.Pekar.Electron.ReducedInverseConjugation
import ExcitationUpperBound.Pekar.Hessian.ResponseOperatorSquare
import ExcitationUpperBound.Pekar.Electron.ElectronRealImaginaryForms
import ExcitationUpperBound.Pekar.Hessian.HessianSquareRoot
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
local notation "F" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

/-- Literal real forcing from the original real Pekar profile and I1. -/
lemma responseOperatorForcing_real (η : F) :
    ∀ᵐ x ∂volume, (responseOperatorForcing η x).im=0 := by
  let p := hessianRieszProduct pekarCenteredRepresentative pekarCenteredRepresentative_memLp_three
    (hessianRealFieldInclusion η)
  have hf : responseOperatorForcing η=(-2:ℂ) • p := rfl
  rw [hf]
  filter_upwards [Lp.coeFn_smul (-2:ℂ) p,
    hessianRieszProduct_ae pekarCenteredRepresentative pekarCenteredRepresentative_memLp_three
      (hessianRealFieldInclusion η),rieszSobolevOperator_realField_im_ae η] with x hs hp hi
  change p x=pekarCenteredRepresentative x*rieszSobolevOperator (hessianRealFieldInclusion η) x at hp
  rw [hs,Pi.smul_apply,hp]
  simp [smul_eq_mul,Complex.mul_im,pekarCenteredRepresentative_im,hi]

lemma electronResponse_conjugation (η : F) :
    sobolevConjugate (electronResponse η)=electronResponse η := by
  have h := pekarReducedInverseH1_conjugation pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae (responseOperatorForcing η)
  rw [sobolevL2Conjugation_eq_self_of_real _ (responseOperatorForcing_real η)] at h
  exact h

/-- The original response, now with its proved reality in ALL original weak
coordinates. This does not replace the response by a real part. -/
def pekarChosenElectronRealResponse (η : F) : SobolevRealWeakSpace 1 :=
  ⟨(electronResponse η).val,by
    apply (mem_sobolevRealWeakGraph_iff _).mpr
    refine ⟨(electronResponse η).property,?_⟩
    intro β
    obtain ⟨o,rfl⟩ := sobolevOrderOneIndexEquiv.surjective β
    cases o with
    | none =>
      exact (sobolevConjugate_zeroth _).symm.trans
        (congrArg (fun z : SobolevWeakSpace 1 => z.val (SobolevMultiIndex.zero 1))
          (electronResponse_conjugation η))
    | some j =>
      exact (sobolevConjugate_first _ j).symm.trans
        (congrArg (fun z : SobolevWeakSpace 1 => z.val (sobolevFirstIndex j))
          (electronResponse_conjugation η))⟩

@[simp] lemma pekarChosenElectronRealResponse_toComplex (η : F) :
    SobolevRealWeakSpace.toComplex (pekarChosenElectronRealResponse η)=electronResponse η := rfl

/-- The full COMPLEX energy Gram identity, not only its real part. -/
theorem electronResponse_complex_gram (η ζ : F) :
    pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
      (electronResponse η) (electronResponse ζ)=
      ((inner ℝ η (responseOperator ζ):ℝ):ℂ) := by
  apply Complex.ext
  · exact (responseOperator_gram η ζ).symm
  · simpa only [pekarChosenElectronRealResponse_toComplex,Complex.ofReal_im] using
      pekarElectronSesq_real (pekarChosenElectronRealResponse η) (pekarChosenElectronRealResponse ζ)

end Spatial.Analysis

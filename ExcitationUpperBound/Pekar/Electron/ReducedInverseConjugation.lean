import ExcitationUpperBound.Pekar.Electron.ElectronConjugation
import ExcitationUpperBound.Pekar.Electron.ReducedInverseUniqueness
noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

lemma sobolevL2Conjugation_involutive : Function.Involutive sobolevL2Conjugation := by
  intro f
  apply Lp.ext
  filter_upwards [sobolevL2Conjugation_ae (sobolevL2Conjugation f),sobolevL2Conjugation_ae f] with x h1 h2
  rw [h1,h2,star_star]

lemma sobolevL2Conjugation_eq_self_of_real (f : Spatial.OnePhonon)
    (hf : ∀ᵐ x ∂volume, (f x).im=0) : sobolevL2Conjugation f=f := by
  apply Lp.ext
  filter_upwards [sobolevL2Conjugation_ae f,hf] with x hc hr
  rw [hc]
  apply Complex.ext <;> simp [Complex.star_def,hr]

/-- The ORIGINAL energy Riesz inverse commutes with conjugation because the
actual potential and ground state are real. Uniqueness is derived from the
proved electron form coercivity, never assumed as an analytic packet. -/
theorem pekarReducedInverseH1_conjugation (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖^2=1)
    (henergy : pekarElectronEnergy u=pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x:ℂ)))
    (f : Spatial.OnePhonon) :
    sobolevConjugate (pekarReducedInverseH1 u hmass henergy r hr hpos hu f)=
      pekarReducedInverseH1 u hmass henergy r hr hpos hu (sobolevL2Conjugation f) := by
  let z := pekarReducedInverseH1 u hmass henergy r hr hpos hu f
  have hground : sobolevL2Conjugation (u.val (SobolevMultiIndex.zero 1))=u.val (SobolevMultiIndex.zero 1) := by
    apply sobolevL2Conjugation_eq_self_of_real
    filter_upwards [hu] with x hx
    rw [hx]
    exact Complex.ofReal_im _
  have hz : z ∈ pekarElectronOrthogonal u := pekarReducedInverseH1_mem u hmass henergy r hr hpos hu f
  apply pekarReducedInverseH1_unique u hmass henergy r hr hpos hu (sobolevL2Conjugation f)
    (sobolevConjugate z) (sobolevConjugate_mem_pekarElectronOrthogonal u z hground hz)
  intro x hx
  have hcx := sobolevConjugate_mem_pekarElectronOrthogonal u x hground hx
  have hs := pekarReducedInverseH1_spec u hmass henergy r hr hpos hu f (sobolevConjugate x) hcx
  have he := pekarElectronSesq_conjugation u hmass henergy (sobolevConjugate x) z
  rw [sobolevConjugate_involutive x] at he
  rw [he,hs]
  have hi := sobolevL2Conjugation_inner (x.val (SobolevMultiIndex.zero 1)) (sobolevL2Conjugation f)
  rw [sobolevL2Conjugation_involutive f,←sobolevConjugate_zeroth x] at hi
  rw [hi,star_star]

end Spatial.Analysis

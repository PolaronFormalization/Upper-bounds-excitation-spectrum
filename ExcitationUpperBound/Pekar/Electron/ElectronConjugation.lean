import ExcitationUpperBound.Analysis.Sobolev.SobolevConjugation
import ExcitationUpperBound.Pekar.Electron.ElectronSesquilinear
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma sobolevL2Conjugation_inner (f g : Spatial.OnePhonon) :
    ⟪sobolevL2Conjugation f,sobolevL2Conjugation g⟫_ℂ=star (⟪f,g⟫_ℂ) := by
  rw [L2.inner_def,L2.inner_def]
  calc
    _ = ∫ x, star (inner ℂ (f x) (g x)) := by
      apply integral_congr_ae
      filter_upwards [sobolevL2Conjugation_ae f,sobolevL2Conjugation_ae g] with x hf hg
      rw [hf,hg]
      simp [RCLike.inner_apply',Complex.star_def,mul_comm]
    _ = _ := integral_conj

/-- The ORIGINAL electron potential is real and hence commutes with actual
L² conjugation, for every minimizer covered by the original form. -/
lemma pekarPotentialCLM_conjugation (u : SobolevWeakSpace 1) hmass henergy (f : Spatial.OnePhonon) :
    pekarPotentialCLM u hmass henergy (sobolevL2Conjugation f)=
      sobolevL2Conjugation (pekarPotentialCLM u hmass henergy f) := by
  rw [pekarPotentialCLM_apply,pekarPotentialCLM_apply]
  apply Lp.ext
  filter_upwards [pekarPotentialMul_ae u (sobolevL2Conjugation f),
    sobolevL2Conjugation_ae (pekarPotentialMul u f),pekarPotentialMul_ae u f,
    sobolevL2Conjugation_ae f] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  have hv : star (pekarCoulombPotential u x)=pekarCoulombPotential u x := by
    apply Complex.ext <;> simp [Complex.star_def,pekarCoulombPotential_im]
  rw [star_mul,hv]
  exact mul_comm _ _

/-- Conjugation of the original electron form, with all weak derivatives
and original potential on their genuine domains. -/
theorem pekarElectronSesq_conjugation (u : SobolevWeakSpace 1) hmass henergy
    (h k : SobolevWeakSpace 1) :
    pekarElectronSesq u hmass henergy (sobolevConjugate h) (sobolevConjugate k)=
      star (pekarElectronSesq u hmass henergy h k) := by
  have hg : ⟪sobolevGradientCLM (sobolevConjugate h),
      sobolevGradientCLM (sobolevConjugate k)⟫_ℂ=
      star (⟪sobolevGradientCLM h,sobolevGradientCLM k⟫_ℂ) := by
    simp only [PiLp.inner_apply,sobolevGradientCLM_apply,sobolevConjugate_first,
      sobolevL2Conjugation_inner,star_sum]
  unfold pekarElectronSesq
  rw [hg,sobolevConjugate_zeroth,sobolevConjugate_zeroth,
    pekarPotentialCLM_conjugation,sobolevL2Conjugation_inner,sobolevL2Conjugation_inner]
  simp only [star_sub,star_mul,Complex.star_def,Complex.conj_ofReal]
  ring

/-- The actual QH¹ domain is preserved when the original ground state is
real. No additional projection or spectral assumption is introduced. -/
theorem sobolevConjugate_mem_pekarElectronOrthogonal (u h : SobolevWeakSpace 1)
    (hu : sobolevL2Conjugation (u.val (SobolevMultiIndex.zero 1))=u.val (SobolevMultiIndex.zero 1))
    (hh : h ∈ pekarElectronOrthogonal u) : sobolevConjugate h ∈ pekarElectronOrthogonal u := by
  apply (mem_pekarElectronOrthogonal u _).mpr
  rw [sobolevConjugate_zeroth,←hu,sobolevL2Conjugation_inner]
  rw [(mem_pekarElectronOrthogonal u h).mp hh,star_zero]

end Spatial.Analysis

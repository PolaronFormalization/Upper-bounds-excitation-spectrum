import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelUnitOrders
import ExcitationUpperBound.Analysis.Potential.YukawaInverse
import ExcitationUpperBound.Analysis.Sobolev.SobolevCoulombDensity

/-! The actual normalized linearized source lies in L² for every original
H¹ vector. For a real vector it is precisely Vh+2Q C(Qh), and the genuine
weak equation then gives H² by the already verified elliptic inverse. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Spatial.Analysis

private lemma unit_potential_memLp_top : MemLp pekarUnitChoquardPotential ∞ volume := by
  obtain ⟨B, hB, hb⟩ := exists_pekarUnitChoquardPotential_bound
  exact memLp_top_of_bound pekarUnitChoquardPotential_continuous.aestronglyMeasurable B
    (Eventually.of_forall hb)

def pekarUnitLinearizedCoulomb (h : SobolevWeakSpace 1) : Spatial.EuclideanSpace3 → ℂ :=
  coulombPotential (fun y => (sobolevCrossDensity pekarUnitChoquard h y : ℂ))

lemma pekarUnitLinearizedCoulomb_memLp_top (h : SobolevWeakSpace 1) :
    MemLp (pekarUnitLinearizedCoulomb h) ∞ volume :=
  coulombPotential_memLp_top (sobolevCrossDensity_memLp_one pekarUnitChoquard h).ofReal
    (sobolevCrossDensity_memLp_three pekarUnitChoquard h).ofReal

private lemma unit_linearized_source_memLp (h : SobolevWeakSpace 1) :
    MemLp (fun x => pekarUnitChoquardPotential x * h.val (SobolevMultiIndex.zero 1) x +
      (2 : ℂ) * (pekarUnitLinearizedCoulomb h x * pekarUnitChoquardRepresentative x)) 2 volume := by
  have hA : MemLp (fun x => pekarUnitChoquardPotential x * h.val (SobolevMultiIndex.zero 1) x) 2 volume :=
    unit_potential_memLp_top.mul (Lp.memLp _)
  have hB : MemLp (fun x => pekarUnitLinearizedCoulomb h x * pekarUnitChoquardRepresentative x) 2 volume :=
    (pekarUnitLinearizedCoulomb_memLp_top h).mul pekarUnitChoquardRepresentative_memLp_two
  exact hA.add (hB.const_mul (2 : ℂ))

/-- The exact L² right side of (−Δ+1)h=Vh+2Q C(Qh) for real h. -/
def pekarUnitLinearizedSource (h : SobolevWeakSpace 1) : Spatial.OnePhonon :=
  (unit_linearized_source_memLp h).toLp (fun x =>
    pekarUnitChoquardPotential x * h.val (SobolevMultiIndex.zero 1) x +
      (2 : ℂ) * (pekarUnitLinearizedCoulomb h x * pekarUnitChoquardRepresentative x))

lemma pekarUnitLinearizedSource_ae (h : SobolevWeakSpace 1) :
    pekarUnitLinearizedSource h =ᵐ[volume] (fun x =>
      pekarUnitChoquardPotential x * h.val (SobolevMultiIndex.zero 1) x +
        (2 : ℂ) * (pekarUnitLinearizedCoulomb h x * pekarUnitChoquardRepresentative x)) :=
  (unit_linearized_source_memLp h).coeFn_toLp

lemma pekarUnitLinearizedCoulomb_eq_real (h : SobolevWeakSpace 1)
    (hr : ∀ᵐ x ∂volume, (h.val (SobolevMultiIndex.zero 1) x).im = 0)
    (x : Spatial.EuclideanSpace3) :
    pekarUnitLinearizedCoulomb h x = coulombPotential
      (fun y => pekarUnitChoquardRepresentative y * h.val (SobolevMultiIndex.zero 1) y) x := by
  unfold pekarUnitLinearizedCoulomb coulombPotential
  apply integral_congr_ae
  filter_upwards [pekarUnitChoquard_zeroth_ae, hr] with y hq hy
  apply congrArg (fun z : ℂ => (‖x - y‖⁻¹ : ℂ) * z)
  change ((star (pekarUnitChoquard.val (SobolevMultiIndex.zero 1) y) *
    h.val (SobolevMultiIndex.zero 1) y).re : ℂ) = _
  rw [hq, pekarUnitChoquardRepresentative_radial_profile]
  have hs : star (pekarUnitChoquardRadialProfile ‖y‖ : ℂ) =
      (pekarUnitChoquardRadialProfile ‖y‖ : ℂ) := by simp only [Complex.star_def, Complex.conj_ofReal]
  rw [hs]
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  · simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, hy, zero_mul, mul_zero, add_zero]

/-- No regularity is assumed: the genuine actual weak equation itself
places the same original L² vector in the original H² graph. -/
theorem exists_sobolev_two_of_unit_linearized_weak
    (h : SobolevWeakSpace 1)
    (hw : WeakLaplacianEquation 1 (h.val (SobolevMultiIndex.zero 1)) (pekarUnitLinearizedSource h)) :
    ∃ g : SobolevWeakSpace 2,
      g.val (SobolevMultiIndex.zero 2) = h.val (SobolevMultiIndex.zero 1) := by
  have he := yukawaInverse_unique 1 (by norm_num) (pekarUnitLinearizedSource h)
    (h.val (SobolevMultiIndex.zero 1)) hw
  obtain ⟨g, hg⟩ := yukawaInverse_mem_sobolev 1 (by norm_num) (pekarUnitLinearizedSource h)
  exact ⟨g, hg.trans he.symm⟩

end Spatial.Analysis

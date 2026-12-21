import ExcitationUpperBound.Pekar.Electron.ElectronSesquilinear

/-! Positive definite energy inner-product core on the actual orthogonal H¹
subspace. Its positivity is the proved gap, not an extra hypothesis. -/
noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace ContDiff
namespace Spatial.Analysis

lemma pekarElectronSesq_self (u : SobolevWeakSpace 1) hmass henergy
    (h : SobolevWeakSpace 1) :
    pekarElectronSesq u hmass henergy h h = (pekarElectronForm u h : ℂ) := by
  have hi := congrArg Complex.im (pekarElectronSesq_conj_symm u hmass henergy h h)
  change -(pekarElectronSesq u hmass henergy h h).im =
    (pekarElectronSesq u hmass henergy h h).im at hi
  apply Complex.ext
  · simpa only [Complex.ofReal_re] using pekarElectronSesq_re_self u hmass henergy h
  · simp only [Complex.ofReal_im]
    linarith

lemma continuous_pekarElectronSesq_diagonal (u : SobolevWeakSpace 1) hmass henergy :
    Continuous (fun h : SobolevWeakSpace 1 => pekarElectronSesq u hmass henergy h h) := by
  have he : (fun h : SobolevWeakSpace 1 => pekarElectronSesq u hmass henergy h h) =
      (fun h => (pekarElectronForm u h : ℂ)) := funext (pekarElectronSesq_self u hmass henergy)
  rw [he]
  exact Complex.ofRealCLM.continuous.comp (continuous_pekarElectronForm u hmass henergy)

/-- The source energy inner product on the literal orthogonal H¹ subtype.
No norm instance is replaced here; the ensuing form-space construction may
use this core with its own energy norm. -/
def pekarElectronEnergyCore (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ))) :
    InnerProductSpace.Core ℂ (pekarElectronOrthogonal u) where
  inner x y := pekarElectronSesq u hmass henergy x.val y.val
  conj_inner_symm x y := pekarElectronSesq_conj_symm u hmass henergy x.val y.val
  add_left x y z := pekarElectronSesq_add_left u hmass henergy x.val y.val z.val
  smul_left x y c := pekarElectronSesq_smul_left u hmass henergy x.val y.val c
  re_inner_nonneg x := by
    change 0 ≤ (pekarElectronSesq u hmass henergy x.val x.val).re
    rw [pekarElectronSesq_re_self]
    exact pekarElectronForm_nonneg u hmass henergy x.val
  definite x hxx := by
    obtain ⟨c, C, hc, hC, hb⟩ := exists_pekarElectronForm_h1_equivalence
      u hmass henergy r hr hpos hu
    have ha : pekarElectronForm u x.val = 0 := by
      rw [← pekarElectronSesq_re_self u hmass henergy x.val, hxx]
      rfl
    have hlow := (hb x.val ((mem_pekarElectronOrthogonal u x.val).mp x.property)).1
    rw [ha] at hlow
    have hn : ‖x.val‖ ^ 2 ≤ 0 := (mul_le_mul_iff_right₀ hc).mp (by
      simpa only [mul_zero] using hlow)
    apply Subtype.ext
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg x.val]

end Spatial.Analysis

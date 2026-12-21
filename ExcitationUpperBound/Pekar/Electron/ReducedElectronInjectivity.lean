import ExcitationUpperBound.Pekar.Electron.ReducedElectronRiesz

/-! The actual QL² reduced inverse and its injectivity, using projected
compact tests and the existing genuine L² density theorem. -/
noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

lemma pekarElectronSesq_zero_right (u : SobolevWeakSpace 1) hmass henergy (x : SobolevWeakSpace 1) :
    pekarElectronSesq u hmass henergy x 0 = 0 := by
  simp only [pekarElectronSesq, map_zero]
  change ⟪sobolevGradientCLM x, 0⟫_ℂ - (3 * pekarMassEnergy 1 : ℝ) *
    ⟪x.val (SobolevMultiIndex.zero 1), (0 : Spatial.OnePhonon)⟫_ℂ -
    ⟪pekarPotentialCLM u hmass henergy (x.val (SobolevMultiIndex.zero 1)), (0 : Spatial.OnePhonon)⟫_ℂ = 0
  simp only [inner_zero_right, mul_zero, sub_zero]

/-- The literal orthogonal subspace of the original electron L² carrier. -/
def pekarElectronL2Orthogonal (u : SobolevWeakSpace 1) : Submodule ℂ Spatial.OnePhonon :=
  (innerSL ℂ (u.val (SobolevMultiIndex.zero 1))).ker

lemma mem_pekarElectronL2Orthogonal (u : SobolevWeakSpace 1) (f : Spatial.OnePhonon) :
    f ∈ pekarElectronL2Orthogonal u ↔ ⟪f, u.val (SobolevMultiIndex.zero 1)⟫_ℂ = 0 := by
  change ⟪u.val (SobolevMultiIndex.zero 1), f⟫_ℂ = 0 ↔ _
  exact inner_eq_zero_symm

variable (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))

lemma pekarReducedInverseL2_mem (f : Spatial.OnePhonon) :
    pekarReducedInverseL2 u hmass henergy r hr hpos hu f ∈ pekarElectronL2Orthogonal u := by
  apply (mem_pekarElectronL2Orthogonal u _).mpr
  exact (mem_pekarElectronOrthogonal u _).mp
    (pekarReducedInverseH1_mem u hmass henergy r hr hpos hu f)

/-- The actual bounded reduced inverse on QL², with no alternative L² carrier. -/
def pekarReducedInverse : (pekarElectronL2Orthogonal u) →L[ℂ] (pekarElectronL2Orthogonal u) :=
  ((pekarReducedInverseL2 u hmass henergy r hr hpos hu).comp
    (pekarElectronL2Orthogonal u).subtypeL).codRestrict (pekarElectronL2Orthogonal u)
      (fun f => pekarReducedInverseL2_mem u hmass henergy r hr hpos hu f.val)

/-- Vanishing reduced inverse forces an orthogonal source to vanish. The
separation tests are actual compact tests projected off the ground state. -/
theorem pekarReducedInverseL2_eq_zero (f : Spatial.OnePhonon)
    (hf : f ∈ pekarElectronL2Orthogonal u)
    (hzero : pekarReducedInverseL2 u hmass henergy r hr hpos hu f = 0) : f = 0 := by
  have hRH : pekarReducedInverseH1 u hmass henergy r hr hpos hu f = 0 :=
    sobolevWeakSpace_zero_of_zeroth_zero _ hzero
  have huof : ⟪u.val (SobolevMultiIndex.zero 1), f⟫_ℂ = 0 := by
    exact (inner_eq_zero_symm).mp ((mem_pekarElectronL2Orthogonal u f).mp hf)
  have hunorm : ‖u.val (SobolevMultiIndex.zero 1)‖ = 1 := by
    nlinarith [norm_nonneg (u.val (SobolevMultiIndex.zero 1))]
  have hunit : ⟪u.val (SobolevMultiIndex.zero 1), u.val (SobolevMultiIndex.zero 1)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hunorm]
    norm_num
  apply (CompactSchwartzTest.denseRange_toLp 2 (by norm_num)).eq_zero_of_inner_right ℂ
  intro φ
  let x := compactTestToSobolev 1 φ
  let c : ℂ := ⟪u.val (SobolevMultiIndex.zero 1), x.val (SobolevMultiIndex.zero 1)⟫_ℂ
  let h := x - c • u
  have hh : h ∈ pekarElectronOrthogonal u := by
    change ⟪u.val (SobolevMultiIndex.zero 1),
      x.val (SobolevMultiIndex.zero 1) - c • u.val (SobolevMultiIndex.zero 1)⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right, hunit, mul_one]
    exact sub_self c
  have ht := pekarReducedInverseH1_spec u hmass henergy r hr hpos hu f h hh
  rw [hRH, pekarElectronSesq_zero_right] at ht
  have ht' := ht.symm
  change ⟪x.val (SobolevMultiIndex.zero 1) - c • u.val (SobolevMultiIndex.zero 1), f⟫_ℂ = 0 at ht'
  rw [inner_sub_left, inner_smul_left, huof, mul_zero, sub_zero] at ht'
  simpa only [x, compactTestToSobolev_zeroth] using ht'

 theorem pekarReducedInverse_injective :
    Function.Injective (pekarReducedInverse u hmass henergy r hr hpos hu) := by
  intro f g hfg
  have hh : pekarReducedInverseL2 u hmass henergy r hr hpos hu (f.val - g.val) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val hfg)
  have hz := pekarReducedInverseL2_eq_zero u hmass henergy r hr hpos hu (f.val - g.val)
    ((pekarElectronL2Orthogonal u).sub_mem f.property g.property) hh
  exact Subtype.ext (sub_eq_zero.mp hz)

end Spatial.Analysis

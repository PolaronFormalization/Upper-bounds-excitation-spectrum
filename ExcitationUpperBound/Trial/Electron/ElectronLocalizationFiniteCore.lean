import ExcitationUpperBound.Trial.Electron.ElectronLocalizationFormCoreConvergence

/-! Every vector of the accepted finite-product core has one literal compact
C¹ Fock-valued representative. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The accepted finite-product core is contained in the Fock-valued compact
C¹ momentum core used by the exact kinetic IMS calculation. -/
theorem electronLocalization_finiteProductCore_representative
    (u : Spatial.Bosons.ElectronPhononSpace) (hu : u ∈ smoothFiniteProductCore) :
    ∃ f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace,
      ∃ hf : ContDiff ℝ 1 f, ∃ hs : HasCompactSupport f,
        u = compactFunctionL2 f hf.continuous hs := by
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨φ, v, hv, rfl⟩ := hw
    let f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace := fun x => φ.value x • v
    have hf : ContDiff ℝ 1 f := by
      exact (φ.smooth.of_le (by simp)).smul contDiff_const
    have hs : HasCompactSupport f := φ.compact.smul_right
    refine ⟨f, hf, hs, ?_⟩
    apply Lp.ext
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLp φ.toL2,
      SmoothScalarTest.toL2_ae φ, compactFunctionL2_ae f hf.continuous hs] with x hx hφ hf₀
    rw [hx, hφ, hf₀]
    rfl
  | zero =>
    let f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace := fun _ => 0
    have hf : ContDiff ℝ 1 f := contDiff_const
    have hs : HasCompactSupport f := HasCompactSupport.zero
    refine ⟨f, hf, hs, ?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_zero Spatial.Bosons.BosonicFockSpace 2
      (volume : Measure Spatial.EuclideanSpace3),
      compactFunctionL2_ae f hf.continuous hs] with x hzero hx
    exact hzero.trans (by simpa only [f, Pi.zero_apply] using hx.symm)
  | add x y hx hy ihx ihy =>
    obtain ⟨f, hf, hs, hfx⟩ := ihx
    obtain ⟨g, hg, ht, hgy⟩ := ihy
    let k : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace := fun z => f z + g z
    have hk : ContDiff ℝ 1 k := hf.add hg
    have hks : HasCompactSupport k := hs.add ht
    refine ⟨k, hk, hks, ?_⟩
    rw [hfx, hgy]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (compactFunctionL2 f hf.continuous hs)
      (compactFunctionL2 g hg.continuous ht),
      compactFunctionL2_ae f hf.continuous hs,
      compactFunctionL2_ae g hg.continuous ht,
      compactFunctionL2_ae k hk.continuous hks] with z hsum hf₀ hg₀ hk₀
    rw [hsum]
    change (compactFunctionL2 f hf.continuous hs) z +
      (compactFunctionL2 g hg.continuous ht) z =
      (compactFunctionL2 k hk.continuous hks) z
    rw [hf₀, hg₀, hk₀]
  | smul c x hx ih =>
    obtain ⟨f, hf, hs, hfx⟩ := ih
    let k : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace := fun z => c • f z
    have hk : ContDiff ℝ 1 k := hf.const_smul c
    have hks : HasCompactSupport k := by
      apply hs.of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ (isClosed_tsupport f)
      intro z hz
      by_contra hn
      have hfz : f z = 0 := image_eq_zero_of_notMem_tsupport hn
      apply hz
      change c • f z = 0
      rw [hfz, smul_zero]
    refine ⟨k, hk, hks, ?_⟩
    rw [hfx]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c (compactFunctionL2 f hf.continuous hs),
      compactFunctionL2_ae f hf.continuous hs,
      compactFunctionL2_ae k hk.continuous hks] with z hsmul hf₀ hk₀
    rw [hsmul, Pi.smul_apply, hf₀, hk₀]

end Spatial.Analysis

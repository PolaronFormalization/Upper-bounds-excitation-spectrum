import ExcitationUpperBound.Analysis.Sobolev.SobolevOrthogonalIsometry
import ExcitationUpperBound.Analysis.HalfSpaceReflection
import ExcitationUpperBound.Analysis.Sobolev.SobolevCoreApproximation

/-! Oddification of the actual compact H¹ core by the actual reflection. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

lemma compactTestToSobolev_add (m : ℕ) (φ ψ : CompactSchwartzTest) :
    compactTestToSobolev m (CompactSchwartzTest.add φ ψ) =
      compactTestToSobolev m φ + compactTestToSobolev m ψ := by
  apply sobolevWeakSpace_zeroth_injective m
  change (compactTestToSobolev m (CompactSchwartzTest.add φ ψ)).val (SobolevMultiIndex.zero m) =
    (compactTestToSobolev m φ).val (SobolevMultiIndex.zero m) +
      (compactTestToSobolev m ψ).val (SobolevMultiIndex.zero m)
  rw [compactTestToSobolev_zeroth, compactTestToSobolev_zeroth, compactTestToSobolev_zeroth]
  apply Lp.ext
  filter_upwards [CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.add φ ψ),
    CompactSchwartzTest.toLp_ae 2 φ, CompactSchwartzTest.toLp_ae 2 ψ,
    Lp.coeFn_add (CompactSchwartzTest.toLp 2 φ) (CompactSchwartzTest.toLp 2 ψ)]
    with x ha hφ hψ hs
  simp only [Pi.add_apply] at hs
  rw [ha, hs, hφ, hψ]
  rfl

lemma compactTestToSobolev_smul (m : ℕ) (c : ℂ) (φ : CompactSchwartzTest) :
    compactTestToSobolev m (CompactSchwartzTest.smul c φ) = c • compactTestToSobolev m φ := by
  apply sobolevWeakSpace_zeroth_injective m
  change (compactTestToSobolev m (CompactSchwartzTest.smul c φ)).val (SobolevMultiIndex.zero m) =
    c • (compactTestToSobolev m φ).val (SobolevMultiIndex.zero m)
  rw [compactTestToSobolev_zeroth, compactTestToSobolev_zeroth]
  apply Lp.ext
  filter_upwards [CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.smul c φ),
    CompactSchwartzTest.toLp_ae 2 φ, Lp.coeFn_smul c (CompactSchwartzTest.toLp 2 φ)]
    with x hc hφ hs
  simp only [Pi.smul_apply] at hs
  rw [hc, hs, hφ]
  rfl

def CompactSchwartzTest.oddify (n : Spatial.EuclideanSpace3)
    (φ : CompactSchwartzTest) : CompactSchwartzTest :=
  CompactSchwartzTest.smul (1 / 2)
    (CompactSchwartzTest.add φ (CompactSchwartzTest.smul (-1)
      (CompactSchwartzTest.compOrthogonal φ (normalReflection n))))

lemma CompactSchwartzTest.oddify_apply (n : Spatial.EuclideanSpace3)
    (φ : CompactSchwartzTest) (x : Spatial.EuclideanSpace3) :
    (φ.oddify n).val x = (1 / 2 : ℂ) * (φ.val x - φ.val (normalReflection n x)) := by
  change (1 / 2 : ℂ) * (φ.val x + (-1 : ℂ) * φ.val (normalReflection n x)) = _
  ring

lemma CompactSchwartzTest.oddify_odd (n : Spatial.EuclideanSpace3)
    (φ : CompactSchwartzTest) (x : Spatial.EuclideanSpace3) :
    (φ.oddify n).val (normalReflection n x) = -(φ.oddify n).val x := by
  have hs : normalReflection n (normalReflection n x) = x :=
    Submodule.reflection_reflection _ x
  rw [oddify_apply, oddify_apply, hs]
  ring

lemma compactTestToSobolev_oddify (n : Spatial.EuclideanSpace3)
    (φ : CompactSchwartzTest) :
    compactTestToSobolev 1 (φ.oddify n) = (1 / 2 : ℂ) •
      (compactTestToSobolev 1 φ -
        sobolevOrthogonalIsometry (normalReflection n) (compactTestToSobolev 1 φ)) := by
  rw [sobolevOrthogonalIsometry_compactTest]
  apply sobolevWeakSpace_zeroth_injective 1
  change (compactTestToSobolev 1 (φ.oddify n)).val (SobolevMultiIndex.zero 1) =
    (1 / 2 : ℂ) • ((compactTestToSobolev 1 φ).val (SobolevMultiIndex.zero 1) -
      (compactTestToSobolev 1
        (CompactSchwartzTest.compOrthogonal φ (normalReflection n))).val (SobolevMultiIndex.zero 1))
  rw [compactTestToSobolev_zeroth, compactTestToSobolev_zeroth, compactTestToSobolev_zeroth]
  apply Lp.ext
  filter_upwards [CompactSchwartzTest.toLp_ae 2 (φ.oddify n),
    CompactSchwartzTest.toLp_ae 2 φ,
    CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.compOrthogonal φ (normalReflection n)),
    Lp.coeFn_smul (1 / 2 : ℂ) (CompactSchwartzTest.toLp 2 φ -
      CompactSchwartzTest.toLp 2 (CompactSchwartzTest.compOrthogonal φ (normalReflection n))),
    Lp.coeFn_sub (CompactSchwartzTest.toLp 2 φ)
      (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.compOrthogonal φ (normalReflection n)))]
      with x ho hφ hs hm hd
  simp only [Pi.smul_apply, Pi.sub_apply] at hm hd
  rw [ho, hm, hd, hφ, hs]
  exact CompactSchwartzTest.oddify_apply n φ x

/-- The original strong H¹ core can be chosen pointwise odd whenever the
original graph element is odd under its verified reflection isometry. -/
theorem exists_odd_sobolevCore_approximation (n : Spatial.EuclideanSpace3)
    (g : SobolevWeakSpace 1)
    (hodd : sobolevOrthogonalIsometry (normalReflection n) g = -g) :
    ∃ φ : ℕ → CompactSchwartzTest,
      (∀ k x, (φ k).val (normalReflection n x) = -(φ k).val x) ∧
      Tendsto (fun k => compactTestToSobolev 1 (φ k)) atTop (𝓝 g) := by
  obtain ⟨_, _, φ, _, _, _, ht⟩ := exists_sobolevCore_approximation 1 g
  refine ⟨fun k => (φ k).oddify n, fun k x => CompactSchwartzTest.oddify_odd n (φ k) x, ?_⟩
  have hr := ((sobolevOrthogonalIsometry (normalReflection n)).continuous.tendsto g).comp ht
  have hlim := (tendsto_const_nhds (x := (1 / 2 : ℂ))).smul (ht.sub hr)
  have hfix : (1 / 2 : ℂ) •
      (g - sobolevOrthogonalIsometry (normalReflection n) g) = g := by
    rw [hodd]
    module
  simpa only [Function.comp_def, ← compactTestToSobolev_oddify, hfix] using hlim

end Spatial.Analysis

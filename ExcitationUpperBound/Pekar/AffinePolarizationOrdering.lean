import ExcitationUpperBound.Pekar.PolarizationOrdering
import ExcitationUpperBound.Pekar.Translations.Translation
import ExcitationUpperBound.Pekar.StrictPositivity
import ExcitationUpperBound.Analysis.Sobolev.SobolevRealTranslations

/-! The exact arbitrary affine half-space ordering in `lem:v4-polarization`.
Actual Sobolev translations reduce the plane to the normal plane, without
constructing another carrier or assuming affine polarization regularity. -/
noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace Spatial.Analysis

theorem pekar_real_minimizer_affine_ordering
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (b : ℝ)
    (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (ψ : Spatial.EuclideanSpace3 → ℝ) (hψ : Continuous ψ) (hψpos : ∀ x, 0 ≤ ψ x)
    (hrep : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] fun x => (ψ x : ℂ)) :
    (∀ x ∈ affinePositiveHalfSpace n b, ψ (halfSpaceReflection n b x) ≤ ψ x) ∨
      (∀ x ∈ affinePositiveHalfSpace n b, ψ x ≤ ψ (halfSpaceReflection n b x)) := by
  let c : Spatial.EuclideanSpace3 := b • n
  let v := sobolevRealTranslation 1 (-c) u
  let φ : Spatial.EuclideanSpace3 → ℝ := fun x => ψ (x + c)
  have hm : ‖v.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 := by
    change ‖(sobolevRealTranslation 1 (-c) u).val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1
    rw [sobolevRealTranslation_coordinate, (lpTranslation 2 (-c)).norm_map]
    exact hmass
  have he : pekarElectronEnergy (SobolevRealWeakSpace.toComplex v) = pekarMassEnergy 1 := by
    have ht := pekarElectronEnergy_translation (-c) (SobolevRealWeakSpace.toComplex u)
    change pekarElectronEnergy (SobolevRealWeakSpace.toComplex v) =
      pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) at ht
    exact ht.trans henergy
  have hφ : Continuous φ := hψ.comp (continuous_id.add continuous_const)
  have hφpos (x : Spatial.EuclideanSpace3) : 0 ≤ φ x := hψpos _
  have hφrep : v.val (SobolevMultiIndex.zero 1) =ᵐ[volume] fun x => (φ x : ℂ) := by
    have hr := (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3)
      (-c)).quasiMeasurePreserving.ae hrep
    filter_upwards [sobolevRealTranslation_coordinate_ae 1 (-c) u
      (SobolevMultiIndex.zero 1), hr] with x ht hr
    change v.val (SobolevMultiIndex.zero 1) x = _
    rw [ht]
    simpa only [sub_neg_eq_add] using hr
  have hsign := pekar_real_minimizer_normal_ordering n hn v hm he φ hφ hφpos hφrep
  have hside (x : Spatial.EuclideanSpace3) (hx : x ∈ affinePositiveHalfSpace n b) :
      x - c ∈ affinePositiveHalfSpace n 0 := by
    change 0 < inner ℝ n (x - b • n)
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
    change b < inner ℝ n x at hx
    simpa only [one_pow, mul_one, sub_pos] using hx
  rcases hsign with hleft | hright
  · left
    intro x hx
    have ht := hleft (x - c) (hside x hx)
    simpa only [φ, c, sub_add_cancel, halfSpaceReflection_apply] using ht
  · right
    intro x hx
    have ht := hright (x - c) (hside x hx)
    simpa only [φ, c, sub_add_cancel, halfSpaceReflection_apply] using ht

/-- The actual strictly positive ordinary Yukawa representative of any
nonnegative real minimizer has one reflection ordering on every half-space. -/
theorem pekarMinimizerRepresentative_halfSpace_ordering
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (b : ℝ)
    (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) :
    (∀ x ∈ affinePositiveHalfSpace n b,
      (pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u) (halfSpaceReflection n b x)).re ≤
        (pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u) x).re) ∨
      (∀ x ∈ affinePositiveHalfSpace n b,
        (pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u) x).re ≤
          (pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u) (halfSpaceReflection n b x)).re) := by
  let f := SobolevRealWeakSpace.toComplex u
  have hreal := SobolevRealWeakSpace.coordinate_ae_real u (SobolevMultiIndex.zero 1)
  apply pekar_real_minimizer_affine_ordering n hn b u hmass henergy
    (fun x => (pekarMinimizerRepresentative f x).re)
    (Complex.continuous_re.comp (continuous_pekarMinimizerRepresentative f))
    (fun x => (pekarMinimizerRepresentative_re_pos f hmass hreal hpos x).le)
  filter_upwards [pekarMinimizerRepresentative_ae f hmass henergy] with x hx
  change u.val (SobolevMultiIndex.zero 1) x = _
  change u.val (SobolevMultiIndex.zero 1) x = pekarMinimizerRepresentative f x at hx
  rw [hx]
  have hi := pekarMinimizerRepresentative_im f hmass hreal hpos x
  apply Complex.ext <;> simp [hi]

end Spatial.Analysis

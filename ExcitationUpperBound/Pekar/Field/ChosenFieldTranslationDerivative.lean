import ExcitationUpperBound.Pekar.Density.DensityTranslation
import ExcitationUpperBound.Pekar.Density.DensityCurveDerivative
import ExcitationUpperBound.Pekar.Orbit.OrbitGenerators
import ExcitationUpperBound.Pekar.Field.ChosenField

/-! The actual L² translation generators of the chosen Pekar field. They
are obtained from its density curve, with the existing x−a convention. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

lemma sobolevCrossDensityField_real_ae (u h : SobolevWeakSpace 1) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), (sobolevCrossDensityField u h x).im = 0 :=
  rieszDual_realDensity_im_ae (sobolevCrossDensity_memLp_one u h) (sobolevCrossDensity_memLp_three u h)

/-- The translation generator is −∂ⱼφ, with the sign fixed by x−a. Its
identification with the density-map differential is literal. -/
def pekarChosenFieldSpatialGenerator (j : Fin 3) : Spatial.OnePhonon :=
  (2 : ℝ) • sobolevCrossDensityField pekarCenteredMinimizer (pekarOrbitSpatialGenerator j)

lemma pekarChosenFieldSpatialGenerator_real_ae (j : Fin 3) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      (pekarChosenFieldSpatialGenerator j x).im = 0 := by
  filter_upwards [Lp.coeFn_smul (2 : ℝ)
    (sobolevCrossDensityField pekarCenteredMinimizer (pekarOrbitSpatialGenerator j)),
    sobolevCrossDensityField_real_ae pekarCenteredMinimizer (pekarOrbitSpatialGenerator j)]
      with x hx hr
  change (((2 : ℝ) • sobolevCrossDensityField pekarCenteredMinimizer
    (pekarOrbitSpatialGenerator j)) x).im = 0
  rw [hx]
  simp only [Pi.smul_apply, Complex.smul_im, hr, smul_zero]

/-- A representative of that same generator in the literal real field. -/
def pekarChosenFieldRealSpatialGenerator (j : Fin 3) :
    Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3) :=
  Complex.reCLM.compLpL 2 volume (pekarChosenFieldSpatialGenerator j)

lemma pekarChosenFieldRealSpatialGenerator_inclusion (j : Fin 3) :
    hessianRealFieldInclusion (pekarChosenFieldRealSpatialGenerator j) =
      pekarChosenFieldSpatialGenerator j := by
  apply Lp.ext
  filter_upwards [hessianRealFieldInclusion_ae (pekarChosenFieldRealSpatialGenerator j),
    Complex.reCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure Spatial.EuclideanSpace3))
      (pekarChosenFieldSpatialGenerator j), pekarChosenFieldSpatialGenerator_real_ae j]
      with x hx hre him
  change pekarChosenFieldRealSpatialGenerator j x = (pekarChosenFieldSpatialGenerator j x).re at hre
  rw [hx, hre]
  apply Complex.ext
  · rfl
  · exact him.symm

/-- Differentiating the actual electron orbit in H¹ and applying the proved
curve derivative gives the chosen field's genuine L² translation derivative. -/
theorem pekarChosenField_translation_axis_hasDerivAt_zero (j : Fin 3) :
    HasDerivAt (fun t : ℝ => lpTranslation 2 (t • momentumAxis j) pekarChosenField)
      (pekarChosenFieldSpatialGenerator j) 0 := by
  have hγ : HasDerivAt (fun t : ℝ => sobolevTranslation 1 (t • momentumAxis j) pekarCenteredMinimizer)
      (pekarOrbitSpatialGenerator j) 0 := by
    have hg := (Classical.choose_spec exists_pekarCenteredMinimizer_spatial_generators).2
      j (0 : Spatial.EuclideanSpace3)
    change HasDerivAt (fun t : ℝ => sobolevTranslation 1 (0 + t • momentumAxis j) pekarCenteredMinimizer)
      (sobolevTranslation 1 0 (pekarOrbitSpatialGenerator j)) 0 at hg
    simpa only [zero_add, sobolevTranslation_zero] using hg
  have hd := hasDerivAt_pekarDensityField_curve (u := pekarCenteredMinimizer) hγ
    (by simp only [zero_smul, sobolevTranslation_zero])
  have he : (fun t : ℝ => pekarDensityField
      (sobolevTranslation 1 (t • momentumAxis j) pekarCenteredMinimizer)) =
      (fun t : ℝ => lpTranslation 2 (t • momentumAxis j) pekarChosenField) :=
    funext (fun t => pekarDensityField_translation (t • momentumAxis j) pekarCenteredMinimizer)
  rw [he] at hd
  exact hd

/-- The same derivative at every translated field, with no assumed field regularity. -/
theorem pekarChosenField_translation_axis_hasDerivAt (j : Fin 3) (a : Spatial.EuclideanSpace3) :
    HasDerivAt (fun t : ℝ => lpTranslation 2 (a + t • momentumAxis j) pekarChosenField)
      (lpTranslation 2 a (pekarChosenFieldSpatialGenerator j)) 0 := by
  have hd := ((lpTranslation 2 a).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (pekarChosenField_translation_axis_hasDerivAt_zero j)
  change HasDerivAt (fun t : ℝ => lpTranslation 2 a
    (lpTranslation 2 (t • momentumAxis j) pekarChosenField))
    (lpTranslation 2 a (pekarChosenFieldSpatialGenerator j)) 0 at hd
  simp_rw [lpTranslation_add] at hd
  exact hd

end Spatial.Analysis

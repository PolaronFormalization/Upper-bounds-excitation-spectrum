import ExcitationUpperBound.Trial.Translation.TranslationVacuumEnergy

/-! The complete Gaussian zero-point energy of the actual contracted field. -/

noncomputable section

namespace Spatial

open MeasureTheory

/-- The actual translation-vacuum scalar has integral −3/(2α²) times the
projection mass, up to a fully established cubic Gaussian remainder. -/
theorem pekarTranslationVacuumEnergy_integral {α : ℝ} (hα : 0 < α) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2) • pekarTranslationVacuumEnergyScalar y) ∧
    ‖(∫ y : Spatial.EuclideanSpace3,
        Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2) • pekarTranslationVacuumEnergyScalar y) -
      (((-3/(2*α^2))*(pekarGaussianNormalization/α^3) : ℝ):ℂ)‖ ≤
      pekarTranslationVacuumEnergyCubicConstant*(α^6)⁻¹*
        gaussianMoment (V := Spatial.EuclideanSpace3) 3 pekarGaussianCoefficient := by
  let g := fun y : Spatial.EuclideanSpace3 => Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)
  let l := fun y : Spatial.EuclideanSpace3 => ((-pekarGaussianCoefficient*‖y‖^2 : ℝ):ℂ)
  have hreal : Integrable (fun y : Spatial.EuclideanSpace3 =>
      (-pekarGaussianCoefficient*‖y‖^2)*g y) volume := by
    have h := (gaussian_moment_integrable (V := Spatial.EuclideanSpace3) 2
      (mul_pos pekarGaussianCoefficient_pos (sq_pos_of_pos hα))).const_mul (-pekarGaussianCoefficient)
    convert! h using 1
    funext y
    dsimp only [g]
    ring
  have hscalar (y : Spatial.EuclideanSpace3) : g y • l y =
      (((-pekarGaussianCoefficient*‖y‖^2)*g y : ℝ):ℂ) := by
    change (g y : ℂ) * ((-pekarGaussianCoefficient*‖y‖^2 : ℝ):ℂ) = _
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  have hl : Integrable (fun y => g y • l y) volume :=
    (Complex.ofRealCLM.integrable_comp hreal).congr (Filter.Eventually.of_forall (fun y => (hscalar y).symm))
  have hlint : (∫ y, g y • l y) =
      (((-3/(2*α^2))*(pekarGaussianNormalization/α^3) : ℝ):ℂ) := by
    calc
      _ = ∫ y : Spatial.EuclideanSpace3, (((-pekarGaussianCoefficient*‖y‖^2)*g y : ℝ):ℂ) :=
        integral_congr_ae (Filter.Eventually.of_forall hscalar)
      _ = _ := by
        have hi : (∫ y : Spatial.EuclideanSpace3, (((-pekarGaussianCoefficient*‖y‖^2)*g y : ℝ):ℂ)) =
            (((∫ y : Spatial.EuclideanSpace3, (-pekarGaussianCoefficient*‖y‖^2)*g y) : ℝ):ℂ) :=
          Complex.ofRealCLM.integral_comp_comm hreal
        exact hi.trans (congrArg Complex.ofReal (pekarTranslationVacuumGaussian_integral hα))
  obtain ⟨he,hebound⟩ := pekarTranslationVacuumEnergy_gaussian_error hα
  have herr : (fun y : Spatial.EuclideanSpace3 => g y •
      (pekarTranslationVacuumEnergyScalar y+((pekarGaussianCoefficient*‖y‖^2:ℝ):ℂ))) =
      (fun y => g y • pekarTranslationVacuumEnergyScalar y - g y • l y) := by
    funext y
    dsimp only [l]
    rw [← smul_sub]
    congr 1
    push_cast
    ring
  change Integrable (fun y : Spatial.EuclideanSpace3 => g y •
    (pekarTranslationVacuumEnergyScalar y+((pekarGaussianCoefficient*‖y‖^2:ℝ):ℂ))) volume at he
  rw [herr] at he
  have hmain : Integrable (fun y => g y • pekarTranslationVacuumEnergyScalar y) volume := by
    convert! he.add hl using 1
    funext y
    exact (sub_add_cancel _ _).symm
  refine ⟨hmain,?_⟩
  change ‖∫ y : Spatial.EuclideanSpace3, g y •
    (pekarTranslationVacuumEnergyScalar y+((pekarGaussianCoefficient*‖y‖^2:ℝ):ℂ))‖ ≤ _ at hebound
  rw [herr, integral_sub hmain hl, hlint] at hebound
  exact hebound

end Spatial

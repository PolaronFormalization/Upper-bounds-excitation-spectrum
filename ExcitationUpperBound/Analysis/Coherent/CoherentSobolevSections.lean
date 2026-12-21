import ExcitationUpperBound.Pekar.VectorVariational
import StrongCoupling.Spatial.Coherent.CoherentResolution


/-! The finite coherent section and each of its four physical electron graph
components. These are the source's finite formulas, without infinite exchanges. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Analysis
variable {I R : Type*} [Countable I] [NormedAddCommGroup R]
  [InnerProductSpace ℂ R] [CompleteSpace R]

private def residualSobolevCoordinateLinear (β : SobolevMultiIndex 1) :
    lp (fun _ : I => SobolevWeakSpace 1) 2 →ₗ[ℂ] lp (fun _ : I => Spatial.OnePhonon) 2 where
  toFun u := pekarResidualSobolevCoordinates u β
  map_add' u v := by apply lp.ext; funext j; rfl
  map_smul' c u := by apply lp.ext; funext j; rfl

def residualSobolevComponentCLM {e : I → R} (he : Orthonormal ℂ e) (β : SobolevMultiIndex 1) :
    lp (fun _ : I => SobolevWeakSpace 1) 2 →L[ℂ]
      Lp R 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (residualElectronCoordinateIsometry he).toContinuousLinearMap.comp
    ((residualSobolevCoordinateLinear β).mkContinuous 1 (fun u => by
      change ‖pekarResidualSobolevCoordinates u β‖ ≤ 1*‖u‖
      simpa only [one_mul] using lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (x := pekarResidualSobolevCoordinates u β) (y := u) (fun j => PiLp.norm_apply_le (u j).val β)))

@[simp] theorem residualSobolevComponentCLM_apply {e : I → R} (he : Orthonormal ℂ e)
    (β : SobolevMultiIndex 1) (u : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    residualSobolevComponentCLM he β u = pekarResidualGraphComponent he u β := rfl

/-- The finite graph-valued formula at the blueprint's alpha scaling. -/
def finiteCoherentSobolevSection {d : ℕ} (α : ℝ) (F : Finset (Fin d → ℕ))
    (U : Spatial.EuclideanSpace3 → (Fin d → ℕ) → lp (fun _ : I => SobolevWeakSpace 1) 2)
    (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) : lp (fun _ : I => SobolevWeakSpace 1) 2 :=
  finiteCoherentExpansion F (U p.1) (α • p.2)

private theorem continuous_finiteCoherentSection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {d : ℕ} (α : ℝ) (F : Finset (Fin d → ℕ))
    (U : Spatial.EuclideanSpace3 → (Fin d → ℕ) → E)
    (hU : ∀ h, Continuous (fun y => U y h)) :
    Continuous (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) =>
      finiteCoherentExpansion F (U p.1) (α • p.2)) := by
  unfold finiteCoherentExpansion
  have hscale : Continuous (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) => α • p.2) :=
    by fun_prop
  have ha (h : Fin d → ℕ) : Continuous (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) =>
      finiteGaussianOccupationAmplitude h (α • p.2)) :=
    (continuous_finiteGaussianOccupationAmplitude h).comp hscale
  have hv (h : Fin d → ℕ) : Continuous (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) => U p.1 h) :=
    (hU h).comp continuous_fst
  exact continuous_finsetSum F (fun h _ => (ha h).smul (hv h))

theorem continuous_finiteCoherentSobolevSection {d : ℕ} (α : ℝ) (F : Finset (Fin d → ℕ))
    (U : Spatial.EuclideanSpace3 → (Fin d → ℕ) → lp (fun _ : I => SobolevWeakSpace 1) 2)
    (hU : ∀ h, Continuous (fun y => U y h)) :
    Continuous (finiteCoherentSobolevSection α F U) :=
  continuous_finiteCoherentSection α F U hU

theorem stronglyMeasurable_finiteCoherentSobolevSection {d : ℕ} (α : ℝ) (F : Finset (Fin d → ℕ))
    (U : Spatial.EuclideanSpace3 → (Fin d → ℕ) → lp (fun _ : I => SobolevWeakSpace 1) 2)
    (hU : ∀ h, Continuous (fun y => U y h)) :
    StronglyMeasurable (finiteCoherentSobolevSection α F U) :=
  (continuous_finiteCoherentSobolevSection α F U hU).stronglyMeasurable

/-- Each genuine weak derivative is obtained by differentiating only the
coefficient vectors; the coherent variables are parameters. -/
theorem finiteCoherentExpansion_graphComponent {d : ℕ} {e : I → R} (he : Orthonormal ℂ e)
    (β : SobolevMultiIndex 1) (F : Finset (Fin d → ℕ))
    (v : (Fin d → ℕ) → lp (fun _ : I => SobolevWeakSpace 1) 2) (w : Fin d → ℂ) :
    pekarResidualGraphComponent he (finiteCoherentExpansion F v w) β =
      finiteCoherentExpansion F (fun h => pekarResidualGraphComponent he (v h) β) w := by
  change residualSobolevComponentCLM he β (finiteCoherentExpansion F v w) = _
  simp only [finiteCoherentExpansion,map_sum,map_smul,residualSobolevComponentCLM_apply]

/-- Exact Gaussian resolution for the value or any of the three derivatives. -/
theorem finiteCoherentExpansion_graphComponent_resolution {d : ℕ} {e : I → R} (he : Orthonormal ℂ e)
    (β : SobolevMultiIndex 1) (F : Finset (Fin d → ℕ))
    (v : (Fin d → ℕ) → lp (fun _ : I => SobolevWeakSpace 1) 2) :
    Integrable (fun w : Fin d → ℂ => ‖pekarResidualGraphComponent he (finiteCoherentExpansion F v w) β‖^2) ∧
      (∫ w : Fin d → ℂ, ‖pekarResidualGraphComponent he (finiteCoherentExpansion F v w) β‖^2) =
        Real.pi^d * ∑ h ∈ F, ‖pekarResidualGraphComponent he (v h) β‖^2 := by
  simp_rw [finiteCoherentExpansion_graphComponent]
  simpa only [pow_zero,one_mul,Finset.range_zero,Finset.prod_empty] using
    finiteCoherentExpansion_radial_moments 0 F (fun h => pekarResidualGraphComponent he (v h) β)

/-- The exact alpha-normalized Gaussian resolution for every physical component,
including the zero-dimensional vacuum case. -/
theorem finiteCoherentExpansion_graphComponent_resolution_scaled {d : ℕ} {e : I → R}
    (he : Orthonormal ℂ e) (β : SobolevMultiIndex 1)
    (α : ℝ) (hα : 0 < α) (F : Finset (Fin d → ℕ))
    (v : (Fin d → ℕ) → lp (fun _ : I => SobolevWeakSpace 1) 2) :
    Integrable (fun z : Fin d → ℂ =>
      ‖pekarResidualGraphComponent he (finiteCoherentExpansion F v (α • z)) β‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ,
        ‖pekarResidualGraphComponent he (finiteCoherentExpansion F v (α • z)) β‖^2) =
        ∑ h ∈ F, ‖pekarResidualGraphComponent he (v h) β‖^2 := by
  let f : (Fin d → ℂ) → ℝ := fun w =>
    ‖pekarResidualGraphComponent he (finiteCoherentExpansion F v w) β‖^2
  have hb := finiteCoherentExpansion_graphComponent_resolution he β F v
  refine ⟨(integrable_comp_smul_iff volume f hα.ne').mpr hb.1,?_⟩
  have hd : Module.finrank ℝ (Fin d → ℂ) = 2*d := by
    simp [Module.finrank_pi_fintype,Complex.finrank_real_complex,Nat.mul_comm]
  have hdil := Measure.integral_comp_smul_of_nonneg
    (volume : Measure (Fin d → ℂ)) f α (hR := hα.le)
  rw [hd,smul_eq_mul] at hdil
  change (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, f (α • z)) = _
  rw [hdil,hb.2,div_pow,pow_mul]
  have hπ : Real.pi^d ≠ 0 := pow_ne_zero d Real.pi_ne_zero
  have ha : (α^2)^d ≠ 0 := pow_ne_zero d (pow_ne_zero 2 hα.ne')
  field_simp

/-- Joint continuity of the finite source polynomial in any residual Hilbert graph. -/
theorem continuous_finiteCoherentExpansion_parameters {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {d : ℕ} (α : ℝ) (F : Finset (Fin d → ℕ))
    (U : Spatial.EuclideanSpace3 → (Fin d → ℕ) → E)
    (hU : ∀ h, Continuous (fun y => U y h)) :
    Continuous (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) =>
      finiteCoherentExpansion F (U p.1) (α • p.2)) :=
  continuous_finiteCoherentSection α F U hU

end Spatial.Analysis

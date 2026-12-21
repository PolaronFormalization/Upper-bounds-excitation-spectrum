import ExcitationUpperBound.Analysis.Riesz.RieszSobolevOperator

/-! Actual Riesz identification on its genuine inverse-radius L² domain.
This includes annular compact Fourier inputs, without an all-L² value claim. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3
private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

def hessianRieszInverseSymbol (η : Spatial.OnePhonon) (k : E) : ℂ :=
  (‖k‖⁻¹ : ℝ) • physicalFourierUnitary (H := ℂ) η k

def hessianRieszL2Value (η : Spatial.OnePhonon)
    (hη : MemLp (hessianRieszInverseSymbol η) 2 (volume : Measure E)) : Spatial.OnePhonon :=
  (physicalFourierUnitary (H := ℂ)).symm (hη.toLp (hessianRieszInverseSymbol η))

lemma physicalFourier_hessianRieszL2Value_ae (η : Spatial.OnePhonon)
    (hη : MemLp (hessianRieszInverseSymbol η) 2 (volume : Measure E)) :
    physicalFourierUnitary (H := ℂ) (hessianRieszL2Value η hη) =ᵐ[volume]
      hessianRieszInverseSymbol η := by
  rw [hessianRieszL2Value, LinearIsometryEquiv.apply_symm_apply]
  exact hη.coeFn_toLp

private lemma hessianRieszL2Value_weak (η : Spatial.OnePhonon)
    (hη : MemLp (hessianRieszInverseSymbol η) 2 (volume : Measure E)) (j : Fin 3) :
    ∀ φ : CompactSchwartzTest, ⟪CompactSchwartzTest.toLp 2 φ, rieszGradientComponent j η⟫_ℂ =
      -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ), hessianRieszL2Value η hη⟫_ℂ := by
  apply (weak_coordinate_identity_iff_fourier j _ _).mpr
  filter_upwards [physicalFourier_hessianRieszL2Value_ae η hη,
    physicalFourier_rieszGradientComponent_ae j η] with k hk hd
  rw [hk, hd]
  simp only [hessianRieszInverseSymbol, rieszGradientSymbol, Complex.real_smul,
    Complex.ofReal_inv, smul_eq_mul, mul_assoc]

/-- The original H¹ graph element of the admissible inverse Fourier symbol. -/
def hessianRieszAdmissibleSobolev (η : Spatial.OnePhonon)
    (hη : MemLp (hessianRieszInverseSymbol η) 2 (volume : Measure E)) : SobolevWeakSpace 1 :=
  sobolevOrderOneOfWeakDerivatives (hessianRieszL2Value η hη) (rieszGradientComponent · η)
    (hessianRieszL2Value_weak η hη)

lemma hessianRieszAdmissibleSobolev_zero (η : Spatial.OnePhonon)
    (hη : MemLp (hessianRieszInverseSymbol η) 2 (volume : Measure E)) :
    (hessianRieszAdmissibleSobolev η hη).val (SobolevMultiIndex.zero 1) = hessianRieszL2Value η hη :=
  sobolevOrderOneCoordinates_zero _ _

lemma hessianRieszAdmissibleSobolev_gradient (η : Spatial.OnePhonon)
    (hη : MemLp (hessianRieszInverseSymbol η) 2 (volume : Measure E)) :
    sobolevGradientCLM (hessianRieszAdmissibleSobolev η hη) = rieszGradientOperator η := by
  apply WithLp.ofLp_injective 2
  funext j
  change (hessianRieszAdmissibleSobolev η hη).val (sobolevFirstIndex j) = rieszGradientComponent j η
  exact sobolevOrderOneCoordinates_first _ _ _

/-- The already constructed L²→L⁶ Riesz extension agrees with the genuine
inverse-radius L² inverse transform whenever that symbol belongs to L². -/
theorem rieszSobolevOperator_eq_admissible (η : Spatial.OnePhonon)
    (hη : MemLp (hessianRieszInverseSymbol η) 2 (volume : Measure E)) :
    rieszSobolevOperator η = sobolevToLpSix (hessianRieszAdmissibleSobolev η hη) := by
  let v := hessianRieszAdmissibleSobolev η hη
  let q : sobolevGradientRange := ⟨sobolevGradientCLM v, ⟨v, rfl⟩⟩
  have hq : rieszHomogeneousGradient η = homogeneousGradientInclusion q := by
    apply Subtype.ext
    exact (hessianRieszAdmissibleSobolev_gradient η hη).symm
  change homogeneousSobolevValue (rieszHomogeneousGradient η) = _
  rw [hq, homogeneousSobolevValue_inclusion]
  exact gradientRangeValueLinear_apply v

/-- Compact Fourier tests vanishing on a genuine ball satisfy the required
inverse-radius L² membership; no regularity of 1/|k| at zero is claimed. -/
theorem hessianRieszInverseSymbol_memLp_of_annular (η : Spatial.OnePhonon)
    (φ : CompactSchwartzTest) (δ : ℝ) (hδ : 0 < δ)
    (hφ : ∀ k : E, ‖k‖ < δ → φ.val k = 0)
    (hF : physicalFourierUnitary (H := ℂ) η =ᵐ[volume] (φ.val : E → ℂ)) :
    MemLp (hessianRieszInverseSymbol η) 2 (volume : Measure E) := by
  have hm : AEStronglyMeasurable (hessianRieszInverseSymbol η) (volume : Measure E) := by
    change AEStronglyMeasurable (fun k : E =>
      (‖k‖⁻¹ : ℝ) • physicalFourierUnitary (H := ℂ) η k) (volume : Measure E)
    exact measurable_norm.fun_inv.aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable (physicalFourierUnitary (H := ℂ) η))
  have hmajor : MemLp (fun k : E => δ⁻¹ * ‖φ.val k‖) 2 (volume : Measure E) :=
    (φ.val.memLp 2).norm.const_mul _
  apply hmajor.of_le hm
  filter_upwards [hF] with k hk
  change ‖(‖k‖⁻¹ : ℝ) • physicalFourierUnitary (H := ℂ) η k‖ ≤ ‖δ⁻¹ * ‖φ.val k‖‖
  rw [hk, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg _)),
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg k))]
  by_cases hsmall : ‖k‖ < δ
  · rw [hφ k hsmall, norm_zero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (le_of_not_gt hsmall)) (norm_nonneg _)

end Spatial.Analysis

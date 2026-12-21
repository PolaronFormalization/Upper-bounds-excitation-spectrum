import ExcitationUpperBound.Pekar.Functional.MassInfimum
import ExcitationUpperBound.Analysis.Sobolev.SobolevModulus

/-! Taking the actual H¹ modulus of a normalized Pekar minimizer preserves
mass, attraction, energy and, by minimality, kinetic energy exactly. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

lemma pekarDensityField_eq_of_density_ae {u v : SobolevWeakSpace 1}
    (he : sobolevCoulombDensity u =ᵐ[volume] sobolevCoulombDensity v) :
    pekarDensityField u = pekarDensityField v := by
  unfold pekarDensityField rieszRealDensityValue
  apply congrArg rieszDualSobolevOperator
  apply Lp.ext
  filter_upwards [((sobolevCoulombDensity_memLp_sixFifths u).ofReal (K := ℂ)).coeFn_toLp,
    ((sobolevCoulombDensity_memLp_sixFifths v).ofReal (K := ℂ)).coeFn_toLp, he]
    with x hu hv hx
  exact hu.trans ((congrArg (fun t : ℝ => (t : ℂ)) hx).trans hv.symm)

private lemma integral_sobolev_gradient_sq (u : SobolevWeakSpace 1) :
    (∫ x, ∑ j : Fin 3, ‖u.val (sobolevFirstIndex j) x‖ ^ 2) = sobolevGradientNorm u ^ 2 := by
  have hi (j : Fin 3) : Integrable (fun x => ‖u.val (sobolevFirstIndex j) x‖ ^ 2) volume :=
    (Lp.memLp _).integrable_norm_pow (by norm_num)
  rw [integral_finsetSum Finset.univ (fun j _ => hi j)]
  simp only [← l2_norm_sq (𝕜 := ℂ)]
  exact (Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).symm

/-- Every actual normalized minimizer has an actual nonnegative real modulus
minimizer. Equality of kinetic energies is a consequence of minimality. -/
theorem exists_pekar_modulus_minimizer (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    ∃ v : SobolevRealWeakSpace 1,
      v.val (SobolevMultiIndex.zero 1) =ᵐ[volume]
        (fun x => (‖u.val (SobolevMultiIndex.zero 1) x‖ : ℂ)) ∧
      (∀ᵐ x ∂volume, 0 ≤ (v.val (SobolevMultiIndex.zero 1) x).re) ∧
      ‖v.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 ∧
      pekarElectronEnergy (SobolevRealWeakSpace.toComplex v) = pekarElectronEnergy u ∧
      sobolevGradientNorm (SobolevRealWeakSpace.toComplex v) ^ 2 = sobolevGradientNorm u ^ 2 := by
  obtain ⟨v, hv, _, hgrad⟩ := exists_sobolev_modulus u
  let w := SobolevRealWeakSpace.toComplex v
  have hden : sobolevCoulombDensity w =ᵐ[volume] sobolevCoulombDensity u := by
    filter_upwards [hv] with x hx
    change ‖v.val (SobolevMultiIndex.zero 1) x‖ ^ 2 =
      ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ 2
    rw [hx, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hfield : pekarDensityField w = pekarDensityField u := pekarDensityField_eq_of_density_ae hden
  have hm : ‖w.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 := by
    calc
      _ = ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 := by
        rw [l2_norm_sq (𝕜 := ℂ), l2_norm_sq (𝕜 := ℂ)]
        exact integral_congr_ae hden
      _ = 1 := hmass
  have hi (g : SobolevWeakSpace 1) : Integrable
      (fun x => ∑ j : Fin 3, ‖g.val (sobolevFirstIndex j) x‖ ^ 2) volume :=
    integrable_finsetSum Finset.univ (fun j _ =>
      (Lp.memLp (g.val (sobolevFirstIndex j))).integrable_norm_pow (by norm_num))
  have hkin : sobolevGradientNorm w ^ 2 ≤ sobolevGradientNorm u ^ 2 := by
    have h := integral_mono_ae (hi w) (hi u) hgrad
    rwa [integral_sobolev_gradient_sq, integral_sobolev_gradient_sq] at h
  have hupper : pekarElectronEnergy w ≤ pekarElectronEnergy u := by
    unfold pekarElectronEnergy
    rw [hfield]
    exact sub_le_sub_right hkin _
  have he : pekarElectronEnergy w = pekarElectronEnergy u :=
    le_antisymm hupper (henergy.trans_le (pekarMassEnergy_le hm))
  have hkinEq : sobolevGradientNorm w ^ 2 = sobolevGradientNorm u ^ 2 := by
    unfold pekarElectronEnergy at he
    rw [hfield] at he
    linarith
  refine ⟨v, hv, ?_, hm, he, hkinEq⟩
  filter_upwards [hv] with x hx
  rw [hx, Complex.ofReal_re]
  exact norm_nonneg _

end Spatial.Analysis

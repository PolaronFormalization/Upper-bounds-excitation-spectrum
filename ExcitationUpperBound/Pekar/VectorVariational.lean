import ExcitationUpperBound.Trial.Residual.ResidualWeakGraph
import ExcitationUpperBound.Trial.Residual.ResidualContinuity

/-! The vector-valued electron inequalities on the actual distributional H¹
graph, with the physical Bochner L² mass and all three derivative norms. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Analysis
variable {I R : Type*} [Countable I] [NormedAddCommGroup R]
  [InnerProductSpace ℂ R] [CompleteSpace R]

def residualElectronDensity (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (x : Spatial.EuclideanSpace3) : ℝ := ‖U x‖^2

/-- The source vector inequalities for every physical weak H¹ graph, with
no preassigned scalar coordinate decomposition as an additional premise. -/
theorem pekarVector_variational_inequalities (b : HilbertBasis I ℂ R)
    (G : SobolevMultiIndex 1 → Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (hG : ResidualElectronWeakGraph G) (η : Spatial.OnePhonon) :
    ∃ h1 : MemLp (residualElectronDensity (G (SobolevMultiIndex.zero 1))) 1 volume,
    ∃ h3 : MemLp (residualElectronDensity (G (SobolevMultiIndex.zero 1))) 3 volume,
      sInf ((fun v : SobolevWeakSpace 1 => pekarJointEnergy v η) '' pekarNormalizedSet) *
          ‖G (SobolevMultiIndex.zero 1)‖^2 ≤
        (∑ k : Fin 3, ‖G (sobolevFirstIndex k)‖^2) -
          2*(⟪η,rieszRealDensityValue (residualElectronDensity (G (SobolevMultiIndex.zero 1))) h1 h3⟫_ℂ).re +
          ‖η‖^2*‖G (SobolevMultiIndex.zero 1)‖^2 ∧
      2*‖⟪η,rieszRealDensityValue (residualElectronDensity (G (SobolevMultiIndex.zero 1))) h1 h3⟫_ℂ‖ ≤
        ‖η‖^2*‖G (SobolevMultiIndex.zero 1)‖^2 + pekarCoercivityConstant/2 *
          (‖G (SobolevMultiIndex.zero 1)‖^2 + ∑ k : Fin 3, ‖G (sobolevFirstIndex k)‖^2) := by
  obtain ⟨u,hu⟩ := (residualElectronWeakGraph_iff_coordinates b G).mp hG
  have hd : residualElectronDensity (G (SobolevMultiIndex.zero 1)) =ᵐ[volume]
      pekarResidualDensity u := by
    filter_upwards [pekarResidualGraphComponent_zero_ae b u,
      pekarResidualVector_norm_sq_ae b.orthonormal u] with x hz hn
    unfold residualElectronDensity
    rw [← hu (SobolevMultiIndex.zero 1),hz,hn]
  have h1 := MemLp.ae_eq hd.symm (pekarResidualDensity_memLp_one u)
  have h3 := MemLp.ae_eq hd.symm (pekarResidualDensity_memLp_three u)
  refine ⟨h1,h3,?_⟩
  have hfield : rieszRealDensityValue
      (residualElectronDensity (G (SobolevMultiIndex.zero 1))) h1 h3 = pekarResidualDensityField u := by
    rw [← pekarResidualDensityField_eq_riesz u]
    unfold rieszRealDensityValue
    apply congrArg rieszDualSobolevOperator
    apply Lp.ext
    filter_upwards [((memLp_sixFifths_of_one_three h1 h3).ofReal (K := ℂ)).coeFn_toLp,
      ((memLp_sixFifths_of_one_three (pekarResidualDensity_memLp_one u)
        (pekarResidualDensity_memLp_three u)).ofReal (K := ℂ)).coeFn_toLp,hd] with x hp hq hx
    exact hp.trans ((congrArg (fun r : ℝ => (r:ℂ)) hx).trans hq.symm)
  have hm : pekarResidualMassSq u = ‖G (SobolevMultiIndex.zero 1)‖^2 := by
    rw [← hu (SobolevMultiIndex.zero 1)]
    exact (pekarResidualGraphComponent_mass b.orthonormal u).symm
  have hk : pekarResidualKineticEnergy u = ∑ k : Fin 3, ‖G (sobolevFirstIndex k)‖^2 := by
    simp_rw [← hu]
    exact (pekarResidualGraphComponent_kinetic b.orthonormal u).symm
  constructor
  · simpa only [hfield,← hm,← hk] using pekarResidual_variational_lower_bound u η
  · simpa only [hfield,← hm,← hk] using pekarResidual_absolute_interaction u η

/-- Exact graph norm: the coordinate H¹ norm is the physical mass plus kinetic energy. -/
theorem pekarResidualSobolev_norm_sq (u : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    ‖u‖^2 = pekarResidualMassSq u + pekarResidualKineticEnergy u := by
  have h := lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num) u
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at h
  rw [h]
  simp_rw [sobolevOrderOne_norm_sq]
  exact (pekarResidualMass_summable u).tsum_add (pekarResidualKinetic_summable u)

/-- The continuity bound retains the actual physical L² difference norm. -/
theorem pekarResidualDensityField_sub_norm_le_physical (b : HilbertBasis I ℂ R)
    (u v : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    ‖pekarResidualDensityField u - pekarResidualDensityField v‖ ≤
      pekarDensityMapConstant*(‖u‖+‖v‖)*
        ‖pekarResidualGraphComponent b.orthonormal u (SobolevMultiIndex.zero 1) -
          pekarResidualGraphComponent b.orthonormal v (SobolevMultiIndex.zero 1)‖ := by
  have hsub (β : SobolevMultiIndex 1) : pekarResidualGraphComponent b.orthonormal (u-v) β =
      pekarResidualGraphComponent b.orthonormal u β - pekarResidualGraphComponent b.orthonormal v β := by
    have hc : pekarResidualSobolevCoordinates (u-v) β =
        pekarResidualSobolevCoordinates u β - pekarResidualSobolevCoordinates v β := by
      apply lp.ext
      funext j
      rfl
    unfold pekarResidualGraphComponent
    rw [hc,map_sub]
  have hm : ‖pekarResidualMassCoordinates (u-v)‖ =
      ‖pekarResidualGraphComponent b.orthonormal u (SobolevMultiIndex.zero 1) -
        pekarResidualGraphComponent b.orthonormal v (SobolevMultiIndex.zero 1)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [pekarResidualMassCoordinates_norm_sq,← pekarResidualGraphComponent_mass b.orthonormal (u-v),hsub]
  simpa only [hm] using pekarResidualDensityField_sub_norm_le u v

end Spatial.Analysis

import ExcitationUpperBound.Fock.FiniteModeElectronGraph

/-! The physical residual H¹ density field and its required continuity.
This transports the existing scalar-coordinate estimates, without a new
analytic inequality or a preassigned coordinate-decomposition premise. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
variable {I R : Type*} [Countable I] [NormedAddCommGroup R]
  [InnerProductSpace ℂ R] [CompleteSpace R]

def residualElectronGraphCoordinates (b : HilbertBasis I ℂ R) (G : ResidualElectronSobolevSpace R) :
    lp (fun _ : I => SobolevWeakSpace 1) 2 :=
  Classical.choose ((residualElectronWeakGraph_iff_coordinates b (fun β => G.val β)).mp
    ((mem_residualElectronSobolevGraph G.val).mp G.property))

theorem residualElectronGraphCoordinates_component (b : HilbertBasis I ℂ R)
    (G : ResidualElectronSobolevSpace R) (β : SobolevMultiIndex 1) :
    pekarResidualGraphComponent b.orthonormal (residualElectronGraphCoordinates b G) β = G.val β :=
  Classical.choose_spec ((residualElectronWeakGraph_iff_coordinates b (fun β => G.val β)).mp
    ((mem_residualElectronSobolevGraph G.val).mp G.property)) β

theorem residualElectronGraphCoordinates_norm (b : HilbertBasis I ℂ R)
    (G : ResidualElectronSobolevSpace R) : ‖residualElectronGraphCoordinates b G‖ = ‖G‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [pekarResidualSobolev_norm_sq,residualElectronSobolevSpace_norm_sq,sum_sobolevOrderOneIndex]
  rw [← pekarResidualGraphComponent_mass b.orthonormal,← pekarResidualGraphComponent_kinetic b.orthonormal]
  simp_rw [residualElectronGraphCoordinates_component]

def pekarPhysicalResidualDensityField (b : HilbertBasis I ℂ R)
    (G : ResidualElectronSobolevSpace R) : Spatial.OnePhonon :=
  pekarResidualDensityField (residualElectronGraphCoordinates b G)

/-- Exact density of the original physical zeroth graph component. -/
theorem pekarPhysicalResidualDensityField_eq_riesz (b : HilbertBasis I ℂ R)
    (G : ResidualElectronSobolevSpace R) :
    ∃ h1 : MemLp (residualElectronDensity (G.val (SobolevMultiIndex.zero 1))) 1 volume,
    ∃ h3 : MemLp (residualElectronDensity (G.val (SobolevMultiIndex.zero 1))) 3 volume,
      pekarPhysicalResidualDensityField b G =
        rieszRealDensityValue (residualElectronDensity (G.val (SobolevMultiIndex.zero 1))) h1 h3 := by
  let u := residualElectronGraphCoordinates b G
  have hd : residualElectronDensity (G.val (SobolevMultiIndex.zero 1)) =ᵐ[volume] pekarResidualDensity u := by
    filter_upwards [pekarResidualGraphComponent_zero_ae b u,
      pekarResidualVector_norm_sq_ae b.orthonormal u] with x hz hn
    unfold residualElectronDensity
    rw [← residualElectronGraphCoordinates_component b G (SobolevMultiIndex.zero 1),hz,hn]
  have h1 := MemLp.ae_eq hd.symm (pekarResidualDensity_memLp_one u)
  have h3 := MemLp.ae_eq hd.symm (pekarResidualDensity_memLp_three u)
  refine ⟨h1,h3,?_⟩
  change pekarResidualDensityField u = _
  rw [← pekarResidualDensityField_eq_riesz u]
  unfold rieszRealDensityValue
  apply congrArg rieszDualSobolevOperator
  apply Lp.ext
  filter_upwards [((memLp_sixFifths_of_one_three (pekarResidualDensity_memLp_one u)
      (pekarResidualDensity_memLp_three u)).ofReal (K := ℂ)).coeFn_toLp,
    ((memLp_sixFifths_of_one_three h1 h3).ofReal (K := ℂ)).coeFn_toLp,hd] with x hu hv hx
  exact hu.trans ((congrArg (fun r : ℝ => (r:ℂ)) hx).symm.trans hv.symm)

/-- The required continuity bound keeps the actual physical L² difference. -/
theorem pekarPhysicalResidualDensityField_sub_norm_le (b : HilbertBasis I ℂ R)
    (G H : ResidualElectronSobolevSpace R) :
    ‖pekarPhysicalResidualDensityField b G-pekarPhysicalResidualDensityField b H‖ ≤
      pekarDensityMapConstant*(‖G‖+‖H‖)*
        ‖G.val (SobolevMultiIndex.zero 1)-H.val (SobolevMultiIndex.zero 1)‖ := by
  have h := pekarResidualDensityField_sub_norm_le_physical b
    (residualElectronGraphCoordinates b G) (residualElectronGraphCoordinates b H)
  simpa only [pekarPhysicalResidualDensityField,residualElectronGraphCoordinates_norm,
    residualElectronGraphCoordinates_component] using h

theorem continuous_pekarPhysicalResidualDensityField (b : HilbertBasis I ℂ R) :
    Continuous (pekarPhysicalResidualDensityField b) := by
  apply continuous_iff_continuousAt.mpr
  intro G
  change Tendsto (pekarPhysicalResidualDensityField b) (𝓝 G) (𝓝 (pekarPhysicalResidualDensityField b G))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc := ((residualElectronComponentCLM (SobolevMultiIndex.zero 1)).continuous.tendsto G).sub
    (tendsto_const_nhds (x := G.val (SobolevMultiIndex.zero 1)))
  have hn : Tendsto (fun H : ResidualElectronSobolevSpace R =>
      ‖H.val (SobolevMultiIndex.zero 1)-G.val (SobolevMultiIndex.zero 1)‖) (𝓝 G) (𝓝 (0:ℝ)) := by
    change Tendsto (fun H : ResidualElectronSobolevSpace R =>
      H.val (SobolevMultiIndex.zero 1)-G.val (SobolevMultiIndex.zero 1)) (𝓝 G)
      (𝓝 (G.val (SobolevMultiIndex.zero 1)-G.val (SobolevMultiIndex.zero 1))) at hc
    simpa only [sub_self,norm_zero] using hc.norm
  have hm := (((continuous_norm.tendsto G).add (tendsto_const_nhds (x := ‖G‖))).const_mul pekarDensityMapConstant).mul hn
  have hm' : Tendsto (fun H : ResidualElectronSobolevSpace R =>
      pekarDensityMapConstant*(‖H‖+‖G‖)*‖H.val (SobolevMultiIndex.zero 1)-G.val (SobolevMultiIndex.zero 1)‖)
      (𝓝 G) (𝓝 (0:ℝ)) := by simpa only [mul_zero] using hm
  exact squeeze_zero (fun _ => norm_nonneg _) (fun H => pekarPhysicalResidualDensityField_sub_norm_le b H G) hm'

end Spatial.Analysis

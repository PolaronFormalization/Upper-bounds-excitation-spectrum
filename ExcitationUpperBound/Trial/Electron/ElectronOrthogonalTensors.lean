import ExcitationUpperBound.Trial.Electron.ElectronOperatorAmplification
import ExcitationUpperBound.Trial.Residual.ResidualWeakGraph

/-! Genuine scalar-electron tensors and orthogonal convergent tensor series
in the original vector-valued L² space. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace BigOperators Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem electronTensor_norm (f : Spatial.OnePhonon) (u : H) :
    ‖tensorEmbedding volume f u‖ = ‖f‖*‖u‖ := by
  rw [tensorEmbedding_apply, simpleTensor_norm]

theorem electronTensor_inner (f g : Spatial.OnePhonon) (u v : H) :
    ⟪tensorEmbedding volume f u,tensorEmbedding volume g v⟫_ℂ =
      ⟪f,g⟫_ℂ * ⟪u,v⟫_ℂ := by
  rw [electronTensor_eq_basisLift, electronTensor_eq_basisLift,
    residualElectronBasisLift_inner, mul_comm]

theorem electronTensor_coefficient (f : Spatial.OnePhonon) (u v : H) :
    residualElectronBasisCoefficient v (tensorEmbedding volume f u) = ⟪v,u⟫_ℂ • f := by
  apply Lp.ext
  filter_upwards [(innerSL ℂ v).coeFn_compLpL (tensorEmbedding volume f u),
    tensorEmbedding_ae volume f u, Lp.coeFn_smul ⟪v,u⟫_ℂ f] with x hx ht hs
  change residualElectronBasisCoefficient v (tensorEmbedding volume f u) x = _
  change residualElectronBasisCoefficient v (tensorEmbedding volume f u) x =
    ⟪v,tensorEmbedding volume f u x⟫_ℂ at hx
  rw [hx,ht,hs,inner_smul_right]
  change f x * ⟪v,u⟫_ℂ = ⟪v,u⟫_ℂ * f x
  ring

def electronTensorIsometry (f : Spatial.OnePhonon) (hf : ‖f‖=1) :
    H →ₗᵢ[ℂ] Lp H 2 (volume : Measure Spatial.EuclideanSpace3) where
  toLinearMap := (tensorEmbedding volume f).toLinearMap
  norm_map' u := by change ‖tensorEmbedding volume f u‖ = ‖u‖; rw [electronTensor_norm,hf,one_mul]

theorem electronTensorIsometry_orthogonal (e : I → Spatial.OnePhonon) (he : Orthonormal ℂ e) :
    OrthogonalFamily ℂ (fun _ : I => H)
      (fun i => electronTensorIsometry (e i) (he.norm_eq_one i)) := by
  intro i j hij u v
  change ⟪tensorEmbedding volume (e i) u,tensorEmbedding volume (e j) v⟫_ℂ = 0
  rw [electronTensor_inner,he.inner_eq_zero hij,zero_mul]

theorem orthogonalElectronTensor_summable (e : I → Spatial.OnePhonon)
    (he : Orthonormal ℂ e) (u : I → H) (hu : Summable (fun i => ‖u i‖^2)) :
    Summable (fun i => tensorEmbedding volume (e i) (u i)) :=
  ((electronTensorIsometry_orthogonal e he).summable_iff_norm_sq_summable u).mpr hu

theorem orthogonalElectronTensor_norm_sq_hasSum (e : I → Spatial.OnePhonon)
    (he : Orthonormal ℂ e) (u : I → H) (hu : Summable (fun i => ‖u i‖^2)) :
    HasSum (fun i => ‖u i‖^2) (‖∑' i, tensorEmbedding volume (e i) (u i)‖^2) := by
  have hs := ((orthogonalElectronTensor_summable e he u hu).hasSum.norm).pow 2
  have heq (s : Finset I) :
      ‖∑ i ∈ s, tensorEmbedding volume (e i) (u i)‖^2 = ∑ i ∈ s, ‖u i‖^2 :=
    (electronTensorIsometry_orthogonal e he).norm_sum u s
  change Tendsto (fun s : Finset I => ∑ i ∈ s, ‖u i‖^2)
    (SummationFilter.unconditional I).filter (𝓝 _)
  simpa only [heq] using hs

end Spatial.Analysis

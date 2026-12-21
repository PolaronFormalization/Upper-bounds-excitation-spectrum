import ExcitationUpperBound.Trial.Residual.ResidualDensities
import ExcitationUpperBound.Analysis.HilbertOrthonormalSeries

/-! Reconstruction of the actual residual electron vector from its H¹ coefficients. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
variable {I R : Type*} [Countable I] [NormedAddCommGroup R]
  [InnerProductSpace ℂ R] [CompleteSpace R]

def pekarResidualVector (e : I → R) (u : lp (fun _ : I => SobolevWeakSpace 1) 2)
    (x : Spatial.EuclideanSpace3) : R :=
  ∑' j, (u j).val (SobolevMultiIndex.zero 1) x • e j

/-- The coefficient density is the squared norm of the actual Hilbert vector. -/
theorem pekarResidualVector_norm_sq_ae {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    ∀ᵐ x ∂volume, ‖pekarResidualVector e u x‖^2 = pekarResidualDensity u x := by
  filter_upwards [pekarResidualDensity_hasSum_ae u] with x hx
  exact he.norm_tsum_smul_sq _ hx.summable

private theorem orthonormalSeries_aestronglyMeasurable {e : I → R}
    (he : Orthonormal ℂ e) (a : I → Spatial.EuclideanSpace3 → ℂ)
    (ha : ∀ j, AEStronglyMeasurable (a j) volume)
    (hs : ∀ᵐ x ∂volume, Summable (fun j => ‖a j x‖^2)) :
    AEStronglyMeasurable (fun x => ∑' j, a j x • e j) volume := by
  classical
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset I))
    (f := fun s x => ∑ j ∈ s, a j x • e j)
  · intro s
    exact Finset.aestronglyMeasurable_fun_sum _ (fun j _ => (ha j).smul_const (e j))
  · filter_upwards [hs] with x hx
    exact (he.summable_smul_of_sq_norm_summable _ hx).hasSum

/-- Reconstruction uses an almost everywhere limit of measurable finite sums. -/
theorem pekarResidualVector_aestronglyMeasurable {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    AEStronglyMeasurable (pekarResidualVector e u) volume := by
  apply orthonormalSeries_aestronglyMeasurable he
    (fun j x => (u j).val (SobolevMultiIndex.zero 1) x)
    (fun j => (Lp.memLp ((u j).val (SobolevMultiIndex.zero 1))).aestronglyMeasurable)
  filter_upwards [pekarResidualDensity_hasSum_ae u] with x hx
  exact hx.summable

/-- The reconstructed electron vector lies in the original Bochner L² space. -/
theorem pekarResidualVector_memLp {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    MemLp (pekarResidualVector e u) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (pekarResidualVector_aestronglyMeasurable he u)).mpr
  exact (memLp_one_iff_integrable.mp (pekarResidualDensity_memLp_one u)).congr
    (Filter.EventuallyEq.symm (pekarResidualVector_norm_sq_ae he u))

/-- Changing the residual orthonormal basis preserves the actual density
whenever both coordinate reconstructions represent the same vector. -/
theorem pekarResidualDensity_eq_ae_of_vector_eq {e f : I → R}
    (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f)
    (u v : lp (fun _ : I => SobolevWeakSpace 1) 2)
    (h : pekarResidualVector e u =ᵐ[volume] pekarResidualVector f v) :
    pekarResidualDensity u =ᵐ[volume] pekarResidualDensity v := by
  filter_upwards [pekarResidualVector_norm_sq_ae he u,
    pekarResidualVector_norm_sq_ae hf v,h] with x hu hv hx
  rw [← hu,← hv,hx]

/-- Exact integral mass of the reconstructed physical electron vector. -/
theorem pekarResidualVector_integral_norm_sq {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    (∫ x, ‖pekarResidualVector e u x‖^2 ∂volume) = pekarResidualMassSq u := by
  rw [integral_congr_ae (pekarResidualVector_norm_sq_ae he u)]
  exact pekarResidualDensity_integral u

/-- The Riesz field depends only on the actual residual vector, even when
its two countable coordinate systems have different index types. -/
theorem pekarResidualDensityField_eq_of_vector_eq {J : Type*} [Countable J]
    {e : I → R} {f : J → R} (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f)
    (u : lp (fun _ : I => SobolevWeakSpace 1) 2)
    (v : lp (fun _ : J => SobolevWeakSpace 1) 2)
    (h : pekarResidualVector e u =ᵐ[volume] pekarResidualVector f v) :
    pekarResidualDensityField u = pekarResidualDensityField v := by
  have hd : pekarResidualDensity u =ᵐ[volume] pekarResidualDensity v := by
    filter_upwards [pekarResidualVector_norm_sq_ae he u,
      pekarResidualVector_norm_sq_ae hf v,h] with x hu hv hx
    rw [← hu,← hv,hx]
  rw [← pekarResidualDensityField_eq_riesz u,← pekarResidualDensityField_eq_riesz v]
  unfold rieszRealDensityValue
  apply congrArg rieszDualSobolevOperator
  apply Lp.ext
  filter_upwards [((memLp_sixFifths_of_one_three (pekarResidualDensity_memLp_one u)
    (pekarResidualDensity_memLp_three u)).ofReal (K := ℂ)).coeFn_toLp,
    ((memLp_sixFifths_of_one_three (pekarResidualDensity_memLp_one v)
    (pekarResidualDensity_memLp_three v)).ofReal (K := ℂ)).coeFn_toLp,hd] with x hu hv hx
  exact hu.trans ((congrArg (fun r : ℝ => (r : ℂ)) hx).trans hv.symm)

end Spatial.Analysis

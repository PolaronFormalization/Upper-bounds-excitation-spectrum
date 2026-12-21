import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffResponse
import ExcitationUpperBound.Analysis.SharpFourierCutoffReality

/-! The actual momentum-weighted response and its adjoint have bounded
squared columns for arbitrary orthonormal families. No enumeration or
omission of the cutoff kernel enters the estimate. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators ENNReal
namespace Spatial.Analysis

theorem kernelSectionOperator_indexed_columns {J : Type*}
    (K : Lp ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).prod volume))
    (e : J → Spatial.OnePhonon) (he : Orthonormal ℂ e) :
    Summable (fun j => ‖kernelSectionOperator K (e j)‖^2) ∧
      (∑' j, ‖kernelSectionOperator K (e j)‖^2) ≤ ‖K‖^2 := by
  classical
  have hfin (s : Finset J) : (∑ j ∈ s, ‖kernelSectionOperator K (e j)‖^2) ≤ ‖K‖^2 := by
    let q := (Fintype.equivFin s).symm
    have hb := kernelSectionOperator_finiteFamily_bound K (fun j => e (q j).val)
      (he.comp _ (Subtype.val_injective.comp q.injective))
    rw [q.sum_comp (fun i : s => ‖kernelSectionOperator K (e i.val)‖^2)] at hb
    rw [Finset.sum_coe_sort s (fun j : J => ‖kernelSectionOperator K (e j)‖^2)] at hb
    exact hb
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hfin,
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hfin⟩

/-- The ultraviolet momentum estimate is uniform over every index type,
including the full cutoff eigensystem with its kernel. -/
theorem pekarCenteredResponseFactor_momentum_indexed_columns :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → ∀ (J : Type)
      (e : J → Spatial.OnePhonon), Orthonormal ℂ e →
      Summable (fun j => ‖pekarCenteredResponseFactor (sharpFourierMomentumModulus L (e j))‖^2) ∧
        (∑' j, ‖pekarCenteredResponseFactor (sharpFourierMomentumModulus L (e j))‖^2) ≤ C*L := by
  obtain ⟨c,hc,hdom⟩ := exists_hessianElectronResponse_energy_domination
    pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
    pekarHessianRealProfile pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos
    pekarHessianRealProfile_ae
  obtain ⟨C,hC,hK⟩ := responseMomentumCutoffKernelClass_norm_sq_bound
    (pekarCenteredRepresentative_memLp_two.toLp pekarCenteredRepresentative)
    pekarCenteredRepresentative_fourierSobolev_integrable
  refine ⟨(4/c)*C, by positivity, fun L hL J e he => ?_⟩
  let K := responseMomentumCutoffKernelClass
    (pekarCenteredRepresentative_memLp_two.toLp pekarCenteredRepresentative) L
  have hk := kernelSectionOperator_indexed_columns K
    (fun j => physicalFourierUnitary (H := ℂ) (e j))
    (he.comp_linearIsometryEquiv (physicalFourierUnitary (H := ℂ)))
  have hle (j : J) :
      ‖pekarCenteredResponseFactor (sharpFourierMomentumModulus L (e j))‖^2 ≤
        (4/c) * ‖kernelSectionOperator K (physicalFourierUnitary (H := ℂ) (e j))‖^2 := by
    change ‖pekarResponseFactor _ _ _ _ _ _ _ _ _ _‖^2 ≤ _
    rw [pekarResponseFactor_norm_sq_eq_energy]
    have hb := hdom pekarCenteredRepresentative pekarCenteredRepresentative_memLp_three
      (sharpFourierMomentumModulus L (e j))
    rw [hessianSpatialFactor_momentum_cutoff_norm pekarCenteredRepresentative
      pekarCenteredRepresentative_integrable pekarCenteredRepresentative_memLp_two
      pekarCenteredRepresentative_memLp_three] at hb
    exact hb
  have hmajor := hk.1.mul_left (4/c)
  have hs := Summable.of_nonneg_of_le (fun j => sq_nonneg _) hle hmajor
  refine ⟨hs, (hs.tsum_le_tsum hle hmajor).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (hk.2.trans (hK L hL)) (by positivity)).trans_eq (by ring)

section AdjointColumns
variable {H K I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem hilbertBasis_hasSum_squared_inner (b : HilbertBasis I ℂ H) (x : H) :
    HasSum (fun i => ‖⟪b i,x⟫_ℂ‖^2) (‖x‖^2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply,
    LinearIsometryEquiv.norm_map] using
      lp.hasSum_norm (show 0 < (2 : ℝ≥0∞).toReal by norm_num) (b.repr x)

theorem adjoint_orthonormal_finite_columns (A : H →L[ℂ] K) (b : HilbertBasis I ℂ H)
    (hb : Summable (fun i => ‖A (b i)‖^2)) (e : J → K) (he : Orthonormal ℂ e)
    (s : Finset J) : (∑ j ∈ s, ‖A.adjoint (e j)‖^2) ≤ ∑' i, ‖A (b i)‖^2 := by
  have hs : HasSum (fun i => ∑ j ∈ s, ‖⟪b i,A.adjoint (e j)⟫_ℂ‖^2)
      (∑ j ∈ s, ‖A.adjoint (e j)‖^2) :=
    hasSum_sum (fun j _ => hilbertBasis_hasSum_squared_inner b (A.adjoint (e j)))
  apply hasSum_le _ hs hb.hasSum
  intro i
  have hin (j : J) : ‖⟪b i,A.adjoint (e j)⟫_ℂ‖ = ‖⟪e j,A (b i)⟫_ℂ‖ := by
    rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
  simp_rw [hin]
  exact he.sum_inner_products_le (A (b i)) (s := s)

theorem adjoint_orthonormal_columns (A : H →L[ℂ] K) (b : HilbertBasis I ℂ H)
    (hb : Summable (fun i => ‖A (b i)‖^2)) (e : J → K) (he : Orthonormal ℂ e) :
    Summable (fun j => ‖A.adjoint (e j)‖^2) ∧
      (∑' j, ‖A.adjoint (e j)‖^2) ≤ ∑' i, ‖A (b i)‖^2 :=
  ⟨summable_of_sum_le (fun _ => sq_nonneg _)
    (adjoint_orthonormal_finite_columns A b hb e he),
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _)
      (adjoint_orthonormal_finite_columns A b hb e he)⟩
end AdjointColumns

theorem momentumModulusCutoff_isSymmetric (L : ℝ) :
    (momentumModulusCutoff L).IsSymmetric := by
  intro f g
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedMultiplier_ae (momentumModulusCutoffFunction L)
    (momentumModulusCutoffFunction_measurable L)
    (Filter.Eventually.of_forall (momentumModulusCutoffFunction_norm_le L)) f,
    boundedMultiplier_ae (momentumModulusCutoffFunction L)
    (momentumModulusCutoffFunction_measurable L)
    (Filter.Eventually.of_forall (momentumModulusCutoffFunction_norm_le L)) g] with k hf hg
  change momentumModulusCutoffFunction L k • f k = momentumModulusCutoff L f k at hf
  change momentumModulusCutoffFunction L k • g k = momentumModulusCutoff L g k at hg
  change ⟪(momentumModulusCutoff L f) k, g k⟫_ℂ = ⟪f k,(momentumModulusCutoff L g) k⟫_ℂ
  rw [← hf, ← hg, inner_smul_left, inner_smul_right]
  unfold momentumModulusCutoffFunction
  split_ifs <;> simp [mul_comm]

theorem sharpFourierMomentumModulus_isSymmetric (L : ℝ) :
    (sharpFourierMomentumModulus L).IsSymmetric := by
  intro f g
  calc
    ⟪sharpFourierMomentumModulus L f,g⟫_ℂ =
        ⟪physicalFourierUnitary (H := ℂ) (sharpFourierMomentumModulus L f),
          physicalFourierUnitary (H := ℂ) g⟫_ℂ :=
      ((physicalFourierUnitary (H := ℂ)).inner_map_map _ _).symm
    _ = ⟪physicalFourierUnitary (H := ℂ) f,
        physicalFourierUnitary (H := ℂ) (sharpFourierMomentumModulus L g)⟫_ℂ := by
      rw [physicalFourier_sharpFourierMomentumModulus, physicalFourier_sharpFourierMomentumModulus]
      exact momentumModulusCutoff_isSymmetric L _ _
    _ = ⟪f,sharpFourierMomentumModulus L g⟫_ℂ :=
      (physicalFourierUnitary (H := ℂ)).inner_map_map _ _

theorem sharpFourierMomentumModulus_adjoint (L : ℝ) :
    (sharpFourierMomentumModulus L).adjoint = sharpFourierMomentumModulus L :=
  (sharpFourierMomentumModulus_isSymmetric L).clm_adjoint_eq

/-- The actual adjoint momentum columns, which enter the momentum of the
positive cutoff eigenvectors after normalization by their response weight. -/
theorem pekarCenteredResponseFactor_adjoint_momentum_columns :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → ∀ (J : Type)
      (e : J → Spatial.OnePhonon), Orthonormal ℂ e →
      Summable (fun j => ‖sharpFourierMomentumModulus L (pekarCenteredResponseFactor.adjoint (e j))‖^2) ∧
        (∑' j, ‖sharpFourierMomentumModulus L (pekarCenteredResponseFactor.adjoint (e j))‖^2) ≤ C*L := by
  obtain ⟨C,hC,h⟩ := pekarCenteredResponseFactor_momentum_indexed_columns
  refine ⟨C,hC,fun L hL J e he => ?_⟩
  have hb := h L hL (Fin 3 ⊕ ℕ) pekarHessianComplexBasis pekarHessianComplexBasis.orthonormal
  have ha := adjoint_orthonormal_columns
    (pekarCenteredResponseFactor.comp (sharpFourierMomentumModulus L))
    pekarHessianComplexBasis hb.1 e he
  simp only [ContinuousLinearMap.adjoint_comp, sharpFourierMomentumModulus_adjoint,
    ContinuousLinearMap.comp_apply] at ha
  exact ⟨ha.1, ha.2.trans hb.2⟩

end Spatial.Analysis

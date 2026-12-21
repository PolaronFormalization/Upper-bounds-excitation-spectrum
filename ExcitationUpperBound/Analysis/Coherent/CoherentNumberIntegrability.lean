import ExcitationUpperBound.Analysis.Coherent.CoherentLocalizedNumberGraphs
import StrongCoupling.Spatial.Coherent.FiniteModeComplementNumberResolution
import ExcitationUpperBound.Bogoliubov.Modes.FiniteModeMatrixElements

/-! Outer residual-number integrability from scalar localization on the
original complete number graph, followed by the exact Gaussian resolution. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- Graph coordinates are used only as a norm isometry to reuse the verified
localization integral; they do not replace the physical vector or number map. -/
theorem localizedElectronNumberGraph_mass_resolution (L : ℝ) (hL : 0 < L)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun y : Spatial.EuclideanSpace3 => ‖localizedElectronNumberGraph L U y‖^2) ∧
      (∫ y : Spatial.EuclideanSpace3, ‖localizedElectronNumberGraph L U y‖^2) = ‖U‖^2 := by
  let A := phononNumberFormGraphCoordinates.toContinuousLinearEquiv.toContinuousLinearMap
  have he (y : Spatial.EuclideanSpace3) : A.compLpL 2 volume (localizedElectronNumberGraph L U y) =
      electronLocalization L y (A.compLpL 2 volume U) := by
    apply Lp.ext
    filter_upwards [A.coeFn_compLpL (localizedElectronNumberGraph L U y),
      localizedElectronNumberGraph_ae L U y,
      electronLocalization_ae L y (A.compLpL 2 volume U),A.coeFn_compLpL U] with x ha hv hl hu
    rw [ha,hv,map_smul,hl,hu]
  have hnorm (V : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
      ‖A.compLpL 2 volume V‖ = ‖V‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [l2_norm_sq (𝕜 := ℂ),l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [A.coeFn_compLpL V] with x hx
    rw [hx]
    exact congrArg (fun r : ℝ => r^2) (phononNumberFormGraphCoordinates.norm_map (V x))
  have hn (y : Spatial.EuclideanSpace3) : ‖localizedElectronNumberGraph L U y‖ =
      ‖electronLocalization L y (A.compLpL 2 volume U)‖ := by
    exact (hnorm (localizedElectronNumberGraph L U y)).symm.trans (congrArg norm (he y))
  have hm := electronLocalization_mass_resolution L hL (A.compLpL 2 volume U)
  simpa only [← hn,hnorm] using hm

theorem inverseFrameLocalizedElectronNumberGraph_norm
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L : ℝ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) (y : Spatial.EuclideanSpace3) :
    ‖inverseFrameLocalizedElectronNumberGraph b L U y‖ = ‖localizedElectronNumberGraph L U y‖ :=
  electron_compLp_unitary_norm _ _

/-- Each actual residual root-number coefficient has a finite outer integral. -/
theorem finiteModeElectronNumberCoefficient_energy_integrable
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L : ℝ) (hL : 0 < L) (p : Fin d → ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun y : Spatial.EuclideanSpace3 => ‖numberHalfMap.compLpL 2 volume
      (finiteModeElectronNumberCoefficient b p (inverseFrameLocalizedElectronNumberGraph b L U y))‖^2) := by
  let T := (numberHalfMap.compLpL 2 (volume : Measure Spatial.EuclideanSpace3)).comp
    (finiteModeElectronNumberCoefficient b p)
  have hc : Continuous (fun y : Spatial.EuclideanSpace3 =>
      ‖T (inverseFrameLocalizedElectronNumberGraph b L U y)‖^2) :=
    (T.continuous.comp (continuous_inverseFrameLocalizedElectronNumberGraph b L U)).norm.pow 2
  apply ((localizedElectronNumberGraph_mass_resolution L hL U).1.const_mul (‖T‖^2)).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun y => by
    change ‖‖T (inverseFrameLocalizedElectronNumberGraph b L U y)‖^2‖ ≤
      ‖T‖^2 * ‖localizedElectronNumberGraph L U y‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have ht := T.le_opNorm (inverseFrameLocalizedElectronNumberGraph b L U y)
    rw [inverseFrameLocalizedElectronNumberGraph_norm] at ht
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) ht 2)

/-- Exact finite residual-number resolution, jointly in localization center
and coherent parameter; the outer integral is proved finite. -/
theorem localizedFiniteCoherentElectronNumberSection_joint_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) => ‖numberHalfMap.compLpL 2 volume
      (localizedFiniteCoherentElectronNumberSection b L α N U p)‖^2)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) ∧
    (α^2/Real.pi)^d * (∫ p : Spatial.EuclideanSpace3 × (Fin d → ℂ), ‖numberHalfMap.compLpL 2 volume
      (localizedFiniteCoherentElectronNumberSection b L α N U p)‖^2
        ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) =
    ∫ y : Spatial.EuclideanSpace3, ∑ h ∈ finiteModeHardOccupations d N, ‖numberHalfMap.compLpL 2 volume
      (finiteModeElectronNumberCoefficient b h (inverseFrameLocalizedElectronNumberGraph b L U y))‖^2 := by
  let C : ℝ := (α^2/Real.pi)^d
  let f (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) : ℝ := ‖numberHalfMap.compLpL 2 volume
    (localizedFiniteCoherentElectronNumberSection b L α N U p)‖^2
  let g (y : Spatial.EuclideanSpace3) : ℝ := ∑ h ∈ finiteModeHardOccupations d N, ‖numberHalfMap.compLpL 2 volume
    (finiteModeElectronNumberCoefficient b h (inverseFrameLocalizedElectronNumberGraph b L U y))‖^2
  have hC : 0 < C := by dsimp [C]; positivity
  have hg (y) := localizedFiniteCoherentElectronNumberSection_resolution b L α hα N U y
  have hi (y : Spatial.EuclideanSpace3) : (∫ z : Fin d → ℂ, f (y,z)) = C⁻¹*g y :=
    ((inv_mul_eq_iff_eq_mul₀ hC.ne').mpr (hg y).2.symm).symm
  have hnorm (y : Spatial.EuclideanSpace3) : (∫ z : Fin d → ℂ, ‖f (y,z)‖) = C⁻¹*g y := by
    simpa only [f,Real.norm_eq_abs,abs_pow,abs_norm] using hi y
  have hgi : Integrable g := integrable_finsetSum _ (fun h _ =>
    finiteModeElectronNumberCoefficient_energy_integrable b L hL h U)
  have hc : Continuous f := ((numberHalfMap.compLpL 2 (volume : Measure Spatial.EuclideanSpace3)).continuous.comp
    (continuous_localizedFiniteCoherentElectronNumberSection b L α N U)).norm.pow 2
  have hf : Integrable f ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
    apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun y => (hg y).1),?_⟩
    simp_rw [hnorm]
    exact hgi.const_mul _
  refine ⟨hf,?_⟩
  change C*(∫ p, f p ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) = ∫ y, g y
  rw [integral_prod _ hf]
  simp_rw [hi]
  rw [integral_const_mul,← mul_assoc,mul_inv_cancel₀ hC.ne',one_mul]

/-- The finite residual coefficient energy is the actual electron Bochner
form N minus the selected modal annihilator forms. -/
theorem finiteModeElectronComplementNumberEnergy_eq_finite
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Spatial.Bosons.Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) :
    ‖numberHalfMap.compLpL 2 volume U‖^2 -
      (∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U‖^2) =
      ∑ p ∈ finiteModeHardOccupations d N, ‖numberHalfMap.compLpL 2 volume
        (finiteModeElectronNumberCoefficient b p U)‖^2 := by
  have hcut := (cutoff Spatial.Bosons.Sector N).coeFn_compLpL
    ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)
  rw [hU] at hcut
  have hA : ∀ᵐ x ∂volume, ∀ j : Fin d,
      (ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U x =
        ordinaryAnnihilationHalfMap (b (Sum.inl j)) (U x) :=
    ae_all_iff.mpr (fun j => (ordinaryAnnihilationHalfMap (b (Sum.inl j))).coeFn_compLpL U)
  have hC : ∀ᵐ x ∂volume, ∀ p : Fin d → ℕ,
      numberHalfMap.compLpL 2 volume (finiteModeElectronNumberCoefficient b p U) x =
        numberHalfMap (finiteModeNumberGraphCoefficient b p (U x)) := by
    apply ae_all_iff.mpr
    intro p
    filter_upwards [numberHalfMap.coeFn_compLpL (finiteModeElectronNumberCoefficient b p U),
      (finiteModeNumberGraphCoefficientCLM b p).coeFn_compLpL U] with x hn hc
    change finiteModeElectronNumberCoefficient b p U x = finiteModeNumberGraphCoefficient b p (U x) at hc
    rw [hn,hc]
  have hiN : Integrable (fun x : Spatial.EuclideanSpace3 => ‖numberHalfMap.compLpL 2 volume U x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
  have hiA (j : Fin d) : Integrable (fun x : Spatial.EuclideanSpace3 =>
      ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
  have hiC (p : Fin d → ℕ) : Integrable (fun x : Spatial.EuclideanSpace3 =>
      ‖numberHalfMap.compLpL 2 volume (finiteModeElectronNumberCoefficient b p U) x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
  have he : (fun x : Spatial.EuclideanSpace3 => ‖numberHalfMap.compLpL 2 volume U x‖^2 -
      ∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U x‖^2) =ᵐ[volume]
    (fun x => ∑ p ∈ finiteModeHardOccupations d N,
      ‖numberHalfMap.compLpL 2 volume (finiteModeElectronNumberCoefficient b p U) x‖^2) := by
    filter_upwards [hcut,(numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U,
      numberHalfMap.coeFn_compLpL U,hA,hC] with x hs hu hn ha hc
    rw [hu] at hs
    have hphysical : cutoff Spatial.Bosons.Sector N (numberDomainEmbedding (1/2) (by norm_num) (U x)) =
        numberDomainEmbedding (1/2) (by norm_num) (U x) := hs.symm
    simp_rw [hn,ha,hc]
    exact finiteModeComplementNumberEnergy_eq_finite b N (U x) hphysical
  have hint := integral_congr_ae he
  rw [integral_sub hiN (integrable_finsetSum _ (fun j _ => hiA j)),
    integral_finsetSum _ (fun j _ => hiA j),integral_finsetSum _ (fun p _ => hiC p)] at hint
  simpa only [← l2_norm_sq (𝕜 := ℂ)] using hint

/-- The joint original residual number resolution, with its right-hand side
identified as the moving physical complementary-number quadratic form. -/
theorem localizedFiniteCoherentElectronNumberSection_physical_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Spatial.Bosons.Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) :
    (α^2/Real.pi)^d * (∫ p : Spatial.EuclideanSpace3 × (Fin d → ℂ), ‖numberHalfMap.compLpL 2 volume
      (localizedFiniteCoherentElectronNumberSection b L α N U p)‖^2
        ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) =
    ∫ y : Spatial.EuclideanSpace3, ‖numberHalfMap.compLpL 2 volume (inverseFrameLocalizedElectronNumberGraph b L U y)‖^2 -
      ∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume
        (inverseFrameLocalizedElectronNumberGraph b L U y)‖^2 := by
  have he (y : Spatial.EuclideanSpace3) := inverseFrameLocalizedElectronNumberGraph_embedding b L U y
  have hcut (y : Spatial.EuclideanSpace3) : (cutoff Spatial.Bosons.Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume (inverseFrameLocalizedElectronNumberGraph b L U y)) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume (inverseFrameLocalizedElectronNumberGraph b L U y) := by
    rw [he]
    exact inverseFrameLocalizedElectronState_cutoff b L N _ hU y
  have h := (localizedFiniteCoherentElectronNumberSection_joint_resolution b L α hL hα N U).2
  rw [h]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y =>
    (finiteModeElectronComplementNumberEnergy_eq_finite b N _ (hcut y)).symm)

/-- Actual retained number on electron L², in the finite coefficients used
by the Gaussian radial identity. This supplies the exact ordering correction. -/
theorem finiteModeElectronSelectedNumberEnergy_eq_finite
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Spatial.Bosons.Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) :
    (∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U‖^2) =
      ∑ p ∈ finiteModeHardOccupations d N, ((∑ j, p j : ℕ):ℝ) *
        ‖(finiteModeElectronCoefficientCLM b p).compLpL 2 volume
          ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)‖^2 := by
  let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  have hcut := (cutoff Spatial.Bosons.Sector N).coeFn_compLpL Y
  change (cutoff Spatial.Bosons.Sector N).compLpL 2 volume Y =ᵐ[volume] (fun x => cutoff Spatial.Bosons.Sector N (Y x)) at hcut
  rw [hU] at hcut
  have hA : ∀ᵐ x ∂volume, ∀ j : Fin d,
      (ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U x =
        ordinaryAnnihilationHalfMap (b (Sum.inl j)) (U x) :=
    ae_all_iff.mpr (fun j => (ordinaryAnnihilationHalfMap (b (Sum.inl j))).coeFn_compLpL U)
  have hC : ∀ᵐ x ∂volume, ∀ p : Fin d → ℕ,
      (finiteModeElectronCoefficientCLM b p).compLpL 2 volume Y x = finiteModeFockFactorization b (Y x) p :=
    ae_all_iff.mpr (fun p => (finiteModeElectronCoefficientCLM b p).coeFn_compLpL Y)
  have hiA (j : Fin d) : Integrable (fun x : Spatial.EuclideanSpace3 =>
      ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
  have hiC (p : Fin d → ℕ) : Integrable (fun x : Spatial.EuclideanSpace3 =>
      ((∑ j, p j : ℕ):ℝ) * ‖(finiteModeElectronCoefficientCLM b p).compLpL 2 volume Y x‖^2) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)).const_mul _
  have he : (fun x : Spatial.EuclideanSpace3 => ∑ j : Fin d,
      ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U x‖^2) =ᵐ[volume]
    (fun x => ∑ p ∈ finiteModeHardOccupations d N, ((∑ j, p j : ℕ):ℝ) *
      ‖(finiteModeElectronCoefficientCLM b p).compLpL 2 volume Y x‖^2) := by
    filter_upwards [hcut,(numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U,hA,hC] with x hs hu ha hc
    change Y x = numberDomainEmbedding (1/2) (by norm_num) (U x) at hu
    rw [hu] at hs
    have hphysical : cutoff Spatial.Bosons.Sector N (numberDomainEmbedding (1/2) (by norm_num) (U x)) =
        numberDomainEmbedding (1/2) (by norm_num) (U x) := hs.symm
    simp_rw [ha,hc,hu]
    exact finiteModeSelectedNumberEnergy_eq_finite b N (U x) hphysical
  have hint := integral_congr_ae he
  rw [integral_finsetSum _ (fun j _ => hiA j),integral_finsetSum _ (fun p _ => hiC p)] at hint
  simp_rw [integral_const_mul] at hint
  simpa only [← l2_norm_sq (𝕜 := ℂ)] using hint

end Spatial.Analysis

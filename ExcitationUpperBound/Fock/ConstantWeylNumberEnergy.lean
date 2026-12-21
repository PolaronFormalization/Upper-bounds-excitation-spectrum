import ExcitationUpperBound.Fock.ConstantWeylFormDomains
import ExcitationUpperBound.Analysis.Coherent.CoherentBudgetNumberEnergy

/-! Exact original number-form energy for a constant fiber Weyl map. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons

theorem electronNumberGraph_weyl_embedding (f : Spatial.Bosons.OneBoson)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
      ((weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume U) =
    fiberWeylUnitary (fun _ => f) stronglyMeasurable_const
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) := by
  apply Lp.ext
  filter_upwards [(numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL
      ((weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume U),
    (weylWeightedMap (1/2) (by norm_num) (by norm_num) f).coeFn_compLpL U,
    fiberWeylUnitary_ae (fun _ => f) stronglyMeasurable_const
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U),
    (numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U] with x hi hw hf hu
  rw [hi,hw,hf,hu]
  exact weylWeightedInput_embedding (1/2) (by norm_num) (by norm_num) f (U x)

theorem electronNumberGraph_weyl_energy (f : Spatial.Bosons.OneBoson)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖numberHalfMap.compLpL 2 volume
      ((weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume U)‖^2 =
    ‖numberHalfMap.compLpL 2 volume U‖^2 +
      2*(⟪(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U,
        (ordinaryAnnihilationHalfMap f).compLpL 2 volume U⟫_ℂ).re +
      ‖f‖^2*‖(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U‖^2 := by
  let i := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  let a := (ordinaryAnnihilationHalfMap f).compLpL 2 volume U
  let n := numberHalfMap.compLpL 2 volume U
  let w := numberHalfMap.compLpL 2 volume
    ((weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume U)
  have he : (fun x : Spatial.EuclideanSpace3 => ‖w x‖^2) =ᵐ[volume]
      (fun x => ‖n x‖^2 + 2*(⟪i x,a x⟫_ℂ).re + ‖f‖^2*‖i x‖^2) := by
    filter_upwards [numberHalfMap.coeFn_compLpL
        ((weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume U),
      (weylWeightedMap (1/2) (by norm_num) (by norm_num) f).coeFn_compLpL U,
      numberHalfMap.coeFn_compLpL U,
      (numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U,
      (ordinaryAnnihilationHalfMap f).coeFn_compLpL U] with x hw hv hn hi ha
    change ‖w x‖^2 = _
    change ‖(numberHalfMap.compLpL 2 volume
      ((weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume U)) x‖^2 = _
    simp only [hw,hv]
    simpa only [←hn,←hi,←ha] using weylWeightedMap_numberHalf_energy f (U x)
  have hn : Integrable (fun x => ‖n x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp n).aestronglyMeasurable).mp (Lp.memLp n)
  have hi : Integrable (fun x => ‖i x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp i).aestronglyMeasurable).mp (Lp.memLp i)
  have ha := (L2.integrable_inner (𝕜 := ℂ) i a).re
  have hr : (∫ x, (⟪i x,a x⟫_ℂ).re) = (⟪i,a⟫_ℂ).re := by
    exact integral_re (L2.integrable_inner (𝕜 := ℂ) i a)
  change ‖w‖^2 = ‖n‖^2 + 2*(⟪i,a⟫_ℂ).re + ‖f‖^2*‖i‖^2
  calc
    ‖w‖^2 = ∫ x, (‖n x‖^2 + 2*(⟪i x,a x⟫_ℂ).re) + ‖f‖^2*‖i x‖^2 :=
      (l2_norm_sq (𝕜 := ℂ) w).trans (integral_congr_ae he)
    _ = (∫ x, ‖n x‖^2 + 2*(⟪i x,a x⟫_ℂ).re) +
        ∫ x, ‖f‖^2*‖i x‖^2 := integral_add (hn.add (ha.const_mul 2)) (hi.const_mul _)
    _ = ((∫ x, ‖n x‖^2) + ∫ x, 2*(⟪i x,a x⟫_ℂ).re) +
        ∫ x, ‖f‖^2*‖i x‖^2 := congrArg (fun r : ℝ => r + ∫ x, ‖f‖^2*‖i x‖^2)
          (integral_add hn (ha.const_mul 2))
    _ = _ := by
      rw [integral_const_mul,integral_const_mul,hr,
        ←l2_norm_sq (𝕜 := ℂ),←l2_norm_sq (𝕜 := ℂ)]

/-- Identify the full-space graph formula with the original physical Nhalf,
for any original-domain representative of the actual Weyl-transformed state. -/
theorem fiberWeyl_const_physicalNumber_energy (f : Spatial.Bosons.OneBoson)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (u v : (Spatial.Bosons.physicalNumberPower (1/2)).domain)
    (hu : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U = u.val)
    (hv : v.val = fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u.val) :
    ‖Spatial.Bosons.physicalNumberPower (1/2) v‖^2 = ‖Spatial.Bosons.physicalNumberPower (1/2) u‖^2 +
      2*(⟪u.val,(ordinaryAnnihilationHalfMap f).compLpL 2 volume U⟫_ℂ).re +
      ‖f‖^2*‖u.val‖^2 := by
  have hw : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
      ((weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume U) = v.val := by
    rw [electronNumberGraph_weyl_embedding,hu,hv]
  have h := electronNumberGraph_weyl_energy f U
  rw [electronNumberGraph_numberHalf_physical _ v hw,
    electronNumberGraph_numberHalf_physical U u hu,hu] at h
  exact h

end Spatial.Analysis

import StrongCoupling.Spatial.Energy.PhysicalVariationalInputs

/-! Exact min--max invariance under isometric form-domain equivalences.
Transporting the trial unit-energy sets also covers empty trial families. -/
noncomputable section
open Set Metric
namespace SpatialVariational
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private lemma isometric_trial_unitEnergySet
    (q : Spatial.Operators.AlgebraicForm E) (r : Spatial.Operators.AlgebraicForm F)
    (e : E ≃ₗᵢ[ℂ] F) (he : ∀ u, energy r (e u) = energy q u)
    {n : ℕ} (V : Submodule ℂ E) (hV : V ∈ trialSubspaces (E := E) n) :
    ∃ W : Submodule ℂ F, W ∈ trialSubspaces (E := F) n ∧ unitEnergySet r W = unitEnergySet q V := by
  letI : FiniteDimensional ℂ V := hV.1
  let T : V →ₗ[ℂ] F := e.toLinearMap.comp V.subtype
  have hT : Function.Injective T := e.injective.comp Subtype.val_injective
  let W := T.range
  have hW : W ∈ trialSubspaces (E := F) n :=
    ⟨inferInstance,(LinearMap.finrank_range_of_inj hT).trans hV.2⟩
  refine ⟨W,hW,?_⟩
  ext a
  constructor
  · rintro ⟨w,hw,ha⟩
    have hwn : ‖w‖ = 1 := by simpa only [mem_sphere_iff_norm,sub_zero] using hw
    obtain ⟨u,hu⟩ := w.property
    have hu' : e (u : E) = w.val := hu
    have hun : ‖u‖ = 1 := by
      calc
        ‖u‖ = ‖e (u : E)‖ := (e.norm_map _).symm
        _ = ‖w‖ := congrArg norm hu'
        _ = 1 := hwn
    refine ⟨u,by simpa only [mem_sphere_iff_norm,sub_zero] using hun,?_⟩
    have h := he (u : E)
    rw [hu'] at h
    exact h.symm.trans ha
  · rintro ⟨u,hu,ha⟩
    let w : W := ⟨e (u : E),⟨u,rfl⟩⟩
    have hun : ‖u‖ = 1 := by simpa only [mem_sphere_iff_norm,sub_zero] using hu
    have hwn : ‖w‖ = 1 := (e.norm_map (u : E)).trans hun
    exact ⟨w,by simpa only [mem_sphere_iff_norm,sub_zero] using hwn,(he (u : E)).trans ha⟩

/-- Isometric transport preserves every algebraic-form min--max value on the
original ambient-norm domains; no continuity or closedness is assumed. -/
theorem minmaxValue_eq_of_linearIsometryEquiv
    (q : Spatial.Operators.AlgebraicForm E) (r : Spatial.Operators.AlgebraicForm F)
    (e : E ≃ₗᵢ[ℂ] F) (he : ∀ u, energy r (e u) = energy q u) (n : ℕ) :
    minmaxValue r n = minmaxValue q n := by
  have hei (v : F) : energy q (e.symm v) = energy r v := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using (he (e.symm v)).symm
  unfold minmaxValue
  apply congrArg sInf
  ext a
  constructor
  · rintro ⟨W,hW,ha⟩
    obtain ⟨V,hV,hunit⟩ := isometric_trial_unitEnergySet r q e.symm hei W hW
    refine ⟨V,hV,?_⟩
    change sSup (unitEnergySet q V) = a
    rw [hunit]
    exact ha
  · rintro ⟨V,hV,ha⟩
    obtain ⟨W,hW,hunit⟩ := isometric_trial_unitEnergySet q r e he V hV
    refine ⟨W,hW,?_⟩
    change sSup (unitEnergySet r W) = a
    rw [hunit]
    exact ha

end SpatialVariational

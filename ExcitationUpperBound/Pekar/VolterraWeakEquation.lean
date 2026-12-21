import ExcitationUpperBound.Pekar.VolterraClassicalEquation

/-! Genuine weak elliptic equations for the normalized radial profiles.
Their sources are constructed as bounded multipliers of actual L² classes. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

/-- The bounded-potential premise of the Volterra cross-testing proof is
verified for the actual normalized minimizer, not assumed as a packet. -/
theorem exists_pekarVolterra_weak_solution (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) :
    ∃ p f : Spatial.OnePhonon,
      p =ᵐ[volume] (fun x => (pekarVolterraProfile u ‖x‖ : ℂ)) ∧
      f =ᵐ[volume] (fun x =>
        (((2 - radialVolterraPotential (pekarVolterraProfile u) ‖x‖) *
          pekarVolterraProfile u ‖x‖ : ℝ) : ℂ)) ∧
      WeakLaplacianEquation 1 p f := by
  let M : ℝ := pekarVolterraScale u ^ 2 * pekarRadialPotentialProfile u 0
  have hV0 : 0 < pekarRadialPotentialProfile u 0 :=
    pekarCoulombPotential_re_pos (SobolevRealWeakSpace.toComplex u) hmass _
  have hM : 0 ≤ M := mul_nonneg (sq_nonneg _) hV0.le
  have hW (r : ℝ) (hr : 0 ≤ r) :
      0 ≤ radialVolterraPotential (pekarVolterraProfile u) r ∧
      radialVolterraPotential (pekarVolterraProfile u) r ≤ M := by
    refine ⟨radialVolterraPotential_nonneg _ hr, ?_⟩
    rw [pekarVolterraProfile_potential u hmass henergy hpos hr]
    have hV : 0 ≤ pekarRadialPotentialProfile u (pekarVolterraScale u * r) :=
      (pekarCoulombPotential_re_pos (SobolevRealWeakSpace.toComplex u) hmass _).le
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hV) (sq_nonneg _)
  let c : Spatial.EuclideanSpace3 → ℂ := fun x =>
    ((2 - radialVolterraPotential (pekarVolterraProfile u) ‖x‖ : ℝ) : ℂ)
  have hc : Measurable c :=
    Complex.ofRealCLM.continuous.measurable.comp
      (measurable_const.sub (pekarVolterraPotential_norm_continuous u hmass henergy).measurable)
  have hb : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖c x‖ ≤ 2 + M := by
    apply Eventually.of_forall
    intro x
    have hx := hW ‖x‖ (norm_nonneg x)
    change ‖((2 - radialVolterraPotential (pekarVolterraProfile u) ‖x‖ : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith
  let hp := pekarVolterraRepresentative_memLp_two u hmass henergy hpos
  let p : Spatial.OnePhonon := hp.toLp (pekarVolterraRepresentative u)
  let f : Spatial.OnePhonon := boundedMultiplier c hc hb p
  have hpraw : p =ᵐ[volume] pekarVolterraRepresentative u := hp.coeFn_toLp
  have hfraw : f =ᵐ[volume] (fun x => c x * pekarVolterraRepresentative u x) := by
    filter_upwards [(boundedMultiplier_ae c hc hb p).symm, hpraw] with x hx hy
    change f x = c x * p x at hx
    rw [hx, hy]
  have hw : WeakLaplacianEquation 1 p f :=
    weakLaplacianEquation_of_classical 1 p f (pekarVolterraRepresentative u)
      (fun x => c x * pekarVolterraRepresentative u x)
      (pekarVolterraRepresentative_contDiff u hmass henergy) hpraw hfraw
      (fun x => by
        simpa only [Complex.ofReal_one, one_mul, c] using
          pekarVolterraRepresentative_classical_equation u hmass henergy hpos x)
  refine ⟨p, f, ?_, ?_, hw⟩
  · exact hpraw.trans (Eventually.of_forall (pekarVolterraRepresentative_radial u hmass henergy hpos))
  · filter_upwards [hfraw] with x hx
    rw [hx, pekarVolterraRepresentative_radial u hmass henergy hpos]
    change ((2 - radialVolterraPotential (pekarVolterraProfile u) ‖x‖ : ℝ) : ℂ) *
      (pekarVolterraProfile u ‖x‖ : ℂ) = _
    exact (Complex.ofReal_mul _ _).symm

end Spatial.Analysis

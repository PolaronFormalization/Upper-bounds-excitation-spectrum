import ExcitationUpperBound.Pekar.Hessian.HessianWeightedPairing
import ExcitationUpperBound.Pekar.Electron.ReducedElectronRiesz

/-! The actual reduced-electron response and its domination by the spatial
Fourier factor. The coercivity constant is supplied by the proved gap. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3

variable (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))

/-- The source response RQ(-2ψ I₁η), with values in the original H¹ graph. -/
def hessianElectronResponse (ψ : E → ℂ) (h3 : MemLp ψ 3 (volume : Measure E)) :
    Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1 :=
  (pekarReducedInverseH1 u hmass henergy r hr hpos hu).comp
    ((-2 : ℂ) • hessianRieszProduct ψ h3)

lemma hessianElectronResponse_mem (ψ : E → ℂ)
    (h3 : MemLp ψ 3 (volume : Measure E)) (η : Spatial.OnePhonon) :
    hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 η ∈
      pekarElectronOrthogonal u :=
  pekarReducedInverseH1_mem u hmass henergy r hr hpos hu _

/-- The defining Riesz equation gives a genuine energy estimate against B. -/
lemma hessianElectronResponse_energy_le (ψ : E → ℂ)
    (h3 : MemLp ψ 3 (volume : Measure E)) (η : Spatial.OnePhonon) :
    pekarElectronForm u (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 η) ≤
      2 * ‖hessianSpatialFactor ψ h3 η‖ *
        ‖hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 η‖ := by
  let t := hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 η
  have ht : t ∈ pekarElectronOrthogonal u :=
    hessianElectronResponse_mem u hmass henergy r hr hpos hu ψ h3 η
  have he := pekarReducedInverseH1_spec u hmass henergy r hr hpos hu
    ((-2 : ℂ) • hessianRieszProduct ψ h3 η) t ht
  change pekarElectronSesq u hmass henergy t t =
    ⟪t.val (SobolevMultiIndex.zero 1), (-2 : ℂ) • hessianRieszProduct ψ h3 η⟫_ℂ at he
  rw [pekarElectronSesq_self] at he
  have hn := congrArg norm he
  rw [Complex.norm_real, Real.norm_of_nonneg (pekarElectronForm_nonneg u hmass henergy t),
    inner_smul_right, norm_mul] at hn
  have htwo : ‖(-2 : ℂ)‖ = 2 := by norm_num
  rw [htwo, norm_inner_symm] at hn
  have hb := norm_hessianRieszProduct_inner_le ψ h3 η t
  change pekarElectronForm u t ≤ _
  rw [hn]
  nlinarith

/-- Any proved H¹ coercivity constant gives the exact source factor 4/c. -/
theorem hessianElectronResponse_energy_domination (ψ : E → ℂ)
    (h3 : MemLp ψ 3 (volume : Measure E)) (c : ℝ) (hc : 0 < c)
    (hco : ∀ h : SobolevWeakSpace 1, h ∈ pekarElectronOrthogonal u →
      c * ‖h‖ ^ 2 ≤ pekarElectronForm u h) (η : Spatial.OnePhonon) :
    pekarElectronForm u (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 η) ≤
      (4 / c) * ‖hessianSpatialFactor ψ h3 η‖ ^ 2 := by
  let t := hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 η
  let a := pekarElectronForm u t
  let b := ‖hessianSpatialFactor ψ h3 η‖
  have ha : 0 ≤ a := pekarElectronForm_nonneg u hmass henergy t
  have hb : 0 ≤ b := norm_nonneg _
  have he : a ≤ 2 * b * ‖t‖ :=
    hessianElectronResponse_energy_le u hmass henergy r hr hpos hu ψ h3 η
  have ht := hco t (hessianElectronResponse_mem u hmass henergy r hr hpos hu ψ h3 η)
  have hs : a ^ 2 ≤ (2 * b * ‖t‖) ^ 2 :=
    (sq_le_sq₀ ha (by positivity)).2 he
  have hs' := mul_le_mul_of_nonneg_left hs hc.le
  have ht' := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4 * b ^ 2)
  have hca : c * a ≤ 4 * b ^ 2 := by
    by_cases hz : a = 0
    · rw [hz, mul_zero]; positivity
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
      by_contra h
      have hp : 0 < a * (c * a - 4 * b ^ 2) :=
        mul_pos hap (by linarith)
      nlinarith [hs', ht']
  change a ≤ (4 / c) * b ^ 2
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hc).2 (by nlinarith [hca])

/-- Such a constant exists by the verified electron ground-state gap. -/
theorem exists_hessianElectronResponse_energy_domination :
    ∃ c : ℝ, 0 < c ∧ ∀ (ψ : E → ℂ) (h3 : MemLp ψ 3 (volume : Measure E))
      (η : Spatial.OnePhonon),
      pekarElectronForm u (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 η) ≤
        (4 / c) * ‖hessianSpatialFactor ψ h3 η‖ ^ 2 := by
  obtain ⟨c, C, hc, hC, hh⟩ :=
    exists_pekarElectronForm_h1_equivalence u hmass henergy r hr hpos hu
  refine ⟨c, hc, ?_⟩
  intro ψ h3 η
  exact hessianElectronResponse_energy_domination u hmass henergy r hr hpos hu ψ h3 c hc
    (fun h hhmem => (hh h ((mem_pekarElectronOrthogonal u h).mp hhmem)).1) η

end Spatial.Analysis

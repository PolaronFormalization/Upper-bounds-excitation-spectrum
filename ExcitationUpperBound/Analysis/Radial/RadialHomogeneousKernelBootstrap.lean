import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelWeakRegularity
import ExcitationUpperBound.Pekar.HighOrderDensityIdentification
import ExcitationUpperBound.Analysis.FiniteSobolevMultiplication
import ExcitationUpperBound.Analysis.Potential.CoulombDerivativeBounds
import ExcitationUpperBound.Analysis.WeakEllipticRegularity

/-! Actual higher-order elliptic gain for real weak L₊ null vectors. The
nonlocal source is placed in the original H^m graph using Q's constructed
all-order graph, actual product algebra and finite Coulomb multipliers. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace Spatial.Analysis

private lemma coulomb_product_order {m : ℕ} (ρ : SobolevWeakSpace m)
    (d : Spatial.EuclideanSpace3 → ℂ)
    (hd : ρ.val (SobolevMultiIndex.zero m) =ᵐ[volume] d)
    (hd₁ : MemLp d 1 volume) (hd₃ : MemLp d 3 volume)
    (v : SobolevWeakSpace m) :
    ∃ w : SobolevWeakSpace m, w.val (SobolevMultiIndex.zero m) =ᵐ[volume]
      (fun x => coulombPotential d x * v.val (SobolevMultiIndex.zero m) x) := by
  have h₁ : Integrable (ρ.val (SobolevMultiIndex.zero m)) volume :=
    (memLp_one_iff_integrable.mp hd₁).congr hd.symm
  have h₃ : MemLp (ρ.val (SobolevMultiIndex.zero m)) 3 volume :=
    (memLp_congr_ae hd.symm).mp hd₃
  have hb := coulombPotential_contDiff_of_sobolev ρ h₁ h₃
  obtain ⟨B, hB, hbound⟩ := exists_coulombPotential_derivative_bound m
  let C : SobolevMultiIndex m → ℝ := fun _ => B *
    ((∫ x, ‖ρ.val (SobolevMultiIndex.zero m) x‖) + ‖ρ‖)
  have hC : ∀ γ : SobolevMultiIndex m, ∀ᵐ x ∂volume,
      ‖sobolevCoefficientDerivative γ (coulombPotential (ρ.val (SobolevMultiIndex.zero m))) x‖ ≤ C γ :=
    fun γ => Eventually.of_forall (hbound ρ h₁ h₃ γ)
  let w := finiteSobolevMultiplication (coulombPotential (ρ.val (SobolevMultiIndex.zero m))) hb C hC v
  have heq (x : Spatial.EuclideanSpace3) :
      coulombPotential (ρ.val (SobolevMultiIndex.zero m)) x = coulombPotential d x := by
    unfold coulombPotential
    exact integral_congr_ae (hd.mono (fun y hy => congrArg (fun z : ℂ => (‖x - y‖⁻¹ : ℂ) * z) hy))
  refine ⟨w, ?_⟩
  filter_upwards [finiteSobolevMultiplication_zeroth_ae
    (coulombPotential (ρ.val (SobolevMultiIndex.zero m))) hb C hC v] with x hx
  change w.val (SobolevMultiIndex.zero m) x = _
  rw [hx, heq]

private lemma unit_real_ae : ∀ᵐ x ∂volume,
    (pekarUnitChoquard.val (SobolevMultiIndex.zero 1) x).im = 0 := by
  filter_upwards [pekarUnitChoquard_zeroth_ae] with x hx
  rw [hx]
  exact pekarUnitChoquardRepresentative_im x

private lemma unit_cross_ae (h : SobolevWeakSpace 1)
    (hr : ∀ᵐ x ∂volume, (h.val (SobolevMultiIndex.zero 1) x).im = 0) :
    (fun x => (sobolevCrossDensity pekarUnitChoquard h x : ℂ)) =ᵐ[volume]
      (fun x => pekarUnitChoquardRepresentative x * h.val (SobolevMultiIndex.zero 1) x) := by
  filter_upwards [pekarUnitChoquard_zeroth_ae, hr] with x hx hy
  change ((star (pekarUnitChoquard.val (SobolevMultiIndex.zero 1) x) *
    h.val (SobolevMultiIndex.zero 1) x).re : ℂ) = _
  rw [hx, pekarUnitChoquardRepresentative_radial_profile]
  have hs : star (pekarUnitChoquardRadialProfile ‖x‖ : ℂ) =
      (pekarUnitChoquardRadialProfile ‖x‖ : ℂ) := by simp only [Complex.star_def, Complex.conj_ofReal]
  rw [hs]
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  · simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, hy, zero_mul, mul_zero, add_zero]

private lemma unit_density_coulomb_eq (x : Spatial.EuclideanSpace3) :
    coulombPotential (fun y => (sobolevCoulombDensity pekarUnitChoquard y : ℂ)) x =
      pekarUnitChoquardPotential x := by
  unfold pekarUnitChoquardPotential coulombPotential
  apply integral_congr_ae
  filter_upwards [pekarUnitChoquard_zeroth_ae] with y hy
  change (‖x - y‖⁻¹ : ℂ) * ((‖pekarUnitChoquard.val (SobolevMultiIndex.zero 1) y‖ ^ 2 : ℝ) : ℂ) = _
  rw [hy]
  simp only [Complex.ofReal_pow]

/-- Both actual local/nonlocal source terms belong to the original H^m,
with the exact same L² class as the already constructed linearized source. -/
theorem exists_unitLinearizedSource_order {m : ℕ} (hm : 2 ≤ m)
    (h : SobolevWeakSpace 1)
    (hr : ∀ᵐ x ∂volume, (h.val (SobolevMultiIndex.zero 1) x).im = 0)
    (v : SobolevWeakSpace m)
    (hv : v.val (SobolevMultiIndex.zero m) = h.val (SobolevMultiIndex.zero 1)) :
    ∃ f : SobolevWeakSpace m, f.val (SobolevMultiIndex.zero m) = pekarUnitLinearizedSource h := by
  let q := pekarUnitChoquardOrder m
  let ρQ := sobolevProduct hm q q
  have hρQ : ρQ.val (SobolevMultiIndex.zero m) =ᵐ[volume]
      (fun x => (sobolevCoulombDensity pekarUnitChoquard x : ℂ)) :=
    sobolevProduct_square_eq_coulombDensity hm pekarUnitChoquard q (pekarUnitChoquardOrder_zero m) unit_real_ae
  obtain ⟨A, hA⟩ := coulomb_product_order ρQ _ hρQ
    (sobolevCoulombDensity_memLp_one pekarUnitChoquard).ofReal
    (sobolevCoulombDensity_memLp_three pekarUnitChoquard).ofReal v
  let ρh := sobolevProduct hm q v
  have hprod : ρh.val (SobolevMultiIndex.zero m) =ᵐ[volume]
      (fun x => pekarUnitChoquardRepresentative x * h.val (SobolevMultiIndex.zero 1) x) := by
    filter_upwards [sobolevProduct_zeroth_ae hm q v, pekarUnitChoquardOrder_zeroth_ae m] with x hx hy
    rw [hv] at hx
    rw [hx, hy]
  have hρh : ρh.val (SobolevMultiIndex.zero m) =ᵐ[volume]
      (fun x => (sobolevCrossDensity pekarUnitChoquard h x : ℂ)) :=
    hprod.trans (unit_cross_ae h hr).symm
  obtain ⟨B, hB⟩ := coulomb_product_order ρh _ hρh
    (sobolevCrossDensity_memLp_one pekarUnitChoquard h).ofReal
    (sobolevCrossDensity_memLp_three pekarUnitChoquard h).ofReal q
  let f : SobolevWeakSpace m := A + (2 : ℂ) • B
  refine ⟨f, ?_⟩
  have he : f.val (SobolevMultiIndex.zero m) = A.val (SobolevMultiIndex.zero m) +
      (2 : ℂ) • B.val (SobolevMultiIndex.zero m) := rfl
  rw [he]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (A.val (SobolevMultiIndex.zero m)) ((2 : ℂ) • B.val (SobolevMultiIndex.zero m)),
    Lp.coeFn_smul (2 : ℂ) (B.val (SobolevMultiIndex.zero m)), hA, hB,
    pekarUnitChoquardOrder_zeroth_ae m, pekarUnitLinearizedSource_ae h] with x ha hs hax hbx hqx hfx
  rw [ha]
  simp only [Pi.add_apply]
  rw [hs]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hax, hbx, hfx, hv, hqx, unit_density_coulomb_eq]
  rfl

/-- Derived elliptic gain for a genuine real weak L₊ null vector. -/
theorem unitLinearized_bootstrap_step {m : ℕ} (hm : 2 ≤ m)
    (h : SobolevWeakSpace 1)
    (hr : ∀ᵐ x ∂volume, (h.val (SobolevMultiIndex.zero 1) x).im = 0)
    (v : SobolevWeakSpace m)
    (hv : v.val (SobolevMultiIndex.zero m) = h.val (SobolevMultiIndex.zero 1))
    (hw : WeakLaplacianEquation 1 (h.val (SobolevMultiIndex.zero 1)) (pekarUnitLinearizedSource h)) :
    ∃ w : SobolevWeakSpace (m + 2),
      w.val (SobolevMultiIndex.zero (m + 2)) = h.val (SobolevMultiIndex.zero 1) := by
  obtain ⟨f, hf⟩ := exists_unitLinearizedSource_order hm h hr v hv
  have hweak : WeakLaplacianEquation 1 (h.val (SobolevMultiIndex.zero 1)) (f.val (SobolevMultiIndex.zero m)) := by
    rw [hf]
    exact hw
  obtain ⟨w, hw, _⟩ := exists_sobolevWeakSpace_of_weakLaplacianEquation 1 (by norm_num)
    (h.val (SobolevMultiIndex.zero 1)) f hweak
  exact ⟨w, hw⟩

end Spatial.Analysis

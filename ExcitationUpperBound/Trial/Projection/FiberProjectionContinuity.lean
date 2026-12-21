import ExcitationUpperBound.Trial.Projection.FiberProjection
import StrongCoupling.Spatial.Fourier.PhononMomentum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Continuity and translation covariance of the fiber trial projection

The physical projection is a contraction from Bochner L¹ to Fock space.
Its covariance moves translations onto the electron variable. This allows
electron derivatives to establish field-momentum regularity without
assuming momentum regularity of the pointwise Fock-valued function.
-/

noncomputable section

namespace Spatial

open MeasureTheory Bosons Filter
open scoped Topology InnerProductSpace

variable {J : Type*}

/-- Bochner L¹ electron wave functions with values in the original Fock space. -/
abbrev IntegrableElectronPhononSpace :=
  Lp Spatial.Bosons.BosonicFockSpace 1 (volume : Measure Spatial.EuclideanSpace3)

private def fiberTrialProjectionL1Linear (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) :
    IntegrableElectronPhononSpace →ₗ[ℂ] Spatial.Bosons.BosonicFockSpace where
  toFun F := fiberTrialProjection b P g F
  map_add' F G := by
    rw [fiberTrialProjection_congr b P g (Lp.coeFn_add F G)]
    exact fiberTrialProjection_add b P g (L1.integrable_coeFn F) (L1.integrable_coeFn G)
  map_smul' c F := by
    rw [fiberTrialProjection_congr b P g (Lp.coeFn_smul c F)]
    exact fiberTrialProjection_smul b P g c F

/-- The actual physical integral as a bounded map on the existing Bochner L¹ space. -/
def fiberTrialProjectionL1 (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) :
    IntegrableElectronPhononSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  (fiberTrialProjectionL1Linear b P g).mkContinuous 1 (fun F => by
    change ‖fiberTrialProjection b P g F‖ ≤ 1 * ‖F‖
    rw [one_mul, L1.norm_eq_integral_norm]
    exact fiberTrialProjection_norm_le b P g F)

@[simp] theorem fiberTrialProjectionL1_apply (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (F : IntegrableElectronPhononSpace) :
    fiberTrialProjectionL1 b P g F = fiberTrialProjection b P g F := rfl

theorem fiberTrialProjectionL1_norm_le (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) :
    ‖fiberTrialProjectionL1 b P g‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro F
  rw [one_mul, L1.norm_eq_integral_norm]
  exact fiberTrialProjection_norm_le b P g F

/-- Positive translation of the electron variable, `F(x+y)`. -/
def electronTranslationL1 (y : Spatial.EuclideanSpace3) :
    IntegrableElectronPhononSpace →ₗᵢ[ℂ] IntegrableElectronPhononSpace :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + y) (measurePreserving_add_right volume y)

theorem electronTranslationL1_ae (y : Spatial.EuclideanSpace3)
    (F : IntegrableElectronPhononSpace) :
    electronTranslationL1 y F =ᵐ[volume] fun x => F (x + y) :=
  Lp.coeFn_compMeasurePreserving F (measurePreserving_add_right volume y)

@[simp] theorem electronTranslationL1_zero (F : IntegrableElectronPhononSpace) :
    electronTranslationL1 0 F = F := by
  apply Lp.ext
  simpa only [add_zero] using electronTranslationL1_ae 0 F

/-- Translation covariance of the literal Bochner integral. -/
theorem fiberTrialProjection_translation
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    {F : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace} (hF : Integrable F) :
    fiberTranslation b P (-y) (fiberTrialProjection b P g F) =
      fiberTrialProjection b P g (fun x => F (x + y)) := by
  rw [fiberTrialProjection, ← (fiberTranslation b P (-y)).integral_comp_comm
    (fiberTrialIntegrand_integrable b P g hF)]
  simp_rw [fiberTrialIntegrand, fiberTranslation_add]
  have hs := integral_add_right_eq_self (μ := volume)
    (fun x : Spatial.EuclideanSpace3 => fiberTranslation b P (-y + x) (Spatial.Bosons.weylUnitary g (F x))) y
  rw [← hs]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    have he : -y + (x + y) = x := by abel
    dsimp only [fiberTrialIntegrand]
    rw [he])

theorem fiberTrialProjectionL1_translation
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F : IntegrableElectronPhononSpace) :
    fiberTranslation b P (-y) (fiberTrialProjectionL1 b P g F) =
      fiberTrialProjectionL1 b P g (electronTranslationL1 y F) := by
  rw [fiberTrialProjectionL1_apply, fiberTrialProjectionL1_apply,
    fiberTrialProjection_congr b P g (electronTranslationL1_ae y F)]
  exact fiberTrialProjection_translation b P y g (L1.integrable_coeFn F)

/-- The original field translation, with its exact external-momentum phase. -/
theorem fiberTrialProjectionL1_fockTranslation
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F : IntegrableElectronPhononSpace) :
    fockTranslation b y (fiberTrialProjectionL1 b P g F) =
      Complex.exp (-Complex.I * (⟪P, y⟫_ℝ : ℂ)) •
        fiberTrialProjectionL1 b P g (electronTranslationL1 y F) := by
  rw [← fiberTrialProjectionL1_translation, fiberTranslation_apply]
  simp only [neg_neg, inner_neg_right, Complex.ofReal_neg, mul_neg, smul_smul,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

set_option backward.isDefEq.respectTransparency.types false in
/-- A genuine L¹ electron derivative gives membership in the original
field-momentum domain. The output action is `P_j S F + i S(∂_j F)`. -/
theorem fiberTrialProjectionL1_momentum
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F D : IntegrableElectronPhononSpace) (j : Fin 3)
    (hD : HasDerivAt
      (fun t : ℝ => electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ)) F) D 0) :
    ∃ hmem : fiberTrialProjectionL1 b P g F ∈ (phononMomentum b j).domain,
      phononMomentum b j ⟨fiberTrialProjectionL1 b P g F, hmem⟩ =
        (P j : ℂ) • fiberTrialProjectionL1 b P g F +
          Complex.I • fiberTrialProjectionL1 b P g D := by
  let S := fiberTrialProjectionL1 b P g
  have hS := (S.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hD
  have hS' : HasDerivAt
      (fun t : ℝ => S (electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ)) F))
      (S D) 0 := hS
  have hp : HasDerivAt (fun t : ℝ =>
      Complex.exp (-Complex.I * ((P j * t : ℝ) : ℂ)))
      (-Complex.I * (P j : ℂ)) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul (P j)).ofReal_comp.const_mul
      (-Complex.I)).cexp
    simpa only [id_eq, mul_zero, Complex.ofReal_zero, zero_mul, mul_zero,
      Complex.exp_zero, mul_one, one_mul] using h
  have hv := hp.smul hS'
  have hphase (t : ℝ) :
      ⟪P, t • EuclideanSpace.single j (1 : ℝ)⟫_ℝ = P j * t := by
    simp only [inner_smul_right, EuclideanSpace.inner_single_right,
      starRingEnd_apply, star_trivial, one_mul]
    ring
  have hd : HasDerivAt
      (fun t : ℝ => fockTranslation b (t • EuclideanSpace.single j (1 : ℝ)) (S F))
      ((-Complex.I * (P j : ℂ)) • S F + S D) 0 := by
    convert! hv using 1
    · funext t
      rw [fiberTrialProjectionL1_fockTranslation, hphase]
      rfl
    · simp only [zero_smul, electronTranslationL1_zero, mul_zero,
        Complex.ofReal_zero, Complex.exp_zero, one_smul]
      exact add_comm _ _
  have hs := hd.tendsto_slope_zero
  have hs' : Tendsto (fun t : ℝ => phononTranslationSlope b j t (S F)) (𝓝[≠] 0)
      (𝓝 ((-Complex.I * (P j : ℂ)) • S F + S D)) := by
    have he (t : ℝ) (v : Spatial.Bosons.BosonicFockSpace) : t⁻¹ • v = (t : ℂ)⁻¹ • v := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      change ((t⁻¹ : ℝ) : ℂ) • v = (t : ℂ)⁻¹ • v
      rw [Complex.ofReal_inv]
    simpa only [phononTranslationSlope, zero_add, zero_smul, fockTranslation_zero,
      LinearIsometryEquiv.coe_refl, id_eq, he] using hs
  obtain ⟨hm, he⟩ := phononTranslationSlope_limit_eq b j (S F) _ hs'
  refine ⟨hm, ?_⟩
  have hi := congrArg (fun u : Spatial.Bosons.BosonicFockSpace => Complex.I • u) he
  have hc : Complex.I * (-Complex.I * (P j : ℂ)) = (P j : ℂ) := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  simpa only [smul_add, smul_smul, hc, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    using hi.symm

end Spatial

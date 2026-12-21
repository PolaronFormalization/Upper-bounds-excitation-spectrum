import ExcitationUpperBound.Trial.Translation.RelativeWeylTranslation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The physical fiber trial projection

The projection is the actual Bochner integral of a translated, coherently
displaced Fock-valued electron wave function. No pointwise field-momentum
regularity is imposed. Integrability, linearity, and the exact polarized
overlap are established before form-domain regularity is considered.
-/

noncomputable section

namespace Spatial

open MeasureTheory Bosons
open scoped InnerProductSpace

variable {J : Type*}

/-- The physical unitary `exp(i (P_f-P) · x)` on the original Fock space. -/
def fiberTranslation (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P x : Spatial.EuclideanSpace3) :
    Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  Complex.exp (-Complex.I * (⟪P, x⟫_ℝ : ℂ)) •
    (fockTranslation b (-x)).toContinuousLinearEquiv.toContinuousLinearMap

theorem fiberTranslation_apply (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P x : Spatial.EuclideanSpace3) (u : Spatial.Bosons.BosonicFockSpace) :
    fiberTranslation b P x u =
      Complex.exp (-Complex.I * (⟪P, x⟫_ℝ : ℂ)) • fockTranslation b (-x) u := rfl

@[simp] theorem fiberTranslation_norm (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P x : Spatial.EuclideanSpace3) (u : Spatial.Bosons.BosonicFockSpace) :
    ‖fiberTranslation b P x u‖ = ‖u‖ := by
  rw [fiberTranslation_apply, norm_smul, LinearIsometryEquiv.norm_map,
    Complex.norm_exp]
  simp

@[simp] theorem fiberTranslation_zero (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (u : Spatial.Bosons.BosonicFockSpace) :
    fiberTranslation b P 0 u = u := by
  simp [fiberTranslation_apply]

theorem fiberTranslation_add (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P x y : Spatial.EuclideanSpace3) (u : Spatial.Bosons.BosonicFockSpace) :
    fiberTranslation b P x (fiberTranslation b P y u) =
      fiberTranslation b P (x + y) u := by
  simp only [fiberTranslation_apply, map_smul, smul_smul, fockTranslation_add,
    neg_add_rev, add_comm (-y) (-x)]
  rw [← Complex.exp_add, inner_add_right, Complex.ofReal_add, mul_add]
  rw [add_comm (-Complex.I * (⟪P, y⟫_ℝ : ℂ))]

theorem fiberTranslation_inner (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P x : Spatial.EuclideanSpace3) (u v : Spatial.Bosons.BosonicFockSpace) :
    ⟪fiberTranslation b P x u, fiberTranslation b P x v⟫_ℂ = ⟪u, v⟫_ℂ := by
  exact LinearIsometry.inner_map_map
    ⟨(fiberTranslation b P x).toLinearMap, fiberTranslation_norm b P x⟩ u v

/-- Joint continuity follows from strong continuity and the uniform isometry
bound, rather than continuity in operator norm. -/
theorem fiberTranslation_continuous (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) :
    Continuous (fun xu : Spatial.EuclideanSpace3 × Spatial.Bosons.BosonicFockSpace =>
      fiberTranslation b P xu.1 xu.2) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1
  · intro x
    exact (LinearIsometry.isometry
      ⟨(fiberTranslation b P x).toLinearMap, fiberTranslation_norm b P x⟩).lipschitzWith
  · intro u
    change Continuous (fun x : Spatial.EuclideanSpace3 =>
      Complex.exp (-Complex.I * (⟪P, x⟫_ℝ : ℂ)) • fockTranslation b (-x) u)
    exact (by fun_prop : Continuous (fun x : Spatial.EuclideanSpace3 =>
      Complex.exp (-Complex.I * (⟪P, x⟫_ℝ : ℂ)))).smul
      ((fockTranslation_strong_continuous b u).comp continuous_neg)

/-- The integrand in the physical trial projection. -/
def fiberTrialIntegrand (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3)
    (g : Spatial.Bosons.OneBoson) (F : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace)
    (x : Spatial.EuclideanSpace3) : Spatial.Bosons.BosonicFockSpace :=
  fiberTranslation b P x (Spatial.Bosons.weylUnitary g (F x))

@[simp] theorem fiberTrialIntegrand_norm (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace) (x : Spatial.EuclideanSpace3) :
    ‖fiberTrialIntegrand b P g F x‖ = ‖F x‖ := by
  simp [fiberTrialIntegrand]

theorem fiberTrialIntegrand_integrable (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    {F : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace} (hF : Integrable F) :
    Integrable (fiberTrialIntegrand b P g F) := by
  have hi : AEStronglyMeasurable (fun x : Spatial.EuclideanSpace3 => x) volume :=
    continuous_id.aestronglyMeasurable
  have hw : AEStronglyMeasurable (fun x => Spatial.Bosons.weylUnitary g (F x)) volume :=
    (Spatial.Bosons.weylUnitary g).continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable
  have hm := (fiberTranslation_continuous b P).comp_aestronglyMeasurable (hi.prodMk hw)
  exact hF.norm.mono' hm (Filter.Eventually.of_forall (fun x => by
    rw [fiberTrialIntegrand_norm]))

/-- The actual Bochner fiber projection. Subsequent lemmas supply its
integrability and its original Hamiltonian form-domain membership. -/
def fiberTrialProjection (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3)
    (g : Spatial.Bosons.OneBoson) (F : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace) : Spatial.Bosons.BosonicFockSpace :=
  ∫ x, fiberTrialIntegrand b P g F x

theorem fiberTrialProjection_norm_le (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace) :
    ‖fiberTrialProjection b P g F‖ ≤ ∫ x, ‖F x‖ := by
  simpa only [fiberTrialProjection, fiberTrialIntegrand_norm] using
    norm_integral_le_integral_norm (fiberTrialIntegrand b P g F)

theorem fiberTrialProjection_congr (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    {F G : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace} (h : F =ᵐ[volume] G) :
    fiberTrialProjection b P g F = fiberTrialProjection b P g G := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [fiberTrialIntegrand, fiberTrialIntegrand, hx]

theorem fiberTrialProjection_add (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    {F G : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hF : Integrable F) (hG : Integrable G) :
    fiberTrialProjection b P g (F + G) =
      fiberTrialProjection b P g F + fiberTrialProjection b P g G := by
  simp only [fiberTrialProjection, fiberTrialIntegrand, Pi.add_apply, map_add]
  exact integral_add (fiberTrialIntegrand_integrable b P g hF)
    (fiberTrialIntegrand_integrable b P g hG)

theorem fiberTrialProjection_smul (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (c : ℂ)
    (F : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace) :
    fiberTrialProjection b P g (c • F) = c • fiberTrialProjection b P g F := by
  simp only [fiberTrialProjection, fiberTrialIntegrand, Pi.smul_apply, map_smul]
  exact integral_smul c _

/-- The relative translation after conjugation by the coherent displacement. -/
def relativeFiberTranslation (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) :
    Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  (Spatial.Bosons.weylUnitary g).symm.toContinuousLinearEquiv.toContinuousLinearMap |>.comp
    ((fiberTranslation b P y).comp
      (Spatial.Bosons.weylUnitary g).toContinuousLinearEquiv.toContinuousLinearMap)

theorem relativeFiberTranslation_apply (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3)
    (u : Spatial.Bosons.BosonicFockSpace) :
    relativeFiberTranslation b P g y u =
      (Spatial.Bosons.weylUnitary g).symm (fiberTranslation b P y (Spatial.Bosons.weylUnitary g u)) := rfl

@[simp] theorem relativeFiberTranslation_norm (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3)
    (u : Spatial.Bosons.BosonicFockSpace) :
    ‖relativeFiberTranslation b P g y u‖ = ‖u‖ := by
  simp [relativeFiberTranslation_apply]

/-- The exact pointwise identity used in the polarized overlap calculation. -/
theorem fiberTrialIntegrand_inner (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F G : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace) (x y : Spatial.EuclideanSpace3) :
    ⟪fiberTrialIntegrand b P g F x, fiberTrialIntegrand b P g G (x + y)⟫_ℂ =
      ⟪F x, relativeFiberTranslation b P g y (G (x + y))⟫_ℂ := by
  simp only [fiberTrialIntegrand, ← fiberTranslation_add, fiberTranslation_inner,
    relativeFiberTranslation_apply]
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (Spatial.Bosons.weylUnitary g).inner_map_map (F x)
      ((Spatial.Bosons.weylUnitary g).symm (fiberTranslation b P y (Spatial.Bosons.weylUnitary g (G (x + y)))))

end Spatial

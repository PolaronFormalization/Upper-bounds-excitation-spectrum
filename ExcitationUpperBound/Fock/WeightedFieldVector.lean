import ExcitationUpperBound.Fock.WeightedFieldSeries
import Mathlib.Analysis.Normed.Lp.lpHolder
noncomputable section
open scoped InnerProductSpace ENNReal
namespace Spatial.Bosons
variable {I : Type*}

private lemma weightedFieldCoordinate_norm_sq (b : HilbertBasis I ℂ Spatial.Bosons.OneBoson)
    (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (u : PhononNumberFormGraph) (i : I) :
    ‖((Real.sqrt (t i):ℝ):ℂ) • ordinaryFieldHalfMap (b i) u‖^2=
      t i*‖ordinaryFieldHalfMap (b i) u‖^2 := by
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (ht i)]

/-- Actual weighted ORIGINAL field columns on the whole original number
graph, in the existing Hilbert sum. Trace summability proves membership. -/
def weightedFieldVector (b : HilbertBasis I ℂ Spatial.Bosons.OneBoson) (t : I → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hs : Summable t) (u : PhononNumberFormGraph) :
    lp (fun _ : I => Spatial.Bosons.BosonicFockSpace) 2 :=
  ⟨fun i => ((Real.sqrt (t i):ℝ):ℂ) • ordinaryFieldHalfMap (b i) u,by
    apply (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,weightedFieldCoordinate_norm_sq b t ht u] using
      (weightedFieldEnergy_hasSum b t ht hs u).summable⟩

lemma weightedFieldVector_norm_sq (b : HilbertBasis I ℂ Spatial.Bosons.OneBoson) (t : I → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hs : Summable t) (u : PhononNumberFormGraph) :
    ‖weightedFieldVector b t ht hs u‖^2=weightedFieldEnergy b t u := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) (weightedFieldVector b t ht hs u)
  have hv : HasSum (fun i => t i*‖ordinaryFieldHalfMap (b i) u‖^2)
      (‖weightedFieldVector b t ht hs u‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,weightedFieldVector,weightedFieldCoordinate_norm_sq b t ht u] using h
  exact hv.unique (weightedFieldEnergy_hasSum b t ht hs u)

lemma weightedFieldVector_norm_le (b : HilbertBasis I ℂ Spatial.Bosons.OneBoson) (t : I → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hs : Summable t) (u : PhononNumberFormGraph) :
    ‖weightedFieldVector b t ht hs u‖ ≤ Real.sqrt (4*∑' i, t i)*‖u‖ := by
  have hb := Spatial.Analysis.form_bound (weightedFieldForm b t) u u
  have hB := weightedFieldForm_norm_le b t ht hs
  have he : weightedFieldEnergy b t u ≤ (4*∑' i, t i)*‖u‖^2 := by
    have hr := (Complex.re_le_norm (weightedFieldForm b t u u)).trans hb
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB (norm_nonneg u)) (norm_nonneg u)
    change weightedFieldEnergy b t u ≤ _ at hr
    nlinarith only [hr,hm]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))).mp
  rw [weightedFieldVector_norm_sq,mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) (tsum_nonneg ht))]
  exact he

/-- The source weighted field series is graph-continuous and complex-linear,
with its norm identity proved rather than supplied as a packet. -/
def weightedFieldVectorMap (b : HilbertBasis I ℂ Spatial.Bosons.OneBoson) (t : I → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hs : Summable t) :
    PhononNumberFormGraph →L[ℂ] lp (fun _ : I => Spatial.Bosons.BosonicFockSpace) 2 :=
  ({ toFun := weightedFieldVector b t ht hs
     map_add' := fun u v => by
       apply Subtype.ext
       funext i
       change ((Real.sqrt (t i):ℝ):ℂ) • ordinaryFieldHalfMap (b i) (u+v)=_
       rw [map_add,smul_add]
       rfl
     map_smul' := fun c u => by
       apply Subtype.ext
       funext i
       change ((Real.sqrt (t i):ℝ):ℂ) • ordinaryFieldHalfMap (b i) (c • u)=
         c • (((Real.sqrt (t i):ℝ):ℂ) • ordinaryFieldHalfMap (b i) u)
       rw [map_smul,smul_comm] } : PhononNumberFormGraph →ₗ[ℂ] lp (fun _ : I => Spatial.Bosons.BosonicFockSpace) 2).mkContinuous
    (Real.sqrt (4*∑' i, t i)) (weightedFieldVector_norm_le b t ht hs)

end Spatial.Bosons

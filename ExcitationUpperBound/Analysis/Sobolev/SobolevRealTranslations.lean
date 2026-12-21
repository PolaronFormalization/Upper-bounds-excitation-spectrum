import ExcitationUpperBound.Analysis.Sobolev.SobolevTranslations
import ExcitationUpperBound.Analysis.Sobolev.SobolevRealCoordinates

/-! Real translations on the original fixed-conjugation weak graph. The
convention is u(x−a), and the actual inverse is translation by −a. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

lemma sobolevAmbientTranslation_mem_realGraph {m : ℕ}
    (a : Spatial.EuclideanSpace3) (g : SobolevRealWeakSpace m) :
    sobolevAmbientTranslation m a g.val ∈ sobolevRealWeakGraph m := by
  apply (mem_sobolevRealWeakGraph_iff _).mpr
  refine ⟨sobolevAmbientTranslation_mem a
    ((mem_sobolevRealWeakGraph_iff _).mp g.property).1, ?_⟩
  intro β
  change sobolevL2Conjugation (lpTranslation 2 a (g.val β)) = lpTranslation 2 a (g.val β)
  apply Lp.ext
  have hreal := (measurePreserving_sub_right
    (volume : Measure Spatial.EuclideanSpace3) a).quasiMeasurePreserving.ae
      (SobolevRealWeakSpace.coordinate_ae_real g β)
  filter_upwards [sobolevL2Conjugation_ae (lpTranslation 2 a (g.val β)),
    lpTranslation_ae 2 a (g.val β), hreal] with x hc ht hr
  rw [hc, ht]
  apply Complex.ext <;>
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, hr, neg_zero]

/-- Translation as a genuine real-linear isometry of the original real graph,
at every finite order, with the original complex L² coordinates. -/
def sobolevRealTranslation (m : ℕ) (a : Spatial.EuclideanSpace3) :
    SobolevRealWeakSpace m ≃ₗᵢ[ℝ] SobolevRealWeakSpace m where
  toFun g := ⟨sobolevAmbientTranslation m a g.val, sobolevAmbientTranslation_mem_realGraph a g⟩
  invFun g := ⟨sobolevAmbientTranslation m (-a) g.val, sobolevAmbientTranslation_mem_realGraph (-a) g⟩
  left_inv g := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext β
    exact lpTranslation_neg_left 2 a (g.val β)
  right_inv g := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext β
    exact lpTranslation_neg_right 2 a (g.val β)
  map_add' g h := by
    apply Subtype.ext
    exact (sobolevAmbientTranslation m a).map_add g.val h.val
  map_smul' c g := by
    apply Subtype.ext
    exact (sobolevAmbientTranslation m a).toLinearIsometry.toContinuousLinearMap.map_smul_of_tower c g.val
  norm_map' g := (sobolevAmbientTranslation m a).norm_map g.val

@[simp] lemma sobolevRealTranslation_coordinate (m : ℕ) (a : Spatial.EuclideanSpace3)
    (g : SobolevRealWeakSpace m) (β : SobolevMultiIndex m) :
    (sobolevRealTranslation m a g).val β = lpTranslation 2 a (g.val β) := rfl

lemma sobolevRealTranslation_coordinate_ae (m : ℕ) (a : Spatial.EuclideanSpace3)
    (g : SobolevRealWeakSpace m) (β : SobolevMultiIndex m) :
    (sobolevRealTranslation m a g).val β =ᵐ[volume] (fun x => g.val β (x - a)) :=
  lpTranslation_ae 2 a (g.val β)

@[simp] lemma sobolevRealTranslation_neg_left (m : ℕ) (a : Spatial.EuclideanSpace3)
    (g : SobolevRealWeakSpace m) :
    sobolevRealTranslation m (-a) (sobolevRealTranslation m a g) = g :=
  (sobolevRealTranslation m a).left_inv g

@[simp] lemma sobolevRealTranslation_neg_right (m : ℕ) (a : Spatial.EuclideanSpace3)
    (g : SobolevRealWeakSpace m) :
    sobolevRealTranslation m a (sobolevRealTranslation m (-a) g) = g :=
  (sobolevRealTranslation m a).right_inv g

end Spatial.Analysis

import ExcitationUpperBound.Fiber.PhysicalBoundedDensityWeyl
import ExcitationUpperBound.Fock.BochnerNumberHalfGraphNorm
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem constantPhysicalField_norm_sq (f : Spatial.Bosons.OneBoson) (R : (Spatial.Bosons.physicalNumberPower (1 / 2)).domain) :
    ‖Spatial.Bosons.generalizedField (constantPhysicalFieldKernel f) R‖ ^ 2 ≤
      4 * ‖f‖ ^ 2 * (‖R.val‖ ^ 2 + ‖Spatial.Bosons.physicalNumberPower (1 / 2) R‖ ^ 2) := by
  let G := fiberRootRepresentative (fiberPhysicalFromUnshifted R)
  let E := numberDomainEmbedding (1 / 2) (by norm_num)
  have ha := fiberRootRepresentative_original_ae R
  have hE : E.compLpL 2 volume G = R.val := by
    apply Lp.ext
    filter_upwards [E.coeFn_compLp G, ha] with x he hx
    change (E.compLpL 2 volume G) x = E (G x) at he
    exact he.trans hx
  have hN : numberHalfMap.compLpL 2 volume G = Spatial.Bosons.physicalNumberPower (1 / 2) R :=
    (Spatial.Bosons.physicalNumberPower (1 / 2)).mem_graph_snd_inj (bochnerNumberHalfGraph volume G)
      ((Spatial.Bosons.physicalNumberPower (1 / 2)).mem_graph R) hE
  have hG := bochnerNumberHalfGraph_norm_sq volume G
  change ‖G‖ ^ 2 = ‖E.compLpL 2 volume G‖ ^ 2 + ‖numberHalfMap.compLpL 2 volume G‖ ^ 2 at hG
  rw [hE, hN] at hG
  have hF := fiberGeneralizedField_ae (fun _ : Spatial.EuclideanSpace3 => f)
    stronglyMeasurable_const ‖f‖ (Filter.Eventually.of_forall (fun _ => le_rfl)) R G ha
  have hb : ‖Spatial.Bosons.generalizedField (constantPhysicalFieldKernel f) R‖ ≤ 2 * ‖f‖ * ‖G‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hF] with x hx
    change Spatial.Bosons.generalizedField (constantPhysicalFieldKernel f) R x = ordinaryFieldHalfMap f (G x) at hx
    rw [hx]
    exact ordinaryFieldHalfLinear_norm f (G x)
  calc
    _ ≤ (2 * ‖f‖ * ‖G‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hb
    _ = _ := by rw [mul_pow, mul_pow, hG]; ring

end Spatial.Analysis

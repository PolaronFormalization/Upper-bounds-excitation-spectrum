import ExcitationUpperBound.Analysis.Sobolev.SobolevCompactMollification
import ExcitationUpperBound.Analysis.Sobolev.SobolevMollification
import ExcitationUpperBound.Analysis.LpRepresentativeLimits

/-! Identification of a convergent compact-core product sequence with the
literal product of the two original zeroth L² representatives. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

theorem sobolev_product_limit_identification {m : ℕ}
    (f g : ℕ → CompactSchwartzTest) (u v w : SobolevWeakSpace m)
    (hf : Tendsto (fun n => compactTestToSobolev m (f n)) atTop (𝓝 u))
    (hg : Tendsto (fun n => compactTestToSobolev m (g n)) atTop (𝓝 v))
    (hw : Tendsto (fun n => compactTestToSobolev m (CompactSchwartzTest.mul (f n) (g n)))
      atTop (𝓝 w)) :
    w.val (SobolevMultiIndex.zero m) =ᵐ[volume]
      (fun x => u.val (SobolevMultiIndex.zero m) x * v.val (SobolevMultiIndex.zero m) x) := by
  let L := sobolevCoordinateCLM m (SobolevMultiIndex.zero m)
  have hfu : Tendsto (fun n => CompactSchwartzTest.toLp 2 (f n)) atTop
      (𝓝 (u.val (SobolevMultiIndex.zero m))) := by
    have ht := (L.continuous.tendsto u).comp hf
    change Tendsto (fun n => (compactTestToSobolev m (f n)).val (SobolevMultiIndex.zero m))
      atTop (𝓝 (u.val (SobolevMultiIndex.zero m))) at ht
    simpa only [compactTestToSobolev_zeroth] using ht
  have hgv : Tendsto (fun n => CompactSchwartzTest.toLp 2 (g n)) atTop
      (𝓝 (v.val (SobolevMultiIndex.zero m))) := by
    have ht := (L.continuous.tendsto v).comp hg
    change Tendsto (fun n => (compactTestToSobolev m (g n)).val (SobolevMultiIndex.zero m))
      atTop (𝓝 (v.val (SobolevMultiIndex.zero m))) at ht
    simpa only [compactTestToSobolev_zeroth] using ht
  have hpw : Tendsto (fun n => CompactSchwartzTest.toLp 2 (CompactSchwartzTest.mul (f n) (g n)))
      atTop (𝓝 (w.val (SobolevMultiIndex.zero m))) := by
    have ht := (L.continuous.tendsto w).comp hw
    change Tendsto (fun n => (compactTestToSobolev m (CompactSchwartzTest.mul (f n) (g n))).val
      (SobolevMultiIndex.zero m)) atTop (𝓝 (w.val (SobolevMultiIndex.zero m))) at ht
    simpa only [compactTestToSobolev_zeroth] using ht
  let U : Fin 3 → ℕ → Spatial.OnePhonon := fun i n => match i.val with
    | 0 => CompactSchwartzTest.toLp 2 (f n)
    | 1 => CompactSchwartzTest.toLp 2 (g n)
    | _ => CompactSchwartzTest.toLp 2 (CompactSchwartzTest.mul (f n) (g n))
  let V : Fin 3 → Spatial.OnePhonon := fun i => match i.val with
    | 0 => u.val (SobolevMultiIndex.zero m)
    | 1 => v.val (SobolevMultiIndex.zero m)
    | _ => w.val (SobolevMultiIndex.zero m)
  let F : Fin 3 → ℕ → Spatial.EuclideanSpace3 → ℂ := fun i n => match i.val with
    | 0 => (f n).val
    | 1 => (g n).val
    | _ => (CompactSchwartzTest.mul (f n) (g n)).val
  have hU (i : Fin 3) : Tendsto (U i) atTop (𝓝 (V i)) := by
    fin_cases i
    · exact hfu
    · exact hgv
    · exact hpw
  have hF (i : Fin 3) (n : ℕ) : F i n =ᵐ[volume] (U i n : Spatial.EuclideanSpace3 → ℂ) := by
    fin_cases i
    · exact (CompactSchwartzTest.toLp_ae 2 (f n)).symm
    · exact (CompactSchwartzTest.toLp_ae 2 (g n)).symm
    · exact (CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.mul (f n) (g n))).symm
  obtain ⟨σ, hσ, hae⟩ := exists_strictMono_tendsto_ae_finite_representatives
    (u := U) (v := V) (f := F) (g := fun i => (V i : Spatial.EuclideanSpace3 → ℂ))
    hU hF (fun _ => Filter.EventuallyEq.rfl)
  filter_upwards [hae] with x hx
  have hu := hx (0 : Fin 3)
  have hv := hx (1 : Fin 3)
  have hp := hx (2 : Fin 3)
  change Tendsto (fun n => (f (σ n)).val x) atTop
    (𝓝 (u.val (SobolevMultiIndex.zero m) x)) at hu
  change Tendsto (fun n => (g (σ n)).val x) atTop
    (𝓝 (v.val (SobolevMultiIndex.zero m) x)) at hv
  change Tendsto (fun n => (CompactSchwartzTest.mul (f (σ n)) (g (σ n))).val x) atTop
    (𝓝 (w.val (SobolevMultiIndex.zero m) x)) at hp
  simp only [CompactSchwartzTest.mul_apply] at hp
  exact tendsto_nhds_unique hp (hu.mul hv)

end Spatial.Analysis

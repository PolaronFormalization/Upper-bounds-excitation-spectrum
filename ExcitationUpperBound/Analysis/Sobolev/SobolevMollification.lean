import ExcitationUpperBound.Analysis.Sobolev.SobolevTranslations
import ExcitationUpperBound.Analysis.MollifierApproximation

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace
namespace Spatial.Analysis

/-- A coordinate projection from the existing closed Sobolev graph is a bounded linear map. -/
def sobolevCoordinateCLM (m : ℕ) (β : SobolevMultiIndex m) :
    SobolevWeakSpace m →L[ℂ] Spatial.OnePhonon :=
  (PiLp.proj 2 (fun _ : SobolevMultiIndex m => Spatial.OnePhonon) β).comp
    (sobolevWeakGraph m).subtypeL

@[simp] lemma sobolevCoordinateCLM_apply (m : ℕ) (β : SobolevMultiIndex m)
    (g : SobolevWeakSpace m) : sobolevCoordinateCLM m β g = g.val β := rfl

/-- Mollification is a Bochner integral in the actual complete weak-derivative graph. -/
def sobolevMollification (m : ℕ) (ε : ℝ) (hε : 0 < ε) (g : SobolevWeakSpace m) :
    SobolevWeakSpace m :=
  ∫ a, mollifierLp ε hε a • sobolevTranslation m a g

lemma integrable_sobolevMollification (m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (g : SobolevWeakSpace m) :
    Integrable (fun a => mollifierLp ε hε a • sobolevTranslation m a g) volume := by
  apply ((L1.integrable_coeFn (mollifierLp ε hε)).norm.mul_const ‖g‖).mono'
    ((Lp.stronglyMeasurable (mollifierLp ε hε)).smul
      (continuous_sobolevTranslation_orbit m g).stronglyMeasurable).aestronglyMeasurable
  exact Eventually.of_forall (fun a => by
    change ‖mollifierLp ε hε a • sobolevTranslation m a g‖ ≤
      ‖mollifierLp ε hε a‖ * ‖g‖
    rw [norm_smul, sobolevTranslation_norm])

lemma sobolevMollification_norm_le (m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (g : SobolevWeakSpace m) : ‖sobolevMollification m ε hε g‖ ≤ ‖g‖ := by
  calc
    ‖sobolevMollification m ε hε g‖ ≤
        ∫ a, ‖mollifierLp ε hε a • sobolevTranslation m a g‖ :=
      norm_integral_le_integral_norm _
    _ = ‖mollifierLp ε hε‖ * ‖g‖ := by
      simp only [norm_smul, sobolevTranslation_norm]
      rw [integral_mul_const, ← L1.norm_eq_integral_norm]
    _ = ‖g‖ := by rw [mollifierLp_norm, one_mul]

/-- Bounded coordinate maps commute with the graph-valued integral. This is the represented
weak-derivative convolution identity, with no evaluation of an `Lp` class at a point. -/
lemma sobolevMollification_coordinate (m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (g : SobolevWeakSpace m) (β : SobolevMultiIndex m) :
    (sobolevMollification m ε hε g).val β = mollifiedLp 2 ε hε (g.val β) := by
  change sobolevCoordinateCLM m β (sobolevMollification m ε hε g) = _
  calc
    _ = ∫ a, sobolevCoordinateCLM m β (mollifierLp ε hε a • sobolevTranslation m a g) :=
      ((sobolevCoordinateCLM m β).integral_comp_comm
        (integrable_sobolevMollification m ε hε g)).symm
    _ = mollifiedLp 2 ε hε (g.val β) := by
      change (∫ a, sobolevCoordinateCLM m β
        (mollifierLp ε hε a • sobolevTranslation m a g)) =
        ∫ a, mollifierLp ε hε a • lpTranslation 2 a (g.val β)
      apply integral_congr_ae
      exact Eventually.of_forall (fun a => by
        change sobolevCoordinateCLM m β
          (mollifierLp ε hε a • sobolevTranslation m a g) =
          mollifierLp ε hε a • lpTranslation 2 a (g.val β)
        rw [map_smul]; rfl)

lemma sobolevMollification_sub_eq_integral (m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (g : SobolevWeakSpace m) :
    sobolevMollification m ε hε g - g =
      ∫ a, mollifierLp ε hε a • (sobolevTranslation m a g - g) := by
  have hi := integrable_sobolevMollification m ε hε g
  have hc := (L1.integrable_coeFn (mollifierLp ε hε)).smul_const g
  have hmass : (∫ a, mollifierLp ε hε a • g) = g := by
    rw [integral_smul_const, mollifierLp_integral, one_smul]
  calc
    sobolevMollification m ε hε g - g =
        (∫ a, mollifierLp ε hε a • sobolevTranslation m a g) -
          (∫ a, mollifierLp ε hε a • g) := by rw [hmass]; rfl
    _ = ∫ a, (mollifierLp ε hε a • sobolevTranslation m a g - mollifierLp ε hε a • g) :=
      (integral_sub hi hc).symm
    _ = _ := by simp only [smul_sub]

/-- The fixed kernel's positivity, support, and mass apply in the graph norm itself. -/
lemma sobolevMollification_sub_norm_le (m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (g : SobolevWeakSpace m) (δ : ℝ)
    (hb : ∀ a : Spatial.EuclideanSpace3, ‖a‖ ≤ ε → ‖sobolevTranslation m a g - g‖ ≤ δ) :
    ‖sobolevMollification m ε hε g - g‖ ≤ δ := by
  rw [sobolevMollification_sub_eq_integral]
  calc
    ‖∫ a, mollifierLp ε hε a • (sobolevTranslation m a g - g)‖ ≤
        ∫ a, spatialMollifier ε a * δ := by
      apply norm_integral_le_of_norm_le ((spatialMollifier_integrable ε hε).mul_const δ)
      filter_upwards [mollifierLp_ae ε hε] with a ha
      rw [norm_smul, ha, Complex.norm_real,
        Real.norm_of_nonneg (spatialMollifier_nonneg hε a)]
      by_cases hz : spatialMollifier ε a = 0
      · simp only [hz, zero_mul, le_refl]
      · have hs := spatialMollifier_support hε (subset_tsupport _ hz)
        have hn : ‖a‖ ≤ ε := by simpa only [Metric.mem_closedBall, dist_zero_right] using hs
        exact mul_le_mul_of_nonneg_left (hb a hn) (spatialMollifier_nonneg hε a)
    _ = δ := by rw [integral_mul_const, spatialMollifier_integral hε, one_mul]

lemma sobolevTranslation_local_norm_sub_bound (m : ℕ) (g : SobolevWeakSpace m)
    (δ : ℝ) (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧ ∀ a : Spatial.EuclideanSpace3,
      ‖a‖ ≤ η → ‖sobolevTranslation m a g - g‖ ≤ δ := by
  have ht := continuous_sobolevTranslation_orbit m g
  have hT : Tendsto (fun a : Spatial.EuclideanSpace3 => sobolevTranslation m a g)
      (𝓝 (0 : Spatial.EuclideanSpace3)) (𝓝 g) := by
    simpa only [ContinuousAt, sobolevTranslation_zero] using (ht.continuousAt (x := 0))
  have hn : {a : Spatial.EuclideanSpace3 | dist (sobolevTranslation m a g) g < δ} ∈
      𝓝 (0 : Spatial.EuclideanSpace3) := hT.eventually (Metric.ball_mem_nhds g hδ)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro a ha
  have hm : a ∈ Metric.ball (0 : Spatial.EuclideanSpace3) r := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith only [ha, hr]
  have he : dist (sobolevTranslation m a g) g < δ := hb hm
  exact (show ‖sobolevTranslation m a g - g‖ < δ from by
    simpa only [dist_eq_norm] using he).le

/-- The same fixed mollifier approximates all weak derivative coordinates simultaneously,
because approximation takes place in the represented Sobolev graph norm. -/
lemma sobolevMollification_approximates (m : ℕ) (g : SobolevWeakSpace m) :
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ ε : ℝ, ∀ hε : 0 < ε, ε ≤ η → ‖sobolevMollification m ε hε g - g‖ ≤ δ := by
  intro δ hδ
  obtain ⟨η, hη, hb⟩ := sobolevTranslation_local_norm_sub_bound m g δ hδ
  exact ⟨η, hη, fun ε hε hεη =>
    sobolevMollification_sub_norm_le m ε hε g δ (fun a ha => hb a (ha.trans hεη))⟩

end Spatial.Analysis

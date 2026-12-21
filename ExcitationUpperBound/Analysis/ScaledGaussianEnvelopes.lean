module

public import ExcitationUpperBound.Analysis.Gaussian.GaussianMoments
public import ExcitationUpperBound.Analysis.Gaussian.GaussianInterpolation
public import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace Spatial

open MeasureTheory

theorem radial_power_le_shifted_power {x : ℝ} (hx : 0≤x) {k m : ℕ} (hkm : k≤m) :
    x^k≤(1+x)^m :=
  (pow_le_pow_left₀ hx (by linarith) k).trans
    (pow_le_pow_right₀ (by linarith) hkm)

theorem shifted_power_le_two_power {x : ℝ} (hx : 0≤x) (m : ℕ) :
    (1+x)^m≤(2:ℝ)^m*(1+x^m) := by
  by_cases hx1 : x≤1
  · have h := pow_le_pow_left₀ (by positivity : 0≤1+x) (show 1+x≤2 by linarith) m
    exact h.trans (by nlinarith [pow_nonneg hx m,pow_nonneg (show (0:ℝ)≤2 by norm_num) m])
  · have h := pow_le_pow_left₀ (by positivity : 0≤1+x) (show 1+x≤2*x by linarith) m
    rw [mul_pow] at h
    exact h.trans (by nlinarith [pow_nonneg (show (0:ℝ)≤2 by norm_num) m])

theorem gaussian_rate_mono {d e α r : ℝ} (hde : d≤e) :
    Real.exp (-e*α^2*r^2)≤Real.exp (-d*α^2*r^2) := by
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hde (sq_nonneg α)) (sq_nonneg r)]

theorem sqrt_scaled_rpow_bound {α r p : ℝ} (hα : 0<α) (hr : 0≤r)
    (hp : 0≤p) (hp1 : p≤1) :
    (Real.sqrt α*r)^p≤α^(-p/2)*(1+α*r) := by
  have he : (Real.sqrt α*r)^p=α^(-p/2)*(α*r)^p := by
    rw [Real.mul_rpow (Real.sqrt_nonneg _) hr,Real.sqrt_eq_rpow,
      ← Real.rpow_mul hα.le,Real.mul_rpow hα.le hr,← mul_assoc,← Real.rpow_add hα]
    congr 2
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (Analysis.rpow_le_one_add (mul_nonneg hα.le hr) hp hp1)
    (Real.rpow_nonneg hα.le _)

theorem inverse_square_mul_rpow {α : ℝ} (hα : 0<α) (p : ℝ) :
    α⁻¹^2*α^p=α^(-2+p) := by
  rw [show α⁻¹^2=α^(-2:ℝ) by rw [Real.rpow_neg hα.le,Real.rpow_two,inv_pow],
    ← Real.rpow_add hα]

theorem inverse_cube_le_rpow {α p : ℝ} (hα : 1≤α) (hp : p≤2) :
    α⁻¹^3≤α^(-2-p/2) := by
  rw [show α⁻¹^3=α^(-3:ℝ) by rw [Real.rpow_neg (by linarith : 0≤α),
    show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast,inv_pow]]
  exact Real.rpow_le_rpow_of_exponent_le hα (by linarith)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- A polynomial in the rescaled radius; all its integral mass is of order α⁻ᵈ. -/
def scaledGaussianEnvelope (m : ℕ) (b α : ℝ) (x : V) : ℝ :=
  (1+α*‖x‖)^m*Real.exp (-b*α^2*‖x‖^2)

theorem scaledGaussianEnvelope_nonneg (m : ℕ) (b : ℝ) {α : ℝ} (hα : 0≤α) (x : V) :
    0≤scaledGaussianEnvelope m b α x := by
  unfold scaledGaussianEnvelope
  positivity

theorem scaledGaussianEnvelope_integrable_and_integral_bound (m : ℕ)
    {b α : ℝ} (hb : 0<b) (hα : 0<α) :
    Integrable (scaledGaussianEnvelope (V:=V) m b α) ∧
      (∫ x : V,scaledGaussianEnvelope m b α x)≤
        (2:ℝ)^m*(gaussianMoment (V:=V) 0 b+gaussianMoment (V:=V) m b)*
          (α^(Module.finrank ℝ V))⁻¹ := by
  have hz : Integrable (fun x : V => Real.exp (-b*α^2*‖x‖^2)) := by
    simpa only [neg_mul] using gaussian_norm_integrable (V:=V) (mul_pos hb (sq_pos_of_pos hα))
  have hm : Integrable (fun x : V => ‖x‖^m*Real.exp (-b*α^2*‖x‖^2)) := by
    simpa only [neg_mul] using gaussian_moment_integrable (V:=V) m (mul_pos hb (sq_pos_of_pos hα))
  let g : V→ℝ := fun x => (2:ℝ)^m*(Real.exp (-b*α^2*‖x‖^2)+
    α^m*(‖x‖^m*Real.exp (-b*α^2*‖x‖^2)))
  have hg : Integrable g := (hz.add (hm.const_mul _)).const_mul _
  have hpoint (x : V) : scaledGaussianEnvelope m b α x≤g x := by
    have h := mul_le_mul_of_nonneg_right
      (shifted_power_le_two_power (mul_nonneg hα.le (norm_nonneg x)) m)
      (Real.exp_pos (-b*α^2*‖x‖^2)).le
    convert! h using 1 <;> dsimp only [scaledGaussianEnvelope,g] <;> rw [mul_pow] <;> ring
  have hf : Integrable (scaledGaussianEnvelope (V:=V) m b α) := by
    apply hg.mono'
    · exact (by unfold scaledGaussianEnvelope; fun_prop :
        Continuous (scaledGaussianEnvelope (V:=V) m b α)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (scaledGaussianEnvelope_nonneg m b hα.le x)]
        exact hpoint x)
  refine ⟨hf,(integral_mono hf hg hpoint).trans_eq ?_⟩
  rw [show g = fun x : V => (2:ℝ)^m*(Real.exp (-b*α^2*‖x‖^2)+
    α^m*(‖x‖^m*Real.exp (-b*α^2*‖x‖^2))) from rfl,
    integral_const_mul,integral_add hz (hm.const_mul _),integral_const_mul]
  have hzero := gaussianMoment_scaled (V:=V) 0 hb hα
  simp only [pow_zero,one_mul,Nat.add_zero] at hzero
  rw [hzero,gaussianMoment_scaled m hb hα,pow_add]
  field_simp

end Spatial

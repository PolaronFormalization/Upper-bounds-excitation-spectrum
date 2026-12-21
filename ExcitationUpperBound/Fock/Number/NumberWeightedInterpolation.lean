import StrongCoupling.Spatial.Fock.NumberConjugation
import StrongCoupling.Spatial.Fourier.ConfigurationTranslations
import ExcitationUpperBound.Analysis.LpTranslations

/-! Interpolation of actual number moments and exact translation covariance.
The elementary weighted estimate gives an arbitrarily small Hölder loss
without any number-weighted momentum assumption. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical
set_option maxRecDepth 4000
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
namespace Spatial.Bosons

theorem shiftedNumberPower_norm_sq (r : ℝ) (u : (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector r).domain) :
    ‖Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector r u‖^2=∑' k : ℕ, ((k:ℝ)+1)^(2*r)*‖u.val k‖^2 := by
  rw [Spatial.Analysis.lp_norm_sq]
  apply tsum_congr
  intro k
  rw [Spatial.Bosons.shiftedNumberPower_apply,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0≤(k:ℝ)+1) r),
    mul_pow,rpow_square _ _ (by positivity : 0≤(k:ℝ)+1)]

private theorem positive_rpow_le_one_add_sq {z θ : ℝ} (hz : 0≤z)
    (hθ : 0≤θ) (hθ2 : θ≤2) : z^θ≤1+z^2 := by
  by_cases hz1 : z≤1
  · exact (Real.rpow_le_one hz hz1 hθ).trans (le_add_of_nonneg_right (sq_nonneg z))
  · have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hz1) hθ2
    rw [Real.rpow_two] at h
    exact h.trans (le_add_of_nonneg_left zero_le_one)

/-- The scalar split underlying number-weight interpolation. -/
theorem numberWeight_interpolation_scalar {x t s r : ℝ}
    (hx : 0<x) (ht : 0<t) (hs : 0≤s) (hsr : s≤r) (hr : 0<r) :
    x^(2*s)≤t^(-(2*s/r))+t^(2-2*s/r)*x^(2*r) := by
  let θ := 2*s/r
  have hθ : 0≤θ := div_nonneg (mul_nonneg (by norm_num) hs) hr.le
  have hθ2 : θ≤2 := (div_le_iff₀ hr).2 (by nlinarith)
  have hrθ : r*θ=2*s := by dsimp [θ]; field_simp
  calc
    x^(2*s)=t^(-θ)*(t*x^r)^θ := by
      rw [Real.mul_rpow ht.le (Real.rpow_nonneg hx.le r),← Real.rpow_mul hx.le,hrθ]
      rw [← mul_assoc,← Real.rpow_add ht,neg_add_cancel,Real.rpow_zero,one_mul]
    _ ≤ t^(-θ)*(1+(t*x^r)^2) := mul_le_mul_of_nonneg_left
      (positive_rpow_le_one_add_sq (mul_nonneg ht.le (Real.rpow_nonneg hx.le r)) hθ hθ2)
      (Real.rpow_nonneg ht.le _)
    _ = t^(-θ)+t^(2-θ)*x^(2*r) := by
      rw [mul_add,mul_one,mul_pow,rpow_square x r hx.le]
      have ht2 : t^(-θ)*t^2=t^(2-θ) := by
        rw [← Real.rpow_two,← Real.rpow_add ht]
        congr 1
        ring
      rw [← mul_assoc,ht2]
    _ = _ := rfl

/-- Exact preservation of every real number-power domain by actual
configuration-space phonon translations. -/
theorem fockTranslation_mem_numberPower {J : Type*} (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (r : ℝ) (u : Spatial.Bosons.BosonicFockSpace)
    (hu : u∈(Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector r).domain) :
    fockTranslation b y u∈(Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector r).domain := by
  rw [Spatial.Bosons.shiftedNumberPower_domain] at hu ⊢
  simpa only [fockTranslation_sector,LinearIsometryEquiv.norm_map] using hu

theorem fockTranslation_numberPower {J : Type*} (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (r : ℝ) (u : (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector r).domain) :
    Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector r ⟨fockTranslation b y u.val,
      fockTranslation_mem_numberPower b y r u.val u.property⟩=
      fockTranslation b y (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector r u) := by
  apply lp.ext
  funext k
  rw [Spatial.Bosons.shiftedNumberPower_apply,fockTranslation_sector,fockTranslation_sector,
    Spatial.Bosons.shiftedNumberPower_apply,map_smul]

/-- Every real number moment of the translation difference is bounded
by twice the original moment. -/
theorem fockTranslation_numberPower_sub_bound {J : Type*} (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (r : ℝ) (u : (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector r).domain) :
    ‖Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector r
      ⟨fockTranslation b y u.val-u.val,
        (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector r).domain.sub_mem
          (fockTranslation_mem_numberPower b y r u.val u.property) u.property⟩‖≤
      2*‖Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector r u‖ := by
  have he : (⟨fockTranslation b y u.val-u.val,
        (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector r).domain.sub_mem
          (fockTranslation_mem_numberPower b y r u.val u.property) u.property⟩ :
      (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector r).domain)=
      ⟨fockTranslation b y u.val,fockTranslation_mem_numberPower b y r u.val u.property⟩-u := rfl
  rw [he,LinearPMap.map_sub,fockTranslation_numberPower]
  exact (norm_sub_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map]; ring)

/-- The scalar interpolation estimate summed over the actual Fock sectors. -/
theorem shiftedNumberPower_interpolation_sq (s r t : ℝ) (hs : 0≤s) (hsr : s≤r)
    (hr : 0<r) (ht : 0<t) (u : (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector r).domain) :
    ‖Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector s
      ⟨u.val,shiftedNumberDomain_mono hsr u.property⟩‖^2≤
      t^(-(2*s/r))*‖u.val‖^2+t^(2-2*s/r)*‖Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector r u‖^2 := by
  have hs0 := (Spatial.Analysis.memℓp_two_iff_sq _).mp u.val.property
  have hsr0 := (Spatial.Bosons.shiftedNumberPower_domain Spatial.Bosons.Sector r u.val).mp u.property
  have hss0 := (Spatial.Bosons.shiftedNumberPower_domain Spatial.Bosons.Sector s u.val).mp
    (shiftedNumberDomain_mono hsr u.property)
  have hpoint (k : ℕ) : ((k:ℝ)+1)^(2*s)*‖u.val k‖^2≤
      t^(-(2*s/r))*‖u.val k‖^2+t^(2-2*s/r)*(((k:ℝ)+1)^(2*r)*‖u.val k‖^2) :=
    (mul_le_mul_of_nonneg_right
      (numberWeight_interpolation_scalar (by positivity : 0<(k:ℝ)+1) ht hs hsr hr)
      (sq_nonneg ‖u.val k‖)).trans_eq (by ring)
  have hsum := hss0.tsum_le_tsum
    hpoint
    ((hs0.mul_left (t^(-(2*s/r)))).add (hsr0.mul_left (t^(2-2*s/r))))
  rw [shiftedNumberPower_norm_sq,shiftedNumberPower_norm_sq,Spatial.Analysis.lp_norm_sq u.val]
  simpa only [(hs0.mul_left (t^(-(2*s/r)))).tsum_add
    (hsr0.mul_left (t^(2-2*s/r))),tsum_mul_left] using hsum

/-- A small ambient norm and a bounded higher moment imply a Hölder bound
in every lower number graph. All constants remain homogeneous in R. -/
theorem shiftedNumberPower_interpolation_bound (s r t A B R : ℝ)
    (hs : 0≤s) (hsr : s≤r) (hr : 0<r) (ht : 0≤t)
    (hA : 0≤A) (hB : 0≤B) (hR : 0≤R)
    (u : (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector r).domain)
    (hsmall : ‖u.val‖≤A*t*R) (hlarge : ‖Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector r u‖≤B*R) :
    ‖Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector s (numberConjugationLowerInput s r hsr u)‖≤
      Real.sqrt (A^2+B^2)*t^(1-s/r)*R := by
  by_cases ht0 : t=0
  · have hu0 : u.val=0 := norm_le_zero_iff.mp (by simpa only [ht0,mul_zero,zero_mul] using hsmall)
    have hz : Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector s (numberConjugationLowerInput s r hsr u)=0 := by
      apply lp.ext
      funext k
      rw [Spatial.Bosons.shiftedNumberPower_apply]
      change (((((k:ℝ)+1)^s : ℝ) : ℂ) • u.val k)=(0 : Spatial.Bosons.Sector k)
      rw [hu0]
      simp
    rw [hz,norm_zero]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ht _)) hR
  have htpos : 0<t := lt_of_le_of_ne ht (Ne.symm ht0)
  have h := shiftedNumberPower_interpolation_sq s r t hs hsr hr htpos u
  have h0sq := pow_le_pow_left₀ (norm_nonneg _) hsmall 2
  have hrsq := pow_le_pow_left₀ (norm_nonneg _) hlarge 2
  have hbound := h.trans (add_le_add
    (mul_le_mul_of_nonneg_left h0sq (Real.rpow_nonneg ht _))
    (mul_le_mul_of_nonneg_left hrsq (Real.rpow_nonneg ht _)))
  have ht2 : t^(-(2*s/r))*t^2=t^(2-2*s/r) := by
    rw [← Real.rpow_two,← Real.rpow_add htpos]
    congr 1
    ring
  have htp : (t^(1-s/r))^2=t^(2-2*s/r) := by
    rw [rpow_square _ _ ht]
    congr 1
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply hbound.trans_eq
  simp only [mul_pow,Real.sq_sqrt (add_nonneg (sq_nonneg A) (sq_nonneg B)),htp]
  calc
    _ = (A^2*(t^(-(2*s/r))*t^2)+B^2*t^(2-2*s/r))*R^2 := by ring
    _ = _ := by rw [ht2]; ring

/-- The original graph norm is exactly the shifted number-power norm. -/
theorem numberWeightedDomain_norm_eq (s : ℝ) (hs : 0≤s)
    (u : Spatial.Bosons.NumberWeightedDomain Spatial.Bosons.Sector s hs) :
    ‖u‖=‖Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector s (show (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector s).domain from u)‖ := by
  rw [Spatial.HilbertSpace.weightedDomain_norm]
  rfl

end Spatial.Bosons

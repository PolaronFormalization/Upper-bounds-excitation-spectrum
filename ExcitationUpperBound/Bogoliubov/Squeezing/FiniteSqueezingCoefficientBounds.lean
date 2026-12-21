import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingAnnihilation

/-! Gap-uniform bounds for the two actual finite squeezing coefficients. -/

noncomputable section
namespace StrongCoupling.Oscillator

theorem squeezing_coefficients_bound (d β : ℝ) (hd : 0 ≤ d) (hβ : 0<β)
    (hgap : β≤1-d) :
    0 ≤ squeezingAnnihilationCoefficient d ∧
    squeezingAnnihilationCoefficient d ≤ β⁻¹ ∧
    0 ≤ squeezingCreationCoefficient d ∧
    squeezingCreationCoefficient d ≤ d/(2*β) := by
  let t := Real.sqrt (Real.sqrt (1-d))
  have hd1 : d<1 := by linarith
  have ht : 0<t := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))
  have ht2 : t^2=Real.sqrt (1-d) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have ht4 : (t^2)^2=1-d := by rw [ht2, Real.sq_sqrt (by linarith : 0≤1-d)]
  have ht1 : t≤1 := by
    apply Real.sqrt_le_one.2
    exact Real.sqrt_le_one.2 (by linarith)
  have htsq : t^2≤t := by nlinarith
  have ht4t : (t^2)^2≤t := by nlinarith [sq_nonneg (t^2), mul_nonneg (sq_nonneg t) (sub_nonneg.2 ht1)]
  have hβt : β≤t := by linarith
  have hinv : t*t⁻¹=1 := mul_inv_cancel₀ ht.ne'
  have hA : 2*t*squeezingAnnihilationCoefficient d=1+t^2 := by
    change 2*t*((t⁻¹+t)/2)=1+t^2
    nlinarith
  have hB : 2*t*squeezingCreationCoefficient d=1-t^2 := by
    change 2*t*((t⁻¹-t)/2)=1-t^2
    nlinarith
  have hA0 : 0≤squeezingAnnihilationCoefficient d := by
    unfold squeezingAnnihilationCoefficient
    positivity
  have hB0 : 0≤squeezingCreationCoefficient d := by
    have hnum : 0≤1-t^2 := by nlinarith
    by_contra hn
    have hn' : squeezingCreationCoefficient d<0 := lt_of_not_ge hn
    have hp : 2*t*squeezingCreationCoefficient d<0 :=
      mul_neg_of_pos_of_neg (by positivity) hn'
    linarith
  refine ⟨hA0,?_,hB0,?_⟩
  · rw [← one_div β]
    apply (le_div_iff₀ hβ).2
    have hp : β*squeezingAnnihilationCoefficient d≤t*squeezingAnnihilationCoefficient d :=
      mul_le_mul_of_nonneg_right hβt hA0
    nlinarith
  · apply (le_div_iff₀ (by positivity : 0<2*β)).2
    have hp : β*squeezingCreationCoefficient d≤t*squeezingCreationCoefficient d :=
      mul_le_mul_of_nonneg_right hβt hB0
    have hnu : t^2≤1 := by nlinarith
    have hdnu : 1-t^2≤d := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.2 hnu)]
    nlinarith

end StrongCoupling.Oscillator

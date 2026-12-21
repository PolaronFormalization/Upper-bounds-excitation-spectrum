import ExcitationUpperBound.Bogoliubov.Modes.FiniteModeMomentumGraph
import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingCoefficientBounds

/-! Uniform momentum bounds for actual finite squeezing. The constants use
the response trace and gap, together with the finitely many occupied modes;
they do not depend on the number of vacuum modes which are squeezed. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Spatial.Bosons
open StrongCoupling.Oscillator
variable {K : Type*} {M : ℕ}

theorem finiteSqueezing_form_embedding
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd : ∀ i, d i<1) (u : PhononNumberFormGraph) :
    numberDomainEmbedding (1/2) (by norm_num) (finiteModeDilationGraphMap b d hd u)=
      finiteModePhysicalDilation b d hd (numberDomainEmbedding (1/2) (by norm_num) u) :=
  finiteModeDilationGraph_embedding b d hd u

def finiteSqueezedNumberOperatorGraph
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd : ∀ i, d i<1) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) : PhononNumberGraph :=
  show (Spatial.Bosons.numberWeightedGraph Spatial.Bosons.Sector 1 zero_le_one).domain from
    ⟨finiteModePhysicalDilation b d hd v.val, finiteSqueezing_mem_numberPower b d hd 1 v⟩

@[simp] theorem finiteSqueezedNumberOperatorGraph_embedding
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd : ∀ i, d i<1) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    numberDomainEmbedding 1 zero_le_one (finiteSqueezedNumberOperatorGraph b d hd v)=
      finiteModePhysicalDilation b d hd v.val := by
  rw [numberDomainEmbedding_apply]
  rfl

theorem numberGraphToFormGraph_finiteSqueezed
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd : ∀ i, d i<1) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    numberGraphToFormGraph (finiteSqueezedNumberOperatorGraph b d hd v)=
      finiteModeDilationGraphMap b d hd (finiteParticleNumberFormGraph v) := by
  apply numberFormGraph_embedding_injective
  rw [numberGraphToFormGraph_embedding, finiteSqueezedNumberOperatorGraph_embedding,
    finiteSqueezing_form_embedding, finiteParticleNumberFormGraph_embedding]

/-- The covariance identity holds in the stronger output number-form graph. -/
theorem finiteSqueezing_annihilationGraph
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd : ∀ i, d i<1) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (i : Fin M) :
    numberAnnihilationGraphMap (b (Sum.inl i)) (finiteSqueezedNumberOperatorGraph b d hd v)=
      (squeezingAnnihilationCoefficient (d i) : ℂ) •
        finiteModeDilationGraphMap b d hd
          (finiteParticleNumberFormGraph (finiteParticleAnnihilation (b (Sum.inl i)) v)) +
      (squeezingCreationCoefficient (d i) : ℂ) •
        finiteModeDilationGraphMap b d hd
          (finiteParticleNumberFormGraph (finiteParticleCreation (b (Sum.inl i)) v)) := by
  apply numberFormGraph_embedding_injective
  rw [numberAnnihilationGraphMap_ambient, numberGraphToFormGraph_finiteSqueezed,
    finiteModeAnnihilationCovariance]
  simp only [map_add, map_smul, finiteSqueezing_form_embedding,
    finiteParticleNumberFormGraph_embedding, finiteParticleAnnihilation_form_value,
    finiteParticleCreation_form_value, ordinaryCreationHalfMap_apply]

theorem finiteSqueezing_number_graph_norm_le
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd1 : ∀ i, d i<1) {β T : ℝ} (hβ : 0<β)
    (hd : ∀ i, 0≤d i) (hgap : ∀ i, β≤1-d i) (htrace : ∑ i, d i≤T)
    (u : PhononNumberFormGraph) :
    ‖finiteModeDilationGraphMap b d hd1 u‖ ≤ (Real.exp (T/β)+1)*‖u‖ := by
  have h := finiteSqueezing_number_graph_bound b d hd1 hβ hd hgap htrace u
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have he : Real.exp (T/β)≤(Real.exp (T/β)+1)^2 := by
    nlinarith [Real.exp_pos (T/β),sq_nonneg (Real.exp (T/β))]
  exact h.trans (by simpa only [mul_pow] using mul_le_mul_of_nonneg_right he (sq_nonneg ‖u‖))

theorem finiteParticleAnnihilation_form_norm_le
    (f : Spatial.Bosons.OneBoson) (hf : ‖f‖=1) (m : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector)
    (hv : HasParticleNumberAtMost m v.val) :
    ‖finiteParticleNumberFormGraph (finiteParticleAnnihilation f v)‖ ≤
      ((m : ℝ)+2)*‖v.val‖ := by
  have hA := finiteParticleAnnihilation_norm_le f m v hv
  rw [hf,one_mul] at hA
  calc
    _ ≤ Real.sqrt ((m : ℝ)+1)*‖(finiteParticleAnnihilation f v).val‖ :=
      finiteParticleNumberFormGraph_norm_le m _ (finiteParticleAnnihilation_support f m v hv)
    _ ≤ Real.sqrt ((m : ℝ)+1)*(Real.sqrt ((m : ℝ)+1)*‖v.val‖) :=
      mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg _)
    _ = ((m : ℝ)+1)*‖v.val‖ := by
      rw [← mul_assoc,← sq,Real.sq_sqrt (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

theorem finiteParticleCreation_form_norm_le
    (f : Spatial.Bosons.OneBoson) (hf : ‖f‖=1) (m : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector)
    (hv : HasParticleNumberAtMost m v.val) :
    ‖finiteParticleNumberFormGraph (finiteParticleCreation f v)‖ ≤
      ((m : ℝ)+2)*‖v.val‖ := by
  have hA := finiteParticleCreation_norm_le f m v hv
  rw [hf,one_mul] at hA
  have hs : Real.sqrt ((m : ℝ)+1)≤Real.sqrt ((m : ℝ)+2) := Real.sqrt_le_sqrt (by linarith)
  calc
    _ ≤ Real.sqrt ((m : ℝ)+2)*‖(finiteParticleCreation f v).val‖ := by
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc,show (1 : ℝ)+1=2 by norm_num] using
        finiteParticleNumberFormGraph_norm_le (m+1) _ (finiteParticleCreation_support f m v hv)
    _ ≤ Real.sqrt ((m : ℝ)+2)*(Real.sqrt ((m : ℝ)+2)*‖v.val‖) :=
      mul_le_mul_of_nonneg_left (hA.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))
        (Real.sqrt_nonneg _)
    _ = _ := by rw [← mul_assoc,← sq,Real.sq_sqrt (by positivity)]

/-- One common constant for the two annihilation-covariance terms. -/
def finiteSqueezingMomentumCoefficient (β T : ℝ) (m : ℕ) : ℝ :=
  (Real.exp (T/β)+1)*((m : ℝ)+2)/β

theorem finiteSqueezingMomentumCoefficient_nonneg {β T : ℝ} (hβ : 0<β) (m : ℕ) :
    0≤finiteSqueezingMomentumCoefficient β T m := by
  unfold finiteSqueezingMomentumCoefficient
  positivity

theorem finiteSqueezing_annihilationGraph_norm_le
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd1 : ∀ i, d i<1) {β T : ℝ} (hβ : 0<β)
    (hd : ∀ i, 0≤d i) (hgap : ∀ i, β≤1-d i) (htrace : ∑ i, d i≤T)
    (m : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (hv : HasParticleNumberAtMost m v.val)
    (s : Finset (Fin M)) (hs : ∀ i∉s, finiteParticleAnnihilation (b (Sum.inl i)) v=0)
    (i : Fin M) :
    ‖numberAnnihilationGraphMap (b (Sum.inl i)) (finiteSqueezedNumberOperatorGraph b d hd1 v)‖ ≤
      finiteSqueezingMomentumCoefficient β T m * ((if i∈s then 1 else 0)+d i)*‖v.val‖ := by
  have hc := squeezing_coefficients_bound (d i) β (hd i) hβ (hgap i)
  have hB : squeezingCreationCoefficient (d i)≤d i/β := hc.2.2.2.trans (by
    apply div_le_div_of_nonneg_left (hd i) hβ
    linarith)
  have hnorm : ‖b (Sum.inl i)‖=1 := b.orthonormal.norm_eq_one _
  have hAgraph := (finiteSqueezing_number_graph_norm_le b d hd1 hβ hd hgap htrace
    (finiteParticleNumberFormGraph (finiteParticleAnnihilation (b (Sum.inl i)) v))).trans
    (mul_le_mul_of_nonneg_left (finiteParticleAnnihilation_form_norm_le _ hnorm m v hv) (by positivity))
  have hCgraph := (finiteSqueezing_number_graph_norm_le b d hd1 hβ hd hgap htrace
    (finiteParticleNumberFormGraph (finiteParticleCreation (b (Sum.inl i)) v))).trans
    (mul_le_mul_of_nonneg_left (finiteParticleCreation_form_norm_le _ hnorm m v hv) (by positivity))
  rw [finiteSqueezing_annihilationGraph]
  have htri := norm_add_le
    ((squeezingAnnihilationCoefficient (d i) : ℂ) • finiteModeDilationGraphMap b d hd1
      (finiteParticleNumberFormGraph (finiteParticleAnnihilation (b (Sum.inl i)) v)))
    ((squeezingCreationCoefficient (d i) : ℂ) • finiteModeDilationGraphMap b d hd1
      (finiteParticleNumberFormGraph (finiteParticleCreation (b (Sum.inl i)) v)))
  simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.1,
    Real.norm_of_nonneg hc.2.2.1] at htri
  by_cases his : i∈s
  · rw [if_pos his]
    exact htri.trans ((add_le_add
      (mul_le_mul hc.2.1 hAgraph (norm_nonneg _) (by positivity))
      (mul_le_mul hB hCgraph (norm_nonneg _) (div_nonneg (hd i) hβ.le))).trans_eq (by
        unfold finiteSqueezingMomentumCoefficient
        ring))
  · rw [hs i his,map_zero,map_zero,smul_zero,zero_add,norm_smul,
      Complex.norm_real,Real.norm_of_nonneg hc.2.2.1,if_neg his,zero_add]
    exact (mul_le_mul hB hCgraph (norm_nonneg _)
      (div_nonneg (hd i) hβ.le)).trans_eq (by
        unfold finiteSqueezingMomentumCoefficient
        ring)

/-- A weighted Cauchy--Schwarz estimate which separates the fixed excitation
modes from the trace-controlled squeezed vacuum contribution. -/
theorem responseWeightedFiniteSum_bound
    (d a : Fin M → ℝ) (hd : ∀ i, 0≤d i) {T H δ : ℝ}
    (htrace : ∑ i, d i≤T) (hmoment : ∑ i, d i*(a i)^2≤H)
    (hδ : 0<δ) (s : Finset (Fin M)) (hs : ∀ i∈s, δ≤d i) :
    (∑ i, a i*((if i∈s then 1 else 0)+d i)) ≤
      (Real.sqrt ((s.card : ℝ)/δ)+Real.sqrt T)*Real.sqrt H := by
  have hH : 0≤H := (Finset.sum_nonneg (fun i _ => mul_nonneg (hd i) (sq_nonneg _))).trans hmoment
  have hT : 0≤T := (Finset.sum_nonneg (fun i _ => hd i)).trans htrace
  have hfinite : (∑ i∈s, d i*(a i)^2)≤H :=
    (Finset.sum_le_univ_sum_of_nonneg (fun i => mul_nonneg (hd i) (sq_nonneg _))).trans hmoment
  have hsex : (∑ i∈s, a i)^2≤H*((s.card : ℝ)/δ) := by
    have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (f := fun i => d i*(a i)^2) (g := fun _ => δ⁻¹) (r := a)
      (fun i _ => mul_nonneg (hd i) (sq_nonneg _)) (fun _ _ => inv_nonneg.2 hδ.le)
      (fun i hi => show (a i)^2≤d i*(a i)^2*δ⁻¹ by
        rw [← div_eq_mul_inv]
        apply (le_div_iff₀ hδ).2
        nlinarith [mul_le_mul_of_nonneg_right (hs i hi) (sq_nonneg (a i))])
    have he : (∑ _i∈s, δ⁻¹)=(s.card : ℝ)/δ := by simp [div_eq_mul_inv]
    rw [he] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right hfinite (by positivity))
  have hsumex : (∑ i∈s, a i)≤Real.sqrt ((s.card : ℝ)/δ)*Real.sqrt H :=
    (Real.le_sqrt_of_sq_le hsex).trans_eq (by rw [Real.sqrt_mul hH,mul_comm])
  have hsvac : (∑ i, d i*a i)^2≤H*T := by
    have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Fin M))
      (f := fun i => d i*(a i)^2) (g := d) (r := fun i => d i*a i)
      (fun i _ => mul_nonneg (hd i) (sq_nonneg _)) (fun i _ => hd i)
      (fun i _ => by ring_nf; exact le_rfl)
    exact hc.trans (mul_le_mul hmoment htrace (Finset.sum_nonneg (fun i _ => hd i)) hH)
  have hsumvac : (∑ i, d i*a i)≤Real.sqrt T*Real.sqrt H :=
    (Real.le_sqrt_of_sq_le hsvac).trans_eq (by rw [Real.sqrt_mul hH,mul_comm])
  have he : (∑ i, a i*((if i∈s then 1 else 0)+d i))=
      (∑ i∈s, a i)+(∑ i, d i*a i) := by
    simp_rw [mul_add,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_add_distrib]
    simp [mul_comm]
  rw [he,add_mul]
  exact add_le_add hsumex hsumvac

/-- The exact number-graph infinitesimal operator has a momentum bound
independent of the total number of squeezed modes. -/
theorem finiteSqueezing_infinitesimal_norm_le
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd1 : ∀ i, d i<1) {β T δ H : ℝ} (hβ : 0<β)
    (hd : ∀ i, 0≤d i) (hgap : ∀ i, β≤1-d i) (htrace : ∑ i, d i≤T)
    (m : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (hv : HasParticleNumberAtMost m v.val)
    (s : Finset (Fin M)) (hs : ∀ i∉s, finiteParticleAnnihilation (b (Sum.inl i)) v=0)
    (hδ : 0<δ) (hsδ : ∀ i∈s, δ≤d i) (h : Fin M → Spatial.Bosons.OneBoson)
    (hmoment : ∑ i, d i*‖h i‖^2≤H) :
    ‖finiteModeInfinitesimalGraphMap b h (finiteSqueezedNumberOperatorGraph b d hd1 v)‖ ≤
      finiteSqueezingMomentumCoefficient β T m *
        (Real.sqrt ((s.card : ℝ)/δ)+Real.sqrt T)*Real.sqrt H*‖v.val‖ := by
  have hb (i : Fin M) := finiteSqueezing_annihilationGraph_norm_le b d hd1 hβ hd hgap htrace
    m v hv s hs i
  calc
    _ ≤ ∑ i, ‖h i‖*‖numberAnnihilationGraphMap (b (Sum.inl i))
        (finiteSqueezedNumberOperatorGraph b d hd1 v)‖ := by
      simp only [finiteModeInfinitesimalGraphMap, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.comp_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ =>
        ((ordinaryCreationHalfMap (h i)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (ordinaryCreationHalfMap_norm_le (h i)) (norm_nonneg _))))
    _ ≤ ∑ i, ‖h i‖*(finiteSqueezingMomentumCoefficient β T m *
        ((if i∈s then 1 else 0)+d i)*‖v.val‖) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _))
    _ = finiteSqueezingMomentumCoefficient β T m *
        (∑ i, ‖h i‖*((if i∈s then 1 else 0)+d i))*‖v.val‖ := by
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      have hsumb := responseWeightedFiniteSum_bound d (fun i => ‖h i‖) hd htrace hmoment hδ s hsδ
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsumb (finiteSqueezingMomentumCoefficient_nonneg (T := T) hβ m))
        (norm_nonneg v.val)

end Spatial.Bosons

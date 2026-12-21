import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingBounds
import ExcitationUpperBound.Pekar.Hessian.HessianSquareRoot

/-! The actual bounded one-particle coordinate transforms for finite squeezing. -/

noncomputable section
open scoped ENNReal BigOperators InnerProductSpace Classical

namespace Spatial.Bosons

variable {K 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] {M : ℕ}

/-- Finite real spectral multipliers, extended by the identity on the complement. -/
def finiteSpectralWeights (w : Fin M → ℝ) : lp (fun _ : Fin M ⊕ K => 𝕜) ∞ :=
  ⟨fun i => ((Sum.elim w (fun _ => 1) i : ℝ) : 𝕜), memℓp_infty ⟨1 + ∑ i, |w i|, by
    rintro _ ⟨i, rfl⟩
    cases i with
    | inl i =>
      change ‖(w i : 𝕜)‖ ≤ _
      rw [RCLike.norm_ofReal]
      exact (Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ i)).trans
        (by linarith)
    | inr _ =>
      simp only [Sum.elim_inr, RCLike.ofReal_one, norm_one]
      linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (w i))]⟩⟩

/-- The positive fourth-root scale of the field Hessian in one mode. -/
def squeezingPositionScale (d : ℝ) : ℝ := Real.sqrt (responseFrequency d)

theorem squeezingPositionScale_nonneg (d : ℝ) : 0 ≤ squeezingPositionScale d :=
  Real.sqrt_nonneg _

/-- Θ acts with fourth-root Hessian weights on the selected modes. -/
def finiteSqueezingPositionTransform (b : HilbertBasis (Fin M ⊕ K) 𝕜 H)
    (d : Fin M → ℝ) : H →L[𝕜] H :=
  b.diagonalMultiplier (finiteSpectralWeights (fun i => squeezingPositionScale (d i)))

/-- Θ⁻¹ is the reciprocal diagonal map on the same finite mode space. -/
def finiteSqueezingMomentumTransform (b : HilbertBasis (Fin M ⊕ K) 𝕜 H)
    (d : Fin M → ℝ) : H →L[𝕜] H :=
  b.diagonalMultiplier (finiteSpectralWeights (fun i => (squeezingPositionScale (d i))⁻¹))

theorem finiteSpectralWeights_norm_le (w : Fin M → ℝ) {C : ℝ}
    (hC : 1 ≤ C) (hw : ∀ i, |w i| ≤ C) :
    ‖finiteSpectralWeights (K := K) (𝕜 := 𝕜) w‖ ≤ C := by
  apply lp.norm_le_of_forall_le (zero_le_one.trans hC)
  intro i
  change ‖((Sum.elim w (fun _ => 1) i : ℝ) : 𝕜)‖ ≤ C
  cases i with
  | inl i => simpa only [Sum.elim_inl, RCLike.norm_ofReal] using hw i
  | inr _ => simpa only [Sum.elim_inr, RCLike.ofReal_one, norm_one] using hC

theorem squeezingPositionScale_pos {d : ℝ} (hd : d < 1) :
    0 < squeezingPositionScale d := Real.sqrt_pos.2 (responseFrequency_pos hd)

theorem squeezingPositionScale_le_one {d : ℝ} (hd : 0 ≤ d) :
    squeezingPositionScale d ≤ 1 := Real.sqrt_le_one.2 (responseFrequency_le_one hd)

theorem finiteSqueezingPositionTransform_basis
    (b : HilbertBasis (Fin M ⊕ K) 𝕜 H) (d : Fin M → ℝ) (i : Fin M ⊕ K) :
    finiteSqueezingPositionTransform b d (b i) =
      ((Sum.elim (fun j => squeezingPositionScale (d j)) (fun _ => 1) i : ℝ) : 𝕜) • b i :=
  b.diagonalMultiplier_basis _ i

theorem finiteSqueezingMomentumTransform_basis
    (b : HilbertBasis (Fin M ⊕ K) 𝕜 H) (d : Fin M → ℝ) (i : Fin M ⊕ K) :
    finiteSqueezingMomentumTransform b d (b i) =
      ((Sum.elim (fun j => (squeezingPositionScale (d j))⁻¹) (fun _ => 1) i : ℝ) : 𝕜) • b i :=
  b.diagonalMultiplier_basis _ i

theorem finiteSqueezingTransforms_comp
    (b : HilbertBasis (Fin M ⊕ K) 𝕜 H) (d : Fin M → ℝ) (hd : ∀ i, d i < 1) :
    (finiteSqueezingMomentumTransform b d).comp (finiteSqueezingPositionTransform b d) =
      ContinuousLinearMap.id 𝕜 H ∧
    (finiteSqueezingPositionTransform b d).comp (finiteSqueezingMomentumTransform b d) =
      ContinuousLinearMap.id 𝕜 H := by
  constructor <;> apply b.continuousLinearMap_ext <;> intro i <;>
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      finiteSqueezingPositionTransform_basis, finiteSqueezingMomentumTransform_basis, map_smul,
      smul_smul]
  all_goals
    cases i with
    | inl i =>
      have hz : squeezingPositionScale (d i) ≠ 0 := ne_of_gt (squeezingPositionScale_pos (hd i))
      simp [RCLike.ofReal_ne_zero.mpr hz]
    | inr _ => simp

theorem finiteSqueezingPositionTransform_norm_le
    (b : HilbertBasis (Fin M ⊕ K) 𝕜 H) (d : Fin M → ℝ) (hd : ∀ i, 0 ≤ d i) :
    ‖finiteSqueezingPositionTransform b d‖ ≤ 1 := by
  apply (b.diagonalMultiplier_norm_le _).trans
  apply finiteSpectralWeights_norm_le _ le_rfl
  intro i
  rw [abs_of_nonneg (squeezingPositionScale_nonneg (d i))]
  exact squeezingPositionScale_le_one (hd i)

theorem finiteSqueezingMomentumTransform_norm_le
    (b : HilbertBasis (Fin M ⊕ K) 𝕜 H) (d : Fin M → ℝ)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hgap : ∀ i, β ≤ 1 - d i) :
    ‖finiteSqueezingMomentumTransform b d‖ ≤ (Real.sqrt (Real.sqrt β))⁻¹ := by
  have hroot : 0 < Real.sqrt (Real.sqrt β) := Real.sqrt_pos.2 (Real.sqrt_pos.2 hβ)
  have hroot1 : Real.sqrt (Real.sqrt β) ≤ 1 :=
    Real.sqrt_le_one.2 (Real.sqrt_le_one.2 hβ1)
  apply (b.diagonalMultiplier_norm_le _).trans
  apply finiteSpectralWeights_norm_le _ ((one_le_inv₀ hroot).2 hroot1)
  intro i
  have hs : Real.sqrt (Real.sqrt β) ≤ squeezingPositionScale (d i) :=
    Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hgap i))
  rw [abs_of_nonneg (inv_nonneg.mpr (squeezingPositionScale_nonneg (d i)))]
  exact (inv_le_inv₀ (hroot.trans_le hs) hroot).2 hs

theorem finiteSqueezingPositionTransform_lower_bound
    (b : HilbertBasis (Fin M ⊕ K) 𝕜 H) (d : Fin M → ℝ) (hd : ∀ i, d i < 1)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hgap : ∀ i, β ≤ 1 - d i) (f : H) :
    Real.sqrt (Real.sqrt β) * ‖f‖ ≤ ‖finiteSqueezingPositionTransform b d f‖ := by
  have hroot : 0 < Real.sqrt (Real.sqrt β) := Real.sqrt_pos.2 (Real.sqrt_pos.2 hβ)
  have hid := congrArg (fun T : H →L[𝕜] H => T f) (finiteSqueezingTransforms_comp b d hd).1
  change finiteSqueezingMomentumTransform b d (finiteSqueezingPositionTransform b d f) = f at hid
  have h := (finiteSqueezingMomentumTransform b d).le_opNorm (finiteSqueezingPositionTransform b d f)
  rw [hid] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (finiteSqueezingMomentumTransform_norm_le b d hβ hβ1 hgap) (norm_nonneg _))
  have hm := mul_le_mul_of_nonneg_left h' hroot.le
  simpa only [← mul_assoc, mul_inv_cancel₀ hroot.ne', one_mul] using hm

theorem finiteSqueezingPositionTransform_isSymmetric
    (b : HilbertBasis (Fin M ⊕ K) 𝕜 H) (d : Fin M → ℝ) :
    (finiteSqueezingPositionTransform b d).IsSymmetric := by
  apply b.diagonalMultiplier_symmetric
  intro i
  change (starRingEnd 𝕜) (((Sum.elim (fun j => squeezingPositionScale (d j))
    (fun _ => 1) i : ℝ) : 𝕜)) = _
  exact RCLike.conj_ofReal _

theorem finiteSqueezingMomentumTransform_isSymmetric
    (b : HilbertBasis (Fin M ⊕ K) 𝕜 H) (d : Fin M → ℝ) :
    (finiteSqueezingMomentumTransform b d).IsSymmetric := by
  apply b.diagonalMultiplier_symmetric
  intro i
  change (starRingEnd 𝕜) (((Sum.elim (fun j => (squeezingPositionScale (d j))⁻¹)
    (fun _ => 1) i : ℝ) : 𝕜)) = _
  exact RCLike.conj_ofReal _

theorem finiteSqueezingPositionTransform_eq_self_of_orthogonal
    (b : HilbertBasis (Fin M ⊕ K) 𝕜 H) (d : Fin M → ℝ) (f : H)
    (hf : ∀ i : Fin M, inner 𝕜 (b (Sum.inl i)) f = 0) :
    finiteSqueezingPositionTransform b d f = f := by
  apply b.repr.injective
  ext i
  rw [finiteSqueezingPositionTransform, b.diagonalMultiplier_repr]
  cases i with
  | inl i =>
    have hz : b.repr f (Sum.inl i) = 0 := (b.repr_apply_apply f (Sum.inl i)).trans (hf i)
    rw [hz, mul_zero]
  | inr k =>
    change ((1 : ℝ) : 𝕜) * b.repr f (Sum.inr k) = _
    rw [RCLike.ofReal_one, one_mul]

theorem finiteSqueezingMomentumTransform_eq_self_of_orthogonal
    (b : HilbertBasis (Fin M ⊕ K) 𝕜 H) (d : Fin M → ℝ) (f : H)
    (hf : ∀ i : Fin M, inner 𝕜 (b (Sum.inl i)) f = 0) :
    finiteSqueezingMomentumTransform b d f = f := by
  apply b.repr.injective
  ext i
  rw [finiteSqueezingMomentumTransform, b.diagonalMultiplier_repr]
  cases i with
  | inl i =>
    have hz : b.repr f (Sum.inl i) = 0 := (b.repr_apply_apply f (Sum.inl i)).trans (hf i)
    rw [hz, mul_zero]
  | inr k =>
    change ((1 : ℝ) : 𝕜) * b.repr f (Sum.inr k) = _
    rw [RCLike.ofReal_one, one_mul]

end Spatial.Bosons

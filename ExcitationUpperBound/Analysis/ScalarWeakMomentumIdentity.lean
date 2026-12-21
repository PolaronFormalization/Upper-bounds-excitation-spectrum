module
public import StrongCoupling.Spatial.Analysis.SmoothTensorCore
public import ExcitationUpperBound.Analysis.CompactTestDerivatives

/-! The exact scalar bridge between ordinary weak coordinate derivatives and
the existing momentum graph convention P_j = -i D_j. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma scalarCompactTest_toLp (φ : CompactSchwartzTest) (e : ℂ) :
    (scalarSchwartzVector φ.val e).toLp 2 (volume : Measure Spatial.EuclideanSpace3) =
      e • CompactSchwartzTest.toLp 2 φ := by
  apply Lp.ext
  filter_upwards [(scalarSchwartzVector φ.val e).coeFn_toLp 2 volume,
    Lp.coeFn_smul e (CompactSchwartzTest.toLp 2 φ), CompactSchwartzTest.toLp_ae 2 φ]
    with x hx he hφ
  rw [hx, he, Pi.smul_apply, hφ, scalarSchwartzVector_apply]
  exact mul_comm _ _

lemma scalarCompactTest_momentum_toLp (φ : CompactSchwartzTest) (e : ℂ) (j : Fin 3) :
    (schwartzMomentumDerivative j (scalarSchwartzVector φ.val e)).toLp 2
        (volume : Measure Spatial.EuclideanSpace3) =
      ((-Complex.I) * e) • CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ) := by
  apply Lp.ext
  filter_upwards [(schwartzMomentumDerivative j (scalarSchwartzVector φ.val e)).coeFn_toLp 2 volume,
    Lp.coeFn_smul ((-Complex.I) * e)
      (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)),
    CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.coordinateDerivative j φ)]
    with x hx he hφ
  rw [hx, he, Pi.smul_apply, hφ, scalarSchwartzVector_momentum_apply,
    CompactSchwartzTest.coordinateDerivative_apply]
  simp only [smul_eq_mul]
  ring

/-- The factor `-i` belongs to the momentum output, with conjugation in the
first inner-product slot accounted for explicitly. -/
theorem weak_coordinate_identity_iff_weakMomentumIdentity (j : Fin 3)
    (u v : Spatial.OnePhonon) :
    (∀ φ : CompactSchwartzTest,
      ⟪CompactSchwartzTest.toLp 2 φ, v⟫_ℂ =
        -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ), u⟫_ℂ) ↔
      WeakMomentumIdentity j u ((-Complex.I) • v) := by
  have hI : (starRingEnd ℂ) Complex.I = -Complex.I := Complex.conj_I
  constructor
  · intro hw φ e
    let ψ := CompactSchwartzTest.ofSmoothScalarTest φ
    change ⟪(schwartzMomentumDerivative j (scalarSchwartzVector ψ.val e)).toLp 2 volume, u⟫_ℂ =
      ⟪(scalarSchwartzVector ψ.val e).toLp 2 volume, (-Complex.I) • v⟫_ℂ
    rw [scalarCompactTest_momentum_toLp, scalarCompactTest_toLp,
      inner_smul_left, inner_smul_left, inner_smul_right, hw ψ]
    simp only [map_mul, map_neg, hI, neg_neg]
    ring
  · intro hw φ
    let ψ := CompactSchwartzTest.ofSmoothScalarTest φ.toSmoothScalarTest
    have hψ : ψ = φ := CompactSchwartzTest.smoothScalarTestEquiv.left_inv φ
    have h := hw φ.toSmoothScalarTest (1 : ℂ)
    change ⟪(schwartzMomentumDerivative j (scalarSchwartzVector ψ.val 1)).toLp 2 volume, u⟫_ℂ =
      ⟪(scalarSchwartzVector ψ.val 1).toLp 2 volume, (-Complex.I) • v⟫_ℂ at h
    rw [hψ, scalarCompactTest_momentum_toLp, scalarCompactTest_toLp,
      inner_smul_left, inner_smul_left, inner_smul_right] at h
    simp only [map_neg, map_one, hI, neg_neg, mul_one, one_mul] at h
    have he := congrArg (fun z : ℂ => Complex.I * z) h
    simpa only [← mul_assoc, mul_neg, Complex.I_mul_I, neg_one_mul, neg_neg, one_mul] using he.symm


end Spatial.Analysis

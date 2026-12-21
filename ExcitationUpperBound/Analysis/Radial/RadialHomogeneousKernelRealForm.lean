import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelRealTests
import ExcitationUpperBound.Pekar.EllipticTesting
import ExcitationUpperBound.Pekar.UnitChoquardCrossTesting
import ExcitationUpperBound.Analysis.Riesz.RieszCoulombComposition

/-! The normalized real H¹ L₊ form. Its source is the actual L² Coulomb
source, so no formal or assumed operator replaces the nonlocal term. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- The sesquilinear test expression for the literal normalized L₊ equation. -/
def unitLinearizedTestPairing (h k : SobolevWeakSpace 1) : ℂ :=
  ⟪sobolevGradientCLM h, sobolevGradientCLM k⟫_ℂ +
    ⟪h.val (SobolevMultiIndex.zero 1), k.val (SobolevMultiIndex.zero 1)⟫_ℂ -
    ⟪pekarUnitLinearizedSource h, k.val (SobolevMultiIndex.zero 1)⟫_ℂ

/-- The real normalized H¹ form, with the exact V and 2Q C(Qh) terms. -/
def unitLinearizedRealForm (h k : SobolevRealWeakSpace 1) : ℝ :=
  (unitLinearizedTestPairing (SobolevRealWeakSpace.toComplex h)
    (SobolevRealWeakSpace.toComplex k)).re

lemma unitLinearizedSource_ae_real (h : SobolevRealWeakSpace 1) :
    ∀ᵐ x ∂volume, (pekarUnitLinearizedSource (SobolevRealWeakSpace.toComplex h) x).im = 0 := by
  have hC (x : Spatial.EuclideanSpace3) :
      (pekarUnitLinearizedCoulomb (SobolevRealWeakSpace.toComplex h) x).im = 0 := by
    unfold pekarUnitLinearizedCoulomb
    exact coulombPotential_ofReal_im _ x
  filter_upwards [pekarUnitLinearizedSource_ae (SobolevRealWeakSpace.toComplex h),
    SobolevRealWeakSpace.coordinate_ae_real h (SobolevMultiIndex.zero 1)] with x hx hy
  simp only [SobolevRealWeakSpace.toComplex_coordinate] at hx
  rw [hx]
  have htwo : (2 : ℂ).im = 0 := by norm_num
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im,
    pekarUnitChoquardPotential_im, pekarUnitChoquardRepresentative_im,
    hC, hy, htwo, mul_zero, zero_mul, add_zero]

lemma unitLinearizedTestPairing_real (h k : SobolevRealWeakSpace 1) :
    (unitLinearizedTestPairing (SobolevRealWeakSpace.toComplex h)
      (SobolevRealWeakSpace.toComplex k)).im = 0 := by
  have hg : (⟪sobolevGradientCLM (SobolevRealWeakSpace.toComplex h),
      sobolevGradientCLM (SobolevRealWeakSpace.toComplex k)⟫_ℂ).im = 0 := by
    rw [PiLp.inner_apply]
    change Complex.imCLM (∑ j : Fin 3,
      ⟪sobolevGradientCLM (SobolevRealWeakSpace.toComplex h) j,
        sobolevGradientCLM (SobolevRealWeakSpace.toComplex k) j⟫_ℂ) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [sobolevGradientCLM_apply, sobolevGradientCLM_apply]
    simp only [Complex.imCLM_apply, SobolevRealWeakSpace.toComplex_coordinate]
    exact L2.inner_im_eq_zero_of_ae_real _ _
      (SobolevRealWeakSpace.coordinate_ae_real h (sobolevFirstIndex j))
      (SobolevRealWeakSpace.coordinate_ae_real k (sobolevFirstIndex j))
  have hm := L2.inner_im_eq_zero_of_ae_real _ _
    (SobolevRealWeakSpace.coordinate_ae_real h (SobolevMultiIndex.zero 1))
    (SobolevRealWeakSpace.coordinate_ae_real k (SobolevMultiIndex.zero 1))
  have hs := L2.inner_im_eq_zero_of_ae_real _ _ (unitLinearizedSource_ae_real h)
    (SobolevRealWeakSpace.coordinate_ae_real k (SobolevMultiIndex.zero 1))
  change (_ + _ - _ : ℂ).im = 0
  rw [Complex.sub_im, Complex.add_im, hg]
  simp only [SobolevRealWeakSpace.toComplex_coordinate]
  rw [hm, hs]
  ring

lemma unitLinearizedTestPairing_eq_zero_of_form_null
    (h k : SobolevRealWeakSpace 1) (hk : unitLinearizedRealForm h k = 0) :
    unitLinearizedTestPairing (SobolevRealWeakSpace.toComplex h)
      (SobolevRealWeakSpace.toComplex k) = 0 := by
  apply Complex.ext
  · exact hk
  · exact unitLinearizedTestPairing_real h k

lemma unitLinearizedTestPairing_add (h k l : SobolevWeakSpace 1) :
    unitLinearizedTestPairing h (k + l) =
      unitLinearizedTestPairing h k + unitLinearizedTestPairing h l := by
  have hz : (k + l).val (SobolevMultiIndex.zero 1) =
      k.val (SobolevMultiIndex.zero 1) + l.val (SobolevMultiIndex.zero 1) := rfl
  unfold unitLinearizedTestPairing
  rw [map_add, hz, inner_add_right, inner_add_right, inner_add_right]
  ring

lemma unitLinearizedTestPairing_smul (h k : SobolevWeakSpace 1) (c : ℂ) :
    unitLinearizedTestPairing h (c • k) = c * unitLinearizedTestPairing h k := by
  have hz : (c • k).val (SobolevMultiIndex.zero 1) =
      c • k.val (SobolevMultiIndex.zero 1) := rfl
  unfold unitLinearizedTestPairing
  rw [map_smul, hz, inner_smul_right, inner_smul_right, inner_smul_right]
  ring

end Spatial.Analysis

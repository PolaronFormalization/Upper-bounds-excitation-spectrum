import ExcitationUpperBound.Analysis.Sobolev.SobolevFourierWeightedNorms

/-! Compact frequency tests have inverse transforms in every admitted weak graph. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

/-- Compact frequency support supplies weighted membership, rather than assuming it. -/
theorem exists_sobolevWeakSpace_inverse_compactFourier (m : ℕ) (φ : CompactSchwartzTest) :
    ∃ g : SobolevWeakSpace m,
      g.val (SobolevMultiIndex.zero m) =
        physicalFourierUnitary.symm (CompactSchwartzTest.toLp 2 φ) := by
  let u := physicalFourierUnitary.symm (CompactSchwartzTest.toLp 2 φ)
  have hF : physicalFourierUnitary u =ᵐ[volume] φ.val := by
    change physicalFourierUnitary (physicalFourierUnitary.symm _) =ᵐ[volume] _
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact CompactSchwartzTest.toLp_ae 2 φ
  have hc : Continuous (fun k : Spatial.EuclideanSpace3 =>
      (sobolevPolynomialWeight m k : ℂ) * φ.val k) :=
    (Complex.continuous_ofReal.comp (continuous_sobolevPolynomialWeight m)).mul φ.val.continuous
  have hs : HasCompactSupport (fun k : Spatial.EuclideanSpace3 =>
      (sobolevPolynomialWeight m k : ℂ) * φ.val k) := φ.property.mul_left
  have hp : MemLp (fun k : Spatial.EuclideanSpace3 =>
      (sobolevPolynomialWeight m k : ℂ) * φ.val k) 2 volume :=
    hc.memLp_of_hasCompactSupport hs
  apply (exists_sobolevWeakSpace_iff_weightedFourier m u).mpr
  exact hp.ae_eq ((Filter.EventuallyEq.symm hF).mono (fun k hk => congrArg
    (fun z : ℂ => (sobolevPolynomialWeight m k : ℂ) * z) hk))

end Spatial.Analysis

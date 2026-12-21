import ExcitationUpperBound.Analysis.RationalBoxNaturalBasis
import ExcitationUpperBound.Pekar.Hessian.HessianProjectionCompactness

/-! Complexification of the prescribed real rational-box basis, on the
original one-phonon carrier. Totality follows from actual real/imaginary
L² coordinates, not from an assumed complex basis. -/
noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace Topology ContDiff
namespace Spatial.Analysis

private lemma rationalFieldBasis_total
    (g : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3))
    (hg : ∀ j, ⟪rationalFieldBasis j, g⟫_ℝ = 0) : g = 0 := by
  have hz (N : ℕ) : rationalFieldProjection N g = 0 := by
    simp only [rationalFieldProjection, hessianRealFiniteProjection, hg, zero_smul, Finset.sum_const_zero]
  have ht := rationalFieldProjection_tendsto g
  simp_rw [hz] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

private lemma real_imag_field_decomposition (f : Spatial.OnePhonon) :
    f = hessianRealFieldInclusion (Complex.reCLM.compLpL 2 volume f) +
      Complex.I • hessianRealFieldInclusion (Complex.imCLM.compLpL 2 volume f) := by
  let a := Complex.reCLM.compLpL 2 (volume : Measure Spatial.EuclideanSpace3) f
  let b := Complex.imCLM.compLpL 2 (volume : Measure Spatial.EuclideanSpace3) f
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (hessianRealFieldInclusion a) (Complex.I • hessianRealFieldInclusion b),
    Lp.coeFn_smul Complex.I (hessianRealFieldInclusion b),
    hessianRealFieldInclusion_ae a, hessianRealFieldInclusion_ae b,
    Complex.reCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure Spatial.EuclideanSpace3)) f,
    Complex.imCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure Spatial.EuclideanSpace3)) f]
      with x hadd hsmul ha hb hre him
  change f x = (hessianRealFieldInclusion a + Complex.I • hessianRealFieldInclusion b) x
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hsmul]
  simp only [Pi.smul_apply]
  rw [ha, hb, hre, him]
  apply Complex.ext <;> simp [smul_eq_mul]

/-- The prescribed real basis is total also after canonical complexification. -/
lemma rationalFieldBasis_complex_total (f : Spatial.OnePhonon)
    (hf : ∀ j, ⟪hessianRealFieldInclusion (rationalFieldBasis j), f⟫_ℂ = 0) : f = 0 := by
  let a := Complex.reCLM.compLpL 2 (volume : Measure Spatial.EuclideanSpace3) f
  let b := Complex.imCLM.compLpL 2 (volume : Measure Spatial.EuclideanSpace3) f
  have hdecomp : f = hessianRealFieldInclusion a + Complex.I • hessianRealFieldInclusion b :=
    real_imag_field_decomposition f
  have hparts (j : ℕ) : ⟪rationalFieldBasis j, a⟫_ℝ = 0 ∧
      ⟪rationalFieldBasis j, b⟫_ℝ = 0 := by
    have hp := hf j
    rw [hdecomp, inner_add_right, inner_smul_right,
      hessianRealFieldInclusion_inner, hessianRealFieldInclusion_inner] at hp
    have hre := congrArg Complex.re hp
    have him := congrArg Complex.im hp
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, sub_zero, zero_sub,
      add_zero, Complex.zero_re] at hre
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, zero_add,
      add_zero, Complex.zero_im] at him
    exact ⟨hre, him⟩
  have ha := rationalFieldBasis_total a (fun j => (hparts j).1)
  have hb := rationalFieldBasis_total b (fun j => (hparts j).2)
  simpa only [ha, hb, map_zero, smul_zero, add_zero] using hdecomp

/-- A genuine complex Hilbert basis whose vectors are the prescribed real
rational-box Gram--Schmidt vectors, with the same increasing indices. -/
def rationalComplexHilbertBasis : HilbertBasis ℕ ℂ Spatial.OnePhonon :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_hessianRealFieldInclusion rationalFieldBasis orthonormal_rationalFieldBasis)
    (by
      apply le_antisymm
      · intro f hf
        change f = 0
        apply rationalFieldBasis_complex_total f
        intro j
        exact (Submodule.mem_orthogonal _ f).mp hf _ (Submodule.subset_span ⟨j, rfl⟩)
      · exact bot_le)

@[simp] lemma rationalComplexHilbertBasis_apply (j : ℕ) :
    rationalComplexHilbertBasis j = hessianRealFieldInclusion (rationalFieldBasis j) := by
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot
    (orthonormal_hessianRealFieldInclusion rationalFieldBasis orthonormal_rationalFieldBasis) _) j

/-- The complex P_N restricts to exactly the specified real P_N. -/
theorem rationalComplexProjection_real (N : ℕ)
    (f : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) :
    hessianFiniteProjection rationalComplexHilbertBasis N (hessianRealFieldInclusion f) =
      hessianRealFieldInclusion (rationalFieldProjection N f) := by
  rw [hessianFiniteProjection_apply]
  simp only [HilbertBasis.repr_apply_apply, rationalComplexHilbertBasis_apply]
  exact (hessianRealFieldInclusion_finiteProjection rationalFieldBasis N f).symm

/-- Actual response compactness now has no basis-existence parameter. -/
theorem isCompactOperator_hessianElectronResponse_rationalBasis
    (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (ψ : Spatial.EuclideanSpace3 → ℂ)
    (h1 : Integrable ψ (volume : Measure Spatial.EuclideanSpace3))
    (h2 : MemLp ψ 2 (volume : Measure Spatial.EuclideanSpace3))
    (h3 : MemLp ψ 3 (volume : Measure Spatial.EuclideanSpace3)) :
    IsCompactOperator (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3) :=
  isCompactOperator_hessianElectronResponse u hmass henergy r hr hpos hu ψ h1 h2 h3 rationalComplexHilbertBasis

end Spatial.Analysis

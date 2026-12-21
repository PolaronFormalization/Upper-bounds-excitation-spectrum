import StrongCoupling.Spatial.Fock.WeylCurveDerivative
import ExcitationUpperBound.Fock.Weyl.WeylNumberForms
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-! Exact Weyl Gaussian factors in a vacuum one-particle direction.

The proof uses the actual maximal annihilator, its Weyl commutation identity,
and the scalar differential equation for a Weyl matrix element. It does not
introduce a new Fock representation or assume a squeezing covariance theorem.
-/

noncomputable section
open scoped InnerProductSpace Topology

namespace Spatial.Bosons

theorem fiberOrdinaryAnnihilator_eq_half (f : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    fiberOrdinaryAnnihilator f u = ordinaryAnnihilationHalfMap f u := by
  rw [ordinaryAnnihilationHalfMap_apply]
  apply congrArg (Spatial.Bosons.ordinaryAnnihilation f)
  apply Subtype.ext
  exact (numberDomainEmbedding_apply (1/2) (by norm_num) u).symm

theorem annihilationHalf_creator_pairing (f : Spatial.Bosons.OneBoson) (u v : PhononNumberFormGraph) :
    inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u) (fiberOrdinaryCreator f v) =
      inner ℂ (ordinaryAnnihilationHalfMap f u) (numberDomainEmbedding (1/2) (by norm_num) v) := by
  have h := (annihilation_creation_pairing
    (Spatial.Bosons.sectorCreation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f))
    (Spatial.Bosons.sectorAnnihilation ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f))
    (Spatial.Bosons.sectorCreation_pairing ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f))
    (Spatial.Bosons.ordinaryAnnihilationRootInput f (fiberOrdinaryRootInputUnshifted u))
    ⟨(fiberOrdinaryRootInput v).val,
      creation_mem_shiftedRoot ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) (fiberOrdinaryRootInput v)⟩).symm
  change inner ℂ u.val (fiberOrdinaryCreator f v) = inner ℂ (fiberOrdinaryAnnihilator f u) v.val at h
  rw [fiberOrdinaryAnnihilator_eq_half] at h
  exact (congrArg₂ (inner ℂ) (numberDomainEmbedding_apply (1/2) (by norm_num) u) rfl).trans
    (h.trans (congrArg₂ (inner ℂ) rfl (numberDomainEmbedding_apply (1/2) (by norm_num) v).symm))

theorem weylLine_hasDerivAt_generator_on_orbit (f : Spatial.Bosons.OneBoson)
    (v : PhononNumberFormGraph) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Spatial.Bosons.weylUnitary (s • f) (numberDomainEmbedding (1/2) (by norm_num) v))
      (weylCurveGenerator f (weylWeightedMap (1/2) (by norm_num) (by norm_num) (t • f) v)) t := by
  have h := fieldOrbit_hasDerivAt ((-Complex.I) • f) v t
  have he : (fun s : ℝ => fieldOrbitValue ((-Complex.I) • f) s v) =
      (fun s : ℝ => Spatial.Bosons.weylUnitary (s • f) (numberDomainEmbedding (1/2) (by norm_num) v)) := by
    funext s
    rw [fieldOrbitValue_apply, weylCurve_rotation]
  rw [he] at h
  change HasDerivAt _ (weylCurveGenerator f (fieldOrbit ((-Complex.I) • f) t v)) t at h
  simpa only [fieldOrbit, weylCurve_rotation] using h

/-- Vacuum in a direction turns the Weyl matrix-element equation into the
scalar Gaussian ODE. This holds for arbitrary off-diagonal vectors. -/
theorem vacuumMode_weylLine_hasDerivAt (f : Spatial.Bosons.OneBoson)
    (u v : PhononNumberFormGraph)
    (hu : ordinaryAnnihilationHalfMap f u = 0)
    (hv : ordinaryAnnihilationHalfMap f v = 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u)
      (Spatial.Bosons.weylUnitary (s • f) (numberDomainEmbedding (1/2) (by norm_num) v)))
      (-(t : ℂ) * (‖f‖^2 : ℝ) * inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u)
        (Spatial.Bosons.weylUnitary (t • f) (numberDomainEmbedding (1/2) (by norm_num) v))) t := by
  let w := weylWeightedMap (1/2) (by norm_num) (by norm_num) (t • f) v
  have h := HasDerivAt.inner ℂ
    (hasDerivAt_const t (numberDomainEmbedding (1/2) (by norm_num) u))
    (weylLine_hasDerivAt_generator_on_orbit f v t)
  simp only [inner_zero_left, add_zero] at h
  have hgen : inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u) (weylCurveGenerator f w) =
      -(t : ℂ) * (‖f‖^2 : ℝ) * inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u)
        (Spatial.Bosons.weylUnitary (t • f) (numberDomainEmbedding (1/2) (by norm_num) v)) := by
    rw [weylCurveGenerator_creation_sub_annihilation, inner_sub_right,
      annihilationHalf_creator_pairing, hu, inner_zero_left,
      fiberOrdinaryAnnihilator_eq_half]
    dsimp only [w]
    rw [weylWeightedMap_annihilation_intertwine, hv, zero_add, map_smul,
      inner_smul_right]
    have hi : inner ℂ f (t • f) = (t : ℂ) * (‖f‖^2 : ℝ) := by
      calc
        _ = inner ℂ f ((t : ℂ) • f) := by congr 1
        _ = _ := by
          rw [inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
          rfl
    rw [hi]
    ring
  exact hgen ▸ h

private theorem gaussian_ode_value_one (a : ℝ) (F : ℝ → ℂ)
    (hF : ∀ t : ℝ, HasDerivAt F (-(t : ℂ)*(a : ℂ)*F t) t) :
    F 1 = Complex.exp (-(a : ℂ)/2) * F 0 := by
  let G : ℝ → ℂ := fun t => Complex.exp ((t^2*(a/2) : ℝ) : ℂ) * F t
  have hG : ∀ t, HasDerivAt G 0 t := by
    intro t
    have he := (((hasDerivAt_id t).pow 2).mul_const (a/2)).ofReal_comp.cexp
    have h := he.mul (hF t)
    convert h using 1
    · rfl
    · simp only [Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, mul_one]
      push_cast
      ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hG t).differentiableAt)
    (fun t => (hG t).deriv) 1 0
  dsimp only [G] at hc
  norm_num only [one_pow, one_mul, zero_pow (by norm_num : 2 ≠ 0), zero_mul,
    Complex.ofReal_zero, Complex.exp_zero] at hc
  have hcancel : Complex.exp (-(a : ℂ)/2) * Complex.exp ((a/2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.exp_add]
    have hz : -(a : ℂ)/2 + ((a/2 : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [hz, Complex.exp_zero]
  calc
    F 1 = (Complex.exp (-(a : ℂ)/2) * Complex.exp ((a/2 : ℝ) : ℂ)) * F 1 := by rw [hcancel, one_mul]
    _ = _ := by rw [mul_assoc, hc]

/-- Exact vacuum Gaussian, on the original physical Fock space and for
arbitrary off-diagonal number-form vectors. -/
theorem vacuumMode_weyl_pairing (f : Spatial.Bosons.OneBoson) (u v : PhononNumberFormGraph)
    (hu : ordinaryAnnihilationHalfMap f u = 0)
    (hv : ordinaryAnnihilationHalfMap f v = 0) :
    inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u)
      (Spatial.Bosons.weylUnitary f (numberDomainEmbedding (1/2) (by norm_num) v)) =
      (Real.exp (-‖f‖^2/2) : ℂ) *
        inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u)
          (numberDomainEmbedding (1/2) (by norm_num) v) := by
  have h := gaussian_ode_value_one (‖f‖^2)
    (fun t => inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u)
      (Spatial.Bosons.weylUnitary (t • f) (numberDomainEmbedding (1/2) (by norm_num) v)))
    (vacuumMode_weylLine_hasDerivAt f u v hu hv)
  simpa only [one_smul, zero_smul, weylCurve_zero_action, Complex.ofReal_exp,
    Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat] using h

/-- A vacuum mode factors off exactly from every orthogonal Weyl displacement. -/
theorem vacuumMode_weyl_pairing_split (f g : Spatial.Bosons.OneBoson) (hfg : inner ℂ f g = 0)
    (u v : PhononNumberFormGraph)
    (hu : ordinaryAnnihilationHalfMap f u = 0)
    (hv : ordinaryAnnihilationHalfMap f v = 0) :
    inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u)
      (Spatial.Bosons.weylUnitary (f+g) (numberDomainEmbedding (1/2) (by norm_num) v)) =
      (Real.exp (-‖f‖^2/2) : ℂ) *
        inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u)
          (Spatial.Bosons.weylUnitary g (numberDomainEmbedding (1/2) (by norm_num) v)) := by
  let w := weylWeightedMap (1/2) (by norm_num) (by norm_num) g v
  have hw : ordinaryAnnihilationHalfMap f w = 0 := by
    dsimp only [w]
    rw [weylWeightedMap_annihilation_intertwine, hv, hfg, zero_smul, add_zero, map_zero]
  have h := vacuumMode_weyl_pairing f u w hu hw
  have he : numberDomainEmbedding (1/2) (by norm_num) w =
      Spatial.Bosons.weylUnitary g (numberDomainEmbedding (1/2) (by norm_num) v) :=
    weylWeightedInput_embedding (1/2) (by norm_num) (by norm_num) g v
  rw [he] at h
  rw [weylCurve_factor, hfg, Complex.zero_im, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_smul]
  exact h

/-- A quantitative local comparison with the exact vacuum Gaussian. -/
theorem vacuumMode_weyl_pairing_error (f g : Spatial.Bosons.OneBoson) (hfg : inner ℂ f g = 0)
    (u v : PhononNumberFormGraph)
    (hu : ordinaryAnnihilationHalfMap f u = 0)
    (hv : ordinaryAnnihilationHalfMap f v = 0) :
    ‖inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u)
        (Spatial.Bosons.weylUnitary (f+g) (numberDomainEmbedding (1/2) (by norm_num) v)) -
      (Real.exp (-‖f‖^2/2) : ℂ) *
        inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u)
          (numberDomainEmbedding (1/2) (by norm_num) v)‖ ≤
      2 * Real.exp (-‖f‖^2/2) * ‖g‖ *
        ‖numberDomainEmbedding (1/2) (by norm_num) u‖ * ‖v‖ := by
  rw [vacuumMode_weyl_pairing_split f g hfg u v hu hv, ← mul_sub,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← inner_sub_right]
  have h := (norm_inner_le_norm (𝕜 := ℂ)
    (numberDomainEmbedding (1/2) (by norm_num) u)
    (Spatial.Bosons.weylUnitary g (numberDomainEmbedding (1/2) (by norm_num) v) -
      numberDomainEmbedding (1/2) (by norm_num) v)).trans
      (mul_le_mul_of_nonneg_left (weyl_increment_graph g v) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (by ring)

end Spatial.Bosons

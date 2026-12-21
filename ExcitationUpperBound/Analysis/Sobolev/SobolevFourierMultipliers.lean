import ExcitationUpperBound.Analysis.WeakCoordinateFourier
import ExcitationUpperBound.Analysis.Sobolev.SobolevCoordinateCriterion

/-! The actual finite weak Sobolev graph and its physical Fourier monomials.
No pointwise Fourier value is assigned to an arbitrary L2 class beyond its
chosen measurable representative, and all multiplier equalities are a.e. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped InnerProductSpace Topology
namespace Spatial.Analysis

/-- The physical derivative multiplier `(ik)^β`. -/
def sobolevFourierMonomial {m : ℕ} (β : SobolevMultiIndex m)
    (k : Spatial.EuclideanSpace3) : ℂ :=
  ∏ j : Fin 3, (Complex.I * (k j : ℂ)) ^ β.val j

@[simp] lemma sobolevFourierMonomial_zero (m : ℕ) (k : Spatial.EuclideanSpace3) :
    sobolevFourierMonomial (SobolevMultiIndex.zero m) k = 1 := by
  simp [sobolevFourierMonomial, SobolevMultiIndex.zero]

lemma sobolevFourierMonomial_increment {m : ℕ} (β : SobolevMultiIndex m) (j : Fin 3)
    (horder : β.degree + 1 ≤ m) (k : Spatial.EuclideanSpace3) :
    sobolevFourierMonomial (β.increment j horder) k =
      (Complex.I * (k j : ℂ)) * sobolevFourierMonomial β k := by
  classical
  simp only [sobolevFourierMonomial, SobolevMultiIndex.increment_apply, pow_add,
    Finset.prod_mul_distrib]
  have he : (∏ i : Fin 3, (Complex.I * (k i : ℂ)) ^ (if i = j then 1 else 0)) =
      Complex.I * (k j : ℂ) := by simp
  rw [he, mul_comm]

/-- Every admitted weak derivative has exactly its physical Fourier monomial. -/
theorem sobolevWeakSpace_fourier_ae {m : ℕ} (g : SobolevWeakSpace m)
    (β : SobolevMultiIndex m) :
    physicalFourierUnitary (g.val β) =ᵐ[volume]
      fun k => sobolevFourierMonomial β k *
        physicalFourierUnitary (g.val (SobolevMultiIndex.zero m)) k := by
  suffices hall : ∀ d : ℕ, ∀ β : SobolevMultiIndex m, β.degree = d →
      physicalFourierUnitary (g.val β) =ᵐ[volume]
        fun k => sobolevFourierMonomial β k *
          physicalFourierUnitary (g.val (SobolevMultiIndex.zero m)) k by
    exact hall β.degree β rfl
  intro d
  induction d with
  | zero =>
    intro β hβ
    have hz := β.eq_zero_of_degree_eq_zero hβ
    subst β
    exact Eventually.of_forall (fun k => by simp only [sobolevFourierMonomial_zero, one_mul])
  | succ d ih =>
    intro β hβ
    obtain ⟨j, hj⟩ := β.exists_positive_coordinate (by omega)
    let γ := β.decrement j
    have hdeg : γ.degree + 1 = β.degree := β.degree_decrement_add_one j hj
    have hγ : γ.degree = d := by omega
    have horder : γ.degree + 1 ≤ m := hdeg.trans_le β.property
    have hrec : γ.increment j horder = β := β.increment_decrement j hj horder
    have hd := (weak_coordinate_identity_iff_fourier j (g.val γ)
      (g.val (γ.increment j horder))).mp
        (sobolevWeakSpace_adjacent_identity g γ j horder)
    rw [hrec] at hd
    filter_upwards [hd, ih γ hγ] with k hk hprev
    rw [← hk, hprev, ← hrec, sobolevFourierMonomial_increment]
    ring

lemma memLp_sobolevFourierMonomial {m : ℕ} (g : SobolevWeakSpace m)
    (β : SobolevMultiIndex m) :
    MemLp (fun k => sobolevFourierMonomial β k *
      physicalFourierUnitary (g.val (SobolevMultiIndex.zero m)) k) 2 volume :=
  (Lp.memLp (physicalFourierUnitary (g.val β))).ae_eq (sobolevWeakSpace_fourier_ae g β)

/-- Construct the proposed derivative coordinates by the existing inverse unitary. -/
def sobolevFourierCoordinates (m : ℕ) (u : Spatial.OnePhonon)
    (h : ∀ β : SobolevMultiIndex m,
      MemLp (fun k => sobolevFourierMonomial β k * physicalFourierUnitary u k) 2 volume) :
    SobolevAmbient m :=
  WithLp.toLp 2 (fun β => physicalFourierUnitary.symm
    ((h β).toLp (fun k => sobolevFourierMonomial β k * physicalFourierUnitary u k)))

lemma sobolevFourierCoordinates_fourier_ae (m : ℕ) (u : Spatial.OnePhonon)
    (h : ∀ β : SobolevMultiIndex m,
      MemLp (fun k => sobolevFourierMonomial β k * physicalFourierUnitary u k) 2 volume)
    (β : SobolevMultiIndex m) :
    physicalFourierUnitary (sobolevFourierCoordinates m u h β) =ᵐ[volume]
      fun k => sobolevFourierMonomial β k * physicalFourierUnitary u k := by
  change physicalFourierUnitary (physicalFourierUnitary.symm ((h β).toLp _)) =ᵐ[volume] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (h β).coeFn_toLp

lemma sobolevFourierCoordinates_mem (m : ℕ) (u : Spatial.OnePhonon)
    (h : ∀ β : SobolevMultiIndex m,
      MemLp (fun k => sobolevFourierMonomial β k * physicalFourierUnitary u k) 2 volume) :
    sobolevFourierCoordinates m u h ∈ sobolevWeakGraph m := by
  apply mem_sobolevWeakGraph_of_adjacent_identities
  intro β j horder
  apply (weak_coordinate_identity_iff_fourier j _ _).mpr
  filter_upwards [sobolevFourierCoordinates_fourier_ae m u h β,
    sobolevFourierCoordinates_fourier_ae m u h (β.increment j horder)] with k hβ hn
  rw [hβ, hn, sobolevFourierMonomial_increment]
  ring

lemma sobolevFourierCoordinates_zeroth (m : ℕ) (u : Spatial.OnePhonon)
    (h : ∀ β : SobolevMultiIndex m,
      MemLp (fun k => sobolevFourierMonomial β k * physicalFourierUnitary u k) 2 volume) :
    sobolevFourierCoordinates m u h (SobolevMultiIndex.zero m) = u := by
  apply (physicalFourierUnitary (H := ℂ)).injective
  apply Lp.ext
  filter_upwards [sobolevFourierCoordinates_fourier_ae m u h (SobolevMultiIndex.zero m)]
    with k hk
  simpa only [sobolevFourierMonomial_zero, one_mul] using hk

/-- Exact graph membership, expressed on the existing zeroth L2 coordinate. -/
theorem exists_sobolevWeakSpace_iff_fourier_moments (m : ℕ) (u : Spatial.OnePhonon) :
    (∃ g : SobolevWeakSpace m, g.val (SobolevMultiIndex.zero m) = u) ↔
      ∀ β : SobolevMultiIndex m,
        MemLp (fun k => sobolevFourierMonomial β k * physicalFourierUnitary u k) 2 volume := by
  constructor
  · rintro ⟨g, hg⟩ β
    simpa only [hg] using memLp_sobolevFourierMonomial g β
  · intro h
    exact ⟨⟨sobolevFourierCoordinates m u h, sobolevFourierCoordinates_mem m u h⟩,
      sobolevFourierCoordinates_zeroth m u h⟩


/-- The real coordinate monomial used in the moment criterion. -/
def sobolevCoordinateMonomial {m : ℕ} (β : SobolevMultiIndex m)
    (k : Spatial.EuclideanSpace3) : ℝ := ∏ j : Fin 3, (k j) ^ β.val j

lemma continuous_sobolevCoordinateMonomial {m : ℕ} (β : SobolevMultiIndex m) :
    Continuous (sobolevCoordinateMonomial β) := by
  unfold sobolevCoordinateMonomial
  fun_prop

lemma continuous_sobolevFourierMonomial {m : ℕ} (β : SobolevMultiIndex m) :
    Continuous (sobolevFourierMonomial β) := by
  unfold sobolevFourierMonomial
  fun_prop

lemma norm_sobolevFourierMonomial {m : ℕ} (β : SobolevMultiIndex m)
    (k : Spatial.EuclideanSpace3) :
    ‖sobolevFourierMonomial β k‖ = ‖(sobolevCoordinateMonomial β k : ℂ)‖ := by
  simp [sobolevFourierMonomial, sobolevCoordinateMonomial, norm_prod, norm_pow]

/-- The harmless phase in `(ik)^β` does not change square-integrability. -/
lemma memLp_coordinateMonomial_iff {m : ℕ} (β : SobolevMultiIndex m)
    (u : Spatial.OnePhonon) :
    MemLp (fun k => (sobolevCoordinateMonomial β k : ℂ) * physicalFourierUnitary u k) 2 volume ↔
      MemLp (fun k => sobolevFourierMonomial β k * physicalFourierUnitary u k) 2 volume := by
  have hR : AEStronglyMeasurable (fun k => (sobolevCoordinateMonomial β k : ℂ) *
      physicalFourierUnitary u k) volume :=
    (Complex.continuous_ofReal.comp (continuous_sobolevCoordinateMonomial β)).aestronglyMeasurable.mul
      (Lp.stronglyMeasurable (physicalFourierUnitary u)).aestronglyMeasurable
  have hI : AEStronglyMeasurable (fun k => sobolevFourierMonomial β k *
      physicalFourierUnitary u k) volume :=
    (continuous_sobolevFourierMonomial β).aestronglyMeasurable.mul
      (Lp.stronglyMeasurable (physicalFourierUnitary u)).aestronglyMeasurable
  have hn : ∀ᵐ k ∂volume,
      ‖sobolevFourierMonomial β k * physicalFourierUnitary u k‖ =
        ‖(sobolevCoordinateMonomial β k : ℂ) * physicalFourierUnitary u k‖ :=
    Eventually.of_forall (fun k => by rw [norm_mul, norm_mul, norm_sobolevFourierMonomial])
  exact ⟨fun h => h.congr_norm hI (Filter.EventuallyEq.symm hn), fun h => h.congr_norm hR hn⟩

/-- The source's phase-free coordinate-moment criterion on the original L2 class. -/
theorem exists_sobolevWeakSpace_iff_coordinate_moments (m : ℕ) (u : Spatial.OnePhonon) :
    (∃ g : SobolevWeakSpace m, g.val (SobolevMultiIndex.zero m) = u) ↔
      ∀ β : SobolevMultiIndex m,
        MemLp (fun k => (sobolevCoordinateMonomial β k : ℂ) * physicalFourierUnitary u k) 2 volume := by
  rw [exists_sobolevWeakSpace_iff_fourier_moments]
  exact forall_congr' (fun β => (memLp_coordinateMonomial_iff β u).symm)

end Spatial.Analysis

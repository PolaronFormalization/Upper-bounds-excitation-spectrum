import ExcitationUpperBound.Trial.Electron.ResidualElectronCoordinateIsometry

/-! The four actual Bochner L² components and their distributional identities,
reconstructed from the original scalar weak Sobolev graph. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal Topology
namespace Spatial.Analysis
variable {I R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

def pekarResidualSobolevCoordinates (u : lp (fun _ : I => SobolevWeakSpace 1) 2)
    (β : SobolevMultiIndex 1) : lp (fun _ : I => Spatial.OnePhonon) 2 :=
  ⟨fun j => (u j).val β, by
    apply (memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)).mpr
    have hs := (lp.memℓp u).summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
    simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hs ⊢
    exact hs.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j =>
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (u j).val β) 2)⟩

def pekarResidualGraphComponent {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => SobolevWeakSpace 1) 2) (β : SobolevMultiIndex 1) :
    Lp R 2 (volume : Measure Spatial.EuclideanSpace3) :=
  residualElectronCoordinateIsometry he (pekarResidualSobolevCoordinates u β)

theorem pekarResidualGraphComponent_hasSum {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => SobolevWeakSpace 1) 2) (β : SobolevMultiIndex 1) :
    HasSum (fun j => residualElectronBasisLift (e j) ((u j).val β))
      (pekarResidualGraphComponent he u β) :=
  residualElectronCoordinateIsometry_hasSum he (pekarResidualSobolevCoordinates u β)

theorem pekarResidualGraphComponent_norm_sq {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => SobolevWeakSpace 1) 2) (β : SobolevMultiIndex 1) :
    ‖pekarResidualGraphComponent he u β‖^2 = ∑' j, ‖(u j).val β‖^2 := by
  change ‖residualElectronCoordinateIsometry he (pekarResidualSobolevCoordinates u β)‖^2 = _
  rw [(residualElectronCoordinateIsometry he).norm_map]
  have h := lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
    (pekarResidualSobolevCoordinates u β)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,pekarResidualSobolevCoordinates] using h

/-- Weak derivatives are tested against every residual vector and every
original compact scalar test, with the unchanged conjugate-first convention. -/
theorem pekarResidualGraphComponent_weak_identity {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => SobolevWeakSpace 1) 2)
    (β : SobolevMultiIndex 1) (φ : CompactSchwartzTest) (r : R) :
    ⟪residualElectronBasisLift r (CompactSchwartzTest.toLp 2 φ),
      pekarResidualGraphComponent he u β⟫_ℂ =
      (-1:ℂ)^β.degree * ⟪residualElectronBasisLift r
        (CompactSchwartzTest.toLp 2 (sobolevTestDerivative β φ)),
        pekarResidualGraphComponent he u (SobolevMultiIndex.zero 1)⟫_ℂ := by
  have ha := (pekarResidualGraphComponent_hasSum he u β).mapL
    (innerSL ℂ (residualElectronBasisLift r (CompactSchwartzTest.toLp 2 φ)))
  have hb := ((pekarResidualGraphComponent_hasSum he u (SobolevMultiIndex.zero 1)).mapL
    (innerSL ℂ (residualElectronBasisLift r
      (CompactSchwartzTest.toLp 2 (sobolevTestDerivative β φ))))).mul_left ((-1:ℂ)^β.degree)
  have hterm (j : I) :
      ⟪residualElectronBasisLift r (CompactSchwartzTest.toLp 2 φ),
        residualElectronBasisLift (e j) ((u j).val β)⟫_ℂ =
      (-1:ℂ)^β.degree * ⟪residualElectronBasisLift r
        (CompactSchwartzTest.toLp 2 (sobolevTestDerivative β φ)),
        residualElectronBasisLift (e j) ((u j).val (SobolevMultiIndex.zero 1))⟫_ℂ := by
    rw [residualElectronBasisLift_inner,residualElectronBasisLift_inner,
      (mem_sobolevWeakGraph_iff (u j).val).mp (u j).property β φ]
    ring
  exact (ha.congr_fun (fun j => (hterm j).symm)).unique hb

/-- Parseval for the physical zeroth component is exactly the source mass. -/
theorem pekarResidualGraphComponent_mass {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    ‖pekarResidualGraphComponent he u (SobolevMultiIndex.zero 1)‖^2 = pekarResidualMassSq u :=
  pekarResidualGraphComponent_norm_sq he u _

/-- Parseval for all three actual derivative components. -/
theorem pekarResidualGraphComponent_kinetic {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    (∑ k : Fin 3, ‖pekarResidualGraphComponent he u (sobolevFirstIndex k)‖^2) =
      pekarResidualKineticEnergy u := by
  simp_rw [pekarResidualGraphComponent_norm_sq]
  unfold pekarResidualKineticEnergy sobolevGradientNorm
  simp_rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  have hs (k : Fin 3) : Summable (fun j : I => ‖(u j).val (sobolevFirstIndex k)‖^2) := by
    have hc := lp.memℓp (pekarResidualSobolevCoordinates u (sobolevFirstIndex k))
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,pekarResidualSobolevCoordinates] using
      hc.summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
  simp_rw [Fin.sum_univ_three]
  rw [((hs 0).add (hs 1)).tsum_add (hs 2),(hs 0).tsum_add (hs 1)]

/-- The actual scalar coefficient of a Bochner L² electron vector. -/
def residualElectronBasisCoefficient (e : R) :
    Lp R 2 (volume : Measure Spatial.EuclideanSpace3) →L[ℂ] Spatial.OnePhonon :=
  (innerSL ℂ e).compLpL 2 volume

theorem residualElectronBasisCoefficient_lift [DecidableEq I] (b : HilbertBasis I ℂ R)
    (i j : I) (u : Spatial.OnePhonon) :
    residualElectronBasisCoefficient (b i) (residualElectronBasisLift (b j) u) =
      if i=j then u else 0 := by
  classical
  apply Lp.ext
  filter_upwards [(innerSL ℂ (b i)).coeFn_compLpL (residualElectronBasisLift (b j) u),
    residualElectronBasisLift_ae (b j) u,
    Lp.coeFn_zero ℂ 2 (volume : Measure Spatial.EuclideanSpace3)] with x hp hl hz
  change residualElectronBasisCoefficient (b i) (residualElectronBasisLift (b j) u) x = _
  change residualElectronBasisCoefficient (b i) (residualElectronBasisLift (b j) u) x = _ at hp
  rw [hp,hl,innerSL_apply_apply,inner_smul_right,
    (orthonormal_iff_ite.mp b.orthonormal) i j]
  split_ifs with h
  · simp
  · simpa using hz.symm

theorem residualElectronBasisCoefficient_coordinateIsometry (b : HilbertBasis I ℂ R)
    (u : lp (fun _ : I => Spatial.OnePhonon) 2) (i : I) :
    residualElectronBasisCoefficient (b i) (residualElectronCoordinateIsometry b.orthonormal u) = u i := by
  classical
  have hs := (residualElectronCoordinateIsometry_hasSum b.orthonormal u).mapL
    (residualElectronBasisCoefficient (b i))
  have heach (j : I) : residualElectronBasisCoefficient (b i)
      (residualElectronBasisLift (b j) (u j)) = if j=i then u i else 0 := by
    rw [residualElectronBasisCoefficient_lift]
    by_cases h : j=i
    · subst j; simp
    · simp [h,Ne.symm h]
  have ht : HasSum (fun j : I => if j=i then u i else 0) (u i) := hasSum_ite_eq i (u i)
  exact (hs.congr_fun (fun j => (heach j).symm)).unique ht

/-- The actual pointwise Hilbert series has the prescribed scalar coefficients. -/
theorem pekarResidualVector_inner_ae [Countable I] (b : HilbertBasis I ℂ R)
    (u : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    ∀ᵐ x ∂volume, ∀ i : I, ⟪b i,pekarResidualVector b u x⟫_ℂ =
      (u i).val (SobolevMultiIndex.zero 1) x := by
  classical
  filter_upwards [pekarResidualDensity_hasSum_ae u] with x hx
  intro i
  have hs := (b.orthonormal.summable_smul_of_sq_norm_summable
    (fun j => (u j).val (SobolevMultiIndex.zero 1) x) hx.summable).hasSum.mapL (innerSL ℂ (b i))
  have ht (j : I) : ⟪b i,(u j).val (SobolevMultiIndex.zero 1) x • b j⟫_ℂ =
      if j=i then (u i).val (SobolevMultiIndex.zero 1) x else 0 := by
    rw [inner_smul_right,(orthonormal_iff_ite.mp b.orthonormal) i j]
    by_cases h : j=i
    · subst j; simp
    · simp [h,Ne.symm h]
  have hh : HasSum (fun j : I => if j=i then
      (u i).val (SobolevMultiIndex.zero 1) x else 0)
      ((u i).val (SobolevMultiIndex.zero 1) x) := hasSum_ite_eq i _
  exact (hs.congr_fun (fun j => (ht j).symm)).unique hh

/-- The reconstructed graph's zeroth component is the same actual vector
whose norm-square defines the density; no independent carrier is substituted. -/
theorem pekarResidualGraphComponent_zero_ae [Countable I] (b : HilbertBasis I ℂ R)
    (u : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    pekarResidualGraphComponent b.orthonormal u (SobolevMultiIndex.zero 1) =ᵐ[volume]
      pekarResidualVector b u := by
  have hcoord : ∀ᵐ x ∂volume, ∀ i : I,
      ⟪b i,pekarResidualGraphComponent b.orthonormal u (SobolevMultiIndex.zero 1) x⟫_ℂ =
        (u i).val (SobolevMultiIndex.zero 1) x := by
    apply ae_all_iff.mpr
    intro i
    have hclass := residualElectronBasisCoefficient_coordinateIsometry b
      (pekarResidualSobolevCoordinates u (SobolevMultiIndex.zero 1)) i
    have ha := (innerSL ℂ (b i)).coeFn_compLpL
      (pekarResidualGraphComponent b.orthonormal u (SobolevMultiIndex.zero 1))
    change residualElectronBasisCoefficient (b i)
      (pekarResidualGraphComponent b.orthonormal u (SobolevMultiIndex.zero 1)) = _ at hclass
    change residualElectronBasisCoefficient (b i)
      (pekarResidualGraphComponent b.orthonormal u (SobolevMultiIndex.zero 1)) =ᵐ[volume]
      (fun x => ⟪b i,pekarResidualGraphComponent b.orthonormal u (SobolevMultiIndex.zero 1) x⟫_ℂ) at ha
    rw [hclass] at ha
    exact ha.symm
  filter_upwards [hcoord,pekarResidualVector_inner_ae b u] with x hc hv
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [b.repr_apply_apply,b.repr_apply_apply,hc i,hv i]

/-- Scalar testing of an actual Bochner vector is the L² basis coefficient. -/
theorem residualElectronBasisCoefficient_pairing (r : R) (φ : Spatial.OnePhonon)
    (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ⟪residualElectronBasisLift r φ,U⟫_ℂ =
      ⟪φ,residualElectronBasisCoefficient r U⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [residualElectronBasisLift_ae r φ,(innerSL ℂ r).coeFn_compLpL U] with x hl hc
  change residualElectronBasisCoefficient r U x = ⟪r,U x⟫_ℂ at hc
  rw [hl,hc,inner_smul_left]
  simp only [innerSL_apply_apply,RCLike.inner_apply]
  ring

/-- Distributional H¹ identities on the four original Bochner L² components. -/
def ResidualElectronWeakGraph (G : SobolevMultiIndex 1 →
    Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) : Prop :=
  ∀ (β : SobolevMultiIndex 1) (φ : CompactSchwartzTest) (r : R),
    ⟪residualElectronBasisLift r (CompactSchwartzTest.toLp 2 φ),G β⟫_ℂ =
      (-1:ℂ)^β.degree * ⟪residualElectronBasisLift r
        (CompactSchwartzTest.toLp 2 (sobolevTestDerivative β φ)),G (SobolevMultiIndex.zero 1)⟫_ℂ

/-- The source coordinate model is equivalent to the actual vector weak graph,
with no hypothesis that its components already admit Sobolev coordinates. -/
theorem residualElectronWeakGraph_iff_coordinates (b : HilbertBasis I ℂ R)
    (G : SobolevMultiIndex 1 → Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ResidualElectronWeakGraph G ↔ ∃ u : lp (fun _ : I => SobolevWeakSpace 1) 2,
      ∀ β, pekarResidualGraphComponent b.orthonormal u β = G β := by
  constructor
  · intro hG
    let g : SobolevMultiIndex 1 → lp (fun _ : I => Spatial.OnePhonon) 2 := fun β =>
      Classical.choose (residualElectronCoordinateIsometry_surjective b (G β))
    have hg (β) : residualElectronCoordinateIsometry b.orthonormal (g β) = G β :=
      Classical.choose_spec (residualElectronCoordinateIsometry_surjective b (G β))
    have hcoeff (β) (j : I) : residualElectronBasisCoefficient (b j) (G β) = g β j := by
      rw [← hg β]
      exact residualElectronBasisCoefficient_coordinateIsometry b (g β) j
    let w : I → SobolevWeakSpace 1 := fun j =>
      ⟨WithLp.toLp 2 (fun β => g β j), by
        apply (mem_sobolevWeakGraph_iff _).mpr
        intro β φ
        have h := hG β φ (b j)
        simp_rw [residualElectronBasisCoefficient_pairing,hcoeff] at h
        exact h⟩
    have hw (j : I) : ‖w j‖^2 = ∑ β : SobolevMultiIndex 1, ‖g β j‖^2 :=
      sobolevWeakSpace_norm_sq 1 (w j)
    have hsum (β : SobolevMultiIndex 1) : Summable (fun j : I => ‖g β j‖^2) := by
      have h := (lp.memℓp (g β)).summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h
    have hfinite (s : Finset (SobolevMultiIndex 1)) :
        Summable (fun j : I => ∑ β ∈ s, ‖g β j‖^2) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert β s hβ ih =>
          simpa only [Finset.sum_insert hβ] using (hsum β).add ih
    have hws : Summable (fun j : I => ‖w j‖^2) := by
      simp_rw [hw]
      exact hfinite Finset.univ
    let u : lp (fun _ : I => SobolevWeakSpace 1) 2 := ⟨w, by
      apply (memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)).mpr
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hws⟩
    refine ⟨u,fun β => ?_⟩
    have hc : pekarResidualSobolevCoordinates u β = g β := by
      apply lp.ext
      funext j
      rfl
    unfold pekarResidualGraphComponent
    rw [hc,hg]
  · rintro ⟨u,hu⟩ β φ r
    rw [← hu β,← hu (SobolevMultiIndex.zero 1)]
    exact pekarResidualGraphComponent_weak_identity b.orthonormal u β φ r

end Spatial.Analysis

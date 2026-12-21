import ExcitationUpperBound.Analysis.CompactElectronTranslationDerivatives

/-! Bounded maps on the fiber commute with actual Bochner L¹ translations. -/

noncomputable section

namespace Spatial.Analysis

open MeasureTheory Filter

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem bochnerTranslationL1_map (A : H →L[ℂ] K) (y : Spatial.EuclideanSpace3)
    (F : Lp H 1 (volume : Measure Spatial.EuclideanSpace3)) :
    bochnerTranslationL1 y (A.compLpL 1 volume F) =
      A.compLpL 1 volume (bochnerTranslationL1 y F) := by
  apply Lp.ext
  have hp := (measurePreserving_add_right (volume : Measure Spatial.EuclideanSpace3) y).quasiMeasurePreserving
  filter_upwards [bochnerTranslationL1_ae y (A.compLpL 1 volume F),
    hp.ae (A.coeFn_compLpL F), A.coeFn_compLpL (bochnerTranslationL1 y F),
    bochnerTranslationL1_ae y F] with x ht hf hm he
  rw [ht, hf, hm, he]

/-- Translation derivatives pass through the original number-graph inclusion,
or any other bounded fiber map. -/
theorem bochnerTranslationL1_hasDerivAt_map (A : H →L[ℂ] K) (v : Spatial.EuclideanSpace3)
    (F D : Lp H 1 (volume : Measure Spatial.EuclideanSpace3))
    (hD : HasDerivAt (fun t : ℝ => bochnerTranslationL1 (t • v) F) D 0) :
    HasDerivAt (fun t : ℝ => bochnerTranslationL1 (t • v) (A.compLpL 1 volume F))
      (A.compLpL 1 volume D) 0 := by
  simp_rw [bochnerTranslationL1_map]
  exact ((A.compLpL 1 volume).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hD

/-- Multiplication by one fixed scalar L¹ function, as a bounded linear
map from the fiber to the original Bochner L¹ space. -/
def bochnerTensorL1 (f : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3)) :
    H →L[ℂ] Lp H 1 (volume : Measure Spatial.EuclideanSpace3) :=
  (ContinuousLinearMap.compLpL₂ 1 volume
    ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] H →L[ℂ] H).flip)).flip f

theorem bochnerTensorL1_ae (f : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3)) (u : H) :
    bochnerTensorL1 f u =ᵐ[volume] fun x => f x • u :=
  ((1 : ℂ →L[ℂ] ℂ).smulRight u).coeFn_compLpL f

theorem bochnerTensorL1_map (A : H →L[ℂ] K)
    (f : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3)) (u : H) :
    A.compLpL 1 volume (bochnerTensorL1 f u) = bochnerTensorL1 f (A u) := by
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL (bochnerTensorL1 f u), bochnerTensorL1_ae f u,
    bochnerTensorL1_ae f (A u)] with x hm hu hAu
  rw [hm, hu, hAu, map_smul]

theorem bochnerTensorL1_translation_hasDerivAt
    (f d : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3)) (v : Spatial.EuclideanSpace3)
    (hd : HasDerivAt (fun t : ℝ => bochnerTranslationL1 (t • v) f) d 0) (u : H) :
    HasDerivAt (fun t : ℝ => bochnerTranslationL1 (t • v) (bochnerTensorL1 f u))
      (bochnerTensorL1 d u) 0 :=
  bochnerTranslationL1_hasDerivAt_map ((1 : ℂ →L[ℂ] ℂ).smulRight u) v f d hd

end Spatial.Analysis

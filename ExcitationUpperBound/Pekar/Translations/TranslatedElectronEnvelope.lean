import ExcitationUpperBound.Pekar.Electron.ElectronIntegrableDerivatives
import ExcitationUpperBound.Analysis.Sobolev.SobolevCutoffOperator
import ExcitationUpperBound.Analysis.Sobolev.SobolevTranslations
import ExcitationUpperBound.Analysis.CompactDifferentiableSobolev
import ExcitationUpperBound.Analysis.Translation.SpatialCutoffUniformWords

/-! An integrable exterior envelope for the actual translated, localized
Pekar electron. Its harmless exp(aR) factor is absorbed by the physical
exterior Gaussian at the matched radius R=α. -/

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology BigOperators
set_option maxRecDepth 4000
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
namespace Spatial.Analysis

/-- The literal localized translated electron in the existing weak H¹ graph. -/
def pekarTranslatedCutoffElectron (R : ℝ) (hR : 0<R) (y : Spatial.EuclideanSpace3) : SobolevWeakSpace 1 :=
  sobolevCutoffOperator 1 R hR (sobolevTranslation 1 y pekarCenteredMinimizer)

def pekarTranslatedCutoffRepresentative (R : ℝ) (y x : Spatial.EuclideanSpace3) : ℂ :=
  (spatialCutoff R x : ℂ)*pekarCenteredRepresentative (x-y)

theorem pekarTranslatedCutoffRepresentative_contDiff (R : ℝ) (y : Spatial.EuclideanSpace3) :
    ContDiff ℝ ∞ (pekarTranslatedCutoffRepresentative R y) :=
  (contDiff_complex_spatialCutoff R).mul
    (pekarCenteredRepresentative_contDiff.comp (contDiff_id.sub contDiff_const))

theorem pekarTranslatedCutoffRepresentative_support (R : ℝ) (hR : 0<R) (y : Spatial.EuclideanSpace3) :
    tsupport (pekarTranslatedCutoffRepresentative R y)⊆Metric.closedBall 0 (2*R) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  change pekarTranslatedCutoffRepresentative R y x≠0 at hx
  by_contra hn
  have hb : 2*R≤‖x‖ := by
    simp only [Metric.mem_closedBall,dist_zero_right] at hn
    exact (lt_of_not_ge hn).le
  exact hx (by simp [pekarTranslatedCutoffRepresentative,spatialCutoff_eq_zero hR hb])

theorem pekarTranslatedCutoffRepresentative_compact (R : ℝ) (hR : 0<R) (y : Spatial.EuclideanSpace3) :
    HasCompactSupport (pekarTranslatedCutoffRepresentative R y) :=
  (isCompact_closedBall (0:Spatial.EuclideanSpace3) (2*R)).of_isClosed_subset
    (isClosed_tsupport _) (pekarTranslatedCutoffRepresentative_support R hR y)

theorem pekarTranslatedCutoffElectron_ae (R : ℝ) (hR : 0<R) (y : Spatial.EuclideanSpace3) :
    (pekarTranslatedCutoffElectron R hR y).val (SobolevMultiIndex.zero 1)=ᵐ[volume]
      pekarTranslatedCutoffRepresentative R y := by
  change (sobolevCutoff 1 R hR (sobolevTranslation 1 y pekarCenteredMinimizer)).val _ =ᵐ[volume] _
  rw [sobolevCutoff_zeroth,sobolevTranslation_zeroth]
  have hp := (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) y).quasiMeasurePreserving.ae
    pekarCenteredRepresentative_ae
  filter_upwards [cutoffLp_ae 2 R (lpTranslation 2 y
      (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))),
    lpTranslation_ae 2 y (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)),hp]
    with x hc ht hψ
  rw [hc]
  change (spatialCutoff R x : ℂ)*(lpTranslation 2 y
    (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))) x=_
  rw [ht,hψ]
  rfl

theorem pekarTranslatedCutoffElectron_eq_classical (R : ℝ) (hR : 0<R) (y : Spatial.EuclideanSpace3) :
    pekarTranslatedCutoffElectron R hR y=
      compactDifferentiableToSobolev
        ((pekarTranslatedCutoffRepresentative_contDiff R y).of_le (by simp))
        (pekarTranslatedCutoffRepresentative_compact R hR y) := by
  apply sobolevWeakSpace_zeroth_injective 1
  change (pekarTranslatedCutoffElectron R hR y).val (SobolevMultiIndex.zero 1)=
    (compactDifferentiableToSobolev _ _).val (SobolevMultiIndex.zero 1)
  rw [compactDifferentiableToSobolev_zeroth]
  apply Lp.ext
  exact (pekarTranslatedCutoffElectron_ae R hR y).trans (MemLp.coeFn_toLp _).symm

theorem pekarTranslatedCutoffRepresentative_first (R : ℝ) (y x : Spatial.EuclideanSpace3) (j : Fin 3) :
    fderiv ℝ (pekarTranslatedCutoffRepresentative R y) x (momentumAxis j)=
      coordinateWordDerivative [j] (fun z => (spatialCutoff R z : ℂ)) x*
        pekarCenteredRepresentative (x-y)+
      (spatialCutoff R x : ℂ)*coordinateWordDerivative [j] pekarCenteredRepresentative (x-y) := by
  have hc := ((contDiff_complex_spatialCutoff R).differentiable (by simp) x).hasFDerivAt
  have hp := ((pekarCenteredRepresentative_contDiff.differentiable (by simp)) (x-y)).hasFDerivAt
  have ht := hp.comp x ((hasFDerivAt_id x).sub_const y)
  have hm := hc.mul ht
  have he := congrArg (fun T : Spatial.EuclideanSpace3 →L[ℝ] ℂ => T (momentumAxis j)) hm.fderiv
  have hfn : ((fun z => (spatialCutoff R z : ℂ))*
      (fun z => pekarCenteredRepresentative (id z-y)))=
      pekarTranslatedCutoffRepresentative R y := by
    funext z
    rfl
  simp only [Function.comp_def] at he
  rw [hfn] at he
  have he' : fderiv ℝ (pekarTranslatedCutoffRepresentative R y) x (momentumAxis j)=
      (spatialCutoff R x : ℂ)*fderiv ℝ pekarCenteredRepresentative (x-y) (momentumAxis j)+
      pekarCenteredRepresentative (x-y)*
        fderiv ℝ (fun z => (spatialCutoff R z : ℂ)) x (momentumAxis j) := by
    simpa only [Function.comp_def,id_eq,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,smul_eq_mul,coordinateWordDerivative,List.map_cons,List.map_nil,
    ContDiff.directionWordDerivative] using he
  rw [he']
  change _=fderiv ℝ (fun z => (spatialCutoff R z : ℂ)) x (momentumAxis j)*
    pekarCenteredRepresentative (x-y)+
    (spatialCutoff R x : ℂ)*fderiv ℝ pekarCenteredRepresentative (x-y) (momentumAxis j)
  ring

/-- A single half of the electron exponential supplies an integrable
translation envelope, while the other half keeps an L² electron norm. -/
theorem localizedExponential_split {a R : ℝ} (ha : 0≤a)
    (y x : Spatial.EuclideanSpace3) (hx : ‖x‖≤2*R) :
    Real.exp (-a*‖x-y‖)≤
      (Real.exp (a*R)*Real.exp (-(a/2)*‖y‖))*Real.exp (-(a/2)*‖x-y‖) := by
  have hn : ‖y‖≤‖x‖+‖x-y‖ := by
    have h := norm_sub_le x (x-y)
    simpa only [sub_sub_cancel] using h
  rw [← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [hx,hn,mul_nonneg ha (show 0≤2*R+‖x-y‖-‖y‖ by linarith)]

/-- The original localized electron also has a uniform local H¹ bound. -/
theorem pekarTranslatedCutoffElectron_norm_uniform (R : ℝ) (hR : 0<R) (hR1 : 1≤R)
    (y : Spatial.EuclideanSpace3) :
    ‖pekarTranslatedCutoffElectron R hR y‖≤sobolevCutoffUniformConstant 1*‖pekarCenteredMinimizer‖ := by
  exact ((sobolevCutoffOperator 1 R hR).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (sobolevCutoffOperator_uniform_norm 1 R hR hR1)
      (norm_nonneg _)).trans_eq (by rw [LinearIsometry.norm_map]))


/-- A fixed L² exponential majorant at half the electron decay rate. -/
def pekarHalfExponentialL2 : OnePhonon :=
  ((spatial_exp_neg_norm_memLp_two (half_pos pekarElectronDecayRate_pos)).ofReal).toLp
    (fun x : Spatial.EuclideanSpace3 => (Real.exp (-(pekarElectronDecayRate/2)*‖x‖) : ℂ))

theorem pekarHalfExponentialL2_ae : pekarHalfExponentialL2=ᵐ[volume]
    (fun x : Spatial.EuclideanSpace3 => (Real.exp (-(pekarElectronDecayRate/2)*‖x‖) : ℂ)) :=
  MemLp.coeFn_toLp _

/-- An L² norm estimate from the literal compact support and electron
exponential, with every spatial translation represented on the original L². -/
theorem localizedElectronExponential_norm {C R : ℝ} (hC : 0≤C)
    (y : Spatial.EuclideanSpace3) (f : OnePhonon)
    (hdecay : ∀ᵐ x ∂volume, ‖f x‖≤C*Real.exp (-pekarElectronDecayRate*‖x-y‖))
    (hsupport : ∀ᵐ x ∂volume, 2*R<‖x‖ → f x=0) :
    ‖f‖≤(C*‖pekarHalfExponentialL2‖)*Real.exp (pekarElectronDecayRate*R)*
      Real.exp (-(pekarElectronDecayRate/2)*‖y‖) := by
  have htrans := (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) y).quasiMeasurePreserving.ae
    pekarHalfExponentialL2_ae
  have hnorm : ‖f‖≤(C*Real.exp (pekarElectronDecayRate*R)*
      Real.exp (-(pekarElectronDecayRate/2)*‖y‖))*‖lpTranslation 2 y pekarHalfExponentialL2‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hdecay,hsupport,lpTranslation_ae 2 y pekarHalfExponentialL2,htrans]
      with x hd hs ht he
    rw [ht,he,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases hx : ‖x‖≤2*R
    · exact hd.trans ((mul_le_mul_of_nonneg_left
        (localizedExponential_split pekarElectronDecayRate_pos.le y x hx) hC).trans_eq (by ring))
    · rw [hs (lt_of_not_ge hx),norm_zero]
      positivity
  rw [LinearIsometry.norm_map] at hnorm
  exact hnorm.trans_eq (by ring)

/-- One constant controls the representative and its three genuine first
derivatives, independently of the cutoff radius and translation. -/
theorem pekarTranslatedCutoffRepresentative_exponential_bounds :
    ∃ C : ℝ, 0≤C ∧ ∀ R : ℝ, 1≤R → ∀ y x : Spatial.EuclideanSpace3,
      ‖pekarTranslatedCutoffRepresentative R y x‖≤C*Real.exp (-pekarElectronDecayRate*‖x-y‖) ∧
      ∀ j : Fin 3, ‖fderiv ℝ (pekarTranslatedCutoffRepresentative R y) x (momentumAxis j)‖≤
        C*Real.exp (-pekarElectronDecayRate*‖x-y‖) := by
  obtain ⟨C₀,hC₀,h₀⟩ := pekarElectronWord_exponential_bound []
  choose C₁ hC₁ h₁ using (fun j : Fin 3 => pekarElectronWord_exponential_bound [j])
  obtain ⟨M,hM,hcut⟩ := spatialCutoff_complex_word_bound 1
  let C := C₀+M*C₀+∑ j : Fin 3, C₁ j
  have hsum : 0≤∑ j : Fin 3, C₁ j := Finset.sum_nonneg (fun j _ => hC₁ j)
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨C,hC,fun R hR y x => ?_⟩
  have hc : ‖(spatialCutoff R x : ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (spatialCutoff_nonneg R x)]
    exact spatialCutoff_le_one R x
  have hval : ‖pekarTranslatedCutoffRepresentative R y x‖≤
      C₀*Real.exp (-pekarElectronDecayRate*‖x-y‖) := by
    change ‖(spatialCutoff R x : ℂ)*pekarCenteredRepresentative (x-y)‖≤_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (h₀ (x-y))
  refine ⟨hval.trans (mul_le_mul_of_nonneg_right
    (show C₀≤C by dsimp [C]; nlinarith only [mul_nonneg hM hC₀,hsum]) (Real.exp_pos _).le),fun j => ?_⟩
  have hM' : ‖coordinateWordDerivative [j] (fun z => (spatialCutoff R z : ℂ)) x‖≤M := by
    have hh := hcut R (zero_lt_one.trans_le hR) [j] rfl x
    rw [pow_one] at hh
    simpa only [pow_one,mul_one] using hh.trans
      (mul_le_mul_of_nonneg_left ((inv_le_one₀ (zero_lt_one.trans_le hR)).mpr hR) hM)
  have hder : ‖fderiv ℝ (pekarTranslatedCutoffRepresentative R y) x (momentumAxis j)‖≤
      (M*C₀+C₁ j)*Real.exp (-pekarElectronDecayRate*‖x-y‖) := by
    rw [pekarTranslatedCutoffRepresentative_first]
    apply (norm_add_le _ _).trans
    simp only [norm_mul]
    have hfirst := mul_le_mul hM' (h₀ (x-y)) (norm_nonneg _) hM
    change ‖coordinateWordDerivative [j] (fun z => (spatialCutoff R z : ℂ)) x‖*
      ‖pekarCenteredRepresentative (x-y)‖≤_ at hfirst
    have hsecond := (mul_le_of_le_one_left
      (norm_nonneg (coordinateWordDerivative [j] pekarCenteredRepresentative (x-y))) hc).trans (h₁ j (x-y))
    nlinarith only [hfirst,hsecond]
  apply hder.trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hj : C₁ j≤∑ k : Fin 3, C₁ k := Finset.single_le_sum (fun k _ => hC₁ k) (Finset.mem_univ j)
  dsimp [C]
  linarith

/-- The full original weak H¹ graph has an integrable translation envelope.
No norm on a newly invented electron carrier is used. -/
theorem pekarTranslatedCutoffElectron_exponential_envelope :
    ∃ C : ℝ, 0≤C ∧ ∀ (R : ℝ) (hR : 0<R), 1≤R → ∀ y : Spatial.EuclideanSpace3,
      ‖pekarTranslatedCutoffElectron R hR y‖≤
        C*Real.exp (pekarElectronDecayRate*R)*Real.exp (-(pekarElectronDecayRate/2)*‖y‖) := by
  obtain ⟨C,hC,hbounds⟩ := pekarTranslatedCutoffRepresentative_exponential_bounds
  refine ⟨(Fintype.card (SobolevMultiIndex 1):ℝ)*(C*‖pekarHalfExponentialL2‖),by positivity,?_⟩
  intro R hR hR1 y
  have houtside (x : Spatial.EuclideanSpace3) (hx : 2*R<‖x‖) :
      x∉tsupport (pekarTranslatedCutoffRepresentative R y) := by
    intro ht
    have hs := pekarTranslatedCutoffRepresentative_support R hR y ht
    simp only [Metric.mem_closedBall,dist_zero_right] at hs
    exact not_le_of_gt hx hs
  have hcoord (β : SobolevMultiIndex 1) :
      ‖(pekarTranslatedCutoffElectron R hR y).val β‖≤
        (C*‖pekarHalfExponentialL2‖)*Real.exp (pekarElectronDecayRate*R)*
          Real.exp (-(pekarElectronDecayRate/2)*‖y‖) := by
    apply localizedElectronExponential_norm hC y
    · obtain ⟨o,rfl⟩ := sobolevOrderOneIndexEquiv.surjective β
      cases o with
      | none =>
        change ∀ᵐ x ∂volume, ‖(pekarTranslatedCutoffElectron R hR y).val (SobolevMultiIndex.zero 1) x‖≤_
        filter_upwards [pekarTranslatedCutoffElectron_ae R hR y] with x hx
        rw [hx]
        exact (hbounds R hR1 y x).1
      | some j =>
        change ∀ᵐ x ∂volume, ‖(pekarTranslatedCutoffElectron R hR y).val (sobolevFirstIndex j) x‖≤_
        rw [pekarTranslatedCutoffElectron_eq_classical,compactDifferentiableToSobolev_first]
        filter_upwards [MemLp.coeFn_toLp
          (compactDifferentiable_coordinate_memLp_two
            ((pekarTranslatedCutoffRepresentative_contDiff R y).of_le (by simp))
            (pekarTranslatedCutoffRepresentative_compact R hR y) j)] with x hx
        rw [hx]
        exact (hbounds R hR1 y x).2 j
    · obtain ⟨o,rfl⟩ := sobolevOrderOneIndexEquiv.surjective β
      cases o with
      | none =>
        change ∀ᵐ x ∂volume, 2*R<‖x‖ → (pekarTranslatedCutoffElectron R hR y).val (SobolevMultiIndex.zero 1) x=0
        filter_upwards [pekarTranslatedCutoffElectron_ae R hR y] with x hx
        intro hfar
        rw [hx]
        exact image_eq_zero_of_notMem_tsupport (houtside x hfar)
      | some j =>
        change ∀ᵐ x ∂volume, 2*R<‖x‖ → (pekarTranslatedCutoffElectron R hR y).val (sobolevFirstIndex j) x=0
        rw [pekarTranslatedCutoffElectron_eq_classical,compactDifferentiableToSobolev_first]
        filter_upwards [MemLp.coeFn_toLp
          (compactDifferentiable_coordinate_memLp_two
            ((pekarTranslatedCutoffRepresentative_contDiff R y).of_le (by simp))
            (pekarTranslatedCutoffRepresentative_compact R hR y) j)] with x hx
        intro hfar
        rw [hx]
        exact image_eq_zero_of_notMem_tsupport
          (f := fun z : Spatial.EuclideanSpace3 => fderiv ℝ (pekarTranslatedCutoffRepresentative R y) z (momentumAxis j))
          (fun hs => houtside x hfar ((tsupport_fderiv_apply_subset ℝ (momentumAxis j)) hs))
  exact (sobolevWeakSpace_norm_le_sum 1 _).trans
    ((Finset.sum_le_sum (fun β _ => hcoord β)).trans_eq (by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring))

theorem pekarTranslatedCutoffElectron_integrable (R : ℝ) (hR : 0<R) (hR1 : 1≤R) :
    Integrable (fun y : Spatial.EuclideanSpace3 => ‖pekarTranslatedCutoffElectron R hR y‖) volume := by
  obtain ⟨C,hC,hbound⟩ := pekarTranslatedCutoffElectron_exponential_envelope
  have hc : Continuous (fun y : Spatial.EuclideanSpace3 => pekarTranslatedCutoffElectron R hR y) :=
    (sobolevCutoffOperator 1 R hR).continuous.comp (continuous_sobolevTranslation_orbit 1 pekarCenteredMinimizer)
  apply ((integrable_spatial_exp_neg_norm (half_pos pekarElectronDecayRate_pos)).const_mul
    (C*Real.exp (pekarElectronDecayRate*R))).mono' hc.norm.aestronglyMeasurable
  exact Eventually.of_forall (fun y => by
    simpa only [Real.norm_of_nonneg (norm_nonneg _),mul_assoc] using hbound R hR hR1 y)

end Spatial.Analysis

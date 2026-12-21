import StrongCoupling.Spatial.Occupation.FiniteModeDiagonalForm
import StrongCoupling.Spatial.Fock.WeylGraphContinuity
import ExcitationUpperBound.Bogoliubov.Modes.FiniteModeMatrixElements

/-! Exact number-form displacement on the ORIGINAL full Nhalf graph.
The strong-domain identity is extended through the existing dense exponential
core and existing continuous graph maps; no number-domain hypothesis is added. -/
noncomputable section
open Set
open scoped InnerProductSpace Topology
namespace Spatial.Bosons

theorem numberHalfExtended_energy (f : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    ‖numberHalfExtended f u‖^2 = ‖numberHalfMap u‖^2 +
      2*(⟪numberDomainEmbedding (1/2) (by norm_num) u,ordinaryAnnihilationHalfMap f u⟫_ℂ).re +
      ‖f‖^2*‖numberDomainEmbedding (1/2) (by norm_num) u‖^2 := by
  let i := numberDomainEmbedding (1/2) (by norm_num)
  let a := ordinaryAnnihilationHalfMap f
  let S : Set PhononNumberFormGraph := {v | ‖numberHalfExtended f v‖^2 =
    ‖numberHalfMap v‖^2+2*(⟪i v,a v⟫_ℂ).re+‖f‖^2*‖i v‖^2}
  have hp : Continuous (fun v : PhononNumberFormGraph => (⟪i v,a v⟫_ℂ).re) :=
    Complex.continuous_re.comp (i.continuous.inner (𝕜 := ℂ) a.continuous)
  have hr : Continuous (fun v : PhononNumberFormGraph =>
      ‖numberHalfMap v‖^2+2*(⟪i v,a v⟫_ℂ).re+‖f‖^2*‖i v‖^2) :=
    ((numberHalfMap.continuous.norm.pow 2).add (continuous_const.mul hp)).add
      (continuous_const.mul (i.continuous.norm.pow 2))
  have hclosed : IsClosed S := isClosed_eq ((numberHalfExtended f).continuous.norm.pow 2) hr
  have hdense : Dense S := numberHalfCore_dense.mono (by
    intro v hv
    let c : numberHalfCore := ⟨v,hv⟩
    let U : Spatial.Bosons.numberOperator.domain := ⟨i v,numberHalfCore_mem c⟩
    have he := weyl_half_square_on_number f U
    have hL : numberHalfExtended f v =
        Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (numberConjugationHalfInput (weylNumberInput f U)) :=
      numberHalfExtended_core f c
    have hN : numberConjugationHalfInput U = numberHalfWeightedInput v := by
      apply Subtype.ext
      rfl
    have hA : Spatial.Bosons.ordinaryAnnihilationRootInput f
        (numberConjugationFieldInput f (numberConjugationGraphInput U)) =
        Spatial.Bosons.ordinaryAnnihilationRootInput f (numberHalfWeightedInput v) := by
      apply Subtype.ext
      rfl
    rw [← hL,hN,hA] at he
    exact he)
  have hS : S = Set.univ := hclosed.closure_eq.symm.trans hdense.closure_eq
  exact show u ∈ S from hS.symm ▸ Set.mem_univ u

/-- The graph transport has precisely the original Weyl-transformed physical
vector and the original unscaled number-half action. -/
theorem weylWeightedMap_numberHalfMap (f : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    numberHalfMap (weylWeightedMap (1/2) (by norm_num) (by norm_num) f u) = numberHalfExtended f u := by
  have hi : numberDomainEmbedding (1/2) (by norm_num)
      (weylWeightedMap (1/2) (by norm_num) (by norm_num) f u) =
      Spatial.Bosons.weylUnitary f (numberDomainEmbedding (1/2) (by norm_num) u) :=
    weylWeightedInput_embedding (1/2) (by norm_num) (by norm_num) f u
  have hg := (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).mem_graph
    (numberHalfWeightedInput (weylWeightedMap (1/2) (by norm_num) (by norm_num) f u))
  change (numberDomainEmbedding (1/2) (by norm_num)
    (weylWeightedMap (1/2) (by norm_num) (by norm_num) f u),
    numberHalfMap (weylWeightedMap (1/2) (by norm_num) (by norm_num) f u)) ∈
      (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).graph at hg
  rw [hi] at hg
  exact (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).mem_graph_snd_inj hg (numberHalfExtended_graph f u) rfl

theorem weylWeightedMap_numberHalf_energy (f : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    ‖numberHalfMap (weylWeightedMap (1/2) (by norm_num) (by norm_num) f u)‖^2 =
      ‖numberHalfMap u‖^2 +
      2*(⟪numberDomainEmbedding (1/2) (by norm_num) u,ordinaryAnnihilationHalfMap f u⟫_ℂ).re +
      ‖f‖^2*‖numberDomainEmbedding (1/2) (by norm_num) u‖^2 := by
  rw [weylWeightedMap_numberHalfMap]
  exact numberHalfExtended_energy f u

/-- The full unshifted operator-domain statement, with no D(N) restriction. -/
theorem weyl_numberHalf_energy (f : Spatial.Bosons.OneBoson) (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (weylHalfInput f u)‖^2 =
      ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) u‖^2+
      2*(⟪u.val,Spatial.Bosons.ordinaryAnnihilation f (Spatial.Bosons.ordinaryAnnihilationRootInput f u)⟫_ℂ).re+
      ‖f‖^2*‖u.val‖^2 := by
  have h := numberHalfExtended_energy f (numberHalfGraphInput u)
  have hA : ordinaryAnnihilationHalfMap f (numberHalfGraphInput u) =
      Spatial.Bosons.ordinaryAnnihilation f (Spatial.Bosons.ordinaryAnnihilationRootInput f u) := by
    rw [ordinaryAnnihilationHalfMap_apply]
    apply congrArg (Spatial.Bosons.ordinaryAnnihilation f)
    apply Subtype.ext
    exact numberHalfGraphInput_embedding u
  rw [numberHalfGraphInput_value,numberHalfGraphInput_embedding,hA] at h
  rw [weylHalf_action]
  exact h

private theorem annihilationHalf_coherent (h g : Spatial.Bosons.OneBoson) :
    ordinaryAnnihilationHalfMap h (coherentExponentialWeighted (1/2) (by norm_num) g) =
      ⟪h,g⟫_ℂ • exponentialVector g := by
  rw [ordinaryAnnihilationHalfMap_apply]
  have hi : Spatial.Bosons.ordinaryAnnihilationRootInput h (numberHalfWeightedInput
      (coherentExponentialWeighted (1/2) (by norm_num) g)) =
      ordinaryAnnihilationAllInput h (coherentExponentialAll g) := by
    apply Subtype.ext
    change numberDomainEmbedding (1/2) (by norm_num)
      (coherentExponentialWeighted (1/2) (by norm_num) g) = exponentialVector g
    rw [numberDomainEmbedding_apply,coherentExponentialWeighted_ambient]
  rw [hi]
  exact exponentialVector_annihilation h g

/-- The existing coherent-vector intertwining extends by the EXISTING dense
number-form core through the original bounded graph maps. -/
theorem weylWeightedMap_annihilation_intertwine (f h : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    ordinaryAnnihilationHalfMap h (weylWeightedMap (1/2) (by norm_num) (by norm_num) f u) =
      Spatial.Bosons.weylUnitary f (ordinaryAnnihilationHalfMap h u+
        ⟪h,f⟫_ℂ • numberDomainEmbedding (1/2) (by norm_num) u) := by
  have heq : (ordinaryAnnihilationHalfMap h).comp (weylWeightedMap (1/2) (by norm_num) (by norm_num) f) =
      (Spatial.Bosons.weylUnitary f : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace).comp
        (ordinaryAnnihilationHalfMap h+⟪h,f⟫_ℂ • numberDomainEmbedding (1/2) (show (0:ℝ) ≤ 1/2 from by norm_num)) := by
    apply ContinuousLinearMap.ext_on numberHalfCore_dense
    rintro v ⟨g,rfl⟩
    change ordinaryAnnihilationHalfMap h (weylWeightedMap (1/2) (by norm_num) (by norm_num) f
      (coherentExponentialWeighted (1/2) (by norm_num) g)) =
      Spatial.Bosons.weylUnitary f (ordinaryAnnihilationHalfMap h (coherentExponentialWeighted (1/2) (by norm_num) g)+
        ⟪h,f⟫_ℂ • numberDomainEmbedding (1/2) (by norm_num)
          (coherentExponentialWeighted (1/2) (by norm_num) g))
    have hi : Spatial.Bosons.ordinaryAnnihilationRootInput h (numberHalfWeightedInput
        (weylWeightedMap (1/2) (by norm_num) (by norm_num) f
          (coherentExponentialWeighted (1/2) (by norm_num) g))) =
        weylCoherentAnnihilationInput f h g := by
      apply Subtype.ext
      change numberDomainEmbedding (1/2) (by norm_num)
        (weylWeightedMap (1/2) (by norm_num) (by norm_num) f
          (coherentExponentialWeighted (1/2) (by norm_num) g)) = Spatial.Bosons.weylUnitary f (exponentialVector g)
      have hb := weylWeightedInput_embedding (1/2) (by norm_num) (by norm_num) f
        (coherentExponentialWeighted (1/2) (by norm_num) g)
      exact hb.trans (congrArg (Spatial.Bosons.weylUnitary f) (by
        rw [numberDomainEmbedding_apply,coherentExponentialWeighted_ambient]))
    rw [ordinaryAnnihilationHalfMap_apply,hi,weyl_annihilation_coherent_intertwine,
      annihilationHalf_coherent,numberDomainEmbedding_apply,coherentExponentialWeighted_ambient,← add_smul]
  exact congrArg (fun T : PhononNumberFormGraph →L[ℂ] Spatial.Bosons.BosonicFockSpace => T u) heq

theorem weylWeightedMap_annihilation_conjugation (f h : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    (Spatial.Bosons.weylUnitary f).symm
      (ordinaryAnnihilationHalfMap h (weylWeightedMap (1/2) (by norm_num) (by norm_num) f u)) =
      ordinaryAnnihilationHalfMap h u+⟪h,f⟫_ℂ • numberDomainEmbedding (1/2) (by norm_num) u := by
  rw [weylWeightedMap_annihilation_intertwine,LinearIsometryEquiv.symm_apply_apply]

/-- Literal annihilation covariance on the full ORIGINAL Nhalf domain. -/
theorem weyl_annihilation_numberHalf_conjugation (f h : Spatial.Bosons.OneBoson)
    (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    (Spatial.Bosons.weylUnitary f).symm
      (Spatial.Bosons.ordinaryAnnihilation h (Spatial.Bosons.ordinaryAnnihilationRootInput h (weylHalfInput f u))) =
      Spatial.Bosons.ordinaryAnnihilation h (Spatial.Bosons.ordinaryAnnihilationRootInput h u)+⟪h,f⟫_ℂ • u.val := by
  have hc := weylWeightedMap_annihilation_conjugation f h (numberHalfGraphInput u)
  have hW : numberDomainEmbedding (1/2) (by norm_num)
      (weylWeightedMap (1/2) (by norm_num) (by norm_num) f (numberHalfGraphInput u)) =
      (weylHalfInput f u).val := by
    have he := weylWeightedInput_embedding (1/2) (by norm_num) (by norm_num) f (numberHalfGraphInput u)
    exact he.trans (congrArg (Spatial.Bosons.weylUnitary f) (numberHalfGraphInput_embedding u))
  have hA : ordinaryAnnihilationHalfMap h
      (weylWeightedMap (1/2) (by norm_num) (by norm_num) f (numberHalfGraphInput u)) =
      Spatial.Bosons.ordinaryAnnihilation h (Spatial.Bosons.ordinaryAnnihilationRootInput h (weylHalfInput f u)) := by
    rw [ordinaryAnnihilationHalfMap_apply]
    apply congrArg (Spatial.Bosons.ordinaryAnnihilation h)
    apply Subtype.ext
    exact hW
  have hB : ordinaryAnnihilationHalfMap h (numberHalfGraphInput u) =
      Spatial.Bosons.ordinaryAnnihilation h (Spatial.Bosons.ordinaryAnnihilationRootInput h u) := by
    rw [ordinaryAnnihilationHalfMap_apply]
    apply congrArg (Spatial.Bosons.ordinaryAnnihilation h)
    apply Subtype.ext
    exact numberHalfGraphInput_embedding u
  rw [hA,hB,numberHalfGraphInput_embedding] at hc
  exact hc

end Spatial.Bosons

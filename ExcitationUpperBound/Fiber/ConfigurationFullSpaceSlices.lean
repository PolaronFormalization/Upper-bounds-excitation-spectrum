import ExcitationUpperBound.Analysis.RealConfigurationFormGraphs
import ExcitationUpperBound.Analysis.RealConfigurationPhononFormGraphs
import StrongCoupling.Spatial.Energy.WeightedFullSpaceFormGraph
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The existing number-graph Bochner unitary, with the ORIGINAL full-space
form input. This is not a separately postulated configuration disintegration. -/
def originalNumberGraphFamily (u : Spatial.Bosons.FreeFormDomain) :
    Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (numberGraphBochnerUnitary volume Spatial.Bosons.Sector (1/2) (by norm_num)).symm (freeFormNumberMap u)

theorem originalNumberGraphFamily_embedding_ae (u : Spatial.Bosons.FreeFormDomain) :
    (fun x => numberDomainEmbedding (1/2) (by norm_num) (originalNumberGraphFamily u x)) =ᵐ[volume] u.val := by
  have he : numberGraphIncludeL2 volume Spatial.Bosons.Sector (1/2) (by norm_num) (originalNumberGraphFamily u)=u.val := by
    have h := numberGraphBochnerUnitary_inclusion volume Spatial.Bosons.Sector (1/2) (by norm_num) (originalNumberGraphFamily u)
    change (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from
      numberGraphBochnerUnitary volume Spatial.Bosons.Sector (1/2) (by norm_num)
        ((numberGraphBochnerUnitary volume Spatial.Bosons.Sector (1/2) (by norm_num)).symm (freeFormNumberMap u))).val=_ at h
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact h.symm.trans ((freeFormNumberMap_ambient u).trans (freeFormDomainInclusion_apply u))
  have hp : numberGraphIncludeL2 volume Spatial.Bosons.Sector (1/2) (by norm_num) (originalNumberGraphFamily u) =ᵐ[volume]
      (fun x => numberDomainInclusion Spatial.Bosons.Sector (1/2) (by norm_num) (originalNumberGraphFamily u x)) :=
    (numberDomainInclusion Spatial.Bosons.Sector (1/2) (by norm_num)).coeFn_compLp (originalNumberGraphFamily u)
  rw [he] at hp
  filter_upwards [hp] with x hx
  rw [numberDomainEmbedding_apply]
  rw [numberDomainInclusion_apply] at hx
  change (originalNumberGraphFamily u x).val=u.val x
  change u.val x=(originalNumberGraphFamily u x).val at hx
  exact hx.symm

theorem originalNumberGraphFamily_localization_ae
    (a : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
    (hb : ∀ n Y, |a n Y| ≤ 1)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
    (u : Spatial.Bosons.FreeFormDomain) :
    originalNumberGraphFamily (realConfigurationFormInput a ha hb hp u) =ᵐ[volume]
      (fun x => realConfigurationPhononFormInput a ha hb hp (originalNumberGraphFamily u x)) := by
  have hU := originalNumberGraphFamily_embedding_ae u
  have hV := originalNumberGraphFamily_embedding_ae (realConfigurationFormInput a ha hb hp u)
  have hM := amplify_ae volume (realConfigurationMultiplier a ha hb hp) u.val
  filter_upwards [hU,hV,hM] with x hx hy hm
  apply Subtype.ext
  have he : numberDomainEmbedding (1/2) (by norm_num)
      (originalNumberGraphFamily (realConfigurationFormInput a ha hb hp u) x)=
      numberDomainEmbedding (1/2) (by norm_num)
        (realConfigurationPhononFormInput a ha hb hp (originalNumberGraphFamily u x)) := by
    calc
      _ = (realConfigurationFormInput a ha hb hp u).val x := hy
      _ = realConfigurationMultiplier a ha hb hp (u.val x) := hm
      _ = realConfigurationMultiplier a ha hb hp
          (numberDomainEmbedding (1/2) (by norm_num) (originalNumberGraphFamily u x)) := congrArg _ hx.symm
      _ = _ := (realConfigurationPhononFormInput_embedding a ha hb hp _).symm
  rw [numberDomainEmbedding_apply,numberDomainEmbedding_apply] at he
  change (originalNumberGraphFamily (realConfigurationFormInput a ha hb hp u) x).val=
    (realConfigurationPhononFormInput a ha hb hp (originalNumberGraphFamily u x)).val at he
  exact he

end Spatial.Analysis

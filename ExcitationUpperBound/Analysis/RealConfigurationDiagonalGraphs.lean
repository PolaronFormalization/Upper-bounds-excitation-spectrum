import ExcitationUpperBound.Analysis.RealConfigurationMultipliers
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable (a : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
  (hb : ∀ n Y, |a n Y| ≤ 1)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)

/-- Any scalar sector diagonal commutes on its ORIGINAL maximal domain.
In particular this covers both N^(1/2) and (N+1)^(1/2). -/
theorem realConfigurationMultiplier_scalarDiagonal (c : ℕ → ℝ)
    (u : (Spatial.Bosons.scalarDiagonal Spatial.Bosons.Sector c).domain) :
    ∃ hM : realConfigurationMultiplier a ha hb hp u.val ∈ (Spatial.Bosons.scalarDiagonal Spatial.Bosons.Sector c).domain,
      Spatial.Bosons.scalarDiagonal Spatial.Bosons.Sector c ⟨realConfigurationMultiplier a ha hb hp u.val,hM⟩=
        realConfigurationMultiplier a ha hb hp (Spatial.Bosons.scalarDiagonal Spatial.Bosons.Sector c u) := by
  let M := realConfigurationMultiplier a ha hb hp
  let v := M (Spatial.Bosons.scalarDiagonal Spatial.Bosons.Sector c u)
  have hv (n : ℕ) : (c n:ℂ) • M u.val n=v n := by
    change (c n:ℂ) • sectorSpatialMultiplier (fun n Y => (a n Y:ℂ))
      (fun n => Complex.continuous_ofReal.measurable.comp (ha n))
      (fun n Y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb n Y)
      (fun n τ Y => congrArg Complex.ofReal (hp n τ Y)) n (u.val n)=_
    change _=sectorSpatialMultiplier (fun n Y => (a n Y:ℂ))
      (fun n => Complex.continuous_ofReal.measurable.comp (ha n))
      (fun n Y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb n Y)
      (fun n τ Y => congrArg Complex.ofReal (hp n τ Y)) n ((c n:ℂ) • u.val n)
    exact (map_smul _ _ _).symm
  have hM : M u.val ∈ (Spatial.Bosons.scalarDiagonal Spatial.Bosons.Sector c).domain := by
    change Memℓp (fun n => (c n:ℂ) • M u.val n) 2
    have he : (fun n => (c n:ℂ) • M u.val n)=(v : ∀ n, Spatial.Bosons.Sector n) := funext hv
    rw [he]
    exact v.property
  refine ⟨hM,?_⟩
  apply lp.ext
  funext n
  exact hv n

end Spatial.Analysis

import ExcitationUpperBound.Bogoliubov.OccupationForm
import StrongCoupling.Spatial.Occupation.FiniteModeCoordinates
import ExcitationUpperBound.Analysis.Forms.VariationalIsometry

/-! The source occupation form on the actual internal Fock subspace. Its
coordinates use the verified Hessian basis and original Fock occupation basis;
its number bounds refer to the original unscaled square-root number operator. -/
noncomputable section
open MeasureTheory Filter
open Spatial.Bosons
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis

abbrev pekarInternalFockSpace := complementOccupationFock pekarHessianComplexBasis

def pekarInternalFockCoordinates : pekarInternalFockSpace ≃ₗᵢ[ℂ] PekarOccupationHilbert :=
  complementOccupationCoordinates pekarHessianComplexBasis

/-- Ambient-norm physical form domain, inside the original internal Bosons. -/
def pekarInternalOccupationFormDomain : Submodule ℂ pekarInternalFockSpace :=
  pekarOccupationFormDomain.comap pekarInternalFockCoordinates.toLinearMap

/-- Keep the metric and scalar structures of form-domain isometries on the
same inherited inner-product parents used by SpatialVariational.minmaxValue. -/
private abbrev formDomainIsometry (E F : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] := E ≃ₗᵢ[ℂ] F

def pekarInternalOccupationDomainCoordinates :
    formDomainIsometry pekarInternalOccupationFormDomain pekarOccupationFormDomain where
  toFun u := ⟨pekarInternalFockCoordinates u.val,u.property⟩
  invFun v := ⟨pekarInternalFockCoordinates.symm v.val,by
    change pekarInternalFockCoordinates (pekarInternalFockCoordinates.symm v.val) ∈ pekarOccupationFormDomain
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact v.property⟩
  left_inv u := by
    apply Subtype.ext
    exact pekarInternalFockCoordinates.symm_apply_apply u.val
  right_inv v := by
    apply Subtype.ext
    exact pekarInternalFockCoordinates.apply_symm_apply v.val
  map_add' u v := by
    apply Subtype.ext
    exact map_add pekarInternalFockCoordinates u.val v.val
  map_smul' a u := by
    apply Subtype.ext
    exact map_smul pekarInternalFockCoordinates a u.val
  norm_map' u := pekarInternalFockCoordinates.norm_map u.val

/-- dΓ(S_int), defined by the blueprint's convergent occupation form through
its actual physical Fock coordinate equivalence. -/
def pekarInternalOccupationForm : Spatial.Operators.AlgebraicForm pekarInternalOccupationFormDomain :=
  (pekarOccupationEnergyForm.comp pekarInternalOccupationDomainCoordinates.toLinearMap).compl₂
    pekarInternalOccupationDomainCoordinates.toLinearMap

lemma pekarInternalOccupationForm_apply (u v : pekarInternalOccupationFormDomain) :
    pekarInternalOccupationForm u v = pekarOccupationEnergyForm
      (pekarInternalOccupationDomainCoordinates u) (pekarInternalOccupationDomainCoordinates v) := rfl

lemma pekarInternalOccupationForm_nonnegative (u : pekarInternalOccupationFormDomain) :
    0 ≤ SpatialVariational.energy pekarInternalOccupationForm u :=
  pekarOccupationEnergyForm_nonnegative (pekarInternalOccupationDomainCoordinates u)

lemma pekarInternalOccupationForm_hermitian (u v : pekarInternalOccupationFormDomain) :
    pekarInternalOccupationForm u v = star (pekarInternalOccupationForm v u) :=
  pekarOccupationEnergyForm_hermitian _ _

lemma pekarInternalOccupationForm_hasSum (u : pekarInternalOccupationFormDomain) :
    HasSum (fun m => pekarOccupationEnergy m * ‖pekarInternalFockCoordinates u.val m‖^2)
      (SpatialVariational.energy pekarInternalOccupationForm u) :=
  pekarOccupationEnergyForm_hasSum (pekarInternalOccupationDomainCoordinates u)

/-- The physical form domain is exactly the original N^(1/2) domain in the
internal closed Fock subspace. -/
theorem pekarInternalOccupation_domain_number_iff (u : pekarInternalFockSpace) :
    u ∈ pekarInternalOccupationFormDomain ↔ u.val ∈ (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain := by
  change pekarInternalFockCoordinates u ∈ pekarOccupationFormDomain ↔ _
  rw [mem_pekarOccupationFormDomain_iff,complementNumberHalf_domain_iff pekarHessianComplexBasis]
  simpa only [pekarOccupationNumber,pekarInternalFockCoordinates] using
    pekarOccupation_energy_number_summable_iff (pekarInternalFockCoordinates u)

def pekarInternalOccupationNumberInput :
    pekarInternalOccupationFormDomain →ₗ[ℂ] (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain where
  toFun u := ⟨u.val.val,(pekarInternalOccupation_domain_number_iff u.val).1 u.property⟩
  map_add' u v := by apply Subtype.ext; rfl
  map_smul' a u := by apply Subtype.ext; rfl

/-- The original physical N^(1/2), restricted along the proved form-domain inclusion. -/
def pekarInternalOccupationNumberHalfMap :
    pekarInternalOccupationFormDomain →ₗ[ℂ] Spatial.Bosons.BosonicFockSpace :=
  (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).toFun.comp pekarInternalOccupationNumberInput

lemma pekarInternalOccupationNumberHalfMap_apply (u : pekarInternalOccupationFormDomain) :
    pekarInternalOccupationNumberHalfMap u =
      Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (pekarInternalOccupationNumberInput u) := rfl

lemma pekarInternalOccupation_number_hasSum (u : pekarInternalOccupationFormDomain) :
    HasSum (fun m => (pekarOccupationNumber m : ℝ)*‖pekarInternalFockCoordinates u.val m‖^2)
      (‖pekarInternalOccupationNumberHalfMap u‖^2) := by
  change HasSum (fun m => (pekarOccupationNumber m : ℝ)*‖pekarInternalFockCoordinates u.val m‖^2)
    (‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (pekarInternalOccupationNumberInput u)‖^2)
  have h := complementNumberHalf_hasSum pekarHessianComplexBasis u.val
    (pekarInternalOccupationNumberInput u).property
  have hi : (⟨u.val.val,(pekarInternalOccupationNumberInput u).property⟩ :
      (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) = pekarInternalOccupationNumberInput u := by
    apply Subtype.ext
    rfl
  rw [hi] at h
  simpa only [pekarOccupationNumber,pekarInternalFockCoordinates] using h

/-- Exact source number-form bounds on actual internal Fock vectors. -/
theorem pekarInternalOccupationForm_number_bounds (u : pekarInternalOccupationFormDomain) :
    internalHessianFrequency * ‖pekarInternalOccupationNumberHalfMap u‖^2 ≤
      SpatialVariational.energy pekarInternalOccupationForm u ∧
    SpatialVariational.energy pekarInternalOccupationForm u ≤ ‖pekarInternalOccupationNumberHalfMap u‖^2 := by
  have h := pekarOccupationEnergyForm_number_bounds (pekarInternalOccupationDomainCoordinates u)
  change internalHessianFrequency *
    (∑' m, (pekarOccupationNumber m : ℝ)*‖pekarInternalFockCoordinates u.val m‖^2) ≤
      SpatialVariational.energy pekarInternalOccupationForm u ∧
    SpatialVariational.energy pekarInternalOccupationForm u ≤
      ∑' m, (pekarOccupationNumber m : ℝ)*‖pekarInternalFockCoordinates u.val m‖^2 at h
  rw [(pekarInternalOccupation_number_hasSum u).tsum_eq] at h
  exact h

/-- Complete graph coordinates for the physical energy form. -/
def pekarInternalOccupationGraphCoordinates :
    pekarInternalOccupationFormDomain ≃ₗ[ℂ] PekarOccupationHilbert :=
  pekarInternalOccupationDomainCoordinates.toLinearEquiv.trans pekarOccupationGraphCoordinates

lemma pekarInternalOccupationForm_graph_norm (u : pekarInternalOccupationFormDomain) :
    ‖u.val.val‖^2 + SpatialVariational.energy pekarInternalOccupationForm u =
      ‖pekarInternalOccupationGraphCoordinates u‖^2 := by
  have h := pekarOccupationEnergyForm_graph_norm (pekarInternalOccupationDomainCoordinates u)
  change ‖pekarInternalOccupationDomainCoordinates u‖^2 + SpatialVariational.energy pekarInternalOccupationForm u =
    ‖pekarInternalOccupationGraphCoordinates u‖^2 at h
  rw [pekarInternalOccupationDomainCoordinates.norm_map] at h
  exact h

theorem pekarInternalOccupationForm_graph_complete (u : ℕ → pekarInternalOccupationFormDomain)
    (hu : CauchySeq (fun n => pekarInternalOccupationGraphCoordinates (u n))) :
    ∃ v, Tendsto (fun n => pekarInternalOccupationGraphCoordinates (u n)) atTop
      (nhds (pekarInternalOccupationGraphCoordinates v)) := by
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete hu
  refine ⟨pekarInternalOccupationGraphCoordinates.symm f,?_⟩
  simpa only [LinearEquiv.apply_symm_apply] using hf

def pekarInternalOccupationSingle (m : PekarOccupation) (z : ℂ) : pekarInternalOccupationFormDomain :=
  pekarInternalOccupationDomainCoordinates.symm (pekarOccupationFormSingle m z)

/-- The core vectors are literally the normalized original internal Fock
occupation vectors, multiplied by their finite coordinate coefficients. -/
lemma pekarInternalOccupationSingle_fock (m : PekarOccupation) (z : ℂ) :
    (pekarInternalOccupationSingle m z).val.val =
      z • finiteModeBlockFamily pekarHessianComplexBasis 0 m := by
  have hc := congrArg Subtype.val (pekarInternalOccupationDomainCoordinates.apply_symm_apply
    (pekarOccupationFormSingle m z))
  change pekarInternalFockCoordinates (pekarInternalOccupationSingle m z).val = lp.single 2 m z at hc
  have he := complementOccupationCoordinates_embedding pekarHessianComplexBasis
    (pekarInternalOccupationSingle m z).val
  change finiteModeBlockMap pekarHessianComplexBasis 0
    (pekarInternalFockCoordinates (pekarInternalOccupationSingle m z).val) =
      (pekarInternalOccupationSingle m z).val.val at he
  rw [hc] at he
  have hs : (lp.single (E := fun _ : PekarOccupation => ℂ) 2 m z) = z • lp.single 2 m (1 : ℂ) := by
    simpa only [smul_eq_mul,mul_one] using
      lp.single_smul (E := fun _ : PekarOccupation => ℂ) 2 m z (1 : ℂ)
  rw [← he,hs,map_smul]
  congr 1
  convert finiteModeBlockMap_single pekarHessianComplexBasis 0 m using 1
  congr 1
  apply lp.ext
  funext q
  by_cases hq : q = m <;> simp [lp.single_apply,Pi.single_apply,hq]

def pekarInternalOccupationNumberCoordinates : pekarInternalOccupationFormDomain →ₗ[ℂ] PekarOccupationHilbert :=
  pekarOccupationNumberGraphCoordinates.comp pekarInternalOccupationDomainCoordinates.toLinearMap

/-- These are precisely the original physical number graph norms. -/
lemma pekarInternalOccupationNumberCoordinates_norm_sq (u : pekarInternalOccupationFormDomain) :
    ‖pekarInternalOccupationNumberCoordinates u‖^2 =
      ‖u.val.val‖^2 + ‖pekarInternalOccupationNumberHalfMap u‖^2 := by
  have h := pekarOccupationNumberGraphCoordinates_norm_sq (pekarInternalOccupationDomainCoordinates u)
  change ‖pekarInternalOccupationNumberCoordinates u‖^2 =
    ‖pekarInternalOccupationDomainCoordinates u‖^2 +
      ∑' m, (pekarOccupationNumber m : ℝ)*‖pekarInternalFockCoordinates u.val m‖^2 at h
  rw [pekarInternalOccupationDomainCoordinates.norm_map,(pekarInternalOccupation_number_hasSum u).tsum_eq] at h
  exact h

/-- Finite occupation vectors form an energy-graph core in actual internal Bosons. -/
theorem pekarInternalOccupationForm_finite_core (u : pekarInternalOccupationFormDomain) :
    HasSum (fun m => pekarInternalOccupationGraphCoordinates
      (pekarInternalOccupationSingle m (pekarInternalFockCoordinates u.val m)))
      (pekarInternalOccupationGraphCoordinates u) := by
  change HasSum (fun m => pekarOccupationGraphCoordinates
    (pekarInternalOccupationDomainCoordinates (pekarInternalOccupationDomainCoordinates.symm
      (pekarOccupationFormSingle m (pekarInternalFockCoordinates u.val m))))) _
  simp_rw [LinearIsometryEquiv.apply_symm_apply]
  exact pekarOccupationEnergyForm_finite_core (pekarInternalOccupationDomainCoordinates u)

/-- The same finite vectors are a core in the literal original number graph. -/
theorem pekarInternalOccupationNumber_finite_core (u : pekarInternalOccupationFormDomain) :
    HasSum (fun m => pekarInternalOccupationNumberCoordinates
      (pekarInternalOccupationSingle m (pekarInternalFockCoordinates u.val m)))
      (pekarInternalOccupationNumberCoordinates u) := by
  change HasSum (fun m => pekarOccupationNumberGraphCoordinates
    (pekarInternalOccupationDomainCoordinates (pekarInternalOccupationDomainCoordinates.symm
      (pekarOccupationFormSingle m (pekarInternalFockCoordinates u.val m))))) _
  simp_rw [LinearIsometryEquiv.apply_symm_apply]
  exact pekarOccupationNumberForm_finite_core (pekarInternalOccupationDomainCoordinates u)

theorem pekarInternalOccupationForm_minmax (n : ℕ) :
    SpatialVariational.minmaxValue (E := pekarInternalOccupationFormDomain) pekarInternalOccupationForm (n+1) = pekarOccupationLevel n := by
  have h := SpatialVariational.minmaxValue_eq_of_linearIsometryEquiv
    (E := pekarInternalOccupationFormDomain) (F := pekarOccupationFormDomain) pekarInternalOccupationForm
    pekarOccupationEnergyForm pekarInternalOccupationDomainCoordinates (fun _ => rfl) (n+1)
  exact h.symm.trans (pekarOccupationEnergyForm_minmax n)

/-- Manuscript one-based indexing. -/
theorem pekarInternalOccupationForm_minmax_one_based (n : ℕ) (hn : 1 ≤ n) :
    SpatialVariational.minmaxValue (E := pekarInternalOccupationFormDomain) pekarInternalOccupationForm n = pekarOccupationLevel (n-1) := by
  have h := pekarInternalOccupationForm_minmax (n-1)
  rw [Nat.sub_add_cancel hn] at h
  exact h

end Spatial.Analysis

import ExcitationUpperBound.Pekar.Electron.ElectronFockEnergyTensor
import ExcitationUpperBound.Pekar.Hessian.ResponseEigenColumns
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

lemma responseColumn_energy (i : Fin 3 ⊕ ℕ) :
    pekarElectronForm pekarCenteredMinimizer (responseColumn i).val=responseEigenvalueWeight i := by
  have h := congrArg Complex.re (responseColumn_gram i i)
  simpa only [if_pos rfl,ite_true,pekarElectronSesq_re_self,Complex.ofReal_re] using h

/-- Tensor Gram in the literal original electron energy form. -/
lemma pekarElectronFockEnergyTensor_inner_form {J : Type*} (b : HilbertBasis J ℂ Spatial.Bosons.BosonicFockSpace)
    (h k : pekarElectronOrthogonal pekarCenteredMinimizer) (v w : Spatial.Bosons.BosonicFockSpace) :
    ⟪pekarElectronFockEnergyTensor b h v,pekarElectronFockEnergyTensor b k w⟫_ℂ=
      pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
        h.val k.val*⟪v,w⟫_ℂ := by
  have he := pekarElectronEnergy_inner pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae h k
  exact (pekarElectronFockEnergyTensor_inner b h k v w).trans
    (congrArg (fun z : ℂ => z*inner ℂ v w) he)

/-- Normalized actual response columns give isometric Fock copies in the
specified energy space. The strictly positive ORIGINAL eigenvalues justify
the normalization, including the translation modes with eigenvalue one. -/
def pekarResponseTensorIsometry {J : Type*} (b : HilbertBasis J ℂ Spatial.Bosons.BosonicFockSpace)
    (i : Fin 3 ⊕ ℕ) : Spatial.Bosons.BosonicFockSpace →ₗᵢ[ℂ] PekarElectronFockEnergySpace J where
  toLinearMap :=
    ((((Real.sqrt (responseEigenvalueWeight i))⁻¹:ℝ):ℂ) •
      pekarElectronFockEnergyTensorMap b (responseColumn i)).toLinearMap
  norm_map' v := by
    change ‖(((Real.sqrt (responseEigenvalueWeight i))⁻¹:ℝ):ℂ) •
      pekarElectronFockEnergyTensor b (responseColumn i) v‖ = ‖v‖
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      pekarElectronFockEnergyTensor_norm,responseColumn_energy]
    have hp := Real.sqrt_pos.2 (responseEigenvalueWeight_pos i)
    rw [←mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]

/-- Different true response columns remain orthogonal even when their
Fock factors are not orthogonal, exactly as required by the source series. -/
theorem pekarResponseTensorIsometry_orthogonal {J : Type*} (b : HilbertBasis J ℂ Spatial.Bosons.BosonicFockSpace) :
    OrthogonalFamily ℂ (fun _ : Fin 3 ⊕ ℕ => Spatial.Bosons.BosonicFockSpace) (pekarResponseTensorIsometry b) := by
  intro i j hij v w
  change inner ℂ
    (((((Real.sqrt (responseEigenvalueWeight i))⁻¹:ℝ):ℂ)) •
      pekarElectronFockEnergyTensor b (responseColumn i) v)
    (((((Real.sqrt (responseEigenvalueWeight j))⁻¹:ℝ):ℂ)) •
      pekarElectronFockEnergyTensor b (responseColumn j) w)=0
  rw [inner_smul_left,inner_smul_right,pekarElectronFockEnergyTensor_inner_form,
    responseColumn_gram,if_neg hij]
  simp

end Spatial.Analysis

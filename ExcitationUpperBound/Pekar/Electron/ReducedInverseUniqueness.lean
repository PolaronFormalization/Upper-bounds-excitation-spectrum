import ExcitationUpperBound.Pekar.Electron.ReducedElectronRiesz
noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

lemma pekarElectronSesq_sub_left (u : SobolevWeakSpace 1) hmass henergy
    (h k z : SobolevWeakSpace 1) :
    pekarElectronSesq u hmass henergy (h-k) z=
      pekarElectronSesq u hmass henergy h z-pekarElectronSesq u hmass henergy k z := by
  have hn := pekarElectronSesq_smul_left u hmass henergy k z (-1:ℂ)
  simp only [neg_one_smul,star_neg,star_one,neg_one_mul] at hn
  rw [sub_eq_add_neg,pekarElectronSesq_add_left,hn,sub_eq_add_neg]

lemma pekarElectronSesq_sub_right (u : SobolevWeakSpace 1) hmass henergy
    (h k z : SobolevWeakSpace 1) :
    pekarElectronSesq u hmass henergy h (k-z)=
      pekarElectronSesq u hmass henergy h k-pekarElectronSesq u hmass henergy h z := by
  rw [←pekarElectronSesq_conj_symm u hmass henergy h (k-z),
    pekarElectronSesq_sub_left,star_sub,pekarElectronSesq_conj_symm,pekarElectronSesq_conj_symm]

/-- Uniqueness in the ORIGINAL orthogonal H1 energy domain follows from its
proved coercivity. It adds no invertibility or spectral premise. -/
theorem pekarReducedInverseH1_unique (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖^2=1)
    (henergy : pekarElectronEnergy u=pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x:ℂ)))
    (f : Spatial.OnePhonon) (z : SobolevWeakSpace 1) (hz : z ∈ pekarElectronOrthogonal u)
    (hspec : ∀ x : SobolevWeakSpace 1, x ∈ pekarElectronOrthogonal u →
      pekarElectronSesq u hmass henergy x z=⟪x.val (SobolevMultiIndex.zero 1),f⟫_ℂ) :
    z=pekarReducedInverseH1 u hmass henergy r hr hpos hu f := by
  let v := pekarReducedInverseH1 u hmass henergy r hr hpos hu f
  have hv : v ∈ pekarElectronOrthogonal u := pekarReducedInverseH1_mem u hmass henergy r hr hpos hu f
  have hd := (pekarElectronOrthogonal u).sub_mem hz hv
  have he : pekarElectronSesq u hmass henergy (z-v) (z-v)=0 := by
    rw [pekarElectronSesq_sub_right,hspec (z-v) hd,
      pekarReducedInverseH1_spec u hmass henergy r hr hpos hu f (z-v) hd,sub_self]
  have hzero : pekarElectronForm u (z-v)=0 := by
    rw [←pekarElectronSesq_re_self u hmass henergy,he]
    rfl
  obtain ⟨c,C,hc,hC,hbounds⟩ := exists_pekarElectronForm_h1_equivalence u hmass henergy r hr hpos hu
  have hlow := (hbounds (z-v) ((mem_pekarElectronOrthogonal u (z-v)).mp hd)).1
  rw [hzero] at hlow
  have hn : ‖z-v‖^2 ≤ 0 := (mul_le_mul_iff_right₀ hc).mp (by simpa only [mul_zero] using hlow)
  have hnorm : ‖z-v‖=0 := by nlinarith [norm_nonneg (z-v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end Spatial.Analysis

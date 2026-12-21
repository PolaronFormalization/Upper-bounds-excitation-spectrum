import ExcitationUpperBound.Analysis.Radial.OddSobolevCore

/-! Exact compact-core algebra for the two-sequence Sobolev product limit.
These are identities on the existing compact test carrier and graph embedding. -/
noncomputable section
namespace Spatial.Analysis
namespace CompactSchwartzTest

lemma mul_add (f g h : CompactSchwartzTest) :
    mul f (add g h) = add (mul f g) (mul f h) := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  simp only [mul_apply, add_apply]
  ring

lemma add_mul (f g h : CompactSchwartzTest) :
    mul (add f g) h = add (mul f h) (mul g h) := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  simp only [mul_apply, add_apply]
  ring

lemma mul_smul (c : ℂ) (f g : CompactSchwartzTest) :
    mul f (smul c g) = smul c (mul f g) := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  simp only [mul_apply, smul_apply]
  ring

lemma smul_mul (c : ℂ) (f g : CompactSchwartzTest) :
    mul (smul c f) g = smul c (mul f g) := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  simp only [mul_apply, smul_apply]
  ring

/-- The exact difference expansion, using only existing compact-test operations. -/
lemma product_difference (f f' g g' : CompactSchwartzTest) :
    add (mul f g) (smul (-1) (mul f' g')) =
      add (mul (add f (smul (-1) f')) g)
        (mul f' (add g (smul (-1) g'))) := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  simp only [mul_apply, smul_apply, add_apply]
  ring

end CompactSchwartzTest

lemma compactTestToSobolev_difference (m : ℕ) (f g : CompactSchwartzTest) :
    compactTestToSobolev m (CompactSchwartzTest.add f (CompactSchwartzTest.smul (-1) g)) =
      compactTestToSobolev m f - compactTestToSobolev m g := by
  rw [compactTestToSobolev_add, compactTestToSobolev_smul]
  simp only [neg_one_smul, sub_eq_add_neg]

/-- Product differences in the actual graph, suitable for two independent
compact-core approximating sequences. No continuity or norm estimate is assumed. -/
theorem compactTestToSobolev_product_difference (m : ℕ)
    (f f' g g' : CompactSchwartzTest) :
    compactTestToSobolev m (CompactSchwartzTest.mul f g) -
        compactTestToSobolev m (CompactSchwartzTest.mul f' g') =
      compactTestToSobolev m (CompactSchwartzTest.mul
        (CompactSchwartzTest.add f (CompactSchwartzTest.smul (-1) f')) g) +
      compactTestToSobolev m (CompactSchwartzTest.mul f'
        (CompactSchwartzTest.add g (CompactSchwartzTest.smul (-1) g'))) := by
  have h := congrArg (compactTestToSobolev m)
    (CompactSchwartzTest.product_difference f f' g g')
  simpa only [compactTestToSobolev_add, compactTestToSobolev_smul,
    neg_one_smul, ← sub_eq_add_neg] using h

end Spatial.Analysis

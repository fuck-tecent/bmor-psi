import Mathlib

theorem Conjectures.Goldbach.AntParamZsqrtdEvenDParityLaw : (by
  classical
  exact ∀ (k : ℤ) (z w : Zsqrtd (2 * k)),
    (z.norm % 2 = 0 ↔ z.re % 2 = 0) ∧
    (z.norm % 2 ≠ 0 → w.norm % 2 ≠ 0 → (z + w).re % 2 = 0)) := by
  intro k z w
  have hpar : ∀ u : Zsqrtd (2 * k), HMod.hMod u.norm (2 : ℤ) = 0 ↔ HMod.hMod u.re (2 : ℤ) = 0 := by
    intro u
    rw [Zsqrtd.norm_def]
    have hmul : HMod.hMod (u.re * u.re - 2 * k * u.im * u.im) (2 : ℤ) = HMod.hMod (u.re * u.re) (2 : ℤ) := by
      have hrew : u.re * u.re - 2 * k * u.im * u.im = u.re * u.re + 2 * (-(k * u.im * u.im)) := by ring
      rw [hrew, Int.add_mul_emod_self_left]
    rw [hmul, Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one u.re with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  refine ⟨hpar z, ?_⟩
  intro hz hw
  have hz' : HMod.hMod z.re (2 : ℤ) ≠ 0 := mt (hpar z).mpr hz
  have hw' : HMod.hMod w.re (2 : ℤ) ≠ 0 := mt (hpar w).mpr hw
  change HMod.hMod (z.re + w.re) (2 : ℤ) = 0
  omega

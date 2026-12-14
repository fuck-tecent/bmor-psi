import Mathlib

theorem Conjectures.Cuts.Refute343c20a37a28704b2fcc4d79 : ¬ (by
  classical
  exact ∀ z : GaussianInt,
    (∃ p q : GaussianInt, Prime p ∧ Prime q ∧ p + q = z) ↔ Even (z.re + z.im)) := by
  classical
  intro h
  have hnorm_ge : ∀ z : GaussianInt, 0 ≤ Zsqrtd.norm z := by
    intro z
    rw [Zsqrtd.norm_def]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have hunit_iff : ∀ z : GaussianInt, IsUnit z ↔ Zsqrtd.norm z = 1 := by
    intro z
    constructor
    · intro hz
      rcases hz.exists_right_inv with ⟨w, hw⟩
      have hmul : Zsqrtd.norm z * Zsqrtd.norm w = 1 := by
        rw [← Zsqrtd.norm_mul, hw, Zsqrtd.norm_one]
      have hz0 := hnorm_ge z
      have hz1 := Int.eq_one_or_neg_one_of_mul_eq_one hmul
      omega
    · intro h1
      rw [Zsqrtd.norm_def] at h1
      have hre_lo : -1 ≤ z.re := by nlinarith [sq_nonneg z.im]
      have hre_hi : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
      have him_lo : -1 ≤ z.im := by nlinarith [sq_nonneg z.re]
      have him_hi : z.im ≤ 1 := by nlinarith [sq_nonneg z.re]
      interval_cases hre : z.re <;> interval_cases him : z.im <;>
        first
        | omega
        | (refine isUnit_iff_exists_inv.mpr ⟨⟨z.re, -z.im⟩, ?_⟩; ext <;> simp [hre, him])
  have hp_irr : Irreducible (⟨1, 1⟩ : GaussianInt) := by
    refine ⟨?_, ?_⟩
    · rw [hunit_iff]
      simp [Zsqrtd.norm_def]
    · intro a b hab
      have hnm : Zsqrtd.norm a * Zsqrtd.norm b = 2 := by
        have := congr_arg Zsqrtd.norm hab
        rw [Zsqrtd.norm_mul] at this
        simpa [Zsqrtd.norm_def] using this.symm
      have ha0 := hnorm_ge a
      have hb0 := hnorm_ge b
      have ha_le : Zsqrtd.norm a ≤ 2 := by
        have hb1 : 1 ≤ Zsqrtd.norm b := by
          by_contra hlt
          have : Zsqrtd.norm b = 0 := by omega
          rw [this, mul_zero] at hnm
          omega
        nlinarith
      rw [hunit_iff, hunit_iff]
      interval_cases hval : Zsqrtd.norm a <;> omega
  have hq_irr : Irreducible (⟨1, 2⟩ : GaussianInt) := by
    refine ⟨?_, ?_⟩
    · rw [hunit_iff]
      simp [Zsqrtd.norm_def]
    · intro a b hab
      have hnm : Zsqrtd.norm a * Zsqrtd.norm b = 5 := by
        have := congr_arg Zsqrtd.norm hab
        rw [Zsqrtd.norm_mul] at this
        simpa [Zsqrtd.norm_def] using this.symm
      have ha0 := hnorm_ge a
      have hb0 := hnorm_ge b
      have ha_le : Zsqrtd.norm a ≤ 5 := by
        have hb1 : 1 ≤ Zsqrtd.norm b := by
          by_contra hlt
          have : Zsqrtd.norm b = 0 := by omega
          rw [this, mul_zero] at hnm
          omega
        nlinarith
      rw [hunit_iff, hunit_iff]
      interval_cases hval : Zsqrtd.norm a <;> omega
  have hp : Prime (⟨1, 1⟩ : GaussianInt) := hp_irr.prime
  have hq : Prime (⟨1, 2⟩ : GaussianInt) := hq_irr.prime
  have hev : Even ((⟨2, 3⟩ : GaussianInt).re + (⟨2, 3⟩ : GaussianInt).im) :=
    (h ⟨2, 3⟩).mp ⟨⟨1, 1⟩, ⟨1, 2⟩, hp, hq, by ext <;> norm_num⟩
  rcases hev with ⟨k, hk⟩
  simp at hk
  omega

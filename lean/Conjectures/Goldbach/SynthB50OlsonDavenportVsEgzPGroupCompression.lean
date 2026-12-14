import Mathlib

theorem Conjectures.Goldbach.SynthB50OlsonDavenportVsEgzPGroupCompression : (letI := Classical.propDecidable;
∀ (p r : ℕ),
  2 ≤ p → 1 ≤ r →
  (r * (p - 1) + 1 ≤ p ^ r) ∧
  ((3 ≤ p ∧ 2 ≤ r) → r * (p - 1) + 1 < p ^ r) ∧
  (2 * (r * (p - 1) + 1) - 1 ≤ 2 * p ^ r - 1)) := by
  intro p r hp hr
  have bern : ∀ q n : ℕ, n * q + 1 ≤ (q + 1) ^ n := by
    intro q n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have h1 : (k * q + 1) * (q + 1) ≤ (q + 1) ^ k * (q + 1) :=
        mul_le_mul_of_nonneg_right ih (Nat.zero_le (q + 1))
      nlinarith [h1, Nat.zero_le (k * q * q)]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hq : q + 1 - 1 = q := Nat.add_sub_cancel q 1
  rw [hq]
  have ha : r * q + 1 ≤ (q + 1) ^ r := bern q r
  refine ⟨ha, ?_, ?_⟩
  · rintro ⟨h3, h2⟩
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have hs : 0 < s := by omega
    have hq1 : 0 < q := by omega
    have hpos : 0 < s * q * q := Nat.mul_pos (Nat.mul_pos hs hq1) hq1
    have h1 : (s * q + 1) * (q + 1) ≤ (q + 1) ^ s * (q + 1) :=
      mul_le_mul_of_nonneg_right (bern q s) (Nat.zero_le (q + 1))
    rw [pow_succ]
    nlinarith [h1, hpos]
  · exact Nat.sub_le_sub_right (mul_le_mul_of_nonneg_left ha (Nat.zero_le 2)) 1

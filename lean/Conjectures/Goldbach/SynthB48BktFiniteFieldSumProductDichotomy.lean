import Mathlib

theorem Conjectures.Goldbach.SynthB48BktFiniteFieldSumProductDichotomy : (letI := Classical.propDecidable;
∀ (a s m c delta K : ℝ),
  1 ≤ a → a ≤ s → a ≤ m → 0 < c → 0 < delta → 0 < K →
  (c * a ^ (1 + delta) ≤ max s m) →
  (c * a ^ (2 + delta) ≤ s * m) ∧
  ((s ≤ K * a ∧ K < c * a ^ delta) → c * a ^ (1 + delta) ≤ m)) := by
  intro a s m c d K ha hs hm hc hd hK H
  have ha' : 0 < a := by linarith
  have h1 : a^(1+d) = a*a^d := by rw [Real.rpow_add ha', Real.rpow_one]
  have h2 : a^(2+d) = a^(1+d)*a := by
    rw [show (2:ℝ)+d=(1+d)+1 by ring, Real.rpow_add ha', Real.rpow_one]
  constructor
  · rw [h2, ← mul_assoc]
    rcases le_max_iff.mp H with h|h
    · exact mul_le_mul h hm ha'.le (by linarith)
    · simpa [mul_comm] using mul_le_mul h hs ha'.le (show 0 ≤ m by linarith)
  · rintro ⟨hl,hk⟩
    apply (le_max_iff.mp H).resolve_left
    rw [h1]
    nlinarith [mul_lt_mul_of_pos_right hk ha']

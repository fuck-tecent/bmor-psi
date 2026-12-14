import Mathlib

theorem Conjectures.Goldbach.AcantRomanovG3 : (by
  classical
  exact ∀ p k l : ℕ, p+2^k=p+2^l → k=l) := by
  intro p k l h
  have h' : 2 ^ k = 2 ^ l := Nat.add_left_cancel h
  rcases lt_trichotomy k l with hlt | heq | hgt
  · have hc : 2 ^ k < 2 ^ l := Nat.pow_lt_pow_right (by norm_num) hlt
    omega
  · exact heq
  · have hc : 2 ^ l < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hgt
    omega

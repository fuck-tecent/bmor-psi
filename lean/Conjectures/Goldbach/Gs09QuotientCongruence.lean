import Mathlib

theorem Conjectures.Goldbach.Gs09QuotientCongruence : (by
  classical
  exact
    let Q := fun r a : ℕ => ((a^(r-1)-1)/r) % r
    ∀ r a : ℕ, Nat.Prime r → ¬ r ∣ a → ∀ b : ℕ, b % (r^2)=a % (r^2) → Q r a=Q r b) := by
  intro Q r a _ ha b h
  have hab : a ≡ b [MOD r^2] := Eq.symm h
  have hb : ¬ r ∣ b := mt (hab.dvd_iff (dvd_pow_self r (by decide : 2 ≠ 0))).mpr ha
  have pa : 0 < a := Nat.pos_of_ne_zero (fun e => ha (e.symm ▸ dvd_zero r))
  have pb : 0 < b := Nat.pos_of_ne_zero (fun e => hb (e.symm ▸ dvd_zero r))
  have hs : a^(r-1)-1 ≡ b^(r-1)-1 [MOD r^2] :=
    (hab.pow (r-1)).sub_right (Nat.pow_pos pa) (Nat.pow_pos pb)
  dsimp only [Q]
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_two]
  exact congrArg (fun x : ℕ => x / r) (show _ % (r^2) = _ % (r^2) from hs)

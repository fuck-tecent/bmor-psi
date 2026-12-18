import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.Gs09PeriodicWindow : (by
  classical
  exact
    let Q := fun r a : ℕ => ((a^(r-1)-1)/r) % r
    let W := fun r k a : ℕ => 0<Q r a ∧ k*Q r a<r ∧ 4*(r-Q r (a+1))<r
    ∀ r a : ℕ, Nat.Prime r → ¬ r ∣ a → ¬ r ∣ a+1 → ∀ k b : ℕ, 0<k → b % (r^2)=a % (r^2) → (W r k b ↔ W r k a)) := by
  dsimp only
  intro r a _ ha _ k b _ h
  have hab : Nat.ModEq (r^2) b a := h
  have hd : r ∣ r^2 := by rw [pow_two]; exact dvd_mul_right r r
  have pa : 0 < a := Nat.pos_of_ne_zero fun e => ha (e.symm ▸ dvd_zero r)
  have pb : 0 < b := Nat.pos_of_ne_zero fun e =>
    ha ((hab.dvd_iff hd).mp (e.symm ▸ dvd_zero r))
  have step (x y : ℕ) (px : 0 < x) (py : 0 < y) (he : Nat.ModEq (r^2) x y) :
      ((x^(r-1)-1)/r) % r = ((y^(r-1)-1)/r) % r := by
    have hs : Nat.ModEq (r^2) (x^(r-1)-1) (y^(r-1)-1) :=
      (he.pow (r-1)).sub_right (Nat.pow_pos px) (Nat.pow_pos py)
    rw [pow_two, Nat.ModEq] at hs
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, hs]
  rw [step b a pb pa hab, step (b+1) (a+1) (Nat.succ_pos b) (Nat.succ_pos a) (hab.add_right 1)]

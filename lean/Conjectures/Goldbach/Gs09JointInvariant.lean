import Mathlib

theorem Conjectures.Goldbach.Gs09JointInvariant : (by
  classical
  exact
    let Q := fun r a : ℕ => ((a^(r-1)-1)/r) % r
    ∀ r a : ℕ, Nat.Prime r → ¬ r ∣ a → ¬ r ∣ a+1 → ∀ t : ℕ, ((a+1)*Q r (a+1+r*t)+a*Q r a) % r=(a*Q r (a+r*t)+(a+1)*Q r (a+1)) % r) := by
  intro Q r a hr ha hb t
  have shift (x : ℕ) (hx : ¬ r ∣ x) :
      x * Q r (x+r*t) ≡ x * Q r x + (r-1)*t [MOD r] := by
    have liftPow (n : ℕ) : ∃ k : ℕ, (x+r*t)^n = x^n + r*k ∧
        x*k ≡ n*t*x^n [MOD r] := by
      induction n with
      | zero => exact ⟨0, by simp, by simp [Nat.ModEq]⟩
      | succ n ih =>
        obtain ⟨k, hk, he⟩ := ih
        refine ⟨k*(x+r*t) + t*x^n, by rw [pow_succ, hk, pow_succ]; ring, ?_⟩
        have hm : x+r*t ≡ x [MOD r] := Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
        rw [mul_add, ← mul_assoc x k]
        exact ((he.mul hm).add_right _).trans (by rw [pow_succ]; ring_nf; exact Nat.ModEq.refl _)
    obtain ⟨k, hk, he⟩ := liftPow (r-1)
    have hf := Nat.ModEq.pow_totient (hr.coprime_iff_not_dvd.mpr hx).symm
    rw [Nat.totient_prime hr] at hf
    have hp : 0 < x := Nat.pos_of_ne_zero fun h => hx (h ▸ dvd_zero r)
    have h1 : 1 ≤ x^(r-1) := Nat.pow_pos hp
    have hd : ((x+r*t)^(r-1)-1)/r = (x^(r-1)-1)/r + k := by
      rw [hk, show x^(r-1)+r*k-1 = x^(r-1)-1+r*k by omega, Nat.add_mul_div_left _ _ hr.pos]
    dsimp [Q]
    rw [hd]
    refine ((Nat.mod_modEq _ r).mul_left x).trans ?_
    rw [mul_add]
    exact ((Nat.mod_modEq _ r).symm.mul_left x).add (he.trans (by simpa using hf.mul_left ((r-1)*t)))
  apply Nat.ModEq.trans ((shift (a+1) hb).add_right (a*Q r a))
  apply Nat.ModEq.trans _ ((shift a ha).add_right ((a+1)*Q r (a+1))).symm
  rw [show (a+1)*Q r (a+1)+(r-1)*t+a*Q r a = a*Q r a+(r-1)*t+(a+1)*Q r (a+1) by ring]

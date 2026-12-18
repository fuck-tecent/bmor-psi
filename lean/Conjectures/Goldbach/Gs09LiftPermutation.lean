import Mathlib

theorem Conjectures.Goldbach.Gs09LiftPermutation : (by
  classical
  exact
    let Q := fun r a : ℕ => ((a^(r-1)-1)/r) % r
    ∀ r a : ℕ, Nat.Prime r → ¬ r ∣ a → ∀ u v : ℕ, (Q r (a+r*u)=Q r (a+r*v) ↔ u % r=v % r)) := by
  intro Q r a hr ha u v
  letI : Fact r.Prime := ⟨hr⟩
  have h2 := hr.two_le
  have ap : 0 < a := Nat.pos_of_ne_zero (fun h => ha (h ▸ dvd_zero r))
  have expand (t n : ℕ) : ∃ k : ℕ, (a+r*t)^(n+1) =
      a^(n+1) + r*((n+1)*a^n*t + r*k) := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨k*(a+r*t) + (n+1)*a^n*t^2, ?_⟩
      rw [pow_succ (a+r*t) (n+1), hk]
      ring
  let c := (r-1)*a^(r-2)
  have formula (t : ℕ) : Q r (a+r*t) = (((a^(r-1)-1)/r) + c*t) % r := by
    obtain ⟨k,hk⟩ := expand t (r-2)
    rw [show r-2+1 = r-1 by omega] at hk
    have hp : 1 ≤ a^(r-1) := Nat.one_le_pow _ _ ap
    dsimp [Q, c]
    rw [hk, Nat.sub_add_comm hp, Nat.add_mul_div_left _ _ hr.pos, ← Nat.add_assoc,
      Nat.add_mul_mod_self_left]
  have hc : (c : ZMod r) ≠ 0 := by
    have h : ((r-1 : ℕ) : ZMod r) ≠ 0 :=
      (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    simp only [c, Nat.cast_mul, Nat.cast_pow]
    exact mul_ne_zero h (pow_ne_zero _ ((ZMod.natCast_eq_zero_iff _ _).not.mpr ha))
  rw [formula, formula, ← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_natCast_iff']
  simp only [Nat.cast_add, Nat.cast_mul, add_right_inj, mul_right_inj' hc]

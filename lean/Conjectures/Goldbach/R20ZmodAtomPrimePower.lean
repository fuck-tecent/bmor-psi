import Mathlib

theorem Conjectures.Goldbach.R20ZmodAtomPrimePower : (by
    classical
    exact ∀ (p k : ℕ) [Fact p.Prime] [NeZero (p ^ k)], 2 ≤ k →
      ∀ (a : ZMod (p ^ k)),
        Irreducible a ↔ a ≠ 0 ∧ (p : ZMod (p ^ k)) ∣ a ∧
          ¬ ((p : ZMod (p ^ k)) ^ 2 ∣ a)) := by
  intro p k hp _ hk a
  have hpp : p.Prime := hp.out
  have hk0 : 0 < k := by omega
  -- Units of ZMod (p^k) are exactly the classes prime to p.
  have U : ∀ m : ℕ, IsUnit (m : ZMod (p ^ k)) ↔ ¬ p ∣ m := by
    intro m
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hk0, Nat.coprime_comm,
      Nat.Prime.coprime_iff_not_dvd hpp]
  have Ua : ∀ x : ZMod (p ^ k), IsUnit x ↔ ¬ p ∣ x.val := by
    intro x
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact U _
  -- For j ≤ k, divisibility by p^j in ZMod (p^k) is divisibility of the representative.
  have D : ∀ j ≤ k, ∀ x : ZMod (p ^ k),
      ((p ^ j : ℕ) : ZMod (p ^ k)) ∣ x ↔ p ^ j ∣ x.val := by
    intro j hj x
    have hjk : p ^ j ∣ p ^ k := pow_dvd_pow p hj
    constructor
    · rintro ⟨y, rfl⟩
      rw [ZMod.val_mul, ZMod.val_natCast, Nat.dvd_mod_iff hjk]
      exact Dvd.dvd.mul_right ((Nat.dvd_mod_iff hjk).mpr dvd_rfl) _
    · rintro ⟨m, hm⟩
      exact ⟨m, by rw [← ZMod.natCast_zmod_val x, hm, Nat.cast_mul]⟩
  have D1 : ∀ x : ZMod (p ^ k), (p : ZMod (p ^ k)) ∣ x ↔ p ∣ x.val := by
    intro x; simpa using D 1 (by omega) x
  have D2 : ∀ x : ZMod (p ^ k), (p : ZMod (p ^ k)) ^ 2 ∣ x ↔ p ^ 2 ∣ x.val := by
    intro x; simpa using D 2 hk x
  rw [D1, D2]
  constructor
  · intro hirr
    refine ⟨hirr.ne_zero, ?_, ?_⟩
    · by_contra h
      exact hirr.not_isUnit ((Ua a).mpr h)
    · rintro ⟨m, hm⟩
      have hsplit : a = (p : ZMod (p ^ k)) * ((p * m : ℕ) : ZMod (p ^ k)) := by
        rw [← Nat.cast_mul, ← mul_assoc, ← pow_two, ← hm, ZMod.natCast_zmod_val]
      rcases hirr.isUnit_or_isUnit hsplit with h | h
      · exact (U p).mp h dvd_rfl
      · exact (U _).mp h (dvd_mul_right p m)
  · rintro ⟨_, hp1, hp2⟩
    refine ⟨fun hu => (Ua a).mp hu hp1, ?_⟩
    intro x y hxy
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hx, hy⟩ := hcon
    rw [Ua, not_not, ← D1] at hx hy
    apply hp2
    rw [← D2, hxy, pow_two]
    exact mul_dvd_mul hx hy

import Mathlib

theorem Conjectures.Goldbach.R32QnTwoP : (by
    classical
    have Q : (n : ℕ) → ZMod n → Prop := fun n x =>
      IsUnit x ∨ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ZMod n) = x
    exact ∀ (p : ℕ), p.Prime → Odd p → ∀ c : ZMod (2 * p),
      ∃ x y : ZMod (2 * p), Q (2 * p) x ∧ Q (2 * p) y ∧ x + y = c) := by
  classical
  dsimp only
  intro p hp _ c
  let Q (x : ZMod (2*p)) := IsUnit x ∨ ∃ l : ℕ, l.Prime ∧ l ∣ 2*p ∧ (l : ZMod (2*p)) = x
  change ∃ x y, Q x ∧ Q y ∧ x + y = c
  -- An odd multiple of p represents p itself modulo 2p.
  have odd_mem (m : ℕ) (hm : Odd m) : Q (m : ZMod (2*p)) := by
    by_cases hd : p ∣ m
    · obtain ⟨j, rfl⟩ := hd
      obtain ⟨s, hs⟩ := (Nat.odd_mul.mp hm).2
      right
      refine ⟨p, hp, dvd_mul_left _ _, ?_⟩
      have eq : p*j = (2*p)*s + p := by rw [hs]; ring
      rw [eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    · left
      apply (ZMod.isUnit_iff_coprime _ _).mpr
      exact Nat.coprime_mul_iff_right.mpr ⟨hm.coprime_two_right, (hp.coprime_iff_not_dvd.mpr hd).symm⟩
  have : NeZero (2*p) := ⟨by have := hp.pos; omega⟩
  let a := c.val + 2*p
  have hap : 2 ≤ a := by dsimp [a]; have := hp.pos; omega
  have ha : (a : ZMod (2*p)) = c := by
    change ((c.val + 2*p : ℕ) : ZMod (2*p)) = c
    rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
  by_cases ev : Even a
  · refine ⟨1, ((a-1 : ℕ) : ZMod (2*p)), Or.inl isUnit_one, odd_mem _ ?_, ?_⟩
    · rw [Nat.odd_iff]
      rw [Nat.even_iff] at ev
      omega
    · rw [← ha, ← Nat.cast_one, ← Nat.cast_add]
      congr 1
      omega
  · refine ⟨(2 : ℕ), ((a-2 : ℕ) : ZMod (2*p)), Or.inr ⟨2, Nat.prime_two, dvd_mul_right _ _, rfl⟩,
      odd_mem _ ?_, ?_⟩
    · rw [Nat.even_iff] at ev
      rw [Nat.odd_iff]
      omega
    · rw [← ha, ← Nat.cast_add]
      congr 1
      omega

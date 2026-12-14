import Mathlib

theorem Conjectures.Goldbach.AnfoWaringEvenCubePrimePlusPrimeCubeLock : (by
  classical
  exact
    (∀ k p q : ℕ, 2 ≤ k → p.Prime → q.Prime → p + q ^ 3 = (2 * k) ^ 3 →
      2 * k = q + 1 ∧ p = 12 * k ^ 2 - 6 * k + 1) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q ^ 3 = 1000)) := by
  have key (k p q : ℕ) (hk : 2 ≤ k) (hp : p.Prime) (h : p + q ^ 3 = (2 * k) ^ 3) :
      2 * k = q + 1 ∧ p = 12 * k ^ 2 - 6 * k + 1 := by
    have le : q ≤ 2 * k := by
      by_contra! hq
      have := Nat.pow_lt_pow_left hq (by decide : 3 ≠ 0)
      omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le le
    let b := (2 * k) ^ 2 + 2 * k * q + q ^ 2
    have hb : 1 < b := by unfold b; nlinarith
    have eq : p = b * d := by
      suffices hh : p + q ^ 3 = b * d + q ^ 3 from Nat.add_right_cancel hh
      rw [h]
      unfold b
      rw [hd]
      ring
    have eb : b = p := (hp.eq_one_or_self_of_dvd b ⟨d, eq⟩).resolve_left (by omega)
    have ed : d = 1 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < b by omega)
      rw [← eq, mul_one, eb]
    rw [ed] at hd
    refine ⟨hd, ?_⟩
    have e : p + 6 * k = 12 * k ^ 2 + 1 := by
      rw [← eb]
      unfold b
      nlinarith [congrArg (fun z : ℕ => z ^ 2) hd, congrArg (fun z : ℕ => z * q) hd]
    have : 6 * k ≤ 12 * k ^ 2 := by nlinarith
    omega
  refine ⟨fun k p q hk hp _ h => key k p q hk hp h, ?_⟩
  rintro ⟨p, q, hp, hq, h⟩
  have eq := (key 5 p q (by decide) hp h).1
  have : q = 9 := by omega
  subst q
  exact (by decide : ¬ Nat.Prime 9) hq

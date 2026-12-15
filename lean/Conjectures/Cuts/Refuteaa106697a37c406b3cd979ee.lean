import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

theorem Conjectures.Cuts.Refuteaa106697a37c406b3cd979ee : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        ∃ p ∈ Finset.Ico 5 (N/2), ∃ q x u v : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
          p+q = n ∧ 0 < v ∧ v < u ∧ u ≤ 3*k ∧ x^2 = p*u^2+q*v^2) := by
  intro H
  obtain ⟨p, hp, q, x, u, v, _, hq, hs, hv, hlt, hu, he⟩ :=
    H 20 le_rfl 1048576 le_rfl (by norm_num) ⟨524288, rfl⟩
  have hp' : p < 524288 := (Finset.mem_Ico.mp hp).2
  have hbig : 524288 < q := by omega
  have ha : (1024*u)*(1024*u) = p*u^2 + q*u^2 := by
    rw [← Nat.add_mul, hs]
    ring
  have hb : x*x = p*u^2 + q*v^2 := by rw [← pow_two, he]
  have hx : x < 1024*u := by
    have hsq : x*x < (1024*u)*(1024*u) := by
      rw [hb, ha, pow_two, pow_two]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
        (Nat.mul_self_lt_mul_self hlt) hq.pos) _
    exact Nat.lt_of_not_ge fun h => (Nat.not_le_of_gt hsq) (Nat.mul_le_mul h h)
  have hd : q ∣ (1024*u+x)*(1024*u-x) := by
    rw [← Nat.mul_self_sub_mul_self_eq, ha, hb, Nat.add_sub_add_left, ← Nat.mul_sub]
    exact dvd_mul_right _ _
  rcases hq.dvd_mul.mp hd with h | h
  · have := Nat.le_of_dvd (by omega : 0 < 1024*u+x) h
    omega
  · have := Nat.le_of_dvd (by omega : 0 < 1024*u-x) h
    omega

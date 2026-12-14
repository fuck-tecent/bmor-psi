import Mathlib

theorem Conjectures.GoldbachOther.ExactSieve : (by
  classical
  exact ∀ n Y : ℕ, Odd n → n < (Y + 1) ^ 2 →
    ((∃ p a : ℕ, Nat.Prime p ∧ 0 < a ∧ n = p + 2 * a ^ 2) ↔ (∃ a : ℕ, 0 < a ∧ 2 * a ^ 2 + 3 ≤ n ∧
      ∀ q : ℕ, Nat.Prime q → q ≤ Y → Nat.ModEq q n (2 * a ^ 2) → n = q + 2 * a ^ 2))) := by
  intro n Y hn hY
  constructor
  · rintro ⟨p,a,hp,ha,eq⟩
    obtain ⟨k,hk⟩ := hn
    have lower := hp.two_le
    refine ⟨a,ha,by omega,?_⟩
    intro q hq _hsmall congr
    have dv := (Nat.modEq_iff_dvd' (by omega : 2*a^2 ≤ n)).mp congr.symm
    rw [show n-2*a^2=p by omega] at dv
    rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp dv]
    exact eq
  · rintro ⟨a,ha,hsize,test⟩
    let w := n-2*a^2
    have lower : 3 ≤ w := by unfold w; omega
    have value : n = w + 2*a^2 := by unfold w; omega
    refine ⟨w,a,?_,ha,value⟩
    by_contra notPrime
    have hp := Nat.minFac_prime (by omega : w ≠ 1)
    have small : w.minFac ≤ Y := by
      by_contra! large
      have high := Nat.pow_le_pow_left (show Y+1 ≤ w.minFac by omega) 2
      have limit := Nat.minFac_sq_le_self (by omega : 0 < w) notPrime
      omega
    have congr : Nat.ModEq w.minFac n (2*a^2) :=
      ((Nat.modEq_iff_dvd' (by omega : 2*a^2 ≤ n)).mpr (Nat.minFac_dvd w)).symm
    have eq := test _ hp small congr
    exact notPrime ((by omega : w.minFac = w) ▸ hp)

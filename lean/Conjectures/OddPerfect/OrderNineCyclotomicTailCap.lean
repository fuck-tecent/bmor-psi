import Mathlib

/-!
Proof of L-odd-perfect-order-nine-cyclotomic-tail-cap.

Write `e = v_r(T)`. Since `σ(r^e) * (r - 1) = r^(e+1) - 1` and `c ∣ σ(r^e)`, the residue of `r`
modulo `c` satisfies `r^(e+1) = 1`, so its order `9` divides `e + 1`. From
`r^9 - 1 = (r^3 - 1)(r^6 + r^3 + 1)` and `r^3 ≠ 1` modulo the prime `c` we get
`c ∣ r^6 + r^3 + 1`. Finally `e ≥ 8`, so `r^4 ∣ U`, and
`c^2 ≤ (r^6 + r^3 + 1)^2 ≤ 9 r^12 ≤ 9 U^3`.
-/

theorem Conjectures.OddPerfect.OrderNineCyclotomicTailCap : (by
  classical
  exact
    ∀ T r c : ℕ, 0<T → r ∈ T.primeFactors → c.Prime → Odd c → r≠c →
        c ∣ (r^(T.factorization r)).divisors.sum id → orderOf (r : ZMod c)=9 →
        let U := ∏ p ∈ T.primeFactors, p^(min 4 (T.factorization p))
        (9 ∣ (T.factorization r + 1)) ∧ (c ∣ r^6+r^3+1) ∧ c^2 ≤ 9*U^3) := by
  classical
  intro T r c hT hr hc _ _ hdvd hord U
  haveI := Fact.mk hc
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  set e := T.factorization r with he
  have hsig : (r ^ e).divisors.sum id = ∑ i ∈ Finset.range (e + 1), r ^ i := by
    rw [Nat.sum_divisors_prime_pow hrp]
    rfl
  have h9 : 9 ∣ e + 1 := by
    have h0 : ((∑ i ∈ Finset.range (e + 1), r ^ i : ℕ) : ZMod c) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, ← hsig]
      exact hdvd
    have hg := geom_sum_mul (r : ZMod c) (e + 1)
    push_cast at h0
    rw [h0, zero_mul] at hg
    rw [← hord]
    exact orderOf_dvd_iff_pow_eq_one.mpr (sub_eq_zero.mp hg.symm)
  have h3 : c ∣ r ^ 6 + r ^ 3 + 1 := by
    have h9' := pow_orderOf_eq_one (r : ZMod c)
    rw [hord] at h9'
    have hfac : ((r : ZMod c) ^ 3 - 1) * ((r : ZMod c) ^ 6 + (r : ZMod c) ^ 3 + 1) = 0 := by
      have e9 : ((r : ZMod c) ^ 3 - 1) * ((r : ZMod c) ^ 6 + (r : ZMod c) ^ 3 + 1) =
          (r : ZMod c) ^ 9 - 1 := by ring
      rw [e9, h9', sub_self]
    rcases mul_eq_zero.mp hfac with h | h
    · exfalso
      have h33 : orderOf (r : ZMod c) ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr (sub_eq_zero.mp h)
      rw [hord] at h33
      norm_num at h33
    · rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      exact h
  have hepos : 0 < e := hrp.factorization_pos_of_dvd hT.ne' (Nat.dvd_of_mem_primeFactors hr)
  have he8 : 8 ≤ e := by
    have := Nat.le_of_dvd (by omega) h9
    omega
  have hU : r ^ 4 ≤ U := by
    have hd : r ^ (min 4 e) ∣ U := Finset.dvd_prod_of_mem (fun p => p ^ (min 4 (T.factorization p))) hr
    have hmin : min 4 e = 4 := min_eq_left (by omega)
    rw [hmin] at hd
    apply Nat.le_of_dvd _ hd
    show 0 < ∏ p ∈ T.primeFactors, p ^ (min 4 (T.factorization p))
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hcle : c ≤ r ^ 6 + r ^ 3 + 1 := Nat.le_of_dvd (by positivity) h3
  have hr1 : 1 ≤ r := hrp.one_lt.le
  have hb : r ^ 6 + r ^ 3 + 1 ≤ 3 * r ^ 6 := by
    have h36 : r ^ 3 ≤ r ^ 6 := Nat.pow_le_pow_right hr1 (by norm_num)
    have h16 : 1 ≤ r ^ 6 := Nat.one_le_pow _ _ hrp.pos
    omega
  refine ⟨h9, h3, ?_⟩
  calc c ^ 2 ≤ (3 * r ^ 6) ^ 2 := Nat.pow_le_pow_left (hcle.trans hb) 2
    _ = 9 * (r ^ 4) ^ 3 := by ring
    _ ≤ 9 * U ^ 3 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hU 3)

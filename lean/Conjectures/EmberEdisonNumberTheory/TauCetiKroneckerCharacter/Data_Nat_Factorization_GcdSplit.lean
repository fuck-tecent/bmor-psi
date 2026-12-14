import Mathlib.Data.Nat.Factorization.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Data/Nat/Factorization/GcdSplit.lean
-/

section

namespace TauCeti

namespace Nat





 
theorem gcd_pow_mul_pow_mul {p a b m' n' : ℕ} (hp : p.Prime) (hm' : ¬p ∣ m')
    (hn' : ¬p ∣ n') :
    Nat.gcd (p ^ a * m') (p ^ b * n') = Nat.gcd m' n' * p ^ min a b := by
  have hpa_m' : Nat.Coprime (p ^ a) m' := (hp.coprime_iff_not_dvd.2 hm').pow_left a
  have hpa_n' : Nat.Coprime (p ^ a) n' := (hp.coprime_iff_not_dvd.2 hn').pow_left a
  have hm'_pb : Nat.Coprime m' (p ^ b) := ((hp.coprime_iff_not_dvd.2 hm').pow_left b).symm
  have hgcd_pp : Nat.gcd (p ^ a) (p ^ b) = p ^ min a b := by
    rcases le_total a b with h | h
    · rw [Nat.gcd_eq_left (pow_dvd_pow p h), min_eq_left h]
    · rw [Nat.gcd_eq_right (pow_dvd_pow p h), min_eq_right h]
  rw [hpa_m'.mul_gcd, Nat.Coprime.gcd_mul_right_cancel_right _ hpa_n'.symm,
    Nat.Coprime.gcd_mul_left_cancel_right _ hm'_pb.symm, hgcd_pp, mul_comm]








 
theorem gcd_eq_gcd_ordCompl_mul_pow_min {p m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) :
    Nat.gcd m n = Nat.gcd (ordCompl[p] m) (ordCompl[p] n) *
      p ^ min (m.factorization p) (n.factorization p) := by
  by_cases hp : p.Prime
  · have hm_eq : m = p ^ m.factorization p * ordCompl[p] m :=
      (Nat.ordProj_mul_ordCompl_eq_self m p).symm
    have hn_eq : n = p ^ n.factorization p * ordCompl[p] n :=
      (Nat.ordProj_mul_ordCompl_eq_self n p).symm
    conv_lhs => rw [hm_eq, hn_eq]
    exact gcd_pow_mul_pow_mul hp (Nat.not_dvd_ordCompl hp hm) (Nat.not_dvd_ordCompl hp hn)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]







 
theorem gcd_ordCompl_lt {p m n : ℕ} (hp : p.Prime) (h : m ≠ 0 ∨ n ≠ 0)
    (hpm : p ∣ m) (hpn : p ∣ n) :
    Nat.gcd (ordCompl[p] m) (ordCompl[p] n) < Nat.gcd m n := by
  have hlt {k : ℕ} (hk : k ≠ 0) (hpk : p ∣ k) : ordCompl[p] k < k :=
    Nat.div_lt_self (Nat.pos_of_ne_zero hk)
      (Nat.one_lt_pow (hp.factorization_pos_of_dvd hk hpk).ne' hp.one_lt)
  rcases eq_or_ne m 0 with rfl | hm
  · have hn : n ≠ 0 := h.resolve_left (by simp)
    simpa using hlt hn hpn
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using hlt hm hpm
  rw [gcd_eq_gcd_ordCompl_mul_pow_min hm hn]
  refine lt_mul_of_one_lt_right (Nat.pos_of_ne_zero fun h ↦
    (Nat.ordCompl_pos p hm).ne' (Nat.eq_zero_of_gcd_eq_zero_left h)) (Nat.one_lt_pow ?_ hp.one_lt)
  have ha : 0 < m.factorization p := hp.factorization_pos_of_dvd hm hpm
  have hb : 0 < n.factorization p := hp.factorization_pos_of_dvd hn hpn
  omega

end Nat

end TauCeti

namespace Nat



 
theorem coprime_iff_coprime_ordCompl {p m n : ℕ} :
    m.Coprime n ↔ (p ∣ m → n.factorization p = 0) ∧ m.Coprime (ordCompl[p] n) := by
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  rw [Nat.coprime_mul_iff_right]
  refine and_congr_left' ?_
  rcases eq_or_ne (n.factorization p) 0 with he | he
  · simp [he]
  · rw [Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero he), Nat.coprime_comm,
      hp.coprime_iff_not_dvd]
    simp [he]


 
theorem gcd_mul_prime_eq_of_factorization_le {n c p : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hc : c ≠ 0) (h : n.factorization p ≤ c.factorization p) : n.gcd (c * p) = n.gcd c := by
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left hn) (Nat.gcd_ne_zero_left hn)
  intro q
  rw [Nat.factorization_gcd hn (mul_ne_zero hc hp.ne_zero), Nat.factorization_gcd hn hc,
    Nat.factorization_mul hc hp.ne_zero, hp.factorization]
  simp only [Finsupp.inf_apply, Finsupp.add_apply]
  rcases eq_or_ne q p with rfl | hq
  · simp only [Finsupp.single_eq_same]
    omega
  · simp [Finsupp.single_eq_of_ne hq]

end Nat

end

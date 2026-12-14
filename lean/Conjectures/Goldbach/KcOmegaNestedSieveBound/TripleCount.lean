import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace KcNestedSieve

open Finset
open scoped BigOperators

lemma chen_count (n : ℕ) : (if n = 0 then 2 else 0) + n ≤ 2 + n.choose 3 := by
  have h : n ≤ 2 + n.choose 3 := by
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hn : 2 ≤ n
      · rw [Nat.choose_succ_succ]
        change n + 1 ≤ 2 + (n.choose 2 + n.choose 3)
        have hpos : 0 < n.choose 2 := Nat.choose_pos hn
        omega
      · omega
  split_ifs with hn
  · subst n
    simp
  · simpa using h

lemma least_of_prime_dvd_factor {p q r k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r)
    (hk : ∀ s, s.Prime → s ∣ k → q ≤ s) (h : p ∣ q * r * k) : q ≤ p := by
  rcases hp.dvd_or_dvd h with h | h
  · rcases hp.dvd_or_dvd h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hp hq).mp h]
    · rw [(Nat.prime_dvd_prime_iff_eq hp hr).mp h]
      exact hqr
  · exact hk p hp h

lemma prime_pair_cofactor_unique {p q k p' q' k' : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp' : p'.Prime) (hq' : q'.Prime)
    (hpq : p ≤ q) (hp'q' : p' ≤ q')
    (hk : ∀ s, s.Prime → s ∣ k → q ≤ s)
    (hk' : ∀ s, s.Prime → s ∣ k' → q' ≤ s)
    (heq : p * q * k = p' * q' * k') :
    p = p' ∧ q = q' ∧ k = k' := by
  have hdvd₁ : p ∣ p * q * k := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hdvd₂ : p' ∣ p' * q' * k' := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hp_le : p ≤ p' := least_of_prime_dvd_factor hp' hp hq hpq
    (fun s hs h => hpq.trans (hk s hs h)) (heq ▸ hdvd₂)
  have hp'_le : p' ≤ p := least_of_prime_dvd_factor hp hp' hq' hp'q'
    (fun s hs h => hp'q'.trans (hk' s hs h)) (heq ▸ hdvd₁)
  have hpp : p = p' := le_antisymm hp_le hp'_le
  subst p'
  simp only [mul_assoc] at heq
  have heq' : q * k = q' * k' := Nat.eq_of_mul_eq_mul_left hp.pos heq
  have hq_le : q ≤ q' := by
    have hd : q' ∣ q * k := heq' ▸ dvd_mul_right q' k'
    rcases hq'.dvd_or_dvd hd with hd | hd
    · rw [(Nat.prime_dvd_prime_iff_eq hq' hq).mp hd]
    · exact hk _ hq' hd
  have hq'_le : q' ≤ q := by
    have hd : q ∣ q' * k' := heq' ▸ dvd_mul_right q k
    rcases hq.dvd_or_dvd hd with hd | hd
    · rw [(Nat.prime_dvd_prime_iff_eq hq hq').mp hd]
    · exact hk' _ hq hd
  have hqq : q = q' := le_antisymm hq_le hq'_le
  subst q'
  exact ⟨rfl, rfl, Nat.eq_of_mul_eq_mul_left hq.pos heq'⟩

theorem main_coefficient_certificate :
    (2 / (4999 / 10000 : ℝ)) *
      (1 + 39521 / 2949120 - 11377 / 624624 + 13 / (7986 * (4999 / 10000))) <
      3995 / 1000 := by
  norm_num

theorem excess_coefficient_certificate :
    (9 / (136 * 127) : ℝ) < 21 / 40000 := by
  norm_num

end KcNestedSieve


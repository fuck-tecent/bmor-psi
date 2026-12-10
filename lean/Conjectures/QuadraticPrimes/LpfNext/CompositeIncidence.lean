import Conjectures.QuadraticPrimes.LpfBaseline.LpfSieveCore

namespace Conjectures.QuadraticPrimes.LpfNext

open LpfBaselineDensity Finset
open scoped Classical

private theorem rough_prime_mul {z p q : ℕ} (hp : Nat.Prime p) (hz : z ≤ p)
    (hq : roughAt z q) : roughAt z (p * q) := by
  rcases hq with rfl | hq
  · simpa only [mul_one, roughAt, hp.minFac_eq] using Or.inr hz
  right
  let a := (p * q).minFac
  have hn : p * q ≠ 1 := fun h => hp.not_dvd_one (h ▸ dvd_mul_right p q)
  have ha : a.Prime := Nat.minFac_prime hn
  rcases ha.dvd_mul.mp (Nat.minFac_dvd _) with h | h
  · exact hz.trans_eq ((hp.eq_one_or_self_of_dvd a h).resolve_left ha.ne_one).symm
  · exact hq.trans (Nat.minFac_le_of_dvd ha.two_le h)

/-- At most three distinct divisors from the interval for the first prime factor occur in a single modulus. -/
private theorem prefix_card_le_three {S : Finset ℕ} {n L : ℕ}
    (hn : 0 < n) (hXL : n < L ^ 4) (hS : ∀ p ∈ S, Nat.Prime p ∧ L ≤ p) :
    (S.filter (· ∣ n)).card ≤ 3 := by
  let T := S.filter (· ∣ n)
  have hsub : T ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hpS, hpn⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hS p hpS).1, hpn, hn.ne'⟩
  have hprod := (prod_dvd_prod_of_subset T n.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd n)
  have hlow := T.pow_card_le_prod id L (fun p hp => (hS p (mem_filter.mp hp).1).2)
  change T.card ≤ 3
  by_contra! h
  have hL : 1 ≤ L := by by_contra! h'; interval_cases L; simp_all
  have hpow := Nat.pow_le_pow_right hL (show 4 ≤ T.card by omega)
  exact (not_le_of_gt hXL) (hpow.trans (hlow.trans (Nat.le_of_dvd hn hprod)))

/-- Subtract one third of the observed composite incidence from the rough sum. -/
theorem prime_and_prefix_le_rough (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n)
    (X z L : ℕ) (S : Finset ℕ) (hXL : X < L ^ 4)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ L ≤ p ∧ z ≤ p ∧ A p = 0)
    (hSupport : ∀ n, A n ≠ 0 → z ≤ n) :
    (∑ p ∈ (Ioc 0 X).filter Nat.Prime, A p) +
        (∑ p ∈ S, weightedRoughSum A X p z) / 3 ≤ weightedRoughSum A X 1 z := by
  classical
  let T := Ioc 0 X
  let C (n : ℕ) : Prop := roughAt z n ∧ ¬ Nat.Prime n
  let f (p n : ℕ) := if C n ∧ p ∣ n then A n else 0
  have hOne (p : ℕ) (hp : p ∈ S) : weightedRoughSum A X p z ≤ ∑ n ∈ T, f p n := by
    obtain ⟨hpP, _, hpz, hpA⟩ := hS p hp
    unfold weightedRoughSum
    apply Finset.sum_le_sum_of_injOn (fun q : ℕ => p * q)
    · exact (mul_right_injective₀ hpP.ne_zero).injOn
    · intro n hn
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
      obtain ⟨hq',_⟩ := mem_filter.mp hq
      obtain ⟨hq₀,hqX⟩ := mem_Ioc.mp hq'
      exact mem_Ioc.mpr ⟨Nat.mul_pos hpP.pos hq₀, (Nat.mul_comm p q) ▸
        (Nat.le_div_iff_mul_le hpP.pos).mp hqX⟩
    · intro q hq
      by_cases h1 : q = 1
      · subst q
        simp [f, mul_one, hpA]
      have hNP : ¬ Nat.Prime (p * q) := by
        intro hh
        have h := (hh.eq_one_or_self_of_dvd p (dvd_mul_right p q)).resolve_left hpP.ne_one
        apply h1
        apply mul_left_cancel₀ hpP.ne_zero
        simpa using h.symm
      have hC : C (p * q) := ⟨rough_prime_mul hpP hpz (mem_filter.mp hq).2,hNP⟩
      simp [f, hC]
    · intro n _ _
      unfold f
      split <;> simp [hA]
  have hCount (n : ℕ) (hn : n ∈ T) : (∑ p ∈ S, f p n) ≤ 3 * (if C n then A n else 0) := by
    by_cases hc : C n
    · simp only [f, hc, true_and, ite_true, ← sum_filter, sum_const, nsmul_eq_mul]
      have h := prefix_card_le_three (mem_Ioc.mp hn).1 ((mem_Ioc.mp hn).2.trans_lt hXL)
        (fun p hp => ⟨(hS p hp).1,(hS p hp).2.1⟩)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (hA n)
    · simp [f,hc]
  have hSum := sum_le_sum hOne
  rw [sum_comm] at hSum
  have hTotal := hSum.trans (sum_le_sum hCount)
  rw [← mul_sum] at hTotal
  have hPart : (∑ n ∈ T, if n.Prime then A n else 0) + (∑ n ∈ T, if C n then A n else 0) =
      weightedRoughSum A X 1 z := by
    simp only [weightedRoughSum, Nat.div_one, one_mul, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    by_cases hp : n.Prime
    · by_cases h : A n = 0
      · simp [h, hp, C]
      · have hr : roughAt z n := Or.inr (by simpa only [hp.minFac_eq] using hSupport n h)
        simp [hp,hr,C]
    · simp [hp, C]
  rw [sum_filter]
  change (∑ n ∈ T, if n.Prime then A n else 0) + _ ≤ _
  linarith only [hTotal, hPart]

end Conjectures.QuadraticPrimes.LpfNext

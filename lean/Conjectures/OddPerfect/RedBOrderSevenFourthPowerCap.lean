import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RedBOrderSevenFourthPowerCapAux

lemma geom_sum_nat_mul_sub (r e : ℕ) :
    ((r : ℤ) - 1) * (∑ i ∈ Finset.range (e + 1), (r : ℤ) ^ i) = (r : ℤ) ^ (e + 1) - 1 := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

lemma sum_pow_six_lt {r : ℕ} (hr : 3 ≤ r) :
    r ^ 6 + r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + r + 1 < 2 * r ^ 6 := by
  have h1 : (r - 1) * (r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + r + 1) + 1 = r ^ 6 := by
    have h1r : 1 ≤ r := by omega
    zify [h1r]
    ring
  have h2 : 2 * (r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + r + 1) ≤
      (r - 1) * (r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + r + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem main_proof :
    ∀ n a b c : ℕ, Odd n → n.Perfect →
      a ∈ n.primeFactors → b ∈ n.primeFactors → c ∈ n.primeFactors →
      a < b → b < c →
      (∀ p ∈ n.primeFactors, p ≠ b → p ≠ c → p ≤ a) →
      n.factorization a = 2 → n.factorization b = 2 → n.factorization c = 1 →
      let t := n / (a ^ 2 * b ^ 2 * c)
      let u := ∏ q ∈ t.primeFactors, q ^ (min 4 (t.factorization q))
      (∃ r ∈ t.primeFactors, c ∣ (r ^ (t.factorization r)).divisors.sum id ∧
        orderOf (r : ZMod c) = 7) →
      c ^ 5 < 2 ^ 7 * a ^ 2 * b ^ 2 * u ^ 7 := by
  classical
  intro n a b c hodd hperf ha_mem hb_mem hc_mem hab hbc hmax hfa hfb hfc t u hex
  obtain ⟨r, hr_mem, hc_dvd_sig, hord⟩ := hex
  have hn_pos : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have ha_prime : a.Prime := Nat.prime_of_mem_primeFactors ha_mem
  have hb_prime : b.Prime := Nat.prime_of_mem_primeFactors hb_mem
  have hc_prime : c.Prime := Nat.prime_of_mem_primeFactors hc_mem
  have ha2_dvd : a ^ 2 ∣ n := by rw [← hfa]; exact Nat.ordProj_dvd n a
  have hb2_dvd : b ^ 2 ∣ n := by rw [← hfb]; exact Nat.ordProj_dvd n b
  have hc_dvd : c ∣ n := Nat.dvd_of_mem_primeFactors hc_mem
  have hcop_ab : Nat.Coprime (a ^ 2) (b ^ 2) :=
    ((Nat.coprime_primes ha_prime hb_prime).2 hab.ne).pow 2 2
  have hcop_abc : Nat.Coprime (a ^ 2 * b ^ 2) c :=
    (((Nat.coprime_primes ha_prime hc_prime).2 (hab.trans hbc).ne).pow_left 2).mul_left
      (((Nat.coprime_primes hb_prime hc_prime).2 hbc.ne).pow_left 2)
  have habc_dvd : a ^ 2 * b ^ 2 * c ∣ n :=
    hcop_abc.mul_dvd_of_dvd_of_dvd (hcop_ab.mul_dvd_of_dvd_of_dvd ha2_dvd hb2_dvd) hc_dvd
  have hn_eq : t * (a ^ 2 * b ^ 2 * c) = n := Nat.div_mul_cancel habc_dvd
  have ht_dvd : t ∣ n := ⟨a ^ 2 * b ^ 2 * c, hn_eq.symm⟩
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_dvd_t : r ∣ t := Nat.dvd_of_mem_primeFactors hr_mem
  have hr_dvd_n : r ∣ n := dvd_trans hr_dvd_t ht_dvd
  have hr_mem_n : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_n, hn_ne⟩
  have hr_ne_b : r ≠ b := by
    intro heq
    subst heq
    rcases hr_dvd_t with ⟨k, hk⟩
    have hb3 : r ^ 3 ∣ n := by
      refine ⟨k * a ^ 2 * c, ?_⟩
      rw [← hn_eq, hk]
      ring
    have hle := (hb_prime.pow_dvd_iff_le_factorization hn_ne).1 hb3
    omega
  have hr_ne_c : r ≠ c := by
    intro heq
    subst heq
    rcases hr_dvd_t with ⟨k, hk⟩
    have hc2 : r ^ 2 ∣ n := by
      refine ⟨k * a ^ 2 * b ^ 2, ?_⟩
      rw [← hn_eq, hk]
      ring
    have hle := (hc_prime.pow_dvd_iff_le_factorization hn_ne).1 hc2
    omega
  have hr_le_a : r ≤ a := hmax r hr_mem_n hr_ne_b hr_ne_c
  have hr_le_b : r ≤ b := le_trans hr_le_a hab.le
  have hr_odd : Odd r := hodd.of_dvd_nat hr_dvd_n
  have hr3 : 3 ≤ r := by
    have hr2 := hr_prime.two_le
    rcases hr_odd with ⟨k, hk⟩
    omega
  -- Show 4 <= t.factorization r from c | sigma(r^e) and orderOf (r : ZMod c) = 7
  set e := t.factorization r
  have hsig_eq : (r ^ e).divisors.sum id = ∑ i ∈ Finset.range (e + 1), r ^ i := by
    rw [Nat.divisors_prime_pow hr_prime]
    simp
  have hc_dvd_pow_sub : (c : ℤ) ∣ (r : ℤ) ^ (e + 1) - 1 := by
    have h1 : (c : ℤ) ∣ ∑ i ∈ Finset.range (e + 1), (r : ℤ) ^ i := by
      rw [hsig_eq] at hc_dvd_sig
      exact_mod_cast hc_dvd_sig
    rw [← geom_sum_nat_mul_sub r e]
    exact dvd_mul_of_dvd_right h1 _
  have hpow_one : (r : ZMod c) ^ (e + 1) = 1 := by
    have h0 : (((r : ℤ) ^ (e + 1) - 1 : ℤ) : ZMod c) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ c).mpr hc_dvd_pow_sub
    have hsub : (r : ZMod c) ^ (e + 1) - 1 = 0 := by
      simpa using h0
    exact sub_eq_zero.mp hsub
  have h7_dvd : 7 ∣ e + 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hpow_one
  have he_ge4 : 4 ≤ e := by
    have hge7 : 7 ≤ e + 1 := Nat.le_of_dvd (Nat.succ_pos e) h7_dvd
    omega
  have hr4_le_u : r ^ 4 ≤ u := by
    have hu_pos : 0 < u := by
      dsimp only [u]
      refine Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => ?_)
      exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
    have hmin : min 4 e = 4 := Nat.min_eq_left he_ge4
    have hdvd_u : r ^ 4 ∣ u := by
      rw [← hmin]
      exact Finset.dvd_prod_of_mem (fun q => q ^ min 4 (t.factorization q)) hr_mem
    exact Nat.le_of_dvd hu_pos hdvd_u
  -- Show c < 2 * r^6 from orderOf (r : ZMod c) = 7
  have hr7_one : (r : ZMod c) ^ 7 = 1 := by
    have h := pow_orderOf_eq_one (r : ZMod c)
    rwa [hord] at h
  have hr_ne_one : (r : ZMod c) ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hord
    omega
  have hc_ndvd_sub : ¬ c ∣ r - 1 := by
    intro hdvd
    have h1r : 1 ≤ r := by omega
    have h0 : (((r - 1 : ℕ) : ZMod c)) = 0 := (ZMod.natCast_eq_zero_iff _ c).mpr hdvd
    have hsub : (r : ZMod c) - 1 = 0 := by
      rw [Nat.cast_sub h1r, Nat.cast_one] at h0
      exact h0
    exact hr_ne_one (sub_eq_zero.mp hsub)
  have hc_dvd_r7 : c ∣ r ^ 7 - 1 := by
    have h0 : (((r ^ 7 - 1 : ℕ) : ZMod c)) = 0 := by
      have h1r7 : 1 ≤ r ^ 7 := one_le_pow₀ (by omega)
      rw [Nat.cast_sub h1r7, Nat.cast_pow, Nat.cast_one, hr7_one, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ c).mp h0
  have hr7_factor : r ^ 7 - 1 = (r - 1) * (r ^ 6 + r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + r + 1) := by
    have h1r : 1 ≤ r := by omega
    have h1r7 : 1 ≤ r ^ 7 := one_le_pow₀ (by omega)
    zify [h1r, h1r7]
    ring
  rw [hr7_factor] at hc_dvd_r7
  have hc_dvd_phi7 : c ∣ r ^ 6 + r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + r + 1 :=
    (hc_prime.dvd_mul.mp hc_dvd_r7).resolve_left hc_ndvd_sub
  have hc_lt : c < 2 * r ^ 6 := by
    have hc_le : c ≤ r ^ 6 + r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + r + 1 :=
      Nat.le_of_dvd (by positivity) hc_dvd_phi7
    exact lt_of_le_of_lt hc_le (sum_pow_six_lt hr3)
  -- Conclude c^5 < 2^7 * a^2 * b^2 * u^7
  have hc5_lt : c ^ 5 < (2 * r ^ 6) ^ 5 := Nat.pow_lt_pow_left hc_lt (by decide)
  have hr30_le : r ^ 30 ≤ r ^ 32 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpow_le : r ^ 32 ≤ a ^ 2 * b ^ 2 * u ^ 7 := by
    have ha2 : r ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hr_le_a 2
    have hb2 : r ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hr_le_b 2
    have hu7 : (r ^ 4) ^ 7 ≤ u ^ 7 := Nat.pow_le_pow_left hr4_le_u 7
    have hprod : r ^ 2 * r ^ 2 * (r ^ 4) ^ 7 ≤ a ^ 2 * b ^ 2 * u ^ 7 :=
      Nat.mul_le_mul (Nat.mul_le_mul ha2 hb2) hu7
    calc r ^ 32 = r ^ 2 * r ^ 2 * (r ^ 4) ^ 7 := by ring
      _ ≤ a ^ 2 * b ^ 2 * u ^ 7 := hprod
  calc c ^ 5 < (2 * r ^ 6) ^ 5 := hc5_lt
    _ = 32 * r ^ 30 := by ring
    _ ≤ 128 * r ^ 32 := Nat.mul_le_mul (by decide) hr30_le
    _ = 2 ^ 7 * r ^ 32 := by ring
    _ ≤ 2 ^ 7 * (a ^ 2 * b ^ 2 * u ^ 7) := Nat.mul_le_mul_left _ hpow_le
    _ = 2 ^ 7 * a ^ 2 * b ^ 2 * u ^ 7 := by ring

end RedBOrderSevenFourthPowerCapAux

theorem Conjectures.OddPerfect.RedBOrderSevenFourthPowerCap : (by
  classical
  exact
    ∀ n a b c : ℕ, Odd n → n.Perfect →
      a ∈ n.primeFactors → b ∈ n.primeFactors → c ∈ n.primeFactors →
      a < b → b < c →
      (∀ p ∈ n.primeFactors, p ≠ b → p ≠ c → p ≤ a) →
      n.factorization a = 2 → n.factorization b = 2 → n.factorization c = 1 →
      let t := n / (a^2*b^2*c)
      let u := ∏ q ∈ t.primeFactors, q^(min 4 (t.factorization q))
      (∃ r ∈ t.primeFactors, c ∣ (r^(t.factorization r)).divisors.sum id ∧
        orderOf (r : ZMod c) = 7) →
      c^5 < 2^7*a^2*b^2*u^7) := by
  exact RedBOrderSevenFourthPowerCapAux.main_proof

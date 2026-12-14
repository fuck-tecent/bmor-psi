import Mathlib
import Conjectures.Goldbach.Dusart1999ExplicitNthPrimeBounds.CertRun

/-!
# Soundness Proof for the One-Sided SWAR Bitmask Sieve Certificate

Proves `dusart_lower_450_to_2600000`: for every `450 ≤ n ≤ 2600000`,
`n * (log n + log (log n) - 1) < Nat.nth Nat.Prime (n - 1)`.
-/

namespace Dusart1999

open Real Finset

/-! ### Part 0: Bridge between Nat.primeCounting and Nat.nth Nat.Prime -/

lemma nth_prime_gt_of_primeCounting_lt {n : ℕ} {x : ℝ} (hn : 1 ≤ n)
    (hpc : Nat.primeCounting ⌊x⌋₊ < n) :
    x < (Nat.nth Nat.Prime (n - 1) : ℝ) := by
  by_cases hx0 : x < 0
  · have hp0 : (0 : ℝ) ≤ (Nat.nth Nat.Prime (n - 1) : ℝ) := Nat.cast_nonneg _
    linarith only [hx0, hp0]
  · push Not at hx0
    have hlt : ⌊x⌋₊ < Nat.nth Nat.Prime (n - 1) := by
      by_contra hle
      push Not at hle
      have hpr : Nat.Prime (Nat.nth Nat.Prime (n - 1)) :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
      have hcnt : Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1)) = n - 1 :=
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (n - 1)
      have hsucc : Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1) + 1) = n := by
        rw [Nat.count_succ, ite_eq_left hpr, hcnt]; omega
      have hmono : Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1) + 1) ≤ Nat.count Nat.Prime (⌊x⌋₊ + 1) :=
        Nat.count_monotone Nat.Prime (by omega)
      have hpc_eq : Nat.primeCounting ⌊x⌋₊ = Nat.count Nat.Prime (⌊x⌋₊ + 1) := rfl
      omega
    have h1 : (⌊x⌋₊ : ℝ) + 1 ≤ (Nat.nth Nat.Prime (n - 1) : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hlt)
    linarith only [Nat.lt_floor_add_one x, h1]

lemma nth_prime_lt_of_lt_primeCounting {n : ℕ} {x : ℝ} (hn : 1 ≤ n) (hx0 : 0 ≤ x)
    (hpc : n < Nat.primeCounting ⌊x⌋₊) :
    (Nat.nth Nat.Prime (n - 1) : ℝ) < x := by
  have hlt : Nat.nth Nat.Prime (n - 1) < ⌊x⌋₊ := by
    by_contra hle
    push Not at hle
    have hpr : Nat.Prime (Nat.nth Nat.Prime (n - 1)) :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
    have hcnt : Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1)) = n - 1 :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (n - 1)
    have hsucc : Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1) + 1) = n := by
      rw [Nat.count_succ, ite_eq_left hpr, hcnt]; omega
    have hmono : Nat.count Nat.Prime (⌊x⌋₊ + 1) ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1) + 1) :=
      Nat.count_monotone Nat.Prime (by omega)
    have hpc_eq : Nat.primeCounting ⌊x⌋₊ = Nat.count Nat.Prime (⌊x⌋₊ + 1) := rfl
    omega
  have h1 : (Nat.nth Nat.Prime (n - 1) : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast hlt
  exact lt_of_lt_of_le h1 (Nat.floor_le hx0)

/-! ### Part 1: Bitwise sieve one-sided soundness -/

private lemma geom_quot_succ (p m : ℕ) (hp : 0 < p) :
    (2 ^ (p * (m + 1)) - 1) / (2 ^ p - 1) =
      ((2 ^ (p * m) - 1) / (2 ^ p - 1)) * 2 ^ p + 1 := by
  have hd : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := Nat.le_self_pow hp.ne' 2
    omega
  have hstep : ∀ k : ℕ, 2 ^ (p * (k + 1)) - 1 = (2 ^ (p * k) - 1) * 2 ^ p + (2 ^ p - 1) := by
    intro k
    have ha : 1 ≤ 2 ^ (p * k) := Nat.one_le_pow _ _ (by decide)
    have hb : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by decide)
    rw [Nat.mul_add, Nat.mul_one, pow_add]
    zify [ha, hb, show 1 ≤ 2 ^ (p * k) * 2 ^ p from Nat.mul_pos ha hb]
    ring
  have hdvd : (2 ^ p - 1) ∣ (2 ^ (p * m) - 1) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [hstep k]
      exact dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl
  obtain ⟨q, hq⟩ := hdvd
  rw [hstep m, hq]
  have h2 : (2 ^ p - 1) * q * 2 ^ p + (2 ^ p - 1) = (2 ^ p - 1) * (q * 2 ^ p + 1) := by ring
  rw [h2, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]

private lemma geom_quot_testBit (p m i : ℕ) (hp : 0 < p) :
    ((2 ^ (p * m) - 1) / (2 ^ p - 1)).testBit i = (decide (i < p * m) && decide (i % p = 0)) := by
  induction m generalizing i with
  | zero => simp
  | succ k ih =>
    rw [geom_quot_succ p k hp]
    set q := (2 ^ (p * k) - 1) / (2 ^ p - 1)
    by_cases hi : i < p
    · have hdiv_eq : (q * 2 ^ p + 1) / 2 ^ i = q * 2 ^ (p - i) + 1 / 2 ^ i := by
        have hp_eq : p = (p - i) + i := by omega
        have hmul : q * 2 ^ p = 2 ^ i * (q * 2 ^ (p - i)) := by
          rw [mul_left_comm, ← pow_add, add_comm i, ← hp_eq]
        rw [hmul, Nat.mul_add_div (pow_pos (by decide : 0 < 2) i)]
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq]
      by_cases hi0 : i = 0
      · subst hi0
        have h2d : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne'
        have heven : (q * 2 ^ p) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2d q)
        have hmod1 : (q * 2 ^ p + 1) % 2 = 1 := by omega
        simp [hp, hmod1]
      · have hpi : 1 ≤ p - i := by omega
        have h2d : 2 ∣ 2 ^ (p - i) := dvd_pow_self 2 (by omega)
        have h1d : 1 / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.one_lt_pow hi0 (by decide))
        rw [h1d, add_zero]
        have heven : (q * 2 ^ (p - i)) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2d q)
        have hmod : i % p = i := Nat.mod_eq_of_lt hi
        simp [heven, hmod, hi0]
    · have hge : p ≤ i := by omega
      have hdiv_eq : (q * 2 ^ p + 1) / 2 ^ i = q / 2 ^ (i - p) := by
        have hi_eq : i = p + (i - p) := by omega
        conv_lhs => rw [hi_eq, pow_add, ← Nat.div_div_eq_div_mul]
        have h1 : (q * 2 ^ p + 1) / 2 ^ p = q := by
          rw [mul_comm q (2 ^ p), Nat.mul_add_div (pow_pos (by decide : 0 < 2) p),
            Nat.div_eq_of_lt (Nat.one_lt_pow hp.ne' (by decide)), add_zero]
        rw [h1]
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq, ← Nat.testBit_eq_decide_div_mod_eq, ih (i - p)]
      have hlt_iff : i - p < p * k ↔ i < p * (k + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hmod_iff : (i - p) % p = 0 ↔ i % p = 0 := by
        have : i = (i - p) + p := by omega
        conv_rhs => rw [this, Nat.add_mod_right]
      simp [hlt_iff, hmod_iff]

private lemma mkPat_testBit (W p i : ℕ) (hp : 0 < p) :
    (mkPat W p).testBit i = true → i % p = 0 := by
  unfold mkPat
  simp only [Nat.shiftLeft_eq, one_mul]
  rw [geom_quot_testBit p (W / p + 1) i hp]
  intro h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

private lemma firstHit_spec (start p : ℕ) (hp3 : 3 ≤ p) (hpOdd : Odd p) :
    let m := 2 * (start + firstHit start p) + 1
    p * p ≤ m ∧ p ∣ m := by
  dsimp only [firstHit]
  set minVal := if 2 * start + 1 < p * p then p * p else 2 * start + 1
  set rem := minVal % p
  set hit := if rem == 0 then minVal else minVal + (p - rem)
  set oddHit := if hit % 2 == 0 then hit + p else hit
  have hp0 : 0 < p := by omega
  have hmin_ge_start : 2 * start + 1 ≤ minVal := by
    dsimp [minVal]; split_ifs <;> omega
  have hmin_ge_sq : p * p ≤ minVal := by
    dsimp [minVal]; split_ifs <;> omega
  have hhit_ge : minVal ≤ hit := by
    dsimp [hit]; split_ifs <;> omega
  have hhit_dvd : p ∣ hit := by
    dsimp [hit]
    by_cases hr : rem = 0
    · simp only [hr, beq_self_eq_true, ↓reduceIte]
      exact Nat.dvd_of_mod_eq_zero hr
    · have hbeq : (rem == 0) = false := beq_false_of_ne hr
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hlt : rem < p := Nat.mod_lt minVal hp0
      have hdm := Nat.div_add_mod minVal p
      have : minVal + (p - rem) = p * (minVal / p + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      exact ⟨minVal / p + 1, this⟩
  have hodd_ge : hit ≤ oddHit := by
    dsimp [oddHit]; split_ifs <;> omega
  have hodd_dvd : p ∣ oddHit := by
    dsimp [oddHit]; split_ifs
    · exact dvd_add hhit_dvd dvd_rfl
    · exact hhit_dvd
  have hodd_odd : oddHit % 2 = 1 := by
    obtain ⟨t, ht⟩ := hpOdd
    dsimp [oddHit]
    by_cases he : hit % 2 = 0
    · simp only [he, beq_self_eq_true, ↓reduceIte]; omega
    · have hbeq : (hit % 2 == 0) = false := beq_false_of_ne he
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have heq : 2 * (start + (oddHit - (2 * start + 1)) / 2) + 1 = oddHit := by omega
  rw [heq]
  exact ⟨le_trans hmin_ge_sq (le_trans hhit_ge hodd_ge), hodd_dvd⟩

private lemma sievePrime_preserves_prime (start W mask : ℕ) (pp : ℕ × ℕ)
    (hpp : 3 ≤ pp.1 ∧ Odd pp.1 ∧ pp.2 = mkPat W pp.1)
    (i : ℕ) (hprime : Nat.Prime (2 * (start + i) + 1)) (h0 : mask.testBit i = false) :
    (sievePrime start W mask pp).testBit i = false := by
  unfold sievePrime
  dsimp only
  split_ifs with hr
  · exact h0
  · rw [Nat.testBit_or, h0, Bool.false_or, Nat.testBit_shiftLeft]
    by_cases hri : firstHit start pp.1 ≤ i
    · simp only [decide_eq_true hri, Bool.true_and]
      by_contra htrue
      have hbit : pp.2.testBit (i - firstHit start pp.1) = true := by
        cases h : pp.2.testBit (i - firstHit start pp.1) <;> simp_all
      rw [hpp.2.2] at hbit
      have hmod := mkPat_testBit W pp.1 (i - firstHit start pp.1) (by omega) hbit
      have hfh := firstHit_spec start pp.1 hpp.1 hpp.2.1
      have hdvd_diff : pp.1 ∣ (i - firstHit start pp.1) := Nat.dvd_of_mod_eq_zero hmod
      have heq_m : 2 * (start + i) + 1 =
          (2 * (start + firstHit start pp.1) + 1) + 2 * (i - firstHit start pp.1) := by omega
      have hdvd_m : pp.1 ∣ (2 * (start + i) + 1) := by
        rw [heq_m]
        exact dvd_add hfh.2 (dvd_mul_of_dvd_right hdvd_diff 2)
      have hgt : pp.1 < 2 * (start + i) + 1 := by
        have h1 : pp.1 < pp.1 * pp.1 := by nlinarith only [hpp.1]
        omega
      rcases hprime.eq_one_or_self_of_dvd pp.1 hdvd_m with h1 | h2
      · omega
      · omega
    · simp [hri]

private lemma foldl_sievePrime_preserves_prime (start W : ℕ) (primes : List (ℕ × ℕ))
    (hprimes : ∀ pp ∈ primes, 3 ≤ pp.1 ∧ Odd pp.1 ∧ pp.2 = mkPat W pp.1)
    (i : ℕ) (hprime : Nat.Prime (2 * (start + i) + 1)) :
    ∀ mask : ℕ, mask.testBit i = false →
      (primes.foldl (sievePrime start W) mask).testBit i = false := by
  induction primes with
  | nil => intro mask h; exact h
  | cons pp rest ih =>
    intro mask h
    simp only [List.foldl_cons]
    refine ih (fun q hq => hprimes q (List.mem_cons_of_mem pp hq)) _ ?_
    exact sievePrime_preserves_prime start W mask pp (hprimes pp List.mem_cons_self) i hprime h

private lemma testBit_sub_and_full (W comp i : ℕ) (hi : i < W) :
    (((1 <<< W) - 1) - (comp &&& ((1 <<< W) - 1))).testBit i = !(comp.testBit i) := by
  set full := (1 <<< W) - 1
  have hfull_eq : full = 2 ^ W - 1 := by simp [full, Nat.shiftLeft_eq]
  set c := comp &&& full
  have hc_le : c ≤ full := Nat.and_le_right
  have hc_lt : c < 2 ^ W := by
    have : 0 < 2 ^ W := pow_pos (by decide) W
    omega
  have hc_bit : ∀ j, c.testBit j = (comp.testBit j && decide (j < W)) := by
    intro j
    rw [Nat.testBit_and, hfull_eq, Nat.testBit_two_pow_sub_one]
  have hxor : (full - c) = full ^^^ c := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor, hfull_eq, Nat.testBit_two_pow_sub_one]
    have hcomp : ∀ (k x j : ℕ), x < 2 ^ k →
        ((2 ^ k - 1) - x).testBit j = (decide (j < k) != x.testBit j) := by
      intro k
      induction k with
      | zero =>
        intro x j hx
        have hx0 : x = 0 := by omega
        subst hx0; simp
      | succ k ih =>
        intro x j hx
        have hx2 : x / 2 < 2 ^ k := by rw [pow_succ] at hx; omega
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        have hpow : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [pow_succ]; omega
        cases j with
        | zero =>
          simp only [Nat.testBit_zero, Nat.zero_lt_succ, decide_true]
          have hmod : ((2 ^ (k + 1) - 1) - x) % 2 = 1 - x % 2 := by omega
          rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [hmod, h]
        | succ j =>
          rw [Nat.testBit_succ, Nat.testBit_succ]
          have hdiv : ((2 ^ (k + 1) - 1) - x) / 2 = (2 ^ k - 1) - x / 2 := by omega
          rw [hdiv, ih (x / 2) j hx2]
          simp
    exact hcomp W c j hc_lt
  rw [hxor, Nat.testBit_xor, hfull_eq, Nat.testBit_two_pow_sub_one, hc_bit i]
  simp [hi]

private lemma sieveBlock_prime_bit (start W : ℕ) (primes : List (ℕ × ℕ))
    (hprimes : ∀ pp ∈ primes, 3 ≤ pp.1 ∧ Odd pp.1 ∧ pp.2 = mkPat W pp.1)
    (i : ℕ) (hi : i < W) (hprime : Nat.Prime (2 * (start + i) + 1)) :
    (sieveBlock start W ((1 <<< W) - 1) primes).testBit i = true := by
  unfold sieveBlock
  rw [testBit_sub_and_full W _ i hi]
  rw [foldl_sievePrime_preserves_prime start W primes hprimes i hprime 0 (by simp)]
  rfl

private lemma oddPrimeTableGo_spec (W fuel k : ℕ) (hkOdd : Odd k ∨ k < 3) (acc : List (ℕ × ℕ))
    (hacc : ∀ pp ∈ acc, 3 ≤ pp.1 ∧ Odd pp.1 ∧ pp.2 = mkPat W pp.1) :
    ∀ pp ∈ oddPrimeTableGo W fuel k acc, 3 ≤ pp.1 ∧ Odd pp.1 ∧ pp.2 = mkPat W pp.1 := by
  induction fuel generalizing k acc with
  | zero => exact hacc
  | succ f ih =>
    unfold oddPrimeTableGo
    split_ifs with hlt hpr
    · exact hacc
    · refine ih (k - 2) ?_ _ ?_
      · rcases hkOdd with ⟨t, ht⟩ | h3
        · by_cases h5 : k < 5
          · exact Or.inr (by omega)
          · exact Or.inl ⟨t - 1, by omega⟩
        · omega
      · intro pp hpp
        rcases List.mem_cons.mp hpp with rfl | hmem
        · refine ⟨by omega, ?_, rfl⟩
          rcases hkOdd with h | h <;> [exact h; omega]
        · exact hacc pp hmem
    · refine ih (k - 2) ?_ acc hacc
      rcases hkOdd with ⟨t, ht⟩ | h3
      · by_cases h5 : k < 5
        · exact Or.inr (by omega)
        · exact Or.inl ⟨t - 1, by omega⟩
      · omega

private lemma oddPrimeTable_spec (N W : ℕ) :
    ∀ pp ∈ oddPrimeTable N W, 3 ≤ pp.1 ∧ Odd pp.1 ∧ pp.2 = mkPat W pp.1 := by
  unfold oddPrimeTable
  refine oddPrimeTableGo_spec W _ _ ?_ [] (by simp)
  split_ifs with he
  · by_cases h0 : N = 0
    · right; omega
    · left
      have hmod : N % 2 = 0 := by simpa using he
      exact ⟨N / 2 - 1, by omega⟩
  · left
    have hmod : N % 2 ≠ 0 := by simpa using he
    exact ⟨N / 2, by omega⟩

/-! ### Part 2: SWAR popcount soundness -/

private def bitSum (W x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range W, if x.testBit i then 1 else 0

private def laneSum (W s x : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (W / s), (x / 2 ^ (j * s)) % 2 ^ s

private lemma laneSum_one (W x : ℕ) : laneSum W 1 x = bitSum W x := by
  unfold laneSum bitSum
  simp only [Nat.div_one, mul_one, pow_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h | h <;> simp [h]

private lemma laneSum_self (W x : ℕ) (hW : 0 < W) (hx : x < 2 ^ W) : laneSum W W x = x := by
  unfold laneSum
  rw [Nat.div_self hW, Finset.range_one, Finset.sum_singleton]
  simp [Nat.mod_eq_of_lt hx]

private lemma swarMask_testBit (W s i : ℕ) (hs : 0 < s) (hdvd : 2 * s ∣ W) :
    (swarMask W s).testBit i = (decide (i < W) && decide ((i / s) % 2 = 0)) := by
  unfold swarMask
  obtain ⟨m, hm⟩ := hdvd
  simp only [Nat.shiftLeft_eq, one_mul]
  rw [hm]
  have hmul : ∀ (k i : ℕ),
      (((2 ^ (2 * s * k) - 1) / (2 ^ (2 * s) - 1)) * (2 ^ s - 1)).testBit i =
        (decide (i < 2 * s * k) && decide ((i / s) % 2 = 0)) := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [geom_quot_succ (2 * s) k (by omega)]
      set qk := (2 ^ (2 * s * k) - 1) / (2 ^ (2 * s) - 1)
      have heq : (qk * 2 ^ (2 * s) + 1) * (2 ^ s - 1) = (qk * (2 ^ s - 1)) * 2 ^ (2 * s) + (2 ^ s - 1) := by
        ring
      rw [heq]
      have h2s_lt : 2 ^ s - 1 < 2 ^ (2 * s) := by
        have h1 : 2 ^ s ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 0 < 2 ^ s := pow_pos (by decide) s
        omega
      by_cases hi : i < 2 * s
      · have hdiv_eq : ((qk * (2 ^ s - 1)) * 2 ^ (2 * s) + (2 ^ s - 1)) / 2 ^ i =
            (qk * (2 ^ s - 1)) * 2 ^ (2 * s - i) + (2 ^ s - 1) / 2 ^ i := by
          have hmul2 : (qk * (2 ^ s - 1)) * 2 ^ (2 * s) = 2 ^ i * ((qk * (2 ^ s - 1)) * 2 ^ (2 * s - i)) := by
            rw [mul_left_comm, ← pow_add, show i + (2 * s - i) = 2 * s by omega]
          rw [hmul2, Nat.mul_add_div (pow_pos (by decide : 0 < 2) i)]
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq]
        have h2d : 2 ∣ 2 ^ (2 * s - i) := dvd_pow_self 2 (by omega)
        have hmod : ((qk * (2 ^ s - 1)) * 2 ^ (2 * s - i) + (2 ^ s - 1) / 2 ^ i) % 2 =
            ((2 ^ s - 1) / 2 ^ i) % 2 := by
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2d _), zero_add, Nat.mod_mod]
        rw [hmod, ← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_two_pow_sub_one]
        have hlt_k : i < 2 * s * (k + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        have hdiv_s : i < s ↔ (i / s) % 2 = 0 := by
          constructor
          · intro h; rw [Nat.div_eq_of_lt h]
          · intro h
            have hlt2 : i / s < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
            have h0 : i / s = 0 := by
              rcases Nat.eq_zero_or_pos (i / s) with h0 | hpos
              · exact h0
              · have h1 : i / s = 1 := by omega
                rw [h1] at h; norm_num at h
            exact (Nat.div_eq_zero_iff_lt hs).mp h0
        simp [hlt_k, hdiv_s]
      · have hdiv_eq : ((qk * (2 ^ s - 1)) * 2 ^ (2 * s) + (2 ^ s - 1)) / 2 ^ i =
            (qk * (2 ^ s - 1)) / 2 ^ (i - 2 * s) := by
          have hi_eq : i = 2 * s + (i - 2 * s) := by omega
          conv_lhs => rw [hi_eq, pow_add, ← Nat.div_div_eq_div_mul]
          have h1 : ((qk * (2 ^ s - 1)) * 2 ^ (2 * s) + (2 ^ s - 1)) / 2 ^ (2 * s) = qk * (2 ^ s - 1) := by
            rw [mul_comm (qk * (2 ^ s - 1)) (2 ^ (2 * s)),
              Nat.mul_add_div (pow_pos (by decide : 0 < 2) (2 * s)), Nat.div_eq_of_lt h2s_lt, add_zero]
          rw [h1]
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq, ← Nat.testBit_eq_decide_div_mod_eq, ih (i - 2 * s)]
        have hlt_iff : i - 2 * s < 2 * s * k ↔ i < 2 * s * (k + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        have hdiv_iff : ((i - 2 * s) / s) % 2 = 0 ↔ (i / s) % 2 = 0 := by
          have h1 : i = (i - 2 * s) + s * 2 := by omega
          conv_rhs => rw [h1, Nat.add_mul_div_left _ _ hs, Nat.add_mod_right]
        simp [hlt_iff, hdiv_iff]
  exact hmul m i

private lemma lane_extract_eq (W s x j : ℕ) (hs : 0 < s) (hdvd : 2 * s ∣ W)
    (hj : j < W / (2 * s)) :
    ((x &&& swarMask W s) / 2 ^ (j * (2 * s))) % 2 ^ (2 * s) = (x / 2 ^ ((2 * j) * s)) % 2 ^ s ∧
    (((x >>> s) &&& swarMask W s) / 2 ^ (j * (2 * s))) % 2 ^ (2 * s) = (x / 2 ^ ((2 * j + 1) * s)) % 2 ^ s := by
  have hlt1 : ∀ k < 2 * s, j * (2 * s) + k < W := by
    intro k hk
    have hmul : (j + 1) * (2 * s) ≤ W := by
      have : j + 1 ≤ W / (2 * s) := hj
      exact (Nat.mul_le_mul_right (2 * s) this).trans (Nat.div_mul_le_self W (2 * s))
    rw [Nat.add_mul, one_mul] at hmul; omega
  constructor
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
      ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
      Nat.testBit_and, swarMask_testBit W s _ hs hdvd]
    by_cases hk : k < s
    · have hk2 : k < 2 * s := by omega
      have hdiv : (j * (2 * s) + k) / s = 2 * j := by
        have : j * (2 * s) + k = k + s * (2 * j) := by ring
        rw [this, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hk, zero_add]
      have hmul_eq : 2 * j * s + k = j * (2 * s) + k := by ring
      rw [hmul_eq]
      simp [hk, hk2, hlt1 k hk2, hdiv]
    · by_cases hk2 : k < 2 * s
      · have hdiv : (j * (2 * s) + k) / s = 2 * j + 1 := by
          have : j * (2 * s) + k = (k - s) + s * (2 * j + 1) := by
            have : s * (2 * j + 1) = j * (2 * s) + s := by ring
            omega
          rw [this, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt (by omega), zero_add]
        simp [hk, hk2, hlt1 k hk2, hdiv]
      · simp [hk, hk2]
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
      ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
      Nat.testBit_and, Nat.testBit_shiftRight, swarMask_testBit W s _ hs hdvd]
    by_cases hk : k < s
    · have hk2 : k < 2 * s := by omega
      have hdiv : (j * (2 * s) + k) / s = 2 * j := by
        have : j * (2 * s) + k = k + s * (2 * j) := by ring
        rw [this, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hk, zero_add]
      have hmul_eq : s + (j * (2 * s) + k) = (2 * j + 1) * s + k := by ring
      simp [hk, hk2, hlt1 k hk2, hdiv, hmul_eq]
    · by_cases hk2 : k < 2 * s
      · have hdiv : (j * (2 * s) + k) / s = 2 * j + 1 := by
          have : j * (2 * s) + k = (k - s) + s * (2 * j + 1) := by
            have : s * (2 * j + 1) = j * (2 * s) + s := by ring
            omega
          rw [this, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt (by omega), zero_add]
        simp [hk, hk2, hlt1 k hk2, hdiv]
      · simp [hk, hk2]

private lemma lane_add_no_carry (m B a b : ℕ) (hB : 0 < B)
    (ha : a < B ^ m) (hb : b < B ^ m)
    (hno : ∀ j < m, (a / B ^ j) % B + (b / B ^ j) % B < B) :
    a + b < B ^ m ∧ ∀ j < m, ((a + b) / B ^ j) % B = (a / B ^ j) % B + (b / B ^ j) % B := by
  induction m generalizing a b with
  | zero =>
    simp only [pow_zero] at ha hb
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0; simp
  | succ m ih =>
    have ha' : a / B < B ^ m := by rw [pow_succ'] at ha; exact Nat.div_lt_of_lt_mul ha
    have hb' : b / B < B ^ m := by rw [pow_succ'] at hb; exact Nat.div_lt_of_lt_mul hb
    have h0 := hno 0 (Nat.succ_pos m)
    simp only [pow_zero, Nat.div_one] at h0
    have hno' : ∀ j < m, ((a / B) / B ^ j) % B + ((b / B) / B ^ j) % B < B := by
      intro j hj
      have h := hno (j + 1) (Nat.succ_lt_succ hj)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
      exact h
    obtain ⟨hsum_lt, hlanes⟩ := ih (a / B) (b / B) ha' hb' hno'
    have hdiv_add : (a + b) / B = a / B + b / B := by
      have hae := Nat.div_add_mod a B
      have hbe := Nat.div_add_mod b B
      have heq : a + b = B * (a / B + b / B) + (a % B + b % B) := by linarith
      rw [heq, Nat.mul_add_div hB, Nat.div_eq_of_lt h0, add_zero]
    have hmod_add : (a + b) % B = a % B + b % B := by
      have hae := Nat.div_add_mod a B
      have hbe := Nat.div_add_mod b B
      have heq : a + b = B * (a / B + b / B) + (a % B + b % B) := by linarith
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
    refine ⟨?_, ?_⟩
    · rw [pow_succ']
      have := Nat.div_add_mod (a + b) B
      rw [hdiv_add, hmod_add] at this
      have h1 : B * (a / B + b / B + 1) ≤ B * B ^ m := Nat.mul_le_mul_left B hsum_lt
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · intro j hj
      cases j with
      | zero => simpa using hmod_add
      | succ j =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv_add,
          ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        exact hlanes j (Nat.lt_of_succ_lt_succ hj)

private lemma swarMask_lt (W s : ℕ) (hs : 0 < s) : swarMask W s < 2 ^ W := by
  unfold swarMask
  simp only [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ s - 1 ≤ 2 ^ (2 * s) - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 1
  have h2 : ((2 ^ W - 1) / (2 ^ (2 * s) - 1)) * (2 ^ s - 1) ≤
      ((2 ^ W - 1) / (2 ^ (2 * s) - 1)) * (2 ^ (2 * s) - 1) := Nat.mul_le_mul_left _ h1
  have h3 : ((2 ^ W - 1) / (2 ^ (2 * s) - 1)) * (2 ^ (2 * s) - 1) ≤ 2 ^ W - 1 :=
    Nat.div_mul_le_self _ _
  have hpos : 0 < 2 ^ W := pow_pos (by decide) W
  omega

private lemma swar_step_spec (W s x : ℕ) (hs : 0 < s) (hdvd : 2 * s ∣ W)
    (_hx : x < 2 ^ W) (hbound : ∀ j < W / s, (x / 2 ^ (j * s)) % 2 ^ s ≤ s) :
    let y := (x &&& swarMask W s) + ((x >>> s) &&& swarMask W s)
    y < 2 ^ W ∧
    (∀ j < W / (2 * s), (y / 2 ^ (j * (2 * s))) % 2 ^ (2 * s) ≤ 2 * s) ∧
    laneSum W (2 * s) y = laneSum W s x := by
  set a := x &&& swarMask W s
  set b := (x >>> s) &&& swarMask W s
  obtain ⟨m, hm⟩ := hdvd
  have hmask_lt : swarMask W s < 2 ^ W := swarMask_lt W s hs
  have ha_lt : a < (2 ^ (2 * s)) ^ m := by
    rw [← pow_mul, ← hm]; exact lt_of_le_of_lt Nat.and_le_right hmask_lt
  have hb_lt : b < (2 ^ (2 * s)) ^ m := by
    rw [← pow_mul, ← hm]; exact lt_of_le_of_lt Nat.and_le_right hmask_lt
  have h2s_le : 2 * s < 2 ^ (2 * s) := Nat.lt_two_pow_self
  have hno : ∀ j < m, (a / (2 ^ (2 * s)) ^ j) % 2 ^ (2 * s) + (b / (2 ^ (2 * s)) ^ j) % 2 ^ (2 * s) < 2 ^ (2 * s) := by
    intro j hj
    have hj' : j < W / (2 * s) := by rw [hm, Nat.mul_div_cancel_left m (by omega)]; exact hj
    have hpow : (2 ^ (2 * s)) ^ j = 2 ^ (j * (2 * s)) := by rw [← pow_mul, mul_comm]
    rw [hpow]
    obtain ⟨h1, h2⟩ := lane_extract_eq W s x j hs ⟨m, hm⟩ hj'
    rw [h1, h2]
    have hWs : W / s = 2 * m := by
      have : W = s * (2 * m) := by rw [hm]; ring
      rw [this, Nat.mul_div_cancel_left _ hs]
    have hb1 := hbound (2 * j) (by omega)
    have hb2 := hbound (2 * j + 1) (by omega)
    omega
  obtain ⟨hsum_lt, hlanes⟩ := lane_add_no_carry m (2 ^ (2 * s)) a b (pow_pos (by decide) _) ha_lt hb_lt hno
  have hW_div : W / (2 * s) = m := by rw [hm, Nat.mul_div_cancel_left m (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · rw [← pow_mul, ← hm] at hsum_lt; exact hsum_lt
  · intro j hj
    rw [hW_div] at hj
    have hpow : 2 ^ (j * (2 * s)) = (2 ^ (2 * s)) ^ j := by rw [← pow_mul, mul_comm]
    rw [hpow, hlanes j hj, ← hpow]
    obtain ⟨h1, h2⟩ := lane_extract_eq W s x j hs ⟨m, hm⟩ (by omega)
    rw [h1, h2]
    have hWs : W / s = 2 * m := by
      have : W = s * (2 * m) := by rw [hm]; ring
      rw [this, Nat.mul_div_cancel_left _ hs]
    have hb1 := hbound (2 * j) (by omega)
    have hb2 := hbound (2 * j + 1) (by omega)
    omega
  · unfold laneSum
    have hWs : W / s = 2 * m := by
      have : W = s * (2 * m) := by rw [hm]; ring
      rw [this, Nat.mul_div_cancel_left _ hs]
    rw [hW_div, hWs]
    have hpair : ∀ k, (∑ i ∈ Finset.range (2 * k), (x / 2 ^ (i * s)) % 2 ^ s) =
        ∑ j ∈ Finset.range k, ((x / 2 ^ ((2 * j) * s)) % 2 ^ s + (x / 2 ^ ((2 * j + 1) * s)) % 2 ^ s) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, add_assoc]
    rw [hpair m]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j < m := Finset.mem_range.mp hj
    have hpow : 2 ^ (j * (2 * s)) = (2 ^ (2 * s)) ^ j := by rw [← pow_mul, mul_comm]
    rw [hpow, hlanes j hjm, ← hpow]
    obtain ⟨h1, h2⟩ := lane_extract_eq W s x j hs ⟨m, hm⟩ (by omega)
    rw [h1, h2]

private lemma popcountMasks_eq_bitSum (e : ℕ) (x : ℕ) (hx : x < 2 ^ (2 ^ e)) :
    popcountMasks (mkSwarMasks (2 ^ e)) x = bitSum (2 ^ e) x := by
  set W := 2 ^ e
  have hW_pos : 0 < W := pow_pos (by decide) e
  have hgo : ∀ (fuel k : ℕ) (acc : List (ℕ × ℕ)),
      k ≤ e → e - k ≤ fuel →
      mkSwarMasksGo fuel W (2 ^ k) acc =
        acc.reverse ++ (List.range (e - k)).map (fun j => (2 ^ (k + j), swarMask W (2 ^ (k + j)))) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k acc hk hle
      have heq : e - k = 0 := by omega
      simp [mkSwarMasksGo, heq]
    | succ fuel ih =>
      intro k acc hk hle
      unfold mkSwarMasksGo
      by_cases hke : k = e
      · subst hke; simp [W]
      · have hlt : 2 ^ k < W := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
        have hnotge : ¬(2 ^ k ≥ W) := by omega
        rw [ite_eq_right hnotge, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ']]
        rw [ih (k + 1) _ (by omega) (by omega)]
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        congr 1
        have hsub : e - k = (e - (k + 1)) + 1 := by omega
        rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero]
        congr 1
        refine List.map_congr_left fun j _ => ?_
        simp only [Function.comp_apply]
        rw [show k + (j + 1) = k + 1 + j by omega]
  have hmasks : mkSwarMasks W = (List.range e).map (fun j => (2 ^ j, swarMask W (2 ^ j))) := by
    unfold mkSwarMasks
    have hle : e ≤ W := Nat.le_of_lt Nat.lt_two_pow_self
    have h := hgo W 0 [] (Nat.zero_le e) (by omega)
    simpa using h
  unfold popcountMasks
  rw [hmasks]
  have hfold : ∀ k ≤ e,
      let y := ((List.range k).map (fun j => (2 ^ j, swarMask W (2 ^ j)))).foldl
        (fun acc sm => (acc &&& sm.2) + ((acc >>> sm.1) &&& sm.2)) x
      y < 2 ^ W ∧
      (∀ j < W / (2 ^ k), (y / 2 ^ (j * 2 ^ k)) % 2 ^ (2 ^ k) ≤ 2 ^ k) ∧
      laneSum W (2 ^ k) y = bitSum W x := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨hx, ?_, laneSum_one W x⟩
      intro j _
      have : (x / 2 ^ (j * 1)) % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    | succ k ih =>
      intro hk
      obtain ⟨hy_lt, hy_bd, hy_sum⟩ := ih (by omega)
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hdvd : 2 * 2 ^ k ∣ W := by
        rw [show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ']]
        exact Nat.pow_dvd_pow 2 hk
      have hstep := swar_step_spec W (2 ^ k) _ (pow_pos (by decide) k) hdvd hy_lt hy_bd
      rw [show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ']] at hstep
      exact ⟨hstep.1, hstep.2.1, hstep.2.2.trans hy_sum⟩
  obtain ⟨hy_lt, _, hy_sum⟩ := hfold e le_rfl
  rw [← hy_sum, laneSum_self W _ hW_pos hy_lt]

private lemma primeCounting_sub_le_bitSum (start W pm : ℕ) (hstart : 1 ≤ start)
    (hpm : ∀ i < W, Nat.Prime (2 * (start + i) + 1) → pm.testBit i = true) :
    Nat.primeCounting (2 * (start + W)) - Nat.primeCounting (2 * start) ≤ bitSum W pm := by
  have hcount_eq : ∀ N : ℕ, Nat.primeCounting N = ((Finset.Icc 1 N).filter Nat.Prime).card := by
    intro N
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h2.pos, by omega⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨by omega, h2⟩⟩
  rw [hcount_eq, hcount_eq]
  set A := (Finset.Icc 1 (2 * start)).filter Nat.Prime
  set B := (Finset.Icc 1 (2 * (start + W))).filter Nat.Prime
  have hsub : A ⊆ B := by
    intro p hp
    have hpf := Finset.mem_filter.mp hp
    have hpI := Finset.mem_Icc.mp hpf.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpI.1, by omega⟩, hpf.2⟩
  have hsdiff : (B \ A).card = B.card - A.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  rw [← hsdiff]
  set Bset := (Finset.range W).filter (fun i => pm.testBit i = true)
  have hbit_eq : bitSum W pm = Bset.card := by
    unfold bitSum; simp [Bset, Finset.sum_boole]
  rw [hbit_eq]
  -- Map each prime p ∈ B \ A to i = (p - 1) / 2 - start ∈ Bset
  refine Finset.card_le_card_of_injOn (fun p => (p - 1) / 2 - start) ?_ ?_
  · intro p hp
    have h1 := Finset.mem_sdiff.mp hp
    have hB := Finset.mem_filter.mp h1.1
    have hBI := Finset.mem_Icc.mp hB.1
    have hp_gt : 2 * start < p := by
      by_contra hle; exact h1.2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hBI.1, by omega⟩, hB.2⟩)
    have hne2 : p ≠ 2 := by omega
    have hodd : p % 2 = 1 := by
      rcases hB.2.eq_two_or_odd with h2 | ho
      · exact absurd h2 hne2
      · exact ho
    have hp_eq : 2 * (start + ((p - 1) / 2 - start)) + 1 = p := by omega
    have hi_lt : (p - 1) / 2 - start < W := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, hpm _ hi_lt (hp_eq.symm ▸ hB.2)⟩
  · intro a ha b hb hab
    dsimp only at hab
    have ha1 := Finset.mem_sdiff.mp ha
    have hb1 := Finset.mem_sdiff.mp hb
    have haB := Finset.mem_filter.mp ha1.1
    have hbB := Finset.mem_filter.mp hb1.1
    have ha_gt : 2 * start < a := by
      by_contra hle; exact ha1.2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp haB.1).1, by omega⟩, haB.2⟩)
    have hb_gt : 2 * start < b := by
      by_contra hle; exact hb1.2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hbB.1).1, by omega⟩, hbB.2⟩)
    have ha_odd : a % 2 = 1 := by
      rcases haB.2.eq_two_or_odd with h2 | ho <;> [omega; exact ho]
    have hb_odd : b % 2 = 1 := by
      rcases hbB.2.eq_two_or_odd with h2 | ho <;> [omega; exact ho]
    omega

/-! ### Part 3: Certified trapezoid log inequality and walk soundness -/

lemma log_div_le_trapezoid {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log (b / a) ≤ (b - a) * (a + b) / (2 * a * b) := by
  have hpos : ∀ t ∈ Set.Icc a b, 0 < t := fun t ht => lt_of_lt_of_le ha ht.1
  let f : ℝ → ℝ := fun t => (t - a) * (a + t) / (2 * a * t) - Real.log (t / a)
  have hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f ((t - a) ^ 2 / (2 * a * t ^ 2)) t := by
    intro t ht
    have ht0 : 0 < t := hpos t ht
    have h1 : HasDerivAt (fun x : ℝ => x / (2 * a) - a / (2 * x)) (1 / (2 * a) + a / (2 * t ^ 2)) t := by
      have ha1 : HasDerivAt (fun x : ℝ => x / (2 * a)) (1 / (2 * a)) t :=
        (hasDerivAt_id t).div_const (2 * a)
      have ha2 : HasDerivAt (fun x : ℝ => a * (2 * x)⁻¹) (-(a * 2) / (2 * t) ^ 2) t := by
        have hd : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
        have hi := hd.inv (by linarith)
        have hm := hi.const_mul a
        convert hm using 1
        ring
      have ha2' : HasDerivAt (fun x : ℝ => a / (2 * x)) (-(a * 2) / (2 * t) ^ 2) t := by
        simpa only [div_eq_mul_inv] using ha2
      have hsub := ha1.sub ha2'
      convert hsub using 1
      field_simp [ha.ne', ht0.ne']; ring
    have h2 : HasDerivAt (fun x : ℝ => Real.log (x / a)) (1 / t) t := by
      have hd : HasDerivAt (fun x : ℝ => x / a) (1 / a) t := (hasDerivAt_id t).div_const a
      have hl := Real.hasDerivAt_log (div_pos ht0 ha).ne'
      have hc : HasDerivAt (fun x : ℝ => Real.log (x / a)) ((t / a)⁻¹ * (1 / a)) t := by
        simpa [Function.comp_def] using hl.comp t hd
      convert hc using 1
      field_simp [ha.ne', ht0.ne']
    have hfeq : f =ᶠ[nhds t] (fun x : ℝ => x / (2 * a) - a / (2 * x) - Real.log (x / a)) := by
      filter_upwards [Ioi_mem_nhds ht0] with x hx
      have hx0 : (0 : ℝ) < x := Set.mem_Ioi.mp hx
      dsimp [f]
      field_simp [ha.ne', hx0.ne']; ring
    have hd := (h1.sub h2).congr_of_eventuallyEq hfeq
    convert hd using 1
    field_simp [ha.ne', ht0.ne']; ring
  have hmono : MonotoneOn f (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        rw [(hderiv t ht').deriv]
        have ht0 : 0 < t := hpos t ht'
        positivity)
  have hf0 : f a = 0 := by
    dsimp [f]; rw [div_self ha.ne', Real.log_one]; ring
  have hle := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  rw [hf0] at hle
  dsimp [f] at hle
  linarith only [hle]

lemma dLogHi_sound (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    Real.log ((b : ℝ) / (a : ℝ)) ≤ (dLogHi b a : ℝ) / (S : ℝ) := by
  by_cases heq : a = b
  · subst heq
    have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [div_self haR, Real.log_one]
    positivity
  · have hlt : a < b := lt_of_le_of_ne hab heq
    have hnotle : ¬(b ≤ a) := by omega
    unfold dLogHi
    rw [ite_eq_right hnotle]
    have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hb0 : 0 < b := by omega
    have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb0
    have htrap := log_div_le_trapezoid haR habR
    have hden : 0 < 2 * a * b := by positivity
    have hceil : (S * (b - a) * (a + b) : ℕ) ≤
        ((S * (b - a) * (a + b) + 2 * a * b - 1) / (2 * a * b)) * (2 * a * b) := by
      have h1 := Nat.lt_mul_div_succ (S * (b - a) * (a + b) + 2 * a * b - 1) hden
      rw [mul_comm (2 * a * b)] at h1
      have h2 : ((S * (b - a) * (a + b) + 2 * a * b - 1) / (2 * a * b) + 1) * (2 * a * b) =
          ((S * (b - a) * (a + b) + 2 * a * b - 1) / (2 * a * b)) * (2 * a * b) + 2 * a * b := by
        ring
      have h3 : 1 ≤ 2 * a * b := hden
      omega
    have hceilR : (S : ℝ) * ((b : ℝ) - (a : ℝ)) * ((a : ℝ) + (b : ℝ)) ≤
        (((S * (b - a) * (a + b) + 2 * a * b - 1) / (2 * a * b) : ℕ) : ℝ) * (2 * (a : ℝ) * (b : ℝ)) := by
      have hcast : ((S * (b - a) * (a + b) : ℕ) : ℝ) = (S : ℝ) * ((b : ℝ) - (a : ℝ)) * ((a : ℝ) + (b : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hab, Nat.cast_add]
      rw [← hcast]
      exact_mod_cast hceil
    have hdiv : ((b : ℝ) - (a : ℝ)) * ((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ)) ≤
        (((S * (b - a) * (a + b) + 2 * a * b - 1) / (2 * a * b) : ℕ) : ℝ) / (S : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by dsimp [S]; norm_num)]
      linarith only [hceilR]
    exact htrap.trans hdiv

/-! ### Part 4: Walk invariant and main certificate theorem -/

private noncomputable def xL (n : ℕ) : ℝ :=
  (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - 1)

private lemma xL_strictMono {a b : ℕ} (ha : 3 ≤ a) (hab : a < b) : xL a < xL b := by
  have haR : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith only [haR]
  have hlog_a : (1 : ℝ) < Real.log (a : ℝ) := by
    rw [Real.lt_log_iff_exp_lt ha_pos]
    linarith only [Real.exp_one_lt_d9, haR]
  have hlog_lt : Real.log (a : ℝ) < Real.log (b : ℝ) := Real.log_lt_log ha_pos habR
  have hll_a : (0 : ℝ) < Real.log (Real.log (a : ℝ)) := Real.log_pos hlog_a
  have hll_lt : Real.log (Real.log (a : ℝ)) < Real.log (Real.log (b : ℝ)) :=
    Real.log_lt_log (by linarith only [hlog_a]) hlog_lt
  unfold xL
  nlinarith only [ha_pos, habR, hlog_a, hlog_lt, hll_a, hll_lt]

private def CertInv (st : CertState) : Prop :=
  st.ok = true →
    Even st.a ∧ 2048 ≤ st.a ∧
    Nat.primeCounting st.a ≤ st.cnt ∧ 309 ≤ st.cnt ∧
    S ≤ st.logHi ∧
    Real.log (st.cnt : ℝ) ≤ (st.logHi : ℝ) / (S : ℝ) ∧
    Real.log ((st.logHi : ℝ) / (S : ℝ)) ≤ (st.llHi : ℝ) / (S : ℝ) ∧
    ∀ n : ℕ, 3 ≤ n → (2048 : ℝ) ≤ xL n → xL n < (st.a : ℝ) →
      Nat.primeCounting ⌊xL n⌋₊ < n

private lemma stepChunk_preserves_inv (e : ℕ) (st : CertState) (bits : ℕ)
    (hbits_lt : bits < 2 ^ (2 ^ e))
    (hbits_pr : ∀ i < 2 ^ e, Nat.Prime (st.a + 2 * i + 1) → bits.testBit i = true)
    (hinv : CertInv st) :
    CertInv (stepChunk (2 ^ e) (mkSwarMasks (2 ^ e)) st bits) := by
  intro hok'
  unfold stepChunk at hok' ⊢
  dsimp only at hok' ⊢
  simp only [Bool.and_eq_true, Nat.blt_eq] at hok'
  obtain ⟨hok, hchk⟩ := hok'
  obtain ⟨haEven, ha2048, hpc, hcnt309, hlogS, hlog, hll, hcov⟩ := hinv hok
  obtain ⟨start, hstart⟩ := haEven
  have ha_eq : st.a = 2 * start := by omega
  have hstart1 : 1 ≤ start := by omega
  set dc := popcountMasks (mkSwarMasks (2 ^ e)) bits
  have hdc_eq : dc = bitSum (2 ^ e) bits := popcountMasks_eq_bitSum e bits hbits_lt
  have hpc_step : Nat.primeCounting (st.a + 2 * 2 ^ e) - Nat.primeCounting st.a ≤ dc := by
    rw [hdc_eq, show st.a + 2 * 2 ^ e = 2 * (start + 2 ^ e) by omega, ha_eq]
    exact primeCounting_sub_le_bitSum start (2 ^ e) bits hstart1 fun i hi hp =>
      hbits_pr i hi (by rwa [show st.a + 2 * i + 1 = 2 * (start + i) + 1 by omega])
  have hpc' : Nat.primeCounting (st.a + 2 * 2 ^ e) ≤ st.cnt + dc := by omega
  set cnt' := st.cnt + dc
  set logHi' := if (dc == 0) = true then st.logHi else st.logHi + dLogHi cnt' st.cnt
  set llHi' := if (dc == 0) = true then st.llHi else st.llHi + dLogHi logHi' st.logHi
  have hlogS' : S ≤ logHi' := by
    dsimp [logHi']; split_ifs <;> omega
  have hlog' : Real.log (cnt' : ℝ) ≤ (logHi' : ℝ) / (S : ℝ) := by
    dsimp [logHi']
    by_cases hdc0 : dc = 0
    · simp only [hdc0, beq_self_eq_true, ↓reduceIte]
      have : cnt' = st.cnt := by omega
      rw [this]; exact hlog
    · have hbeq : (dc == 0) = false := beq_false_of_ne hdc0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hcnt_pos : (0 : ℝ) < (st.cnt : ℝ) := by exact_mod_cast (by omega : 0 < st.cnt)
      have hdiv := dLogHi_sound st.cnt cnt' (by omega) (by omega)
      rw [Real.log_div (by exact_mod_cast (by omega : cnt' ≠ 0)) hcnt_pos.ne'] at hdiv
      rw [Nat.cast_add (m := st.logHi), add_div]
      linarith only [hlog, hdiv]
  have hll' : Real.log ((logHi' : ℝ) / (S : ℝ)) ≤ (llHi' : ℝ) / (S : ℝ) := by
    dsimp [llHi']
    by_cases hdc0 : dc = 0
    · simp only [hdc0, beq_self_eq_true, ↓reduceIte]
      have hlogeq : logHi' = st.logHi := by dsimp [logHi']; simp [hdc0]
      rw [hlogeq]; exact hll
    · have hbeq : (dc == 0) = false := beq_false_of_ne hdc0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlogHi_le : st.logHi ≤ logHi' := by dsimp [logHi']; split_ifs <;> omega
      have hSpos : (0 : ℝ) < (S : ℝ) := by dsimp [S]; norm_num
      have hdiv := dLogHi_sound st.logHi logHi' (by dsimp [S] at hlogS; omega) hlogHi_le
      have hlog_sub : Real.log ((logHi' : ℝ) / (S : ℝ)) - Real.log ((st.logHi : ℝ) / (S : ℝ)) =
          Real.log ((logHi' : ℝ) / (st.logHi : ℝ)) := by
        have h1 : (st.logHi : ℝ) ≠ 0 := by exact_mod_cast (by dsimp [S] at hlogS; omega : st.logHi ≠ 0)
        have h2 : (logHi' : ℝ) ≠ 0 := by exact_mod_cast (by dsimp [S] at hlogS'; omega : logHi' ≠ 0)
        rw [Real.log_div h2 hSpos.ne', Real.log_div h1 hSpos.ne', Real.log_div h2 h1]; ring
      rw [Nat.cast_add, add_div]
      linarith only [hll, hlog_sub, hdiv]
  have hll_cnt' : Real.log (Real.log (cnt' : ℝ)) ≤ (llHi' : ℝ) / (S : ℝ) := by
    have hlog_pos : 0 < Real.log (cnt' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < cnt'))
    exact (Real.log_le_log hlog_pos hlog').trans hll'
  refine ⟨⟨start + 2 ^ e, by omega⟩, by omega, hpc', by omega, hlogS', hlog', hll', ?_⟩
  intro n hn3 hxL_ge hxL_lt
  by_cases hprev : xL n < (st.a : ℝ)
  · exact hcov n hn3 hxL_ge hprev
  · push Not at hprev
    have hxL_cnt : xL cnt' < (st.a : ℝ) := by
      have hSpos : (0 : ℝ) < (S : ℝ) := by dsimp [S]; norm_num
      have hchkR : (cnt' : ℝ) * (((logHi' + llHi' - S : ℕ) : ℝ)) < (st.a : ℝ) * (S : ℝ) := by
        exact_mod_cast hchk
      have hsum_ge : S ≤ logHi' + llHi' := by omega
      have hsub : ((logHi' + llHi' - S : ℕ) : ℝ) = (logHi' : ℝ) + (llHi' : ℝ) - (S : ℝ) := by
        rw [Nat.cast_sub hsum_ge, Nat.cast_add]
      rw [hsub] at hchkR
      have hdiv : (cnt' : ℝ) * ((logHi' : ℝ) / (S : ℝ) + (llHi' : ℝ) / (S : ℝ) - 1) < (st.a : ℝ) := by
        have h1 : (cnt' : ℝ) * ((logHi' : ℝ) / (S : ℝ) + (llHi' : ℝ) / (S : ℝ) - 1) * (S : ℝ) =
            (cnt' : ℝ) * ((logHi' : ℝ) + (llHi' : ℝ) - (S : ℝ)) := by
          field_simp [hSpos.ne']
        nlinarith only [hchkR, h1, hSpos]
      unfold xL
      have hcnt_nn : (0 : ℝ) ≤ (cnt' : ℝ) := Nat.cast_nonneg _
      nlinarith only [hdiv, hlog', hll_cnt', hcnt_nn]
    have hcnt_lt_n : cnt' < n := by
      by_contra hle
      push Not at hle
      have hxle : xL n ≤ xL cnt' := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact (xL_strictMono hn3 hlt).le
      linarith only [hprev, hxL_cnt, hxle]
    have hfloor_le : ⌊xL n⌋₊ ≤ st.a + 2 * 2 ^ e := by
      exact Nat.floor_le_of_le (by exact_mod_cast hxL_lt.le)
    exact lt_of_le_of_lt ((Nat.monotone_primeCounting hfloor_le).trans hpc') hcnt_lt_n

private lemma runChunks_preserves_inv (e : ℕ) :
    ∀ (k pm : ℕ) (st : CertState),
      (∀ i < k * 2 ^ e, Nat.Prime (st.a + 2 * i + 1) → pm.testBit i = true) →
      CertInv st →
      CertInv (runChunks (2 ^ e) (mkSwarMasks (2 ^ e)) ((1 <<< 2 ^ e) - 1) k pm st) ∧
      (runChunks (2 ^ e) (mkSwarMasks (2 ^ e)) ((1 <<< 2 ^ e) - 1) k pm st).a = st.a + 2 * (k * 2 ^ e) := by
  intro k
  induction k with
  | zero =>
    intro pm st _ hinv
    simp [runChunks, hinv]
  | succ k ih =>
    intro pm st hpm hinv
    unfold runChunks
    set subMask := (1 <<< 2 ^ e) - 1
    have hmask_eq : subMask = 2 ^ (2 ^ e) - 1 := by simp [subMask, Nat.shiftLeft_eq]
    have hbits_lt : pm &&& subMask < 2 ^ (2 ^ e) := by
      have h1 : pm &&& subMask ≤ subMask := Nat.and_le_right
      have h2 : 0 < 2 ^ (2 ^ e) := pow_pos (by decide) _
      omega
    have hbits_pr : ∀ i < 2 ^ e, Nat.Prime (st.a + 2 * i + 1) → (pm &&& subMask).testBit i = true := by
      intro i hi hpr
      rw [Nat.testBit_and, hmask_eq, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]
      have hlt : i < (k + 1) * 2 ^ e := by
        rw [Nat.add_mul, one_mul]; omega
      exact hpm i hlt hpr
    have hst' := stepChunk_preserves_inv e st (pm &&& subMask) hbits_lt hbits_pr hinv
    have hsta : (stepChunk (2 ^ e) (mkSwarMasks (2 ^ e)) st (pm &&& subMask)).a = st.a + 2 * 2 ^ e := rfl
    have hpm' : ∀ i < k * 2 ^ e,
        Nat.Prime ((stepChunk (2 ^ e) (mkSwarMasks (2 ^ e)) st (pm &&& subMask)).a + 2 * i + 1) →
        (pm >>> 2 ^ e).testBit i = true := by
      intro i hi hpr
      rw [hsta] at hpr
      rw [Nat.testBit_shiftRight]
      have hlt : 2 ^ e + i < (k + 1) * 2 ^ e := by
        rw [Nat.add_mul, one_mul]; omega
      exact hpm (2 ^ e + i) hlt (by rwa [show st.a + 2 * (2 ^ e + i) + 1 = st.a + 2 * 2 ^ e + 2 * i + 1 by ring])
    obtain ⟨hres_inv, hres_a⟩ := ih (pm >>> 2 ^ e) _ hpm' hst'
    refine ⟨hres_inv, ?_⟩
    rw [hres_a, hsta]
    ring

private lemma runBlocksGo_preserves_inv (ps : List (ℕ × ℕ)) (W e : ℕ)
    (hps : ∀ pp ∈ ps, 3 ≤ pp.1 ∧ Odd pp.1 ∧ pp.2 = mkPat W pp.1)
    (hdvd : 2 ^ e ∣ W) :
    ∀ (rem b : ℕ) (st : CertState),
      st.a = 2 * (b * W) →
      CertInv st →
      CertInv (runBlocksGo ps W ((1 <<< W) - 1) (2 ^ e) (mkSwarMasks (2 ^ e)) ((1 <<< 2 ^ e) - 1) (W / 2 ^ e) rem b st) ∧
      (runBlocksGo ps W ((1 <<< W) - 1) (2 ^ e) (mkSwarMasks (2 ^ e)) ((1 <<< 2 ^ e) - 1) (W / 2 ^ e) rem b st).a =
        2 * ((b + rem) * W) := by
  intro rem
  induction rem with
  | zero =>
    intro b st ha hinv
    simp [runBlocksGo, ha, hinv]
  | succ rem ih =>
    intro b st ha hinv
    unfold runBlocksGo
    set pm := sieveBlock (b * W) W ((1 <<< W) - 1) ps
    have hmul_eq : (W / 2 ^ e) * 2 ^ e = W := Nat.div_mul_cancel hdvd
    have hpm : ∀ i < (W / 2 ^ e) * 2 ^ e, Nat.Prime (st.a + 2 * i + 1) → pm.testBit i = true := by
      intro i hi hpr
      rw [hmul_eq] at hi
      rw [ha] at hpr
      exact sieveBlock_prime_bit (b * W) W ps hps i hi
        (by rwa [show 2 * (b * W + i) + 1 = 2 * (b * W) + 2 * i + 1 by ring])
    obtain ⟨hst', ha'⟩ := runChunks_preserves_inv e (W / 2 ^ e) pm st hpm hinv
    have ha'' : (runChunks (2 ^ e) (mkSwarMasks (2 ^ e)) ((1 <<< 2 ^ e) - 1) (W / 2 ^ e) pm st).a =
        2 * ((b + 1) * W) := by
      rw [ha', hmul_eq, ha]; ring
    obtain ⟨hres_inv, hres_a⟩ := ih (b + 1) _ ha'' hst'
    refine ⟨hres_inv, ?_⟩
    rw [hres_a]; ring

private theorem initBits_popcount :
    popcountMasks (mkSwarMasks (2 ^ 10))
      (sieveBlock 1 1024 ((1 <<< 1024) - 1) (oddPrimeTable 45 1024) &&& ((1 <<< 1023) - 1)) = 308 := by
  decide +kernel

private lemma primeCounting_two_mul_le (W e : ℕ) (hW : W = 2 ^ e) (K : ℕ) (hK : K ≤ W)
    (ps : List (ℕ × ℕ)) (hps : ∀ pp ∈ ps, 3 ≤ pp.1 ∧ Odd pp.1 ∧ pp.2 = mkPat W pp.1)
    (cnt : ℕ)
    (hpop : popcountMasks (mkSwarMasks (2 ^ e))
      (sieveBlock 1 W ((1 <<< W) - 1) ps &&& ((1 <<< K) - 1)) = cnt) :
    Nat.primeCounting (2 * (1 + K)) ≤ cnt + 1 := by
  have hpc2 : Nat.primeCounting 2 = 1 := by decide
  set b := sieveBlock 1 W ((1 <<< W) - 1) ps &&& ((1 <<< K) - 1)
  have hmask_eq : (1 <<< K) - 1 = 2 ^ K - 1 := by rw [Nat.shiftLeft_eq, one_mul]
  have hbits_lt : b < 2 ^ (2 ^ e) := by
    have h1 : b ≤ (1 <<< K) - 1 := Nat.and_le_right
    rw [hmask_eq] at h1
    have h2 : 2 ^ K - 1 < 2 ^ K := Nat.sub_lt (pow_pos (by decide) K) (by decide)
    have h3 : 2 ^ K ≤ 2 ^ (2 ^ e) := Nat.pow_le_pow_right (by decide) (hW ▸ hK)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  have hbits_pr : ∀ i < K, Nat.Prime (2 * (1 + i) + 1) → b.testBit i = true := by
    intro i hi hpr
    dsimp [b]
    rw [Nat.testBit_and, hmask_eq, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]
    exact sieveBlock_prime_bit 1 W ps hps i (lt_of_lt_of_le hi hK) hpr
  have hdiff := primeCounting_sub_le_bitSum 1 K b le_rfl hbits_pr
  rw [mul_one, hpc2] at hdiff
  have hbit_le : bitSum K b ≤ bitSum (2 ^ e) b := by
    unfold bitSum
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (hW ▸ hK))
  have hbit_eq : bitSum (2 ^ e) b = cnt := by
    rw [← popcountMasks_eq_bitSum e b hbits_lt]; exact hpop
  have hsub : Nat.primeCounting (2 * (1 + K)) - 1 ≤ cnt := hdiff.trans (hbit_le.trans hbit_eq.le)
  exact Nat.sub_le_iff_le_add.mp hsub

private lemma hpc2048_le : Nat.primeCounting 2048 ≤ 309 :=
  primeCounting_two_mul_le 1024 10 rfl 1023 (by decide)
    (oddPrimeTable 45 1024) (oddPrimeTable_spec 45 1024) 308 initBits_popcount

private lemma hlog309_le : Real.log (309 : ℝ) ≤ (5733341300 : ℝ) / (S : ℝ) := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  set v : ℝ := (895834578 : ℝ) / 10000000000
  have hv_le : v ≤ (5733341300 : ℝ) / (64 * (S : ℝ)) := by dsimp [v, S]; norm_num
  have hexp_v : 1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24 + v ^ 5 / 120 + v ^ 6 / 720 ≤ Real.exp v := by
    have h := Real.sum_le_exp_of_nonneg (x := v) (by dsimp [v]; norm_num) 7
    have hsum : (∑ k ∈ Finset.range 7, v ^ k / (k.factorial : ℝ)) =
        1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24 + v ^ 5 / 120 + v ^ 6 / 720 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, div_one, zero_add]
      norm_num
    rwa [hsum] at h
  set e0 : ℝ := Real.exp ((5733341300 : ℝ) / (64 * (S : ℝ)))
  have h0 : (10937186088 : ℝ) / 10000000000 ≤ e0 := by
    have h1' : (10937186088 : ℝ) / 10000000000 ≤
        1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24 + v ^ 5 / 120 + v ^ 6 / 720 := by
      dsimp [v]; norm_num
    exact (h1'.trans hexp_v).trans (Real.exp_le_exp.mpr hv_le)
  have h1 : (11962203952 : ℝ) / 10000000000 ≤ e0 ^ 2 :=
    (by norm_num : (11962203952 : ℝ) / 10000000000 ≤ ((10937186088 : ℝ) / 10000000000) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) h0 2)
  have h2 : (14309432338 : ℝ) / 10000000000 ≤ (e0 ^ 2) ^ 2 :=
    (by norm_num : (14309432338 : ℝ) / 10000000000 ≤ ((11962203952 : ℝ) / 10000000000) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) h1 2)
  have h3 : (20475985383 : ℝ) / 10000000000 ≤ ((e0 ^ 2) ^ 2) ^ 2 :=
    (by norm_num : (20475985383 : ℝ) / 10000000000 ≤ ((14309432338 : ℝ) / 10000000000) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) h2 2)
  have h4 : (41926597740 : ℝ) / 10000000000 ≤ (((e0 ^ 2) ^ 2) ^ 2) ^ 2 :=
    (by norm_num : (41926597740 : ℝ) / 10000000000 ≤ ((20475985383 : ℝ) / 10000000000) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) h3 2)
  have h5 : (175783959805 : ℝ) / 10000000000 ≤ ((((e0 ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 :=
    (by norm_num : (175783959805 : ℝ) / 10000000000 ≤ ((41926597740 : ℝ) / 10000000000) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) h4 2)
  have h6 : (309 : ℝ) ≤ (((((e0 ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 :=
    (by norm_num : (309 : ℝ) ≤ ((175783959805 : ℝ) / 10000000000) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) h5 2)
  have hpow : (((((e0 ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = Real.exp ((5733341300 : ℝ) / (S : ℝ)) := by
    rw [show (((((e0 ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = e0 ^ 64 by ring, ← Real.exp_nat_mul]
    congr 1; dsimp [S]; ring
  rwa [hpow] at h6

private lemma hll309_le : Real.log ((5733341300 : ℝ) / (S : ℝ)) ≤ (1746298600 : ℝ) / (S : ℝ) := by
  rw [Real.log_le_iff_le_exp (by dsimp [S]; norm_num)]
  set v : ℝ := (21828732 : ℝ) / 100000000
  have hv_le : v ≤ (1746298600 : ℝ) / (8 * (S : ℝ)) := by dsimp [v, S]; norm_num
  have hexp_v : 1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24 + v ^ 5 / 120 + v ^ 6 / 720 ≤ Real.exp v := by
    have h := Real.sum_le_exp_of_nonneg (x := v) (by dsimp [v]; norm_num) 7
    have hsum : (∑ k ∈ Finset.range 7, v ^ k / (k.factorial : ℝ)) =
        1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24 + v ^ 5 / 120 + v ^ 6 / 720 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, div_one, zero_add]
      norm_num
    rwa [hsum] at h
  set e0 : ℝ := Real.exp ((1746298600 : ℝ) / (8 * (S : ℝ)))
  have h0 : (124394442 : ℝ) / 100000000 ≤ e0 := by
    have h1 : (124394442 : ℝ) / 100000000 ≤ 1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24 +
        v ^ 5 / 120 + v ^ 6 / 720 := by dsimp [v]; norm_num
    exact (h1.trans hexp_v).trans (Real.exp_le_exp.mpr hv_le)
  have h1 : (154739772 : ℝ) / 100000000 ≤ e0 ^ 2 :=
    (by norm_num : (154739772 : ℝ) / 100000000 ≤ ((124394442 : ℝ) / 100000000) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) h0 2)
  have h2 : (239443970 : ℝ) / 100000000 ≤ (e0 ^ 2) ^ 2 :=
    (by norm_num : (239443970 : ℝ) / 100000000 ≤ ((154739772 : ℝ) / 100000000) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) h1 2)
  have h3 : (5733341300 : ℝ) / (S : ℝ) ≤ ((e0 ^ 2) ^ 2) ^ 2 :=
    (by dsimp [S]; norm_num : (5733341300 : ℝ) / (S : ℝ) ≤ ((239443970 : ℝ) / 100000000) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) h2 2)
  have hpow : ((e0 ^ 2) ^ 2) ^ 2 = Real.exp ((1746298600 : ℝ) / (S : ℝ)) := by
    rw [show ((e0 ^ 2) ^ 2) ^ 2 = e0 ^ 8 by ring, ← Real.exp_nat_mul]
    congr 1; dsimp [S]; ring
  rwa [hpow] at h3

private lemma initCertState_inv : CertInv initCertState := by
  intro _
  refine ⟨⟨1024, rfl⟩, le_rfl, hpc2048_le, le_rfl, by dsimp [S, initCertState]; norm_num,
    hlog309_le, hll309_le, ?_⟩
  intro n _ hge hlt
  dsimp [initCertState] at hlt
  exfalso; linarith only [hge, hlt]

private lemma runChunks_preserves_inv' (subW e : ℕ) (hsubW : subW = 2 ^ e) :
    ∀ (k pm : ℕ) (st : CertState),
      (∀ i < k * subW, Nat.Prime (st.a + 2 * i + 1) → pm.testBit i = true) →
      CertInv st →
      CertInv (runChunks subW (mkSwarMasks subW) ((1 <<< subW) - 1) k pm st) ∧
      (runChunks subW (mkSwarMasks subW) ((1 <<< subW) - 1) k pm st).a = st.a + 2 * (k * subW) := by
  subst hsubW
  exact runChunks_preserves_inv e

private lemma runBlocks_preserves_inv (ps : List (ℕ × ℕ)) (W full subW e : ℕ)
    (hfull : full = (1 <<< W) - 1) (hsubW : subW = 2 ^ e)
    (hps : ∀ pp ∈ ps, 3 ≤ pp.1 ∧ Odd pp.1 ∧ pp.2 = mkPat W pp.1)
    (hdvd : 2 ^ e ∣ W)
    (startBlock numBlocks : ℕ) (st : CertState)
    (ha : st.a = 2 * (startBlock * W)) (hinv : CertInv st) :
    CertInv (runBlocks ps W full subW (mkSwarMasks subW) ((1 <<< subW) - 1) startBlock numBlocks st) ∧
    (runBlocks ps W full subW (mkSwarMasks subW) ((1 <<< subW) - 1) startBlock numBlocks st).a =
      2 * ((startBlock + numBlocks) * W) := by
  subst hfull; subst hsubW
  exact runBlocksGo_preserves_inv ps W e hps hdvd numBlocks startBlock st ha hinv

private lemma runDusartCert_inv : CertInv runDusartCert := by
  unfold runDusartCert
  dsimp only
  set W := 131072
  set full := (1 <<< W) - 1
  set ps := oddPrimeTable 6557 W
  have hps : ∀ pp ∈ ps, 3 ≤ pp.1 ∧ Odd pp.1 ∧ pp.2 = mkPat W pp.1 := oddPrimeTable_spec 6557 W
  set pm0 := sieveBlock 0 W full ps
  have hpm0 : ∀ i < W, Nat.Prime (2 * i + 1) → pm0.testBit i = true := by
    intro i hi hpr
    exact sieveBlock_prime_bit 0 W ps hps i hi (by simpa using hpr)
  set st1 := runChunks 8 (mkSwarMasks 8) ((1 <<< 8) - 1) 896 (pm0 >>> 1024) initCertState
  have h1 : CertInv st1 ∧ st1.a = initCertState.a + 2 * (896 * 8) :=
    runChunks_preserves_inv' 8 3 rfl 896 (pm0 >>> 1024) initCertState
      (fun i hi hpr => by
        rw [Nat.testBit_shiftRight]
        exact hpm0 (1024 + i) (by omega) (by simpa [initCertState, Nat.mul_add] using hpr))
      initCertState_inv
  set st2 := runChunks 16 (mkSwarMasks 16) ((1 <<< 16) - 1) 1536 (pm0 >>> 8192) st1
  have h2 : CertInv st2 ∧ st2.a = st1.a + 2 * (1536 * 16) :=
    runChunks_preserves_inv' 16 4 rfl 1536 (pm0 >>> 8192) st1
      (fun i hi hpr => by
        rw [h1.2] at hpr
        rw [Nat.testBit_shiftRight]
        exact hpm0 (8192 + i) (by omega) (by simpa [initCertState, Nat.mul_add] using hpr))
      h1.1
  set st3 := runChunks 64 (mkSwarMasks 64) ((1 <<< 64) - 1) 1536 (pm0 >>> 32768) st2
  have h3 : CertInv st3 ∧ st3.a = st2.a + 2 * (1536 * 64) :=
    runChunks_preserves_inv' 64 6 rfl 1536 (pm0 >>> 32768) st2
      (fun i hi hpr => by
        rw [h2.2, h1.2] at hpr
        rw [Nat.testBit_shiftRight]
        exact hpm0 (32768 + i) (by omega) (by simpa [initCertState, Nat.mul_add] using hpr))
      h2.1
  have ha3 : st3.a = 2 * (1 * W) := by
    rw [h3.2, h2.2, h1.2]; dsimp [initCertState, W]
  set st4 := runBlocks ps W full 128 (mkSwarMasks 128) ((1 <<< 128) - 1) 1 3 st3
  have h4 : CertInv st4 ∧ st4.a = 2 * ((1 + 3) * W) :=
    runBlocks_preserves_inv ps W full 128 7 rfl rfl hps (by decide) 1 3 st3 ha3 h3.1
  set st5 := runBlocks ps W full 512 (mkSwarMasks 512) ((1 <<< 512) - 1) 4 12 st4
  have h5 : CertInv st5 ∧ st5.a = 2 * ((4 + 12) * W) :=
    runBlocks_preserves_inv ps W full 512 9 rfl rfl hps (by decide) 4 12 st4 h4.2 h4.1
  set st6 := runBlocks ps W full 2048 (mkSwarMasks 2048) ((1 <<< 2048) - 1) 16 48 st5
  have h6 : CertInv st6 ∧ st6.a = 2 * ((16 + 48) * W) :=
    runBlocks_preserves_inv ps W full 2048 11 rfl rfl hps (by decide) 16 48 st5 h5.2 h5.1
  have h7 := runBlocks_preserves_inv ps W full 8192 13 rfl rfl hps (by decide) 64 100 st6 h6.2 h6.1
  exact h7.1

theorem dusart_lower_450_to_2600000 :
    ∀ n : ℕ, 450 ≤ n → n ≤ 2600000 →
      (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - 1) <
        (Nat.nth Nat.Prime (n - 1) : ℝ) := by
  have hok_all := dusart_cert_ok
  unfold checkDusartFinal at hok_all
  simp only [Bool.and_eq_true, beq_iff_eq] at hok_all
  obtain ⟨hok, ha_end⟩ := hok_all
  obtain ⟨_, _, _, _, _, _, _, hcov⟩ := runDusartCert_inv hok
  rw [ha_end] at hcov
  -- Numeric bounds: 2048 ≤ xL 450 and xL 2600000 < 42991616
  have hxL450 : (2048 : ℝ) ≤ xL 450 := by
    have hlog6 : (6 : ℝ) ≤ Real.log (450 : ℝ) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h6 : Real.exp (6 : ℝ) = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h6]
      have h1 : Real.exp 1 ≤ 272 / 100 := by linarith only [Real.exp_one_lt_d9]
      have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 6
      norm_num at h2
      linarith only [h2, h6]
    have hll : (1 : ℝ) ≤ Real.log (Real.log (450 : ℝ)) := by
      rw [Real.le_log_iff_exp_le (by linarith only [hlog6])]
      linarith only [Real.exp_one_lt_d9, hlog6]
    unfold xL
    norm_num at hlog6 hll ⊢
    nlinarith only [hlog6, hll]
  have hxL2600000 : xL 2600000 < (42991616 : ℝ) := by
    have hlog : Real.log (2600000 : ℝ) ≤ (148 : ℝ) / 10 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h148 : Real.exp ((148 : ℝ) / 10) = (Real.exp ((74 : ℝ) / 100)) ^ 20 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h148]
      have hu : (∑ k ∈ Finset.range 6, ((74 : ℝ) / 100) ^ k / (k.factorial : ℝ)) ≤ Real.exp ((74 : ℝ) / 100) :=
        Real.sum_le_exp_of_nonneg (by norm_num) 6
      have hnum : (2600000 : ℝ) ≤ (∑ k ∈ Finset.range 6, ((74 : ℝ) / 100) ^ k / (k.factorial : ℝ)) ^ 20 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      exact hnum.trans (pow_le_pow_left₀ (by positivity) hu 20)
    have hll : Real.log (Real.log (2600000 : ℝ)) ≤ (27 : ℝ) / 10 := by
      have h1 := Real.log_le_log (Real.log_pos (by norm_num)) hlog
      have h2 : Real.log ((148 : ℝ) / 10) ≤ (27 : ℝ) / 10 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h27 : Real.exp ((27 : ℝ) / 10) = (Real.exp ((27 : ℝ) / 40)) ^ 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h27]
        have hu : (∑ k ∈ Finset.range 6, ((27 : ℝ) / 40) ^ k / (k.factorial : ℝ)) ≤ Real.exp ((27 : ℝ) / 40) :=
          Real.sum_le_exp_of_nonneg (by norm_num) 6
        have hnum : (148 : ℝ) / 10 ≤ (∑ k ∈ Finset.range 6, ((27 : ℝ) / 40) ^ k / (k.factorial : ℝ)) ^ 4 := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
        exact hnum.trans (pow_le_pow_left₀ (by positivity) hu 4)
      exact h1.trans h2
    unfold xL
    norm_num at hlog hll ⊢
    nlinarith only [hlog, hll]
  intro n h450 h260
  have hge : (2048 : ℝ) ≤ xL n := by
    rcases eq_or_lt_of_le h450 with rfl | hlt
    · exact hxL450
    · exact hxL450.trans (xL_strictMono (by decide) hlt).le
  have hlt : xL n < (42991616 : ℝ) := by
    rcases eq_or_lt_of_le h260 with rfl | hlt
    · exact hxL2600000
    · exact (xL_strictMono (by omega) hlt).trans hxL2600000
  exact nth_prime_gt_of_primeCounting_lt (by omega) (hcov n (by omega) hge hlt)

end Dusart1999

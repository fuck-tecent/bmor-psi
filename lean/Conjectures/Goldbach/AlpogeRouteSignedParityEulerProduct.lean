import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open ArithmeticFunction

private noncomputable def parityDelta (n : ℕ) : ℂ :=
  (moebius n : ℂ) + if 2 ∣ n then (moebius (n / 2) : ℂ) else 0

private lemma parityDelta_mul {m n : ℕ} (hc : m.Coprime n) :
    parityDelta (m * n) = parityDelta m * parityDelta n := by
  have aux (a b : ℕ) (hab : a.Coprime b) (ha : ¬2 ∣ a) :
      parityDelta (a * b) = parityDelta a * parityDelta b := by
    have he : 2 ∣ a * b ↔ 2 ∣ b := by
      rw [Nat.prime_two.dvd_mul]
      simp [ha]
    simp only [parityDelta, he, ite_eq_right ha, add_zero,
      isMultiplicative_moebius.map_mul_of_coprime hab, Int.cast_mul]
    split_ifs with hb
    · rw [Nat.mul_div_assoc a hb,
        isMultiplicative_moebius.map_mul_of_coprime (hab.coprime_dvd_right (Nat.div_dvd_of_dvd hb)),
        Int.cast_mul, mul_add]
    · simp
  by_cases hm : 2 ∣ m
  · have hn : ¬2 ∣ n := fun hn => by
      have hg : 2 ∣ m.gcd n := Nat.dvd_gcd hm hn
      rw [hc.gcd_eq_one] at hg
      norm_num at hg
    rw [mul_comm m n, aux n m hc.symm hn, mul_comm]
  · exact aux m n hc hm

private noncomputable def parityDen (p : ℕ) (z : ℂ) : ℂ :=
  1 - 2 / (p : ℂ) + (p : ℂ) ^ (-1 - z)

private noncomputable def parityRatio (p : ℕ) (z : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-1 + z)) / parityDen p z

private noncomputable def parityTerm (z : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun q => parityDelta q * (q : ℂ) ^ (-z) * ∏ p ∈ q.primeFactors, parityRatio p z,
    by simp [parityDelta]⟩

private lemma parityTerm_mult (z : ℂ) : (parityTerm z).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨?_, ?_⟩
  · simp [parityTerm, parityDelta]
  intro m n hm hn hcop
  change parityDelta (m * n) * ((m * n : ℕ) : ℂ) ^ (-z) *
      (∏ p ∈ (m * n).primeFactors, parityRatio p z) =
      (parityDelta m * (m : ℂ) ^ (-z) * ∏ p ∈ m.primeFactors, parityRatio p z) *
      (parityDelta n * (n : ℂ) ^ (-z) * ∏ p ∈ n.primeFactors, parityRatio p z)
  have hpow : ((m * n : ℕ) : ℂ) ^ (-z) = (m : ℂ) ^ (-z) * (n : ℂ) ^ (-z) := by
    simpa using Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (α := ℝ) m)
      (Nat.cast_nonneg (α := ℝ) n) (-z)
  have hd : Disjoint m.primeFactors n.primeFactors := by
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    have hpg := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)
    rw [hcop.gcd_eq_one] at hpg
    exact (Nat.prime_of_mem_primeFactors hp).ne_one (Nat.dvd_one.mp hpg)
  rw [parityDelta_mul hcop, hpow, Nat.primeFactors_mul hm hn, Finset.prod_union hd]
  ring

-- The signed Möbius coefficient eliminates all higher odd prime powers.
private lemma parityDelta_odd_pow {p k : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hk : k ≠ 0) :
    parityDelta (p ^ k) = if k = 1 then -1 else 0 := by
  have hd : ¬2 ∣ p ^ k := fun h => by
    have h2p := Nat.prime_two.dvd_of_dvd_pow h
    rcases (Nat.dvd_prime hp).mp h2p with h | h <;> omega
  simp only [parityDelta, ite_eq_right hd, add_zero, moebius_apply_prime_pow hp hk]
  split_ifs <;> simp

-- At two, the linear term cancels and only the square term survives.
private lemma parityDelta_two_pow {k : ℕ} (hk : k ≠ 0) :
    parityDelta (2 ^ k) = if k = 2 then -1 else 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hd : 2 ∣ 2 ^ (j + 1) := by rw [pow_succ]; exact dvd_mul_left _ _
  have hq : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [pow_succ]; omega
  rw [parityDelta, ite_eq_left hd, hq, moebius_apply_prime_pow Nat.prime_two (by omega)]
  cases j with
  | zero => norm_num [moebius_apply_one]
  | succ j =>
    rw [moebius_apply_prime_pow Nat.prime_two (Nat.succ_ne_zero j)]
    by_cases hj : j = 0
    · subst j
      norm_num
    · have hj1 : j.succ ≠ 1 := by omega
      have hj2 : j.succ + 1 ≠ 2 := by omega
      simp [hj, hj2]

private lemma parityOdd_local {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (z : ℂ)
    (hz : 0 < z.re) :
    1 - (p : ℂ) ^ (-z) * parityRatio p z =
      (1 - 1 / (p : ℂ)) * (1 - (p : ℂ) ^ (-z)) / parityDen p z := by
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have hb : ‖(p : ℂ) ^ (-1 - z)‖ < 1 - 2 / (p : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpR]
    have hr : (-1 - z).re < -1 := by simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith
    calc
      (p : ℝ) ^ (-1 - z).re < (p : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hp1 hr
      _ ≤ 1 - 2 / (p : ℝ) := by
        rw [Real.rpow_neg_one]
        rw [inv_eq_one_div, le_sub_iff_add_le, ← add_div]
        exact (div_le_one hpR).mpr (by linarith)
  have hd : parityDen p z ≠ 0 := by
    intro h
    have he : (p : ℂ) ^ (-1-z) = -((1 : ℂ) - 2 / (p : ℂ)) := by
      unfold parityDen at h
      linear_combination h
    rw [he, norm_neg] at hb
    have hn : ‖(1 : ℂ) - 2 / (p : ℂ)‖ = 1 - 2 / (p : ℝ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg (sub_nonneg.mpr ((div_le_one hpR).mpr (by linarith)))
    rw [hn] at hb
    exact (lt_irrefl _ hb)
  have hs : (p : ℂ) ^ (-1-z) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-z) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hpc, Complex.cpow_neg, Complex.cpow_one]
  have ht : (p : ℂ) ^ (-z) * (p : ℂ) ^ (-1+z) = (p : ℂ)⁻¹ := by
    rw [← Complex.cpow_add _ _ hpc, show -z + (-1 + z) = (-1 : ℂ) by ring,
      Complex.cpow_neg, Complex.cpow_one]
  unfold parityRatio
  simp only [← mul_div_assoc]
  rw [sub_div' hd, one_mul]
  congr 1
  unfold parityDen
  rw [hs, mul_sub, ht, div_eq_mul_inv, div_eq_mul_inv]
  ring

private lemma parityTwo_local (z : ℂ) :
    1 - ((4 : ℕ) : ℂ) ^ (-z) * parityRatio 2 z = 2 * (1 - (2 : ℂ) ^ (-z)) := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hpow : ((4 : ℕ) : ℂ) ^ (-z) = (2 : ℂ) ^ (-z) * (2 : ℂ) ^ (-z) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Nat.cast_ofNat, show (2 : ℂ) * 2 = 4 by norm_num] using
      Complex.mul_cpow_ofReal_nonneg (a := (2 : ℝ)) (b := (2 : ℝ)) (by norm_num)
      (by norm_num) (-z)
  have hs : (2 : ℂ) ^ (-1-z) = (2 : ℂ)⁻¹ * (2 : ℂ) ^ (-z) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ h2, Complex.cpow_neg, Complex.cpow_one]
  have ht : (2 : ℂ) ^ (-z) * (2 : ℂ) ^ (-1+z) = (2 : ℂ)⁻¹ := by
    rw [← Complex.cpow_add _ _ h2, show -z + (-1 + z) = (-1 : ℂ) by ring,
      Complex.cpow_neg, Complex.cpow_one]
  have hb : (2 : ℂ) ^ (-z) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h2)
  change 1 - ((4 : ℕ) : ℂ) ^ (-z) *
      ((1 - (2 : ℂ) ^ (-1 + z)) / (1 - 2 / (2 : ℂ) + (2 : ℂ) ^ (-1-z))) = _
  rw [show (1 : ℂ) - 2 / 2 = 0 by norm_num, zero_add, hpow, hs]
  have hc : (2 : ℂ) ^ (-z) *
      ((1 - (2 : ℂ) ^ (-1 + z)) / ((2 : ℂ)⁻¹ * (2 : ℂ) ^ (-z))) =
      2 * (1 - (2 : ℂ) ^ (-1 + z)) := by
    field_simp [hb]
  rw [mul_assoc, hc]
  rw [← mul_assoc, mul_comm ((2 : ℂ) ^ (-z)) 2, mul_assoc, mul_sub, mul_one, ht]
  norm_num; ring

private lemma sparseEulerSum (f : ℕ → ℂ) (K j : ℕ) (hj : j ≠ 0) (a : ℂ)
    (hf0 : f 0 = 1) (h : ∀ k, k ≠ 0 → f k = if k = j then a else 0) :
    (∑ k ∈ Finset.range (K + 1), f k) = 1 + (if j ≤ K then a else 0) := by
  have hf (k : ℕ) : f k = (if k = 0 then 1 else 0) + (if k = j then a else 0) := by
    by_cases hk : k = 0
    · subst k
      simp [hf0, Ne.symm hj]
    · simp [hk, h k hk]
  simp_rw [hf, Finset.sum_add_distrib]
  simp [Finset.mem_range]

private lemma parityTerm_pow (z : ℂ) {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    parityTerm z (p ^ k) = parityDelta (p ^ k) * ((p ^ k : ℕ) : ℂ) ^ (-z) *
      parityRatio p z := by
  change parityDelta (p ^ k) * ((p ^ k : ℕ) : ℂ) ^ (-z) *
      (∏ q ∈ (p ^ k).primeFactors, parityRatio q z) = _
  rw [Nat.primeFactors_pow _ hk, hp.primeFactors, Finset.prod_singleton]

private lemma parityLocalOdd (z : ℂ) (hz : 0 < z.re) {p k : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (hk : 1 ≤ k) :
    ((parityTerm z) * (zeta : ArithmeticFunction ℂ)) (p ^ k) =
      (1 - 1 / (p : ℂ)) * (1 - (p : ℂ) ^ (-z)) / parityDen p z := by
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  have h := sparseEulerSum (fun j => parityTerm z (p ^ j)) k 1 (by decide)
    (-((p : ℂ) ^ (-z) * parityRatio p z))
    (by simpa only [pow_zero] using (parityTerm_mult z).map_one)
    (fun j hj => by
      rw [parityTerm_pow z hp hj, parityDelta_odd_pow hp hp2 hj]
      split_ifs with hji
      · subst j
        push_cast
        simp [neg_mul]
      · simp)
  rw [h, ite_eq_left hk, ← sub_eq_add_neg]
  exact parityOdd_local hp hp2 z hz

private lemma parityLocalTwo (z : ℂ) (k : ℕ) :
    (parityTerm z * (zeta : ArithmeticFunction ℂ)) (2 ^ k) =
      if 2 ≤ k then 2 * (1 - (2 : ℂ) ^ (-z)) else 1 := by
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow Nat.prime_two]
  have h := sparseEulerSum (fun j => parityTerm z (2 ^ j)) k 2 (by decide)
    (-(((4 : ℕ) : ℂ) ^ (-z) * parityRatio 2 z))
    (by simpa only [pow_zero] using (parityTerm_mult z).map_one)
    (fun j hj => by
      rw [parityTerm_pow z Nat.prime_two hj, parityDelta_two_pow hj]
      split_ifs with hji
      · subst j
        norm_num [neg_mul, mul_assoc]
      · simp)
  rw [h]
  split_ifs
  · rw [← sub_eq_add_neg, parityTwo_local]
  · simp


theorem Conjectures.Goldbach.AlpogeRouteSignedParityEulerProduct : (by
  classical
  exact
    let Delta : ℕ → ℂ := fun q => (ArithmeticFunction.moebius q : ℂ) +
      if 2 ∣ q then (ArithmeticFunction.moebius (q/2) : ℂ) else 0
    let D : ℕ → ℂ → ℂ := fun p z => 1 - 2 / (p : ℂ) + (p : ℂ) ^ (-1-z)
    let R : ℕ → ℂ → ℂ := fun p z => (1 - (p : ℂ) ^ (-1+z)) / D p z
    let S : ℕ → ℂ → ℂ := fun N z =>
      ∑ q ∈ N.divisors, Delta q * (q : ℂ) ^ (-z) * (∏ p ∈ q.primeFactors, R p z)
    ∀ (N : ℕ) (z : ℂ), 2 ≤ N → 0 < z.re →
      S N z = (if 4 ∣ N then 2 * (1 - (2 : ℂ) ^ (-z)) else 1) *
        ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
          (1 - 1 / (p : ℂ)) * (1 - (p : ℂ) ^ (-z)) / D p z) := by
  intro Delta D R S N z hN hz
  let A : ℂ := 2 * (1 - (2 : ℂ) ^ (-z))
  let B (p : ℕ) : ℂ := (1 - 1 / (p : ℂ)) * (1 - (p : ℂ) ^ (-z)) / parityDen p z
  have hn : N ≠ 0 := by omega
  change (∑ q ∈ N.divisors, parityTerm z q) =
    (if 4 ∣ N then A else 1) *
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), B p
  rw [← coe_mul_zeta_apply, IsMultiplicative.multiplicative_factorization _
    ((parityTerm_mult z).mul isMultiplicative_zeta.natCast) hn, Finsupp.prod, Nat.support_factorization]
  have htwo : (2 : ℕ) ^ 2 ∣ N ↔ 2 ≤ N.factorization 2 :=
    Nat.prime_two.pow_dvd_iff_le_factorization hn
  have hfour : 4 ∣ N ↔ 2 ≤ N.factorization 2 := htwo
  calc
    _ = ∏ p ∈ N.primeFactors,
          (if p = 2 then (if 4 ∣ N then A else 1) else 1) *
            (if 2 < p then B p else 1) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      by_cases h : p = 2
      · subst p
        rw [parityLocalTwo]
        simp [hfour, A]
      · have hp2 : 2 < p := by have := hprime.two_le; omega
        have hk : 1 ≤ N.factorization p :=
          (hprime.pow_dvd_iff_le_factorization hn).mp (by
            simpa only [pow_one] using Nat.dvd_of_mem_primeFactors hp)
        rw [parityLocalOdd z hz hprime hp2 hk]
        simp [h, hp2, B]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', ← Finset.prod_filter]
      congr 1
      by_cases h4 : 4 ∣ N
      · have h2 : 2 ∣ N := dvd_trans (by decide : 2 ∣ (4 : ℕ)) h4
        simp [h4, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn⟩]
      · simp [h4]

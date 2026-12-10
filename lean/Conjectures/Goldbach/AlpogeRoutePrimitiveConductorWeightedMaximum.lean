import Mathlib

namespace PrimitiveConductorMax

open Finset
open scoped BigOperators

noncomputable def B_val : ℝ := 4000000000000000000
def M_val : ℕ := 1582490810678806828800

noncomputable def W (N : ℕ) (s : ℝ) : ℝ :=
  (N : ℝ) / (N.totient : ℝ) *
    ∑ q ∈ N.divisors.filter (fun q => Nat.mod q 4 ≠ 2), ((q : ℝ) / (N : ℝ)) ^ s

noncomputable def geomSum (x : ℝ) (a : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (a + 1), x ^ k

noncomputable def twoSum (x : ℝ) (a : ℕ) : ℝ :=
  ∑ j ∈ (Finset.range (a + 1)).filter (fun j => j ≠ 1), x ^ (a - j)

noncomputable def localRaw (p a : ℕ) : ℝ :=
  if a = 0 then 1
  else if p = 2 then 2 * twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) a
  else ((p : ℝ) / ((p : ℝ) - 1)) * geomSum ((p : ℝ) ^ (-(1 / 2 : ℝ))) a

noncomputable def localNorm (p a : ℕ) : ℝ :=
  localRaw p a / ((p : ℝ) ^ (1 / 24 : ℝ)) ^ a

private lemma localNorm_zero (p : ℕ) : localNorm p 0 = 1 := by
  simp [localNorm, localRaw]

private lemma geomSum_nonneg {x : ℝ} (hx : 0 ≤ x) (a : ℕ) : 0 ≤ geomSum x a :=
  Finset.sum_nonneg fun _ _ => pow_nonneg hx _

private lemma twoSum_nonneg {x : ℝ} (hx : 0 ≤ x) (a : ℕ) : 0 ≤ twoSum x a :=
  Finset.sum_nonneg fun _ _ => pow_nonneg hx _

private lemma localRaw_nonneg {p : ℕ} (hp : p.Prime) (a : ℕ) : 0 ≤ localRaw p a := by
  unfold localRaw
  split_ifs with ha hp2
  · exact zero_le_one
  · exact mul_nonneg (by norm_num) (twoSum_nonneg (Real.rpow_nonneg (by norm_num) _) a)
  · have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    exact mul_nonneg (div_nonneg (by linarith) (by linarith))
      (geomSum_nonneg (Real.rpow_nonneg (by linarith) _) a)

private lemma localNorm_nonneg {p : ℕ} (hp : p.Prime) (a : ℕ) : 0 ≤ localNorm p a := by
  unfold localNorm
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  exact div_nonneg (localRaw_nonneg hp a) (pow_nonneg (Real.rpow_nonneg hp0 _) a)

private lemma geomSum_succ (x : ℝ) (a : ℕ) :
    geomSum x (a + 1) = geomSum x a + x ^ (a + 1) := by
  unfold geomSum
  rw [Finset.sum_range_succ]

private lemma geomSum_mono_x {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (a : ℕ) :
    geomSum x a ≤ geomSum y a :=
  Finset.sum_le_sum fun k _ => pow_le_pow_left₀ hx hxy k

private lemma geomSum_mono_a {x : ℝ} (hx : 0 ≤ x) {a b : ℕ} (hab : a ≤ b) :
    geomSum x a ≤ geomSum x b := by
  unfold geomSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hab))
    fun _ _ _ => pow_nonneg hx _

private lemma twoSum_one (x : ℝ) : twoSum x 1 = x := by
  unfold twoSum
  have h : (Finset.range 2).filter (fun j => j ≠ 1) = {0} := by decide
  rw [h, Finset.sum_singleton]
  simp

private lemma twoSum_eq_geomSum_sub (x : ℝ) {a : ℕ} (ha : 2 ≤ a) :
    twoSum x a = geomSum x a - x ^ (a - 1) := by
  unfold twoSum geomSum
  have h1 : 1 ∈ Finset.range (a + 1) := Finset.mem_range.mpr (by omega)
  have hsplit :
      (∑ j ∈ (Finset.range (a + 1)).filter (fun j => j ≠ 1), x ^ (a - j)) + x ^ (a - 1) =
        ∑ j ∈ Finset.range (a + 1), x ^ (a - j) := by
    have hfilt : (Finset.range (a + 1)).filter (fun j => j ≠ 1) = (Finset.range (a + 1)).erase 1 := by
      ext j
      simp [Finset.mem_erase, and_comm]
    rw [hfilt, Finset.sum_erase_add _ _ h1]
  have hrefl : (∑ j ∈ Finset.range (a + 1), x ^ (a - j)) = ∑ k ∈ Finset.range (a + 1), x ^ k := by
    simpa [Nat.add_sub_cancel] using Finset.sum_range_reflect (fun k => x ^ k) (a + 1)
  linarith

private lemma twoSum_succ_sub (x : ℝ) {a : ℕ} (ha : 2 ≤ a) :
    twoSum x (a + 1) - twoSum x a = x ^ (a - 1) * (1 - x + x ^ 2) := by
  rw [twoSum_eq_geomSum_sub x (by omega : 2 ≤ a + 1), twoSum_eq_geomSum_sub x ha, geomSum_succ]
  have ha1 : a = (a - 1) + 1 := by omega
  have hxa : x ^ a = x ^ (a - 1) * x := by conv_lhs => rw [ha1, pow_succ]
  have hxa1 : x ^ (a + 1) = x ^ (a - 1) * x ^ 2 := by
    rw [pow_succ, hxa]
    ring
  rw [Nat.add_sub_cancel, hxa, hxa1]
  ring

private lemma twoSum_mono_x {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (a : ℕ) :
    twoSum x a ≤ twoSum y a :=
  Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ hx hxy _

private lemma twoSum_mono_a {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    twoSum x a ≤ twoSum x b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a = b + 1
    · rw [h]
    · have hab' : a ≤ b := by omega
      have hb : 2 ≤ b := by omega
      have hstep : 0 ≤ twoSum x (b + 1) - twoSum x b := by
        rw [twoSum_succ_sub x hb]
        have hq : 0 ≤ 1 - x + x ^ 2 := by nlinarith
        exact mul_nonneg (pow_nonneg hx0 _) hq
      linarith [ih hab']

/-! ### Multiplicative factorization of W(N, 1/2) / N^(1/24) -/

private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = HMod.hMod a b := rfl

private lemma coprime_mod4_ne_two {m n : ℕ} (hcop : m.Coprime n) :
    Nat.mod (m * n) 4 ≠ 2 ↔ Nat.mod m 4 ≠ 2 ∧ Nat.mod n 4 ≠ 2 := by
  simp only [nat_mod_eq]
  have hnotboth : ¬ (HMod.hMod m 2 = 0 ∧ HMod.hMod n 2 = 0) := by
    rintro ⟨hm, hn⟩
    have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero hm
    have h2n : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn
    have h2g : 2 ∣ Nat.gcd m n := Nat.dvd_gcd h2m h2n
    rw [hcop.gcd_eq_one] at h2g
    omega
  rw [Nat.mul_mod]
  have hm4 : HMod.hMod m 4 < 4 := Nat.mod_lt m (by decide)
  have hn4 : HMod.hMod n 4 < 4 := Nat.mod_lt n (by decide)
  have hm2 : HMod.hMod (HMod.hMod m 4) 2 = HMod.hMod m 2 := by
    rw [Nat.mod_mod_of_dvd m (by decide : 2 ∣ 4)]
  have hn2 : HMod.hMod (HMod.hMod n 4) 2 = HMod.hMod n 2 := by
    rw [Nat.mod_mod_of_dvd n (by decide : 2 ∣ 4)]
  rw [← hm2, ← hn2] at hnotboth
  generalize HMod.hMod m 4 = a at hm4 hnotboth ⊢
  generalize HMod.hMod n 4 = b at hn4 hnotboth ⊢
  interval_cases a <;> interval_cases b <;> simp_all

private lemma mod4_pow_two_ne_two (j : ℕ) : Nat.mod (2 ^ j) 4 ≠ 2 ↔ j ≠ 1 := by
  match j with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
    constructor
    · intro _; omega
    · intro _
      rw [nat_mod_eq]
      have h4 : 4 ∣ 2 ^ (k + 2) := by
        rw [pow_add]
        exact dvd_mul_of_dvd_right (by decide : 4 ∣ 2 ^ 2) _
      rw [Nat.mod_eq_zero_of_dvd h4]
      decide

private lemma mod4_pow_odd_prime_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) :
    Nat.mod (p ^ j) 4 ≠ 2 := by
  have hodd : Odd (p ^ j) := (hp.odd_of_ne_two hp2).pow
  rw [nat_mod_eq]
  intro h
  have h2 : 2 ∣ p ^ j := by
    have hmod2 : HMod.hMod (p ^ j) 2 = 0 := by
      rw [← Nat.mod_mod_of_dvd (p ^ j) (by decide : 2 ∣ 4), h]
    exact Nat.dvd_of_mod_eq_zero hmod2
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨t, ht⟩ := h2
  omega

private noncomputable def hFun : ArithmeticFunction ℝ :=
  ⟨fun q => if q = 0 then 0 else if Nat.mod q 4 ≠ 2 then (q : ℝ) ^ (1 / 2 : ℝ) else 0, by simp⟩

private lemma hFun_isMultiplicative : hFun.IsMultiplicative := by
  constructor
  · change (if (1 : ℕ) = 0 then (0 : ℝ) else if Nat.mod 1 4 ≠ 2 then ((1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) else 0) = 1
    have h10 : (1 : ℕ) ≠ 0 := one_ne_zero
    have h14 : Nat.mod 1 4 ≠ 2 := by decide
    split_ifs <;> first | contradiction | norm_num
  · intro m n hcop
    change (if m * n = 0 then (0 : ℝ) else if Nat.mod (m * n) 4 ≠ 2 then ((m * n : ℕ) : ℝ) ^ (1 / 2 : ℝ) else 0) =
      (if m = 0 then (0 : ℝ) else if Nat.mod m 4 ≠ 2 then (m : ℝ) ^ (1 / 2 : ℝ) else 0) *
      (if n = 0 then (0 : ℝ) else if Nat.mod n 4 ≠ 2 then (n : ℝ) ^ (1 / 2 : ℝ) else 0)
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    have hmn : m * n ≠ 0 := mul_ne_zero hm hn
    have hiff := coprime_mod4_ne_two hcop
    split_ifs <;> try contradiction
    · rw [Nat.cast_mul]
      exact Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)
    · exfalso; exact ‹¬ Nat.mod n 4 ≠ 2› (hiff.mp ‹_›).2
    · exfalso; exact ‹¬ Nat.mod m 4 ≠ 2› (hiff.mp ‹_›).1
    · exfalso; exact ‹¬ Nat.mod m 4 ≠ 2› (hiff.mp ‹_›).1
    · exfalso; exact ‹¬ Nat.mod (m * n) 4 ≠ 2› (hiff.mpr ⟨‹_›, ‹_›⟩)
    · simp
    · simp
    · simp

private noncomputable def gFun : ArithmeticFunction ℝ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * hFun

private lemma gFun_isMultiplicative : gFun.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.natCast.mul hFun_isMultiplicative

private lemma gFun_apply (N : ℕ) : gFun N = ∑ q ∈ N.divisors, hFun q :=
  ArithmeticFunction.coe_zeta_mul_apply

private lemma sum_filter_divisors_eq (N : ℕ) :
    (∑ q ∈ N.divisors.filter (fun q => Nat.mod q 4 ≠ 2), ((q : ℝ) / (N : ℝ)) ^ (1 / 2 : ℝ)) =
      gFun N / (N : ℝ) ^ (1 / 2 : ℝ) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  calc
    (∑ q ∈ N.divisors.filter (fun q => Nat.mod q 4 ≠ 2), ((q : ℝ) / (N : ℝ)) ^ (1 / 2 : ℝ))
      = ∑ q ∈ N.divisors.filter (fun q => Nat.mod q 4 ≠ 2), (q : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ) := by
        refine Finset.sum_congr rfl fun q _ => Real.div_rpow (Nat.cast_nonneg q) hN0 _
    _ = (∑ q ∈ N.divisors.filter (fun q => Nat.mod q 4 ≠ 2), (q : ℝ) ^ (1 / 2 : ℝ)) / (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Finset.sum_div]
    _ = gFun N / (N : ℝ) ^ (1 / 2 : ℝ) := by
        congr 1
        rw [gFun_apply, Finset.sum_filter]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq0 : q ≠ 0 := (Nat.pos_of_mem_divisors hq).ne'
        change (if Nat.mod q 4 ≠ 2 then (q : ℝ) ^ (1 / 2 : ℝ) else 0) =
          if q = 0 then 0 else if Nat.mod q 4 ≠ 2 then (q : ℝ) ^ (1 / 2 : ℝ) else 0
        simp [hq0]

private lemma gFun_prime_pow_div {p a : ℕ} (hp : p.Prime) :
    gFun (p ^ a) / ((p ^ a : ℕ) : ℝ) ^ (1 / 2 : ℝ) =
      if p = 2 then twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) a
      else geomSum ((p : ℝ) ^ (-(1 / 2 : ℝ))) a := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hterm : ∀ j : ℕ, j ≤ a →
      ((p ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ((p ^ a : ℕ) : ℝ) ^ (1 / 2 : ℝ) =
        ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (a - j) := by
    intro j hja
    rw [Nat.cast_pow, Nat.cast_pow, ← Real.div_rpow (pow_nonneg hp0.le _) (pow_nonneg hp0.le _)]
    have hpow : (p : ℝ) ^ j / (p : ℝ) ^ a = ((p : ℝ) ^ (a - j))⁻¹ := by
      have ha : a = j + (a - j) := by omega
      conv_lhs => rw [ha, pow_add]
      have hj0 : (p : ℝ) ^ j ≠ 0 := pow_ne_zero j hp0.ne'
      have haj0 : (p : ℝ) ^ (a - j) ≠ 0 := pow_ne_zero (a - j) hp0.ne'
      field_simp [hj0, haj0]
    rw [hpow, Real.inv_rpow (pow_nonneg hp0.le _), ← Real.rpow_neg (pow_nonneg hp0.le _),
      Real.rpow_pow_comm hp0.le]
  rw [gFun_apply, Nat.sum_divisors_prime_pow hp, Finset.sum_div]
  split_ifs with hp2
  · subst hp2
    unfold twoSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h2j : (2 : ℕ) ^ j ≠ 0 := pow_ne_zero j (by decide)
    change (if (2 : ℕ) ^ j = 0 then (0 : ℝ) else if Nat.mod (2 ^ j) 4 ≠ 2 then ((2 ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ) else 0) /
      ((2 ^ a : ℕ) : ℝ) ^ (1 / 2 : ℝ) = if j ≠ 1 then ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (a - j) else 0
    simp only [h2j, ↓reduceIte, mod4_pow_two_ne_two]
    split_ifs
    · exact hterm j hjle
    · simp
  · unfold geomSum
    have hrefl : (∑ j ∈ Finset.range (a + 1), ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (a - j)) =
        ∑ k ∈ Finset.range (a + 1), ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by
      simpa [Nat.add_sub_cancel] using Finset.sum_range_reflect (fun k => ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ k) (a + 1)
    rw [← hrefl]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpj : p ^ j ≠ 0 := pow_ne_zero j hp.ne_zero
    have hmod : Nat.mod (p ^ j) 4 ≠ 2 := mod4_pow_odd_prime_ne_two hp hp2 j
    change (if p ^ j = 0 then (0 : ℝ) else if Nat.mod (p ^ j) 4 ≠ 2 then ((p ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ) else 0) /
      ((p ^ a : ℕ) : ℝ) ^ (1 / 2 : ℝ) = ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (a - j)
    split_ifs <;> try contradiction
    exact hterm j hjle

private lemma totient_ratio {N : ℕ} (hN : 0 < N) :
    (N : ℝ) / (N.totient : ℝ) = ∏ p ∈ N.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have hp1 (p : ℕ) (hp : p ∈ N.primeFactors) : 1 < p :=
    (Nat.prime_of_mem_primeFactors hp).one_lt
  have hphi : (N.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hN).ne'
  have hP : (∏ p ∈ N.primeFactors, ((p : ℝ) - 1)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have h : (1 : ℝ) < p := by exact_mod_cast hp1 p hp
    linarith
  have hD : ∏ p ∈ N.primeFactors, (↑(p - 1) : ℝ) = ∏ p ∈ N.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (by have := hp1 p hp; omega)]
    norm_num
  have h : (N.totient : ℝ) * (∏ p ∈ N.primeFactors, (p : ℝ)) =
      (N : ℝ) * (∏ p ∈ N.primeFactors, ((p : ℝ) - 1)) := by
    rw [← hD]
    simpa only [Nat.cast_mul, Nat.cast_prod] using
      congrArg (fun n : ℕ => (n : ℝ)) (Nat.totient_mul_prod_primeFactors N)
  rw [Finset.prod_div_distrib, div_eq_div_iff hphi hP]
  linarith only [h]

private lemma primePower_rpow_prod {N : ℕ} (hN : 0 < N) (e : ℝ) :
    (∏ p ∈ N.primeFactors, ((p : ℝ) ^ e) ^ (N.factorization p)) = (N : ℝ) ^ e := by
  calc
    _ = ∏ p ∈ N.primeFactors, (((p : ℝ) ^ (N.factorization p)) ^ e) := by
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p), ← Real.rpow_natCast_mul (Nat.cast_nonneg p), mul_comm]
    _ = (∏ p ∈ N.primeFactors, ((p : ℝ) ^ (N.factorization p))) ^ e :=
      Real.finsetProd_rpow _ _ (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _) _
    _ = (N : ℝ) ^ e := by
      congr 1
      exact_mod_cast (show (∏ p ∈ N.primeFactors, p ^ (N.factorization p)) = N by
        simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hN.ne')

private lemma W_half_div_rpow_eq_prod {N : ℕ} (hN : 0 < N) :
    W N (1 / 2) / (N : ℝ) ^ (1 / 24 : ℝ) =
      ∏ p ∈ N.primeFactors, localNorm p (N.factorization p) := by
  unfold W
  rw [sum_filter_divisors_eq N, totient_ratio hN]
  have hgN : gFun N = ∏ p ∈ N.primeFactors, gFun (p ^ (N.factorization p)) := by
    rw [gFun_isMultiplicative.multiplicative_factorization gFun hN.ne']
    exact Finset.prod_congr N.support_factorization fun _ _ => rfl
  have hNhalf : (N : ℝ) ^ (1 / 2 : ℝ) = ∏ p ∈ N.primeFactors, ((p ^ (N.factorization p) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← primePower_rpow_prod hN (1 / 2 : ℝ)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.rpow_pow_comm (Nat.cast_nonneg p)]
  rw [hgN, hNhalf, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib,
    ← primePower_rpow_prod hN (1 / 24 : ℝ), ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hfa : N.factorization p ≠ 0 :=
    (hpr.factorization_pos_of_dvd hN.ne' (Nat.dvd_of_mem_primeFactors hp)).ne'
  rw [gFun_prime_pow_div hpr]
  unfold localNorm localRaw
  simp only [hfa, ↓reduceIte]
  split_ifs with hp2
  · subst hp2
    norm_num
  · rfl

private lemma W_le_W_half {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : (1 / 2 : ℝ) ≤ s) :
    W N s ≤ W N (1 / 2) := by
  unfold W
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun q hq => ?_
  have hqdiv : q ∈ N.divisors := (Finset.mem_filter.mp hq).1
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hqdiv
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  exact Real.rpow_le_rpow_of_exponent_ge (div_pos hqpos hNpos)
    ((div_le_one hNpos).mpr (by exact_mod_cast Nat.divisor_le hqdiv)) hs

/-! ### Rational root enclosures and local optimality certificates -/

private lemma rpow_neg_half_le_of_sq {p : ℕ} (hp : 0 < p) {q : ℚ} (hq0 : 0 ≤ q)
    (h : 1 ≤ (p : ℚ) * q ^ 2) : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (q : ℝ) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hq0' : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
  have h' : (1 : ℝ) ≤ (p : ℝ) * (q : ℝ) ^ 2 := by exact_mod_cast h
  rw [Real.rpow_neg hp0.le, ← Real.sqrt_eq_rpow, inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hp0)]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hq0' (Real.sqrt_nonneg _))
  rw [one_pow, mul_pow, Real.sq_sqrt hp0.le, mul_comm]
  exact h'

private lemma le_rpow_neg_half_of_sq {p : ℕ} (hp : 0 < p) {q : ℚ} (hq0 : 0 ≤ q)
    (h : (p : ℚ) * q ^ 2 ≤ 1) : (q : ℝ) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hq0' : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
  have h' : (p : ℝ) * (q : ℝ) ^ 2 ≤ 1 := by exact_mod_cast h
  rw [Real.rpow_neg hp0.le, ← Real.sqrt_eq_rpow, inv_eq_one_div, le_div_iff₀ (Real.sqrt_pos.mpr hp0)]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by norm_num : (0 : ℝ) ≤ 1)
  rw [one_pow, mul_pow, Real.sq_sqrt hp0.le, mul_comm]
  exact h'

private lemma le_rpow_inv24_of_pow {x : ℝ} (hx : 0 ≤ x) {q : ℚ}
    (h : (q : ℝ) ^ 24 ≤ x) : (q : ℝ) ≤ x ^ (1 / 24 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (n := 24) (by decide) (Real.rpow_nonneg hx _)
  rw [one_div, show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num,
    Real.rpow_inv_natCast_pow hx (by decide : (24 : ℕ) ≠ 0)]
  exact h

private lemma rpow_inv24_le_of_pow {x : ℝ} (hx : 0 ≤ x) {q : ℚ} (hq0 : 0 ≤ q)
    (h : x ≤ (q : ℝ) ^ 24) : x ^ (1 / 24 : ℝ) ≤ (q : ℝ) := by
  have hq0' : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
  apply le_of_pow_le_pow_left₀ (n := 24) (by decide) hq0'
  rw [one_div, show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num,
    Real.rpow_inv_natCast_pow hx (by decide : (24 : ℕ) ≠ 0)]
  exact h

private lemma odd_localNorm_dec_tail {p a0 : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha0 : 1 ≤ a0)
    (hstep : ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (a0 + 1) ≤
      ((p : ℝ) ^ (1 / 24 : ℝ) - 1) * geomSum ((p : ℝ) ^ (-(1 / 2 : ℝ))) a0) :
    ∀ a : ℕ, a0 ≤ a → localNorm p a ≤ localNorm p a0 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hx0 : 0 ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hp0.le _
  have hx1 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hp0.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hp1.le (by norm_num))
  have hr1 : (1 : ℝ) ≤ (p : ℝ) ^ (1 / 24 : ℝ) := Real.one_le_rpow hp1.le (by norm_num)
  have hr0 : (0 : ℝ) < (p : ℝ) ^ (1 / 24 : ℝ) := by linarith
  have hcoef : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) := div_nonneg hp0.le (by linarith)
  intro a ha
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases h : a0 = a + 1
    · rw [h]
    · have ha' : a0 ≤ a := by omega
      have h1 : localNorm p (a + 1) ≤ localNorm p a := by
        unfold localNorm localRaw
        have ha_ne : a ≠ 0 := by omega
        have has_ne : a + 1 ≠ 0 := by omega
        simp only [ha_ne, has_ne, hp2, ↓reduceIte]
        rw [div_le_div_iff₀ (pow_pos hr0 _) (pow_pos hr0 _)]
        have hxa : ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (a + 1) ≤ ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (a0 + 1) :=
          pow_le_pow_of_le_one hx0 hx1 (by omega)
        have hga : geomSum ((p : ℝ) ^ (-(1 / 2 : ℝ))) a0 ≤ geomSum ((p : ℝ) ^ (-(1 / 2 : ℝ))) a :=
          geomSum_mono_a hx0 ha'
        have hgs : geomSum ((p : ℝ) ^ (-(1 / 2 : ℝ))) (a + 1) ≤
            (p : ℝ) ^ (1 / 24 : ℝ) * geomSum ((p : ℝ) ^ (-(1 / 2 : ℝ))) a := by
          rw [geomSum_succ]
          have hsub : ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (a + 1) ≤
              ((p : ℝ) ^ (1 / 24 : ℝ) - 1) * geomSum ((p : ℝ) ^ (-(1 / 2 : ℝ))) a :=
            hxa.trans (hstep.trans (mul_le_mul_of_nonneg_left hga (by linarith)))
          linarith
        have hpow : ((p : ℝ) ^ (1 / 24 : ℝ)) ^ (a + 1) =
            ((p : ℝ) ^ (1 / 24 : ℝ)) ^ a * (p : ℝ) ^ (1 / 24 : ℝ) := pow_succ _ _
        rw [hpow]
        have hm := mul_le_mul_of_nonneg_left hgs hcoef
        have hm2 := mul_le_mul_of_nonneg_right hm (pow_nonneg hr0.le a)
        linarith
      exact h1.trans (ih ha')

private lemma odd_localNorm_step_inc {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a)
    (hstep : ((p : ℝ) ^ (1 / 24 : ℝ) - 1) * geomSum ((p : ℝ) ^ (-(1 / 2 : ℝ))) a ≤
      ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (a + 1)) :
    localNorm p a ≤ localNorm p (a + 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hr0 : (0 : ℝ) < (p : ℝ) ^ (1 / 24 : ℝ) := Real.rpow_pos_of_pos hp0 _
  have hcoef : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) := div_nonneg hp0.le (by linarith)
  unfold localNorm localRaw
  have ha_ne : a ≠ 0 := by omega
  have has_ne : a + 1 ≠ 0 := by omega
  simp only [ha_ne, has_ne, hp2, ↓reduceIte]
  rw [div_le_div_iff₀ (pow_pos hr0 _) (pow_pos hr0 _)]
  have hgs : (p : ℝ) ^ (1 / 24 : ℝ) * geomSum ((p : ℝ) ^ (-(1 / 2 : ℝ))) a ≤
      geomSum ((p : ℝ) ^ (-(1 / 2 : ℝ))) (a + 1) := by
    rw [geomSum_succ]
    linarith
  have hpow : ((p : ℝ) ^ (1 / 24 : ℝ)) ^ (a + 1) =
      ((p : ℝ) ^ (1 / 24 : ℝ)) ^ a * (p : ℝ) ^ (1 / 24 : ℝ) := pow_succ _ _
  rw [hpow]
  have hm := mul_le_mul_of_nonneg_left hgs hcoef
  have hm2 := mul_le_mul_of_nonneg_right hm (pow_nonneg hr0.le a)
  linarith

private lemma two_localNorm_dec_tail (hstep :
    ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 7 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) + ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) ≤
      ((2 : ℝ) ^ (1 / 24 : ℝ) - 1) * twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) 8) :
    ∀ a : ℕ, 8 ≤ a → localNorm 2 a ≤ localNorm 2 8 := by
  have hx0 : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hx1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by norm_num))
  have hr1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 24 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hr0 : (0 : ℝ) < (2 : ℝ) ^ (1 / 24 : ℝ) := by linarith
  have hq0 : 0 ≤ 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) + ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by nlinarith
  intro a ha
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases h : 8 = a + 1
    · rw [h]
    · have ha' : 8 ≤ a := by omega
      have h1 : localNorm 2 (a + 1) ≤ localNorm 2 a := by
        unfold localNorm localRaw
        have ha_ne : a ≠ 0 := by omega
        have has_ne : a + 1 ≠ 0 := by omega
        simp only [ha_ne, has_ne, ↓reduceIte, Nat.cast_ofNat]
        rw [div_le_div_iff₀ (pow_pos hr0 _) (pow_pos hr0 _)]
        have hxa : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (a - 1) ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 7 :=
          pow_le_pow_of_le_one hx0 hx1 (by omega)
        have hta : twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) 8 ≤ twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) a :=
          twoSum_mono_a hx0 hx1 (by omega) ha'
        have hdiff : twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) (a + 1) - twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) a ≤
            ((2 : ℝ) ^ (1 / 24 : ℝ) - 1) * twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) a := by
          rw [twoSum_succ_sub _ (by omega)]
          exact (mul_le_mul_of_nonneg_right hxa hq0).trans
            (hstep.trans (mul_le_mul_of_nonneg_left hta (by linarith)))
        have hpow : ((2 : ℝ) ^ (1 / 24 : ℝ)) ^ (a + 1) =
            ((2 : ℝ) ^ (1 / 24 : ℝ)) ^ a * (2 : ℝ) ^ (1 / 24 : ℝ) := pow_succ _ _
        rw [hpow]
        have hts : twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) (a + 1) ≤
            (2 : ℝ) ^ (1 / 24 : ℝ) * twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) a := by linarith
        have hm := mul_le_mul_of_nonneg_left hts (by norm_num : (0 : ℝ) ≤ 2)
        have hm2 := mul_le_mul_of_nonneg_right hm (pow_nonneg hr0.le a)
        linarith
      exact h1.trans (ih ha')

private lemma two_localNorm_step_inc {a : ℕ} (ha : 2 ≤ a)
    (hstep : ((2 : ℝ) ^ (1 / 24 : ℝ) - 1) * twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) a ≤
      ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (a - 1) *
        (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) + ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)) :
    localNorm 2 a ≤ localNorm 2 (a + 1) := by
  have hr0 : (0 : ℝ) < (2 : ℝ) ^ (1 / 24 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  unfold localNorm localRaw
  have ha_ne : a ≠ 0 := by omega
  have has_ne : a + 1 ≠ 0 := by omega
  simp only [ha_ne, has_ne, ↓reduceIte, Nat.cast_ofNat]
  rw [div_le_div_iff₀ (pow_pos hr0 _) (pow_pos hr0 _)]
  have hts : (2 : ℝ) ^ (1 / 24 : ℝ) * twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) a ≤
      twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) (a + 1) := by
    have hsub := twoSum_succ_sub ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ha
    linarith
  have hpow : ((2 : ℝ) ^ (1 / 24 : ℝ)) ^ (a + 1) =
      ((2 : ℝ) ^ (1 / 24 : ℝ)) ^ a * (2 : ℝ) ^ (1 / 24 : ℝ) := pow_succ _ _
  rw [hpow]
  have hm := mul_le_mul_of_nonneg_left hts (by norm_num : (0 : ℝ) ≤ 2)
  have hm2 := mul_le_mul_of_nonneg_right hm (pow_nonneg hr0.le a)
  linarith

/-! ### Prime table and finite rational verification -/

private structure Row where
  p : ℕ
  a : ℕ
  xl : ℚ
  xh : ℚ
  rl : ℚ
  rh : ℚ
  vlo : ℚ
  vhi : ℚ

private def rows : Fin 14 → Row := ![
  ⟨2, 8, 141421/200000, 70711/100000, 10293/10000, 205861/200000, 62997/12500, 504003/100000⟩,
  ⟨3, 4, 11547/20000, 115471/200000, 209367/200000, 26171/25000, 276563/100000, 69143/25000⟩,
  ⟨5, 2, 44721/100000, 89443/200000, 213871/200000, 13367/12500, 180057/100000, 9003/5000⟩,
  ⟨7, 2, 9449/25000, 75593/200000, 216891/200000, 54223/50000, 150867/100000, 15087/10000⟩,
  ⟨11, 1, 30151/100000, 60303/200000, 110507/100000, 44203/40000, 129553/100000, 25911/20000⟩,
  ⟨13, 1, 5547/20000, 55471/200000, 111279/100000, 222559/200000, 124353/100000, 24871/20000⟩,
  ⟨17, 1, 48507/200000, 12127/50000, 11253/10000, 225061/200000, 58659/50000, 2933/2500⟩,
  ⟨19, 1, 45883/200000, 11471/50000, 45221/40000, 113053/100000, 28697/25000, 11479/10000⟩,
  ⟨23, 1, 20851/100000, 41703/200000, 28489/25000, 227913/200000, 11087/10000, 13859/12500⟩,
  ⟨29, 1, 37139/200000, 1857/10000, 57531/50000, 1841/1600, 13341/12500, 10673/10000⟩,
  ⟨31, 1, 35921/200000, 17961/100000, 46153/40000, 115383/100000, 105641/100000, 105643/100000⟩,
  ⟨37, 1, 32879/200000, 411/2500, 29059/25000, 232473/200000, 102957/100000, 102959/100000⟩,
  ⟨41, 1, 15617/100000, 6247/40000, 233469/200000, 23347/20000, 50759/50000, 1269/1250⟩,
  ⟨43, 1, 30499/200000, 61/400, 58483/50000, 233933/200000, 50439/50000, 100879/100000⟩
]

private def qGeom (x : ℚ) (a : ℕ) : ℚ := ∑ k ∈ Finset.range (a + 1), x ^ k

private def qTwo (x : ℚ) (a : ℕ) : ℚ :=
  ∑ j ∈ (Finset.range (a + 1)).filter (fun j => j ≠ 1), x ^ (a - j)

private lemma cast_qGeom (x : ℚ) (a : ℕ) : (qGeom x a : ℝ) = geomSum (x : ℝ) a := by
  unfold qGeom geomSum
  push_cast
  rfl

private lemma cast_qTwo (x : ℚ) (a : ℕ) : (qTwo x a : ℝ) = twoSum (x : ℝ) a := by
  unfold qTwo twoSum
  push_cast
  rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma row_roots_ok (i : Fin 14) :
    let r := rows i
    1 < r.p ∧ 1 ≤ r.a ∧ 0 ≤ r.xl ∧ r.xl ≤ r.xh ∧ r.xh ≤ 1 ∧ 1 ≤ r.rl ∧ r.rl ≤ r.rh ∧
    1 ≤ r.vlo ∧ r.vlo ≤ r.vhi ∧
    (r.p : ℚ) * r.xl ^ 2 ≤ 1 ∧ 1 ≤ (r.p : ℚ) * r.xh ^ 2 ∧
    r.rl ^ 24 ≤ (r.p : ℚ) ∧ (r.p : ℚ) ≤ r.rh ^ 24 := by
  revert i
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma row_odd_checks (i : Fin 14) (hi : i ≠ 0) :
    let r := rows i
    r.p ≠ 2 ∧
    r.vlo * r.rh ^ r.a ≤ ((r.p : ℚ) / (r.p - 1)) * qGeom r.xl r.a ∧
    ((r.p : ℚ) / (r.p - 1)) * qGeom r.xh r.a ≤ r.vhi * r.rl ^ r.a ∧
    (∀ e : Fin 4, 1 ≤ e.val → e.val < r.a → (r.rh - 1) * qGeom r.xh e.val ≤ r.xl ^ (e.val + 1)) ∧
    r.xh ^ (r.a + 1) ≤ (r.rl - 1) * qGeom r.xl r.a := by
  revert i hi
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma row_two_checks :
    let r := rows 0
    r.vlo * r.rh ^ 8 ≤ 2 * qTwo r.xl 8 ∧
    2 * qTwo r.xh 8 ≤ r.vhi * r.rl ^ 8 ∧
    r.xh * r.rh ^ 7 ≤ qTwo r.xl 8 ∧
    (∀ e : Fin 8, 2 ≤ e.val →
      (r.rh - 1) * qTwo r.xh e.val ≤ r.xl ^ (e.val - 1) * (1 - r.xh + r.xl ^ 2)) ∧
    r.xh ^ 7 * (1 - r.xl + r.xh ^ 2) ≤ (r.rl - 1) * qTwo r.xl 8 := by
  decide +kernel

private lemma row_enclosure (i : Fin 14) :
    let r := rows i
    (r.xl : ℝ) ≤ (r.p : ℝ) ^ (-(1 / 2 : ℝ)) ∧
    (r.p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (r.xh : ℝ) ∧
    (r.rl : ℝ) ≤ (r.p : ℝ) ^ (1 / 24 : ℝ) ∧
    (r.p : ℝ) ^ (1 / 24 : ℝ) ≤ (r.rh : ℝ) := by
  obtain ⟨hp1, _, hxl0, hxlh, _, hrl1, hrlh, _, _, hsq1, hsq2, hpow1, hpow2⟩ := row_roots_ok i
  have hp0 : 0 < (rows i).p := by omega
  have hpR : (0 : ℝ) ≤ ((rows i).p : ℝ) := Nat.cast_nonneg _
  refine ⟨le_rpow_neg_half_of_sq hp0 hxl0 hsq1,
    rpow_neg_half_le_of_sq hp0 (hxl0.trans hxlh) hsq2,
    le_rpow_inv24_of_pow hpR (by exact_mod_cast hpow1),
    rpow_inv24_le_of_pow hpR (by linarith) (by exact_mod_cast hpow2)⟩

private lemma row_val_bounds (i : Fin 14) :
    let r := rows i
    (r.vlo : ℝ) ≤ localNorm r.p r.a ∧ localNorm r.p r.a ≤ (r.vhi : ℝ) := by
  obtain ⟨hp1, ha1, hxl0, hxlh, _, hrl1, hrlh, hvlo1, _, _, _, _, _⟩ := row_roots_ok i
  obtain ⟨hxl, hxh, hrl, hrh⟩ := row_enclosure i
  have hrlR : (0 : ℝ) < ((rows i).rl : ℝ) := by exact_mod_cast (by linarith : (0 : ℚ) < (rows i).rl)
  have hrhR : (0 : ℝ) < ((rows i).rh : ℝ) := by exact_mod_cast (by linarith : (0 : ℚ) < (rows i).rh)
  have hrR : (0 : ℝ) < ((rows i).p : ℝ) ^ (1 / 24 : ℝ) := by linarith
  have hxlR : (0 : ℝ) ≤ ((rows i).xl : ℝ) := by exact_mod_cast hxl0
  have hxR : (0 : ℝ) ≤ ((rows i).p : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
  by_cases hi : i = 0
  · subst hi
    obtain ⟨hlo, hhi, _, _, _⟩ := row_two_checks
    have hloR : ((rows 0).vlo : ℝ) * ((rows 0).rh : ℝ) ^ 8 ≤ 2 * twoSum ((rows 0).xl : ℝ) 8 := by
      rw [← cast_qTwo]
      exact_mod_cast hlo
    have hhiR : 2 * twoSum ((rows 0).xh : ℝ) 8 ≤ ((rows 0).vhi : ℝ) * ((rows 0).rl : ℝ) ^ 8 := by
      rw [← cast_qTwo]
      exact_mod_cast hhi
    have hsum1 : twoSum ((rows 0).xl : ℝ) 8 ≤ twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) 8 :=
      twoSum_mono_x hxlR (by simpa [rows] using hxl) 8
    have hsum2 : twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) 8 ≤ twoSum ((rows 0).xh : ℝ) 8 :=
      twoSum_mono_x (by simpa [rows] using hxR) (by simpa [rows] using hxh) 8
    have hp1' : (((rows 0).p : ℝ) ^ (1 / 24 : ℝ)) ^ 8 ≤ ((rows 0).rh : ℝ) ^ 8 :=
      pow_le_pow_left₀ hrR.le hrh 8
    have hp2' : ((rows 0).rl : ℝ) ^ 8 ≤ (((rows 0).p : ℝ) ^ (1 / 24 : ℝ)) ^ 8 :=
      pow_le_pow_left₀ hrlR.le hrl 8
    have hraw : localRaw (rows 0).p (rows 0).a = 2 * twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) 8 := by
      simp [localRaw, rows]
    change ((rows 0).vlo : ℝ) ≤ localRaw (rows 0).p (rows 0).a / (((rows 0).p : ℝ) ^ (1 / 24 : ℝ)) ^ 8 ∧
      localRaw (rows 0).p (rows 0).a / (((rows 0).p : ℝ) ^ (1 / 24 : ℝ)) ^ 8 ≤ ((rows 0).vhi : ℝ)
    rw [hraw, le_div_iff₀ (pow_pos hrR 8), div_le_iff₀ (pow_pos hrR 8)]
    have hvloR : (0 : ℝ) ≤ ((rows 0).vlo : ℝ) := by exact_mod_cast (by linarith : (0 : ℚ) ≤ (rows 0).vlo)
    have hvhiR : (0 : ℝ) ≤ ((rows 0).vhi : ℝ) := by exact_mod_cast (by linarith : (0 : ℚ) ≤ (rows 0).vhi)
    constructor
    · calc
        ((rows 0).vlo : ℝ) * (((rows 0).p : ℝ) ^ (1 / 24 : ℝ)) ^ 8
          ≤ ((rows 0).vlo : ℝ) * ((rows 0).rh : ℝ) ^ 8 := mul_le_mul_of_nonneg_left hp1' hvloR
        _ ≤ 2 * twoSum ((rows 0).xl : ℝ) 8 := hloR
        _ ≤ 2 * twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) 8 := by linarith
    · calc
        2 * twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) 8
          ≤ 2 * twoSum ((rows 0).xh : ℝ) 8 := by linarith
        _ ≤ ((rows 0).vhi : ℝ) * ((rows 0).rl : ℝ) ^ 8 := hhiR
        _ ≤ ((rows 0).vhi : ℝ) * (((rows 0).p : ℝ) ^ (1 / 24 : ℝ)) ^ 8 := mul_le_mul_of_nonneg_left hp2' hvhiR
  · obtain ⟨hp2, hlo, hhi, _, _⟩ := row_odd_checks i hi
    have hcoef_pos : (0 : ℝ) < ((rows i).p : ℝ) / (((rows i).p : ℝ) - 1) := by
      have hp1R : (1 : ℝ) < ((rows i).p : ℝ) := by exact_mod_cast hp1
      exact div_pos (by linarith) (by linarith)
    have hloR : ((rows i).vlo : ℝ) * ((rows i).rh : ℝ) ^ (rows i).a ≤
        (((rows i).p : ℝ) / (((rows i).p : ℝ) - 1)) * geomSum ((rows i).xl : ℝ) (rows i).a := by
      rw [← cast_qGeom]
      exact_mod_cast hlo
    have hhiR : (((rows i).p : ℝ) / (((rows i).p : ℝ) - 1)) * geomSum ((rows i).xh : ℝ) (rows i).a ≤
        ((rows i).vhi : ℝ) * ((rows i).rl : ℝ) ^ (rows i).a := by
      rw [← cast_qGeom]
      exact_mod_cast hhi
    have hsum1 : geomSum ((rows i).xl : ℝ) (rows i).a ≤
        geomSum (((rows i).p : ℝ) ^ (-(1 / 2 : ℝ))) (rows i).a :=
      geomSum_mono_x hxlR hxl (rows i).a
    have hsum2 : geomSum (((rows i).p : ℝ) ^ (-(1 / 2 : ℝ))) (rows i).a ≤
        geomSum ((rows i).xh : ℝ) (rows i).a :=
      geomSum_mono_x hxR hxh (rows i).a
    have hp1' : (((rows i).p : ℝ) ^ (1 / 24 : ℝ)) ^ (rows i).a ≤ ((rows i).rh : ℝ) ^ (rows i).a :=
      pow_le_pow_left₀ hrR.le hrh (rows i).a
    have hp2' : ((rows i).rl : ℝ) ^ (rows i).a ≤ (((rows i).p : ℝ) ^ (1 / 24 : ℝ)) ^ (rows i).a :=
      pow_le_pow_left₀ hrlR.le hrl (rows i).a
    have hraw : localRaw (rows i).p (rows i).a =
        (((rows i).p : ℝ) / (((rows i).p : ℝ) - 1)) *
          geomSum (((rows i).p : ℝ) ^ (-(1 / 2 : ℝ))) (rows i).a := by
      unfold localRaw
      have ha_ne : (rows i).a ≠ 0 := by omega
      simp [ha_ne, hp2]
    dsimp only
    unfold localNorm
    rw [hraw, le_div_iff₀ (pow_pos hrR _), div_le_iff₀ (pow_pos hrR _)]
    have hvloR : (0 : ℝ) ≤ ((rows i).vlo : ℝ) := by exact_mod_cast (by linarith : (0 : ℚ) ≤ (rows i).vlo)
    have hvhiR : (0 : ℝ) ≤ ((rows i).vhi : ℝ) := by exact_mod_cast (by linarith : (0 : ℚ) ≤ (rows i).vhi)
    constructor
    · calc
        ((rows i).vlo : ℝ) * (((rows i).p : ℝ) ^ (1 / 24 : ℝ)) ^ (rows i).a
          ≤ ((rows i).vlo : ℝ) * ((rows i).rh : ℝ) ^ (rows i).a := mul_le_mul_of_nonneg_left hp1' hvloR
        _ ≤ (((rows i).p : ℝ) / (((rows i).p : ℝ) - 1)) * geomSum ((rows i).xl : ℝ) (rows i).a := hloR
        _ ≤ (((rows i).p : ℝ) / (((rows i).p : ℝ) - 1)) *
              geomSum (((rows i).p : ℝ) ^ (-(1 / 2 : ℝ))) (rows i).a :=
            mul_le_mul_of_nonneg_left hsum1 hcoef_pos.le
    · calc
        (((rows i).p : ℝ) / (((rows i).p : ℝ) - 1)) *
            geomSum (((rows i).p : ℝ) ^ (-(1 / 2 : ℝ))) (rows i).a
          ≤ (((rows i).p : ℝ) / (((rows i).p : ℝ) - 1)) * geomSum ((rows i).xh : ℝ) (rows i).a :=
            mul_le_mul_of_nonneg_left hsum2 hcoef_pos.le
        _ ≤ ((rows i).vhi : ℝ) * ((rows i).rl : ℝ) ^ (rows i).a := hhiR
        _ ≤ ((rows i).vhi : ℝ) * (((rows i).p : ℝ) ^ (1 / 24 : ℝ)) ^ (rows i).a :=
            mul_le_mul_of_nonneg_left hp2' hvhiR

private lemma row_prime (i : Fin 14) : (rows i).p.Prime := by
  revert i
  decide +kernel

private lemma row_odd_a_le4 (i : Fin 14) (hi : i ≠ 0) : (rows i).a ≤ 4 := by
  revert i hi
  decide +kernel

private lemma row_p_lt_47 (i : Fin 14) : (rows i).p < 47 := by
  revert i
  decide +kernel

private lemma row_optimal (i : Fin 14) (e : ℕ) :
    localNorm (rows i).p e ≤ localNorm (rows i).p (rows i).a := by
  obtain ⟨hp1, ha1, hxl0, hxlh, hxh1, hrl1, hrlh, hvlo1, _, _, _, _, _⟩ := row_roots_ok i
  obtain ⟨hxl, hxh, hrl, hrh⟩ := row_enclosure i
  obtain ⟨hvlo, _⟩ := row_val_bounds i
  have h1le : (1 : ℝ) ≤ localNorm (rows i).p (rows i).a :=
    (by exact_mod_cast hvlo1 : (1 : ℝ) ≤ ((rows i).vlo : ℝ)).trans hvlo
  have hxlR : (0 : ℝ) ≤ ((rows i).xl : ℝ) := by exact_mod_cast hxl0
  have hxR : (0 : ℝ) ≤ ((rows i).p : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
  have hrlR : (1 : ℝ) ≤ ((rows i).rl : ℝ) := by exact_mod_cast hrl1
  have hrR : (1 : ℝ) ≤ ((rows i).p : ℝ) ^ (1 / 24 : ℝ) := hrlR.trans hrl
  by_cases he0 : e = 0
  · subst he0
    rw [localNorm_zero]
    exact h1le
  by_cases hi : i = 0
  · subst hi
    obtain ⟨_, _, h1v8, hinc, hdec⟩ := row_two_checks
    have hxl2 : ((rows 0).xl : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by simpa [rows] using hxl
    have hxh2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((rows 0).xh : ℝ) := by simpa [rows] using hxh
    have hrl2 : ((rows 0).rl : ℝ) ≤ (2 : ℝ) ^ (1 / 24 : ℝ) := by simpa [rows] using hrl
    have hrh2 : (2 : ℝ) ^ (1 / 24 : ℝ) ≤ ((rows 0).rh : ℝ) := by simpa [rows] using hrh
    have hdecR : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 7 *
        (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) + ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) ≤
        ((2 : ℝ) ^ (1 / 24 : ℝ) - 1) * twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) 8 := by
      have hqR : ((rows 0).xh : ℝ) ^ 7 * (1 - ((rows 0).xl : ℝ) + ((rows 0).xh : ℝ) ^ 2) ≤
          (((rows 0).rl : ℝ) - 1) * twoSum ((rows 0).xl : ℝ) 8 := by
        rw [← cast_qTwo]
        exact_mod_cast hdec
      have hp7 : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 7 ≤ ((rows 0).xh : ℝ) ^ 7 :=
        pow_le_pow_left₀ (by simpa [rows] using hxR) hxh2 7
      have hquad : 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) + ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤
          1 - ((rows 0).xl : ℝ) + ((rows 0).xh : ℝ) ^ 2 := by
        have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ ((rows 0).xh : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by simpa [rows] using hxR) hxh2 2
        linarith
      have hquad0 : 0 ≤ 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) + ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by nlinarith
      have ht8 : twoSum ((rows 0).xl : ℝ) 8 ≤ twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) 8 :=
        twoSum_mono_x hxlR hxl2 8
      calc
        ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 7 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) + ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)
          ≤ ((rows 0).xh : ℝ) ^ 7 * (1 - ((rows 0).xl : ℝ) + ((rows 0).xh : ℝ) ^ 2) :=
            mul_le_mul hp7 hquad hquad0 (pow_nonneg (hxlR.trans (hxl2.trans hxh2)) 7)
        _ ≤ (((rows 0).rl : ℝ) - 1) * twoSum ((rows 0).xl : ℝ) 8 := hqR
        _ ≤ ((2 : ℝ) ^ (1 / 24 : ℝ) - 1) * twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) 8 :=
            mul_le_mul (by linarith) ht8 (twoSum_nonneg hxlR 8) (by linarith)
    change localNorm 2 e ≤ localNorm 2 8
    by_cases hge : 8 ≤ e
    · exact two_localNorm_dec_tail hdecR e hge
    · have hstep_lt : ∀ k : ℕ, 2 ≤ k → k < 8 → localNorm 2 k ≤ localNorm 2 (k + 1) := by
        intro k hk2 hk8
        apply two_localNorm_step_inc hk2
        have hqR : (((rows 0).rh : ℝ) - 1) * twoSum ((rows 0).xh : ℝ) k ≤
            ((rows 0).xl : ℝ) ^ (k - 1) * (1 - ((rows 0).xh : ℝ) + ((rows 0).xl : ℝ) ^ 2) := by
          rw [← cast_qTwo]
          exact_mod_cast hinc ⟨k, hk8⟩ hk2
        have htk : twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) k ≤ twoSum ((rows 0).xh : ℝ) k :=
          twoSum_mono_x (by simpa [rows] using hxR) hxh2 k
        have hpk : ((rows 0).xl : ℝ) ^ (k - 1) ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k - 1) :=
          pow_le_pow_left₀ hxlR hxl2 (k - 1)
        have hquad : 1 - ((rows 0).xh : ℝ) + ((rows 0).xl : ℝ) ^ 2 ≤
            1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) + ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
          have hsq : ((rows 0).xl : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 :=
            pow_le_pow_left₀ hxlR hxl2 2
          linarith
        have hq0 : 0 ≤ 1 - ((rows 0).xh : ℝ) + ((rows 0).xl : ℝ) ^ 2 := by
          have : ((rows 0).xh : ℝ) ≤ 1 := by exact_mod_cast hxh1
          nlinarith
        calc
          ((2 : ℝ) ^ (1 / 24 : ℝ) - 1) * twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) k
            ≤ (((rows 0).rh : ℝ) - 1) * twoSum ((rows 0).xh : ℝ) k :=
              mul_le_mul (by linarith) htk (twoSum_nonneg (by simpa [rows] using hxR) k) (by linarith)
          _ ≤ ((rows 0).xl : ℝ) ^ (k - 1) * (1 - ((rows 0).xh : ℝ) + ((rows 0).xl : ℝ) ^ 2) := hqR
          _ ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k - 1) *
                (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) + ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) :=
              mul_le_mul hpk hquad hq0 (pow_nonneg (by simpa [rows] using hxR) (k - 1))
      by_cases he1 : e = 1
      · subst he1
        have hloc1 : localNorm 2 1 = 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) / ((2 : ℝ) ^ (1 / 24 : ℝ)) ^ 1 := by
          simp [localNorm, localRaw, twoSum_one]
        have hloc8 : localNorm 2 8 = 2 * twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) 8 / ((2 : ℝ) ^ (1 / 24 : ℝ)) ^ 8 := by
          simp [localNorm, localRaw]
        rw [hloc1, hloc8]
        have hr0 : (0 : ℝ) < (2 : ℝ) ^ (1 / 24 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
        rw [div_le_div_iff₀ (pow_pos hr0 1) (pow_pos hr0 8)]
        have h1v8R : ((rows 0).xh : ℝ) * ((rows 0).rh : ℝ) ^ 7 ≤ twoSum ((rows 0).xl : ℝ) 8 := by
          rw [← cast_qTwo]
          exact_mod_cast h1v8
        have ht8 : twoSum ((rows 0).xl : ℝ) 8 ≤ twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) 8 :=
          twoSum_mono_x hxlR hxl2 8
        have hp7 : ((2 : ℝ) ^ (1 / 24 : ℝ)) ^ 7 ≤ ((rows 0).rh : ℝ) ^ 7 :=
          pow_le_pow_left₀ hr0.le hrh2 7
        have hmul : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (1 / 24 : ℝ)) ^ 7 ≤
            twoSum ((2 : ℝ) ^ (-(1 / 2 : ℝ))) 8 :=
          (mul_le_mul hxh2 hp7 (pow_nonneg hr0.le 7) (hxlR.trans (hxl2.trans hxh2))).trans
            (h1v8R.trans ht8)
        have hpow8 : ((2 : ℝ) ^ (1 / 24 : ℝ)) ^ 8 = ((2 : ℝ) ^ (1 / 24 : ℝ)) ^ 7 * ((2 : ℝ) ^ (1 / 24 : ℝ)) ^ 1 := by
          ring
        rw [hpow8]
        nlinarith [mul_le_mul_of_nonneg_right hmul hr0.le]
      · have he_cases : e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 := by omega
        have h23 := hstep_lt 2 (by omega) (by omega)
        have h34 := hstep_lt 3 (by omega) (by omega)
        have h45 := hstep_lt 4 (by omega) (by omega)
        have h56 := hstep_lt 5 (by omega) (by omega)
        have h67 := hstep_lt 6 (by omega) (by omega)
        have h78 := hstep_lt 7 (by omega) (by omega)
        rcases he_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  · obtain ⟨hp2, _, _, hinc, hdec⟩ := row_odd_checks i hi
    have hpr : (rows i).p.Prime := row_prime i
    have hdecR : (((rows i).p : ℝ) ^ (-(1 / 2 : ℝ))) ^ ((rows i).a + 1) ≤
        (((rows i).p : ℝ) ^ (1 / 24 : ℝ) - 1) * geomSum (((rows i).p : ℝ) ^ (-(1 / 2 : ℝ))) (rows i).a := by
      have hqR : ((rows i).xh : ℝ) ^ ((rows i).a + 1) ≤
          (((rows i).rl : ℝ) - 1) * geomSum ((rows i).xl : ℝ) (rows i).a := by
        rw [← cast_qGeom]
        exact_mod_cast hdec
      have hpx : (((rows i).p : ℝ) ^ (-(1 / 2 : ℝ))) ^ ((rows i).a + 1) ≤
          ((rows i).xh : ℝ) ^ ((rows i).a + 1) :=
        pow_le_pow_left₀ hxR hxh _
      have hgx : geomSum ((rows i).xl : ℝ) (rows i).a ≤
          geomSum (((rows i).p : ℝ) ^ (-(1 / 2 : ℝ))) (rows i).a :=
        geomSum_mono_x hxlR hxl _
      exact hpx.trans (hqR.trans (mul_le_mul (by linarith) hgx (geomSum_nonneg hxlR _) (by linarith)))
    by_cases hge : (rows i).a ≤ e
    · exact odd_localNorm_dec_tail hpr hp2 ha1 hdecR e hge
    · have ha_le4 : (rows i).a ≤ 4 := row_odd_a_le4 i hi
      have hstep_lt : ∀ k : ℕ, 1 ≤ k → k < (rows i).a →
          localNorm (rows i).p k ≤ localNorm (rows i).p (k + 1) := by
        intro k hk1 hka
        apply odd_localNorm_step_inc hpr hp2 hk1
        have hqR : (((rows i).rh : ℝ) - 1) * geomSum ((rows i).xh : ℝ) k ≤
            ((rows i).xl : ℝ) ^ (k + 1) := by
          rw [← cast_qGeom]
          exact_mod_cast hinc ⟨k, by omega⟩ hk1 hka
        have hgx : geomSum (((rows i).p : ℝ) ^ (-(1 / 2 : ℝ))) k ≤ geomSum ((rows i).xh : ℝ) k :=
          geomSum_mono_x hxR hxh k
        have hpx : ((rows i).xl : ℝ) ^ (k + 1) ≤ (((rows i).p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) :=
          pow_le_pow_left₀ hxlR hxl (k + 1)
        exact (mul_le_mul (by linarith) hgx (geomSum_nonneg hxR k) (by linarith)).trans (hqR.trans hpx)
      have hlt_a : ∀ k : ℕ, 1 ≤ k → k ≤ (rows i).a →
          localNorm (rows i).p k ≤ localNorm (rows i).p (rows i).a := by
        intro k hk1 hka
        have hrec : ∀ d : ℕ, k + d ≤ (rows i).a → localNorm (rows i).p k ≤ localNorm (rows i).p (k + d) := by
          intro d
          induction d with
          | zero => intro _; exact le_rfl
          | succ d ih =>
            intro hd
            exact (ih (by omega)).trans (hstep_lt (k + d) (by omega) (by omega))
        simpa [Nat.add_sub_cancel' hka] using hrec ((rows i).a - k) (by omega)
      exact hlt_a e (by omega) (by omega)

/-! ### Primes p >= 47 have localNorm p a <= 1 -/

private lemma localNorm_47_le_one (a : ℕ) : localNorm 47 a ≤ 1 := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [localNorm_zero]
  have hp47 : Nat.Prime 47 := by decide
  have hxl : ((729 / 5000 : ℚ) : ℝ) ≤ (47 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    le_rpow_neg_half_of_sq (by decide) (by norm_num) (by norm_num)
  have hxh : (47 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((1459 / 10000 : ℚ) : ℝ) :=
    rpow_neg_half_le_of_sq (by decide) (by norm_num) (by norm_num)
  have hrl : ((587 / 500 : ℚ) : ℝ) ≤ (47 : ℝ) ^ (1 / 24 : ℝ) :=
    le_rpow_inv24_of_pow (by norm_num) (by norm_num)
  have hdec : ((47 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 + 1) ≤
      ((47 : ℝ) ^ (1 / 24 : ℝ) - 1) * geomSum ((47 : ℝ) ^ (-(1 / 2 : ℝ))) 1 := by
    have hgeom : geomSum ((47 : ℝ) ^ (-(1 / 2 : ℝ))) 1 = 1 + (47 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      unfold geomSum
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp
    rw [hgeom]
    have hsq : ((47 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ ((1459 / 10000 : ℚ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hxh 2
    have hnum : (((1459 / 10000 : ℚ) : ℝ)) ^ 2 ≤ (((587 / 500 : ℚ) : ℝ) - 1) * (1 + ((729 / 5000 : ℚ) : ℝ)) := by
      norm_num
    have hge : (((587 / 500 : ℚ) : ℝ) - 1) * (1 + ((729 / 5000 : ℚ) : ℝ)) ≤
        ((47 : ℝ) ^ (1 / 24 : ℝ) - 1) * (1 + (47 : ℝ) ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    exact hsq.trans (hnum.trans hge)
  have hle1 : localNorm 47 a ≤ localNorm 47 1 :=
    odd_localNorm_dec_tail hp47 (by decide) le_rfl hdec a (by omega)
  have h1 : localNorm 47 1 ≤ 1 := by
    have hloc : localNorm 47 1 =
        ((47 : ℝ) / ((47 : ℝ) - 1)) * (1 + (47 : ℝ) ^ (-(1 / 2 : ℝ))) / (47 : ℝ) ^ (1 / 24 : ℝ) := by
      unfold localNorm localRaw geomSum
      simp only [one_ne_zero, ↓reduceIte, show (47 : ℕ) ≠ 2 by decide,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, Nat.cast_ofNat]
    rw [hloc]
    have hrpos : (0 : ℝ) < (47 : ℝ) ^ (1 / 24 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    rw [div_le_one hrpos]
    have hnum : ((47 : ℝ) / ((47 : ℝ) - 1)) * (1 + ((1459 / 10000 : ℚ) : ℝ)) ≤ ((587 / 500 : ℚ) : ℝ) := by
      norm_num
    have hle : ((47 : ℝ) / ((47 : ℝ) - 1)) * (1 + (47 : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        ((47 : ℝ) / ((47 : ℝ) - 1)) * (1 + ((1459 / 10000 : ℚ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    exact hle.trans (hnum.trans hrl)
  exact hle1.trans h1

private lemma localNorm_large_prime_le_one {p : ℕ} (hp : 47 ≤ p) (a : ℕ) :
    localNorm p a ≤ 1 := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [localNorm_zero]
  have hp2 : p ≠ 2 := by omega
  have hpR : (47 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hquot : (p : ℝ) / ((p : ℝ) - 1) ≤ (47 : ℝ) / ((47 : ℝ) - 1) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hxle : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (47 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_le_rpow (by norm_num) hpR (by norm_num))
  have hgle : geomSum ((p : ℝ) ^ (-(1 / 2 : ℝ))) a ≤ geomSum ((47 : ℝ) ^ (-(1 / 2 : ℝ))) a :=
    geomSum_mono_x (Real.rpow_nonneg (by linarith) _) hxle a
  have hrle : ((47 : ℝ) ^ (1 / 24 : ℝ)) ^ a ≤ ((p : ℝ) ^ (1 / 24 : ℝ)) ^ a :=
    pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_le_rpow (by norm_num) hpR (by norm_num)) a
  have hle47 : localNorm p a ≤ localNorm 47 a := by
    unfold localNorm localRaw
    simp only [ha0, hp2, ↓reduceIte, show (47 : ℕ) ≠ 2 by decide]
    have hnum : ((p : ℝ) / ((p : ℝ) - 1)) * geomSum ((p : ℝ) ^ (-(1 / 2 : ℝ))) a ≤
        ((47 : ℝ) / ((47 : ℝ) - 1)) * geomSum ((47 : ℝ) ^ (-(1 / 2 : ℝ))) a :=
      mul_le_mul hquot hgle (geomSum_nonneg (Real.rpow_nonneg (by linarith) _) a) (by norm_num)
    exact div_le_div₀ (mul_nonneg (by norm_num) (geomSum_nonneg (Real.rpow_nonneg (by norm_num) _) a))
      hnum (pow_pos (Real.rpow_pos_of_pos (by norm_num) _) a) hrle
  exact hle47.trans (localNorm_47_le_one a)

/-! ### Factorization of M and global assembly -/

private def M_primes : Finset ℕ := (Finset.univ : Finset (Fin 14)).image (fun i => (rows i).p)

private lemma rows_p_inj : Function.Injective (fun i : Fin 14 => (rows i).p) := by
  decide +kernel

private noncomputable def optExp (p : ℕ) : ℕ :=
  if h : ∃ i : Fin 14, (rows i).p = p then (rows (Classical.choose h)).a else 0

private lemma optExp_row (i : Fin 14) : optExp (rows i).p = (rows i).a := by
  unfold optExp
  split_ifs with h
  · have heq : Classical.choose h = i := rows_p_inj (Classical.choose_spec h)
    rw [heq]
  · exact (h ⟨i, rfl⟩).elim

private lemma optExp_not_mem {p : ℕ} (hp : p ∉ M_primes) : optExp p = 0 := by
  unfold optExp
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact (hp (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)).elim
  · rfl

private lemma prime_mem_M_primes_or_ge_47 {p : ℕ} (hp : p.Prime) :
    p ∈ M_primes ∨ 47 ≤ p := by
  by_cases h : p < 47
  · left
    have hfin : ∀ n : Fin 47, n.val.Prime → n.val ∈ M_primes := by decide +kernel
    exact hfin ⟨p, h⟩ hp
  · right
    omega

private lemma localNorm_le_opt {p : ℕ} (hp : p.Prime) (a : ℕ) :
    localNorm p a ≤ localNorm p (optExp p) := by
  rcases prime_mem_M_primes_or_ge_47 hp with hmem | hge
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
    rw [optExp_row i]
    exact row_optimal i a
  · have hnot : p ∉ M_primes := by
      intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      have hlt : (rows i).p < 47 := row_p_lt_47 i
      omega
    rw [optExp_not_mem hnot, localNorm_zero]
    exact localNorm_large_prime_le_one hge a

private lemma M_val_eq_prod : M_val = ∏ i : Fin 14, (rows i).p ^ (rows i).a := by
  decide +kernel

private lemma M_val_pos : 0 < M_val := by decide

private lemma finsupp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℕ →₀ ℕ) (p : ℕ) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, Finsupp.add_apply, ih]

private lemma M_val_factorization (p : ℕ) : M_val.factorization p = optExp p := by
  rw [M_val_eq_prod, Nat.factorization_prod (fun i _ => pow_ne_zero _ (row_prime i).ne_zero),
    finsupp_sum_apply]
  have hterm : ∀ i : Fin 14, ((rows i).p ^ (rows i).a).factorization p =
      if (rows i).p = p then (rows i).a else 0 := by
    intro i
    rw [(row_prime i).factorization_pow]
    simp [Finsupp.single_apply]
  simp_rw [hterm]
  by_cases hmem : p ∈ M_primes
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
    rw [optExp_row i, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : (rows j).p ≠ (rows i).p := fun h => hji (rows_p_inj h)
      simp [hne]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  · rw [optExp_not_mem hmem]
    apply Finset.sum_eq_zero
    intro i _
    have hne : (rows i).p ≠ p := fun h => hmem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
    simp [hne]

private lemma M_val_primeFactors : M_val.primeFactors = M_primes := by
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero M_val_pos.ne']
  constructor
  · rintro ⟨hp, hdvd⟩
    have hpos : 0 < M_val.factorization p := hp.factorization_pos_of_dvd M_val_pos.ne' hdvd
    rw [M_val_factorization] at hpos
    by_contra hnot
    rw [optExp_not_mem hnot] at hpos
    omega
  · intro hmem
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
    refine ⟨row_prime i, ?_⟩
    rw [M_val_eq_prod]
    have ha1 : 1 ≤ (rows i).a := (row_roots_ok i).2.1
    exact dvd_trans (dvd_pow_self _ (by omega))
      (Finset.dvd_prod_of_mem (fun j : Fin 14 => (rows j).p ^ (rows j).a) (Finset.mem_univ i))

private lemma W_M_div_rpow_eq_prod :
    W M_val (1 / 2) / (M_val : ℝ) ^ (1 / 24 : ℝ) =
      ∏ i : Fin 14, localNorm (rows i).p (rows i).a := by
  rw [W_half_div_rpow_eq_prod M_val_pos, M_val_primeFactors, M_primes,
    Finset.prod_image (fun i _ j _ h => rows_p_inj h)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [M_val_factorization, optExp_row i]

private lemma prod_vlo_bound :
    (645 : ℚ) < (∏ i : Fin 14, (rows i).vlo) * (595779 / 100000 : ℚ) := by
  decide +kernel

private lemma prod_vhi_bound :
    (∏ i : Fin 14, (rows i).vhi) * (29789 / 5000 : ℚ) < (646 : ℚ) := by
  decide +kernel

private lemma B_rpow_bounds :
    ((595779 / 100000 : ℚ) : ℝ) ≤ B_val ^ (1 / 24 : ℝ) ∧
    B_val ^ (1 / 24 : ℝ) ≤ ((29789 / 5000 : ℚ) : ℝ) := by
  constructor
  · exact le_rpow_inv24_of_pow (by unfold B_val; norm_num) (by unfold B_val; norm_num)
  · exact rpow_inv24_le_of_pow (by unfold B_val; norm_num) (by norm_num) (by unfold B_val; norm_num)

private lemma K_eq_prod_mul_B :
    W M_val (1 / 2) / ((M_val : ℝ) / B_val) ^ (1 / 24 : ℝ) =
      (W M_val (1 / 2) / (M_val : ℝ) ^ (1 / 24 : ℝ)) * B_val ^ (1 / 24 : ℝ) := by
  have hM0 : (0 : ℝ) ≤ (M_val : ℝ) := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ B_val := by unfold B_val; norm_num
  rw [Real.div_rpow hM0 hB0, div_div_eq_mul_div, mul_div_right_comm]

theorem K_bounds :
    let K := W M_val (1 / 2) / ((M_val : ℝ) / B_val) ^ (1 / 24 : ℝ)
    645 < K ∧ K < 646 := by
  dsimp only
  rw [K_eq_prod_mul_B, W_M_div_rpow_eq_prod]
  obtain ⟨hBlo, hBhi⟩ := B_rpow_bounds
  have hplo : (∏ i : Fin 14, ((rows i).vlo : ℝ)) ≤ ∏ i : Fin 14, localNorm (rows i).p (rows i).a := by
    apply Finset.prod_le_prod₀
    · intro i _
      exact_mod_cast (by linarith [(row_roots_ok i).2.2.2.2.2.2.2.1] : (0 : ℚ) ≤ (rows i).vlo)
    · intro i _
      exact (row_val_bounds i).1
  have hphi : (∏ i : Fin 14, localNorm (rows i).p (rows i).a) ≤ ∏ i : Fin 14, ((rows i).vhi : ℝ) := by
    apply Finset.prod_le_prod₀
    · intro i _
      exact localNorm_nonneg (row_prime i) (rows i).a
    · intro i _
      exact (row_val_bounds i).2
  have hplo_nn : (0 : ℝ) ≤ ∏ i : Fin 14, ((rows i).vlo : ℝ) :=
    Finset.prod_nonneg fun i _ => by exact_mod_cast (by linarith [(row_roots_ok i).2.2.2.2.2.2.2.1] : (0 : ℚ) ≤ (rows i).vlo)
  have hprod_nn : (0 : ℝ) ≤ ∏ i : Fin 14, localNorm (rows i).p (rows i).a :=
    Finset.prod_nonneg fun i _ => localNorm_nonneg (row_prime i) (rows i).a
  have h645 : (645 : ℝ) < (∏ i : Fin 14, ((rows i).vlo : ℝ)) * ((595779 / 100000 : ℚ) : ℝ) := by
    have hq := prod_vlo_bound
    exact_mod_cast hq
  have h646 : (∏ i : Fin 14, ((rows i).vhi : ℝ)) * ((29789 / 5000 : ℚ) : ℝ) < (646 : ℝ) := by
    have hq := prod_vhi_bound
    exact_mod_cast hq
  constructor
  · exact h645.trans_le (mul_le_mul hplo hBlo (by norm_num) hprod_nn)
  · exact (mul_le_mul hphi hBhi (Real.rpow_nonneg (by unfold B_val; norm_num) _)
      (Finset.prod_nonneg fun i _ => by
        exact_mod_cast (by
          have h := row_roots_ok i
          linarith [h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1] : (0 : ℚ) ≤ (rows i).vhi))).trans_lt h646

theorem global_bound (N : ℕ) (hN : 0 < N) (s : ℝ) (hs : (1 / 2 : ℝ) ≤ s) :
    let K := W M_val (1 / 2) / ((M_val : ℝ) / B_val) ^ (1 / 24 : ℝ)
    W N s ≤ K * ((N : ℝ) / B_val) ^ (1 / 24 : ℝ) := by
  dsimp only
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hBpos : (0 : ℝ) < B_val := by unfold B_val; norm_num
  have hNrpos : (0 : ℝ) < (N : ℝ) ^ (1 / 24 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hBrpos : (0 : ℝ) < B_val ^ (1 / 24 : ℝ) := Real.rpow_pos_of_pos hBpos _
  have hS_sub1 : N.primeFactors ⊆ N.primeFactors ∪ M_primes := Finset.subset_union_left
  have hS_sub2 : M_primes ⊆ N.primeFactors ∪ M_primes := Finset.subset_union_right
  have hprod_eq1 :
      (∏ p ∈ N.primeFactors, localNorm p (N.factorization p)) =
        ∏ p ∈ N.primeFactors ∪ M_primes, localNorm p (N.factorization p) := by
    refine Finset.prod_subset hS_sub1 fun p _ hnot => ?_
    have hfz : N.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hnot
    rw [hfz, localNorm_zero]
  have hprod_eq2 :
      (∏ p ∈ M_primes, localNorm p (optExp p)) =
        ∏ p ∈ N.primeFactors ∪ M_primes, localNorm p (optExp p) := by
    refine Finset.prod_subset hS_sub2 fun p _ hnot => ?_
    rw [optExp_not_mem hnot, localNorm_zero]
  have hprod_le :
      (∏ p ∈ N.primeFactors ∪ M_primes, localNorm p (N.factorization p)) ≤
        ∏ p ∈ N.primeFactors ∪ M_primes, localNorm p (optExp p) := by
    apply Finset.prod_le_prod₀
    · intro p hp
      rcases Finset.mem_union.mp hp with hpN | hpM
      · exact localNorm_nonneg (Nat.prime_of_mem_primeFactors hpN) _
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpM
        exact localNorm_nonneg (row_prime i) _
    · intro p hp
      rcases Finset.mem_union.mp hp with hpN | hpM
      · exact localNorm_le_opt (Nat.prime_of_mem_primeFactors hpN) _
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpM
        exact localNorm_le_opt (row_prime i) _
  have hratio : W N (1 / 2) / (N : ℝ) ^ (1 / 24 : ℝ) ≤ W M_val (1 / 2) / (M_val : ℝ) ^ (1 / 24 : ℝ) := by
    rw [W_half_div_rpow_eq_prod hN, W_half_div_rpow_eq_prod M_val_pos,
      M_val_primeFactors, hprod_eq1]
    have hMprod : (∏ p ∈ M_primes, localNorm p (M_val.factorization p)) =
        ∏ p ∈ M_primes, localNorm p (optExp p) :=
      Finset.prod_congr rfl fun p _ => by rw [M_val_factorization]
    rw [hMprod, hprod_eq2]
    exact hprod_le
  have hrhs :
      (W M_val (1 / 2) / ((M_val : ℝ) / B_val) ^ (1 / 24 : ℝ)) * ((N : ℝ) / B_val) ^ (1 / 24 : ℝ) =
        (W M_val (1 / 2) / (M_val : ℝ) ^ (1 / 24 : ℝ)) * (N : ℝ) ^ (1 / 24 : ℝ) := by
    rw [K_eq_prod_mul_B, Real.div_rpow hNpos.le hBpos.le]
    field_simp [hBrpos.ne']
  rw [hrhs]
  exact (W_le_W_half hN hs).trans ((div_le_iff₀ hNrpos).mp hratio)

end PrimitiveConductorMax

theorem Conjectures.Goldbach.AlpogeRoutePrimitiveConductorWeightedMaximum : (by
  classical
  exact
    let B : ℝ := 4000000000000000000
    let M : ℕ := 1582490810678806828800
    let W := fun (N : ℕ) (s : ℝ) => (N : ℝ) / (N.totient : ℝ) *
      ∑ q ∈ N.divisors.filter (fun q => Nat.mod q 4 ≠ 2), ((q : ℝ) / (N : ℝ)) ^ s
    let K := W M (1/2) / ((M : ℝ)/B)^(1/24 : ℝ)
    (645 < K ∧ K < 646) ∧
      ∀ (N : ℕ), 0 < N → ∀ s : ℝ, 1/2 ≤ s → W N s ≤ K*((N : ℝ)/B)^(1/24 : ℝ)) := by
  have hW : ∀ (N : ℕ) (s : ℝ) [DecidablePred (fun q => Nat.mod q 4 ≠ 2)],
      ((N : ℝ) / (N.totient : ℝ) *
        ∑ q ∈ N.divisors.filter (fun q => Nat.mod q 4 ≠ 2), ((q : ℝ) / (N : ℝ)) ^ s) =
        PrimitiveConductorMax.W N s := by
    intro N s _
    unfold PrimitiveConductorMax.W
    congr 1
    apply Finset.sum_congr
    · ext q
      simp
    · intro _ _; rfl
  refine ⟨?_, ?_⟩
  · simpa only [hW, PrimitiveConductorMax.M_val, PrimitiveConductorMax.B_val] using
      PrimitiveConductorMax.K_bounds
  · intro N hN s hs
    simpa only [hW, PrimitiveConductorMax.M_val, PrimitiveConductorMax.B_val] using
      PrimitiveConductorMax.global_bound N hN s hs

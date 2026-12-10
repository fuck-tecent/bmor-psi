import Conjectures.Goldbach.R32JohnstonThomas.RichertWeight

open Finset BigOperators

namespace R32JT

/-!
Numerical parameter verification and final assembly for `L-goldbach-r32-johnston-thomas`:
for every `k >= 2`, there exists `N` such that every `n >= N` is of the form `n = p^k + m`
with `p` prime and `Omega(m) <= 6 * k`.
-/

/-! ### Elementary Taylor bounds for `exp`, `log`, `sLo`, `sHi` -/

lemma exp_ge_taylor3 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma exp_ge_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_le_of_le_taylor4_pow4 {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    (h : b / a ≤ (1 + r / 4 + (r / 4) ^ 2 / 2 + (r / 4) ^ 3 / 6 + (r / 4) ^ 4 / 24) ^ (4 : ℕ)) :
    Real.log (b / a) ≤ r := by
  have h1 := exp_ge_taylor4 (by linarith : 0 ≤ r / 4)
  have hpow := pow_le_pow_left₀ (by positivity) h1 4
  rw [← Real.exp_nat_mul] at hpow
  have h4 : ((4 : ℕ) : ℝ) * (r / 4) = r := by push_cast; ring
  rw [h4] at hpow
  exact (Real.log_le_iff_le_exp (div_pos hb ha)).mpr (h.trans hpow)

lemma exp_neg_div_one_sub_eq {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) / (1 - Real.exp (-x)) = (Real.exp x - 1)⁻¹ := by
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hgt1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hlt1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [Real.exp_neg] at hlt1 ⊢
  field_simp [hpos.ne', (by linarith : Real.exp x - 1 ≠ 0), (by linarith : 1 - (Real.exp x)⁻¹ ≠ 0)]

lemma sLo_le_taylor3 {d : ℝ} (hd : 0 < d) :
    sLo d ≤ 3 + 2 / ((4199 / 10000 : ℝ) / d + ((4199 / 10000 : ℝ) / d) ^ 2 / 2 +
      ((4199 / 10000 : ℝ) / d) ^ 3 / 6) := by
  unfold sLo gammaLo
  set x : ℝ := (4199 / 10000 : ℝ) / d
  have hx : 0 < x := by dsimp only [x]; positivity
  have hneg : -(4199 / 10000 : ℝ) / d = -x := by dsimp only [x]; ring
  rw [hneg, mul_div_assoc, exp_neg_div_one_sub_eq hx]
  have h3 : x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x - 1 := by linarith [exp_ge_taylor3 hx.le]
  have hinv : (Real.exp x - 1)⁻¹ ≤ (x + x ^ 2 / 2 + x ^ 3 / 6)⁻¹ :=
    inv_anti₀ (by positivity) h3
  rw [div_eq_mul_inv]
  linarith

lemma sHi_le_taylor3 {d : ℝ} (hd : 0 < d) :
    sHi d ≤ 2 + 2 / ((4499 / 10000 : ℝ) / d + ((4499 / 10000 : ℝ) / d) ^ 2 / 2 +
      ((4499 / 10000 : ℝ) / d) ^ 3 / 6) := by
  unfold sHi gammaHi
  set x : ℝ := (4499 / 10000 : ℝ) / d
  have hx : 0 < x := by dsimp only [x]; positivity
  have hneg : -(4499 / 10000 : ℝ) / d = -x := by dsimp only [x]; ring
  rw [hneg, mul_div_assoc, exp_neg_div_one_sub_eq hx]
  have h3 : x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x - 1 := by linarith [exp_ge_taylor3 hx.le]
  have hinv : (Real.exp x - 1)⁻¹ ≤ (x + x ^ 2 / 2 + x ^ 3 / 6)⁻¹ :=
    inv_anti₀ (by positivity) h3
  rw [div_eq_mul_inv]
  linarith

lemma sLo_le_linear {d : ℝ} (hd : 0 < d) :
    sLo d ≤ 3 + (20000 / 4199 : ℝ) * d := by
  unfold sLo gammaLo
  set x : ℝ := (4199 / 10000 : ℝ) / d
  have hx : 0 < x := by dsimp only [x]; positivity
  have hneg : -(4199 / 10000 : ℝ) / d = -x := by dsimp only [x]; ring
  rw [hneg, mul_div_assoc, exp_neg_div_one_sub_eq hx]
  have h1 : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have hinv : (Real.exp x - 1)⁻¹ ≤ x⁻¹ := inv_anti₀ hx h1
  have hxinv : 2 * x⁻¹ = (20000 / 4199 : ℝ) * d := by dsimp only [x]; field_simp [hd.ne']; ring
  linarith

lemma sHi_le_linear {d : ℝ} (hd : 0 < d) :
    sHi d ≤ 2 + (20000 / 4499 : ℝ) * d := by
  unfold sHi gammaHi
  set x : ℝ := (4499 / 10000 : ℝ) / d
  have hx : 0 < x := by dsimp only [x]; positivity
  have hneg : -(4499 / 10000 : ℝ) / d = -x := by dsimp only [x]; ring
  rw [hneg, mul_div_assoc, exp_neg_div_one_sub_eq hx]
  have h1 : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have hinv : (Real.exp x - 1)⁻¹ ≤ x⁻¹ := inv_anti₀ hx h1
  have hxinv : 2 * x⁻¹ = (20000 / 4499 : ℝ) * d := by dsimp only [x]; field_simp [hd.ne']; ring
  linarith

/-! ### Combinatorial bounds on `k.divisors.card` and `smallLoss k` -/

lemma nat_factorization_eq {n p e : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hd : p ^ e ∣ n) (hnd : ¬ p ^ (e + 1) ∣ n) : n.factorization p = e := by
  have h1 : e ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp hd
  have h2 : ¬ e + 1 ≤ n.factorization p := fun h => hnd ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

lemma smallLoss_two : smallLoss 2 = 4 := by
  unfold smallLoss
  have hset : (Finset.Icc 2 (2 + 1)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2) = {2, 3} := by decide
  rw [hset, Finset.sum_pair (by decide)]
  unfold smallPrimeExp
  have hv2 : (2 : ℕ).factorization 2 = 1 := nat_factorization_eq (by decide) (by omega) (by decide) (by decide)
  have hv3 : (2 : ℕ).factorization 3 = 0 := nat_factorization_eq (by decide) (by omega) (by decide) (by decide)
  have hev : Even (2 : ℕ) := ⟨1, rfl⟩
  simp [hev, hv2, hv3]

lemma smallLoss_four : smallLoss 4 = 6 := by
  unfold smallLoss
  have hset : (Finset.Icc 2 (4 + 1)).filter (fun q => q.Prime ∧ (q - 1) ∣ 4) = {2, 3, 5} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  unfold smallPrimeExp
  have hv2 : (4 : ℕ).factorization 2 = 2 := nat_factorization_eq (by decide) (by omega) (by decide) (by decide)
  have hv3 : (4 : ℕ).factorization 3 = 0 := nat_factorization_eq (by decide) (by omega) (by decide) (by decide)
  have hv5 : (4 : ℕ).factorization 5 = 0 := nat_factorization_eq (by decide) (by omega) (by decide) (by decide)
  have hev : Even (4 : ℕ) := ⟨2, rfl⟩
  simp [hev, hv2, hv3, hv5]

/-- General bound `smallLoss k <= k.divisors.card + Nat.log 2 k + 1` for `k >= 2`. -/
lemma smallLoss_le {k : ℕ} (hk : 2 ≤ k) :
    smallLoss k ≤ k.divisors.card + Nat.log 2 k + 1 := by
  unfold smallLoss
  set S := (Finset.Icc 2 (k + 1)).filter (fun q => q.Prime ∧ (q - 1) ∣ k)
  have hpt : ∀ q ∈ S, smallPrimeExp k q ≤ 1 + k.factorization q + (if q = 2 then 1 else 0) := by
    intro q _
    unfold smallPrimeExp
    by_cases hq2 : q = 2
    · subst hq2; split_ifs <;> omega
    · simp [hq2]
  have hsum1 := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum1
  -- 1. `S.card <= k.divisors.card` via injection `q ↦ q - 1`
  have hS_card : S.card ≤ k.divisors.card := by
    refine Finset.card_le_card_of_injOn (fun q => q - 1) ?_ ?_
    · intro q hq
      have h1 := mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨h1.2.2, by omega⟩)
    · intro q1 hq1 q2 hq2 heq
      have h1 := (mem_Icc.mp (mem_filter.mp (Finset.mem_coe.mp hq1)).1).1
      have h2 := (mem_Icc.mp (mem_filter.mp (Finset.mem_coe.mp hq2)).1).1
      dsimp only at heq
      omega
  -- 2. `∑ q ∈ S, k.factorization q <= Nat.log 2 k`
  have hfac_sum : (∑ q ∈ S, k.factorization q) ≤ Nat.log 2 k := by
    have hsub : S.filter (fun q => q ∈ k.primeFactors) ⊆ k.primeFactors := fun q hq => (mem_filter.mp hq).2
    have hrew : (∑ q ∈ S, k.factorization q) = ∑ q ∈ S.filter (fun q => q ∈ k.primeFactors), k.factorization q := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h : q ∈ k.primeFactors
      · simp [h]
      · simp only [h, ↓reduceIte]
        have hns : q ∉ k.factorization.support := by rwa [Nat.support_factorization]
        exact (Finsupp.notMem_support_iff.mp hns).symm
    have hle1 : (∑ q ∈ S, k.factorization q) ≤ ∑ q ∈ k.primeFactors, k.factorization q := by
      rw [hrew]
      exact Finset.sum_le_sum_of_subset hsub
    have hpow2 : 2 ^ (∑ q ∈ k.primeFactors, k.factorization q) ≤ k := by
      have hpow_eq : ∀ s : Finset ℕ, 2 ^ (∑ q ∈ s, k.factorization q) = ∏ q ∈ s, 2 ^ (k.factorization q) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, ih]
      rw [hpow_eq]
      have hprod : ∏ q ∈ k.primeFactors, q ^ (k.factorization q) = k := by
        have h1 := Nat.prod_factorization_pow_eq_self (by omega : k ≠ 0)
        simpa only [Finsupp.prod, Nat.support_factorization] using h1
      exact (Finset.prod_le_prod fun q hq =>
        Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hq).two_le _).trans_eq hprod
    exact hle1.trans (Nat.le_log_of_pow_le (by norm_num : 1 < 2) hpow2)
  -- 3. `∑ q ∈ S, (if q = 2 then 1 else 0) <= 1`
  have h2_sum : (∑ q ∈ S, if q = 2 then 1 else 0) ≤ 1 := by
    by_cases h2 : 2 ∈ S
    · simp [Finset.sum_ite_eq', h2]
    · simp [Finset.sum_ite_eq', h2]
  omega

/-- Elementary divisor-count bound `k.divisors.card <= 2 * Real.sqrt k` for `1 <= k`. -/
lemma card_divisors_le_two_sqrt {k : ℕ} (hk : 1 ≤ k) :
    (k.divisors.card : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
  have hpart : k.divisors = k.divisors.filter (fun d => d ≤ Nat.sqrt k) ∪
      k.divisors.filter (fun d => Nat.sqrt k < d) := by
    ext d; simp only [mem_union, mem_filter]
    rcases le_or_gt d (Nat.sqrt k) with h | h <;> simp [h, not_lt.mpr, not_le.mpr]
  have h1 : (k.divisors.filter (fun d => d ≤ Nat.sqrt k)).card ≤ Nat.sqrt k := by
    have hsub : k.divisors.filter (fun d => d ≤ Nat.sqrt k) ⊆ Finset.Icc 1 (Nat.sqrt k) := by
      intro d hd
      obtain ⟨hdv, hle⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdv, hle⟩
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have h2 : (k.divisors.filter (fun d => Nat.sqrt k < d)).card ≤ Nat.sqrt k := by
    have hinj : (k.divisors.filter (fun d => Nat.sqrt k < d)).card ≤ (Finset.Icc 1 (Nat.sqrt k)).card := by
      refine Finset.card_le_card_of_injOn (fun d => k / d) ?_ ?_
      · intro d hd
        obtain ⟨hdv, hgt⟩ := mem_filter.mp (Finset.mem_coe.mp hd)
        have hdvd : d ∣ k := Nat.dvd_of_mem_divisors hdv
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hdv
        have hq_pos : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd hk hdvd) hd_pos
        have hq_le : k / d ≤ Nat.sqrt k := by
          by_contra hlt
          push Not at hlt
          have hmul : (Nat.sqrt k + 1) * (Nat.sqrt k + 1) ≤ d * (k / d) :=
            Nat.mul_le_mul (by omega) (by omega)
          rw [Nat.mul_div_cancel' hdvd] at hmul
          have hlt2 : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
          omega
        exact Finset.mem_coe.mpr (mem_Icc.mpr ⟨hq_pos, hq_le⟩)
      · intro d1 hd1 d2 hd2 heq
        have hdvd1 : d1 ∣ k := Nat.dvd_of_mem_divisors (mem_filter.mp (Finset.mem_coe.mp hd1)).1
        have hdvd2 : d2 ∣ k := Nat.dvd_of_mem_divisors (mem_filter.mp (Finset.mem_coe.mp hd2)).1
        dsimp only at heq
        have hq1 : 0 < k / d1 := Nat.div_pos (Nat.le_of_dvd hk hdvd1) (Nat.pos_of_mem_divisors (mem_filter.mp (Finset.mem_coe.mp hd1)).1)
        have hm1 : d1 * (k / d1) = k := Nat.mul_div_cancel' hdvd1
        have hm2 : d2 * (k / d2) = k := Nat.mul_div_cancel' hdvd2
        rw [← heq] at hm2
        exact Nat.eq_of_mul_eq_mul_right hq1 (hm1.trans hm2.symm)
    exact hinj.trans (by rw [Nat.card_Icc]; omega)
  have hcard : k.divisors.card ≤ 2 * Nat.sqrt k := by
    have hu := Finset.card_union_le (k.divisors.filter (fun d => d ≤ Nat.sqrt k))
      (k.divisors.filter (fun d => Nat.sqrt k < d))
    rw [← hpart] at hu
    omega
  have hsqrtR : (Nat.sqrt k : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le k
  have hR : (k.divisors.card : ℝ) ≤ 2 * (Nat.sqrt k : ℝ) := by exact_mod_cast hcard
  linarith

/-- Elementary bound `Real.log x <= (3 / 4) * Real.sqrt x` for all `x >= 1`. -/
lemma log_le_three_fourths_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (3 / 4 : ℝ) * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 := Real.log_le_sub_one_of_pos (div_pos hs_pos he_pos)
  rw [Real.log_div hs_pos.ne' he_pos.ne', Real.log_exp] at h1
  have hlog_s : Real.log (Real.sqrt x) ≤ Real.sqrt x / Real.exp 1 := by linarith
  have hlog_x : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hx0]; ring
  have he_gt : (8 / 3 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hinv : 2 / Real.exp 1 ≤ 3 / 4 := by
    rw [div_le_div_iff₀ he_pos (by norm_num)]; linarith
  have h2 : 2 * (Real.sqrt x / Real.exp 1) = (2 / Real.exp 1) * Real.sqrt x := by ring
  have h3 := mul_le_mul_of_nonneg_right hinv hs_pos.le
  linarith

/-! ### Case 1: `k = 2` (10-piece Richert partition) -/

lemma case_k2 (hGrh : GrhProgHyp) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ p m : ℕ, p.Prime ∧ (∑ q ∈ m.primeFactors, m.factorization q) ≤ 6 * 2 ∧
        n = p ^ 2 + m := by
  let t : ℕ → ℝ := fun i =>
    match i with
    | 0 => 1 / 34
    | 1 => 205 / 1000
    | 2 => 23 / 100
    | 3 => 255 / 1000
    | 4 => 28 / 100
    | 5 => 305 / 1000
    | 6 => 33 / 100
    | 7 => 35 / 100
    | 8 => 37 / 100
    | 9 => 39 / 100
    | _ => 41 / 100
  have hd2 : (2 : ℕ).divisors.card = 2 := by decide
  have hsl2 : smallLoss 2 = 4 := smallLoss_two
  have hsLo2 : sLo (2 : ℝ) / (499 / 1000 : ℝ) < 34 := by
    have h1 := sLo_le_taylor3 (d := 2) (by norm_num)
    norm_num at h1 ⊢; linarith
  have hsHi2 : sHi (2 : ℝ) ≤ 994 / 100 := by
    have h1 := sHi_le_taylor3 (d := 2) (by norm_num)
    norm_num at h1 ⊢; linarith
  refine richert_main_reduction hGrh 2 (by omega) 34 (41 / 100) (by norm_num) (by norm_num)
    (by norm_num) 10 (by omega) t rfl rfl ?_ ?_ ?_
  · intro i hi
    interval_cases i <;> dsimp only [t] <;> norm_num
  · rw [hd2]; norm_num; exact hsLo2
  · rw [hd2, hsl2]
    norm_num only [Nat.cast_ofNat]
    -- Bound each of the 10 logs via `log_le_of_le_taylor4_pow4`
    have hl0 : Real.log ((205 / 1000 : ℝ) / (1 / 34)) ≤ 19423 / 10000 :=
      log_le_of_le_taylor4_pow4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hl1 : Real.log ((23 / 100 : ℝ) / (205 / 1000)) ≤ 1151 / 10000 :=
      log_le_of_le_taylor4_pow4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hl2 : Real.log ((255 / 1000 : ℝ) / (23 / 100)) ≤ 129 / 1250 :=
      log_le_of_le_taylor4_pow4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hl3 : Real.log ((28 / 100 : ℝ) / (255 / 1000)) ≤ 117 / 1250 :=
      log_le_of_le_taylor4_pow4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hl4 : Real.log ((305 / 1000 : ℝ) / (28 / 100)) ≤ 107 / 1250 :=
      log_le_of_le_taylor4_pow4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hl5 : Real.log ((33 / 100 : ℝ) / (305 / 1000)) ≤ 197 / 2500 :=
      log_le_of_le_taylor4_pow4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hl6 : Real.log ((35 / 100 : ℝ) / (33 / 100)) ≤ 589 / 10000 :=
      log_le_of_le_taylor4_pow4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hl7 : Real.log ((37 / 100 : ℝ) / (35 / 100)) ≤ 139 / 2500 :=
      log_le_of_le_taylor4_pow4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hl8 : Real.log ((39 / 100 : ℝ) / (37 / 100)) ≤ 527 / 10000 :=
      log_le_of_le_taylor4_pow4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hl9 : Real.log ((41 / 100 : ℝ) / (39 / 100)) ≤ 501 / 10000 :=
      log_le_of_le_taylor4_pow4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    -- Bound each term by replacing `sHi 2` with `994 / 100`
    have hv_mono : ∀ c : ℝ, 0 < c →
        (max (1 : ℝ) (sHi 2 / c)) ^ (2 : ℕ) ≤ (max (1 : ℝ) ((994 / 100 : ℝ) / c)) ^ (2 : ℕ) := by
      intro c hc
      exact pow_le_pow_left₀ (by positivity)
        (max_le_max_left 1 (div_le_div_of_nonneg_right hsHi2 hc.le)) 2
    have hterm : ∀ (c a b r : ℝ), 0 < c → 0 < a → a < b → b ≤ 41 / 100 → Real.log (b / a) ≤ r →
        (max (1 : ℝ) (sHi 2 / c)) ^ (2 : ℕ) * (2 * (Real.log (b / a) - (b - a) / (41 / 100))) ≤
          (max (1 : ℝ) ((994 / 100 : ℝ) / c)) ^ (2 : ℕ) * (2 * (r - (b - a) / (41 / 100))) := by
      intro c a b r hc ha hab hb hl
      have hnn : 0 ≤ 2 * (Real.log (b / a) - (b - a) / (41 / 100)) := by
        have hb0 : 0 < b := by linarith
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hb0 ha)
        have heq : 1 - (b / a)⁻¹ = (b - a) / b := by field_simp [ha.ne', hb0.ne']
        have h2 : (b - a) / (41 / 100) ≤ (b - a) / b := div_le_div_of_nonneg_left (by linarith) hb0 hb
        linarith
      exact mul_le_mul (hv_mono c hc) (by linarith) hnn (by positivity)
    have h0 := hterm ((499 / 1000 - 205 / 1000) * 34) (1 / 34) (205 / 1000) (19423 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl0
    have h1 := hterm ((499 / 1000 - 23 / 100) * 34) (205 / 1000) (23 / 100) (1151 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl1
    have h2 := hterm ((499 / 1000 - 255 / 1000) * 34) (23 / 100) (255 / 1000) (129 / 1250)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl2
    have h3 := hterm ((499 / 1000 - 28 / 100) * 34) (255 / 1000) (28 / 100) (117 / 1250)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl3
    have h4 := hterm ((499 / 1000 - 305 / 1000) * 34) (28 / 100) (305 / 1000) (107 / 1250)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl4
    have h5 := hterm ((499 / 1000 - 33 / 100) * 34) (305 / 1000) (33 / 100) (197 / 2500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl5
    have h6 := hterm ((499 / 1000 - 35 / 100) * 34) (33 / 100) (35 / 100) (589 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl6
    have h7 := hterm ((499 / 1000 - 37 / 100) * 34) (35 / 100) (37 / 100) (139 / 2500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl7
    have h8 := hterm ((499 / 1000 - 39 / 100) * 34) (37 / 100) (39 / 100) (527 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl8
    have h9 := hterm ((499 / 1000 - 41 / 100) * 34) (39 / 100) (41 / 100) (501 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl9
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, t]
    norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
    linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-! ### Case 2: `k = 4` (3-piece Richert partition) -/

lemma case_k4 (hGrh : GrhProgHyp) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ p m : ℕ, p.Prime ∧ (∑ q ∈ m.primeFactors, m.factorization q) ≤ 6 * 4 ∧
        n = p ^ 4 + m := by
  let t : ℕ → ℝ := fun i =>
    match i with
    | 0 => 1 / 56
    | 1 => 22 / 100
    | 2 => 31 / 100
    | _ => 39 / 100
  have hd4 : (4 : ℕ).divisors.card = 3 := by decide
  have hsl4 : smallLoss 4 = 6 := smallLoss_four
  have hsLo3 : sLo (3 : ℝ) / (499 / 1000 : ℝ) < 56 := by
    have h1 := sLo_le_taylor3 (d := 3) (by norm_num)
    norm_num at h1 ⊢; linarith
  have hsHi3 : sHi (3 : ℝ) ≤ 1437 / 100 := by
    have h1 := sHi_le_taylor3 (d := 3) (by norm_num)
    norm_num at h1 ⊢; linarith
  refine richert_main_reduction hGrh 4 (by omega) 56 (39 / 100) (by norm_num) (by norm_num)
    (by norm_num) 3 (by omega) t rfl rfl ?_ ?_ ?_
  · intro i hi
    interval_cases i <;> dsimp only [t] <;> norm_num
  · rw [hd4]; norm_num; exact hsLo3
  · rw [hd4, hsl4]
    norm_num only [Nat.cast_ofNat]
    have hl0 : Real.log ((22 / 100 : ℝ) / (1 / 56)) ≤ 1257 / 500 :=
      log_le_of_le_taylor4_pow4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hl1 : Real.log ((31 / 100 : ℝ) / (22 / 100)) ≤ 343 / 1000 :=
      log_le_of_le_taylor4_pow4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hl2 : Real.log ((39 / 100 : ℝ) / (31 / 100)) ≤ 23 / 100 :=
      log_le_of_le_taylor4_pow4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hv_mono : ∀ c : ℝ, 0 < c →
        (max (1 : ℝ) (sHi 3 / c)) ^ (3 : ℕ) ≤ (max (1 : ℝ) ((1437 / 100 : ℝ) / c)) ^ (3 : ℕ) := by
      intro c hc
      exact pow_le_pow_left₀ (by positivity)
        (max_le_max_left 1 (div_le_div_of_nonneg_right hsHi3 hc.le)) 3
    have hterm : ∀ (c a b r : ℝ), 0 < c → 0 < a → a < b → b ≤ 39 / 100 → Real.log (b / a) ≤ r →
        (max (1 : ℝ) (sHi 3 / c)) ^ (3 : ℕ) * (3 * (Real.log (b / a) - (b - a) / (39 / 100))) ≤
          (max (1 : ℝ) ((1437 / 100 : ℝ) / c)) ^ (3 : ℕ) * (3 * (r - (b - a) / (39 / 100))) := by
      intro c a b r hc ha hab hb hl
      have hnn : 0 ≤ 3 * (Real.log (b / a) - (b - a) / (39 / 100)) := by
        have hb0 : 0 < b := by linarith
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hb0 ha)
        have heq : 1 - (b / a)⁻¹ = (b - a) / b := by field_simp [ha.ne', hb0.ne']
        have h2 : (b - a) / (39 / 100) ≤ (b - a) / b := div_le_div_of_nonneg_left (by linarith) hb0 hb
        linarith
      exact mul_le_mul (hv_mono c hc) (by linarith) hnn (by positivity)
    have h0 := hterm ((499 / 1000 - 22 / 100) * 56) (1 / 56) (22 / 100) (1257 / 500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl0
    have h1 := hterm ((499 / 1000 - 31 / 100) * 56) (22 / 100) (31 / 100) (343 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl1
    have h2 := hterm ((499 / 1000 - 39 / 100) * 56) (31 / 100) (39 / 100) (23 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, t]
    norm_num at h0 h1 h2 ⊢
    linarith only [h0, h1, h2]

/-! ### Case 3 & 4: 1-piece Richert reduction for all `k >= 3, k != 4` -/

lemma one_piece_reduction (hGrh : GrhProgHyp) {k : ℕ} (hk : 2 ≤ k)
    (hmain : (smallLoss k : ℝ) +
      (1059 / 1000 : ℝ) * ((k.divisors.card : ℝ) *
        (Real.log ((35 / 100 : ℝ) * (30 * (k.divisors.card : ℝ) + 14)) -
          (1 - 1 / ((35 / 100 : ℝ) * (30 * (k.divisors.card : ℝ) + 14))))) +
      (k : ℝ) / (35 / 100 : ℝ) < (6 * k : ℝ) + 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ p m : ℕ, p.Prime ∧ (∑ q ∈ m.primeFactors, m.factorization q) ≤ 6 * k ∧
        n = p ^ k + m := by
  set dk : ℝ := (k.divisors.card : ℝ)
  have hdk2 : (2 : ℝ) ≤ dk := by
    have hsub : ({1, k} : Finset ℕ) ⊆ k.divisors := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx1 | hxk
      · rw [hx1]; exact Nat.one_mem_divisors.mpr (by omega)
      · rw [hxk]; exact Nat.mem_divisors_self k (by omega)
    have hcard : 2 ≤ k.divisors.card := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair (by omega : 1 ≠ k)] at this
    dsimp only [dk]
    exact_mod_cast hcard
  set u0 : ℝ := 30 * dk + 14
  have hu0_pos : 0 < u0 := by dsimp only [u0]; linarith
  let t : ℕ → ℝ := fun i => if i = 0 then 1 / u0 else 35 / 100
  have hu0_lo : sLo dk / (499 / 1000 : ℝ) < u0 := by
    have h1 := sLo_le_linear (d := dk) (by linarith)
    dsimp only [u0]
    rw [div_lt_iff₀ (by norm_num)]
    linarith
  have hvfac1 : max (1 : ℝ) (sHi dk / ((499 / 1000 - 35 / 100) * u0)) = 1 := by
    refine max_eq_left ?_
    rw [div_le_one (by dsimp only [u0]; linarith)]
    have h1 := sHi_le_linear (d := dk) (by linarith)
    dsimp only [u0]
    linarith
  refine richert_main_reduction hGrh k hk u0 (35 / 100) hu0_pos (by norm_num) (by norm_num)
    1 le_rfl t rfl rfl ?_ hu0_lo ?_
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    dsimp only [t]
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    rw [div_lt_iff₀ hu0_pos]
    dsimp only [u0]; linarith
  · simp only [Finset.range_one, Finset.sum_singleton, t, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    rw [hvfac1, one_pow, one_mul]
    have hdiv : (35 / 100 : ℝ) / (1 / u0) = (35 / 100 : ℝ) * u0 := by field_simp [hu0_pos.ne']
    have hsub : ((35 / 100 : ℝ) - 1 / u0) / (35 / 100 : ℝ) = 1 - 1 / ((35 / 100 : ℝ) * u0) := by
      field_simp [hu0_pos.ne']
    rw [hdiv, hsub]
    exact hmain

/-- Case 3: `k ∈ {3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14}`. -/
lemma case_small_one_piece (hGrh : GrhProgHyp) {k : ℕ} (hk3 : 3 ≤ k) (hk4 : k ≠ 4) (hk14 : k ≤ 14) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ p m : ℕ, p.Prime ∧ (∑ q ∈ m.primeFactors, m.factorization q) ≤ 6 * k ∧
        n = p ^ k + m := by
  refine one_piece_reduction hGrh (by omega) ?_
  have hsl_nat : smallLoss k ≤ k.divisors.card + Nat.log 2 k + 1 := smallLoss_le (by omega)
  have hlog2 : Real.log (259 / 10 : ℝ) ≤ 33 / 10 := by
    have heq : (259 / 10 : ℝ) = (259 / 10 : ℝ) / 1 := by norm_num
    rw [heq]
    exact log_le_of_le_taylor4_pow4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog3 : Real.log (182 / 5 : ℝ) ≤ 37 / 10 := by
    have heq : (182 / 5 : ℝ) = (182 / 5 : ℝ) / 1 := by norm_num
    rw [heq]
    exact log_le_of_le_taylor4_pow4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog4 : Real.log (469 / 10 : ℝ) ≤ 39 / 10 := by
    have heq : (469 / 10 : ℝ) = (469 / 10 : ℝ) / 1 := by norm_num
    rw [heq]
    exact log_le_of_le_taylor4_pow4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog6 : Real.log (679 / 10 : ℝ) ≤ 43 / 10 := by
    have heq : (679 / 10 : ℝ) = (679 / 10 : ℝ) / 1 := by norm_num
    rw [heq]
    exact log_le_of_le_taylor4_pow4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  interval_cases k
  · have hd : (3 : ℕ).divisors.card = 2 := by decide
    have hl : Nat.log 2 3 = 1 := by decide
    rw [hd, hl] at hsl_nat; have hsl : (smallLoss 3 : ℝ) ≤ 4 := by exact_mod_cast hsl_nat
    rw [hd]; norm_num; linarith
  · contradiction
  · have hd : (5 : ℕ).divisors.card = 2 := by decide
    have hl : Nat.log 2 5 = 2 := by decide
    rw [hd, hl] at hsl_nat; have hsl : (smallLoss 5 : ℝ) ≤ 5 := by exact_mod_cast hsl_nat
    rw [hd]; norm_num; linarith
  · have hd : (6 : ℕ).divisors.card = 4 := by decide
    have hl : Nat.log 2 6 = 2 := by decide
    rw [hd, hl] at hsl_nat; have hsl : (smallLoss 6 : ℝ) ≤ 7 := by exact_mod_cast hsl_nat
    rw [hd]; norm_num; linarith
  · have hd : (7 : ℕ).divisors.card = 2 := by decide
    have hl : Nat.log 2 7 = 2 := by decide
    rw [hd, hl] at hsl_nat; have hsl : (smallLoss 7 : ℝ) ≤ 5 := by exact_mod_cast hsl_nat
    rw [hd]; norm_num; linarith
  · have hd : (8 : ℕ).divisors.card = 4 := by decide
    have hl : Nat.log 2 8 = 3 := by decide
    rw [hd, hl] at hsl_nat; have hsl : (smallLoss 8 : ℝ) ≤ 8 := by exact_mod_cast hsl_nat
    rw [hd]; norm_num; linarith
  · have hd : (9 : ℕ).divisors.card = 3 := by decide
    have hl : Nat.log 2 9 = 3 := by decide
    rw [hd, hl] at hsl_nat; have hsl : (smallLoss 9 : ℝ) ≤ 7 := by exact_mod_cast hsl_nat
    rw [hd]; norm_num; linarith
  · have hd : (10 : ℕ).divisors.card = 4 := by decide
    have hl : Nat.log 2 10 = 3 := by decide
    rw [hd, hl] at hsl_nat; have hsl : (smallLoss 10 : ℝ) ≤ 8 := by exact_mod_cast hsl_nat
    rw [hd]; norm_num; linarith
  · have hd : (11 : ℕ).divisors.card = 2 := by decide
    have hl : Nat.log 2 11 = 3 := by decide
    rw [hd, hl] at hsl_nat; have hsl : (smallLoss 11 : ℝ) ≤ 6 := by exact_mod_cast hsl_nat
    rw [hd]; norm_num; linarith
  · have hd : (12 : ℕ).divisors.card = 6 := by decide
    have hl : Nat.log 2 12 = 3 := by decide
    rw [hd, hl] at hsl_nat; have hsl : (smallLoss 12 : ℝ) ≤ 10 := by exact_mod_cast hsl_nat
    rw [hd]; norm_num; linarith
  · have hd : (13 : ℕ).divisors.card = 2 := by decide
    have hl : Nat.log 2 13 = 3 := by decide
    rw [hd, hl] at hsl_nat; have hsl : (smallLoss 13 : ℝ) ≤ 6 := by exact_mod_cast hsl_nat
    rw [hd]; norm_num; linarith
  · have hd : (14 : ℕ).divisors.card = 4 := by decide
    have hl : Nat.log 2 14 = 3 := by decide
    rw [hd, hl] at hsl_nat; have hsl : (smallLoss 14 : ℝ) ≤ 8 := by exact_mod_cast hsl_nat
    rw [hd]; norm_num; linarith

/-- Case 4: Uniform 1-piece bound for ALL `k >= 15`. -/
lemma case_large (hGrh : GrhProgHyp) {k : ℕ} (hk15 : 15 ≤ k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ p m : ℕ, p.Prime ∧ (∑ q ∈ m.primeFactors, m.factorization q) ≤ 6 * k ∧
        n = p ^ k + m := by
  refine one_piece_reduction hGrh (by omega) ?_
  set dk : ℝ := (k.divisors.card : ℝ)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk15R : (15 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk15
  have hdk2 : (2 : ℝ) ≤ dk := by
    have hsub : ({1, k} : Finset ℕ) ⊆ k.divisors := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx1 | hxk
      · rw [hx1]; exact Nat.one_mem_divisors.mpr (by omega)
      · rw [hxk]; exact Nat.mem_divisors_self k (by omega)
    have hcard : 2 ≤ k.divisors.card := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair (by omega : 1 ≠ k)] at this
    dsimp only [dk]
    exact_mod_cast hcard
  have hdk_le : dk ≤ 2 * Real.sqrt (k : ℝ) := card_divisors_le_two_sqrt (by omega)
  have hlogk : Real.log (k : ℝ) ≤ (3 / 4 : ℝ) * Real.sqrt (k : ℝ) := log_le_three_fourths_sqrt hk1
  have hnatlog : (Nat.log 2 k : ℝ) ≤ 2 * Real.log (k : ℝ) := natLog_two_le_two_log (by omega)
  have hsl : (smallLoss k : ℝ) ≤ (7 / 2 : ℝ) * Real.sqrt (k : ℝ) + 1 := by
    have h1 : (smallLoss k : ℝ) ≤ dk + (Nat.log 2 k : ℝ) + 1 := by
      dsimp only [dk]
      exact_mod_cast smallLoss_le (k := k) (by omega)
    linarith
  -- Bound `log (0.35 * (30 * dk + 14)) <= log (26 * √k) <= 33/10 + (3/8) * √k`
  have harg_le : (35 / 100 : ℝ) * (30 * dk + 14) ≤ 26 * Real.sqrt (k : ℝ) := by
    linarith
  have hlog26 : Real.log (26 : ℝ) ≤ 33 / 10 := by
    have heq : (26 : ℝ) = (26 : ℝ) / 1 := by norm_num
    rw [heq]
    exact log_le_of_le_taylor4_pow4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog_arg : Real.log ((35 / 100 : ℝ) * (30 * dk + 14)) ≤ 33 / 10 + (3 / 8 : ℝ) * Real.sqrt (k : ℝ) := by
    have h1 := Real.log_le_log (by positivity) harg_le
    rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by linarith)).ne',
        Real.sqrt_eq_rpow, Real.log_rpow (by linarith)] at h1
    linarith
  have hinv_le : 1 / ((35 / 100 : ℝ) * (30 * dk + 14)) ≤ 1 / 25 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hbracket : Real.log ((35 / 100 : ℝ) * (30 * dk + 14)) -
      (1 - 1 / ((35 / 100 : ℝ) * (30 * dk + 14))) ≤ 117 / 50 + (3 / 8 : ℝ) * Real.sqrt (k : ℝ) := by
    linarith
  have hB_le : dk * (Real.log ((35 / 100 : ℝ) * (30 * dk + 14)) -
      (1 - 1 / ((35 / 100 : ℝ) * (30 * dk + 14)))) ≤
      (117 / 25 : ℝ) * Real.sqrt (k : ℝ) + (3 / 4 : ℝ) * (k : ℝ) := by
    have h1 : dk * (Real.log ((35 / 100 : ℝ) * (30 * dk + 14)) -
        (1 - 1 / ((35 / 100 : ℝ) * (30 * dk + 14)))) ≤
        dk * (117 / 50 + (3 / 8 : ℝ) * Real.sqrt (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hbracket (by linarith)
    have h2 : dk * (117 / 50 + (3 / 8 : ℝ) * Real.sqrt (k : ℝ)) ≤
        (2 * Real.sqrt (k : ℝ)) * (117 / 50 + (3 / 8 : ℝ) * Real.sqrt (k : ℝ)) :=
      mul_le_mul_of_nonneg_right hdk_le (by positivity)
    have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (by linarith)
    have h3 : (2 * Real.sqrt (k : ℝ)) * (117 / 50 + (3 / 8 : ℝ) * Real.sqrt (k : ℝ)) =
        (117 / 25 : ℝ) * Real.sqrt (k : ℝ) + (3 / 4 : ℝ) * (k : ℝ) := by
      have : (2 * Real.sqrt (k : ℝ)) * (117 / 50 + (3 / 8 : ℝ) * Real.sqrt (k : ℝ)) =
          (117 / 25 : ℝ) * Real.sqrt (k : ℝ) + (3 / 4 : ℝ) * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
      rw [this, hsq]
    linarith
  -- Show `(7/2 + 1059/1000 * 117/25) * √k < (6 - 1059/1000 * 3/4 - 20/7) * k` for `k >= 15`!
  have hsqrt_gt : (85 / 10 : ℝ) * Real.sqrt (k : ℝ) < (234 / 100 : ℝ) * (k : ℝ) := by
    have hs_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsq : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt (by linarith)
    have h15 : (85 / 10 : ℝ) < (234 / 100 : ℝ) * Real.sqrt (k : ℝ) := by
      have hsq_lt : (85 / 10 : ℝ) ^ 2 < ((234 / 100 : ℝ) * Real.sqrt (k : ℝ)) ^ 2 := by
        rw [mul_pow, hsq]; nlinarith
      nlinarith
    have hmul := mul_lt_mul_of_pos_right h15 hs_pos
    have hrhs : (234 / 100 : ℝ) * Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (234 / 100 : ℝ) * (k : ℝ) := by
      rw [mul_assoc, Real.mul_self_sqrt (by linarith)]
    linarith
  have hs_nn : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
  linarith

/-- Main theorem parameterized by `GrhProgHyp`, matching the exact frozen target statement. -/
theorem main_theorem (hGrh : GrhProgHyp) :
    ∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ p m : ℕ, p.Prime ∧ (∑ q ∈ m.primeFactors, m.factorization q) ≤ 6 * k ∧
        n = p ^ k + m := by
  intro k hk
  by_cases h2 : k = 2
  · subst h2; exact case_k2 hGrh
  · by_cases h4 : k = 4
    · subst h4; exact case_k4 hGrh
    · by_cases h14 : k ≤ 14
      · exact case_small_one_piece hGrh (by omega) h4 h14
      · exact case_large hGrh (by omega)

end R32JT

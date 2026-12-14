import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelPrimes

/-!
# Brun Pure Sieve Combinatorics, Chernoff Divisor Tails, and Linear Congruence Counting

Establishes the pointwise Brun pure sieve sandwich, the Chernoff tail bound on squarefree
divisors with at least `M` prime factors, linear congruence counting in `[1, N]`,
and elementary scale helper lemmas.
-/

namespace MrtTt2018

open Finset Real
open scoped ArithmeticFunction.Moebius

noncomputable section

private lemma alternating_binom_sum (r : ℕ) (hr : 1 ≤ r) :
    ∀ M : ℕ, M < r →
      ∑ j ∈ Finset.range (M + 1), (-1 : ℝ) ^ j * (r.choose j : ℝ) =
        (-1 : ℝ) ^ M * ((r - 1).choose M : ℝ) := by
  intro M
  induction M with
  | zero => intro _; simp
  | succ m ih =>
    intro hmr
    rw [Finset.sum_range_succ, ih (by omega)]
    have hpas : r.choose (m + 1) = (r - 1).choose m + (r - 1).choose (m + 1) := by
      cases r with
      | zero => omega
      | succ r' => simp [Nat.choose_succ_succ]
    rw [hpas]; push_cast; rw [pow_succ]; ring

private lemma alternating_binom_full (r : ℕ) (hr : 1 ≤ r) :
    ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (r.choose j : ℝ) = 0 := by
  have h := add_pow (-1 : ℝ) (1 : ℝ) r
  rw [show (-1 : ℝ) + 1 = 0 by ring, zero_pow (by omega : r ≠ 0)] at h
  rw [h]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma sum_powerset_card_le_alternating (T : Finset ℕ) (M : ℕ) :
    ∑ A ∈ T.powerset.filter (fun A => A.card ≤ M), (-1 : ℝ) ^ A.card =
      ∑ j ∈ Finset.range (min T.card M + 1), (-1 : ℝ) ^ j * (T.card.choose j : ℝ) := by
  have hpart : T.powerset.filter (fun A => A.card ≤ M) =
      (Finset.range (min T.card M + 1)).biUnion (fun j => T.powersetCard j) := by
    ext A; simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨hAT, hAM⟩; have := Finset.card_le_card hAT; exact ⟨A.card, by omega, hAT, rfl⟩
    · rintro ⟨j, hj, hAT, rfl⟩; exact ⟨hAT, by omega⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (min T.card M + 1) : Set ℕ)
      (fun j => T.powersetCard j) := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun A hAi hAj =>
      hij ((mem_powersetCard.mp hAi).2.symm.trans (mem_powersetCard.mp hAj).2)
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hconst : ∑ A ∈ T.powersetCard j, (-1 : ℝ) ^ A.card = ∑ _A ∈ T.powersetCard j, (-1 : ℝ) ^ j :=
    Finset.sum_congr rfl fun A hA => by rw [(mem_powersetCard.mp hA).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]

lemma brun_divisors_sum_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (M n : ℕ) :
    ∑ d ∈ (∏ p ∈ S, p).divisors.filter (fun d => d ∣ n ∧ d.primeFactors.card ≤ M), (μ d : ℝ) =
      ∑ j ∈ Finset.range (min (S.filter (fun p => p ∣ n)).card M + 1),
        (-1 : ℝ) ^ j * ((S.filter (fun p => p ∣ n)).card.choose j : ℝ) := by
  let P := ∏ p ∈ S, p
  let T := S.filter (fun p => p ∣ n)
  rw [Finset.sum_filter, sum_divisors_prod_primes hS]
  have hrew :
      ∑ A ∈ S.powerset,
        (if (∏ p ∈ A, p) ∣ n ∧ (∏ p ∈ A, p).primeFactors.card ≤ M then (μ (∏ p ∈ A, p) : ℝ) else 0) =
      ∑ A ∈ T.powerset.filter (fun A => A.card ≤ M), (-1 : ℝ) ^ A.card := by
    rw [← Finset.sum_filter]
    have hset : S.powerset.filter (fun A => (∏ p ∈ A, p) ∣ n ∧ (∏ p ∈ A, p).primeFactors.card ≤ M) =
        T.powerset.filter (fun A => A.card ≤ M) := by
      ext A; simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨hAS, hdvd, hcard⟩
        have hAp : ∀ p ∈ A, p.Prime := fun p hp => hS p (hAS hp)
        rw [card_primeFactors_prod_primes hAp] at hcard
        exact ⟨(prod_primes_dvd_iff_subset hS hAS n).mp hdvd, hcard⟩
      · rintro ⟨hAT, hcard⟩
        have hAS : A ⊆ S := hAT.trans (Finset.filter_subset _ _)
        have hAp : ∀ p ∈ A, p.Prime := fun p hp => hS p (hAS hp)
        rw [card_primeFactors_prod_primes hAp]
        exact ⟨hAS, (prod_primes_dvd_iff_subset hS hAS n).mpr hAT, hcard⟩
    rw [hset]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hAS : A ⊆ S := (mem_powerset.mp (mem_filter.mp hA).1).trans (Finset.filter_subset _ _)
    rw [moebius_prod_primes (fun p hp => hS p (hAS hp)), Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [hrew, sum_powerset_card_le_alternating T M]

lemma brun_upper_ge_ind {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (k n : ℕ) :
    (if Nat.Coprime n (∏ p ∈ S, p) then (1 : ℝ) else 0) ≤
      ∑ d ∈ (∏ p ∈ S, p).divisors.filter (fun d => d ∣ n), brunWtUpper S k d := by
  have hrew : ∑ d ∈ (∏ p ∈ S, p).divisors.filter (fun d => d ∣ n), brunWtUpper S k d =
      ∑ d ∈ (∏ p ∈ S, p).divisors.filter (fun d => d ∣ n ∧ d.primeFactors.card ≤ 2 * k), (μ d : ℝ) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdP : d ∣ ∏ p ∈ S, p := (Nat.mem_divisors.mp hd).1
    unfold brunWtUpper
    by_cases h1 : d ∣ n <;> by_cases h2 : d.primeFactors.card ≤ 2 * k <;> simp [hdP, h1, h2]
  rw [hrew, brun_divisors_sum_eq hS (2 * k) n]
  set r := (S.filter (fun p => p ∣ n)).card
  have hcop : Nat.Coprime n (∏ p ∈ S, p) ↔ r = 0 := by
    rw [coprime_prod_primes_iff hS, Finset.card_eq_zero]
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · have hc := hcop.mpr hr0; split_ifs; simp [hr0]
  · simp only [mt hcop.mp (by omega), ↓reduceIte]
    by_cases hlt : 2 * k < r
    · rw [min_eq_right hlt.le, alternating_binom_sum r hrpos (2 * k) hlt,
        (even_two_mul k).neg_one_pow, one_mul]
      exact Nat.cast_nonneg _
    · rw [min_eq_left (by omega), alternating_binom_full r hrpos]

lemma brun_lower_le_ind {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (k n : ℕ) :
    ∑ d ∈ (∏ p ∈ S, p).divisors.filter (fun d => d ∣ n), brunWtLower S k d ≤
      if Nat.Coprime n (∏ p ∈ S, p) then (1 : ℝ) else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [brunWtLower, ↓reduceIte, Finset.sum_const_zero]
    split_ifs <;> norm_num
  have hrew : ∑ d ∈ (∏ p ∈ S, p).divisors.filter (fun d => d ∣ n), brunWtLower S k d =
      ∑ d ∈ (∏ p ∈ S, p).divisors.filter (fun d => d ∣ n ∧ d.primeFactors.card ≤ 2 * k - 1), (μ d : ℝ) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdP : d ∣ ∏ p ∈ S, p := (Nat.mem_divisors.mp hd).1
    unfold brunWtLower
    by_cases h1 : d ∣ n <;> by_cases h2 : d.primeFactors.card ≤ 2 * k - 1 <;> simp [hkpos.ne', hdP, h1, h2]
  rw [hrew, brun_divisors_sum_eq hS (2 * k - 1) n]
  set r := (S.filter (fun p => p ∣ n)).card
  have hcop : Nat.Coprime n (∏ p ∈ S, p) ↔ r = 0 := by
    rw [coprime_prod_primes_iff hS, Finset.card_eq_zero]
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · have hc := hcop.mpr hr0; split_ifs; simp [hr0]
  · simp only [mt hcop.mp (by omega), ↓reduceIte]
    by_cases hlt : 2 * k - 1 < r
    · rw [min_eq_right hlt.le, alternating_binom_sum r hrpos (2 * k - 1) hlt]
      have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
      rw [hodd.neg_one_pow, neg_one_mul]
      exact neg_nonpos.mpr (Nat.cast_nonneg _)
    · rw [min_eq_left (by omega), alternating_binom_full r hrpos]

lemma brun_sandwich {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (k n : ℕ) :
    sieveTypeI S (brunWtLower S k) n ≤
      (if Nat.Coprime n (∏ p ∈ S, p) then
        (((∏ p ∈ S, p : ℕ) : ℝ) / (Nat.totient (∏ p ∈ S, p) : ℝ))
      else 0) ∧
    (if Nat.Coprime n (∏ p ∈ S, p) then
        (((∏ p ∈ S, p : ℕ) : ℝ) / (Nat.totient (∏ p ∈ S, p) : ℝ))
      else 0) ≤ sieveTypeI S (brunWtUpper S k) n := by
  have hM : 0 ≤ (((∏ p ∈ S, p : ℕ) : ℝ) / (Nat.totient (∏ p ∈ S, p) : ℝ)) := by positivity
  have hite : (if Nat.Coprime n (∏ p ∈ S, p) then
      (((∏ p ∈ S, p : ℕ) : ℝ) / (Nat.totient (∏ p ∈ S, p) : ℝ)) else 0) =
      (((∏ p ∈ S, p : ℕ) : ℝ) / (Nat.totient (∏ p ∈ S, p) : ℝ)) *
        (if Nat.Coprime n (∏ p ∈ S, p) then (1 : ℝ) else 0) := by split_ifs <;> ring
  rw [hite]
  exact ⟨mul_le_mul_of_nonneg_left (brun_lower_le_ind hS k n) hM,
    mul_le_mul_of_nonneg_left (brun_upper_ge_ind hS k n) hM⟩

lemma brunWtUpper_sub_lower_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    brunWtUpper S k d - brunWtLower S k d =
      if d ∣ (∏ p ∈ S, p) ∧ d.primeFactors.card = 2 * k then (1 : ℝ) else 0 := by
  unfold brunWtUpper brunWtLower
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ↓reduceIte]
  by_cases hdP : d ∣ (∏ p ∈ S, p)
  · by_cases hlt : d.primeFactors.card ≤ 2 * k - 1
    · have hle : d.primeFactors.card ≤ 2 * k := by omega
      have hne : d.primeFactors.card ≠ 2 * k := by omega
      simp [hdP, hlt, hle, hne]
    · by_cases heq : d.primeFactors.card = 2 * k
      · have hsq : Squarefree d := (prod_primes_squarefree hS).squarefree_of_dvd hdP
        have hd0 : d ≠ 0 := fun h => by
          subst h; exact prod_primes_ne_zero hS (zero_dvd_iff.mp hdP)
        have hmu : (μ d : ℝ) = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq,
            cardFactors_of_squarefree hd0 hsq, heq, (even_two_mul k).neg_one_pow, Int.cast_one]
        simp [hdP, heq, hmu]; omega
      · have hgt : ¬ d.primeFactors.card ≤ 2 * k := by omega
        simp [hdP, hlt, hgt, heq]
  · simp [hdP]

private lemma abs_moebius_le_one (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    rcases Nat.even_or_odd (ArithmeticFunction.cardFactors d) with he | ho
    · simp [he.neg_one_pow]
    · simp [ho.neg_one_pow]
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]

lemma abs_brunWtUpper_le_one (S : Finset ℕ) (k d : ℕ) : |brunWtUpper S k d| ≤ 1 := by
  unfold brunWtUpper; split_ifs; exact abs_moebius_le_one d; norm_num

lemma abs_brunWtLower_le_one (S : Finset ℕ) (k d : ℕ) : |brunWtLower S k d| ≤ 1 := by
  unfold brunWtLower; split_ifs; norm_num; exact abs_moebius_le_one d; norm_num

lemma dvd_prod_primes_le_pow {S : Finset ℕ} {Q d : ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≤ Q)
    (hd : d ∣ ∏ p ∈ S, p) : d ≤ Q ^ d.primeFactors.card := by
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have hsq : Squarefree d := (prod_primes_squarefree hSp).squarefree_of_dvd hd
  calc d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
    _ ≤ ∏ _p ∈ d.primeFactors, Q := Finset.prod_le_prod fun p hp =>
        (hS p ((prime_dvd_prod_primes_iff hSp (Nat.prime_of_mem_primeFactors hp)).mp
          ((Nat.dvd_of_mem_primeFactors hp).trans hd))).2
    _ = Q ^ d.primeFactors.card := by simp

lemma pow_two_mul_brunK_le {Q D : ℕ} (hQ : 2 ≤ Q) (hD : 1 ≤ D) :
    Q ^ (2 * brunK Q D) ≤ D := by
  have hlQ : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hlD : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  have hbk : (brunK Q D : ℝ) ≤ Real.log (D : ℝ) / (2 * Real.log (Q : ℝ)) := by
    unfold brunK; simp only [hQ, hD, and_self, ↓reduceIte]
    exact Nat.floor_le (div_nonneg hlD (by positivity))
  have hmul : (2 * brunK Q D : ℝ) * Real.log (Q : ℝ) ≤ Real.log (D : ℝ) := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log (Q : ℝ))).mp hbk
    linarith
  have hexp : Real.exp ((2 * brunK Q D : ℝ) * Real.log (Q : ℝ)) ≤ (D : ℝ) := by
    have := Real.exp_le_exp.mpr hmul
    rwa [Real.exp_log (by exact_mod_cast (by omega : 0 < D))] at this
  have hpow : ((Q ^ (2 * brunK Q D) : ℕ) : ℝ) = Real.exp ((2 * brunK Q D : ℝ) * Real.log (Q : ℝ)) := by
    rw [Nat.cast_pow, ← Real.exp_log (by positivity : (0 : ℝ) < (Q : ℝ) ^ (2 * brunK Q D)),
      Real.log_pow]
    push_cast; rfl
  exact_mod_cast (hpow.symm ▸ hexp)

/-- Chernoff tail bound on squarefree divisors with at least `M` prime factors. -/
lemma sum_divisors_omega_ge_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (M : ℕ) :
    ∑ d ∈ (∏ p ∈ S, p).divisors.filter (fun d => M ≤ d.primeFactors.card), ((d : ℝ)⁻¹) ≤
      Real.exp (Real.exp 1 * (∑ p ∈ S, (p : ℝ)⁻¹) - (M : ℝ)) := by
  set t : ℝ := Real.exp 1
  have ht1 : 1 ≤ t := Real.one_le_exp (by norm_num)
  have htpos : 0 < t := Real.exp_pos 1
  suffices hmul :
      t ^ M * ∑ d ∈ (∏ p ∈ S, p).divisors.filter (fun d => M ≤ d.primeFactors.card), ((d : ℝ)⁻¹) ≤
        Real.exp (t * ∑ p ∈ S, (p : ℝ)⁻¹) by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
    have htm : Real.exp (M : ℝ) = t ^ M := by rw [← Real.exp_nat_mul]; simp
    rw [htm, mul_comm]; exact hmul
  rw [Finset.mul_sum, Finset.sum_filter, sum_divisors_prod_primes hS]
  have h1 :
      ∑ A ∈ S.powerset,
        (if M ≤ (∏ p ∈ A, p).primeFactors.card then t ^ M * ((∏ p ∈ A, p : ℕ) : ℝ)⁻¹ else 0) ≤
      ∑ A ∈ S.powerset, ∏ p ∈ A, (t * (p : ℝ)⁻¹) := by
    refine Finset.sum_le_sum fun A hA => ?_
    have hAp : ∀ p ∈ A, p.Prime := fun p hp => hS p (mem_powerset.mp hA hp)
    rw [card_primeFactors_prod_primes hAp, Finset.prod_mul_distrib, Finset.prod_const]
    split_ifs with hM
    · rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht1 hM)
        (Finset.prod_nonneg fun _ _ => by positivity)
    · exact mul_nonneg (pow_nonneg htpos.le _) (Finset.prod_nonneg fun _ _ => by positivity)
  have h2 : ∑ A ∈ S.powerset, ∏ p ∈ A, (t * (p : ℝ)⁻¹) = ∏ p ∈ S, (1 + t * (p : ℝ)⁻¹) := by
    rw [Finset.prod_one_add]
  have h3 : ∏ p ∈ S, (1 + t * (p : ℝ)⁻¹) ≤ ∏ p ∈ S, Real.exp (t * (p : ℝ)⁻¹) :=
    prod_le_prod_nn (fun _ _ => by positivity) fun p _ => by
      linarith [Real.add_one_le_exp (t * (p : ℝ)⁻¹)]
  rw [← Real.exp_sum, ← Finset.mul_sum] at h3
  exact (h1.trans_eq h2).trans h3

lemma card_Icc_dvd_linear_le {d W b N : ℕ} (hd : 1 ≤ d) (hcop : Nat.Coprime W d) :
    (((Finset.Icc 1 N).filter (fun n => d ∣ W * n + b)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) + 1 := by
  have hd0 : 0 < d := by omega
  have hmod_inj : ∀ n₁ n₂ : ℕ, d ∣ W * n₁ + b → d ∣ W * n₂ + b → n₁ % d = n₂ % d := by
    intro n₁ n₂ h1 h2
    have hsub : (d : ℤ) ∣ (W : ℤ) * ((n₁ : ℤ) - (n₂ : ℤ)) := by
      have hz1 : (d : ℤ) ∣ (W : ℤ) * (n₁ : ℤ) + (b : ℤ) := by exact_mod_cast h1
      have hz2 : (d : ℤ) ∣ (W : ℤ) * (n₂ : ℤ) + (b : ℤ) := by exact_mod_cast h2
      have := dvd_sub hz1 hz2
      convert this using 1; ring
    have hcopZ : IsCoprime (d : ℤ) (W : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_natCast_natCast] using hcop.symm.gcd_eq_one)
    have hdn : (d : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ) := hcopZ.dvd_of_dvd_mul_left hsub
    exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (dvd_neg.mp (by convert hdn using 1; ring)))
  let F := (Finset.Icc 1 N).filter (fun n => d ∣ W * n + b)
  have hinj : Set.InjOn (fun n => n / d) (F : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ hdiv
    dsimp only at hdiv
    have hm := hmod_inj n₁ n₂ (mem_filter.mp (mem_coe.mp hn₁)).2 (mem_filter.mp (mem_coe.mp hn₂)).2
    have hd1 := Nat.div_add_mod n₁ d
    have hd2 := Nat.div_add_mod n₂ d
    rw [hdiv, hm] at hd1; omega
  have hmaps : F.image (fun n => n / d) ⊆ Finset.range (N / d + 1) := by
    intro q hq; rcases mem_image.mp hq with ⟨n, hn, rfl⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))
  have hcard : F.card ≤ N / d + 1 := by
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hmaps).trans (by simp)
  have hdivR : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hd0)]
    exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le N d)
  have : (F.card : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  linarith

lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h4 : (1 : ℝ) ≤ Real.log 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
  simpa [Real.exp_log (show (0 : ℝ) < 4 by norm_num)] using Real.exp_le_exp.mpr h4

lemma rpow_le_eps_mul_rpow {a b ε : ℝ} (hε : 0 < ε) (hab : a < b) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ y : ℝ, X₀ ≤ y → y ^ a ≤ ε * y ^ b := by
  have hd : 0 < b - a := by linarith
  refine ⟨max 1 ((ε⁻¹) ^ (b - a)⁻¹), le_max_left _ _, fun y hy => ?_⟩
  have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hy
  have hy0 : 0 < y := by linarith
  have hinv : ε⁻¹ ≤ y ^ (b - a) := by
    have h1 := Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hy) hd.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd.ne', Real.rpow_one] at h1
    exact h1
  have hmul : ε⁻¹ * y ^ a ≤ y ^ b := by
    calc ε⁻¹ * y ^ a ≤ y ^ (b - a) * y ^ a :=
          mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hy0.le _)
      _ = y ^ ((b - a) + a) := (Real.rpow_add hy0 _ _).symm
      _ = y ^ b := by ring_nf
  have h2 := mul_le_mul_of_nonneg_left hmul hε.le
  rwa [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at h2

lemma roughQ_ge_two {N : ℕ} (hN : 16 ≤ N) : 2 ≤ roughQ N := by
  unfold roughQ
  refine Nat.le_floor ?_
  have hlog16 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 2 ≤ (N : ℝ) := by
      have he : Real.exp 1 ≤ 4 := exp_one_le_four
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith [Real.exp_pos 1]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) h1
  have hrpow : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 10 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  exact he1.trans (Real.exp_le_exp.mpr hrpow)

lemma sieveD_ge_one {N : ℕ} (hN : 1 ≤ N) : 1 ≤ sieveD N := by
  unfold sieveD
  exact Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hN) (by norm_num))

end

end MrtTt2018

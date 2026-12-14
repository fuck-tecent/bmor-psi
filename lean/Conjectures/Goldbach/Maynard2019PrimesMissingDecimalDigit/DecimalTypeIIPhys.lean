import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalBrunSieve
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalRoughSetAP

/-!
# Physical-Space `digitSet10`, Divisor, Bucket-Reciprocal, and Brun Diagonal Helpers

Provides the shared physical-space and geometric-bucket toolkit used by
`DecimalTypeIIEngine`, `DecimalHarmanTypeII`, and `DecimalHarmanTypeI`:
1. `divisors_card_le_of_isRough_pow10`: every `z`-rough `n < 10^k` with `z ≥ (10^k)^(1/2500)`
   has `n.divisors.card ≤ 2 ^ 2500`.
2. `digitSet10_Icc_card_le` and `digitSet10_lt_pow_card_le`: exact base-10 block counts for
   short intervals and small integers.
3. `harmanWeight_small_sum_le` and `harmanWeight_tail_interval_sum_le`: direct physical-space
   bounds on `decimalHarmanWeight` over `[0, 10^(k-s))` and `[10^k - L_tail, 10^k)`.
4. `sum_inv_roughSet_Ico_le`, `sum_inv_roughSet_strip_le`, `sum_inv_roughSet_bucket_le`:
   dyadic `card_roughSet_le` reciprocal sums for ratio-`k` strips and `M`-geometric buckets.
5. `brun_diag_harmanWeight_le`: uniform physical-space upper bound for `|decimalHarmanWeight|`
   sift sums up to `D_max ≤ (10^k)^(6445/10000)`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators
open Finset

section DivisorAndRoughBounds

/-- Every positive integer `n` has at most `2 ^ n.primeFactorsList.length` divisors. -/
lemma divisors_card_le_two_pow_primeFactorsList :
    ∀ n : ℕ, 1 ≤ n → n.divisors.card ≤ 2 ^ n.primeFactorsList.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1
    by_cases h1 : n = 1
    · subst h1; simp
    · set p : ℕ := n.minFac
      have hp_prime : p.Prime := Nat.minFac_prime h1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      set m : ℕ := n / p
      have hm_eq : p * m = n := Nat.mul_div_cancel' hp_dvd
      have hm1 : 1 ≤ m := by
        have hne : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hm_eq; omega
        exact Nat.pos_of_ne_zero hne
      have hm_lt : m < n := by
        have hp2 : 2 ≤ p := hp_prime.two_le
        nlinarith
      have hsub : n.divisors ⊆ m.divisors ∪ m.divisors.image (fun d => p * d) := by
        intro d hd
        have hd_dvd : d ∣ p * m := hm_eq.symm ▸ Nat.dvd_of_mem_divisors hd
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        by_cases hpd : p ∣ d
        · rcases hpd with ⟨e, rfl⟩
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, ?_, rfl⟩)
          exact Nat.mem_divisors.mpr ⟨(mul_dvd_mul_iff_left hp_prime.ne_zero).mp hd_dvd, by omega⟩
        · have hcop : Nat.Coprime d p := (hp_prime.coprime_iff_not_dvd.mpr hpd).symm
          have hdm : d ∣ m := hcop.dvd_of_dvd_mul_left hd_dvd
          exact Finset.mem_union_left _ (Nat.mem_divisors.mpr ⟨hdm, by omega⟩)
      have hlen : n.primeFactorsList.length = m.primeFactorsList.length + 1 := by
        have hperm := Nat.perm_primeFactorsList_mul hp_prime.ne_zero (show m ≠ 0 by omega)
        rw [hm_eq] at hperm
        rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hp_prime]
        simp [Nat.add_comm]
      have hcard_le : n.divisors.card ≤ 2 * m.divisors.card := by
        calc n.divisors.card ≤ (m.divisors ∪ m.divisors.image (fun d => p * d)).card := Finset.card_le_card hsub
          _ ≤ m.divisors.card + (m.divisors.image (fun d => p * d)).card := Finset.card_union_le _ _
          _ ≤ m.divisors.card + m.divisors.card := Nat.add_le_add_left Finset.card_image_le _
          _ = 2 * m.divisors.card := by ring
      calc n.divisors.card ≤ 2 * m.divisors.card := hcard_le
        _ ≤ 2 * 2 ^ m.primeFactorsList.length := Nat.mul_le_mul_left 2 (ih m hm_lt hm1)
        _ = 2 ^ (m.primeFactorsList.length + 1) := by rw [pow_succ']
        _ = 2 ^ n.primeFactorsList.length := by rw [hlen]

/-- Every `z`-rough `n ∈ [1, 10^k)` with `z ≥ (10^k)^(1/2500)` has at most `2^2500` divisors. -/
lemma divisors_card_le_of_isRough_pow10 {k z n : ℕ} (hn1 : 1 ≤ n) (hn_lt : n < 10 ^ k)
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ)) (hr : isRough z n) :
    n.divisors.card ≤ 2 ^ 2500 := by
  have hlen : n.primeFactorsList.length ≤ 2500 := by
    have hprod_eq : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList (by omega)
    have hge : z ^ n.primeFactorsList.length ≤ n := by
      conv_rhs => rw [← hprod_eq]
      have hall : ∀ p ∈ n.primeFactorsList, z ≤ p := fun p hp =>
        hr p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
      generalize n.primeFactorsList = L at hall ⊢
      induction L with
      | nil => simp
      | cons p l ih =>
        simp only [List.length_cons, List.prod_cons, pow_succ']
        exact Nat.mul_le_mul (hall p (by simp)) (ih fun q hq => hall q (by simp [hq]))
    by_contra hgt
    have h2500 : 2500 ≤ n.primeFactorsList.length := by omega
    have hXpos : (0 : ℝ) < ((10 ^ k : ℕ) : ℝ) := by positivity
    have hX1 : (1 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := (Real.one_le_rpow hX1 (by norm_num)).trans hz
    have hpow : ((10 ^ k : ℕ) : ℝ) ≤ (z : ℝ) ^ n.primeFactorsList.length := by
      calc ((10 ^ k : ℕ) : ℝ) = (((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500)) ^ (2500 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
        _ ≤ (z : ℝ) ^ (2500 : ℕ) := pow_le_pow_left₀ (by positivity) hz 2500
        _ ≤ (z : ℝ) ^ n.primeFactorsList.length := pow_le_pow_right₀ hz1 h2500
    have hgeR : (z : ℝ) ^ n.primeFactorsList.length ≤ (n : ℝ) := by exact_mod_cast hge
    have hltR : (n : ℝ) < ((10 ^ k : ℕ) : ℝ) := by exact_mod_cast hn_lt
    linarith
  exact (divisors_card_le_two_pow_primeFactorsList n hn1).trans (Nat.pow_le_pow_right (by norm_num) hlen)

end DivisorAndRoughBounds

section DigitSetPhysicalBounds

/-- Count of `n ∈ digitSet10 a₀ k` sharing a fixed high-order quotient `n / 10^(k - t) = q`
is at most `9^(k - t)`. -/
lemma digitSet10_div_pow_card_le {a₀ k t q : ℕ} (ha₀ : a₀ < 10) (ht : t ≤ k) :
    ((digitSet10 a₀ k).filter (fun n => n / 10 ^ (k - t) = q)).card ≤ 9 ^ (k - t) := by
  set m : ℕ := k - t
  have hmaps : ∀ n ∈ (digitSet10 a₀ k).filter (fun n => n / 10 ^ m = q),
      n % 10 ^ m ∈ digitSet10 a₀ m := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hdig, _⟩
    rcases mem_digitSet10_iff.mp hdig with ⟨_, hdigits⟩
    refine mem_digitSet10_iff.mpr ⟨Nat.mod_lt n (pow_pos (by norm_num) m), fun j hj => ?_⟩
    have hpow_dvd : 10 ^ (j + 1) ∣ 10 ^ m := Nat.pow_dvd_pow 10 (by omega)
    have hmod_div : (n % 10 ^ m) / 10 ^ j % 10 = (n / 10 ^ j) % 10 := by
      have h10m : 10 ^ m = 10 ^ j * (10 * 10 ^ (m - j - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      set qm : ℕ := n / 10 ^ m
      set rm : ℕ := n % 10 ^ m
      have hdiv_mod : n = 10 ^ m * qm + rm := (Nat.div_add_mod n (10 ^ m)).symm
      have hdiv_j : n / 10 ^ j = 10 * (10 ^ (m - j - 1) * qm) + rm / 10 ^ j := by
        have hpos : 0 < 10 ^ j := pow_pos (by norm_num) j
        have hrew : n = rm + 10 ^ j * (10 * (10 ^ (m - j - 1) * qm)) := by
          rw [hdiv_mod, h10m]; ring
        rw [hrew, Nat.add_mul_div_left _ _ hpos]; omega
      rw [hdiv_j, Nat.mul_add_mod]
    rw [hmod_div]
    exact hdigits j (by omega)
  have hinj : Set.InjOn (fun n => n % 10 ^ m)
      (((digitSet10 a₀ k).filter (fun n => n / 10 ^ m = q) : Finset ℕ) : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have hq1 : n₁ / 10 ^ m = q := (Finset.mem_filter.mp hn₁).2
    have hq2 : n₂ / 10 ^ m = q := (Finset.mem_filter.mp hn₂).2
    have h1 := Nat.div_add_mod n₁ (10 ^ m)
    have h2 := Nat.div_add_mod n₂ (10 ^ m)
    dsimp only at heq
    rw [hq1] at h1; rw [hq2] at h2; omega
  calc ((digitSet10 a₀ k).filter (fun n => n / 10 ^ m = q)).card
      = (((digitSet10 a₀ k).filter (fun n => n / 10 ^ m = q)).image (fun n => n % 10 ^ m)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (digitSet10 a₀ m).card := Finset.card_le_card fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩; exact hmaps n hn
    _ = 9 ^ m := card_digitSet10 ha₀ m

/-- Count of `n ∈ digitSet10 a₀ k` in any interval `[a, b]` using blocks of size `10^(k - t)`. -/
lemma digitSet10_Icc_card_le {a₀ k t a b : ℕ} (ha₀ : a₀ < 10) (ht : t ≤ k) (hab : a ≤ b) :
    ((digitSet10 a₀ k).filter (fun n => a ≤ n ∧ n ≤ b)).card ≤
      ((b - a) / 10 ^ (k - t) + 2) * 9 ^ (k - t) := by
  set m : ℕ := k - t
  set B : ℕ := 10 ^ m
  have hBpos : 0 < B := pow_pos (by norm_num) m
  have hmaps : ∀ n ∈ (digitSet10 a₀ k).filter (fun n => a ≤ n ∧ n ≤ b),
      n / B ∈ Finset.Icc (a / B) (b / B) := fun n hn => by
    rcases (Finset.mem_filter.mp hn).2 with ⟨ha, hb⟩
    exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right ha, Nat.div_le_div_right hb⟩
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  have hsum_le : ∑ q ∈ Finset.Icc (a / B) (b / B),
        (((digitSet10 a₀ k).filter (fun n => a ≤ n ∧ n ≤ b)).filter (fun n => n / B = q)).card ≤
      ∑ _q ∈ Finset.Icc (a / B) (b / B), 9 ^ m := by
    refine Finset.sum_le_sum fun q _ => ?_
    have hsub : ((digitSet10 a₀ k).filter (fun n => a ≤ n ∧ n ≤ b)).filter (fun n => n / B = q) ⊆
        (digitSet10 a₀ k).filter (fun n => n / B = q) := fun n hn =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1, (Finset.mem_filter.mp hn).2⟩
    exact (Finset.card_le_card hsub).trans (digitSet10_div_pow_card_le ha₀ ht)
  have hq_diff : (Finset.Icc (a / B) (b / B)).card ≤ (b - a) / B + 2 := by
    rw [Nat.card_Icc]
    have h1 := Nat.div_add_mod a B
    have h2 := Nat.div_add_mod b B
    have h3 := Nat.div_add_mod (b - a) B
    have hma : a % B < B := Nat.mod_lt a hBpos
    have hmb : b % B < B := Nat.mod_lt b hBpos
    have hmd : (b - a) % B < B := Nat.mod_lt (b - a) hBpos
    have hadd_sub : a + (b - a) = b := Nat.add_sub_of_le hab
    have hmul : B * (b / B) < B * (a / B + (b - a) / B + 2) := by
      have hexp : B * (a / B + (b - a) / B + 2) = B * (a / B) + B * ((b - a) / B) + 2 * B := by ring
      omega
    have hlt : b / B < a / B + (b - a) / B + 2 := Nat.lt_of_mul_lt_mul_left hmul
    have hab_div : a / B ≤ b / B := Nat.div_le_div_right hab
    omega
  rw [hfib]
  calc _ ≤ ∑ _q ∈ Finset.Icc (a / B) (b / B), 9 ^ m := hsum_le
    _ = (Finset.Icc (a / B) (b / B)).card * 9 ^ m := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ((b - a) / B + 2) * 9 ^ m := Nat.mul_le_mul_right _ hq_diff

/-- Count of `n ∈ digitSet10 a₀ k` strictly below `10^(k - s)` is at most `9^(k - s)`. -/
lemma digitSet10_lt_pow_card_le {a₀ k s : ℕ} (ha₀ : a₀ < 10) (hs : s ≤ k) :
    ((digitSet10 a₀ k).filter (fun n => n < 10 ^ (k - s))).card ≤ 9 ^ (k - s) := by
  have hEq : (digitSet10 a₀ k).filter (fun n => n < 10 ^ (k - s)) =
      (digitSet10 a₀ k).filter (fun n => n / 10 ^ (k - s) = 0) := by
    ext n; simp only [Finset.mem_filter]
    exact and_congr_right fun _ => (Nat.div_eq_zero_iff_lt (pow_pos (by norm_num) (k - s))).symm
  rw [hEq]
  exact digitSet10_div_pow_card_le ha₀ hs

/-- Pointwise bound on `|decimalHarmanWeight a₀ k m|`. -/
lemma abs_decimalHarmanWeight_le {a₀ k : ℕ} (ha₀ : a₀ < 10) (m : ℕ) :
    |decimalHarmanWeight a₀ k m| ≤ (if m ∈ digitSet10 a₀ k then (1 : ℝ) else 0) + 2 * ((9 : ℝ) / 10) ^ k := by
  unfold decimalHarmanWeight indSet oneWeight
  have hκ : kappa10 a₀ ≤ 2 := by
    unfold kappa10
    have hc4 : ((coprimeAllowedDigits10 a₀).card : ℝ) ≤ 4 :=
      by exact_mod_cast (card_coprimeAllowedDigits10_bounds ha₀).2
    linarith
  have hκ_pos : 0 < kappa10 a₀ := kappa10_pos ha₀
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · split_ifs <;> norm_num
  · rw [mul_one, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hκ (by positivity)

/-- Direct physical-space bound on `decimalHarmanWeight` summed over `x < 10^(k - s)`. -/
lemma harmanWeight_small_sum_le {a₀ k s : ℕ} (ha₀ : a₀ < 10) (hs : s ≤ k)
    {C : ℝ} (hC : 0 ≤ C) (c : ℕ → ℝ) (hc : ∀ x < 10 ^ (k - s), |c x| ≤ C) :
    |∑ x ∈ Finset.range (10 ^ k), (if x < 10 ^ (k - s) then c x else 0) * decimalHarmanWeight a₀ k x| ≤
      C * ((9 : ℝ) ^ (k - s) + 2 * ((9 : ℝ) / 10) ^ k * ((10 ^ (k - s) : ℕ) : ℝ)) := by
  have hsub : Finset.range (10 ^ (k - s)) ⊆ Finset.range (10 ^ k) :=
    Finset.range_mono (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k s))
  have hrew : ∑ x ∈ Finset.range (10 ^ k),
        (if x < 10 ^ (k - s) then c x else 0) * decimalHarmanWeight a₀ k x =
      ∑ x ∈ Finset.range (10 ^ (k - s)), c x * decimalHarmanWeight a₀ k x := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun x hx => by simp [Finset.mem_range.mp hx]
    · intro x _ hnx
      have : ¬ x < 10 ^ (k - s) := by simpa [Finset.mem_range] using hnx
      simp [this]
  rw [hrew]
  calc |∑ x ∈ Finset.range (10 ^ (k - s)), c x * decimalHarmanWeight a₀ k x|
      ≤ ∑ x ∈ Finset.range (10 ^ (k - s)), |c x * decimalHarmanWeight a₀ k x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ Finset.range (10 ^ (k - s)),
          C * ((if x ∈ digitSet10 a₀ k then (1 : ℝ) else 0) + 2 * ((9 : ℝ) / 10) ^ k) := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [abs_mul]
        exact mul_le_mul (hc x (Finset.mem_range.mp hx)) (abs_decimalHarmanWeight_le ha₀ x)
          (abs_nonneg _) hC
    _ = C * (((((Finset.range (10 ^ (k - s))).filter (fun x => x ∈ digitSet10 a₀ k)).card : ℝ)) +
          2 * ((9 : ℝ) / 10) ^ k * ((10 ^ (k - s) : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter,
          Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
        ring
    _ ≤ C * ((9 : ℝ) ^ (k - s) + 2 * ((9 : ℝ) / 10) ^ k * ((10 ^ (k - s) : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC
        have hEq : (Finset.range (10 ^ (k - s))).filter (fun x => x ∈ digitSet10 a₀ k) =
            (digitSet10 a₀ k).filter (fun n => n < 10 ^ (k - s)) := by
          ext n; simp only [Finset.mem_filter, Finset.mem_range]; tauto
        rw [hEq]
        exact_mod_cast digitSet10_lt_pow_card_le ha₀ hs

/-- Direct physical-space bound on `decimalHarmanWeight` summed over a short tail interval
`[10^k - L_tail, 10^k)` with `L_tail ≤ 4 * 10^(k - t)`. -/
lemma harmanWeight_tail_interval_sum_le {a₀ k t L_tail : ℕ} (ha₀ : a₀ < 10) (ht : t ≤ k)
    (hL : L_tail ≤ 4 * 10 ^ (k - t)) {C : ℝ} (hC : 0 ≤ C) (c : ℕ → ℝ)
    (hc : ∀ x ∈ Finset.range (10 ^ k), 10 ^ k - L_tail ≤ x → |c x| ≤ C) :
    |∑ x ∈ Finset.range (10 ^ k), (if 10 ^ k - L_tail ≤ x then c x else 0) * decimalHarmanWeight a₀ k x| ≤
      C * (6 * (9 : ℝ) ^ (k - t) + 8 * (9 : ℝ) ^ k / (10 : ℝ) ^ t) := by
  set S := (Finset.range (10 ^ k)).filter (fun x => 10 ^ k - L_tail ≤ x)
  have hrew : ∑ x ∈ Finset.range (10 ^ k),
        (if 10 ^ k - L_tail ≤ x then c x else 0) * decimalHarmanWeight a₀ k x =
      ∑ x ∈ S, c x * decimalHarmanWeight a₀ k x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [hrew]
  have hS_card : S.card ≤ 4 * 10 ^ (k - t) := by
    have hsub : S ⊆ Finset.Ico (10 ^ k - L_tail) (10 ^ k) := fun x hx => by
      rcases Finset.mem_filter.mp hx with ⟨hxR, hxL⟩
      exact Finset.mem_Ico.mpr ⟨hxL, Finset.mem_range.mp hxR⟩
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
  have hdig_card : (S.filter (fun x => x ∈ digitSet10 a₀ k)).card ≤ 6 * 9 ^ (k - t) := by
    have hsub : S.filter (fun x => x ∈ digitSet10 a₀ k) ⊆
        (digitSet10 a₀ k).filter (fun x => 10 ^ k - L_tail ≤ x ∧ x ≤ 10 ^ k) := fun x hx => by
      rcases Finset.mem_filter.mp hx with ⟨hxS, hdig⟩
      rcases Finset.mem_filter.mp hxS with ⟨hxR, hxL⟩
      exact Finset.mem_filter.mpr ⟨hdig, hxL, (Finset.mem_range.mp hxR).le⟩
    have h1 := (Finset.card_le_card hsub).trans
      (digitSet10_Icc_card_le ha₀ ht (Nat.sub_le (10 ^ k) L_tail))
    have hdiff : 10 ^ k - (10 ^ k - L_tail) ≤ 4 * 10 ^ (k - t) := by omega
    have hdiv : (10 ^ k - (10 ^ k - L_tail)) / 10 ^ (k - t) ≤ 4 := by
      have hpos : 0 < 10 ^ (k - t) := pow_pos (by norm_num) (k - t)
      calc (10 ^ k - (10 ^ k - L_tail)) / 10 ^ (k - t)
          ≤ (4 * 10 ^ (k - t)) / 10 ^ (k - t) := Nat.div_le_div_right hdiff
        _ = 4 := Nat.mul_div_cancel 4 hpos
    exact h1.trans (Nat.mul_le_mul_right _ (by omega))
  have hpow10 : ((9 : ℝ) / 10) ^ k * ((10 ^ (k - t) : ℕ) : ℝ) = (9 : ℝ) ^ k / (10 : ℝ) ^ t := by
    have h10k : (10 : ℝ) ^ k = (10 : ℝ) ^ (k - t) * (10 : ℝ) ^ t := by
      rw [← pow_add, Nat.sub_add_cancel ht]
    rw [div_pow, Nat.cast_pow, Nat.cast_ofNat, h10k]
    field_simp [(pow_ne_zero (k - t) (by norm_num : (10 : ℝ) ≠ 0)),
      (pow_ne_zero t (by norm_num : (10 : ℝ) ≠ 0))]
  calc |∑ x ∈ S, c x * decimalHarmanWeight a₀ k x|
      ≤ ∑ x ∈ S, |c x * decimalHarmanWeight a₀ k x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ S, C * ((if x ∈ digitSet10 a₀ k then (1 : ℝ) else 0) + 2 * ((9 : ℝ) / 10) ^ k) := by
        refine Finset.sum_le_sum fun x hx => ?_
        rcases Finset.mem_filter.mp hx with ⟨hxR, hxL⟩
        rw [abs_mul]
        exact mul_le_mul (hc x hxR hxL) (abs_decimalHarmanWeight_le ha₀ x) (abs_nonneg _) hC
    _ = C * (((S.filter (fun x => x ∈ digitSet10 a₀ k)).card : ℝ) +
          2 * ((9 : ℝ) / 10) ^ k * (S.card : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        ring
    _ ≤ C * (6 * (9 : ℝ) ^ (k - t) + 8 * (9 : ℝ) ^ k / (10 : ℝ) ^ t) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (by exact_mod_cast hdig_card) ?_) hC
        calc 2 * ((9 : ℝ) / 10) ^ k * (S.card : ℝ)
            ≤ 2 * ((9 : ℝ) / 10) ^ k * ((4 * 10 ^ (k - t) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hS_card) (by positivity)
          _ = 8 * (((9 : ℝ) / 10) ^ k * ((10 ^ (k - t) : ℕ) : ℝ)) := by push_cast; ring
          _ = 8 * (9 : ℝ) ^ k / (10 : ℝ) ^ t := by rw [hpow10]; ring

end DigitSetPhysicalBounds

section RoughSetReciprocalAndBuckets

/-- Dyadic `card_roughSet_le` bound for `∑ u ∈ [A, B), isRough z u` of `1 / u`:
if `B ≤ 2^J * A`, the reciprocal sum is at most `J * (1 / A + 200002 / k)`. -/
lemma sum_inv_roughSet_Ico_le {k z A B J : ℕ} (hk : 500000 ≤ k)
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ))
    (hA : 1 ≤ A) (hBJ : B ≤ 2 ^ J * A) :
    ∑ u ∈ (Finset.Ico A B).filter (isRough z), (1 : ℝ) / (u : ℝ) ≤
      (J : ℝ) * (1 / (A : ℝ) + 200002 / (k : ℝ)) := by
  let blk : ℕ → Finset ℕ := fun i => (Finset.Ico (2 ^ i * A) (2 ^ (i + 1) * A)).filter (isRough z)
  have hcover : (Finset.Ico A B).filter (isRough z) ⊆ (Finset.range J).biUnion blk := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huI, hur⟩
    rcases Finset.mem_Ico.mp huI with ⟨hAu, huB⟩
    have hq_pos : 1 ≤ u / A := Nat.div_pos hAu (by omega)
    set i : ℕ := Nat.log 2 (u / A)
    have hi_lo : 2 ^ i ≤ u / A := Nat.pow_log_le_self 2 (by omega)
    have hi_hi : u / A < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by norm_num) (u / A)
    have hi_ltJ : i < J := by
      have hdiv_lt : u / A < 2 ^ J := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
      by_contra hge
      have hpow : 2 ^ J ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi_ltJ, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hur⟩⟩
    · exact (Nat.le_div_iff_mul_le (by omega)).mp hi_lo
    · exact (Nat.div_lt_iff_lt_mul (by omega)).mp hi_hi
  have hblk_bd : ∀ i ∈ Finset.range J, ∑ u ∈ blk i, (1 : ℝ) / (u : ℝ) ≤ 1 / (A : ℝ) + 200002 / (k : ℝ) := by
    intro i _
    have hsub : blk i ⊆ roughSet (2 ^ (i + 1) * A) z := fun u hu => by
      rcases Finset.mem_filter.mp hu with ⟨huI, hur⟩
      rcases Finset.mem_Ico.mp huI with ⟨hlo, hhi⟩
      have h1 : 1 ≤ 2 ^ i * A := Nat.mul_pos (pow_pos (by norm_num) i) (by omega)
      exact mem_roughSet.mpr ⟨by omega, hhi.le, hur⟩
    have hY_pos : (0 : ℝ) < ((2 ^ i * A : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (pow_pos (by norm_num) i) (by omega)
    have hcard : ((blk i).card : ℝ) ≤ 1 + 100001 * ((2 ^ (i + 1) * A : ℕ) : ℝ) / (k : ℝ) :=
      (by exact_mod_cast Finset.card_le_card hsub : ((blk i).card : ℝ) ≤ _).trans (card_roughSet_le hk hz)
    calc ∑ u ∈ blk i, (1 : ℝ) / (u : ℝ)
        ≤ ∑ _u ∈ blk i, (1 : ℝ) / ((2 ^ i * A : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hlo : 2 ^ i * A ≤ u := (Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1).1
          exact one_div_le_one_div_of_le hY_pos (by exact_mod_cast hlo)
      _ = ((blk i).card : ℝ) / ((2 ^ i * A : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (1 + 100001 * ((2 ^ (i + 1) * A : ℕ) : ℝ) / (k : ℝ)) / ((2 ^ i * A : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hcard hY_pos.le
      _ = 1 / ((2 ^ i * A : ℕ) : ℝ) + 200002 / (k : ℝ) := by
          have h2 : ((2 ^ (i + 1) * A : ℕ) : ℝ) = 2 * ((2 ^ i * A : ℕ) : ℝ) := by
            rw [pow_succ']; push_cast; ring
          rw [h2]
          field_simp [hY_pos.ne']
          ring
      _ ≤ 1 / (A : ℝ) + 200002 / (k : ℝ) := by
          refine add_le_add (one_div_le_one_div_of_le (by exact_mod_cast hA) ?_) le_rfl
          exact_mod_cast Nat.le_mul_of_pos_left A (pow_pos (by norm_num) i)
  have hbi : ∑ u ∈ (Finset.range J).biUnion blk, (1 : ℝ) / (u : ℝ) ≤
      ∑ i ∈ Finset.range J, ∑ u ∈ blk i, (1 : ℝ) / (u : ℝ) := by
    clear hcover hblk_bd
    induction (Finset.range J) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      have hu : ∑ u ∈ blk i ∪ s.biUnion blk, (1 : ℝ) / (u : ℝ) ≤
          (∑ u ∈ blk i, (1 : ℝ) / (u : ℝ)) + ∑ u ∈ s.biUnion blk, (1 : ℝ) / (u : ℝ) := by
        have h := Finset.sum_union_inter (s₁ := blk i) (s₂ := s.biUnion blk) (f := fun u => (1 : ℝ) / (u : ℝ))
        have hnn : 0 ≤ ∑ u ∈ blk i ∩ s.biUnion blk, (1 : ℝ) / (u : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
        linarith
      exact hu.trans (add_le_add le_rfl ih)
  calc ∑ u ∈ (Finset.Ico A B).filter (isRough z), (1 : ℝ) / (u : ℝ)
      ≤ ∑ u ∈ (Finset.range J).biUnion blk, (1 : ℝ) / (u : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
    _ ≤ ∑ i ∈ Finset.range J, ∑ u ∈ blk i, (1 : ℝ) / (u : ℝ) := hbi
    _ ≤ ∑ _i ∈ Finset.range J, (1 / (A : ℝ) + 200002 / (k : ℝ)) := Finset.sum_le_sum hblk_bd
    _ = (J : ℝ) * (1 / (A : ℝ) + 200002 / (k : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Ratio-`k` strip reciprocal sum bound: `O((log k) / k)` uniformly for `k ≤ A`. -/
lemma sum_inv_roughSet_strip_le {k z A B : ℕ} (hk : 500000 ≤ k)
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ))
    (hAk : k ≤ A) (hB : B ≤ A * (2 * k)) :
    ∑ u ∈ (Finset.Ico A B).filter (isRough z), (1 : ℝ) / (u : ℝ) ≤
      (((Nat.log 2 (2 * k) + 1 : ℕ) : ℝ)) * (200003 / (k : ℝ)) := by
  have hBJ : B ≤ 2 ^ (Nat.log 2 (2 * k) + 1) * A := by
    have h1 : 2 * k < 2 ^ (Nat.log 2 (2 * k) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (2 * k)
    nlinarith
  have h1 := sum_inv_roughSet_Ico_le hk hz (by omega) hBJ
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hinv : (1 : ℝ) / (A : ℝ) ≤ 1 / (k : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hAk)
  have hsumk : (1 : ℝ) / (k : ℝ) + 200002 / (k : ℝ) = 200003 / (k : ℝ) := by ring
  linarith

/-- Geometric bucket endpoint `⌊X^(j/M)⌋₊`. -/
noncomputable def bucketEdge (X M j : ℕ) : ℕ :=
  ⌊(X : ℝ) ^ ((j : ℝ) / (M : ℝ))⌋₊

lemma bucketEdge_mono {X M j₁ j₂ : ℕ} (hX : 1 ≤ X) (hM : 1 ≤ M) (hj : j₁ ≤ j₂) :
    bucketEdge X M j₁ ≤ bucketEdge X M j₂ := by
  unfold bucketEdge
  apply Nat.floor_mono
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX)
    (div_le_div_of_nonneg_right (by exact_mod_cast hj) (by positivity))

lemma bucketEdge_zero {X M : ℕ} : bucketEdge X M 0 = 1 := by
  unfold bucketEdge; simp

lemma bucketEdge_self {X M : ℕ} (hM : 1 ≤ M) : bucketEdge X M M = X := by
  unfold bucketEdge
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  rw [div_self hM0, Real.rpow_one, Nat.floor_natCast]

/-- Bucket reciprocal sum bound: for `A = bucketEdge (10^k) M j` and `B = bucketEdge (10^k) M (j+1)`
with `A ≥ z ≥ (10^k)^(1/2500)`, `∑_{u ∈ [A, B), isRough z u} 1/u ≤ 10^6 / M + 10^6 / k`. -/
lemma sum_inv_roughSet_bucket_le {k z M j : ℕ} (hk : 500000 ≤ k) (hM : 1 ≤ M)
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ))
    (hAz : z ≤ bucketEdge (10 ^ k) M j) :
    ∑ u ∈ (Finset.Ico (bucketEdge (10 ^ k) M j) (bucketEdge (10 ^ k) M (j + 1))).filter (isRough z),
        (1 : ℝ) / (u : ℝ) ≤
      (10 : ℝ) ^ 6 / (M : ℝ) + (10 : ℝ) ^ 6 / (k : ℝ) := by
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  set A : ℕ := bucketEdge (10 ^ k) M j
  set B : ℕ := bucketEdge (10 ^ k) M (j + 1)
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hk_le_z : (k : ℝ) ≤ (z : ℝ) := by
    have h1 : (k : ℝ) ≤ X ^ ((1 : ℝ) / 2500) := by
      have hlog : Real.log (k : ℝ) ≤ ((k : ℝ) / 2500) * Real.log 10 := by
        have hlt : Real.log (k : ℝ) ≤ (k : ℝ) / 2000 := by
          have hkR : (500000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hq := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) ^ ((1 : ℝ) / 4) by positivity)
          rw [Real.log_rpow (by linarith)] at hq
          have h4 : (k : ℝ) ^ ((1 : ℝ) / 4) * 16000 ≤ (k : ℝ) := by
            have h16 : (16000 : ℝ) ^ 4 ≤ (k : ℝ) ^ 3 := by
              have : (16000 : ℝ) ^ 4 ≤ (500000 : ℝ) ^ 3 := by norm_num
              exact this.trans (pow_le_pow_left₀ (by norm_num) hkR 3)
            have hpow : ((k : ℝ) ^ ((1 : ℝ) / 4) * 16000) ^ (4 : ℕ) ≤ (k : ℝ) ^ (4 : ℕ) := by
              rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
              have h14 : ((1 : ℝ) / 4) * (4 : ℕ) = 1 := by norm_num
              rw [h14, Real.rpow_one]
              calc (k : ℝ) * (16000 : ℝ) ^ 4 ≤ (k : ℝ) * (k : ℝ) ^ 3 :=
                    mul_le_mul_of_nonneg_left h16 (by linarith)
                _ = (k : ℝ) ^ 4 := by ring
            exact le_of_pow_le_pow_left₀ (by norm_num) (by linarith) hpow
          linarith
        have hlog10 := two_le_log_ten
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hexp := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log (by exact_mod_cast (show 0 < k by omega))] at hexp
      refine hexp.trans_eq ?_
      rw [Real.rpow_def_of_pos hXpos]
      congr 1; dsimp [X]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; ring
    exact h1.trans hz
  have hAk : k ≤ A := (by exact_mod_cast hk_le_z : k ≤ z).trans hAz
  set J : ℕ := 4 * k / M + 3
  have hBJ : B ≤ 2 ^ J * A := by
    have hA_lo : X ^ ((j : ℝ) / (M : ℝ)) / 2 ≤ (A : ℝ) := by
      have hfl := Nat.lt_floor_add_one (X ^ ((j : ℝ) / (M : ℝ)))
      have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (show 2 ≤ A by omega)
      dsimp [A, bucketEdge] at *; linarith
    have hB_hi : (B : ℝ) ≤ X ^ (((j + 1 : ℕ) : ℝ) / (M : ℝ)) := Nat.floor_le (by positivity)
    have hratio : X ^ ((1 : ℝ) / (M : ℝ)) ≤ ((2 ^ (4 * k / M + 2) : ℕ) : ℝ) := by
      have h10_16 : (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
      have h1 : X ^ ((1 : ℝ) / (M : ℝ)) = (10 : ℝ) ^ ((k : ℝ) / (M : ℝ)) := by
        dsimp [X]; rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [h1]
      calc (10 : ℝ) ^ ((k : ℝ) / (M : ℝ))
          ≤ ((2 : ℝ) ^ (4 : ℕ)) ^ ((k : ℝ) / (M : ℝ)) :=
            Real.rpow_le_rpow (by norm_num) h10_16 (by positivity)
        _ = (2 : ℝ) ^ (4 * (k : ℝ) / (M : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (((4 * k / M + 2 : ℕ) : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hdiv : 4 * k < (4 * k / M + 1) * M := by
              have := Nat.div_add_mod (4 * k) M; have := Nat.mod_lt (4 * k) (show 0 < M by omega); nlinarith
            have hdivR : 4 * (k : ℝ) < (((4 * k / M : ℕ) : ℝ) + 1) * (M : ℝ) := by exact_mod_cast hdiv
            rw [div_le_iff₀ (by exact_mod_cast hM)]
            push_cast; nlinarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM]
        _ = ((2 ^ (4 * k / M + 2) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    have hBJ_R : (B : ℝ) ≤ ((2 ^ J * A : ℕ) : ℝ) := by
      have hsplit : X ^ (((j + 1 : ℕ) : ℝ) / (M : ℝ)) = X ^ ((j : ℝ) / (M : ℝ)) * X ^ ((1 : ℝ) / (M : ℝ)) := by
        rw [← Real.rpow_add hXpos]; congr 1; push_cast; ring
      have h2J : ((2 ^ J : ℕ) : ℝ) = 2 * ((2 ^ (4 * k / M + 2) : ℕ) : ℝ) := by
        dsimp [J]; rw [pow_succ']; push_cast; ring
      rw [Nat.cast_mul, h2J]
      calc (B : ℝ) ≤ X ^ ((j : ℝ) / (M : ℝ)) * X ^ ((1 : ℝ) / (M : ℝ)) := hsplit ▸ hB_hi
        _ ≤ (2 * (A : ℝ)) * ((2 ^ (4 * k / M + 2) : ℕ) : ℝ) :=
            mul_le_mul (by linarith) hratio (by positivity) (by positivity)
        _ = 2 * ((2 ^ (4 * k / M + 2) : ℕ) : ℝ) * (A : ℝ) := by ring
    exact_mod_cast hBJ_R
  have h1 := sum_inv_roughSet_Ico_le hk hz (by omega) hBJ
  have hinv : (1 : ℝ) / (A : ℝ) ≤ 1 / (k : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hAk)
  have hJ_le : (J : ℝ) ≤ 4 * (k : ℝ) / (M : ℝ) + 3 := by
    dsimp [J]; push_cast
    have hdiv : ((4 * k / M : ℕ) : ℝ) ≤ 4 * (k : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hM)]; exact_mod_cast Nat.div_mul_le_self (4 * k) M
    linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hsumk : (1 : ℝ) / (k : ℝ) + 200002 / (k : ℝ) = 200003 / (k : ℝ) := by ring
  calc ∑ u ∈ (Finset.Ico A B).filter (isRough z), (1 : ℝ) / (u : ℝ)
      ≤ (J : ℝ) * (1 / (A : ℝ) + 200002 / (k : ℝ)) := h1
    _ ≤ (4 * (k : ℝ) / (M : ℝ) + 3) * (200003 / (k : ℝ)) :=
        mul_le_mul hJ_le (by linarith) (by positivity) (by positivity)
    _ = 800012 / (M : ℝ) + 600009 / (k : ℝ) := by field_simp [hkpos.ne']; ring
    _ ≤ (10 : ℝ) ^ 6 / (M : ℝ) + (10 : ℝ) ^ 6 / (k : ℝ) := by
        exact add_le_add (div_le_div_of_nonneg_right (by norm_num) (by positivity))
          (div_le_div_of_nonneg_right (by norm_num) (by positivity))

end RoughSetReciprocalAndBuckets

section BrunDiagonalHelper

/-- **Uniform Brun Physical-Space Upper Bound for `|decimalHarmanWeight|`** on `z`-rough sums
up to `D_max ≤ (10^k)^(6445/10000)`. Closes EVERY diagonal bucket term in Type II and Type I! -/
theorem brun_diag_harmanWeight_le {a₀ : ℕ} (ha₀ : a₀ < 10) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      ∀ (D_max z : ℕ) (C_w : ℝ) (c_d : ℕ → ℝ),
        0 ≤ C_w →
        (D_max : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((6445 : ℝ) / 10000) →
        ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) →
        (∀ d ∈ Finset.Icc 1 D_max, 0 ≤ c_d d ∧ c_d d ≤ C_w) →
        (∀ d ∈ Finset.Icc 1 D_max, c_d d ≠ 0 → isRough z d) →
        ∑ d ∈ Finset.Icc 1 D_max,
          c_d d * ∑ n ∈ siftSet (10 ^ k) d z, |decimalHarmanWeight a₀ k (d * n)| ≤
          2 * (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) * (∑ d ∈ Finset.Icc 1 D_max, c_d d / (d : ℝ)) +
            2 * C_w * (9 : ℝ) ^ k / (k : ℝ) ^ 3 := by
  obtain ⟨K_br, hK_br⟩ := brun_upper_digitSet10_sum_le ha₀
  obtain ⟨K_d, hK_d⟩ := eventually_poly_le_pow10_rpow 4 3 (show (0 : ℝ) < 1 - 6445 / 10000 by norm_num)
  refine ⟨max (max K_br K_d) 500000, le_max_right _ _, fun k hk D_max z C_w c_d hCw hD_max hz hc_bd hc_rough => ?_⟩
  have hk_br : K_br ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk_d : K_d ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk500 : 500000 ≤ k := le_trans (le_max_right _ _) hk
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hpt : ∀ d ∈ Finset.Icc 1 D_max,
      c_d d * ∑ n ∈ siftSet (10 ^ k) d z, |decimalHarmanWeight a₀ k (d * n)| ≤
      c_d d * ∑ n ∈ siftSet (10 ^ k) d z, (if d * n ∈ digitSet10 a₀ k then (1 : ℝ) else 0) +
      c_d d * (2 * ((9 : ℝ) / 10) ^ k * ((siftSet (10 ^ k) d z).card : ℝ)) := fun d hd => by
    have hcd_nn := (hc_bd d hd).1
    have hsum : ∑ n ∈ siftSet (10 ^ k) d z, |decimalHarmanWeight a₀ k (d * n)| ≤
        (∑ n ∈ siftSet (10 ^ k) d z, (if d * n ∈ digitSet10 a₀ k then (1 : ℝ) else 0)) +
        2 * ((9 : ℝ) / 10) ^ k * ((siftSet (10 ^ k) d z).card : ℝ) := by
      calc ∑ n ∈ siftSet (10 ^ k) d z, |decimalHarmanWeight a₀ k (d * n)|
          ≤ ∑ n ∈ siftSet (10 ^ k) d z,
              ((if d * n ∈ digitSet10 a₀ k then (1 : ℝ) else 0) + 2 * ((9 : ℝ) / 10) ^ k) :=
            Finset.sum_le_sum fun n _ => abs_decimalHarmanWeight_le ha₀ (d * n)
        _ = (∑ n ∈ siftSet (10 ^ k) d z, (if d * n ∈ digitSet10 a₀ k then (1 : ℝ) else 0)) +
              2 * ((9 : ℝ) / 10) ^ k * ((siftSet (10 ^ k) d z).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    have hmul := mul_le_mul_of_nonneg_left hsum hcd_nn
    rwa [mul_add] at hmul
  have h1 := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib] at h1
  have hpart1 := hK_br k hk_br D_max z C_w c_d hCw hD_max hz hc_bd hc_rough
  have h9X : ((9 : ℝ) / 10) ^ k * X = (9 : ℝ) ^ k := by
    dsimp [X]; rw [div_pow, Nat.cast_pow, Nat.cast_ofNat, div_mul_cancel₀ _ (pow_ne_zero k (by norm_num))]
  have hpart2 : ∑ d ∈ Finset.Icc 1 D_max, c_d d * (2 * ((9 : ℝ) / 10) ^ k * ((siftSet (10 ^ k) d z).card : ℝ)) ≤
      (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) * (∑ d ∈ Finset.Icc 1 D_max, c_d d / (d : ℝ)) +
        C_w * (9 : ℝ) ^ k / (k : ℝ) ^ 3 := by
    have h10k1 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
    have hper_d : ∀ d ∈ Finset.Icc 1 D_max,
        c_d d * (2 * ((9 : ℝ) / 10) ^ k * ((siftSet (10 ^ k) d z).card : ℝ)) ≤
        (200002 * ((9 : ℝ) ^ k / (k : ℝ))) * (c_d d / (d : ℝ)) + 2 * C_w * ((9 : ℝ) / 10) ^ k := fun d hd => by
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hcd_nn := (hc_bd d hd).1
      have hcd_le := (hc_bd d hd).2
      rw [siftSet_eq_roughSet h10k1 hd1]
      have hcard := card_roughSet_le hk500 hz (N := (10 ^ k - 1) / d)
      have hdiv_le : (((10 ^ k - 1) / d : ℕ) : ℝ) ≤ X / (d : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hd1)]
        have hnat : ((10 ^ k - 1) / d) * d ≤ 10 ^ k := (Nat.div_mul_le_self _ d).trans (Nat.sub_le _ 1)
        dsimp [X]; exact_mod_cast hnat
      have hcard2 : ((roughSet ((10 ^ k - 1) / d) z).card : ℝ) ≤ 1 + 100001 * (X / (d : ℝ)) / (k : ℝ) :=
        hcard.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiv_le (by norm_num)) (Nat.cast_nonneg _)))
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcard2 (show (0 : ℝ) ≤ 2 * ((9 : ℝ) / 10) ^ k by positivity)) hcd_nn
      refine hmul.trans ?_
      have hrew : c_d d * (2 * ((9 : ℝ) / 10) ^ k * (1 + 100001 * (X / (d : ℝ)) / (k : ℝ))) =
          (200002 * ((((9 : ℝ) / 10) ^ k * X) / (k : ℝ))) * (c_d d / (d : ℝ)) +
            2 * c_d d * ((9 : ℝ) / 10) ^ k := by ring
      rw [hrew, h9X]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcd_le (by norm_num)) (by positivity))
    refine (Finset.sum_le_sum hper_d).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    refine add_le_add ?_ ?_
    · refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun d hd => div_nonneg (hc_bd d hd).1 (Nat.cast_nonneg _))
      have hnn : 0 ≤ (9 : ℝ) ^ k / (k : ℝ) := by positivity
      linarith only [hnn]
    · have hD_small : 2 * (D_max : ℝ) ≤ X / (k : ℝ) ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        have hKd := hK_d k hk_d
        calc 2 * (D_max : ℝ) * (k : ℝ) ^ 3
            ≤ 4 * (k : ℝ) ^ 3 * X ^ ((6445 : ℝ) / 10000) := by
              have := mul_le_mul_of_nonneg_right hD_max (show (0 : ℝ) ≤ 2 * (k : ℝ) ^ 3 by positivity)
              have hk3 : 0 ≤ (k : ℝ) ^ 3 * X ^ ((6445 : ℝ) / 10000) := by positivity
              linarith
          _ ≤ X ^ (1 - (6445 : ℝ) / 10000) * X ^ ((6445 : ℝ) / 10000) :=
              mul_le_mul_of_nonneg_right hKd (by positivity)
          _ = X := by rw [← Real.rpow_add hXpos]; norm_num
      calc (D_max : ℝ) * (2 * C_w * ((9 : ℝ) / 10) ^ k)
          = C_w * (((9 : ℝ) / 10) ^ k * (2 * (D_max : ℝ))) := by ring
        _ ≤ C_w * (((9 : ℝ) / 10) ^ k * (X / (k : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD_small (by positivity)) hCw
        _ = C_w * ((((9 : ℝ) / 10) ^ k * X) / (k : ℝ) ^ 3) := by ring
        _ = C_w * (9 : ℝ) ^ k / (k : ℝ) ^ 3 := by rw [h9X]; ring
  have htot := h1.trans (add_le_add hpart1 hpart2)
  refine htot.trans_eq (by ring)

end BrunDiagonalHelper

end Maynard2019PrimesMissingDecimalDigit

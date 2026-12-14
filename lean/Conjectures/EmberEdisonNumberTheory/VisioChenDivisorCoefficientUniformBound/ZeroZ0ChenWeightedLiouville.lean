import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
Support module for the mathematics of Visio-Vanitas, adapted from the sieve
parity toolkit. The upstream namespaces, declarations and proofs are kept
verbatim; only comments, file level resource settings and upstream audit
commands were removed.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/ZeroZ0ChenWeightedLiouville.lean
-/

namespace SieveParity.ZeroZ0ChenWeightedLiouville

open scoped BigOperators Classical

def Omega (n : ℕ) : ℕ := n.primeFactorsList.length

def liouvilleR (n : ℕ) : ℝ := (-1 : ℝ) ^ (Omega n)

def IsRoughGe (z₀ n : ℕ) : Prop := n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → z₀ ≤ p

def chenPrimes (z₀ z₁ n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun q => z₀ ≤ q ∧ q < z₁)

def IsP3Star (z₀ z₁ n : ℕ) : Prop :=
  IsRoughGe z₀ n ∧ Omega n = 3 ∧ (chenPrimes z₀ z₁ n).card = 1 ∧
    ∀ q ∈ chenPrimes z₀ z₁ n, ¬ (q ^ 2 ∣ n)

def IsSqfulInBand (z₀ z₁ n : ℕ) : Prop :=
  IsRoughGe z₀ n ∧ ∃ q : ℕ, q.Prime ∧ z₀ ≤ q ∧ q < z₁ ∧ q ^ 2 ∣ n

private lemma liouvilleR_of_even {n : ℕ} (h : Even (Omega n)) : liouvilleR n = 1 := by
  obtain ⟨k, hk⟩ := h
  simp [liouvilleR, hk, ← two_mul, pow_mul]

private lemma liouvilleR_of_odd {n : ℕ} (h : Odd (Omega n)) : liouvilleR n = -1 := by
  obtain ⟨k, hk⟩ := h
  simp [liouvilleR, hk, pow_add, pow_mul]

private lemma omega_eq_one_imp_prime {n : ℕ} (hn : n ≠ 0) (h : Omega n = 1) : n.Prime := by
  unfold Omega at h
  match heq : n.primeFactorsList with
  | [] => simp [heq] at h
  | [p] =>
    have hp : p.Prime := ((Nat.mem_primeFactorsList hn).mp (by simp [heq])).1
    have hprod : p = n := by simpa [heq] using Nat.prod_primeFactorsList hn
    rwa [← hprod]
  | _ :: _ :: _ => simp [heq] at h

private lemma isRoughGe_div_of_dvd {z₀ n q : ℕ} (hr : IsRoughGe z₀ n) (hq : q ∣ n) :
    IsRoughGe z₀ (n / q) := by
  have hmul : q * (n / q) = n := Nat.mul_div_cancel' hq
  refine ⟨fun h0 => hr.1 (by rw [← hmul, h0, mul_zero]), fun p hp hdvd => ?_⟩
  exact hr.2 p hp (by rw [← hmul]; exact dvd_mul_of_dvd_right hdvd q)

private lemma sublist_prod_dvd : ∀ {l₁ l₂ : List ℕ}, l₁.Sublist l₂ → l₁.prod ∣ l₂.prod
  | _, _, .slnil => dvd_refl 1
  | _, _, .cons a _ => dvd_mul_of_dvd_right (sublist_prod_dvd ‹_›) a
  | _, _, .cons_cons a _ => mul_dvd_mul_left a (sublist_prod_dvd ‹_›)

private lemma list_prod_ge_pow {c : ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, c ≤ x) → c ^ l.length ≤ l.prod
  | [], _ => le_rfl
  | a :: xs, h => by
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h a (by simp)) (list_prod_ge_pow fun x hx => h x (by simp [hx]))

private lemma not_nodup_exists_sublist_pair :
    ∀ {l : List ℕ}, ¬ l.Nodup → ∃ x : ℕ, [x, x].Sublist l
  | [], h => (h List.nodup_nil).elim
  | a :: xs, h => by
    by_cases ha : a ∈ xs
    · exact ⟨a, List.Sublist.cons_cons a (List.singleton_sublist.mpr ha)⟩
    · have hxs : ¬ xs.Nodup := fun hnd => h (List.nodup_cons.mpr ⟨ha, hnd⟩)
      obtain ⟨x, hx⟩ := not_nodup_exists_sublist_pair hxs
      exact ⟨x, List.Sublist.cons a hx⟩

private lemma length_filter_split (z₁ : ℕ) :
    ∀ l : List ℕ, l.length =
      (l.filter (fun p => decide (p < z₁))).length +
      (l.filter (fun p => decide (z₁ ≤ p))).length
  | [] => rfl
  | a :: xs => by
    have ih := length_filter_split z₁ xs
    by_cases h : a < z₁
    · have hge : ¬ z₁ ≤ a := by omega
      simp [h, hge]; omega
    · have hge : z₁ ≤ a := by omega
      simp [h, hge]; omega

private lemma omega_le_chenPrimes_card_add_two {z₀ z₁ n : ℕ}
    (hz₀ : 2 ≤ z₀) (hz01 : z₀ ≤ z₁) (hn1 : 1 ≤ n) (hn_ub : n < z₁ ^ 3)
    (hr : IsRoughGe z₀ n) (hnsq : ¬ IsSqfulInBand z₀ z₁ n) :
    Omega n ≤ (chenPrimes z₀ z₁ n).card + 2 := by
  have hn0 : n ≠ 0 := hr.1
  set L : List ℕ := n.primeFactorsList
  set L_small : List ℕ := L.filter (fun p => decide (p < z₁))
  set L_large : List ℕ := L.filter (fun p => decide (z₁ ≤ p))
  have hsplit : L.length = L_small.length + L_large.length := length_filter_split z₁ L
  have hlarge_le : L_large.length ≤ 2 := by
    have hpow : z₁ ^ L_large.length ≤ L_large.prod := list_prod_ge_pow fun p hp => by
      have := (List.mem_filter.mp hp).2
      simpa using this
    have hdvd : L_large.prod ∣ n := by
      rw [← Nat.prod_primeFactorsList hn0]
      exact sublist_prod_dvd (List.filter_sublist)
    have hprod_le : L_large.prod ≤ n := Nat.le_of_dvd (by omega) hdvd
    have hlt : z₁ ^ L_large.length < z₁ ^ 3 := lt_of_le_of_lt (le_trans hpow hprod_le) hn_ub
    have hz1 : 1 < z₁ := by omega
    have hlen_lt : L_large.length < 3 := (Nat.pow_lt_pow_iff_right hz1).mp hlt
    omega
  have hnodup : L_small.Nodup := by
    by_contra hnd
    obtain ⟨q, hqsub⟩ := not_nodup_exists_sublist_pair hnd
    have hq_mem : q ∈ L_small := hqsub.subset (by simp)
    have hq_L : q ∈ L := (List.mem_filter.mp hq_mem).1
    have hq_lt : q < z₁ := by simpa using (List.mem_filter.mp hq_mem).2
    have ⟨hq_pr, hq_dvd⟩ := (Nat.mem_primeFactorsList hn0).mp hq_L
    have hq_ge : z₀ ≤ q := hr.2 q hq_pr hq_dvd
    have hsq_dvd : q ^ 2 ∣ n := by
      rw [← Nat.prod_primeFactorsList hn0]
      have hsub : [q, q].Sublist L := hqsub.trans List.filter_sublist
      simpa [pow_two] using sublist_prod_dvd hsub
    exact hnsq ⟨hr, q, hq_pr, hq_ge, hq_lt, hsq_dvd⟩
  have hsub_fin : L_small.toFinset ⊆ chenPrimes z₀ z₁ n := by
    intro q hq
    have hq_mem : q ∈ L_small := List.mem_toFinset.mp hq
    have hq_L : q ∈ L := (List.mem_filter.mp hq_mem).1
    have hq_lt : q < z₁ := by simpa using (List.mem_filter.mp hq_mem).2
    have ⟨hq_pr, hq_dvd⟩ := (Nat.mem_primeFactorsList hn0).mp hq_L
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd, hn0⟩, hr.2 q hq_pr hq_dvd, hq_lt⟩
  have hsmall_le : L_small.length ≤ (chenPrimes z₀ z₁ n).card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card hsub_fin
  change L.length ≤ (chenPrimes z₀ z₁ n).card + 2
  omega

theorem signed_lower_sieve_pointwise_parity (z₀ n : ℕ) (_hz₀ : 2 ≤ z₀) (_hn : 1 ≤ n)
    (wMinus : ℝ) (hw : wMinus ≤ if IsRoughGe z₀ n then (1 : ℝ) else 0) :
    wMinus * (1 - liouvilleR n) ≤
      2 * (if n.Prime ∧ z₀ ≤ n then (1 : ℝ) else 0) +
      2 * (if 3 ≤ Omega n ∧ Odd (Omega n) ∧ IsRoughGe z₀ n then (1 : ℝ) else 0) := by
  have hrhs_nn :
      0 ≤ 2 * (if n.Prime ∧ z₀ ≤ n then (1 : ℝ) else 0) +
          2 * (if 3 ≤ Omega n ∧ Odd (Omega n) ∧ IsRoughGe z₀ n then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  rcases Nat.even_or_odd (Omega n) with hev | hodd
  · rw [liouvilleR_of_even hev, sub_self, mul_zero]; exact hrhs_nn
  · rw [liouvilleR_of_odd hodd]
    by_cases hr : IsRoughGe z₀ n
    · simp only [hr, ↓reduceIte] at hw
      obtain ⟨k, hk⟩ := hodd
      rcases k with _ | k
      · have hOm1 : Omega n = 1 := by omega
        have hpr : n.Prime := omega_eq_one_imp_prime hr.1 hOm1
        have hge : z₀ ≤ n := hr.2 n hpr (dvd_refl n)
        simp only [hpr, hge, and_self, ↓reduceIte]
        split_ifs <;> linarith
      · have hOm3 : 3 ≤ Omega n := by omega
        have hodd' : Odd (Omega n) := ⟨k + 1, hk⟩
        simp only [hOm3, hodd', hr, and_self, ↓reduceIte]
        split_ifs <;> linarith
    · simp only [hr, ↓reduceIte] at hw
      have hle0 : wMinus * (1 - -1) ≤ 0 := by linarith
      exact le_trans hle0 hrhs_nn

theorem zero_z0_chen_weighted_pointwise_inequality (z₀ z₁ n : ℕ)
    (hz₀ : 2 ≤ z₀) (hz01 : z₀ ≤ z₁) (hn1 : 1 ≤ n) (hn_ub : n < z₁ ^ 3)
    (wMinus : ℝ) (hwMinus : wMinus ≤ if IsRoughGe z₀ n then (1 : ℝ) else 0)
    (wPlus : ℕ → ℝ)
    (hwPlus_ge : ∀ q, (if IsRoughGe z₀ (n / q) then (1 : ℝ) else 0) ≤ wPlus q)
    (hwPlus_nonneg : ∀ q, 0 ≤ wPlus q) :
    let wChen : ℝ := wMinus - (1 / 2 : ℝ) * ∑ q ∈ chenPrimes z₀ z₁ n, wPlus q
    wChen * (1 - liouvilleR n) ≤
      2 * (if n.Prime ∧ z₀ ≤ n then (1 : ℝ) else 0) +
      (if IsP3Star z₀ z₁ n then (1 : ℝ) else 0) +
      (if IsSqfulInBand z₀ z₁ n then (1 : ℝ) else 0) := by
  intro wChen
  have hrhs_nn :
      0 ≤ 2 * (if n.Prime ∧ z₀ ≤ n then (1 : ℝ) else 0) +
          (if IsP3Star z₀ z₁ n then (1 : ℝ) else 0) +
          (if IsSqfulInBand z₀ z₁ n then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  rcases Nat.even_or_odd (Omega n) with hev | hodd
  · rw [liouvilleR_of_even hev, sub_self, mul_zero]; exact hrhs_nn
  · rw [liouvilleR_of_odd hodd]
    by_cases hr : IsRoughGe z₀ n
    · simp only [hr, ↓reduceIte] at hwMinus
      have hsum_ge : ((chenPrimes z₀ z₁ n).card : ℝ) ≤ ∑ q ∈ chenPrimes z₀ z₁ n, wPlus q := by
        calc ((chenPrimes z₀ z₁ n).card : ℝ) = ∑ _q ∈ chenPrimes z₀ z₁ n, (1 : ℝ) := by simp
          _ ≤ ∑ q ∈ chenPrimes z₀ z₁ n, wPlus q := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hqdvd : q ∣ n := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).2.1
              have hrq : IsRoughGe z₀ (n / q) := isRoughGe_div_of_dvd hr hqdvd
              simpa [hrq] using hwPlus_ge q
      have hwChen_ub : wChen ≤ 1 - (1 / 2 : ℝ) * ((chenPrimes z₀ z₁ n).card : ℝ) := by
        dsimp only [wChen]; linarith
      obtain ⟨k, hk⟩ := hodd
      rcases k with _ | k
      · have hOm1 : Omega n = 1 := by omega
        have hpr : n.Prime := omega_eq_one_imp_prime hr.1 hOm1
        have hge : z₀ ≤ n := hr.2 n hpr (dvd_refl n)
        have hcard_nn : (0 : ℝ) ≤ ((chenPrimes z₀ z₁ n).card : ℝ) := Nat.cast_nonneg _
        simp only [hpr, hge, and_self, ↓reduceIte]
        split_ifs <;> linarith
      · by_cases hsq : IsSqfulInBand z₀ z₁ n
        · have ⟨_, q, hqpr, hqge, hqlt, hqsq⟩ := hsq
          have hq_mem : q ∈ chenPrimes z₀ z₁ n :=
            Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
              ⟨hqpr, dvd_trans (dvd_pow_self q (by norm_num)) hqsq, hr.1⟩, hqge, hqlt⟩
          have hcard1 : (1 : ℝ) ≤ ((chenPrimes z₀ z₁ n).card : ℝ) := by
            exact_mod_cast Finset.one_le_card.mpr ⟨q, hq_mem⟩
          simp only [hsq, ↓reduceIte]
          split_ifs <;> linarith
        · have hOm_ub := omega_le_chenPrimes_card_add_two hz₀ hz01 hn1 hn_ub hr hsq
          rcases k with _ | k
          · have hOm3 : Omega n = 3 := by omega
            by_cases hcard2 : 2 ≤ (chenPrimes z₀ z₁ n).card
            · have hc2 : (2 : ℝ) ≤ ((chenPrimes z₀ z₁ n).card : ℝ) := by exact_mod_cast hcard2
              have hle0 : wChen * (1 - -1) ≤ 0 := by linarith
              exact le_trans hle0 hrhs_nn
            · have hcard1_nat : (chenPrimes z₀ z₁ n).card = 1 := by omega
              have hP3 : IsP3Star z₀ z₁ n := by
                refine ⟨hr, hOm3, hcard1_nat, fun q hq hq2 => hsq ⟨hr, q, ?_, ?_, ?_, hq2⟩⟩
                · exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1
                · exact (Finset.mem_filter.mp hq).2.1
                · exact (Finset.mem_filter.mp hq).2.2
              have hc1 : (1 : ℝ) ≤ ((chenPrimes z₀ z₁ n).card : ℝ) := by exact_mod_cast hcard1_nat.ge
              simp only [hP3, ↓reduceIte]
              split_ifs <;> linarith
          · have hcard3 : (3 : ℝ) ≤ ((chenPrimes z₀ z₁ n).card : ℝ) := by
              exact_mod_cast (by omega : 3 ≤ (chenPrimes z₀ z₁ n).card)
            have hle0 : wChen * (1 - -1) ≤ 0 := by linarith
            exact le_trans hle0 hrhs_nn
    · simp only [hr, ↓reduceIte] at hwMinus
      have hsum_nn : 0 ≤ ∑ q ∈ chenPrimes z₀ z₁ n, wPlus q :=
        Finset.sum_nonneg fun q _ => hwPlus_nonneg q
      have hle0 : wChen * (1 - -1) ≤ 0 := by dsimp only [wChen]; linarith
      exact le_trans hle0 hrhs_nn

theorem zero_z0_chen_weighted_goldbach_sum (z₀ z₁ : ℕ) (S : Finset ℕ)
    (hz₀ : 2 ≤ z₀) (hz01 : z₀ ≤ z₁) (hS : ∀ n ∈ S, 1 ≤ n ∧ n < z₁ ^ 3)
    (wMinus : ℕ → ℝ) (hwMinus : ∀ n ∈ S, wMinus n ≤ if IsRoughGe z₀ n then (1 : ℝ) else 0)
    (wPlus : ℕ → ℕ → ℝ)
    (hwPlus_ge : ∀ n ∈ S, ∀ q, (if IsRoughGe z₀ (n / q) then (1 : ℝ) else 0) ≤ wPlus n q)
    (hwPlus_nonneg : ∀ n ∈ S, ∀ q, 0 ≤ wPlus n q) :
    let wChen : ℕ → ℝ := fun n => wMinus n - (1 / 2 : ℝ) * ∑ q ∈ chenPrimes z₀ z₁ n, wPlus n q
    (∑ n ∈ S, wChen n) - (∑ n ∈ S, wChen n * liouvilleR n) ≤
      2 * (∑ n ∈ S, if n.Prime ∧ z₀ ≤ n then (1 : ℝ) else 0) +
      (∑ n ∈ S, if IsP3Star z₀ z₁ n then (1 : ℝ) else 0) +
      (∑ n ∈ S, if IsSqfulInBand z₀ z₁ n then (1 : ℝ) else 0) := by
  intro wChen
  calc
    (∑ n ∈ S, wChen n) - (∑ n ∈ S, wChen n * liouvilleR n)
      = ∑ n ∈ S, wChen n * (1 - liouvilleR n) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun n _ => by ring
    _ ≤ ∑ n ∈ S,
          (2 * (if n.Prime ∧ z₀ ≤ n then (1 : ℝ) else 0) +
           (if IsP3Star z₀ z₁ n then (1 : ℝ) else 0) +
           (if IsSqfulInBand z₀ z₁ n then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun n hn =>
            zero_z0_chen_weighted_pointwise_inequality z₀ z₁ n hz₀ hz01 (hS n hn).1 (hS n hn).2
              (wMinus n) (hwMinus n hn) (wPlus n) (hwPlus_ge n hn) (hwPlus_nonneg n hn)
    _ = 2 * (∑ n ∈ S, if n.Prime ∧ z₀ ≤ n then (1 : ℝ) else 0) +
        (∑ n ∈ S, if IsP3Star z₀ z₁ n then (1 : ℝ) else 0) +
        (∑ n ∈ S, if IsSqfulInBand z₀ z₁ n then (1 : ℝ) else 0) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]

theorem lower_bound_sieve_L1_norm_bound (P : Prop) (wMinus : ℝ)
    (hw : wMinus ≤ if P then (1 : ℝ) else 0) :
    |wMinus| ≤ 2 * (if P then (1 : ℝ) else 0) - wMinus := by
  have hind_nn : (0 : ℝ) ≤ if P then (1 : ℝ) else 0 := by split_ifs <;> norm_num
  rcases le_or_gt 0 wMinus with hnn | hneg
  · rw [abs_of_nonneg hnn]; linarith
  · rw [abs_of_neg hneg]; linarith

theorem lower_bound_sieve_L1_norm_sum {α : Type*} (S : Finset α) (P : α → Prop)
    (wMinus : α → ℝ) (hw : ∀ x ∈ S, wMinus x ≤ if P x then (1 : ℝ) else 0) :
    ∑ x ∈ S, |wMinus x| ≤
      2 * (∑ x ∈ S, if P x then (1 : ℝ) else 0) - ∑ x ∈ S, wMinus x := by
  calc
    ∑ x ∈ S, |wMinus x|
      ≤ ∑ x ∈ S, (2 * (if P x then (1 : ℝ) else 0) - wMinus x) :=
          Finset.sum_le_sum fun x hx => lower_bound_sieve_L1_norm_bound (P x) (wMinus x) (hw x hx)
    _ = 2 * (∑ x ∈ S, if P x then (1 : ℝ) else 0) - ∑ x ∈ S, wMinus x := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]

theorem chen_large_prime_factors_card_le (d z₀ K : ℕ)
    (hd : 1 ≤ d) (hz₀ : 2 ≤ z₀) (hd_ub : d < z₀ ^ (K + 1)) :
    (d.primeFactors.filter (fun q => z₀ ≤ q)).card ≤ K := by
  set F : Finset ℕ := d.primeFactors.filter (fun q => z₀ ≤ q)
  have hprod_dvd : ∏ q ∈ F, q ∣ d := by
    refine Finset.prod_primes_dvd d ?_ ?_
    · intro q hq
      exact Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)
    · intro q hq
      exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).2.1
  have hprod_le : ∏ q ∈ F, q ≤ d := Nat.le_of_dvd (by omega) hprod_dvd
  have hpow_le : z₀ ^ F.card ≤ ∏ q ∈ F, q := by
    calc z₀ ^ F.card = ∏ _q ∈ F, z₀ := by simp
      _ ≤ ∏ q ∈ F, q := by gcongr with q hq; exact (Finset.mem_filter.mp hq).2
  have hlt : z₀ ^ F.card < z₀ ^ (K + 1) := lt_of_le_of_lt (le_trans hpow_le hprod_le) hd_ub
  have hcard_lt : F.card < K + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < z₀)).mp hlt
  omega

theorem chen_divisor_coeff_uniform_bound (d z₀ K : ℕ)
    (hd : 1 ≤ d) (hz₀ : 2 ≤ z₀) (hd_ub : d < z₀ ^ (K + 1))
    (lamMinus : ℝ) (lamPlus : ℕ → ℝ)
    (hM : |lamMinus| ≤ 1)
    (hP : ∀ q ∈ d.primeFactors.filter (fun q => z₀ ≤ q), |lamPlus q| ≤ 1) :
    let F : Finset ℕ := d.primeFactors.filter (fun q => z₀ ≤ q)
    F.card ≤ K ∧ |lamMinus - (1 / 2 : ℝ) * ∑ q ∈ F, lamPlus q| ≤ 1 + (K : ℝ) / 2 := by
  intro F
  have hcard : F.card ≤ K := chen_large_prime_factors_card_le d z₀ K hd hz₀ hd_ub
  refine ⟨hcard, ?_⟩
  have hsum_abs : |∑ q ∈ F, lamPlus q| ≤ (F.card : ℝ) := by
    calc |∑ q ∈ F, lamPlus q|
        ≤ ∑ q ∈ F, |lamPlus q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ F, (1 : ℝ) := Finset.sum_le_sum fun q hq => hP q hq
      _ = (F.card : ℝ) := by simp
  have hcard_r : (F.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hcard
  have htri : |lamMinus - (1 / 2 : ℝ) * ∑ q ∈ F, lamPlus q| ≤
      |lamMinus| + |(1 / 2 : ℝ) * ∑ q ∈ F, lamPlus q| := abs_sub _ _
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
  linarith

theorem nonneg_smooth_weight_theta_two_thirds_obstruction {θ θ_sw M_W : ℝ}
    (hθ : 0 < θ) (hθ_sw : 0 < θ_sw) (hMW : 2 / θ ≤ M_W)
    (hstrict : (2 / θ_sw) * (M_W / 2 - 1) < M_W / 2) :
    2 < 2 * θ + θ_sw ∧
    (θ_sw = θ → 2 / 3 < θ) ∧
    (θ_sw = 139 / 228 → 317 / 456 < θ) := by
  have hmain : 2 < 2 * θ + θ_sw := by
    by_cases h2 : 2 ≤ θ_sw
    · linarith
    · have hpos : 0 < 2 - θ_sw := by linarith
      have hmul : 2 * (M_W / 2 - 1) < θ_sw * (M_W / 2) := by
        have h1 := mul_lt_mul_of_pos_left hstrict hθ_sw
        have hne : θ_sw ≠ 0 := ne_of_gt hθ_sw
        have hcancel : θ_sw * ((2 / θ_sw) * (M_W / 2 - 1)) = 2 * (M_W / 2 - 1) := by
          field_simp [hne]
        linarith
      have hbound : (2 - θ_sw) * M_W < 4 := by linarith
      have hscale : (2 - θ_sw) * (2 / θ) ≤ (2 - θ_sw) * M_W :=
        mul_le_mul_of_nonneg_left hMW hpos.le
      have hlt4 : (2 - θ_sw) * (2 / θ) < 4 := lt_of_le_of_lt hscale hbound
      have hmulθ : 2 * (2 - θ_sw) < 4 * θ := by
        have h2' := mul_lt_mul_of_pos_right hlt4 hθ
        have hne : θ ≠ 0 := ne_of_gt hθ
        have hcancel : (2 - θ_sw) * (2 / θ) * θ = 2 * (2 - θ_sw) := by
          field_simp [hne]
        linarith
      linarith
  exact ⟨hmain, fun h => by linarith, fun h => by linarith⟩

end SieveParity.ZeroZ0ChenWeightedLiouville

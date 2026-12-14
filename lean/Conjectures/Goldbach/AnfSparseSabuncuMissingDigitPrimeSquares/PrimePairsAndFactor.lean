import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.Jacobi1829TwoSquareRepresentationFormula
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.Digits
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.CircleDecomp
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.FirstMoment

namespace Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares

open Finset Filter
open scoped BigOperators Classical
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

noncomputable section

/-! ## Restricted Prime-Square Representation Count `r0Star` -/

def r0Star (N n : ℕ) : ℕ :=
  ((Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.Icc 1 (Nat.sqrt N)).filter
    (fun pq => pq.1.Prime ∧ pq.2.Prime ∧
      (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (pq.1 : ℝ) ∧
      (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (pq.2 : ℝ) ∧
      pq.1 ≠ pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = n)).card

lemma r0Star_pos_exists_primes {N n : ℕ} (h : 0 < r0Star N n) :
    ∃ p q : ℕ, p ∈ Finset.Icc 1 (Nat.sqrt N) ∧ q ∈ Finset.Icc 1 (Nat.sqrt N) ∧
      p.Prime ∧ q.Prime ∧
      (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (p : ℝ) ∧
      (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (q : ℝ) ∧
      p ≠ q ∧ p ^ 2 + q ^ 2 = n := by
  unfold r0Star at h
  obtain ⟨⟨p, q⟩, hpq⟩ := Finset.card_pos.mp h
  obtain ⟨hmem, hp, hq, hp_ge, hq_ge, hne, heq⟩ := Finset.mem_filter.mp hpq
  obtain ⟨hpI, hqI⟩ := Finset.mem_product.mp hmem
  exact ⟨p, q, hpI, hqI, hp, hq, hp_ge, hq_ge, hne, heq⟩

lemma r0Star_le_four_divisors {N n : ℕ} (hn : 1 ≤ n) :
    (r0Star N n : ℝ) ≤ 4 * (n.divisors.card : ℝ) := by
  have hjac := Conjectures.Goldbach.Jacobi1829TwoSquareRepresentationFormula n hn
  set S_Z : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
      (fun p => p.1 ^ 2 + p.2 ^ 2 = (n : ℤ))
  set S_P : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.Icc 1 (Nat.sqrt N)).filter
      (fun pq => pq.1.Prime ∧ pq.2.Prime ∧
        (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (pq.1 : ℝ) ∧
        (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (pq.2 : ℝ) ∧
        pq.1 ≠ pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = n)
  have hcard_le_Z : S_P.card ≤ S_Z.card := by
    let f : ℕ × ℕ → ℤ × ℤ := fun pq => ((pq.1 : ℤ), (pq.2 : ℤ))
    have hmaps : ∀ pq ∈ S_P, f pq ∈ S_Z := by
      intro pq hpq
      obtain ⟨_, _, _, _, _, _, heq⟩ := Finset.mem_filter.mp hpq
      have hp_le : pq.1 ≤ n := by nlinarith
      have hq_le : pq.2 ≤ n := by nlinarith
      dsimp only [f]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by dsimp only; linarith [Int.natCast_nonneg pq.1], by dsimp only; exact_mod_cast hp_le⟩,
         Finset.mem_Icc.mpr ⟨by dsimp only; linarith [Int.natCast_nonneg pq.2], by dsimp only; exact_mod_cast hq_le⟩⟩, ?_⟩
      dsimp only
      exact_mod_cast heq
    have hinj : Set.InjOn f (S_P : Set (ℕ × ℕ)) := by
      intro a _ b _ hab
      dsimp only [f] at hab
      ext
      · exact Int.ofNat.inj (Prod.mk.inj hab).1
      · exact Int.ofNat.inj (Prod.mk.inj hab).2
    have hsub : S_P.image f ⊆ S_Z := by
      intro z hz
      obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hz
      exact hmaps pq hpq
    calc S_P.card = (S_P.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ S_Z.card := Finset.card_le_card hsub
  have hSZ_eq : (S_Z.card : ℤ) =
      4 * (((n.divisors.filter (fun d => d % 4 = 1)).card : ℤ) -
           ((n.divisors.filter (fun d => d % 4 = 3)).card : ℤ)) := by
    dsimp only [S_Z]
    convert hjac
  have hD1_le : (n.divisors.filter (fun d => d % 4 = 1)).card ≤ n.divisors.card :=
    Finset.card_filter_le _ _
  have hSZ_le : (S_Z.card : ℤ) ≤ 4 * (n.divisors.card : ℤ) := by
    rw [hSZ_eq]
    have h0 : (0 : ℤ) ≤ ((n.divisors.filter (fun d => d % 4 = 3)).card : ℤ) := Nat.cast_nonneg _
    have h1 : ((n.divisors.filter (fun d => d % 4 = 1)).card : ℤ) ≤ (n.divisors.card : ℤ) :=
      by exact_mod_cast hD1_le
    linarith
  have hle_Z : (r0Star N n : ℤ) ≤ 4 * (n.divisors.card : ℤ) :=
    (by exact_mod_cast hcard_le_Z : (S_P.card : ℤ) ≤ (S_Z.card : ℤ)).trans hSZ_le
  exact_mod_cast hle_Z

private lemma not_dvd_sum_sq_of_prime_mod4_three {r p q : ℕ} (hr : r.Prime) (hr3 : r % 4 = 3)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : ¬ r ∣ p ^ 2 + q ^ 2 := by
  intro hdvd
  haveI : Fact r.Prime := ⟨hr⟩
  by_cases hrp : r ∣ p
  · have hr_eq_p : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
    have hrq2 : r ∣ q ^ 2 := by
      have h1 : r ∣ p ^ 2 := dvd_pow hrp (by norm_num)
      exact (Nat.dvd_add_right h1).mp hdvd
    have hrq : r ∣ q := hr.dvd_of_dvd_pow hrq2
    have hr_eq_q : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
    exact hne (hr_eq_p.symm.trans hr_eq_q)
  · have hp0 : (p : ZMod r) ≠ 0 := by
      intro h0
      exact hrp ((ZMod.natCast_eq_zero_iff p r).mp h0)
    have hsum0 : (p : ZMod r) ^ 2 + (q : ZMod r) ^ 2 = 0 := by
      have h := (ZMod.natCast_eq_zero_iff (p ^ 2 + q ^ 2) r).mpr hdvd
      push_cast at h
      exact h
    let x : ZMod r := (q : ZMod r) * (p : ZMod r)⁻¹
    have hx2 : x ^ 2 = -1 := by
      dsimp only [x]
      rw [mul_pow, inv_pow]
      have hp2_ne : (p : ZMod r) ^ 2 ≠ 0 := pow_ne_zero 2 hp0
      have hq2_eq : (q : ZMod r) ^ 2 = -((p : ZMod r) ^ 2) := eq_neg_of_add_eq_zero_right hsum0
      rw [hq2_eq, neg_mul, mul_inv_cancel₀ hp2_ne]
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at hx2
      have h10 : (1 : ZMod r) = 0 := by
        have := congr_arg Neg.neg hx2
        simpa using this.symm
      exact one_ne_zero h10
    have hfermat : x ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
    have hodd_half : ∃ t : ℕ, r - 1 = 2 * (2 * t + 1) := ⟨r / 4, by omega⟩
    obtain ⟨t, ht⟩ := hodd_half
    have hneg1 : x ^ (r - 1) = -1 := by
      rw [ht, pow_mul, hx2, Odd.neg_one_pow ⟨t, rfl⟩]
    have h2zero : (2 : ZMod r) = 0 := by
      have h1 : (1 : ZMod r) = -1 := hfermat.symm.trans hneg1
      have h2 : (1 : ZMod r) + 1 = 0 := by
        conv_lhs => rhs; rw [h1]
        exact add_neg_cancel 1
      simpa [one_add_one_eq_two] using h2
    have hr_dvd2 : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h2zero)
    have hr_le2 : r ≤ 2 := Nat.le_of_dvd (by norm_num) hr_dvd2
    omega

lemma r0Star_pos_props {N n : ℕ} (hN : 256 ≤ N) (h : 0 < r0Star N n) :
    1 ≤ n ∧ n ≤ 2 * N ∧ n.factorization 2 = 1 ∧
      ∀ r ∈ n.primeFactors, r = 2 ∨ r % 4 = 1 := by
  obtain ⟨p, q, hpI, hqI, hp, hq, hp_ge, hq_ge, hne, heq⟩ := r0Star_pos_exists_primes h
  have hN4 : (4 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h256 : (256 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h4eq : (4 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (4 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 4) := h4eq
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) h256 (by norm_num)
  have hp4 : 4 ≤ p := by exact_mod_cast (hN4.trans hp_ge)
  have hq4 : 4 ≤ q := by exact_mod_cast (hN4.trans hq_ge)
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hq_odd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hn_ge1 : 1 ≤ n := by nlinarith
  have hp_le : p ^ 2 ≤ N := by
    have h1 := (Finset.mem_Icc.mp hpI).2
    exact (Nat.pow_le_pow_left h1 2).trans (by rw [sq]; exact Nat.sqrt_le N)
  have hq_le : q ^ 2 ≤ N := by
    have h1 := (Finset.mem_Icc.mp hqI).2
    exact (Nat.pow_le_pow_left h1 2).trans (by rw [sq]; exact Nat.sqrt_le N)
  have hn_le : n ≤ 2 * N := by omega
  have hn_mod4 : n % 4 = 2 := by
    have hp1 : p ^ 2 % 4 = 1 := by
      have : p = 2 * (p / 2) + 1 := by omega
      rw [this]; ring_nf; omega
    have hq1 : q ^ 2 % 4 = 1 := by
      have : q = 2 * (q / 2) + 1 := by omega
      rw [this]; ring_nf; omega
    omega
  have hfac2 : n.factorization 2 = 1 := by
    have h2dvd : 2 ^ 1 ∣ n := by rw [pow_one]; exact Nat.dvd_of_mod_eq_zero (by omega)
    have h4ndvd : ¬ 2 ^ 2 ∣ n := by
      intro h4
      have : n % 4 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using h4)
      omega
    have hge1 : 1 ≤ n.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2dvd
    have hlt2 : ¬ 2 ≤ n.factorization 2 := by
      intro hge2
      exact h4ndvd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr hge2)
    omega
  refine ⟨hn_ge1, hn_le, hfac2, fun r hr => ?_⟩
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_dvd : r ∣ p ^ 2 + q ^ 2 := by rw [heq]; exact Nat.dvd_of_mem_primeFactors hr
  by_cases hr2 : r = 2
  · exact Or.inl hr2
  · right
    have hr_odd : r % 2 = 1 := by
      rcases hr_pr.eq_two_or_odd with h2 | ho
      · exact absurd h2 hr2
      · exact ho
    have hr_mod : r % 4 = 1 ∨ r % 4 = 3 := by omega
    rcases hr_mod with h1 | h3
    · exact h1
    · exact absurd hr_dvd (not_dvd_sum_sq_of_prime_mod4_three hr_pr h3 hp hq hne)

lemma sum_r0Star_le_div_log_sq {N : ℕ} (hN : 16 ≤ N) (S : Finset ℕ) :
    (∑ n ∈ S, (r0Star N n : ℝ)) ≤ (16 / (Real.log (N : ℝ)) ^ 2) * repLambda (Nat.sqrt N) S := by
  set P := Nat.sqrt N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  -- Rewrite ∑_{n ∈ S} r0Star N n as double sum over Icc 1 P × Icc 1 P
  have hrew : (∑ n ∈ S, (r0Star N n : ℝ)) =
      ∑ p ∈ Finset.Icc 1 P, ∑ q ∈ Finset.Icc 1 P,
        if p ^ 2 + q ^ 2 ∈ S ∧ p.Prime ∧ q.Prime ∧
            (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (p : ℝ) ∧
            (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (q : ℝ) ∧ p ≠ q
        then (1 : ℝ) else 0 := by
    let Q := Finset.Icc 1 P ×ˢ Finset.Icc 1 P
    have h1 : (∑ n ∈ S, (r0Star N n : ℝ)) =
        ∑ n ∈ S, ∑ pq ∈ Q,
          if pq.1.Prime ∧ pq.2.Prime ∧
              (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (pq.1 : ℝ) ∧
              (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (pq.2 : ℝ) ∧
              pq.1 ≠ pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = n
          then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl (fun n _ => ?_)
      unfold r0Star
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rfl
    rw [h1, Finset.sum_comm]
    have h2 : (∑ pq ∈ Q, ∑ n ∈ S,
        if pq.1.Prime ∧ pq.2.Prime ∧
            (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (pq.1 : ℝ) ∧
            (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (pq.2 : ℝ) ∧
            pq.1 ≠ pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = n
        then (1 : ℝ) else 0) =
        ∑ pq ∈ Q,
          if pq.1 ^ 2 + pq.2 ^ 2 ∈ S ∧ pq.1.Prime ∧ pq.2.Prime ∧
              (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (pq.1 : ℝ) ∧
              (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (pq.2 : ℝ) ∧ pq.1 ≠ pq.2
          then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl (fun pq _ => ?_)
      by_cases hc : pq.1.Prime ∧ pq.2.Prime ∧
          (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (pq.1 : ℝ) ∧
          (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (pq.2 : ℝ) ∧ pq.1 ≠ pq.2
      · obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := hc
        by_cases hmem : pq.1 ^ 2 + pq.2 ^ 2 ∈ S
        · simp only [hc1, hc2, hc3, hc4, eq_true hc5, hmem, true_and, and_true, ite_true]
          rw [Finset.sum_ite_eq S (pq.1 ^ 2 + pq.2 ^ 2), if_pos hmem]
        · simp only [hmem, false_and, ite_false]
          refine Finset.sum_eq_zero (fun n hn => ?_)
          have hne : pq.1 ^ 2 + pq.2 ^ 2 ≠ n := fun heq => hmem (heq ▸ hn)
          have hnot2 : ¬ (pq.1.Prime ∧ pq.2.Prime ∧
              (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (pq.1 : ℝ) ∧
              (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (pq.2 : ℝ) ∧
              pq.1 ≠ pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = n) := fun h => hne h.2.2.2.2.2
          exact if_neg hnot2
      · have hnot : ¬ (pq.1 ^ 2 + pq.2 ^ 2 ∈ S ∧ pq.1.Prime ∧ pq.2.Prime ∧
            (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (pq.1 : ℝ) ∧
            (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (pq.2 : ℝ) ∧ pq.1 ≠ pq.2) := fun h => hc h.2
        simp only [hnot, ite_false]
        refine Finset.sum_eq_zero (fun n _ => ?_)
        have hnot2 : ¬ (pq.1.Prime ∧ pq.2.Prime ∧
            (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (pq.1 : ℝ) ∧
            (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (pq.2 : ℝ) ∧
            pq.1 ≠ pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = n) := fun h =>
          hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
        exact if_neg hnot2
    rw [h2]
    dsimp only [Q]
    rw [Finset.sum_product]
  rw [hrew]
  unfold repLambda
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun p _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun q _ => ?_)
  split_ifs with h1 h2
  · obtain ⟨_, hp, hq, hp_ge, hq_ge, _⟩ := h1
    have hlogp : (1 / 4 : ℝ) * Real.log (N : ℝ) ≤ ArithmeticFunction.vonMangoldt p := by
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
      have h1 : Real.log ((N : ℝ) ^ ((1 : ℝ) / 4)) ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by positivity) hp_ge
      rwa [Real.log_rpow hNpos] at h1
    have hlogq : (1 / 4 : ℝ) * Real.log (N : ℝ) ≤ ArithmeticFunction.vonMangoldt q := by
      rw [ArithmeticFunction.vonMangoldt_apply_prime hq]
      have h1 : Real.log ((N : ℝ) ^ ((1 : ℝ) / 4)) ≤ Real.log (q : ℝ) :=
        Real.log_le_log (by positivity) hq_ge
      rwa [Real.log_rpow hNpos] at h1
    have hprod : (1 / 16 : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤
        ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt q := by
      have := mul_le_mul hlogp hlogq (by positivity) (ArithmeticFunction.vonMangoldt_nonneg)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 16 / (Real.log (N : ℝ)) ^ 2)
    have hlhs : 16 / (Real.log (N : ℝ)) ^ 2 * ((1 / 16 : ℝ) * (Real.log (N : ℝ)) ^ 2) = 1 := by
      field_simp [hlogN_pos.ne']
    linarith
  · exact absurd h1.1 h2
  · have : 0 ≤ ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt q :=
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
    positivity
  · simp

/-! ## First-Moment Lower Bound for `r0Star` on `topBox` -/

private lemma sum_vonMangoldt_nonprime_le {P : ℕ} (hP : 4 ≤ P) :
    (∑ m ∈ (Finset.Icc 1 P).filter (fun m => ¬ m.Prime), ArithmeticFunction.vonMangoldt m) ≤
      2 * (Nat.log 2 P + 1 : ℝ) * Real.sqrt (P : ℝ) * Real.log (P : ℝ) := by
  set S_pp := (Finset.Icc 1 P).filter (fun m => ¬ m.Prime ∧ IsPrimePow m)
  have hzero : (∑ m ∈ (Finset.Icc 1 P).filter (fun m => ¬ m.Prime), ArithmeticFunction.vonMangoldt m) =
      ∑ m ∈ S_pp, ArithmeticFunction.vonMangoldt m := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    by_cases hnp : ¬ m.Prime
    · by_cases hpp : IsPrimePow m
      · simp [hnp, hpp]
      · simp only [hnp, hpp, and_false, ite_true, ite_false]
        exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
    · simp [hnp]
  rw [hzero]
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hlogP_nn : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega))
  -- Every m ∈ S_pp is p^a with 2 ≤ p ≤ Nat.sqrt P and 2 ≤ a ≤ Nat.log 2 P
  set pairs := Finset.Icc 2 (Nat.sqrt P) ×ˢ Finset.Icc 2 (Nat.log 2 P + 1)
  have hsub : S_pp ⊆ pairs.image (fun pa => pa.1 ^ pa.2) := by
    intro m hm
    obtain ⟨hmI, hnp, hpp⟩ := Finset.mem_filter.mp hm
    obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff m).mp hpp
    have ha2 : 2 ≤ a := by
      rcases Nat.lt_or_ge a 2 with hlt | hge
      · have ha1 : a = 1 := by omega
        subst ha1; rw [pow_one] at hnp; exact absurd hp hnp
      · exact hge
    have hp_sq : p ^ 2 ≤ P :=
      (Nat.pow_le_pow_right hp.pos ha2).trans (Finset.mem_Icc.mp hmI).2
    have hp_le : p ≤ Nat.sqrt P := Nat.le_sqrt.mpr (by simpa [sq] using hp_sq)
    have h2a : 2 ^ a ≤ P := (Nat.pow_le_pow_left hp.two_le a).trans (Finset.mem_Icc.mp hmI).2
    have ha_le : a ≤ Nat.log 2 P := Nat.le_log_of_pow_le (by norm_num) h2a
    exact Finset.mem_image.mpr ⟨(p, a),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩,
        Finset.mem_Icc.mpr ⟨ha2, by omega⟩⟩, rfl⟩
  have hcard_Spp : S_pp.card ≤ Nat.sqrt P * (Nat.log 2 P + 1) := by
    calc S_pp.card ≤ (pairs.image (fun pa => pa.1 ^ pa.2)).card := Finset.card_le_card hsub
      _ ≤ pairs.card := Finset.card_image_le
      _ = (Finset.Icc 2 (Nat.sqrt P)).card * (Finset.Icc 2 (Nat.log 2 P + 1)).card :=
          Finset.card_product _ _
      _ ≤ Nat.sqrt P * (Nat.log 2 P + 1) := by
          apply Nat.mul_le_mul <;> simp [Nat.card_Icc] <;> omega
  have hterm : ∀ m ∈ S_pp, ArithmeticFunction.vonMangoldt m ≤ Real.log (P : ℝ) := by
    intro m hm
    have hmP : m ≤ P := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmP))
  have hsqrt : (Nat.sqrt P : ℝ) ≤ Real.sqrt (P : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hPpos.le]
    exact_mod_cast (show (Nat.sqrt P) ^ 2 ≤ P by rw [sq]; exact Nat.sqrt_le P)
  calc (∑ m ∈ S_pp, ArithmeticFunction.vonMangoldt m)
      ≤ ∑ _m ∈ S_pp, Real.log (P : ℝ) := Finset.sum_le_sum hterm
    _ = (S_pp.card : ℝ) * Real.log (P : ℝ) := by simp
    _ ≤ ((Nat.sqrt P : ℝ) * ((Nat.log 2 P : ℝ) + 1)) * Real.log (P : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hlogP_nn
        exact_mod_cast hcard_Spp
    _ ≤ (Real.sqrt (P : ℝ) * ((Nat.log 2 P : ℝ) + 1)) * Real.log (P : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt (by positivity)) hlogP_nn
    _ ≤ 2 * ((Nat.log 2 P : ℝ) + 1) * Real.sqrt (P : ℝ) * Real.log (P : ℝ) := by
        have : 0 ≤ ((Nat.log 2 P : ℝ) + 1) * Real.sqrt (P : ℝ) * Real.log (P : ℝ) := by positivity
        linarith

private lemma sum_vonMangoldt_all_le {P : ℕ} (hP : 1 ≤ P) :
    (∑ m ∈ Finset.Icc 1 P, ArithmeticFunction.vonMangoldt m) ≤ (P : ℝ) * Real.log (P : ℝ) := by
  have hterm : ∀ m ∈ Finset.Icc 1 P, ArithmeticFunction.vonMangoldt m ≤ Real.log (P : ℝ) := by
    intro m hm
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hm).1)
        (by exact_mod_cast (Finset.mem_Icc.mp hm).2))
  calc (∑ m ∈ Finset.Icc 1 P, ArithmeticFunction.vonMangoldt m)
      ≤ ∑ _m ∈ Finset.Icc 1 P, Real.log (P : ℝ) := Finset.sum_le_sum hterm
    _ = (P : ℝ) * Real.log (P : ℝ) := by simp [Nat.card_Icc]

set_option maxHeartbeats 800000 in
theorem sum_r0Star_topBox_lower (hGRH : GRH)
    {g₁ : ℕ} (hg₁25 : 25 ≤ g₁)
    (hg₁_prop : ∀ g : ℕ, g₁ ≤ g →
      (g : ℝ) / ((g : ℝ) - 1) ≤ (g : ℝ) ^ ((1 : ℝ) / 100000))
    (hfm : ∀ g b : ℕ, g₁ ≤ g → b < g →
      ∃ k₁ : ℕ, 20 ≤ k₁ ∧ ∀ k : ℕ, k₁ ≤ k →
        (1 / 4 : ℝ) * ((topBox g b k).card : ℝ) ≤ repLambda (Nat.sqrt (g ^ k)) (topBox g b k)) :
    ∀ g b : ℕ, g₁ ≤ g → b < g →
      ∃ k_lo : ℕ, 20 ≤ k_lo ∧ ∀ k : ℕ, k_lo ≤ k →
        (3 / 5 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log ((g ^ k : ℕ) : ℝ)) ^ 2 ≤
          ∑ n ∈ topBox g b k, (r0Star (g ^ k) n : ℝ) := by
  have _ := hGRH
  intro g b hg hb
  obtain ⟨k₁, hk₁20, hk₁⟩ := hfm g b hg hb
  have hg25 : 25 ≤ g := hg₁25.trans hg
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  have hg_ratio := hg₁_prop g hg
  have htend_gk : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa [Nat.cast_pow] using tendsto_pow_atTop_atTop_of_one_lt hg_gt1
  -- Show non-r0Star contributions to repLambda P (topBox g b k) are ≤ (1/10) * |topBox| eventually!
  have hk_ev : ∀ᶠ k : ℕ in atTop,
      k₁ ≤ k ∧
      256 ≤ g ^ k ∧
      16 * ((g ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * (Real.log ((g ^ k : ℕ) : ℝ) + 1) ^ 3 ≤
        (1 / 10 : ℝ) * ((topBox g b k).card : ℝ) := by
    -- |topBox g b k| ≥ ((g-1)/(2g)) * (g-1)^k ≥ ((g-1)/(2g)) * N^(1 - 1/100000)
    have hlog_ev : ∀ᶠ x : ℝ in atTop, (Real.log x + 1) ^ 3 ≤ x ^ ((1 : ℝ) / 8) := by
      have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 24)).bound (by norm_num : (0 : ℝ) < 1 / 2)
      filter_upwards [h1, Filter.eventually_ge_atTop (3 : ℝ)] with x hlo hx3
      have hlog_ge1 : (1 : ℝ) ≤ Real.log x := by
        have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
        have := Real.log_le_log (Real.exp_pos 1) he
        rwa [Real.log_exp] at this
      rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)] at hlo
      have h2 : Real.log x + 1 ≤ x ^ ((1 : ℝ) / 24) := by linarith
      calc (Real.log x + 1) ^ 3 ≤ (x ^ ((1 : ℝ) / 24)) ^ 3 := pow_le_pow_left₀ (by linarith) h2 3
        _ = x ^ ((1 : ℝ) / 8) := by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by linarith)]; norm_num
    have hcoeff_pos : (0 : ℝ) < ((g : ℝ) - 1) / (2 * (g : ℝ)) := by
      have h25 : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
      have hgm : (0 : ℝ) < (g : ℝ) - 1 := by linarith
      positivity
    have ht_pow : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 10)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp htend_gk
    filter_upwards [Filter.eventually_ge_atTop k₁,
      htend_gk.eventually_ge_atTop 256,
      htend_gk.eventually hlog_ev,
      ht_pow.eventually_ge_atTop (160 / (((g : ℝ) - 1) / (2 * (g : ℝ))))] with k hk1 h256 hlog_le hpow_b
    refine ⟨hk1, by exact_mod_cast h256, ?_⟩
    set N := g ^ k
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
    have hcard_ge : (((g : ℝ) - 1) / (2 * (g : ℝ))) * (N : ℝ) ^ ((99999 : ℝ) / 100000) ≤
        ((topBox g b k).card : ℝ) := by
      have hk1' : 1 ≤ k := by omega
      rw [card_topBox (by omega) hb hk1', Nat.cast_mul, Nat.cast_pow (g - 1)]
      have hcast : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      have htd : ((g : ℝ) - 1) / 2 ≤ ((topDigitSet g b).card : ℝ) := by
        have h1 : g - 2 ≤ (topDigitSet g b).card := card_topDigitSet_ge (by omega) hb
        have h1R : ((g - 2 : ℕ) : ℝ) ≤ ((topDigitSet g b).card : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at h1R
        have : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
        linarith
      have hgg1 : (N : ℝ) / ((g : ℝ) - 1) ^ k ≤ (N : ℝ) ^ ((1 : ℝ) / 100000) := by
        have h1 : (N : ℝ) / ((g : ℝ) - 1) ^ k = ((g : ℝ) / ((g : ℝ) - 1)) ^ k := by
          dsimp only [N]; rw [Nat.cast_pow, div_pow]
        rw [h1]
        calc ((g : ℝ) / ((g : ℝ) - 1)) ^ k
            ≤ ((g : ℝ) ^ ((1 : ℝ) / 100000)) ^ k :=
              pow_le_pow_left₀ (by
                have h25 : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
                have hgm : (0 : ℝ) < (g : ℝ) - 1 := by linarith
                positivity) hg_ratio k
          _ = (N : ℝ) ^ ((1 : ℝ) / 100000) := by
              dsimp only [N]; rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
                ← Real.rpow_mul hg_pos.le, ← Real.rpow_mul hg_pos.le]; congr 1; ring
      have hg1_pos : (0 : ℝ) < (g : ℝ) - 1 := by
        have h25 : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
        linarith
      have hgm1_k : (N : ℝ) ^ ((99999 : ℝ) / 100000) ≤ ((g : ℝ) - 1) ^ k := by
        have h1 : (N : ℝ) ≤ ((g : ℝ) - 1) ^ k * (N : ℝ) ^ ((1 : ℝ) / 100000) := by
          rwa [div_le_iff₀ (pow_pos hg1_pos k), mul_comm] at hgg1
        have h2 : (N : ℝ) = (N : ℝ) ^ ((99999 : ℝ) / 100000) * (N : ℝ) ^ ((1 : ℝ) / 100000) := by
          rw [← Real.rpow_add hNpos]; norm_num
        conv_lhs at h1 => rw [h2]
        exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hNpos _)
      have hpow_split : ((g : ℝ) - 1) ^ k = ((g : ℝ) - 1) * ((g : ℝ) - 1) ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk1']
      have h2 : (((g : ℝ) - 1) / (2 * (g : ℝ))) * ((g : ℝ) - 1) ^ k ≤
          ((topDigitSet g b).card : ℝ) * ((g : ℝ) - 1) ^ (k - 1) := by
        rw [hpow_split]
        have hcoef : (((g : ℝ) - 1) / (2 * (g : ℝ))) * ((g : ℝ) - 1) ≤ ((g : ℝ) - 1) / 2 := by
          have : ((g : ℝ) - 1) / (g : ℝ) ≤ 1 := (div_le_one hg_pos).mpr (by linarith)
          calc (((g : ℝ) - 1) / (2 * (g : ℝ))) * ((g : ℝ) - 1)
              = (((g : ℝ) - 1) / 2) * (((g : ℝ) - 1) / (g : ℝ)) := by ring
            _ ≤ (((g : ℝ) - 1) / 2) * 1 := mul_le_mul_of_nonneg_left this (by linarith)
            _ = ((g : ℝ) - 1) / 2 := mul_one _
        calc (((g : ℝ) - 1) / (2 * (g : ℝ))) * (((g : ℝ) - 1) * ((g : ℝ) - 1) ^ (k - 1))
            = ((((g : ℝ) - 1) / (2 * (g : ℝ))) * ((g : ℝ) - 1)) * ((g : ℝ) - 1) ^ (k - 1) := by ring
          _ ≤ (((g : ℝ) - 1) / 2) * ((g : ℝ) - 1) ^ (k - 1) :=
              mul_le_mul_of_nonneg_right hcoef (pow_nonneg hg1_pos.le _)
          _ ≤ ((topDigitSet g b).card : ℝ) * ((g : ℝ) - 1) ^ (k - 1) :=
              mul_le_mul_of_nonneg_right htd (pow_nonneg hg1_pos.le _)
      exact (mul_le_mul_of_nonneg_left hgm1_k hcoeff_pos.le).trans h2
    have h160 : (160 : ℝ) ≤ (((g : ℝ) - 1) / (2 * (g : ℝ))) * (N : ℝ) ^ ((1 : ℝ) / 10) := by
      have := (div_le_iff₀ hcoeff_pos).mp hpow_b
      linarith
    calc 16 * (N : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (N : ℝ) + 1) ^ 3
        ≤ 16 * (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (1 / 10 : ℝ) * (160 * (N : ℝ) ^ ((7 : ℝ) / 8)) := by
          rw [mul_assoc, ← Real.rpow_add hNpos]; norm_num; ring
      _ ≤ (1 / 10 : ℝ) * ((((g : ℝ) - 1) / (2 * (g : ℝ))) * (N : ℝ) ^ ((1 : ℝ) / 10) *
            (N : ℝ) ^ ((7 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h160 (by positivity)) (by norm_num)
      _ = (1 / 10 : ℝ) * ((((g : ℝ) - 1) / (2 * (g : ℝ))) * (N : ℝ) ^ ((39 : ℝ) / 40)) := by
          rw [mul_assoc, ← Real.rpow_add hNpos]; norm_num
      _ ≤ (1 / 10 : ℝ) * ((((g : ℝ) - 1) / (2 * (g : ℝ))) * (N : ℝ) ^ ((99999 : ℝ) / 100000)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)) hcoeff_pos.le)
            (by norm_num)
      _ ≤ (1 / 10 : ℝ) * ((topBox g b k).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard_ge (by norm_num)
  obtain ⟨k_lo, hk_lo⟩ := Filter.eventually_atTop.mp hk_ev
  refine ⟨k_lo, hk₁20.trans (hk_lo k_lo le_rfl).1, fun k hk => ?_⟩
  obtain ⟨hk1, hN256, herr_bound⟩ := hk_lo k hk
  set N := g ^ k
  set P := Nat.sqrt N
  have hfm_lb := (hk₁ k hk1)
  have hP4 : 4 ≤ P := Nat.le_sqrt.mpr (by omega)
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hP_le_sqrt : (P : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hNpos.le]
    exact_mod_cast (show P ^ 2 ≤ N by rw [sq]; exact Nat.sqrt_le N)
  have hlogP_le : Real.log (P : ℝ) ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) := by
    have h1 : Real.log (P : ℝ) ≤ Real.log (Real.sqrt (N : ℝ)) := Real.log_le_log hPpos hP_le_sqrt
    rw [Real.log_sqrt hNpos.le] at h1
    linarith
  -- Upper bound repLambda P (topBox g b k) by ((1/2) log N)^2 * ∑ r0Star + bad pairs!
  let Good (m₁ m₂ : ℕ) : Prop :=
    m₁.Prime ∧ m₂.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (m₁ : ℝ) ∧
      (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (m₂ : ℝ) ∧ m₁ ≠ m₂
  have hsplit_rep : repLambda P (topBox g b k) ≤
      ((1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ 2) * (∑ n ∈ topBox g b k, (r0Star N n : ℝ)) +
      (∑ m₁ ∈ Finset.Icc 1 P, ∑ m₂ ∈ Finset.Icc 1 P,
        if ¬ Good m₁ m₂ then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0) := by
    have hgood_sum : (∑ m₁ ∈ Finset.Icc 1 P, ∑ m₂ ∈ Finset.Icc 1 P,
        if m₁ ^ 2 + m₂ ^ 2 ∈ topBox g b k ∧ Good m₁ m₂ then
          ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0) ≤
        ((1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ 2) * (∑ n ∈ topBox g b k, (r0Star N n : ℝ)) := by
      have hrew : (∑ n ∈ topBox g b k, (r0Star N n : ℝ)) =
          ∑ m₁ ∈ Finset.Icc 1 P, ∑ m₂ ∈ Finset.Icc 1 P,
            if m₁ ^ 2 + m₂ ^ 2 ∈ topBox g b k ∧ Good m₁ m₂ then (1 : ℝ) else 0 := by
        let Q := Finset.Icc 1 P ×ˢ Finset.Icc 1 P
        have h1 : (∑ n ∈ topBox g b k, (r0Star N n : ℝ)) =
            ∑ n ∈ topBox g b k, ∑ pq ∈ Q,
              if Good pq.1 pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = n then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          unfold r0Star
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
          simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          refine Finset.sum_congr rfl (fun pq _ => ?_)
          dsimp only [Good]
          congr 1
          exact propext ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨⟨a, b, c, d, e⟩, f⟩,
            fun ⟨⟨a, b, c, d, e⟩, f⟩ => ⟨a, b, c, d, e, f⟩⟩
        rw [h1, Finset.sum_comm]
        have h2 : (∑ pq ∈ Q, ∑ n ∈ topBox g b k,
            if Good pq.1 pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = n then (1 : ℝ) else 0) =
            ∑ pq ∈ Q, if pq.1 ^ 2 + pq.2 ^ 2 ∈ topBox g b k ∧ Good pq.1 pq.2 then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl (fun pq _ => ?_)
          by_cases hg0 : Good pq.1 pq.2
          · by_cases hmem : pq.1 ^ 2 + pq.2 ^ 2 ∈ topBox g b k
            · simp only [hg0, hmem, true_and, and_true, ite_true]
              rw [Finset.sum_ite_eq (topBox g b k) (pq.1 ^ 2 + pq.2 ^ 2)]
              simp [hmem]
            · simp only [hmem, false_and, ite_false]
              refine Finset.sum_eq_zero (fun n hn => ?_)
              have hne : pq.1 ^ 2 + pq.2 ^ 2 ≠ n := fun heq => hmem (heq ▸ hn)
              simp [hne]
          · simp [hg0]
        rw [h2]; dsimp only [Q]; rw [Finset.sum_product]
      rw [hrew, Finset.mul_sum]
      refine Finset.sum_le_sum (fun m₁ hm₁ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun m₂ hm₂ => ?_)
      split_ifs with h
      · have h1 : ArithmeticFunction.vonMangoldt m₁ ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            ((Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hm₁).1)
              (by exact_mod_cast (Finset.mem_Icc.mp hm₁).2)).trans hlogP_le)
        have h2 : ArithmeticFunction.vonMangoldt m₂ ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            ((Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hm₂).1)
              (by exact_mod_cast (Finset.mem_Icc.mp hm₂).2)).trans hlogP_le)
        have hmul := mul_le_mul h1 h2 ArithmeticFunction.vonMangoldt_nonneg (by positivity)
        linarith
      · simp
    have hpoint : repLambda P (topBox g b k) ≤
        (∑ m₁ ∈ Finset.Icc 1 P, ∑ m₂ ∈ Finset.Icc 1 P,
          if m₁ ^ 2 + m₂ ^ 2 ∈ topBox g b k ∧ Good m₁ m₂ then
            ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0) +
        (∑ m₁ ∈ Finset.Icc 1 P, ∑ m₂ ∈ Finset.Icc 1 P,
          if ¬ Good m₁ m₂ then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0) := by
      unfold repLambda
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun m₁ _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun m₂ _ => ?_)
      have hnn : 0 ≤ ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ :=
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
      by_cases hmem : m₁ ^ 2 + m₂ ^ 2 ∈ topBox g b k <;> by_cases hg0 : Good m₁ m₂ <;> simp [hmem, hg0, hnn]
    linarith
  -- Bound the bad pairs sum by 16 * N^(3/4) * (log N + 1)^3
  have hbad_le : (∑ m₁ ∈ Finset.Icc 1 P, ∑ m₂ ∈ Finset.Icc 1 P,
      if ¬ Good m₁ m₂ then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0) ≤
      16 * (N : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (N : ℝ) + 1) ^ 3 := by
    -- Union bound over: ¬m₁.Prime, ¬m₂.Prime, m₁ < N^(1/4), m₂ < N^(1/4), m₁ = m₂
    have hpt : ∀ m₁ ∈ Finset.Icc 1 P, ∀ m₂ ∈ Finset.Icc 1 P,
        (if ¬ Good m₁ m₂ then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0) ≤
          (if ¬ m₁.Prime then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0) +
          (if ¬ m₂.Prime then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0) +
          (if (m₁ : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4) then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0) +
          (if (m₂ : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4) then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0) +
          (if m₁ = m₂ then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0) := by
      intro m₁ _ m₂ _
      have hnn : 0 ≤ ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ :=
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
      by_cases hG : Good m₁ m₂
      · simp only [hG, not_true_eq_false, ite_false]
        have : ∀ (P : Prop) [Decidable P], 0 ≤ if P then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0 :=
          fun P _ => by split_ifs <;> linarith
        linarith [this (¬ m₁.Prime), this (¬ m₂.Prime), this ((m₁ : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4)),
          this ((m₂ : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4)), this (m₁ = m₂)]
      · simp only [hG, not_false_eq_true, ite_true]
        dsimp only [Good] at hG
        by_cases c1 : m₁.Prime
        · by_cases c2 : m₂.Prime
          · by_cases c3 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (m₁ : ℝ)
            · by_cases c4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (m₂ : ℝ)
              · have c5 : m₁ = m₂ := by by_contra hne; exact hG ⟨c1, c2, c3, c4, hne⟩
                subst c5
                simp only [ite_true]
                have : ∀ (P : Prop) [Decidable P], 0 ≤ if P then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₁ else 0 :=
                  fun P _ => by split_ifs <;> linarith
                linarith [this (¬ m₁.Prime), this ((m₁ : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4))]
              · have hc4' : (m₂ : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4) := lt_of_not_ge c4
                simp only [hc4', ite_true]
                have : ∀ (P : Prop) [Decidable P], 0 ≤ if P then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0 :=
                  fun P _ => by split_ifs <;> linarith
                linarith [this (¬ m₁.Prime), this (¬ m₂.Prime), this ((m₁ : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4)), this (m₁ = m₂)]
            · have hc3' : (m₁ : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4) := lt_of_not_ge c3
              simp only [hc3', ite_true]
              have : ∀ (P : Prop) [Decidable P], 0 ≤ if P then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0 :=
                fun P _ => by split_ifs <;> linarith
              linarith [this (¬ m₁.Prime), this (¬ m₂.Prime), this ((m₂ : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4)), this (m₁ = m₂)]
          · simp only [c2, not_false_eq_true, ite_true]
            have : ∀ (P : Prop) [Decidable P], 0 ≤ if P then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0 :=
              fun P _ => by split_ifs <;> linarith
            linarith [this (¬ m₁.Prime), this ((m₁ : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4)),
              this ((m₂ : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4)), this (m₁ = m₂)]
        · simp only [c1, not_false_eq_true, ite_true]
          have : ∀ (P : Prop) [Decidable P], 0 ≤ if P then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0 :=
            fun P _ => by split_ifs <;> linarith
          linarith [this (¬ m₂.Prime), this ((m₁ : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4)),
            this ((m₂ : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4)), this (m₁ = m₂)]
    have hsum5 : (∑ m₁ ∈ Finset.Icc 1 P, ∑ m₂ ∈ Finset.Icc 1 P,
        if ¬ Good m₁ m₂ then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0) ≤
        2 * ((∑ m ∈ (Finset.Icc 1 P).filter (fun m => ¬ m.Prime), ArithmeticFunction.vonMangoldt m) *
              (∑ m ∈ Finset.Icc 1 P, ArithmeticFunction.vonMangoldt m)) +
        2 * ((∑ m ∈ (Finset.Icc 1 P).filter (fun (m : ℕ) => (m : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4)),
              ArithmeticFunction.vonMangoldt m) *
              (∑ m ∈ Finset.Icc 1 P, ArithmeticFunction.vonMangoldt m)) +
        (∑ m ∈ Finset.Icc 1 P, ArithmeticFunction.vonMangoldt m ^ 2) := by
      have hle := Finset.sum_le_sum (fun m₁ hm₁ => Finset.sum_le_sum (fun m₂ hm₂ => hpt m₁ hm₁ m₂ hm₂))
      simp only [Finset.sum_add_distrib] at hle
      have hp1 : (∑ m₁ ∈ Finset.Icc 1 P, ∑ m₂ ∈ Finset.Icc 1 P,
          if ¬ m₁.Prime then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0) =
          (∑ m ∈ (Finset.Icc 1 P).filter (fun m => ¬ m.Prime), ArithmeticFunction.vonMangoldt m) *
            (∑ m ∈ Finset.Icc 1 P, ArithmeticFunction.vonMangoldt m) := by
        rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun m₁ _ => ?_)
        by_cases h : ¬ m₁.Prime <;> simp [h, Finset.mul_sum]
      have hp2 : (∑ m₁ ∈ Finset.Icc 1 P, ∑ m₂ ∈ Finset.Icc 1 P,
          if ¬ m₂.Prime then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0) =
          (∑ m ∈ (Finset.Icc 1 P).filter (fun m => ¬ m.Prime), ArithmeticFunction.vonMangoldt m) *
            (∑ m ∈ Finset.Icc 1 P, ArithmeticFunction.vonMangoldt m) := by
        rw [Finset.sum_comm, Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun m₂ _ => ?_)
        by_cases h : ¬ m₂.Prime
        · simp only [if_pos h, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun m₁ _ => mul_comm _ _)
        · simp only [if_neg h, Finset.sum_const_zero, zero_mul]
      have hp3 : (∑ m₁ ∈ Finset.Icc 1 P, ∑ m₂ ∈ Finset.Icc 1 P,
          if (m₁ : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4) then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0) =
          (∑ m ∈ (Finset.Icc 1 P).filter (fun (m : ℕ) => (m : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4)),
            ArithmeticFunction.vonMangoldt m) *
            (∑ m ∈ Finset.Icc 1 P, ArithmeticFunction.vonMangoldt m) := by
        rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun m₁ _ => ?_)
        by_cases h : (m₁ : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4) <;> simp [h, Finset.mul_sum]
      have hp4 : (∑ m₁ ∈ Finset.Icc 1 P, ∑ m₂ ∈ Finset.Icc 1 P,
          if (m₂ : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4) then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0) =
          (∑ m ∈ (Finset.Icc 1 P).filter (fun (m : ℕ) => (m : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4)),
            ArithmeticFunction.vonMangoldt m) *
            (∑ m ∈ Finset.Icc 1 P, ArithmeticFunction.vonMangoldt m) := by
        rw [Finset.sum_comm, Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun m₂ _ => ?_)
        by_cases h : (m₂ : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4)
        · simp only [if_pos h, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun m₁ _ => mul_comm _ _)
        · simp only [if_neg h, Finset.sum_const_zero, zero_mul]
      have hp5 : (∑ m₁ ∈ Finset.Icc 1 P, ∑ m₂ ∈ Finset.Icc 1 P,
          if m₁ = m₂ then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0) =
          ∑ m ∈ Finset.Icc 1 P, ArithmeticFunction.vonMangoldt m ^ 2 := by
        refine Finset.sum_congr rfl (fun m₁ hm₁ => ?_)
        rw [Finset.sum_ite_eq (Finset.Icc 1 P) m₁]
        simp [hm₁, sq]
      rw [hp1, hp2, hp3, hp4, hp5] at hle
      linarith
    have hlog2P : (Nat.log 2 P : ℝ) ≤ 2 * Real.log (P : ℝ) := by
      have h2pow : (2 : ℝ) ^ Nat.log 2 P ≤ (P : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog := Real.log_le_log (by positivity) h2pow
      rw [Real.log_pow] at hlog
      have hlog2 := Real.log_two_gt_d9
      nlinarith
    have hsqrtP_le : Real.sqrt (P : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow]
      calc (P : ℝ) ^ ((1 : ℝ) / 2) ≤ (Real.sqrt (N : ℝ)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow hPpos.le hP_le_sqrt (by norm_num)
        _ = (N : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; norm_num
    have hP_le_rpow : (P : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      rwa [Real.sqrt_eq_rpow] at hP_le_sqrt
    have hlogP_le_logN : Real.log (P : ℝ) ≤ Real.log (N : ℝ) := by linarith
    have hlogP_nn : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega))
    have hterm1 : (∑ m ∈ (Finset.Icc 1 P).filter (fun m => ¬ m.Prime), ArithmeticFunction.vonMangoldt m) *
        (∑ m ∈ Finset.Icc 1 P, ArithmeticFunction.vonMangoldt m) ≤
        4 * (N : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (N : ℝ) + 1) ^ 3 := by
      have ha := sum_vonMangoldt_nonprime_le hP4
      have hb := sum_vonMangoldt_all_le (show 1 ≤ P by omega)
      have ha' : (∑ m ∈ (Finset.Icc 1 P).filter (fun m => ¬ m.Prime), ArithmeticFunction.vonMangoldt m) ≤
          4 * (Real.log (N : ℝ) + 1) * (N : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (N : ℝ) + 1) := by
        have h1 : (Nat.log 2 P : ℝ) + 1 ≤ 2 * (Real.log (N : ℝ) + 1) := by linarith
        calc (∑ m ∈ (Finset.Icc 1 P).filter (fun m => ¬ m.Prime), ArithmeticFunction.vonMangoldt m)
            ≤ 2 * ((Nat.log 2 P : ℝ) + 1) * Real.sqrt (P : ℝ) * Real.log (P : ℝ) := ha
          _ ≤ 2 * (2 * (Real.log (N : ℝ) + 1)) * (N : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (N : ℝ) + 1) := by
              have h12 : 2 * ((Nat.log 2 P : ℝ) + 1) * Real.sqrt (P : ℝ) ≤
                  2 * (2 * (Real.log (N : ℝ) + 1)) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
                mul_le_mul (by linarith) hsqrtP_le (Real.sqrt_nonneg _) (by positivity)
              exact mul_le_mul h12 (by linarith) hlogP_nn (by positivity)
          _ = 4 * (Real.log (N : ℝ) + 1) * (N : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (N : ℝ) + 1) := by ring
      have hb' : (∑ m ∈ Finset.Icc 1 P, ArithmeticFunction.vonMangoldt m) ≤
          (N : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (N : ℝ) + 1) :=
        hb.trans (mul_le_mul hP_le_rpow (by linarith) hlogP_nn (by positivity))
      have hmul := mul_le_mul ha' hb' (Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)) (by positivity)
      have hr : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hNpos]; norm_num
      calc (∑ m ∈ (Finset.Icc 1 P).filter (fun m => ¬ m.Prime), ArithmeticFunction.vonMangoldt m) *
            (∑ m ∈ Finset.Icc 1 P, ArithmeticFunction.vonMangoldt m)
          ≤ (4 * (Real.log (N : ℝ) + 1) * (N : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (N : ℝ) + 1)) *
              ((N : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (N : ℝ) + 1)) := hmul
        _ = 4 * ((N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 2)) * (Real.log (N : ℝ) + 1) ^ 3 := by ring
        _ = 4 * (N : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (N : ℝ) + 1) ^ 3 := by rw [hr]
    have hterm2 : (∑ m ∈ (Finset.Icc 1 P).filter (fun (m : ℕ) => (m : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4)),
          ArithmeticFunction.vonMangoldt m) *
        (∑ m ∈ Finset.Icc 1 P, ArithmeticFunction.vonMangoldt m) ≤
        (N : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (N : ℝ) + 1) ^ 3 := by
      have hsub : (Finset.Icc 1 P).filter (fun (m : ℕ) => (m : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4)) ⊆
          Finset.Icc 1 (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 4))) := by
        intro m hm
        obtain ⟨hmI, hlt⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmI).1, (Nat.le_floor_iff (by positivity)).mpr hlt.le⟩
      have hcard : (((Finset.Icc 1 P).filter (fun (m : ℕ) => (m : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4))).card : ℝ) ≤
          (N : ℝ) ^ ((1 : ℝ) / 4) := by
        have h1 : ((Finset.Icc 1 P).filter (fun (m : ℕ) => (m : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4))).card ≤
            Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 4)) :=
          (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
        exact (by exact_mod_cast h1 : _ ≤ (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 4)) : ℝ)).trans
          (Nat.floor_le (by positivity))
      have ha' : (∑ m ∈ (Finset.Icc 1 P).filter (fun (m : ℕ) => (m : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4)),
            ArithmeticFunction.vonMangoldt m) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (N : ℝ) + 1) := by
        calc (∑ m ∈ (Finset.Icc 1 P).filter (fun (m : ℕ) => (m : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4)),
              ArithmeticFunction.vonMangoldt m)
            ≤ ∑ _m ∈ (Finset.Icc 1 P).filter (fun (m : ℕ) => (m : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4)),
                (Real.log (N : ℝ) + 1) := by
              refine Finset.sum_le_sum (fun m hm => ?_)
              have hmI := (Finset.mem_filter.mp hm).1
              have h1 := ArithmeticFunction.vonMangoldt_le_log (n := m)
              have hm_pos : (0 : ℝ) < (m : ℝ) := by
                have := (Finset.mem_Icc.mp hmI).1; exact_mod_cast (show 0 < m by omega)
              have hm_le_P : (m : ℝ) ≤ (P : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hmI).2
              have h2 := Real.log_le_log hm_pos hm_le_P
              linarith
          _ = (((Finset.Icc 1 P).filter (fun (m : ℕ) => (m : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4))).card : ℝ) *
                (Real.log (N : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (N : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
      have hb' : (∑ m ∈ Finset.Icc 1 P, ArithmeticFunction.vonMangoldt m) ≤
          (N : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (N : ℝ) + 1) :=
        (sum_vonMangoldt_all_le (show 1 ≤ P by omega)).trans
          (mul_le_mul hP_le_rpow (by linarith) hlogP_nn (by positivity))
      have hmul := mul_le_mul ha' hb' (Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)) (by positivity)
      have hr : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hNpos]; norm_num
      have hge1 : (1 : ℝ) ≤ Real.log (N : ℝ) + 1 := by linarith
      have hsq_le : (Real.log (N : ℝ) + 1) ^ 2 ≤ (Real.log (N : ℝ) + 1) ^ 3 := by nlinarith
      calc (∑ m ∈ (Finset.Icc 1 P).filter (fun (m : ℕ) => (m : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4)),
              ArithmeticFunction.vonMangoldt m) *
            (∑ m ∈ Finset.Icc 1 P, ArithmeticFunction.vonMangoldt m)
          ≤ ((N : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (N : ℝ) + 1)) *
              ((N : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (N : ℝ) + 1)) := hmul
        _ = (N : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (N : ℝ) + 1) ^ 2 := by rw [← hr]; ring
        _ ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (N : ℝ) + 1) ^ 3 :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
    have hterm3 : (∑ m ∈ Finset.Icc 1 P, ArithmeticFunction.vonMangoldt m ^ 2) ≤
        (N : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (N : ℝ) + 1) ^ 3 := by
      have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have h1 : (∑ m ∈ Finset.Icc 1 P, ArithmeticFunction.vonMangoldt m ^ 2) ≤
          (P : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 := by
        calc (∑ m ∈ Finset.Icc 1 P, ArithmeticFunction.vonMangoldt m ^ 2)
            ≤ ∑ _m ∈ Finset.Icc 1 P, (Real.log (N : ℝ) + 1) ^ 2 := by
              refine Finset.sum_le_sum (fun m hm => ?_)
              have hle : ArithmeticFunction.vonMangoldt m ≤ Real.log (N : ℝ) + 1 := by
                have h1 := ArithmeticFunction.vonMangoldt_le_log (n := m)
                have hm_pos : (0 : ℝ) < (m : ℝ) := by
                  have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (show 0 < m by omega)
                have hm_le_P : (m : ℝ) ≤ (P : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
                have h2 := Real.log_le_log hm_pos hm_le_P
                linarith
              exact pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg hle 2
          _ = (P : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 := by simp [Nat.card_Icc]
      have hP_le34 : (P : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) :=
        hP_le_rpow.trans (Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num))
      have hsq_le : (Real.log (N : ℝ) + 1) ^ 2 ≤ (Real.log (N : ℝ) + 1) ^ 3 := by nlinarith
      exact h1.trans (mul_le_mul hP_le34 hsq_le (by positivity) (by positivity))
    have hnn_term : (0 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (N : ℝ) + 1) ^ 3 := by positivity
    linarith
  -- Combine hfm_lb, hsplit_rep, hbad_le, herr_bound:
  -- (1/4)|topBox| ≤ (1/4)(log N)^2 * ∑ r0Star + (1/10)|topBox|
  -- ⇒ (3/20)|topBox| ≤ (1/4)(log N)^2 * ∑ r0Star ⇒ (3/5)|topBox|/(log N)^2 ≤ ∑ r0Star!
  have hfinal : (3 / 20 : ℝ) * ((topBox g b k).card : ℝ) ≤
      ((1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ 2) * (∑ n ∈ topBox g b k, (r0Star N n : ℝ)) := by
    linarith
  rw [div_le_iff₀ (sq_pos_of_pos hlogN_pos)]
  linarith

/-! ## Four-Range Prime Factorization and Smooth-Divisor Extraction -/

def rangePart (n : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  ∏ p ∈ n.primeFactors.filter P, p ^ (n.factorization p)

lemma rangePart_pos (n : ℕ) (P : ℕ → Prop) [DecidablePred P] : 0 < rangePart n P := by
  unfold rangePart
  refine Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _)

lemma rangePart_dvd {n : ℕ} (hn : n ≠ 0) (P : ℕ → Prop) [DecidablePred P] :
    rangePart n P ∣ n := by
  unfold rangePart
  have h1 : (∏ p ∈ n.primeFactors.filter P, p ^ (n.factorization p)) ∣
      ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hself : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n := by
    have h := Nat.prod_factorization_pow_eq_self hn
    unfold Finsupp.prod at h
    simpa [Nat.support_factorization] using h
  rwa [hself] at h1

lemma rangePart_factorization {n : ℕ} (hn : n ≠ 0) (P : ℕ → Prop) [DecidablePred P] (q : ℕ) :
    (rangePart n P).factorization q = if P q then n.factorization q else 0 := by
  unfold rangePart
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero)]
  have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ) (r : ℕ),
      (∑ x ∈ s, f x) r = ∑ x ∈ s, f x r := by
    intro s f r
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp [Finset.sum_cons, Finsupp.add_apply, ih]
  rw [hsum_apply]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hterm : ∀ p ∈ n.primeFactors.filter P,
      n.factorization p * p.factorization q = if p = q then n.factorization p else 0 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    rw [hpr.factorization]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, Finsupp.single_eq_of_ne (Ne.symm hpq)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hq : q ∈ n.primeFactors.filter P
  · obtain ⟨_, hPq⟩ := Finset.mem_filter.mp hq
    simp [hq, hPq]
  · simp only [hq, ite_false]
    by_cases hPq : P q
    · simp only [hPq, ite_true]
      by_cases hpr : q.Prime
      · have hq_not : q ∉ n.primeFactors := fun hm => hq (Finset.mem_filter.mpr ⟨hm, hPq⟩)
        have hndvd : ¬ q ∣ n := fun hdvd => hq_not (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hn⟩)
        exact (Nat.factorization_eq_zero_of_not_dvd hndvd).symm
      · exact (Nat.factorization_eq_zero_of_not_prime n hpr).symm
    · simp [hPq]

lemma rangePart_primeFactors {n : ℕ} (hn : n ≠ 0) (P : ℕ → Prop) [DecidablePred P] :
    (rangePart n P).primeFactors = n.primeFactors.filter P := by
  ext q
  rw [Nat.mem_primeFactors, Finset.mem_filter, Nat.mem_primeFactors]
  have hpos := (rangePart_pos n P).ne'
  constructor
  · rintro ⟨hq, hdvd, _⟩
    have hfac_pos : 0 < (rangePart n P).factorization q :=
      Nat.Prime.factorization_pos_of_dvd hq hpos hdvd
    rw [rangePart_factorization hn P q] at hfac_pos
    by_cases hPq : P q
    · simp only [hPq, ite_true] at hfac_pos
      exact ⟨⟨hq, Nat.dvd_of_factorization_pos hfac_pos.ne', hn⟩, hPq⟩
    · simp [hPq] at hfac_pos
  · rintro ⟨⟨hq, hdvd, _⟩, hPq⟩
    refine ⟨hq, ?_, hpos⟩
    have hfac_pos : 0 < n.factorization q := Nat.Prime.factorization_pos_of_dvd hq hn hdvd
    have hfac_rp : 0 < (rangePart n P).factorization q := by
      rw [rangePart_factorization hn P q, if_pos hPq]; exact hfac_pos
    exact Nat.dvd_of_factorization_pos hfac_rp.ne'

lemma rangePart_coprime {n : ℕ} (hn : n ≠ 0) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hdisj : ∀ p, ¬ (P p ∧ Q p)) :
    Nat.Coprime (rangePart n P) (rangePart n Q) := by
  refine Nat.coprime_of_dvd (fun p hp h1 h2 => ?_)
  have hm1 : p ∈ (rangePart n P).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, h1, (rangePart_pos n P).ne'⟩
  have hm2 : p ∈ (rangePart n Q).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, h2, (rangePart_pos n Q).ne'⟩
  rw [rangePart_primeFactors hn P] at hm1
  rw [rangePart_primeFactors hn Q] at hm2
  exact hdisj p ⟨(Finset.mem_filter.mp hm1).2, (Finset.mem_filter.mp hm2).2⟩

lemma four_range_decomp {n : ℕ} (hn : n ≠ 0) {z₀ z₁ D : ℝ}
    (hz₀ : 2 ≤ z₀) (hz₁ : z₀ ≤ z₁) (hD : z₁ ≤ D) :
    let n₀ := rangePart n (fun p => p = 2)
    let n₁ := rangePart n (fun p => p ≠ 2 ∧ (p : ℝ) ≤ z₀)
    let n₂ := rangePart n (fun p => z₀ < (p : ℝ) ∧ (p : ℝ) ≤ z₁)
    let n₃ := rangePart n (fun p => z₁ < (p : ℝ) ∧ (p : ℝ) ≤ D)
    let n₄ := rangePart n (fun p => D < (p : ℝ))
    n = n₀ * n₁ * n₂ * n₃ * n₄ ∧
      n₀ = 2 ^ (n.factorization 2) ∧
      n.divisors.card =
        n₀.divisors.card * n₁.divisors.card * n₂.divisors.card * n₃.divisors.card * n₄.divisors.card := by
  dsimp only
  set n₀ := rangePart n (fun p => p = 2)
  set n₁ := rangePart n (fun p => p ≠ 2 ∧ (p : ℝ) ≤ z₀)
  set n₂ := rangePart n (fun p => z₀ < (p : ℝ) ∧ (p : ℝ) ≤ z₁)
  set n₃ := rangePart n (fun p => z₁ < (p : ℝ) ∧ (p : ℝ) ≤ D)
  set n₄ := rangePart n (fun p => D < (p : ℝ))
  have hprod_eq : n = n₀ * n₁ * n₂ * n₃ * n₄ := by
    have h0 : n₀ ≠ 0 := (rangePart_pos n _).ne'
    have h1 : n₁ ≠ 0 := (rangePart_pos n _).ne'
    have h2 : n₂ ≠ 0 := (rangePart_pos n _).ne'
    have h3 : n₃ ≠ 0 := (rangePart_pos n _).ne'
    have h4 : n₄ ≠ 0 := (rangePart_pos n _).ne'
    refine Nat.eq_of_factorization_eq hn (by positivity) (fun q => ?_)
    rw [Nat.factorization_mul (by positivity) h4, Nat.factorization_mul (by positivity) h3,
      Nat.factorization_mul (by positivity) h2, Nat.factorization_mul h0 h1]
    dsimp only [n₀, n₁, n₂, n₃, n₄]
    simp only [Finsupp.coe_add, Pi.add_apply, rangePart_factorization hn]
    by_cases hq2 : q = 2
    · subst hq2
      have h2lt : ¬ z₀ < (2 : ℝ) := by linarith
      have h2lt1 : ¬ z₁ < (2 : ℝ) := by linarith
      have h2ltD : ¬ D < (2 : ℝ) := by linarith
      simp [h2lt, h2lt1, h2ltD]
    · by_cases hle0 : (q : ℝ) ≤ z₀
      · have hgt0 : ¬ z₀ < (q : ℝ) := not_lt.mpr hle0
        have hgt1 : ¬ z₁ < (q : ℝ) := not_lt.mpr (hle0.trans hz₁)
        have hgtD : ¬ D < (q : ℝ) := not_lt.mpr ((hle0.trans hz₁).trans hD)
        simp [hq2, hle0, hgt0, hgt1, hgtD]
      · have hgt0 : z₀ < (q : ℝ) := lt_of_not_ge hle0
        by_cases hle1 : (q : ℝ) ≤ z₁
        · have hgt1 : ¬ z₁ < (q : ℝ) := not_lt.mpr hle1
          have hgtD : ¬ D < (q : ℝ) := not_lt.mpr (hle1.trans hD)
          simp [hq2, hle0, hgt0, hle1, hgt1, hgtD]
        · have hgt1 : z₁ < (q : ℝ) := lt_of_not_ge hle1
          by_cases hleD : (q : ℝ) ≤ D
          · have hgtD : ¬ D < (q : ℝ) := not_lt.mpr hleD
            simp [hq2, hle0, hgt0, hle1, hgt1, hleD, hgtD]
          · have hgtD : D < (q : ℝ) := lt_of_not_ge hleD
            simp [hq2, hle0, hgt0, hle1, hgt1, hleD, hgtD]
  have hn₀_eq : n₀ = 2 ^ (n.factorization 2) := by
    unfold n₀ rangePart
    by_cases h2 : 2 ∈ n.primeFactors
    · have hflt : n.primeFactors.filter (fun p => p = 2) = {2} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨h2, rfl⟩
      rw [hflt, Finset.prod_singleton]
    · have hflt : n.primeFactors.filter (fun p => p = 2) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hp, rfl⟩; exact h2 hp
      have hfac0 : n.factorization 2 = 0 := by
        by_contra hne0
        have hpos : 0 < n.factorization 2 := Nat.pos_of_ne_zero hne0
        exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos hpos.ne', hn⟩)
      rw [hflt, Finset.prod_empty, hfac0, pow_zero]
  have hcop01 : Nat.Coprime n₀ n₁ := rangePart_coprime hn _ _ (fun _ h => h.2.1 h.1)
  have hcop02 : Nat.Coprime n₀ n₂ := rangePart_coprime hn _ _ (fun _ h => by rcases h with ⟨rfl, h2⟩; norm_num at h2; linarith [h2.1])
  have hcop03 : Nat.Coprime n₀ n₃ := rangePart_coprime hn _ _ (fun _ h => by rcases h with ⟨rfl, h2⟩; norm_num at h2; linarith [h2.1])
  have hcop04 : Nat.Coprime n₀ n₄ := rangePart_coprime hn _ _ (fun _ h => by rcases h with ⟨rfl, h2⟩; norm_num at h2; linarith)
  have hcop12 : Nat.Coprime n₁ n₂ := rangePart_coprime hn _ _ (fun _ h => by linarith [h.1.2, h.2.1])
  have hcop13 : Nat.Coprime n₁ n₃ := rangePart_coprime hn _ _ (fun _ h => by linarith [h.1.2, h.2.1])
  have hcop14 : Nat.Coprime n₁ n₄ := rangePart_coprime hn _ _ (fun _ h => by linarith [h.1.2, h.2])
  have hcop23 : Nat.Coprime n₂ n₃ := rangePart_coprime hn _ _ (fun _ h => by linarith [h.1.2, h.2.1])
  have hcop24 : Nat.Coprime n₂ n₄ := rangePart_coprime hn _ _ (fun _ h => by linarith [h.1.2, h.2])
  have hcop34 : Nat.Coprime n₃ n₄ := rangePart_coprime hn _ _ (fun _ h => by linarith [h.1.2, h.2])
  have hcop01_2 : Nat.Coprime (n₀ * n₁) n₂ := hcop02.mul_left hcop12
  have hcop012_3 : Nat.Coprime (n₀ * n₁ * n₂) n₃ := (hcop03.mul_left hcop13).mul_left hcop23
  have hcop0123_4 : Nat.Coprime (n₀ * n₁ * n₂ * n₃) n₄ :=
    ((hcop04.mul_left hcop14).mul_left hcop24).mul_left hcop34
  have hdiv : n.divisors.card =
      n₀.divisors.card * n₁.divisors.card * n₂.divisors.card * n₃.divisors.card * n₄.divisors.card := by
    rw [hprod_eq, hcop0123_4.card_divisors_mul, hcop012_3.card_divisors_mul,
      hcop01_2.card_divisors_mul, hcop01.card_divisors_mul]
  exact ⟨hprod_eq, hn₀_eq, hdiv⟩

lemma card_divisors_large_part_le {N n D : ℕ} (hN_pos : 0 < N)
    (hN2 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 16000)) (hn0 : n ≠ 0) (hn_le : n ≤ 2 * N)
    (hD_ge : (N : ℝ) ^ ((1 : ℝ) / 8000) / 2 ≤ (D : ℝ)) :
    ((rangePart n (fun p => (D : ℝ) < (p : ℝ))).divisors.card : ℝ) ≤ (2 : ℝ) ^ 16001 := by
  set n₄ := rangePart n (fun p => (D : ℝ) < (p : ℝ))
  have hn₄_pos : 0 < n₄ := rangePart_pos n _
  have hn₄_le : n₄ ≤ 2 * N := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (rangePart_dvd hn0 _)).trans hn_le
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hbase_gt1 : (1 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 16000) := by linarith
  have hD_ge_base : (N : ℝ) ^ ((1 : ℝ) / 16000) ≤ (D : ℝ) := by
    have hsplit : (N : ℝ) ^ ((1 : ℝ) / 8000) =
        (N : ℝ) ^ ((1 : ℝ) / 16000) * (N : ℝ) ^ ((1 : ℝ) / 16000) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have h1 : (N : ℝ) ^ ((1 : ℝ) / 16000) ≤ (N : ℝ) ^ ((1 : ℝ) / 8000) / 2 := by
      rw [le_div_iff₀ (by norm_num), hsplit]
      exact mul_le_mul_of_nonneg_left hN2 (by positivity)
    exact h1.trans hD_ge
  set S : ℕ := ∑ p ∈ n₄.primeFactors, n₄.factorization p
  have hpow_le_n4 : (N : ℝ) ^ ((S : ℝ) / 16000) ≤ (n₄ : ℝ) := by
    have hprod_eq : (n₄ : ℝ) = ∏ p ∈ n₄.primeFactors, (p : ℝ) ^ (n₄.factorization p) := by
      have hnat : n₄ = ∏ p ∈ n₄.primeFactors, p ^ (n₄.factorization p) := by
        have h := Nat.prod_factorization_pow_eq_self hn₄_pos.ne'
        unfold Finsupp.prod at h
        simpa [Nat.support_factorization] using h.symm
      conv_lhs => rw [hnat]
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl (fun p _ => Nat.cast_pow p _)
    have hpow_eq : (N : ℝ) ^ ((S : ℝ) / 16000) = ((N : ℝ) ^ ((1 : ℝ) / 16000)) ^ S := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; ring
    rw [hpow_eq, hprod_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun p hp => ?_)
    have hp_gt : (D : ℝ) < (p : ℝ) := by
      have hm := (rangePart_primeFactors hn0 (fun p => (D : ℝ) < (p : ℝ))) ▸ hp
      exact (Finset.mem_filter.mp hm).2
    exact pow_le_pow_left₀ (by positivity) (hD_ge_base.trans hp_gt.le) _
  have hn4_le_pow : (n₄ : ℝ) ≤ (N : ℝ) ^ ((16001 : ℝ) / 16000) := by
    have h2N : (n₄ : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hn₄_le
    calc (n₄ : ℝ) ≤ 2 * (N : ℝ) := h2N
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 16000) * (N : ℝ) := mul_le_mul_of_nonneg_right hN2 hNpos.le
      _ = (N : ℝ) ^ ((1 : ℝ) / 16000) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((16001 : ℝ) / 16000) := by rw [← Real.rpow_add hNpos]; norm_num
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by
    by_contra hle
    have hle1 : (N : ℝ) ≤ 1 := not_lt.mp hle
    have hpow1 : (N : ℝ) ^ ((1 : ℝ) / 16000) ≤ 1 :=
      (Real.rpow_le_rpow hNpos.le hle1 (by norm_num)).trans (by norm_num)
    linarith
  have hS_le : S ≤ 16001 := by
    by_contra hgt
    have hge : (16001 : ℝ) / 16000 < (S : ℝ) / 16000 := by
      have hltS : (16001 : ℝ) < (S : ℝ) := by exact_mod_cast (lt_of_not_ge hgt)
      linarith
    have hlt : (N : ℝ) ^ ((16001 : ℝ) / 16000) < (N : ℝ) ^ ((S : ℝ) / 16000) :=
      Real.rpow_lt_rpow_of_exponent_lt hNgt1 hge
    linarith [hpow_le_n4, hn4_le_pow]
  have hcard_le : n₄.divisors.card ≤ 2 ^ S := by
    have hcd : n₄.divisors.card = ∏ p ∈ n₄.primeFactors, (n₄.factorization p + 1) := by
      have h := Nat.card_divisors hn₄_pos.ne'
      unfold Finsupp.prod at h
      simpa [Nat.support_factorization] using h
    rw [hcd, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod' (fun p _ => ?_)
    have haux : ∀ k : ℕ, k + 1 ≤ 2 ^ k := by
      intro k; induction k with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; omega
    exact haux (n₄.factorization p)
  calc (n₄.divisors.card : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by exact_mod_cast hcard_le
    _ = (2 : ℝ) ^ S := by push_cast; rfl
    _ ≤ (2 : ℝ) ^ 16001 := pow_le_pow_right₀ (by norm_num) hS_le

/-- Greedy smooth-divisor extraction: if `m > D` and every prime factor of `m` is `≤ z`,
then `m` has a divisor `d` in `(D / z, D]`. -/
lemma exists_smooth_divisor_in_interval {D : ℕ} {z : ℝ} (hD : 1 ≤ D) (hz : 1 ≤ z) :
    ∀ m : ℕ, D < m → (∀ p ∈ m.primeFactors, (p : ℝ) ≤ z) →
      ∃ d : ℕ, d ∣ m ∧ (D : ℝ) / z < (d : ℝ) ∧ d ≤ D := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm_gt hsmooth
    have hm2 : 2 ≤ m := by omega
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
    have hp_le_z : (p : ℝ) ≤ z := hsmooth p hp_mem
    set m' := m / p
    have hm_eq : m = p * m' := (Nat.mul_div_cancel' hpm).symm
    have hm'_lt : m' < m := Nat.div_lt_self (by omega) hp.one_lt
    have hm'_dvd : m' ∣ m := ⟨p, by rw [hm_eq, mul_comm]⟩
    by_cases hle : m' ≤ D
    · refine ⟨m', hm'_dvd, ?_, hle⟩
      have hm_gtR : (D : ℝ) < (m : ℝ) := by exact_mod_cast hm_gt
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hm_eqR : (m : ℝ) = (p : ℝ) * (m' : ℝ) := by exact_mod_cast hm_eq
      rw [div_lt_iff₀ (by linarith)]
      have hm'_nn : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg _
      have h1 : (p : ℝ) * (m' : ℝ) ≤ z * (m' : ℝ) := mul_le_mul_of_nonneg_right hp_le_z hm'_nn
      linarith
    · have hm'_gt : D < m' := lt_of_not_ge hle
      have hsmooth' : ∀ q ∈ m'.primeFactors, (q : ℝ) ≤ z := by
        intro q hq
        have hq_pr := Nat.prime_of_mem_primeFactors hq
        have hq_dvd := (Nat.dvd_of_mem_primeFactors hq).trans hm'_dvd
        exact hsmooth q (Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd, by omega⟩)
      obtain ⟨d, hdm', hd_lo, hd_hi⟩ := ih m' hm'_lt hm'_gt hsmooth'
      exact ⟨d, hdm'.trans hm'_dvd, hd_lo, hd_hi⟩

lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime) {s : Finset ι} {f : ι → ℕ}
    (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hpi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

/-- From a squarefree integer `m` with at least `L` prime factors, extract a squarefree divisor `d`
with exactly `L` prime factors (all inherited from `m`). -/
lemma exists_sqfree_divisor_card_eq {m L : ℕ} (hm0 : m ≠ 0) (hL : L ≤ m.primeFactors.card) :
    ∃ d : ℕ, d ∣ m ∧ Squarefree d ∧ d.primeFactors ⊆ m.primeFactors ∧ d.primeFactors.card = L := by
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hL
  set d := ∏ p ∈ S, p
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS_sub hp)
  have hd_pos : 0 < d := Finset.prod_pos (fun p hp => (hS_prime p hp).pos)
  have hd_dvd : d ∣ m :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hS_sub).trans (Nat.prod_primeFactors_dvd m)
  have hd_sq : Squarefree d := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hp2
    by_cases hpS : p ∈ S
    · have hprod_er : d = p * ∏ q ∈ S.erase p, q := (Finset.mul_prod_erase S id hpS).symm
      rw [hprod_er] at hp2
      have hp_dvd_er : p ∣ ∏ q ∈ S.erase p, q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hp2
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hp_dvd_er
      have hne : p ≠ q := (Finset.mem_erase.mp hq).1.symm
      exact hne ((Nat.prime_dvd_prime_iff_eq hp (hS_prime q (Finset.mem_erase.mp hq).2)).mp hpq)
    · have hp_dvd_d : p ∣ d := (dvd_mul_left p p).trans hp2
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hp_dvd_d
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS_prime q hq)).mp hpq
      exact hpS (heq ▸ hq)
  have hd_pf : d.primeFactors = S := by
    ext p
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hpd, _⟩
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hpd
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS_prime q hq)).mp hpq
      exact heq ▸ hq
    · intro hpS
      exact ⟨hS_prime p hpS, Finset.dvd_prod_of_mem _ hpS, hd_pos.ne'⟩
  exact ⟨d, hd_dvd, hd_sq, hd_pf ▸ hS_sub, hd_pf ▸ hS_card⟩

/-- Squarefree integer `m` has `m.divisors.card = 2 ^ m.primeFactors.card`. -/
lemma card_divisors_of_squarefree {m : ℕ} (hm0 : m ≠ 0) (hsq : Squarefree m) :
    m.divisors.card = 2 ^ m.primeFactors.card := by
  have hcd : m.divisors.card = ∏ p ∈ m.primeFactors, (m.factorization p + 1) := by
    have h := Nat.card_divisors hm0
    unfold Finsupp.prod at h
    simpa [Nat.support_factorization] using h
  rw [hcd, ← Finset.prod_const]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hge1 : 1 ≤ m.factorization p := Nat.Prime.factorization_pos_of_dvd hpr hm0 hdvd
  have hle1 : m.factorization p ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ m.factorization p := by omega
    have hp2 : p ^ 2 ∣ m := (Nat.Prime.pow_dvd_iff_le_factorization hpr hm0).mpr h2
    have hu : IsUnit p := hsq p (by simpa [sq] using hp2)
    exact hpr.ne_one (Nat.isUnit_iff.mp hu)
  omega

end

end Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares

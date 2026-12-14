import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.Distribution.LiuPan_LiuPanPrimePowerCorrection

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.Distribution.LiuPan.LiuPanPrimePowerCharacters (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped BigOperators

namespace MathlibNt.SieveTheory.LiuWeight

open Filter Finset
open AnalyticNumberTheory.Sieve
open ArithmeticFunction

open AnalyticNumberTheory.Mertens (primesUpTo mem_primesUpTo)

private lemma squarefree_eq_prod_primeFactors {n : ℕ} (hn : Squarefree n) :
    n = ∏ p ∈ n.primeFactors, p := by
  exact (Nat.prod_primeFactors_of_squarefree hn).symm

private lemma sum_powerset_prod {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℝ) :
    (∑ t ∈ s.powerset, ∏ x ∈ t, g x) = ∏ x ∈ s, (1 + g x) := by
  exact (Finset.prod_one_add s).symm

theorem sum_squarefree_prod_primeFactors_le_prod_one_add (Q : ℕ) (c : ℕ → ℝ)
    (hc : ∀ p : ℕ, p.Prime → 0 ≤ c p) :
    (∑ q ∈ (Finset.range (Q + 1)).filter Squarefree, ∏ p ∈ q.primeFactors, c p) ≤
      ∏ p ∈ primesUpTo Q, (1 + c p) := by
  classical
  have hg : Set.InjOn (fun q : ℕ => q.primeFactors)
      (↑((Finset.range (Q + 1)).filter Squarefree) : Set ℕ) := by
    intro a ha b hb hgab
    have haSq : Squarefree a := (Finset.mem_filter.mp ha).2
    have hbSq : Squarefree b := (Finset.mem_filter.mp hb).2
    calc
      a = ∏ p ∈ a.primeFactors, p := squarefree_eq_prod_primeFactors haSq
      _ = ∏ p ∈ b.primeFactors, p := by
            have hgab' : a.primeFactors = b.primeFactors := by simpa using hgab
            rw [← hgab']
      _ = b := (squarefree_eq_prod_primeFactors hbSq).symm
  have him : ((Finset.range (Q + 1)).filter Squarefree).image (fun q : ℕ => q.primeFactors) ⊆
      (primesUpTo Q).powerset := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨q, hq, rfl⟩
    rw [Finset.mem_powerset]
    intro p hp
    have hqmem : q ∈ Finset.range (Q + 1) := (Finset.mem_filter.mp hq).1
    have hqSq : Squarefree q := (Finset.mem_filter.mp hq).2
    have hq_le : q ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hqmem)
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0] at hqSq
      exact not_squarefree_zero (R := ℕ) hqSq
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ q := Nat.dvd_of_mem_primeFactors hp
    have hp_le_q : p ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq_ne) hp_dvd
    exact (mem_primesUpTo).2 ⟨hp_pr, le_trans hp_le_q hq_le⟩
  calc
    (∑ q ∈ (Finset.range (Q + 1)).filter Squarefree, ∏ p ∈ q.primeFactors, c p)
        = ∑ S ∈ ((Finset.range (Q + 1)).filter Squarefree).image (fun q : ℕ => q.primeFactors),
            ∏ p ∈ S, c p := by
          exact (Finset.sum_image (g := fun q : ℕ => q.primeFactors)
            (f := fun S : Finset ℕ => ∏ p ∈ S, c p) hg).symm
    _ ≤ ∑ S ∈ (primesUpTo Q).powerset, ∏ p ∈ S, c p := by
          exact Finset.sum_le_sum_of_subset_of_nonneg him (fun S hSt hSn => by
            exact Finset.prod_nonneg (fun p hp => hc p
              ((mem_primesUpTo.mp ((Finset.mem_powerset.mp hSt) hp)).1)))
    _ = ∏ p ∈ primesUpTo Q, (1 + c p) := by
          rw [sum_powerset_prod (primesUpTo Q) c]

theorem primeFactors_card_cast_le_log {n : ℕ} (hn : 2 ≤ n) :
   (n.primeFactors.card : ℝ) ≤
     Real.log (n : ℝ) / Real.log 2 := by
  have hpow : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
   calc
     2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, (2 : ℕ) := by
       rw [prod_const]
     _ ≤ ∏ p ∈ n.primeFactors, p := by
       exact prod_le_prod₀ (fun _ _ => by omega)
         (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hpow_le : 2 ^ n.primeFactors.card ≤ n :=
   hpow.trans (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n))
  have hcast : ((2 ^ n.primeFactors.card : ℕ) : ℝ) ≤ (n : ℝ) := by
   exact_mod_cast hpow_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  calc
   (n.primeFactors.card : ℝ) * Real.log 2 =
       Real.log (((2 ^ n.primeFactors.card : ℕ) : ℝ)) := by
     rw [show ((2 ^ n.primeFactors.card : ℕ) : ℝ) =
       (2 : ℝ) ^ n.primeFactors.card by norm_num, Real.log_pow]
   _ ≤ Real.log (n : ℝ) :=
     Real.log_le_log (by positivity) hcast

noncomputable def liuPanPrimePowerJ9Mass (Q : ℕ) : ℝ :=
  ∑ d ∈ range (Q + 1),
    (((moebius d : ℤ) : ℝ) ^ 2) * (9 : ℝ) ^ d.primeFactors.card / d

theorem liuPanPrimePowerJ9_term_squarefree (d : ℕ) (hd : Squarefree d) :
    (((moebius d : ℤ) : ℝ) ^ 2) * (9 : ℝ) ^ d.primeFactors.card / d =
      ∏ p ∈ d.primeFactors, (9 : ℝ) / p := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact not_squarefree_zero hd
  have hdprod : d = ∏ p ∈ d.primeFactors, p := by
    have hprod : d = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
      Nat.prod_primeFactors_pow_factorization hd0
    calc
      d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := hprod
      _ = ∏ p ∈ d.primeFactors, p := by
        apply prod_congr rfl
        intro p hp
        rw [Nat.factorization_eq_one_of_squarefree hd
          (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp),
          pow_one]
  have hmu : (((moebius d : ℤ) : ℝ) ^ 2) = 1 := by
    rw [← Int.cast_pow, ArithmeticFunction.moebius_sq_eq_one_of_squarefree hd]
    norm_num
  calc
    (((moebius d : ℤ) : ℝ) ^ 2) * (9 : ℝ) ^ d.primeFactors.card / d =
        (∏ p ∈ d.primeFactors, (9 : ℝ)) /
          (∏ p ∈ d.primeFactors, (p : ℝ)) := by
      rw [hmu, ← prod_const, ← Nat.cast_prod, ← hdprod]
      norm_num
    _ = ∏ p ∈ d.primeFactors, (9 : ℝ) / p := by
      rw [← prod_div_distrib]

theorem liuPanPrimePowerJ9_term_non_squarefree (d : ℕ)
    (hd : ¬Squarefree d) :
    (((moebius d : ℤ) : ℝ) ^ 2) * (9 : ℝ) ^ d.primeFactors.card / d = 0 := by
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]
  norm_num

theorem liuPanPrimePowerJ9Mass_le_prod_one_add (Q : ℕ) :
    liuPanPrimePowerJ9Mass Q ≤
      ∏ p ∈ AnalyticNumberTheory.Mertens.primesUpTo Q,
        (1 + (9 : ℝ) / p) := by
  unfold liuPanPrimePowerJ9Mass
  calc
    (∑ d ∈ range (Q + 1),
        (((moebius d : ℤ) : ℝ) ^ 2) * (9 : ℝ) ^ d.primeFactors.card / d) =
        ∑ d ∈ range (Q + 1),
          if Squarefree d then
            (((moebius d : ℤ) : ℝ) ^ 2) * (9 : ℝ) ^ d.primeFactors.card / d
          else 0 := by
      apply sum_congr rfl
      intro d hd
      by_cases hds : Squarefree d
      · rw [if_pos hds]
      · rw [if_neg hds, liuPanPrimePowerJ9_term_non_squarefree d hds]
    _ = ∑ d ∈ (range (Q + 1)).filter Squarefree,
        (((moebius d : ℤ) : ℝ) ^ 2) * (9 : ℝ) ^ d.primeFactors.card / d := by
      rw [sum_filter]
    _ = ∑ d ∈ (range (Q + 1)).filter Squarefree,
        ∏ p ∈ d.primeFactors, (9 : ℝ) / p := by
      apply sum_congr rfl
      intro d hd
      exact liuPanPrimePowerJ9_term_squarefree d (mem_filter.mp hd).2
    _ ≤ ∏ p ∈ AnalyticNumberTheory.Mertens.primesUpTo Q,
        (1 + (9 : ℝ) / p) := by
      exact sum_squarefree_prod_primeFactors_le_prod_one_add Q
        (fun p => (9 : ℝ) / p) fun p hp =>
          div_nonneg (by norm_num) (Nat.cast_nonneg p)

theorem liuPanPrimePowerJ9Mass_le_polylog :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ,
      liuPanPrimePowerJ9Mass Q ≤
        C * (Real.log (Q + 2)) ^ (9 : ℝ) := by
  classical
  obtain ⟨C₁, hC₁, hM⟩ :=
    AnalyticNumberTheory.Mertens.mertensSecond_nat
  let K : ℝ :=
    |AnalyticNumberTheory.Mertens.mertensSecondConstant| +
      C₁ / Real.log 2
  let C : ℝ :=
    max (1 / (Real.log 2) ^ (9 : ℝ)) (Real.exp (9 * K))
  have hlog2 : (0 : ℝ) < Real.log 2 :=
    Real.log_pos (by norm_num)
  have hC : 0 < C := by
    dsimp [C]
    exact lt_max_of_lt_left
      (div_pos zero_lt_one (Real.rpow_pos_of_pos hlog2 9))
  refine ⟨C, hC, ?_⟩
  intro Q
  by_cases hQ : Q ≤ 1
  · have hmass : liuPanPrimePowerJ9Mass Q ≤ 1 := by
      calc
        liuPanPrimePowerJ9Mass Q ≤
            ∏ p ∈ AnalyticNumberTheory.Mertens.primesUpTo Q,
              (1 + (9 : ℝ) / p) :=
          liuPanPrimePowerJ9Mass_le_prod_one_add Q
        _ = 1 := by
          rw [AnalyticNumberTheory.Mertens.primesUpTo_eq_empty_of_le_one hQ]
          simp
    have hQ2 : (2 : ℕ) ≤ Q + 2 := by omega
    have hlogpow :
        (Real.log 2) ^ (9 : ℝ) ≤
          (Real.log (Q + 2)) ^ (9 : ℝ) := by
      exact Real.rpow_le_rpow (le_of_lt hlog2)
        (Real.log_le_log (by norm_num) (by exact_mod_cast hQ2))
        (by norm_num)
    calc
      liuPanPrimePowerJ9Mass Q ≤ 1 := hmass
      _ = 1 / (Real.log 2) ^ (9 : ℝ) *
          (Real.log 2) ^ (9 : ℝ) := by
        field_simp [(Real.rpow_pos_of_pos hlog2 9).ne']
      _ ≤ 1 / (Real.log 2) ^ (9 : ℝ) *
          (Real.log (Q + 2)) ^ (9 : ℝ) := by
        exact mul_le_mul_of_nonneg_left hlogpow
          (div_nonneg zero_le_one
            (Real.rpow_nonneg (le_of_lt hlog2) 9))
      _ ≤ C * (Real.log (Q + 2)) ^ (9 : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (le_max_left (1 / (Real.log 2) ^ (9 : ℝ))
            (Real.exp (9 * K)))
          (Real.rpow_nonneg (Real.log_nonneg
            (by exact_mod_cast (show 1 ≤ Q + 2 by omega))) 9)
  · have hQ2 : 2 ≤ Q := by omega
    have hQ1 : (1 : ℝ) < Q := by exact_mod_cast (show 1 < Q by omega)
    have hlogQ : 0 < Real.log (Q : ℝ) := Real.log_pos hQ1
    have hM' :
        |AnalyticNumberTheory.Mertens.primeReciprocalSum Q -
          (Real.log (Real.log (Q : ℝ)) +
            AnalyticNumberTheory.Mertens.mertensSecondConstant)| ≤
          C₁ / Real.log (Q : ℝ) :=
      hM Q hQ2
    have hpRS :
        AnalyticNumberTheory.Mertens.primeReciprocalSum Q ≤
          Real.log (Real.log (Q : ℝ)) + K := by
      have hupper :
          AnalyticNumberTheory.Mertens.primeReciprocalSum Q ≤
            Real.log (Real.log (Q : ℝ)) +
              AnalyticNumberTheory.Mertens.mertensSecondConstant +
                C₁ / Real.log (Q : ℝ) := by
        linarith [(abs_le.mp hM').2]
      have hconst :
          AnalyticNumberTheory.Mertens.mertensSecondConstant ≤
            |AnalyticNumberTheory.Mertens.mertensSecondConstant| :=
        le_abs_self _
      have hquot : C₁ / Real.log (Q : ℝ) ≤ C₁ / Real.log 2 := by
        exact div_le_div_of_nonneg_left (le_of_lt hC₁) hlog2
          (Real.log_le_log (by norm_num) (by exact_mod_cast hQ2))
      dsimp [K]
      linarith
    have hsum :
        (∑ p ∈ AnalyticNumberTheory.Mertens.primesUpTo Q,
          (9 : ℝ) / p) =
          9 * AnalyticNumberTheory.Mertens.primeReciprocalSum Q := by
      unfold AnalyticNumberTheory.Mertens.primeReciprocalSum
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro p hp
      ring
    have hlogle :
        (Real.log (Q : ℝ)) ^ (9 : ℝ) ≤
          (Real.log (Q + 2)) ^ (9 : ℝ) := by
      exact Real.rpow_le_rpow (le_of_lt hlogQ)
        (Real.log_le_log (by positivity)
          (by exact_mod_cast (show Q ≤ Q + 2 by omega)))
        (by norm_num)
    have hu :
        ∀ p : ℕ, 0 ≤ (9 : ℝ) / p := fun p =>
      div_nonneg (by norm_num) (Nat.cast_nonneg p)
    calc
      liuPanPrimePowerJ9Mass Q ≤
          ∏ p ∈ AnalyticNumberTheory.Mertens.primesUpTo Q,
            (1 + (9 : ℝ) / p) :=
        liuPanPrimePowerJ9Mass_le_prod_one_add Q
      _ ≤ Real.exp
          (∑ p ∈ AnalyticNumberTheory.Mertens.primesUpTo Q,
            (9 : ℝ) / p) :=
        Real.prod_one_add_le_exp_sum
          (AnalyticNumberTheory.Mertens.primesUpTo Q) hu
      _ = Real.exp
          (9 * AnalyticNumberTheory.Mertens.primeReciprocalSum Q) := by
        rw [hsum]
      _ ≤ Real.exp (9 * (Real.log (Real.log (Q : ℝ)) + K)) := by
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hpRS (by norm_num))
      _ = Real.exp (9 * K) * (Real.log (Q : ℝ)) ^ (9 : ℝ) := by
        calc
          Real.exp (9 * (Real.log (Real.log (Q : ℝ)) + K)) =
              Real.exp (9 * Real.log (Real.log (Q : ℝ)) + 9 * K) := by
            congr 1
            ring
          _ = Real.exp (9 * Real.log (Real.log (Q : ℝ))) *
                Real.exp (9 * K) := by
            rw [Real.exp_add]
          _ = (Real.log (Q : ℝ)) ^ (9 : ℝ) * Real.exp (9 * K) := by
            rw [show 9 * Real.log (Real.log (Q : ℝ)) =
              Real.log (Real.log (Q : ℝ)) * 9 by ring,
              Real.exp_mul, Real.exp_log hlogQ]
          _ = Real.exp (9 * K) * (Real.log (Q : ℝ)) ^ (9 : ℝ) := by
            ring
      _ ≤ C * (Real.log (Q + 2)) ^ (9 : ℝ) := by
        exact mul_le_mul
          (le_max_right (1 / (Real.log 2) ^ (9 : ℝ))
            (Real.exp (9 * K)))
          hlogle
          (Real.rpow_nonneg (le_of_lt hlogQ) 9)
          (le_of_lt hC)

end MathlibNt.SieveTheory.LiuWeight

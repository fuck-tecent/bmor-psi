import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.AnalyticNumberTheory.Sieve.PanMeanValueBody
import Conjectures.EmberEdisonNumberTheory.LiLiuGoldbachS3RosserUpper.AnalyticNumberTheory.Mertens.PartialSummation
import Conjectures.EmberEdisonNumberTheory.LiLiuGoldbachS3RosserUpper.AnalyticNumberTheory.Sieve.GoldbachDensity

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source AnalyticNumberTheory.Sieve.PanMainTerm (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.Sieve

open Finset Real
open AnalyticNumberTheory.Mertens

open scoped Classical
open scoped ArithmeticFunction.Moebius

noncomputable def panMainTotientWeightedSum (Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.range (Q + 1),
    ((μ q : ℤ) : ℝ) ^ 2 * (3 : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)

private lemma squarefree_eq_prod_primeFactors {n : ℕ} (hn : Squarefree n) :
    n = ∏ p ∈ n.primeFactors, p := by
  exact (Nat.prod_primeFactors_of_squarefree hn).symm

private lemma sum_powerset_prod {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℝ) :
    (∑ t ∈ s.powerset, ∏ x ∈ t, g x) = ∏ x ∈ s, (1 + g x) := by
  exact (Finset.prod_one_add s).symm

theorem panMainTotientWeight_term_squarefree (q : ℕ) (hq : Squarefree q) :
    ((μ q : ℤ) : ℝ) ^ 2 * (3 : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ) =
      ∏ p ∈ q.primeFactors, (3 : ℝ) / ((p : ℝ) - 1) := by
  have hmu : ((μ q : ℤ) : ℝ) ^ 2 = 1 := by
    rw [← Int.cast_pow, ArithmeticFunction.moebius_sq_eq_one_of_squarefree hq]
    norm_num
  have hφ : (Nat.totient q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    rw [totient_eq_prod_primeFactors_of_squarefree hq, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    rw [Nat.cast_sub hp1]
    norm_num
  calc
    ((μ q : ℤ) : ℝ) ^ 2 * (3 : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)
        = (3 : ℝ) ^ q.primeFactors.card / (∏ p ∈ q.primeFactors, ((p : ℝ) - 1)) := by
          rw [hmu, hφ]
          norm_num
    _ = (∏ p ∈ q.primeFactors, (3 : ℝ)) / (∏ p ∈ q.primeFactors, ((p : ℝ) - 1)) := by
          rw [← Finset.prod_const]
    _ = ∏ p ∈ q.primeFactors, (3 : ℝ) / ((p : ℝ) - 1) := by
          rw [← Finset.prod_div_distrib]

theorem panMainTotientWeight_term_non_squarefree (q : ℕ) (hq : ¬ Squarefree q) :
    ((μ q : ℤ) : ℝ) ^ 2 * (3 : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ) = 0 := by
  have hmu : (μ q : ℤ) = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq
  simp [hmu]

private lemma panMainTotientWeight_term_nonneg (q : ℕ) :
    0 ≤ ((μ q : ℤ) : ℝ) ^ 2 * (3 : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ) := by
  exact div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _))
    (by positivity : (0 : ℝ) ≤ (Nat.totient q : ℝ))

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

theorem panMainTotientWeightedSum_le_prod_one_add (Q : ℕ) :
    panMainTotientWeightedSum Q ≤
      ∏ p ∈ primesUpTo Q, (1 + (3 : ℝ) / ((p : ℝ) - 1)) := by
  unfold panMainTotientWeightedSum
  calc
    (∑ q ∈ Finset.range (Q + 1),
        ((μ q : ℤ) : ℝ) ^ 2 * (3 : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ))
        = ∑ q ∈ Finset.range (Q + 1),
            if Squarefree q then
              ((μ q : ℤ) : ℝ) ^ 2 * (3 : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)
            else 0 := by
          apply Finset.sum_congr rfl
          intro q hq
          by_cases h : Squarefree q
          · rw [if_pos h]
          · rw [if_neg h]
            exact panMainTotientWeight_term_non_squarefree q h
    _ = ∑ q ∈ (Finset.range (Q + 1)).filter Squarefree,
          ((μ q : ℤ) : ℝ) ^ 2 * (3 : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ) := by
          rw [Finset.sum_filter]
    _ = ∑ q ∈ (Finset.range (Q + 1)).filter Squarefree,
          ∏ p ∈ q.primeFactors, (3 : ℝ) / ((p : ℝ) - 1) := by
          apply Finset.sum_congr rfl
          intro q hq
          exact panMainTotientWeight_term_squarefree q (Finset.mem_filter.mp hq).2
    _ ≤ ∏ p ∈ primesUpTo Q, (1 + (3 : ℝ) / ((p : ℝ) - 1)) := by
          exact sum_squarefree_prod_primeFactors_le_prod_one_add Q
            (fun p => (3 : ℝ) / ((p : ℝ) - 1)) (by
              intro p hp
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
              have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
              exact div_nonneg (by norm_num : (0 : ℝ) ≤ 3) (le_of_lt hpm1))

theorem panMainTotientWeightedSum_mono : Monotone panMainTotientWeightedSum := by
  intro Q₁ Q₂ hQ
  unfold panMainTotientWeightedSum
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hQ))
    (fun q _ _ => panMainTotientWeight_term_nonneg q)

theorem panMainTotientWeightedSum_le_polylog :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ,
      panMainTotientWeightedSum Q ≤ C * (Real.log (Q + 2)) ^ (6 : ℝ) := by
  classical
  obtain ⟨C₁, hC₁, hM⟩ := mertensSecond_nat
  let K : ℝ := |mertensSecondConstant| + C₁ / log 2
  let C : ℝ := max (4 / (log 2) ^ (6 : ℝ)) (rexp (6 * K))
  have hlg2 : (0 : ℝ) < log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hCpos : 0 < C := by
    dsimp [C]
    exact lt_max_of_lt_left (div_pos (by norm_num : (0 : ℝ) < 4) (Real.rpow_pos_of_pos hlg2 (6 : ℝ)))
  refine ⟨C, hCpos, ?_⟩
  intro Q
  by_cases hQ : Q ≤ 2
  · have hbnd : panMainTotientWeightedSum Q ≤ 4 := by
      calc
        panMainTotientWeightedSum Q ≤ panMainTotientWeightedSum 2 := panMainTotientWeightedSum_mono hQ
        _ ≤ ∏ p ∈ primesUpTo 2, (1 + (3 : ℝ) / ((p : ℝ) - 1)) := panMainTotientWeightedSum_le_prod_one_add 2
        _ = 4 := by
              have hP : primesUpTo 2 = ({2} : Finset ℕ) := by
                ext p
                constructor
                · intro hp
                  have hp_pr : p.Prime := (mem_primesUpTo.mp hp).1
                  have hp_le : p ≤ 2 := (mem_primesUpTo.mp hp).2
                  interval_cases p
                  · norm_num at hp_pr
                  · norm_num at hp_pr
                  · simp
                · intro hp
                  have hp2 : p = 2 := by simpa using hp
                  subst p
                  exact mem_primesUpTo.2 ⟨by norm_num, by norm_num⟩
              rw [hP]
              norm_num
    have hQ2 : (2 : ℕ) ≤ Q + 2 := by omega
    have hlgQ2nn : (0 : ℝ) ≤ Real.log (Q + 2) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q + 2))
    have hlogle : (log 2) ^ (6 : ℝ) ≤ (Real.log (Q + 2)) ^ (6 : ℝ) := by
      exact Real.rpow_le_rpow (le_of_lt hlg2)
        (Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hQ2))
        (by norm_num : (0 : ℝ) ≤ (6 : ℝ))
    calc
      panMainTotientWeightedSum Q ≤ 4 := hbnd
      _ = 4 / (log 2) ^ (6 : ℝ) * (log 2) ^ (6 : ℝ) := by
        have hx : (log 2) ^ (6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlg2 (6 : ℝ)).ne'
        field_simp [hx]
      _ ≤ 4 / (log 2) ^ (6 : ℝ) * (Real.log (Q + 2)) ^ (6 : ℝ) := by
        exact mul_le_mul_of_nonneg_left hlogle
          (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (le_of_lt (Real.rpow_pos_of_pos hlg2 (6 : ℝ))))
      _ ≤ C * (Real.log (Q + 2)) ^ (6 : ℝ) := by
        exact mul_le_mul_of_nonneg_right (le_max_left (4 / (log 2) ^ (6 : ℝ)) (rexp (6 * K)))
          (Real.rpow_nonneg hlgQ2nn (6 : ℝ))
  · have hQ3 : 3 ≤ Q := by omega
    have hQ2 : 2 ≤ Q := by omega
    have hQ1 : (1 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 1 < Q)
    have hlogQ : (0 : ℝ) < log (Q : ℝ) := Real.log_pos hQ1
    have hlogQnn : (0 : ℝ) ≤ log (Q : ℝ) := le_of_lt hlogQ
    have hM' : |primeReciprocalSum Q - (log (log (Q : ℝ)) + mertensSecondConstant)| ≤
        C₁ / log (Q : ℝ) := hM Q hQ2
    have hpRS : primeReciprocalSum Q ≤ log (log (Q : ℝ)) + K := by
      have hle1 : primeReciprocalSum Q ≤
          log (log (Q : ℝ)) + mertensSecondConstant + C₁ / log (Q : ℝ) := by
        linarith [(abs_le.mp hM').2]
      have hc : mertensSecondConstant ≤ |mertensSecondConstant| := le_abs_self _
      have hC : C₁ / log (Q : ℝ) ≤ C₁ / log 2 := by
        exact div_le_div_of_nonneg_left (le_of_lt hC₁) hlg2
          (Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hQ2))
      dsimp [K]
      linarith
    have hsum : (∑ p ∈ primesUpTo Q, (3 : ℝ) / ((p : ℝ) - 1)) ≤ 6 * primeReciprocalSum Q := by
      calc
        (∑ p ∈ primesUpTo Q, (3 : ℝ) / ((p : ℝ) - 1))
            ≤ ∑ p ∈ primesUpTo Q, (6 : ℝ) / (p : ℝ) := by
              apply Finset.sum_le_sum
              intro p hp
              have hp_pr : p.Prime := (mem_primesUpTo.mp hp).1
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
              have hppos : (0 : ℝ) < p := by exact_mod_cast hp_pr.pos
              have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
              rw [div_le_div_iff₀ hpm1 hppos]
              nlinarith
        _ = 6 * (∑ p ∈ primesUpTo Q, 1 / (p : ℝ)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro p hp
              ring
        _ = 6 * primeReciprocalSum Q := by
              unfold primeReciprocalSum
              rfl
    have hlgQ2nn : (0 : ℝ) ≤ Real.log (Q + 2) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q + 2))
    have hlogle : (log (Q : ℝ)) ^ (6 : ℝ) ≤ (Real.log (Q + 2)) ^ (6 : ℝ) := by
      exact Real.rpow_le_rpow hlogQnn
        (Real.log_le_log (by positivity : (0 : ℝ) < (Q : ℝ)) (by exact_mod_cast (by omega : Q ≤ Q + 2)))
        (by norm_num : (0 : ℝ) ≤ (6 : ℝ))
    calc
      panMainTotientWeightedSum Q ≤ ∏ p ∈ primesUpTo Q, (1 + (3 : ℝ) / ((p : ℝ) - 1)) :=
            panMainTotientWeightedSum_le_prod_one_add Q
      _ ≤ rexp (∑ p ∈ primesUpTo Q, (3 : ℝ) / ((p : ℝ) - 1)) := by

            rw [Real.exp_sum]
            apply Finset.prod_le_prod₀
            · intro p hp
              have hp1 : (1 : ℝ) ≤ p := by
                exact_mod_cast (mem_primesUpTo.mp hp).1.one_lt.le
              exact add_nonneg zero_le_one (div_nonneg (by norm_num) (sub_nonneg.mpr hp1))
            · intro p hp
              simpa only [add_comm] using Real.add_one_le_exp ((3 : ℝ) / ((p : ℝ) - 1))
      _ ≤ rexp (6 * primeReciprocalSum Q) := by
            exact Real.exp_le_exp.mpr hsum
      _ ≤ rexp (6 * (log (log (Q : ℝ)) + K)) := by
            exact Real.exp_le_exp.mpr (by
              have h6 : (0 : ℝ) ≤ 6 := by norm_num
              exact mul_le_mul_of_nonneg_left hpRS h6)
      _ = rexp (6 * K) * (log (Q : ℝ)) ^ (6 : ℝ) := by
            rw [mul_add, Real.exp_add, mul_comm 6 (log (log (Q : ℝ))),
              Real.exp_mul, Real.exp_log hlogQ, mul_comm]
      _ ≤ C * (Real.log (Q + 2)) ^ (6 : ℝ) := by
            exact mul_le_mul (le_max_right (4 / (log 2) ^ (6 : ℝ)) (rexp (6 * K))) hlogle
              (Real.rpow_nonneg hlogQnn (6 : ℝ)) (le_of_lt hCpos)

section PanMainSieveAbsorption_proof

open Filter

end PanMainSieveAbsorption_proof

end AnalyticNumberTheory.Sieve

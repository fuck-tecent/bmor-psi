import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace EhShiftBiasRefute

open Finset Real

noncomputable section

/-- The bilinear coefficient `c(M, i)` from `L-eh-moment-frontier-eh-shift-bias`. -/
def ehsbC (M i : ℕ) : ℝ :=
  ∑ d ∈ i.divisorsAntidiagonal,
    if M < d.1 ∧ d.1 ≤ 2 * M ∧ M < d.2 then
      (ArithmeticFunction.moebius d.1 : ℝ) * ArithmeticFunction.vonMangoldt d.2
    else 0

/-- Alternating signed sum `F(M, N) = ∑_{i=1}^N (-1)^i c(M, i)`. -/
def ehsbF (M N : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ioc 0 N, (-1 : ℝ) ^ i * ehsbC M i

/-- Shifted correlation `A(M, N, h) = ∑_{i=1}^N 1_{i+h ≤ N} c(M, i) c(M, i+h)`. -/
def ehsbA (M N h : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ioc 0 N, if i + h ≤ N then ehsbC M i * ehsbC M (i + h) else 0

/-- Elementary existence of arbitrarily large squarefree `k ≡ 7 (mod 18)` (hence odd and `9 ∣ 4k - 1`). -/
lemma exists_good_k (K : ℕ) (hK : 100 ≤ K) :
    ∃ k : ℕ, K ≤ k ∧ k % 2 = 1 ∧ k % 9 = 7 ∧ Squarefree k := by
  by_contra hnone
  push Not at hnone
  let M_set : Finset ℕ := Finset.Icc K (2 * K)
  let B_p : ℕ → Finset ℕ := fun p => M_set.filter (fun m => p ^ 2 ∣ 18 * m + 7)
  let P_hi : ℕ := Nat.sqrt (37 * K)
  -- Every `m ∈ M_set` has `18 * m + 7` non-squarefree, so some prime `p ∈ Icc 5 P_hi` has `p^2 ∣ 18*m + 7`.
  have hcover_p : M_set ⊆ ((Finset.Icc 5 P_hi).filter Nat.Prime).biUnion B_p := by
    intro m hm
    have hm1 : K ≤ m := (Finset.mem_Icc.mp hm).1
    have hm2 : m ≤ 2 * K := (Finset.mem_Icc.mp hm).2
    have hnot : ¬ Squarefree (18 * m + 7) := hnone (18 * m + 7) (by omega) (by omega) (by omega)
    rw [Nat.squarefree_iff_prime_squarefree] at hnot
    push Not at hnot
    obtain ⟨p, hp_prime, hp2⟩ := hnot
    have hp2' : p ^ 2 ∣ 18 * m + 7 := by rwa [sq]
    have hp_ne2 : p ≠ 2 := by
      intro h2; subst h2
      have : 2 ∣ 18 * m + 7 := dvd_trans (by decide : 2 ∣ 2 ^ 2) hp2'
      omega
    have hp_ne3 : p ≠ 3 := by intro h3; subst h3; omega
    have hp5 : 5 ≤ p := by
      have hp2ge : 2 ≤ p := hp_prime.two_le
      have hp_ne4 : p ≠ 4 := fun h4 => by rw [h4] at hp_prime; exact absurd hp_prime (by decide)
      omega
    have hp_le : p ≤ P_hi := by
      have hle1 : p ^ 2 ≤ 18 * m + 7 := Nat.le_of_dvd (by omega) hp2'
      exact Nat.le_sqrt.mpr (by nlinarith)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, hp_le⟩, hp_prime⟩,
      Finset.mem_filter.mpr ⟨hm, hp2'⟩⟩
  have hBp_card : ∀ p ∈ (Finset.Icc 5 P_hi).filter Nat.Prime, (B_p p).card ≤ K / p ^ 2 + 1 := by
    intro p hp
    have hp5 : 5 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp2_pos : 0 < p ^ 2 := by positivity
    have hcop : Nat.Coprime (p ^ 2) 18 := by
      have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
      have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
      have hcop2 : Nat.Coprime p 2 := hp_prime.coprime_iff_not_dvd.mpr h2
      have hcop3 : Nat.Coprime p 3 := hp_prime.coprime_iff_not_dvd.mpr h3
      have hcop18 : Nat.Coprime p 18 := by
        rw [show (18 : ℕ) = 2 * (3 * 3) by norm_num]
        exact hcop2.mul_right (hcop3.mul_right hcop3)
      exact hcop18.pow_left 2
    have hmaps : Set.MapsTo (fun m => (m - K) / p ^ 2) (B_p p) (Finset.range (K / p ^ 2 + 1)) := by
      intro m hm
      have hm_le : m ≤ 2 * K := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      have hsub : m - K ≤ K := by omega
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hsub))
    have hinj : Set.InjOn (fun m => (m - K) / p ^ 2) (B_p p) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have h1K : K ≤ m₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).1
      have h2K : K ≤ m₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1).1
      have hd1 : p ^ 2 ∣ 18 * m₁ + 7 := (Finset.mem_filter.mp hm₁).2
      have hd2 : p ^ 2 ∣ 18 * m₂ + 7 := (Finset.mem_filter.mp hm₂).2
      wlog hle : m₁ ≤ m₂ generalizing m₁ m₂
      · exact (this hm₂ hm₁ heq.symm h2K h1K hd2 hd1 (by omega)).symm
      have hdiff18 : p ^ 2 ∣ 18 * (m₂ - m₁) := by
        have heq1 : (18 * m₂ + 7) - (18 * m₁ + 7) = 18 * (m₂ - m₁) := by omega
        rw [← heq1]
        exact Nat.dvd_sub hd2 hd1
      have hdiff : p ^ 2 ∣ (m₂ - m₁) := hcop.dvd_of_dvd_mul_left hdiff18
      rcases hdiff with ⟨q, hq⟩
      have hdiv_lt : m₂ - m₁ < p ^ 2 := by
        have hqeq : (m₁ - K) / p ^ 2 = (m₂ - K) / p ^ 2 := heq
        have h1 : p ^ 2 * ((m₂ - K) / p ^ 2) ≤ m₁ - K := by
          rw [← hqeq]
          exact Nat.mul_div_le (m₁ - K) (p ^ 2)
        have h2 : m₂ - K < p ^ 2 * ((m₂ - K) / p ^ 2) + p ^ 2 := by
          have hdm := Nat.div_add_mod (m₂ - K) (p ^ 2)
          have hml := Nat.mod_lt (m₂ - K) hp2_pos
          linarith
        omega
      have hq0 : q = 0 := by
        rcases Nat.eq_zero_or_pos q with rfl | hqp
        · rfl
        · nlinarith
      rw [hq0, mul_zero] at hq
      omega
    have hle := Finset.card_le_card_of_injOn _ hmaps hinj
    rwa [Finset.card_range] at hle
  have hcard_le : M_set.card ≤ ∑ p ∈ (Finset.Icc 5 P_hi).filter Nat.Prime, (K / p ^ 2 + 1) :=
    (Finset.card_le_card hcover_p).trans ((Finset.card_biUnion_le).trans (Finset.sum_le_sum hBp_card))
  have hcard_M : M_set.card = K + 1 := by
    unfold M_set; rw [Nat.card_Icc]; omega
  -- Bound the sum in `ℝ` by `K / 4 + P_hi`:
  have hsum_real : ((M_set.card : ℕ) : ℝ) ≤ (K : ℝ) / 4 + (P_hi : ℝ) := by
    have h1 : ((M_set.card : ℕ) : ℝ) ≤ ∑ p ∈ (Finset.Icc 5 P_hi).filter Nat.Prime, ((K / p ^ 2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    have h2 : (∑ p ∈ (Finset.Icc 5 P_hi).filter Nat.Prime, ((K / p ^ 2 + 1 : ℕ) : ℝ)) ≤
        ∑ p ∈ Finset.Icc 5 P_hi, ((K : ℝ) / (p : ℝ) ^ 2 + 1) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans ?_
      refine Finset.sum_le_sum (fun p hp => ?_)
      push_cast
      have hdiv : ((K / p ^ 2 : ℕ) : ℝ) ≤ (K : ℝ) / (p : ℝ) ^ 2 := by
        have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by
          have : 5 ≤ p := (Finset.mem_Icc.mp hp).1
          positivity
        rw [le_div_iff₀ hp2]
        exact_mod_cast Nat.div_mul_le_self K (p ^ 2)
      linarith
    have htel : (∑ p ∈ Finset.Icc 5 P_hi, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 / 4 := by
      by_cases hP5 : P_hi < 5
      · rw [Finset.Icc_eq_empty (by omega)]; norm_num
      · have htele_step : ∀ p ∈ Finset.Icc 5 P_hi, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ) := by
          intro p hp
          have hp5 : 5 ≤ p := (Finset.mem_Icc.mp hp).1
          have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
          have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by omega)
          have heq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ p)
          rw [heq, div_sub_div _ _ (by linarith) hp0.ne', one_mul, mul_one,
            show (p : ℝ) - ((p : ℝ) - 1) = 1 by ring]
          refine div_le_div_of_nonneg_left zero_le_one (by nlinarith) (by nlinarith)
        calc (∑ p ∈ Finset.Icc 5 P_hi, (1 : ℝ) / (p : ℝ) ^ 2)
            ≤ ∑ p ∈ Finset.Icc 5 P_hi, (1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ)) := Finset.sum_le_sum htele_step
          _ = 1 / (4 : ℝ) - 1 / (P_hi : ℝ) := by
              let emb5 : ℕ ↪ ℕ := ⟨fun j => j + 5, fun _ _ h => by dsimp only at h; omega⟩
              have hemb5 : ∀ j, emb5 j = j + 5 := fun _ => rfl
              have hrange : Finset.Icc 5 P_hi = (Finset.range (P_hi - 4)).map emb5 := by
                ext p; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
                constructor
                · intro ⟨h1, h2⟩; exact ⟨p - 5, by omega, by rw [hemb5]; omega⟩
                · rintro ⟨j, hj, rfl⟩; rw [hemb5]; omega
              rw [hrange, Finset.sum_map]
              have hrew : (∑ j ∈ Finset.range (P_hi - 4), (1 / ((emb5 j - 1 : ℕ) : ℝ) - 1 / ((emb5 j : ℕ) : ℝ))) =
                  ∑ j ∈ Finset.range (P_hi - 4), (1 / ((j + 4 : ℕ) : ℝ) - 1 / (((j + 1) + 4 : ℕ) : ℝ)) :=
                Finset.sum_congr rfl (fun j _ => by
                  rw [hemb5, show j + 5 - 1 = j + 4 by omega, show (j + 1) + 4 = j + 5 by omega])
              rw [hrew, Finset.sum_range_sub' (fun j : ℕ => 1 / ((j + 4 : ℕ) : ℝ)) (P_hi - 4)]
              have h4 : P_hi - 4 + 4 = P_hi := by omega
              rw [zero_add, h4]; norm_num
          _ ≤ 1 / 4 := by linarith [show (0 : ℝ) ≤ 1 / (P_hi : ℝ) by positivity]
    have h3 : (∑ p ∈ Finset.Icc 5 P_hi, ((K : ℝ) / (p : ℝ) ^ 2 + 1)) ≤ (K : ℝ) / 4 + (P_hi : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      have hKsum : (∑ p ∈ Finset.Icc 5 P_hi, (K : ℝ) / (p : ℝ) ^ 2) =
          (K : ℝ) * ∑ p ∈ Finset.Icc 5 P_hi, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun p _ => by ring)
      rw [hKsum]
      have hcard_le_P : ((P_hi + 1 - 5 : ℕ) : ℝ) ≤ (P_hi : ℝ) := by exact_mod_cast (show P_hi + 1 - 5 ≤ P_hi by omega)
      have hK_le : (K : ℝ) * (∑ p ∈ Finset.Icc 5 P_hi, (1 : ℝ) / (p : ℝ) ^ 2) ≤ (K : ℝ) * (1 / 4) :=
        mul_le_mul_of_nonneg_left htel (Nat.cast_nonneg K)
      linarith
    exact h1.trans (h2.trans h3)
  rw [hcard_M] at hsum_real
  push_cast at hsum_real
  have hP_sq : (P_hi : ℝ) ^ 2 ≤ 37 * (K : ℝ) := by
    have : P_hi * P_hi ≤ 37 * K := Nat.sqrt_le (37 * K)
    have hr : (P_hi : ℝ) * (P_hi : ℝ) ≤ 37 * (K : ℝ) := by exact_mod_cast this
    linarith [sq (P_hi : ℝ)]
  have hK_real : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  nlinarith only [hsum_real, hP_sq, hK_real]

/-- For `k ≥ 2` odd with `k % 9 = 7`, the difference `ehsbC (2k-1) i - ehsbC (2k) i` collapses to `d₁ = 2k`. -/
lemma ehsbC_diff_eq {k : ℕ} (hk2 : 2 ≤ k) (hodd : k % 2 = 1) (hmod9 : k % 9 = 7) (i : ℕ) :
    ehsbC (2 * k - 1) i - ehsbC (2 * k) i =
      if 2 * k ∣ i ∧ 2 * k ≤ i / (2 * k) then
        (ArithmeticFunction.moebius (2 * k) : ℝ) * ArithmeticFunction.vonMangoldt (i / (2 * k))
      else 0 := by
  unfold ehsbC
  rw [← Finset.sum_sub_distrib]
  have hmu_4k : ArithmeticFunction.moebius (4 * k) = 0 := by
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
    intro hsf
    have h4 : 2 * 2 ∣ 4 * k := ⟨k, by ring⟩
    exact absurd (hsf 2 h4) (by decide)
  have hmu_4k1 : ArithmeticFunction.moebius (4 * k - 1) = 0 := by
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
    intro hsf
    have h9 : 3 * 3 ∣ 4 * k - 1 := by omega
    exact absurd (hsf 3 h9) (by decide)
  have hlam_2k : ArithmeticFunction.vonMangoldt (2 * k) = 0 := by
    rw [ArithmeticFunction.vonMangoldt_apply]
    split_ifs with hpp
    · exfalso
      rcases hpp with ⟨p, m, hp, hm, hpm⟩
      have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp
      have h2dvd : 2 ∣ p ^ m := by rw [hpm]; exact dvd_mul_right 2 k
      have hp2 : p = 2 := by
        have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
        exact ((Nat.dvd_prime hp_nat).mp h2p).resolve_left (by decide) |>.symm
      subst hp2
      have hk_dvd : k ∣ 2 ^ m := by rw [hpm]; exact dvd_mul_left k 2
      have hodd_k : Nat.Coprime k 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
      have hcop : Nat.Coprime k (2 ^ m) := hodd_k.pow_right m
      have hk1 : k = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_right (by simpa using hk_dvd))
      omega
    · rfl
  have hterm : ∀ d ∈ i.divisorsAntidiagonal,
      (if 2 * k - 1 < d.1 ∧ d.1 ≤ 2 * (2 * k - 1) ∧ 2 * k - 1 < d.2 then
        (ArithmeticFunction.moebius d.1 : ℝ) * ArithmeticFunction.vonMangoldt d.2 else 0) -
      (if 2 * k < d.1 ∧ d.1 ≤ 2 * (2 * k) ∧ 2 * k < d.2 then
        (ArithmeticFunction.moebius d.1 : ℝ) * ArithmeticFunction.vonMangoldt d.2 else 0) =
      if d.1 = 2 * k ∧ 2 * k ≤ d.2 then
        (ArithmeticFunction.moebius (2 * k) : ℝ) * ArithmeticFunction.vonMangoldt d.2 else 0 := by
    intro d _
    by_cases h1 : d.1 = 2 * k
    · by_cases h2 : 2 * k ≤ d.2
      · have hc1 : 2 * k - 1 < d.1 ∧ d.1 ≤ 2 * (2 * k - 1) ∧ 2 * k - 1 < d.2 := by omega
        have hc2 : ¬ (2 * k < d.1 ∧ d.1 ≤ 2 * (2 * k) ∧ 2 * k < d.2) := by omega
        rw [ite_eq_left hc1, ite_eq_right hc2, ite_eq_left ⟨h1, h2⟩, h1, sub_zero]
      · have hc1 : ¬ (2 * k - 1 < d.1 ∧ d.1 ≤ 2 * (2 * k - 1) ∧ 2 * k - 1 < d.2) := by omega
        have hc2 : ¬ (2 * k < d.1 ∧ d.1 ≤ 2 * (2 * k) ∧ 2 * k < d.2) := by omega
        rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right (fun h => h2 h.2), sub_zero]
    · by_cases h4k : d.1 = 4 * k
      · rw [h4k, hmu_4k, Int.cast_zero, zero_mul, ite_self, ite_self, sub_zero, ite_eq_right (by omega)]
      · by_cases h4k1 : d.1 = 4 * k - 1
        · rw [h4k1, hmu_4k1, Int.cast_zero, zero_mul, ite_self, ite_self, sub_zero, ite_eq_right (by omega)]
        · by_cases hd2 : d.2 = 2 * k
          · rw [hd2, hlam_2k, mul_zero, ite_self, ite_self, sub_zero, ite_eq_right (fun h => h1 h.1)]
          · have hiff : (2 * k - 1 < d.1 ∧ d.1 ≤ 2 * (2 * k - 1) ∧ 2 * k - 1 < d.2) ↔
                (2 * k < d.1 ∧ d.1 ≤ 2 * (2 * k) ∧ 2 * k < d.2) := by omega
            simp [h1, hiff]
  rw [Finset.sum_congr rfl hterm]
  by_cases hcond : 2 * k ∣ i ∧ 2 * k ≤ i / (2 * k)
  · rcases hcond with ⟨hdvd, hge⟩
    have hi0 : i ≠ 0 := by
      intro h0; subst h0; simp at hge; omega
    have hmem : (2 * k, i / (2 * k)) ∈ i.divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hdvd, hi0⟩
    rw [ite_eq_left ⟨hdvd, hge⟩]
    rw [Finset.sum_eq_single (2 * k, i / (2 * k))]
    · simp [hge]
    · intro d hd hne
      have hmul : d.1 * d.2 = i := (Nat.mem_divisorsAntidiagonal.mp hd).1
      have hne1 : d.1 ≠ 2 * k := by
        intro heq1
        have heq2 : d.2 = i / (2 * k) := by
          rw [← hmul, heq1, Nat.mul_div_cancel_left _ (by omega)]
        exact hne (Prod.ext heq1 heq2)
      simp [hne1]
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero (fun d hd => ?_)
    have hmul : d.1 * d.2 = i := (Nat.mem_divisorsAntidiagonal.mp hd).1
    have hnot : ¬ (d.1 = 2 * k ∧ 2 * k ≤ d.2) := by
      rintro ⟨heq1, hge2⟩
      have hdvd : 2 * k ∣ i := ⟨d.2, by rw [← hmul, heq1]⟩
      have hdiv : i / (2 * k) = d.2 := by rw [← hmul, heq1, Nat.mul_div_cancel_left _ (by omega)]
      exact hcond ⟨hdvd, by omega⟩
    simp [hnot]

/-- Lower bound on `|F(2k-1, X-1) - F(2k, X)|` for `X = 4 * (2k)^4`. -/
lemma ehsbF_jump_ge {k : ℕ} (hk : 100 ≤ k) (hodd : k % 2 = 1) (hmod9 : k % 9 = 7) (hsf : Squarefree k) :
    let X := 4 * (2 * k) ^ 4
    ((2 * k : ℕ) : ℝ) ^ 3 / 2 ≤ |ehsbF (2 * k - 1) (X - 1) - ehsbF (2 * k) X| := by
  intro X
  have h2k_pos_nat : 0 < 2 * k := by omega
  have h2k_pow3 : 2 * k ≤ (2 * k) ^ 3 := Nat.le_self_pow (by decide) (2 * k)
  have h2k_pow4 : 2 * k ≤ (2 * k) ^ 4 := Nat.le_self_pow (by decide) (2 * k)
  have hXpos : 1 ≤ X := by unfold X; omega
  have hF_diff : ehsbF (2 * k - 1) X - ehsbF (2 * k) X =
      (ArithmeticFunction.moebius (2 * k) : ℝ) *
        (Chebyshev.psi (4 * (2 * k) ^ 3 : ℕ) - Chebyshev.psi (2 * k - 1 : ℕ)) := by
    unfold ehsbF
    rw [← Finset.sum_sub_distrib]
    have hstep : ∀ i ∈ Finset.Ioc 0 X,
        (-1 : ℝ) ^ i * ehsbC (2 * k - 1) i - (-1 : ℝ) ^ i * ehsbC (2 * k) i =
        if 2 * k ∣ i ∧ 2 * k ≤ i / (2 * k) then
          (ArithmeticFunction.moebius (2 * k) : ℝ) * ArithmeticFunction.vonMangoldt (i / (2 * k))
        else 0 := by
      intro i _
      rw [← mul_sub, ehsbC_diff_eq (by omega) hodd hmod9 i]
      split_ifs with h
      · have heven : Even i := by
          rcases h.1 with ⟨m, rfl⟩
          exact ⟨k * m, by ring⟩
        rw [heven.neg_one_pow, one_mul]
      · simp
    rw [Finset.sum_congr rfl hstep]
    -- Reindex multiples `i = 2*k * q` with `2*k ≤ q ≤ 4 * (2*k)^3`!
    have hbij : (∑ i ∈ Finset.Ioc 0 X,
        if 2 * k ∣ i ∧ 2 * k ≤ i / (2 * k) then
          (ArithmeticFunction.moebius (2 * k) : ℝ) * ArithmeticFunction.vonMangoldt (i / (2 * k))
        else 0) =
        ∑ q ∈ Finset.Ioc (2 * k - 1) (4 * (2 * k) ^ 3),
          (ArithmeticFunction.moebius (2 * k) : ℝ) * ArithmeticFunction.vonMangoldt q := by
      rw [← Finset.sum_filter]
      let emb : ℕ ↪ ℕ := ⟨fun q => 2 * k * q, fun _ _ h => Nat.eq_of_mul_eq_mul_left h2k_pos_nat h⟩
      have hset : (Finset.Ioc 0 X).filter (fun i => 2 * k ∣ i ∧ 2 * k ≤ i / (2 * k)) =
          (Finset.Ioc (2 * k - 1) (4 * (2 * k) ^ 3)).map emb := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_map]
        constructor
        · rintro ⟨⟨hi0, hiX⟩, ⟨q, rfl⟩, hqge⟩
          have hqeq : 2 * k * q / (2 * k) = q := Nat.mul_div_cancel_left q h2k_pos_nat
          rw [hqeq] at hqge
          have hXeq : X = 2 * k * (4 * (2 * k) ^ 3) := by unfold X; ring
          have hqle : q ≤ 4 * (2 * k) ^ 3 := by
            rw [hXeq] at hiX
            exact Nat.le_of_mul_le_mul_left hiX h2k_pos_nat
          exact ⟨q, ⟨by omega, hqle⟩, rfl⟩
        · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
          have hXeq : X = 2 * k * (4 * (2 * k) ^ 3) := by unfold X; ring
          have hemb : emb q = 2 * k * q := rfl
          rw [hemb]
          refine ⟨⟨Nat.mul_pos h2k_pos_nat (by omega), by rw [hXeq]; exact Nat.mul_le_mul_left (2 * k) hq2⟩,
            dvd_mul_right (2 * k) q, ?_⟩
          rw [Nat.mul_div_cancel_left q h2k_pos_nat]; omega
      rw [hset, Finset.sum_map]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      have hemb : emb q = 2 * k * q := rfl
      rw [hemb, Nat.mul_div_cancel_left q h2k_pos_nat]
    rw [hbij, ← Finset.mul_sum]
    congr 1
    unfold Chebyshev.psi
    rw [Nat.floor_natCast, Nat.floor_natCast]
    have hsplit : Finset.Ioc 0 (4 * (2 * k) ^ 3) =
        Finset.Ioc 0 (2 * k - 1) ∪ Finset.Ioc (2 * k - 1) (4 * (2 * k) ^ 3) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Ioc 0 (2 * k - 1)) (Finset.Ioc (2 * k - 1) (4 * (2 * k) ^ 3)) := by
      rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    ring
  have hmu_abs : |(ArithmeticFunction.moebius (2 * k) : ℝ)| = 1 := by
    have hcop : Nat.Coprime 2 k := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
    have hsf2k : Squarefree (2 * k) :=
      (Nat.squarefree_mul hcop).mpr ⟨Nat.squarefree_two, hsf⟩
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsf2k]
    simp
  have hpsi_lo : 2 * ((2 * k : ℕ) : ℝ) ^ 3 ≤ Chebyshev.psi (4 * (2 * k) ^ 3 : ℕ) := by
    have hge := Chebyshev.psi_ge_of_seven_le (n := 4 * (2 * k) ^ 3) (by omega)
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hcast : ((4 * (2 * k) ^ 3 : ℕ) : ℝ) = 4 * ((2 * k : ℕ) : ℝ) ^ 3 := by push_cast; ring
    have hstep : 2 * ((2 * k : ℕ) : ℝ) ^ 3 ≤ ((4 * (2 * k) ^ 3 : ℕ) : ℝ) * Real.log 2 := by
      rw [hcast]
      have hnn : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ) ^ 3 := by positivity
      nlinarith
    exact hstep.trans hge
  have hpsi_hi : Chebyshev.psi (2 * k - 1 : ℕ) ≤ 10 * ((2 * k : ℕ) : ℝ) := by
    have hle := Chebyshev.psi_le_const_mul_self (x := ((2 * k - 1 : ℕ) : ℝ)) (Nat.cast_nonneg _)
    have hlog4 : Real.log 4 < 2 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h2 : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
      rwa [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at h2
    have hsub : ((2 * k - 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (show 2 * k - 1 ≤ 2 * k by omega)
    nlinarith
  -- Bound the single endpoint term `|ehsbC (2*k - 1) X|`:
  have hcX_le : |ehsbC (2 * k - 1) X| ≤ ((2 * k : ℕ) : ℝ) * Real.log (X : ℝ) := by
    unfold ehsbC
    let P : ℕ × ℕ → Prop := fun d => 2 * k - 1 < d.1 ∧ d.1 ≤ 2 * (2 * k - 1) ∧ 2 * k - 1 < d.2
    have h1 : |∑ d ∈ X.divisorsAntidiagonal,
          if P d then (ArithmeticFunction.moebius d.1 : ℝ) * ArithmeticFunction.vonMangoldt d.2 else 0| ≤
        ∑ d ∈ X.divisorsAntidiagonal,
          |if P d then (ArithmeticFunction.moebius d.1 : ℝ) * ArithmeticFunction.vonMangoldt d.2 else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    have hcard : (X.divisorsAntidiagonal.filter P).card ≤ 2 * k := by
      have hle := Finset.card_le_card_of_injOn (s := X.divisorsAntidiagonal.filter P)
        (t := Finset.Ioc (2 * k - 1) (2 * (2 * k - 1))) Prod.fst
        (fun d hd => by
          have hc := (Finset.mem_filter.mp hd).2
          exact Finset.mem_Ioc.mpr ⟨hc.1, hc.2.1⟩)
        (fun d₁ hd₁ d₂ hd₂ heq => by
          have hm1 : d₁.1 * d₁.2 = X := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hd₁).1).1
          have hm2 : d₂.1 * d₂.2 = X := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hd₂).1).1
          have hp1 : 0 < d₁.1 := by have := (Finset.mem_filter.mp hd₁).2.1; omega
          exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp1 (by rw [hm1, ← hm2, heq])))
      rw [Nat.card_Ioc] at hle; omega
    have hfilt : (∑ d ∈ X.divisorsAntidiagonal,
        |if P d then (ArithmeticFunction.moebius d.1 : ℝ) * ArithmeticFunction.vonMangoldt d.2 else 0|) ≤
        ∑ _d ∈ X.divisorsAntidiagonal.filter P, Real.log (X : ℝ) := by
      have heq_f : (∑ d ∈ X.divisorsAntidiagonal,
          |if P d then (ArithmeticFunction.moebius d.1 : ℝ) * ArithmeticFunction.vonMangoldt d.2 else 0|) =
          ∑ d ∈ X.divisorsAntidiagonal.filter P,
            |(ArithmeticFunction.moebius d.1 : ℝ) * ArithmeticFunction.vonMangoldt d.2| := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun d _ => by split_ifs <;> simp)
      rw [heq_f]
      refine Finset.sum_le_sum (fun d hd => ?_)
      have hc := (Finset.mem_filter.mp hd).2
      have hmul : d.1 * d.2 = X := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hd).1).1
      have hd2_le : d.2 ≤ X := by rw [← hmul]; exact Nat.le_mul_of_pos_left d.2 (by omega)
      rw [abs_mul]
      have hmu1 : |(ArithmeticFunction.moebius d.1 : ℝ)| ≤ 1 := by
        have : |ArithmeticFunction.moebius d.1| ≤ 1 := by
          by_cases hsf' : Squarefree d.1
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf']; simp
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf']; simp
        exact_mod_cast this
      have hlam_le : |ArithmeticFunction.vonMangoldt d.2| ≤ Real.log (X : ℝ) := by
        rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast (show 0 < d.2 by omega)) (by exact_mod_cast hd2_le))
      exact (mul_le_mul hmu1 hlam_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    refine h1.trans (hfilt.trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg (by exact_mod_cast hXpos))
  -- Compare `ehsbF (2k-1) (X-1)` with `ehsbF (2k-1) X`:
  have hF_step : ehsbF (2 * k - 1) X = ehsbF (2 * k - 1) (X - 1) + (-1 : ℝ) ^ X * ehsbC (2 * k - 1) X := by
    unfold ehsbF
    have hset : Finset.Ioc 0 X = insert X (Finset.Ioc 0 (X - 1)) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp), add_comm]
  have hlogX_le : Real.log (X : ℝ) ≤ 5 * ((2 * k : ℕ) : ℝ) := by
    have hXeq : (X : ℝ) = 4 * ((2 * k : ℕ) : ℝ) ^ 4 := by unfold X; push_cast; ring
    have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
    rw [hXeq, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
    have hlog4 : Real.log 4 < 2 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h2 : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
      rwa [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at h2
    have hlog_le : Real.log ((2 * k : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) :=
      (Real.log_le_sub_one_of_pos h2k_pos).trans (by linarith)
    have h2k200 : (200 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (show 200 ≤ 2 * k by omega)
    nlinarith
  have htri : |ehsbF (2 * k - 1) X - ehsbF (2 * k) X| - |ehsbC (2 * k - 1) X| ≤
      |ehsbF (2 * k - 1) (X - 1) - ehsbF (2 * k) X| := by
    have heq : (ehsbF (2 * k - 1) (X - 1) - ehsbF (2 * k) X) =
        (ehsbF (2 * k - 1) X - ehsbF (2 * k) X) - (-1 : ℝ) ^ X * ehsbC (2 * k - 1) X := by
      linarith [hF_step]
    rw [heq]
    have h1 := abs_sub_abs_le_abs_sub (ehsbF (2 * k - 1) X - ehsbF (2 * k) X) ((-1 : ℝ) ^ X * ehsbC (2 * k - 1) X)
    rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h1
  have habs_diff : 2 * ((2 * k : ℕ) : ℝ) ^ 3 - 10 * ((2 * k : ℕ) : ℝ) ≤ |ehsbF (2 * k - 1) X - ehsbF (2 * k) X| := by
    rw [hF_diff, abs_mul, hmu_abs, one_mul]
    exact (by linarith : 2 * ((2 * k : ℕ) : ℝ) ^ 3 - 10 * ((2 * k : ℕ) : ℝ) ≤
      Chebyshev.psi (4 * (2 * k) ^ 3 : ℕ) - Chebyshev.psi (2 * k - 1 : ℕ)).trans (le_abs_self _)
  have h2k200 : (200 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (show 200 ≤ 2 * k by omega)
  have hcX_le2 : |ehsbC (2 * k - 1) X| ≤ 5 * ((2 * k : ℕ) : ℝ) ^ 2 := by
    nlinarith [hcX_le, hlogX_le]
  nlinarith only [htri, habs_diff, hcX_le2, h2k200]

/-- Exact algebraic square identity relating `F(M, N)^2` to `∑ c^2` and `∑ (-1)^h A(M, N, h)`. -/
lemma ehsbF_sq_eq (M N : ℕ) :
    (ehsbF M N) ^ 2 =
      (∑ i ∈ Finset.Ioc 0 N, (ehsbC M i) ^ 2) +
      2 * ∑ h ∈ Finset.Ioc 0 N, (-1 : ℝ) ^ h * ehsbA M N h := by
  let S := Finset.Ioc 0 N
  let f : ℕ → ℝ := fun i => (-1 : ℝ) ^ i * ehsbC M i
  have hsq : (ehsbF M N) ^ 2 = ∑ i ∈ S, ∑ j ∈ S, f i * f j := by
    unfold ehsbF; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
  have hsplit : (∑ i ∈ S, ∑ j ∈ S, f i * f j) =
      (∑ i ∈ S, f i * f i) +
      (∑ i ∈ S, ∑ j ∈ S, if i < j then f i * f j else 0) +
      (∑ i ∈ S, ∑ j ∈ S, if j < i then f i * f j else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hdiag : f i * f i = ∑ j ∈ S, if i = j then f i * f j else 0 := by
      rw [Finset.sum_ite_eq S i (fun j => f i * f j), ite_eq_left hi]
    rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt.ne, hlt, not_lt.mpr hlt.le]
    · simp
    · simp [hgt.ne', hgt, not_lt.mpr hgt.le]
  have hsym : (∑ i ∈ S, ∑ j ∈ S, if j < i then f i * f j else 0) =
      ∑ i ∈ S, ∑ j ∈ S, if i < j then f i * f j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring))
  have hdiag_eq : (∑ i ∈ S, f i * f i) = ∑ i ∈ S, (ehsbC M i) ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp only [f]
    calc ((-1 : ℝ) ^ i * ehsbC M i) * ((-1 : ℝ) ^ i * ehsbC M i)
        = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) * (ehsbC M i) ^ 2 := by ring
      _ = ((-1 : ℝ) * (-1 : ℝ)) ^ i * (ehsbC M i) ^ 2 := by rw [← mul_pow]
      _ = (ehsbC M i) ^ 2 := by norm_num
  have hlt_eq : (∑ i ∈ S, ∑ j ∈ S, if i < j then f i * f j else 0) =
      ∑ h ∈ S, (-1 : ℝ) ^ h * ehsbA M N h := by
    have h1 : ∀ i ∈ S, (∑ j ∈ S, if i < j then f i * f j else 0) =
        ∑ h ∈ S, if i + h ≤ N then (-1 : ℝ) ^ h * (ehsbC M i * ehsbC M (i + h)) else 0 := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Ioc.mp hi).1
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_nbij (fun j => j - i) ?_ ?_ ?_ ?_
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjS, hij⟩
        have hjN : j ≤ N := (Finset.mem_Ioc.mp hjS).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1' := (Finset.mem_filter.mp hj₁).2
        have h2' := (Finset.mem_filter.mp hj₂).2
        dsimp only at heq; omega
      · intro h hh
        rcases Finset.mem_filter.mp hh with ⟨hhS, hih⟩
        have hh1 : 1 ≤ h := (Finset.mem_Ioc.mp hhS).1
        refine ⟨i + h, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hih⟩, by omega⟩, ?_⟩
        dsimp only; omega
      · intro j hj
        have hij : i < j := (Finset.mem_filter.mp hj).2
        have hj_eq : i + (j - i) = j := by omega
        dsimp only [f]
        rw [hj_eq, show (-1 : ℝ) ^ j = (-1 : ℝ) ^ i * (-1 : ℝ) ^ (j - i) by rw [← pow_add, hj_eq]]
        have hsq1 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by rw [← mul_pow]; norm_num
        calc (-1 : ℝ) ^ i * ehsbC M i * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ (j - i) * ehsbC M j)
            = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) * ((-1 : ℝ) ^ (j - i) * (ehsbC M i * ehsbC M j)) := by ring
          _ = (-1 : ℝ) ^ (j - i) * (ehsbC M i * ehsbC M j) := by rw [hsq1, one_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    unfold ehsbA; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by split_ifs <;> ring)
  rw [hsq, hsplit, hsym, hdiag_eq, hlt_eq]
  ring

/-- Elementary `L²` bound on `ehsbC M i`: `∑_{i=1}^N c(M, i)^2 ≤ M * N * (log N)^2`. -/
lemma ehsbC_sq_sum_le {M N : ℕ} (hM : 1 ≤ M) (hN : 2 ≤ N) :
    (∑ i ∈ Finset.Ioc 0 N, (ehsbC M i) ^ 2) ≤ (M : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hpt : ∀ i ∈ Finset.Ioc 0 N, (ehsbC M i) ^ 2 ≤
      (M : ℝ) * (Real.log (N : ℝ)) ^ 2 * ∑ d₁ ∈ Finset.Ioc M (2 * M), if d₁ ∣ i then (1 : ℝ) else 0 := by
    intro i hi
    have hi0 : 0 < i := (Finset.mem_Ioc.mp hi).1
    have hiN : i ≤ N := (Finset.mem_Ioc.mp hi).2
    have hrewrite : |ehsbC M i| ≤ Real.log (N : ℝ) * ∑ d₁ ∈ Finset.Ioc M (2 * M), if d₁ ∣ i then (1 : ℝ) else 0 := by
      unfold ehsbC
      let Q : ℕ × ℕ → Prop := fun d => M < d.1 ∧ d.1 ≤ 2 * M ∧ M < d.2
      have h1 : |∑ d ∈ i.divisorsAntidiagonal,
            if Q d then (ArithmeticFunction.moebius d.1 : ℝ) * ArithmeticFunction.vonMangoldt d.2 else 0| ≤
          ∑ d ∈ i.divisorsAntidiagonal.filter Q, Real.log (N : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have heq_f : (∑ d ∈ i.divisorsAntidiagonal,
            |if Q d then (ArithmeticFunction.moebius d.1 : ℝ) * ArithmeticFunction.vonMangoldt d.2 else 0|) =
            ∑ d ∈ i.divisorsAntidiagonal.filter Q,
              |(ArithmeticFunction.moebius d.1 : ℝ) * ArithmeticFunction.vonMangoldt d.2| := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun d _ => by split_ifs <;> simp)
        rw [heq_f]
        refine Finset.sum_le_sum (fun d hd => ?_)
        have hc := (Finset.mem_filter.mp hd).2
        have hmul : d.1 * d.2 = i := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hd).1).1
        have hd2_le_i : d.2 ≤ i := by rw [← hmul]; exact Nat.le_mul_of_pos_left d.2 (by omega)
        have hd2_le : d.2 ≤ N := hd2_le_i.trans hiN
        rw [abs_mul]
        have hmu1 : |(ArithmeticFunction.moebius d.1 : ℝ)| ≤ 1 := by
          have : |ArithmeticFunction.moebius d.1| ≤ 1 := by
            by_cases hsf' : Squarefree d.1
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf']; simp
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf']; simp
          exact_mod_cast this
        have hlam_le : |ArithmeticFunction.vonMangoldt d.2| ≤ Real.log (N : ℝ) := by
          rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast (show 0 < d.2 by omega)) (by exact_mod_cast hd2_le))
        exact (mul_le_mul hmu1 hlam_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hcard : (i.divisorsAntidiagonal.filter Q).card ≤
          ((Finset.Ioc M (2 * M)).filter (fun d₁ => d₁ ∣ i)).card :=
        Finset.card_le_card_of_injOn Prod.fst
          (fun d hd => by
            have hc := (Finset.mem_filter.mp hd).2
            have hmul : d.1 * d.2 = i := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hd).1).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hc.1, hc.2.1⟩, ⟨d.2, hmul.symm⟩⟩)
          (fun d₁ hd₁ d₂ hd₂ heq => by
            have hm1 : d₁.1 * d₁.2 = i := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hd₁).1).1
            have hm2 : d₂.1 * d₂.2 = i := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hd₂).1).1
            have hp1 : 0 < d₁.1 := by have := (Finset.mem_filter.mp hd₁).2.1; omega
            exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp1 (by rw [hm1, ← hm2, heq])))
      refine h1.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_boole, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hlogN
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hrewrite 2
    rw [sq_abs, mul_pow] at hsq
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc M (2 * M))
      (fun _ => (1 : ℝ)) (fun d₁ => if d₁ ∣ i then (1 : ℝ) else 0)
    have hcardM : ((Finset.Ioc M (2 * M)).card : ℝ) = (M : ℝ) := by
      rw [Nat.card_Ioc]; exact_mod_cast (show 2 * M - M = M by omega)
    have hcs' : (∑ d₁ ∈ Finset.Ioc M (2 * M), if d₁ ∣ i then (1 : ℝ) else 0) ^ 2 ≤
        (M : ℝ) * ∑ d₁ ∈ Finset.Ioc M (2 * M), if d₁ ∣ i then (1 : ℝ) else 0 := by
      have h1 : (∑ d₁ ∈ Finset.Ioc M (2 * M), (1 : ℝ) * (if d₁ ∣ i then (1 : ℝ) else 0)) =
          ∑ d₁ ∈ Finset.Ioc M (2 * M), if d₁ ∣ i then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl (fun _ _ => one_mul _)
      have h2 : (∑ _d₁ ∈ Finset.Ioc M (2 * M), (1 : ℝ) ^ 2) = (M : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, one_pow, mul_one, hcardM]
      have h3 : (∑ d₁ ∈ Finset.Ioc M (2 * M), (if d₁ ∣ i then (1 : ℝ) else 0) ^ 2) =
          ∑ d₁ ∈ Finset.Ioc M (2 * M), if d₁ ∣ i then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl (fun _ _ => by split_ifs <;> norm_num)
      rwa [h1, h2, h3] at hcs
    calc (ehsbC M i) ^ 2
        ≤ (Real.log (N : ℝ)) ^ 2 * (∑ d₁ ∈ Finset.Ioc M (2 * M), if d₁ ∣ i then (1 : ℝ) else 0) ^ 2 := hsq
      _ ≤ (Real.log (N : ℝ)) ^ 2 * ((M : ℝ) * ∑ d₁ ∈ Finset.Ioc M (2 * M), if d₁ ∣ i then (1 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left hcs' (sq_nonneg _)
      _ = (M : ℝ) * (Real.log (N : ℝ)) ^ 2 * ∑ d₁ ∈ Finset.Ioc M (2 * M), if d₁ ∣ i then (1 : ℝ) else 0 := by ring
  calc (∑ i ∈ Finset.Ioc 0 N, (ehsbC M i) ^ 2)
      ≤ ∑ i ∈ Finset.Ioc 0 N, (M : ℝ) * (Real.log (N : ℝ)) ^ 2 *
          ∑ d₁ ∈ Finset.Ioc M (2 * M), if d₁ ∣ i then (1 : ℝ) else 0 := Finset.sum_le_sum hpt
    _ = (M : ℝ) * (Real.log (N : ℝ)) ^ 2 *
          ∑ d₁ ∈ Finset.Ioc M (2 * M), ∑ i ∈ Finset.Ioc 0 N, if d₁ ∣ i then (1 : ℝ) else 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (M : ℝ) * (Real.log (N : ℝ)) ^ 2 * ∑ _d₁ ∈ Finset.Ioc M (2 * M), ((N : ℝ) / (M : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun d₁ hd₁ => ?_)) (by positivity)
        have hd1M : M < d₁ := (Finset.mem_Ioc.mp hd₁).1
        have hmult_card : ((Finset.Ioc 0 N).filter (fun i => d₁ ∣ i)).card ≤ N / d₁ := by
          have hmaps : Set.MapsTo (fun i => i / d₁ - 1) ((Finset.Ioc 0 N).filter (fun i => d₁ ∣ i))
              (Finset.range (N / d₁)) := by
            intro i hi
            have hi0 : 0 < i := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1).1
            have hiN : i ≤ N := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1).2
            have hdvd : d₁ ∣ i := (Finset.mem_filter.mp hi).2
            have hq1 : 1 ≤ i / d₁ := Nat.div_pos (Nat.le_of_dvd hi0 hdvd) (by omega)
            have hqle : i / d₁ ≤ N / d₁ := Nat.div_le_div_right hiN
            exact Finset.mem_range.mpr (by dsimp only; omega)
          have hinj : Set.InjOn (fun i => i / d₁ - 1) ((Finset.Ioc 0 N).filter (fun i => d₁ ∣ i)) := by
            intro i₁ hi₁ i₂ hi₂ heq
            have h1_0 : 0 < i₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hi₁).1).1
            have h2_0 : 0 < i₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hi₂).1).1
            have hd1 : d₁ ∣ i₁ := (Finset.mem_filter.mp hi₁).2
            have hd2 : d₁ ∣ i₂ := (Finset.mem_filter.mp hi₂).2
            have hq1 : 1 ≤ i₁ / d₁ := Nat.div_pos (Nat.le_of_dvd h1_0 hd1) (by omega)
            have hq2 : 1 ≤ i₂ / d₁ := Nat.div_pos (Nat.le_of_dvd h2_0 hd2) (by omega)
            dsimp only at heq
            have hdiv : i₁ / d₁ = i₂ / d₁ := by omega
            rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hdiv]
          have hle := Finset.card_le_card_of_injOn _ hmaps hinj
          rwa [Finset.card_range] at hle
        rw [Finset.sum_boole]
        have h1 : (((Finset.Ioc 0 N).filter (fun i => d₁ ∣ i)).card : ℝ) ≤ (N / d₁ : ℕ) := by exact_mod_cast hmult_card
        have h2 : ((N / d₁ : ℕ) : ℝ) ≤ (N : ℝ) / (d₁ : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast (show 0 < d₁ by omega))]
          exact_mod_cast Nat.div_mul_le_self N d₁
        have h3 : (N : ℝ) / (d₁ : ℝ) ≤ (N : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by exact_mod_cast hM) (by exact_mod_cast hd1M.le)
        exact h1.trans (h2.trans h3)
    _ = (M : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
          show ((2 * M - M : ℕ) : ℝ) = (M : ℝ) by exact_mod_cast (show 2 * M - M = M by omega)]
        have hM0 : (M : ℝ) ≠ 0 := by positivity
        field_simp [hM0]

/-- Trivial Cauchy-Schwarz bound `|A(M, N, h)| ≤ ∑ c(M, i)^2`. -/
lemma ehsbA_abs_le (M N h : ℕ) :
    |ehsbA M N h| ≤ ∑ i ∈ Finset.Ioc 0 N, (ehsbC M i) ^ 2 := by
  unfold ehsbA
  have htri : |∑ i ∈ Finset.Ioc 0 N, if i + h ≤ N then ehsbC M i * ehsbC M (i + h) else 0| ≤
      ∑ i ∈ Finset.Ioc 0 N, if i + h ≤ N then ((ehsbC M i) ^ 2 + (ehsbC M (i + h)) ^ 2) / 2 else 0 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    split_ifs
    · rw [abs_mul]
      nlinarith [sq_nonneg (|ehsbC M i| - |ehsbC M (i + h)|), sq_abs (ehsbC M i), sq_abs (ehsbC M (i + h))]
    · simp
  refine htri.trans ?_
  have h1 : (∑ i ∈ Finset.Ioc 0 N, if i + h ≤ N then (ehsbC M i) ^ 2 else 0) ≤
      ∑ i ∈ Finset.Ioc 0 N, (ehsbC M i) ^ 2 :=
    Finset.sum_le_sum (fun i _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
  have h2 : (∑ i ∈ Finset.Ioc 0 N, if i + h ≤ N then (ehsbC M (i + h)) ^ 2 else 0) ≤
      ∑ i ∈ Finset.Ioc 0 N, (ehsbC M i) ^ 2 := by
    rw [← Finset.sum_filter]
    let embh : ℕ ↪ ℕ := ⟨fun i => i + h, fun _ _ h' => by dsimp only at h'; omega⟩
    have hembh : ∀ i, embh i = i + h := fun _ => rfl
    have hshift : (∑ i ∈ (Finset.Ioc 0 N).filter (fun i => i + h ≤ N), (ehsbC M (i + h)) ^ 2) =
        ∑ j ∈ ((Finset.Ioc 0 N).filter (fun i => i + h ≤ N)).map embh, (ehsbC M j) ^ 2 := by
      rw [Finset.sum_map]; rfl
    rw [hshift]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro j hj
    rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
    have hi0 : 0 < i := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1).1
    have hih : i + h ≤ N := (Finset.mem_filter.mp hi).2
    rw [hembh]
    exact Finset.mem_Ioc.mpr ⟨by omega, hih⟩
  have hsplit : (∑ i ∈ Finset.Ioc 0 N, if i + h ≤ N then ((ehsbC M i) ^ 2 + (ehsbC M (i + h)) ^ 2) / 2 else 0) =
      ((∑ i ∈ Finset.Ioc 0 N, if i + h ≤ N then (ehsbC M i) ^ 2 else 0) +
       (∑ i ∈ Finset.Ioc 0 N, if i + h ≤ N then (ehsbC M (i + h)) ^ 2 else 0)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => by split_ifs <;> ring)
  rw [hsplit]; linarith

/-- Exact identity `|(∑_{h ∈ I, 2 ∣ h} A h) - (∑_{h ∈ I} A h) / 2| = |∑_{h ∈ I} (-1)^h A h| / 2`. -/
lemma ehsb_E20_eq (I : Finset ℕ) (A : ℕ → ℝ) :
    |(∑ h ∈ I, if h % 2 = 0 then A h else 0) - (∑ h ∈ I, A h) / 2| =
      |∑ h ∈ I, (-1 : ℝ) ^ h * A h| / 2 := by
  have h : (∑ h ∈ I, if h % 2 = 0 then A h else 0) - (∑ h ∈ I, A h) / 2 =
      (∑ h ∈ I, (-1 : ℝ) ^ h * A h) / 2 := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    by_cases he : h % 2 = 0
    · have hev : Even h := Nat.even_iff.mpr he
      rw [ite_eq_left he, hev.neg_one_pow]; ring
    · have hod : Odd h := Nat.odd_iff.mpr (by omega)
      rw [ite_eq_right he, hod.neg_one_pow]; ring
  rw [h, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Dyadic partition of `Finset.Ioc 8 N` into `I_s = {h ∈ Ioc 0 N | 8 * 2^s < h ∧ h ≤ 8 * 2^(s+1)}`. -/
lemma ehsb_dyadic_sum_eq (N : ℕ) (_hN : 8 ≤ N) (g : ℕ → ℝ) :
    (∑ h ∈ Finset.Ioc 8 N, g h) =
      ∑ s ∈ Finset.range (Nat.log 2 N + 1),
        ∑ h ∈ (Finset.Ioc 0 N).filter (fun h => 8 * 2 ^ s < h ∧ h ≤ 8 * 2 ^ (s + 1)), g h := by
  have hdisj : (Finset.range (Nat.log 2 N + 1) : Set ℕ).PairwiseDisjoint
      (fun s => (Finset.Ioc 0 N).filter (fun h => 8 * 2 ^ s < h ∧ h ≤ 8 * 2 ^ (s + 1))) := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro h h1 h2
    have hc1 := (Finset.mem_filter.mp h1).2
    have hc2 := (Finset.mem_filter.mp h2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : 2 ^ (s₁ + 1) ≤ 2 ^ s₂ := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have hp : 2 ^ (s₂ + 1) ≤ 2 ^ s₁ := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hunion : (Finset.range (Nat.log 2 N + 1)).biUnion
      (fun s => (Finset.Ioc 0 N).filter (fun h => 8 * 2 ^ s < h ∧ h ≤ 8 * 2 ^ (s + 1))) =
      Finset.Ioc 8 N := by
    ext h
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨s, _, ⟨_, hN'⟩, hlo, _⟩
      have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
      omega
    · rintro ⟨h8, hleN⟩
      let q : ℕ := (h - 1) / 8
      have hq1 : 1 ≤ q := Nat.div_pos (by omega) (by decide)
      let s : ℕ := Nat.log 2 q
      have hs_lo : 2 ^ s ≤ q := Nat.pow_log_le_self 2 (by omega)
      have hs_hi : q < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by decide) q
      have h8lo : 8 * 2 ^ s < h := by
        have : 8 * q ≤ h - 1 := Nat.mul_div_le (h - 1) 8
        omega
      have h8hi : h ≤ 8 * 2 ^ (s + 1) := by
        have : h - 1 < 8 * (q + 1) := by
          have := Nat.div_add_mod (h - 1) 8
          have := Nat.mod_lt (h - 1) (by decide : 0 < 8)
          omega
        omega
      have hs_lt : s < Nat.log 2 N + 1 := by
        have hqN : q ≤ N := (Nat.div_le_self (h - 1) 8).trans (by omega)
        have hlogm : Nat.log 2 q ≤ Nat.log 2 N := Nat.log_mono_right (b := 2) hqN
        omega
      exact ⟨s, hs_lt, ⟨by omega, hleN⟩, h8lo, h8hi⟩
  rw [← hunion, Finset.sum_biUnion hdisj]

/-- Computing `M = ⌊√√(x * 4^(1 - 1) / 4)⌋₊` at `x = 4 * m^4 - 1` and `x = 4 * m^4`. -/
lemma ehsb_M_at_sub1 {m : ℕ} (hm : 2 ≤ m) :
    ⌊Real.sqrt (Real.sqrt (((4 * m ^ 4 - 1 : ℕ) : ℝ) * (4 : ℝ) ^ (1 - (1 : ℝ)) / (4 : ℝ)))⌋₊ = m - 1 := by
  rw [sub_self, Real.rpow_zero, mul_one]
  have h1 : 1 ≤ 4 * m ^ 4 := by
    have : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m (by omega)
    omega
  have hcast : ((4 * m ^ 4 - 1 : ℕ) : ℝ) / 4 = (m : ℝ) ^ 4 - 1 / 4 := by
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [hcast]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_nn : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ m)
  have hlo_sq : ((m - 1 : ℕ) : ℝ) ^ 4 ≤ (m : ℝ) ^ 4 - 1 / 4 := by
    rw [hm1_eq]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [sq_nonneg ((m : ℝ) - 2)]
  have hnn : 0 ≤ (m : ℝ) ^ 4 - 1 / 4 := le_trans (by positivity : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) ^ 4) hlo_sq
  have hhi_sq : (m : ℝ) ^ 4 - 1 / 4 < (m : ℝ) ^ 4 := by linarith
  have hlo : ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (Real.sqrt ((m : ℝ) ^ 4 - 1 / 4)) := by
    rw [Real.le_sqrt hm1_nn (Real.sqrt_nonneg _), Real.le_sqrt (sq_nonneg _) hnn]
    calc (((m - 1 : ℕ) : ℝ) ^ 2) ^ 2 = ((m - 1 : ℕ) : ℝ) ^ 4 := by ring
      _ ≤ (m : ℝ) ^ 4 - 1 / 4 := hlo_sq
  have hhi : Real.sqrt (Real.sqrt ((m : ℝ) ^ 4 - 1 / 4)) < ((m - 1 + 1 : ℕ) : ℝ) := by
    have heq : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast (show m - 1 + 1 = m by omega)
    rw [heq]
    have hs1 : Real.sqrt ((m : ℝ) ^ 4 - 1 / 4) < (m : ℝ) ^ 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      calc (m : ℝ) ^ 4 - 1 / 4 < (m : ℝ) ^ 4 := hhi_sq
        _ = ((m : ℝ) ^ 2) ^ 2 := by ring
    exact (Real.sqrt_lt' hm_pos).mpr hs1
  exact (Nat.floor_eq_iff (Real.sqrt_nonneg _)).mpr ⟨hlo, by push_cast at hhi ⊢; linarith⟩

lemma ehsb_M_at_exact (m : ℕ) :
    ⌊Real.sqrt (Real.sqrt (((4 * m ^ 4 : ℕ) : ℝ) * (4 : ℝ) ^ (1 - (1 : ℝ)) / (4 : ℝ)))⌋₊ = m := by
  rw [sub_self, Real.rpow_zero, mul_one]
  have hcast : ((4 * m ^ 4 : ℕ) : ℝ) / 4 = ((m : ℝ) ^ 2) ^ 2 := by push_cast; ring
  rw [hcast, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg m), Nat.floor_natCast]

/-- Log-power domination: for any `C > 0` and `B : ℝ`, `C * (log X)^B` is beaten by `X^(1/16)` for large `X`. -/
lemma ehsb_log_rpow_le (B : ℝ) :
    ∃ K0 : ℝ, 0 < K0 ∧ ∀ X : ℝ, 10 ≤ X → (Real.log X) ^ B ≤ K0 * X ^ (1 / 16 : ℝ) := by
  by_cases hB : B ≤ 0
  · refine ⟨1, zero_lt_one, fun X hX => ?_⟩
    have hlog1 : 1 ≤ Real.log X := by
      have h3 : 3 ≤ X := by linarith
      linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3]
    have h1 : (Real.log X) ^ B ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlog1 hB
    have h2 : (1 : ℝ) ≤ X ^ (1 / 16 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  · push Not at hB
    let ε : ℝ := 1 / (16 * B)
    have hε : 0 < ε := by unfold ε; positivity
    refine ⟨(1 / ε) ^ B, by positivity, fun X hX => ?_⟩
    have hX0 : 0 < X := by linarith
    have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have h1 : Real.log X ≤ X ^ ε / ε := Real.log_le_rpow_div hX0.le hε
    have h2 : (Real.log X) ^ B ≤ (X ^ ε / ε) ^ B := Real.rpow_le_rpow hlog_nn h1 hB.le
    have h3 : (X ^ ε / ε) ^ B = (1 / ε) ^ B * X ^ (1 / 16 : ℝ) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hX0.le,
        show ε * B = 1 / 16 by unfold ε; field_simp [hB.ne'], ← one_div, mul_comm]
    rwa [h3] at h2

lemma ehsb_F_sq_bound_of_dyadic {C B : ℝ} {N_x M : ℕ}
    (hNx100 : 100 ≤ N_x) (hM1 : 1 ≤ M)
    (hdyadic : ∀ s ∈ Finset.range (Nat.log 2 N_x + 1),
      |∑ h ∈ (Finset.Ioc 0 N_x).filter (fun h => 8 * 2 ^ s < h ∧ h ≤ 8 * 2 ^ (s + 1)),
        (-1 : ℝ) ^ h * ehsbA M N_x h| ≤
        8 * C * (N_x : ℝ) * (Real.log (N_x : ℝ)) ^ B) :
    (ehsbF M N_x) ^ 2 ≤
      17 * (M : ℝ) * (N_x : ℝ) * (Real.log (N_x : ℝ)) ^ 2 +
      16 * C * ((Nat.log 2 N_x + 1 : ℕ) : ℝ) * (N_x : ℝ) * (Real.log (N_x : ℝ)) ^ B := by
  have hC2 := ehsbC_sq_sum_le (M := M) (N := N_x) hM1 (by omega)
  have hsplit8 : (∑ h ∈ Finset.Ioc 0 N_x, (-1 : ℝ) ^ h * ehsbA M N_x h) =
      (∑ h ∈ Finset.Ioc 0 8, (-1 : ℝ) ^ h * ehsbA M N_x h) +
      (∑ h ∈ Finset.Ioc 8 N_x, (-1 : ℝ) ^ h * ehsbA M N_x h) := by
    have hun : Finset.Ioc 0 N_x = Finset.Ioc 0 8 ∪ Finset.Ioc 8 N_x := by
      ext h; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdj : Disjoint (Finset.Ioc 0 8) (Finset.Ioc 8 N_x) := by
      rw [Finset.disjoint_left]; intro h h1 h2; simp only [Finset.mem_Ioc] at h1 h2; omega
    rw [hun, Finset.sum_union hdj]
  have hlo8 : |∑ h ∈ Finset.Ioc 0 8, (-1 : ℝ) ^ h * ehsbA M N_x h| ≤
      8 * (M : ℝ) * (N_x : ℝ) * (Real.log (N_x : ℝ)) ^ 2 := by
    calc _ ≤ ∑ h ∈ Finset.Ioc 0 8, |(-1 : ℝ) ^ h * ehsbA M N_x h| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _h ∈ Finset.Ioc 0 8, ((M : ℝ) * (N_x : ℝ) * (Real.log (N_x : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum (fun h _ => ?_)
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact (ehsbA_abs_le M N_x h).trans hC2
      _ = 8 * (M : ℝ) * (N_x : ℝ) * (Real.log (N_x : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; norm_num; ring
  have hhi8 : |∑ h ∈ Finset.Ioc 8 N_x, (-1 : ℝ) ^ h * ehsbA M N_x h| ≤
      ((Nat.log 2 N_x + 1 : ℕ) : ℝ) * (8 * C * (N_x : ℝ) * (Real.log (N_x : ℝ)) ^ B) := by
    rw [ehsb_dyadic_sum_eq N_x (by omega)]
    calc _ ≤ ∑ s ∈ Finset.range (Nat.log 2 N_x + 1),
          |∑ h ∈ (Finset.Ioc 0 N_x).filter (fun h => 8 * 2 ^ s < h ∧ h ≤ 8 * 2 ^ (s + 1)),
            (-1 : ℝ) ^ h * ehsbA M N_x h| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ Finset.range (Nat.log 2 N_x + 1), (8 * C * (N_x : ℝ) * (Real.log (N_x : ℝ)) ^ B) :=
          Finset.sum_le_sum hdyadic
      _ = ((Nat.log 2 N_x + 1 : ℕ) : ℝ) * (8 * C * (N_x : ℝ) * (Real.log (N_x : ℝ)) ^ B) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [ehsbF_sq_eq M N_x, hsplit8]
  have h1 := le_abs_self (∑ h ∈ Finset.Ioc 0 8, (-1 : ℝ) ^ h * ehsbA M N_x h)
  have h2 := le_abs_self (∑ h ∈ Finset.Ioc 8 N_x, (-1 : ℝ) ^ h * ehsbA M N_x h)
  linarith

lemma ehsb_upper_bound {C B K_B : ℝ} {k N_x M : ℕ}
    (hC : 0 < C) (hKB : 0 < K_B)
    (hlogB : ∀ Y : ℝ, 10 ≤ Y → (Real.log Y) ^ B ≤ K_B * Y ^ (1 / 16 : ℝ))
    (hk100 : 100 ≤ k) (hN10 : 10 ≤ N_x) (hNX : N_x ≤ 4 * (2 * k) ^ 4) (hMm : M ≤ 2 * k) :
    17 * (M : ℝ) * (N_x : ℝ) * (Real.log (N_x : ℝ)) ^ 2 +
    16 * C * ((Nat.log 2 N_x + 1 : ℕ) : ℝ) * (N_x : ℝ) * (Real.log (N_x : ℝ)) ^ B ≤
    (100000 * (C * K_B + 1)) * ((2 * k : ℕ) : ℝ) ^ (23 / 4 : ℝ) := by
  let m : ℝ := ((2 * k : ℕ) : ℝ)
  have hm200 : 200 ≤ m := by show (200 : ℝ) ≤ ((2 * k : ℕ) : ℝ); exact_mod_cast (show 200 ≤ 2 * k by omega)
  have hm_pos : 0 < m := by linarith
  have hNr_pos : (0 : ℝ) < (N_x : ℝ) := by positivity
  have hNr_ge10 : (10 : ℝ) ≤ (N_x : ℝ) := by exact_mod_cast hN10
  have hNr_le : (N_x : ℝ) ≤ 4 * m ^ 4 := by
    have h1 : (N_x : ℝ) ≤ ((4 * (2 * k) ^ 4 : ℕ) : ℝ) := by exact_mod_cast hNX
    have h2 : ((4 * (2 * k) ^ 4 : ℕ) : ℝ) = 4 * m ^ 4 := by unfold m; push_cast; ring
    linarith
  have hMr_le : (M : ℝ) ≤ m := by show (M : ℝ) ≤ ((2 * k : ℕ) : ℝ); exact_mod_cast hMm
  have hN16 : (N_x : ℝ) ^ (1 / 16 : ℝ) ≤ 2 * m ^ (1 / 4 : ℝ) := by
    calc (N_x : ℝ) ^ (1 / 16 : ℝ) ≤ (4 * m ^ 4) ^ (1 / 16 : ℝ) :=
          Real.rpow_le_rpow hNr_pos.le hNr_le (by norm_num)
      _ = (4 : ℝ) ^ (1 / 16 : ℝ) * (m ^ (4 : ℕ)) ^ (1 / 16 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * m ^ (1 / 4 : ℝ) := by
          have h4 : (4 : ℝ) ^ (1 / 16 : ℝ) ≤ 2 := by
            calc (4 : ℝ) ^ (1 / 16 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := by rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have hm4 : (m ^ (4 : ℕ)) ^ (1 / 16 : ℝ) = m ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast m 4, ← Real.rpow_mul hm_pos.le]; norm_num
          rw [hm4]
          exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have hlog_le : Real.log (N_x : ℝ) ≤ 32 * m ^ (1 / 4 : ℝ) := by
    have h1 : Real.log (N_x : ℝ) ≤ (N_x : ℝ) ^ (1 / 16 : ℝ) / (1 / 16 : ℝ) :=
      Real.log_le_rpow_div hNr_pos.le (by norm_num)
    linarith
  have hlog_sq : (Real.log (N_x : ℝ)) ^ 2 ≤ 1024 * m ^ (1 / 2 : ℝ) := by
    have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 2
    have h2 : (32 * m ^ (1 / 4 : ℝ)) ^ 2 = 1024 * m ^ (1 / 2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (m ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hm_pos.le]
      norm_num
    linarith
  have hnatlog : ((Nat.log 2 N_x + 1 : ℕ) : ℝ) ≤ 65 * m ^ (1 / 4 : ℝ) := by
    have h2pow : ((2 ^ Nat.log 2 N_x : ℕ) : ℝ) ≤ (N_x : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_pow : (Nat.log 2 N_x : ℝ) * Real.log 2 ≤ Real.log (N_x : ℝ) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ Nat.log 2 N_x : ℕ) : ℝ)) h2pow
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : (Nat.log 2 N_x : ℝ) ≤ 2 * Real.log (N_x : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N_x)]
    have hm14 : 1 ≤ m ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    push_cast; linarith
  have hlogB_le : (Real.log (N_x : ℝ)) ^ B ≤ 2 * K_B * m ^ (1 / 4 : ℝ) := by
    have h1 := hlogB (N_x : ℝ) hNr_ge10
    nlinarith
  have hm11 : m * (4 * m ^ 4) * (1024 * m ^ (1 / 2 : ℝ)) ≤ 4096 * m ^ (23 / 4 : ℝ) := by
    have heq : m * m ^ 4 * m ^ (1 / 2 : ℝ) = m ^ (11 / 2 : ℝ) := by
      rw [show m * m ^ 4 = m ^ (5 : ℕ) by ring, ← Real.rpow_natCast m 5, ← Real.rpow_add hm_pos]
      norm_num
    have hle : m ^ (11 / 2 : ℝ) ≤ m ^ (23 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith [show m * (4 * m ^ 4) * (1024 * m ^ (1 / 2 : ℝ)) = 4096 * (m * m ^ 4 * m ^ (1 / 2 : ℝ)) by ring]
  have hterm1 : 17 * (M : ℝ) * (N_x : ℝ) * (Real.log (N_x : ℝ)) ^ 2 ≤ 100000 * m ^ (23 / 4 : ℝ) := by
    have h1 : 17 * (M : ℝ) * (N_x : ℝ) * (Real.log (N_x : ℝ)) ^ 2 ≤
        17 * m * (4 * m ^ 4) * (1024 * m ^ (1 / 2 : ℝ)) := by
      have hMN : (M : ℝ) * (N_x : ℝ) ≤ m * (4 * m ^ 4) :=
        mul_le_mul hMr_le hNr_le hNr_pos.le hm_pos.le
      have h17 : 17 * (M : ℝ) * (N_x : ℝ) ≤ 17 * m * (4 * m ^ 4) := by linarith
      exact mul_le_mul h17 hlog_sq (sq_nonneg _) (by positivity)
    have hm23_nn : 0 ≤ m ^ (23 / 4 : ℝ) := by positivity
    linarith
  have hterm2 : 16 * C * ((Nat.log 2 N_x + 1 : ℕ) : ℝ) * (N_x : ℝ) * (Real.log (N_x : ℝ)) ^ B ≤
      100000 * (C * K_B) * m ^ (23 / 4 : ℝ) := by
    have hlogB_nn : 0 ≤ (Real.log (N_x : ℝ)) ^ B :=
      Real.rpow_nonneg (Real.log_nonneg (by linarith)) B
    have hprod1 : ((Nat.log 2 N_x + 1 : ℕ) : ℝ) * (N_x : ℝ) ≤ (65 * m ^ (1 / 4 : ℝ)) * (4 * m ^ 4) :=
      mul_le_mul hnatlog hNr_le hNr_pos.le (by positivity)
    have hprod2 : ((Nat.log 2 N_x + 1 : ℕ) : ℝ) * (N_x : ℝ) * (Real.log (N_x : ℝ)) ^ B ≤
        ((65 * m ^ (1 / 4 : ℝ)) * (4 * m ^ 4)) * (2 * K_B * m ^ (1 / 4 : ℝ)) :=
      mul_le_mul hprod1 hlogB_le hlogB_nn (by positivity)
    have hpow : m ^ (1 / 4 : ℝ) * m ^ 4 * m ^ (1 / 4 : ℝ) ≤ m ^ (23 / 4 : ℝ) := by
      have heq : m ^ (1 / 4 : ℝ) * m ^ 4 * m ^ (1 / 4 : ℝ) = m ^ (9 / 2 : ℝ) := by
        rw [← Real.rpow_natCast m 4, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
        norm_num
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h1 : 16 * C * ((Nat.log 2 N_x + 1 : ℕ) : ℝ) * (N_x : ℝ) * (Real.log (N_x : ℝ)) ^ B ≤
        16 * C * (((65 * m ^ (1 / 4 : ℝ)) * (4 * m ^ 4)) * (2 * K_B * m ^ (1 / 4 : ℝ))) := by
      have := mul_le_mul_of_nonneg_left hprod2 (show 0 ≤ 16 * C by positivity)
      linarith
    have h2 : 16 * C * (((65 * m ^ (1 / 4 : ℝ)) * (4 * m ^ 4)) * (2 * K_B * m ^ (1 / 4 : ℝ))) =
        8320 * (C * K_B) * (m ^ (1 / 4 : ℝ) * m ^ 4 * m ^ (1 / 4 : ℝ)) := by ring
    have h3 : 8320 * (C * K_B) * (m ^ (1 / 4 : ℝ) * m ^ 4 * m ^ (1 / 4 : ℝ)) ≤
        8320 * (C * K_B) * m ^ (23 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    have hCK : 0 ≤ C * K_B * m ^ (23 / 4 : ℝ) := by positivity
    linarith
  show _ ≤ (100000 * (C * K_B + 1)) * m ^ (23 / 4 : ℝ)
  linarith

end
end EhShiftBiasRefute

open EhShiftBiasRefute

theorem Conjectures.Cuts.Refute379b8a5a0bebb732c3f5bea1 : ¬ (by
  classical
  exact ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ C B : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
    ∀ N : ℕ, 0 < N → N ≤ ⌊x ^ θ⌋₊ →
    let rows := Finset.Ioc (N/2) N
    ∀ T ⊆ rows, (N:ℝ)^(1-δ) < (T.card:ℝ) →
    let M := ⌊Real.sqrt (Real.sqrt (x * (N:ℝ)^(1-δ) / N))⌋₊
    let S := Finset.Ioc 0 ⌊x⌋₊
    let D := N^2 * ⌊(N:ℝ)^(1-δ)⌋₊ / T.card
    let c := fun i : ℕ => ∑ d ∈ i.divisorsAntidiagonal,
      if M < d.1 ∧ d.1 ≤ 2*M ∧ M < d.2 then
        (ArithmeticFunction.moebius d.1 : ℝ) * ArithmeticFunction.vonMangoldt d.2 else 0
    ∀ s : ℕ, s < Nat.log 2 ⌊x⌋₊ + 1 →
    let I := S.filter (fun h => D*2^s < h ∧ h ≤ D*2^(s+1))
    let A := fun h : ℕ => ∑ i ∈ S, if i+h ≤ ⌊x⌋₊ then c i * c (i+h) else 0
    let E := fun (g b : ℕ) => |(∑ h ∈ I, if h % g = b then A h else 0) -
      (∑ h ∈ I, A h) / g|
    ∀ b : ℕ → ℕ, (∀ g ∈ Finset.Icc 2 N, b g < g) →
    ∑ g ∈ Finset.Icc 2 N, E g (b g) / g ≤ C * x * T.card * (N:ℝ)^(1-δ) * Real.log x ^ B) := by
  classical
  intro hmain
  obtain ⟨C, B, hC, hev⟩ := hmain (1 / 2) (by norm_num) (by norm_num) 1 (by norm_num) le_rfl
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  obtain ⟨K_B, hKB, hlogB⟩ := ehsb_log_rpow_le B
  let K_min : ℕ := max 100 (max ⌈X₀⌉₊ (⌈(2000000 * (C * K_B + 1)) ^ 4⌉₊ + 100))
  obtain ⟨k, hk_ge, hodd, hmod9, hsf⟩ := exists_good_k K_min (le_max_left _ _)
  have hk100 : 100 ≤ k := le_trans (le_max_left _ _) hk_ge
  let X : ℕ := 4 * (2 * k) ^ 4
  have h2k4_ge : 2 * k ≤ (2 * k) ^ 4 := Nat.le_self_pow (by decide) (2 * k)
  have hX_ge_100 : 100 ≤ X := by unfold X; omega
  have hX1_ge_X0 : X₀ ≤ ((X - 1 : ℕ) : ℝ) := by
    have h1 : ⌈X₀⌉₊ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk_ge
    have h2 : X₀ ≤ (k : ℝ) := (Nat.le_ceil X₀).trans (by exact_mod_cast h1)
    have h3 : k ≤ X - 1 := by unfold X; omega
    exact h2.trans (by exact_mod_cast h3)
  have hbound_at : ∀ (N_x M : ℕ), X₀ ≤ (N_x : ℝ) → 100 ≤ N_x → 1 ≤ M →
      ⌊Real.sqrt (Real.sqrt ((N_x : ℝ) * (4 : ℝ) ^ (1 - (1 : ℝ)) / (4 : ℝ)))⌋₊ = M →
      (ehsbF M N_x) ^ 2 ≤
        17 * (M : ℝ) * (N_x : ℝ) * (Real.log (N_x : ℝ)) ^ 2 +
        16 * C * ((Nat.log 2 N_x + 1 : ℕ) : ℝ) * (N_x : ℝ) * (Real.log (N_x : ℝ)) ^ B := by
    intro N_x M hNx_X0 hNx100 hM1 hMeq
    have h4_le : 4 ≤ ⌊(N_x : ℝ) ^ (1 / 2 : ℝ)⌋₊ := by
      rw [Nat.le_floor_iff (by positivity), ← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
      have : (100 : ℝ) ≤ (N_x : ℝ) := by exact_mod_cast hNx100
      norm_num; linarith
    have hT_sub : ({3, 4} : Finset ℕ) ⊆ Finset.Ioc (4 / 2) 4 := by decide
    have hT_card : ((4 : ℝ) ^ (1 - (1 : ℝ))) < (({3, 4} : Finset ℕ).card : ℝ) := by norm_num
    have hinst := hX₀ (N_x : ℝ) hNx_X0 4 (by decide) h4_le {3, 4} hT_sub hT_card
    refine ehsb_F_sq_bound_of_dyadic hNx100 hM1 (fun s hs => ?_)
    have hs_lt : s < Nat.log 2 ⌊(N_x : ℝ)⌋₊ + 1 := by
      rw [Nat.floor_natCast]; exact Finset.mem_range.mp hs
    have hbd := hinst s hs_lt (fun _ => 0) (fun g hg => by have := (Finset.mem_Icc.mp hg).1; omega)
    have hD_eq : 4 ^ 2 * ⌊(4 : ℝ) ^ (1 - (1 : ℝ))⌋₊ / ({3, 4} : Finset ℕ).card = 8 := by
      rw [sub_self, Real.rpow_zero, Nat.floor_one]; decide
    have hfoldC : ∀ i : ℕ,
        (∑ d ∈ i.divisorsAntidiagonal,
          if M < d.1 ∧ d.1 ≤ 2 * M ∧ M < d.2 then
            (ArithmeticFunction.moebius d.1 : ℝ) * ArithmeticFunction.vonMangoldt d.2 else 0) =
        ehsbC M i := fun _ => rfl
    have hfoldA : ∀ h : ℕ,
        (∑ i ∈ Finset.Ioc 0 N_x, if i + h ≤ N_x then ehsbC M i * ehsbC M (i + h) else 0) =
        ehsbA M N_x h := fun _ => rfl
    dsimp only at hbd
    rw [Nat.floor_natCast, Nat.cast_ofNat] at hbd
    rw [hMeq, hD_eq] at hbd
    simp_rw [hfoldC, hfoldA] at hbd
    have h2_mem : (2 : ℕ) ∈ Finset.Icc 2 4 := by decide
    have hle1 := Finset.single_le_sum (f := fun g : ℕ =>
      (|(∑ h ∈ (Finset.Ioc 0 N_x).filter (fun h => 8 * 2 ^ s < h ∧ h ≤ 8 * 2 ^ (s + 1)),
          if h % g = 0 then ehsbA M N_x h else 0) -
        (∑ h ∈ (Finset.Ioc 0 N_x).filter (fun h => 8 * 2 ^ s < h ∧ h ≤ 8 * 2 ^ (s + 1)),
          ehsbA M N_x h) / (g : ℝ)|) / (g : ℝ))
      (fun g _ => by positivity) h2_mem
    have hsingle := hle1.trans hbd
    rw [show (({3, 4} : Finset ℕ).card : ℝ) = 2 by norm_num, sub_self, Real.rpow_zero, mul_one,
      Nat.cast_ofNat, ehsb_E20_eq] at hsingle
    linarith
  have hB1 := hbound_at (X - 1) (2 * k - 1) hX1_ge_X0 (by omega) (by omega)
    (ehsb_M_at_sub1 (m := 2 * k) (by omega))
  have hB2 := hbound_at X (2 * k) (hX1_ge_X0.trans (by exact_mod_cast (show X - 1 ≤ X by omega)))
    hX_ge_100 (by omega) (ehsb_M_at_exact (2 * k))
  have hU1 : (ehsbF (2 * k - 1) (X - 1)) ^ 2 ≤ (100000 * (C * K_B + 1)) * ((2 * k : ℕ) : ℝ) ^ (23 / 4 : ℝ) :=
    hB1.trans (ehsb_upper_bound hC hKB hlogB hk100 (by omega) (by omega) (by omega))
  have hU2 : (ehsbF (2 * k) X) ^ 2 ≤ (100000 * (C * K_B + 1)) * ((2 * k : ℕ) : ℝ) ^ (23 / 4 : ℝ) :=
    hB2.trans (ehsb_upper_bound hC hKB hlogB hk100 (by omega) le_rfl le_rfl)
  have hjump := ehsbF_jump_ge hk100 hodd hmod9 hsf
  have hjump_sq : ((2 * k : ℕ) : ℝ) ^ 6 / 4 ≤ 2 * (ehsbF (2 * k - 1) (X - 1)) ^ 2 + 2 * (ehsbF (2 * k) X) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hjump 2
    rw [sq_abs] at h1
    have h2 : (ehsbF (2 * k - 1) (X - 1) - ehsbF (2 * k) X) ^ 2 ≤
        2 * (ehsbF (2 * k - 1) (X - 1)) ^ 2 + 2 * (ehsbF (2 * k) X) ^ 2 := by
      nlinarith [sq_nonneg (ehsbF (2 * k - 1) (X - 1) + ehsbF (2 * k) X)]
    have h3 : (((2 * k : ℕ) : ℝ) ^ 3 / 2) ^ 2 = ((2 * k : ℕ) : ℝ) ^ 6 / 4 := by ring
    linarith
  let m : ℝ := ((2 * k : ℕ) : ℝ)
  have hm_pos : 0 < m := by positivity
  have hcontra_le : m ^ 6 / 4 ≤ (400000 * (C * K_B + 1)) * m ^ (23 / 4 : ℝ) := by
    change m ^ 6 / 4 ≤ _ at hjump_sq
    change _ ≤ (100000 * (C * K_B + 1)) * m ^ (23 / 4 : ℝ) at hU1 hU2
    linarith
  have hm6 : m ^ 6 = m ^ (1 / 4 : ℝ) * m ^ (23 / 4 : ℝ) := by
    rw [← Real.rpow_add hm_pos, show (1 / 4 : ℝ) + 23 / 4 = (6 : ℕ) by norm_num, Real.rpow_natCast]
  rw [hm6] at hcontra_le
  have hm14_le : m ^ (1 / 4 : ℝ) ≤ 1600000 * (C * K_B + 1) := by
    have hpos23 : 0 < m ^ (23 / 4 : ℝ) := by positivity
    have hmul : (m ^ (1 / 4 : ℝ) / 4) * m ^ (23 / 4 : ℝ) ≤ (400000 * (C * K_B + 1)) * m ^ (23 / 4 : ℝ) := by
      linarith
    have hdiv := le_of_mul_le_mul_right hmul hpos23
    linarith
  have hm14_ge : 2000000 * (C * K_B + 1) ≤ m ^ (1 / 4 : ℝ) := by
    have hk_big : ⌈(2000000 * (C * K_B + 1)) ^ 4⌉₊ ≤ k :=
      le_trans (by omega : ⌈(2000000 * (C * K_B + 1)) ^ 4⌉₊ ≤ ⌈(2000000 * (C * K_B + 1)) ^ 4⌉₊ + 100)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk_ge))
    have hpow4 : (2000000 * (C * K_B + 1)) ^ (4 : ℕ) ≤ m := by
      have h1 : (2000000 * (C * K_B + 1)) ^ (4 : ℕ) ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hk_big)
      have h2 : (k : ℝ) ≤ m := by show (k : ℝ) ≤ ((2 * k : ℕ) : ℝ); exact_mod_cast (show k ≤ 2 * k by omega)
      linarith
    have h1 := Real.rpow_le_rpow (by positivity) hpow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : ((2000000 * (C * K_B + 1)) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 2000000 * (C * K_B + 1) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [h2] at h1
  have hpos_CK : 0 < C * K_B + 1 := by positivity
  linarith

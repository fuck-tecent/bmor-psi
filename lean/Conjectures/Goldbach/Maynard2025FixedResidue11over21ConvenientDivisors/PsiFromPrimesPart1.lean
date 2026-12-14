import Mathlib
import Conjectures.Goldbach.ExploreCentralWindowType2ParityBreakingGoldbach.GrhPrimeAp
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.CorollariesPart1
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas2
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.GrhBridge

















namespace Conjectures.Goldbach.Maynard11over21

open Finset Filter
open scoped BigOperators Classical

noncomputable section


def thetaDisc (a : ℤ) (x : ℝ) (q : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p




private lemma card_nonprime_prime_powers_le {N : ℕ} (hN : 16 ≤ N) :
    (((Finset.Icc 1 N).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card : ℝ) ≤
      2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  let PP := (Finset.Icc 1 N).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  let B := Finset.Icc 2 ⌊Real.sqrt (N : ℝ)⌋₊
  let E := Finset.Icc 2 (Nat.log 2 N + 1)
  have hSub : PP ⊆ (B ×ˢ E).image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    obtain ⟨hnI, hnotPr, hvm⟩ := Finset.mem_filter.mp hn
    have hpp : IsPrimePow n := by
      by_contra hno
      exact hvm (by simp [ArithmeticFunction.vonMangoldt_apply, hno])
    obtain ⟨p, k, hpNat, hk0, hpk⟩ := hpp
    have hpPr : p.Prime := Nat.prime_iff.mpr hpNat
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hpk
      exact hnotPr (hpk ▸ hpPr)
    have hnLeN : n ≤ N := (Finset.mem_Icc.mp hnI).2
    have hpSqLe : p ^ 2 ≤ N := by
      calc
        p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hpPr.pos hk2
        _ = n := hpk
        _ ≤ N := hnLeN
    have hpLeSqrt : p ≤ ⌊Real.sqrt (N : ℝ)⌋₊ := by
      apply Nat.le_floor
      have hR : (p : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hpSqLe
      have := Real.sqrt_le_sqrt hR
      rwa [Real.sqrt_sq (Nat.cast_nonneg p)] at this
    have hkLeLog : k ≤ Nat.log 2 N + 1 := by
      have h2k : 2 ^ k ≤ N := by
        calc
          2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hpPr.two_le k
          _ = n := hpk
          _ ≤ N := hnLeN
      have hlt : k < Nat.log 2 N + 1 := by
        by_contra! hge
        have h1 : 2 ^ (Nat.log 2 N + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hge
        have h2 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
        omega
      omega
    exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpPr.two_le, hpLeSqrt⟩, Finset.mem_Icc.mpr ⟨hk2, hkLeLog⟩⟩, hpk⟩
  have hCardB : (B.card : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hc : B.card ≤ ⌊Real.sqrt (N : ℝ)⌋₊ := by dsimp [B]; simp [Nat.card_Icc]
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hCardE : (E.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hc : E.card ≤ Nat.log 2 N := by dsimp [E]; simp [Nat.card_Icc]
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hE1 : (E.card : ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast hc
    nlinarith [hlog, hlog2, hE1]
  calc
    (PP.card : ℝ) ≤ (((B ×ˢ E).image (fun pk => pk.1 ^ pk.2)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hSub)
    _ ≤ ((B ×ˢ E).card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
    _ = (B.card : ℝ) * (E.card : ℝ) := by rw [Finset.card_product, Nat.cast_mul]
    _ ≤ Real.sqrt (N : ℝ) * (2 * Real.log (N : ℝ)) :=
      mul_le_mul hCardB hCardE (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by ring



lemma sum_abs_thetaDisc_sub_psiDisc_q1q2_le (a : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ : ℝ), x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        ∑ q₁ ∈ (Finset.Icc 1 ⌊Q₁⌋₊).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (Finset.Icc 1 ⌊Q₂⌋₊).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            |thetaDisc a x (q₁ * q₂) - psiDisc a x (q₁ * q₂)| ≤
          C * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 10 := by
  obtain ⟨C_M, hCMpos, N₀, _hN03, hMert⟩ := inv_totient_le_mertens_log
  let x₀ : ℝ := max 16 (max ((N₀ : ℝ) + 4) ((a.natAbs : ℝ) + 4))
  let C_1 : ℝ := Real.sqrt (8 * (3 : ℝ) ^ (2 ^ 4))
  let C_2 : ℝ := 2 * (2 * C_M) ^ 2
  let C : ℝ := 1 + C_1 + C_2
  refine ⟨C, by positivity, x₀, le_max_left _ _, ?_⟩
  intro x Q₁ Q₂ hx hQ1 hQ2 hQprod
  have hx16 : 16 ≤ x := (le_max_left 16 _).trans hx
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogGe2 : 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h2 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  let N : ℕ := ⌊x⌋₊
  have hN16 : 16 ≤ N := Nat.le_floor hx16
  have hNleX : (N : ℝ) ≤ x := Nat.floor_le hxPos.le
  let PP := (Finset.Icc 1 N).filter (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  let S₁ := (Finset.Icc 1 ⌊Q₁⌋₊).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
  let S₂ := (Finset.Icc 1 ⌊Q₂⌋₊).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)

  have hDiffEq : ∀ q : ℕ, thetaDisc a x q - psiDisc a x q =
      -(∑ n ∈ PP, ArithmeticFunction.vonMangoldt n * apWeightR a q n) := by
    intro q
    dsimp [thetaDisc]
    have hTheta : (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) * apWeightR a q p) =
        ∑ n ∈ (Finset.Icc 1 N).filter Nat.Prime, ArithmeticFunction.vonMangoldt n * apWeightR a q n :=
      Finset.sum_congr rfl fun p hp => by
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
    have hPsiEq : psiDisc a x q = ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * apWeightR a q n := by
      dsimp [psiDisc, apWeightR, N]
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        ← Finset.sum_filter, Finset.mul_sum, mul_comm (1 / (q.totient : ℝ))]
    rw [hTheta, hPsiEq]
    have hSplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime
      (fun n => ArithmeticFunction.vonMangoldt n * apWeightR a q n)).symm
    have hNonPr : (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime),
          ArithmeticFunction.vonMangoldt n * apWeightR a q n) =
        ∑ n ∈ PP, ArithmeticFunction.vonMangoldt n * apWeightR a q n := by
      symm
      refine Finset.sum_subset (fun n hn => ?_) (fun n hn hnot => ?_)
      · obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr ⟨h1, h2⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
        have h0 : ArithmeticFunction.vonMangoldt n = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨h1, h2, hne⟩)
        rw [h0, zero_mul]
    linarith
  have hVmLe : ∀ n ∈ PP, 0 ≤ ArithmeticFunction.vonMangoldt n ∧
      ArithmeticFunction.vonMangoldt n ≤ Real.log x := by
    intro n hn
    have hnLeN : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    refine ⟨ArithmeticFunction.vonMangoldt_nonneg, ?_⟩
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hn1) ((Nat.cast_le.mpr hnLeN).trans hNleX))
  have hApAbs : ∀ q n : ℕ, |apWeightR a q n| ≤
      (if (q : ℤ) ∣ ((n : ℤ) - a) then (1 : ℝ) else 0) + (1 : ℝ) / (Nat.totient q : ℝ) := by
    intro q n
    have h := norm_apWeightC_le a q n
    simpa [apWeightC, Complex.norm_real, Real.norm_eq_abs] using h

  have hEachQ : ∀ q₁ ∈ S₁, ∀ q₂ ∈ S₂,
      |thetaDisc a x (q₁ * q₂) - psiDisc a x (q₁ * q₂)| ≤
      (∑ n ∈ PP, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then Real.log x else 0) +
      ((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ)) * ((PP.card : ℝ) * Real.log x) := by
    intro q₁ hq1 q₂ hq2
    rw [hDiffEq, abs_neg]
    have hq1_1 : 1 ≤ q₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1).1
    have hq2_1 : 1 ≤ q₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq2).1).1
    have hPhiMul : (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ) ≤
        ((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ)) := by
      have hsup : q₁.totient * q₂.totient ≤ (q₁ * q₂).totient := Nat.totient_super_multiplicative q₁ q₂
      have hp1 : (0 : ℝ) < (q₁.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hp2 : (0 : ℝ) < (q₂.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (mul_pos hp1 hp2) (by exact_mod_cast hsup)
    calc
      |∑ n ∈ PP, ArithmeticFunction.vonMangoldt n * apWeightR a (q₁ * q₂) n|
          ≤ ∑ n ∈ PP, |ArithmeticFunction.vonMangoldt n * apWeightR a (q₁ * q₂) n| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ PP, ((if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then Real.log x else 0) +
            ((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ)) * Real.log x) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [abs_mul, abs_of_nonneg (hVmLe n hn).1]
        have h1 : ArithmeticFunction.vonMangoldt n * |apWeightR a (q₁ * q₂) n| ≤
            Real.log x * ((if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then (1 : ℝ) else 0) +
              ((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ))) :=
          mul_le_mul (hVmLe n hn).2 ((hApAbs (q₁ * q₂) n).trans (add_le_add le_rfl hPhiMul))
            (abs_nonneg _) hlogPos.le
        split_ifs at h1 ⊢ <;> linarith
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have hMain := Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEachQ q₁ hq1 q₂ hq2
  simp_rw [Finset.sum_add_distrib] at hMain

  have hPartA :
      (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, ∑ n ∈ PP, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then Real.log x else 0) ≤
      (1 + C_1) * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 10 := by
    have hSwap : (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, ∑ n ∈ PP, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then Real.log x else 0) =
        ∑ n ∈ PP, ∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then Real.log x else 0 := by
      calc
        _ = ∑ q₁ ∈ S₁, ∑ n ∈ PP, ∑ q₂ ∈ S₂, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then Real.log x else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hSwap]

    have hEachN : ∀ n ∈ PP,
        (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then Real.log x else 0) ≤
        (if (n : ℤ) = a then x ^ ((3 : ℝ) / 4) * Real.log x else 0) +
        (if (n : ℤ) ≠ a then ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) * Real.log x else 0) := by
      intro n _
      by_cases hna : (n : ℤ) = a
      · simp [hna]
        have hc1 : (S₁.card : ℝ) ≤ Q₁ := by
          have hc : S₁.card ≤ ⌊Q₁⌋₊ := by
            calc S₁.card ≤ (Finset.Icc 1 ⌊Q₁⌋₊).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = ⌊Q₁⌋₊ := by simp [Nat.card_Icc]
          exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith))
        have hc2 : (S₂.card : ℝ) ≤ Q₂ := by
          have hc : S₂.card ≤ ⌊Q₂⌋₊ := by
            calc S₂.card ≤ (Finset.Icc 1 ⌊Q₂⌋₊).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = ⌊Q₂⌋₊ := by simp [Nat.card_Icc]
          exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith))
        have hprod := (mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by linarith)).trans hQprod
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hprod hlogPos.le
      · simp only [hna, ne_eq, not_false_eq_true, ↓reduceIte, zero_add]
        let m : ℕ := ((n : ℤ) - a).natAbs
        have hm0 : m ≠ 0 := by dsimp [m]; omega
        have hSub : (S₁ ×ˢ S₂).filter (fun qq => ((qq.1 * qq.2 : ℕ) : ℤ) ∣ ((n : ℤ) - a)) ⊆
            m.divisors ×ˢ m.divisors := by
          intro qq hqq
          have hdvdZ := (Finset.mem_filter.mp hqq).2
          have hdvdM : qq.1 * qq.2 ∣ m := Int.natCast_dvd.mp hdvdZ
          exact Finset.mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right qq.1 qq.2).trans hdvdM, hm0⟩,
             Nat.mem_divisors.mpr ⟨(dvd_mul_left qq.2 qq.1).trans hdvdM, hm0⟩⟩
        calc
          (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then Real.log x else 0)
              = ∑ qq ∈ S₁ ×ˢ S₂, if ((qq.1 * qq.2 : ℕ) : ℤ) ∣ ((n : ℤ) - a) then Real.log x else 0 := by
            rw [Finset.sum_product]
          _ = (((S₁ ×ˢ S₂).filter (fun qq => ((qq.1 * qq.2 : ℕ) : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) * Real.log x := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((m.divisors ×ˢ m.divisors).card : ℝ) * Real.log x :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hSub)) hlogPos.le
          _ = ((m.divisors.card : ℝ) ^ 2) * Real.log x := by rw [Finset.card_product, Nat.cast_mul, sq]
    have hSplitA := (Finset.sum_le_sum hEachN).trans_eq (Finset.sum_add_distrib)

    have hA1 : (∑ n ∈ PP, if (n : ℤ) = a then x ^ ((3 : ℝ) / 4) * Real.log x else 0) ≤
        x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 10 := by
      have hcard : (PP.filter (fun n : ℕ => (n : ℤ) = a)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun n₁ h1 n₂ h2 => ?_
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        omega
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h1 : ((PP.filter (fun n : ℕ => (n : ℤ) = a)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
      have hlog10 : Real.log x ≤ (Real.log x) ^ 10 := by
        have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log x) (show 1 ≤ 10 by norm_num)
        rwa [pow_one] at this
      calc
        _ ≤ 1 * (x ^ ((3 : ℝ) / 4) * Real.log x) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = x ^ ((3 : ℝ) / 4) * Real.log x := one_mul _
        _ ≤ x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 10 := mul_le_mul_of_nonneg_left hlog10 (by positivity)

    have hA2 : (∑ n ∈ PP, if (n : ℤ) ≠ a then ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) * Real.log x else 0) ≤
        C_1 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 10 := by
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      let PPne := PP.filter (fun n : ℕ => (n : ℤ) ≠ a)
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq PPne (fun _ => (1 : ℝ))
        (fun n => (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hCS
      have hPPcard : (PPne.card : ℝ) ≤ 2 * Real.sqrt x * Real.log x := by
        have h1 : (PPne.card : ℝ) ≤ (PP.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
        have h2 := card_nonprime_prime_powers_le hN16
        have h3 : Real.sqrt (N : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hNleX
        have h4 : Real.log (N : ℝ) ≤ Real.log x :=
          Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) hNleX
        have h5 : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ 2 * Real.sqrt x * Real.log x :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) h4
            (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) (by positivity)
        exact (h1.trans h2).trans h5
      have hShift4 : (∑ n ∈ PPne, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) ^ 2) ≤
          4 * (3 : ℝ) ^ (2 ^ 4) * x * (Real.log x) ^ (2 ^ 4) := by
        let Y : ℕ := N + a.natAbs
        have hY1 : 1 ≤ Y := by dsimp [Y]; omega
        have hYle : (Y : ℝ) ≤ 2 * x := by
          have haLe : (a.natAbs : ℝ) ≤ x := by
            have : (a.natAbs : ℝ) + 4 ≤ x := (le_max_right _ _).trans ((le_max_right 16 _).trans hx)
            linarith
          dsimp [Y]; push_cast; linarith
        have hPowEq : (∑ n ∈ PPne, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) ^ 2) =
            ∑ n ∈ PPne, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) :=
          Finset.sum_congr rfl fun _ _ => by rw [← pow_mul]
        rw [hPowEq]
        have h2to1 : (∑ n ∈ PPne, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4)) ≤
            2 * ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ 4) := by
          let Spos := PPne.filter (fun n : ℕ => a < (n : ℤ))
          let Sneg := PPne.filter (fun n : ℕ => ¬ a < (n : ℤ))
          have hSp := (Finset.sum_filter_add_sum_filter_not PPne (fun n : ℕ => a < (n : ℤ))
            (fun n => ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4))).symm
          have hSide : ∀ S : Finset ℕ, S ⊆ PPne →
              Set.InjOn (fun n : ℕ => ((n : ℤ) - a).natAbs) (S : Set ℕ) →
              (∑ n ∈ S, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4)) ≤
              ∑ m ∈ Finset.Icc 1 Y, ((m.divisors.card : ℝ) ^ 4) := by
            intro S hSsub hInj
            have hImg : S.image (fun n : ℕ => ((n : ℤ) - a).natAbs) ⊆ Finset.Icc 1 Y := by
              intro m hm
              obtain ⟨n, hnS, rfl⟩ := Finset.mem_image.mp hm
              have hnPP := (Finset.mem_filter.mp (hSsub hnS)).1
              have hne := (Finset.mem_filter.mp (hSsub hnS)).2
              have hnN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnPP).1).2
              refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
              dsimp [Y]; omega
            rw [← Finset.sum_image (f := fun m : ℕ => ((m.divisors.card : ℝ) ^ 4))
              (fun x hx y hy h => hInj hx hy h)]
            exact Finset.sum_le_sum_of_subset_of_nonneg hImg (fun _ _ _ => by positivity)
          have hP := hSide Spos (Finset.filter_subset _ _) (fun n₁ h1 n₂ h2 heq => by
            dsimp only at heq
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
          have hN' := hSide Sneg (Finset.filter_subset _ _) (fun n₁ h1 n₂ h2 heq => by
            dsimp only at heq
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega)
          linarith
        have hYbd := sum_divisors_pow_le_log 4 hY1
        have hLogY : Real.log (Y : ℝ) ≤ 2 * Real.log x := by
          have hle : (Y : ℝ) ≤ x ^ 2 := by nlinarith [hYle, hx16]
          calc Real.log (Y : ℝ) ≤ Real.log (x ^ 2) := Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) hle
            _ = 2 * Real.log x := by rw [Real.log_pow]; ring
        have hlogNn : 0 ≤ Real.log (Y : ℝ) + 1 := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY1)
          linarith
        have hpow := pow_le_pow_left₀ hlogNn (show Real.log (Y : ℝ) + 1 ≤ 3 * Real.log x by linarith) (2 ^ 4)
        rw [mul_pow] at hpow
        calc
          _ ≤ 2 * ((Y : ℝ) * (Real.log (Y : ℝ) + 1) ^ (2 ^ 4)) :=
            h2to1.trans (mul_le_mul_of_nonneg_left hYbd (by norm_num))
          _ ≤ 2 * ((2 * x) * ((3 : ℝ) ^ (2 ^ 4) * (Real.log x) ^ (2 ^ 4))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hYle hpow (by positivity) (by positivity)) (by norm_num)
          _ = 4 * (3 : ℝ) ^ (2 ^ 4) * x * (Real.log x) ^ (2 ^ 4) := by ring
      have hSqrt : (∑ n ∈ PPne, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ≤
          C_1 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 9 := by
        have hprod := hCS.trans (mul_le_mul hPPcard hShift4 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
        have h1 := Real.le_sqrt_of_sq_le hprod
        have hEq : (2 * Real.sqrt x * Real.log x) * (4 * (3 : ℝ) ^ (2 ^ 4) * x * (Real.log x) ^ (2 ^ 4)) =
            (8 * (3 : ℝ) ^ (2 ^ 4)) * (Real.sqrt x * x) * (Real.log x * (Real.log x) ^ 16) := by
          ring
        rw [hEq] at h1
        have hRx : Real.sqrt (Real.sqrt x * x) = x ^ ((3 : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_add_one hxPos.ne', ← Real.rpow_mul hxPos.le]
          norm_num
        have hRl : Real.sqrt (Real.log x * (Real.log x) ^ 16) ≤ (Real.log x) ^ 9 := by
          have hle : Real.log x * (Real.log x) ^ 16 ≤ ((Real.log x) ^ 9) ^ 2 := by
            have h17 : Real.log x * (Real.log x) ^ 16 = (Real.log x) ^ 17 := by ring
            have h18 : ((Real.log x) ^ 9) ^ 2 = (Real.log x) ^ 18 := by ring
            rw [h17, h18]
            exact pow_le_pow_right₀ (by linarith) (by norm_num)
          exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
        calc
          _ ≤ C_1 * Real.sqrt (Real.sqrt x * x) * Real.sqrt (Real.log x * (Real.log x) ^ 16) := by
            dsimp [C_1]
            rwa [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h1
          _ ≤ C_1 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 9 := by
            rw [hRx]
            exact mul_le_mul_of_nonneg_left hRl (by positivity)
      calc
        (∑ n ∈ PPne, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) * Real.log x
            ≤ (C_1 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 9) * Real.log x :=
          mul_le_mul_of_nonneg_right hSqrt hlogPos.le
        _ = C_1 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 10 := by ring
    linarith [hSplitA, hA1, hA2]

  have hPartB :
      (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂,
        ((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ)) * ((PP.card : ℝ) * Real.log x)) ≤
      C_2 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 10 := by
    have hInvPhiSum : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x →
        (∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs), (1 : ℝ) / (Nat.totient q : ℝ)) ≤
        2 * C_M * (Real.log x) ^ 2 := by
      intro Q hQge1 hQleX
      have hN0Le : N₀ ≤ N := Nat.le_floor (by
        have : (N₀ : ℝ) + 4 ≤ x := (le_max_left _ _).trans ((le_max_right 16 _).trans hx)
        linarith)
      have hEach : ∀ q ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient q : ℝ) ≤ C_M * Real.log x / (q : ℝ) := by
        intro q hq
        obtain ⟨hq1, hqN⟩ := Finset.mem_Icc.mp hq
        exact (hMert N q hN0Le hq1 hqN).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) hNleX) hCMpos.le)
          (Nat.cast_nonneg q))
      have hSubN : (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 N :=
        (Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc_right (Nat.floor_mono hQleX))
      have hHarm : (∑ q ∈ Finset.Icc 1 N, (1 : ℝ) / (q : ℝ)) ≤ 2 * Real.log x := by
        have h1 : (∑ q ∈ Finset.Icc 1 N, (1 : ℝ) / (q : ℝ)) ≤ Real.log (N : ℝ) + 1 :=
          harmonic_le_log_add_one (by omega)
        have hlogLe : Real.log (N : ℝ) ≤ Real.log x :=
          Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) hNleX
        linarith [h1, hlogLe, hlogGe2]
      calc
        (∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs), (1 : ℝ) / (Nat.totient q : ℝ))
            ≤ ∑ q ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSubN (fun _ _ _ => by positivity)
        _ ≤ ∑ q ∈ Finset.Icc 1 N, (C_M * Real.log x) * ((1 : ℝ) / (q : ℝ)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          rw [mul_one_div]; exact hEach q hq
        _ = (C_M * Real.log x) * ∑ q ∈ Finset.Icc 1 N, (1 : ℝ) / (q : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (C_M * Real.log x) * (2 * Real.log x) := mul_le_mul_of_nonneg_left hHarm (by positivity)
        _ = 2 * C_M * (Real.log x) ^ 2 := by ring
    have hx34 : x ^ ((3 : ℝ) / 4) ≤ x := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (3 : ℝ) / 4 ≤ 1 by norm_num)
    have hQ1leX : Q₁ ≤ x := by nlinarith [hQ1, hQ2, hQprod, hx34]
    have hQ2leX : Q₂ ≤ x := by nlinarith [hQ1, hQ2, hQprod, hx34]
    have hS1 := hInvPhiSum Q₁ hQ1 hQ1leX
    have hS2 := hInvPhiSum Q₂ hQ2 hQ2leX
    have hPPbd : (PP.card : ℝ) * Real.log x ≤ 2 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2 := by
      have h1 := card_nonprime_prime_powers_le hN16
      have h2 : Real.sqrt (N : ℝ) ≤ x ^ ((3 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow]
        exact (Real.rpow_le_rpow (Nat.cast_nonneg N) hNleX (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      have h3 : Real.log (N : ℝ) ≤ Real.log x :=
        Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) hNleX
      have h4 : (PP.card : ℝ) ≤ 2 * x ^ ((3 : ℝ) / 4) * Real.log x :=
        h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h3
          (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) (by positivity))
      calc
        (PP.card : ℝ) * Real.log x ≤ (2 * x ^ ((3 : ℝ) / 4) * Real.log x) * Real.log x :=
          mul_le_mul_of_nonneg_right h4 hlogPos.le
        _ = 2 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2 := by ring
    have hFact :
        (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂,
          ((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ)) * ((PP.card : ℝ) * Real.log x)) =
        (∑ q₁ ∈ S₁, (1 : ℝ) / (Nat.totient q₁ : ℝ)) *
        (∑ q₂ ∈ S₂, (1 : ℝ) / (Nat.totient q₂ : ℝ)) * ((PP.card : ℝ) * Real.log x) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [← Finset.sum_mul]
    rw [hFact]
    have hLog6 : (Real.log x) ^ 6 ≤ (Real.log x) ^ 10 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    calc
      _ ≤ (2 * C_M * (Real.log x) ^ 2) * (2 * C_M * (Real.log x) ^ 2) * (2 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 2) :=
        mul_le_mul (mul_le_mul hS1 hS2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
          hPPbd (by positivity) (by positivity)
      _ = C_2 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 6 := by dsimp [C_2]; ring
      _ ≤ C_2 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 10 := mul_le_mul_of_nonneg_left hLog6 (by positivity)
  have hFinal : (1 + C_1) * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 10 +
      C_2 * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 10 = C * x ^ ((3 : ℝ) / 4) * (Real.log x) ^ 10 := by
    dsimp [C]; ring
  linarith [hMain, hPartA, hPartB, hFinal]





end
end Conjectures.Goldbach.Maynard11over21

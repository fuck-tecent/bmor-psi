import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.Digits
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.CircleDecomp
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.FirstMoment
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.PrimePairsAndFactor
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.BadSetsSmooth
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.BadSetsFactors

namespace Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares

open Finset Filter
open scoped BigOperators Classical
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

noncomputable section

private def C_lo_den : ℝ := (2 : ℝ) ^ (16006 : ℝ)

/-! ## Upper Bound on `|S|` -/

lemma card_S_upper {g b : ℕ} (hg25 : 25 ≤ g) (hb : b < g)
    (hg_ratio : (g : ℝ) / ((g : ℝ) - 1) ≤ (g : ℝ) ^ ((1 : ℝ) / 100000))
    (hfm_up : ∃ k₁ : ℕ, 20 ≤ k₁ ∧ ∀ k : ℕ, k₁ ≤ k →
      repLambda (Nat.sqrt (g ^ k)) (topBox g b k) ≤ 3 * ((topBox g b k).card : ℝ)) :
    ∃ k_up : ℕ, 20 ≤ k_up ∧ ∀ k : ℕ, k_up ≤ k →
      let A := missingSet g b k
      let S := A.filter (fun n => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p ^ 2 + q ^ 2)
      (S.card : ℝ) ≤ 193 * (A.card : ℝ) / (Real.log ((g ^ k : ℕ) : ℝ)) ^ 2 := by
  obtain ⟨k₁, hk₁20, hk₁⟩ := hfm_up
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  have htend_gk : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa [Nat.cast_pow] using tendsto_pow_atTop_atTop_of_one_lt hg_gt1
  have hcoef_pos : (0 : ℝ) < ((g : ℝ) - 1) / (2 * (g : ℝ)) := by
    have h25 : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
    have hgm : (0 : ℝ) < (g : ℝ) - 1 := by linarith
    positivity
  -- Show (1 + g^(k/2) + k * (g^k)^(3/4)) * (log (g^k))^2 ≤ |topBox g b k| eventually!
  have hk_ev : ∀ᶠ k : ℕ in atTop,
      2 * k₁ + 4 ≤ k ∧
      (1 + ((g ^ (k / 2) : ℕ) : ℝ) + (k : ℝ) * ((g ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) *
        (Real.log ((g ^ k : ℕ) : ℝ)) ^ 2 ≤ ((topBox g b k).card : ℝ) := by
    -- Since k ≤ log(g^k) / log g ≤ log(g^k), (1 + g^(k/2) + k N^(3/4)) (log N)^2 ≤ 3 N^(3/4) (log N + 1)^3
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
    have ht_pow : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 10)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp htend_gk
    filter_upwards [Filter.eventually_ge_atTop (2 * k₁ + 4),
      htend_gk.eventually_ge_atTop 256,
      htend_gk.eventually hlog_ev,
      ht_pow.eventually_ge_atTop (3 / (((g : ℝ) - 1) / (2 * (g : ℝ))))] with k hk_ge h256 hlog_le hpowb
    refine ⟨hk_ge, ?_⟩
    set N := g ^ k
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have hk_le_log : (k : ℝ) ≤ Real.log (N : ℝ) := by
      have hlogg : (1 : ℝ) ≤ Real.log (g : ℝ) := by
        have h3 : Real.exp 1 ≤ (g : ℝ) := by
          have : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
          linarith [Real.exp_one_lt_d9]
        have := Real.log_le_log (Real.exp_pos 1) h3
        rwa [Real.log_exp] at this
      have hlogN_eq : Real.log (N : ℝ) = (k : ℝ) * Real.log (g : ℝ) := by
        dsimp only [N]; rw [Nat.cast_pow, Real.log_pow]
      rw [hlogN_eq]
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    have hgk2_le : ((g ^ (k / 2) : ℕ) : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
      dsimp only [N]
      rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      refine Real.rpow_le_rpow_of_exponent_le hg_gt1.le ?_
      have hnat : 4 * (k / 2) ≤ 3 * k := by omega
      have hR : 4 * ((k / 2 : ℕ) : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hnat
      linarith
    have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow hNge1 (by norm_num)
    have hpre : (1 + ((g ^ (k / 2) : ℕ) : ℝ) + (k : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4)) * (Real.log (N : ℝ)) ^ 2 ≤
        3 * (N : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (N : ℝ) + 1) ^ 3 := by
      have hA : 1 + ((g ^ (k / 2) : ℕ) : ℝ) + (k : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) ≤
          (2 + Real.log (N : ℝ)) * (N : ℝ) ^ ((3 : ℝ) / 4) := by
        have hk_mul : (k : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ Real.log (N : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hk_le_log (by positivity)
        linarith
      have hB : (2 + Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 ≤ 3 * (Real.log (N : ℝ) + 1) ^ 3 := by
        nlinarith [sq_nonneg (Real.log (N : ℝ))]
      calc (1 + ((g ^ (k / 2) : ℕ) : ℝ) + (k : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4)) * (Real.log (N : ℝ)) ^ 2
          ≤ ((2 + Real.log (N : ℝ)) * (N : ℝ) ^ ((3 : ℝ) / 4)) * (Real.log (N : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hA (sq_nonneg _)
        _ = (N : ℝ) ^ ((3 : ℝ) / 4) * ((2 + Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2) := by ring
        _ ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * (3 * (Real.log (N : ℝ) + 1) ^ 3) :=
            mul_le_mul_of_nonneg_left hB (by positivity)
        _ = 3 * (N : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (N : ℝ) + 1) ^ 3 := by ring
    have hcard_tb := card_topBox_ge_rpow (k := k) hg25 hb (by omega) hg_ratio
    have h3_le : (3 : ℝ) ≤ (((g : ℝ) - 1) / (2 * (g : ℝ))) * (N : ℝ) ^ ((1 : ℝ) / 10) := by
      have := (div_le_iff₀ hcoef_pos).mp hpowb; linarith
    calc (1 + ((g ^ (k / 2) : ℕ) : ℝ) + (k : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4)) * (Real.log (N : ℝ)) ^ 2
        ≤ 3 * (N : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (N : ℝ) + 1) ^ 3 := hpre
      _ ≤ 3 * (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 3 * (N : ℝ) ^ ((7 : ℝ) / 8) := by rw [mul_assoc, ← Real.rpow_add hNpos]; norm_num
      _ ≤ ((((g : ℝ) - 1) / (2 * (g : ℝ))) * (N : ℝ) ^ ((1 : ℝ) / 10)) * (N : ℝ) ^ ((7 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_right h3_le (by positivity)
      _ = (((g : ℝ) - 1) / (2 * (g : ℝ))) * (N : ℝ) ^ ((39 : ℝ) / 40) := by
          rw [mul_assoc, ← Real.rpow_add hNpos]; norm_num
      _ ≤ (((g : ℝ) - 1) / (2 * (g : ℝ))) * (N : ℝ) ^ ((99999 : ℝ) / 100000) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)) hcoef_pos.le
      _ ≤ ((topBox g b k).card : ℝ) := hcard_tb
  obtain ⟨k_up, hk_up⟩ := Filter.eventually_atTop.mp hk_ev
  refine ⟨k_up, by have := (hk_up k_up le_rfl).1; omega, fun k hk => ?_⟩
  dsimp only
  obtain ⟨hk_ge, herr_le⟩ := hk_up k hk
  set N := g ^ k
  set A := missingSet g b k
  set S := A.filter (fun n => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p ^ 2 + q ^ 2)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by
    have : 25 ≤ g ^ k := by
      calc 25 ≤ g := hg25
        _ = g ^ 1 := (pow_one g).symm
        _ ≤ g ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast (show 1 < N by omega))
  -- Cover S by {g^k} ∪ Icc 1 (g^(k/2)) ∪ ⋃_{r ∈ Icc (k/2+1) k} (S_r^A ∪ S_r^B)
  let S_hi (r : ℕ) : Finset ℕ := (topBox g b r).filter (fun n =>
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      ((g ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ (p : ℝ) ∧
      ((g ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ (q : ℝ) ∧ n = p ^ 2 + q ^ 2)
  let S_lo (r : ℕ) : Finset ℕ := (topBox g b r).filter (fun n =>
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      ((p : ℝ) < ((g ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ∨ (q : ℝ) < ((g ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ∧
      n = p ^ 2 + q ^ 2)
  have hS_sub : S ⊆ ({N} ∪ Finset.Icc 1 (g ^ (k / 2))) ∪
      ((Finset.Icc (k / 2 + 1) k).biUnion S_hi ∪ (Finset.Icc (k / 2 + 1) k).biUnion S_lo) := by
    intro n hn
    obtain ⟨hnA, p, q, hp, hq, heq⟩ := Finset.mem_filter.mp hn
    have hcov := missingSet_subset_union_topBoxes (by omega) (by omega) hnA
    rcases Finset.mem_union.mp hcov with hsmall | hbi
    · exact Finset.mem_union_left _ hsmall
    · obtain ⟨r, hrI, hnr⟩ := Finset.mem_biUnion.mp hbi
      obtain ⟨hr_gt, hrk⟩ := Finset.mem_Ioc.mp hrI
      refine Finset.mem_union_right _ ?_
      have hr_in : r ∈ Finset.Icc (k / 2 + 1) k := Finset.mem_Icc.mpr ⟨by omega, hrk⟩
      by_cases hbig : ((g ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ (p : ℝ) ∧ ((g ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ (q : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, hr_in,
          Finset.mem_filter.mpr ⟨hnr, p, q, hp, hq, hbig.1, hbig.2, heq⟩⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr_in,
          Finset.mem_filter.mpr ⟨hnr, p, q, hp, hq, ?_, heq⟩⟩)
        by_cases hp1 : (p : ℝ) < ((g ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
        · exact Or.inl hp1
        · exact Or.inr (lt_of_not_ge (fun hq1 => hbig ⟨not_lt.mp hp1, hq1⟩))
  -- Bound |S_hi r| ≤ 192 * |topBox g b r| / (log N)^2 for r ∈ Icc (k/2 + 1) k
  have hShi_bound : ∀ r ∈ Finset.Icc (k / 2 + 1) k,
      ((S_hi r).card : ℝ) ≤ 192 * ((topBox g b r).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    intro r hr
    obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Icc.mp hr
    have hr_k1 : k₁ ≤ r := by omega
    set Nr := g ^ r
    set Pr := Nat.sqrt Nr
    have hNr_pos : (0 : ℝ) < (Nr : ℝ) := by positivity
    have hlogNr_pos : 0 < Real.log (Nr : ℝ) := Real.log_pos (by
      have : 25 ≤ g ^ r := by
        calc 25 ≤ g := hg25
          _ = g ^ 1 := (pow_one g).symm
          _ ≤ g ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast (show 1 < Nr by omega))
    -- Every n ∈ S_hi r has at least one pair (p, q) ∈ Icc 1 Pr × Icc 1 Pr with Λ(p)Λ(q) ≥ (1/16)(log Nr)^2
    have hsum_le : ((S_hi r).card : ℝ) ≤ (16 / (Real.log (Nr : ℝ)) ^ 2) * repLambda Pr (topBox g b r) := by
      have h1 : (S_hi r).card = ∑ _n ∈ S_hi r, (1 : ℕ) := by simp
      have hpt : ∀ n ∈ S_hi r, (1 : ℝ) ≤ (16 / (Real.log (Nr : ℝ)) ^ 2) *
          ∑ m₁ ∈ Finset.Icc 1 Pr, ∑ m₂ ∈ Finset.Icc 1 Pr,
            if m₁ ^ 2 + m₂ ^ 2 = n then
              ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0 := by
        intro n hn
        obtain ⟨hn_tb, p, q, hp, hq, hp_ge, hq_ge, heq⟩ := Finset.mem_filter.mp hn
        obtain ⟨_, hhi, _⟩ := (mem_topBox_iff (by omega) (by omega)).mp hn_tb
        have hp_le : p ≤ Pr := Nat.le_sqrt.mpr (by rw [← sq]; omega)
        have hq_le : q ≤ Pr := Nat.le_sqrt.mpr (by rw [← sq]; omega)
        have hterm_ge : (1 / 16 : ℝ) * (Real.log (Nr : ℝ)) ^ 2 ≤
            ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt q := by
          have hlp : (1 / 4 : ℝ) * Real.log (Nr : ℝ) ≤ ArithmeticFunction.vonMangoldt p := by
            rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
            have := Real.log_le_log (by positivity) hp_ge
            rwa [Real.log_rpow hNr_pos] at this
          have hlq : (1 / 4 : ℝ) * Real.log (Nr : ℝ) ≤ ArithmeticFunction.vonMangoldt q := by
            rw [ArithmeticFunction.vonMangoldt_apply_prime hq]
            have := Real.log_le_log (by positivity) hq_ge
            rwa [Real.log_rpow hNr_pos] at this
          have := mul_le_mul hlp hlq (by positivity) ArithmeticFunction.vonMangoldt_nonneg
          linarith
        have hsingle : ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt q ≤
            ∑ m₁ ∈ Finset.Icc 1 Pr, ∑ m₂ ∈ Finset.Icc 1 Pr,
              if m₁ ^ 2 + m₂ ^ 2 = n then
                ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0 := by
          have hs2 := Finset.single_le_sum
            (f := fun m₂ => if p ^ 2 + m₂ ^ 2 = n then ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt m₂ else 0)
            (fun m₂ _ => by split_ifs <;> [exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl])
            (Finset.mem_Icc.mpr ⟨hq.pos, hq_le⟩)
          have hs1 := Finset.single_le_sum
            (f := fun m₁ => ∑ m₂ ∈ Finset.Icc 1 Pr,
              if m₁ ^ 2 + m₂ ^ 2 = n then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0)
            (fun m₁ _ => Finset.sum_nonneg (fun m₂ _ => by
              split_ifs <;> [exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]))
            (Finset.mem_Icc.mpr ⟨hp.pos, hp_le⟩)
          simpa [heq.symm] using hs2.trans hs1
        have hmul := mul_le_mul_of_nonneg_left (hterm_ge.trans hsingle) (by positivity : 0 ≤ 16 / (Real.log (Nr : ℝ)) ^ 2)
        have hlhs : 16 / (Real.log (Nr : ℝ)) ^ 2 * ((1 / 16 : ℝ) * (Real.log (Nr : ℝ)) ^ 2) = 1 := by
          field_simp [hlogNr_pos.ne']
        linarith
      have hswap : (∑ n ∈ topBox g b r, ∑ m₁ ∈ Finset.Icc 1 Pr, ∑ m₂ ∈ Finset.Icc 1 Pr,
          if m₁ ^ 2 + m₂ ^ 2 = n then
            ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0) =
          repLambda Pr (topBox g b r) := by
        rw [Finset.sum_comm]
        unfold repLambda
        refine Finset.sum_congr rfl (fun m₁ _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun m₂ _ => ?_)
        by_cases hm : m₁ ^ 2 + m₂ ^ 2 ∈ topBox g b r
        · simp only [hm, ite_true]
          rw [Finset.sum_ite_eq (topBox g b r) (m₁ ^ 2 + m₂ ^ 2)]
          simp [hm]
        · simp only [hm, ite_false]
          refine Finset.sum_eq_zero (fun n hn => ?_)
          have hne : m₁ ^ 2 + m₂ ^ 2 ≠ n := fun h => hm (h ▸ hn)
          simp [hne]
      calc ((S_hi r).card : ℝ) = ∑ _n ∈ S_hi r, (1 : ℝ) := by simp
        _ ≤ ∑ n ∈ S_hi r, (16 / (Real.log (Nr : ℝ)) ^ 2) *
              ∑ m₁ ∈ Finset.Icc 1 Pr, ∑ m₂ ∈ Finset.Icc 1 Pr,
                if m₁ ^ 2 + m₂ ^ 2 = n then
                  ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0 :=
            Finset.sum_le_sum hpt
        _ = (16 / (Real.log (Nr : ℝ)) ^ 2) * ∑ n ∈ S_hi r, ∑ m₁ ∈ Finset.Icc 1 Pr, ∑ m₂ ∈ Finset.Icc 1 Pr,
              if m₁ ^ 2 + m₂ ^ 2 = n then
                ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (16 / (Real.log (Nr : ℝ)) ^ 2) * ∑ n ∈ topBox g b r, ∑ m₁ ∈ Finset.Icc 1 Pr, ∑ m₂ ∈ Finset.Icc 1 Pr,
              if m₁ ^ 2 + m₂ ^ 2 = n then
                ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by
                split_ifs <;> [exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]))))
              (by positivity)
        _ = (16 / (Real.log (Nr : ℝ)) ^ 2) * repLambda Pr (topBox g b r) := by rw [hswap]
    have hlog_half : Real.log (N : ℝ) / 2 ≤ Real.log (Nr : ℝ) := by
      dsimp only [N, Nr]
      rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
      have hkr : (k : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (show k ≤ 2 * r by omega)
      have hlogg : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg (by linarith)
      nlinarith
    have hsq_half : (Real.log (N : ℝ)) ^ 2 / 4 ≤ (Real.log (Nr : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hlog_half 2
      linarith [show (Real.log (N : ℝ) / 2) ^ 2 = (Real.log (N : ℝ)) ^ 2 / 4 by ring]
    have hinv_le : 16 / (Real.log (Nr : ℝ)) ^ 2 ≤ 64 / (Real.log (N : ℝ)) ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hlogNr_pos) (sq_pos_of_pos hlogN_pos)]
      linarith
    calc ((S_hi r).card : ℝ) ≤ (16 / (Real.log (Nr : ℝ)) ^ 2) * repLambda Pr (topBox g b r) := hsum_le
      _ ≤ (16 / (Real.log (Nr : ℝ)) ^ 2) * (3 * ((topBox g b r).card : ℝ)) :=
          mul_le_mul_of_nonneg_left (hk₁ r hr_k1) (by positivity)
      _ ≤ (64 / (Real.log (N : ℝ)) ^ 2) * (3 * ((topBox g b r).card : ℝ)) :=
          mul_le_mul_of_nonneg_right hinv_le (by positivity)
      _ = 192 * ((topBox g b r).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
  -- Bound |S_lo r| ≤ N^(3/4) for each r ∈ Icc (k/2 + 1) k
  have hSlo_bound : ∀ r ∈ Finset.Icc (k / 2 + 1) k, ((S_lo r).card : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
    intro r hr
    obtain ⟨_, hr_hi⟩ := Finset.mem_Icc.mp hr
    set Q := Finset.Icc 1 (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 4))) ×ˢ Finset.Icc 1 (Nat.sqrt N)
    have hsub_lo : S_lo r ⊆ Q.image (fun ab => ab.1 ^ 2 + ab.2 ^ 2) := by
      intro n hn
      obtain ⟨hn_tb, p, q, hp, hq, hlt, heq⟩ := Finset.mem_filter.mp hn
      obtain ⟨_, hhi, _⟩ := (mem_topBox_iff (by omega) (by omega)).mp hn_tb
      have hNr_le : ((g ^ r : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by omega) hr_hi
      have hr4_le : ((g ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hNr_le (by norm_num)
      have hnN : n ≤ N := hhi.le.trans (Nat.pow_le_pow_right (by omega) hr_hi)
      have hp_le : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by rw [← sq]; omega)
      have hq_le : q ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by rw [← sq]; omega)
      rcases hlt with hpl | hql
      · exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hp.pos, (Nat.le_floor_iff (by positivity)).mpr (hpl.le.trans hr4_le)⟩,
           Finset.mem_Icc.mpr ⟨hq.pos, hq_le⟩⟩, heq.symm⟩
      · exact Finset.mem_image.mpr ⟨(q, p), Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hq.pos, (Nat.le_floor_iff (by positivity)).mpr (hql.le.trans hr4_le)⟩,
           Finset.mem_Icc.mpr ⟨hp.pos, hp_le⟩⟩, by rw [add_comm]; exact heq.symm⟩
    have hcard_le : (S_lo r).card ≤ Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 4)) * Nat.sqrt N := by
      calc (S_lo r).card ≤ (Q.image (fun ab => ab.1 ^ 2 + ab.2 ^ 2)).card := Finset.card_le_card hsub_lo
        _ ≤ Q.card := Finset.card_image_le
        _ = Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 4)) * Nat.sqrt N := by dsimp only [Q]; simp [Finset.card_product, Nat.card_Icc]
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hsqrt_le : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (Nat.cast_nonneg _) hNpos.le]
      exact_mod_cast (show (Nat.sqrt N) ^ 2 ≤ N by rw [sq]; exact Nat.sqrt_le N)
    calc ((S_lo r).card : ℝ) ≤ (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) * (Nat.sqrt N : ℝ) := by exact_mod_cast hcard_le
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 2) :=
          mul_le_mul (Nat.floor_le (by positivity)) hsqrt_le (Nat.cast_nonneg _) (by positivity)
      _ = (N : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hNpos]; norm_num
  -- Combine all pieces!
  have hcard_S_nat : S.card ≤ 1 + g ^ (k / 2) +
      (∑ r ∈ Finset.Icc (k / 2 + 1) k, (S_hi r).card) +
      (∑ r ∈ Finset.Icc (k / 2 + 1) k, (S_lo r).card) := by
    have h1 := Finset.card_le_card hS_sub
    have h2 : ({N} ∪ Finset.Icc 1 (g ^ (k / 2))).card ≤ 1 + g ^ (k / 2) := by
      calc ({N} ∪ Finset.Icc 1 (g ^ (k / 2))).card
          ≤ ({N} : Finset ℕ).card + (Finset.Icc 1 (g ^ (k / 2))).card := Finset.card_union_le _ _
        _ = 1 + g ^ (k / 2) := by simp [Nat.card_Icc]
    have h3 : ((Finset.Icc (k / 2 + 1) k).biUnion S_hi ∪ (Finset.Icc (k / 2 + 1) k).biUnion S_lo).card ≤
        (∑ r ∈ Finset.Icc (k / 2 + 1) k, (S_hi r).card) + (∑ r ∈ Finset.Icc (k / 2 + 1) k, (S_lo r).card) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
    have h4 := Finset.card_union_le ({N} ∪ Finset.Icc 1 (g ^ (k / 2)))
      ((Finset.Icc (k / 2 + 1) k).biUnion S_hi ∪ (Finset.Icc (k / 2 + 1) k).biUnion S_lo)
    omega
  have hsum_topBox_le_A : (∑ r ∈ Finset.Icc (k / 2 + 1) k, ((topBox g b r).card : ℝ)) ≤ (A.card : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (Finset.Icc (k / 2 + 1) k : Set ℕ) (topBox g b) := by
      intro r1 hr1 r2 hr2 hne
      exact topBox_disjoint (by omega) (by have := (Finset.mem_Icc.mp hr1).1; omega)
        (by have := (Finset.mem_Icc.mp hr2).1; omega) hne
    have hsub_A : (Finset.Icc (k / 2 + 1) k).biUnion (topBox g b) ⊆ A := by
      intro n hn
      obtain ⟨r, hrI, hnr⟩ := Finset.mem_biUnion.mp hn
      have hnr_r : n ∈ missingSet g b r :=
        topBox_subset_missingSet (by omega) (by have := (Finset.mem_Icc.mp hrI).1; omega) hnr
      obtain ⟨hI, hdig⟩ := Finset.mem_filter.mp hnr_r
      have hle_k : n ≤ g ^ k := (Finset.mem_Icc.mp hI).2.trans
        (Nat.pow_le_pow_right (by omega) (Finset.mem_Icc.mp hrI).2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, hle_k⟩, hdig⟩
    have hnat : ∑ r ∈ Finset.Icc (k / 2 + 1) k, (topBox g b r).card ≤ A.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub_A
    exact_mod_cast hnat
  have htop_le_A : ((topBox g b k).card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (topBox_subset_missingSet (g := g) (b := b) (k := k) (by omega) (by omega))
  have hsum_Shi : (∑ r ∈ Finset.Icc (k / 2 + 1) k, ((S_hi r).card : ℝ)) ≤
      192 * (A.card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    calc (∑ r ∈ Finset.Icc (k / 2 + 1) k, ((S_hi r).card : ℝ))
        ≤ ∑ r ∈ Finset.Icc (k / 2 + 1) k, (192 * ((topBox g b r).card : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
          Finset.sum_le_sum hShi_bound
      _ = (192 / (Real.log (N : ℝ)) ^ 2) * ∑ r ∈ Finset.Icc (k / 2 + 1) k, ((topBox g b r).card : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ (192 / (Real.log (N : ℝ)) ^ 2) * (A.card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_topBox_le_A (by positivity)
      _ = 192 * (A.card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
  have hsum_Slo : (∑ r ∈ Finset.Icc (k / 2 + 1) k, ((S_lo r).card : ℝ)) ≤ (k : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) := by
    have hcard_I : ((Finset.Icc (k / 2 + 1) k).card : ℝ) ≤ (k : ℝ) := by
      have : (Finset.Icc (k / 2 + 1) k).card ≤ k := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    calc (∑ r ∈ Finset.Icc (k / 2 + 1) k, ((S_lo r).card : ℝ))
        ≤ ∑ _r ∈ Finset.Icc (k / 2 + 1) k, (N : ℝ) ^ ((3 : ℝ) / 4) := Finset.sum_le_sum hSlo_bound
      _ = ((Finset.Icc (k / 2 + 1) k).card : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) := by simp
      _ ≤ (k : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) := mul_le_mul_of_nonneg_right hcard_I (by positivity)
  have herr_div : 1 + ((g ^ (k / 2) : ℕ) : ℝ) + (k : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) ≤
      (A.card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hlogN_pos)]
    exact herr_le.trans htop_le_A
  have hcard_S_R : (S.card : ℝ) ≤ 1 + ((g ^ (k / 2) : ℕ) : ℝ) +
      (∑ r ∈ Finset.Icc (k / 2 + 1) k, ((S_hi r).card : ℝ)) +
      (∑ r ∈ Finset.Icc (k / 2 + 1) k, ((S_lo r).card : ℝ)) := by
    have h : (S.card : ℝ) ≤ ((1 + g ^ (k / 2) +
        (∑ r ∈ Finset.Icc (k / 2 + 1) k, (S_hi r).card) +
        (∑ r ∈ Finset.Icc (k / 2 + 1) k, (S_lo r).card) : ℕ) : ℝ) := by exact_mod_cast hcard_S_nat
    simpa [Nat.cast_add, Nat.cast_sum] using h
  linarith [show 193 * (A.card : ℝ) / (Real.log (N : ℝ)) ^ 2 =
    (A.card : ℝ) / (Real.log (N : ℝ)) ^ 2 + 192 * (A.card : ℝ) / (Real.log (N : ℝ)) ^ 2 by ring]

/-! ## Lower Bound on `|S|` -/

lemma card_S_lower (hGRH : GRH)
    {g₁ : ℕ} (hg₁25 : 25 ≤ g₁)
    (hg₁_prop : ∀ g : ℕ, g₁ ≤ g →
      10 + 2 * Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 100) ∧
      8 + Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000) ∧
      (g : ℝ) / ((g : ℝ) - 1) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000) ∧
      (g : ℝ) / ((g : ℝ) - 1) ≤ (g : ℝ) ^ ((1 : ℝ) / 100000))
    (hfm_lo : ∀ g b : ℕ, g₁ ≤ g → b < g →
      ∃ k₁ : ℕ, 20 ≤ k₁ ∧ ∀ k : ℕ, k₁ ≤ k →
        (1 / 4 : ℝ) * ((topBox g b k).card : ℝ) ≤ repLambda (Nat.sqrt (g ^ k)) (topBox g b k)) :
    ∀ g b : ℕ, g₁ ≤ g → b < g →
      ∃ k_low : ℕ, 20 ≤ k_low ∧ ∀ k : ℕ, k_low ≤ k →
        let A := missingSet g b k
        let S := A.filter (fun n => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p ^ 2 + q ^ 2)
        ((1 / 10 : ℝ) / C_lo_den) * (A.card : ℝ) /
            ((Real.log ((g ^ k : ℕ) : ℝ)) ^ 3 * (Real.log (Real.log ((g ^ k : ℕ) : ℝ))) ^ 4) ≤ (S.card : ℝ) := by
  have hg₁_prop3 : ∀ g : ℕ, g₁ ≤ g →
      10 + 2 * Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 100) ∧
      8 + Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000) ∧
      (g : ℝ) / ((g : ℝ) - 1) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000) := fun g hg =>
    ⟨(hg₁_prop g hg).1, (hg₁_prop g hg).2.1, (hg₁_prop g hg).2.2.1⟩
  have hsum_lo_all := sum_r0Star_topBox_lower hGRH hg₁25 (fun g hg => (hg₁_prop g hg).2.2.2) hfm_lo
  have hB_sq_lo_all := sum_r0Star_B_sq_lo_le hGRH hg₁25 hg₁_prop3
  have hB1_all := sum_r0Star_B1_le hGRH hg₁25 hg₁_prop3
  have hB2_all := sum_r0Star_B2_le hGRH hg₁25 hg₁_prop3
  have hB3_all := sum_r0Star_B3_le hGRH hg₁25 hg₁_prop3
  have hB4_all := sum_r0Star_B4_le hGRH hg₁25 hg₁_prop3
  intro g b hg hb
  have hg25 : 25 ≤ g := hg₁25.trans hg
  obtain ⟨k_lb, hk_lb20, hk_lb⟩ := hsum_lo_all g b hg hb
  obtain ⟨k_hi, _, hk_hi⟩ := sum_r0Star_B_sq_hi_le hg25 hb (hg₁_prop g hg).2.2.2
  obtain ⟨k_sq, _, hk_sq⟩ := hB_sq_lo_all g b hg hb
  obtain ⟨k_1, _, hk_1⟩ := hB1_all g b hg hb
  obtain ⟨k_2, _, hk_2⟩ := hB2_all g b hg hb
  obtain ⟨k_3, _, hk_3⟩ := hB3_all g b hg hb
  obtain ⟨k_4, _, hk_4⟩ := hB4_all g b hg hb
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  have htend_gk : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa [Nat.cast_pow] using tendsto_pow_atTop_atTop_of_one_lt hg_gt1
  have htend_logN : Tendsto (fun k : ℕ => Real.log ((g ^ k : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp htend_gk
  have htend_llN : Tendsto (fun k : ℕ => Real.log (Real.log ((g ^ k : ℕ) : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp htend_logN
  have htend_lllN : Tendsto (fun k : ℕ => Real.log (Real.log (Real.log ((g ^ k : ℕ) : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp htend_llN
  -- Also ensure all parameter orderings hold: 2 ≤ z₀ ≤ z₁ ≤ D, N^(1/16000) ≥ 2, log log N ≥ 2, log log log N ≥ 2
  have hk_ev : ∀ᶠ k : ℕ in atTop,
      max (max (max k_lb k_hi) (max k_sq k_1)) (max (max k_2 k_3) k_4) ≤ k ∧
      256 ≤ g ^ k ∧
      (2 : ℝ) ≤ ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 16000) ∧
      ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000) / 2 ≤ (D_param (g ^ k) : ℝ) ∧
      (2 : ℝ) ≤ z0_param (g ^ k) ∧
      z0_param (g ^ k) ≤ z1_param (g ^ k) ∧
      z1_param (g ^ k) ≤ (D_param (g ^ k) : ℝ) ∧
      (2 : ℝ) ≤ Real.log (Real.log ((g ^ k : ℕ) : ℝ)) ∧
      (2 : ℝ) ≤ Real.log (Real.log (Real.log ((g ^ k : ℕ) : ℝ))) := by
    have ht16 : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 16000)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16000)).comp htend_gk
    have ht8 : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8000)).comp htend_gk
    have hlog_o := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num : (0 : ℝ) < 1 / 400000)
    filter_upwards [Filter.eventually_ge_atTop (max (max (max k_lb k_hi) (max k_sq k_1)) (max (max k_2 k_3) k_4)),
      htend_gk.eventually_ge_atTop 256, ht16.eventually_ge_atTop 2, ht8.eventually_ge_atTop 22,
      htend_logN.eventually_ge_atTop 100000, htend_logN.eventually hlog_o,
      htend_llN.eventually_ge_atTop 20, htend_lllN.eventually_ge_atTop 2]
      with k hkmax h256 h2_16 hD22 hlog10 hlo hll20 hlll2
    set N := g ^ k
    have hD_ge : (N : ℝ) ^ ((1 : ℝ) / 8000) / 2 ≤ (D_param N : ℝ) := by
      have := Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / 8000)); dsimp only [D_param]; linarith
    have hD10 : (10 : ℝ) ≤ (D_param N : ℝ) := by linarith
    have hlogD : Real.log (N : ℝ) / 10000 ≤ Real.log (D_param N : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hD_ge
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by linarith)] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
    rw [Real.norm_of_nonneg hll_pos.le, Real.norm_of_nonneg (by positivity)] at hlo
    have hlogz0_ge2 : (2 : ℝ) ≤ Real.log (z0_param N) := by
      dsimp only [z0_param, u_param]
      rw [Real.log_rpow (by linarith), one_div_mul_eq_div, le_div_iff₀ (by linarith)]
      have hsqrt : (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) ≤ Real.log (N : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one _)
      linarith
    have hz0_ge2 : (2 : ℝ) ≤ z0_param N := by
      have h1 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have h2 := h1.trans (Real.exp_le_exp.mpr hlogz0_ge2)
      dsimp only [z0_param] at h2 ⊢
      rwa [Real.exp_log (Real.rpow_pos_of_pos (by linarith) _)] at h2
    have hL1_ge1 : (1 : ℝ) ≤ (L1_param N : ℝ) := by
      have : 4 * Real.log (Real.log (Real.log (N : ℝ))) ≤ (L1_param N : ℝ) := Nat.le_ceil _
      linarith
    have hL1_le_u : (L1_param N : ℝ) ≤ u_param N := by
      have hlll_le : Real.log (Real.log (Real.log (N : ℝ))) ≤ Real.log (Real.log (N : ℝ)) / 2 := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.log (Real.log (N : ℝ)) / 2 by linarith)
        rw [Real.log_div hll_pos.ne' (by norm_num)] at h1
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hlt : (L1_param N : ℝ) < 4 * Real.log (Real.log (Real.log (N : ℝ))) + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      dsimp only [u_param]; linarith
    have hz0_le_z1 : z0_param N ≤ z1_param N := by
      dsimp only [z0_param, z1_param]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (one_div_le_one_div_of_le (by linarith) hL1_le_u)
    have hz1_le_D : z1_param N ≤ (D_param N : ℝ) := by
      dsimp only [z1_param]
      have h1 : 1 / (L1_param N : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hL1_ge1
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) h1).trans_eq (Real.rpow_one _)
    exact ⟨hkmax, by exact_mod_cast h256, h2_16, hD_ge, hz0_ge2, hz0_le_z1, hz1_le_D, by linarith, hlll2⟩
  obtain ⟨k_low, hk_low⟩ := Filter.eventually_atTop.mp hk_ev
  refine ⟨k_low, hk_lb20.trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (hk_low k_low le_rfl).1))),
    fun k hk => ?_⟩
  dsimp only
  obtain ⟨hkmax, hN256, hN2_16, hD_ge, hz0_2, hz0_z1, hz1_D, hll2, hlll2⟩ := hk_low k hk
  set N := g ^ k
  set D := D_param N
  set z₀ := z0_param N
  set L₁ := L1_param N
  set z₁ := z1_param N
  set M₃ := M3_param N
  set T₁ := T1_param N
  set A := missingSet g b k
  set S := A.filter (fun n => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p ^ 2 + q ^ 2)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  -- Define the 6 bad sets and S_good
  set S_pos := (topBox g b k).filter (fun n => 0 < r0Star N n)
  set B_sq_hi := (topBox g b k).filter (fun n =>
    0 < r0Star N n ∧ ∃ p : ℕ, p.Prime ∧ Real.sqrt (D : ℝ) < (p : ℝ) ∧ p ^ 2 ∣ n)
  set B_sq_lo := (topBox g b k).filter (fun n =>
    0 < r0Star N n ∧ ∃ p : ℕ, p.Prime ∧ z₀ < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (D : ℝ) ∧ p ^ 2 ∣ n)
  set B₁ := (topBox g b k).filter (fun n =>
    0 < r0Star N n ∧ D < rangePart n (fun p => p ≠ 2 ∧ (p : ℝ) ≤ z₀))
  set B₂ := (topBox g b k).filter (fun n =>
    0 < r0Star N n ∧ L₁ ≤ (rangePart n (fun p => z₀ < (p : ℝ) ∧ (p : ℝ) ≤ z₁)).primeFactors.card)
  set B₃ := (topBox g b k).filter (fun n =>
    0 < r0Star N n ∧ M₃ ≤ (rangePart n (fun p => z₁ < (p : ℝ) ∧ (p : ℝ) ≤ (D : ℝ))).primeFactors.card)
  set B₄ := (topBox g b k).filter (fun n =>
    0 < r0Star N n ∧ rangePart n (fun p => p ≠ 2 ∧ (p : ℝ) ≤ z₀) ≤ D ∧
    T₁ < ((rangePart n (fun p => p ≠ 2 ∧ (p : ℝ) ≤ z₀)).divisors.card : ℝ))
  set B_all := B_sq_hi ∪ B_sq_lo ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄
  set S_good := S_pos \ B_all
  -- 1. S_good ⊆ S
  have hSgood_sub : S_good ⊆ S := by
    intro n hn
    have hn_pos := (Finset.mem_sdiff.mp hn).1
    obtain ⟨hn_tb, hr0⟩ := Finset.mem_filter.mp hn_pos
    obtain ⟨p, q, _, _, hp, hq, _, _, _, heq⟩ := r0Star_pos_exists_primes hr0
    exact Finset.mem_filter.mpr
      ⟨topBox_subset_missingSet (by omega) (by omega) hn_tb, p, q, hp, hq, heq.symm⟩
  -- 2. ∑_{n ∈ S_good} r0Star N n ≥ (3/10) |topBox| / (log N)^2
  have hsum_good_ge : (3 / 10 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
      ∑ n ∈ S_good, (r0Star N n : ℝ) := by
    have hsum_pos_eq : (∑ n ∈ S_pos, (r0Star N n : ℝ)) = ∑ n ∈ topBox g b k, (r0Star N n : ℝ) := by
      dsimp only [S_pos]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      by_cases h : 0 < r0Star N n
      · simp [h]
      · have h0 : r0Star N n = 0 := by omega
        simp [h, h0]
    have hlb : (3 / 5 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
        ∑ n ∈ topBox g b k, (r0Star N n : ℝ) := by
      convert hk_lb k (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hkmax)))
    have hb1 : (∑ n ∈ B_sq_hi, (r0Star N n : ℝ)) ≤
        (1 / 20 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      convert hk_hi k (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hkmax)))
    have hb2 : (∑ n ∈ B_sq_lo, (r0Star N n : ℝ)) ≤
        (1 / 20 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      convert hk_sq k (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hkmax)))
    have hb3 : (∑ n ∈ B₁, (r0Star N n : ℝ)) ≤
        (1 / 20 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      convert hk_1 k (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hkmax)))
    have hb4 : (∑ n ∈ B₂, (r0Star N n : ℝ)) ≤
        (1 / 20 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      convert hk_2 k (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hkmax)))
    have hb5 : (∑ n ∈ B₃, (r0Star N n : ℝ)) ≤
        (1 / 20 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      convert hk_3 k (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hkmax)))
    have hb6 : (∑ n ∈ B₄, (r0Star N n : ℝ)) ≤
        (1 / 20 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      convert hk_4 k (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hkmax))
    have hsum_union_le : ∀ X Y : Finset ℕ,
        (∑ n ∈ X ∪ Y, (r0Star N n : ℝ)) ≤ (∑ n ∈ X, (r0Star N n : ℝ)) + ∑ n ∈ Y, (r0Star N n : ℝ) := by
      intro X Y
      have h := Finset.sum_union_inter (s₁ := X) (s₂ := Y) (f := fun n => (r0Star N n : ℝ))
      have hnn : 0 ≤ ∑ n ∈ X ∩ Y, (r0Star N n : ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      linarith
    have hBall_le : (∑ n ∈ B_all, (r0Star N n : ℝ)) ≤
        (6 / 20 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      have h1 := hsum_union_le (B_sq_hi ∪ B_sq_lo ∪ B₁ ∪ B₂ ∪ B₃) B₄
      have h2 := hsum_union_le (B_sq_hi ∪ B_sq_lo ∪ B₁ ∪ B₂) B₃
      have h3 := hsum_union_le (B_sq_hi ∪ B_sq_lo ∪ B₁) B₂
      have h4 := hsum_union_le (B_sq_hi ∪ B_sq_lo) B₁
      have h5 := hsum_union_le B_sq_hi B_sq_lo
      have h6 : 6 * ((1 / 20 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2) =
          (6 / 20 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
      linarith
    have hsdiff_ge : (∑ n ∈ S_pos, (r0Star N n : ℝ)) - (∑ n ∈ B_all, (r0Star N n : ℝ)) ≤
        ∑ n ∈ S_good, (r0Star N n : ℝ) := by
      have hsub_u : S_pos ⊆ S_good ∪ B_all := by
        intro n hn; dsimp only [S_good]
        by_cases hb : n ∈ B_all
        · exact Finset.mem_union_right _ hb
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hn, hb⟩)
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n => (r0Star N n : ℝ)) hsub_u
        (fun _ _ _ => Nat.cast_nonneg _)
      have h2 := hsum_union_le S_good B_all
      linarith
    rw [hsum_pos_eq] at hsdiff_ge
    have hdiff_eq : (3 / 5 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 -
        (6 / 20 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 =
        (3 / 10 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
    linarith
  -- 3. Pointwise upper bound on S_good: r0Star N n ≤ C_lo_den * (log N) * (log log N)^4
  have hpt_good : ∀ n ∈ S_good,
      (r0Star N n : ℝ) ≤ C_lo_den * Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 4 := by
    intro n hn
    obtain ⟨hn_pos, hn_not_bad⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hn_tb, hr0_pos⟩ := Finset.mem_filter.mp hn_pos
    have hnot_sq_hi : n ∉ B_sq_hi := fun h => hn_not_bad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))))
    have hnot_sq_lo : n ∉ B_sq_lo := fun h => hn_not_bad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))))
    have hnot_B1 : n ∉ B₁ := fun h => hn_not_bad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))))
    have hnot_B2 : n ∉ B₂ := fun h => hn_not_bad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have hnot_B3 : n ∉ B₃ := fun h => hn_not_bad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hnot_B4 : n ∉ B₄ := fun h => hn_not_bad (Finset.mem_union_right _ h)
    have hprops := r0Star_pos_props hN256 hr0_pos
    have hn0 : n ≠ 0 := by omega
    have hdecomp := four_range_decomp hn0 hz0_2 hz0_z1 hz1_D
    set n₀ := rangePart n (fun p => p = 2)
    set n₁ := rangePart n (fun p => p ≠ 2 ∧ (p : ℝ) ≤ z₀)
    set n₂ := rangePart n (fun p => z₀ < (p : ℝ) ∧ (p : ℝ) ≤ z₁)
    set n₃ := rangePart n (fun p => z₁ < (p : ℝ) ∧ (p : ℝ) ≤ (D : ℝ))
    set n₄ := rangePart n (fun p => (D : ℝ) < (p : ℝ))
    -- n₀.divisors.card = 2
    have hd0 : (n₀.divisors.card : ℝ) = 2 := by
      have h0 : n₀ = 2 := by rw [hdecomp.2.1, hprops.2.2.1, pow_one]
      rw [h0]; norm_cast
    -- n₁.divisors.card ≤ T₁
    have hn1_le_D : n₁ ≤ D := by
      by_contra hgt
      exact hnot_B1 (Finset.mem_filter.mpr ⟨hn_tb, hr0_pos, lt_of_not_ge hgt⟩)
    have hd1 : (n₁.divisors.card : ℝ) ≤ T₁ := by
      by_contra hgt
      exact hnot_B4 (Finset.mem_filter.mpr ⟨hn_tb, hr0_pos, hn1_le_D, lt_of_not_ge hgt⟩)
    -- No prime > z₀ has p^2 ∣ n
    have hno_sq : ∀ p : ℕ, p.Prime → z₀ < (p : ℝ) → ¬ p ^ 2 ∣ n := by
      intro p hp hp_gt hp2
      by_cases hle : (p : ℝ) ≤ Real.sqrt (D : ℝ)
      · exact hnot_sq_lo (Finset.mem_filter.mpr ⟨hn_tb, hr0_pos, p, hp, hp_gt, hle, hp2⟩)
      · exact hnot_sq_hi (Finset.mem_filter.mpr ⟨hn_tb, hr0_pos, p, hp, lt_of_not_ge hle, hp2⟩)
    -- n₂ is squarefree and n₂.primeFactors.card ≤ L₁
    have hn2_sq : Squarefree n₂ := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hp2
      have hp2' : p ^ 2 ∣ n₂ := by simpa [sq] using hp2
      have hpn2 : p ∈ n₂.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_left p p).trans hp2, (rangePart_pos n _).ne'⟩
      have hm := (rangePart_primeFactors hn0 (fun p => z₀ < (p : ℝ) ∧ (p : ℝ) ≤ z₁)) ▸ hpn2
      have hp_gt : z₀ < (p : ℝ) := (Finset.mem_filter.mp hm).2.1
      exact hno_sq p hp hp_gt (hp2'.trans (rangePart_dvd hn0 _))
    have hn2_card_le : n₂.primeFactors.card ≤ L₁ := by
      by_contra hgt
      exact hnot_B2 (Finset.mem_filter.mpr ⟨hn_tb, hr0_pos, le_of_lt (lt_of_not_ge hgt)⟩)
    have hd2 : (n₂.divisors.card : ℝ) ≤ (2 : ℝ) ^ L₁ := by
      rw [card_divisors_of_squarefree (rangePart_pos n _).ne' hn2_sq, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) hn2_card_le
    -- n₃ is squarefree and n₃.primeFactors.card ≤ M₃
    have hn3_sq : Squarefree n₃ := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hp2
      have hp2' : p ^ 2 ∣ n₃ := by simpa [sq] using hp2
      have hpn3 : p ∈ n₃.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_left p p).trans hp2, (rangePart_pos n _).ne'⟩
      have hm := (rangePart_primeFactors hn0 (fun p => z₁ < (p : ℝ) ∧ (p : ℝ) ≤ (D : ℝ))) ▸ hpn3
      have hp_gt : z₀ < (p : ℝ) := lt_of_le_of_lt hz0_z1 (Finset.mem_filter.mp hm).2.1
      exact hno_sq p hp hp_gt (hp2'.trans (rangePart_dvd hn0 _))
    have hn3_card_le : n₃.primeFactors.card ≤ M₃ := by
      by_contra hgt
      exact hnot_B3 (Finset.mem_filter.mpr ⟨hn_tb, hr0_pos, le_of_lt (lt_of_not_ge hgt)⟩)
    have hd3 : (n₃.divisors.card : ℝ) ≤ (2 : ℝ) ^ M₃ := by
      rw [card_divisors_of_squarefree (rangePart_pos n _).ne' hn3_sq, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) hn3_card_le
    -- n₄.divisors.card ≤ 2^16001
    have hd4 : (n₄.divisors.card : ℝ) ≤ (2 : ℝ) ^ (16001 : ℝ) := by
      rw [show (16001 : ℝ) = ((16001 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact card_divisors_large_part_le (by omega) hN2_16 hn0 hprops.2.1 hD_ge
    -- Bound (log log N)^(1/10) * 2^(L₁ + M₃) ≤ 4 * (log log N)^4
    have hpow_ll : (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 10) * ((2 : ℝ) ^ L₁ * (2 : ℝ) ^ M₃) ≤
        4 * (Real.log (Real.log (N : ℝ))) ^ 4 := by
      rw [← pow_add]
      have hL1_lt : (L₁ : ℝ) ≤ 4 * Real.log (Real.log (Real.log (N : ℝ))) + 1 :=
        (Nat.ceil_lt_add_one (by linarith)).le
      have hM3_lt : (M₃ : ℝ) ≤ (1 / 2 : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) + 1 :=
        (Nat.ceil_lt_add_one (by linarith)).le
      have hsum_lm : ((L₁ + M₃ : ℕ) : ℝ) ≤ (9 / 2 : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) + 2 := by
        push_cast; linarith
      have h2pow : (2 : ℝ) ^ (L₁ + M₃) ≤ 4 * (Real.log (Real.log (N : ℝ))) ^ ((9 / 2 : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast (2 : ℝ) (L₁ + M₃)]
        calc (2 : ℝ) ^ ((L₁ + M₃ : ℕ) : ℝ)
            ≤ (2 : ℝ) ^ ((9 / 2 : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) + 2) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hsum_lm
          _ = (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ ((9 / 2 : ℝ) * Real.log (Real.log (Real.log (N : ℝ)))) := by
              rw [Real.rpow_add (by norm_num), mul_comm]
          _ = 4 * (Real.log (Real.log (N : ℝ))) ^ ((9 / 2 : ℝ) * Real.log 2) := by
              have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
              have h2e : (2 : ℝ) ^ ((9 / 2 : ℝ) * Real.log (Real.log (Real.log (N : ℝ)))) =
                  (Real.log (Real.log (N : ℝ))) ^ ((9 / 2 : ℝ) * Real.log 2) := by
                rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by linarith)]
                congr 1; ring
              rw [h22, h2e]
      have hexp_le : (1 : ℝ) / 10 + (9 / 2 : ℝ) * Real.log 2 ≤ 4 := by
        linarith [Real.log_two_lt_d9]
      calc (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 10) * (2 : ℝ) ^ (L₁ + M₃)
          ≤ (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 10) *
              (4 * (Real.log (Real.log (N : ℝ))) ^ ((9 / 2 : ℝ) * Real.log 2)) :=
            mul_le_mul_of_nonneg_left h2pow (by positivity)
        _ = 4 * ((Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 10) *
              (Real.log (Real.log (N : ℝ))) ^ ((9 / 2 : ℝ) * Real.log 2)) := by ring
        _ = 4 * (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 10 + (9 / 2 : ℝ) * Real.log 2) := by
            rw [← Real.rpow_add (by linarith)]
        _ ≤ 4 * (Real.log (Real.log (N : ℝ))) ^ (4 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le) (by norm_num)
        _ = 4 * (Real.log (Real.log (N : ℝ))) ^ 4 := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hdiv_cast : (n.divisors.card : ℝ) =
        (n₀.divisors.card : ℝ) * (n₁.divisors.card : ℝ) * (n₂.divisors.card : ℝ) *
          (n₃.divisors.card : ℝ) * (n₄.divisors.card : ℝ) := by
      rw [hdecomp.2.2]; push_cast; rfl
    have hT1_nn : 0 ≤ T₁ := by dsimp only [T₁, T1_param]; positivity
    have hprod_div : (n.divisors.card : ℝ) ≤
        2 * T₁ * (2 : ℝ) ^ L₁ * (2 : ℝ) ^ M₃ * (2 : ℝ) ^ (16001 : ℝ) := by
      rw [hdiv_cast, hd0]
      have h01 : 2 * (n₁.divisors.card : ℝ) ≤ 2 * T₁ := mul_le_mul_of_nonneg_left hd1 (by norm_num)
      have h012 : 2 * (n₁.divisors.card : ℝ) * (n₂.divisors.card : ℝ) ≤ 2 * T₁ * (2 : ℝ) ^ L₁ :=
        mul_le_mul h01 hd2 (Nat.cast_nonneg _) (by positivity)
      have h0123 : 2 * (n₁.divisors.card : ℝ) * (n₂.divisors.card : ℝ) * (n₃.divisors.card : ℝ) ≤
          2 * T₁ * (2 : ℝ) ^ L₁ * (2 : ℝ) ^ M₃ :=
        mul_le_mul h012 hd3 (Nat.cast_nonneg _) (by positivity)
      exact mul_le_mul h0123 hd4 (Nat.cast_nonneg _) (by positivity)
    have hr0_le := r0Star_le_four_divisors (N := N) hprops.1
    have hC_eq : 4 * (2 * ((2 : ℝ) ^ (16001 : ℝ) * 4)) = C_lo_den := by
      dsimp only [C_lo_den]
      have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
      calc 4 * (2 * ((2 : ℝ) ^ (16001 : ℝ) * 4))
          = 32 * (2 : ℝ) ^ (16001 : ℝ) := by ring
        _ = (2 : ℝ) ^ (5 : ℝ) * (2 : ℝ) ^ (16001 : ℝ) := by rw [h32]
        _ = (2 : ℝ) ^ ((5 : ℝ) + 16001) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
        _ = (2 : ℝ) ^ (16006 : ℝ) := by norm_num
    calc (r0Star N n : ℝ) ≤ 4 * (n.divisors.card : ℝ) := hr0_le
      _ ≤ 4 * (2 * T₁ * (2 : ℝ) ^ L₁ * (2 : ℝ) ^ M₃ * (2 : ℝ) ^ (16001 : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_div (by norm_num)
      _ = 4 * (2 * (2 : ℝ) ^ (16001 : ℝ)) * Real.log (N : ℝ) *
            ((Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 10) * ((2 : ℝ) ^ L₁ * (2 : ℝ) ^ M₃)) := by
          dsimp only [T₁, T1_param]; ring
      _ ≤ 4 * (2 * (2 : ℝ) ^ (16001 : ℝ)) * Real.log (N : ℝ) * (4 * (Real.log (Real.log (N : ℝ))) ^ 4) :=
          mul_le_mul_of_nonneg_left hpow_ll (by positivity)
      _ = (4 * (2 * ((2 : ℝ) ^ (16001 : ℝ) * 4))) * Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 4 := by ring
      _ = C_lo_den * Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 4 := by rw [hC_eq]
  -- 4. Combine lower sum bound, upper pointwise bound, and |A| ≤ 3 |topBox|
  have hsum_ub : (∑ n ∈ S_good, (r0Star N n : ℝ)) ≤
      (S_good.card : ℝ) * (C_lo_den * Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 4) := by
    calc (∑ n ∈ S_good, (r0Star N n : ℝ))
        ≤ ∑ _n ∈ S_good, (C_lo_den * Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 4) :=
          Finset.sum_le_sum hpt_good
      _ = (S_good.card : ℝ) * (C_lo_den * Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 4) := by simp
  have hA_le_3tb : (A.card : ℝ) ≤ 3 * ((topBox g b k).card : ℝ) := by
    exact_mod_cast card_missingSet_le_three_card_topBox (by omega) hb (by omega)
  have hSgood_le_S : (S_good.card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hSgood_sub
  have hC_pos : 0 < C_lo_den := by dsimp only [C_lo_den]; positivity
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hchain : (1 / 10 : ℝ) * (A.card : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
      (S.card : ℝ) * (C_lo_den * Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 4) := by
    have h1 : (1 / 10 : ℝ) * (A.card : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
        (3 / 10 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      linarith
    have h2 : (S_good.card : ℝ) * (C_lo_den * Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 4) ≤
        (S.card : ℝ) * (C_lo_den * Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 4) :=
      mul_le_mul_of_nonneg_right hSgood_le_S (by positivity)
    exact (h1.trans hsum_good_ge).trans (hsum_ub.trans h2)
  rw [div_le_iff₀ (by positivity)]
  have hmul := (div_le_iff₀ (sq_pos_of_pos hlogN_pos)).mp hchain
  have hdiv_eq : (1 / 10 : ℝ) / C_lo_den * (A.card : ℝ) =
      ((1 / 10 : ℝ) * (A.card : ℝ)) / C_lo_den := by ring
  rw [hdiv_eq, div_le_iff₀ hC_pos]
  calc (1 / 10 : ℝ) * (A.card : ℝ)
      ≤ (S.card : ℝ) * (C_lo_den * Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 4) *
          (Real.log (N : ℝ)) ^ 2 := hmul
    _ = (S.card : ℝ) * ((Real.log (N : ℝ)) ^ 3 * (Real.log (Real.log (N : ℝ))) ^ 4) * C_lo_den := by ring

/-! ## Master Assembly from GRH -/

theorem proof_from_grh (hGRH : GRH) : (by
  classical
  exact
    ∃ g₀ : ℕ, 25 ≤ g₀ ∧
      ∀ (g b : ℕ), g₀ ≤ g → b < g →
        ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
          ∃ k₀ : ℕ, 2 ≤ k₀ ∧
            ∀ k : ℕ, k₀ ≤ k →
              let A : Finset ℕ := (Finset.Icc 1 (g ^ k)).filter (fun n =>
                ∀ j : ℕ, g ^ j ≤ n → (n / (g ^ j)) % g ≠ b)
              let S : Finset ℕ := A.filter (fun n =>
                ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p ^ 2 + q ^ 2)
              c₁ * (A.card : ℝ) /
                  ((Real.log ((g ^ k : ℕ) : ℝ)) ^ 3 *
                    (Real.log (Real.log ((g ^ k : ℕ) : ℝ))) ^ 4) ≤ (S.card : ℝ) ∧
              (S.card : ℝ) ≤ c₂ * (A.card : ℝ) / (Real.log ((g ^ k : ℕ) : ℝ)) ^ 2) := by
  classical
  obtain ⟨g₁, hg₁25, hg₁_prop, hfm⟩ := first_moment_topBox hGRH
  have hlo_all := card_S_lower hGRH hg₁25 hg₁_prop (fun g b hg hb => by
    obtain ⟨k₁, hk₁20, hk₁⟩ := hfm g b hg hb
    exact ⟨k₁, hk₁20, fun k hk => (hk₁ k hk).1⟩)
  refine ⟨g₁, hg₁25, fun g b hg hb => ?_⟩
  have hg25 : 25 ≤ g := hg₁25.trans hg
  obtain ⟨k_up, hk_up20, hk_up⟩ := card_S_upper hg25 hb (hg₁_prop g hg).2.2.2 (by
    obtain ⟨k₁, hk₁20, hk₁⟩ := hfm g b hg hb
    exact ⟨k₁, hk₁20, fun k hk => (hk₁ k hk).2⟩)
  obtain ⟨k_lo, hk_lo20, hk_lo⟩ := hlo_all g b hg hb
  refine ⟨(1 / 10 : ℝ) / C_lo_den, 193, by dsimp only [C_lo_den]; positivity, by norm_num,
    max k_up k_lo, by omega, fun k hk => ?_⟩
  dsimp only
  have hA_eq : (Finset.Icc 1 (g ^ k)).filter (fun n =>
      ∀ j : ℕ, g ^ j ≤ n → (n / (g ^ j)) % g ≠ b) = missingSet g b k := by
    ext n; simp [missingSet]
  have h1 := hk_lo k ((le_max_right k_up k_lo).trans hk)
  have h2 := hk_up k ((le_max_left k_up k_lo).trans hk)
  dsimp only at h1 h2
  rw [hA_eq]
  refine ⟨?_, ?_⟩
  · convert h1
  · convert h2

end

end Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares

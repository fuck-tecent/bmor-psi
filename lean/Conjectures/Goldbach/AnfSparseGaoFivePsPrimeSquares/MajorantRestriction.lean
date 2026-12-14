import Mathlib
import Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.Basic
import Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.SawtoothVaaler
import Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.VanDerCorput3

open Finset Filter
open scoped BigOperators ComplexConjugate

namespace Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares

open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

noncomputable section

/-! ## Dyadic Fejér Majorant for Piatetski-Shapiro Integers -/

/-- Recursive dyadic Fejér majorant `ν_γ(P, n)` on `1 .. P`. -/
def dyadicFejer (γ : ℝ) : ℕ → ℕ → ℝ
  | P =>
    if hP : 16 ≤ P then
      let H := max 1 ⌊(P : ℝ) ^ (1 - γ) / 5⌋₊
      fun n =>
        if n ≤ P / 2 then dyadicFejer γ (P / 2) n
        else if n ≤ P then fejerK H ((n : ℝ) ^ γ)
        else 0
    else
      fun n => if 1 ≤ n ∧ n ≤ P then 1 + (n : ℝ) ^ (1 - γ) else 0
termination_by P => P
decreasing_by exact Nat.div_lt_self (by omega) (by norm_num)

lemma dyadicFejer_nonneg (γ : ℝ) (P n : ℕ) : 0 ≤ dyadicFejer γ P n := by
  induction P using Nat.strong_induction_on with
  | ind P ih =>
    rw [dyadicFejer]
    split_ifs with hP
    · dsimp only
      split_ifs with h1 h2
      · exact ih (P / 2) (Nat.div_lt_self (by omega) (by norm_num))
      · exact fejerK_nonneg _ _
      · exact le_rfl
    · dsimp only
      split_ifs
      · positivity
      · exact le_rfl

lemma dyadicFejer_dom_isPS {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ (P n : ℕ), 1 ≤ n → n ≤ P → isPS γ n →
      (n : ℝ) ^ (1 - γ) ≤ 10 * Real.pi ^ 2 * dyadicFejer γ P n := by
  intro P
  induction P using Nat.strong_induction_on with
  | ind P ih =>
    intro n hn1 hnP hps
    rw [dyadicFejer]
    by_cases hP16 : 16 ≤ P
    · rw [dif_pos hP16]
      by_cases hn_half : n ≤ P / 2
      · rw [if_pos hn_half]
        exact ih (P / 2) (Nat.div_lt_self (by omega) (by norm_num)) n hn1 hn_half hps
      · rw [if_neg hn_half, if_pos hnP]
        push_neg at hn_half
        let H : ℕ := max 1 ⌊(P : ℝ) ^ (1 - γ) / 5⌋₊
        have hH1 : 1 ≤ H := le_max_left _ _
        have hP_pos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        by_cases hsmall : (P : ℝ) ^ (1 - γ) / 5 < 2
        · have hH_eq : 1 ≤ fejerK H ((n : ℝ) ^ γ) ∨ H = 1 := by
            have hfl : ⌊(P : ℝ) ^ (1 - γ) / 5⌋₊ ≤ 1 := by
              by_contra h
              push_neg at h
              have : (2 : ℝ) ≤ (⌊(P : ℝ) ^ (1 - γ) / 5⌋₊ : ℝ) := by exact_mod_cast h
              linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (P : ℝ) ^ (1 - γ) / 5)]
            right; dsimp only [H]; omega
          have hn_le_P : (n : ℝ) ^ (1 - γ) ≤ (P : ℝ) ^ (1 - γ) :=
            Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hnP) (by linarith)
          have hn_lt10 : (n : ℝ) ^ (1 - γ) ≤ 10 := by linarith
          rcases hH_eq with h1 | hH_one
          · nlinarith
          · have hfk : fejerK H ((n : ℝ) ^ γ) = 1 := by
              rw [hH_one]; unfold fejerK; simp [ePhase_zero]
            rw [hfk]; nlinarith
        · push_neg at hsmall
          have hfl_ge2 : 2 ≤ ⌊(P : ℝ) ^ (1 - γ) / 5⌋₊ := Nat.le_floor hsmall
          have hH_eq : H = ⌊(P : ℝ) ^ (1 - γ) / 5⌋₊ := max_eq_right (by omega)
          have hH_le : (H : ℝ) ≤ (P : ℝ) ^ (1 - γ) / 5 := by
            rw [hH_eq]; exact Nat.floor_le (by positivity)
          have hH_ge : (P : ℝ) ^ (1 - γ) / 10 ≤ (H : ℝ) := by
            have hlt := Nat.lt_floor_add_one ((P : ℝ) ^ (1 - γ) / 5)
            rw [← hH_eq] at hlt
            linarith
          -- From `isPS γ n`, find integer `m` with `n^γ ≤ m < (n+1)^γ`
          obtain ⟨m, hmlo, hmhi⟩ := (isPS_iff_interval hγ0 hn1).mp hps
          have hdist : |(n : ℝ) ^ γ - (m : ℝ)| ≤ 2 * (P : ℝ) ^ (γ - 1) := by
            rw [abs_of_nonpos (by linarith), neg_sub]
            have hinc := (rpow_increment_bounds hγ0 hγ1.le hn_pos).2
            have hn_ge_half : (P : ℝ) / 2 ≤ (n : ℝ) := by
              have : P ≤ 2 * n := by omega
              have : (P : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast this
              linarith
            have hpow_le : (n : ℝ) ^ (γ - 1) ≤ 2 * (P : ℝ) ^ (γ - 1) := by
              calc (n : ℝ) ^ (γ - 1)
                  ≤ ((P : ℝ) / 2) ^ (γ - 1) :=
                    Real.rpow_le_rpow_of_nonpos (by positivity) hn_ge_half (by linarith)
                _ = (2 : ℝ) ^ (1 - γ) * (P : ℝ) ^ (γ - 1) := by
                    rw [Real.div_rpow hP_pos.le (by norm_num), div_eq_mul_inv,
                      ← Real.rpow_neg (by norm_num), show -(γ - 1) = 1 - γ by ring]; ring
                _ ≤ 2 * (P : ℝ) ^ (γ - 1) := by
                    have h2 : (2 : ℝ) ^ (1 - γ) ≤ 2 := by
                      simpa only [Real.rpow_one] using
                        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 1 - γ ≤ 1)
                    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hP_pos.le _)
            have hmul : γ * (n : ℝ) ^ (γ - 1) ≤ 2 * (P : ℝ) ^ (γ - 1) := by
              have := mul_le_mul_of_nonneg_right hγ1.le (Real.rpow_nonneg hn_pos.le (γ - 1))
              linarith
            linarith
          have hdist_H : |(n : ℝ) ^ γ - (m : ℝ)| ≤ 1 / (2 * (H : ℝ)) := by
            have hH_pos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
            refine hdist.trans ?_
            rw [le_div_iff₀ (by positivity)]
            have hinv : (P : ℝ) ^ (γ - 1) * (P : ℝ) ^ (1 - γ) = 1 := by
              rw [← Real.rpow_add hP_pos]; ring_nf; exact Real.rpow_zero _
            have h4 : 2 * (P : ℝ) ^ (γ - 1) * (2 * (H : ℝ)) ≤
                4 * (P : ℝ) ^ (γ - 1) * ((P : ℝ) ^ (1 - γ) / 5) := by
              have := mul_le_mul_of_nonneg_left hH_le (show 0 ≤ 4 * (P : ℝ) ^ (γ - 1) by positivity)
              linarith
            linarith [show 4 * (P : ℝ) ^ (γ - 1) * ((P : ℝ) ^ (1 - γ) / 5) = 4 / 5 by
              calc 4 * (P : ℝ) ^ (γ - 1) * ((P : ℝ) ^ (1 - γ) / 5)
                  = (4 / 5) * ((P : ℝ) ^ (γ - 1) * (P : ℝ) ^ (1 - γ)) := by ring
                _ = 4 / 5 := by rw [hinv, mul_one]]
          have hshift : fejerK H ((n : ℝ) ^ γ) = fejerK H ((n : ℝ) ^ γ - (m : ℝ)) := by
            have heq : (n : ℝ) ^ γ = ((n : ℝ) ^ γ - (m : ℝ)) + ((m : ℤ) : ℝ) := by push_cast; ring
            conv_lhs => rw [heq]
            exact fejerK_add_int H _ (m : ℤ)
          rw [hshift]
          have hfk := fejerK_ge_of_small hH1 hdist_H
          have hn_le_P : (n : ℝ) ^ (1 - γ) ≤ (P : ℝ) ^ (1 - γ) :=
            Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hnP) (by linarith)
          have hmul := mul_le_mul_of_nonneg_left hfk (by positivity : (0 : ℝ) ≤ 10 * Real.pi ^ 2)
          have hsimp : 10 * Real.pi ^ 2 * ((4 / Real.pi ^ 2) * (H : ℝ)) = 40 * (H : ℝ) := by
            field_simp [Real.pi_ne_zero]; ring
          linarith
    · rw [dif_neg hP16, if_pos ⟨hn1, hnP⟩]
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hpow_nn : 0 ≤ (n : ℝ) ^ (1 - γ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      nlinarith

/-- Helper: `∑_{h=1}^K h^(-1/4) ≤ 2 * K^(3/4)`. -/
lemma sum_Icc_rpow_neg_quarter_le (K : ℕ) :
    ∑ h ∈ Icc 1 K, (h : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 2 * (K : ℝ) ^ ((3 : ℝ) / 4) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : Icc 1 (K + 1) = insert (K + 1) (Icc 1 K) := by
      ext h; simp only [mem_Icc, mem_insert]; omega
    have hnot : K + 1 ∉ Icc 1 K := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hK1_pos : (0 : ℝ) < (K + 1 : ℕ) := by positivity
    -- By concavity of `t^(3/4)`: `(K+1)^(3/4) - K^(3/4) ≥ (3/4) * (K+1)^(-1/4)`
    have hstep : ((K + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        2 * ((K + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - 2 * (K : ℝ) ^ ((3 : ℝ) / 4) := by
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · simp
      · have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
        have hinc := (rpow_increment_bounds (γ := (3 : ℝ) / 4) (by norm_num) (by norm_num) hK_pos).1
        have hrew : ((K : ℝ) + 1) = ((K + 1 : ℕ) : ℝ) := by push_cast; ring
        have hexp : (3 : ℝ) / 4 - 1 = -(1 / 4 : ℝ) := by norm_num
        rw [hrew, hexp] at hinc
        have hpos : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hK1_pos.le _
        linarith
    linarith

/-- Uniform Fourier approximation of `dyadicFejer γ P - 1` on quadratic phases. -/
theorem dyadicFejer_fourier_diff {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let C₀ : ℝ := 400 / Real.sqrt (γ * (1 - γ) * (2 - γ))
    let C : ℝ := max 256 (32 * C₀)
    ∀ (P : ℕ), 1 ≤ P → ∀ α : ℝ,
      ‖∑ n ∈ Icc 1 P, ((dyadicFejer γ P n - 1 : ℝ) : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ ≤
        C * (P : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ)) := by
  intro C₀ C P
  have hγ_c_pos : 0 < γ * (1 - γ) * (2 - γ) := by
    have : 0 < 1 - γ := by linarith
    have : 0 < 2 - γ := by linarith
    positivity
  have hC0_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  have hC_ge256 : 256 ≤ C := le_max_left _ _
  have hC_ge32 : 32 * C₀ ≤ C := le_max_right _ _
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) hC_ge256
  induction P using Nat.strong_induction_on with
  | ind P ih =>
    intro hP1 α
    have hP_pos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
    have hP_ge1 : (1 : ℝ) ≤ P := by exact_mod_cast hP1
    by_cases hP16 : 16 ≤ P
    · -- Split `Icc 1 P` into `Icc 1 (P/2)` and `Ioc (P/2) P`
      have hpart : Icc 1 P = Icc 1 (P / 2) ∪ Ioc (P / 2) P := by
        ext n; simp only [mem_Icc, mem_union, mem_Ioc]; omega
      have hdisj : Disjoint (Icc 1 (P / 2)) (Ioc (P / 2) P) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        rw [mem_Icc] at h1; rw [mem_Ioc] at h2; omega
      rw [hpart, Finset.sum_union hdisj]
      refine (norm_add_le _ _).trans ?_
      -- Part 1: `Icc 1 (P/2)` via IH
      have hpart1 :
          ‖∑ n ∈ Icc 1 (P / 2), ((dyadicFejer γ P n - 1 : ℝ) : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ ≤
            C * (3 / 4 : ℝ) * (P : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ)) := by
        have hcongr : ∑ n ∈ Icc 1 (P / 2), ((dyadicFejer γ P n - 1 : ℝ) : ℂ) * ePhase (α * (n : ℝ) ^ 2) =
            ∑ n ∈ Icc 1 (P / 2), ((dyadicFejer γ (P / 2) n - 1 : ℝ) : ℂ) * ePhase (α * (n : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [dyadicFejer, dif_pos hP16, if_pos (mem_Icc.mp hn).2]
        rw [hcongr]
        have hih := ih (P / 2) (Nat.div_lt_self (by omega) (by norm_num)) (by omega) α
        have hhalf : ((P / 2 : ℕ) : ℝ) ≤ (P : ℝ) / 2 := by
          have : 2 * (P / 2) ≤ P := Nat.mul_div_le P 2
          have : (2 : ℝ) * ((P / 2 : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast this
          linarith
        have hexp_pos : 0 ≤ (3 : ℝ) / 4 + (1 - γ) := by linarith
        have hpow_half : ((P / 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ)) ≤
            (3 / 4 : ℝ) * (P : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ)) := by
          calc ((P / 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ))
              ≤ ((P : ℝ) / 2) ^ ((3 : ℝ) / 4 + (1 - γ)) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hhalf hexp_pos
            _ = (1 / 2 : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ)) * (P : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ)) := by
                rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by norm_num) hP_pos.le, one_div]
            _ ≤ (3 / 4 : ℝ) * (P : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ)) := by
                apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hP_pos.le _)
                have h1 : (1 / 2 : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ)) ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 4) :=
                  Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
                have h2 : (1 / 2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 3 / 4 := by
                  have hp4 : ((1 / 2 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) ≤ (3 / 4 : ℝ) ^ (4 : ℕ) := by
                    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]
                    norm_num
                  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) hp4
                exact h1.trans h2
        calc _ ≤ C * ((P / 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ)) := hih
          _ ≤ C * ((3 / 4 : ℝ) * (P : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ))) :=
              mul_le_mul_of_nonneg_left hpow_half hC_pos.le
          _ = C * (3 / 4 : ℝ) * (P : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ)) := by ring
      -- Part 2: `Ioc (P/2) P` via `fejerK_eq_fourier` and `quad_rpow_dyadic_majorant_bound`
      have hpart2 :
          ‖∑ n ∈ Ioc (P / 2) P, ((dyadicFejer γ P n - 1 : ℝ) : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ ≤
            (8 * C₀) * (P : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ)) := by
        let H : ℕ := max 1 ⌊(P : ℝ) ^ (1 - γ) / 5⌋₊
        have hH1 : 1 ≤ H := le_max_left _ _
        have hcongr : ∑ n ∈ Ioc (P / 2) P, ((dyadicFejer γ P n - 1 : ℝ) : ℂ) * ePhase (α * (n : ℝ) ^ 2) =
            ∑ n ∈ Ioc (P / 2) P, ((fejerK H ((n : ℝ) ^ γ) - 1 : ℝ) : ℂ) * ePhase (α * (n : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hmem := mem_Ioc.mp hn
          rw [dyadicFejer, dif_pos hP16, if_neg (not_le.mpr hmem.1), if_pos hmem.2]
        rw [hcongr]
        -- Expand `fejerK H (n^γ) - 1` into nonzero Fourier modes `h ∈ Icc (-(H-1)) (H-1), h ≠ 0`
        let modes := (Icc (-(H : ℤ) + 1) ((H : ℤ) - 1)).filter (fun h => h ≠ 0)
        have hexp :
            (∑ n ∈ Ioc (P / 2) P, ((fejerK H ((n : ℝ) ^ γ) - 1 : ℝ) : ℂ) * ePhase (α * (n : ℝ) ^ 2)) =
            ∑ h ∈ modes, ((1 - |(h : ℝ)| / (H : ℝ) : ℝ) : ℂ) *
              (∑ n ∈ Ioc (P / 2) P, ePhase (α * (n : ℝ) ^ 2 + (h : ℝ) * (n : ℝ) ^ γ)) := by
          have hterm : ∀ n ∈ Ioc (P / 2) P,
              ((fejerK H ((n : ℝ) ^ γ) - 1 : ℝ) : ℂ) * ePhase (α * (n : ℝ) ^ 2) =
              ∑ h ∈ modes, ((1 - |(h : ℝ)| / (H : ℝ) : ℝ) : ℂ) *
                ePhase (α * (n : ℝ) ^ 2 + (h : ℝ) * (n : ℝ) ^ γ) := by
            intro n _
            rw [Complex.ofReal_sub, Complex.ofReal_one, fejerK_eq_fourier hH1]
            have h0_mem : (0 : ℤ) ∈ Icc (-(H : ℤ) + 1) ((H : ℤ) - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
            have hsplit0 :
                (∑ h ∈ Icc (-(H : ℤ) + 1) ((H : ℤ) - 1),
                  ((1 - |(h : ℝ)| / (H : ℝ) : ℝ) : ℂ) * ePhase ((h : ℝ) * (n : ℝ) ^ γ)) =
                1 + ∑ h ∈ modes, ((1 - |(h : ℝ)| / (H : ℝ) : ℝ) : ℂ) * ePhase ((h : ℝ) * (n : ℝ) ^ γ) := by
              have herase : modes = (Icc (-(H : ℤ) + 1) ((H : ℤ) - 1)).erase 0 := by
                ext h; simp only [modes, mem_filter, mem_erase, and_comm]
              rw [herase, ← Finset.add_sum_erase _ _ h0_mem]
              simp [ePhase_zero]
            rw [hsplit0, add_sub_cancel_left, Finset.sum_mul]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [mul_assoc, ← ePhase_add, add_comm ((h : ℝ) * (n : ℝ) ^ γ)]
          rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
        rw [hexp]
        by_cases hH_eq1 : H = 1
        · have hempty : modes = ∅ := by
            ext h; simp only [modes, mem_filter, mem_Icc, notMem_empty, iff_false]
            omega
          rw [hempty, sum_empty, norm_zero]
          positivity
        · have hH_ge2 : 2 ≤ H := by omega
          have hH_le_P : (H : ℝ) ≤ (P : ℝ) ^ (1 - γ) := by
            have hH_fl : H = ⌊(P : ℝ) ^ (1 - γ) / 5⌋₊ := by
              dsimp only [H] at hH_ge2 ⊢
              exact max_eq_right (by
                by_contra hlt; push_neg at hlt
                have : max 1 ⌊(P : ℝ) ^ (1 - γ) / 5⌋₊ = 1 := max_eq_left (by omega)
                omega)
            rw [hH_fl]
            have h1 := Nat.floor_le (by positivity : (0 : ℝ) ≤ (P : ℝ) ^ (1 - γ) / 5)
            linarith [Real.rpow_nonneg hP_pos.le (1 - γ)]
          have hbound_h : ∀ h ∈ modes,
              ‖((1 - |(h : ℝ)| / (H : ℝ) : ℝ) : ℂ) *
                (∑ n ∈ Ioc (P / 2) P, ePhase (α * (n : ℝ) ^ 2 + (h : ℝ) * (n : ℝ) ^ γ))‖ ≤
                C₀ * (P : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ) / 4) * |(h : ℝ)| ^ (-(1 / 4 : ℝ)) := by
            intro h hh
            have hmem := mem_filter.mp hh
            have hbd := mem_Icc.mp hmem.1
            have hh0 : h ≠ 0 := hmem.2
            have habs_le_H : |(h : ℝ)| ≤ (H : ℝ) := by
              rw [abs_le]
              constructor
              · exact_mod_cast (by omega : -(H : ℤ) ≤ h)
              · exact_mod_cast (by omega : h ≤ (H : ℤ))
            have hH_pos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
            have hc_le1 : |1 - |(h : ℝ)| / (H : ℝ)| ≤ 1 := by
              have hdiv : |(h : ℝ)| / (H : ℝ) ≤ 1 := (div_le_one hH_pos).mpr habs_le_H
              rw [abs_of_nonneg (by linarith)]
              linarith [div_nonneg (abs_nonneg (h : ℝ)) hH_pos.le]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hvdc := quad_rpow_dyadic_majorant_bound hγ0 hγ1 hP16 α hh0 (habs_le_H.trans hH_le_P)
            calc |1 - |(h : ℝ)| / (H : ℝ)| * _
                ≤ 1 * (C₀ * (P : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ) / 4) * |(h : ℝ)| ^ (-(1 / 4 : ℝ))) :=
                  mul_le_mul hc_le1 hvdc (norm_nonneg _) zero_le_one
              _ = _ := one_mul _
          -- Split `modes` into positive and negative `h ∈ Icc 1 (H - 1)`
          have hsum_modes :
              ∑ h ∈ modes, |(h : ℝ)| ^ (-(1 / 4 : ℝ)) ≤ 2 * ∑ k ∈ Icc 1 H, (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
            let pos := (Icc 1 (H - 1)).image (fun k : ℕ => (k : ℤ))
            let neg := (Icc 1 (H - 1)).image (fun k : ℕ => -(k : ℤ))
            have hmodes_eq : modes = pos ∪ neg := by
              ext h
              simp only [modes, pos, neg, mem_filter, mem_Icc, mem_union, mem_image]
              constructor
              · rintro ⟨⟨h1, h2⟩, hne⟩
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · right; exact ⟨(-h).toNat, ⟨by omega, by omega⟩, by omega⟩
                · left; exact ⟨h.toNat, ⟨by omega, by omega⟩, by omega⟩
              · rintro (⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> refine ⟨⟨by omega, by omega⟩, by omega⟩
            have hdisj_pn : Disjoint pos neg := by
              rw [Finset.disjoint_left]
              intro h h1 h2
              simp only [pos, neg, mem_image, mem_Icc] at h1 h2
              rcases h1 with ⟨k₁, hk₁, rfl⟩; rcases h2 with ⟨k₂, hk₂, heq⟩; omega
            rw [hmodes_eq, Finset.sum_union hdisj_pn]
            have hpos_eq : ∑ h ∈ pos, |(h : ℝ)| ^ (-(1 / 4 : ℝ)) =
                ∑ k ∈ Icc 1 (H - 1), (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
              rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
              refine Finset.sum_congr rfl fun k _ => by rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
            have hneg_eq : ∑ h ∈ neg, |(h : ℝ)| ^ (-(1 / 4 : ℝ)) =
                ∑ k ∈ Icc 1 (H - 1), (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
              rw [Finset.sum_image (fun a _ b _ h => by omega)]
              refine Finset.sum_congr rfl fun k _ => by
                rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
            rw [hpos_eq, hneg_eq]
            have hsub : ∑ k ∈ Icc 1 (H - 1), (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤
                ∑ k ∈ Icc 1 H, (k : ℝ) ^ (-(1 / 4 : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_right (Nat.sub_le H 1))
                (fun k _ _ => Real.rpow_nonneg (Nat.cast_nonneg k) _)
            linarith
          have hsum_H : ∑ k ∈ Icc 1 H, (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 2 * (P : ℝ) ^ ((3 : ℝ) * (1 - γ) / 4) := by
            calc _ ≤ 2 * (H : ℝ) ^ ((3 : ℝ) / 4) := sum_Icc_rpow_neg_quarter_le H
              _ ≤ 2 * ((P : ℝ) ^ (1 - γ)) ^ ((3 : ℝ) / 4) :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg H) hH_le_P (by norm_num)) (by norm_num)
              _ = 2 * (P : ℝ) ^ ((3 : ℝ) * (1 - γ) / 4) := by
                  rw [← Real.rpow_mul hP_pos.le]; congr 2; ring
          calc ‖∑ h ∈ modes, _‖
              ≤ ∑ h ∈ modes, C₀ * (P : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ) / 4) * |(h : ℝ)| ^ (-(1 / 4 : ℝ)) :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum hbound_h)
            _ = C₀ * (P : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ) / 4) * ∑ h ∈ modes, |(h : ℝ)| ^ (-(1 / 4 : ℝ)) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ C₀ * (P : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ) / 4) * (4 * (P : ℝ) ^ ((3 : ℝ) * (1 - γ) / 4)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                linarith [hsum_modes, hsum_H]
            _ = (4 * C₀) * ((P : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ) / 4) * (P : ℝ) ^ ((3 : ℝ) * (1 - γ) / 4)) := by ring
            _ = (4 * C₀) * (P : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ)) := by
                rw [← Real.rpow_add hP_pos]; congr 2; ring
            _ ≤ (8 * C₀) * (P : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ)) := by
                have hnn : 0 ≤ C₀ * (P : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ)) := by positivity
                linarith
      have hcomb : C * (3 / 4 : ℝ) + 8 * C₀ ≤ C := by linarith
      have hpow_nn : 0 ≤ (P : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ)) := Real.rpow_nonneg hP_pos.le _
      nlinarith
    · -- Base case: `1 ≤ P < 16`, trivial norm bound `≤ 16 * 16 = 256 ≤ C * P^(...)`
      have hterm : ∀ n ∈ Icc 1 P,
          ‖((dyadicFejer γ P n - 1 : ℝ) : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ ≤ 16 := by
        intro n hn
        have hmem := mem_Icc.mp hn
        rw [dyadicFejer, dif_neg hP16, if_pos hmem, add_sub_cancel_left, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, norm_ePhase, mul_one,
          abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hmem.1
        have hn16 : (n : ℝ) ≤ 16 := by exact_mod_cast (show n ≤ 16 by omega)
        calc (n : ℝ) ^ (1 - γ) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
          _ = (n : ℝ) := Real.rpow_one _
          _ ≤ 16 := hn16
      calc ‖∑ n ∈ Icc 1 P, ((dyadicFejer γ P n - 1 : ℝ) : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖
          ≤ ∑ _n ∈ Icc 1 P, (16 : ℝ) := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
        _ = (P : ℝ) * 16 := by rw [Finset.sum_const, Nat.card_Icc, show P + 1 - 1 = P by omega, nsmul_eq_mul]
        _ ≤ 256 := by
            have hP15 : (P : ℝ) ≤ 16 := by exact_mod_cast (show P ≤ 16 by omega)
            linarith
        _ ≤ C * (P : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ)) := by
            have h1 : (1 : ℝ) ≤ (P : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ)) :=
              Real.one_le_rpow hP_ge1 (by linarith)
            nlinarith

lemma dyadicFejer_L1_le {γ : ℝ} (hγ : (3 / 4 : ℝ) < γ) (hγ1 : γ < 1) (P : ℕ) (hP : 1 ≤ P) :
    let C₀ : ℝ := 400 / Real.sqrt (γ * (1 - γ) * (2 - γ))
    let C : ℝ := max 256 (32 * C₀)
    ∑ n ∈ Icc 1 P, dyadicFejer γ P n ≤ (1 + C) * (P : ℝ) := by
  intro C₀ C
  have hγ0 : 0 < γ := by linarith
  have hf := dyadicFejer_fourier_diff hγ0 hγ1 P hP 0
  simp only [zero_mul, ePhase_zero, mul_one, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_eq_abs, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
    show P + 1 - 1 = P by omega, nsmul_eq_mul] at hf
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hpow : (P : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ)) ≤ (P : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hP1 (by linarith : (3 : ℝ) / 4 + (1 - γ) ≤ 1)
  have hC_nn : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
  have habs := (abs_le.mp hf).2
  nlinarith

/-! ## Dual `ℓ^{4/3} → ℓ²` Bound and Discrete `L^{19/4}` Restriction Theorem -/

/-- Dual of `l2_to_l4_squares`: `∑_{n=1}^P ‖∑_{r∈R} c_r e(r n²/M)‖² ≤ √(1+2D) √M |R|^(3/2)`. -/
lemma dual_l2_l4_squares {P M : ℕ} (hM : 2 * P ^ 2 < M) {R : Finset ℕ} (hR : R ⊆ range M)
    (c : ℕ → ℂ) (hc : ∀ r ∈ R, ‖c r‖ ≤ 1)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ m ∈ Icc 1 (P ^ 2), (m.divisors.card : ℝ) ≤ D) :
    ∑ n ∈ Icc 1 P, ‖∑ r ∈ R, c r * ePhase (((r : ℝ) / (M : ℝ)) * (n : ℝ) ^ 2)‖ ^ 2 ≤
      Real.sqrt (1 + 2 * D) * Real.sqrt (M : ℝ) * (R.card : ℝ) ^ ((3 : ℝ) / 2) := by
  let S := Icc 1 P
  let b : ℕ → ℂ := fun n => conj (∑ r ∈ R, c r * ePhase (((r : ℝ) / (M : ℝ)) * (n : ℝ) ^ 2))
  let S2 : ℝ := ∑ n ∈ S, ‖b n‖ ^ 2
  have hS2_eq : ∑ n ∈ S, ‖∑ r ∈ R, c r * ePhase (((r : ℝ) / (M : ℝ)) * (n : ℝ) ^ 2)‖ ^ 2 = S2 := by
    refine Finset.sum_congr rfl fun n _ => by dsimp only [b]; rw [Complex.norm_conj]
  rw [hS2_eq]
  have hS2_nn : 0 ≤ S2 := sum_nonneg fun _ _ => sq_nonneg _
  by_cases hS2_zero : S2 = 0
  · rw [hS2_zero]; positivity
  · have hS2_pos : 0 < S2 := lt_of_le_of_ne hS2_nn (Ne.symm hS2_zero)
    -- Pairing identity: `(S2 : ℂ) = ∑ r ∈ R, c r * (T b)(r)`
    let Tb : ℕ → ℂ := fun r => ∑ n ∈ S, b n * ePhase (((r : ℝ) / (M : ℝ)) * (n : ℝ) ^ 2)
    have hpair : (S2 : ℂ) = ∑ r ∈ R, c r * Tb r := by
      dsimp only [S2]
      rw [Complex.ofReal_sum]
      have hterm : ∀ n ∈ S, ((‖b n‖ ^ 2 : ℝ) : ℂ) =
          b n * ∑ r ∈ R, c r * ePhase (((r : ℝ) / (M : ℝ)) * (n : ℝ) ^ 2) := by
        intro n _
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
        dsimp only [b]; rw [RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [Finset.sum_congr rfl hterm]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [Tb]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    have hS2_le : S2 ≤ ∑ r ∈ R, ‖Tb r‖ := by
      have h1 := congrArg norm hpair
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS2_nn] at h1
      rw [h1]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
      rw [norm_mul]
      calc ‖c r‖ * ‖Tb r‖ ≤ 1 * ‖Tb r‖ := mul_le_mul_of_nonneg_right (hc r hr) (norm_nonneg _)
        _ = ‖Tb r‖ := one_mul _
    -- Apply Cauchy-Schwarz twice: `(∑_{r∈R} ‖Tb r‖)^4 ≤ |R|^3 * ∑_{r∈R} ‖Tb r‖^4`
    have hcs1 : (∑ r ∈ R, ‖Tb r‖) ^ 2 ≤ (R.card : ℝ) * ∑ r ∈ R, ‖Tb r‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hcs2 : (∑ r ∈ R, ‖Tb r‖ ^ 2) ^ 2 ≤ (R.card : ℝ) * ∑ r ∈ R, (‖Tb r‖ ^ 2) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hpow4 : S2 ^ 4 ≤ (R.card : ℝ) ^ 3 * ∑ r ∈ range M, ‖Tb r‖ ^ 4 := by
      have hsub_sum : ∑ r ∈ R, ‖Tb r‖ ^ 4 ≤ ∑ r ∈ range M, ‖Tb r‖ ^ 4 :=
        Finset.sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => by positivity)
      have h4 : S2 ^ 4 ≤ ((R.card : ℝ) * ∑ r ∈ R, ‖Tb r‖ ^ 2) ^ 2 := by
        have hsq : S2 ^ 2 ≤ (R.card : ℝ) * ∑ r ∈ R, ‖Tb r‖ ^ 2 :=
          (pow_le_pow_left₀ hS2_nn hS2_le 2).trans hcs1
        have := pow_le_pow_left₀ (sq_nonneg S2) hsq 2
        linarith [show (S2 ^ 2) ^ 2 = S2 ^ 4 by ring]
      calc S2 ^ 4 ≤ (R.card : ℝ) ^ 2 * (∑ r ∈ R, ‖Tb r‖ ^ 2) ^ 2 := by rw [← mul_pow]; exact h4
        _ ≤ (R.card : ℝ) ^ 2 * ((R.card : ℝ) * ∑ r ∈ R, (‖Tb r‖ ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ = (R.card : ℝ) ^ 3 * ∑ r ∈ R, ‖Tb r‖ ^ 4 := by
            have hpow : ∀ r : ℕ, (‖Tb r‖ ^ 2) ^ 2 = ‖Tb r‖ ^ 4 := fun r => by ring
            simp_rw [hpow]; ring
        _ ≤ (R.card : ℝ) ^ 3 * ∑ r ∈ range M, ‖Tb r‖ ^ 4 :=
            mul_le_mul_of_nonneg_left hsub_sum (by positivity)
    -- Plug in `l2_to_l4_squares`
    have hl4 := l2_to_l4_squares P M hM b hD0 hD
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hl4' : ∑ r ∈ range M, ‖Tb r‖ ^ 4 ≤ (M : ℝ) * (1 + 2 * D) * S2 ^ 2 := by
      have := mul_le_mul_of_nonneg_left hl4 hM_pos.le
      have hcancel : (M : ℝ) * ((1 / (M : ℝ)) * ∑ r ∈ range M, ‖Tb r‖ ^ 4) =
          ∑ r ∈ range M, ‖Tb r‖ ^ 4 := by field_simp [hM_pos.ne']
      dsimp only [Tb, S2, S] at this hcancel ⊢
      linarith
    have hS2_sq : S2 ^ 2 ≤ (1 + 2 * D) * (M : ℝ) * (R.card : ℝ) ^ 3 := by
      have h4_le : S2 ^ 4 ≤ ((1 + 2 * D) * (M : ℝ) * (R.card : ℝ) ^ 3) * S2 ^ 2 := by
        calc S2 ^ 4 ≤ (R.card : ℝ) ^ 3 * ((M : ℝ) * (1 + 2 * D) * S2 ^ 2) :=
              hpow4.trans (mul_le_mul_of_nonneg_left hl4' (by positivity))
          _ = _ := by ring
      have hS2_sq_pos : 0 < S2 ^ 2 := sq_pos_of_pos hS2_pos
      exact le_of_mul_le_mul_right (by linarith [show S2 ^ 2 * S2 ^ 2 = S2 ^ 4 by ring]) hS2_sq_pos
    -- Take square root
    have hsq_rhs : (Real.sqrt (1 + 2 * D) * Real.sqrt (M : ℝ) * (R.card : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 =
        (1 + 2 * D) * (M : ℝ) * (R.card : ℝ) ^ 3 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hM_pos.le,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg R.card)]
      norm_num
    rw [← hsq_rhs] at hS2_sq
    exact le_of_sq_le_sq hS2_sq (by positivity)

/-- `T T*` large-value bound for a dominated quadratic exponential sum. -/
theorem large_value_card_bound {P M : ℕ} (hP : 1 ≤ P) (hM : 2 * P ^ 2 < M)
    (a : ℕ → ℂ) (ν : ℕ → ℝ) {B C₁ C₂ σ D lam : ℝ}
    (hB : 0 < B) (hC1 : 0 < C₁) (hC2 : 0 ≤ C₂) (hσ : 0 < σ) (hD0 : 0 ≤ D)
    (hν : ∀ n ∈ Icc 1 P, 0 ≤ ν n)
    (hdom : ∀ n ∈ Icc 1 P, ‖a n‖ ≤ B * ν n)
    (hL1 : ∑ n ∈ Icc 1 P, ν n ≤ C₁ * (P : ℝ))
    (hspec : ∀ α : ℝ,
      ‖∑ n ∈ Icc 1 P, ((ν n - 1 : ℝ) : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ ≤ C₂ * (P : ℝ) ^ (1 - σ))
    (hD : ∀ m ∈ Icc 1 (P ^ 2), (m.divisors.card : ℝ) ≤ D)
    (hlam_pos : 0 < lam)
    (hlam : Real.sqrt (2 * C₁ * C₂) * B * (P : ℝ) ^ (1 - σ / 2) ≤ lam) :
    let F : ℕ → ℂ := fun r => ∑ n ∈ Icc 1 P, a n * ePhase (((r : ℝ) / (M : ℝ)) * (n : ℝ) ^ 2)
    let R := (range M).filter (fun r => lam ≤ ‖F r‖)
    (R.card : ℝ) * lam ^ 4 ≤ 4 * C₁ ^ 2 * (1 + 2 * D) * B ^ 4 * (P : ℝ) ^ 2 * (M : ℝ) := by
  intro F R
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  by_cases hR0 : R.card = 0
  · rw [hR0, Nat.cast_zero, zero_mul]; positivity
  · have hR_pos : (0 : ℝ) < R.card := by exact_mod_cast (Nat.pos_of_ne_zero hR0)
    -- Unit phases `c r = conj (F r) / ‖F r‖`
    let c : ℕ → ℂ := fun r => if lam ≤ ‖F r‖ then conj (F r) / (‖F r‖ : ℂ) else 0
    have hc_norm : ∀ r ∈ R, ‖c r‖ ≤ 1 := by
      intro r hr
      have hge : lam ≤ ‖F r‖ := (mem_filter.mp hr).2
      have hne : (‖F r‖ : ℝ) ≠ 0 := (lt_of_lt_of_le hlam_pos hge).ne'
      dsimp only [c]; rw [if_pos hge, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hlam_pos hge), div_self hne]
    have hlam_R : lam * (R.card : ℝ) ≤
        B * ∑ n ∈ Icc 1 P, ν n * ‖∑ r ∈ R, c r * ePhase (((r : ℝ) / (M : ℝ)) * (n : ℝ) ^ 2)‖ := by
      have hsum_R : ((∑ r ∈ R, ‖F r‖ : ℝ) : ℂ) =
          ∑ n ∈ Icc 1 P, a n * ∑ r ∈ R, c r * ePhase (((r : ℝ) / (M : ℝ)) * (n : ℝ) ^ 2) := by
        rw [Complex.ofReal_sum]
        have h1 : ∀ r ∈ R, (‖F r‖ : ℂ) = c r * F r := by
          intro r hr
          have hge : lam ≤ ‖F r‖ := (mem_filter.mp hr).2
          have hne : (‖F r‖ : ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le hlam_pos hge).ne'
          dsimp only [c]; rw [if_pos hge, div_mul_eq_mul_div, mul_comm (conj (F r)),
            Complex.mul_conj', ← Complex.ofReal_pow, sq, Complex.ofReal_mul, mul_div_cancel_right₀ _ hne]
        rw [Finset.sum_congr rfl h1]
        dsimp only [F]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        refine Finset.sum_congr rfl fun r _ => by ring
      have hlb : lam * (R.card : ℝ) ≤ ∑ r ∈ R, ‖F r‖ := by
        calc lam * (R.card : ℝ) = ∑ _r ∈ R, lam := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ r ∈ R, ‖F r‖ := Finset.sum_le_sum fun r hr => (mem_filter.mp hr).2
      have hub : ∑ r ∈ R, ‖F r‖ ≤
          B * ∑ n ∈ Icc 1 P, ν n * ‖∑ r ∈ R, c r * ePhase (((r : ℝ) / (M : ℝ)) * (n : ℝ) ^ 2)‖ := by
        have hnn : 0 ≤ ∑ r ∈ R, ‖F r‖ := sum_nonneg fun _ _ => norm_nonneg _
        have hnorm := congrArg norm hsum_R
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn] at hnorm
        rw [hnorm, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        rw [norm_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hdom n hn) (norm_nonneg _)
      exact hlb.trans hub
    -- Cauchy-Schwarz in `n` weighted by `ν n`
    let g : ℕ → ℂ := fun n => ∑ r ∈ R, c r * ePhase (((r : ℝ) / (M : ℝ)) * (n : ℝ) ^ 2)
    have hcs : (lam * (R.card : ℝ)) ^ 2 ≤
        B ^ 2 * (C₁ * (P : ℝ)) * ∑ n ∈ Icc 1 P, ν n * ‖g n‖ ^ 2 := by
      have h1 : (∑ n ∈ Icc 1 P, ν n * ‖g n‖) ^ 2 ≤
          (∑ n ∈ Icc 1 P, ν n) * ∑ n ∈ Icc 1 P, ν n * ‖g n‖ ^ 2 := by
        have hc := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 P)
          (fun n => Real.sqrt (ν n)) (fun n => Real.sqrt (ν n) * ‖g n‖)
        have hL : ∑ n ∈ Icc 1 P, Real.sqrt (ν n) * (Real.sqrt (ν n) * ‖g n‖) =
            ∑ n ∈ Icc 1 P, ν n * ‖g n‖ :=
          Finset.sum_congr rfl fun n hn => by rw [← mul_assoc, Real.mul_self_sqrt (hν n hn)]
        have hR1 : ∑ n ∈ Icc 1 P, Real.sqrt (ν n) ^ 2 = ∑ n ∈ Icc 1 P, ν n :=
          Finset.sum_congr rfl fun n hn => Real.sq_sqrt (hν n hn)
        have hR2 : ∑ n ∈ Icc 1 P, (Real.sqrt (ν n) * ‖g n‖) ^ 2 = ∑ n ∈ Icc 1 P, ν n * ‖g n‖ ^ 2 :=
          Finset.sum_congr rfl fun n hn => by rw [mul_pow, Real.sq_sqrt (hν n hn)]
        rwa [hL, hR1, hR2] at hc
      have hnn_g : 0 ≤ ∑ n ∈ Icc 1 P, ν n * ‖g n‖ ^ 2 :=
        sum_nonneg fun n hn => mul_nonneg (hν n hn) (sq_nonneg _)
      calc (lam * (R.card : ℝ)) ^ 2
          ≤ (B * ∑ n ∈ Icc 1 P, ν n * ‖g n‖) ^ 2 := pow_le_pow_left₀ (by positivity) hlam_R 2
        _ = B ^ 2 * (∑ n ∈ Icc 1 P, ν n * ‖g n‖) ^ 2 := mul_pow _ _ 2
        _ ≤ B ^ 2 * ((∑ n ∈ Icc 1 P, ν n) * ∑ n ∈ Icc 1 P, ν n * ‖g n‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg B)
        _ ≤ B ^ 2 * ((C₁ * (P : ℝ)) * ∑ n ∈ Icc 1 P, ν n * ‖g n‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL1 hnn_g) (sq_nonneg B)
        _ = _ := by ring
    -- Split `∑ ν n * ‖g n‖^2 = ∑ ‖g n‖^2 + ∑ (ν n - 1) * ‖g n‖^2`
    have hsplit_g : ∑ n ∈ Icc 1 P, ν n * ‖g n‖ ^ 2 =
        (∑ n ∈ Icc 1 P, ‖g n‖ ^ 2) + ∑ n ∈ Icc 1 P, (ν n - 1) * ‖g n‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    -- Bound the `(ν n - 1)` term by `C₂ * P^(1 - σ) * |R|^2`
    have hdiff_g : ∑ n ∈ Icc 1 P, (ν n - 1) * ‖g n‖ ^ 2 ≤ C₂ * (P : ℝ) ^ (1 - σ) * (R.card : ℝ) ^ 2 := by
      have hC : ((∑ n ∈ Icc 1 P, (ν n - 1) * ‖g n‖ ^ 2 : ℝ) : ℂ) =
          ∑ r₁ ∈ R, ∑ r₂ ∈ R, c r₁ * conj (c r₂) *
            ∑ n ∈ Icc 1 P, ((ν n - 1 : ℝ) : ℂ) * ePhase ((((r₁ : ℝ) - (r₂ : ℝ)) / (M : ℝ)) * (n : ℝ) ^ 2) := by
        rw [Complex.ofReal_sum]
        have hterm : ∀ n ∈ Icc 1 P, (((ν n - 1) * ‖g n‖ ^ 2 : ℝ) : ℂ) =
            ∑ r₁ ∈ R, ∑ r₂ ∈ R, c r₁ * conj (c r₂) *
              (((ν n - 1 : ℝ) : ℂ) * ePhase ((((r₁ : ℝ) - (r₂ : ℝ)) / (M : ℝ)) * (n : ℝ) ^ 2)) := by
          intro n _
          rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
          dsimp only [g]
          rw [map_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₂ _ => ?_
          rw [map_mul, star_ePhase]
          have hph : ePhase ((r₁ : ℝ) / (M : ℝ) * (n : ℝ) ^ 2) * ePhase (-((r₂ : ℝ) / (M : ℝ) * (n : ℝ) ^ 2)) =
              ePhase ((((r₁ : ℝ) - (r₂ : ℝ)) / (M : ℝ)) * (n : ℝ) ^ 2) := by
            rw [← ePhase_add]; congr 1; ring
          rw [← hph]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₂ _ => (Finset.mul_sum _ _ _).symm
      have hle_norm : ∑ n ∈ Icc 1 P, (ν n - 1) * ‖g n‖ ^ 2 ≤
          ‖((∑ n ∈ Icc 1 P, (ν n - 1) * ‖g n‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
      refine hle_norm.trans ?_
      rw [hC]
      calc ‖∑ r₁ ∈ R, ∑ r₂ ∈ R, _‖
          ≤ ∑ r₁ ∈ R, ∑ r₂ ∈ R, ‖c r₁ * conj (c r₂) *
              ∑ n ∈ Icc 1 P, ((ν n - 1 : ℝ) : ℂ) * ePhase ((((r₁ : ℝ) - (r₂ : ℝ)) / (M : ℝ)) * (n : ℝ) ^ 2)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ _ => norm_sum_le _ _)
        _ ≤ ∑ _r₁ ∈ R, ∑ _r₂ ∈ R, (C₂ * (P : ℝ) ^ (1 - σ)) := by
            refine Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₂ hr₂ => ?_
            rw [norm_mul, norm_mul, Complex.norm_conj]
            have hprod : ‖c r₁‖ * ‖c r₂‖ ≤ 1 := by
              simpa only [mul_one] using mul_le_mul (hc_norm r₁ hr₁) (hc_norm r₂ hr₂) (norm_nonneg _) zero_le_one
            calc _ ≤ 1 * (C₂ * (P : ℝ) ^ (1 - σ)) :=
                  mul_le_mul hprod (hspec (((r₁ : ℝ) - (r₂ : ℝ)) / (M : ℝ))) (norm_nonneg _) zero_le_one
              _ = _ := one_mul _
        _ = C₂ * (P : ℝ) ^ (1 - σ) * (R.card : ℝ) ^ 2 := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
    -- Bound the `1` term via `dual_l2_l4_squares`
    have hmain_g := dual_l2_l4_squares hM (Finset.filter_subset _ _) c hc_norm hD0 hD
    -- Absorb the `(ν n - 1)` term into `(1/2) * (lam * |R|)^2`
    have habsorb : B ^ 2 * (C₁ * (P : ℝ)) * (C₂ * (P : ℝ) ^ (1 - σ) * (R.card : ℝ) ^ 2) ≤
        (1 / 2 : ℝ) * (lam * (R.card : ℝ)) ^ 2 := by
      have hlam_sq : 2 * C₁ * C₂ * B ^ 2 * (P : ℝ) ^ (2 - σ) ≤ lam ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hlam 2
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          ← Real.rpow_natCast ((P : ℝ) ^ (1 - σ / 2)) 2, ← Real.rpow_mul hP_pos.le] at h1
        have hexp : (1 - σ / 2) * ((2 : ℕ) : ℝ) = 2 - σ := by push_cast; ring
        rwa [hexp] at h1
      have hP_comb : (P : ℝ) * (P : ℝ) ^ (1 - σ) = (P : ℝ) ^ (2 - σ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (P : ℝ)]
        rw [← Real.rpow_add hP_pos]; congr 1; ring
      calc B ^ 2 * (C₁ * (P : ℝ)) * (C₂ * (P : ℝ) ^ (1 - σ) * (R.card : ℝ) ^ 2)
          = (1 / 2 : ℝ) * (2 * C₁ * C₂ * B ^ 2 * ((P : ℝ) * (P : ℝ) ^ (1 - σ))) * (R.card : ℝ) ^ 2 := by ring
        _ = (1 / 2 : ℝ) * (2 * C₁ * C₂ * B ^ 2 * (P : ℝ) ^ (2 - σ)) * (R.card : ℝ) ^ 2 := by rw [hP_comb]
        _ ≤ (1 / 2 : ℝ) * lam ^ 2 * (R.card : ℝ) ^ 2 := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_sq (by norm_num)) (sq_nonneg _)
        _ = (1 / 2 : ℝ) * (lam * (R.card : ℝ)) ^ 2 := by ring
    have hhalf_le : (1 / 2 : ℝ) * (lam * (R.card : ℝ)) ^ 2 ≤
        B ^ 2 * C₁ * (P : ℝ) * (Real.sqrt (1 + 2 * D) * Real.sqrt (M : ℝ) * (R.card : ℝ) ^ ((3 : ℝ) / 2)) := by
      have hmain_g' : ∑ n ∈ Icc 1 P, ‖g n‖ ^ 2 ≤
          Real.sqrt (1 + 2 * D) * Real.sqrt (M : ℝ) * (R.card : ℝ) ^ ((3 : ℝ) / 2) := hmain_g
      have hcomb := hcs.trans (mul_le_mul_of_nonneg_left
        (hsplit_g.trans_le (add_le_add hmain_g' hdiff_g)) (by positivity))
      have hdist : B ^ 2 * (C₁ * (P : ℝ)) *
          (Real.sqrt (1 + 2 * D) * Real.sqrt (M : ℝ) * (R.card : ℝ) ^ ((3 : ℝ) / 2) +
            C₂ * (P : ℝ) ^ (1 - σ) * (R.card : ℝ) ^ 2) =
          B ^ 2 * C₁ * (P : ℝ) * (Real.sqrt (1 + 2 * D) * Real.sqrt (M : ℝ) * (R.card : ℝ) ^ ((3 : ℝ) / 2)) +
          B ^ 2 * (C₁ * (P : ℝ)) * (C₂ * (P : ℝ) ^ (1 - σ) * (R.card : ℝ) ^ 2) := by ring
      linarith [hcomb, habsorb, hdist]
    -- Divide by `(R.card)^(3/2)` and square!
    have hR_half : lam ^ 2 * (R.card : ℝ) ^ ((1 : ℝ) / 2) ≤
        2 * C₁ * Real.sqrt (1 + 2 * D) * Real.sqrt (M : ℝ) * B ^ 2 * (P : ℝ) := by
      have hR32_pos : 0 < (R.card : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hR_pos _
      apply le_of_mul_le_mul_right _ hR32_pos
      have hR2 : (R.card : ℝ) ^ ((1 : ℝ) / 2) * (R.card : ℝ) ^ ((3 : ℝ) / 2) = (R.card : ℝ) ^ 2 := by
        rw [← Real.rpow_add hR_pos]; norm_num
      calc lam ^ 2 * (R.card : ℝ) ^ ((1 : ℝ) / 2) * (R.card : ℝ) ^ ((3 : ℝ) / 2)
          = lam ^ 2 * ((R.card : ℝ) ^ ((1 : ℝ) / 2) * (R.card : ℝ) ^ ((3 : ℝ) / 2)) := by ring
        _ = (lam * (R.card : ℝ)) ^ 2 := by rw [hR2]; ring
        _ ≤ 2 * (B ^ 2 * C₁ * (P : ℝ) * (Real.sqrt (1 + 2 * D) * Real.sqrt (M : ℝ) * (R.card : ℝ) ^ ((3 : ℝ) / 2))) := by
            linarith
        _ = 2 * C₁ * Real.sqrt (1 + 2 * D) * Real.sqrt (M : ℝ) * B ^ 2 * (P : ℝ) * (R.card : ℝ) ^ ((3 : ℝ) / 2) := by
            ring
    have hsq := pow_le_pow_left₀ (by positivity) hR_half 2
    have hL_sq : (lam ^ 2 * (R.card : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (R.card : ℝ) * lam ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast ((R.card : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hR_pos.le]; norm_num; ring
    have hR_sq : (2 * C₁ * Real.sqrt (1 + 2 * D) * Real.sqrt (M : ℝ) * B ^ 2 * (P : ℝ)) ^ 2 =
        4 * C₁ ^ 2 * (1 + 2 * D) * B ^ 4 * (P : ℝ) ^ 2 * (M : ℝ) := by
      have h1 : (Real.sqrt (1 + 2 * D)) ^ 2 = 1 + 2 * D := Real.sq_sqrt (by linarith)
      have h2 : (Real.sqrt (M : ℝ)) ^ 2 = (M : ℝ) := Real.sq_sqrt hM_pos.le
      calc _ = 4 * C₁ ^ 2 * (Real.sqrt (1 + 2 * D)) ^ 2 * (Real.sqrt (M : ℝ)) ^ 2 * B ^ 4 * (P : ℝ) ^ 2 := by ring
        _ = _ := by rw [h1, h2]; ring
    rwa [hL_sq, hR_sq] at hsq

/-- Discrete `L^{19/4}` restriction theorem for any dominated quadratic exponential sum. -/
theorem discrete_restriction_19_4 {P M : ℕ} (hP : 1 ≤ P) (hM : 2 * P ^ 2 < M)
    (a : ℕ → ℂ) (ν : ℕ → ℝ) {B C₁ C₂ C₃ σ θ D : ℝ}
    (hB : 0 < B) (hC1 : 1 ≤ C₁) (hC2 : 0 ≤ C₂) (hC3 : 0 < C₃)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hθ0 : 0 ≤ θ) (hD0 : 0 ≤ D)
    (hgap : 2 * θ ≤ (σ / 2) * ((3 : ℝ) / 4))
    (hν : ∀ n ∈ Icc 1 P, 0 ≤ ν n)
    (hdom : ∀ n ∈ Icc 1 P, ‖a n‖ ≤ B * ν n)
    (hL1 : ∑ n ∈ Icc 1 P, ν n ≤ C₁ * (P : ℝ))
    (hspec : ∀ α : ℝ,
      ‖∑ n ∈ Icc 1 P, ((ν n - 1 : ℝ) : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ ≤ C₂ * (P : ℝ) ^ (1 - σ))
    (hL2 : ∑ n ∈ Icc 1 P, ‖a n‖ ^ 2 ≤ C₃ * B ^ 2 * (P : ℝ) ^ (1 + θ))
    (hD : ∀ m ∈ Icc 1 (P ^ 2), (m.divisors.card : ℝ) ≤ D) :
    (1 / (M : ℝ)) * ∑ r ∈ range M,
      ‖∑ n ∈ Icc 1 P, a n * ePhase (((r : ℝ) / (M : ℝ)) * (n : ℝ) ^ 2)‖ ^ ((19 : ℝ) / 4) ≤
      ((2 * C₁ * C₂ + 1) ^ ((3 : ℝ) / 8) * C₃ ^ 2 +
        384 * C₁ ^ 2 * (C₁ + Real.sqrt (2 * C₁ * C₂) + 1) ^ ((3 : ℝ) / 4)) *
        (1 + 2 * D) * B ^ ((19 : ℝ) / 4) * (P : ℝ) ^ ((11 : ℝ) / 4) := by
  let F : ℕ → ℂ := fun r => ∑ n ∈ Icc 1 P, a n * ePhase (((r : ℝ) / (M : ℝ)) * (n : ℝ) ^ 2)
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hP_ge1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hC1_pos : 0 < C₁ := by linarith
  -- Cutoff `λ₀ = √(2 C₁ C₂ + 1) * B * P^(1 - σ/2)` (strictly positive even if `C₂ = 0`!)
  let lam0 : ℝ := Real.sqrt (2 * C₁ * C₂ + 1) * B * (P : ℝ) ^ (1 - σ / 2)
  have hlam0_pos : 0 < lam0 := by dsimp only [lam0]; positivity
  have hlam0_ge : Real.sqrt (2 * C₁ * C₂) * B * (P : ℝ) ^ (1 - σ / 2) ≤ lam0 := by
    dsimp only [lam0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (by linarith)) hB.le) (Real.rpow_nonneg hP_pos.le _)
  -- Split `range M` into `small` (`‖F r‖ ≤ lam0`) and `large` (`lam0 < ‖F r‖`)
  let small := (range M).filter (fun r => ‖F r‖ ≤ lam0)
  let large := (range M).filter (fun r => ¬ ‖F r‖ ≤ lam0)
  have hsplit : ∑ r ∈ range M, ‖F r‖ ^ ((19 : ℝ) / 4) =
      (∑ r ∈ small, ‖F r‖ ^ ((19 : ℝ) / 4)) + ∑ r ∈ large, ‖F r‖ ^ ((19 : ℝ) / 4) :=
    (Finset.sum_filter_add_sum_filter_not (range M) (fun r => ‖F r‖ ≤ lam0) _).symm
  -- 1. Small part via `l2_to_l4_squares`
  have hsmall_bd : (1 / (M : ℝ)) * ∑ r ∈ small, ‖F r‖ ^ ((19 : ℝ) / 4) ≤
      (2 * C₁ * C₂ + 1) ^ ((3 : ℝ) / 8) * C₃ ^ 2 * (1 + 2 * D) *
        B ^ ((19 : ℝ) / 4) * (P : ℝ) ^ ((11 : ℝ) / 4) := by
    have hpt : ∀ r ∈ small, ‖F r‖ ^ ((19 : ℝ) / 4) ≤ lam0 ^ ((3 : ℝ) / 4) * ‖F r‖ ^ 4 := by
      intro r hr
      have hle : ‖F r‖ ≤ lam0 := (mem_filter.mp hr).2
      have hnn : 0 ≤ ‖F r‖ := norm_nonneg _
      have h1 : ‖F r‖ ^ ((19 : ℝ) / 4) = ‖F r‖ ^ ((3 : ℝ) / 4) * ‖F r‖ ^ 4 := by
        rw [← Real.rpow_natCast ‖F r‖ 4]
        by_cases h0 : ‖F r‖ = 0
        · rw [h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), zero_mul]
        · rw [← Real.rpow_add (lt_of_le_of_ne hnn (Ne.symm h0))]; norm_num
      rw [h1]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hnn hle (by norm_num)) (by positivity)
    have hsum_small : ∑ r ∈ small, ‖F r‖ ^ ((19 : ℝ) / 4) ≤
        lam0 ^ ((3 : ℝ) / 4) * ∑ r ∈ range M, ‖F r‖ ^ 4 := by
      calc _ ≤ ∑ r ∈ small, lam0 ^ ((3 : ℝ) / 4) * ‖F r‖ ^ 4 := Finset.sum_le_sum hpt
        _ = lam0 ^ ((3 : ℝ) / 4) * ∑ r ∈ small, ‖F r‖ ^ 4 := (Finset.mul_sum _ _ _).symm
        _ ≤ lam0 ^ ((3 : ℝ) / 4) * ∑ r ∈ range M, ‖F r‖ ^ 4 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
              (by positivity)
    have hl4 := l2_to_l4_squares P M hM a hD0 hD
    have hl4_L2 : (1 / (M : ℝ)) * ∑ r ∈ range M, ‖F r‖ ^ 4 ≤
        (1 + 2 * D) * C₃ ^ 2 * B ^ 4 * (P : ℝ) ^ (2 + 2 * θ) := by
      have hsq := pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hL2 2
      have hsq_rhs : (C₃ * B ^ 2 * (P : ℝ) ^ (1 + θ)) ^ 2 = C₃ ^ 2 * B ^ 4 * (P : ℝ) ^ (2 + 2 * θ) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((P : ℝ) ^ (1 + θ)) 2, ← Real.rpow_mul hP_pos.le]
        have : (1 + θ) * ((2 : ℕ) : ℝ) = 2 + 2 * θ := by push_cast; ring
        rw [this]; ring
      rw [hsq_rhs] at hsq
      calc (1 / (M : ℝ)) * ∑ r ∈ range M, ‖F r‖ ^ 4
          ≤ (1 + 2 * D) * (∑ n ∈ Icc 1 P, ‖a n‖ ^ 2) ^ 2 := hl4
        _ ≤ (1 + 2 * D) * (C₃ ^ 2 * B ^ 4 * (P : ℝ) ^ (2 + 2 * θ)) :=
            mul_le_mul_of_nonneg_left hsq (by linarith)
        _ = _ := by ring
    have hlam0_pow : lam0 ^ ((3 : ℝ) / 4) =
        (2 * C₁ * C₂ + 1) ^ ((3 : ℝ) / 8) * B ^ ((3 : ℝ) / 4) * (P : ℝ) ^ ((1 - σ / 2) * (3 / 4)) := by
      dsimp only [lam0]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hP_pos.le _),
        Real.mul_rpow (by positivity) hB.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * C₁ * C₂ + 1),
        ← Real.rpow_mul hP_pos.le]
      norm_num
    have hP_exp : (P : ℝ) ^ ((1 - σ / 2) * (3 / 4)) * (P : ℝ) ^ (2 + 2 * θ) ≤
        (P : ℝ) ^ ((11 : ℝ) / 4) := by
      rw [← Real.rpow_add hP_pos]
      exact Real.rpow_le_rpow_of_exponent_le hP_ge1 (by linarith)
    have hB_exp : B ^ ((3 : ℝ) / 4) * B ^ 4 = B ^ ((19 : ℝ) / 4) := by
      rw [← Real.rpow_natCast B 4, ← Real.rpow_add hB]; norm_num
    calc (1 / (M : ℝ)) * ∑ r ∈ small, ‖F r‖ ^ ((19 : ℝ) / 4)
        ≤ lam0 ^ ((3 : ℝ) / 4) * ((1 / (M : ℝ)) * ∑ r ∈ range M, ‖F r‖ ^ 4) := by
          have := mul_le_mul_of_nonneg_left hsum_small (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
          linarith
      _ ≤ lam0 ^ ((3 : ℝ) / 4) * ((1 + 2 * D) * C₃ ^ 2 * B ^ 4 * (P : ℝ) ^ (2 + 2 * θ)) :=
          mul_le_mul_of_nonneg_left hl4_L2 (by positivity)
      _ = (2 * C₁ * C₂ + 1) ^ ((3 : ℝ) / 8) * C₃ ^ 2 * (1 + 2 * D) *
            (B ^ ((3 : ℝ) / 4) * B ^ 4) * ((P : ℝ) ^ ((1 - σ / 2) * (3 / 4)) * (P : ℝ) ^ (2 + 2 * θ)) := by
          rw [hlam0_pow]; ring
      _ ≤ (2 * C₁ * C₂ + 1) ^ ((3 : ℝ) / 8) * C₃ ^ 2 * (1 + 2 * D) *
            B ^ ((19 : ℝ) / 4) * (P : ℝ) ^ ((11 : ℝ) / 4) := by
          rw [hB_exp]
          exact mul_le_mul_of_nonneg_left hP_exp (by positivity)
  -- 2. Large part via dyadic shells and `large_value_card_bound`
  have hlarge_bd : (1 / (M : ℝ)) * ∑ r ∈ large, ‖F r‖ ^ ((19 : ℝ) / 4) ≤
      384 * C₁ ^ 2 * (C₁ + Real.sqrt (2 * C₁ * C₂) + 1) ^ ((3 : ℝ) / 4) *
        (1 + 2 * D) * B ^ ((19 : ℝ) / 4) * (P : ℝ) ^ ((11 : ℝ) / 4) := by
    -- Trivial upper bound `‖F r‖ ≤ B * C₁ * P`
    have hF_ub : ∀ r : ℕ, ‖F r‖ ≤ B * C₁ * (P : ℝ) := by
      intro r
      calc ‖F r‖ ≤ ∑ n ∈ Icc 1 P, ‖a n * ePhase (((r : ℝ) / (M : ℝ)) * (n : ℝ) ^ 2)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Icc 1 P, B * ν n := Finset.sum_le_sum fun n hn => by
            rw [norm_mul, norm_ePhase, mul_one]; exact hdom n hn
        _ = B * ∑ n ∈ Icc 1 P, ν n := (Finset.mul_sum _ _ _).symm
        _ ≤ B * (C₁ * (P : ℝ)) := mul_le_mul_of_nonneg_left hL1 hB.le
        _ = B * C₁ * (P : ℝ) := by ring
    let Lmax : ℝ := max lam0 (B * C₁ * (P : ℝ))
    have hLmax_pos : 0 < Lmax := lt_of_lt_of_le hlam0_pos (le_max_left _ _)
    have hLmax_le : Lmax ≤ (C₁ + Real.sqrt (2 * C₁ * C₂) + 1) * B * (P : ℝ) := by
      have hlam0_le : lam0 ≤ (Real.sqrt (2 * C₁ * C₂) + 1) * B * (P : ℝ) := by
        dsimp only [lam0]
        have hsqrt : Real.sqrt (2 * C₁ * C₂ + 1) ≤ Real.sqrt (2 * C₁ * C₂) + 1 := by
          apply le_of_sq_le_sq _ (by positivity)
          rw [Real.sq_sqrt (by positivity)]
          have : (Real.sqrt (2 * C₁ * C₂) + 1) ^ 2 = 2 * C₁ * C₂ + 2 * Real.sqrt (2 * C₁ * C₂) + 1 := by
            nlinarith [Real.sq_sqrt (show 0 ≤ 2 * C₁ * C₂ by positivity)]
          linarith [Real.sqrt_nonneg (2 * C₁ * C₂)]
        have hP_le : (P : ℝ) ^ (1 - σ / 2) ≤ (P : ℝ) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hP_ge1 (by linarith : 1 - σ / 2 ≤ 1)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hsqrt hB.le) hP_le
          (Real.rpow_nonneg hP_pos.le _) (by positivity)
      have hCBP : 0 ≤ C₁ * B * (P : ℝ) := by positivity
      exact max_le (by linarith [hlam0_le, hCBP])
        (by nlinarith [Real.sqrt_nonneg (2 * C₁ * C₂), hB, hP_pos])
    -- Pick `K : ℕ` so `Lmax / 2^K ≤ lam0`
    obtain ⟨K, hK⟩ : ∃ K : ℕ, Lmax / (2 : ℝ) ^ K ≤ lam0 := by
      have ht : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop (Lmax / lam0))
      refine ⟨K, ?_⟩
      have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      rw [div_le_iff₀ h2K_pos]
      have h1 := (div_le_iff₀ hlam0_pos).mp (hK K le_rfl)
      linarith
    -- Dyadic shells `shell k = {r ∈ large | Lmax / 2^(k+1) < ‖F r‖ ≤ Lmax / 2^k}` for `k ∈ range K`
    let shell : ℕ → Finset ℕ := fun k =>
      large.filter (fun r => Lmax / (2 : ℝ) ^ (k + 1) < ‖F r‖ ∧ ‖F r‖ ≤ Lmax / (2 : ℝ) ^ k)
    have hcover : large ⊆ (range K).biUnion shell := by
      intro r hr
      have hr_gt : lam0 < ‖F r‖ := lt_of_not_ge (mem_filter.mp hr).2
      have hr_le : ‖F r‖ ≤ Lmax := (hF_ub r).trans (le_max_right _ _)
      have hex : ∃ k < K, Lmax / (2 : ℝ) ^ (k + 1) < ‖F r‖ ∧ ‖F r‖ ≤ Lmax / (2 : ℝ) ^ k := by
        -- Smallest `k` with `Lmax / 2^(k+1) < ‖F r‖`
        have hex_k : ∃ k : ℕ, Lmax / (2 : ℝ) ^ (k + 1) < ‖F r‖ := by
          refine ⟨K, ?_⟩
          have hhalf : Lmax / (2 : ℝ) ^ (K + 1) ≤ Lmax / (2 : ℝ) ^ K := by
            apply div_le_div_of_nonneg_left hLmax_pos.le (by positivity)
            exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ K)
          linarith
        classical
        let k := Nat.find hex_k
        have hk_spec : Lmax / (2 : ℝ) ^ (k + 1) < ‖F r‖ := Nat.find_spec hex_k
        have hk_le : ‖F r‖ ≤ Lmax / (2 : ℝ) ^ k := by
          rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
          · rw [hk0, pow_zero, div_one]; exact hr_le
          · have hmin := Nat.find_min hex_k (Nat.sub_lt hk_pos zero_lt_one)
            have : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
            rw [this] at hmin
            exact not_lt.mp hmin
        have hk_lt_K : k < K := by
          by_contra hge; push_neg at hge
          have hpow : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hge
          have hdiv : Lmax / (2 : ℝ) ^ k ≤ Lmax / (2 : ℝ) ^ K :=
            div_le_div_of_nonneg_left hLmax_pos.le (by positivity) hpow
          linarith
        exact ⟨k, hk_lt_K, hk_spec, hk_le⟩
      obtain ⟨k, hkK, h1, h2⟩ := hex
      exact mem_biUnion.mpr ⟨k, mem_range.mpr hkK, mem_filter.mpr ⟨hr, h1, h2⟩⟩
    have hdisj_shells : (range K : Set ℕ).PairwiseDisjoint shell := by
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      have h1 := (mem_filter.mp hr1).2
      have h2 := (mem_filter.mp hr2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ := pow_le_pow_right₀ (by norm_num) hlt
        have hd : Lmax / (2 : ℝ) ^ k₂ ≤ Lmax / (2 : ℝ) ^ (k₁ + 1) :=
          div_le_div_of_nonneg_left hLmax_pos.le (by positivity) hp
        linarith
      · have hp : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ := pow_le_pow_right₀ (by norm_num) hgt
        have hd : Lmax / (2 : ℝ) ^ k₁ ≤ Lmax / (2 : ℝ) ^ (k₂ + 1) :=
          div_le_div_of_nonneg_left hLmax_pos.le (by positivity) hp
        linarith
    have hsum_shells : ∑ r ∈ large, ‖F r‖ ^ ((19 : ℝ) / 4) ≤
        ∑ k ∈ range K, ∑ r ∈ shell k, ‖F r‖ ^ ((19 : ℝ) / 4) := by
      rw [← Finset.sum_biUnion hdisj_shells]
      exact Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
    -- Bound each shell `k` using `large_value_card_bound` at `μ_k = max lam0 (Lmax / 2^(k+1))`
    have hshell_bd : ∀ k ∈ range K,
        (1 / (M : ℝ)) * ∑ r ∈ shell k, ‖F r‖ ^ ((19 : ℝ) / 4) ≤
          128 * C₁ ^ 2 * (1 + 2 * D) * B ^ 4 * (P : ℝ) ^ 2 *
            (Lmax / (2 : ℝ) ^ k) ^ ((3 : ℝ) / 4) := by
      intro k _
      by_cases hemp : (shell k).card = 0
      · rw [Finset.card_eq_zero.mp hemp, sum_empty, mul_zero]; positivity
      · have hne : (shell k).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hemp)
        obtain ⟨r₀, hr₀⟩ := hne
        have hr₀_gt : lam0 < ‖F r₀‖ := lt_of_not_ge (mem_filter.mp (mem_filter.mp hr₀).1).2
        have hr₀_le : ‖F r₀‖ ≤ Lmax / (2 : ℝ) ^ k := (mem_filter.mp hr₀).2.2
        have hlam0_lt : lam0 < Lmax / (2 : ℝ) ^ k := lt_of_lt_of_le hr₀_gt hr₀_le
        let μ : ℝ := max lam0 (Lmax / (2 : ℝ) ^ (k + 1))
        have hμ_pos : 0 < μ := lt_of_lt_of_le hlam0_pos (le_max_left _ _)
        have hμ_ge : Real.sqrt (2 * C₁ * C₂) * B * (P : ℝ) ^ (1 - σ / 2) ≤ μ :=
          hlam0_ge.trans (le_max_left _ _)
        have hμ_le : μ ≤ Lmax / (2 : ℝ) ^ k := max_le hlam0_lt.le (by
          apply div_le_div_of_nonneg_left hLmax_pos.le (by positivity)
          exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
        have htop_le : Lmax / (2 : ℝ) ^ k ≤ 2 * μ := by
          have : Lmax / (2 : ℝ) ^ k = 2 * (Lmax / (2 : ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
          linarith [le_max_right lam0 (Lmax / (2 : ℝ) ^ (k + 1))]
        -- Every `r ∈ shell k` satisfies `μ ≤ ‖F r‖ ≤ 2 * μ`
        have hsub_R : shell k ⊆ (range M).filter (fun r => μ ≤ ‖F r‖) := by
          intro r hr
          have hmem1 := mem_filter.mp hr
          have hmem2 := mem_filter.mp hmem1.1
          exact mem_filter.mpr ⟨hmem2.1, max_le (le_of_not_ge hmem2.2) hmem1.2.1.le⟩
        have hcard_bd := large_value_card_bound hP hM a ν hB hC1_pos hC2 hσ0 hD0 hν hdom hL1 hspec hD hμ_pos hμ_ge
        have hshell_card : ((shell k).card : ℝ) * μ ^ 4 ≤
            4 * C₁ ^ 2 * (1 + 2 * D) * B ^ 4 * (P : ℝ) ^ 2 * (M : ℝ) := by
          have hle : ((shell k).card : ℝ) ≤ (((range M).filter (fun r => μ ≤ ‖F r‖)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub_R
          exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans hcard_bd
        have h2pow : (2 : ℝ) ^ ((19 : ℝ) / 4) ≤ 32 := by
          have h1 : (2 : ℝ) ^ ((19 : ℝ) / 4) ≤ (2 : ℝ) ^ (5 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          norm_num at h1; exact h1
        have hterm_le : ∀ r ∈ shell k, ‖F r‖ ^ ((19 : ℝ) / 4) ≤ 32 * μ ^ ((19 : ℝ) / 4) := by
          intro r hr
          have hr_le : ‖F r‖ ≤ 2 * μ := (mem_filter.mp hr).2.2.trans htop_le
          calc ‖F r‖ ^ ((19 : ℝ) / 4) ≤ (2 * μ) ^ ((19 : ℝ) / 4) :=
                Real.rpow_le_rpow (norm_nonneg _) hr_le (by norm_num)
            _ = (2 : ℝ) ^ ((19 : ℝ) / 4) * μ ^ ((19 : ℝ) / 4) := Real.mul_rpow (by norm_num) hμ_pos.le
            _ ≤ 32 * μ ^ ((19 : ℝ) / 4) := mul_le_mul_of_nonneg_right h2pow (by positivity)
        have hμ_split : μ ^ ((19 : ℝ) / 4) = μ ^ 4 * μ ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_natCast μ 4, ← Real.rpow_add hμ_pos]; norm_num
        calc (1 / (M : ℝ)) * ∑ r ∈ shell k, ‖F r‖ ^ ((19 : ℝ) / 4)
            ≤ (1 / (M : ℝ)) * (((shell k).card : ℝ) * (32 * μ ^ ((19 : ℝ) / 4))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              calc _ ≤ ∑ _r ∈ shell k, (32 * μ ^ ((19 : ℝ) / 4)) := Finset.sum_le_sum hterm_le
                _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (32 / (M : ℝ)) * (((shell k).card : ℝ) * μ ^ 4) * μ ^ ((3 : ℝ) / 4) := by
              rw [hμ_split]; ring
          _ ≤ (32 / (M : ℝ)) * (4 * C₁ ^ 2 * (1 + 2 * D) * B ^ 4 * (P : ℝ) ^ 2 * (M : ℝ)) *
                μ ^ ((3 : ℝ) / 4) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hshell_card (by positivity)) (by positivity)
          _ = 128 * C₁ ^ 2 * (1 + 2 * D) * B ^ 4 * (P : ℝ) ^ 2 * μ ^ ((3 : ℝ) / 4) := by
              field_simp [hM_pos.ne']; ring
          _ ≤ 128 * C₁ ^ 2 * (1 + 2 * D) * B ^ 4 * (P : ℝ) ^ 2 * (Lmax / (2 : ℝ) ^ k) ^ ((3 : ℝ) / 4) := by
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hμ_pos.le hμ_le (by norm_num)) (by positivity)
    -- Geometric sum `∑_{k<K} ((2^k)^(-3/4)) ≤ 3`
    have hgeom_sum : ∑ k ∈ range K, (Lmax / (2 : ℝ) ^ k) ^ ((3 : ℝ) / 4) ≤ 3 * Lmax ^ ((3 : ℝ) / 4) := by
      let q : ℝ := (1 / 2 : ℝ) ^ ((3 : ℝ) / 4)
      have hq_pos : 0 < q := by dsimp only [q]; positivity
      have hq_le : q ≤ 2 / 3 := by
        dsimp only [q]
        have hp4 : ((1 / 2 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) ≤ (2 / 3 : ℝ) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) hp4
      have hterm_eq : ∀ k : ℕ, (Lmax / (2 : ℝ) ^ k) ^ ((3 : ℝ) / 4) = Lmax ^ ((3 : ℝ) / 4) * q ^ k := by
        intro k
        dsimp only [q]
        rw [div_eq_mul_inv, Real.mul_rpow hLmax_pos.le (by positivity), ← inv_pow,
          ← Real.rpow_natCast ((2 : ℝ)⁻¹) k, ← Real.rpow_mul (by norm_num),
          mul_comm (k : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast, ← one_div]
      simp_rw [hterm_eq, ← Finset.mul_sum]
      have hgeom : ∑ k ∈ range K, q ^ k ≤ 3 := by
        have h1 := geom_sum_eq (ne_of_lt (lt_of_le_of_lt hq_le (by norm_num))) K
        rw [h1]
        have hnum : 1 - q ^ K ≤ 1 := by linarith [pow_nonneg hq_pos.le K]
        have hden : 1 / 3 ≤ 1 - q := by linarith
        calc (q ^ K - 1) / (q - 1) = (1 - q ^ K) / (1 - q) := by
              rw [← neg_sub (1 : ℝ) (q ^ K), ← neg_sub (1 : ℝ) q, neg_div_neg_eq]
          _ ≤ 1 / (1 / 3) := div_le_div₀ zero_le_one hnum (by norm_num) hden
          _ = 3 := by norm_num
      have := mul_le_mul_of_nonneg_left hgeom (Real.rpow_nonneg hLmax_pos.le ((3 : ℝ) / 4))
      linarith
    have hLmax_pow : Lmax ^ ((3 : ℝ) / 4) ≤
        (C₁ + Real.sqrt (2 * C₁ * C₂) + 1) ^ ((3 : ℝ) / 4) * B ^ ((3 : ℝ) / 4) * (P : ℝ) ^ ((3 : ℝ) / 4) := by
      calc Lmax ^ ((3 : ℝ) / 4)
          ≤ ((C₁ + Real.sqrt (2 * C₁ * C₂) + 1) * B * (P : ℝ)) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow hLmax_pos.le hLmax_le (by norm_num)
        _ = (C₁ + Real.sqrt (2 * C₁ * C₂) + 1) ^ ((3 : ℝ) / 4) * B ^ ((3 : ℝ) / 4) * (P : ℝ) ^ ((3 : ℝ) / 4) := by
            rw [Real.mul_rpow (by positivity) hP_pos.le, Real.mul_rpow (by positivity) hB.le]
    have hB_exp : B ^ 4 * B ^ ((3 : ℝ) / 4) = B ^ ((19 : ℝ) / 4) := by
      rw [← Real.rpow_natCast B 4, ← Real.rpow_add hB]; norm_num
    have hP_exp : (P : ℝ) ^ 2 * (P : ℝ) ^ ((3 : ℝ) / 4) = (P : ℝ) ^ ((11 : ℝ) / 4) := by
      rw [← Real.rpow_natCast (P : ℝ) 2, ← Real.rpow_add hP_pos]; norm_num
    calc (1 / (M : ℝ)) * ∑ r ∈ large, ‖F r‖ ^ ((19 : ℝ) / 4)
        ≤ ∑ k ∈ range K, (1 / (M : ℝ)) * ∑ r ∈ shell k, ‖F r‖ ^ ((19 : ℝ) / 4) := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_shells (by positivity)
      _ ≤ ∑ k ∈ range K, 128 * C₁ ^ 2 * (1 + 2 * D) * B ^ 4 * (P : ℝ) ^ 2 *
            (Lmax / (2 : ℝ) ^ k) ^ ((3 : ℝ) / 4) := Finset.sum_le_sum hshell_bd
      _ = 128 * C₁ ^ 2 * (1 + 2 * D) * B ^ 4 * (P : ℝ) ^ 2 *
            ∑ k ∈ range K, (Lmax / (2 : ℝ) ^ k) ^ ((3 : ℝ) / 4) := (Finset.mul_sum _ _ _).symm
      _ ≤ 128 * C₁ ^ 2 * (1 + 2 * D) * B ^ 4 * (P : ℝ) ^ 2 * (3 * Lmax ^ ((3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
      _ ≤ 384 * C₁ ^ 2 * (1 + 2 * D) * B ^ 4 * (P : ℝ) ^ 2 *
            ((C₁ + Real.sqrt (2 * C₁ * C₂) + 1) ^ ((3 : ℝ) / 4) * B ^ ((3 : ℝ) / 4) * (P : ℝ) ^ ((3 : ℝ) / 4)) := by
          have hmul := mul_le_mul_of_nonneg_left hLmax_pow
            (show 0 ≤ 384 * C₁ ^ 2 * (1 + 2 * D) * B ^ 4 * (P : ℝ) ^ 2 by positivity)
          linarith
      _ = 384 * C₁ ^ 2 * (C₁ + Real.sqrt (2 * C₁ * C₂) + 1) ^ ((3 : ℝ) / 4) *
            (1 + 2 * D) * (B ^ 4 * B ^ ((3 : ℝ) / 4)) * ((P : ℝ) ^ 2 * (P : ℝ) ^ ((3 : ℝ) / 4)) := by ring
      _ = _ := by rw [hB_exp, hP_exp]
  rw [hsplit, mul_add]
  linarith [hsmall_bd, hlarge_bd]

/-! ## Instantiations for `F_ps` and `S_hua` -/

/-- Uniform `L^{19/4}` discrete restriction bound for `F_ps γ` when `γ ∈ (28/29, 1)`. -/
theorem F_ps_restriction_19_4 {γ : ℝ} (hγ_lo : (28 : ℝ) / 29 < γ) (hγ_hi : γ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P M : ℕ), 1 ≤ P → 2 * P ^ 2 < M →
      (1 / (M : ℝ)) * ∑ r ∈ range M, ‖F_ps γ P ((r : ℝ) / (M : ℝ))‖ ^ ((19 : ℝ) / 4) ≤
        C * (Real.log (P : ℝ) + 1) ^ ((19 : ℝ) / 4) * (P : ℝ) ^ ((11 : ℝ) / 4 + ε) := by
  have hγ0 : 0 < γ := by linarith
  have hγ34 : (3 / 4 : ℝ) < γ := by linarith
  obtain ⟨C_div, hCdiv_pos, hCdiv⟩ := card_divisors_le_rpow (ε / 2) (half_pos hε)
  let C₀ : ℝ := 400 / Real.sqrt (γ * (1 - γ) * (2 - γ))
  let C_f : ℝ := max 256 (32 * C₀)
  let C₁ : ℝ := 1 + C_f
  let C₂ : ℝ := C_f
  let C₃ : ℝ := 2 / γ ^ 2
  let K_B : ℝ := 10 * Real.pi ^ 2 / γ
  have hC1_ge1 : 1 ≤ C₁ := by
    dsimp only [C₁, C_f]; linarith [le_max_left (256 : ℝ) (32 * C₀)]
  have hC2_nn : 0 ≤ C₂ := le_trans (by norm_num) (le_max_left _ _)
  have hC3_pos : 0 < C₃ := by dsimp only [C₃]; positivity
  have hKB_pos : 0 < K_B := by dsimp only [K_B]; positivity
  let K_tot : ℝ := ((2 * C₁ * C₂ + 1) ^ ((3 : ℝ) / 8) * C₃ ^ 2 +
      384 * C₁ ^ 2 * (C₁ + Real.sqrt (2 * C₁ * C₂) + 1) ^ ((3 : ℝ) / 4)) *
      (1 + 2 * C_div) * K_B ^ ((19 : ℝ) / 4)
  refine ⟨K_tot, by dsimp only [K_tot]; positivity, fun P M hP hM => ?_⟩
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hP_ge1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  let B : ℝ := K_B * (Real.log (P : ℝ) + 1)
  have hB_pos : 0 < B := by
    have : 0 ≤ Real.log (P : ℝ) := Real.log_natCast_nonneg P
    dsimp only [B]; positivity
  let ν : ℕ → ℝ := dyadicFejer γ P
  let a : ℕ → ℂ := fun n => (wPS γ n : ℂ)
  let σ : ℝ := 1 / 4 - (1 - γ)
  let θ : ℝ := 1 - γ
  have hσ0 : 0 < σ := by dsimp only [σ]; linarith
  have hσ1 : σ ≤ 1 := by dsimp only [σ]; linarith
  have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith
  have hgap : 2 * θ ≤ (σ / 2) * ((3 : ℝ) / 4) := by dsimp only [σ, θ]; linarith
  let D : ℝ := C_div * (P : ℝ) ^ ε
  have hD0 : 0 ≤ D := by dsimp only [D]; positivity
  have hD : ∀ m ∈ Icc 1 (P ^ 2), (m.divisors.card : ℝ) ≤ D := by
    intro m hm
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hmP2 : (m : ℝ) ≤ (P : ℝ) ^ 2 := by exact_mod_cast (mem_Icc.mp hm).2
    calc (m.divisors.card : ℝ) ≤ C_div * (m : ℝ) ^ (ε / 2) := hCdiv m hm1
      _ ≤ C_div * ((P : ℝ) ^ 2) ^ (ε / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg m) hmP2 (by positivity)) hCdiv_pos.le
      _ = D := by
          dsimp only [D]
          rw [← Real.rpow_natCast (P : ℝ) 2, ← Real.rpow_mul hP_pos.le]
          congr 2; push_cast; ring
  have hdom : ∀ n ∈ Icc 1 P, ‖a n‖ ≤ B * ν n := by
    intro n hn
    have hmem := mem_Icc.mp hn
    dsimp only [a, ν]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wPS_nonneg hγ0 n)]
    classical
    unfold wPS
    split_ifs with h
    · have hdom_n := dyadicFejer_dom_isPS hγ0 hγ_hi P n hmem.1 hmem.2 h.2.2
      have hlog : Real.log (n : ℝ) ≤ Real.log (P : ℝ) + 1 := by
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have := Real.log_le_log hn_pos (show (n : ℝ) ≤ P by exact_mod_cast hmem.2)
        linarith
      calc (n : ℝ) ^ (1 - γ) * Real.log (n : ℝ) / γ
          ≤ (10 * Real.pi ^ 2 * dyadicFejer γ P n) * (Real.log (P : ℝ) + 1) / γ := by
            apply div_le_div_of_nonneg_right _ hγ0.le
            exact mul_le_mul hdom_n hlog (Real.log_natCast_nonneg n)
              (mul_nonneg (by positivity) (dyadicFejer_nonneg γ P n))
        _ = B * dyadicFejer γ P n := by dsimp only [B, K_B]; ring
    · exact mul_nonneg hB_pos.le (dyadicFejer_nonneg γ P n)
  have hL2 : ∑ n ∈ Icc 1 P, ‖a n‖ ^ 2 ≤ C₃ * B ^ 2 * (P : ℝ) ^ (1 + θ) := by
    have h1 := sum_wPS_sq_le hγ0 hγ_hi.le P hP
    have hcongr : ∑ n ∈ Icc 1 P, ‖a n‖ ^ 2 = ∑ n ∈ Icc 1 P, (wPS γ n) ^ 2 := by
      refine Finset.sum_congr rfl fun n _ => by dsimp only [a]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hcongr]
    have hKB_ge1 : 1 ≤ K_B := by
      dsimp only [K_B]
      rw [le_div_iff₀ hγ0]
      nlinarith [Real.pi_gt_three]
    have hKB2 : 1 ≤ K_B ^ 2 := one_le_pow₀ hKB_ge1
    have hrew : (2 - γ : ℝ) = 1 + θ := by dsimp only [θ]; ring
    rw [hrew] at h1
    refine h1.trans ?_
    have : C₃ * B ^ 2 * (P : ℝ) ^ (1 + θ) =
        K_B ^ 2 * (C₃ * (Real.log (P : ℝ) + 1) ^ 2 * (P : ℝ) ^ (1 + θ)) := by
      dsimp only [B, C₃]; ring
    rw [this]
    exact le_mul_of_one_le_left (by positivity) hKB2
  have hspec : ∀ α : ℝ,
      ‖∑ n ∈ Icc 1 P, ((ν n - 1 : ℝ) : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ ≤ C₂ * (P : ℝ) ^ (1 - σ) := by
    intro α
    have h := dyadicFejer_fourier_diff hγ0 hγ_hi P hP α
    have hexp : (3 : ℝ) / 4 + (1 - γ) = 1 - σ := by dsimp only [σ]; ring
    rwa [hexp] at h
  have hres := discrete_restriction_19_4 hP hM a ν hB_pos hC1_ge1 hC2_nn hC3_pos hσ0 hσ1 hθ0 hD0
    hgap (fun n _ => dyadicFejer_nonneg γ P n) hdom (dyadicFejer_L1_le hγ34 hγ_hi P hP) hspec hL2 hD
  refine hres.trans ?_
  have h12D : 1 + 2 * D ≤ (1 + 2 * C_div) * (P : ℝ) ^ ε := by
    dsimp only [D]
    have hPε : 1 ≤ (P : ℝ) ^ ε := Real.one_le_rpow hP_ge1 hε.le
    nlinarith [hCdiv_pos]
  have hBpow : B ^ ((19 : ℝ) / 4) = K_B ^ ((19 : ℝ) / 4) * (Real.log (P : ℝ) + 1) ^ ((19 : ℝ) / 4) := by
    dsimp only [B]
    have : 0 ≤ Real.log (P : ℝ) + 1 := by linarith [Real.log_natCast_nonneg P]
    exact Real.mul_rpow hKB_pos.le this
  have hPpow : (P : ℝ) ^ ε * (P : ℝ) ^ ((11 : ℝ) / 4) = (P : ℝ) ^ ((11 : ℝ) / 4 + ε) := by
    rw [← Real.rpow_add hP_pos]; congr 1; ring
  calc _ ≤ ((2 * C₁ * C₂ + 1) ^ ((3 : ℝ) / 8) * C₃ ^ 2 +
            384 * C₁ ^ 2 * (C₁ + Real.sqrt (2 * C₁ * C₂) + 1) ^ ((3 : ℝ) / 4)) *
            ((1 + 2 * C_div) * (P : ℝ) ^ ε) * B ^ ((19 : ℝ) / 4) * (P : ℝ) ^ ((11 : ℝ) / 4) := by
          gcongr
    _ = K_tot * (Real.log (P : ℝ) + 1) ^ ((19 : ℝ) / 4) * ((P : ℝ) ^ ε * (P : ℝ) ^ ((11 : ℝ) / 4)) := by
          dsimp only [K_tot]; rw [hBpow]; ring
    _ = _ := by rw [hPpow]

/-- Uniform `L^{19/4}` discrete restriction bound for Hua's sum `S_hua` (using `ν ≡ 1`). -/
theorem S_hua_restriction_19_4 {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P M : ℕ), 1 ≤ P → 2 * P ^ 2 < M →
      (1 / (M : ℝ)) * ∑ r ∈ range M, ‖S_hua P ((r : ℝ) / (M : ℝ))‖ ^ ((19 : ℝ) / 4) ≤
        C * (Real.log (P : ℝ) + 1) ^ ((19 : ℝ) / 4) * (P : ℝ) ^ ((11 : ℝ) / 4 + ε) := by
  obtain ⟨C_div, hCdiv_pos, hCdiv⟩ := card_divisors_le_rpow (ε / 2) (half_pos hε)
  let K_tot : ℝ := (1 + 384 * (2 : ℝ) ^ ((3 : ℝ) / 4)) * (1 + 2 * C_div)
  refine ⟨K_tot, by dsimp only [K_tot]; positivity, fun P M hP hM => ?_⟩
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hP_ge1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  let B : ℝ := Real.log (P : ℝ) + 1
  have hB_pos : 0 < B := by dsimp only [B]; linarith [Real.log_natCast_nonneg P]
  let a : ℕ → ℂ := fun n => (wPrime n : ℂ)
  let ν : ℕ → ℝ := fun _ => 1
  let D : ℝ := C_div * (P : ℝ) ^ ε
  have hD : ∀ m ∈ Icc 1 (P ^ 2), (m.divisors.card : ℝ) ≤ D := by
    intro m hm
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hmP2 : (m : ℝ) ≤ (P : ℝ) ^ 2 := by exact_mod_cast (mem_Icc.mp hm).2
    calc (m.divisors.card : ℝ) ≤ C_div * (m : ℝ) ^ (ε / 2) := hCdiv m hm1
      _ ≤ C_div * ((P : ℝ) ^ 2) ^ (ε / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg m) hmP2 (by positivity)) hCdiv_pos.le
      _ = D := by
          dsimp only [D]
          rw [← Real.rpow_natCast (P : ℝ) 2, ← Real.rpow_mul hP_pos.le]
          congr 2; push_cast; ring
  have hdom : ∀ n ∈ Icc 1 P, ‖a n‖ ≤ B * ν n := by
    intro n hn
    dsimp only [a, ν, B]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wPrime_nonneg n), mul_one]
    unfold wPrime
    split_ifs with h
    · have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have := Real.log_le_log hn_pos (show (n : ℝ) ≤ P by exact_mod_cast (mem_Icc.mp hn).2)
      linarith
    · linarith [Real.log_natCast_nonneg P]
  have hL1 : ∑ n ∈ Icc 1 P, ν n ≤ 1 * (P : ℝ) := by
    simp [ν, Nat.card_Icc, show P + 1 - 1 = P by omega]
  have hspec : ∀ α : ℝ,
      ‖∑ n ∈ Icc 1 P, ((ν n - 1 : ℝ) : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ ≤ 0 * (P : ℝ) ^ (1 - (1 : ℝ)) := by
    intro α; simp [ν]
  have hL2 : ∑ n ∈ Icc 1 P, ‖a n‖ ^ 2 ≤ 1 * B ^ 2 * (P : ℝ) ^ (1 + (0 : ℝ)) := by
    calc ∑ n ∈ Icc 1 P, ‖a n‖ ^ 2
        ≤ ∑ _n ∈ Icc 1 P, B ^ 2 := Finset.sum_le_sum fun n hn => by
          have := hdom n hn; simp only [ν, mul_one] at this
          exact pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = (P : ℝ) * B ^ 2 := by rw [Finset.sum_const, Nat.card_Icc, show P + 1 - 1 = P by omega, nsmul_eq_mul]
      _ = 1 * B ^ 2 * (P : ℝ) ^ (1 + (0 : ℝ)) := by rw [add_zero, Real.rpow_one]; ring
  have hres := discrete_restriction_19_4 hP hM a ν hB_pos le_rfl le_rfl zero_lt_one
    zero_lt_one le_rfl le_rfl (by positivity : 0 ≤ D) (by norm_num)
    (fun _ _ => zero_le_one) hdom hL1 hspec hL2 hD
  refine hres.trans ?_
  have h12D : 1 + 2 * D ≤ (1 + 2 * C_div) * (P : ℝ) ^ ε := by
    dsimp only [D]
    have hPε : 1 ≤ (P : ℝ) ^ ε := Real.one_le_rpow hP_ge1 hε.le
    nlinarith [hCdiv_pos]
  have hsimp : ((2 * (1 : ℝ) * 0 + 1) ^ ((3 : ℝ) / 8) * 1 ^ 2 +
      384 * 1 ^ 2 * (1 + Real.sqrt (2 * 1 * 0) + 1) ^ ((3 : ℝ) / 4)) =
      1 + 384 * (2 : ℝ) ^ ((3 : ℝ) / 4) := by norm_num
  rw [hsimp]
  have hPpow : (P : ℝ) ^ ε * (P : ℝ) ^ ((11 : ℝ) / 4) = (P : ℝ) ^ ((11 : ℝ) / 4 + ε) := by
    rw [← Real.rpow_add hP_pos]; congr 1; ring
  calc _ ≤ (1 + 384 * (2 : ℝ) ^ ((3 : ℝ) / 4)) * ((1 + 2 * C_div) * (P : ℝ) ^ ε) *
            B ^ ((19 : ℝ) / 4) * (P : ℝ) ^ ((11 : ℝ) / 4) := by gcongr
    _ = K_tot * B ^ ((19 : ℝ) / 4) * ((P : ℝ) ^ ε * (P : ℝ) ^ ((11 : ℝ) / 4)) := by
          dsimp only [K_tot]; ring
    _ = _ := by rw [hPpow]

end

end Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares

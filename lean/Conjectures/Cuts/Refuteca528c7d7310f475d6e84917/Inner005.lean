import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Inner004
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-
SPDX-License-Identifier: Apache-2.0
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0, including ports of razeghi71/SingmasterBounds (6bbbb938, Copyright 2026
Mohammad Razeghi, Apache-2.0) and AlexKontorovich/PrimeNumberTheoremAnd (471f10c8,
Apache-2.0). Changes: packed and adapted for v4.36.0 and static guard compliance.
Prime Number Theorem and More by Alex Kontorovich, Terence Tao and contributors.
Original formalization and exposition include contributions by GPT-6.3 Astra.
The analytic estimate now uses the Lixiang Bombieri-Vinogradov project.
-/

section

namespace Singmaster

private theorem basel_sum_symm (g : ℤ → ℝ) (hg : ∀ k, g (-k) = g k) (h0 : g 0 = 0) (K : ℕ) :
    ∑ κ ∈ Finset.Icc (-(K : ℤ)) K, g κ = 2 * ∑ n ∈ Finset.range (K + 1), g n := by
  induction K with
  | zero => simp [h0]
  | succ K ih =>
    have hI : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
        insert (-((K + 1 : ℕ) : ℤ)) (insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) K)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    rw [hI, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; push_cast; omega), ih,
      Finset.sum_range_succ _ (K + 1), hg]
    ring

private noncomputable def baselP (K : ℕ) : ℝ := ∑ n ∈ Finset.range (K + 1), 1 / (n : ℝ) ^ 2

private theorem baselP_nonneg (K : ℕ) : 0 ≤ baselP K :=
  Finset.sum_nonneg fun n _ => by positivity

private theorem baselP_le (K : ℕ) : baselP K ≤ Real.pi ^ 2 / 6 := by
  have h := hasSum_zeta_two
  have := sum_le_hasSum (Finset.range (K + 1)) (fun n _ => by positivity) h
  exact this

private theorem baselP_step (K M : ℕ) (hK : 1 ≤ K) (hM : K ≤ M) :
    baselP M ≤ baselP K + 1 / (K : ℝ) - 1 / (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => linarith
  | succ M hKM ih =>
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hK.trans hKM
    have hP : baselP (M + 1) = baselP M + 1 / ((M + 1 : ℕ) : ℝ) ^ 2 := by
      unfold baselP
      rw [Finset.sum_range_succ _ (M + 1)]
    have hle : 1 / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
      push_cast
      have h0 : (0 : ℝ) < M := by linarith
      rw [div_sub_div _ _ h0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [hP]
    linarith

private theorem baselP_tail (K : ℕ) (hK : 1 ≤ K) : Real.pi ^ 2 / 6 ≤ baselP K + 1 / (K : ℝ) := by
  have hT : Filter.Tendsto baselP Filter.atTop (nhds (Real.pi ^ 2 / 6)) := by
    have := hasSum_zeta_two.tendsto_sum_nat
    exact this.comp (Filter.tendsto_add_atTop_nat 1)
  refine le_of_tendsto hT (Filter.eventually_atTop.2 ⟨K, fun M hM => ?_⟩)
  have := baselP_step K M hK hM
  have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  linarith

private theorem basel_sum_eq (N0 a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∑ κ ∈ (Finset.Icc (-(N0 : ℤ)) N0).filter
        (fun κ : ℤ => κ ≠ 0 ∧ |κ| * (a : ℤ) ≤ N0 ∧ |κ| * (b : ℤ) ≤ N0),
        1 / (4 * Real.pi ^ 2 * (κ : ℝ) ^ 2 * a * b)
      = 1 / (2 * Real.pi ^ 2 * a * b) * baselP (N0 / max a b) := by
  set s := max a b with hs
  have hspos : 0 < s := lt_of_lt_of_le ha (le_max_left a b)
  set K0 := N0 / s with hK0
  have hmem : ∀ κ : ℤ, (κ ∈ Finset.Icc (-(K0 : ℤ)) K0) ↔
      (|κ| * (a : ℤ) ≤ N0 ∧ |κ| * (b : ℤ) ≤ N0) := by
    intro κ
    rw [Finset.mem_Icc, Int.abs_eq_natAbs]
    have h1 : κ.natAbs ≤ K0 ↔ κ.natAbs * s ≤ N0 := Nat.le_div_iff_mul_le hspos
    have h2 : (-(K0 : ℤ) ≤ κ ∧ κ ≤ K0) ↔ κ.natAbs ≤ K0 := by omega
    rw [h2, h1]
    have h3 : (κ.natAbs * a ≤ N0 ∧ κ.natAbs * b ≤ N0) ↔ κ.natAbs * s ≤ N0 := by
      rw [hs]
      rcases le_total a b with h | h
      · rw [max_eq_right h]
        exact ⟨fun h => h.2, fun h' => ⟨(Nat.mul_le_mul_left _ h).trans h', h'⟩⟩
      · rw [max_eq_left h]
        exact ⟨fun h => h.1, fun h' => ⟨h', (Nat.mul_le_mul_left _ h).trans h'⟩⟩
    rw [← h3]
    constructor
    · rintro ⟨h4, h5⟩
      exact ⟨by exact_mod_cast h4, by exact_mod_cast h5⟩
    · rintro ⟨h4, h5⟩
      exact ⟨by exact_mod_cast h4, by exact_mod_cast h5⟩
  have hK0N : K0 ≤ N0 := Nat.div_le_self _ _
  have hsub : (Finset.Icc (-(N0 : ℤ)) N0).filter
        (fun κ : ℤ => κ ≠ 0 ∧ |κ| * (a : ℤ) ≤ N0 ∧ |κ| * (b : ℤ) ≤ N0) ⊆
      Finset.Icc (-(K0 : ℤ)) K0 := by
    intro κ hκ
    rw [Finset.mem_filter] at hκ
    exact (hmem κ).2 hκ.2.2
  rw [Finset.sum_subset hsub]
  · rw [basel_sum_symm (fun κ : ℤ => 1 / (4 * Real.pi ^ 2 * (κ : ℝ) ^ 2 * a * b))
      (by intro k; simp) (by simp)]
    unfold baselP
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Int.cast_natCast]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
      have : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      field_simp
      ring
  · intro κ hκ hκ'
    by_cases h0 : κ = 0
    · subst h0; simp
    · exfalso
      apply hκ'
      rw [Finset.mem_filter]
      have := (hmem κ).1 hκ
      refine ⟨?_, h0, this⟩
      rw [Finset.mem_Icc] at hκ ⊢
      constructor <;> omega

open Real in
theorem basel_main (δ : ℝ) (hδ : 0 < δ) : ∃ N₁ : ℕ, ∀ N0 : ℕ, N₁ ≤ N0 → ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    |(∑ κ ∈ (Finset.Icc (-(N0 : ℤ)) N0).filter
        (fun κ : ℤ => κ ≠ 0 ∧ |κ| * (a : ℤ) ≤ N0 ∧ |κ| * (b : ℤ) ≤ N0),
        1 / (4 * π ^ 2 * (κ : ℝ) ^ 2 * a * b)) - 1 / (12 * (a : ℝ) * b)| ≤ δ := by
  set T : ℕ := ⌈1 / (12 * δ)⌉₊ + 1 with hT
  have hTpos : 0 < T := Nat.succ_pos _
  have hTR : 1 / (12 * δ) ≤ (T : ℝ) := by
    have := Nat.le_ceil (1 / (12 * δ))
    rw [hT]; push_cast; linarith
  set L : ℕ := ⌈1 / δ⌉₊ + 1 with hL
  have hLR : 1 / δ ≤ (L : ℝ) := by
    have := Nat.le_ceil (1 / δ)
    rw [hL]; push_cast; linarith
  refine ⟨L * T, fun N0 hN a b ha hb => ?_⟩
  rw [basel_sum_eq N0 a b ha hb]
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hpi : 0 < π := Real.pi_pos
  have hab : (0 : ℝ) < a * b := by positivity
  set c : ℝ := 1 / (2 * π ^ 2 * a * b) with hc
  have hcpos : 0 < c := by positivity
  have hkey : 1 / (12 * (a : ℝ) * b) = c * (π ^ 2 / 6) := by
    rw [hc]; field_simp; ring
  rw [hkey, ← mul_sub, abs_mul, abs_of_pos hcpos, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 (baselP_le _))]
  have hP0 := baselP_nonneg (N0 / max a b)
  by_cases hcase : T ≤ a * b
  ·
    have h1 : c * (π ^ 2 / 6 - baselP (N0 / max a b)) ≤ c * (π ^ 2 / 6) := by
      apply mul_le_mul_of_nonneg_left (by linarith) hcpos.le
    rw [← hkey] at h1
    refine h1.trans ?_
    have hTab : (T : ℝ) ≤ a * b := by exact_mod_cast hcase
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ (T : ℝ) * (12 * δ) := by
      rw [div_le_iff₀ (by positivity)] at hTR
      exact hTR
    nlinarith
  ·
    push Not at hcase
    have hs : max a b ≤ a * b := by
      rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · exact Nat.le_mul_of_pos_right _ hb
      · exact Nat.le_mul_of_pos_left _ ha
    have hspos : 0 < max a b := lt_of_lt_of_le ha (le_max_left a b)
    have hsT : max a b ≤ T := (hs.trans hcase.le)
    have hK : L ≤ N0 / max a b := by
      refine (Nat.le_div_iff_mul_le hspos).2 ?_
      calc L * max a b ≤ L * T := Nat.mul_le_mul_left _ hsT
        _ ≤ N0 := hN
    have hLpos : 1 ≤ L := Nat.succ_pos _
    have hKR : (L : ℝ) ≤ ((N0 / max a b : ℕ) : ℝ) := by exact_mod_cast hK
    have hK1 : 1 ≤ N0 / max a b := hLpos.trans hK
    have htail := baselP_tail _ hK1
    have hinv : 1 / ((N0 / max a b : ℕ) : ℝ) ≤ δ := by
      have hL0 : (0 : ℝ) < L := by exact_mod_cast hLpos
      have : 1 / δ ≤ ((N0 / max a b : ℕ) : ℝ) := hLR.trans hKR
      have hKpos : (0 : ℝ) < ((N0 / max a b : ℕ) : ℝ) := lt_of_lt_of_le hL0 hKR
      rw [div_le_iff₀ hδ] at this
      rw [div_le_iff₀ hKpos]
      linarith
    have hc1 : c ≤ 1 := by
      rw [hc, div_le_one (by positivity)]
      have : (1 : ℝ) ≤ a * b := by nlinarith
      have h3 : (3 : ℝ) < π := Real.pi_gt_three
      nlinarith [mul_pos hpi hpi]
    calc c * (π ^ 2 / 6 - baselP (N0 / max a b))
        ≤ c * (1 / ((N0 / max a b : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hcpos.le
      _ ≤ 1 * (1 / ((N0 / max a b : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ ≤ δ := by linarith

end Singmaster

end

section

namespace Singmaster

open scoped Real

noncomputable def covCoeff (k l : ℤ) : ℝ := 1 / (4 * π ^ 2 * (k : ℝ) * l)

theorem cj_one_approx {P η : ℝ} (hT : TransferOK P η) (hW : (primeWindow P).Nonempty)
    (hP0 : 0 < P) (hL : 100 ≤ Real.log P) (R : ℕ) (hR1 : 1 ≤ R)
    (hf : Real.log (36 * (R : ℝ) ^ 2) + Real.log P ^ (3 / 2 - 2 * η) ≤
      Real.log P ^ (3 / 2 - η))
    {N M : ℝ} (hN0 : 0 ≤ N) (hM0 : 0 ≤ M)
    (hN : N ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)))
    (hM : M ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)))
    (hNL : P * Real.log P ^ (1000 : ℝ) ≤ N) (hML : P * Real.log P ^ (1000 : ℝ) ≤ M) :
    ‖(cj P 1 N M : ℂ) + ∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
        (covCoeff k l : ℂ) * Iavg P (fun t => eC (((k : ℝ) * N + l * M) / t))‖ ≤
      300 / R + 400 * (17 / Real.log P ^ (99 : ℝ)) +
        ((72 * (R : ℝ) ^ 2 + 24) * (17 / Real.log P ^ (99 : ℝ)) + 25 / R) / 2 +
        (2 * (36 * (R : ℝ) ^ 2)) ^ 2 * (1 / Real.log P ^ (99 : ℝ)) := by
  set L := Real.log P with hLdef
  have hL4 : (4 : ℝ) ≤ L := by linarith
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
  have hD1 : (1 : ℝ) ≤ 36 * (R : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    nlinarith
  have hcast : ∀ d : ℤ, |d| ≤ 36 * (R : ℤ) ^ 2 → |(d : ℝ)| ≤ 36 * (R : ℝ) ^ 2 := by
    intro d hd
    have : ((|d| : ℤ) : ℝ) ≤ ((36 * (R : ℤ) ^ 2 : ℤ) : ℝ) := by exact_mod_cast hd
    simpa [Int.cast_abs] using this
  have hNabs : P * L ^ (1000 : ℝ) ≤ |N| := by rwa [abs_of_nonneg hN0]
  have hMabs : P ^ 1 * L ^ (1000 : ℝ) ≤ |M| := by rwa [pow_one, abs_of_nonneg hM0]
  have hj1 : ((1 : ℕ) : ℝ) ≤ L ^ (99 : ℝ) := by
    rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by norm_num)
  have hX : ∀ d : ℤ, d ≠ 0 → |d| ≤ 36 * (R : ℤ) ^ 2 →
      ‖avgC (primeWindow P) (fun p => eC (d * (N / p)))‖ ≤ 17 / L ^ (99 : ℝ) :=
    fun d hd hdb => tauX hT hP0 hL4 hNabs hd (freq_bound hD1 hN0 hN hf (hcast d hdb))
  have hY : ∀ d : ℤ, d ≠ 0 → |d| ≤ 36 * (R : ℤ) ^ 2 →
      ‖avgC (primeWindow P) (fun p => eC (d * (M / (p : ℝ) ^ 1)))‖ ≤ 17 / L ^ (99 : ℝ) :=
    fun d hd hdb => tauY hT hP0 hL4 le_rfl hj1 hMabs hd
      (freq_bound hD1 hM0 hM hf (hcast d hdb))
  have hexp := cj_expansion hW 1 N M R hR1 (17 / L ^ (99 : ℝ)) (by positivity) hX hY
  have hterm : ∀ k ∈ freqs (36 * R ^ 2), ∀ l ∈ freqs (36 * R ^ 2),
      ‖(covCoeff k l : ℂ) * (avgC (primeWindow P)
          (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ 1))) -
        Iavg P (fun t => eC (((k : ℝ) * N + l * M) / t)))‖ ≤ 1 / L ^ (99 : ℝ) := by
    intro k hk l hl
    obtain ⟨hk0, hkb⟩ := mem_freqs.1 hk
    obtain ⟨hl0, hlb⟩ := mem_freqs.1 hl
    have hkb' : |k| ≤ 36 * (R : ℤ) ^ 2 := by exact_mod_cast hkb
    have hlb' : |l| ≤ 36 * (R : ℤ) ^ 2 := by exact_mod_cast hlb
    have h1 := hT (k * N) (l * M) 1 le_rfl (freq_bound hD1 hN0 hN hf (hcast k hkb'))
      (freq_bound hD1 hM0 hM hf (hcast l hlb'))
    have e1 : (fun p : ℕ => eC ((k : ℝ) * N / p + (l : ℝ) * M / (p : ℝ) ^ 1)) =
        fun p : ℕ => eC ((k : ℝ) * (N / p) + (l : ℝ) * (M / (p : ℝ) ^ 1)) := by
      funext p; simp [mul_div_assoc]
    have e2 : (fun t : ℝ => eC ((k : ℝ) * N / t + (l : ℝ) * M / t ^ 1)) =
        fun t : ℝ => eC (((k : ℝ) * N + l * M) / t) := by
      funext t; simp [add_div]
    rw [e1, e2] at h1
    rw [norm_mul]
    calc ‖(covCoeff k l : ℂ)‖ * _ ≤ 1 * (1 / L ^ (99 : ℝ)) :=
          mul_le_mul (abs_coeff_le hk0 hl0) h1 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hsum : ‖∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
      (covCoeff k l : ℂ) * (avgC (primeWindow P)
          (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ 1))) -
        Iavg P (fun t => eC (((k : ℝ) * N + l * M) / t)))‖ ≤
      (2 * (36 * (R : ℝ) ^ 2)) ^ 2 * (1 / L ^ (99 : ℝ)) := by
    calc _ ≤ ∑ k ∈ freqs (36 * R ^ 2), ‖∑ l ∈ freqs (36 * R ^ 2),
          (covCoeff k l : ℂ) * (avgC (primeWindow P)
            (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ 1))) -
          Iavg P (fun t => eC (((k : ℝ) * N + l * M) / t)))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2), (1 / L ^ (99 : ℝ)) :=
          Finset.sum_le_sum fun k hk =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => hterm k hk l hl)
      _ = (2 * (36 * (R : ℝ) ^ 2)) ^ 2 * (1 / L ^ (99 : ℝ)) := by
          simp only [Finset.sum_const, card_freqs, nsmul_eq_mul]
          push_cast; ring
  have hsplit : (cj P 1 N M : ℂ) + ∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
        (covCoeff k l : ℂ) * Iavg P (fun t => eC (((k : ℝ) * N + l * M) / t)) =
      ((cj P 1 N M : ℂ) + ∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
        ((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) *
          avgC (primeWindow P) (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ 1)))) -
      ∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
        (covCoeff k l : ℂ) * (avgC (primeWindow P)
          (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ 1))) -
        Iavg P (fun t => eC (((k : ℝ) * N + l * M) / t))) := by
    simp only [covCoeff, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  linarith

theorem sum_Iavg_eval {P : ℝ} (hP0 : 0 < P) (hL : 100 ≤ Real.log P) (N0 : ℕ) {N M : ℝ}
    (H : ∀ k l : ℤ, |k| ≤ N0 → |l| ≤ N0 →
      |(k : ℝ) * N + l * M| ≤ P / Real.log P ^ (1000 : ℝ) ∨
        P * Real.log P ^ (1000 : ℝ) ≤ |(k : ℝ) * N + l * M|) :
    ‖∑ k ∈ freqs N0, ∑ l ∈ freqs N0,
        (covCoeff k l : ℂ) * Iavg P (fun t => eC (((k : ℝ) * N + l * M) / t)) -
      ∑ kl ∈ (freqs N0 ×ˢ freqs N0).filter
        (fun kl : ℤ × ℤ => |(kl.1 : ℝ) * N + kl.2 * M| ≤ P / Real.log P ^ (1000 : ℝ)),
        (covCoeff kl.1 kl.2 : ℂ)‖ ≤
      (2 * (N0 : ℝ)) ^ 2 * (7 / Real.log P ^ (1000 : ℝ) + 16 / Real.log P ^ (900 : ℝ)) := by
  set L := Real.log P with hLdef
  have hL4 : (4 : ℝ) ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  rw [Finset.sum_filter, ← Finset.sum_product' (f := fun k l =>
      (covCoeff k l : ℂ) * Iavg P (fun t => eC (((k : ℝ) * N + l * M) / t))),
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hpair : ∀ x ∈ freqs N0 ×ˢ freqs N0,
      ‖(covCoeff x.1 x.2 : ℂ) * Iavg P (fun t => eC (((x.1 : ℝ) * N + x.2 * M) / t)) -
        (if |(x.1 : ℝ) * N + x.2 * M| ≤ P / L ^ (1000 : ℝ) then (covCoeff x.1 x.2 : ℂ)
          else 0)‖ ≤ 7 / L ^ (1000 : ℝ) + 16 / L ^ (900 : ℝ) := by
    intro x hx
    obtain ⟨hk, hl⟩ := Finset.mem_product.1 hx
    obtain ⟨hk0, hkb⟩ := mem_freqs.1 hk
    obtain ⟨hl0, hlb⟩ := mem_freqs.1 hl
    have hc := abs_coeff_le hk0 hl0
    have hc' : ‖(covCoeff x.1 x.2 : ℂ)‖ ≤ 1 := hc
    have h900 : 0 ≤ 16 / L ^ (900 : ℝ) := by positivity
    have h1000 : 0 ≤ 7 / L ^ (1000 : ℝ) := by positivity
    split_ifs with hs
    · have h1 := norm_Iavg_sub_one_le hP0 hL4 ((x.1 : ℝ) * N + x.2 * M)
      have h2 : 7 * |(x.1 : ℝ) * N + x.2 * M| / P ≤ 7 / L ^ (1000 : ℝ) := by
        rw [div_le_div_iff₀ hP0 (by positivity)]
        calc 7 * |(x.1 : ℝ) * N + x.2 * M| * L ^ (1000 : ℝ) ≤
            7 * (P / L ^ (1000 : ℝ)) * L ^ (1000 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num))
                (by positivity)
          _ = 7 * P := by field_simp
      calc _ = ‖(covCoeff x.1 x.2 : ℂ) *
            (Iavg P (fun t => eC (((x.1 : ℝ) * N + x.2 * M) / t)) - 1)‖ := by
            congr 1; ring
        _ ≤ 1 * (7 / L ^ (1000 : ℝ)) := by
            rw [norm_mul]
            exact mul_le_mul hc' (h1.trans h2) (norm_nonneg _) zero_le_one
        _ ≤ _ := by linarith
    · have hbig : P * L ^ (1000 : ℝ) ≤ |(x.1 : ℝ) * N + x.2 * M| := by
        rcases H x.1 x.2 hkb hlb with h | h
        · exact absurd h hs
        · exact h
      have h1 := norm_Iavg_pow_le hP0 hL4 (j := 1) le_rfl (by
        rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by norm_num))
        (M := (x.1 : ℝ) * N + x.2 * M) (by rwa [pow_one])
      have h2 : Iavg P (fun t => eC (((x.1 : ℝ) * N + x.2 * M) / t ^ 1)) =
          Iavg P (fun t => eC (((x.1 : ℝ) * N + x.2 * M) / t)) := by simp
      rw [h2] at h1
      calc _ = ‖(covCoeff x.1 x.2 : ℂ) * Iavg P (fun t => eC (((x.1 : ℝ) * N + x.2 * M) / t))‖ := by
            congr 1; ring
        _ ≤ 1 * (16 / L ^ (900 : ℝ)) := by
            rw [norm_mul]
            exact mul_le_mul hc' h1 (norm_nonneg _) zero_le_one
        _ ≤ _ := by linarith
  refine (Finset.sum_le_sum hpair).trans ?_
  rw [Finset.sum_const, Finset.card_product, card_freqs, nsmul_eq_mul]
  push_cast
  nlinarith

noncomputable def errOne (L : ℝ) (R : ℕ) : ℝ :=
  300 / R + 400 * (17 / L ^ (99 : ℝ)) +
        ((72 * (R : ℝ) ^ 2 + 24) * (17 / L ^ (99 : ℝ)) + 25 / R) / 2 +
        (2 * (36 * (R : ℝ) ^ 2)) ^ 2 * (1 / L ^ (99 : ℝ)) +
      (2 * (36 * R ^ 2 : ℕ)) ^ 2 * (7 / L ^ (1000 : ℝ) + 16 / L ^ (900 : ℝ))

theorem cj_one_Q {P η : ℝ} (hT : TransferOK P η) (hW : (primeWindow P).Nonempty)
    (hP0 : 0 < P) (hL : 100 ≤ Real.log P) (R : ℕ) (hR1 : 1 ≤ R)
    (hf : Real.log (36 * (R : ℝ) ^ 2) + Real.log P ^ (3 / 2 - 2 * η) ≤
      Real.log P ^ (3 / 2 - η))
    {N M : ℝ} (hN0 : 0 ≤ N) (hM0 : 0 ≤ M)
    (hN : N ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)))
    (hM : M ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)))
    (hNL : P * Real.log P ^ (1000 : ℝ) ≤ N) (hML : P * Real.log P ^ (1000 : ℝ) ≤ M)
    (H : ∀ k l : ℤ, |k| ≤ ((36 * R ^ 2 : ℕ) : ℤ) → |l| ≤ ((36 * R ^ 2 : ℕ) : ℤ) →
      |(k : ℝ) * N + l * M| ≤ P / Real.log P ^ (1000 : ℝ) ∨
        P * Real.log P ^ (1000 : ℝ) ≤ |(k : ℝ) * N + l * M|) :
    |cj P 1 N M + ∑ kl ∈ (freqs (36 * R ^ 2) ×ˢ freqs (36 * R ^ 2)).filter
        (fun kl : ℤ × ℤ => |(kl.1 : ℝ) * N + kl.2 * M| ≤ P / Real.log P ^ (1000 : ℝ)),
        covCoeff kl.1 kl.2| ≤ errOne (Real.log P) R := by
  have h1 := cj_one_approx hT hW hP0 hL R hR1 hf hN0 hM0 hN hM hNL hML
  have h2 := sum_Iavg_eval hP0 hL (36 * R ^ 2) (N := N) (M := M) H
  rw [← Real.norm_eq_abs]
  have : ((cj P 1 N M + ∑ kl ∈ (freqs (36 * R ^ 2) ×ˢ freqs (36 * R ^ 2)).filter
        (fun kl : ℤ × ℤ => |(kl.1 : ℝ) * N + kl.2 * M| ≤ P / Real.log P ^ (1000 : ℝ)),
        covCoeff kl.1 kl.2 : ℝ) : ℂ) =
      ((cj P 1 N M : ℂ) + ∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
        (covCoeff k l : ℂ) * Iavg P (fun t => eC (((k : ℝ) * N + l * M) / t))) -
      (∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
        (covCoeff k l : ℂ) * Iavg P (fun t => eC (((k : ℝ) * N + l * M) / t)) -
      ∑ kl ∈ (freqs (36 * R ^ 2) ×ˢ freqs (36 * R ^ 2)).filter
        (fun kl : ℤ × ℤ => |(kl.1 : ℝ) * N + kl.2 * M| ≤ P / Real.log P ^ (1000 : ℝ)),
        (covCoeff kl.1 kl.2 : ℂ)) := by
    push_cast; ring
  rw [← Complex.norm_real, this]
  refine (norm_sub_le _ _).trans ?_
  unfold errOne
  push_cast at h2 ⊢
  linarith

theorem errOne_le {L : ℝ} (hL : 1 ≤ L) {R : ℕ} (hR : 1 ≤ R) :
    errOne L R ≤ 313 / R + (6800 + (72 * (R : ℝ) ^ 2 + 24) * 17 / 2 +
      24 * (72 * (R : ℝ) ^ 2) ^ 2) / L := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hL0 : 0 < L := by linarith
  have h99 : 1 / L ^ (99 : ℝ) ≤ 1 / L := by
    have := one_div_rpow_le hL (show (1 : ℝ) ≤ 99 by norm_num)
    rwa [Real.rpow_one] at this
  have h1000 : 1 / L ^ (1000 : ℝ) ≤ 1 / L := by
    have := one_div_rpow_le hL (show (1 : ℝ) ≤ 1000 by norm_num)
    rwa [Real.rpow_one] at this
  have h900 : 1 / L ^ (900 : ℝ) ≤ 1 / L := by
    have := one_div_rpow_le hL (show (1 : ℝ) ≤ 900 by norm_num)
    rwa [Real.rpow_one] at this
  unfold errOne
  push_cast
  have e1 : ∀ a : ℝ, a / L ^ (99 : ℝ) = a * (1 / L ^ (99 : ℝ)) := fun a => by ring
  have e2 : ∀ a : ℝ, a / L ^ (1000 : ℝ) = a * (1 / L ^ (1000 : ℝ)) := fun a => by ring
  have e3 : ∀ a : ℝ, a / L ^ (900 : ℝ) = a * (1 / L ^ (900 : ℝ)) := fun a => by ring
  rw [e1 17, e2 7, e3 16]
  have hA : 0 ≤ 72 * (R : ℝ) ^ 2 + 24 := by positivity
  have hB : 0 ≤ (2 * (36 * (R : ℝ) ^ 2)) ^ 2 := by positivity
  have c1 := mul_le_mul_of_nonneg_left h99 (show (0 : ℝ) ≤ 17 by norm_num)
  have c2 := mul_le_mul_of_nonneg_left h99 hB
  have c3 := mul_le_mul_of_nonneg_left h1000 (show (0 : ℝ) ≤ 7 by norm_num)
  have c4 := mul_le_mul_of_nonneg_left h900 (show (0 : ℝ) ≤ 16 by norm_num)
  have c5 := mul_le_mul_of_nonneg_left (add_le_add c3 c4) hB
  have c6 := mul_le_mul_of_nonneg_left c1 hA
  have c7 := mul_le_mul_of_nonneg_left c1 (show (0 : ℝ) ≤ 400 by norm_num)
  have e4 : 300 / (R : ℝ) + 25 / R / 2 ≤ 313 / R := by
    rw [show (300 : ℝ) / R + 25 / R / 2 = (625 / 2) / R by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hRpos.le
  have e5 : (2 * (36 * (R : ℝ) ^ 2)) ^ 2 = (72 * (R : ℝ) ^ 2) ^ 2 := by ring
  rw [e5] at c2 c5 hB ⊢
  have key : (400 * (17 * (1 / L ^ (99 : ℝ))) +
      ((72 * (R : ℝ) ^ 2 + 24) * (17 * (1 / L ^ (99 : ℝ))) + 25 / R) / 2 +
        (72 * (R : ℝ) ^ 2) ^ 2 * (1 / L ^ (99 : ℝ)) +
      (72 * (R : ℝ) ^ 2) ^ 2 * (7 * (1 / L ^ (1000 : ℝ)) + 16 * (1 / L ^ (900 : ℝ)))) ≤
      25 / R / 2 + (6800 + (72 * (R : ℝ) ^ 2 + 24) * 17 / 2 +
        24 * (72 * (R : ℝ) ^ 2) ^ 2) / L := by
    have : (6800 + (72 * (R : ℝ) ^ 2 + 24) * 17 / 2 + 24 * (72 * (R : ℝ) ^ 2) ^ 2) / L =
        (6800 + (72 * (R : ℝ) ^ 2 + 24) * 17 / 2 + 24 * (72 * (R : ℝ) ^ 2) ^ 2) * (1 / L) := by
      ring
    rw [this]
    nlinarith [c2, c5, c6, c7]
  have hfinal : 300 / (R : ℝ) + 25 / R / 2 ≤ 313 / R := e4
  linarith

theorem cj_one_core {P η : ℝ} (hT : TransferOK P η) (hW : (primeWindow P).Nonempty)
    (hP0 : 0 < P) (hL : 100 ≤ Real.log P) (R : ℕ) (hR : 10 ^ 7 ≤ R)
    (hbasel : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      |(∑ κ ∈ (Finset.Icc (-((36 * R ^ 2 : ℕ) : ℤ)) ((36 * R ^ 2 : ℕ) : ℤ)).filter
        (fun κ : ℤ => κ ≠ 0 ∧ |κ| * (a : ℤ) ≤ ((36 * R ^ 2 : ℕ) : ℤ) ∧
          |κ| * (b : ℤ) ≤ ((36 * R ^ 2 : ℕ) : ℤ)),
        1 / (4 * π ^ 2 * (κ : ℝ) ^ 2 * a * b)) - 1 / (12 * (a : ℝ) * b)| ≤ 1 / 40000)
    (hCL : (6800 + (72 * (R : ℝ) ^ 2 + 24) * 17 / 2 + 24 * (72 * (R : ℝ) ^ 2) ^ 2) ≤
      Real.log P * (1 / 40000))
    (hf : Real.log (36 * (R : ℝ) ^ 2) + Real.log P ^ (3 / 2 - 2 * η) ≤
      Real.log P ^ (3 / 2 - η))
    (hBN : ((36 * R ^ 2 : ℕ) : ℝ) ≤ Real.log P ^ (1 / 100 : ℝ))
    (hBe : 2 * Real.log P ^ (1 / 100 : ℝ) * (P / Real.log P ^ (1000 : ℝ)) <
      P * Real.log P ^ (1000 : ℝ))
    {N M : ℝ} (hN0 : 0 ≤ N) (hM0 : 0 ≤ M)
    (hN : N ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)))
    (hM : M ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)))
    (H : ∀ k l : ℤ, |k| ≤ ((36 * R ^ 2 : ℕ) : ℤ) → |l| ≤ ((36 * R ^ 2 : ℕ) : ℤ) →
      |(k : ℝ) * N + l * M| ≤ P / Real.log P ^ (1000 : ℝ) ∨
        P * Real.log P ^ (1000 : ℝ) ≤ |(k : ℝ) * N + l * M|) :
    ((N ≤ P / Real.log P ^ (1000 : ℝ) ∨ M ≤ P / Real.log P ^ (1000 : ℝ)) →
        |cj P 1 N M| ≤ 1 / 10000) ∧
    (P / Real.log P ^ (1000 : ℝ) < N → P / Real.log P ^ (1000 : ℝ) < M →
      ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a : ℝ) ≤ Real.log P ^ (1 / 100 : ℝ) →
        (b : ℝ) ≤ Real.log P ^ (1 / 100 : ℝ) → Nat.Coprime a b →
        |(a : ℝ) * N - b * M| ≤ P / Real.log P ^ (1000 : ℝ) →
        |cj P 1 N M - 1 / (12 * (a : ℝ) * b)| ≤ 1 / 10000) ∧
    (P / Real.log P ^ (1000 : ℝ) < N → P / Real.log P ^ (1000 : ℝ) < M →
      (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a : ℝ) ≤ Real.log P ^ (1 / 100 : ℝ) →
        (b : ℝ) ≤ Real.log P ^ (1 / 100 : ℝ) → Nat.Coprime a b →
        P / Real.log P ^ (1000 : ℝ) < |(a : ℝ) * N - b * M|) →
      |cj P 1 N M| ≤ 1 / 10000) := by
  set L := Real.log P with hLdef
  have hL4 : (4 : ℝ) ≤ L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hLp : 1 < L ^ (1000 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  have he : 0 < P / L ^ (1000 : ℝ) := by positivity
  have heΛ : P / L ^ (1000 : ℝ) < P * L ^ (1000 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hP0 (show (0 : ℝ) < L ^ (1000 : ℝ) - 1 by linarith)]
  have hR1 : 1 ≤ R := by
    have : (1 : ℕ) ≤ 10 ^ 7 := by norm_num
    omega
  have hRr : (10 : ℝ) ^ 7 ≤ R := by exact_mod_cast hR
  have herr : errOne L R ≤ 1 / 10000 - 1 / 40000 := by
    have h1 := errOne_le (L := L) hL1 hR1
    have h2 : 313 / (R : ℝ) ≤ 313 / 10 ^ 7 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hRr
    have h3 : (6800 + (72 * (R : ℝ) ^ 2 + 24) * 17 / 2 + 24 * (72 * (R : ℝ) ^ 2) ^ 2) / L ≤
        1 / 40000 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    norm_num at h2 ⊢
    linarith

  have key : ∀ (hNL : P * L ^ (1000 : ℝ) ≤ N) (hML : P * L ^ (1000 : ℝ) ≤ M),
      |cj P 1 N M + ∑ kl ∈ (freqs (36 * R ^ 2) ×ˢ freqs (36 * R ^ 2)).filter
        (fun kl : ℤ × ℤ => |(kl.1 : ℝ) * N + kl.2 * M| ≤ P / L ^ (1000 : ℝ)),
        covCoeff kl.1 kl.2| ≤ 1 / 10000 - 1 / 40000 := fun hNL hML =>
    (cj_one_Q hT hW hP0 hL R hR1 hf hN0 hM0 hN hM hNL hML H).trans herr
  have hN01 : (1 : ℤ) ≤ ((36 * R ^ 2 : ℕ) : ℤ) := by
    exact_mod_cast (by nlinarith [hR1] : 1 ≤ 36 * R ^ 2)
  have hNΛ : P / L ^ (1000 : ℝ) < N → P * L ^ (1000 : ℝ) ≤ N := fun h => by
    have := H 1 0 (by simpa using hN01) (by simp)
    simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero, abs_of_nonneg hN0] at this
    rcases this with h' | h'
    · exact absurd h' (not_le.2 h)
    · exact h'
  have hMΛ : P / L ^ (1000 : ℝ) < M → P * L ^ (1000 : ℝ) ≤ M := fun h => by
    have := H 0 1 (by simp) (by simpa using hN01)
    simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, zero_add, abs_of_nonneg hM0] at this
    rcases this with h' | h'
    · exact absurd h' (not_le.2 h)
    · exact h'
  have hL1000 : (10000 : ℝ) ≤ L ^ (1000 : ℝ) := by
    calc (10000 : ℝ) ≤ 100 ^ (2 : ℝ) := by norm_num
      _ ≤ L ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hL (by norm_num)
      _ ≤ L ^ (1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hsmall : 1 / L ^ (1000 : ℝ) ≤ 1 / 10000 :=
    one_div_le_one_div_of_le (by norm_num) hL1000
  refine ⟨?_, ?_, ?_⟩
  · rintro (hs | hs)
    · exact (cj_small_left hW hP0 hL4 1 hN0 hs M).trans hsmall
    · exact (cj_small_right hW hP0 hL4 1 N hM0 (by rwa [pow_one])).trans hsmall
  · intro heN heM a b ha hb haB hbB hab hm
    have hq := qset_sum_eq (e := P / L ^ (1000 : ℝ)) (Λ := P * L ^ (1000 : ℝ))
      (B := L ^ (1 / 100 : ℝ)) (N0 := 36 * R ^ 2) he heΛ hBN hBe (hNΛ heN) (hMΛ heM) ha hb haB
      hbB hab hm H (fun kl => (covCoeff kl.1 kl.2 : ℂ))
    have hqR : ∑ kl ∈ (freqs (36 * R ^ 2) ×ˢ freqs (36 * R ^ 2)).filter
        (fun kl : ℤ × ℤ => |(kl.1 : ℝ) * N + kl.2 * M| ≤ P / L ^ (1000 : ℝ)),
        covCoeff kl.1 kl.2 = ∑ κ ∈ (Finset.Icc (-((36 * R ^ 2 : ℕ) : ℤ))
            ((36 * R ^ 2 : ℕ) : ℤ)).filter
          (fun κ : ℤ => κ ≠ 0 ∧ |κ| * (a : ℤ) ≤ ((36 * R ^ 2 : ℕ) : ℤ) ∧
            |κ| * (b : ℤ) ≤ ((36 * R ^ 2 : ℕ) : ℤ)),
          covCoeff (κ * a) (-(κ * b)) := by
      apply Complex.ofReal_injective
      simpa [Complex.ofReal_sum] using hq
    have hKeq : ∑ κ ∈ (Finset.Icc (-((36 * R ^ 2 : ℕ) : ℤ)) ((36 * R ^ 2 : ℕ) : ℤ)).filter
          (fun κ : ℤ => κ ≠ 0 ∧ |κ| * (a : ℤ) ≤ ((36 * R ^ 2 : ℕ) : ℤ) ∧
            |κ| * (b : ℤ) ≤ ((36 * R ^ 2 : ℕ) : ℤ)),
          covCoeff (κ * a) (-(κ * b)) = -(∑ κ ∈ (Finset.Icc (-((36 * R ^ 2 : ℕ) : ℤ))
            ((36 * R ^ 2 : ℕ) : ℤ)).filter
          (fun κ : ℤ => κ ≠ 0 ∧ |κ| * (a : ℤ) ≤ ((36 * R ^ 2 : ℕ) : ℤ) ∧
            |κ| * (b : ℤ) ≤ ((36 * R ^ 2 : ℕ) : ℤ)),
          1 / (4 * π ^ 2 * (κ : ℝ) ^ 2 * a * b)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun κ _ => ?_
      unfold covCoeff
      push_cast
      rw [show 4 * π ^ 2 * ((κ : ℝ) * a) * (-((κ : ℝ) * b)) =
        -(4 * π ^ 2 * (κ : ℝ) ^ 2 * a * b) by ring, one_div, one_div, inv_neg]
    have h1 := key (hNΛ heN) (hMΛ heM)
    have h2 := hbasel a b ha hb
    rw [hqR, hKeq] at h1
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · intro heN heM hno
    have hE := qset_eq_empty (e := P / L ^ (1000 : ℝ)) (Λ := P * L ^ (1000 : ℝ))
      (B := L ^ (1 / 100 : ℝ)) (N0 := 36 * R ^ 2) he heΛ hBN hBe (hNΛ heN) (hMΛ heM) hno
    have h1 := key (hNΛ heN) (hMΛ heM)
    rw [hE, Finset.sum_empty, add_zero] at h1
    linarith

end Singmaster

end

section

namespace Singmaster

open scoped Real

theorem add_rpow_le_rpow_of_le {L η : ℝ} (hη1 : η ≤ 1 / 4) (hL1 : 1 ≤ L) (hLη : 2 ≤ L ^ η) {x : ℝ}
    (hx : x ≤ L) : x + L ^ (3 / 2 - 2 * η) ≤ L ^ (3 / 2 - η) := by
  have h0 : 0 < L := by linarith
  have h1 : L ^ (3 / 2 - η) = L ^ (3 / 2 - 2 * η) * L ^ η := by
    rw [← Real.rpow_add h0]; ring_nf
  have h2 : L ≤ L ^ (3 / 2 - 2 * η) := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ (3 / 2 - 2 * η) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have h3 : 0 < L ^ (3 / 2 - 2 * η) := Real.rpow_pos_of_pos h0 _
  rw [h1]
  nlinarith

theorem two_le_rpow_of_ge {L η : ℝ} (hη : 0 < η) (hL : (2 : ℝ) ^ (1 / η) ≤ L) :
    2 ≤ L ^ η := by
  have h : ((2 : ℝ) ^ (1 / η)) ^ η ≤ L ^ η := Real.rpow_le_rpow (by positivity) hL hη.le
  rwa [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hη.ne', Real.rpow_one] at h

theorem log_ceil_le {L : ℝ} (hL : 1000 ≤ L) :
    Real.log (36 * (⌈L ^ 2⌉₊ : ℝ) ^ 2) ≤ L := by
  have hL0 : 0 < L := by linarith
  have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ (by linarith)
  have hRle : (⌈L ^ 2⌉₊ : ℝ) ≤ 2 * L ^ 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ L ^ 2 by positivity)
    linarith
  have hRpos : (0 : ℝ) < ⌈L ^ 2⌉₊ := by
    have : L ^ 2 ≤ (⌈L ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    linarith
  have h1 : 36 * (⌈L ^ 2⌉₊ : ℝ) ^ 2 ≤ 144 * L ^ 4 := by
    have : (⌈L ^ 2⌉₊ : ℝ) ^ 2 ≤ (2 * L ^ 2) ^ 2 := pow_le_pow_left₀ hRpos.le hRle 2
    nlinarith
  have h2 : Real.log (36 * (⌈L ^ 2⌉₊ : ℝ) ^ 2) ≤ Real.log (144 * L ^ 4) :=
    Real.log_le_log (by positivity) h1
  have h8 : Real.log (144 * L ^ 4) = Real.log 144 + 4 * Real.log L := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have h3 : Real.log 144 ≤ 143 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 144 by norm_num)
    linarith
  have h4 : Real.log L ≤ 2 * Real.sqrt L := by
    have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
    have : Real.log L = 2 * Real.log (Real.sqrt L) := by
      rw [← Real.log_rpow hs]
      rw [show Real.sqrt L ^ (2 : ℝ) = L by rw [Real.rpow_two, Real.sq_sqrt hL0.le]]
    have h5 := Real.log_le_sub_one_of_pos hs
    linarith
  have h5 : 16 ≤ Real.sqrt L := by
    rw [show (16 : ℝ) = Real.sqrt (16 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h6 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
  have h7 : 8 * Real.sqrt L ≤ L / 2 := by nlinarith
  linarith

theorem le_log_of_ge {P x : ℝ} (hP0 : 0 < P) (h : Real.exp x ≤ P) : x ≤ Real.log P :=
  (Real.le_log_iff_exp_le hP0).2 h

theorem two_rpow_mul_div_lt_mul_rpow {P : ℝ} (hP0 : 0 < P) {L : ℝ} (hL : 100 ≤ L) :
    2 * L ^ (1 / 100 : ℝ) * (P / L ^ (1000 : ℝ)) < P * L ^ (1000 : ℝ) := by
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hb : 100 ≤ L ^ (1000 : ℝ) := by
    calc (100 : ℝ) ≤ L := hL
      _ = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ (1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have ha : L ^ (1 / 100 : ℝ) ≤ L ^ (1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have ha0 : 0 < L ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hb0 : 0 < L ^ (1000 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  rw [mul_div_assoc', div_lt_iff₀ hb0]
  have : 2 * L ^ (1 / 100 : ℝ) < L ^ (1000 : ℝ) * L ^ (1000 : ℝ) := by nlinarith
  nlinarith

theorem prop32_two (hE : PrimeEquidistribution) {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 4) :
    ∃ P₁ : ℝ, ∀ P : ℝ, P₁ ≤ P → 0 < P ∧ 100 ≤ Real.log P ∧ (primeWindow P).Nonempty ∧
      ∀ (j : ℕ) (N M : ℝ), 2 ≤ j → (j : ℝ) ≤ Real.log P ^ (99 : ℝ) → 0 ≤ N → 0 ≤ M →
        N ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)) →
        M ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)) →
        (N ≤ P / Real.log P ^ (1000 : ℝ) ∨ P * Real.log P ^ (1000 : ℝ) ≤ N) →
        (M ≤ P ^ j / Real.log P ^ (1000 : ℝ) ∨ P ^ j * Real.log P ^ (1000 : ℝ) ≤ M) →
        |cj P j N M| ≤ 400 / Real.log P ^ 2 := by
  obtain ⟨P₀, hP₀e, hP₀⟩ := transfer hE h0 (by linarith)
  refine ⟨max P₀ (Real.exp (max 1000 ((2 : ℝ) ^ (1 / η)))), fun P hP => ?_⟩
  have hPP₀ : P₀ ≤ P := (le_max_left _ _).trans hP
  have hPe : Real.exp (max 1000 ((2 : ℝ) ^ (1 / η))) ≤ P := (le_max_right _ _).trans hP
  have hP0 : 0 < P := lt_of_lt_of_le (Real.exp_pos _) hPe
  have hLm : max 1000 ((2 : ℝ) ^ (1 / η)) ≤ Real.log P := le_log_of_ge hP0 hPe
  have hL1000 : 1000 ≤ Real.log P := (le_max_left _ _).trans hLm
  have hLη : (2 : ℝ) ^ (1 / η) ≤ Real.log P := (le_max_right _ _).trans hLm
  obtain ⟨hW, hT⟩ := hP₀ P hPP₀
  refine ⟨hP0, by linarith, hW, fun j N M hj hjL hN0 hM0 hN hM hNd hMd => ?_⟩
  exact cj_two_le hT hW hP0 (by linarith)
    (add_rpow_le_rpow_of_le h1 (by linarith) (two_le_rpow_of_ge h0 hLη) (log_ceil_le hL1000))
    hj hjL hN0 hM0 hN hM hNd hMd

theorem prop32_one (hE : PrimeEquidistribution) {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 4) :
    ∃ N0 : ℕ, 4 ≤ N0 ∧ ∃ P₁ : ℝ, ∀ P : ℝ, P₁ ≤ P → 0 < P ∧ 100 ≤ Real.log P ∧
      2 * (N0 : ℝ) ≤ Real.log P ^ (1 / 100 : ℝ) ∧ (primeWindow P).Nonempty ∧
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M →
        N ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)) →
        M ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)) →
        (∀ k l : ℤ, |k| ≤ (N0 : ℤ) → |l| ≤ (N0 : ℤ) →
          |(k : ℝ) * N + l * M| ≤ P / Real.log P ^ (1000 : ℝ) ∨
            P * Real.log P ^ (1000 : ℝ) ≤ |(k : ℝ) * N + l * M|) →
        ((N ≤ P / Real.log P ^ (1000 : ℝ) ∨ M ≤ P / Real.log P ^ (1000 : ℝ)) →
            |cj P 1 N M| ≤ 1 / 10000) ∧
        (P / Real.log P ^ (1000 : ℝ) < N → P / Real.log P ^ (1000 : ℝ) < M →
          ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a : ℝ) ≤ Real.log P ^ (1 / 100 : ℝ) →
            (b : ℝ) ≤ Real.log P ^ (1 / 100 : ℝ) → Nat.Coprime a b →
            |(a : ℝ) * N - b * M| ≤ P / Real.log P ^ (1000 : ℝ) →
            |cj P 1 N M - 1 / (12 * (a : ℝ) * b)| ≤ 1 / 10000) ∧
        (P / Real.log P ^ (1000 : ℝ) < N → P / Real.log P ^ (1000 : ℝ) < M →
          (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a : ℝ) ≤ Real.log P ^ (1 / 100 : ℝ) →
            (b : ℝ) ≤ Real.log P ^ (1 / 100 : ℝ) → Nat.Coprime a b →
            P / Real.log P ^ (1000 : ℝ) < |(a : ℝ) * N - b * M|) →
          |cj P 1 N M| ≤ 1 / 10000) := by
  obtain ⟨P₀, hP₀e, hP₀⟩ := transfer hE h0 (by linarith)
  obtain ⟨N₁, hN₁⟩ := basel_main (1 / 40000) (by norm_num)
  set R : ℕ := 10 ^ 7 + N₁ with hRdef
  have hR : 10 ^ 7 ≤ R := Nat.le_add_right _ _
  have hR1 : 1 ≤ R := by omega
  have hN0le : N₁ ≤ 36 * R ^ 2 := by
    have : R ≤ 36 * R ^ 2 := by nlinarith
    omega
  have hN01 : 4 ≤ 36 * R ^ 2 := by nlinarith
  set Cs : ℝ := 6800 + (72 * (R : ℝ) ^ 2 + 24) * 17 / 2 + 24 * (72 * (R : ℝ) ^ 2) ^ 2 with hCs
  refine ⟨36 * R ^ 2, hN01, max P₀ (Real.exp (max (max 1000 ((2 : ℝ) ^ (1 / η)))
    (max (Cs * 40000) (max (36 * (R : ℝ) ^ 2) ((2 * ((36 * R ^ 2 : ℕ) : ℝ)) ^ (100 : ℝ)))))),
    fun P hP => ?_⟩
  have hPP₀ : P₀ ≤ P := (le_max_left _ _).trans hP
  have hPe := (le_max_right _ _).trans hP
  have hP0 : 0 < P := lt_of_lt_of_le (Real.exp_pos _) hPe
  have hLm := le_log_of_ge hP0 hPe
  have hL1000 : 1000 ≤ Real.log P := (le_max_left _ _).trans ((le_max_left _ _).trans hLm)
  have hLη : (2 : ℝ) ^ (1 / η) ≤ Real.log P :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hLm)
  have hLC : Cs * 40000 ≤ Real.log P := (le_max_left _ _).trans ((le_max_right _ _).trans hLm)
  have hLR : 36 * (R : ℝ) ^ 2 ≤ Real.log P :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hLm)
  have hLB : (2 * ((36 * R ^ 2 : ℕ) : ℝ)) ^ (100 : ℝ) ≤ Real.log P :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hLm)
  have hL0 : 0 < Real.log P := by linarith
  have hBB : 2 * ((36 * R ^ 2 : ℕ) : ℝ) ≤ Real.log P ^ (1 / 100 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hLB (show (0 : ℝ) ≤ 1 / 100 by norm_num)
    rwa [← Real.rpow_mul (by positivity), show (100 : ℝ) * (1 / 100) = 1 by norm_num,
      Real.rpow_one] at h
  obtain ⟨hW, hT⟩ := hP₀ P hPP₀
  have hRpos : (0 : ℝ) < 36 * (R : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    positivity
  have hRlog : Real.log (36 * (R : ℝ) ^ 2) ≤ Real.log P := by
    have := Real.log_le_sub_one_of_pos hRpos
    linarith
  refine ⟨hP0, by linarith, hBB, hW, fun N M hN0 hM0 hN hM H => ?_⟩
  refine cj_one_core hT hW hP0 (by linarith) R hR
    (fun a b ha hb => hN₁ (36 * R ^ 2) hN0le a b ha hb) (by linarith)
    (add_rpow_le_rpow_of_le h1 (by linarith) (two_le_rpow_of_ge h0 hLη) hRlog)
    (by linarith) (two_rpow_mul_div_lt_mul_rpow hP0 (by linarith)) hN0 hM0 hN hM ?_
  intro k l hk hl
  exact H k l (by exact_mod_cast hk) (by exact_mod_cast hl)

end Singmaster

end

section

namespace Singmaster

open Finset

theorem fract_add_fract_sub_fract (a c : ℕ) {q : ℕ} (hq : 0 < q) :
    Int.fract ((a : ℝ) / q) + Int.fract ((c : ℝ) / q) - Int.fract (((a + c : ℕ) : ℝ) / q) =
      if q ≤ a % q + c % q then 1 else 0 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  simp only [Int.fract_div_natCast_eq_div_natCast_mod]
  have h := Nat.add_mod_add_ite a c q
  rw [← add_div, ← sub_div, div_eq_iff hq'.ne']
  split_ifs with hc
  · rw [ite_eq_left hc] at h
    have h' : (((a + c) % q : ℕ) : ℝ) + q = ((a % q : ℕ) : ℝ) + ((c % q : ℕ) : ℝ) := by
      exact_mod_cast h
    linarith
  · rw [ite_eq_right hc, add_zero] at h
    have h' : (((a + c) % q : ℕ) : ℝ) = ((a % q : ℕ) : ℝ) + ((c % q : ℕ) : ℝ) := by
      exact_mod_cast h
    linarith

theorem factorization_choose_eq_sum_fract {p n k b : ℕ} (hp : p.Prime) (hkn : k ≤ n)
    (hnb : Nat.log p n < b) :
    ((n.choose k).factorization p : ℝ) = ∑ j ∈ Ico 1 b,
      (Int.fract ((k : ℝ) / (p ^ j : ℕ)) + Int.fract (((n - k : ℕ) : ℝ) / (p ^ j : ℕ)) -
        Int.fract ((n : ℝ) / (p ^ j : ℕ))) := by
  rw [Nat.factorization_choose hp hkn hnb, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := fract_add_fract_sub_fract k (n - k) (pow_pos hp.pos j)
  rw [Nat.add_sub_cancel' hkn] at h
  rw [h]
  split_ifs <;> simp

theorem sum_fract_eq_of_choose_eq {p n k n' k' b : ℕ} (hp : p.Prime) (hkn : k ≤ n)
    (hkn' : k' ≤ n') (hnb : Nat.log p n < b) (hnb' : Nat.log p n' < b)
    (h : n.choose k = n'.choose k') :
    ∑ j ∈ Ico 1 b, (Int.fract ((k : ℝ) / (p ^ j : ℕ)) +
        Int.fract (((n - k : ℕ) : ℝ) / (p ^ j : ℕ)) - Int.fract ((n : ℝ) / (p ^ j : ℕ))) =
      ∑ j ∈ Ico 1 b, (Int.fract ((k' : ℝ) / (p ^ j : ℕ)) +
        Int.fract (((n' - k' : ℕ) : ℝ) / (p ^ j : ℕ)) - Int.fract ((n' : ℝ) / (p ^ j : ℕ))) := by
  rw [← factorization_choose_eq_sum_fract hp hkn hnb,
    ← factorization_choose_eq_sum_fract hp hkn' hnb', h]

end Singmaster

end

section

namespace Singmaster

open scoped Real
open Finset

theorem avgR_congr {W : Finset ℕ} {f g : ℕ → ℝ} (h : ∀ p ∈ W, f p = g p) :
    avgR W f = avgR W g := by
  unfold avgR
  rw [Finset.sum_congr rfl h]

theorem covW_congr_right {W : Finset ℕ} (f : ℕ → ℝ) {g g' : ℕ → ℝ} (h : ∀ p ∈ W, g p = g' p) :
    covW W f g = covW W f g' := by
  unfold covW
  rw [avgR_congr (g := fun p => f p * g' p) (fun p hp => by rw [h p hp]),
    avgR_congr (g := g') h]

theorem avgR_sum (W : Finset ℕ) (s : Finset ℕ) (g : ℕ → ℕ → ℝ) :
    avgR W (fun p => ∑ j ∈ s, g j p) = ∑ j ∈ s, avgR W (g j) := by
  unfold avgR
  rw [Finset.sum_comm, Finset.mul_sum]

theorem covW_sum_right (W : Finset ℕ) (f : ℕ → ℝ) (s : Finset ℕ) (g : ℕ → ℕ → ℝ) :
    covW W f (fun p => ∑ j ∈ s, g j p) = ∑ j ∈ s, covW W f (g j) := by
  unfold covW
  simp only [Finset.mul_sum]
  rw [avgR_sum, avgR_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]

theorem covW_add_sub_right (W : Finset ℕ) (f u v w : ℕ → ℝ) :
    covW W f (fun p => u p + v p - w p) = covW W f u + covW W f v - covW W f w := by
  unfold covW
  have e1 : (fun p => f p * (u p + v p - w p)) =
      fun p => (f p * u p + f p * v p) - f p * w p := by funext p; ring
  rw [e1, avgR_sub, avgR_add, show (fun p => u p + v p - w p) =
    fun p => (u p + v p) - w p from rfl, avgR_sub, avgR_add]
  ring

theorem cov_identity {P : ℝ} {n m n' m' : ℕ} (hmn : m ≤ n) (hmn' : m' ≤ n')
    (hc : n.choose m = n'.choose m') (J : ℕ)
    (hJ : ∀ p ∈ primeWindow P, Nat.log p n < J + 1 ∧ Nat.log p n' < J + 1) (N : ℝ) :
    ∑ j ∈ Ico 1 (J + 1), (cj P j N m + cj P j N ((n : ℝ) - m) - cj P j N n) =
      ∑ j ∈ Ico 1 (J + 1), (cj P j N m' + cj P j N ((n' : ℝ) - m') - cj P j N n') := by
  set W := primeWindow P
  set f : ℕ → ℝ := fun p => Int.fract (N / p)
  have key : ∀ (a b : ℕ) (hab : b ≤ a),
      ∑ j ∈ Ico 1 (J + 1), (cj P j N b + cj P j N ((a : ℝ) - b) - cj P j N a) =
      covW W f (fun p => ∑ j ∈ Ico 1 (J + 1), (Int.fract ((b : ℝ) / (p : ℝ) ^ j) +
        Int.fract (((a : ℝ) - b) / (p : ℝ) ^ j) - Int.fract ((a : ℝ) / (p : ℝ) ^ j))) := by
    intro a b hab
    rw [covW_sum_right W f (Ico 1 (J + 1)) (fun j p => Int.fract ((b : ℝ) / (p : ℝ) ^ j) +
        Int.fract (((a : ℝ) - b) / (p : ℝ) ^ j) - Int.fract ((a : ℝ) / (p : ℝ) ^ j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [covW_add_sub_right]
    rfl
  rw [key n m hmn, key n' m' hmn']
  refine covW_congr_right f fun p hp => ?_
  obtain ⟨-, hpp⟩ := mem_primeWindow hp
  obtain ⟨h1, h2⟩ := hJ p hp
  have h := sum_fract_eq_of_choose_eq hpp hmn hmn' h1 h2 hc
  simp only [Nat.cast_pow, Nat.cast_sub hmn, Nat.cast_sub hmn'] at h
  exact h

end Singmaster

end

section

namespace Singmaster

def Six (m m' n n' N : ℝ) : Prop :=
  N = m ∨ N = n - m ∨ N = n ∨ N = m' ∨ N = n' - m' ∨ N = n'

set_option maxHeartbeats 4000000 in

theorem distance_casework (m m' n n' e G Λ B δ : ℝ) (c : ℝ → ℝ → ℝ)
    (hm' : 0 ≤ m') (hmm' : m' < m) (hmn : 2 * m ≤ n) (hm'n' : 2 * m' ≤ n') (hnn' : n < n')
    (he : 0 < e) (heG : e < G) (hB : 8 ≤ B) (hΛ : 8 * B * e < Λ)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 10000)

    (hD : ∀ a a' b b' : ℤ, |(a : ℝ)| ≤ B → |(a' : ℝ)| ≤ B → |(b : ℝ)| ≤ B → |(b' : ℝ)| ≤ B →
      |(a : ℝ) * m + a' * m' + b * n + b' * n'| ≤ e ∨
        Λ ≤ |(a : ℝ) * m + a' * m' + b * n + b' * n'|)

    (hS : G ≤ m - m' ∨ (G ≤ m' ∧ G ≤ n' - n))

    (hcii : ∀ N M : ℝ, Six m m' n n' N → Six m m' n n' M → (N ≤ e ∨ M ≤ e) → |c N M| ≤ δ)

    (hciii : ∀ N M : ℝ, Six m m' n n' N → Six m m' n n' M → e < N → e < M →
      ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a : ℝ) ≤ B → (b : ℝ) ≤ B → Nat.Coprime a b →
        |(a : ℝ) * N - b * M| ≤ e → |c N M - 1 / (12 * a * b)| ≤ δ)

    (hciv : ∀ N M : ℝ, Six m m' n n' N → Six m m' n n' M → e < N → e < M →
      (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a : ℝ) ≤ B → (b : ℝ) ≤ B → Nat.Coprime a b →
        e < |(a : ℝ) * N - b * M|) → |c N M| ≤ δ)

    (hcid : ∀ N : ℝ, Six m m' n n' N →
      |(c N m + c N (n - m) - c N n) - (c N m' + c N (n' - m') - c N n')| ≤ δ) :
    False := by
  have hB0 : (0 : ℝ) < B := by linarith
  have hBe : (B + 1) * e < Λ := by
    have : 0 ≤ e * (7 * B - 1) := mul_nonneg he.le (by linarith)
    nlinarith

  have hcl : ∀ (a a' b b' : ℤ) (y : ℝ), |(a : ℝ)| ≤ B → |(a' : ℝ)| ≤ B → |(b : ℝ)| ≤ B →
      |(b' : ℝ)| ≤ B → y = a * m + a' * m' + b * n + b' * n' → |y| ≤ (B + 1) * e → |y| ≤ e := by
    intro a a' b b' y ha ha' hb hb' hy hye
    have h := hD a a' b b' ha ha' hb hb'
    rw [← hy] at h
    rcases h with h | h
    · exact h
    · exfalso; linarith
  have s1 : Six m m' n n' m := Or.inl rfl
  have s2 : Six m m' n n' (n - m) := Or.inr (Or.inl rfl)
  have s3 : Six m m' n n' n := Or.inr (Or.inr (Or.inl rfl))
  have s4 : Six m m' n n' m' := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have s5 : Six m m' n n' (n' - m') := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have s6 : Six m m' n n' n' := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

  have hL : ∀ N M : ℝ, Six m m' n n' N → Six m m' n n' M → -δ ≤ c N M := by
    intro N M hN hM
    by_cases h1 : N ≤ e ∨ M ≤ e
    · have := (abs_le.mp (hcii N M hN hM h1)).1
      linarith
    · push Not at h1
      by_cases h2 : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ (a : ℝ) ≤ B ∧ (b : ℝ) ≤ B ∧ Nat.Coprime a b ∧
          |(a : ℝ) * N - b * M| ≤ e
      · obtain ⟨a, b, ha, hb, haB, hbB, hab, h⟩ := h2
        have h3 := (abs_le.mp (hciii N M hN hM h1.1 h1.2 a b ha hb haB hbB hab h)).1
        have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
        have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
        have hpos : (0 : ℝ) < 1 / (12 * a * b) :=
          div_pos one_pos (mul_pos (mul_pos (by norm_num) ha') hb')
        linarith
      · push Not at h2
        have := (abs_le.mp (hciv N M hN hM h1.1 h1.2
          (fun a b ha hb haB hbB hab => h2 a b ha hb haB hbB hab))).1
        linarith

  have hU : ∀ N M r : ℝ, Six m m' n n' N → Six m m' n n' M → e < N → e < M → 0 ≤ r →
      (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a : ℝ) ≤ B → (b : ℝ) ≤ B → Nat.Coprime a b →
        |(a : ℝ) * N - b * M| ≤ e → 1 / (12 * (a : ℝ) * b) ≤ r) → c N M ≤ r + δ := by
    intro N M r hN hM hNe hMe hr hmatch
    by_cases h2 : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ (a : ℝ) ≤ B ∧ (b : ℝ) ≤ B ∧ Nat.Coprime a b ∧
        |(a : ℝ) * N - b * M| ≤ e
    · obtain ⟨a, b, ha, hb, haB, hbB, hab, h⟩ := h2
      have h3 := (abs_le.mp (hciii N M hN hM hNe hMe a b ha hb haB hbB hab h)).2
      have h4 := hmatch a b ha hb haB hbB hab h
      linarith
    · push Not at h2
      have := (abs_le.mp (hciv N M hN hM hNe hMe
        (fun a b ha hb haB hbB hab => h2 a b ha hb haB hbB hab))).2
      linarith
  have hinv : ∀ (a b : ℕ) (k : ℝ), 0 < k → k ≤ (a : ℝ) * b →
      1 / (12 * (a : ℝ) * b) ≤ 1 / (12 * k) := by
    intro a b k hk hkab
    apply one_div_le_one_div_of_le (by linarith)
    rw [mul_assoc]
    linarith
  have hU1 : ∀ N M : ℝ, Six m m' n n' N → Six m m' n n' M → e < N → e < M → e < |N - M| →
      c N M ≤ 1 / 24 + δ := by
    intro N M hN hM hNe hMe hNM
    apply hU N M _ hN hM hNe hMe (by norm_num)
    intro a b ha hb haB hbB hab h
    by_cases h2 : 2 ≤ a * b
    · have h2' : (2 : ℝ) ≤ (a : ℝ) * b := by exact_mod_cast h2
      have := hinv a b 2 (by norm_num) h2'
      have h24 : (12 : ℝ) * 2 = 24 := by norm_num
      rw [h24] at this
      exact this
    · exfalso
      have h1 : a * b = 1 := by
        have : 0 < a * b := Nat.mul_pos ha hb
        omega
      obtain ⟨rfl, rfl⟩ := mul_eq_one.mp h1
      norm_num at h
      linarith
  have hU2 : ∀ N M : ℝ, Six m m' n n' N → Six m m' n n' M → e < N → e < M → e < |N - M| →
      e < |2 * N - M| → e < |N - 2 * M| → c N M ≤ 1 / 36 + δ := by
    intro N M hN hM hNe hMe hNM h2NM hN2M
    apply hU N M _ hN hM hNe hMe (by norm_num)
    intro a b ha hb haB hbB hab h
    by_cases h2 : 3 ≤ a * b
    · have h2' : (3 : ℝ) ≤ (a : ℝ) * b := by exact_mod_cast h2
      have := hinv a b 3 (by norm_num) h2'
      have h24 : (12 : ℝ) * 3 = 36 := by norm_num
      rw [h24] at this
      exact this
    · exfalso
      push Not at h2
      have ha2 : a ≤ 2 := by
        by_contra hh
        push Not at hh
        have : 3 ≤ a * b := by nlinarith
        omega
      have hb2 : b ≤ 2 := by
        by_contra hh
        push Not at hh
        have : 3 ≤ a * b := by nlinarith
        omega
      interval_cases a <;> interval_cases b <;> norm_num at h h2 <;> linarith
  have hE : ∀ N : ℝ, Six m m' n n' N → e < N → |c N N - 1 / 12| ≤ δ := by
    intro N hN hNe
    have := hciii N N hN hN hNe hNe 1 1 le_rfl le_rfl (by push_cast; linarith)
      (by push_cast; linarith) (by norm_num)
      (by simp only [Nat.cast_one, one_mul, sub_self, abs_zero]; exact he.le)
    norm_num at this
    exact this
  have hswap : ∀ N M M' : ℝ, Six m m' n n' N → Six m m' n n' M → Six m m' n n' M' →
      e < N → e < M → e < M' →
      (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a : ℝ) ≤ B → (b : ℝ) ≤ B → Nat.Coprime a b →
        (|(a : ℝ) * N - b * M| ≤ e ↔ |(a : ℝ) * N - b * M'| ≤ e)) →
      |c N M - c N M'| ≤ 2 * δ := by
    intro N M M' hN hM hM' hNe hMe hM'e hiff
    by_cases h2 : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ (a : ℝ) ≤ B ∧ (b : ℝ) ≤ B ∧ Nat.Coprime a b ∧
        |(a : ℝ) * N - b * M| ≤ e
    · obtain ⟨a, b, ha, hb, haB, hbB, hab, h⟩ := h2
      have h' := (hiff a b ha hb haB hbB hab).mp h
      obtain ⟨e1, e1'⟩ := abs_le.mp (hciii N M hN hM hNe hMe a b ha hb haB hbB hab h)
      obtain ⟨e2, e2'⟩ := abs_le.mp (hciii N M' hN hM' hNe hM'e a b ha hb haB hbB hab h')
      rw [abs_le]
      constructor <;> linarith
    · push Not at h2
      have h2' : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a : ℝ) ≤ B → (b : ℝ) ≤ B → Nat.Coprime a b →
          e < |(a : ℝ) * N - b * M'| := by
        intro a b ha hb haB hbB hab
        by_contra hcon
        push Not at hcon
        have := (hiff a b ha hb haB hbB hab).mpr hcon
        have := h2 a b ha hb haB hbB hab
        linarith
      obtain ⟨e1, e1'⟩ := abs_le.mp (hciv N M hN hM hNe hMe
        (fun a b ha hb haB hbB hab => h2 a b ha hb haB hbB hab))
      obtain ⟨e2, e2'⟩ := abs_le.mp (hciv N M' hN hM' hNe hM'e h2')
      rw [abs_le]
      constructor <;> linarith

  rcases le_or_gt m' e with hc1 | hc1
  ·
    have hme : e < m := by
      rcases hS with h | h
      · linarith
      · linarith [h.1]
    have hn1 : e < n - m := by linarith
    have hn2 : e < n := by linarith
    have hn3 : e < n' - m' := by linarith
    have hn4 : e < n' := by linarith
    obtain ⟨hc0a, hc0b⟩ := abs_le.mp (hcid m s1)
    obtain ⟨hcm'a, hcm'b⟩ := abs_le.mp (hcii m m' s1 s4 (Or.inr hc1))
    obtain ⟨hcmma, hcmmb⟩ := abs_le.mp (hE m s1 hme)
    have hcmn1 := hL m (n - m) s1 s2
    obtain ⟨hsw1, hsw2⟩ := abs_le.mp (hswap m (n' - m') n' s1 s5 s6 hme hn3 hn4 (by
      intro a b ha hb haB hbB hab
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      have hbm : (b : ℝ) * m' ≤ B * e := mul_le_mul hbB hc1 hm' hB0.le
      have hbm0 : 0 ≤ (b : ℝ) * m' := mul_nonneg hb0 hm'
      constructor
      · intro h
        refine hcl a 0 0 (-(b : ℤ)) _ (by simpa using haB) (by simp; linarith)
          (by simp; linarith) (by simpa using hbB) (by push_cast; ring) ?_
        obtain ⟨h1, h2⟩ := abs_le.mp h
        rw [abs_le]
        constructor <;> nlinarith
      · intro h
        refine hcl a (b : ℤ) 0 (-(b : ℤ)) _ (by simpa using haB) (by simpa using hbB)
          (by simp; linarith) (by simpa using hbB) (by push_cast; ring) ?_
        obtain ⟨h1, h2⟩ := abs_le.mp h
        rw [abs_le]
        constructor <;> nlinarith))
    have hu := hU1 m n s1 s3 hme hn2 (by
      rw [abs_of_neg (by linarith)]
      linarith)
    linarith
  rcases le_or_gt (m - m') e with hc2 | hc2
  ·
    have hnn'e : e < n' - n := by
      rcases hS with h | h
      · linarith
      · linarith [h.2]
    have hme : e < m := by linarith
    have hn1 : e < n - m := by linarith
    have hn2 : e < n := by linarith
    have hn3 : e < n' - m' := by linarith
    have hn4 : e < n' := by linarith
    obtain ⟨hc0a, hc0b⟩ := abs_le.mp (hcid n s3)
    obtain ⟨hsw1, hsw2⟩ := abs_le.mp (hswap n m m' s3 s1 s4 hn2 hme hc1 (by
      intro a b ha hb haB hbB hab
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      have hbm : (b : ℝ) * (m - m') ≤ B * e := mul_le_mul hbB hc2 (by linarith) hB0.le
      have hbm0 : 0 ≤ (b : ℝ) * (m - m') := mul_nonneg hb0 (by linarith)
      constructor
      · intro h
        refine hcl 0 (-(b : ℤ)) a 0 _ (by simp; linarith) (by simpa using hbB)
          (by simpa using haB) (by simp; linarith) (by push_cast; ring) ?_
        obtain ⟨h1, h2⟩ := abs_le.mp h
        rw [abs_le]
        constructor <;> nlinarith
      · intro h
        refine hcl (-(b : ℤ)) 0 a 0 _ (by simpa using hbB) (by simp; linarith)
          (by simpa using haB) (by simp; linarith) (by push_cast; ring) ?_
        obtain ⟨h1, h2⟩ := abs_le.mp h
        rw [abs_le]
        constructor <;> nlinarith))
    obtain ⟨hnna, hnnb⟩ := abs_le.mp (hE n s3 hn2)
    have hL5 := hL n (n' - m') s3 s5
    have hsum : 1 / 12 - 5 * δ ≤ c n (n - m) + c n n' := by linarith
    by_cases e1 : |n - 2 * (n - m)| ≤ e
    · by_cases e2 : |2 * n - n'| ≤ e
      · obtain ⟨e1a, e1b⟩ := abs_le.mp e1
        obtain ⟨e2a, e2b⟩ := abs_le.mp e2
        have v1 := hciii n (n - m) s3 s2 hn2 hn1 1 2 le_rfl (by norm_num)
          (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (by
            push_cast; rw [abs_le]; constructor <;> linarith)
        have v2 := hciii n n' s3 s6 hn2 hn4 2 1 (by norm_num) le_rfl
          (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (by
            push_cast; rw [abs_le]; constructor <;> linarith)
        have hy : |3 * n - 2 * (n' - m')| ≤ e := by
          refine hcl 0 2 3 (-2) _ (by simp; linarith) (by simp; linarith) (by simp; linarith)
            (by simp; linarith) (by push_cast; ring) ?_
          rw [abs_le]
          constructor <;> nlinarith
        have v3 := hciii n (n' - m') s3 s5 hn2 hn3 3 2 (by norm_num) (by norm_num)
          (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (by
            push_cast; rw [abs_le]; obtain ⟨y1, y2⟩ := abs_le.mp hy; constructor <;> linarith)
        norm_num at v1 v2 v3
        obtain ⟨v1a, v1b⟩ := abs_le.mp v1
        obtain ⟨v2a, v2b⟩ := abs_le.mp v2
        obtain ⟨v3a, v3b⟩ := abs_le.mp v3
        linarith
      · push Not at e2
        have u1 := hU1 n (n - m) s3 s2 hn2 hn1 (by
          rw [abs_of_pos (by linarith)]; linarith)
        have u2 := hU2 n n' s3 s6 hn2 hn4 (by
          rw [abs_of_neg (by linarith)]; linarith) e2 (by
          rw [abs_of_neg (by linarith)]; linarith)
        linarith
    · push Not at e1
      have u1 := hU2 n (n - m) s3 s2 hn2 hn1 (by
          rw [abs_of_pos (by linarith)]; linarith) (by
          rw [abs_of_pos (by linarith)]; linarith) e1
      have u2 := hU1 n n' s3 s6 hn2 hn4 (by
          rw [abs_of_neg (by linarith)]; linarith)
      linarith
  ·
    have hme : e < m := by linarith
    have hn1 : e < n - m := by linarith
    have hn2 : e < n := by linarith
    have hn3 : e < n' - m' := by linarith
    have hn4 : e < n' := by linarith
    obtain ⟨hc0a, hc0b⟩ := abs_le.mp (hcid m' s4)
    obtain ⟨hmma, hmmb⟩ := abs_le.mp (hE m' s4 hc1)
    have hcn := hL m' n s4 s3
    have hL5 := hL m' (n' - m') s4 s5
    have hdiff : -2 * δ ≤ c m' (n' - m') - c m' n' := by
      by_cases h : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ (a : ℝ) ≤ B ∧ (b : ℝ) ≤ B ∧ Nat.Coprime a b ∧
          |(a : ℝ) * m' - b * n'| ≤ e
      · obtain ⟨a, b, ha, hb, haB, hbB, hab, h⟩ := h
        obtain ⟨h1, h2⟩ := abs_le.mp h
        have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
        have hba : b < a := by
          by_contra hh
          push Not at hh
          have h3 : (a : ℝ) ≤ b := Nat.cast_le.mpr hh
          have h4 : (a : ℝ) * m' ≤ b * m' := mul_le_mul_of_nonneg_right h3 hm'
          have h5 : (1 : ℝ) * m' ≤ b * m' :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hm'
          have h6 : (b : ℝ) * (2 * m') ≤ b * n' := mul_le_mul_of_nonneg_left hm'n' hb0
          linarith
        have hd : ((a - b : ℕ) : ℝ) = a - b := Nat.cast_sub hba.le
        have hdle : ((a - b : ℕ) : ℝ) ≤ a := by rw [hd]; linarith
        have hdpos : (0 : ℝ) < ((a - b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcop : Nat.Coprime (a - b) b := (Nat.coprime_sub_self_left hba.le).mpr hab
        have v1 := hciii m' (n' - m') s4 s5 hc1 hn3 (a - b) b (by omega) hb
          (by linarith) hbB hcop (by
            rw [hd, abs_le]
            constructor <;> nlinarith)
        have v2 := hciii m' n' s4 s6 hc1 hn4 a b ha hb haB hbB hab h
        obtain ⟨v1a, v1b⟩ := abs_le.mp v1
        obtain ⟨v2a, v2b⟩ := abs_le.mp v2
        have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
        have hb1 : (0 : ℝ) < b := Nat.cast_pos.mpr hb
        have hle : 1 / (12 * (a : ℝ) * b) ≤ 1 / (12 * ((a - b : ℕ) : ℝ) * b) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : ((a - b : ℕ) : ℝ) * b ≤ a * b := mul_le_mul_of_nonneg_right hdle hb0
          nlinarith
        linarith
      · push Not at h
        have := abs_le.mp (hciv m' n' s4 s6 hc1 hn4
          (fun a b ha hb haB hbB hab => h a b ha hb haB hbB hab))
        linarith [this.1, this.2]
    have hCsum : 1 / 12 - 4 * δ ≤ c m' m + c m' (n - m) - c m' n := by linarith
    by_cases e1 : |m - 2 * m'| ≤ e
    · by_cases e2 : |n - m - 2 * m'| ≤ e
      · obtain ⟨e1a, e1b⟩ := abs_le.mp e1
        obtain ⟨e2a, e2b⟩ := abs_le.mp e2
        have hy : |4 * m' - n| ≤ e := by
          have : |n - 4 * m'| ≤ e := by
            refine hcl 0 (-4) 1 0 _ (by simp; linarith) (by simp; linarith) (by simp; linarith)
              (by simp; linarith) (by push_cast; ring) ?_
            rw [abs_le]
            constructor <;> nlinarith
          rw [abs_sub_comm]
          exact this
        have v1 := hciii m' m s4 s1 hc1 hme 2 1 (by norm_num) le_rfl
          (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (by
            push_cast; rw [abs_le]; constructor <;> linarith)
        have v2 := hciii m' (n - m) s4 s2 hc1 hn1 2 1 (by norm_num) le_rfl
          (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (by
            push_cast; rw [abs_le]; constructor <;> linarith)
        have v3 := hciii m' n s4 s3 hc1 hn2 4 1 (by norm_num) le_rfl
          (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (by
            push_cast; rw [abs_le]; obtain ⟨y1, y2⟩ := abs_le.mp hy; constructor <;> linarith)
        norm_num at v1 v2 v3
        obtain ⟨v1a, v1b⟩ := abs_le.mp v1
        obtain ⟨v2a, v2b⟩ := abs_le.mp v2
        obtain ⟨v3a, v3b⟩ := abs_le.mp v3
        linarith
      · push Not at e2
        have u1 := hU1 m' m s4 s1 hc1 hme (by
          rw [abs_of_neg (by linarith)]; linarith)
        have u2 := hU2 m' (n - m) s4 s2 hc1 hn1 (by
          rw [abs_of_neg (by linarith)]; linarith) (by
          rw [abs_sub_comm]; exact e2) (by
          rw [abs_of_neg (by linarith)]; linarith)
        linarith
    · push Not at e1
      have u1 := hU2 m' m s4 s1 hc1 hme (by
          rw [abs_of_neg (by linarith)]; linarith) (by
          rw [abs_sub_comm]; exact e1) (by
          rw [abs_of_neg (by linarith)]; linarith)
      have u2 := hU1 m' (n - m) s4 s2 hc1 hn1 (by
          rw [abs_of_neg (by linarith)]; linarith)
      linarith

end Singmaster

end

section

namespace Singmaster

open scoped Real
open Finset

theorem identity_bound {P : ℝ} {n m n' m' : ℕ} (hP0 : 0 < P) (hL : 100000 ≤ Real.log P)
    (hmn : m ≤ n) (hmn' : m' ≤ n') (hc : n.choose m = n'.choose m') (hnn' : n ≤ n')
    (hn' : (n' : ℝ) ≤ Real.exp (Real.log P * Real.sqrt (Real.log P)))
    (hbound : ∀ (j : ℕ), 2 ≤ j → (j : ℝ) ≤ Real.log P ^ (99 : ℝ) → ∀ N M : ℝ,
      Six m m' n n' N → Six m m' n n' M → |cj P j N M| ≤ 400 / Real.log P ^ 2)
    {N : ℝ} (hN : Six (m : ℝ) m' n n' N) :
    |(cj P 1 N m + cj P 1 N ((n : ℝ) - m) - cj P 1 N n) -
      (cj P 1 N m' + cj P 1 N ((n' : ℝ) - m') - cj P 1 N n')| ≤ 1 / 10000 := by
  set L := Real.log P with hLdef
  have hL0 : 0 < L := by linarith
  set J : ℕ := ⌊Real.sqrt L⌋₊ with hJdef
  have hsq0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  have hJle : (J : ℝ) ≤ Real.sqrt L := Nat.floor_le hsq0
  have hJlt : Real.sqrt L < J + 1 := Nat.lt_floor_add_one _
  have hsq1 : 1 ≤ Real.sqrt L := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hsqL : Real.sqrt L ≤ L := by
    have := Real.mul_self_sqrt hL0.le
    nlinarith
  have hJ1 : 1 ≤ J := Nat.le_floor (by simpa using hsq1)
  have hJ : ∀ p ∈ primeWindow P, Nat.log p n < J + 1 ∧ Nat.log p n' < J + 1 := by
    intro p hp
    obtain ⟨hpP, hpp⟩ := mem_primeWindow hp
    have hPJ : (n' : ℝ) < (P : ℝ) ^ (J + 1) := by
      have h1 : (P : ℝ) ^ (J + 1) = Real.exp (((J + 1 : ℕ) : ℝ) * L) := by
        rw [Real.exp_nat_mul, hLdef, Real.exp_log hP0]
      rw [h1]
      refine lt_of_le_of_lt hn' (Real.exp_lt_exp.2 ?_)
      push_cast
      nlinarith
    have hpJ : (n' : ℝ) < (p : ℝ) ^ (J + 1) :=
      lt_of_lt_of_le hPJ (pow_le_pow_left₀ hP0.le hpP _)
    have hpJ' : n' < p ^ (J + 1) := by exact_mod_cast hpJ
    exact ⟨Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero J) (lt_of_le_of_lt hnn' hpJ'),
      Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero J) hpJ'⟩
  have hid := cov_identity (P := P) hmn hmn' hc J hJ N
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < J + 1),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < J + 1)] at hid
  have hbd : ∀ j ∈ Ico (1 + 1) (J + 1),
      |cj P j N m + cj P j N ((n : ℝ) - m) - cj P j N n| ≤ 3 * (400 / L ^ 2) ∧
      |cj P j N m' + cj P j N ((n' : ℝ) - m') - cj P j N n'| ≤ 3 * (400 / L ^ 2) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
    have hjL : (j : ℝ) ≤ L ^ (99 : ℝ) := by
      have : (j : ℝ) ≤ L := by
        have : (j : ℝ) ≤ J := by exact_mod_cast (by omega : j ≤ J)
        linarith
      calc (j : ℝ) ≤ L := this
        _ = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (99 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hs : ∀ M : ℝ, Six (m : ℝ) m' n n' M → |cj P j N M| ≤ 400 / L ^ 2 :=
      fun M hM => hbound j (by omega) hjL N M hN hM
    have s1 : Six (m : ℝ) m' n n' (m : ℝ) := Or.inl rfl
    have s2 : Six (m : ℝ) m' n n' ((n : ℝ) - m) := Or.inr (Or.inl rfl)
    have s3 : Six (m : ℝ) m' n n' (n : ℝ) := Or.inr (Or.inr (Or.inl rfl))
    have s4 : Six (m : ℝ) m' n n' (m' : ℝ) := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    have s5 : Six (m : ℝ) m' n n' ((n' : ℝ) - m') :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have s6 : Six (m : ℝ) m' n n' (n' : ℝ) :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have a1 := hs _ s1
    have a2 := hs _ s2
    have a3 := hs _ s3
    have a4 := hs _ s4
    have a5 := hs _ s5
    have a6 := hs _ s6
    rw [abs_le] at a1 a2 a3 a4 a5 a6
    constructor <;> rw [abs_le] <;> constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2,
      a4.1, a4.2, a5.1, a5.2, a6.1, a6.2]
  have hsumb : ∀ (f : ℕ → ℝ), (∀ j ∈ Ico (1 + 1) (J + 1), |f j| ≤ 3 * (400 / L ^ 2)) →
      |∑ j ∈ Ico (1 + 1) (J + 1), f j| ≤ J * (3 * (400 / L ^ 2)) := by
    intro f hf
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hf).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have : ((J + 1 - (1 + 1) : ℕ) : ℝ) ≤ J := by
      exact_mod_cast (by omega : J + 1 - (1 + 1) ≤ J)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h1 := hsumb (fun j => cj P j N m + cj P j N ((n : ℝ) - m) - cj P j N n)
    (fun j hj => (hbd j hj).1)
  have h2 := hsumb (fun j => cj P j N m' + cj P j N ((n' : ℝ) - m') - cj P j N n')
    (fun j hj => (hbd j hj).2)
  have hfin : (J : ℝ) * (3 * (400 / L ^ 2)) * 2 ≤ 1 / 10000 := by
    have hJL : (J : ℝ) ≤ L / 316 := by
      have hs316 : 316 ≤ Real.sqrt L := by
        rw [show (316 : ℝ) = Real.sqrt (316 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      have := Real.mul_self_sqrt hL0.le
      nlinarith
    have hL2 : 0 < L ^ 2 := by positivity
    calc (J : ℝ) * (3 * (400 / L ^ 2)) * 2 ≤ (L / 316) * (3 * (400 / L ^ 2)) * 2 := by
          gcongr
      _ = (2400 / 316) / L := by field_simp; norm_num
      _ ≤ 1 / 10000 := by
          rw [div_le_div_iff₀ hL0 (by norm_num)]; nlinarith
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Singmaster

end

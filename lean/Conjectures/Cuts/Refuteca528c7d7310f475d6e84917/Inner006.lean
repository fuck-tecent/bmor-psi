import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Inner001
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Inner003
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Inner005
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.PrimeNumberTheorem
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Bound
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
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

open Filter

theorem card_le_of_forall_abs_sub_lt (S : Finset ℕ) (c ρ : ℝ) (hρ : 0 ≤ ρ)
    (h : ∀ i ∈ S, |(i : ℝ) - c| < ρ) : (S.card : ℝ) ≤ 2 * ρ + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  · have hsub : S ⊆ Finset.Icc (S.min' hne) (S.max' hne) := fun i hi =>
      Finset.mem_Icc.2 ⟨S.min'_le i hi, S.le_max' i hi⟩
    have hle : S.min' hne ≤ S.max' hne := S.min'_le _ (S.max'_mem hne)
    have hcard : S.card ≤ S.max' hne + 1 - S.min' hne := by
      simpa using Finset.card_le_card hsub
    have h1 := abs_lt.1 (h _ (S.max'_mem hne))
    have h2 := abs_lt.1 (h _ (S.min'_mem hne))
    have h3 : (S.card : ℝ) ≤ (S.max' hne : ℝ) + 1 - S.min' hne := by
      have := (Nat.cast_le (α := ℝ)).2 hcard
      rwa [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at this
    linarith [h1.2, h2.1]

theorem card_bad_le (v : ℝ) (hv : 1 ≤ |v|) (j : ℕ) (hj : 1 ≤ j) (X : ℝ) (hX : 1 ≤ X)
    (I : Finset ℕ) (hI : ∀ i ∈ I, 1 ≤ i ∧ (i : ℝ) ≤ 2 * X) :
    ((I.filter fun i => ((2 : ℝ) ^ i) ^ j / Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ) < |v| ∧
        |v| < ((2 : ℝ) ^ i) ^ j * Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ)).card : ℝ) ≤
      3000 * Real.log (2 * X) + 1 := by
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hLX : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hvpos : 0 < |v| := by linarith
  refine le_trans (card_le_of_forall_abs_sub_lt _ (Real.log |v| / (j * Real.log 2))
    (1500 * Real.log (2 * X)) (by positivity) ?_) (by linarith)
  intro i hi
  obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
  obtain ⟨hi3, hi4⟩ := hI i hi1
  have hi3' : (1 : ℝ) ≤ i := by exact_mod_cast hi3
  have hlogQ : Real.log ((2 : ℝ) ^ i) = i * Real.log 2 := by rw [Real.log_pow]
  have hpos : 0 < (i : ℝ) * Real.log 2 := by positivity
  have hQ : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have hRpos : 0 < ((i : ℝ) * Real.log 2) ^ (1000 : ℝ) := Real.rpow_pos_of_pos hpos _
  rw [hlogQ] at hi2
  obtain ⟨hlo, hhi⟩ := hi2
  have hlogR : Real.log (((i : ℝ) * Real.log 2) ^ (1000 : ℝ)) = 1000 * Real.log (i * Real.log 2) :=
    Real.log_rpow hpos _
  have hlogQj : Real.log (((2 : ℝ) ^ i) ^ j) = j * (i * Real.log 2) := by
    rw [Real.log_pow, Real.log_pow]
  have hA := Real.log_lt_log (by positivity) hlo
  rw [Real.log_div (by positivity) hRpos.ne', hlogQj, hlogR] at hA
  have hB := Real.log_lt_log hvpos hhi
  rw [Real.log_mul (by positivity) hRpos.ne', hlogQj, hlogR] at hB
  have hle : Real.log (i * Real.log 2) ≤ Real.log (2 * X) :=
    Real.log_le_log hpos (by nlinarith)
  have hjl : (2 / 3 : ℝ) ≤ j * Real.log 2 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  have hjpos : 0 < (j : ℝ) * Real.log 2 := by linarith
  have key : ((i : ℝ) - Real.log |v| / (j * Real.log 2)) * (j * Real.log 2) =
      j * (i * Real.log 2) - Real.log |v| := by
    field_simp
  rw [abs_lt]
  constructor
  · by_contra hcon
    rw [not_lt] at hcon
    have : ((i : ℝ) - Real.log |v| / (j * Real.log 2)) * (j * Real.log 2) ≤
        -(1500 * Real.log (2 * X)) * (j * Real.log 2) :=
      mul_le_mul_of_nonneg_right hcon hjpos.le
    nlinarith
  · by_contra hcon
    rw [not_lt] at hcon
    have : (1500 * Real.log (2 * X)) * (j * Real.log 2) ≤
        ((i : ℝ) - Real.log |v| / (j * Real.log 2)) * (j * Real.log 2) :=
      mul_le_mul_of_nonneg_right hcon hjpos.le
    nlinarith

theorem exists_good_index (v : ℤ → ℤ → ℤ → ℤ → ℝ)
    (hv : ∀ a a' b b', v a a' b b' = 0 ∨ 1 ≤ |v a a' b b'|) (X : ℝ) (hX : 1 ≤ X) (k J : ℕ)
    (hJ : ∀ i ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, ∀ j : ℕ, J ≤ j → ∀ a a' b b' : ℤ,
      a ∈ Finset.Icc (-(k : ℤ)) k → a' ∈ Finset.Icc (-(k : ℤ)) k →
      b ∈ Finset.Icc (-(k : ℤ)) k → b' ∈ Finset.Icc (-(k : ℤ)) k →
      |v a a' b b'| ≤ ((2 : ℝ) ^ i) ^ j / Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ))
    (hcount : (((2 * k + 1) ^ 4 * J : ℕ) : ℝ) * (3000 * Real.log (2 * X) + 1) < X - 1) :
    ∃ i ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, ∀ j : ℕ, 1 ≤ j → ∀ a a' b b' : ℤ,
      a ∈ Finset.Icc (-(k : ℤ)) k → a' ∈ Finset.Icc (-(k : ℤ)) k →
      b ∈ Finset.Icc (-(k : ℤ)) k → b' ∈ Finset.Icc (-(k : ℤ)) k →
      |v a a' b b'| ≤ ((2 : ℝ) ^ i) ^ j / Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ) ∨
        ((2 : ℝ) ^ i) ^ j * Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ) ≤ |v a a' b b'| := by
  classical
  set I : Finset ℕ := Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊ with hIdef
  have hIm : ∀ i ∈ I, 1 ≤ i ∧ (i : ℝ) ≤ 2 * X := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
    refine ⟨?_, ?_⟩
    · exact le_trans (Nat.one_le_iff_ne_zero.2 (by
        have := Nat.ceil_pos.2 (show 0 < X by linarith); omega)) h1
    · exact (Nat.cast_le.2 h2).trans (Nat.floor_le (by linarith))
  have hIcard : X - 1 ≤ (I.card : ℝ) := by
    have h1 : ⌊2 * X⌋₊ + 1 ≤ (⌊2 * X⌋₊ + 1 - ⌈X⌉₊) + ⌈X⌉₊ := by omega
    have h2 : ((⌊2 * X⌋₊ + 1 : ℕ) : ℝ) ≤ ((⌊2 * X⌋₊ + 1 - ⌈X⌉₊ : ℕ) : ℝ) + (⌈X⌉₊ : ℝ) := by
      exact_mod_cast h1
    have h3 := Nat.lt_floor_add_one (2 * X)
    have h4 := Nat.ceil_lt_add_one (show 0 ≤ X by linarith)
    rw [hIdef, Nat.card_Icc]
    push_cast at h2
    linarith
  let T : Finset (ℤ × ℤ × ℤ × ℤ × ℕ) :=
    Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k ×ˢ
      Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Ico 1 J
  let bad : ℤ × ℤ × ℤ × ℤ × ℕ → Finset ℕ := fun t =>
    I.filter fun i => ((2 : ℝ) ^ i) ^ t.2.2.2.2 / Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ) <
        |v t.1 t.2.1 t.2.2.1 t.2.2.2.1| ∧ |v t.1 t.2.1 t.2.2.1 t.2.2.2.1| <
        ((2 : ℝ) ^ i) ^ t.2.2.2.2 * Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ)
  have hbad : ∀ t ∈ T, (bad t).card ≤ ⌊3000 * Real.log (2 * X) + 1⌋₊ := by
    rintro ⟨a, a', b, b', j⟩ ht
    have hj : 1 ≤ j := (Finset.mem_Ico.1 (Finset.mem_product.1 (Finset.mem_product.1
      (Finset.mem_product.1 (Finset.mem_product.1 ht).2).2).2).2).1
    apply Nat.le_floor
    rcases hv a a' b b' with h0 | h1
    · have : bad (a, a', b, b', j) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun i hi hcon => ?_
        have hRpos : 0 < Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ) :=
          Real.rpow_pos_of_pos (by
            rw [Real.log_pow]
            have := (hIm i hi).1
            have : (1 : ℝ) ≤ i := by exact_mod_cast this
            have := Real.log_pos (one_lt_two (α := ℝ))
            positivity) _
        have := hcon.1
        simp only [h0, abs_zero] at this
        have : 0 < ((2 : ℝ) ^ i) ^ j / Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ) := by positivity
        linarith
      rw [this, Finset.card_empty, Nat.cast_zero]
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith)
      linarith
    · exact card_bad_le _ h1 j hj X hX I hIm
  have hB : (T.biUnion bad).card < I.card := by
    have h1 : (T.biUnion bad).card ≤ T.card * ⌊3000 * Real.log (2 * X) + 1⌋₊ :=
      Finset.card_biUnion_le_card_mul _ _ _ hbad
    have hTcard : T.card ≤ (2 * k + 1) ^ 4 * J := by
      simp only [T, Finset.card_product, Int.card_Icc, Nat.card_Ico]
      have : (((k : ℤ) + 1 - -(k : ℤ)).toNat) = 2 * k + 1 := by omega
      rw [this]
      calc _ = (2 * k + 1) ^ 4 * (J - 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hfl : (⌊3000 * Real.log (2 * X) + 1⌋₊ : ℝ) ≤ 3000 * Real.log (2 * X) + 1 :=
      Nat.floor_le (by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith)
        linarith)
    have h2 : ((T.biUnion bad).card : ℝ) < I.card := by
      calc ((T.biUnion bad).card : ℝ) ≤ (T.card : ℝ) * ⌊3000 * Real.log (2 * X) + 1⌋₊ := by
            exact_mod_cast h1
        _ ≤ (((2 * k + 1) ^ 4 * J : ℕ) : ℝ) * (3000 * Real.log (2 * X) + 1) := by
            apply mul_le_mul (by exact_mod_cast hTcard) hfl (by positivity) (by positivity)
        _ < X - 1 := hcount
        _ ≤ I.card := hIcard
    exact_mod_cast h2
  obtain ⟨i, hiI, hiB⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
  refine ⟨i, hiI, fun j hj a a' b b' ha ha' hb hb' => ?_⟩
  by_cases hjJ : J ≤ j
  · exact Or.inl (hJ i hiI j hjJ a a' b b' ha ha' hb hb')
  · have hjT : (a, a', b, b', j) ∈ T := by
      simp only [T, Finset.mem_product]
      exact ⟨ha, ha', hb, hb', Finset.mem_Ico.2 ⟨hj, by omega⟩⟩
    have : i ∉ bad (a, a', b, b', j) := fun h =>
      hiB (Finset.mem_biUnion.2 ⟨_, hjT, h⟩)
    simp only [bad, Finset.mem_filter, not_and] at this
    rcases le_or_gt |v a a' b b'| (((2 : ℝ) ^ i) ^ j / Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ))
      with h | h
    · exact Or.inl h
    · exact Or.inr (not_lt.1 (this hiI h))

theorem count_ineq (X L : ℝ) (hX1 : 1 ≤ X) (hL : L ≤ X ^ (3 / 2 : ℝ)) (hL0 : 0 ≤ L)
    (hbig : 4 * (81 * 11 * 300001) ≤ (2 * X) ^ (9 / 20 : ℝ)) (hY : 8 ≤ 2 * X) :
    (((2 * ⌊(2 * X) ^ (1 / 100 : ℝ)⌋₊ + 1) ^ 4 * ⌈10 * L / X⌉₊ : ℕ) : ℝ) *
      (3000 * Real.log (2 * X) + 1) < X - 1 := by
  set Y : ℝ := 2 * X with hYdef
  have hY0 : 0 < Y := by linarith
  have hXpos : 0 < X := by linarith
  set A : ℝ := Y ^ (1 / 100 : ℝ) with hA
  have hA1 : 1 ≤ A := Real.one_le_rpow (by linarith) (by norm_num)
  have hk : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le (by linarith)
  have h1 : (2 * (⌊A⌋₊ : ℝ) + 1) ^ 4 ≤ 81 * Y ^ (1 / 25 : ℝ) := by
    have h2 : 2 * (⌊A⌋₊ : ℝ) + 1 ≤ 3 * A := by linarith
    have h3 : (2 * (⌊A⌋₊ : ℝ) + 1) ^ 4 ≤ (3 * A) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h2 4
    have h4 : A ^ 4 = Y ^ (1 / 25 : ℝ) := by
      rw [hA, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
      norm_num
    calc _ ≤ (3 * A) ^ 4 := h3
      _ = 81 * Y ^ (1 / 25 : ℝ) := by rw [mul_pow, h4]; norm_num
  have hsq : 1 ≤ X ^ (1 / 2 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  have h5 : (⌈10 * L / X⌉₊ : ℝ) ≤ 11 * Y ^ (1 / 2 : ℝ) := by
    have h6 : (⌈10 * L / X⌉₊ : ℝ) < 10 * L / X + 1 := Nat.ceil_lt_add_one (by positivity)
    have h7 : L ≤ X * X ^ (1 / 2 : ℝ) := by
      have : X ^ (3 / 2 : ℝ) = X * X ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hXpos, Real.rpow_one]
      linarith
    have h8 : 10 * L / X ≤ 10 * X ^ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ hXpos]; nlinarith
    have h9 : X ^ (1 / 2 : ℝ) ≤ Y ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hXpos.le (by linarith) (by norm_num)
    linarith
  have h10 : 3000 * Real.log Y + 1 ≤ 300001 * Y ^ (1 / 100 : ℝ) := by
    have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 100 by norm_num)
    rw [← hA] at this ⊢
    have h : Real.log Y ≤ 100 * A := by linarith
    linarith
  have hprod : Y ^ (1 / 25 : ℝ) * Y ^ (1 / 2 : ℝ) * Y ^ (1 / 100 : ℝ) = Y ^ (11 / 20 : ℝ) := by
    rw [← Real.rpow_add hY0, ← Real.rpow_add hY0]; norm_num
  have hsplit : Y ^ (11 / 20 : ℝ) * Y ^ (9 / 20 : ℝ) = Y := by
    rw [← Real.rpow_add hY0]; norm_num
  have hpos1 : 0 < Y ^ (1 / 25 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hpos2 : 0 < Y ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hpos3 : 0 < Y ^ (11 / 20 : ℝ) := Real.rpow_pos_of_pos hY0 _
  push_cast
  calc (2 * (⌊A⌋₊ : ℝ) + 1) ^ 4 * ⌈10 * L / X⌉₊ * (3000 * Real.log Y + 1)
      ≤ (81 * Y ^ (1 / 25 : ℝ)) * (11 * Y ^ (1 / 2 : ℝ)) * (300001 * Y ^ (1 / 100 : ℝ)) := by
        have hlog : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
        apply mul_le_mul (mul_le_mul h1 h5 (by positivity) (by positivity)) h10
          (by linarith) (by positivity)
    _ = (81 * 11 * 300001) * Y ^ (11 / 20 : ℝ) := by rw [← hprod]; ring
    _ ≤ Y ^ (9 / 20 : ℝ) / 4 * Y ^ (11 / 20 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hpos3.le
        linarith
    _ = Y / 4 := by linear_combination (1 / 4) * hsplit
    _ < X - 1 := by rw [hYdef]; linarith

theorem eventually_log_le {c : ℝ} (hc : 0 < c) : ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * x := by
  filter_upwards [Real.isLittleO_log_id_atTop.bound hc, eventually_ge_atTop (1 : ℝ)] with x hx h1
  rw [Real.norm_of_nonneg (Real.log_nonneg h1), id, Real.norm_of_nonneg (by linarith)] at hx
  exact hx

theorem mem_Icc_of_abs_le (a : ℤ) (A : ℝ) (hA : 0 ≤ A) (h : |(a : ℝ)| ≤ A) :
    a ∈ Finset.Icc (-(⌊A⌋₊ : ℤ)) ⌊A⌋₊ := by
  have h1 : (a : ℝ) ≤ A := (le_abs_self _).trans h
  have h2 : -A ≤ (a : ℝ) := by linarith [neg_abs_le (a : ℝ)]
  rw [Finset.mem_Icc, Int.natCast_floor_eq_floor hA]
  refine ⟨?_, Int.le_floor.2 h1⟩
  have : -a ≤ ⌊A⌋ := Int.le_floor.2 (by push_cast; linarith)
  omega

theorem abs_le_of_mem_Icc (a : ℤ) (k : ℕ) (h : a ∈ Finset.Icc (-(k : ℤ)) k) :
    |(a : ℝ)| ≤ k := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 h
  rw [abs_le]
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

theorem two_pow_pow_eq (i j : ℕ) :
    ((2 : ℝ) ^ i) ^ j = Real.exp (j * (i * Real.log 2)) := by
  have h : (2 : ℝ) ^ i = Real.exp (i * Real.log 2) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [h, ← Real.exp_nat_mul]

theorem exponent_ineq (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    1 + ε / 2 ≤ (2 / 3 + ε / 2) * (3 / 2 - ε / 10) := by
  nlinarith [mul_lt_mul_of_pos_left h1 h0]

theorem exists_good_scale_aux (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (L X : ℝ)
    (hX : X = L ^ (2 / 3 + ε / 2 : ℝ)) (hL1 : 1 ≤ L) (hL2 : 4 ≤ L ^ (ε / 2 : ℝ))
    (hbig : 4 * (81 * 11 * 300001) ≤ (2 * X) ^ (9 / 20 : ℝ)) (hY8 : 8 ≤ 2 * X)
    (hlogY : 100 * Real.log (2 * X) ≤ X) (hE4 : 1003 * Real.log (2 * X) ≤ 4 * L)
    (m m' n n' : ℕ) (hm' : m' < m) (hmn : m < n) (hnn : n < n') (hn : Real.log n' = L)
    (hyp : Real.exp (L ^ (2 / 3 + ε : ℝ)) ≤ (m : ℝ) - m' ∨
      (Real.exp (L ^ (2 / 3 + ε : ℝ)) ≤ m' ∧ Real.exp (L ^ (2 / 3 + ε : ℝ)) ≤ (n' : ℝ) - n)) :
    ∃ P : ℝ, 1 < P ∧
      ((n' : ℝ) ≤ Real.exp (Real.log P ^ (3 / 2 - ε / 10 : ℝ))) ∧
      (∀ a a' b b' : ℤ, ∀ j : ℕ, 1 ≤ j →
        |(a : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) → |(a' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
        |(b : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) → |(b' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
        |(a * m + a' * m' + b * n + b' * n' : ℝ)| ≤ P ^ j / Real.log P ^ (1000 : ℝ) ∨
          P ^ j * Real.log P ^ (1000 : ℝ) ≤ |(a * m + a' * m' + b * n + b' * n' : ℝ)|) ∧
      (P * Real.log P ^ (100 : ℝ) ≤ (m : ℝ) - m' ∨
        (P * Real.log P ^ (100 : ℝ) ≤ m' ∧ P * Real.log P ^ (100 : ℝ) ≤ (n' : ℝ) - n)) := by
  have hL0 : 0 < L := by linarith
  have hXge : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hY0 : 0 < 2 * X := by linarith
  have hn'pos : (0 : ℝ) < n' := by
    have : (n' : ℝ) ≠ 0 := by
      intro h
      rw [h, Real.log_zero] at hn
      linarith
    positivity
  have hexpL : Real.exp L = n' := by rw [← hn, Real.exp_log hn'pos]
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  set A : ℝ := (2 * X) ^ (1 / 100 : ℝ) with hAdef
  have hA1 : 1 ≤ A := Real.one_le_rpow (by linarith) (by norm_num)
  have hA0 : 0 ≤ A := by linarith
  have hAY : A ≤ 2 * X := by
    calc A ≤ (2 * X) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = 2 * X := Real.rpow_one _
  have hlog2h : 1 / 2 ≤ Real.log 2 := by linarith
  have hiprops : ∀ i ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, X ≤ i ∧ (i : ℝ) ≤ 2 * X ∧
      X / 2 ≤ i * Real.log 2 ∧ (i : ℝ) * Real.log 2 ≤ 2 * X ∧ (0 : ℝ) < i := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
    have h1 : X ≤ i := (Nat.le_ceil X).trans (by exact_mod_cast hi1)
    have h2 : (i : ℝ) ≤ 2 * X := (Nat.cast_le.2 hi2).trans (Nat.floor_le hY0.le)
    have h3 : X * (1 / 2) ≤ X * Real.log 2 := mul_le_mul_of_nonneg_left hlog2h hXpos.le
    have h4 : X * Real.log 2 ≤ i * Real.log 2 :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have h5 : (i : ℝ) * Real.log 2 ≤ i * 1 := mul_le_mul_of_nonneg_left hlog2'.le (by linarith)
    exact ⟨h1, h2, by linarith, by linarith, by linarith⟩
  have hlogQ : ∀ i : ℕ, Real.log ((2 : ℝ) ^ i) = i * Real.log 2 := fun i => by
    rw [Real.log_pow]
  let v : ℤ → ℤ → ℤ → ℤ → ℝ := fun a a' b b' => (a : ℝ) * m + a' * m' + b * n + b' * n'
  have hv : ∀ a a' b b', v a a' b b' = 0 ∨ 1 ≤ |v a a' b b'| := by
    intro a a' b b'
    have h : v a a' b b' = ((a * m + a' * m' + b * n + b' * n' : ℤ) : ℝ) := by
      simp only [v]; push_cast; ring
    rw [h]
    by_cases h0 : (a * m + a' * m' + b * n + b' * n' : ℤ) = 0
    · left; rw [h0]; simp
    · right
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h0
  have hLX : L ≤ X ^ (3 / 2 : ℝ) := by
    rw [hX, ← Real.rpow_mul hL0.le]
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by nlinarith)
  have hcount := count_ineq X L hXge hLX hL0.le hbig hY8
  have hJ : ∀ i ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, ∀ j : ℕ, ⌈10 * L / X⌉₊ ≤ j → ∀ a a' b b' : ℤ,
      a ∈ Finset.Icc (-(⌊A⌋₊ : ℤ)) ⌊A⌋₊ → a' ∈ Finset.Icc (-(⌊A⌋₊ : ℤ)) ⌊A⌋₊ →
      b ∈ Finset.Icc (-(⌊A⌋₊ : ℤ)) ⌊A⌋₊ → b' ∈ Finset.Icc (-(⌊A⌋₊ : ℤ)) ⌊A⌋₊ →
      |v a a' b b'| ≤ ((2 : ℝ) ^ i) ^ j / Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ) := by
    intro i hi j hj a a' b b' ha ha' hb hb'
    obtain ⟨hiX, hiY, hQlo, hQhi, hi0⟩ := hiprops i hi
    have hQpos : 0 < Real.log ((2 : ℝ) ^ i) := by
      rw [hlogQ]; positivity
    have hQY : Real.log ((2 : ℝ) ^ i) ≤ 2 * X := by
      rw [hlogQ]; exact hQhi
    have hk : ∀ c : ℤ, c ∈ Finset.Icc (-(⌊A⌋₊ : ℤ)) ⌊A⌋₊ → |(c : ℝ)| ≤ A := fun c hc =>
      (abs_le_of_mem_Icc c _ hc).trans (Nat.floor_le hA0)
    have hm1 : (m : ℝ) ≤ n' := by exact_mod_cast (by omega : m ≤ n')
    have hm2 : (m' : ℝ) ≤ n' := by exact_mod_cast (by omega : m' ≤ n')
    have hm3 : (n : ℝ) ≤ n' := by exact_mod_cast (by omega : n ≤ n')
    have t1 : |(a : ℝ) * m| ≤ A * n' := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_mul (hk a ha) hm1 (by positivity) hA0
    have t2 : |(a' : ℝ) * m'| ≤ A * n' := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_mul (hk a' ha') hm2 (by positivity) hA0
    have t3 : |(b : ℝ) * n| ≤ A * n' := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_mul (hk b hb) hm3 (by positivity) hA0
    have t4 : |(b' : ℝ) * n'| ≤ A * n' := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul (hk b' hb') le_rfl (by positivity) hA0
    have e1 := abs_add_le ((a : ℝ) * m + a' * m' + b * n) (b' * n')
    have e2 := abs_add_le ((a : ℝ) * m + a' * m') (b * n)
    have e3 := abs_add_le ((a : ℝ) * m) (a' * m')
    have hvle : |v a a' b b'| ≤ (2 * X) ^ 3 * Real.exp L := by
      have h1 : |v a a' b b'| ≤ A * (4 * n') := by
        change |(a : ℝ) * m + a' * m' + b * n + b' * n'| ≤ _
        linarith
      have h2 : A * (4 * n') ≤ (2 * X) ^ 3 * n' := by
        have hY2 : 4 ≤ (2 * X) ^ 2 := by nlinarith
        have h4 : 4 * A ≤ (2 * X) ^ 3 := by
          calc 4 * A ≤ 4 * (2 * X) := by linarith
            _ ≤ (2 * X) ^ 2 * (2 * X) := mul_le_mul_of_nonneg_right hY2 hY0.le
            _ = (2 * X) ^ 3 := by ring
        calc A * (4 * n') = (4 * A) * n' := by ring
          _ ≤ (2 * X) ^ 3 * n' := mul_le_mul_of_nonneg_right h4 hn'pos.le
      rw [hexpL]
      linarith
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hQpos _), two_pow_pow_eq]
    have hR1 : Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ) ≤ Real.exp (Real.log (2 * X) * 1000) := by
      rw [← Real.rpow_def_of_pos hY0]
      exact Real.rpow_le_rpow hQpos.le hQY (by norm_num)
    have hY3 : (2 * X) ^ 3 = Real.exp (3 * Real.log (2 * X)) := by
      have := Real.exp_nat_mul (Real.log (2 * X)) 3
      rw [Real.exp_log hY0] at this
      push_cast at this
      exact this.symm
    have hjge : 5 * L ≤ j * (i * Real.log 2) := by
      have h1 : 10 * L / X ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast hj)
      have h2 : X / 2 ≤ i * Real.log 2 := hQlo
      calc 5 * L = 10 * L / X * (X / 2) := by field_simp; ring
        _ ≤ j * (i * Real.log 2) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
    calc |v a a' b b'| * Real.log ((2 : ℝ) ^ i) ^ (1000 : ℝ)
        ≤ (Real.exp (3 * Real.log (2 * X)) * Real.exp L) * Real.exp (Real.log (2 * X) * 1000) := by
          rw [← hY3]
          apply mul_le_mul hvle hR1 (Real.rpow_pos_of_pos hQpos _).le (by positivity)
      _ = Real.exp (L + 1003 * Real.log (2 * X)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (j * (i * Real.log 2)) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨i, hiI, hi⟩ := exists_good_index v hv X hXge _ _ hJ hcount
  obtain ⟨hiX, hiY, hQlo, hQhi, hi0⟩ := hiprops i hiI
  have hQpos : 0 < Real.log ((2 : ℝ) ^ i) := by
    rw [hlogQ]; positivity
  have hQY : Real.log ((2 : ℝ) ^ i) ≤ 2 * X := by
    rw [hlogQ]; exact hQhi
  have hLeps : L ^ (2 / 3 + ε : ℝ) = X * L ^ (ε / 2 : ℝ) := by
    rw [hX, ← Real.rpow_add hL0]; congr 1; ring
  refine ⟨(2 : ℝ) ^ i, one_lt_pow₀ (by norm_num) (by
      have : (1 : ℝ) ≤ i := by linarith
      have : 1 ≤ i := by exact_mod_cast this
      omega), ?_, ?_, ?_⟩
  ·
    rw [← hexpL]
    apply Real.exp_le_exp.2
    set s : ℝ := 3 / 2 - ε / 10 with hs
    have hs0 : 0 ≤ s := by rw [hs]; linarith
    have h1 : X / 2 ≤ Real.log ((2 : ℝ) ^ i) := by rw [hlogQ]; exact hQlo
    have h2 : (X / 2) ^ s ≤ Real.log ((2 : ℝ) ^ i) ^ s :=
      Real.rpow_le_rpow (by positivity) h1 hs0
    have h3 : (X / 2) ^ s = X ^ s / 2 ^ s := Real.div_rpow hXpos.le (by norm_num) s
    have h4 : X ^ s = L ^ ((2 / 3 + ε / 2) * s) := by rw [hX, ← Real.rpow_mul hL0.le]
    have h5 : L ^ (1 + ε / 2 : ℝ) ≤ L ^ ((2 / 3 + ε / 2) * s) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (exponent_ineq ε hε0 hε1)
    have h6 : L ^ (1 + ε / 2 : ℝ) = L * L ^ (ε / 2 : ℝ) := by
      rw [Real.rpow_add hL0, Real.rpow_one]
    have h7 : (2 : ℝ) ^ s ≤ 4 := by
      calc (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hs]; linarith)
        _ = 4 := by norm_num
    have h8 : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) _
    have h9 : L * 2 ^ s ≤ X ^ s := by
      calc L * 2 ^ s ≤ L * 4 := mul_le_mul_of_nonneg_left h7 hL0.le
        _ ≤ L * L ^ (ε / 2 : ℝ) := mul_le_mul_of_nonneg_left hL2 hL0.le
        _ ≤ X ^ s := by rw [h4, ← h6]; exact h5
    have h10 : L ≤ (X / 2) ^ s := by rw [h3, le_div_iff₀ h8]; exact h9
    exact h10.trans h2
  · intro a a' b b' j hj ha ha' hb hb'
    have hle : Real.log ((2 : ℝ) ^ i) ^ (1 / 100 : ℝ) ≤ A :=
      Real.rpow_le_rpow hQpos.le hQY (by norm_num)
    exact hi j hj a a' b b' (mem_Icc_of_abs_le _ _ hA0 (ha.trans hle))
      (mem_Icc_of_abs_le _ _ hA0 (ha'.trans hle)) (mem_Icc_of_abs_le _ _ hA0 (hb.trans hle))
      (mem_Icc_of_abs_le _ _ hA0 (hb'.trans hle))
  ·
    have hR1 : Real.log ((2 : ℝ) ^ i) ^ (100 : ℝ) ≤ Real.exp X := by
      calc Real.log ((2 : ℝ) ^ i) ^ (100 : ℝ) ≤ (2 * X) ^ (100 : ℝ) :=
            Real.rpow_le_rpow hQpos.le hQY (by norm_num)
        _ = Real.exp (Real.log (2 * X) * 100) := Real.rpow_def_of_pos hY0 _
        _ ≤ Real.exp X := Real.exp_le_exp.2 (by linarith)
    have hP : (2 : ℝ) ^ i ≤ Real.exp (2 * X) := by
      calc (2 : ℝ) ^ i = Real.exp (Real.log ((2 : ℝ) ^ i)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (2 * X) := Real.exp_le_exp.2 hQY
    have key : (2 : ℝ) ^ i * Real.log ((2 : ℝ) ^ i) ^ (100 : ℝ) ≤
        Real.exp (L ^ (2 / 3 + ε : ℝ)) := by
      calc (2 : ℝ) ^ i * Real.log ((2 : ℝ) ^ i) ^ (100 : ℝ) ≤ Real.exp (2 * X) * Real.exp X :=
            mul_le_mul hP hR1 (Real.rpow_pos_of_pos hQpos _).le (Real.exp_pos _).le
        _ = Real.exp (2 * X + X) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by
          rw [hLeps]; linarith [mul_le_mul_of_nonneg_left hL2 hXpos.le])
    rcases hyp with h | ⟨h1, h2⟩
    · exact Or.inl (key.trans h)
    · exact Or.inr ⟨key.trans h1, key.trans h2⟩

theorem exists_good_scale : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N₀ : ℝ, ∀ m m' n n' : ℕ,
    m' < m → m < n → n < n' → N₀ ≤ n' →
    (Real.exp (Real.log n' ^ (2 / 3 + ε)) ≤ (m : ℝ) - m' ∨
      (Real.exp (Real.log n' ^ (2 / 3 + ε)) ≤ m' ∧
        Real.exp (Real.log n' ^ (2 / 3 + ε)) ≤ (n' : ℝ) - n)) →
    ∃ P : ℝ, 1 < P ∧
      ((n' : ℝ) ≤ Real.exp (Real.log P ^ (3 / 2 - ε / 10))) ∧
      (∀ a a' b b' : ℤ, ∀ j : ℕ, 1 ≤ j →
        |(a : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) → |(a' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
        |(b : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) → |(b' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
        |(a * m + a' * m' + b * n + b' * n' : ℝ)| ≤ P ^ j / Real.log P ^ (1000 : ℝ) ∨
          P ^ j * Real.log P ^ (1000 : ℝ) ≤ |(a * m + a' * m' + b * n + b' * n' : ℝ)|) ∧
      (P * Real.log P ^ (100 : ℝ) ≤ (m : ℝ) - m' ∨
        (P * Real.log P ^ (100 : ℝ) ≤ m' ∧ P * Real.log P ^ (100 : ℝ) ≤ (n' : ℝ) - n)) := by
  intro ε hε0 hε1
  have hX : Tendsto (fun L : ℝ => L ^ (2 / 3 + ε / 2 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  have hY : Tendsto (fun L : ℝ => 2 * L ^ (2 / 3 + ε / 2 : ℝ)) atTop atTop :=
    hX.const_mul_atTop two_pos
  have hy : ∀ᶠ y : ℝ in atTop, 4 * (81 * 11 * 300001) ≤ y ^ (9 / 20 : ℝ) ∧ 8 ≤ y ∧
      Real.log y ≤ 1 / 200 * y :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 20)).eventually_ge_atTop _).and
      ((eventually_ge_atTop 8).and (eventually_log_le (by norm_num)))
  have hE : ∀ᶠ L : ℝ in atTop, (1003 ≤ L ∧ Real.log L ≤ 1 / 10000 * L) ∧
      4 ≤ L ^ (ε / 2 : ℝ) ∧ (4 * (81 * 11 * 300001) ≤ (2 * L ^ (2 / 3 + ε / 2 : ℝ)) ^ (9 / 20 : ℝ) ∧
        8 ≤ 2 * L ^ (2 / 3 + ε / 2 : ℝ) ∧
        Real.log (2 * L ^ (2 / 3 + ε / 2 : ℝ)) ≤ 1 / 200 * (2 * L ^ (2 / 3 + ε / 2 : ℝ))) :=
    ((eventually_ge_atTop (1003 : ℝ)).and (eventually_log_le (by norm_num))).and
      (((tendsto_rpow_atTop (by positivity : (0 : ℝ) < ε / 2)).eventually_ge_atTop 4).and
        (hY.eventually hy))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hE
  refine ⟨Real.exp L₀, fun m m' n n' hm' hmn hnn hN hyp => ?_⟩
  have hn'pos : (0 : ℝ) < n' := lt_of_lt_of_le (Real.exp_pos _) hN
  have hLL : L₀ ≤ Real.log n' := (Real.le_log_iff_exp_le hn'pos).2 hN
  obtain ⟨⟨hL1, hLlog⟩, hL2, hbig, hY8, hlogY⟩ := hL₀ _ hLL
  set L : ℝ := Real.log n' with hLdef
  set X : ℝ := L ^ (2 / 3 + ε / 2 : ℝ) with hXdef
  have hL0 : 0 < L := by linarith
  have hXpos : 0 < X := by linarith
  have hlogX : Real.log X = (2 / 3 + ε / 2) * Real.log L := Real.log_rpow hL0 _
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hE4 : 1003 * Real.log (2 * X) ≤ 4 * L := by
    rw [Real.log_mul (by norm_num) hXpos.ne', hlogX]
    have h1 : (2 / 3 + ε / 2) * Real.log L ≤ 7 / 6 * Real.log L :=
      mul_le_mul_of_nonneg_right (by linarith) hlogL0
    linarith
  exact exists_good_scale_aux ε hε0 hε1 L X hXdef (by linarith) hL2 hbig hY8 (by linarith) hE4
    m m' n n' hm' hmn hnn rfl hyp

end Singmaster

end

section

namespace Singmaster

open scoped Real

theorem choose_lt_choose_succ {n r : ℕ} (hr : 2 * (r + 1) ≤ n) :
    n.choose r < n.choose (r + 1) := by
  have h := Nat.choose_succ_right_eq n r
  have hpos : 0 < n.choose r := Nat.choose_pos (by omega)
  by_contra hle
  push Not at hle
  have h1 : n.choose (r + 1) * (r + 1) ≤ n.choose r * (r + 1) := Nat.mul_le_mul_right _ hle
  have h3 : n.choose r * (r + 1) < n.choose r * (n - r) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hpos
  omega

theorem lt_of_choose_eq {n m n' m' : ℕ} (hm'1 : 1 ≤ m') (hm' : m' < m) (hmn : 2 * m ≤ n)
    (h : n.choose m = n'.choose m') : n < n' := by
  by_contra hle
  push Not at hle
  have h1 : n'.choose m' ≤ n.choose m' := Nat.choose_le_choose m' hle
  have h2 : n.choose m' ≤ n.choose (m - 1) :=
    choose_le_choose_of_le_half (by omega) (by omega)
  have h3 : n.choose (m - 1) < n.choose m := by
    have := choose_lt_choose_succ (n := n) (r := m - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  omega

theorem six_nonneg {m m' n n' : ℕ} (hmn : m ≤ n) (hm'n' : m' ≤ n') {N : ℝ}
    (h : Six (m : ℝ) m' n n' N) : 0 ≤ N := by
  have h1 : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have h2 : (m' : ℝ) ≤ n' := by exact_mod_cast hm'n'
  have h3 : (0 : ℝ) ≤ m := by positivity
  have h4 : (0 : ℝ) ≤ m' := by positivity
  have h5 : (0 : ℝ) ≤ n := by positivity
  have h6 : (0 : ℝ) ≤ n' := by positivity
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

theorem six_le {m m' n n' : ℕ} (hmn : m ≤ n) (hm'n' : m' ≤ n') (hnn' : n ≤ n') {N : ℝ}
    (h : Six (m : ℝ) m' n n' N) : N ≤ n' := by
  have h1 : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have h2 : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
  have h3 : (0 : ℝ) ≤ m := by positivity
  have h4 : (0 : ℝ) ≤ m' := by positivity
  have h5 : (m' : ℝ) ≤ n' := by exact_mod_cast hm'n'
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

theorem six_vec {m m' n n' N : ℝ} (h : Six m m' n n' N) :
    ∃ a a' b b' : ℤ, |a| ≤ 1 ∧ |a'| ≤ 1 ∧ |b| ≤ 1 ∧ |b'| ≤ 1 ∧
      N = a * m + a' * m' + b * n + b' * n' := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · exact ⟨-1, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp; ring⟩
  · exact ⟨0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · exact ⟨0, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · exact ⟨0, -1, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp; ring⟩
  · exact ⟨0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩

theorem six_pair_dich {m m' n n' B Q Λ' : ℝ}
    (hD : ∀ a a' b b' : ℤ, |(a : ℝ)| ≤ B → |(a' : ℝ)| ≤ B → |(b : ℝ)| ≤ B → |(b' : ℝ)| ≤ B →
      |(a : ℝ) * m + a' * m' + b * n + b' * n'| ≤ Q ∨
        Λ' ≤ |(a : ℝ) * m + a' * m' + b * n + b' * n'|)
    {N M : ℝ} (hN : Six m m' n n' N) (hM : Six m m' n n' M) {k l : ℤ}
    (hk : |(k : ℝ)| ≤ B / 2) (hl : |(l : ℝ)| ≤ B / 2) :
    |(k : ℝ) * N + l * M| ≤ Q ∨ Λ' ≤ |(k : ℝ) * N + l * M| := by
  obtain ⟨a₁, a₁', b₁, b₁', ha₁, ha₁', hb₁, hb₁', hNe⟩ := six_vec hN
  obtain ⟨a₂, a₂', b₂, b₂', ha₂, ha₂', hb₂, hb₂', hMe⟩ := six_vec hM
  have key : ∀ x y : ℤ, |x| ≤ 1 → |y| ≤ 1 → |((k * x + l * y : ℤ) : ℝ)| ≤ B := by
    intro x y hx hy
    have hx' : |(x : ℝ)| ≤ 1 := by exact_mod_cast hx
    have hy' : |(y : ℝ)| ≤ 1 := by exact_mod_cast hy
    push_cast
    calc |(k : ℝ) * x + l * y| ≤ |(k : ℝ) * x| + |(l : ℝ) * y| := abs_add_le _ _
      _ = |(k : ℝ)| * |(x : ℝ)| + |(l : ℝ)| * |(y : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ B / 2 * 1 + B / 2 * 1 := by
          gcongr
          · exact (abs_nonneg _).trans hk
          · exact (abs_nonneg _).trans hl
      _ = B := by ring
  have := hD (k * a₁ + l * a₂) (k * a₁' + l * a₂') (k * b₁ + l * b₂) (k * b₁' + l * b₂')
    (key _ _ ha₁ ha₂) (key _ _ ha₁' ha₂') (key _ _ hb₁ hb₂) (key _ _ hb₁' hb₂')
  have e : (k : ℝ) * N + l * M = ((k * a₁ + l * a₂ : ℤ) : ℝ) * m +
      ((k * a₁' + l * a₂' : ℤ) : ℝ) * m' + ((k * b₁ + l * b₂ : ℤ) : ℝ) * n +
      ((k * b₁' + l * b₂' : ℤ) : ℝ) * n' := by
    rw [hNe, hMe]; push_cast; ring
  rw [e]
  exact this

theorem rpow_three_halves {L : ℝ} (hL : 0 < L) : L ^ (3 / 2 : ℝ) = L * Real.sqrt L := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hL.le (by norm_num)]
  norm_num

theorem hBe8 {P : ℝ} (hP0 : 0 < P) {L : ℝ} (hL : 100 ≤ L) :
    8 * L ^ (1 / 100 : ℝ) * (P / L ^ (1000 : ℝ)) < P * L ^ (1000 : ℝ) := by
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
  have : 8 * L ^ (1 / 100 : ℝ) < L ^ (1000 : ℝ) * L ^ (1000 : ℝ) := by nlinarith
  nlinarith

theorem six_single_dich {m m' n n' B Q Λ' : ℝ} (hB : 2 ≤ B)
    (hD : ∀ a a' b b' : ℤ, |(a : ℝ)| ≤ B → |(a' : ℝ)| ≤ B → |(b : ℝ)| ≤ B → |(b' : ℝ)| ≤ B →
      |(a : ℝ) * m + a' * m' + b * n + b' * n'| ≤ Q ∨
        Λ' ≤ |(a : ℝ) * m + a' * m' + b * n + b' * n'|)
    {N : ℝ} (hN : Six m m' n n' N) (hN0 : 0 ≤ N) : N ≤ Q ∨ Λ' ≤ N := by
  have := six_pair_dich hD hN hN (k := 0) (l := 1) (by simp; linarith) (by simp; linarith)
  simpa [abs_of_nonneg hN0] using this

theorem distance_bound (hE : PrimeEquidistribution) :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N₀ : ℝ, ∀ n m n' m' : ℕ,
      1 ≤ m' → m' < m → 2 * m ≤ n → 2 * m' ≤ n' → n.choose m = n'.choose m' →
      N₀ ≤ n' →
      (m : ℝ) - m' < Real.exp (Real.log n' ^ (2 / 3 + ε)) ∧
        (Real.exp (Real.log n' ^ (2 / 3 + ε)) ≤ m' →
          (n' : ℝ) - n < Real.exp (Real.log n' ^ (2 / 3 + ε))) := by
  intro ε hε0 hε1
  have hη0 : 0 < ε / 20 := by positivity
  have hη1 : ε / 20 ≤ 1 / 4 := by linarith
  obtain ⟨N₀s, hscale⟩ := exists_good_scale ε hε0 hε1
  obtain ⟨NN0, hNN0, P₁a, hP1a⟩ := prop32_one hE hη0 hη1
  obtain ⟨P₁b, hP1b⟩ := prop32_two hE hη0 hη1
  set P₁ : ℝ := max P₁a (max P₁b (Real.exp 100000)) with hP₁def
  set Λ₁ : ℝ := max 1 (Real.log P₁) with hΛ₁
  refine ⟨max N₀s (Real.exp (Λ₁ ^ (3 / 2 : ℝ)) + 1), ?_⟩
  intro n m n' m' hm'1 hm'm h2m h2m' hc hN
  have hN₀s : N₀s ≤ n' := (le_max_left _ _).trans hN
  have hNbig : Real.exp (Λ₁ ^ (3 / 2 : ℝ)) + 1 ≤ n' := (le_max_right _ _).trans hN
  have hmn : m < n := by omega
  have hnn' : n < n' := lt_of_choose_eq hm'1 hm'm h2m hc
  have hm'n' : m' ≤ n' := by omega
  have hmR : (m' : ℝ) < m := by exact_mod_cast hm'm
  have hmnR : 2 * (m : ℝ) ≤ n := by exact_mod_cast h2m
  have hm'n'R : 2 * (m' : ℝ) ≤ n' := by exact_mod_cast h2m'
  have hnn'R : (n : ℝ) < n' := by exact_mod_cast hnn'
  by_contra hcon
  have hyp : Real.exp (Real.log n' ^ (2 / 3 + ε)) ≤ (m : ℝ) - m' ∨
      (Real.exp (Real.log n' ^ (2 / 3 + ε)) ≤ m' ∧
        Real.exp (Real.log n' ^ (2 / 3 + ε)) ≤ (n' : ℝ) - n) := by
    by_cases hA : (m : ℝ) - m' < Real.exp (Real.log n' ^ (2 / 3 + ε))
    · right
      by_contra hB
      apply hcon
      refine ⟨hA, fun h1 => ?_⟩
      by_contra h2
      exact hB ⟨h1, not_lt.1 h2⟩
    · left; exact not_lt.1 hA
  obtain ⟨P, hP1, hP2, hP3, hP4⟩ := hscale m m' n n' hm'm hmn hnn' hN₀s hyp
  have hP0 : 0 < P := by linarith
  have hPge : P₁ ≤ P := by
    by_contra hlt
    push Not at hlt
    have hlog : Real.log P < Real.log P₁ := Real.log_lt_log hP0 hlt
    have hLpos : 0 < Real.log P := Real.log_pos hP1
    have hLle : Real.log P ≤ Λ₁ := hlog.le.trans (le_max_right _ _)
    have h1 : Real.log P ^ (3 / 2 - ε / 10 : ℝ) ≤ Λ₁ ^ (3 / 2 : ℝ) :=
      calc Real.log P ^ (3 / 2 - ε / 10 : ℝ) ≤ Λ₁ ^ (3 / 2 - ε / 10 : ℝ) :=
            Real.rpow_le_rpow hLpos.le hLle (by linarith)
        _ ≤ Λ₁ ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith)
    have h2 : (n' : ℝ) ≤ Real.exp (Λ₁ ^ (3 / 2 : ℝ)) := hP2.trans (Real.exp_le_exp.2 h1)
    linarith
  have hPa : P₁a ≤ P := (le_max_left _ _).trans hPge
  have hPb : P₁b ≤ P := ((le_max_left _ _).trans (le_max_right _ _)).trans hPge
  have hPe : Real.exp 100000 ≤ P := ((le_max_right _ _).trans (le_max_right _ _)).trans hPge
  have hL5 : 100000 ≤ Real.log P := le_log_of_ge hP0 hPe
  obtain ⟨-, hL100, hBN, hW, hmain⟩ := hP1a P hPa
  obtain ⟨-, -, -, hmain2⟩ := hP1b P hPb
  have hL1 : (1 : ℝ) ≤ Real.log P := by linarith
  have hLp1000 : (1 : ℝ) < Real.log P ^ (1000 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hLp100 : (1 : ℝ) < Real.log P ^ (100 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hB8 : 8 ≤ Real.log P ^ (1 / 100 : ℝ) := by
    have : (4 : ℝ) ≤ NN0 := by exact_mod_cast hNN0
    linarith
  have hD1 : ∀ a a' b b' : ℤ, |(a : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
      |(a' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) → |(b : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
      |(b' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
      |(a : ℝ) * m + a' * m' + b * n + b' * n'| ≤ P / Real.log P ^ (1000 : ℝ) ∨
        P * Real.log P ^ (1000 : ℝ) ≤ |(a : ℝ) * m + a' * m' + b * n + b' * n'| := by
    intro a a' b b' h1 h2 h3 h4
    simpa only [pow_one] using hP3 a a' b b' 1 le_rfl h1 h2 h3 h4
  have hnn'le : n ≤ n' := hnn'.le
  have hexpN : ∀ N : ℝ, Six (m : ℝ) m' n n' N →
      N ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * (ε / 20))) := by
    intro N hN
    have h1 := six_le (by omega) hm'n' hnn'le hN
    have h2 : (3 : ℝ) / 2 - 2 * (ε / 20) = 3 / 2 - ε / 10 := by ring
    rw [h2]
    exact h1.trans hP2
  have hnonneg : ∀ N : ℝ, Six (m : ℝ) m' n n' N → 0 ≤ N :=
    fun N hN => six_nonneg (by omega) hm'n' hN
  have hH : ∀ N M : ℝ, Six (m : ℝ) m' n n' N → Six (m : ℝ) m' n n' M →
      ∀ k l : ℤ, |k| ≤ (NN0 : ℤ) → |l| ≤ (NN0 : ℤ) →
        |(k : ℝ) * N + l * M| ≤ P / Real.log P ^ (1000 : ℝ) ∨
          P * Real.log P ^ (1000 : ℝ) ≤ |(k : ℝ) * N + l * M| := by
    intro N M hN hM k l hk hl
    refine six_pair_dich hD1 hN hM ?_ ?_
    · have : |(k : ℝ)| ≤ NN0 := by exact_mod_cast hk
      linarith
    · have : |(l : ℝ)| ≤ NN0 := by exact_mod_cast hl
      linarith
  have hbound : ∀ (j : ℕ), 2 ≤ j → (j : ℝ) ≤ Real.log P ^ (99 : ℝ) → ∀ N M : ℝ,
      Six (m : ℝ) m' n n' N → Six (m : ℝ) m' n n' M →
      |cj P j N M| ≤ 400 / Real.log P ^ 2 := by
    intro j hj hjL N M hN hM
    refine hmain2 j N M hj hjL (hnonneg N hN) (hnonneg M hM) (hexpN N hN) (hexpN M hM)
      (six_single_dich (by linarith) hD1 hN (hnonneg N hN)) ?_
    have hDj : ∀ a a' b b' : ℤ, |(a : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
        |(a' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) → |(b : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
        |(b' : ℝ)| ≤ Real.log P ^ (1 / 100 : ℝ) →
        |(a : ℝ) * m + a' * m' + b * n + b' * n'| ≤ P ^ j / Real.log P ^ (1000 : ℝ) ∨
          P ^ j * Real.log P ^ (1000 : ℝ) ≤ |(a : ℝ) * m + a' * m' + b * n + b' * n'| :=
      fun a a' b b' h1 h2 h3 h4 => hP3 a a' b b' j (by omega) h1 h2 h3 h4
    exact six_single_dich (by linarith) hDj hM (hnonneg M hM)
  have hn' : (n' : ℝ) ≤ Real.exp (Real.log P * Real.sqrt (Real.log P)) := by
    refine hP2.trans (Real.exp_le_exp.2 ?_)
    rw [← rpow_three_halves (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have he : 0 < P / Real.log P ^ (1000 : ℝ) := by positivity
  have heG : P / Real.log P ^ (1000 : ℝ) < P * Real.log P ^ (100 : ℝ) := by
    calc P / Real.log P ^ (1000 : ℝ) ≤ P := div_le_self hP0.le hLp1000.le
      _ < P * Real.log P ^ (100 : ℝ) := by nlinarith
  refine distance_casework (m : ℝ) m' n n' (P / Real.log P ^ (1000 : ℝ))
    (P * Real.log P ^ (100 : ℝ)) (P * Real.log P ^ (1000 : ℝ)) (Real.log P ^ (1 / 100 : ℝ))
    (1 / 10000) (fun N M => cj P 1 N M) (by positivity) hmR (by linarith) (by linarith)
    hnn'R he heG hB8 (hBe8 hP0 hL100) (by norm_num) le_rfl hD1 hP4 ?_ ?_ ?_ ?_
  · intro N M hN hM h
    exact (hmain N M (hnonneg N hN) (hnonneg M hM) (hexpN N hN) (hexpN M hM)
      (hH N M hN hM)).1 h
  · intro N M hN hM h1 h2 a b ha hb haB hbB hab hm
    exact (hmain N M (hnonneg N hN) (hnonneg M hM) (hexpN N hN) (hexpN M hM)
      (hH N M hN hM)).2.1 h1 h2 a b ha hb haB hbB hab hm
  · intro N M hN hM h1 h2 hno
    exact (hmain N M (hnonneg N hN) (hnonneg M hM) (hexpN N hN) (hexpN M hM)
      (hH N M hN hM)).2.2 h1 h2 hno
  · intro N hN
    exact identity_bound hP0 hL5 (by omega) hm'n' hc hnn'le hn' hbound hN

end Singmaster

end

section

namespace Singmaster

open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable def truncLE (f : ArithmeticFunction ℝ) (y : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if (n : ℝ) ≤ y then f n else 0, by simp⟩

@[simp]
theorem truncLE_apply (f : ArithmeticFunction ℝ) (y : ℝ) (n : ℕ) :
    truncLE f y n = if (n : ℝ) ≤ y then f n else 0 :=
  rfl

theorem vaughan_identity (y z : ℝ) :
    (Λ : ArithmeticFunction ℝ) = truncLE Λ z + truncLE (μ : ArithmeticFunction ℝ) y * log -
      truncLE (μ : ArithmeticFunction ℝ) y * (ζ : ArithmeticFunction ℝ) * truncLE Λ z +
      ((μ : ArithmeticFunction ℝ) - truncLE (μ : ArithmeticFunction ℝ) y) *
        (ζ : ArithmeticFunction ℝ) * (Λ - truncLE Λ z) := by
  have h1 : (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = 1 :=
    coe_moebius_mul_coe_zeta
  rw [← vonMangoldt_mul_zeta]
  linear_combination (truncLE Λ z - Λ) * h1

theorem vonMangoldt_eq_vaughan (y z : ℝ) {n : ℕ} (hn : z < n) :
    Λ n = (truncLE (μ : ArithmeticFunction ℝ) y * log) n -
      (truncLE (μ : ArithmeticFunction ℝ) y * (ζ : ArithmeticFunction ℝ) * truncLE Λ z) n +
      (((μ : ArithmeticFunction ℝ) - truncLE (μ : ArithmeticFunction ℝ) y) *
        (ζ : ArithmeticFunction ℝ) * (Λ - truncLE Λ z)) n := by
  conv_lhs => rw [vaughan_identity y z]
  simp only [ArithmeticFunction.add_apply, sub_eq_add_neg, ArithmeticFunction.neg_apply,
    truncLE_apply, ite_eq_right (not_le.2 hn), zero_add]

end Singmaster

end

section

namespace Singmaster

open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable def winLen (P : ℝ) : ℝ := P / Real.log P ^ (100 : ℝ)

noncomputable def intWindow (P : ℝ) : Finset ℕ := Finset.Icc ⌈P⌉₊ ⌊P + winLen P⌋₊

noncomputable def phaseF (N M : ℝ) (j : ℕ) (t : ℝ) : ℝ := N / t + M / t ^ j

noncomputable def sizeF (P N M : ℝ) (j : ℕ) : ℝ := |N| / P + |M| / P ^ j

noncomputable def winSum (P N M : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) : ℂ :=
  ∑ n ∈ intWindow P, ((f n : ℝ) : ℂ) * eC (phaseF N M j n)

noncomputable def phaseInt (P N M : ℝ) (j : ℕ) : ℂ :=
  ∫ t in P..(P + winLen P), eC (phaseF N M j t)

theorem primeWindow_eq (P : ℝ) : primeWindow P = (intWindow P).filter Nat.Prime := rfl

noncomputable def vY (P : ℝ) : ℝ := P ^ (1 / 3 : ℝ)

noncomputable def vT1 (P : ℝ) : ArithmeticFunction ℝ :=
  truncLE (μ : ArithmeticFunction ℝ) (vY P) * ArithmeticFunction.log

noncomputable def vA (P : ℝ) : ArithmeticFunction ℝ :=
  truncLE (μ : ArithmeticFunction ℝ) (vY P) * truncLE Λ (vY P)

noncomputable def vB (P : ℝ) : ArithmeticFunction ℝ :=
  (μ : ArithmeticFunction ℝ) - truncLE (μ : ArithmeticFunction ℝ) (vY P)

noncomputable def vC (P : ℝ) : ArithmeticFunction ℝ :=
  (ζ : ArithmeticFunction ℝ) * (Λ - truncLE Λ (vY P))

def IntSumBound (ε A c B C P₁ : ℝ) : Prop :=
  ∀ (P X N M a b : ℝ) (j : ℕ), P₁ ≤ P → 2 ≤ j → (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) →
    |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) → |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) →
    P ^ (1 / 3 : ℝ) ≤ X → X ≤ P → X ≤ a → a ≤ b → b ≤ X + X / Real.log P ^ (100 : ℝ) →
    ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eC (N / n + M / (n : ℝ) ^ j)‖ ≤
      C * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-c) * Real.log P ^ (B * A) +
        X / Real.log P ^ A)

def PairBound (ε A c B C P₁ : ℝ) : Prop :=
  ∀ (P N M K a₁ b₁ : ℝ) (j k k' : ℕ), P₁ ≤ P → 2 ≤ j → (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) →
    |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) → |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) →
    P ^ (1 / 3 : ℝ) ≤ K → K ≤ P → K ≤ a₁ → a₁ ≤ b₁ →
    b₁ ≤ K * (1 + 1 / Real.log P ^ (100 : ℝ)) →
    P / (K * (1 + 1 / Real.log P ^ (100 : ℝ))) ≤ k → (k : ℝ) ≤ (P + winLen P) / K →
    P / (K * (1 + 1 / Real.log P ^ (100 : ℝ))) ≤ k' → (k' : ℝ) ≤ (P + winLen P) / K →
    ‖∑ m ∈ (Finset.Icc ⌈a₁⌉₊ ⌊b₁⌋₊).filter (fun m : ℕ =>
          P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P ∧
          P ≤ (m : ℝ) * k' ∧ (m : ℝ) * k' ≤ P + winLen P),
        eC (phaseF N M j ((m : ℝ) * k) - phaseF N M j ((m : ℝ) * k'))‖ ≤
      C * (K * (1 + sizeF P N M j / 4 * (|(k : ℝ) - k'| / (P / K))) ^ (-c) *
          Real.log P ^ (B * A) + K / Real.log P ^ A)

def BlockBound (ε A c B C₃ P₂ : ℝ) : Prop :=
  ∀ (P N M K : ℝ) (j m₀ m₁ : ℕ) (β γ : ℕ → ℂ), P₂ ≤ P → 2 ≤ j →
    (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) →
    |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) → |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) →
    1 ≤ sizeF P N M j → P ^ (1 / 3 : ℝ) ≤ K → K ≤ 2 * P ^ (2 / 3 : ℝ) → K ≤ m₀ →
    (m₁ : ℝ) - 1 ≤ K * (1 + 1 / Real.log P ^ (100 : ℝ)) →
    (∀ m, ‖β m‖ ≤ 1) → (∀ k, ‖γ k‖ ≤ 2 * Real.log P) →
    ‖∑ m ∈ Finset.Ico m₀ m₁, ∑ k ∈ Finset.Icc ⌈P / (K * (1 + 1 / Real.log P ^ (100 : ℝ)))⌉₊
        ⌊(P + winLen P) / K⌋₊,
      β m * γ k * (if P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P then
        eC (phaseF N M j ((m : ℝ) * k)) else 0)‖ ≤
      C₃ * (P / Real.log P ^ (100 : ℝ)) * Real.log P *
        ((1 + sizeF P N M j) ^ (-(c / 2)) * Real.log P ^ (B * A) + 1 / Real.log P ^ (A / 2))

theorem winLen_nonneg {P : ℝ} (hP : 1 ≤ P) : 0 ≤ winLen P :=
  div_nonneg (by linarith) (Real.rpow_nonneg (Real.log_nonneg hP) _)

theorem mem_intWindow {P : ℝ} (hP : 1 ≤ P) {n : ℕ} :
    n ∈ intWindow P ↔ P ≤ n ∧ (n : ℝ) ≤ P + winLen P := by
  have h0 : 0 ≤ P + winLen P := by linarith [winLen_nonneg hP]
  rw [intWindow, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff h0]

theorem winSum_mul {P : ℝ} (hP : 1 ≤ P) (N M : ℝ) (j : ℕ) (f g : ArithmeticFunction ℝ) :
    winSum P N M j (f * g) =
      ∑ m ∈ Finset.Icc 1 ⌊P + winLen P⌋₊, ∑ k ∈ Finset.Icc 1 ⌊P + winLen P⌋₊,
        ((f m * g k : ℝ) : ℂ) * (if P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P then
          eC (phaseF N M j ((m : ℝ) * k)) else 0) := by
  set b := ⌊P + winLen P⌋₊ with hb
  have h0 : 0 ≤ P + winLen P := by linarith [winLen_nonneg hP]
  rw [← Finset.sum_product']
  have hrhs : ∑ x ∈ Finset.Icc 1 b ×ˢ Finset.Icc 1 b,
      ((f x.1 * g x.2 : ℝ) : ℂ) * (if P ≤ (x.1 : ℝ) * x.2 ∧ (x.1 : ℝ) * x.2 ≤ P + winLen P then
        eC (phaseF N M j ((x.1 : ℝ) * x.2)) else 0) =
      ∑ x ∈ (Finset.Icc 1 b ×ˢ Finset.Icc 1 b).filter (fun x : ℕ × ℕ => x.1 * x.2 ∈ intWindow P),
        ((f x.1 * g x.2 : ℝ) : ℂ) * eC (phaseF N M j ((x.1 : ℝ) * x.2)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x.1 * x.2 ∈ intWindow P
    · have := (mem_intWindow hP).1 hx
      push_cast at this
      simp only [hx, this, and_self, ↓reduceIte]
    · have hx' : ¬ (P ≤ (x.1 : ℝ) * x.2 ∧ (x.1 : ℝ) * x.2 ≤ P + winLen P) := by
        intro h
        exact hx ((mem_intWindow hP).2 (by push_cast; exact h))
      simp only [hx, hx', ↓reduceIte, mul_zero]
  rw [hrhs, ← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 * x.2)
    (t := intWindow P) (fun x hx => (Finset.mem_filter.1 hx).2)]
  unfold winSum
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := by
    have := ((mem_intWindow hP).1 hn).1
    have h1 : (0 : ℝ) < n := by linarith
    exact_mod_cast h1
  have hnb : n ≤ b := by
    have := ((mem_intWindow hP).1 hn).2
    rw [hb]
    exact Nat.le_floor this
  have hfib : ((Finset.Icc 1 b ×ˢ Finset.Icc 1 b).filter
      (fun x : ℕ × ℕ => x.1 * x.2 ∈ intWindow P)).filter (fun x : ℕ × ℕ => x.1 * x.2 = n) =
      Nat.divisorsAntidiagonal n := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨⟨_, _⟩, h⟩
      exact ⟨h, by omega⟩
    · rintro ⟨h, hne⟩
      have hx1 : x.1 ≠ 0 := fun h0 => by simp [h0] at h; omega
      have hx2 : x.2 ≠ 0 := fun h0 => by simp [h0] at h; omega
      have h1 : x.1 ≤ n := h ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hx2)
      have h2 : x.2 ≤ n := h ▸ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hx1)
      exact ⟨⟨⟨⟨Nat.pos_of_ne_zero hx1, by omega⟩, Nat.pos_of_ne_zero hx2, by omega⟩, h ▸ hn⟩, h⟩
  rw [hfib, ArithmeticFunction.mul_apply]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hx
  have : (x.1 : ℝ) * x.2 = n := by exact_mod_cast hx.1
  rw [this]

end Singmaster

end

section

namespace Singmaster

theorem intSumBound_of_expSum (hX : ExpSumIntegersEstimate) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : ℝ, 1 ≤ A →
      ∃ C P₁ : ℝ, 1 ≤ C ∧ 8 ≤ P₁ ∧ IntSumBound ε A c B C P₁ := by
  obtain ⟨c₀, hc₀, B, hB, H⟩ := hX
  refine ⟨min c₀ (1 / 2), lt_min hc₀ (by norm_num), min_le_right _ _, B, hB,
    fun ε hε0 hε1 A hA => ?_⟩
  obtain ⟨C₀, hC₀⟩ := H ε hε0 hε1 A hA 6 (by norm_num)
  refine ⟨max 1 (|C₀| * 3 ^ A), 8, le_max_left _ _, le_rfl, ?_⟩
  intro P X N M a b j hP hj2 hj hN hM hX1 hXP hXa hab hb
  have hP0 : 0 < P := by linarith
  have hℓ : 0 < Real.log P := Real.log_pos (by linarith)
  have hX2 : 2 ≤ X := by
    refine le_trans ?_ hX1
    calc (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := by
          rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ P ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) hP (by norm_num)
  have hX0 : 0 < X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogX1 : Real.log P / 3 ≤ Real.log X := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hP0 _) hX1
    rw [Real.log_rpow hP0] at h
    linarith
  have hlogX2 : Real.log X ≤ Real.log P := Real.log_le_log hX0 hXP

  have hs : (0 : ℝ) ≤ 3 / 2 - ε := by linarith
  have hj' : (j : ℝ) ≤ 6 * Real.log X ^ (1 / 2 : ℝ) := by
    have h1 : (Real.log P / 3) ^ (1 / 2 : ℝ) ≤ Real.log X ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hlogX1 (by norm_num)
    have h2 : Real.log P ^ (1 / 2 : ℝ) ≤ 3 * (Real.log P / 3) ^ (1 / 2 : ℝ) := by
      rw [Real.div_rpow hℓ.le (by norm_num)]
      have h3 : (1 : ℝ) ≤ 3 ^ (1 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
      have h4 : (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 := by
        calc (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 3 := Real.rpow_one 3
      have h5 : 0 < Real.log P ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hℓ _
      have h6 : 0 < (3 : ℝ) ^ (1 / 2 : ℝ) := by positivity
      rw [mul_div_assoc', le_div_iff₀ h6]
      nlinarith
    linarith
  have h3s : (3 : ℝ) ^ (3 / 2 : ℝ) ≤ 6 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    have : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  have hpow : Real.log P ^ (3 / 2 - ε) ≤ 6 * Real.log X ^ (3 / 2 - ε) := by
    have h1 : (Real.log P / 3) ^ (3 / 2 - ε) ≤ Real.log X ^ (3 / 2 - ε) :=
      Real.rpow_le_rpow (by linarith) hlogX1 hs
    have h2 : Real.log P ^ (3 / 2 - ε) = 3 ^ (3 / 2 - ε) * (Real.log P / 3) ^ (3 / 2 - ε) := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      congr 1
      ring
    have h4 : (3 : ℝ) ^ (3 / 2 - ε) ≤ 6 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans h3s
    have h5 : 0 ≤ (Real.log P / 3) ^ (3 / 2 - ε) := Real.rpow_nonneg (by linarith) _
    rw [h2]
    nlinarith
  have hN' : |N| ≤ Real.exp (6 * Real.log X ^ (3 / 2 - ε)) := hN.trans (Real.exp_le_exp.2 hpow)
  have hM' : |M| ≤ Real.exp (6 * Real.log X ^ (3 / 2 - ε)) := hM.trans (Real.exp_le_exp.2 hpow)
  have hb' : b ≤ X + X / Real.log X ^ (100 : ℝ) := by
    refine hb.trans (add_le_add le_rfl (div_le_div_of_nonneg_left hX0.le
      (Real.rpow_pos_of_pos hlX (100 : ℝ)) (Real.rpow_le_rpow hlX.le hlogX2 (by norm_num))))
  have hmain := hC₀ X N M a b j hX2 hj2 hj' hN' hM' hXa hab hb'
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hsum : ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eC (N / n + M / (n : ℝ) ^ j) =
      ∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (N / n + M / (n : ℝ) ^ j) := by
    refine Finset.sum_nbij (fun n : ℕ => (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      rw [← Int.natCast_ceil_eq_ceil ha0, ← Int.natCast_floor_eq_floor hb0]
      exact ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩
    · intro n _ m _ h
      exact Nat.cast_injective h
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm
      have hm0 : 0 ≤ m := by
        have : (0 : ℤ) < ⌈a⌉ := Int.ceil_pos.2 (by linarith)
        omega
      refine ⟨m.toNat, ?_, Int.toNat_of_nonneg hm0⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]
      rw [← Int.natCast_ceil_eq_ceil ha0, ← Int.natCast_floor_eq_floor hb0] at hm
      omega
    · intro n _
      simp
  rw [hsum]
  refine hmain.trans ?_
  have hF : 0 ≤ |N| / X + |M| / X ^ j := by positivity
  have h1 : (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ (1 / 2))) ≥
      (1 + (|N| / X + |M| / X ^ j)) ^ (-c₀) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [min_le_left c₀ (1 / 2)])
  have h2 : Real.log X ^ (B * A) ≤ Real.log P ^ (B * A) :=
    Real.rpow_le_rpow hlX.le hlogX2 (by positivity)
  have h3 : Real.log P ^ A ≤ 3 ^ A * Real.log X ^ A := by
    have : (Real.log P / 3) ^ A ≤ Real.log X ^ A :=
      Real.rpow_le_rpow (by linarith) hlogX1 (by linarith)
    rw [Real.div_rpow hℓ.le (by norm_num)] at this
    have h6 : 0 < (3 : ℝ) ^ A := by positivity
    rw [div_le_iff₀ h6] at this
    linarith
  have h4 : X / Real.log X ^ A ≤ 3 ^ A * X / Real.log P ^ A := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlX _) (Real.rpow_pos_of_pos hℓ _)]
    nlinarith [hX0]
  have hu : 0 ≤ X * (1 + (|N| / X + |M| / X ^ j)) ^ (-c₀) * Real.log X ^ (B * A) := by positivity
  have hCC : |C₀| ≤ max 1 (|C₀| * 3 ^ A) := by
    refine le_trans ?_ (le_max_right _ _)
    have : (1 : ℝ) ≤ 3 ^ A := Real.one_le_rpow (by norm_num) (by linarith)
    nlinarith [abs_nonneg C₀]
  have hCC3 : |C₀| * 3 ^ A ≤ max 1 (|C₀| * 3 ^ A) := le_max_right _ _
  calc C₀ * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-c₀) * Real.log X ^ (B * A) +
        X / Real.log X ^ A)
      ≤ |C₀| * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ (1 / 2))) * Real.log P ^ (B * A) +
        3 ^ A * X / Real.log P ^ A) := by
        refine mul_le_mul (le_abs_self C₀) ?_ (by positivity) (abs_nonneg _)
        refine add_le_add ?_ h4
        gcongr
    _ = |C₀| * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ (1 / 2))) * Real.log P ^ (B * A)) +
        |C₀| * 3 ^ A * (X / Real.log P ^ A) := by ring
    _ ≤ max 1 (|C₀| * 3 ^ A) * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ (1 / 2))) *
          Real.log P ^ (B * A)) +
        max 1 (|C₀| * 3 ^ A) * (X / Real.log P ^ A) := by
        gcongr
    _ = _ := by ring

end Singmaster

end

section

namespace Singmaster

open Set intervalIntegral MeasureTheory
open scoped Real

private theorem osc_core {P : ℝ} (hP0 : 0 < P) (hP : 4 ≤ Real.log P) {k : ℕ} (hk1 : 1 ≤ k)
    (hjL : ((k + 1 : ℕ) : ℝ) ≤ Real.log P ^ (99 : ℝ)) (N M s : ℝ) (hs1 : 1 ≤ s)
    (hF : s ^ 2 ≤ |N| / P + |M| / P ^ (k + 1)) :
    ‖∫ t in P..(P + P / Real.log P ^ (100 : ℝ)), eC (N / t + M / t ^ (k + 1))‖ ≤ 36 * P / s := by
  have hP1 := osc_one_lt hP0 hP
  have hL0 : 0 < Real.log P := by linarith
  have hD1 : 1 ≤ Real.log P ^ (100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hX0 : 0 ≤ P / Real.log P ^ (100 : ℝ) := by positivity
  have hXP : P / Real.log P ^ (100 : ℝ) ≤ P := div_le_self hP0.le hD1
  have hs0 : 0 < s := by linarith
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hPk : 0 < P ^ k := pow_pos hP0 k
  set v : ℝ := |M| / P ^ k with hv
  have hv0 : 0 ≤ v := by positivity
  have hMv : |M| = v * P ^ k := by rw [hv]; field_simp
  have hFP : (|N| / P + |M| / P ^ (k + 1)) * P = |N| + v := by
    rw [hv]; field_simp; ring
  have hFP' : s ^ 2 * P ≤ |N| + v := by
    rw [← hFP]; exact mul_le_mul_of_nonneg_right hF hP0.le
  have hss : s ≤ s ^ 2 := by nlinarith
  by_cases hcase : 2 * ((k : ℝ) + 1) * v ≤ |N|
  ·
    have h4v : 4 * v ≤ |N| := by nlinarith
    have hN : 4 * P * s ≤ 5 * |N| := by nlinarith
    have hNpos : 0 < |N| := by nlinarith
    have hT : 0 < |N| / 2 := by positivity
    have hU := osc_U (a := P) (b := P + P / Real.log P ^ (100 : ℝ)) hP1.le le_rfl
      (by linarith) (by linarith) k N M (|N| / 2) hT (by
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have htk : P ^ k ≤ t ^ k := pow_le_pow_left₀ hP0.le ht.1 k
      have htk0 : 0 < t ^ k := pow_pos ht0 k
      have h1 : |((k : ℝ) + 1) * M / t ^ k| ≤ ((k : ℝ) + 1) * v := by
        rw [abs_div, abs_mul, abs_of_pos htk0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1),
          hv, mul_div_assoc']
        refine div_le_div_of_nonneg_left (by positivity) hPk htk
      have h2 : |N| - |((k : ℝ) + 1) * M / t ^ k| ≤ |oscH k N M t| := by
        unfold oscH
        have := abs_sub_abs_le_abs_sub N (-(((k : ℝ) + 1) * M / t ^ k))
        rw [sub_neg_eq_add, abs_neg] at this
        exact this
      linarith)
    refine hU.trans ?_
    rw [div_le_div_iff₀ hT hs0]
    nlinarith [mul_pos hP0 hs0, mul_pos hP0 hNpos]
  ·
    push Not at hcase
    have hFP2 : (2 / 5 : ℝ) * (s ^ 2 * P) ≤ ((k : ℝ) + 1) * k * v := by
      have h1 : (2 : ℝ) * (2 * k + 3) ≤ 5 * (((k : ℝ) + 1) * k) := by nlinarith
      nlinarith
    have key : ∀ t ∈ Icc P (P + P / Real.log P ^ (100 : ℝ)),
        s ^ 2 / 5 * t ^ (k + 1) ≤ ((k : ℝ) + 1) * k * |M| := by
      intro t ht
      have hp := osc_pow_le hP0 hP hjL ht.1 ht.2
      have h3 : s ^ 2 / 5 * t ^ (k + 1) ≤ s ^ 2 / 5 * (2 * P ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      have h4 : s ^ 2 / 5 * (2 * P ^ (k + 1)) = (2 / 5 : ℝ) * (s ^ 2 * P) * P ^ k := by ring
      have h5 : (2 / 5 : ℝ) * (s ^ 2 * P) * P ^ k ≤ ((k : ℝ) + 1) * k * v * P ^ k :=
        mul_le_mul_of_nonneg_right hFP2 hPk.le
      rw [hMv]
      linarith
    have hT : 0 < P * s := by positivity
    have hμ : 0 < s ^ 2 / 5 := by positivity
    refine (osc_cut hP1.le le_rfl (by linarith) (by linarith) k N M (P * s) (s ^ 2 / 5) hT hμ
      ?_).trans ?_
    · rcases le_or_gt 0 M with hM0 | hM0
      · right
        intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have := key t ht
        rw [abs_of_nonneg hM0] at this
        unfold oscH'
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ (pow_pos ht0 _)]
        linarith
      · left
        intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have := key t ht
        rw [abs_of_neg hM0] at this
        unfold oscH'
        have e : -(((k : ℝ) + 1) * k * M) / t ^ (k + 1) =
            (((k : ℝ) + 1) * k * -M) / t ^ (k + 1) := by ring
        rw [e, le_div_iff₀ (pow_pos ht0 _)]
        linarith
    · have : 16 * P ^ 2 / (P * s) + 4 * (P * s) / (s ^ 2 / 5) = 36 * P / s := by
        field_simp; ring
      rw [this]

theorem bigF_integral (A : ℝ) :
    ∃ T C P₁ : ℝ, 0 ≤ T ∧ 0 ≤ C ∧ ∀ (P N M : ℝ) (j : ℕ), P₁ ≤ P → 2 ≤ j →
      (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) → Real.log P ^ T ≤ sizeF P N M j →
      ‖phaseInt P N M j‖ ≤ C * P / Real.log P ^ A := by
  refine ⟨2 * max A 0, 36, Real.exp 4, by positivity, by norm_num, ?_⟩
  intro P N M j hP hj hjL hF
  have hP0 : 0 < P := lt_of_lt_of_le (Real.exp_pos 4) hP
  have hlog : 4 ≤ Real.log P := by
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ Real.log P := Real.log_le_log (Real.exp_pos 4) hP
  have hL1 : 1 ≤ Real.log P := by linarith
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hjL' : ((k + 1 : ℕ) : ℝ) ≤ Real.log P ^ (99 : ℝ) :=
    hjL.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
  have hs1 : 1 ≤ Real.log P ^ max A 0 := Real.one_le_rpow hL1 (le_max_right _ _)
  have hs2 : (Real.log P ^ max A 0) ^ 2 = Real.log P ^ (2 * max A 0) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
    ring_nf
  have hcore := osc_core hP0 hlog hk1 hjL' N M (Real.log P ^ max A 0) hs1
    (by rw [hs2]; exact hF)
  unfold phaseInt phaseF winLen
  refine hcore.trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _))

end Singmaster

end

section

namespace Singmaster

open Real Filter Asymptotics

theorem exp_neg_log_recip_isLittleO {d : ℝ} (hd : 0 < d) {c : ℝ} (hc : 0 < c) (A : ℝ) :
    (fun x : ℝ => Real.exp (-c * Real.log x ^ (1 / d : ℝ))) =o[atTop]
      fun x => (Real.log x ^ A)⁻¹ := by
  have hv : Tendsto (fun x : ℝ => Real.log x ^ (1 / d : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_log_atTop
  have h0 : Tendsto (fun v : ℝ => v ^ (d * A) / Real.exp (c * v)) atTop (nhds 0) :=
    (isLittleO_rpow_exp_pos_mul_atTop (d * A) hc).tendsto_div_nhds_zero
  have h1 := h0.comp hv
  rw [isLittleO_iff_tendsto']
  · refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog : 0 < Real.log x := Real.log_pos hx
    simp only [Function.comp_apply, div_inv_eq_mul]
    rw [← Real.rpow_mul hlog.le, show (1 / d : ℝ) * (d * A) = A by field_simp, div_eq_mul_inv,
      ← Real.exp_neg, neg_mul, mul_comm]
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx h
    have hlog : 0 < Real.log x := Real.log_pos hx
    exact absurd h (inv_ne_zero (Real.rpow_pos_of_pos hlog A).ne')

theorem exp_neg_sqrt_log_isLittleO {c : ℝ} (hc : 0 < c) (A : ℝ) :
    (fun x : ℝ => Real.exp (-c * Real.log x ^ (1 / 2 : ℝ))) =o[atTop]
      fun x => (Real.log x ^ A)⁻¹ :=
  exp_neg_log_recip_isLittleO (d := 2) (by norm_num) hc A

theorem abs_psi_sub_self_le {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ C * x / Real.log x ^ A := by
  obtain ⟨c, hc, hO⟩ := LixiangAnalyticNumberTheory.PrimeDistribution.psi_sub_id_isBigO_exp
  simp only [Real.sqrt_eq_rpow] at hO
  have hO' : (fun x : ℝ => Chebyshev.psi x - x) =O[atTop]
      fun x => x * (Real.log x ^ A)⁻¹ :=
    hO.trans ((isBigO_refl (fun x : ℝ => x) atTop).mul
      (exp_neg_sqrt_log_isLittleO hc A).isBigO)
  obtain ⟨C₀, hC₀⟩ := hO'.bound
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (hC₀.and (eventually_ge_atTop (2 : ℝ)))
  set K : ℝ := Real.log 4 + 4 with hK_def
  have hK : ∀ y : ℝ, 0 ≤ y → Chebyshev.psi y ≤ K * y := fun y hy =>
    Chebyshev.psi_le_const_mul_self hy

  refine ⟨max C₀ ((|K| + 1) * Real.log x₀ ^ A), fun x hx => ?_⟩
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hlog A
  have hx0 : 0 < x := by linarith
  rcases le_or_gt x₀ x with hxx | hxx
  · have h := (hx₀ x hxx).1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hx0,
      abs_of_pos hlogA] at h
    calc |Chebyshev.psi x - x| ≤ C₀ * (x * (Real.log x ^ A)⁻¹) := h
      _ = C₀ * x / Real.log x ^ A := by ring
      _ ≤ max C₀ ((|K| + 1) * Real.log x₀ ^ A) * x / Real.log x ^ A := by
          gcongr; exact le_max_left _ _
  · have hpsi0 : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
    have hpsi : Chebyshev.psi x ≤ |K| * x := (hK x hx0.le).trans (by gcongr; exact le_abs_self K)
    have hlogle : Real.log x ^ A ≤ Real.log x₀ ^ A :=
      Real.rpow_le_rpow hlog.le (Real.log_le_log hx0 hxx.le) hA
    calc |Chebyshev.psi x - x| ≤ (|K| + 1) * x := by
          rw [abs_le]; constructor <;> nlinarith [abs_nonneg K]
      _ = (|K| + 1) * x * Real.log x ^ A / Real.log x ^ A := by field_simp
      _ ≤ (|K| + 1) * x * Real.log x₀ ^ A / Real.log x ^ A := by gcongr
      _ = (|K| + 1) * Real.log x₀ ^ A * x / Real.log x ^ A := by ring
      _ ≤ max C₀ ((|K| + 1) * Real.log x₀ ^ A) * x / Real.log x ^ A := by
          gcongr; exact le_max_right _ _

end Singmaster

end

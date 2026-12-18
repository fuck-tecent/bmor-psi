import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders
import Conjectures.Goldbach.AlreadSlopeTwo.LatticeRules
import Conjectures.Goldbach.AlreadSlopeTwo.ScaleBounds4

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 迭代多项式的消失条件，寻找使零空间中各式同时消失的素数。 -/

section -- P.M34170
open scoped BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
/-- 证明 k < 2 ^ k。 -/ theorem addLeFactorial_6 (k : ℕ) : k < 2 ^ k := Nat.lt_two_pow_self
/-- 用多项式估计证明乘方的比较关系。 -/ theorem mulLePow_77 : ∀ k : ℕ, k * k ≤ 2 * 2 ^ k
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | k + 4 => by
    have ih := mulLePow_77 (k + 3)
    rw [pow_succ]
    nlinarith
/-- 逐步推得 a * 3 ^ (k * k) + b < 2 ^ 2 ^ (k + 4)。 -/ theorem powStrictBound_92 (k a b : ℕ) (hk : 1 ≤ k) (ha : a ≤ 1024 * (2 ^ k) ^ 3)
    (hb : b ≤ 1024 * (2 ^ k) ^ 6) : a * 3 ^ (k * k) + b < 2 ^ 2 ^ (k + 4) := by
  have hw2Aux : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hkkImpl := mulLePow_77 k
  have hP : 3 ^ (k * k) ≤ 2 ^ (4 * 2 ^ k) := by
    calc 3 ^ (k * k) ≤ 4 ^ (k * k) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * (k * k)) := by rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPowEq_11 : (2 ^ k) ^ 3 ≤ 2 ^ (4 * 2 ^ k) := by
    calc (2 ^ k) ^ 3 ≤ (2 ^ 2 ^ k) ^ 3 := Nat.pow_le_pow_left (addLeFactorial_6 _).le _
      _ = 2 ^ (2 ^ k * 3) := by rw [pow_mul]
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hY : 256 ≤ 2 ^ (4 * 2 ^ k) := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL : 2 ^ 2 ^ (k + 4) = (2 ^ (4 * 2 ^ k)) ^ 4 := by
    rw [← pow_mul]; congr 1; rw [pow_add]; ring
  rw [hL]
  set Y := 2 ^ (4 * 2 ^ k) with hAlgebraMapEqAeval
  set w := 2 ^ k with hw
  have h1 : a * 3 ^ (k * k) ≤ 1024 * Y ^ 2 := by
    calc a * 3 ^ (k * k) ≤ (1024 * w ^ 3) * Y := Nat.mul_le_mul ha hP
      _ ≤ (1024 * Y) * Y := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hPowEq_11) le_rfl
      _ = 1024 * Y ^ 2 := by ring
  have h2 : b ≤ 1024 * Y ^ 2 := by
    calc b ≤ 1024 * w ^ 6 := hb
      _ = 1024 * (w ^ 3) ^ 2 := by ring
      _ ≤ 1024 * Y ^ 2 := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hPowEq_11 2)
  have h3 : 2048 * Y ^ 2 < Y ^ 4 := by
    have h4 : 65536 ≤ Y ^ 2 := by nlinarith
    have : Y ^ 4 = Y ^ 2 * Y ^ 2 := by ring
    rw [this]; nlinarith
  linarith
/-- 求出 intermediateFieldAux_2 k s 的等价表达式。 -/ theorem intermediateFieldEqPow (k s : ℕ) (hk : 1 ≤ k) :
    intermediateFieldAux_2 k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have hk0Aux : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : eCImpl k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold eCImpl; field_simp
  unfold intermediateFieldAux_2 mvPolyBound mvPolyGt
  rw [if_neg one_ne_zero, hr, div_pow, one_pow]
  unfold eCImpl
  push_cast
  field_simp
  ring
/-- 以 2 ^ (4 * k ^ 2 + 10 * k + 11) 为上界。 -/ theorem powBoundAux_1666 (k s : ℕ) (hs : s ≤ k) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
  have hw := (addLeFactorial_6 k).le
  have h4 : k ^ 4 ≤ 2 ^ (4 * k) := by
    calc k ^ 4 ≤ (2 ^ k) ^ 4 := Nat.pow_le_pow_left hw 4
      _ = 2 ^ (4 * k) := by rw [← pow_mul, mul_comm]
  have h2 : k ^ 2 + k ≤ 2 ^ (2 * k + 1) := by
    have ha : k ^ 2 ≤ 2 ^ (2 * k) := by
      calc k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hw 2
        _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hb : k ≤ 2 ^ (2 * k) := hw.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc k ^ 2 + k ≤ 2 * 2 ^ (2 * k) := by omega
      _ = 2 ^ (2 * k + 1) := by rw [pow_succ]; ring
  have h12 : 12 * k ^ 4 ≤ 2 ^ (4 * k + 4) := by
    calc 12 * k ^ 4 ≤ 16 * 2 ^ (4 * k) := by omega
      _ = 2 ^ (4 * k + 4) := by rw [pow_add]; ring
  have hValEq_11 : (12 * k ^ 4) ^ (s - 1) ≤ 2 ^ ((4 * k + 4) * k) := by
    rw [pow_mul]
    calc (12 * k ^ 4) ^ (s - 1) ≤ (2 ^ (4 * k + 4)) ^ (s - 1) := Nat.pow_le_pow_left h12 _
      _ ≤ (2 ^ (4 * k + 4)) ^ k := Nat.pow_le_pow_right (by positivity) (by omega)
  calc 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)
      ≤ 2 ^ 10 * 2 ^ (4 * k) * 2 ^ (2 * k + 1) * 2 ^ ((4 * k + 4) * k) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h4) h2) hValEq_11
    _ = 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
/-- 逐步推得乘方的比较关系。 -/ theorem powBoundAux_163 (k s : ℕ) (hk : 1 ≤ k) : 2 ≤ 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3
/-- 求出 intermediateFieldAux_7 k s 的等价表达式。 -/ theorem powEq_58 (k s : ℕ) (hk : 1 ≤ k) :
    intermediateFieldAux_7 k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold intermediateFieldAux_7
  rw [intermediateFieldEqPow k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]
/-- 给出 gBA d n k s 的上界。 -/ theorem powBoundAux_1110 (d n k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    gBA d n k s ≤ 2 ^ ((k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k)) := by
  have h1 : gBA d n k s ≤ arTuple4 (k * k) (intermediateFieldAux_7 k s) :=
    powBoundLeTrans.1 (n * d) (k * k) (intermediateFieldAux_7 k s) (intermediateFieldAux_7 k s) (Nat.mul_le_mul hn hd) le_rfl
  have h2 := powBoundLeTrans.2 (k * k) (intermediateFieldAux_7 k s)
  have hX := powBoundAux_1666 k s hs
  have hw := (addLeFactorial_6 k).le
  have h3 : 8 * intermediateFieldAux_7 k s + 8 ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4) := by
    rw [powEq_58 k s hk]
    have hA : k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := by
      rw [pow_add]; exact Nat.mul_le_mul hw hX
    have hAddEqAddMem : 1 ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := Nat.one_le_two_pow
    have hE : 2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4) = 16 * 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := by
      rw [pow_add]; ring
    omega
  calc gBA d n k s ≤ (8 * intermediateFieldAux_7 k s + 8) ^ 3 ^ (k * k) := h1.trans h2
    _ ≤ (2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4)) ^ 3 ^ (k * k) := Nat.pow_le_pow_left h3 _
    _ = _ := by rw [← pow_mul]
/-- 分情况证明 intermediateFieldIoc_2 k s 0 < 1。 -/ theorem oneStrictBound_12 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : intermediateFieldIoc_2 k s 0 < 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0Aux : (0 : ℝ) < k := by linarith
  have hq : 0 < mvPolyGt k := by unfold mvPolyGt; positivity
  have hreImpl : eCImpl k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold eCImpl; field_simp
  have hr0 : 0 ≤ eCImpl k / (k : ℝ) ^ 2 := by rw [hreImpl]; positivity
  have hPowLeT_2 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    calc (k : ℝ) = k * 1 := by ring
      _ ≤ k * (k : ℝ) ^ 3 := by gcongr; exact one_le_pow₀ hk'
      _ = (k : ℝ) ^ 4 := by ring
  have hr1 : eCImpl k / (k : ℝ) ^ 2 ≤ 1 := by
    rw [hreImpl, div_le_one (by positivity)]; linarith
  have hMulNonneg : (k : ℝ) * (eCImpl k / (k : ℝ) ^ 2) ≤ 1 / 12 := by
    rw [hreImpl, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have htermA : ∀ i ∈ Finset.Ioc 0 s, mvPolyBound k s i ≤ 1 / (4 * mvPolyGt k) * (eCImpl k / (k : ℝ) ^ 2 + if i = s then 1 else 0) := by
    intro i hi
    rw [Finset.mem_Ioc] at hi
    unfold mvPolyBound
    rw [if_neg (by omega)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : i = s
    · subst h; simp [hr0]
    · rw [if_neg h, add_zero]
      exact pow_le_of_le_one hr0 hr1 (by omega)
  have hsum : ∑ i ∈ Finset.Ioc 0 s, mvPolyBound k s i ≤ 1 / (4 * mvPolyGt k) * (k * (eCImpl k / (k : ℝ) ^ 2) + 1) := by
    refine (Finset.sum_le_sum htermA).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, Finset.sum_ite_eq']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs' : ((s - 0 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - 0 ≤ k)
    rw [nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hs' hr0
    split_ifs <;> linarith
  have intermediateFieldAdjoin_53 : intermediateFieldAux_2 k s ≤ 1 / 2 := by
    rw [intermediateFieldEqPow k s hk]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast powBoundAux_163 k s hk
  have hqs : mvPolyGt k * ∑ i ∈ Finset.Ioc 0 s, mvPolyBound k s i ≤ (k * (eCImpl k / (k : ℝ) ^ 2) + 1) / 4 := by
    calc _ ≤ mvPolyGt k * (1 / (4 * mvPolyGt k) * (k * (eCImpl k / (k : ℝ) ^ 2) + 1)) := mul_le_mul_of_nonneg_left hsum hq.le
      _ = _ := by field_simp
  unfold intermediateFieldIoc_2
  linarith
/-- 给出 arTuple k s s 的上界。 -/ theorem powBoundAux_1584 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) :
    arTuple k s s ≤ (2 : ℝ) ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := by
  have hk0Aux : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * eCImpl k) = 4 * (k : ℝ) ^ 4 := by unfold eCImpl; field_simp; ring
  have hc : mvPolyBound k s 1 * eCImpl k = 20 * (k : ℝ) ^ 2 * intermediateFieldAux_2 k s := by unfold intermediateFieldAux_2; field_simp
  have hXPos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    have := powBoundAux_163 k s hk
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  unfold arTuple
  rw [he, hc, intermediateFieldEqPow k s hk]
  have h1 : (4 * (k : ℝ) ^ 4 + 2) ^ (s + 1) / (20 * (k : ℝ) ^ 2 * (1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ))) =
      (4 * (k : ℝ) ^ 4 + 2) ^ (s + 1) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) / (20 * (k : ℝ) ^ 2) := by
    field_simp
  rw [h1]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ 2 ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := by
    rw [pow_add (2 : ℕ) ((4 * k + 3) * (k + 1))]
    refine Nat.mul_le_mul ?_ (powBoundAux_1666 k s hs)
    have hw := (addLeFactorial_6 k).le
    have h4 : 4 * k ^ 4 + 2 ≤ 2 ^ (4 * k + 3) := by
      have : k ^ 4 ≤ 2 ^ (4 * k) := by
        calc k ^ 4 ≤ (2 ^ k) ^ 4 := Nat.pow_le_pow_left hw 4
          _ = 2 ^ (4 * k) := by rw [← pow_mul, mul_comm]
      have : 1 ≤ 2 ^ (4 * k) := Nat.one_le_two_pow
      calc 4 * k ^ 4 + 2 ≤ 8 * 2 ^ (4 * k) := by omega
        _ = 2 ^ (4 * k + 3) := by rw [pow_add]; ring
    rw [pow_mul]
    calc (4 * k ^ 4 + 2) ^ (s + 1) ≤ (2 ^ (4 * k + 3)) ^ (s + 1) := Nat.pow_le_pow_left h4 _
      _ ≤ (2 ^ (4 * k + 3)) ^ (k + 1) := Nat.pow_le_pow_right (by positivity) (by omega)
  exact_mod_cast hN
/-- 给出 4 * k ^ 2 + 10 * k + 11 + 1 的上界。 -/ theorem powStrictBound_112 (k : ℕ) (hk : 1 ≤ k) : 4 * k ^ 2 + 10 * k + 11 + 1 < 2 ^ 2 ^ (k + 4) := by
  have vAdd_7 : (k + 1) ^ 6 ≤ (2 ^ k) ^ 6 := Nat.pow_le_pow_left (addLeFactorial_6 k) 6
  have z2A := Nat.zero_le (k ^ 2)
  have powMemAddSubmonoid := Nat.zero_le (k ^ 3)
  have finCasesExacts := Nat.zero_le (k ^ 4)
  have connAux := Nat.zero_le (k ^ 5)
  have connAux_2 := Nat.zero_le (k ^ 6)
  have := powStrictBound_92 k 0 (4 * k ^ 2 + 10 * k + 11 + 1) hk (by simp) (by nlinarith)
  simpa using this
/-- 以 2 ^ 2 ^ (k + 4) 为上界。 -/ theorem powStrictBound_65 (k : ℕ) (hk : 1 ≤ k) : (4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11) +
    (4 * k ^ 2 + 10 * k + 11 + 1) * ((4 * k ^ 2 + 2 * k + 1) * k) < 2 ^ 2 ^ (k + 4) := by
  have vAdd_7 : (k + 1) ^ 6 ≤ (2 ^ k) ^ 6 := Nat.pow_le_pow_left (addLeFactorial_6 k) 6
  have z2A := Nat.zero_le (k ^ 2)
  have powMemAddSubmonoid := Nat.zero_le (k ^ 3)
  have finCasesExacts := Nat.zero_le (k ^ 4)
  have connAux := Nat.zero_le (k ^ 5)
  have connAux_2 := Nat.zero_le (k ^ 6)
  have := powStrictBound_92 k 0 ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11) +
    (4 * k ^ 2 + 10 * k + 11 + 1) * ((4 * k ^ 2 + 2 * k + 1) * k)) hk (by simp) (by nlinarith)
  simpa using this
/-- 以 2 ^ 2 ^ (k + 4) 为上界。 -/ theorem powStrictBound_135 (k : ℕ) (hk : 1 ≤ k) :
    (k + (4 * k ^ 2 + 10 * k + 11) + 4) * (2 * k + 5) * 3 ^ (k * k) < 2 ^ 2 ^ (k + 4) := by
  have hPowEq_11 : (k + 1) ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left (addLeFactorial_6 k) 3
  have z2A := Nat.zero_le (k ^ 2)
  have powMemAddSubmonoid := Nat.zero_le (k ^ 3)
  have := powStrictBound_92 k ((k + (4 * k ^ 2 + 10 * k + 11) + 4) * (2 * k + 5)) 0 hk (by nlinarith) (by simp)
  simpa using this
/-- 借助整数运算证明 5 * k + 4 + 2 ^ (k + 4) < 2 ^ 2 ^ (k + 4)。 -/ theorem powStrictBound_142 (k : ℕ) (hk : 1 ≤ k) : 5 * k + 4 + 2 ^ (k + 4) < 2 ^ 2 ^ (k + 4) := by
  have hw := addLeFactorial_6 k
  have exp148 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [pow_add]; ring
  have h1 : 2 ^ k ≤ (2 ^ k) ^ 6 := Nat.le_self_pow (by norm_num) _
  have := powStrictBound_92 k 0 (5 * k + 4 + 2 ^ (k + 4)) hk (by simp) (by rw [exp148]; omega)
  simpa using this
/-- 求出 (constantSizeC k : ℝ) 的等价表达式。 -/ theorem constantSizeCEqPow (k : ℕ) : (constantSizeC k : ℝ) = (2 : ℝ) ^ (2 ^ 2 ^ (k + 4)) := by simp [constantSizeC]
/-- 给出 arTuple k s s / constantSizeC k 的上界。 -/ theorem constantSizeCLtIntermediateField (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) :
    arTuple k s s / constantSizeC k < (intermediateFieldAux_2 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) := by
  have hXD := powBoundAux_1666 k s hs
  have intermediateFieldAdjoin_53 := intermediateFieldEqPow k s hk
  have E2 := powStrictBound_65 k hk
  have hθ : (1 : ℝ) / 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1) ≤ intermediateFieldAux_2 k s / 2 := by
    rw [intermediateFieldAdjoin_53, pow_succ, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤ 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
      exact_mod_cast hXD
    linarith
  rw [div_lt_iff₀ (by rw [constantSizeCEqPow]; positivity)]
  calc arTuple k s s ≤ (2 : ℝ) ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := powBoundAux_1584 k s hk hs
    _ < ((1 : ℝ) / 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1)) ^ ((4 * k ^ 2 + 2 * k + 1) * k) * (2 : ℝ) ^ (2 ^ 2 ^ (k + 4)) := by
        rw [div_pow, one_pow, ← pow_mul, div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity), ← pow_add]
        exact pow_lt_pow_right₀ (by norm_num) E2
    _ ≤ (intermediateFieldAux_2 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) * (constantSizeC k : ℝ) := by
        rw [constantSizeCEqPow]; gcongr
/-- 以 intermediateFieldAux_2 k s * constantSizeC k 为上界。 -/
theorem intermediateFieldBound_8 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : 2 ≤ intermediateFieldAux_2 k s * constantSizeC k := by
  have hXD := powBoundAux_1666 k s hs
  have hX2 := powBoundAux_163 k s hk
  have E1Impl := powStrictBound_112 k hk
  have hXPos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [intermediateFieldEqPow k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ hXPos]
  have hN : 2 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ constantSizeC k := by
    calc 2 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
        ≤ 2 * 2 ^ (4 * k ^ 2 + 10 * k + 11) := Nat.mul_le_mul le_rfl hXD
      _ = 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) E1Impl.le
  exact_mod_cast hN
/-- 用多项式估计证明乘方的比较关系。 -/ theorem addLePow_180 (k : ℕ) (hk : 1 ≤ k) :
    3 * k + 4 ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧ (k + 1) * (2 * k + 2) ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    k + 1 ≤ 12 * k ^ 3 ∧ 3 ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧ (4 * k ^ 2 + 2 * k + 1) * k ≤ 12 * k ^ 3 := by
  have h1 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
  have h2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  refine ⟨by nlinarith, by nlinarith, by omega, by omega, by nlinarith⟩
/-- 逐步推得 12 * k ^ 3 ≤ 2 ^ (3 * k + 4)。 -/ theorem powBoundAux_1053 (k : ℕ) : 12 * k ^ 3 ≤ 2 ^ (3 * k + 4) := by
  have a : k ^ 3 ≤ 2 ^ (3 * k) := by
    calc k ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left (addLeFactorial_6 k).le 3
      _ = 2 ^ (3 * k) := by rw [← pow_mul, mul_comm]
  calc 12 * k ^ 3 ≤ 16 * 2 ^ (3 * k) := by omega
    _ = 2 ^ (3 * k + 4) := by rw [pow_add]; ring
/-- 逐步推得 g < constantSizeC k 等条件。 -/ theorem gLtConstantSizeC (k g e : ℕ) (hk : 1 ≤ k) (hg : g ≤ 2 ^ e) (hExpEq_2 : 3 * k + 4 ≤ e)
    (he2Impl : (k + 1) * (2 * k + 2) ≤ e) (he : e * (2 * k + 5) < 2 ^ 2 ^ (k + 4)) :
    g < constantSizeC k ∧ ((k + 1) * ((g + 2) * (k + 1)) + 2) * (12 * k ^ 3) ≤ constantSizeC k ∧ (k + 2) ^ (2 * k + 2) * ((g + 2) ^ k + 8) ≤ constantSizeC k := by
  obtain ⟨H, hH⟩ : ∃ H, H = 2 ^ e := ⟨_, rfl⟩
  rw [← hH] at hg
  have hHL : H ^ (2 * k + 5) ≤ constantSizeC k := by
    rw [hH, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) he.le
  have hELeL : e < 2 ^ 2 ^ (k + 4) := by
    have : e ≤ e * (2 * k + 5) := Nat.le_mul_of_pos_right e (by omega)
    omega
  have ncardAux_8 : 8 ≤ H := by
    rw [hH]
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h12 : 12 * k ^ 3 ≤ H := by
    rw [hH]; exact (powBoundAux_1053 k).trans (Nat.pow_le_pow_right (by norm_num) hExpEq_2)
  have hk1Aux : k + 1 ≤ H := by
    have : k + 1 ≤ 12 * k ^ 3 := (addLePow_180 k hk).2.2.1
    omega
  have hk2Aux : (k + 2) ^ (2 * k + 2) ≤ H := by
    have a : k + 2 ≤ 2 ^ (k + 1) := addLeFactorial_6 (k + 1)
    rw [hH]
    calc (k + 2) ^ (2 * k + 2) ≤ (2 ^ (k + 1)) ^ (2 * k + 2) := Nat.pow_le_pow_left a _
      _ = 2 ^ ((k + 1) * (2 * k + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he2Impl
  have hPowEqPowLePowRight_18 : H ^ 5 ≤ H ^ (2 * k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · calc g ≤ H := hg
      _ = 2 ^ e := hH
      _ < 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_lt_pow_right (by norm_num) hELeL
  · have a : (k + 1) * ((g + 2) * (k + 1)) + 2 ≤ H * ((H + H) * H) + H :=
      Nat.add_le_add (Nat.mul_le_mul hk1Aux (Nat.mul_le_mul (Nat.add_le_add hg (by omega)) hk1Aux)) (by omega)
    have b1A : 8 * H ^ 3 ≤ H * H ^ 3 := Nat.mul_le_mul_right _ ncardAux_8
    have b2A : H ≤ H ^ 3 := Nat.le_self_pow (by norm_num) H
    have b : H * ((H + H) * H) + H ≤ H ^ 4 := by
      have e1 : H ^ 4 = H * H ^ 3 := by ring
      have e2 : H * ((H + H) * H) = 2 * H ^ 3 := by ring
      omega
    calc ((k + 1) * ((g + 2) * (k + 1)) + 2) * (12 * k ^ 3) ≤ H ^ 4 * H := Nat.mul_le_mul (a.trans b) h12
      _ = H ^ 5 := by ring
      _ ≤ H ^ (2 * k + 5) := hPowEqPowLePowRight_18
      _ ≤ constantSizeC k := hHL
  · have b0A : g + 2 ≤ H * H := by
      have : 2 * H ≤ H * H := Nat.mul_le_mul_right _ (by omega)
      omega
    have b1A : (g + 2) ^ k ≤ H ^ (2 * k) := by
      calc (g + 2) ^ k ≤ (H * H) ^ k := Nat.pow_le_pow_left b0A k
        _ = H ^ (2 * k) := by ring
    have b2A : H ≤ H ^ (2 * k) := Nat.le_self_pow (by omega) H
    have b3A : (g + 2) ^ k + 8 ≤ H ^ (2 * k + 1) := by
      have e1 : H ^ (2 * k + 1) = H ^ (2 * k) * H := pow_succ _ _
      have e2 : H ^ (2 * k) * 2 ≤ H ^ (2 * k) * H := Nat.mul_le_mul le_rfl (by omega)
      omega
    calc (k + 2) ^ (2 * k + 2) * ((g + 2) ^ k + 8) ≤ H * H ^ (2 * k + 1) := Nat.mul_le_mul hk2Aux b3A
      _ = H ^ (2 * k + 2) := by ring
      _ ≤ H ^ (2 * k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ constantSizeC k := hHL
/-- 清除分母后证明 gBA d n k s < constantSizeC k 等条件。 -/ theorem nLeConstantSizeC (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : ∀ d n : ℕ, d ≤ k → n ≤ k →
    gBA d n k s < constantSizeC k ∧ (k + 1 : ℝ) * Real.log ((gBA d n k s + 2) * (k + 1)) + 2 ≤ eCImpl k / k * constantSizeC k ∧
    (k + 2) ^ (2 * k + 2) * ((gBA d n k s + 2) ^ k + 8) ≤ constantSizeC k := by
  intro d n hd hn
  have hP1 : 1 ≤ 3 ^ (k * k) := Nat.one_le_pow _ _ (by norm_num)
  have hp := addLePow_180 k hk
  have hcP : k + (4 * k ^ 2 + 10 * k + 11) + 4 ≤ (k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k) := Nat.le_mul_of_pos_right _ hP1
  have hE : (k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k) * (2 * k + 5) < 2 ^ 2 ^ (k + 4) := by
    have := powStrictBound_135 k hk
    rw [mul_right_comm]; exact this
  obtain ⟨h1, h2, h3⟩ := gLtConstantSizeC k (gBA d n k s) _ hk (powBoundAux_1110 d n k s hk hs hd hn)
    (hp.1.trans hcP) (hp.2.1.trans hcP) hE
  refine ⟨h1, ?_, h3⟩
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : (0 : ℝ) < ((gBA d n k s : ℝ) + 2) * (k + 1) := by positivity
  have diffExp := Real.log_le_sub_one_of_pos hx
  have heq : eCImpl k / k * (constantSizeC k : ℝ) = (constantSizeC k : ℝ) / (12 * (k : ℝ) ^ 3) := by
    unfold eCImpl; field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  have hN' : (((k : ℝ) + 1) * (((gBA d n k s : ℝ) + 2) * (k + 1)) + 2) * (12 * (k : ℝ) ^ 3) ≤ constantSizeC k := by
    exact_mod_cast h2
  refine le_trans ?_ hN'
  gcongr
  linarith
/-- 给出 (4 * k ^ 2 + 2 * k + 1) * k 的上界。 -/ theorem powLeConstantSizeC (k : ℕ) (hk : 1 ≤ k) : (4 * k ^ 2 + 2 * k + 1) * k ≤ constantSizeC k := by
  have E1Impl := powStrictBound_112 k hk
  have hp := (addLePow_180 k hk).2.2.2.2
  have h3 := powBoundAux_1053 k
  have hpowA : 2 ^ (3 * k + 4) ≤ 2 ^ 2 ^ 2 ^ (k + 4) := by
    apply Nat.pow_le_pow_right (by norm_num)
    have : 3 * k + 4 ≤ 4 * k ^ 2 + 10 * k + 11 + 1 := by omega
    omega
  unfold constantSizeC
  omega
/-- 以 constantSizeC k / (12 * (k : ℝ) ^ 3) 为上界。 -/ theorem logLeConstantSizeC (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * Real.log (constantSizeC k) + k * Real.log (k + 1) + 2 ≤ constantSizeC k / (12 * (k : ℝ) ^ 3) := by
  have hw := addLeFactorial_6 k
  have AdicIndexBounds := powStrictBound_142 k hk
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hLog3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hL0Aux : (0 : ℝ) ≤ ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) := by positivity
  have hLogEqBy_287 : Real.log (constantSizeC k : ℝ) ≤ ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) := by
    rw [constantSizeCEqPow, Real.log_pow]
    exact mul_le_of_le_one_right hL0Aux hLog3.le
  have hlk : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity); linarith
  rw [le_div_iff₀ (by positivity)]
  have hN : (k * 2 ^ 2 ^ (k + 4) + k * k + 2) * (12 * k ^ 3) ≤ constantSizeC k := by
    have hPowEq_21 := powBoundAux_1053 k
    have hL2 : 2 ≤ 2 ^ 2 ^ (k + 4) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    have a1 : k * 2 ^ 2 ^ (k + 4) + k * k + 2 ≤ (k + 1) ^ 2 * 2 ^ 2 ^ (k + 4) := by nlinarith
    have a2 : (k + 1) ^ 2 ≤ 2 ^ (2 * k) := by
      calc (k + 1) ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hw 2
        _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    calc (k * 2 ^ 2 ^ (k + 4) + k * k + 2) * (12 * k ^ 3)
        ≤ (2 ^ (2 * k) * 2 ^ 2 ^ (k + 4)) * 2 ^ (3 * k + 4) := Nat.mul_le_mul (a1.trans (Nat.mul_le_mul a2 le_rfl)) hPowEq_21
      _ = 2 ^ (5 * k + 4 + 2 ^ (k + 4)) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ constantSizeC k := Nat.pow_le_pow_right (by norm_num) AdicIndexBounds.le
  have hN' : ((k : ℝ) * ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) + k * k + 2) * (12 * (k : ℝ) ^ 3) ≤ constantSizeC k := by
    exact_mod_cast hN
  refine le_trans ?_ hN'
  gcongr
/-- 借助整数运算证明 intermediateFieldAux_2 k s 为正。 -/ theorem intermediateFieldPos_2 (k s : ℕ) (hk : 1 ≤ k) : 0 < intermediateFieldAux_2 k s := by
  have hX2 := powBoundAux_163 k s hk
  have hXPos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [intermediateFieldEqPow k s hk]
  exact one_div_pos.mpr hXPos
/-- 由 k 推出 ConstantSizeCIntermediateField。 -/ theorem arithmeticConstantTuple_3 : ConstantSizeCIntermediateField := by
  intro k s hk hs
  exact ⟨constantSizeCLtIntermediateField k s hk hs, intermediateFieldPos_2 k s hk, intermediateFieldBound_8 k s hk hs, oneStrictBound_12 k s hk hs, nLeConstantSizeC k s hk hs, powLeConstantSizeC k hk, logLeConstantSizeC k hk⟩
end Arithmetic.ConstTuple
end
end

section -- P.M21597
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
open APF.PPM.WittGeo (saMvP2)
namespace LengthFilterLeOfFnEqMapTheory
/-- 由定义直接得到 saMvP2 (a ⊓ b) = saMvP2 a + saMvP2 b。 -/ theorem addEq_123 {α : Type} (a b : sm6 α) : saMvP2 (a ⊓ b) = saMvP2 a + saMvP2 b := rfl
/-- 由定义直接得到 saMvP2 (sm6.atom a) = 1。 -/ theorem atomEqOne {α : Type} (a : α) : saMvP2 (sm6.atom a) = 1 := rfl
/-- 证明 (a ⊓ b).ForAllA q ↔ a.ForAllA q 等条件。 -/
theorem forAllDataIff {α : Type} (q : α → Prop) (a b : sm6 α) : (a ⊓ b).ForAllA q ↔ a.ForAllA q ∧ b.ForAllA q := Iff.rfl
/-- 借助整数运算证明和的等式。 -/ theorem sumEq_49 {α : Type} (x₀ : sm6 α) : ∀ l : List (sm6 α), saMvP2 (sm6.sm45 x₀ l) = saMvP2 x₀ + (l.map saMvP2).sum
  | [] => by simp [sm6.sm45]
  | a :: l => by
    have ih := sumEq_49 x₀ l
    simp only [sm6.sm45] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, saMvP2, ih]
    omega
/-- 化简后得到l的归属条件。 -/ theorem forAllD {α : Type} {q : α → Prop} (x₀ : sm6 α) (h₀ : x₀.ForAllA q) :
    ∀ l : List (sm6 α), (∀ w ∈ l, w.ForAllA q) → (sm6.sm45 x₀ l).ForAllA q
  | [], _ => by simpa [sm6.sm45] using h₀
  | a :: l, h => by
    have ih := forAllD x₀ h₀ l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [sm6.sm45] at ih ⊢
    simp only [List.foldr_cons, sm6.ForAllA]
    exact ⟨h a (by simp), ih⟩
/-- 用归纳法证明 saMvP2 (r.K o) ≤ 1 + r.pl.length * (c + 1)。 -/ theorem addBound_107 {ι V : Type} (o : V) (r : SmRules ι V) (c : ℕ) (h : ∀ f ∈ r.pl, saMvP2 f.P ≤ c) :
    saMvP2 (r.K o) ≤ 1 + r.pl.length * (c + 1) := by
  have key : ∀ L : List (MatAct ι V), (∀ f ∈ L, saMvP2 f.P ≤ c) →
      ((L.map fun f => f.P ⊓ sm6.atom (IhCases.t o {f.ϖ} (f.g + r.θ))).map saMvP2).sum ≤ L.length * (c + 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons f L ih =>
      intro hL
      have h1 := hL f (by simp)
      have h2 := ih (fun g hg => hL g (by simp [hg]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, addEq_123, atomEqOne]
      nlinarith
  unfold SmRules.K
  rw [sumEq_49, atomEqOne]
  exact Nat.add_le_add_left (key r.pl h) 1
/-- 证明 (r.K o).ForAllA q。 -/ theorem forAllData_4 {ι V : Type} (o : V) (r : SmRules ι V) (q : IhCases ι V → Prop) (hc : q (IhCases.c r.ω r.γ))
    (hplAux : ∀ f ∈ r.pl, f.P.ForAllA q ∧ q (IhCases.t o {f.ϖ} (f.g + r.θ))) : (r.K o).ForAllA q := by
  unfold SmRules.K
  refine forAllD (q := q) (sm6.atom _) hc _ ?_
  intro w hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  exact (forAllDataIff q _ _).2 ⟨(hplAux f hf).1, (hplAux f hf).2⟩
section valEqZero23
variable {k s : ℕ}
/-- 证明 eCImpl k 为正。 -/ private theorem valuePos_28 (hk : 1 ≤ k) : 0 < eCImpl k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold eCImpl; positivity
/-- 用多项式估计证明 eCImpl k ≤ 1。 -/ theorem oneBound_79 (hk : 1 ≤ k) : eCImpl k ≤ 1 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold eCImpl
  rw [div_le_one (by positivity)]
  nlinarith
/-- 分情况证明 mvPolyBound k s j 非负。 -/ private theorem valueNonneg_52 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ mvPolyBound k s j := by
  have he := valuePos_28 hk
  unfold mvPolyBound mvPolyGt
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg he.le (by positivity)) _)
/-- 分情况证明 mvPolyBound k s j ≤ 1。 -/ theorem oneBound_84 (hk : 1 ≤ k) (j : ℕ) : mvPolyBound k s j ≤ 1 := by
  have he0 := valuePos_28 hk
  have he1 := oneBound_79 hk
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold mvPolyBound mvPolyGt
  split_ifs
  · norm_num
  · have h1 : 1 / (4 * ((k : ℝ) ^ 2 + k)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ eCImpl k / (k : ℝ) ^ 2 := div_nonneg he0.le (by positivity)
    have h2 : eCImpl k / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc 1 / (4 * ((k : ℝ) ^ 2 + k)) * (eCImpl k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 * 1 := mul_le_mul h1 (pow_le_one₀ h3 h2) (pow_nonneg h3 _) zero_le_one
      _ = 1 := one_mul 1
/-- 证明 intermediateFieldAux_2 k s 非负。 -/ theorem valueNonneg_66 (hk : 1 ≤ k) : 0 ≤ intermediateFieldAux_2 k s := by
  unfold intermediateFieldAux_2
  exact div_nonneg (mul_nonneg (valueNonneg_52 hk 1) (valuePos_28 hk).le) (by positivity)
/-- 用多项式估计证明 intermediateFieldAux_2 k s ≤ 1。 -/ theorem oneBound_35 (hk : 1 ≤ k) : intermediateFieldAux_2 k s ≤ 1 := by
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold intermediateFieldAux_2
  rw [div_le_one (by positivity)]
  have := mul_le_mul (oneBound_84 (s := s) hk 1) (oneBound_79 hk) (valuePos_28 hk).le zero_le_one
  nlinarith
/-- 证明 intermediateFieldIoc k s j 非负。 -/ theorem valueNonneg_93 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ intermediateFieldIoc k s j :=
  mul_nonneg (by positivity) (valueNonneg_66 hk)
/-- 逐步推得 intermediateFieldIoc k s j ≤ 1 + 2 * k。 -/ theorem addBound_123 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) : intermediateFieldIoc k s j ≤ 1 + 2 * k := by
  unfold intermediateFieldIoc
  have h1 : ((s - j : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le s j).trans hs
  have h0 : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 := valueNonneg_66 (s := s) hk
  have h3 := oneBound_35 (s := s) hk
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * ((s - j : ℕ) : ℝ)) (by linarith : (0 : ℝ) ≤ 1 - intermediateFieldAux_2 k s)]
/-- 用多项式估计证明 maxIntermediateField k s j G ≤ k。 -/ theorem kBound_2 (hk : 1 ≤ k) (j G : ℕ) (hG : G ≤ k) : maxIntermediateField k s j G ≤ k := by
  unfold maxIntermediateField maxAux_7
  have hc := oneBound_84 (s := s) hk j
  have hc' := valueNonneg_52 (s := s) hk (j - 1)
  have hθ := valueNonneg_66 (s := s) hk
  have hG0Aux : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hEBd2 : (G : ℝ) ≤ k := by exact_mod_cast hG
  apply max_le (by positivity)
  nlinarith [mul_nonneg hG0Aux (by linarith : (0 : ℝ) ≤ 2 * mvPolyBound k s (j - 1) + 4 * intermediateFieldAux_2 k s), mul_le_mul_of_nonneg_left hc hG0Aux]
/-- 用线性估计证明 intermediateFieldAux_14 k s j γ' 非负。 -/
theorem valueNonneg_98 (hk : 1 ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') : 0 ≤ intermediateFieldAux_14 k s j γ' := by
  unfold intermediateFieldAux_14
  have := mul_nonneg (valueNonneg_52 (s := s) hk j) hγ
  have := valueNonneg_93 (s := s) hk j
  have := valueNonneg_66 (s := s) hk
  linarith
/-- 给出 intermediateFieldAux_14 k s j γ' 的上界。 -/ theorem powBoundAux_207 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') (hγ' : γ' ≤ (k : ℝ) ^ 2) :
    intermediateFieldAux_14 k s j γ' ≤ (k : ℝ) ^ 2 + 2 * k + 2 := by
  unfold intermediateFieldAux_14
  have := mul_le_mul (oneBound_84 (s := s) hk j) hγ' hγ zero_le_one
  have := addBound_123 hk hs j
  have := oneBound_35 (s := s) hk
  linarith
/-- 用多项式估计证明 k ^ 2 + 2 * k + 2 ≤ constantSizeC k。 -/
theorem powLeConstantSizeC_2 (h11Aux : ConstantSizeCIntermediateField) (hk : 1 ≤ k) (hs : s ≤ k) : k ^ 2 + 2 * k + 2 ≤ constantSizeC k := by
  have := (h11Aux k s hk hs).2.2.2.2.2.1
  nlinarith
/-- 用多项式估计证明 W + K + G + 3 ≤ (k + 2) * (W + G + 3)。 -/
theorem addBound_69 (W K G k : ℕ) (h : K ≤ 1 + k * (W + G + 2)) : W + K + G + 3 ≤ (k + 2) * (W + G + 3) := by
  nlinarith
end valEqZero23
section encodeBd
variable {ι V : Type}
/-- 证明IhCases.t的等价条件。 -/ theorem atomForAllData (R : ℕ) (z : V) (T : Finset ι) (θ : ℝ) :
    (IhCases.t z T θ : IhCases ι V).SrLam R ↔ T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ R := Iff.rfl
/-- 证明商的等价条件。 -/ theorem iffIffSubalgebra (R : ℕ) (ω : ι → ℝ≥0) (γ : ℝ) :
    (IhCases.c ω γ : IhCases ι V).SrLam R ↔ (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ R := Iff.rfl
/-- 证明IhCases.t的等价条件。 -/ theorem subalgebraIff_4 (A : Set V) (z : V) (T : Finset ι) (θ : ℝ) : (IhCases.t z T θ : IhCases ι V).saA A ↔ z ∈ A := Iff.rfl
/-- 证明 (IhCases.c ω γ : IhCases ι V).saA A。 -/ theorem subalgebraAux_56 (A : Set V) (ω : ι → ℝ≥0) (γ : ℝ) : (IhCases.c ω γ : IhCases ι V).saA A := trivial
end encodeBd
section subgroupElim_2
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
/-- 以 {v | ∀ i, v ≠ .inr (.inl i)} 定义此量。 -/ def elimAux_51 (ι : Type) (s B : ℕ) : Set (elim6 ι s B) := {v | ∀ i, v ≠ .inr (.inl i)}
/-- 要求 a.SrLam (constantSizeC k) 等条件。 -/ def FamSym (ι κ φ : Type) (s B k : ℕ) (a : IhCases (sgA ι κ φ s) (elim6 ι s B)) : Prop :=
  a.SrLam (constantSizeC k) ∧ a.saA (elimAux_51 ι s B)
/-- 化简后得到左端元素属于 elimAux_51 ι s B。 -/ theorem inlMemElim (B : ℕ) : (Sum.inl () : elim6 ι s B) ∈ elimAux_51 ι s B := by simp [elimAux_51]
/-- 化简后得到左端元素属于 elimAux_51 ι s B。 -/ theorem inrMemElim (B : ℕ) (i : Fin s) (g : ι → Fin (B + 1)) :
    (Sum.inr (Sum.inr (i, g)) : elim6 ι s B) ∈ elimAux_51 ι s B := by simp [elimAux_51]
/-- 化简后得到左端元素属于 subgroupAux_10 κ i。 -/ theorem inrMembership_2 (i : Fin s) : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : sgA ι κ φ s) ∈ subgroupAux_10 κ i := by
  simp [subgroupAux_10]
/-- 化简后得到左端元素属于 subgroupAux_29 κ。 -/ theorem inrMembership_3 : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : sgA ι κ φ s) ∈ subgroupAux_29 κ := by
  simp [subgroupAux_29]
/-- 借助整数运算证明商的比较关系。 -/ theorem subBound_18 (hR : 3 ≤ constantSizeC k) (x : CardZModCond ι φ s k) (l : ι) :
    2 / (constantSizeC k : ℝ) ≤ (maxSubgroup x l : ℝ) ∧ (maxSubgroup x l : ℝ) ≤ 1 - 1 / (constantSizeC k : ℝ) := by
  have hvAux : (x.1 l : ℕ) < constantSizeC k := (x.1 l).isLt
  have hm2Aux : 2 ≤ max 2 (x.1 l : ℕ) := le_max_left _ _
  have hm : max 2 (x.1 l : ℕ) + 1 ≤ constantSizeC k := by
    have : max 2 (x.1 l : ℕ) ≤ constantSizeC k - 1 := max_le (by omega) (by omega)
    omega
  have e : (maxSubgroup x l : ℝ) = ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) / (constantSizeC k : ℝ) := by
    rw [maxSubgroup, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  have hR0Aux : (0 : ℝ) < constantSizeC k := by exact_mod_cast (show 0 < constantSizeC k by omega)
  have hMaxEq_6 : (2 : ℝ) ≤ ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) := by exact_mod_cast hm2Aux
  have hMLeR_2 : ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) + 1 ≤ constantSizeC k := by exact_mod_cast hm
  rw [e]
  refine ⟨div_le_div_of_nonneg_right hMaxEq_6 hR0Aux.le, ?_⟩
  rw [le_sub_iff_add_le, ← add_div, div_le_one hR0Aux]
  exact hMLeR_2
/-- 证明与l'有关的存在性结论。 -/ theorem oneEq_65 (x : CardZModCond ι φ s k) (l : sgA ι κ φ s) : (∃ l', subgroupAux_14 x l = maxSubgroup x l') ∨ subgroupAux_14 x l = 1 := by
  rcases l with l | c | p | ⟨j, l⟩ | u
  exacts [Or.inl ⟨l, rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨l, rfl⟩, Or.inr rfl]
/-- 用线性估计证明商的比较关系。 -/ theorem oneEqSubBoundLe (hR : 3 ≤ constantSizeC k) (x : CardZModCond ι φ s k) (l : sgA ι κ φ s) :
    2 / (constantSizeC k : ℝ) ≤ (subgroupAux_14 x l : ℝ) ∧ (subgroupAux_14 x l : ℝ) ≤ 1 := by
  have hR0Aux : (0 : ℝ) < constantSizeC k := by exact_mod_cast (show 0 < constantSizeC k by omega)
  have hR3 : (3 : ℝ) ≤ constantSizeC k := by exact_mod_cast hR
  rcases oneEq_65 x l with ⟨l', h⟩ | h
  · rw [h]
    have hb := subBound_18 hR x l'
    have hp : 0 ≤ 1 / (constantSizeC k : ℝ) := by positivity
    exact ⟨hb.1, by linarith [hb.2]⟩
  · rw [h, NNReal.coe_one]
    exact ⟨by rw [div_le_one hR0Aux]; linarith, le_rfl⟩
/-- 证明 subgroupAux_14 x l ≤ 1。 -/
private theorem subgroupLeOne (hR : 3 ≤ constantSizeC k) (x : CardZModCond ι φ s k) (l : sgA ι κ φ s) : subgroupAux_14 x l ≤ 1 := by
  have := (oneEqSubBoundLe hR x l).2
  exact_mod_cast this
/-- 改写后证明 0 ≤ subEvalEq x i 等条件。 -/
theorem powNonneg_4 (hk : 1 ≤ k) (x : CardZModCond ι φ s k) (i : Fin s) : 0 ≤ subEvalEq x i ∧ subEvalEq x i ≤ (k : ℝ) ^ 2 := by
  have hR0Aux : (0 : ℝ) < constantSizeC k := by exact_mod_cast (show 0 < constantSizeC k from Nat.one_le_two_pow)
  have hvAux : (x.2.1 i : ℕ) ≤ k * k * constantSizeC k := Nat.lt_succ_iff.1 (x.2.1 i).isLt
  have hVrEqExp : ((x.2.1 i : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * constantSizeC k := by
    rw [sq]; exact_mod_cast hvAux
  unfold subEvalEq
  exact ⟨by positivity, by rw [div_le_iff₀ hR0Aux]; exact hVrEqExp⟩
/-- 用归纳法证明左端表达式等于 1 + (trEnd ι n s k + 1) ^ Fintype.card ι。 -/ theorem elimEqCard_3 (i : Fin s) :
    saMvP2 (singleLe κ n i : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) = 1 + (trEnd ι n s k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ {β : Type} (L : List β) (f : β → sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))),
      (∀ b, saMvP2 (f b) = 1) → ((L.map f).map saMvP2).sum = L.length := by
    intro β L f hf
    induction L with
    | nil => simp
    | cons b L ih => simp only [List.map_cons, List.sum_cons, hf, ih, List.length_cons]; omega
  unfold singleLe
  rw [sumEq_49, atomEqOne, key _ _ (fun _ => rfl), Finset.length_toList, Finset.card_univ,
    Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
/-- 化简后得到与下确界有关的存在性结论。 -/ theorem inrEq_6 (x : CardZModCond ι φ s k) (i : Fin s) (P : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))))
    {f : MatAct (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))} (hf : f ∈ (subgroupElim_4 κ n x i P).pl) : f.P = P ⊓ singleLe κ n i ⊓ natAddZeta κ n ∧
      ∃ f' : φ, f.ϖ = .inr (.inr (.inl (i, f'))) ∧ ∃ j, f.g = maxIntermediateField k s j (x.2.2.1 i f') := by
  simp only [subgroupElim_4, List.mem_map] at hf
  obtain ⟨f', -, rfl⟩ := hf
  exact ⟨rfl, f', rfl, _, rfl⟩
/-- 逐步推得 (subgroupElim_4 κ n x i P).pl.length ≤ k。 -/ theorem kBound_3 (hφ : Fintype.card φ ≤ k) (x : CardZModCond ι φ s k) (i : Fin s)
    (P : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) : (subgroupElim_4 κ n x i P).pl.length ≤ k := by
  simp only [subgroupElim_4, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ]; exact hφ)
/-- 逐步推得有限类型的基数的比较关系。 -/ theorem inlLeCard_2 (hφ : Fintype.card φ ≤ k) (x : CardZModCond ι φ s k) (i : Fin s)
    (P : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) :
    saMvP2 ((subgroupElim_4 κ n x i P).K (.inl ())) ≤ 1 + k * (saMvP2 P + (1 + (trEnd ι n s k + 1) ^ Fintype.card ι) + 2) := by
  have h := addBound_107 (Sum.inl ()) (subgroupElim_4 κ n x i P) (saMvP2 P + (1 + (trEnd ι n s k + 1) ^ Fintype.card ι) + 1)
    (fun f hf => by rw [(inrEq_6 x i P hf).1, addEq_123, addEq_123, elimEqCard_3]; exact le_rfl)
  have hl := kBound_3 (κ := κ) (n := n) hφ x i P
  calc _ ≤ _ := h
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1
/-- 由定义直接得到下确界的比较关系。 -/ theorem subgroupElimEq (x : CardZModCond ι φ s k) (j : ℕ) : subgroupElim_3 κ n x (j + 1) =
    if h : j < s then subgroupElim_3 κ n x j ⊓ sgElim κ n x ⟨j, h⟩ else subgroupElim_3 κ n x j := rfl
/-- 分情况证明有限类型的基数的比较关系。 -/ theorem cardBound_103 (hφ : Fintype.card φ ≤ k) (x : CardZModCond ι φ s k) : ∀ j : ℕ,
    saMvP2 (subgroupElim_3 κ n x j) + (1 + (trEnd ι n s k + 1) ^ Fintype.card ι) + 3 ≤ (k + 2) ^ j * ((1 + (trEnd ι n s k + 1) ^ Fintype.card ι) + 4)
  | 0 => by
    simp only [pow_zero, one_mul]
    show 1 + _ + 3 ≤ _
    omega
  | j + 1 => by
    have ih := cardBound_103 hφ x j
    rw [subgroupElimEq]
    split_ifs with h
    · rw [addEq_123]
      have hK : saMvP2 (sgElim κ n x ⟨j, h⟩) ≤ 1 + k * (saMvP2 (subgroupElim_3 κ n x j) + (1 + (trEnd ι n s k + 1) ^ Fintype.card ι) + 2) :=
        inlLeCard_2 hφ x ⟨j, h⟩ (subgroupElim_3 κ n x j)
      calc saMvP2 (subgroupElim_3 κ n x j) + saMvP2 (sgElim κ n x ⟨j, h⟩) + (1 + (trEnd ι n s k + 1) ^ Fintype.card ι) + 3
          ≤ (k + 2) * (saMvP2 (subgroupElim_3 κ n x j) + (1 + (trEnd ι n s k + 1) ^ Fintype.card ι) + 3) := addBound_69 _ _ _ _ hK
        _ ≤ (k + 2) * ((k + 2) ^ j * ((1 + (trEnd ι n s k + 1) ^ Fintype.card ι) + 4)) := Nat.mul_le_mul_left _ ih
        _ = (k + 2) ^ (j + 1) * ((1 + (trEnd ι n s k + 1) ^ Fintype.card ι) + 4) := by ring
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
/-- 证明和式的归属条件。 -/ theorem rangeEq_54 (x : CardZModCond ι φ s k) : ∀ j : ℕ, saMvP2 (subgroupElim_3 κ n x j) =
    1 + ∑ i ∈ Finset.range j, (if h : i < s then saMvP2 (sgElim κ n x ⟨i, h⟩) else 0)
  | 0 => by rw [Finset.sum_range_zero]; rfl
  | j + 1 => by
    rw [Finset.sum_range_succ, subgroupElimEq]
    split_ifs with h
    · rw [addEq_123, rangeEq_54 x j]; omega
    · rw [rangeEq_54 x j]; omega
/-- 以 constantSizeC k 为上界。 -/
theorem cardLePow (h11Aux : ConstantSizeCIntermediateField) (hk : 1 ≤ k) (hs : s ≤ k) (hι : Fintype.card ι ≤ k) (hφ : Fintype.card φ ≤ k)
    (hnk : n ≤ k) (x : CardZModCond ι φ s k) : ((List.finRange s).map fun i => saMvP2 (sgElim κ n x i)).sum ≤ constantSizeC k := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have e1 : ∑ i : Fin s, saMvP2 (sgElim κ n x i) = ∑ i ∈ Finset.range s, (if h : i < s then saMvP2 (sgElim κ n x ⟨i, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < s then saMvP2 (sgElim κ n x ⟨i, h⟩) else 0) s]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have e2 := rangeEq_54 (κ := κ) (n := n) x s
  have h3 := cardBound_103 (κ := κ) (n := n) hφ x s
  have hB := ((h11Aux k s hk hs).2.2.2.2.1 (Fintype.card ι) n hι hnk).2.2
  have h4 : (k + 2) ^ s ≤ (k + 2) ^ (2 * k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : (trEnd ι n s k + 1) ^ Fintype.card ι ≤ (gBA (Fintype.card ι) n k s + 2) ^ k :=
    (Nat.pow_le_pow_left (by unfold trEnd; omega) _).trans (Nat.pow_le_pow_right (by omega) hι)
  have h6Aux : (k + 2) ^ s * ((1 + (trEnd ι n s k + 1) ^ Fintype.card ι) + 4) ≤ (k + 2) ^ (2 * k + 2) * ((gBA (Fintype.card ι) n k s + 2) ^ k + 8) :=
    Nat.mul_le_mul h4 (by omega)
  omega
section valLtOne
variable (hk : 1 ≤ k) (hs : s ≤ k) (hR : (k : ℝ) ^ 2 + 2 * k + 2 ≤ constantSizeC k) (hR3 : 3 ≤ constantSizeC k)
include hk hR
/-- 用多项式估计证明关于natAddZeta的断言。 -/
theorem elimTraceEnd_8 : (natAddZeta κ n : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))).ForAllA (FamSym ι κ φ s (trEnd ι n s k) k) :=
  ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, inrMembership_3⟩, valueNonneg_66 hk, by nlinarith [oneBound_35 (s := s) hk]⟩, inlMemElim _⟩
/-- 用多项式估计证明关于singleLe的断言。 -/ theorem elimTraceEnd_7 (i : Fin s) :
    (singleLe κ n i : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))).ForAllA (FamSym ι κ φ s (trEnd ι n s k) k) := by
  have h0 := valueNonneg_66 (s := s) hk
  have h1 := oneBound_35 (s := s) hk
  unfold singleLe
  refine forAllD (q := FamSym ι κ φ s (trEnd ι n s k) k) _ ?_ _ ?_
  · exact ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, inrMembership_2 i⟩, by linarith, by nlinarith⟩, inrMemElim _ i _⟩
  · intro w hw
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, inrMembership_2 i⟩, by linarith, by nlinarith⟩, inrMemElim _ i _⟩
include hs hR3 in
/-- 分情况证明关于subgroupElim_4的断言。 -/ theorem inlForAllData (x : CardZModCond ι φ s k) (i : Fin s) (P : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))))
    (hP : P.ForAllA (FamSym ι κ φ s (trEnd ι n s k) k)) : ((subgroupElim_4 κ n x i P).K (.inl ())).ForAllA (FamSym ι κ φ s (trEnd ι n s k) k) := by
  have h0 := valueNonneg_66 (s := s) hk
  have h1 := oneBound_35 (s := s) hk
  have hg := powNonneg_4 hk x i
  apply forAllData_4
  · refine ⟨(iffIffSubalgebra _ _ _).2 ⟨fun l => ?_, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩, ?_, ?_⟩, subalgebraAux_56 _ _ _⟩
    · show subgroupAux_25 κ x i l ≤ 1
      unfold subgroupAux_25
      split_ifs
      exacts [subgroupLeOne hR3 x l, zero_le_one]
    · show 1 / 2 ≤ subgroupAux_25 κ x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      unfold subgroupAux_25
      rw [if_pos (inrMembership_2 i)]
      show (1 / 2 : ℝ≥0) ≤ 1
      norm_num
    · exact valueNonneg_98 hk _ hg.1
    · exact (powBoundAux_207 hk hs _ hg.1 hg.2).trans hR
  · intro f hf
    obtain ⟨hfP, f', -, j, hgf⟩ := inrEq_6 x i P hf
    refine ⟨?_, ?_⟩
    · rw [hfP]
      exact ⟨⟨hP, elimTraceEnd_7 hk hR i⟩, elimTraceEnd_8 hk hR⟩
    · have hG := kBound_2 (s := s) hk j _ (Nat.lt_succ_iff.1 (x.2.2.1 i f').isLt)
      refine ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, inlMemElim _⟩
      · show 0 ≤ f.g + intermediateFieldAux_2 k s
        rw [hgf]
        exact add_nonneg (le_max_left _ _) h0
      · show f.g + intermediateFieldAux_2 k s ≤ _
        rw [hgf]
        nlinarith
include hs hR3 in
/-- 证明和的等式。 -/ theorem forAllDataTraceEnd (x : CardZModCond ι φ s k) : ∀ j : ℕ, (subgroupElim_3 κ n x j).ForAllA (FamSym ι κ φ s (trEnd ι n s k) k)
  | 0 => elimTraceEnd_8 hk hR
  | j + 1 => by
    rw [subgroupElimEq]
    split_ifs with h
    · exact (forAllDataIff _ _ _).2 ⟨forAllDataTraceEnd x j, inlForAllData hk hs hR hR3 x ⟨j, h⟩ _ (forAllDataTraceEnd x j)⟩
    · exact forAllDataTraceEnd x j
end valLtOne
end subgroupElim_2
end LengthFilterLeOfFnEqMapTheory
/-- 用多项式估计证明条件 CardSubgroupElimCond。 -/ theorem constantSizeCAux_2 (h11Aux : ConstantSizeCIntermediateField) : CardSubgroupElimCond := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs
  have hk : 1 ≤ k := by omega
  have hE := (h11Aux k s hk hs).2.2.2.2.2.1
  have hR : k ^ 2 + 2 * k + 2 ≤ constantSizeC k := by nlinarith
  have hR3 : 3 ≤ constantSizeC k := by nlinarith
  have sqrtCard_3 : (k : ℝ) ^ 2 + 2 * k + 2 ≤ constantSizeC k := by exact_mod_cast hR
  refine ⟨by nlinarith, fun x => ?_⟩
  refine ⟨⟨?_, (show n ≤ constantSizeC k by omega), (show 0 < constantSizeC k by omega)⟩, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show Fintype.card (sgA ι κ φ s) ≤ constantSizeC k
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have h1 := Nat.mul_le_mul hs hφ
    have h2 := Nat.mul_le_mul hs hι
    nlinarith
  · intro l
    show 0 < subgroupAux_11 ι κ φ n s l ∧ subgroupAux_11 ι κ φ n s l ≤ n
    rcases l with l | c | p | q | u
    exacts [⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩, ⟨Nat.one_pos, hn⟩, ⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩]
  · intro l
    show 2 / ((constantSizeC k : ℕ) : ℝ) ≤ (subgroupAux_14 x l : ℝ) ∧ (subgroupAux_14 x l : ℝ) ≤ 2 - 1 / ((constantSizeC k : ℕ) : ℝ)
    have h := LengthFilterLeOfFnEqMapTheory.oneEqSubBoundLe hR3 x l
    have hR0Aux : (1 : ℝ) ≤ constantSizeC k := by exact_mod_cast (show 1 ≤ constantSizeC k by omega)
    have : 1 / ((constantSizeC k : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hR0Aux
    exact ⟨h.1, by linarith [h.2]⟩
  · exact LengthFilterLeOfFnEqMapTheory.inlMemElim _
  · show (((List.finRange s).map fun i => subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).map
      fun r => saMvP2 (r.K (Sum.inl ()))).sum ≤ constantSizeC k
    rw [List.map_map]
    exact LengthFilterLeOfFnEqMapTheory.cardLePow h11Aux hk hs hι hφ hnk x
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, LengthFilterLeOfFnEqMapTheory.inlForAllData hk hs sqrtCard_3 hR3 x i _ (LengthFilterLeOfFnEqMapTheory.forAllDataTraceEnd hk hs sqrtCard_3 hR3 x i), ?_⟩
    · show IhCases.SrLam (constantSizeC k) (IhCases.t (Sum.inr (Sum.inl i) : elim6 ι s (trEnd ι n s k)) (subgroupAux_10 κ i) (intermediateFieldAux_2 k s))
      exact (LengthFilterLeOfFnEqMapTheory.atomForAllData _ _ _ _).2 ⟨⟨_, LengthFilterLeOfFnEqMapTheory.inrMembership_2 i⟩, LengthFilterLeOfFnEqMapTheory.valueNonneg_66 hk,
        by nlinarith [LengthFilterLeOfFnEqMapTheory.oneBound_35 (s := s) hk]⟩
    · intro f hf
      obtain ⟨-, f', hϖ, j, hgf⟩ := LengthFilterLeOfFnEqMapTheory.inrEq_6 x i _ hf
      refine ⟨?_, ?_⟩
      · show subgroupAux_11 ι κ φ n s f.ϖ = 1
        rw [hϖ]
        rfl
      · rw [hgf]
        exact le_max_left _ _
end Arithmetic.ConstTuple
end
end

section -- P.M54061
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF MvPolynomial ConstTuple
section valBd9
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s k : ℕ}
open Classical in
/-- 用elim6定义 elimTraceEnd_4。 -/ def elimTraceEnd_4 (n : ℕ) (y : ι → ℤ) (w : ℕ → φ → ℤ) (ρ : κ → MvPolynomial ι ℤ) (pl : ℕ → φ → ι) :
    elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => w j f
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => eisensteinSeriesUpperHalfPlane (s := s) (k := k) n 0 ρ (fun j f => X (pl j f)) (.inr (.inr (i, g))) l
open Classical in
/-- 用elim6定义 elimTraceEnd_5。 -/ def elimTraceEnd_5 (n : ℕ) (e : ι → ℕ) (pl : ℕ → φ → ι) : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => e (pl j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end valBd9
/-- 要求 (subgroupElim_2 ι κ φ n s k x).τ l ≤ 1。 -/
def SubgroupElimCond : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (x : CardZModCond ι φ s k), 1 ≤ k →
  ∀ l, (subgroupElim_2 ι κ φ n s k x).τ l ≤ 1
/-- 规定对数所需满足的全称条件。 -/
def CardMvPoCond : Prop := MvPolyCardCond_23 → ConstantSizeCIntermediateField → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : CardZModCond ι φ s k), (((Q + 1) * constantSizeC k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ intHt (w j f) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) → ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * constantSizeC k : ℕ) : ℝ) * (intHt (y l) - e l * Real.log q) ≤ J) →
    (∀ i, CharZeroH k ((Q + 1) * constantSizeC k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) → MaxSubgroupCond x g τ γ →
    AdmRules (subgroupElim_2 ι κ φ n s k x) Q J q (elimTraceEnd_4 (s := s) (k := k) n y w ρ pl) (elimTraceEnd_5 (s := s) (k := k) n e pl)
/-- 规定多元多项式所需满足的全称条件。 -/ def MvPolyPrimeCond_13 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (pl : ℕ → φ → ι)
  (w : ℕ → φ → ℤ) (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (q p : ℕ) (z : ι → ℤ), p.Prime → ¬ (p : ℤ) ∣ q →
  (∀ i, aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) → (∀ j < s, ∀ f, y (pl j f) = w j f) → ZMODH q ((p : ℤ) ^ n) y e z →
  (∀ v, ZMODH q ((p : ℤ) ^ n) (elimTraceEnd_4 (s := s) (k := k) n y w ρ pl v) (elimTraceEnd_5 (s := s) (k := k) n e pl v)
      (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ (fun j f => X (pl j f)) v)) ∧ ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)
end Arithmetic.E.ConstStmt
end
end

section -- P.M90600
open scoped BigOperators
namespace Arithmetic.E.ConstStmt
open APF MvPolynomial ConstTuple
/-- 求出 q ^ D * ∏ i, x i ^ d i 的等价表达式。 -/ theorem prodEqSum_4 {ι R : Type} [Fintype ι] [CommMonoid R] (q : R) (e d : ι → ℕ) (x : ι → R)
    (D : ℕ) (hD : ∑ i, e i * d i ≤ D) : q ^ D * ∏ i, x i ^ d i = q ^ (D - ∑ i, e i * d i) * ∏ i, (q ^ e i * x i) ^ d i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD]
/-- 改写后证明 (p : ℤ) ^ n ∣ eval z P。 -/ theorem powDvdEval_3 {ι : Type} [Fintype ι] (n q p : ℕ) (hp : p.Prime)
    (hpq : ¬ (p : ℤ) ∣ q) (y z : ι → ℤ) (e : ι → ℕ) (P : MvPolynomial ι ℤ)
    (hP : aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) P = 0)
    (hz : ∀ l, (q : ℤ) ^ e l * z l ≡ y l [ZMOD (p : ℤ) ^ n]) : (p : ℤ) ^ n ∣ eval z P := by
  have hq0Aux : (q : ℚ) ≠ 0 := by
    rintro h
    exact hpq (by rw [show q = 0 by exact_mod_cast h]; exact dvd_zero _)
  have hW : ∀ d ∈ P.support, ∑ i, e i * d i ≤ P.support.sup fun d => ∑ i, e i * d i := fun d hd => Finset.le_sup (f := fun d : ι →₀ ℕ => ∑ i, e i * d i) hd
  set D : ℕ := P.support.sup fun d => ∑ i, e i * d i with den12
  set N : ℤ := ∑ d ∈ P.support, P.coeff d * ((q : ℤ) ^ (D - ∑ i, e i * d i) * ∏ i, y i ^ d i) with hXEq_2
  have hN : N = 0 := by
    have h1 : (N : ℚ) = (q : ℚ) ^ D * aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) P := by
      rw [aeval_def, eval₂_eq', Finset.mul_sum, hXEq_2]
      push_cast
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [algebraMap_int_eq, eq_intCast, mul_left_comm ((q : ℚ) ^ D), prodEqSum_4 (q : ℚ) e d _ D (hW d hd)]
      have hy : ∀ i, (q : ℚ) ^ e i * ((y i : ℚ) / (q : ℚ) ^ e i) = y i := fun i => mul_div_cancel₀ _ (pow_ne_zero _ hq0Aux)
      simp only [hy]
    have h2 : (N : ℚ) = 0 := by rw [h1, hP, mul_zero]
    exact_mod_cast h2
  have hcong : (q : ℤ) ^ D * eval z P ≡ N [ZMOD (p : ℤ) ^ n] := by
    rw [eval_eq', Finset.mul_sum, hXEq_2]
    refine Int.ModEq.sum fun d hd => ?_
    rw [mul_left_comm ((q : ℤ) ^ D), prodEqSum_4 (q : ℤ) e d z D (hW d hd)]
    exact ((Int.ModEq.prod fun i _ => (hz i).pow (d i)).mul_left _).mul_left _
  have hdvd : (p : ℤ) ^ n ∣ (q : ℤ) ^ D * eval z P := by
    rw [hN] at hcong
    exact (Int.modEq_zero_iff_dvd).mp hcong
  have hcop : IsCoprime ((p : ℤ) ^ n) ((q : ℤ) ^ D) := by
    refine IsCoprime.pow ?_
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h => hpq (Int.natCast_dvd_natCast.mpr h))
  exact hcop.dvd_of_dvd_mul_left hdvd
/-- 分情况证明条件 MvPolyPrimeCond_13。 -/ theorem arithmeticAux_68 : MvPolyPrimeCond_13 := by
  intro ι κ φ _ _ _ n s k pl w y e ρ q p z hp hpq hρ hw hz
  refine ⟨fun v => ?_, fun c => powDvdEval_3 n q p hp hpq y z e (ρ c) (hρ c) hz⟩
  intro l
  rcases v with _ | i | ⟨i, g⟩
  · simp [elimTraceEnd_4, elimTraceEnd_5, eisensteinSeriesUpperHalfPlane]
  · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hz m
    · simp [elimTraceEnd_4, elimTraceEnd_5, eisensteinSeriesUpperHalfPlane]
    · simp only [elimTraceEnd_4, elimTraceEnd_5, eisensteinSeriesUpperHalfPlane, eval_X]
      rw [← hw j j.isLt f]
      exact hz _
    · simp only [elimTraceEnd_4, elimTraceEnd_5, eisensteinSeriesUpperHalfPlane]
      split_ifs
      · exact hz m
      · simp
    · simp [elimTraceEnd_4, elimTraceEnd_5, eisensteinSeriesUpperHalfPlane]
  · simp only [elimTraceEnd_4, elimTraceEnd_5, pow_zero, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _ <;> simp [eisensteinSeriesUpperHalfPlane]
end Arithmetic.E.ConstStmt
end

section -- P.M30708
open scoped NNReal
namespace Arithmetic.E.ConstStmt
open Arithmetic.ConstTuple
/-- 逐步推得条件 SubgroupElimCond。 -/ theorem constantSizeCUnfold : SubgroupElimCond := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ constantSizeC k := by
    unfold constantSizeC
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hM : ∀ m : ι, maxSubgroup x m ≤ 1 := fun m => by
    unfold maxSubgroup
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show subgroupAux_14 x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl
end Arithmetic.E.ConstStmt
end

section -- P.M29216
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
namespace DivLeDivOfNonnegLeftHQTheory
/-- 化简后得到 intHt 0 = 0。 -/ theorem valueEqZero_128 : intHt 0 = 0 := by simp [intHt]
/-- 给出 intHt (a : ℤ) 的上界。 -/ theorem logBound_44 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    intHt (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have hALeB : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have diffExp : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : intHt (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith
/-- 用多项式估计证明 (24 : ℝ) ≤ constantSizeC k 等条件。 -/
theorem valEqZero23 (h11Aux : ConstantSizeCIntermediateField) {k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    (24 : ℝ) ≤ constantSizeC k ∧ 2 / (constantSizeC k : ℝ) ≤ eCImpl k / k ∧ eCImpl k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((gBA d n k s + 2) * (k + 1)) + 2 ≤ eCImpl k / k * constantSizeC k := by
  obtain ⟨-, -, -, -, hg, -, hlast⟩ := h11Aux k s hk hs
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hR1 : (1:ℝ) ≤ constantSizeC k := by exact_mod_cast oneLeConstantSizeC k
  have hk3 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : eCImpl k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold eCImpl; ring
  have logAux_152 : 0 ≤ Real.log (constantSizeC k : ℝ) := Real.log_nonneg hR1
  have hLog3 : 0 ≤ Real.log ((k:ℝ) + 1) := Real.log_nonneg (by linarith)
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have h2 : 2 ≤ (constantSizeC k : ℝ) / (12 * (k:ℝ) ^ 3) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k) logAux_152, mul_nonneg (by linarith : (0:ℝ) ≤ k) hLog3]
  have zModCastHom_3 : 24 * (k:ℝ) ^ 3 ≤ constantSizeC k := by rw [le_div_iff₀ hpos] at h2; linarith
  refine ⟨by nlinarith, ?_, ?_, (hg d n hd hn).2.1⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith
/-- 用线性估计证明 intHt 0 ≤ (t - 1 / R) * J。 -/ theorem aevalEqCoeff {t R J : ℝ} (hJA : 0 ≤ J) (ht : 1 / R ≤ t) : intHt 0 ≤ (t - 1 / R) * J := by
  rw [valueEqZero_128]; exact mul_nonneg (by linarith) hJA
/-- 用线性估计证明 a ≤ (t - 1 / R) * J。 -/ theorem hasDerivAtGtAeval {a τ t e R J : ℝ} (hJA : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) hJA
  linarith
/-- 用多项式估计证明 a ≤ (t - 1 / R) * J。 -/ theorem arrEq {a t R J : ℝ} (ht : t = 1) (hJA : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hJA
  nlinarith
/-- 用多项式估计证明 2 * a ≤ (t - 1 / R) * J。 -/ theorem mulBoundAux_16 {a t R J : ℝ} (ht : t = 1) (hJA : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hJA
  nlinarith
/-- 用线性估计证明 a ≤ (t - 1 / R) * J。 -/ theorem mulLeAck {a L t τ e R J : ℝ} (ha : a ≤ L) (hL : L + 2 ≤ e * R) (ht : τ + e ≤ t) (hτ : 0 ≤ τ)
    (he : 2 / R ≤ e) (hR : 0 < R) (hRLeJ : R ≤ J) : a ≤ (t - 1 / R) * J := by
  have hr : 0 < 1 / R := by positivity
  have h2 : 2 * (1 / R) ≤ e := by rw [show 2 * (1 / R) = 2 / R by ring]; exact he
  have h1 : 0 ≤ e - 1 / R := by linarith
  have h3 : (e - 1 / R) * R ≤ (t - 1 / R) * J := mul_le_mul (by linarith) hRLeJ hR.le (by linarith)
  have h4 : (e - 1 / R) * R = e * R - 1 := by rw [sub_mul, one_div, inv_mul_cancel₀ hR.ne']
  linarith
/-- 用多项式估计证明 a ≤ (t - 1 / R) * J。 -/ theorem a4A {a t L Q' R J e : ℝ} (ht : t = 1) (ha : a ≤ J / Q' + L) (hQ' : R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (hRLeJ : R ≤ J) : a ≤ (t - 1 / R) * J := by
  subst ht
  have hIdealEqPosOfNeZero : 0 < R := by linarith
  have hJ0Aux : 0 ≤ J := by linarith
  have h1 : J / Q' ≤ J / R := div_le_div_of_nonneg_left hJ0Aux hIdealEqPosOfNeZero hQ'
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left hJ0Aux (by norm_num) hR
  have h3 : e * R ≤ R / 12 := by nlinarith
  have h4 : (1 - 1 / R) * J = J - J / R := by ring
  rw [h4]; linarith
/-- 改写后证明 Q * intHt 0 ≤ J。 -/ theorem submodAux_50 {Q J : ℝ} (hJA : 0 ≤ J) : Q * intHt 0 ≤ J := by rw [valueEqZero_128, mul_zero]; exact hJA
/-- 逐步推得 Q * a ≤ J。 -/ theorem intermediateFieldBound {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (hJA : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith
/-- 逐步推得 Q * a ≤ J。 -/ theorem valuationBound_18 {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (hJA : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have hIdealEqPosOfNeZero : 0 < R := by linarith
  have hJ0Aux : 0 ≤ J := by nlinarith
  have hLtOfLtOfLeEq_12 : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ hLtOfLtOfLeEq_12 hIdealEqPosOfNeZero]; nlinarith
  have h1Impl : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 hJ0Aux
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left hJ0Aux (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have h6Aux : Q * R ≤ J := by nlinarith
  nlinarith
end DivLeDivOfNonnegLeftHQTheory
open DivLeDivOfNonnegLeftHQTheory in
/-- 用反证法证明条件 CardMvPolyCond_18。 -/ theorem cardConstantSizeC_2 : CardMvPolyCond_18 := by
  intro mulNegOfNegOfPos h11Aux ι κ φ _ _ _ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg Q J z ρ u g τ γ x hJA hH hA hMvPEqK
  have hk : 1 ≤ k := by omega
  obtain ⟨hHQQ_5, he2Impl, hOneDivEq, hL⟩ := valEqZero23 h11Aux (d := Fintype.card ι) (n := n) hk dvdRflAlg c1 ofNat2
  have hIdealEqPosOfNeZero : (0:ℝ) < constantSizeC k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (constantSizeC k : ℝ) ≤ J := by exact_mod_cast hJA
  have hAevalGtElim : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have hRLeJ : (constantSizeC k : ℝ) ≤ J := by nlinarith
  have hIdealEqBy : (0:ℝ) < J := by linarith
  have hJ0Aux : (0:ℝ) ≤ J := hIdealEqBy.le
  have he1 : 1 / (constantSizeC k : ℝ) ≤ eCImpl k / k := by
    have : 1 / (constantSizeC k : ℝ) ≤ 2 / (constantSizeC k : ℝ) := by gcongr; norm_num
    linarith
  have hConstantSizeCEq : (constantSizeC k : ℝ) ≤ (((Q + 1) * constantSizeC k : ℕ) : ℝ) := by push_cast; nlinarith
  have hAddEqLeRfl : ((Q:ℝ) + 1) * (constantSizeC k : ℝ) ≤ (((Q + 1) * constantSizeC k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hQPos : 0 < (Q + 1) * constantSizeC k := Nat.mul_pos (Nat.succ_pos Q) (oneLeConstantSizeC k)
  obtain ⟨hz, hρ, hu⟩ := hH
  have inl57 : ∀ l, 0 ≤ τ l := fun l => by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ intHt (z l) := Real.log_nonneg (le_max_left _ _)
    have : τ l * J < 0 := mul_neg_of_neg_of_pos h hIdealEqBy
    linarith [(hz l).1]
  obtain ⟨-, hA2, -⟩ := hA
  have htMImpl : ∀ m, 1 / (constantSizeC k : ℝ) ≤ (maxSubgroup x m : ℝ) := fun m => by linarith [(hA2 m).1, inl57 m]
  have htT : ∀ l, 1 / (constantSizeC k : ℝ) ≤ (subgroupAux_14 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (constantSizeC k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one hIdealEqPosOfNeZero]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact htMImpl m
    · exact h1
    · exact h1
    · exact htMImpl m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (trEnd ι n s k + 1)) m, ((gp m : ℕ)) ≤ gBA (Fintype.card ι) n k s := fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change intHt (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u v l) ≤ ((subgroupAux_14 (κ := κ) x l : ℝ) - 1 / (constantSizeC k : ℝ)) * J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact aevalEqCoeff hJ0Aux (htT _)
    · exact aevalEqCoeff hJ0Aux (htT _)
    · exact aevalEqCoeff hJ0Aux (htT _)
    · exact aevalEqCoeff hJ0Aux (htT _)
    · exact aevalEqCoeff hJ0Aux (htT _)
    · exact hasDerivAtGtAeval hJ0Aux (hz m).1 (hA2 m).1 he1
    · exact aevalEqCoeff hJ0Aux (htT _)
    · exact arrEq NNReal.coe_one hJ0Aux ((hu j j.2).1 f).2.2.2 hHQQ_5
    · by_cases hji : j ≤ i
      · have hvAux : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = z m := if_pos hji
        rw [hvAux]; exact hasDerivAtGtAeval hJ0Aux (hz m).1 (hA2 m).1 he1
      · have hvAux : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 := if_neg hji
        rw [hvAux]; exact aevalEqCoeff hJ0Aux (htT _)
    · exact aevalEqCoeff hJ0Aux (htT _)
    · exact mulLeAck (logBound_44 k (hgp gp m)) hL (hA2 m).1 (inl57 m) he2Impl hIdealEqPosOfNeZero hRLeJ
    · exact a4A NNReal.coe_one (mulNegOfNegOfPos ι k _ (gBA (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1 hQPos
        (hgp gp) (hρ c).1) hConstantSizeCEq hHQQ_5 hL hOneDivEq hRLeJ
    · exact a4A NNReal.coe_one (mulNegOfNegOfPos ι k _ (gBA (Fintype.card ι) n k s) J (u j f) (fun m => (gp m : ℕ)) c1 hQPos
        (hgp gp) ((hu j j.2).1 f).1) hConstantSizeCEq hHQQ_5 hL hOneDivEq hRLeJ
    · by_cases hji : j ≤ i
      · have hvAux : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : ℤ) := if_pos hji
        rw [hvAux]; exact mulLeAck (logBound_44 k (hgp gp m)) hL (hA2 m).1 (inl57 m) he2Impl hIdealEqPosOfNeZero hRLeJ
      · have hvAux : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 := if_neg hji
        rw [hvAux]; exact aevalEqCoeff hJ0Aux (htT _)
    · exact aevalEqCoeff hJ0Aux (htT _)
  · intro v hvAux l
    change (Q : ℝ) * intHt (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u v l) ≤ J
    rcases v with _ | i | ⟨i, gp⟩
    · exact submodAux_50 hJ0Aux
    · exact absurd rfl (hvAux i)
    · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact intermediateFieldBound hAevalGtElim (logBound_44 k (hgp gp m)) hL hOneDivEq hIdealEqPosOfNeZero hJ'
      · exact valuationBound_18 hAevalGtElim (mulNegOfNegOfPos ι k _ (gBA (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1 hQPos
          (hgp gp) (hρ c).1) hAddEqLeRfl hHQQ_5 hL hOneDivEq hJ'
      · exact valuationBound_18 hAevalGtElim (mulNegOfNegOfPos ι k _ (gBA (Fintype.card ι) n k s) J (u j f) (fun m => (gp m : ℕ)) c1 hQPos
          (hgp gp) ((hu j j.2).1 f).1) hAddEqLeRfl hHQQ_5 hL hOneDivEq hJ'
      · by_cases hji : j ≤ i
        · have hvAux : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
              ((gp m : ℕ) : ℤ) := if_pos hji
          rw [hvAux]; exact intermediateFieldBound hAevalGtElim (logBound_44 k (hgp gp m)) hL hOneDivEq hIdealEqPosOfNeZero hJ'
        · have hvAux : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 := if_neg hji
          rw [hvAux]; exact submodAux_50 hJ0Aux
      · exact submodAux_50 hJ0Aux
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change subgroupAux_25 κ x i l = subgroupAux_14 (κ := κ) x l ∨ (subgroupAux_25 κ x i l = 0 ∧ eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) l = 0)
    unfold subgroupAux_25
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [subgroupAux_10]) hl
      · exact absurd (by simp [subgroupAux_10]) hl
      · exact absurd (by simp [subgroupAux_10]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [subgroupAux_10, h])
        exact if_neg hji
      · exact absurd (by simp [subgroupAux_10]) hl
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hpf
      have hfi : x.2.2.2 i f = true := (List.mem_filter.1 hf).2
      have hf' := (hu i i.2).1 f
      have hinAux := hMvPEqK i f hfi
      rw [le_div_iff₀ hIdealEqBy] at hinAux
      change 0 < eval z (u i f) ∧ J / (constantSizeC k : ℝ) ≤ intHt (eval z (u i f)) ∧
        2 * intHt (eval z (u i f)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (constantSizeC k : ℝ)) * J
      refine ⟨hf'.2.2.1, ?_, mulBoundAux_16 NNReal.coe_one hJ0Aux hf'.2.2.2 hHQQ_5⟩
      have : J / (constantSizeC k : ℝ) = 1 / (constantSizeC k : ℝ) * J := by ring
      rw [this]; exact hinAux
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hu i i.2).2.1 hab) (List.Nodup.filter _ (Finset.nodup_toList _))
end Arithmetic.ConstTuple
end
end

section -- P.M55848
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF MvPolynomial ConstTuple ConstTuple.DivLeDivOfNonnegLeftHQTheory
/-- 逐步推得 Q * a ≤ J。 -/ theorem mulLeJ {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (hJA : 0 ≤ J) (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith
/-- 分情况证明条件 CardMvPoCond。 -/ theorem hJAux : CardMvPoCond := by
  intro mulNegOfNegOfPos h11Aux ι κ φ _ _ _ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg Q J pl w g τ γ M q y e ρ x hJA hτ hw hMBd hyeImpl hρ hQQ_2 hA
  have hk : 1 ≤ k := by omega
  obtain ⟨hHQQ_5, he2Impl, hOneDivEq, hL⟩ := valEqZero23 h11Aux (d := Fintype.card ι) (n := n) hk dvdRflAlg c1 ofNat2
  have hIdealEqPosOfNeZero : (0:ℝ) < constantSizeC k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (constantSizeC k : ℝ) ≤ J := by exact_mod_cast hJA
  have hAevalGtElim : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have hRLeJ : (constantSizeC k : ℝ) ≤ J := by nlinarith
  have hIdealEqBy : (0:ℝ) < J := by linarith
  have hJ0Aux : (0:ℝ) ≤ J := hIdealEqBy.le
  have he1 : 1 / (constantSizeC k : ℝ) ≤ eCImpl k / k := by
    have : 1 / (constantSizeC k : ℝ) ≤ 2 / (constantSizeC k : ℝ) := by gcongr; norm_num
    linarith
  have hAddEqLeRfl : ((Q:ℝ) + 1) * (constantSizeC k : ℝ) ≤ (((Q + 1) * constantSizeC k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * constantSizeC k : ℕ) : ℝ) := by nlinarith
  have hQPos : 0 < (Q + 1) * constantSizeC k := Nat.mul_pos (Nat.succ_pos Q) (oneLeConstantSizeC k)
  have inl57 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have htMImpl : ∀ m, 1 / (constantSizeC k : ℝ) ≤ (maxSubgroup x m : ℝ) := fun m => by linarith [(hA2 m).1, inl57 m]
  have htT : ∀ l, 1 / (constantSizeC k : ℝ) ≤ (subgroupAux_14 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (constantSizeC k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one hIdealEqPosOfNeZero]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact htMImpl m
    · exact h1
    · exact h1
    · exact htMImpl m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (trEnd ι n s k + 1)) m, ((gp m : ℕ)) ≤ gBA (Fintype.card ι) n k s := fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have htLeRk : ∀ l, (Q:ℝ) * (intHt (y l) - e l * Real.log q) ≤ J := fun l =>
    mulLeJ hAevalGtElim hQQ' hJ0Aux (hyeImpl l).2
  have hz0Aux : ∀ l : sgA ι κ φ s, ((0:ℕ):ℝ) * Real.log q ≤ ((subgroupAux_14 (κ := κ) x l : ℝ) - 1 / (constantSizeC k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) hJ0Aux
  have hs0 : ∀ a : ℤ, (Q:ℝ) * intHt a ≤ J → (Q:ℝ) * (intHt a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have hplAux : ∀ (j : Fin s) (f : φ), (e (pl j f) : ℝ) * Real.log q ≤ J / 4 := fun j f => by
    have h1 := (hyeImpl (pl j f)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j f)).2 hJ0Aux
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((elimTraceEnd_5 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤ ((subgroupAux_14 (κ := κ) x l : ℝ) - 1 / (constantSizeC k : ℝ)) * J ∧
      (Q : ℝ) * (intHt (elimTraceEnd_4 (s := s) (k := k) n y w ρ pl v l) - ((elimTraceEnd_5 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hasDerivAtGtAeval hJ0Aux (hyeImpl m).1 (hA2 m).1 he1, htLeRk m⟩
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · refine ⟨arrEq NNReal.coe_one hJ0Aux (hplAux j f) hHQQ_5, ?_⟩
      have h := htLeRk (pl j f)
      rw [hQQ_2 j j.2 f] at h
      exact h
    · by_cases hji : j ≤ i
      · have hvAux : elimTraceEnd_4 (s := s) (k := k) n y w ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = y m := if_pos hji
        have htRank : elimTraceEnd_5 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = e m := if_pos hji
        rw [hvAux, htRank]; exact ⟨hasDerivAtGtAeval hJ0Aux (hyeImpl m).1 (hA2 m).1 he1, htLeRk m⟩
      · have hvAux : elimTraceEnd_4 (s := s) (k := k) n y w ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 := if_neg hji
        have htRank : elimTraceEnd_5 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 := if_neg hji
        rw [hvAux, htRank]; exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (intermediateFieldBound hAevalGtElim (logBound_44 k (hgp gp m)) hL hOneDivEq hIdealEqPosOfNeZero hJ')⟩
    · exact ⟨hz0Aux _, hs0 _ (valuationBound_18 hAevalGtElim (mulNegOfNegOfPos ι k _ (gBA (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1
        hQPos (hgp gp) (hρ c)) hAddEqLeRfl hHQQ_5 hL hOneDivEq hJ')⟩
    · have hvAux : elimTraceEnd_4 (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inl (j, f)))) = ((gp (pl j f) : ℕ) : ℤ) := by
        show eval (fun m => ((gp m : ℕ) : ℤ)) (X (pl j f) : MvPolynomial ι ℤ) = _
        rw [MvPolynomial.eval_X]
      rw [hvAux]
      exact ⟨hz0Aux _, hs0 _ (intermediateFieldBound hAevalGtElim (logBound_44 k (hgp gp _)) hL hOneDivEq hIdealEqPosOfNeZero hJ')⟩
    · by_cases hji : j ≤ i
      · have hvAux : elimTraceEnd_4 (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = ((gp m : ℕ) : ℤ) := if_pos hji
        rw [hvAux]; exact ⟨hz0Aux _, hs0 _ (intermediateFieldBound hAevalGtElim (logBound_44 k (hgp gp m)) hL hOneDivEq hIdealEqPosOfNeZero hJ')⟩
      · have hvAux : elimTraceEnd_4 (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 := if_neg hji
        rw [hvAux]; exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
  · intro v hvAux
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (hvAux i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change subgroupAux_25 κ x i l = subgroupAux_14 (κ := κ) x l ∨ (subgroupAux_25 κ x i l = 0 ∧ elimTraceEnd_4 (s := s) (k := k) n y w ρ pl (.inr (.inl i)) l = 0)
    unfold subgroupAux_25
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [subgroupAux_10]) hl
      · exact absurd (by simp [subgroupAux_10]) hl
      · exact absurd (by simp [subgroupAux_10]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [subgroupAux_10, h])
        exact if_neg hji
      · exact absurd (by simp [subgroupAux_10]) hl
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hpf
      obtain ⟨-, hw0, hWMemM, hwJ⟩ := (hw i i.2).1 f
      change 0 < w i f ∧ ¬ (q : ℤ) ∣ w i f ∧ 2 * intHt (w i f) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (constantSizeC k : ℝ)) * J
      exact ⟨hw0, fun hq => hMBd (hq.trans hWMemM), mulBoundAux_16 NNReal.coe_one hJ0Aux hwJ hHQQ_5⟩
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hw i i.2).2 hab) (List.Nodup.filter _ (Finset.nodup_toList _))
end Arithmetic.E.ConstStmt
end
end

section -- P.M00535
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 relativeFinrank)
section dep152
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → WittVectorSubfieldCarrier p)
/-- 用IhCases定义 submodDep_16。 -/ def submodDep_16 : IhCases ι V → Submodule (ResGeo.PFC p) (smDep5 p dep (ResGeo.PFC p) N)
  | .t z T θ => (smDep4 dep _ (y z) (valLtOne2 T) (θ * N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype
  | .c ω γ => (smDep6 p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype
/-- 用sm6定义 submodDep_8。 -/ def submodDep_8 : sm6 (IhCases ι V) → Submodule (ResGeo.PFC p) (smDep5 p dep (ResGeo.PFC p) N)
  | .atom a => submodDep_16 p dep N y a
  | .sup x x' => submodDep_8 x ⊓ submodDep_8 x'
  | .inf x x' => submodDep_8 x ⊔ submodDep_8 x'
/-- 用维数定义 finrankSubmodDep。 -/ def finrankSubmodDep (x x' : sm6 (IhCases ι V)) : ℝ :=
  ((Module.finrank (ResGeo.PFC p) (submodDep_8 p dep N y x') : ℝ) -
    Module.finrank (ResGeo.PFC p) (submodDep_8 p dep N y x ⊓ submodDep_8 p dep N y x' : Submodule _ _)) /
    Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N)
/-- 用存在条件刻画与h有关的性质。 -/ def DepSubmodDepCond (w : sm6 (IhCases ι V)) (Q : psIdl (ResGeo.PFC p) dep) : Prop :=
  ∃ h : Q ∈ smDep5 p dep (ResGeo.PFC p) N, (⟨Q, h⟩ : smDep5 p dep (ResGeo.PFC p) N) ∈ submodDep_8 p dep N y w
end dep152
/-- 给出 evalWittVector 的逐点定义。 -/ def evalWittVector (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) :
    Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n) := fun c => eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c)
section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ} {p : ℕ} [Fact p.Prime]
open Classical in
/-- 用elim6定义 elimTraceEnd_2。 -/
def elimTraceEnd_2 (n : ℕ) (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) :
    elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → WittVectorSubfieldCarrier p
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => z (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : WittVectorSubfieldCarrier p)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : WittVectorSubfieldCarrier p)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : WittVectorSubfieldCarrier p)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : WittVectorSubfieldCarrier p) else 0
    | .inr (.inr (.inr (.inr _))) => 0
/-- 给出 valuesAux 的逐点定义。 -/ def valuesAux (n : ℕ) (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (v : elim6 ι s (trEnd ι n s k)) : sgA ι κ Unit s → WittVectorSubfieldCarrier p :=
  Pt.valBd3 (fun l => n - subgroupAux_11 ι κ Unit n s l) (elimTraceEnd_2 (s := s) (k := k) n z ρ pl v)
end values
section othersAux
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ}
open Classical in
/-- 用elim6定义 elimTraceEnd。 -/ def elimTraceEnd (n : ℕ) (y : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (pl : ℕ → ι) :
    elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → 𝓞 F
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => y (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : 𝓞 F)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : 𝓞 F)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : 𝓞 F)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : 𝓞 F) else 0
    | .inr (.inr (.inr (.inr _))) => 0
open Classical in
/-- 用elim6定义 elimTraceEnd_3。 -/ def elimTraceEnd_3 (n : ℕ) (e : ι → ℕ) (pl : ℕ → ι) : elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => e (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end othersAux
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end

section -- P.M42997
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 relativeFinrank)
/-- 规定维数所需满足的全称条件。 -/ def PrimeDepCond_7 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → WittVectorSubfieldCarrier p) (x x' x'' : sm6 (IhCases ι V)), x.eval (submodSubfield_13 p dep N y) = (submodDep_8 p dep N y x).dualAnnihilator ∧
  evalSubmodSubfield p dep N y x x' = finrankSubmodDep p dep N y x x' ∧ 0 ≤ evalSubmodSubfield p dep N y x x' ∧ evalSubmodSubfield p dep N y x x' ≤ 1 ∧
  (submodDep_8 p dep N y x' ≤ submodDep_8 p dep N y x → evalSubmodSubfield p dep N y x x' = 0) ∧
  evalSubmodSubfield p dep N y x x'' ≤ evalSubmodSubfield p dep N y x x' + evalSubmodSubfield p dep N y x' x'' ∧
  evalSubmodSubfield p dep N y x (x' ⊓ x'') ≤ evalSubmodSubfield p dep N y x x' + evalSubmodSubfield p dep N y x x'' ∧
  evalSubmodSubfield p dep N y (x ⊔ x') x'' ≤ evalSubmodSubfield p dep N y x x'' + evalSubmodSubfield p dep N y x' x''
/-- 用存在条件刻画与维数有关的性质。 -/ def PrimeDepCond_12 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → WittVectorSubfieldCarrier p) (v : V) (θ : ℝ) (x' : sm6 (IhCases ι V)) (F : psIdl (ResGeo.PFC p) dep), ev (ResGeo.PFC p) dep (y v) F ≠ 0 → 0 < θ →
  (∀ G ∈ smDep6 p dep (ResGeo.PFC p) 1 (θ * N), ∃ h : F * G ∈ smDep5 p dep (ResGeo.PFC p) N,
      (⟨F * G, h⟩ : smDep5 p dep (ResGeo.PFC p) N) ∈ submodDep_8 p dep N y x') → (Module.finrank (ResGeo.PFC p) (smDep6 p dep (ResGeo.PFC p) 1 (θ * N)) : ℝ) /
      Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N) ≤ evalSubmodSubfield p dep N y (.atom (.t v Finset.univ θ)) x'
/-- 限制 smDep4 dep (ResGeo.PFC p) y (valLtOne2 T) θ 的上界。 -/
def PrimeDepCond_4 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ)
    (y y' : ι → WittVectorSubfieldCarrier p) (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) → T ⊆ T' →
  smDep4 dep (ResGeo.PFC p) y (valLtOne2 T) θ ≤ smDep4 dep (ResGeo.PFC p) y' (valLtOne2 T') θ
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end

section -- P.M04642
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 relativeFinrank)
/-- 规定有限类型的基数所需满足的全称条件。 -/ def CardPrimeCond : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι Unit s k) (N : ℝ), MaxSubgroupCond x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p → ∀ (i : Fin s) (P : Fin (max6 k s (i + 1) N) → psIdl (ResGeo.PFC p) (fun _ : ι => n)),
      (∀ a, P a ∈ submodSubfield_8 p n k (evalWittVector p n ρ) τ γ (fun j (_ : Unit) => grpOver p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s), R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
        R ∈ smDep p _ _ 1 (intermediateFieldIoc_2 k s (i + 1) * N) →
        DepSubmodDepCond p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (sgElim κ n x i)
          ((∏ a, supId (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)
/-- 规定有限类型的基数所需满足的全称条件。 -/ def CardPrimeCond_8 : Prop := PrimeDepCond_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) → constantSizeC k < p → (constantSizeC k : ℝ) ≤ N →
    ∀ (i : Fin s) (B : ProjH (fun _ : κ => n)) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) (DA : ℝ),
      3 * intermediateFieldAux_2 k s * N < idlEqP p 1 B → A ∈ smDep p _ _ 1 DA → k * idlEqP p 1 B + DA < N →
      DepSubmodDepCond p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (singleLe κ n i ⊓ natAddZeta κ n)
        (supId (κ := κ) (φ := Unit) (s := s) p n
          (ev (ResGeo.PFC p) (fun _ : κ => n) (evalWittVector p n ρ) (monomial B 1)) * A)
/-- 规定有限类型的基数所需满足的全称条件。 -/ def CardPrimeCond_3 : Prop := PrimeDepCond_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (N : ℝ),
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) (DA : ℝ),
      0 ≤ gg → (gg + 3 * intermediateFieldAux_2 k s) * N < E → A ∈ smDep p _ _ 1 DA → k * (E : ℝ) + DA < N →
      DepSubmodDepCond p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
        (singleLe κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + intermediateFieldAux_2 k s)))
        (supId (κ := κ) (φ := Unit) (s := s) p n (grpOver p _ _ (X (pl i))) ^ E * A)
/-- 用存在条件刻画与有限类型的基数有关的性质。 -/ def CardPrimeCond_7 : Prop := PrimeDepCond_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (N : ℝ),
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N →
    ∀ (i : Fin s) (C : psIdl (ResGeo.PFC p) (fun _ : ι => n)) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) (ElimCardValSubringCond DA : ℝ),
      0 < (i : ℕ) → C ∈ smDep p _ _ 1 ElimCardValSubringCond → A ∈ smDep p _ _ 1 DA → ElimCardValSubringCond + DA < N →
      ∃ S : Finset (ProjH (fun _ : ι => n)), (∀ J ∈ S, idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N ∧
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈ smDep p _ _ 1 ElimCardValSubringCond ∧
          ∀ i' : Fin s, i' < i → subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              smDep p _ _ (valLtOne2 (subgroupAux_10 κ i')) (2 * intermediateFieldAux_2 k s * N)) ∧
        DepSubmodDepCond p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (singleLe κ n i) (supId (κ := κ) (φ := Unit) (s := s) p n C * A -
          ∑ J ∈ S, subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) * A)
/-- 规定维特向量所需满足的全称条件。 -/ def PrimeMvPolyCond_14 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι), 0 < n → 1 ≤ k → (∀ c, (ρ c).totalDegree ≤ k) →
  (∀ j, j < s → supId (κ := κ) (φ := Unit) (s := s) p n (grpOver p _ _ (X (pl j))) ∈ smDep p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) 1 k) ∧
  ∀ B : ProjH (fun _ : κ => n), supId (κ := κ) (φ := Unit) (s := s) p n
      (ev (ResGeo.PFC p) (fun _ : κ => n) (evalWittVector p n ρ) (monomial B 1)) ∈ smDep p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) 1 (k * idlEqP p 1 B)
/-- 要求满足 CardPrimeCond。 -/
def ArithAllDegreesFormCond_40 : Prop := PrimeDepCond_4 → ConstantSizeCIntermediateField → CardPrimeCond_2 → PrimeMvPolyCond_14 → CardPrimeCond_8 → CardPrimeCond_3 → CardPrimeCond_7 → CardPrimeCond
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end

section -- P.M26569
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial ConstTuple
open APF.PPM (sm6 relativeFinrank)
namespace CardPrimeCond_7
/-- 用归纳法证明左端元素属于 submodDep_8 p dep N y (sm6.sm45 x₀ l)。 -/
theorem qMemSubmodDep_7 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → WittVectorSubfieldCarrier p} {q : smDep5 p dep (ResGeo.PFC p) N} (x₀ : sm6 (IhCases ι V)) (l : List (sm6 (IhCases ι V)))
    (h0 : q ∈ submodDep_8 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ submodDep_8 p dep N y w) : q ∈ submodDep_8 p dep N y (sm6.sm45 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ submodDep_8 p dep N y a ⊓ submodDep_8 p dep N y (sm6.sm45 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩
variable {ι κ : Type} {m s k : ℕ} {p : ℕ} [Fact p.Prime]
/-- 给出 subgroupAux_11 ι κ Unit (m + 1) s t 的上界。 -/ theorem addBound_177 : ∀ t : sgA ι κ Unit s, subgroupAux_11 ι κ Unit (m + 1) s t ≤ m + 1 := by
  intro t
  unfold subgroupAux_11
  split <;> omega
/-- 改写后证明总次数的等式。 -/ theorem depInl [Fintype ι] [Fintype κ] (i : Fin s) (y : Pt p (sgA ι κ Unit s) (ResGeo.PFC p))
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) = y (.inl l)) (l : ι) :
    WVD.AnalyticAtH (dep10 (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p) (m + 1) (subgroupAux_10 κ i) y) (-1) m
      (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i l) := by
  have hm := depMem9 (dep := subgroupAux_11 ι κ Unit (m + 1) s) (K := ResGeo.PFC p) (n := m + 1) (subgroupAux_10 κ i)
    y (.inl l : sgA ι κ Unit s) (show m < subgroupAux_11 ι κ Unit (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := depMem9 (dep := subgroupAux_11 ι κ Unit (m + 1) s) (K := ResGeo.PFC p) (n := m + 1) (subgroupAux_10 κ i)
    y (.inr (.inr (.inr (.inl (i, l)))) : sgA ι κ Unit s)
    (show m < subgroupAux_11 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  simp only [RenameXSupportMonomSubsetTheory.inlMembership_3, RenameXSupportMonomSubsetTheory.inrMembership_4, ↓reduceIte] at hm hc
  have e1 : -(p : ℤ) ^ (m + 1 - subgroupAux_11 ι κ Unit (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - subgroupAux_11 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  have key : totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i l = (aevalId p (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p) (.inl l) -
          Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit (m + 1) s)) y (.inl l)) -
        (aevalId p (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p) (.inr (.inr (.inr (.inl (i, l))))) -
          Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit (m + 1) s)) y
            (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [totalDegreeLeAeval, subgroupSubfield, Pt.map, hy]
    abel
  rw [key]
  exact RenameXSupportMonomSubsetTheory.subEqAddNeg_2 hm hc
/-- 化简后得到valuesAux的等式。 -/
theorem valuesAux_2 [Fintype ι] [Fintype κ] (n : ℕ) (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (trEnd ι n s k + 1)) (l : ι) : valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
      valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inl l) := by
  simp [valuesAux, Pt.valBd3, elimTraceEnd_2, subgroupAux_11]
end CardPrimeCond_7
open APF.PPM.WCP.SuppWt (qMemDep2 valNonneg21) in
/-- 借助整数运算证明条件 CardPrimeCond_7。 -/ theorem supEqSubfield : CardPrimeCond_7 := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N _ _ i C A ElimCardValSubringCond DA _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have hZModEq_7 : supId (κ := κ) (φ := Unit) (s := s) p (m + 1) C = ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support,
        subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
          ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) := by
    rw [← RenameXSupportMonomSubsetTheory.inlGt_2 (κ := κ) (φ := Unit) (m := m) (s := s) (p := p) C,
      ← RenameXSupportMonomSubsetTheory.pointSubmod_3 (ι := ι) (κ := κ) (φ := Unit) (m := m) (p := p) i, eval10 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [RenameXSupportMonomSubsetTheory.pointSubmodGt]
  have hdegAux : ∀ J : ProjH (fun _ : ι => m + 1), subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
        ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈
        smDep p _ _ 1 ElimCardValSubringCond := by
    intro J
    have hB := RenameXSupportMonomSubsetTheory.depMembership_18 (CardPrimeCond_7.addBound_177 (ι := ι) (κ := κ) (s := s)) zero_le_one
      (RenameXSupportMonomSubsetTheory.depUniv (p := p) i) (depMem J hC)
    have hH := RenameXSupportMonomSubsetTheory.monomialMemDep_2 (CardPrimeCond_7.addBound_177 (ι := ι) (κ := κ) (s := s))
      (RenameXSupportMonomSubsetTheory.depAux_42 (p := p) Finset.univ i) J 1
    rw [RenameXSupportMonomSubsetTheory.pointSubmodGt, APF.PPM.WCP.SuppWt.univEqOne] at hB
    rw [APF.PPM.WCP.SuppWt.univEqOne] at hH
    exact qMemDep2 (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mulDep hB hH)
  have hoff : ∀ J : ProjH (fun _ : ι => m + 1), idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N → ∀ i' : Fin s, i' < i →
      subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
        ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈
        smDep p _ _ (valLtOne2 (subgroupAux_10 κ i')) (2 * intermediateFieldAux_2 k s * N) := by
    intro J hJA i' hi'
    have hB := RenameXSupportMonomSubsetTheory.depMembership_18 (CardPrimeCond_7.addBound_177 (ι := ι) (κ := κ) (s := s)) le_rfl
      (RenameXSupportMonomSubsetTheory.depPointSubmod (p := p) hi') (depMem J hC)
    have hH := RenameXSupportMonomSubsetTheory.monomialMemDep_2 (CardPrimeCond_7.addBound_177 (ι := ι) (κ := κ) (s := s))
      (RenameXSupportMonomSubsetTheory.depAux_42 (p := p) (subgroupAux_10 κ i') i) J 1
    rw [RenameXSupportMonomSubsetTheory.pointSubmodGt] at hB
    exact qMemDep2 (fun _ => le_rfl)
      (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact hJA) (mulDep hB hH)
  refine ⟨(isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter (fun J => idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N), fun J hJA => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hJA).2
    exact ⟨hJ', hdegAux J, hoff J hJ'⟩
  ·
    have hsplit : supId (κ := κ) (φ := Unit) (s := s) p (m + 1) C * A - ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N), subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => ¬ idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N), subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A := by
      rw [hZModEq_7, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support (fun J => idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have hOT : ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => ¬ idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N), subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        smDep5 p (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p) N :=
      Submodule.sum_mem _ fun J _ => depIffSupp4.2 fun a ha => (depIffSupp.1 (mulDep (hdegAux J) hA) a ha).trans_lt hN
    have hptAux : ∀ g : ι → Fin (trEnd ι (m + 1) s k + 1), ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => ¬ idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N), subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        smDep4 (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p) (valuesAux (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
          (valLtOne2 (subgroupAux_10 κ i)) (2 * intermediateFieldAux_2 k s * N) := by
      intro g
      refine Submodule.sum_mem _ fun J hJA => ?_
      have hJ' : 2 * intermediateFieldAux_2 k s * N < idlEqP p 1 J := not_le.1 (Finset.mem_filter.1 hJA).2
      have hI := RenameXSupportMonomSubsetTheory.monomialMemDep (CardPrimeCond_7.addBound_177 (ι := ι) (κ := κ) (s := s))
        (CardPrimeCond_7.depInl (p := p) i _ (CardPrimeCond_7.valuesAux_2 (m + 1) z ρ pl i g)) hJ'
      have := mulDep5 (valNonneg21 _) hI (subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) * A)
      convert this using 1
      ring
    refine ⟨hOT, ?_⟩
    unfold singleLe
    refine CardPrimeCond_7.qMemSubmodDep_7 _ _ (hptAux _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hptAux g
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end

section -- P.M47799
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 relativeFinrank)
namespace PrimeDepCond_7
section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
/-- 证明左端表达式等于 Module.finrank K U + Module.finrank K U'。 -/ theorem finrankEq_37 (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') = Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'
/-- 给出 (Module.finrank K U : ℝ) 的上界。 -/ theorem finrankBound_78 {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h
/-- 用线性估计证明 relativeFinrank A B 非负。 -/ theorem valueNonneg_219 (A B : Submodule K W) : 0 ≤ relativeFinrank A B := by
  have := finrankBound_78 (le_sup_right : B ≤ A ⊔ B)
  unfold APF.PPM.relativeFinrank; linarith
/-- 用线性估计证明 relativeFinrank A B ≤ Module.finrank K W。 -/ theorem finrankBound_84 (A B : Submodule K W) : relativeFinrank A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold APF.PPM.relativeFinrank; linarith
omit [FiniteDimensional K W] in
/-- 改写后证明 relativeFinrank A B = 0。 -/ theorem valueEqZero_276 {A B : Submodule K W} (h : A ≤ B) : relativeFinrank A B = 0 := by
  unfold APF.PPM.relativeFinrank; rw [sup_eq_right.2 h, sub_self]
/-- 给出 relativeFinrank A C 的上界。 -/ theorem addBound_333 (A B C : Submodule K W) : relativeFinrank A C ≤ relativeFinrank A B + relativeFinrank B C := by
  have h1 := finrankEq_37 (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    finrankBound_78 (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) := finrankBound_78 (le_inf le_sup_right le_sup_left)
  unfold APF.PPM.relativeFinrank; linarith
/-- 给出 relativeFinrank A (B ⊓ C) 的上界。 -/
theorem addBound_271 (A B C : Submodule K W) : relativeFinrank A (B ⊓ C) ≤ relativeFinrank A B + relativeFinrank A C := by
  have h1 := finrankEq_37 (A ⊔ B) (A ⊔ C)
  have h2 := finrankEq_37 B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    finrankBound_78 (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) := finrankBound_78 (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold APF.PPM.relativeFinrank; linarith
/-- 给出 relativeFinrank (A ⊔ A') C 的上界。 -/
theorem addBound_399 (A A' C : Submodule K W) : relativeFinrank (A ⊔ A') C ≤ relativeFinrank A C + relativeFinrank A' C := by
  have h1 := finrankEq_37 (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    finrankBound_78 (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) := finrankBound_78 (le_inf le_sup_right le_sup_right)
  unfold APF.PPM.relativeFinrank; linarith
/-- 用线性估计证明维数的等式。 -/ theorem dualAnnihilatorEqFinrank (A A' : Submodule K W) :
    relativeFinrank A.dualAnnihilator A'.dualAnnihilator = (Module.finrank K A' : ℝ) - Module.finrank K ↥(A ⊓ A') := by
  have e1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊓ A')
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq A'
  have e1' : (Module.finrank K ↥(A ⊓ A') : ℝ) + Module.finrank K ↥(A ⊓ A').dualAnnihilator = Module.finrank K W := by exact_mod_cast e1
  have e2' : (Module.finrank K A' : ℝ) + Module.finrank K ↥A'.dualAnnihilator = Module.finrank K W := by exact_mod_cast e2
  unfold APF.PPM.relativeFinrank
  rw [← Subspace.dualAnnihilator_inf_eq]
  linarith
/-- 利用单调性证明 a / d ≤ b / d + c / d。 -/ theorem addBound_434 {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr
/-- 改写后证明 a / d ≤ 1。 -/ theorem oneBound_174 {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin
/-- 求出 x.eval (submodSubfield_13 p dep N y) 的等价表达式。 -/
theorem evalEqSubmodDep {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → WittVectorSubfieldCarrier p) (x : sm6 (IhCases ι V)) : x.eval (submodSubfield_13 p dep N y) = (submodDep_8 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (submodSubfield_13 p dep N y) ⊔ x'.eval (submodSubfield_13 p dep N y) = (submodDep_8 p dep N y x ⊓ submodDep_8 p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (submodSubfield_13 p dep N y) ⊓ x'.eval (submodSubfield_13 p dep N y) = (submodDep_8 p dep N y x ⊔ submodDep_8 p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]
end PrimeDepCond_7
open PrimeDepCond_7 in
/-- 改写后证明条件 PrimeDepCond_7。 -/ theorem depX : PrimeDepCond_7 := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N) := Nat.cast_nonneg _
  have he : ∀ w : sm6 (IhCases ι V), w.eval (submodSubfield_13 p dep N y) = (submodDep_8 p dep N y w).dualAnnihilator := evalEqSubmodDep p dep N y
  refine ⟨he x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold evalSubmodSubfield finrankSubmodDep; rw [he, he, dualAnnihilatorEqFinrank]
  · exact div_nonneg (valueNonneg_219 _ _) hd
  · exact oneBound_174 (finrankBound_84 _ _) hd
  · intro h
    unfold evalSubmodSubfield
    rw [he, he, valueEqZero_276 (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold evalSubmodSubfield; exact addBound_434 (addBound_333 _ _ _) hd
  · unfold evalSubmodSubfield
    exact addBound_434 (by
      show relativeFinrank _ (x'.eval (submodSubfield_13 p dep N y) ⊓ x''.eval (submodSubfield_13 p dep N y)) ≤ _
      exact addBound_271 _ _ _) hd
  · unfold evalSubmodSubfield
    exact addBound_434 (by
      show relativeFinrank (x.eval (submodSubfield_13 p dep N y) ⊔ x'.eval (submodSubfield_13 p dep N y)) _ ≤ _
      exact addBound_399 _ _ _) hd
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end

section -- P.M63200
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial ConstTuple
namespace PrimeMvPolyCond_14
variable {ι : Type} [Fintype ι] {n : ℕ} {p : ℕ} [Fact p.Prime]
omit [Fintype ι] in
/-- 用归纳法证明维特向量的等式。 -/ theorem mvPolyEval_10 [DecidableEq ι] {T : Finset ι} {m : ℕ} {σ : Type} {u : σ → WittVector p (psIdl (ResGeo.PFC p) (fun _ : ι => n))}
    {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, WVD.AnalyticAtH (dep4 p (fun _ : ι => n) (ResGeo.PFC p) n T) γ m (u i))
    {P : MvPolynomial σ (WittVectorSubfieldCarrier p)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    WVD.AnalyticAtH (dep4 p (fun _ : ι => n) (ResGeo.PFC p) n T) (e * γ) m (eval₂ (WittVector.map C) u P) := by
  classical
  rw [eval₂_eq]
  refine WVD.AnalyticAtH.mprA fun a ha => ?_
  have hprodA : ∀ s : Finset σ, WVD.AnalyticAtH (dep4 p (fun _ : ι => n) (ResGeo.PFC p) n T)
      (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WVD.AnalyticAtH.ackMem
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).ofeqA (by push_cast; ring)
  have hc : WVD.AnalyticAtH (dep4 p (fun _ : ι => n) (ResGeo.PFC p) n T) 0 m (WittVector.map C (P.coeff a)) := fun j _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact WVD.mvPMem _ _
  refine (hc.mul (hprodA a.support)).mono (SigDep.monotoneDep (p := p)) ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ
/-- 借助整数运算证明维特向量的归属条件。 -/
theorem subfieldMemSubmodDep_16 {κ : Type} [Fintype κ] (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) {k : ℕ} (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (hn : 0 < n) (B : ProjH (fun _ : κ => n)) : ev (ResGeo.PFC p) (fun _ : κ => n) (evalWittVector p n ρ) (monomial B 1) ∈
      smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 (k * idlEqP p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) (ResGeo.PFC p) (m + 1) Finset.univ) 1 m
      (aevalId p (fun _ : ι => m + 1) (ResGeo.PFC p) l) := fun l => by
    have h := depMem3 (p := p) (dep := fun _ : ι => m + 1) (K := ResGeo.PFC p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) (ResGeo.PFC p) (m + 1) Finset.univ) ((k : ℕ) : ℤ) m
      (evalWittVector p (m + 1) ρ c) := fun c => by
    have h := mvPolyEval_10 zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : ResGeo.PFC p)) ∈ smDep p (fun _ : κ => m + 1) (ResGeo.PFC p) 1 (idlEqP p 1 B) := by
    refine depIffSupp.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact SigDep.depMemDep (fun _ => le_rfl) hz hA
end PrimeMvPolyCond_14
/-- 改写后证明条件 PrimeMvPolyCond_14。 -/ theorem mvPolySubfield_4 : PrimeMvPolyCond_14 := by
  intro ι κ _ _ n s k p _ ρ pl hn hk hρ
  constructor
  · intro j _
    have h1 : (X (pl j) : MvPolynomial ι (ResGeo.PFC p)).totalDegree ≤ k := by
      rw [totalDegree_X]
      exact hk
    exact supEq_7 (grpOverMemDep hn _ h1)
  · intro B
    exact supEq_7 (PrimeMvPolyCond_14.subfieldMemSubmodDep_16 ρ hρ hn B)
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end

section -- P.M31159
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 relativeFinrank)
namespace PrimeDepCond_12
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ} {y : V → ι → WittVectorSubfieldCarrier p}
omit [Fintype ι] in
/-- 给出 x.eval (submodSubfield_13 p dep N y) 的上界。 -/ theorem evalLeSubmodDep (x : sm6 (IhCases ι V)) :
    x.eval (submodSubfield_13 p dep N y) ≤ (submodDep_8 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (submodSubfield_13 p dep N y) ⊔ x'.eval (submodSubfield_13 p dep N y) ≤ (submodDep_8 p dep N y x ⊓ submodDep_8 p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (submodSubfield_13 p dep N y) ⊓ x'.eval (submodSubfield_13 p dep N y) ≤ (submodDep_8 p dep N y x ⊔ submodDep_8 p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'
/-- 改写后证明子域的比较关系。 -/ theorem submodDepLeDep (x : sm6 (IhCases ι V)) :
    (submodDep_8 p dep N y x).map (smDep5 p dep (ResGeo.PFC p) N).subtype ≤ mvPolyIffAeval p dep (ResGeo.PFC p) N (x.eval (submodSubfield_13 p dep N y)) := by
  have h := depIff.1 (evalLeSubmodDep (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (submodDep_8 p dep N y x).dualAnnihilator =
      natEqPoly p dep (ResGeo.PFC p) N ((submodDep_8 p dep N y x).map (smDep5 p dep (ResGeo.PFC p) N).subtype) := by
    rw [natEqPoly, Submodule.comap_map_eq_of_injective (smDep5 p dep (ResGeo.PFC p) N).injective_subtype]
  rw [e, depEq_12]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)
/-- 由定义直接得到子域的等式。 -/ theorem submodEqDep_2 (v : V) (θ : ℝ) :
    (sm6.atom (IhCases.t v Finset.univ θ) : sm6 (IhCases ι V)).eval (submodSubfield_13 p dep N y) =
      natEqPoly p dep (ResGeo.PFC p) N (smDep4 dep (ResGeo.PFC p) (y v) (valLtOne2 Finset.univ) (θ * N)) := rfl
end PrimeDepCond_12
open PrimeDepCond_12 in
/-- 改写后证明条件 PrimeDepCond_12。 -/ theorem depSubfield_2 : PrimeDepCond_12 := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ smDep6 p dep (ResGeo.PFC p) 1 (θ * N), F * Q ∈ mvPolyIffAeval p dep (ResGeo.PFC p) N (x'.eval (submodSubfield_13 p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (smDep5 p dep (ResGeo.PFC p) N).subtype) hA
    exact submodDepLeDep x' hm
  have key := finrankLeDep (N := N) (b := x'.eval (submodSubfield_13 p dep N y)) (θ := θ * N) hF hb
  rw [← submodEqDep_2 (N := N) (y := y) v θ] at key
  rw [evalSubmodSubfield]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end

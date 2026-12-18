import Conjectures.Goldbach.AlreadSlopeTwo.ImageDefectEstimates4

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

/-! 从相依矩阵的一层提升到下一层，核对移位和坐标扩张所需的界。 跟踪坐标变化时的高度和相依关系，验证从剩余域向数域转移估计所需的条件。 沿超滤子缩放高斯几何，在极限中比较距离、表示和坐标条件。 -/

section -- P.M25938
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA CAT0
namespace TopBotCond_2
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 将 weight、range 等组织成一组数据。 -/ structure NumHt (L : LiftData A n) (K k : ℕ) : Prop where
  weight : (k : ℝ) = 2 + K / 2 ∧ k ≤ K + 2 ∧ K + 2 ≤ L.U ^ 13 ∧ 4 ≤ L.ρ
  range : (K + 2) * L.ρ ≤ L.S.ratFuncSubmodule ∧ 2 * ((K + 2 : ℕ) : ℝ) ≤ Real.exp L.x ∧ (L.U : ℝ) ^ 13 ≤ Real.exp L.x ∧ 1 ≤ L.x ∧ L.x ≤ L.J
  arithmeticOrder : 2 * L.N * Real.exp (n * L.S.real18 - L.x) ≤ L.π
  height : 0 ≤ L.h ∧ 0 ≤ L.logA ∧ L.h ≤ L.top ∧ (∀ D c : ℝ, 4 * |D| ≤ L.U * L.J → c ≤ L.U → L.S.κ * D + c * L.logA + c * L.h ≤ L.top) ∧
    (((K + 2 : ℕ) : ℝ) + 1) * log7 L.S.c₀ (K + 2) L.ρ (K + 2) + (((K + 2 : ℕ) : ℝ) * L.ρ) ^ 2 * logFinrank_5 A.F ≤ L.h ∧
    k * L.top + logAux_6 L.S.c₀ (K + 2) L.ρ (K + 2) ≤ (L.U : ℝ) ^ 14 * L.top ∧
    k * ((L.U : ℝ) ^ 32 * L.top) ≤ L.S.TrdegOverCondition ∧ 4 * L.top ≤ (L.U : ℝ) ^ 32 * L.top
  lamBinEntropy_2 : 2 * (2 * ((K + 2 : ℕ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top)) / L.S.η + ((K + 2 : ℕ) * (2 * (5 * L.J)) + 2 * L.J) ≤ L.μ₁ ∧
    4 * L.J ≤ L.μ₁ ∧ L.S.lamBinEntropy_2 ≤ L.μ₁ ∧ 2 * (L.U * L.μ₁) < L.S.card
  placeForm : 1 ≤ L.ε ∧ 4 * ((K + 2 : ℕ) * L.ρ) * L.S.η ≤ 1 ∧ 1 + 2 * (K + 2) + √(2 * (L.U * L.S.κ)) ≤ k * (L.ε / 2)
  norm : ∀ r : ℝ, 0 ≤ r → L.S.κ ≤ r ^ 2 → r ^ 2 ≤ L.U * L.S.κ → 2 * (L.U * L.ε) ≤ r ∧ r + L.U * L.ε ≤ L.U * L.S.lam ∧
    (L.S.lam : ℝ) ^ 2 / L.U ≤ r ^ 2 ∧ 2 * L.J * (2 * r ^ 2) ≤ 2 * L.top
  small : K * (L.U * L.ε) ^ 2 + L.U * L.S.lam * (20 * (L.U * L.ε)) + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 ≤
    (L.S.lam : ℝ) ^ 2 / L.U / 10 ∧ 4 * ((K : ℝ) + 2) + 1 ≤ L.U * L.ε
set_option maxHeartbeats 1000000 in
/-- 清除分母后证明 NumHt L (8 * L.U ^ 6) (2 + 4 * L.U ^ 6)。 -/ theorem addLtCard (h : L.FieldEqSubmatrixCond) : NumHt L (8 * L.U ^ 6) (2 + 4 * L.U ^ 6) := by
  obtain ⟨⟨u, -, -⟩, ⟨lam, k₁, k₂⟩, ⟨low, -, tr, -⟩, lamBinEnt, ⟨l₁, l₂, l₃, l₄⟩, ⟨-, -, pr, -⟩, ⟨sz, -, H1, x⟩, ⟨-, dl, TrdegOverCondition, -⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have U1Impl : (1 : ℝ) ≤ L.U := by linarith
  have rkEqSm : ∀ {i j : ℕ}, i < j → 100 * (L.U : ℝ) ^ i ≤ (L.U : ℝ) ^ j := fun {i j} hij =>
    (mul_le_mul_of_nonneg_right U (by positivity)).trans ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ U1Impl hij))
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ U1Impl
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L.U ^ 6 + 2 := ⟨_, rfl⟩
  have em : (m : ℝ) = 8 * (L.U : ℝ) ^ 6 + 2 := by rw [hm]; push_cast; ring
  have eK : ((8 * L.U ^ 6 : ℕ) : ℝ) = 8 * (L.U : ℝ) ^ 6 := by push_cast; ring
  have algMap6 : ((2 + 4 * L.U ^ 6 : ℕ) : ℝ) = 2 + 4 * (L.U : ℝ) ^ 6 := by push_cast; ring
  have lieAux_5 : 4 * (m : ℝ) + 1 ≤ (L.U : ℝ) ^ 7 := by linarith [rkEqSm (show 6 < 7 by norm_num), one 6]
  have m0 : (2 : ℝ) ≤ m := by linarith [one 6]
  have mU : ∀ {i : ℕ}, 7 ≤ i → m ≤ L.U ^ i := fun hi => by
    exact_mod_cast (show (m : ℝ) ≤ _ by linarith).trans (lieAux_5.trans (pow_le_pow_right₀ U1Impl hi))
  have valueNeZero_21 : (0 : ℝ) < L.S.lam := by linarith [one 30]
  have lamEqInl : (1 : ℝ) ≤ L.S.lam := by linarith [one 30]
  have HJ : (L.U : ℝ) ^ 36 * L.H ≤ L.J := le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) sz
  have hLeTransEq_7 : L.x ≤ L.J := le_trans (le_trans (by linarith) (le_mul_of_one_le_left (by linarith) (one 36))) sz
  have LamAlgebraicNumbersCondition : 1 ≤ L.J := by linarith
  have coeffIffRange : m * L.ρ ≤ L.S.ratFuncSubmodule := (Nat.mul_le_mul_right _ (mU (by norm_num))).trans low
  have hMulEq_17 : (m : ℝ) * L.ρ ≤ L.S.ratFuncSubmodule := by exact_mod_cast coeffIffRange
  have facBd : (100 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := le_trans (by linarith [rkEqSm (show 0 < 9 by norm_num)]) (le_mul_of_one_le_right (by positivity) lamEqInl)
  have hLeTransEq_14 : (4 : ℝ) ≤ L.ρ := le_trans (by linarith) (Nat.le_ceil _)
  have impCastHomEq : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have R1A : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
  have c0 := L.S.bGt.nonneg
  have sq : ((m : ℝ) * L.ρ) ^ 2 ≤ (L.S.ratFuncSubmodule : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hMulEq_17 2
  have term : ∀ {a : ℝ} {i : ℕ}, 0 ≤ a → a ≤ (L.U : ℝ) ^ i * L.S.ratFuncSubmodule → L.S.c₀ * ((m : ℝ) * L.ρ) ^ 2 * a ≤
      (L.U : ℝ) ^ i * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) := fun {a i} a0 ha =>
    (mul_le_mul (mul_le_mul_of_nonneg_left sq c0) ha a0 (by positivity)).trans_eq (by ring)
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 := by positivity
  have logAbs : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ Real.log a ∧ Real.log a ≤ a := fun ha =>
    ⟨Real.log_nonneg ha, Real.log_le_self (zero_le_one.trans ha)⟩
  have hMulEqOneLeMulOfOneLeOfOneLe_3 : (1 : ℝ) ≤ m * L.ρ := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hJA : L.J ≤ L.h := by
    rw [LiftData.h, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ U1Impl (show 3 ≤ 30 by norm_num)).trans lam).trans
      (le_self_pow₀ lamEqInl two_ne_zero)) (by linarith)
  have h0 : 0 ≤ L.h := by linarith
  have top : L.top = (L.U : ℝ) ^ 4 * L.h := by rw [LiftData.top, LiftData.h]; field_simp
  have logA : L.logA = (L.U : ℝ) ^ 2 * L.h := by rw [LiftData.logA, LiftData.h]; field_simp
  have hT : L.h ≤ L.top := top ▸ le_mul_of_one_le_left h0 (one 4)
  have pSL : 0 ≤ L.top := h0.trans hT
  have hPowEq_41 : (L.U : ℝ) ^ 15 * L.J ≤ L.μ₁ := le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ LamAlgebraicNumbersCondition two_ne_zero) (by positivity)) l₃
  have valueNeZero_2 : 0 ≤ L.μ₁ := le_trans (by positivity) hPowEq_41
  obtain ⟨ε, hε⟩ : ∃ ε, ε = L.ε := ⟨_, rfl⟩
  have hAevalEq_11 : (L.S.lam : ℝ) = (L.U : ℝ) ^ 5 * ε := by rw [hε, LiftData.ε]; field_simp
  have hPowEqLeOfMulLeMulLeft : (L.U : ℝ) ^ 25 ≤ ε := le_of_mul_le_mul_left (by rw [← hAevalEq_11, ← pow_add]; exact lam) (pow_pos (by linarith) 5)
  have ε0 : 0 < ε := by linarith [one 25]
  have ex : (L.U : ℝ) ^ 13 ≤ Real.exp L.x := by
    refine le_trans ?_ ((Real.pow_div_factorial_le_exp L.U (by positivity) 33).trans (Real.exp_le_exp.2 x))
    rw [le_div_iff₀ (by positivity), show 33 = 13 + 20 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num [Nat.factorial]) (pow_le_pow_left₀ (by norm_num) U 20))
      (by positivity)
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t := fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (rkEqSm hij) t0)
  have hMulEqLeMulOfOneLeLeft_7 : ε ≤ L.U * ε := le_mul_of_one_le_left ε0.le U1Impl
  refine ⟨⟨by rw [algMap6, eK]; ring, by omega, hm ▸ mU (by norm_num), by exact_mod_cast hLeTransEq_14⟩,
    ⟨hm ▸ coeffIffRange, ?_, ex, by linarith, hLeTransEq_7⟩, ?_, ⟨h0, logA ▸ by positivity, hT, fun D c hD hc => ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨hε ▸ by linarith [one 25], ?_, ?_⟩, fun r tendstoGtAtTop r₁ r₂ => ?_, ?_, ?_⟩
  · rw [← hm]
    linarith [pow_le_pow_right₀ U1Impl (show 7 ≤ 13 by norm_num)]
  · exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [rkEqSm (show 0 < 20 by norm_num)])
      (Nat.cast_nonneg _)) (Real.exp_pos _).le) pr
  · have a₁ : L.S.κ * D ≤ L.top / 10 := ((mul_le_mul_of_nonneg_left (le_abs_self D) L.S.hValueNonneg_3).trans
      (mul_le_mul k₂ (show |D| ≤ L.U * L.J / 4 by linarith) (abs_nonneg _) (by positivity))).trans_eq
      (by rw [LiftData.top]; ring)
    have a₂ : c * L.logA ≤ (L.U : ℝ) ^ 3 * L.h := (mul_le_mul_of_nonneg_right hc (logA ▸ by positivity)).trans_eq (by rw [logA]; ring)
    have a₃ : c * L.h ≤ (L.U : ℝ) ^ 1 * L.h := mul_le_mul_of_nonneg_right (by rwa [pow_one]) h0
    linarith [w h0 (show 3 < 4 by norm_num), w h0 (show 1 < 4 by norm_num)]
  · rw [← hm, log7]
    have t₁ := term (a := m * Real.log (2 * m)) (i := 14) (mul_nonneg (by linarith) (logAbs (by linarith)).1) (by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) R1A)
      rw [show 14 = 7 + 7 from rfl, pow_add]
      exact mul_le_mul (by linarith) ((logAbs (by linarith)).2.trans (by linarith)) (logAbs (by linarith)).1 (by positivity))
    have t₂ := term (a := Real.log (2 * m * L.ρ)) (i := 14) (logAbs (by linarith)).1 ((logAbs (by linarith)).2.trans (by
      rw [mul_assoc]
      exact mul_le_mul (by linarith [rkEqSm (show 0 < 14 by norm_num)]) hMulEq_17 (by positivity) (by positivity)))
    have t₃ := w xNeZeroIsHomogeneousXNotMem (show 21 < 60 by norm_num)
    have t₄ : ((m : ℝ) * L.ρ) ^ 2 * logFinrank_5 A.F ≤ L.h / 2 := by
      have b₁ : (m : ℝ) * L.ρ ≤ (L.U : ℝ) ^ 7 / 4 * (2 * ((L.U : ℝ) ^ 9 * L.S.lam)) := mul_le_mul (by linarith) impCastHomEq (by positivity) (by positivity)
      have b₂ : L.H ≤ L.J / (L.U : ℝ) ^ 35 := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ U1Impl (by norm_num)) (by linarith)) HJ
      refine ((mul_le_mul_of_nonneg_left (dl.trans b₂) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) b₁ 2) (by positivity))).trans (le_trans (le_of_eq ?_) (show L.h / 4 ≤ _ by linarith))
      rw [LiftData.h]
      field_simp
      ring
    refine (add_le_add ?_ t₄).trans_eq (add_halves L.h)
    calc _ ≤ (L.U : ℝ) ^ 7 * (2 * ((L.U : ℝ) ^ 14 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3))) := by
          refine (mul_le_mul_of_nonneg_left (show _ ≤ 2 * ((L.U : ℝ) ^ 14 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) by linarith)
            (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 2 * ((L.U : ℝ) ^ 21 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) := by ring
      _ ≤ L.h / 2 := by linarith
  · rw [← hm, logAux_6, algMap6]
    have one' : (1 : ℝ) ≤ 2 * m * (m * L.ρ) := one_le_mul_of_one_le_of_one_le (by linarith) hMulEqOneLeMulOfOneLeOfOneLe_3
    have t := term (i := 60) (logAbs one').1 ((logAbs one').2.trans (mul_le_mul
      (by linarith [pow_le_pow_right₀ U1Impl (show 7 ≤ 60 by norm_num)]) hMulEq_17 (by positivity) (by positivity)))
    have := mul_le_mul_of_nonneg_right (show 2 + 4 * (L.U : ℝ) ^ 6 + 1 ≤ (L.U : ℝ) ^ 14 by
      linarith [rkEqSm (show 6 < 14 by norm_num), one 6]) pSL
    linarith
  · rw [algMap6]
    refine le_trans ((mul_le_mul_of_nonneg_right (show _ ≤ (L.U : ℝ) ^ 18 by
      linarith [rkEqSm (show 6 < 18 by norm_num), one 6]) (by positivity)).trans_eq (by ring)) TrdegOverCondition
  · exact mul_le_mul_of_nonneg_right (by linarith [rkEqSm (show 0 < 32 by norm_num)]) pSL
  · rw [← hm]
    have a₁ := mul_le_mul_of_nonneg_right hMulEq_17 (div_nonneg (show 0 ≤ (L.U : ℝ) ^ 14 * L.top by positivity) L.S.hValuePos_2.le)
    have a₂ := mul_le_mul_of_nonneg_right lieAux_5 (zero_le_one.trans LamAlgebraicNumbersCondition)
    have a₃ := w (zero_le_one.trans LamAlgebraicNumbersCondition) (show 7 < 15 by norm_num)
    rw [mul_div_assoc] at l₂
    rw [mul_div_assoc, mul_div_assoc]
    linarith
  · linarith [w (zero_le_one.trans LamAlgebraicNumbersCondition) (show 0 < 15 by norm_num)]
  · rcases le_total L.S.lamBinEntropy_2 0 with l | l
    · linarith
    · exact (le_mul_of_one_le_left l (one 15)).trans l₁
  · have := w valueNeZero_2 (show 1 < 2 by norm_num)
    rw [pow_one] at this
    linarith [mul_nonneg (zero_le_one.trans U1Impl) valueNeZero_2]
  · rw [← hm]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) L.S.hValuePos_2.le) (Real.sqrt_le_one.1 tr)
  · have s : √(2 * (L.U * L.S.κ)) ≤ (L.U : ℝ) ^ 6 * ε := Real.sqrt_le_iff.2 ⟨by positivity, by
      calc _ ≤ L.U * (L.U * (L.S.lam : ℝ) ^ 2) := mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left
            (by linarith [sq_nonneg (L.S.lam : ℝ)]) (by positivity)) (mul_nonneg (by positivity) L.S.hValueNonneg_3) (by positivity)
        _ = _ := by rw [hAevalEq_11]; ring⟩
    rw [eK, algMap6, ← hε]
    linarith [pow_le_pow_right₀ U1Impl (show 7 ≤ 25 by norm_num), mul_nonneg (pow_nonneg (zero_le_one.trans U1Impl) 6) ε0.le]
  · rw [← hε]
    have l2A := sq_nonneg (L.S.lam : ℝ)
    have lo : L.S.lam / 2 ≤ r := (pow_le_pow_iff_left₀ (by positivity) tendstoGtAtTop two_ne_zero).1 (by linarith)
    have hMulLeMulOfNonnegLeftEq_34 := mul_le_mul_of_nonneg_left k₂ (zero_le_one.trans U1Impl)
    have hi : r ≤ L.U * L.S.lam / 2 := (pow_le_pow_iff_left₀ tendstoGtAtTop (by positivity) two_ne_zero).1 (by
      have := w l2A (show 1 < 2 by norm_num)
      rw [pow_one] at this
      linarith [mul_nonneg (zero_le_one.trans U1Impl) l2A])
    have v := w ε0.le (show 1 < 5 by norm_num)
    rw [pow_one] at v
    refine ⟨by linarith, by linarith [le_mul_of_one_le_left valueNeZero_21.le U1Impl], (div_le_div_of_nonneg_left l2A (by norm_num) U).trans (by linarith), ?_⟩
    rw [LiftData.top]
    linarith [mul_le_mul_of_nonneg_left (r₂.trans hMulLeMulOfNonnegLeftEq_34) (zero_le_one.trans LamAlgebraicNumbersCondition),
      mul_nonneg (mul_nonneg (zero_le_one.trans U1Impl) l2A) (zero_le_one.trans LamAlgebraicNumbersCondition)]
  · have q₁ : (L.S.lam : ℝ) ^ 2 / L.U = (L.U : ℝ) ^ 9 * ε ^ 2 := by rw [hAevalEq_11]; field_simp
    have q₃ : (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 = (L.U : ℝ) ^ 7 * ε ^ 2 := by rw [hAevalEq_11]; field_simp
    rw [q₁, q₃, eK, ← hε, hAevalEq_11]
    linarith [w (sq_nonneg ε) (show 7 < 8 by norm_num), w (sq_nonneg ε) (show 8 < 9 by norm_num),
      mul_nonneg (pow_nonneg (zero_le_one.trans U1Impl) 7) (sq_nonneg ε)]
  · rw [eK, ← hε]
    linarith [pow_le_pow_right₀ U1Impl (show 7 ≤ 25 by norm_num)]
end TopBotCond_2
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M44289
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA CAT0
namespace BddDegreeCond_5
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 清除分母后证明 L.U ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule 等条件。 -/
theorem addLtCard (h : L.FieldEqSubmatrixCond) : L.U ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule ∧ (L.U : ℝ) ^ 45 * L.top ≤ L.S.TrdegOverCondition ∧ 16 * L.J ≤ L.μ₁ ∧
    (((L.U ^ 13 : ℕ) : ℝ) + 1) * log7 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) + (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) ^ 2 * logFinrank_5 A.F ≤ (L.U ^ 13 : ℕ) * L.h ∧
    ∃ a : ℝ, ((L.U ^ 13).factorial : ℝ) ≤ Real.exp a ∧ a + L.x ≤ (L.U : ℝ) ^ 15 * L.x ∧ L.S.κ * (a + L.x) ≤ L.logA / 2 := by
  have un := TopBotCond_2.addLtCard h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, ex, x1, hLeTransEq_7⟩ := un.range
  obtain ⟨⟨u, -, -⟩, ⟨lam, -, k₂⟩, ⟨low, -⟩, lamBinEnt, ⟨-, -, l₃, -⟩, -, ⟨sz, -, H1, -⟩, ⟨-, dl, TrdegOverCondition, -⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have U1Impl : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t := fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ U1Impl hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ U1Impl
  have LamAlgebraicNumbersCondition : 1 ≤ L.J := x1.trans hLeTransEq_7
  have lamEqInl : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have coeffIffRange : L.U ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))).trans low
  refine ⟨coeffIffRange, le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ U1Impl (by norm_num)) (h0.trans hT)) TrdegOverCondition, ?_, ?_,
    (L.U : ℝ) ^ 13 * L.x, ?_, ?_, ?_⟩
  · linarith [w (zero_le_one.trans LamAlgebraicNumbersCondition) (show 0 < 15 by norm_num),
      mul_le_mul_of_nonneg_left (le_self_pow₀ LamAlgebraicNumbersCondition two_ne_zero) (zero_le_one.trans (one 15))]
  · have hMulEq_17 : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule := by exact_mod_cast coeffIffRange
    have facBd : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam :=      one_le_mul_of_one_le_of_one_le (one 9) lamEqInl
    have real37 : (1 : ℝ) ≤ L.ρ := facBd.trans (Nat.le_ceil _)
    have impCastHomEq : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
    have R1A : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
    have c0 := L.S.bGt.nonneg
    have term : ∀ {a : ℝ}, a ≤ 2 * ((L.U : ℝ) ^ 26 * L.S.ratFuncSubmodule) → L.S.c₀ * ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * a ≤
        2 * ((L.U : ℝ) ^ 26 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) := fun ha =>
      ((mul_le_mul_of_nonneg_left ha (by positivity)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hMulEq_17 2) c0) (by positivity))).trans_eq (by ring)
    have t₁ := term (a := (L.U : ℝ) ^ 13 * Real.log (2 * (L.U : ℝ) ^ 13)) ((mul_le_mul_of_nonneg_left
      (Real.log_le_self (by positivity)) (by positivity)).trans (by
        linarith [le_mul_of_one_le_right (show 0 ≤ (L.U : ℝ) ^ 26 by positivity) R1A]))
    have t₂ := term (a := Real.log (2 * (L.U : ℝ) ^ 13 * L.ρ)) ((Real.log_le_self (by positivity)).trans (by
      linarith [le_mul_of_one_le_left (zero_le_one.trans R1A) (one 26)]))
    have t₃ := w (show 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 by positivity) (show 26 < 60 by norm_num)
    have hJA : L.J ≤ L.h := by
      rw [LiftData.h, le_div_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ U1Impl (show 3 ≤ 30 by norm_num)).trans lam).trans
        (le_self_pow₀ lamEqInl two_ne_zero)) (by linarith)
    have err : log7 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ L.h / 4 := by
      rw [log7]
      push_cast
      linarith
    have b₂ : L.H ≤ L.J / (8 * (L.U : ℝ) ^ 34) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [w (zero_le_one.trans H1) (show 34 < 36 by norm_num), mul_nonneg (zero_le_one.trans (one 36))
        (zero_le_one.trans x1), mul_nonneg (zero_le_one.trans (one 34)) (zero_le_one.trans H1)]
    have t₄ : ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * logFinrank_5 A.F ≤ (L.U : ℝ) ^ 13 * L.h / 2 := by
      refine ((mul_le_mul_of_nonneg_left (dl.trans b₂) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left impCastHomEq (by positivity)) 2) (by positivity))).trans_eq ?_
      rw [LiftData.h]
      field_simp
      ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left err (show 0 ≤ (L.U : ℝ) ^ 13 + 1 by positivity), le_mul_of_one_le_left h0 (one 13)]
  · rw [← Nat.cast_pow, Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast Nat.factorial_le_pow _) (pow_le_pow_left₀ (by positivity) ex _)
  · linarith [w (zero_le_one.trans x1) (show 13 < 15 by norm_num), le_mul_of_one_le_left (zero_le_one.trans x1) (one 13)]
  · have a : (L.U : ℝ) ^ 13 * L.x + L.x ≤ L.J / L.U := by
      rw [le_div_iff₀ (by positivity)]
      have b := w (zero_le_one.trans x1) (show 1 < 36 by norm_num)
      rw [pow_one] at b
      linarith [w (zero_le_one.trans x1) (show 14 < 36 by norm_num), mul_nonneg (zero_le_one.trans (one 36)) (zero_le_one.trans H1)]
    exact (mul_le_mul (show _ ≤ (L.S.lam : ℝ) ^ 2 / 2 by linarith [sq_nonneg (L.S.lam : ℝ)]) a (by positivity)
      (by positivity)).trans_eq (by rw [LiftData.logA]; ring)
end BddDegreeCond_5
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M37365
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA CAT0
open NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
namespace SubmodTopCond_2
/-- 选取 q 使 g q < 1。 -/ theorem oneStrictBound_7 {g : Nat.Primes → ℝ} {X : ℝ} {𝒬 : Finset Nat.Primes} (sum : ∑ q ∈ 𝒬, g q * Real.log (q : ℕ) ≤ X)
    (h : 2 * X < 𝒬.card) : ∃ q ∈ 𝒬, g q < 1 := by
  by_contra! all
  have := Finset.card_nsmul_le_sum 𝒬 (fun q => g q * Real.log (q : ℕ)) (1 / 2) fun q hq =>
    le_trans (le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (by exact_mod_cast q.2.two_le)))
      (le_mul_of_one_le_left (Real.log_natCast_nonneg _) (all q hq))
  rw [nsmul_eq_mul] at this
  linarith
/-- 改写后证明 s ((q : ℕ) : 𝓞 F) 的互素性。 -/ theorem isCoprimeAux_8 {F : Type} [Field F] [NumberField F] {s : 𝓞 F} (hs : s ≠ 0) {q : Nat.Primes}
    (h : (padicValInt q (Algebra.norm ℤ s) : ℝ) < 1) : IsCoprime s ((q : ℕ) : 𝓞 F) := by
  have zero : padicValInt q (Algebra.norm ℤ s) = 0 := Nat.lt_one_iff.1 (by exact_mod_cast h)
  have not : ¬ (q : ℕ) ∣ (Algebra.norm ℤ s).natAbs := ((padicValNat.eq_zero_iff.1 zero).resolve_left q.2.ne_one).resolve_left
    (Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hs))
  refine ((Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd q.2).2 not)).cast (R := 𝓞 F)).of_isCoprime_of_dvd_left ?_
  rw [← Ideal.mem_span_singleton, ← Ideal.absNorm_span_singleton]
  exact Ideal.absNorm_mem _
/-- 分情况证明与积有关的存在性结论。 -/ theorem botEqTop_2 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (inj : Function.Injective (Sum.elim top bot)) (w : σ → 𝒜 → R) (t N : R) :
    submodEqCard (fun α => if ∃ β, bot β = α then t else 1) (matrixAux_31 top bot (fun _ => t * N) w) =
      matrixAux_31 top bot (fun _ => N) (submodEqCard (fun α => if ∃ β, bot β = α then t else 1) w) := by
  funext α l
  simp only [submodEqCard, matrixAux_31, mul_add, Finset.mul_sum, add_right_inj]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases h : top β = α
  · rw [if_pos h, if_pos h, if_neg fun ⟨β', e⟩ => Sum.inl_ne_inr (inj (a₁ := .inl β) (a₂ := .inr β') (h.trans e.symm)), if_pos ⟨β, rfl⟩]
    ring
  · rw [if_neg h, if_neg h, mul_zero]
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 逐步推得 (2 * L.U + 2) * L.μ₁ < L.S.card 等条件。 -/ theorem addLtCard (h : L.FieldEqSubmatrixCond) : (2 * L.U + 2) * L.μ₁ < L.S.card ∧ 12 * L.ρ + 8 ≤ L.ε ^ 2 ∧
    (1 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 ∧
    12 * ((L.U : ℝ) ^ 6 * L.top + (L.U : ℝ) ^ 32 * L.top + L.S.c₀ * (L.U ^ 6 * L.ρ : ℕ) * Real.log (2 * (L.U ^ 6 * L.ρ : ℕ)) +
      (L.U : ℝ) ^ 13 * ((L.U : ℝ) ^ 13 * L.top + logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13))) ≤ L.μ₁ ∧ 0 ≤ logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) := by
  have un := TopBotCond_2.addLtCard h
  obtain ⟨coeffIffRange, -, hPowEq_41, -⟩ := BddDegreeCond_5.addLtCard h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, -, x1, hLeTransEq_7⟩ := un.range
  have hObj := un.lamBinEntropy_2.2.2.1
  obtain ⟨⟨u, -, -⟩, ⟨lam, -⟩, -, lamBinEnt, ⟨-, -, -, l₄⟩, -, -, ⟨-, -, TrdegOverCondition, hOneBd26⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have U1Impl : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t := fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ U1Impl hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ U1Impl
  have lamEqInl : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have facBd : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := one_le_mul_of_one_le_of_one_le (one 9) lamEqInl
  have real37 : (1 : ℝ) ≤ L.ρ := facBd.trans (Nat.le_ceil _)
  have impCastHomEq : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have c0 := L.S.bGt.nonneg
  have pSL := h0.trans hT
  have sq : (L.U : ℝ) ^ 30 * L.S.lam ≤ (L.S.lam : ℝ) ^ 2 := (mul_le_mul_of_nonneg_right lam (by positivity)).trans_eq (sq _).symm
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)) l₄, ?_, ?_, ?_, ?_⟩
  · rw [LiftData.ε, div_pow, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (show 12 * (L.ρ : ℝ) + 8 ≤ 40 * ((L.U : ℝ) ^ 9 * L.S.lam) by linarith)
      (show 0 ≤ ((L.U : ℝ) ^ 5) ^ 2 by positivity)
    linarith [w (zero_le_one.trans lamEqInl) (show 19 < 30 by norm_num), mul_nonneg (zero_le_one.trans (one 19)) (zero_le_one.trans lamEqInl)]
  · rw [le_div_iff₀ two_pos, le_div_iff₀ (by positivity)]
    linarith [w zero_le_one (show 3 < 30 by norm_num), le_mul_of_one_le_right (zero_le_one.trans (one 30)) lamEqInl, one 3]
  · have hMulEq_17 : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule := by exact_mod_cast coeffIffRange
    have hPowEq_252 : (L.U : ℝ) ^ 6 * L.ρ ≤ L.S.ratFuncSubmodule :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀         U1Impl (by norm_num)) (by positivity)).trans hMulEq_17
    have R1A : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
    have xNeZeroIsHomogeneousXNotMem : 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 := by positivity
    have SubmodInrInlCond : L.J ≤ L.top := by
      rw [LiftData.top]
      exact le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le U1Impl (one_le_pow₀ lamEqInl))
    have t₁ : L.S.c₀ * ((L.U : ℝ) ^ 6 * L.ρ) * Real.log      (2 * ((L.U : ℝ) ^ 6 * L.ρ)) ≤ 2 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) :=
      ((mul_le_mul_of_nonneg_left ((Real.log_le_self         (by positivity)).trans (show _ ≤ 2 * (L.S.ratFuncSubmodule : ℝ) ^ 2 by
        linarith [le_self_pow₀ R1A two_ne_zero])) (by    positivity)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPowEq_252 c0) (by positivity))).trans_eq (by ring)
    have t₂ : logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U             ^ 13) ≤ 2 * ((L.U : ℝ) ^ 13 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) := by
      rw [logAux_6]
      push_cast
      exact ((mul_le_mul_of_nonneg_left ((Real.log_le_self   (by positivity)).trans (mul_le_mul_of_nonneg_left hMulEq_17
        (by positivity))) (by positivity)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hMulEq_17 2) c0)     (by positivity))).trans_eq (by ring)
    have t₃ := mul_le_mul_of_nonneg_left t₂ (zero_le_one.trans (one 13))
    have lamBinEntropy_2 : 12 * L.S.TrdegOverCondition ≤ L.S.lamBinEntropy_2 := by
      have D0Aux : 0 ≤ L.S.TrdegOverCondition := le_trans (by positivity) TrdegOverCondition
      rw [SubRead.lamBinEntropy_2, le_div_iff₀ L.S.hValuePos_2, SubRead.lamBinEnt]
      linarith [mul_le_of_le_one_right D0Aux hOneBd26, show 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 2 by positivity]
    push_cast
    linarith [w xNeZeroIsHomogeneousXNotMem (show 0 < 60 by norm_num), w xNeZeroIsHomogeneousXNotMem (show 26 < 60 by norm_num), w pSL (show 0 < 50 by norm_num),
      w pSL (show 6 < 50 by norm_num), w pSL (show 26 < 50 by norm_num), w pSL (show 32 < 50 by norm_num)]
  · rw [logAux_6]
    push_cast
    exact mul_nonneg (by positivity) (Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith [one 13])
      (one_le_mul_of_one_le_of_one_le (one 13) real37)))
end SubmodTopCond_2
open SubmodTopCond_2
/-- 分情况证明条件 TypCondCond_9。 -/ theorem houseMove_2 : TypCondCond_9 := by
  intro algMapGt house move boxFrame metric gram swap full A n L hN 𝒜 σ _ _ _ _ B ι _ _ Z z w o top bot y y' g t s Y c hElimGt logBd cUA
    ackGt_2 obj rep nullH hY ackGtObj ht obj' norm sne hs
  classical
  obtain ⟨K, k, un⟩ : ∃ K k, TopBotCond_2.NumHt L K k := ⟨_, _, TopBotCond_2.addLtCard hN⟩
  obtain ⟨coeffIffRange, TrdegOverCondition, hPowEq_41, -⟩ := BddDegreeCond_5.addLtCard hN
  obtain ⟨space, root, one, total, powLeAdd⟩ := addLtCard hN
  obtain ⟨𝒬, offAux, many⟩ := hN.aux
  have M := algMapGt L.S
  obtain ⟨h0, -, hT, -, -, -, -, SiegelSetBounds⟩ := un.height
  obtain ⟨-, -, -, x1, hLeTransEq_7⟩ := un.range
  have hObj := un.lamBinEntropy_2.2.2.1
  have hAlgebraMapNeZero_2 := hN.arithmeticOrder.1
  have hMulLeftCancel := un.placeForm.1
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.arithmeticAllDegreesFormLe.1
  have hAddEqAddMul : c * L.ε ≤ L.U * L.ε := mul_le_mul_of_nonneg_right (Nat.cast_le.2 cUA) (by linarith)
  have twoAux : c * L.μ₁ ≤ L.U * L.μ₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 cUA) (by linarith)
  have evalEqZero_3 : L.S.FamA Z (95 * L.π) := fun P hP => ((boxFrame Z _ L.x hElimGt).1 L.S logBd.facBd P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (le_of_add_le_left logBd.card))
      zero_le_two) (Real.exp_pos _).le).trans un.arithmeticOrder).trans (by linarith))⟩
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have K2 : 2 ≤ L.U ^ 13 := le_trans (by omega) un.weight.2.2.1
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast one_le_two.trans K2
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have int := (house (0 : A.psIdl) 0).2.2.2.2.2.2.1
  have scale : ∀ (N : ℕ) (x : A.M.F), A.D ((N : ℝ≥0) • x) = N * A.D x := fun N x => by
    rw [← A.natAbs5 _ 0, A.natAbsEqMul2, NNReal.coe_natCast]
  have exMatFull : ∀ a : sgEquiv, A.D (a • y) = A.D y := fun a => A.actAbsEq a obj.1
  have steps : ∀ i, ∃ f : Nat.Primes → ℝ, PrimePadicValNatCond f ((L.U : ℝ) ^ 13 * L.top + logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13)) ∧
      ∀ (q : Nat.Primes) (m : ℕ), 0 < m → f q ≤ 1 → |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y → dist
        ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤ m * (5 * (L.U * L.ε)) := fun i => by
    have t0 : t i ≠ 0 := ne_zero_of_dvd_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (ht i).1
    have t1 : (1 : ℝ) ≤ |(t i : ℝ)| := by exact_mod_cast Int.one_le_abs t0
    obtain ⟨u, hu⟩ : ∃ u : σ → A.psIdl, u = fun α => if ∃ β, bot β = α then (t i : A.psIdl) else 1 := ⟨_, rfl⟩
    have good := M.mono (M.and rep (M.unit (t i : A.psIdl) (2 * L.J) (by exact_mod_cast t0) ((house _ 0).2.1.trans
      (int _ _ (by linarith) (((le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by linarith))).trans (ht i).2).trans
        (Real.exp_le_exp.2 hY)))))) le_rfl
      (q' := fun P => L.S.MatrixCondZModCond P Z (submodEqCard u w) (cardIffValEq o) y (c * L.ε) (95 * L.π) ∧ ∀ N : ℤ, |(t i : ℝ)| * |(N : ℝ)| ≤
        Real.exp Y → L.S.MatrixCondZModCond P Z (matrixAux_31 top bot (fun _ => N) (submodEqCard u w)) (cardIffValEq o) (g (t i * N) • y) (c * L.ε)
          (95 * L.π)) fun P hP ⟨h, unit⟩ => by
      have units : ∀ α, IsUnit (P.2 (u α)) := fun α => by
        rw [hu]
        simp only
        split_ifs
        exacts [unit, map_one P.2 ▸ isUnit_one]
      refine ⟨((swap L.S P Z w o y _ _ hP logBd.order).1 u units).2
        ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩, fun N hN' => ?_⟩
      obtain ⟨φ, o₁, o₂⟩ := nullH (t i * N) (by rwa [Int.cast_mul, abs_mul])
      have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t i * N)) _ hElimGt.1 o₁ o₂
      rw [hu, ← botEqTop_2 ackGt_2.1, ← hu, ← Int.cast_mul]
      exact ((swap L.S P Z _ o _ _ _ hP logBd.order).1 u units).2
        ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
    obtain ⟨C, hC⟩ := full L hN Z (submodEqCard u w) o top bot y (fun v => g (t i * -((v : ℕ) + 1))) c _ logBd.order
      (le_of_add_le_left logBd.sum) ackGt_2 obj (M.mono good le_rfl fun P _ h => ⟨h.1.1, fun v => h.2 _
        ((mul_le_mul_of_nonneg_left (by
          rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
          exact_mod_cast v.2) (abs_nonneg _)).trans (ht i).2)⟩)
    have close : ∀ (N : ℕ) (a : sgEquiv), (N : ℝ) ≤ Real.exp Y → L.S.SmBd Z (matrixAux_31 top bot (fun _ => (N : A.psIdl)) (submodEqCard u w))
        (cardIffValEq o) (a • y) (c * L.ε) (95 * L.π) (c * L.μ₁ + 2 * (2 * L.J)) → ∀ (q : Nat.Primes) (m : ℕ),
        dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹ • C.rHBd N)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • a • y)) ≤
          m * (2 * (L.U * L.ε) + 2 * L.ε) := fun N a hN' r q m => by
      obtain ⟨hHouse_15, hHouse_12⟩ := hC N (by simpa using int N _ (by linarith) (by
        simpa using hN'.trans (Real.exp_le_exp.2 hY))) fun v _ h => by
          have : (N : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
          omega
      have mat15 := (abs_le.1 (metric L.S Z _ _ _ _ (((L.U ^ 13 : ℕ) : ℝ≥0) • a • y) _ _ _ _ _ evalEqZero_3
        ⟨hHouse_15.1, hHouse_15.2.1.mono coeffIffRange, hHouse_15.2.2.trans TrdegOverCondition⟩
        ⟨(obj.1.valStrictBd a).smul _, ((TransIsLtOne.mapTopBot obj.2.1 a).smul _).mono coeffIffRange, by
          rw [scale, exMatFull]
          refine ((mul_le_mul_of_nonneg_left (obj.2.2.trans (show _ ≤ (L.U : ℝ) ^ 32 * L.top by linarith))
            (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)).trans TrdegOverCondition⟩ hHouse_12
        (M.mono r le_rfl fun P hP h => (move L.S P Z _ _ _ _ _ hP h).smul _) (by linarith)).1).2
      rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast, ← Nat.cast_pow] at mat15
      refine ((A.natNeEval2 q).intgIdL _ _).1.trans ((L2F.distBd2 hm _ _).trans ?_)
      rw [RMA.distE, NNReal.coe_natCast]
      refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ (one_pos.trans_le K1)) (Nat.cast_nonneg _)
      rw [← NNReal.coe_natCast, ← RMA.distE, ← mul_smul, mul_inv_cancel₀ Kne, one_smul, NNReal.coe_natCast]
      refine mat15.trans ?_
      linarith [hN.low.2.2.1, mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 + c * L.ε + 1 ≤ 2 * (L.U * L.ε) + 2 * L.ε by
        linarith) (zero_le_one.trans K1)]
    obtain ⟨f, sum, step⟩ := L.S.bGt.evalEqMap.step C K2 fun v => by omega
    refine ⟨f, ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (add_le_add ?_ le_rfl)⟩, fun q m m0 small mulEqCard => ?_⟩
    · rw [Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => exMatFull _, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left obj.2.2 (by positivity)
    · have d₀ := close 0 1 (by simpa using (Real.exp_pos Y).le) (M.mono good le_rfl fun P _ h => by
        rw [one_smul, show matrixAux_31 top bot (fun _ => ((0 : ℕ) : A.psIdl)) (submodEqCard u w) = submodEqCard u w by
          funext α l; simp [matrixAux_31]]
        exact h.1) q m
      have d₁ := close ((q : ℕ) ^ m) (g (t i * (q : ℕ) ^ m)) (by
        rw [Nat.cast_pow]
        exact (le_mul_of_one_le_left (by positivity) t1).trans mulEqCard) (M.mono good le_rfl fun P _ h => by
          have := h.2 ((q : ℕ) ^ m) (by rwa [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (a := _ ^ _) (by positivity)])
          rwa [Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow (q : ℕ) m (α := A.psIdl)] at this) q m
      have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
      have d₂ := (step q m).trans (add_le_add le_rfl (show _ ≤ m * L.ε from Real.sqrt_le_iff.2 ⟨by positivity, by
        have a := (div_le_self (mul_nonneg (by positivity) (sum.1 q)) K1).trans
          (mul_le_of_le_one_right (show 0 ≤ 4 * (m : ℝ) * (L.ρ + 1) by positivity) small)
        have b := mul_le_mul_of_nonneg_right (le_self_pow₀ m1 two_ne_zero) (show 0 ≤ (L.ρ : ℝ) + 1 by positivity)
        linarith [mul_le_mul_of_nonneg_left root (sq_nonneg (m : ℝ))]⟩))
      rw [one_smul, Nat.cast_zero, dist_comm] at d₀
      rw [Nat.cast_pow (q : ℕ) m] at d₁
      refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add d₀ d₂) d₁).trans ?_)
      linarith [mul_le_mul_of_nonneg_left (show 2 + 5 * L.ε ≤ L.U * L.ε by nlinarith) (zero_le_one.trans m1)]
  choose f sumsA opTgt using steps
  have primrecAux_3 : 0 < L.U ^ 6 := pow_pos (by have := hN.arithmeticAllDegreesFormLe.1; omega) 6
  have hObjEq := obj.1.smul ((L.U ^ 6 : ℕ) : ℝ≥0)
  have col := (L.S.bGt.box.box _ y' (L.U ^ 6 * L.ρ) (Nat.mul_pos primrecAux_3 (by have := un.weight.2.2.2; omega)) hObjEq obj'.1
    (obj.2.1.smul _) (obj'.2.1.mono (Nat.le_mul_of_pos_left _ primrecAux_3))).1
  have d1 := A.one_le_dim
  obtain ⟨q, hq, small⟩ := oneStrictBound_7 (𝒬 := 𝒬) (X := L.μ₁ / 12 + A.dim * (2 * L.J)) (g := fun q =>
    A.B.scalarIm q (((L.U ^ 6 : ℕ) : ℝ≥0) • y) y' + ∑ i, f i q + padicValInt q (Algebra.norm ℤ s)) (by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      refine add_le_add ?_ ?_
      · have a := col.2 𝒬
        have b := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (sumsA i).2 𝒬
        rw [scale, Nat.cast_pow (α := ℝ)] at a
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm] at b
        have pSL := h0.trans hT
        linarith [A.valNonneg4 (hObjEq.box obj'.1), obj'.2.2, mul_le_mul_of_nonneg_left obj.2.2 (show 0 ≤ (L.U : ℝ) ^ 6 by positivity),
          mul_le_mul_of_nonneg_right (show (Fintype.card ι : ℝ) ≤ (L.U : ℝ) ^ 13 by exact_mod_cast ackGtObj)
            (show 0 ≤ (L.U : ℝ) ^ 13 * L.top + logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) by positivity)]
      · have a := sum_le_hasSum 𝒬 (fun q _ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
          (hasInt (Algebra.norm ℤ s))
        have b := (div_le_iff₀' (one_pos.trans_le d1)).1 ((house s 0).2.1.trans hs)
        simp only [mul_comm (Real.log _)] at a
        exact a.trans ((Real.log_le_log (abs_pos.2 (by exact_mod_cast Algebra.norm_ne_zero_iff.2 sne))
          (le_max_right 1 _)).trans b)) (lt_of_le_of_lt (by
      linarith [mul_le_mul_of_nonneg_left hPowEq_41 (zero_le_one.trans d1), le_mul_of_one_le_left (show 0 ≤ L.μ₁ by linarith) d1]) many)
  have s₁ := col.1 q
  have s₂ := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (sumsA i).1 q
  have s₃ := Nat.cast_nonneg (α := ℝ) (padicValInt q (Algebra.norm ℤ s))
  refine ⟨q, (offAux q hq).1, (offAux q hq).2, isCoprimeAux_8 sne (by linarith), fun m m0 => ⟨?_, fun i =>
    opTgt i q m m0 (by linarith [Finset.single_le_sum (fun i _ => (sumsA i).1 q) (Finset.mem_univ i)])⟩⟩
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have cross : (A.natNeEval2 q).b ((m : ℝ≥0) • y') ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) - cPair ((m : ℝ≥0) • y).negShift ((m : ℝ≥0) • y').negShift ≤ _ :=
    L.S.bGt.twist.cross q y y' L.ρ (L.U ^ 6) m obj.1 obj'.1 obj.2.1 obj'.2.1 primrecAux_3
  rw [← L2F.natAbsEqX ((m : ℝ≥0) • y'), (A.natNeEval2 q).natAbsEqMul, L2F.natAbsEqX, L2F.eqNeSimpEq, L2F.eqNeSimpEq, mat9, mul_assoc,
    ← mul_sub, NNReal.coe_natCast, mul_div_assoc] at cross
  have bound : radius y'.negShift ^ 2 / (2 * (L.U ^ 6 : ℕ)) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 := by
    rw [div_div, Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (valNN _) norm 2) (show 0 ≤ (L.U : ℝ) ^ 3 * 2 by positivity)
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1 : ℝ) ≤ L.U by linarith) (show 5 ≤ 6 by norm_num))
      (sq_nonneg (L.S.lam : ℝ))]
  linarith [le_of_mul_le_mul_left cross (one_pos.trans_le m1), mul_le_mul_of_nonneg_left bound (zero_le_one.trans m1), one_le_mul_of_one_le_of_one_le m1 one]
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M20115
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA CAT0
open NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)
set_option maxHeartbeats 800000 in
/-- 逐点验证条件 CardCondCond_15。 -/ theorem houseMove : CardCondCond_15 := by
  intro algMapGt house move boxFrame metric gram finish order swap full aux liouvilleAux_31 A n L hN 𝒜 σ _ _ _ _ z w o α γ Y D c logBd step
    atTopAlgebraMap Y₁ hY lift Z hElimGt
  obtain ⟨y, ⟨fin, lab, hD⟩, rep⟩ := lift Z hElimGt
  obtain ⟨K, k, un⟩ : ∃ K k, TopBotCond_2.NumHt L K k := ⟨_, _, TopBotCond_2.addLtCard hN⟩
  obtain ⟨coeffIffRange, TrdegOverCondition, hPowEq_41, errs, a, fact, rangeInclusionDep, analyticAtAux_76⟩ := BddDegreeCond_5.addLtCard hN
  have M := algMapGt L.S
  have ne : α ≠ γ := fun e => by rw [e] at step; omega
  have order' : ∀ β, (o ∘ Equiv.swap α γ) β ≤ n := fun β => logBd.order _
  have sum' : ∑ β, (o ∘ Equiv.swap α γ) β = ∑ β, o β := Equiv.sum_comp (Equiv.swap α γ) o
  obtain ⟨sq, -, -, prods, -⟩ := order L.S o logBd.order
  obtain ⟨sq', weights, -⟩ := order L.S _ order'
  obtain ⟨h0, hBelowErrs, hT, below, -, -, -, SiegelSetBounds⟩ := un.height
  obtain ⟨-, -, hObj, space⟩ := un.lamBinEntropy_2
  obtain ⟨-, -, ex, x1, hLeTransEq_7⟩ := un.range
  have hObj_2 := hN.arithmeticAllDegreesFormLe.1
  have cUA : (c : ℝ) + 5 ≤ L.U := by exact_mod_cast (show c + 5 ≤ L.U by have := logBd.logLeRk; omega)
  have sqrtAux : ∑ β, o β ≤ L.U := le_of_add_le_left logBd.sum
  have hSumEqCastLe : ((∑ β, o β : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 sqrtAux
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left logBd.card
  have hAlgebraMapNeZero_2 := hN.arithmeticOrder.1
  have hMulLeftCancel := un.placeForm.1
  have valueNeZero_2 : 0 ≤ L.μ₁ := by linarith
  have mvPA := L.S.hValueNonneg_3
  have hAddEqAddMul : c * L.ε + 5 * L.ε ≤ L.U * L.ε := (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right cUA (by linarith))
  have twoAux : c * L.μ₁ + 5 * L.μ₁ ≤ L.U * L.μ₁ := (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right cUA valueNeZero_2)
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have evalEqZero_3 : ∀ p, L.π ≤ p → L.S.FamA Z p := fun p hp P hP => ((boxFrame Z _ L.x hElimGt).1 L.S logBd.facBd P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.arithmeticOrder).trans hp)⟩
  have relativeInequalityAt_6 : ∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) < ∑ β, o β :=
    Finset.sum_lt_sum (fun β _ => min_le_left _ _) ⟨α, Finset.mem_univ α, by simp only [Function.comp, Equiv.swap_apply_left]; omega⟩
  have hScEq_2 : valLtOne L.S (cardIffValEq (o ∘ Equiv.swap α γ)) 0 = valLtOne L.S (cardIffValEq o) 0 :=
    (pow_left_inj₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1 (sq'.trans (sum' ▸ sq.symm))
  obtain ⟨small, hSmallNorm, -⟩ := un.norm (valLtOne L.S (cardIffValEq o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left mvPA (by exact_mod_cast Nat.one_le_of_lt relativeInequalityAt_6)) (sq ▸ mul_le_mul_of_nonneg_right hSumEqCastLe mvPA)
  have obj : A.FamInter L.ρ L.top y := ⟨fin, lab, hD.trans (below D c logBd.ht (by linarith))⟩
  have pSL := h0.trans hT
  have K0 : 0 < L.U ^ 13 := pow_pos (by omega) 13
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast K0
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 K0.ne'
  have split : (L.U : ℝ) ^ 45 * L.top = (L.U ^ 13 : ℕ) * ((L.U : ℝ) ^ 32 * L.top) := by push_cast; ring
  have low : ∀ {x : A.M.F}, A.FamInter L.ρ ((L.U : ℝ) ^ 32 * L.top) x → L.S.SmH x := fun h =>
    ⟨h.1, h.2.1.mono ((Nat.le_mul_of_pos_left _ K0).trans coeffIffRange),
      h.2.2.trans (((le_mul_of_one_le_left (by linarith) K1).trans_eq split.symm).trans TrdegOverCondition)⟩
  have statement_eq_proof_type : saMvP (submodAux_21 1 (eNNRealId id Z)) Z L.π :=
    le_trans (show eventProb (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [ResGeo.eventProb]) hAlgebraMapNeZero_2.le
  have shiftGt_2 : TopBotCond id w w := ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, nullH⟩ := atTopAlgebraMap Z hElimGt
  have quot : ∀ v : Fin (L.U ^ 13), ∃ t : ℤ, ((L.U ^ 13).factorial : ℤ) = -(((v : ℕ) : ℤ) + 1) * t := fun v =>
    neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v) v.2)
  choose t ht using quot
  have trdegBound_6 : ∀ v, |(t v : ℝ)| ≤ (L.U ^ 13).factorial := fun v => by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast Nat.factorial_pos _) ((abs_dvd _ _).2 (Dvd.intro_left _ (ht v).symm))
  have evalEqMap : ∀ Q : ℕ, 0 < Q → ((L.U ^ 13).factorial : ℝ) * Q ≤ Real.exp Y →
      ∃ C : A.MvPBall (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g (t v * Q) • y,
        A.FamInter (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.rHBd 0) ∧ L.S.SmBd Z w (((L.U ^ 13 : ℕ) : ℝ≥0) •
          cardIffValEq (o ∘ Equiv.swap α γ)) (C.rHBd 0) (((L.U ^ 13 : ℕ) : ℝ≥0) * (c * L.ε + L.ε / 2)) (90 * L.π)
          (c * L.μ₁ + L.μ₁) := fun Q LatticeSubmoduleCondition hQ => by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (L.U ^ 13).factorial * Q := ⟨_, rfl⟩
    have unit := M.mono (M.unit (m : A.psIdl) (2 * L.J) (by rw [hm]; exact_mod_cast (mul_pos (Nat.factorial_pos _) LatticeSubmoduleCondition).ne')
      ((house _ 0).2.1.trans ((house (0 : A.psIdl) 0).2.2.2.2.2.2.1 m _ (by linarith) (by
        rw [hm, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (by positivity)]
        exact hQ.trans (Real.exp_le_exp.2 hY))))) le_rfl
      (q' := fun P => IsUnit (m : WittVectorSubfieldCarrier P.1) ∧ ∀ β, IsUnit (P.2 (Function.update (1 : σ → A.psIdl) γ m β))) fun P _ h =>
        ⟨map_intCast P.2 m ▸ h, fun β => by
          rcases eq_or_ne β γ with rfl | hβ
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hβ, Pi.one_apply, map_one]
            exact isUnit_one⟩
    obtain ⟨C, hC⟩ := full L hN Z (submodEqCard (Function.update 1 γ m) w) _ (fun _ : Unit => γ) (fun _ => α) y
      (fun v => g (t v * Q)) c _ order' (sum' ▸ sqrtAux) ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ => by
        simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega⟩ obj
      (M.mono (M.and rep unit) le_rfl fun P hP ⟨h, u₁, lamSm⟩ =>
        ⟨(((swap L.S P Z w o y _ _ hP logBd.order).1 _ lamSm).2 h).1, fun v => by
          obtain ⟨φ, o₁, o₂⟩ := nullH (t v * Q) (by
            rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
            exact (mul_le_mul_of_nonneg_right (trdegBound_6 v) (Nat.cast_nonneg _)).trans hQ)
          have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t v * Q)) _ hElimGt.1 o₁ o₂
          exact (swap L.S P Z w o _ _ _ hP logBd.order).2 α γ _ _ m ne (by omega) (by rw [hm, ht v]; ring) u₁
            ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩⟩)
    obtain ⟨hHouse_15, hHouse_12⟩ := hC 0 (by simpa using (house (0 : A.psIdl) 0).2.2.2.2.2.2.1 0 (2 * L.J) (by linarith) (by
      simpa using (Real.exp_pos _).le)) fun v _ h => by
        have : (0 : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
        omega
    rw [show ∀ w' : σ → 𝒜 → A.psIdl, matrixAux_31 (fun _ : Unit => γ) (fun _ => α) (fun _ => (0 : A.psIdl)) w' = w' from
      fun w' => by funext β l; simp [matrixAux_31]] at hHouse_12
    refine ⟨C, hHouse_15, M.mono (M.and hHouse_12 unit) (by linarith) fun P hP ⟨h, _, lamSm⟩ => ?_⟩
    have h₁ := (move L.S P Z _ _ _ _ _ hP h).smul ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹
    rw [inv_smul_smul₀ Kne] at h₁
    have h₂ := (move L.S P Z _ _ _ _ _ hP (((swap L.S P Z w _ _ _ _ hP order').1 _ lamSm).1 h₁)).smul (L.U ^ 13 : ℕ)
    rw [← mul_smul, ← mul_assoc, ← NNReal.coe_mul, mul_inv_cancel₀ Kne, one_smul, NNReal.coe_one, one_mul] at h₂
    exact ⟨h₂.1, fun E hE => (h₂.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; rfl)⟩
  have scAux_2 : ∀ {b : ℝ}, 0 ≤ b → b ≤ Real.exp L.x → ((L.U ^ 13).factorial : ℝ) * b ≤ Real.exp Y := fun b0A hb =>
    (mul_le_mul fact hb b0A (Real.exp_pos _).le).trans (by rw [← Real.exp_add, Real.exp_le_exp]; linarith)
  obtain ⟨C₀, hInlDepOff, inlDep⟩ := evalEqMap 1 one_pos (scAux_2 (Nat.cast_nonneg _) (by simpa using zero_le_one.trans x1))
  obtain ⟨y', obj', coeffEqAeval⟩ := finish L hN Z Z id _ _ _ _ 1 _ ((L.U : ℝ) ^ 32 * L.top) _ _ (pos_iff_ne_zero.2 Kne) hInlDepOff.1
    (hInlDepOff.2.2.trans_eq (by rw [split, NNReal.coe_natCast])) inlDep (evalEqZero_3 _ le_rfl) hElimGt.1 statement_eq_proof_type shiftGt_2 card
    (weights.trans (sum' ▸ hSumEqCastLe))
  have hLow4 : L.S.SmH y := low ⟨fin, lab, obj.2.2.trans (by linarith)⟩
  obtain ⟨-, prod, ny, -⟩ := metric L.S Z _ _ _ y y' _ _ _ _ _ (evalEqZero_3 _ (by linarith)) hLow4 (low obj') rep coeffEqAeval (by linarith)
  have hMetricEq_4 := (metric L.S Z _ _ _ y' y' _ _ _ _ _ (evalEqZero_3 _ (by linarith)) (low obj') (low obj') coeffEqAeval coeffEqAeval (by linarith)).2.2.1
  rw [prods _ order', hScEq_2, abs_le] at prod
  rw [hScEq_2, abs_le] at hMetricEq_4
  rw [abs_le] at ny
  obtain ⟨q, hTwistAux, qx, -, twist⟩ := aux L hN Z z w o (fun _ : Unit => α) (fun _ => γ) y y' g t 1 Y c hElimGt
    ⟨logBd.card, logBd.facBd, logBd.order, logBd.sum, le_trans (by simp) logBd.ht, le_of_add_le_right logBd.logLeRk⟩
    (by have := logBd.logLeRk; omega) ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ => Nat.eq_sub_of_add_eq step⟩ obj rep
    nullH hY
    (Fintype.card_fin _).le (fun v => ⟨Dvd.intro_left _ (ht v).symm,
      (mul_le_mul_of_nonneg_right (trdegBound_6 v) (by positivity)).trans (scAux_2 (by positivity) ex)⟩) obj' (by linarith [hMetricEq_4.2])
    one_ne_zero (by simpa using (house (0 : A.psIdl) 0).2.2.2.2.2.2.1 1 (2 * L.J) (by linarith) (by
      simpa using zero_le_one.trans (x1.trans hLeTransEq_7)))
  have q1A : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  have pairIdentity : (0 : ℝ) < (L.U ^ 13).factorial := by exact_mod_cast Nat.factorial_pos _
  have first : ((q : ℕ) : ℝ) ≤ Real.exp Y / (L.U ^ 13).factorial :=
    (le_div_iff₀' pairIdentity).2 (scAux_2 (by linarith) ((Real.log_le_iff_le_exp (by linarith)).1 qx))
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (q1A.le.trans first) q1A
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by
    rw [e, zero_add, pow_one] at hi
    linarith
  rw [le_div_iff₀' pairIdentity] at lo
  have long : Y - (a + L.x) ≤ m * Real.log (q : ℕ) := by
    have := Real.log_le_log (by positivity) hi.le
    rw [Real.log_div (Real.exp_pos _).ne' pairIdentity.ne', Real.log_exp, Real.log_pow, Nat.cast_succ] at this
    linarith [(Real.log_le_iff_le_exp pairIdentity).2 fact]
  have mvP5 : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans lo).trans
      (Real.exp_le_exp.2 hY)
  have hLogEqMulNonneg_9 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨algebraMapPrimrecSucc, opTgt⟩ := twist m m0
  obtain ⟨C, hPowPosPos, hTopGtPow⟩ := evalEqMap ((q : ℕ) ^ m) (pow_pos q.2.pos m) (by rwa [Nat.cast_pow])
  have law := hN.elimA3.1.mvP4 C q 0 _ 0 ((m : ℝ≥0) • y) (fin.smul _) (lab.smul m) (by omega) (fun v => by omega)
    (by rw [pow_zero]; exact isCoprime_one_right) (by
      have : NumberField.house (0 : A.F) = 0 := by simpa using house_intCast (K := A.F) 0
      simp [this])
  rw [show arFm2 C 0 ((q : ℕ) ^ 0) = C.rHBd 0 by rw [arFm2, SmMask.MvPBall.rHBd, pow_zero, Nat.cast_one], Nat.cast_zero, zero_mul,
    zero_mul, add_zero, add_assoc] at law
  have hLowEq_6 : L.S.SmH (((L.U ^ 13 : ℕ) : ℝ≥0) • y') := ⟨obj'.1.smul _, (obj'.2.1.smul _).mono coeffIffRange, by
    rw [← A.natAbs5 _ 0, A.natAbsEqMul2, NNReal.coe_natCast]
    exact ((mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _)).trans_eq split.symm).trans TrdegOverCondition⟩
  have mat15 := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (evalEqZero_3 _ (by linarith)) ⟨hPowPosPos.1, hPowPosPos.2.1.mono coeffIffRange, hPowPosPos.2.2.trans TrdegOverCondition⟩
    hLowEq_6 hTopGtPow (M.mono coeffEqAeval le_rfl fun P hP h => (move L.S P Z _ _ y' _ _ hP
      ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul _) (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at mat15
  have ones : ∑ _v : Fin (L.U ^ 13), (1 : ℝ≥0) = (L.U ^ 13 : ℕ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have tr := hN.low.2.2.1
  have exMatFull : ∀ a : sgEquiv, A.D (a • y) = A.D y := fun a => A.actAbsEq a fin
  have total := liouvilleAux_31 q y y' _ _ (fun v => g (t v * ((q : ℕ) ^ m : ℕ))) (fun _ => 1) m _ _ (5 * (L.U * L.ε)) 0 _
    (law.trans (add_le_add le_rfl errs)) rfl (fun v => by rw [one_smul, dist_self])
    (fun v => by rw [Nat.cast_pow]; exact opTgt v ((mul_le_mul_of_nonneg_right (trdegBound_6 v) (by positivity)).trans lo)) (by
      rw [ones, NNReal.coe_natCast]
      linarith [mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (zero_le_one.trans K1)]) algebraMapPrimrecSucc
  rw [ones, NNReal.coe_natCast, mul_zero, zero_mul, add_zero, Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => exMatFull _, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul] at total
  have bracket : cPair y.negShift y'.negShift + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - radius y.negShift ^ 2 + 2 * (5 * (L.U * L.ε)) * radius y.negShift ≤
      -L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U / 10 := by
    have drop := mul_le_mul_of_nonneg_right (show ((∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) : ℕ) : ℝ) + 1 ≤ (∑ β, o β : ℕ) by
      exact_mod_cast relativeInequalityAt_6) mvPA
    rw [← sq] at drop
    generalize valLtOne L.S (cardIffValEq o) 0 = r at drop small hSmallNorm ny prod
    have e1 : 1 ≤ L.U * L.ε := by linarith
    have b₁ := mul_le_mul_of_nonneg_right (show c * L.ε ≤ L.U * L.ε by linarith) (show 0 ≤ r by linarith)
    have b₂ := mul_le_mul (show c * L.ε + L.ε / 2 + L.ε / 2 ≤ L.U * L.ε by linarith)
      (show r + 2 * (c * L.ε) ≤ 2 * r by linarith) (by linarith) (by linarith)
    have b₃ := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith) (show _ ≤ radius y.negShift by linarith [ny.1]) 2
    have b₄ := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith) (zero_le_one.trans e1)
    have hLe_60 := mul_le_mul_of_nonneg_right (show radius y.negShift ≤ L.U * L.S.lam by linarith [ny.2]) (zero_le_one.trans e1)
    have b₆ := one_le_mul_of_one_le_of_one_le (show 1 ≤ (L.U : ℝ) * L.S.lam by linarith) e1
    have hPowEqPowLeOne : L.S.algIndepEqZero ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) tr
    linarith [prod.2, un.small.1, sq_nonneg (L.U * L.ε), mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sq_nonneg (L.U * L.ε))]
  have height : A.D (C.rHBd 0) ≤ ((L.U ^ 13 : ℕ) : ℝ≥0) * (L.S.κ * (D - Y) + (c + 1 : ℕ) * L.logA + (c + 1 : ℕ) * L.h) := by
    have b₁ := mul_le_mul_of_nonneg_left bracket hLogEqMulNonneg_9
    have b₂ := mul_le_mul_of_nonneg_right mvP5 (show 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U by positivity)
    have b₃ := mul_le_mul_of_nonneg_left long mvPA
    have e : L.logA = L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by rw [LiftData.logA]; ring
    rw [mul_left_comm, ← mul_add, ← mul_add] at total
    rw [NNReal.coe_natCast, Nat.cast_succ]
    exact total.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  obtain ⟨x, hFinishOnePos, hFinishOnePos_2⟩ := finish L hN Z Z id _ _ _ _ 1 _ _ _ _ (pos_iff_ne_zero.2 Kne) hPowPosPos.1 height hTopGtPow (evalEqZero_3 _ le_rfl) hElimGt.1
    statement_eq_proof_type shiftGt_2 card (weights.trans (sum' ▸ hSumEqCastLe))
  refine ⟨x, hFinishOnePos, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at hFinishOnePos_2
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M16899
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA.StrongSwapTheory
open APF APF.Ultralimits RMA
open Arithmetic.E.UFRep (SmLiftH)
section Cone
variable {X : Type*} [MetricSpace X] [RMA X] [CAT0 X]
/-- 用多项式估计证明 dist h (APF.RMA.box (c • z) V) ≤ 0。 -/ theorem distNonpos_2 {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (botAux_2 : (c + 2) * radius z ^ 2 - κ ≤ cPair h z) (hDistLeMul : dist h V ≤ c * radius z)
    (hzV : cPair z V = 2 * radius z ^ 2 - κ) : dist h (APF.RMA.box (c • z) V) ≤ 0 := by
  have hy := matBd h (c • z) V
  rw [matE2] at hy
  have hn := powEqMat (c • z) V
  rw [val3, mat4] at hn
  have hsq : dist h V ^ 2 ≤ (c * radius z) ^ 2 := pow_le_pow_left₀ dist_nonneg hDistLeMul 2
  rw [intIoi] at hsq
  have hd := intIoi h (APF.RMA.box (c • z) V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (APF.RMA.box (c • z) V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := (APF.RMA.box (c • z) V))]
/-- 改写后证明 dist V ((2 : ℝ≥0) • z) = √(2 * κ)。 -/ theorem distEqMul_6 {z V : X} {κ : ℝ}
    (hVV : cPair V V + 4 * radius z ^ 2 - 4 * cPair z V = 2 * κ) : dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := intIoi V ((2 : ℝ≥0) • z)
  rw [val3, matE2, ← matEqPow, matE V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← hVV]
  ring_nf
/-- 以 dist V ((2 : ℝ≥0) • z) 为上界。 -/ theorem distBound_163 (z V : X) (c : ℝ≥0) :
    dist (APF.RMA.box (c • z) V) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← add5 c 2 z]
  simpa using distBd (c • z) V (c • z) ((2 : ℝ≥0) • z)
/-- 逐步推得 dist h ((c + 2) • z) ≤ √(2 * κ)。 -/ theorem distLeMul_47 {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (botAux_2 : (c + 2) * radius z ^ 2 - κ ≤ cPair h z) (hDistLeMul : dist h V ≤ c * radius z)
    (hzV : cPair z V = 2 * radius z ^ 2 - κ) (hVV : cPair V V + 4 * radius z ^ 2 - 4 * cPair z V = 2 * κ) : dist h ((c + 2) • z) ≤ √(2 * κ) :=
  calc dist h ((c + 2) • z) ≤ dist h (APF.RMA.box (c • z) V) + dist (APF.RMA.box (c • z) V) ((c + 2) • z) := dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) := (add_le_add) (distNonpos_2 botAux_2 hDistLeMul hzV) (distBound_163 z V c)
    _ = √(2 * κ) := by rw [zero_add, distEqMul_6 hVV]
omit [CAT0 X] in
/-- 改写后证明 dist (c • x) x = (1 - c) * radius x。 -/ theorem distEqMul_4 {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * radius x := by
  have h := RMA.dist_smul_smul_eq_abs_sub c 1 x
  rw [one_smul] at h
  rw [h, RMA.radius, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring
end Cone
section Strong
variable {p : ℕ} [Fact p.Prime] (W : ResGeo.ResGG p)
/-- 逐步推得左端表达式等于 (APF.RMA.box a b)。 -/ theorem consAux_34 {k : ℕ} {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (a b : W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    evalE7 p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = (APF.RMA.box a b) := by
  classical
  have h01Aux : N 0 ≠ N 1 := hN.ne (by simp)
  unfold evalE7
  refine (ResGeo.offRangeEq p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro v hvAux
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvAux
    rcases hvAux with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro v hvAux hv'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hvAux
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hv'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (ResGeo.injInjEq p _ s h01Aux).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl
/-- 给出 dist (evalE7 p N z s) (evalE7 p N z' s) 的上界。 -/ theorem distBound_164 {k : ℕ} {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (z z' : Fin k → W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (evalE7 p N z s) (evalE7 p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold evalE7
  refine (ResGeo.distBd8 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]
/-- 以 ∑ v : Fin k, radius (u v.succ.succ) 为上界。 -/ theorem distLeSucc (k : ℕ) (N : Fin (k + 2) → ℤ) (u : Fin (k + 2) → W.M.F) (s : WittVectorSubfieldCarrier p)
    (hN : Function.Injective (fun v => (N v : ZMod p))) : dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s)) (APF.RMA.box (u 0) (u 1)) ≤
      ∑ v : Fin k, radius (u v.succ.succ) := by
  have hK : Function.Injective (fun v => oneCl (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have pair27 := consAux_34 W hK (u 0) (u 1) (onePointSubfield_2 s)
  calc dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s)) (APF.RMA.box (u 0) (u 1))
      = dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s))
          (evalE7 p (fun v => oneCl (N v : ZMod p)) u' (onePointSubfield_2 s)) := by rw [pair27]
    _ ≤ ∑ v, dist (u v) (u' v) := distBound_164 W hK u u' _
    _ = ∑ v : Fin k, RMA.radius (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', RMA.radius]
end Strong
section TruncCarrier
variable {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ]
/-- 求出 matrixAux_31 top bot c w (top β) l 的等价表达式。 -/ theorem topEq_36 {top : B → σ} (ht : Function.Injective top) (bot : B → σ)
    (c : B → R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) : matrixAux_31 top bot c w (top β) l = w (top β) l + c β * w (bot β) l := by
  simp only [matrixAux_31]
  rw [Finset.sum_eq_single β (fun β' _ h => by simp [ht.ne h]) (by simp)]
  simp
/-- 化简后得到 matrixAux_31 top bot c w α l = w α l。 -/ theorem topEq_33 {top : B → σ} (bot : B → σ) (c : B → R) (w : σ → 𝒜 → R)
    {α : σ} (h : ∀ β, top β ≠ α) (l : 𝒜) : matrixAux_31 top bot c w α l = w α l := by
  simp [matrixAux_31, h]
omit [CommRing R] [Fintype B] [DecidableEq σ] in
/-- 分情况证明 f = g。 -/ theorem fEqG_17 {top bot : B → σ} {f g : σ → 𝒜 → R} (htop : ∀ β, f (top β) = g (top β))
    (hbot : ∀ β, f (bot β) = g (bot β))
    (hotherImpl : ∀ α, (∀ β, top β ≠ α) → (∀ β, bot β ≠ α) → f α = g α) : f = g := by
  funext α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    exact htop β
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    exact hbot β
  simp only [not_exists] at h h'
  exact hotherImpl α h h'
omit [Fintype B] [DecidableEq σ] in
/-- 以 Function.extend bot (fun _ => d) 1 定义此量。 -/ def extendBot (bot : B → σ) (d : R) : σ → R := Function.extend bot (fun _ => d) 1
omit [Fintype B] [DecidableEq σ] in
/-- 证明 extendBot bot d (bot β) = d。 -/ theorem extendBotEqD {bot : B → σ} (hb : Function.Injective bot) (d : R) (β : B) :
    extendBot bot d (bot β) = d := hb.extend_apply _ _ β
omit [Fintype B] [DecidableEq σ] in
/-- 证明 extendBot bot d α = 1。 -/ theorem extendBotEqOne {bot : B → σ} (d : R) {α : σ} (h : ∀ β, bot β ≠ α) :
    extendBot bot d α = 1 := Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e
/-- 给出 botTop 的逐点定义。 -/ def botTop (top bot : B → σ) (x y : R) (w : σ → 𝒜 → R) : σ → 𝒜 → R :=
  matrixAux_31 bot top (fun _ => 1) (submodEqCard (extendBot bot (y - x)) (matrixAux_31 top bot (fun _ => x) w))
/-- 改写后证明 botTop top bot x y w α l = w α l。 -/ theorem botTopEq {top bot : B → σ} (x y : R) (w : σ → 𝒜 → R) {α : σ}
    (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) (l : 𝒜) : botTop top bot x y w α l = w α l := by
  rw [botTop, topEq_33 _ _ _ h', submodEqCard, extendBotEqOne _ h', one_mul, topEq_33 _ _ _ h]
variable {top bot : B → σ} (ht : Function.Injective top) (hb : Function.Injective bot) (disjointSpan : ∀ β β', top β ≠ bot β')
include ht disjointSpan
/-- 求出 botTop top bot x y w (top β) l 的等价表达式。 -/ theorem botTopEqTop (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    botTop top bot x y w (top β) l = w (top β) l + x * w (bot β) l := by
  rw [botTop, topEq_33 _ _ _ (fun β' => (disjointSpan β β').symm), submodEqCard, extendBotEqOne _ (fun β' => (disjointSpan β β').symm), one_mul, topEq_36 ht]
include hb in
/-- 求出 botTop top bot x y w (bot β) l 的等价表达式。 -/ theorem botTopEqTop_2 (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    botTop top bot x y w (bot β) l = w (top β) l + y * w (bot β) l := by
  rw [botTop, topEq_36 hb, submodEqCard, submodEqCard, extendBotEqD hb, extendBotEqOne _ (fun β' => (disjointSpan β β').symm), topEq_36 ht,
    topEq_33 _ _ _ (fun β' => disjointSpan β' β)]
  ring
end TruncCarrier
section Swap
variable {σ B : Type} {top bot : B → σ}
/-- 用Function.extend定义 extendTop。 -/ def extendTop (top bot : B → σ) : σ → σ := Function.extend top bot (Function.extend bot top id)
/-- 证明 extendTop top bot (top β) = bot β。 -/ theorem extendTopEqBot (ht : Function.Injective top) (β : B) :
    extendTop top bot (top β) = bot β := ht.extend_apply _ _ β
/-- 改写后证明 extendTop top bot (bot β) = top β。 -/ theorem extendTopEqTop (hb : Function.Injective bot) (disjointSpan : ∀ β β', top β ≠ bot β')
    (β : B) : extendTop top bot (bot β) = top β := by
  rw [extendTop, Function.extend_apply' _ _ _ fun ⟨β', e⟩ => disjointSpan β' β e, hb.extend_apply]
/-- 改写后证明 extendTop top bot α = α。 -/ theorem extendTopEq {α : σ} (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) :
    extendTop top bot α = α := by
  rw [extendTop, Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e, Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h' β e, id]
/-- 分情况证明 Function.Involutive (extendTop top bot)。 -/ theorem involutiveExtendTop (ht : Function.Injective top) (hb : Function.Injective bot)
    (disjointSpan : ∀ β β', top β ≠ bot β') : Function.Involutive (extendTop top bot) := by
  intro α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    rw [extendTopEqBot ht, extendTopEqTop hb disjointSpan]
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    rw [extendTopEqTop hb disjointSpan, extendTopEqBot ht]
  simp only [not_exists] at h h'
  rw [extendTopEq h h', extendTopEq h h']
/-- 求出 botTop top bot x y w ∘ extendTop top bot 的等价表达式。 -/ theorem botTopEq_2 {R 𝒜 : Type} [CommRing R] [Fintype B] [DecidableEq σ]
    (ht : Function.Injective top) (hb : Function.Injective bot) (disjointSpan : ∀ β β', top β ≠ bot β')
    (x y : R) (w : σ → 𝒜 → R) : botTop top bot x y w ∘ extendTop top bot = botTop top bot y x w := by
  refine fEqG_17 (top := top) (bot := bot) (fun β => ?_) (fun β => ?_) (fun α h h' => ?_)
  · funext l
    simp only [Function.comp_apply, extendTopEqBot ht, botTopEqTop_2 ht hb disjointSpan, botTopEqTop ht disjointSpan]
  · funext l
    simp only [Function.comp_apply, extendTopEqTop hb disjointSpan, botTopEqTop_2 ht hb disjointSpan, botTopEqTop ht disjointSpan]
  · funext l
    simp only [Function.comp_apply, extendTopEq h h', botTopEq _ _ _ h h']
end Swap
section Frames
variable {A : SmMask} {𝒜 σ : Type} (P : A.PrA)
/-- 逐点验证 MatrixCond_2 P (submodEqCard u w)。 -/ theorem isUnitCoeff_2 {w : σ → 𝒜 → A.psIdl} {u : σ → A.psIdl} (hw : MatrixCond_2 P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) : MatrixCond_2 P (submodEqCard u w) := by
  have hu0 : ∀ α, IsUnit ((P.2 (u α)).coeff 0) := fun α => by
    simpa using (hu α).map (WittVector.constantCoeff (p := P.1) (R := ResGeo.PFC P.1))
  unfold MatrixCond_2 IsFrame at hw ⊢
  convert hw.units_smul (fun α => (hu0 α).unit) using 1
  funext α l
  simp [submodEqCard, WittVector.mul_coeff_zero, Units.smul_def]
/-- 分情况证明 (P.2 (extendBot bot d α)) 的可逆性。 -/ theorem isUnitExtendBot {B : Type} {bot : B → σ} (hb : Function.Injective bot) {d : A.psIdl}
    (hd : IsUnit (P.2 d)) (α : σ) : IsUnit (P.2 (extendBot bot d α)) := by
  by_cases h : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h
    rwa [extendBotEqD hb]
  · rw [extendBotEqOne _ (fun β e => h ⟨β, e⟩), map_one]
    exact isUnit_one
/-- 分情况证明矩阵的等式。 -/ theorem matrixEq_499 {B : Type} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hb : Function.Injective bot) (disjointSpan : ∀ β β', top β ≠ bot β') (w : σ → 𝒜 → A.psIdl) (Q c : A.psIdl)
    (t : WittVectorSubfieldCarrier P.1) (h : P.2 Q * t = P.2 c) : matrixAux_83 top bot t (Matrix.of fun α l => P.2 (submodEqCard (extendBot bot Q) w α l)) =
      Matrix.of fun α l =>
        P.2 (submodEqCard (extendBot bot Q) (matrixAux_31 top bot (fun _ => c) w) α l) := by
  funext α l
  simp only [matrixAux_83, matrixAux_31, submodEqCard, Matrix.of_apply, map_mul, map_add, map_sum, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases e : top β = α
  · subst e
    simp only [↓reduceIte, extendBotEqD hb, extendBotEqOne _ (fun β' => (disjointSpan β β').symm), map_one, one_mul, map_mul, ← h]
    ring
  · simp [e]
variable {n : ℕ} (S : SubRead A n) [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
/-- 求出 S.mvPEqEval (submodEqCard u w) a P E 的等价表达式。 -/ theorem contUnitEq {P : A.PrA} (hP : P ∈ S.W) {E : FilterPrimesPrimes A n P 𝒜}
    (valE2 : LocU fun ω α => E α ω) {w : σ → 𝒜 → A.psIdl} {u : σ → A.psIdl} (hw : MatrixCond_2 P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) (a : σ × Fin n → ℝ≥0) : S.mvPEqEval (submodEqCard u w) a P E = S.mvPEqEval w a P E := by
  have e := (S.cont P hP).matNeZero.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α)) valE2
    hw hu
  simp only [SubRead.mvPEqEval, submodEqCard, map_mul]
  exact e
end Frames
/-- 改写后证明关于维特向量的断言。 -/ theorem isUnitAux_20 {p : ℕ} [Fact p.Prime] {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : WittVectorSubfieldCarrier p) - (b : WittVectorSubfieldCarrier p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (ResGeo.PFC p) (a : ZMod p) = algebraMap (ZMod p) (ResGeo.PFC p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (ResGeo.PFC p)).injective e'
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA.StrongSwapTheory
end
end

section -- P.M31789
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA StrongSwapTheory
section Pair
variable {A : SmMask} {n : ℕ} {S : SubRead A n} {P : A.PrA} {𝒜 σ B : Type} [Fintype 𝒜]
  [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] [Fintype B] {w : σ → 𝒜 → A.psIdl} {E : FilterPrimesPrimes A n P 𝒜}
  {top bot : B → σ} {o : σ → ℕ}
omit [Fintype σ] [DecidableEq σ] [Fintype B] in
/-- 证明 top 的单射性。 -/ private theorem InjectiveElimCond.injectiveTop_2 (ackGt_2 : InjectiveElimCond top bot o) : Function.Injective top :=
  fun β β' e => Sum.inl_injective (ackGt_2.1 (a₁ := .inl β) (a₂ := .inl β') e)
omit [Fintype σ] [DecidableEq σ] [Fintype B] in
/-- 证明 bot 的单射性。 -/ private theorem InjectiveElimCond.injectiveBot (ackGt_2 : InjectiveElimCond top bot o) : Function.Injective bot :=
  fun β β' e => Sum.inr_injective (ackGt_2.1 (a₁ := .inr β) (a₂ := .inr β') e)
omit [Fintype σ] [DecidableEq σ] [Fintype B] in
/-- 证明 top β ≠ bot β'。 -/ private theorem InjectiveElimCond.topNeBot (ackGt_2 : InjectiveElimCond top bot o) (β β' : B) : top β ≠ bot β' :=
  fun e => Sum.inl_ne_inr (ackGt_2.1 (a₁ := .inl β) (a₂ := .inr β') e)
omit [Fintype σ] [DecidableEq σ] [Fintype B] in
/-- 证明 Function.Involutive (extendTop top bot)。 -/ private theorem InjectiveElimCond.involutiveExtendTop_2 (ackGt_2 : InjectiveElimCond top bot o) :
    Function.Involutive (extendTop top bot) := involutiveExtendTop ackGt_2.injectiveTop_2 ackGt_2.injectiveBot ackGt_2.topNeBot
omit [DecidableEq σ] in
/-- 分情况证明左端表达式等于 ∑ α, o α。 -/ private theorem minEqSum_2 (ackGt_2 : InjectiveElimCond top bot o) :
    ∑ α, min (o α) (o (extendTop top bot α)) + univFilter_9 top o = ∑ α, o α := by
  classical
  have ht := ackGt_2.injectiveTop_2
  have key : ∀ α, min (o α) (o (extendTop top bot α)) + ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = o α := by
    intro α
    by_cases h : ∃ β, top β = α
    · obtain ⟨β, rfl⟩ := h
      rw [extendTopEqBot ht, ackGt_2.2 β, Finset.sum_eq_single β (fun β' _ h' => by simp [ht.ne h']) (by simp)]
      simp only [true_and]
      split_ifs <;> omega
    by_cases h' : ∃ β, bot β = α
    · obtain ⟨β, rfl⟩ := h'
      rw [extendTopEqTop ackGt_2.injectiveBot ackGt_2.topNeBot, ackGt_2.2 β, Finset.sum_eq_zero (fun β' _ => by simp [ackGt_2.topNeBot β' β])]
      omega
    simp only [not_exists] at h h'
    rw [extendTopEq h h', Finset.sum_eq_zero (fun β _ => by simp [h β])]
    simp
  have count : ∑ α, ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = univFilter_9 top o := by
    rw [Finset.sum_comm, univFilter_9, Finset.card_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single (top β) (fun α _ h => by simp [Ne.symm h]) (by simp)]
    simp
  rw [← count, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => key α
omit [Fintype σ] [DecidableEq σ] [Fintype B] in
/-- 分情况证明subMemL的比较关系。 -/ private theorem subMembershipBound_9 (ackGt_2 : InjectiveElimCond top bot o)
    (hlev : ∀ α l, subMemL (fun j : Fin n => cardIffValEq o (α, j)) l = if l < o α then 1 else 0) (β : B)
    (l : ℕ) : subMemL (fun j : Fin n => cardIffValEq o (bot β, j)) l ≤ subMemL (fun j : Fin n => cardIffValEq o (top β, j)) l := by
  rw [hlev, hlev, ackGt_2.2 β]
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
/-- 求出 singleLe S f (fun q => g q + h q) 的等价表达式。 -/ private theorem addEq_547 (S : SubRead A n) (f g h : σ × Fin n → ℝ) :
    singleLe S f (fun q => g q + h q) = singleLe S f g + singleLe S f h := by
  simp only [singleLe, mul_add, Finset.sum_add_distrib]
/-- 求出 singleLe S (fun q => f q + g q) h 的等价表达式。 -/ private theorem addEq_589 (S : SubRead A n) (f g h : σ × Fin n → ℝ) :
    singleLe S (fun q => f q + g q) h = singleLe S f h + singleLe S g h := by
  simp only [singleLe, add_mul, Finset.sum_add_distrib]
omit [Fintype B] in
/-- 改写后证明左端表达式等于 valLtOne S (cardIffValEq o) 0 ^ 2。 -/ private theorem powEq_398 (order : RankInjOnCond) (S : SubRead A n) (ho : ∀ α, o α ≤ n) :
    singleLe S (fun q => (cardIffValEq o q : ℝ)) (fun q => (cardIffValEq o q : ℝ)) = valLtOne S (cardIffValEq o) 0 ^ 2 := by
  rw [(order S o ho).2.2.2.1 o ho, (order S o ho).1]
  simp
/-- 改写后证明乘方的等式。 -/ private theorem extendTopEqTop_2 (order : RankInjOnCond) (S : SubRead A n) (ackGt_2 : InjectiveElimCond top bot o)
    (ho : ∀ α, o α ≤ n) : singleLe S (fun q => (cardIffValEq o q : ℝ)) (fun q => (cardIffValEq (o ∘ extendTop top bot) q : ℝ)) =
      valLtOne S (cardIffValEq o) 0 ^ 2 - univFilter_9 top o * S.κ := by
  rw [(order S o ho).2.2.2.1 (o ∘ extendTop top bot) (fun α => ho _), (order S o ho).1, ← minEqSum_2 ackGt_2]
  push_cast
  simp only [Function.comp_apply]
  ring
/-- 改写后证明乘方的等式。 -/ private theorem extendTopEqTop_3 (order : RankInjOnCond) (S : SubRead A n) (ackGt_2 : InjectiveElimCond top bot o)
    (ho : ∀ α, o α ≤ n) : singleLe S (fun q => (cardIffValEq (o ∘ extendTop top bot) q : ℝ)) (fun q => (cardIffValEq o q : ℝ)) =
      valLtOne S (cardIffValEq o) 0 ^ 2 - univFilter_9 top o * S.κ := by
  rw [(order S (o ∘ extendTop top bot) (fun α => ho _)).2.2.2.1 o ho, (order S o ho).1, ← minEqSum_2 ackGt_2]
  push_cast
  simp only [Function.comp_apply, min_comm]
  ring
omit [Fintype B] in
/-- 改写后证明左端表达式等于 valLtOne S (cardIffValEq o) 0 ^ 2。 -/
private theorem extendTopEqPow (order : RankInjOnCond) (S : SubRead A n) (ackGt_2 : InjectiveElimCond top bot o) (ho : ∀ α, o α ≤ n) :
    singleLe S (fun q => (cardIffValEq (o ∘ extendTop top bot) q : ℝ))
      (fun q => (cardIffValEq (o ∘ extendTop top bot) q : ℝ)) = valLtOne S (cardIffValEq o) 0 ^ 2 := by
  rw [(order S (o ∘ extendTop top bot) (fun α => ho _)).2.2.2.1 (o ∘ extendTop top bot)
    (fun α => ho _), (order S o ho).1]
  simp only [Function.comp_apply, min_self]
  congr 1
  exact_mod_cast Equiv.sum_comp (ackGt_2.involutiveExtendTop_2.toPerm _) o
variable (point : TypCond_2) (order : RankInjOnCond) (hP : P ∈ S.W) (valE2 : LocU fun ω α => E α ω) (ackGt_2 : InjectiveElimCond top bot o) (ho : ∀ α, o α ≤ n)
omit [Fintype σ] in
include point hP valE2 ackGt_2 in
/-- 证明矩阵的等式。 -/ private theorem topBot_4 [Finite σ] (frame : MatrixCond_2 P w) (t : A.psIdl) :
    MatrixCond_2 P (matrixAux_31 top bot (fun _ => t) w) := have := Fintype.ofFinite σ
  ((point S P w E hP frame valE2).mvPDvdEval top bot (fun _ => t)
    ⟨ackGt_2.injectiveTop_2, ackGt_2.topNeBot⟩).1
include point order hP valE2 ackGt_2 ho in
/-- 改写后证明 MatrixCond_2 P (botTop top bot x y w) 等条件。 -/ private theorem botTopEq_5 (frame : MatrixCond_2 P w) (x y : A.psIdl)
    (hd : IsUnit (P.2 (y - x))) : MatrixCond_2 P (botTop top bot x y w) ∧ S.mvPEqEval (matrixAux_31 top bot (fun _ => x) w) (cardIffValEq o) P E =
      S.mvPEqEval (botTop top bot x y w) (cardIffValEq o) P E := by
  have f1 := topBot_4 point hP valE2 ackGt_2 frame x
  have hu := isUnitExtendBot P ackGt_2.injectiveBot hd
  have f2 := isUnitCoeff_2 P f1 hu
  obtain ⟨f3A, e3A⟩ := (point S P _ E hP f2 valE2).mvPDvdEval bot top (fun _ => 1)
    ⟨ackGt_2.injectiveBot, fun β β' e => ackGt_2.topNeBot β' β e.symm⟩
  refine ⟨f3A, ?_⟩
  rw [botTop, e3A _ fun β => .inr (subMembershipBound_9 ackGt_2 (order S o ho).2.2.1 β), contUnitEq S hP valE2 f1 hu]
include point hP valE2 ackGt_2 in
/-- 改写后证明S.mvPEqEval的等式。 -/ private theorem botTopEq_4 (x y : A.psIdl) (f : MatrixCond_2 P (botTop top bot x y w)) :
    S.mvPEqEval (botTop top bot y x w) (cardIffValEq o) P E = S.mvPEqEval (botTop top bot x y w) (cardIffValEq (o ∘ extendTop top bot)) P E := by
  have inv := ackGt_2.involutiveExtendTop_2
  obtain ⟨-, e⟩ := (point S P _ E hP f valE2).sub (extendTop top bot)
    (cardIffValEq (o ∘ extendTop top bot))
    (cardIffValEq o) inv.injective (fun β j => by simp [cardIffValEq, inv β])
    (fun q hq => absurd ⟨extendTop top bot q.1, inv q.1⟩ hq)
  rw [e, botTopEq_2 ackGt_2.injectiveTop_2 ackGt_2.injectiveBot ackGt_2.topNeBot]
include point order hP valE2 ackGt_2 ho in
/-- 改写后证明极化配对的等式。 -/ private theorem matrixEqTop_5 (frame : MatrixCond_2 P w) (x y : A.psIdl) (hd : IsUnit (P.2 (y - x))) :
    cPair (S.mvPEqEval (matrixAux_31 top bot (fun _ => x) w) (cardIffValEq o) P E)
      (S.mvPEqEval (matrixAux_31 top bot (fun _ => y) w) (cardIffValEq o) P E) = valLtOne S (cardIffValEq o) 0 ^ 2 - univFilter_9 top o * S.κ := by
  obtain ⟨f, ex⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame x y hd
  obtain ⟨-, eyA⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame y x
    (by rw [← neg_sub, map_neg]; exact hd.neg)
  rw [ex, eyA, botTopEq_4 point hP valE2 ackGt_2 x y f, ((point S P _ E hP f valE2).metric _ _).2.2.2, extendTopEqTop_2 order S ackGt_2 ho]
include point hP valE2 ackGt_2 in
/-- 逐点验证和的等式。 -/ private theorem botTopEq_3 (x y s : A.psIdl) (hd : IsUnit (P.2 (y - x)))
    (he : IsUnit (P.2 (s - x)))
    (f : MatrixCond_2 P (botTop top bot x y w)) (f' : MatrixCond_2 P (botTop top bot x s w)) :
    S.mvPEqEval (botTop top bot x y w) (cardIffValEq o + cardIffValEq (o ∘ extendTop top bot)) P E =
      S.mvPEqEval (botTop top bot x s w) (cardIffValEq o + cardIffValEq (o ∘ extendTop top bot)) P E := by
  have ht := ackGt_2.injectiveTop_2
  have hb := ackGt_2.injectiveBot
  have disjointSpan := ackGt_2.topNeBot
  have hu := isUnitExtendBot P hb he
  have f2 := isUnitCoeff_2 P f hu
  have sym : ∀ β, (fun j : Fin n => (cardIffValEq o + cardIffValEq (o ∘ extendTop top bot) : σ × Fin n → ℝ≥0) (bot β, j)) =
      fun j : Fin n => (cardIffValEq o + cardIffValEq (o ∘ extendTop top bot) : σ × Fin n → ℝ≥0) (top β, j) := fun β => by
    funext j
    simp only [Pi.add_apply, cardIffValEq, Function.comp_apply, extendTopEqBot ht, extendTopEqTop hb disjointSpan]
    exact add_comm _ _
  obtain ⟨-, e3A⟩ := (point S P _ E hP f2 valE2).mvPDvdEval bot top (fun _ => (y - x) - (s - x))
    ⟨hb, fun β β' e => disjointSpan β' β e.symm⟩
  have key : matrixAux_31 bot top (fun _ => (y - x) - (s - x))
      (submodEqCard (extendBot bot (s - x)) (botTop top bot x y w)) = submodEqCard (extendBot bot (y - x)) (botTop top bot x s w) := by
    refine fEqG_17 (top := top) (bot := bot) (fun β => funext fun l => ?_)
      (fun β => funext fun l => ?_) (fun α h h' => funext fun l => ?_)
    · rw [topEq_33 _ _ _ (fun β' => (disjointSpan β β').symm)]
      simp only [submodEqCard, extendBotEqOne _ (fun β' => (disjointSpan β β').symm), botTopEqTop ht disjointSpan]
    · rw [topEq_36 hb]
      simp only [submodEqCard, extendBotEqD hb, extendBotEqOne _ (fun β' => (disjointSpan β β').symm),
        botTopEqTop ht disjointSpan, botTopEqTop_2 ht hb disjointSpan]
      ring
    · rw [topEq_33 _ _ _ h']
      simp only [submodEqCard, extendBotEqOne _ h', botTopEq _ _ _ h h']
  rw [← contUnitEq S hP valE2 f hu, ← e3A _ fun β => .inr fun l => (congrArg (subMemL · l) (sym β)).le, key, contUnitEq S hP valE2 f' (isUnitExtendBot P hb hd)]
include point order hP valE2 ackGt_2 ho in
/-- 改写后证明极化配对的比较关系。 -/ private theorem distLeMatrix_13 (frame : MatrixCond_2 P w) (k Q : ℕ) (N : Fin k → ℤ)
    (u : Fin k → (A.rkBd P).M.F) (s : A.psIdl) (t : WittVectorSubfieldCarrier P.1) (hQ : IsUnit (Q : WittVectorSubfieldCarrier P.1))
    (htsAux : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : WittVectorSubfieldCarrier P.1))) : ∑ v, valLtOne S (cardIffValEq o) 0 * (valLtOne S (cardIffValEq o) 0 -
        dist (u v) (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValEq o) P E)) - univFilter_9 top o * S.κ ≤
      cPair (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 t))
        (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E) := by
  have hQ' : IsUnit (P.2 (Q : A.psIdl)) := by rwa [map_natCast]
  have hq := isUnitExtendBot P ackGt_2.injectiveBot hQ'
  have ptsImage := isUnitCoeff_2 P frame hq
  have node : ∀ (c : A.psIdl) (t' : WittVectorSubfieldCarrier P.1), P.2 (Q : A.psIdl) * t' = P.2 c → S.ξ P.1 E (matrixAux_83 top bot t'
        (Matrix.of fun α l => P.2 (submodEqCard (extendBot bot (Q : A.psIdl)) w α l)))
        (cardIffValEq o) = S.mvPEqEval (matrixAux_31 top bot (fun _ => c) w) (cardIffValEq o) P E := fun c t' h => by
    rw [matrixEq_499 P ackGt_2.injectiveBot ackGt_2.topNeBot w _ c t' h]
    exact contUnitEq S hP valE2 (topBot_4 point hP valE2 ackGt_2 frame c) hq _
  have elimNode : ∀ v, S.ξ P.1 E (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier P.1)
      (Matrix.of fun α l => P.2 (submodEqCard (extendBot bot (Q : A.psIdl)) w α l))) (cardIffValEq o) =
      S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValEq o) P E := fun v =>
    node _ _ (by rw [map_mul, map_intCast, map_natCast, mul_comm])
  have hs := node s t (by rw [map_natCast]; exact htsAux)
  have h0 : RMA.radius
      (S.ξ P.1 E (Matrix.of fun α l => P.2 (submodEqCard (extendBot bot (Q : A.psIdl)) w α l))
      (cardIffValEq o)) = valLtOne S (cardIffValEq o) 0 := by
    rw [← ((point S P w E hP frame valE2).metric (cardIffValEq o) (cardIffValEq o)).2.1]
    exact congrArg RMA.radius (contUnitEq S hP valE2 frame hq _)
  have facts := (order S o ho).2.2.2.2 top bot ackGt_2
  have law := (S.cont P hP).evalEqMap E _ (cardIffValEq o) top bot k N u t valE2 ptsImage ackGt_2.1 facts.1 hN hu
  beta_reduce at law
  rw [hs, facts.2] at law
  simpa only [elimNode, h0] using law
include point order hP valE2 ackGt_2 ho in
/-- 以 √(2 * (univFilter_9 top o * S.κ)) 为上界。 -/ private theorem distLeTop (frame : MatrixCond_2 P w) (k Q : ℕ) (N : Fin (k + 2) → ℤ)
    (c : Fin (k + 2) → ℝ≥0) (s : A.psIdl) (t : WittVectorSubfieldCarrier P.1) (hQ : IsUnit (Q : WittVectorSubfieldCarrier P.1))
    (htsAux : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : WittVectorSubfieldCarrier P.1))) (c0 : c 0 = 1) (c1 : c 1 = 1) (cardLeM : ∀ v, c v ≤ 1) :
    dist (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1))
        (fun v => c v • S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValEq o) P E)
        (onePointSubfield_2 t))
      ((∑ v, c v) • S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E) ≤ √(2 * (univFilter_9 top o * S.κ)) := by
  have hr : ∀ x : A.psIdl, RMA.radius (S.mvPEqEval (matrixAux_31 top bot (fun _ => x) w) (cardIffValEq o) P E) = valLtOne S (cardIffValEq o) 0 := fun x =>
    ((point S P _ E hP (topBot_4 point hP valE2 ackGt_2 frame x) valE2).metric (cardIffValEq o)
      (cardIffValEq o)).2.1
  have hc := distLeMatrix_13 point order hP valE2 ackGt_2 ho frame (k + 2) Q N
    (fun v => c v • S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValEq o) P E) s t hQ htsAux
    hN hu
  simp only [distEqMul_4 (cardLeM _), hr] at hc
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, c0, c1]
    ring
  have hMinEqCard : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  have hPolyMembership : (((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2) *
      RMA.radius (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E) ^ 2 - univFilter_9 top o * S.κ ≤
      cPair (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1))
        (fun v => c v • S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValEq o) P E)
        (onePointSubfield_2 t)) (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E) := by
    have e : ∑ v, valLtOne S (cardIffValEq o) 0 * (valLtOne S (cardIffValEq o) 0 - (1 - (c v : ℝ)) * valLtOne S (cardIffValEq o) 0) =
        (∑ v, (c v : ℝ)) * valLtOne S (cardIffValEq o) 0 ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, hMinEqCard] at hc
    rw [hr]
    exact hc
  have hNeA : (N 1 : ZMod P.1) ≠ (N 0 : ZMod P.1) := fun e => by
    have := congrArg Fin.val (hN e)
    simp at this
  have hmapAux : ∀ v, P.2 ((N v : A.psIdl) * Q) = (Q : WittVectorSubfieldCarrier P.1) * (N v : WittVectorSubfieldCarrier P.1) := fun v => by
    rw [map_mul, map_intCast, map_natCast, mul_comm]
  have hxy : IsUnit (P.2 ((N 1 : A.psIdl) * Q - (N 0 : A.psIdl) * Q)) := by
    rw [map_sub, hmapAux, hmapAux, ← mul_sub]
    exact hQ.mul (isUnitAux_20 hNeA)
  have hyx : IsUnit (P.2 ((N 0 : A.psIdl) * Q - (N 1 : A.psIdl) * Q)) := by
    rw [← neg_sub, map_neg]
    exact hxy.neg
  have hxs : IsUnit (P.2 (s - (N 0 : A.psIdl) * Q)) := by
    rw [map_sub, hmapAux, ← htsAux, ← mul_sub]
    exact hQ.mul (hu 0)
  have hsx : IsUnit (P.2 ((N 0 : A.psIdl) * Q - s)) := by
    rw [← neg_sub, map_neg]
    exact hxs.neg
  have hspecHineq := distLeSucc (A.rkBd P) k N
    (fun v => c v • S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValEq o) P E) t hN
  simp only [c0, c1, one_smul, val3, hr] at hspecHineq
  rw [← Finset.sum_mul] at hspecHineq
  obtain ⟨fxy, hSubNeSubNeZero_7⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame _ _ hxy
  obtain ⟨-, hSubNeSubNeZero_8⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame _ _ hyx
  obtain ⟨lieSubalgebra, -⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame _ _ hxs
  obtain ⟨-, hPointOrder⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame _ _ hsx
  have hV : (APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValEq o) P E)
      (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValEq o) P E)) = S.mvPEqEval (botTop top bot ((N 0 : A.psIdl) * Q) s w)
        (cardIffValEq o + cardIffValEq (o ∘ extendTop top bot)) P E := by
    rw [← botTopEq_3 point hP valE2 ackGt_2 _ _ s hxy hxs fxy lieSubalgebra, hSubNeSubNeZero_7, hSubNeSubNeZero_8, botTopEq_4 point hP valE2 ackGt_2 _ _ fxy]
    exact ((S.cont P hP).matNeZero.add E _ _ _ valE2 fxy).symm
  have hzs : S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E =
      S.mvPEqEval (botTop top bot ((N 0 : A.psIdl) * Q) s w) (cardIffValEq (o ∘ extendTop top bot)) P E := by
    rw [hPointOrder, botTopEq_4 point hP valE2 ackGt_2 _ _ lieSubalgebra]
  have chartAtEq := (point S P _ E hP lieSubalgebra valE2).metric
  have coe : (fun q => ((cardIffValEq o + cardIffValEq (o ∘ extendTop top bot) : σ × Fin n → ℝ≥0) q : ℝ)) =
      fun q => (cardIffValEq o q : ℝ) + (cardIffValEq (o ∘ extendTop top bot) q : ℝ) := by
    funext q
    simp
  have hzV : cPair (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E)
      (APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValEq o) P E)
        (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValEq o) P E)) =
      2 * RMA.radius (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E) ^ 2 - univFilter_9 top o * S.κ := by
    rw [hr, hV, hzs, (chartAtEq _ _).2.2.2, coe, addEq_547, extendTopEqTop_3 order S ackGt_2 ho, extendTopEqPow order S ackGt_2 ho]
    ring
  have hVV : cPair (APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValEq o) P E)
        (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValEq o) P E))
      (APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValEq o) P E)
        (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValEq o) P E)) +
      4 * RMA.radius (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E) ^ 2 -
      4 * cPair (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E)
        (APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValEq o) P E)
          (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValEq o) P E)) = 2 * (univFilter_9 top o * S.κ) := by
    rw [hzV, hr, hV, (chartAtEq _ _).2.2.2, coe, addEq_547, addEq_589, addEq_589,
      extendTopEqTop_3 order S ackGt_2 ho, extendTopEqPow order S ackGt_2 ho, extendTopEqTop_2 order S ackGt_2 ho, powEq_398 order S ho]
    ring
  have hdist : dist (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1))
        (fun v => c v • S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValEq o) P E)
        (onePointSubfield_2 t))
      (APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValEq o) P E)
        (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValEq o) P E)) ≤ ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) *
        RMA.radius (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E) := by
    rw [hr, NNReal.coe_sum]
    exact hspecHineq
  rw [hsum]
  exact distLeMul_47 hPolyMembership hdist hzV hVV
end Pair
/-- 改写后证明条件 TypCondCond_8。 -/ theorem pointOrder : TypCondCond_8 := by
  intro point order A n S P 𝒜 σ B _ _ _ _ _ w E top bot o hP frame valE2 ackGt_2 ho
  refine ⟨fun s hs => ?_, fun k Q N u s t hQ htsAux hN hu => ?_, fun k Q N c s t hQ htsAux hN hu c0 c1 cardLeM => ?_⟩
  · exact matrixEqTop_5 point order hP valE2 ackGt_2 ho frame s 0
      (by rw [zero_sub, map_neg]; exact hs.neg)
  · exact distLeMatrix_13 point order hP valE2 ackGt_2 ho frame k Q N u s t hQ htsAux hN hu
  · exact distLeTop point order hP valE2 ackGt_2 ho frame k Q N c s t hQ htsAux hN hu c0 c1 cardLeM
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M27061
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA CAT0
open Arithmetic.AllDegreesForm.GaussianGeometryMethod.ElimLogCond NumberField modularCard
namespace TopBotCond_2
section Pair
variable {A : SmMask} {P : A.PrA} {K : ℕ} {N : Fin (K + 2) → ℤ} {t : WittVectorSubfieldCarrier P.1} {u y z : Fin (K + 2) → (A.rkBd P).M.F}
  {x z' : (A.rkBd P).M.F} {e : ℝ} (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (ncardCard v • y v) ≤ 2)
  (hx : dist x (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 t)) ≤ 1)
include hd hu hx
/-- 以 (2 + K / 2) * e + (1 + 2 * (K + 2) + b) 为上界。 -/ theorem distLeAdd_22 {b : ℝ} (inj : Function.Injective fun v => (N v : ZMod P.1))
    (exact : dist (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => ncardCard v • z v) (onePointSubfield_2 t))
      ((∑ v : Fin (K + 2), ncardCard v) • z') ≤ b) : dist x ((∑ v : Fin (K + 2), ncardCard v) • z') ≤ (2 + K / 2) * e + (1 + 2 * (K + 2) + b) := by
  have evalBd := (distBd22 P.1 (N := fun v => oneCl (N v : ZMod P.1)) (PrimesMass.injGtMod.comp inj) u
    (fun v => ncardCard v • z v) (onePointSubfield_2 t)).1
  have sum : ∑ v, dist (u v) (ncardCard v • z v) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (ncardCard v : ℝ) * e + 2) fun v _ => ?_).trans_eq ?_
    · have triA := dist_triangle (u v) (ncardCard v • y v) (ncardCard v • z v)
      rw [RMA.distE] at triA
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (ncardCard v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, minEqQ]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (evalBd.trans sum)) exact).trans_eq (by ring))
/-- 以 radius x.negShift * r 为上界。 -/
theorem powLeMul_20 (mulReal : MetricSpaceDistCond) {r ρ μ : ℝ} (tendstoGtAtTop : 0 < r) (he : 2 * e ≤ r) (hy : ∀ v, radius (y v) = ρ)
    (hz : ∀ v, radius (z v) = r) (hr : radius z' = r) (mean : z'.mom1 = 0)
    (evalEqMap : ∑ v, r * (r - dist (u v) (z v)) - μ ≤ cPair (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 t)) z') :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - μ ≤ radius x.negShift * r := by
  have hm : APF.totalRank ((A.rkBd P).M.Sub Unit) = 1 := (A.rkBd P).mass
  have oneInf := powLeDist_5 mulReal tendstoGtAtTop he hz hy hd hu
  have opTgt := matLeDist z' (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 t)) x
  have cs := (abs_le.1 (matLeMul x.negShift z'.negShift)).2
  have c₂ := mul_le_mul_of_nonneg_left ((L2F.rBd2 hm _).trans_eq hr) (valNN x.negShift)
  rw [L2F.matE23 hm, mean, mul_zero, sub_zero, matE] at cs
  rw [hr, dist_comm, matE] at opTgt
  linarith [mul_le_mul_of_nonneg_left hx tendstoGtAtTop.le]
end Pair
variable {A : SmMask}
/-- 求出 A.reduceFil P y.negShift 的等价表达式。 -/ theorem res6 (P : A.PrA) (y : A.M.F) : A.reduceFil P y.negShift = (A.reduceFil P y).negShift := by
  rw [L2F.negShift, L2F.negShift, SmMask.resE2, SmMask.res9]
/-- 给出 cPair y.negShift y'.negShift 的上界。 -/ theorem matrixBound_66 (P : A.PrA) {y y' : A.M.F} {z z' : (A.rkBd P).M.F} {e : ℝ} (h : dist (A.reduceFil P y) z ≤ e)
    (h' : dist (A.reduceFil P y') z' ≤ e) (mean : z.mom1 = 0) : cPair y.negShift y'.negShift ≤ cPair z' z + (radius y.negShift + radius z') * e := by
  have hm : APF.totalRank ((A.rkBd P).M.Sub Unit) = 1 := (A.rkBd P).mass
  have red := SmMask.matBd4 P y.negShift y'.negShift
  have a := matLeDist (A.reduceFil P y.negShift) (A.reduceFil P y'.negShift) z'.negShift
  have b := matLeDist z'.negShift (A.reduceFil P y.negShift) z.negShift
  rw [SmMask.res3, matE _ z'.negShift] at a
  rw [L2F.matE23 hm z' z, mean, mul_zero, sub_zero] at b
  have a' := mul_le_mul_of_nonneg_left ((L2F.distBd2 hm _ _).trans h') (valNN y.negShift)
  have b' := mul_le_mul (L2F.rBd2 hm z') ((L2F.distBd2 hm _ _).trans h) dist_nonneg (valNN z')
  rw [← res6] at a' b'
  linarith
/-- 选取 y' 使 A.FamInter ρ (ncardCard v * A.D y) y'。 -/
theorem isIrreducibleGt {y : A.M.F} {ρ : ℕ} (fin : A.IsFinGenerated y) (lab : BinFm.IntStep y ρ) (hρ : 4 ≤ ρ) {K : ℕ} (v : Fin (K + 2)) :
    ∃ y', A.FamInter ρ (ncardCard v * A.D y) y' ∧ dist y' (ncardCard v • y) ≤ 2 := by
  unfold ncardCard
  split_ifs
  · exact ⟨y, ⟨fin, lab, by simp⟩, by simp⟩
  · obtain ⟨y', f, l, d, opTgt⟩ := A.suppLeDist fin lab.exComputableCase 2⁻¹
    refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := ρ) (by omega)))), d⟩, opTgt⟩
    have : (4 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
/-- 选取 m 使 0 < m。 -/ theorem powPos_2 {q a b : ℝ} (hq : 1 < q) (hab : a ≤ b) (hb : 1 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ 2 * a ≤ q ^ m ∧ q ^ m ≤ 2 * (q * b) := by
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ 2 * b by linarith) hq
  refine ⟨m + 1, m.succ_pos, by linarith, ?_⟩
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right lo (zero_le_one.trans hq.le)]
/-- 利用外延性证明模整数环的等式。 -/ theorem injectiveGtZMod_2 {k p : ℕ} (h : k < p) : Function.Injective fun v : Fin k => ((-(((v : ℕ) : ℤ) + 1) : ℤ) : ZMod p) :=
  fun v v' e => by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have h₁ := v.2
  have h₂ := v'.2
  have := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)
/-- 用多项式估计证明 s ≠ N * Q。 -/ theorem castAux_17 {s : A.psIdl} {Q : ℕ} {N : ℤ} (hQ : 0 < Q) (hN : N ≠ 0) (h : 2 * house (s : A.F) ≤ Q) : s ≠ N * Q := by
  rintro rfl
  have e : (((N : A.psIdl) * (Q : A.psIdl) : A.psIdl) : A.F) = ((N * Q : ℤ) : A.F) := by push_cast; rfl
  rw [e, house_intCast] at h
  have h' : 2 * |N * Q| ≤ Q := by exact_mod_cast h
  rw [abs_mul, Nat.abs_cast] at h'
  nlinarith [Int.one_le_abs hN]
end TopBotCond_2
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M11019
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA CAT0
open Arithmetic.AllDegreesForm.GaussianGeometryMethod.ElimLogCond NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId SmLiftH)
namespace TopBotCond_2
/-- 分情况证明 univFilter_9 top o ≤ ∑ α, o α。 -/ theorem topLeSum_2 {σ B : Type} [Fintype σ] [Fintype B] {top : B → σ} (inj : Function.Injective top) (o : σ → ℕ) :
    univFilter_9 top o ≤ ∑ α, o α := by
  classical
  rw [univFilter_9, Finset.card_filter]
  refine (Finset.sum_le_sum (g := fun β => o (top β)) fun β _ => by split_ifs <;> omega).trans ?_
  rw [← Finset.sum_image (s := Finset.univ) (g := top) (f := o) fun _ _ _ _ h => inj h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
/-- 逐步推得与维特向量有关的存在性结论。 -/
theorem isUnitEq_3 (algMapGt : NumFieldCond_3) (house : NumFieldExpCond_2) {A : SmMask} {n : ℕ} {L : LiftData A n} (hN : L.FieldEqSubmatrixCond) {K k : ℕ}
    (un : NumHt L K k) {N : Fin (K + 2) → ℤ} {u : Fin (K + 2) → A.M.F} (C : A.MvPBall (K + 2) L.ρ (K + 2) N u) {s : A.psIdl}
    {q m : ℕ} (hq : 0 < q) (evalDerivative_2 : Real.log q ≤ L.x) (hu : ∑ v, A.D (u v) ≤ k * L.top) (hs : varLocalHeight s ≤ 2 * L.J)
    (ne : ∀ v, s ≠ N v * (q ^ m : ℕ)) (le : ∀ v, |((N v * (q ^ m : ℕ) : ℤ) : ℝ)| ≤ Real.exp (2 * L.J)) :
    L.S.EvalGtNcard L.μ₁ fun P => ∃ t : WittVectorSubfieldCarrier P.1, IsUnit ((q ^ m : ℕ) : WittVectorSubfieldCarrier P.1) ∧ (q ^ m : ℕ) * t = P.2 s ∧
      (∀ v, IsUnit (t - (N v : WittVectorSubfieldCarrier P.1))) ∧ dist (A.reduceFil P (arFm2 C s (q ^ m)))
        (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (u v)) (onePointSubfield_2 t)) ≤ 1 := by
  have M := algMapGt L.S
  have LamAlgebraicNumbersCondition := un.range.2.2.2.1.trans un.range.2.2.2.2
  obtain ⟨f, g, below, sum, red⟩ := hN.elimA3.1.red C
  have int := (house (0 : A.psIdl) 0).2.2.2.2.2.2.1
  have units := M.all Finset.univ _ (fun (v : Fin (K + 2)) P => IsUnit (P.2 (s - N v * (q ^ m : ℕ)))) fun v _ =>
    M.unit _ (5 * L.J) (sub_ne_zero.2 (ne v)) ((house _ 0).2.1.trans (by
      have a := (house s (-((N v : A.psIdl) * (q ^ m : ℕ)))).2.2.2.1
      have b := int _ _ (by linarith) (le v)
      rw [Int.cast_mul, Int.cast_natCast] at b
      rw [(house _ 0).2.2.2.2.1, ← sub_eq_add_neg] at a
      linarith))
  have prime := M.unit (q : A.psIdl) L.J (by exact_mod_cast hq.ne') ((house _ 0).2.1.trans (by
    have := int q L.J (by linarith) (by
      simpa using (Real.log_le_iff_le_exp (by exact_mod_cast hq)).1 (evalDerivative_2.trans un.range.2.2.2.2))
    rwa [Int.cast_natCast] at this))
  refine M.mono (M.and (M.hMulGt below ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (mul_le_mul_of_nonneg_left
    ((add_le_add hu le_rfl).trans un.height.2.2.2.2.2.1) (by positivity))⟩ L.S.hValuePos_2) (M.and units prime))
    (by rw [Finset.card_fin]; exact un.lamBinEntropy_2.1) fun P hP ⟨small, nodes, hq'⟩ => ?_
  rw [map_natCast] at hq'
  have unit : IsUnit ((q ^ m : ℕ) : WittVectorSubfieldCarrier P.1) := by rw [Nat.cast_pow]; exact hq'.pow m
  obtain ⟨t, ht⟩ := unit.dvd (a := P.2 s)
  have off : ∀ v, IsUnit (t - (N v : WittVectorSubfieldCarrier P.1)) := fun v => by
    have := nodes v (Finset.mem_univ v)
    rw [map_sub, map_mul, map_intCast, map_natCast, ht, mul_comm (N v : WittVectorSubfieldCarrier P.1), ← mul_sub] at this
    exact isUnit_of_mul_isUnit_right this
  refine ⟨t, unit, ht.symm, off, (pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero).1 ((red P s _ t ?_ unit ht.symm off).trans
    ((mul_le_mul_of_nonneg_left small (by positivity)).trans un.placeForm.2.1))⟩
  exact ((Nat.mul_le_mul_left 2 un.weight.2.2.1).trans_lt hN.low.2.2.2).trans_le (L.S.hP P hP).1
end TopBotCond_2
open TopBotCond_2
set_option maxHeartbeats 600000 in
/-- 分情况证明条件 TypCondCond_5。 -/ theorem housePoint_2 : TypCondCond_5 := by
  intro algMapGt house point move boxFrame metric gram mulReal finish order finsuppEqAdd full aux liouvilleAux_31 A n L hN 𝒜 σ _ _ _ _ B _ z w o top
    bot s Y D c logBd ackGt_2 atTopAlgebraMap hs hY off lift Z hElimGt
  obtain ⟨y, ⟨fin, lab, hD⟩, rep⟩ := lift Z hElimGt
  obtain ⟨K, k, un⟩ : ∃ K k, NumHt L K k := ⟨_, _, addLtCard hN⟩
  have M := algMapGt L.S
  obtain ⟨sq, weights, levels, -⟩ := order L.S o logBd.order
  obtain ⟨h0, hBelowErrs, hT, below, errs, -, TrdegOverCondition, SiegelSetBounds⟩ := un.height
  obtain ⟨-, hPowEq_41, hObj, space⟩ := un.lamBinEntropy_2
  obtain ⟨coeffIffRange, reindexElimGt, computableGt_16, x1, hLeTransEq_7⟩ := un.range
  have sep : SmLiftH top bot := ⟨fun β β' h => Sum.inl_injective (ackGt_2.1 (a₁ := .inl β) (a₂ := .inl β') h),
    fun β β' h => Sum.inl_ne_inr (ackGt_2.1 (a₁ := .inl β) (a₂ := .inr β') h)⟩
  have cUA : (c : ℝ) + 10 ≤ L.U := by exact_mod_cast logBd.logLeRk
  have sqrtAux : ∑ α, o α ≤ L.U := le_of_add_le_left logBd.sum
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left logBd.card
  have hAlgebraMapNeZero_2 := hN.arithmeticOrder.1
  have hMulLeftCancel := un.placeForm.1
  have valueNeZero_2 : 0 ≤ L.μ₁ := by linarith
  have hAddEqAddMul : c * L.ε + 10 * L.ε ≤ L.U * L.ε := (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right cUA (by linarith))
  have twoAux : c * L.μ₁ + 10 * L.μ₁ ≤ L.U * L.μ₁ := (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right cUA valueNeZero_2)
  have evalEqZero_3 : ∀ p, L.π ≤ p → L.S.FamA Z p := fun p hp P hP => ((boxFrame Z _ L.x hElimGt).1 L.S logBd.facBd P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.arithmeticOrder).trans hp)⟩
  have frames : ∀ P ∈ L.S.W, MatrixCond_2 P w → ∀ t, MatrixCond_2 P (matrixAux_31 top bot (fun _ => t) w) := fun P hP f t =>
    let ⟨E, hE⟩ := evalEqZero_3 _ le_rfl P hP
    ((point L.S P w E hP f hE.1).mvPDvdEval top bot _ sep).1
  rcases Nat.eq_zero_or_pos (∑ α, o α) with zero | pos
  · have none : ∀ α, o α = 0 := fun α => Finset.sum_eq_zero_iff.1 zero α (Finset.mem_univ α)
    refine ⟨y, ⟨fin, lab, hD.trans (by push_cast; linarith)⟩, M.mono rep (by push_cast; linarith) fun P hP h =>
      ⟨frames P hP h.1 s, fun E hE => ?_⟩⟩
    rw [((point L.S P w E hP h.1 hE.1).mvPDvdEval top bot _ sep).2 _ fun β => .inr fun l => by rw [levels, levels, none, none]]
    exact (h.2 E hE).trans (by push_cast; linarith)
  have mvPA := L.S.hValueNonneg_3
  have hSumEqCastLe : ((∑ α, o α : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 sqrtAux
  have hTopEq_18 : univFilter_9 top o * L.S.κ ≤ valLtOne L.S (cardIffValEq o) 0 ^ 2 := sq ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.2 (topLeSum_2 sep.1 o)) mvPA
  have submodAux_160 : valLtOne L.S (cardIffValEq o) 0 ^ 2 ≤ L.U * L.S.κ := sq ▸ mul_le_mul_of_nonneg_right hSumEqCastLe mvPA
  obtain ⟨small, hSmallNorm, hkjA, multiplicityLeMul⟩ := un.norm (valLtOne L.S (cardIffValEq o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left mvPA (by exact_mod_cast pos)) submodAux_160
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have tendstoGtAtTop : 0 < valLtOne L.S (cardIffValEq o) 0 := by linarith
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have algMap6 := un.weight.1
  have hNcardCardEqNNReal : ∑ v : Fin (K + 2), ncardCard v = (k : ℝ≥0) := NNReal.eq (by rw [NNReal.coe_sum, minEqQ, NNReal.coe_natCast, algMap6])
  have obj : A.FamInter L.ρ L.top y := ⟨fin, lab, hD.trans (below D c logBd.ht (by linarith))⟩
  have pSL := h0.trans hT
  have traceEqMul_2 : (L.U : ℝ) ^ 32 * L.top ≤ k * ((L.U : ℝ) ^ 32 * L.top) := le_mul_of_one_le_left (by linarith) (by linarith)
  have low : ∀ {R : ℕ} {X : ℝ} {x : A.M.F}, A.FamInter (R * L.ρ) X x → R ≤ K + 2 → X ≤ k * ((L.U : ℝ) ^ 32 * L.top) → L.S.SmH x :=
    fun h hR hX => ⟨h.1, h.2.1.mono ((Nat.mul_le_mul_right _ hR).trans coeffIffRange), h.2.2.trans (hX.trans TrdegOverCondition)⟩
  have statement_eq_proof_type : saMvP (submodAux_21 1 (eNNRealId id Z)) Z L.π :=
    le_trans (show eventProb (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [ResGeo.eventProb]) hAlgebraMapNeZero_2.le
  have shiftGt_2 : TopBotCond id (matrixAux_31 top bot (fun _ => s) w) (matrixAux_31 top bot (fun _ => s) w) :=
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, nullH⟩ := atTopAlgebraMap Z hElimGt
  have label : ∀ P ∈ L.S.W, L.S.MatrixCondZModCond P Z w (cardIffValEq o) y (c * L.ε) (100 * L.π) → ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y →
      L.S.MatrixCondZModCond P Z (matrixAux_31 top bot (fun _ => N) w) (cardIffValEq o) (g N • y) (c * L.ε) (95 * L.π) := fun P hP h N hN' => by
    obtain ⟨φ, o₁, o₂⟩ := nullH N hN'
    have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g N) _ hElimGt.1 o₁ o₂
    exact ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
  have s0 : 0 ≤ varLocalHeight s := (house s 0).1.trans (house s 0).2.1
  have node : ∀ {v j : ℕ}, v < j → |((-((v : ℤ) + 1) : ℤ) : ℝ)| ≤ j := fun {v j} h => by
    rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
    exact_mod_cast h
  have hMap_79 : ((L.U ^ 13 : ℕ) : ℝ) ≤ Real.exp L.x := by exact_mod_cast computableGt_16
  obtain ⟨C₀, hC₀⟩ := full L hN Z w o top bot y (fun v => g (-((v : ℕ) + 1))) c _ logBd.order sqrtAux ackGt_2 obj
    (M.mono rep le_rfl fun P hP h => ⟨h.1, fun v => label P hP h _
      ((node v.2).trans (hMap_79.trans (Real.exp_le_exp.2 (by linarith))))⟩)
  obtain ⟨hInlDepOff, inlDep⟩ := hC₀ s (by linarith) fun v hvAux => off _ (by exact_mod_cast node hvAux)
  obtain ⟨y', obj', coeffEqAeval⟩ := finish L hN Z Z id _ _ (cardIffValEq o) (C₀.rHBd s) 1 ((L.U ^ 13 : ℕ) : ℝ≥0) ((L.U : ℝ) ^ 32 * L.top)
    (c * L.ε + L.ε / 2) _ (Nat.cast_pos.2 (lt_of_lt_of_le (by omega) un.weight.2.2.1)) hInlDepOff.1
    (hInlDepOff.2.2.trans_eq (by push_cast; ring)) (M.mono inlDep le_rfl fun P hP h =>
      ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; ring)⟩) (evalEqZero_3 _ le_rfl) hElimGt.1 statement_eq_proof_type
    shiftGt_2 card (weights.trans hSumEqCastLe)
  have hLow4 : L.S.SmH y := low (R := 1) (by rwa [one_mul]) (by omega) (by linarith)
  have hLow5 : L.S.SmH y' := low (R := 1) (by rwa [one_mul]) (by omega) traceEqMul_2
  have ny := abs_le.1 (metric L.S Z _ _ _ y y _ _ _ _ _ (evalEqZero_3 _ (by linarith)) hLow4 hLow4 rep rep (by linarith)).2.2.1
  have hMetricEq_4 := abs_le.1 (metric L.S Z _ _ _ y' y' _ _ _ _ _ (evalEqZero_3 _ (by linarith)) hLow5 hLow5 coeffEqAeval coeffEqAeval (by linarith)).2.2.1
  have sne : s ≠ 0 := by simpa using off 0 (by positivity)
  obtain ⟨q, hTwistAux, qx, isRelBind, twist⟩ := aux L hN Z z w o top bot y y' g (fun v : Fin (K + 2) => -((v : ℕ) + 1)) s Y c hElimGt
    ⟨logBd.card, logBd.facBd, logBd.order, logBd.sum, le_trans (by simp) logBd.ht, le_of_add_le_right logBd.logLeRk⟩
    (le_of_add_le_left logBd.logLeRk) ackGt_2 obj rep nullH hY (by simpa using un.weight.2.2.1) (fun v =>
      ⟨neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v) (le_trans v.2 un.weight.2.2.1)), by
        refine (mul_le_mul ((node (v.2.trans_le un.weight.2.2.1)).trans hMap_79) computableGt_16 (by positivity) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith⟩) obj' (by linarith [hMetricEq_4.2]) sne (by linarith)
  have q1A : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  obtain ⟨m, m0, lo, hi⟩ := powPos_2 (a := NumberField.house (s : A.F)) q1A ((le_max_right 1 _).trans_eq
    (Real.exp_log (one_pos.trans_le (le_max_left _ _))).symm) (Real.one_le_exp s0)
  have completionGt : ((K + 2 : ℕ) : ℝ) * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y := by
    have a := mul_le_mul reindexElimGt (mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp (by linarith)).1 qx)
      (Real.exp_pos (varLocalHeight s)).le) (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add, ← Real.exp_add] at a
    refine le_trans ((mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq ?_) (a.trans (Real.exp_le_exp.2 (by linarith)))
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_comm _ _))
  have mulEqCard : ∀ v : Fin (K + 2), |((-(((v : ℕ) : ℤ) + 1) : ℤ) : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y := fun v =>
    (mul_le_mul_of_nonneg_right (node v.2) (by positivity)).trans completionGt
  have mvP5 : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by push_cast; linarith)).trans completionGt).trans (Real.exp_le_exp.2 hY)
  have hLogEqMulNonneg_9 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨algebraMapPrimrecSucc, opTgt⟩ := twist m m0
  obtain ⟨N, aevalAux_81⟩ : ∃ N : Fin (K + 2) → ℤ, N = fun v : Fin (K + 2) => -(((v : ℕ) : ℤ) + 1) := ⟨_, rfl⟩
  have inlInr_2 : ∀ v, N v ≠ 0 := fun v => by rw [aevalAux_81]; simp only; omega
  have MvPolyAlgNumbers_2 : ∀ v, |((N v * ((q : ℕ) ^ m : ℕ) : ℤ) : ℝ)| ≤ Real.exp Y := fun v => by
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast, Nat.cast_pow, aevalAux_81]
    exact mulEqCard v
  choose p iteratedPreimage close using isIrreducibleGt fin lab un.weight.2.2.2 (K := K)
  obtain ⟨G, hG⟩ : ∃ G : Fin (K + 2) → sgEquiv, G = fun v => g (N v * ((q : ℕ) ^ m : ℕ)) := ⟨_, rfl⟩
  obtain ⟨C⟩ := L.S.bGt.evalEqMap.cardAux_4 (K + 2) L.ρ (K + 2) N (fun v => G v • p v)
    (fun v v' h => Fin.ext (by rw [aevalAux_81] at h; simp only at h; omega)) (fun v => by rw [aevalAux_81]; exact_mod_cast node v.2) (by omega)
    fun v => ⟨(iteratedPreimage v).1.valStrictBd _, TransIsLtOne.mapTopBot (iteratedPreimage v).2.1 _⟩
  have hSumEqBy : ∑ v, A.D (G v • p v) ≤ k * A.D y := by
    refine (Finset.sum_le_sum fun v _ => (A.actAbsEq (G v) (iteratedPreimage v).1).trans_le (iteratedPreimage v).2.2).trans_eq ?_
    rw [← Finset.sum_mul, minEqQ, algMap6]
  have ne : ∀ v, s ≠ N v * ((q : ℕ) ^ m : ℕ) := fun v => castAux_17 (pow_pos q.2.pos m) (inlInr_2 v) (by exact_mod_cast lo)
  have primeWittVector := mul_le_mul_of_nonneg_left obj.2.2 (Nat.cast_nonneg (α := ℝ) k)
  have good := M.and rep (isUnitEq_3 algMapGt house hN un C q.2.pos qx (hSumEqBy.trans primeWittVector) (by linarith) ne fun v =>
    (MvPolyAlgNumbers_2 v).trans (Real.exp_le_exp.2 hY))
  obtain ⟨hElimFin, hElimFin_2⟩ := hN.elimA3.1.fin C s _ ne (pow_pos q.2.pos m)
  have close' : ∀ v, dist (G v • p v) (ncardCard v • G v • y) ≤ 2 := fun v => by
    rw [show (ncardCard v • G v • y : A.M.F) = G v • ncardCard v • y from (A.toGsGeo.sgAbsEq _ _ _).symm, dist_smul]
    exact close v
  have oneInf : ∀ P ∈ L.S.W, L.S.MatrixCondZModCond P Z w (cardIffValEq o) y (c * L.ε) (100 * L.π) → ∀ E, ZMod2 ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (Function.Injective fun v => (N v : ZMod P.1)) ∧ (∀ v, dist (A.reduceFil P (G v • y))
        (L.S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * ((q : ℕ) ^ m : ℕ)) w) (cardIffValEq o) P E) ≤ c * L.ε) ∧
      ∀ v, dist (A.reduceFil P (G v • p v)) (ncardCard v • A.reduceFil P (G v • y)) ≤ 2 := fun P hP h E hE => by
    refine ⟨aevalAux_81 ▸ injectiveGtZMod_2 ?_, fun v => ?_, fun v => ?_⟩
    · have := hN.low.2.2.2.trans_le (L.S.hP P hP).1
      have := un.weight.2.2.1
      omega
    · have := (label P hP h _ (MvPolyAlgNumbers_2 v)).2 E ⟨hE.1, hE.2.trans (by linarith)⟩
      rw [Int.cast_mul, Int.cast_natCast] at this
      rw [hG]
      exact this
    · rw [← SmMask.resE]
      exact ((SmMask.distBd3 P).dist_le_mul _ _).trans (by rw [NNReal.coe_one, one_mul]; exact close' v)
  have hTopGtPow : L.S.SmBd Z (matrixAux_31 top bot (fun _ => s) w) ((k : ℝ≥0) • cardIffValEq o) (arFm2 C s ((q : ℕ) ^ m))
      ((k : ℝ≥0) * (c * L.ε + L.ε / 2)) (90 * L.π) (c * L.μ₁ + L.μ₁) :=
    M.mono good le_rfl fun P hP ⟨h, t, unit, ht, nodes, hx⟩ => ⟨frames P hP h.1 s, fun E hE => by
      obtain ⟨inj, l₁, l₂⟩ := oneInf P hP h E hE
      have := distLeAdd_22 l₁ l₂ hx inj (((finsuppEqAdd L.S P w E top bot o hP h.1 hE.1 ackGt_2 logBd.order).fibre K _ N ncardCard s t
        unit ht inj nodes (if_pos (by simp)) (if_pos (by simp)) fun v => by unfold ncardCard; split_ifs <;> norm_num).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hTopEq_18.trans submodAux_160) zero_le_two)))
      rw [hNcardCardEqNNReal, ← algMap6] at this
      rw [SubRead.mvPEqEval, (L.S.cont P hP).matNeZero.smul E _ k _ hE.1 (frames P hP h.1 s), NNReal.coe_natCast]
      exact this.trans (by linarith [un.placeForm.2.2])⟩
  obtain ⟨P, hP, ⟨⟨h, t, unit, ht, nodes, hx⟩, h'⟩, us⟩ := M.cardAux_4 (M.and (M.and good coeffEqAeval)
    (M.unit s (2 * L.J) sne ((house s 0).2.1.trans (by linarith)))) (by linarith)
  obtain ⟨E, hE⟩ := evalEqZero_3 (90 * L.π) (by linarith) P hP
  have hEImpl : ZMod2 ((P.1 : ℕ) ^ n) Z E (100 * L.π) := ⟨hE.1, hE.2.trans (by linarith)⟩
  obtain ⟨inj, l₁, l₂⟩ := oneInf P hP h E hE
  have bGt := finsuppEqAdd L.S P w E top bot o hP h.1 hE.1 ackGt_2 logBd.order
  have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (cardIffValEq o) (cardIffValEq o)).2
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have exMatFull : ∀ (a : sgEquiv) (x : A.M.F), radius (a • x) = radius x := fun a x =>
    (pow_left_inj₀ (valNN _) (valNN _) two_ne_zero).1 (by rw [← matEqPow, ← matEqPow]; exact A.toGsGeo.mat34 a x x)
  have lower := powLeMul_20 (fun v => (l₁ v).trans (show _ ≤ L.U * L.ε by linarith)) l₂ hx mulReal tendstoGtAtTop small
    (fun v => (SmMask.res3 P _).trans (exMatFull _ y)) (fun v => (hr _).1) (hr s).1 (hr s).2.1
    (bGt.evalEqMap _ _ N _ s t unit ht inj nodes)
  rw [← res6, SmMask.res3] at lower
  have upper : radius (arFm2 C s ((q : ℕ) ^ m)).negShift ≤ k * (valLtOne L.S (cardIffValEq o) 0 + L.U * L.ε) := by
    have d := distLeAdd_22 l₁ l₂ hx inj ((bGt.fibre K _ N ncardCard s t unit ht inj nodes (if_pos (by simp))
      (if_pos (by simp)) fun v => by unfold ncardCard; split_ifs <;> norm_num).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hTopEq_18.trans submodAux_160) zero_le_two)))
    have triA : radius (A.reduceFil P (arFm2 C s ((q : ℕ) ^ m))) ≤ _ + RMA.radius ((∑ v : Fin (K + 2), ncardCard v) •
      L.S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValEq o) P E) := dist_triangle _ _ 0
    rw [SmMask.res3, val3, (hr s).1] at triA
    rw [hNcardCardEqNNReal, ← algMap6] at d
    rw [hNcardCardEqNNReal, NNReal.coe_natCast] at triA
    linarith [L2F.rBd2 hm (arFm2 C s ((q : ℕ) ^ m)), un.placeForm.2.2,
      mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 ≤ L.U * L.ε by linarith) (Nat.cast_nonneg (α := ℝ) k)]
  have sumBound_17 : ∑ v, radius (G v • p v).negShift ≤ (2 + K / 2) * radius y + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (ncardCard v : ℝ) * radius y + 2) fun v _ => ?_).trans_eq ?_
    · have triA : radius (p v) ≤ _ + RMA.radius (ncardCard v • y) := dist_triangle (p v) (ncardCard v • y) 0
      rw [val3] at triA
      linarith [L2F.rBd2 hm (G v • p v), exMatFull (G v) (p v), close v]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, minEqQ]
      simp
      ring
  have prod := matrixBound_66 P (e := L.U * L.ε) ((h.2 E hEImpl).trans (by linarith)) ((h'.2 E hEImpl).trans (by linarith))
    ((point L.S P _ E hP h.1 hE.1).metric (cardIffValEq o) (cardIffValEq o)).2.2.1
  have hBGtEq_9 := bGt.gram s us
  simp only [show matrixAux_31 top bot (fun _ => (0 : A.psIdl)) w = w by funext α l; simp [matrixAux_31]] at hBGtEq_9
  rw [hBGtEq_9, (hr s).1] at prod
  obtain ⟨hSmall_9, hSmall_8⟩ := un.small
  have μ₀ : 0 ≤ univFilter_9 top o * L.S.κ := mul_nonneg (Nat.cast_nonneg _) mvPA
  -- 用 μ 代表上式，随后只需处理这个新变量。
  generalize univFilter_9 top o * L.S.κ = μ at *
  generalize valLtOne L.S (cardIffValEq o) 0 = r at hTopEq_18 small hSmallNorm hkjA multiplicityLeMul tendstoGtAtTop ny lower upper prod
  have e1 : 0 ≤ L.U * L.ε := by linarith
  have re := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith) e1
  have hMulLeMulOfNonnegRightEq_15 := mul_le_mul_of_nonneg_right (show radius y.negShift ≤ L.U * L.S.lam by linarith [ny.2]) e1
  have p₁ : 0 ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 := by positivity
  have p₂ : 0 ≤ K * (L.U * L.ε) ^ 2 := by positivity
  have p₃ := mul_nonneg tendstoGtAtTop.le e1
  have mvP4 := mulBd15 (S := ∑ v, radius (G v • p v).negShift) (G := μ + K * (L.U * L.ε) ^ 2 + r * (5 * (L.U * L.ε)))
    (lam := 2 * r) (κ₁ := μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) (valNN _) (Nat.cast_nonneg k) e1 (by linarith) (by linarith)
    upper (by linarith [mul_le_mul_of_nonneg_right sumBound_17 tendstoGtAtTop.le, mul_le_mul_of_nonneg_left hSmall_8 tendstoGtAtTop.le]) (by linarith)
    (by linarith) (by linarith)
  have law := fun (x : A.M.F) R f l => (hN.elimA3.1.mvP4 C q m R s x f l (by have := un.weight.2.2.1; omega) inlInr_2
    isRelBind.pow_right lo).trans (show _ ≤ _ + (m * Real.log (q : ℕ) * (k * (μ + (L.S.lam : ℝ) ^ 2 / L.U / 10)) + L.h) by
      rw [add_assoc, add_assoc]
      exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left mvP4 hLogEqMulNonneg_9) errs))
  have k1A : (1 : ℝ) ≤ k := by linarith
  have hMap := mul_le_mul_of_nonneg_right k1A h0
  have hSubmodCondEqBy : L.S.SmH (arFm2 C s ((q : ℕ) ^ m)) := by
    have flat := law (((0 : ℕ) : ℝ≥0) • y) _ (fin.smul _) (lab.smul 0)
    simp only [SmMask.logAux_2, Nat.cast_zero, RMA.valEqZero3, GeoPlace.intEq, GeoPlace.valEqZero16, mul_zero, sub_zero] at flat
    refine low ⟨hElimFin, hElimFin_2, flat⟩ le_rfl ?_
    have a := mul_le_mul_of_nonneg_left ((mul_le_mul mvP5 (show μ + (L.S.lam : ℝ) ^ 2 / L.U / 10 ≤ 2 * r ^ 2 by linarith)
      (by linarith) (by linarith)).trans multiplicityLeMul) (Nat.cast_nonneg (α := ℝ) k)
    linarith [mul_le_mul_of_nonneg_left SiegelSetBounds (Nat.cast_nonneg (α := ℝ) k), mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) k)]
  have hLowEq_6 : L.S.SmH ((k : ℝ≥0) • y') := low ⟨obj'.1.smul _, obj'.2.1.smul k, le_rfl⟩ un.weight.2.1 (by
    rw [← A.natAbs5 _ 0, A.natAbsEqMul2, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _))
  have mat15 := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (evalEqZero_3 _ (by linarith)) hSubmodCondEqBy hLowEq_6 hTopGtPow (M.mono coeffEqAeval le_rfl
    fun P hP h => (move L.S P Z _ _ y' _ _ hP ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul k)
    (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at mat15
  have total := liouvilleAux_31 q y y' _ _ G ncardCard m _ _ (5 * (L.U * L.ε)) 2 _ (law ((m : ℝ≥0) • y) _ (fin.smul _) (lab.smul m)) rfl
    close' (fun v => by rw [hG, aevalAux_81, Nat.cast_pow]; exact opTgt v (mulEqCard v)) (by
      rw [hNcardCardEqNNReal, NNReal.coe_natCast]
      have a := mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (Nat.cast_nonneg (α := ℝ) k)
      linarith [hN.low.2.2.1]) algebraMapPrimrecSucc
  rw [hNcardCardEqNNReal, NNReal.coe_natCast, Fintype.card_fin] at total
  have bracket : k * (cPair y.negShift y'.negShift + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - radius y.negShift ^ 2 + 2 * (5 * (L.U * L.ε)) * radius y.negShift) +
      (K + 2 : ℕ) * 2 * radius y.negShift ≤ k * (-μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) := by
    have sq' := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith) (show _ ≤ radius y.negShift by linarith [ny.1]) 2
    have a : ((K + 2 : ℕ) : ℝ) * 2 * radius y.negShift ≤ k * (radius y.negShift * (L.U * L.ε)) := by
      refine (mul_le_mul_of_nonneg_right (show _ ≤ L.U * L.ε by push_cast; linarith) (valNN _)).trans ?_
      exact (mul_comm _ _).trans_le (le_mul_of_one_le_left (mul_nonneg (valNN _) e1) k1A)
    refine (add_le_add le_rfl a).trans ((mul_add _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    linarith [sq_nonneg (L.U * L.ε)]
  have height : A.D (arFm2 C s ((q : ℕ) ^ m)) ≤ (k : ℝ≥0) * (L.S.κ * D + (c + 1 : ℕ) * L.logA + (c + 1 : ℕ) * L.h) := by
    have a := mul_le_mul_of_nonneg_left bracket hLogEqMulNonneg_9
    have b := mul_le_mul_of_nonneg_right mvP5 (show 0 ≤ k * ((L.S.lam : ℝ) ^ 2 / L.U) by positivity)
    have e : k * L.logA = L.J * (k * ((L.S.lam : ℝ) ^ 2 / L.U)) := by rw [LiftData.logA]; ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) k), mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hBelowErrs]
  obtain ⟨x, hFinishOnePos, hFinishOnePos_2⟩ := finish L hN Z Z id _ _ (cardIffValEq o) _ 1 k _ _ _ (by exact_mod_cast one_pos.trans_le k1A) hElimFin height
    hTopGtPow (evalEqZero_3 _ le_rfl) hElimGt.1 statement_eq_proof_type shiftGt_2 card (weights.trans hSumEqCastLe)
  refine ⟨x, hFinishOnePos, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at hFinishOnePos_2
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

import Conjectures.Goldbach.AlreadSlopeTwo.PrimeErrors
import Conjectures.Goldbach.AlreadSlopeTwo.RankComparison3
import Conjectures.Goldbach.AlreadSlopeTwo.SlopeTwoReduction2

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

/-! 将 x 写成 a/(a+b)，按有限位的赋值和无穷位的绝对值选择辅助整数，再对加权齐次多项式应用消失估计。 依局部重数和不同理想的指数选择参数，使每个有限位的误差都有统一上界。 沿超滤子研究归一化随机变量的极限，比较概率分布和高度界。 -/

section -- P.M19120
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain
set_option maxHeartbeats 1600000 in
open ArithFlatCond_3 in
/-- 分情况证明条件 ArithFlatCond_3。 -/ theorem logHLdef : ArithFlatCond_3 := by
  intro _ argument2 F _ _ ι κ Φ Ψ _ n k c H q i hk hΦ hq hi1 hi2Aux hi0Aux
  classical
  set L : ℝ := Real.log q with hLdef
  have hq1Aux : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hq1Aux
  have hLog3 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hLogEq_5 : Real.log 3 ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hL : 0 < L := by linarith
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast hi0Aux
  have hK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hθ : 40 ≤ c.θ := H.small.2.1
  have hiL : L ≤ i * L := by nlinarith
  have hIsNonarchimedeanBound : c.θ ≤ 2 * (i * L) := by nlinarith
  obtain ⟨hfl, hE, hw⟩ := c.size
  obtain ⟨hSupportedEqSubalgebra, -, hM, hU, -⟩ := H.small
  obtain ⟨hahnSeriesSingle_10, ⟨U', hU'⟩, ⟨M', hM'⟩, hy'⟩ := H.flat
  have hU0Aux : H.U ≠ 0 := H.ne.2.1
  have hlam : ∀ f, c.lam f ≤ k ^ 2 := fun f => (c.lead f).1.2.2.2
  have hPowEqOneLePow_66 : k ≤ k ^ 3 := by nlinarith [Nat.one_le_pow 2 k (by omega)]
  have hPowEqPowLePowRight_84 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hNormLeMul : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by have := hlam f; omega
  have hK2 : 3 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hPowEq_155 : 3 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  have hPowEq_622 : 3 * (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by nlinarith
  have subgroupAux_124 : (27 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
  have extAux_14 : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
  have hPowEq_929 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
  have hMulEqJ : (c.E : ℝ) ≤ k := by exact_mod_cast hE
  have hLamEq_44 : ∀ f, (c.lam f : ℝ) ≤ (k : ℝ) ^ 2 := fun f => by exact_mod_cast hlam f
  have hHahnSeriesEq_5 : (Fintype.card Φ : ℝ) ≤ k := by exact_mod_cast hΦ
  set toFunFinsupp : ℕ := ⌈varLocalHeight H.U / L⌉₊ with useAux_5
  have hMulEqBy_178 : varLocalHeight H.U ≤ toFunFinsupp * L := by
    have := Nat.le_ceil (varLocalHeight H.U / L)
    rwa [div_le_iff₀ hL] at this
  have hAddEqBy_175 : (toFunFinsupp : ℝ) * L ≤ varLocalHeight H.U + L := by
    have h := Nat.ceil_lt_add_one (div_nonneg (ArithFlatCond_3.valueNonneg_7 H.U) hL.le)
    have := mul_lt_mul_of_pos_right h hL
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at this
    linarith
  set e0 : ℕ := 60 * k ^ 4 * i with useAux_7
  have he0 : (e0 : ℝ) * L = 60 * (k : ℝ) ^ 4 * (i * L) := by rw [useAux_7]; push_cast; ring
  have hValuePos_26 : (0 : ℝ) ≤ c.θ := by linarith
  have hF1Aux : (k : ℝ) ^ 4 * c.θ ≤ 2 * ((k : ℝ) ^ 4 * (i * L)) := by
    have := mul_le_mul_of_nonneg_left hIsNonarchimedeanBound (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 4); linarith
  have hMap_2 : 3 * ((k : ℝ) ^ 3 * c.θ) ≤ (k : ℝ) ^ 4 * c.θ := by
    have := mul_le_mul_of_nonneg_right hPowEq_622 hValuePos_26; linarith
  have hmapSpan : 3 * ((k : ℝ) ^ 2 * c.θ) ≤ (k : ℝ) ^ 3 * c.θ := by
    have := mul_le_mul_of_nonneg_right hPowEq_155 hValuePos_26; linarith
  have frameCond_2 : 81 * c.θ ≤ (k : ℝ) ^ 4 * c.θ := by
    have := mul_le_mul_of_nonneg_right extAux_14 hValuePos_26; linarith
  obtain ⟨m', hAddBd15, hBBound_7⟩ := argument2 F Φ H.y (H.Δ * H.U) ((q : ℤ) ^ e0) (12 * k ^ 3 * c.θ)
    (mul_ne_zero H.ne.1 hU0Aux) H.mean
  set β : 𝓞 F := (((q : ℤ) ^ e0 : ℤ) : 𝓞 F) + m' * (H.Δ * H.U) with hAddEq_9
  have hS : varLocalHeight (H.Δ * H.U) + Fintype.card Φ * (12 * k ^ 3 * c.θ) + Real.log (3 * finrankExp F) ≤ 30 * (k : ℝ) ^ 4 * c.θ := by
    have h1 := ArithFlatCond_3.mulLeAdd_3 H.Δ H.U
    have h2 : (Fintype.card Φ : ℝ) * (12 * k ^ 3 * c.θ) ≤ k * (12 * k ^ 3 * c.θ) := mul_le_mul_of_nonneg_right hHahnSeriesEq_5 (by positivity)
    have h3 : (k : ℝ) * (12 * k ^ 3 * c.θ) = 12 * ((k : ℝ) ^ 4 * c.θ) := by ring
    linarith
  have hSe : 30 * (k : ℝ) ^ 4 * c.θ ≤ e0 * L := by rw [he0]; linarith
  have hLogEq_175 : ∀ f, varLocalHeight (β * H.y f) ≤ e0 * L := fun f => by have := hBBound_7 f; linarith
  have hByEq_840 : toFunFinsupp ≤ e0 := by
    have h : (toFunFinsupp : ℝ) * L ≤ e0 * L := by linarith
    exact_mod_cast le_of_mul_le_mul_right h hL
  obtain ⟨A0A, B, hUnivEq_2, hA0Aux, hB⟩ := H.solve β
  have hdivAux : ∀ f ψ, ∃ a : 𝓞 F, ψ ∈ c.use f → B f * aeval c.z (c.μ f ψ) = H.Δ * H.U * a := by
    intro f ψ
    by_cases h : ψ ∈ c.use f
    · obtain ⟨a, ha⟩ := (hB f).2.2 ψ h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose a ha using hdivAux
  set eT : ℕ := e0 + (10 * k ^ 3 - c.E + 1) * i with useAux_8
  have hUnfoldEq_9 : c.E ≤ 10 * k ^ 3 := by omega
  have hG : ∀ f, ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) = 10 * (k : ℝ) ^ 3 - c.E - c.lam f := fun f => by
    rw [Nat.sub_sub, Nat.cast_sub (hNormLeMul f)]; push_cast; ring
  have hEBound : (eT : ℝ) * L = e0 * L + (10 * (k : ℝ) ^ 3 - c.E + 1) * (i * L) := by
    rw [useAux_8]; push_cast [Nat.cast_sub hUnfoldEq_9]; ring
  have hLamEqLeSelfPow : ∀ f, c.lam f * i ≤ eT := fun f => by
    have h1 : c.lam f ≤ 10 * k ^ 3 - c.E + 1 := by have := hNormLeMul f; omega
    exact (Nat.mul_le_mul_right i h1).trans (Nat.le_add_left _ _)
  have hLamEq_39 : ∀ f, e0 ≤ eT - c.lam f * i := fun f => by
    have h1 : c.lam f ≤ 10 * k ^ 3 - c.E + 1 := by have := hNormLeMul f; omega
    have := Nat.mul_le_mul_right i h1
    omega
  clear_value β eT e0 toFunFinsupp L
  obtain ⟨Y, hY⟩ : ∃ Y : Ext ι Φ Ψ → 𝓞 F, Y = Sum.elim c.z (Sum.elim ![H.U, H.M, m' * H.Δ, A0A]
      (Sum.elim (fun p : Φ × Bool => if p.2 then B p.1 else β * H.y p.1)
        (fun t : Φ × Ψ × Bool => if t.2.1 ∈ c.use t.1 then
          (if t.2.2 then H.Δ * a t.1 t.2.1 else H.y t.1 * aeval c.z (c.μ t.1 t.2.1)) else 0))) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Ext ι Φ Ψ → ℕ, e = Sum.elim (fun l => c.w l * i) (Sum.elim ![toFunFinsupp, i, e0 - toFunFinsupp, eT - toFunFinsupp]
      (Sum.elim (fun p : Φ × Bool => if p.2 then eT - c.lam p.1 * i else e0 + (10 * k ^ 3 - c.E - c.lam p.1) * i)
        (fun t : Φ × Ψ × Bool => if t.2.2 then eT - c.lam t.1 * i + min (c.mu t.1 t.2.1) (k ^ 2) * i - toFunFinsupp
          else (10 * k ^ 3 - c.E - c.lam t.1 + min (c.mu t.1 t.2.1) (k ^ 2)) * i))) := ⟨_, rfl⟩
  have evalIff_4 : ∀ l, Y (.inl l) = c.z l := fun l => by rw [hY]; rfl
  have elimInr_9 : Y (.inr (.inl 0)) = H.U := by rw [hY]; rfl
  have valuationAux_88 : Y (.inr (.inl 1)) = H.M := by rw [hY]; rfl
  have zModMatrix : Y (.inr (.inl 2)) = m' * H.Δ := by rw [hY]; rfl
  have hInrEq_46 : Y (.inr (.inl 3)) = A0A := by rw [hY]; rfl
  have valuationLePow_5 : ∀ f, Y (.inr (.inr (.inl (f, false)))) = β * H.y f := fun f => by rw [hY]; rfl
  have powBoundAux_77 : ∀ f, Y (.inr (.inr (.inl (f, true)))) = B f := fun f => by rw [hY]; rfl
  have elimInr38 : ∀ f ψ, Y (.inr (.inr (.inr (f, ψ, false)))) = if ψ ∈ c.use f then H.y f * aeval c.z (c.μ f ψ) else 0 := fun f ψ => by rw [hY]; rfl
  have vA : ∀ f ψ, Y (.inr (.inr (.inr (f, ψ, true)))) = if ψ ∈ c.use f then H.Δ * a f ψ else 0 := fun f ψ => by rw [hY]; rfl
  have ez : ∀ l, e (.inl l) = c.w l * i := fun l => by rw [he]; rfl
  have hInrEq_18 : e (.inr (.inl 0)) = toFunFinsupp := by rw [he]; rfl
  have mulBoundAux_3 : e (.inr (.inl 1)) = i := by rw [he]; rfl
  have em : e (.inr (.inl 2)) = e0 - toFunFinsupp := by rw [he]; rfl
  have hInrEqSub : e (.inr (.inl 3)) = eT - toFunFinsupp := by rw [he]; rfl
  have eyA : ∀ f, e (.inr (.inr (.inl (f, false)))) = e0 + (10 * k ^ 3 - c.E - c.lam f) * i := fun f => by
    rw [he]; rfl
  have eB : ∀ f, e (.inr (.inr (.inl (f, true)))) = eT - c.lam f * i := fun f => by rw [he]; rfl
  have mvP12 : ∀ f ψ, e (.inr (.inr (.inr (f, ψ, false)))) = (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i := fun f ψ => by rw [he]; rfl
  have eA : ∀ f ψ, e (.inr (.inr (.inr (f, ψ, true)))) = eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i - toFunFinsupp := fun f ψ => by rw [he]; rfl
  refine ⟨Y, e, fun l => ⟨evalIff_4 l, ez l⟩, elimInr_9, valuationAux_88, mulBoundAux_3, fun f ψ => ⟨mvP12 f ψ, fun h => by rw [elimInr38, if_pos h]⟩, ?_, ?_⟩
  ·
    have hIsIntegralEq_4 : c.θ ≤ i * L + L := by linarith only [hi2Aux]
    have hLeAddRightEq_6 : toFunFinsupp ≤ eT := by rw [useAux_8]; exact hByEq_840.trans (Nat.le_add_right _ _)
    have hL1Aux : (1 : ℝ) / 2 ≤ L := by linarith only [hL2, hLog3]
    have hPowEqMulLeMulOfNonnegRight_23 : 27 * L ≤ (k : ℝ) ^ 3 * L := mul_le_mul_of_nonneg_right subgroupAux_124 hL.le
    have hPowEqBy_331 : 3 * ((k : ℝ) ^ 2 * L) ≤ (k : ℝ) ^ 3 * L := by
      have := mul_le_mul_of_nonneg_right hPowEq_155 hL.le; linarith
    have hPowEqBy_339 : 3 * ((k : ℝ) * L) ≤ (k : ℝ) ^ 2 * L := by
      have := mul_le_mul_of_nonneg_right hK2 hL.le; linarith
    have hKL : (k : ℝ) ≤ 2 * ((k : ℝ) * L) := by
      have := mul_le_mul_of_nonneg_left hL1Aux (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
    have hMulEqMulNonneg_65 : 0 ≤ (i : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have hMulEqMulNonneg_54 : 0 ≤ (e0 : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have hValueEqZero_39 : (0 : ℝ) ≤ toFunFinsupp * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have hmapPow : (k : ℝ) ^ 4 * (i * L) ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have hPowEqMulLeMulOfNonnegLeft_3 : (k : ℝ) ^ 3 * (i * L) ≤ (k : ℝ) ^ 3 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have hPowEqMulLeMulOfNonnegLeft_5 : (k : ℝ) ^ 2 * (i * L) ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have hUnfoldEq_3 : varLocalHeight (0 : 𝓞 F) = 0 := by unfold varLocalHeight; simp [house]
    have hflat0 : RedBaseCond n (0 : 𝓞 F) := by simpa using hahnSeriesSingle_10 0
    have hLogEq_25 : varLocalHeight H.U ≤ e0 * L := by linarith only [hU, hMap_2, frameCond_2, hValuePos_26, hSe]
    have hIsIntegralEqTowerTop : 0 ≤ (1 + (k : ℝ) ^ 2) * c.θ := mul_nonneg (by positivity) hValuePos_26
    have hScEqBy_4 : (eT : ℝ) * L ≤ 71 * (k : ℝ) ^ 4 * c.θ := by
      have h1 : (c.E : ℝ) * (i * L) ≥ 0 := mul_nonneg (Nat.cast_nonneg _) hMulEqMulNonneg_65
      rw [hEBound, he0]; linarith only [h1, hmapPow, hPowEqMulLeMulOfNonnegLeft_3, hi1, hMap_2, frameCond_2, hValuePos_26]
    intro l
    rcases l with l | j | ⟨f, _ | _⟩ | ⟨f, ψ, _ | _⟩
    · rw [evalIff_4, ez]
      obtain ⟨-, hwk, hzf, hzlImpl⟩ := hw l
      have hwr : (c.w l : ℝ) ≤ k := by exact_mod_cast hwk
      have h1 : (c.w l : ℝ) * (i * L) ≤ k * c.θ := mul_le_mul hwr hi1 hMulEqMulNonneg_65 (by positivity)
      have h2 : (k : ℝ) * c.θ ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_right hPowEq_929 hValuePos_26
      have h3 : (c.w l : ℝ) * c.θ ≤ c.w l * (i * L) + c.w l * L := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left hIsIntegralEq_4 (by positivity)
      have h4 : (c.w l : ℝ) * L ≤ k * L := mul_le_mul_of_nonneg_right hwr hL.le
      refine ⟨hzf, ?_, ?_⟩ <;> rw [Nat.cast_mul]
      · linarith only [h1, h2, frameCond_2, hValuePos_26]
      · linarith only [hzlImpl, h3, h4, hPowEqBy_339, hPowEqBy_331, hPowEqMulLeMulOfNonnegRight_23, hL]
    · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
      · rw [elimInr_9, hInrEq_18]
        refine ⟨by rw [hU']; exact hahnSeriesSingle_10 U', by linarith only [hAddEqBy_175, hU, hiL, hi1, hMap_2, frameCond_2, hValuePos_26],
          by linarith only [hMulEqBy_178, hPowEqMulLeMulOfNonnegRight_23, hL]⟩
      · rw [valuationAux_88, mulBoundAux_3]
        refine ⟨by rw [hM']; exact hahnSeriesSingle_10 M', by linarith only [hi1, frameCond_2, hValuePos_26], by linarith only [hM, hIsIntegralEq_4, hPowEqMulLeMulOfNonnegRight_23, hL]⟩
      · rw [zModMatrix, em]
        have hN : varLocalHeight ((((q : ℤ) ^ e0 : ℤ) : 𝓞 F)) ≤ e0 * L := by
          have hc : (((((q : ℤ) ^ e0 : ℤ) : 𝓞 F) : F)) = (((q : ℤ) ^ e0 : ℤ) : F) := by simp
          have h1 : house (((((q : ℤ) ^ e0 : ℤ) : 𝓞 F) : F)) ≤ (q : ℝ) ^ e0 := by
            rw [hc, house_intCast]; push_cast; exact (abs_of_nonneg (by positivity)).le
          have h2 : (1 : ℝ) ≤ (q : ℝ) ^ e0 := one_le_pow₀ (by linarith)
          have := logBound_76 h2 h1
          rw [Real.log_pow, ← hLdef] at this
          exact this
        have effectiveForm_25 : varLocalHeight β ≤ e0 * L := by linarith
        have hMsSet : varLocalHeight (m' * H.Δ * H.U) ≤ Real.log 2 + e0 * L := by
          have : m' * H.Δ * H.U = β - (((q : ℤ) ^ e0 : ℤ) : 𝓞 F) := by rw [hAddEq_9]; ring
          rw [this]
          exact logBound_89 hMulEqMulNonneg_54 effectiveForm_25 hN
        have hm := finrankBound_18 (x := m' * H.Δ) (Y := Real.log 2 + e0 * L      - varLocalHeight H.U) H.place.1 hU0Aux (by linarith only [hLogEq_25, hLog3]) (by rw [sub_add_cancel]; exact hMsSet)
        have hcmImpl : ((e0 - toFunFinsupp : ℕ) : ℝ) = e0 - toFunFinsupp := Nat.cast_sub hByEq_840
        refine ⟨by rw [mul_comm]; exact hahnSeriesSingle_10 m', ?_, ?_⟩ <;> rw [hcmImpl]
        · linarith only [he0, hmapPow, hValueEqZero_39, frameCond_2, hValuePos_26]
        · linarith only [hm, hAddEqBy_175, hLogEq_5, hL2, hPowEqMulLeMulOfNonnegRight_23, hL]
      · rw [hInrEq_46, hInrEqSub]
        obtain ⟨hUse_11, hLtOfLtOfLeDistinct⟩ := hA0Aux
        have hsum : A0A * H.U = ∑ f, (H.M * (β * H.y f * aeval c.z (c.Λ f)) - B f * aeval c.z (c.Λ f)) := by
          rw [Finset.sum_sub_distrib]
          have h2 : ∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f)) = H.M * (∑ f, H.y f * aeval c.z (c.Λ f)) * β := by
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
          rw [h2, hUnivEq_2]; ring
        have hb0Aux : 0 ≤ e0 * L + (1 + (k : ℝ) ^ 2) * c.θ := add_nonneg hMulEqMulNonneg_54 (mul_nonneg (by positivity) hValuePos_26)
        have htermA : ∀ f ∈ (Finset.univ : Finset Φ), varLocalHeight (H.M * (β * H.y f * aeval c.z (c.Λ f)) - B f * aeval c.z (c.Λ f)) ≤
              Real.log 2 + (e0 * L + (1 + (k : ℝ) ^ 2) * c.θ) := by
          intro f _
          have hl := (c.lead f).2.2
          have hlt : (c.lam f : ℝ) * c.θ ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_right (hLamEq_44 f) hValuePos_26
          refine logBound_89 hb0Aux ?_ ?_
          · have t1 := ArithFlatCond_3.mulLeAdd_3 H.M (β * H.y f * aeval c.z (c.Λ f))
            have t2 := ArithFlatCond_3.mulLeAdd_3 (β * H.y f) (aeval c.z (c.Λ f))
            have t3A := hLogEq_175 f
            linarith only [t1, t2, t3A, hl, hlt, hM]
          · have t1 := ArithFlatCond_3.mulLeAdd_3 (B f) (aeval c.z (c.Λ f))
            have t2 := (hB f).2.1
            linarith only [t1, t2, hl, hlt, hLogEq_25]
        have hUnivEq_32 := sumLeLog Finset.univ _ (add_nonneg (Real.log_nonneg (by norm_num)) hb0Aux) htermA
        rw [← hsum, Finset.card_univ] at hUnivEq_32
        have hLogCard : Real.log (Fintype.card Φ + 1) ≤ k := by
          have t := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < Fintype.card Φ + 1)
          linarith only [t, hHahnSeriesEq_5]
        have hLogEqLogNonneg_21 : 0 ≤ Real.log (Fintype.card Φ + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card Φ)])
        have hA := finrankBound_18 (x := A0A) (Y := Real.log (Fintype.card Φ + 1) + (Real.log 2 + (e0 * L + (1 + (k : ℝ) ^ 2) * c.θ)) - varLocalHeight H.U)
          H.place.1 hU0Aux (by linarith only [hLogEqLogNonneg_21, hLog3, hLogEq_25, hIsIntegralEqTowerTop]) (by linarith only [hUnivEq_32])
        have hP1 : (1 + (k : ℝ) ^ 2) * c.θ ≤ (1 + (k : ℝ) ^ 2) * (i * L) + (1 + (k : ℝ) ^ 2) * L := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left hIsIntegralEq_4 (by positivity)
        have hP2 : 0 ≤ (10 * (k : ℝ) ^ 3 - c.E - (k : ℝ) ^ 2) * (i * L) := mul_nonneg (by linarith) hMulEqMulNonneg_65
        have hcTImpl : ((eT - toFunFinsupp : ℕ) : ℝ) = eT - toFunFinsupp := Nat.cast_sub hLeAddRightEq_6
        refine ⟨by rw [hLtOfLtOfLeDistinct]; exact hahnSeriesSingle_10 _, ?_, ?_⟩ <;> rw [hcTImpl]
        · linarith only [hScEqBy_4, hValueEqZero_39, frameCond_2, hValuePos_26]
        · linarith only [hA, hEBound, hAddEqBy_175, hP1, hP2, hLogCard, hKL, hLogEq_5, hL2, hPowEqBy_339, hPowEqBy_331, hPowEqMulLeMulOfNonnegRight_23, hL, hLog3]
    ·
      rw [valuationLePow_5, eyA]
      obtain ⟨y'', hBaseChangeEqAdd⟩ := hy' f
      have hGf := hG f
      have hLe_48 : 0 ≤ ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) hMulEqMulNonneg_65
      have hIdealEqNotMem : ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * (i * L) ≤ 10 * ((k : ℝ) ^ 3 * c.θ) := by
        have hEi : 0 ≤ (c.E : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) hMulEqMulNonneg_65
        have hli : 0 ≤ (c.lam f : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) hMulEqMulNonneg_65
        rw [hGf]; linarith only [hPowEqMulLeMulOfNonnegLeft_3, hEi, hli]
      refine ⟨by rw [hBaseChangeEqAdd, show β * (H.Δ * y'') = H.Δ * (β * y'') by ring]; exact hahnSeriesSingle_10 _, ?_, ?_⟩
      · rw [Nat.cast_add, Nat.cast_mul]; linarith only [hIdealEqNotMem, hmapPow, he0, hMap_2, frameCond_2, hValuePos_26]
      · have hAevalEqMultiset := hLogEq_175 f; rw [Nat.cast_add, Nat.cast_mul]; linarith only [hAevalEqMultiset, hLe_48, hPowEqMulLeMulOfNonnegRight_23, hL]
    ·
      rw [powBoundAux_77, eB]
      obtain ⟨b', hb'⟩ := (hB f).1
      have hbasisInl := (hB f).2.1
      have h1 : (e0 : ℝ) ≤ ((eT - c.lam f * i : ℕ) : ℝ) := by exact_mod_cast hLamEq_39 f
      have h2 : ((eT - c.lam f * i : ℕ) : ℝ) ≤ eT := by exact_mod_cast Nat.sub_le _ _
      have h5 : ((eT - c.lam f * i : ℕ) : ℝ) * L ≤ eT * L := mul_le_mul_of_nonneg_right h2 hL.le
      have h6Aux : (e0 : ℝ) * L ≤ ((eT - c.lam f * i : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL.le
      refine ⟨by rw [hb']; exact hahnSeriesSingle_10 _, ?_, ?_⟩
      · linarith only [h5, hScEqBy_4, frameCond_2, hValuePos_26]
      · linarith only [hbasisInl, h6Aux, hU, hSe, hMap_2, frameCond_2, hValuePos_26, hPowEqMulLeMulOfNonnegRight_23, hL]
    ·
      rw [elimInr38, mvP12]
      have hminAux : (min (c.mu f ψ) (k ^ 2) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast min_le_right _ _
      have hcast : (((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i : ℕ) : ℝ) * L =
          (10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ)) * (i * L) := by
        push_cast [Nat.cast_sub (hNormLeMul f), Nat.sub_sub]; ring
      have hC0Aux : 0 ≤ 10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ) := by
        have t1 := hLamEq_44 f; have t2 : (0 : ℝ) ≤ (min (c.mu f ψ) (k ^ 2) : ℕ) := Nat.cast_nonneg _
        linarith only [t1, t2, hMulEqJ, hK2, hPowEq_155]
      have hcomapA : 10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ) ≤ 10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2 := by
        have t1 : (0 : ℝ) ≤ c.lam f := Nat.cast_nonneg _
        have t2 : (0 : ℝ) ≤ c.E := Nat.cast_nonneg _
        push_cast at hminAux ⊢; linarith only [t1, t2, hminAux]
      have hupAux : (10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ)) * (i * L) ≤ (10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2) * c.θ :=
        mul_le_mul hcomapA hi1 hMulEqMulNonneg_65 (by positivity)
      have hMulNonnegEq_26 := mul_nonneg hC0Aux hMulEqMulNonneg_65
      split_ifs with h
      · have hμ := c.term f ψ h
        have hmuImpl : c.mu f ψ ≤ k ^ 2 := hμ.1.2.2.2
        have htermA := H.term f ψ h
        obtain ⟨y'', hBaseChangeEqAdd⟩ := hy' f
        have hmu' : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) = c.mu f ψ := by rw [min_eq_left hmuImpl]
        rw [hmu'] at hcast hC0Aux hcomapA hupAux hMulNonnegEq_26
        have hP : (10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ ≤
            (10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * (i * L) + (10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2) * L := by
          have t1 := mul_le_mul_of_nonneg_left hIsIntegralEq_4 hC0Aux
          have t2 := mul_le_mul_of_nonneg_right hcomapA hL.le
          linarith only [t1, t2]
        refine ⟨by rw [hBaseChangeEqAdd, mul_assoc]; exact hahnSeriesSingle_10 _, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [hupAux, hMap_2, hmapSpan, frameCond_2, hValuePos_26]
        · linarith only [htermA, hP, hPowEqBy_331, hPowEqMulLeMulOfNonnegRight_23, hL]
      · refine ⟨hflat0, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [hupAux, hMap_2, hmapSpan, frameCond_2, hValuePos_26]
        · rw [hUnfoldEq_3]; linarith only [hMulNonnegEq_26, hPowEqMulLeMulOfNonnegRight_23, hL]
    ·
      rw [vA, eA]
      have hminAux : (min (c.mu f ψ) (k ^ 2) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast min_le_right _ _
      have hle : toFunFinsupp ≤ eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i := (hByEq_840.trans (hLamEq_39 f)).trans (Nat.le_add_right _ _)
      have hcast : ((eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i - toFunFinsupp : ℕ) : ℝ) * L =
          ((eT - c.lam f * i : ℕ) : ℝ) * L + (min (c.mu f ψ) (k ^ 2) : ℕ) * (i * L) - toFunFinsupp * L := by
        rw [Nat.cast_sub hle]; push_cast; ring
      have h1 : (e0 : ℝ) ≤ ((eT - c.lam f * i : ℕ) : ℝ) := by exact_mod_cast hLamEq_39 f
      have h2 : ((eT - c.lam f * i : ℕ) : ℝ) ≤ eT := by exact_mod_cast Nat.sub_le _ _
      have h3 : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * (i * L) ≤ (k : ℝ) ^ 2 * c.θ := by
        push_cast at hminAux ⊢; exact mul_le_mul hminAux hi1 hMulEqMulNonneg_65 (by positivity)
      have h4 : 0 ≤ ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) hMulEqMulNonneg_65
      have h5 : ((eT - c.lam f * i : ℕ) : ℝ) * L ≤ eT * L := mul_le_mul_of_nonneg_right h2 hL.le
      have h6Aux : (e0 : ℝ) * L ≤ ((eT - c.lam f * i : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL.le
      split_ifs with h
      · have hμ := c.term f ψ h
        have hmuImpl : (c.mu f ψ : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hμ.1.2.2.2
        have hMulLeB_3 : H.Δ * a f ψ * H.U = B f * aeval c.z (c.μ f ψ) := by rw [ha f ψ h]; ring
        have hl : varLocalHeight (H.Δ * a f ψ * H.U) ≤ (c.θ + c.mu f ψ * c.θ) + varLocalHeight H.U := by
          rw [hMulLeB_3]
          have t1 := ArithFlatCond_3.mulLeAdd_3 (B f) (aeval c.z (c.μ f ψ))
          have t2 := (hB f).2.1
          have t3A := hμ.2
          linarith only [t1, t2, t3A]
        have hmt : (c.mu f ψ : ℝ) * c.θ ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_right hmuImpl hValuePos_26
        have hA := finrankBound_18 H.place.1 hU0Aux (add_nonneg hValuePos_26 (mul_nonneg (Nat.cast_nonneg _) hValuePos_26)) hl
        refine ⟨hahnSeriesSingle_10 _, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [h5, h3, hValueEqZero_39, hScEqBy_4, hMap_2, hmapSpan, frameCond_2, hValuePos_26]
        · linarith only [hA, h6Aux, h4, hAddEqBy_175, hU, hSe, hmt, hMap_2, hmapSpan, frameCond_2, hValuePos_26, hLogEq_5, hL2, hPowEqMulLeMulOfNonnegRight_23, hL]
      · refine ⟨hflat0, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [h5, h3, hValueEqZero_39, hScEqBy_4, hMap_2, hmapSpan, frameCond_2, hValuePos_26]
        · rw [hUnfoldEq_3]; linarith only [h6Aux, h4, hAddEqBy_175, hU, hSe, hMap_2, frameCond_2, hValuePos_26, hPowEqMulLeMulOfNonnegRight_23, hL]
  ·
    have hq0Aux : (q : F) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have primrecGtEncode : (fun l => (Y l : F) / (q : F) ^ e l) ∘ Sum.inl = fun l => (c.z l : F) / (q : F) ^ (c.w l * i) := by
      funext l; simp only [Function.comp_apply, evalIff_4, ez]
    have hΛ : ∀ f, aeval (fun l => (c.z l : F) / (q : F) ^ (c.w l * i)) (c.Λ f) = ((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i) :=
      fun f => aevalEq_85 _ _ _ _ _ (c.lead f).1.2.2.1
    have hLeAddRightEq_6 : toFunFinsupp ≤ eT := by rw [useAux_8]; exact hByEq_840.trans (Nat.le_add_right _ _)
    intro j
    rcases j with j | _ | ⟨f, ψ, _ | _⟩
    · obtain ⟨⟨D, hD⟩, hz⟩ := c.rel j
      simp only [mvPolyExt]
      rw [aeval_rename, primrecGtEncode, aevalEq_85 c.w c.z (q : F) i D hD.2.2.1, hz]
      simp
    · simp only [mvPolyExt, map_sub, map_mul, map_sum, aeval_X, aeval_rename, primrecGtEncode, hΛ]
      simp only [valuationAux_88, mulBoundAux_3, valuationLePow_5, eyA, hInrEq_46, hInrEqSub, elimInr_9, hInrEq_18, powBoundAux_77, eB]
      have hx : ∀ f, i + (e0 + (10 * k ^ 3 - c.E - c.lam f) * i + c.lam f * i) = eT := fun f => by
        have h1 : 10 * k ^ 3 - c.E - c.lam f + 1 + c.lam f = 10 * k ^ 3 - c.E + 1 := by have := hNormLeMul f; omega
        rw [useAux_8, ← h1]; ring
      have t1 : ∀ f, (H.M : F) / (q : F) ^ i * (((β * H.y f : 𝓞 F) : F) / (q : F) ^ (e0 + (10 * k ^ 3 - c.E - c.lam f) * i) *
          (((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i))) = ((H.M * (β * H.y f * aeval c.z (c.Λ f)) : 𝓞 F) : F) / (q : F) ^ eT := fun f => by
        rw [powEq_193 _ _ rfl, powEq_193 _ _ (hx f)]; push_cast; ring
      have t2 : ∀ f, ((B f : 𝓞 F) : F) / (q : F) ^ (eT - c.lam f * i) * (((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i)) =
          ((B f * aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ eT := fun f => by
        rw [powEq_193 _ _ (Nat.sub_add_cancel (hLamEqLeSelfPow f))]; push_cast; ring
      have t3A : (A0A : F) / (q : F) ^ (eT - toFunFinsupp) * ((H.U : F) / (q : F) ^ toFunFinsupp) = ((A0A * H.U : 𝓞 F) : F) / (q : F) ^ eT := by
        rw [powEq_193 _ _ (Nat.sub_add_cancel hLeAddRightEq_6)]; push_cast; ring
      rw [Finset.mul_sum]
      simp only [t1, t2, t3A]
      rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div, ← sub_div, div_eq_zero_iff]
      left
      have key : (∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f))) - A0A * H.U - ∑ f, B f * aeval c.z (c.Λ f) = 0 := by
        have h2 : ∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f)) = H.M * (∑ f, H.y f * aeval c.z (c.Λ f)) * β := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
        rw [h2, hUnivEq_2]; ring
      have := congrArg ((↑) : 𝓞 F → F) key
      push_cast at this ⊢
      exact this
    · by_cases h : ψ ∈ c.use f
      · simp only [mvPolyExt, if_pos h]
        have hμ := (c.term f ψ h).1
        have hmuImpl : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, map_add, map_one, aeval_X, aeval_rename, primrecGtEncode, aevalEq_85 c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [zModMatrix, em, elimInr_9, hInrEq_18, elimInr38, mvP12, valuationLePow_5, eyA, if_pos h, min_eq_left hmuImpl]
        have hYEqSingle : e0 + (10 * k ^ 3 - c.E - c.lam f) * i + c.mu f ψ * i = e0 + (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * i := by ring
        rw [powEq_193 _ _ (Nat.sub_add_cancel hByEq_840), powEq_193 _ _ hYEqSingle, pow_add]
        rw [hAddEq_9]
        field_simp
        push_cast
        ring
      · simp only [mvPolyExt, if_neg h, map_zero]
    · by_cases h : ψ ∈ c.use f
      · simp only [mvPolyExt, if_pos h]
        have hμ := (c.term f ψ h).1
        have hmuImpl : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, aeval_X, aeval_rename, primrecGtEncode, aevalEq_85 c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [powBoundAux_77, eB, vA, eA, if_pos h, elimInr_9, hInrEq_18, min_eq_left hmuImpl]
        have hle : toFunFinsupp ≤ eT - c.lam f * i + c.mu f ψ * i := (hByEq_840.trans (hLamEq_39 f)).trans (Nat.le_add_right _ _)
        rw [powEq_193 _ _ rfl, powEq_193 _ _ (Nat.sub_add_cancel hle), ← sub_div, div_eq_zero_iff]
        left
        have := congrArg ((↑) : 𝓞 F → F) (ha f ψ h)
        push_cast at this ⊢
        rw [this]; ring
      · simp only [mvPolyExt, if_neg h, map_zero]
end Arithmetic.Flat
end
end

section -- P.M28890
noncomputable section
namespace Arithmetic.Flat
open APF APF.PPM.WCP MvPolynomial Arithmetic.AllDegreesForm
namespace PrimeMvPolyCond_9
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type}
/-- 求出 k (eval₂ (Int.castRingHom A) g f) 的等价表达式。 -/ theorem evalEq_321 {A B σ : Type} [CommRing A] [CommRing B] (k : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : k (eval₂ (Int.castRingHom A) g f) = eval₂ (Int.castRingHom B) (k ∘ g) f := by
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _
/-- 由定义直接得到系数的比较关系。 -/ theorem evalEqInr (l : ι) (j : ℕ) :
    (aevalId p (fun _ : ι => n) (ResGeo.PFC p) l).coeff j = if h : j < n then X ⟨(l, j), h⟩ else 0 := rfl
/-- 求出 ev (ResGeo.PFC p) (fun _ : ι => n) z (X v) 的等价表达式。 -/
theorem subfieldEqCoeff_5 {S : Type} [CommRing S] [Algebra (ResGeo.PFC p) S] (z : Pt p ι S) (v : inrE fun _ : ι => n) :
    ev (ResGeo.PFC p) (fun _ : ι => n) z (X v) = (z v.1.1).coeff v.1.2 := by
  simp [ev]
/-- 逐点验证左端表达式等于 (aeval z f).coeff j。 -/ theorem subfieldEqAeval_5 (z : ι → WittVectorSubfieldCarrier p) (f : MvPolynomial ι ℤ) {j : ℕ} (hj : j < n) :
    ev (ResGeo.PFC p) (fun _ : ι => n) z ((symbol p n f).coeff j) = (aeval z f).coeff j := by
  have h1 : ev (ResGeo.PFC p) (fun _ : ι => n) z ((symbol p n f).coeff j) =
      (WittVector.map (ev (ResGeo.PFC p) (fun _ : ι => n) z).toRingHom (symbol p n f)).coeff j := (WittVector.map_coeff _ _ _).symm
  have key : ∀ w : WittVectorSubfieldCarrier p, w.coeff j = (WittVector.truncate (p := p) n w).coeff ⟨j, hj⟩ := fun w =>
    (WittVector.coeff_truncate w ⟨j, hj⟩).symm
  rw [h1, key, key (aeval z f), symbol, evalEq_321, evalEq_321, aeval_def, algebraMap_int_eq, evalEq_321]
  congr 2
  funext l
  ext i
  simp only [Function.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, evalEqInr, dif_pos i.2]
  exact subfieldEqCoeff_5 z ⟨(l, i), i.2⟩
/-- 求出 mvPolySubfield p n f 的等价表达式。 -/ theorem evalEq_112 (f : MvPolynomial ι ℤ) : mvPolySubfield p n f =
    eval₂ (Int.castRingHom _) (fun l => (aevalId p (fun _ : ι => n) (ResGeo.PFC p) l).coeff 0 ^ p ^ (n - 1)) f := by
  rw [mvPolySubfield, grpOver, aeval_def, eval₂_map]
  congr 1
/-- 逐点验证左端表达式等于 (aeval z f).coeff 0 ^ p ^ (n - 1)。 -/ theorem subfieldEqAeval_4 (hn : 0 < n) (z : ι → WittVectorSubfieldCarrier p) (f : MvPolynomial ι ℤ) :
    ev (ResGeo.PFC p) (fun _ : ι => n) z (mvPolySubfield p n f) = (aeval z f).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (ResGeo.PFC p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (ResGeo.PFC p)).injective p
  have h1 : (aeval z f).coeff 0 ^ p ^ (n - 1) = iterateFrobenius (ResGeo.PFC p) p (n - 1) (WittVector.constantCoeff (aeval z f)) := by
    rw [iterateFrobenius_def]
    rfl
  have h2 := evalEq_321 (ev (ResGeo.PFC p) (fun _ : ι => n) z).toRingHom
    (fun l => (aevalId p (fun _ : ι => n) (ResGeo.PFC p) l).coeff 0 ^ p ^ (n - 1)) f
  rw [h1, evalEq_112, aeval_def, algebraMap_int_eq, evalEq_321, evalEq_321]
  refine h2.trans ?_
  congr 1
  funext l
  change ev (ResGeo.PFC p) (fun _ : ι => n) z ((aevalId p (fun _ : ι => n) (ResGeo.PFC p) l).coeff 0 ^ p ^ (n - 1)) =
    iterateFrobenius (ResGeo.PFC p) p (n - 1) ((z l).coeff 0)
  rw [map_pow, evalEqInr, dif_pos hn, iterateFrobenius_def]
  exact congrArg (· ^ p ^ (n - 1)) (subfieldEqCoeff_5 z ⟨(l, 0), hn⟩)
/-- 用反证法证明 ev (ResGeo.PFC p) (fun _ : ι => n) z P = 0。 -/
theorem subfieldEqZero_3 {κ : Type} {k : ℕ} {ρ : κ → MvPolynomial ι ℤ} (z : ι → WittVectorSubfieldCarrier p) (hz : ∀ i, aeval z (ρ i) = 0)
    {P : ExpSr p n ι} (hP : P ∈ submodAux_57 p n k ρ) : ev (ResGeo.PFC p) (fun _ : ι => n) z P = 0 := by
  have hle : submodAux_57 p n k ρ ≤ LinearMap.ker (ev (ResGeo.PFC p) (fun _ : ι => n) z).toLinearMap := by
    rw [submodAux_57]
    refine Submodule.mul_le.2 fun a ha b _ => ?_
    rw [sm15, Submodule.mem_map] at ha
    obtain ⟨G, hG, rfl⟩ := ha
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_mul, AlgHom.toLinearMap_apply]
    have hcomp : ev (ResGeo.PFC p) (fun _ : ι => n) z (ev (ResGeo.PFC p) (fun _ : κ => n)
        (fun i => symbol p n (ρ i)) G) = aeval (fun _ => (0 : ResGeo.PFC p)) G := by
      rw [ev, ← AlgHom.comp_apply, ev, comp_aeval]
      congr 2
      funext v
      exact (subfieldEqAeval_5 (n := n) (j := v.1.2) z (ρ v.1.1) v.2).trans (by rw [hz, WittVector.zero_coeff])
    rw [hcomp, aeval_zero', Algebra.algebraMap_self, RingHom.id_apply]
    have h0 : constantCoeff G = 0 := by
      rw [constantCoeff_eq]
      by_contra h
      have hs := ((mem_restrictSupport_iff _).1 hG.1) (mem_support_iff.2 h)
      simp [idlEqP] at hs
      exact absurd hs (by norm_num)
    rw [h0, zero_mul]
  exact hle hP
/-- 改写后证明ev的等式。 -/ theorem subfieldEq_36 {Φ Ψ : Type} (z' : Ext ι Φ Ψ → WittVectorSubfieldCarrier p) (P : ExpSr p n ι) :
    ev (ResGeo.PFC p) (fun _ => n) z' (castEqLast p n P) = ev (ResGeo.PFC p) (fun _ : ι => n) (fun l => z' (.inl l)) P := by
  have h : (ev (ResGeo.PFC p) (fun _ => n) z').comp
      (ev (ResGeo.PFC p) (fun _ : ι => n) fun l => aevalId p (fun _ : Ext ι Φ Ψ => n) (ResGeo.PFC p) (.inl l)) =
      ev (ResGeo.PFC p) (fun _ : ι => n) fun l => z' (.inl l) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, subfieldEqCoeff_5, evalEqInr, dif_pos v.2, subfieldEqCoeff_5]
    exact subfieldEqCoeff_5 z' _
  exact AlgHom.congr_fun h P
end PrimeMvPolyCond_9
/-- 由 p 推出 PrimeMvPolyCond_9。 -/ theorem subfieldEq_21 : PrimeMvPolyCond_9 := by
  intro p _ n k ι κ ρ z hn
  exact ⟨fun f => PrimeMvPolyCond_9.subfieldEqAeval_4 hn z f, fun f j hj => PrimeMvPolyCond_9.subfieldEqAeval_5 z f hj,
    fun hz P hP => PrimeMvPolyCond_9.subfieldEqZero_3 z hz hP, fun Φ Ψ z' P => PrimeMvPolyCond_9.subfieldEq_36 z' P⟩
end Arithmetic.Flat
end
end

section -- P.M72696
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open APF APF.PPM.WCP MvPolynomial Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
namespace PrimeMvPolyCond_35
/-- 求出 M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ 的等价表达式。 -/ theorem useEq {A Φ Ψ : Type} [CommRing A] [Fintype Φ] (use : Φ → Finset Ψ) (u M m a₀ P r₀ : A)
    (y B Λ s T : Φ → A) (Y C μ R r₁ r₂ : Φ → Ψ → A)
    (h₀ : r₀ = M * ∑ f, y f * Λ f - a₀ * u - ∑ f, B f * Λ f)
    (h₁ : ∀ f, ∀ ψ ∈ use f, r₁ f ψ = (1 + m * u) * Y f ψ - y f * μ f ψ)
    (h₂ : ∀ f, ∀ ψ ∈ use f, r₂ f ψ = B f * μ f ψ - C f ψ * u)
    (hT : ∀ f, T f = ∑ ψ ∈ use f, μ f ψ * R f ψ) (hs : ∀ f, s f = Λ f * P - T f) : M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ =
      u * (a₀ * P + ∑ f, ∑ ψ ∈ use f, C f ψ * R f ψ - m * M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ) +
        (r₀ * P + ∑ f, ∑ ψ ∈ use f, r₂ f ψ * R f ψ + ∑ f, ∑ ψ ∈ use f, r₁ f ψ * (M * R f ψ) + ∑ f, (B f - M * y f) * s f) := by
  have e₂ : ∑ f, ∑ ψ ∈ use f, r₂ f ψ * R f ψ = ∑ f, B f * T f - u * ∑ f, ∑ ψ ∈ use f, C f ψ * R f ψ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ψ hψ => by rw [h₂ f ψ hψ]; ring
  have e₀ : ∑ f, ∑ ψ ∈ use f, r₁ f ψ * (M * R f ψ) = M * ∑ f, ∑ ψ ∈ use f, r₁ f ψ * R f ψ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ψ _ => by ring
  have e₁ : ∑ f, ∑ ψ ∈ use f, r₁ f ψ * R f ψ = (1 + m * u) * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ - ∑ f, y f * T f := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ψ hψ => by rw [h₁ f ψ hψ]; ring
  have e₃ : ∑ f, (B f - M * y f) * s f = (∑ f, B f * Λ f) * P - ∑ f, B f * T f - M * ((∑ f, y f * Λ f) * P) + M * ∑ f, y f * T f := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => by rw [hs f]; ring
  rw [e₀, e₁, e₂, e₃, h₀]
  ring
/-- 用归纳法证明 A, (∀ ψ ∈ s, R ψ ∈ S ψ) 等条件。 -/ theorem exSpanUniv {K A Ψ : Type} [Field K] [CommRing A] [Algebra K A] (s : Finset Ψ) (a : Ψ → A)
    (S : Ψ → Submodule K A) (x : A) (hx : x ∈ ⨆ ψ ∈ s, Submodule.span K {a ψ} * S ψ) : ∃ R : Ψ → A, (∀ ψ ∈ s, R ψ ∈ S ψ) ∧ ∑ ψ ∈ s, a ψ * R ψ = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hx
    exact ⟨0, by simp, by simp [hx]⟩
  | insert b s hb ih =>
    rw [Finset.iSup_insert, Submodule.mem_sup] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
    obtain ⟨R, hR, rfl⟩ := ih z hz
    refine ⟨Function.update R b c, fun ψ hψ => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hψ with rfl | h
      · simpa using hc
      · rw [Function.update_of_ne (by rintro rfl; exact hb h)]
        exact hR ψ h
    · rw [Finset.sum_insert hb, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun ψ h => by rw [Function.update_of_ne (by rintro rfl; exact hb h)]
/-- 证明 f = g。 -/ theorem fEq_12 {σ S : Type} [CommRing S] {f g : MvPolynomial σ ℤ →+* S} (h : ∀ i, f (X i) = g (X i)) :
    f = g := MvPolynomial.ringHom_ext (fun a => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) a) h
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
/-- 改写后证明乘方的等式。 -/ theorem depEq_4 (hn : 0 < n) {ι : Type} (l : ι) :
    grpOver p (fun _ : ι => n) (ResGeo.PFC p) (X l) = X (σ := inrE (fun _ : ι => n)) ⟨(l, 0), hn⟩ ^ p ^ (n - 1) := by
  rw [grpOver, aeval_X]
  simp only [aevalId, WittVector.coeff_mk, dif_pos hn]
/-- 求出 idlEqP p ω (Finsupp.single v (p ^ (n - 1))) 的等价表达式。 -/
theorem finsuppEqMul_2 (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (v : inrE (fun _ : ι => n)) (hvAux : v.1.2 = 0) :
    idlEqP p ω (Finsupp.single v (p ^ (n - 1))) = ω v.1.1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [idlEqP, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [natBd, nsmul_eq_mul, Nat.cast_pow, hvAux, zero_add, Nat.add_sub_cancel]
  field_simp
  ring
/-- 改写后证明grpOver的归属条件。 -/ theorem depMembership_4 (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (l : ι) :
    grpOver p (fun _ : ι => n) (ResGeo.PFC p) (X l) ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) ω (ω l) := by
  classical
  let v : inrE (fun _ : ι => n) := ⟨(l, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : psIdl (ResGeo.PFC p) (fun _ : ι => n)).support =
      {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  rw [depEq_4 hn]
  refine (depIffSupp (p := p)).2 fun a ha => ?_
  change a ∈ (X v ^ p ^ (n - 1) : psIdl (ResGeo.PFC p) (fun _ : ι => n)).support at ha
  rw [hsupp, Finset.mem_singleton] at ha
  subst ha
  exact (finsuppEqMul_2 hn ω _ rfl).le
/-- 逐步推得Q的归属条件。 -/ theorem depBound {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : ExpSr p n ι}
    (hQ : Q ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) ω γ) : Q ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) ω γ' :=
  (depIffSupp (p := p)).2 fun a ha => ((depIffSupp (p := p)).1 hQ a ha).trans h
/-- 改写后证明castEqLast的等式。 -/ theorem subfieldInl_2 {ι Φ Ψ : Type} :
    castEqLast p n (ι := ι) (Φ := Φ) (Ψ := Ψ) = renameElimInr (ResGeo.PFC p) n Sum.inl := by
  refine algHom_ext fun v => ?_
  rw [castEqLast, depEqCoeff, renameElimInr]
  simp only [aevalId, WittVector.coeff_mk, dif_pos v.2]
  symm
  exact rename_X _ _
/-- 改写后证明子域的等式。 -/ theorem renameInl_5 {ι Φ Ψ : Type} (f : MvPolynomial ι ℤ) :
    castEqLast p n (Φ := Φ) (Ψ := Ψ) (mvPolySubfield p n f) = mvPolySubfield p n (rename Sum.inl f) := by
  have h : (castEqLast p n (Φ := Φ) (Ψ := Ψ)).toRingHom.comp
        ((grpOver p (fun _ : ι => n) (ResGeo.PFC p)).toRingHom.comp (map (Int.castRingHom _))) =
      ((grpOver p (fun _ : Ext ι Φ Ψ => n) (ResGeo.PFC p)).toRingHom.comp (map (Int.castRingHom _))).comp
        (rename Sum.inl).toRingHom := by
    refine fEq_12 fun l => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_X, rename_X]
    rw [subfieldInl_2]
    exact grpOverAevalX p _ _ _ n Sum.inl l
  exact RingHom.congr_fun h f
/-- 求出 symbol p n f 的等价表达式。 -/ theorem symbolEqEval {ι : Type} (f : MvPolynomial ι ℤ) :
    symbol p n f = eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (ResGeo.PFC p))
      (map (Int.castRingHom (WittVectorSubfieldCarrier p)) f) := by
  rw [symbol, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _
/-- 求出 mvPolySubfield p n f 的等价表达式。 -/ theorem symbolEq {ι : Type} (f : MvPolynomial ι ℤ) :
    mvPolySubfield p n f = (symbol p n f).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (ResGeo.PFC p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  haveI : CharP (ExpSr p n ι) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (ExpSr p n ι) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (grpOver p (fun _ : ι => n) (ResGeo.PFC p)).toRingHom.comp (map (Int.castRingHom _)) = (iterateFrobenius (ExpSr p n ι) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (Int.castRingHom _) (aevalId p (fun _ : ι => n) (ResGeo.PFC p)))) := by
    refine fEq_12 fun l => ?_
    simp [grpOver, iterateFrobenius_def, WittVector.constantCoeff_apply]
  have := RingHom.congr_fun h f
  simp only [RingHom.comp_apply, iterateFrobenius_def, WittVector.constantCoeff_apply, coe_eval₂Hom] at this
  exact this
/-- 改写后证明子域的归属条件。 -/ theorem submodMembership_70 (hn : 0 < n) {ι κ : Type} (k : ℕ) (hk : 1 ≤ k) (r : κ → MvPolynomial ι ℤ) (j : κ) :
    mvPolySubfield p n (r j) ∈ sm15 p (ResGeo.PFC p) n k (fun i => symbol p n (r i)) := by
  classical
  let v : inrE (fun _ : κ => n) := ⟨(j, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : psIdl (ResGeo.PFC p) (fun _ : κ => n)).support =
      {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdegAux : idlEqP p (1 : κ → ℝ) (Finsupp.single v (p ^ (n - 1))) = 1 := finsuppEqMul_2 hn 1 v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (depIffSupp3 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hdegAux.ge
  · refine (depIffSupp (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hdegAux]
    exact_mod_cast hk
  · rw [symbolEq]
    simp only [AlgHom.toLinearMap_apply, map_pow, depEqCoeff]
    rfl
end PrimeMvPolyCond_35
open PrimeMvPolyCond_35 in
/-- 用线性估计证明与维特向量有关的存在性结论。 -/ theorem inrMemUse (p : ℕ) [Fact p.Prime] (n k k' G E : ℕ) (ι κ Φ Ψ : Type) [Fintype Φ] (w : ι → ℕ)
    (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ) (lam : Φ → ℕ) (μ : Φ → Ψ → MvPolynomial ι ℤ)
    (mu : Φ → Ψ → ℕ) (use : Φ → Finset Ψ) (τ : Ext ι Φ Ψ → ℝ) (t : ℝ) (P : ExpSr p n ι) (hn : 0 < n)
    (hk : k + 3 ≤ k') (ht : 0 ≤ t) (inlAux_60 : ∀ l, τ (.inl l) = w l * t) (inrInl_55 : τ (.inr (.inl 1)) = t)
    (inrAux_39 : ∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤ ((G : ℝ) - E - lam f + mu f ψ) * t)
    (hP : P ∈ smDep p _ _ 1 k) (hexpAux : ∀ f, InfinitePlaceFinitePlaceCond p n k ρ w (Λ f) (μ f) (mu f) (use f) (E + lam f) P) : ∃ R : Φ → Ψ → ExpSr p n ι,
      mvPolySubfield p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ use f, mvPolySubfield p n (X (.inr (.inr (.inr (f, ψ, false))))) * castEqLast p n (R f ψ) ∈
        submodSubfield_6 p n k' (fun i => map (Int.castRingHom (WittVectorSubfieldCarrier p)) (mvPolyExt ρ Λ μ use i)) (fun _ => .inr (.inl 0))
          (fun _ => 1) τ (fun _ => (G + 1) * t) 1 ∧ (∀ f, mvPolySubfield p n (Λ f) * P - ∑ ψ ∈ use f, mvPolySubfield p n (μ f ψ) * R f ψ ∈ submodAux_57 p n k ρ) ∧
      ∀ f, ∀ ψ ∈ use f, R f ψ ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k := by
  classical
  have hR : ∀ f, ∃ R : Ψ → ExpSr p n ι, (∀ ψ ∈ use f, R ψ ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k ⊓
      smDep p (fun _ : ι => n) (ResGeo.PFC p) (fun l => (w l : ℝ)) (((E + lam f : ℕ) : ℝ) - mu f ψ)) ∧
      mvPolySubfield p n (Λ f) * P - ∑ ψ ∈ use f, mvPolySubfield p n (μ f ψ) * R ψ ∈ submodAux_57 p n k ρ := by
    intro f
    have h := hexpAux f
    unfold InfinitePlaceFinitePlaceCond at h
    obtain ⟨x, hx, z, hz, hxz⟩ := Submodule.mem_sup.1 h
    obtain ⟨R, isLtAux_6, rfl⟩ := exSpanUniv (use f) _ _ x hx
    exact ⟨R, isLtAux_6, by rw [← hxz, add_sub_cancel_left]; exact hz⟩
  choose R isLtAux_6 relAux_22 using hR
  refine ⟨R, ?_, relAux_22, fun f ψ hψ => (Submodule.mem_inf.1 (isLtAux_6 f ψ hψ)).1⟩
  have hk1Aux : (k : ℝ) + 3 ≤ k' := by exact_mod_cast hk
  have hb1 : ∀ a : Ext ι Φ Ψ, mvPolySubfield p n (X a) ∈ smDep p (fun _ : Ext ι Φ Ψ => n) (ResGeo.PFC p) 1 1 :=
    fun a => by rw [mvPolySubfield, map_X]; exact depMembership_4 hn 1 a
  have hSubmodDepEq_2 : ∀ a : Ext ι Φ Ψ, mvPolySubfield p n (X a) ∈ smDep p (fun _ : Ext ι Φ Ψ => n) (ResGeo.PFC p) τ (τ a) :=
    fun a => by rw [mvPolySubfield, map_X]; exact depMembership_4 hn τ a
  have hSubfieldEq_24 := (memRestrictSupportIffFinsupp p (ResGeo.PFC p) ι (Ext ι Φ Ψ) n Sum.inl 1 1 1 k zero_le_one (fun l => by simp)).1
  have hSubmodDepSubfield : ∀ x ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k,
      castEqLast p n (Φ := Φ) (Ψ := Ψ) x ∈ smDep p (fun _ : Ext ι Φ Ψ => n) (ResGeo.PFC p) 1 k := fun x hx => by
    have := hSubfieldEq_24 (Submodule.mem_map_of_mem hx)
    rw [one_mul] at this
    rw [subfieldInl_2]
    exact this
  have aevalCoeff_5 : ∀ f, ∀ ψ ∈ use f, castEqLast p n (Φ := Φ) (Ψ := Ψ) (R f ψ) ∈ smDep p (fun _ : Ext ι Φ Ψ => n) (ResGeo.PFC p) 1 k :=
    fun f ψ hψ => hSubmodDepSubfield _ (Submodule.mem_inf.1 (isLtAux_6 f ψ hψ)).1
  have coneAux_46 := hSubmodDepSubfield P hP
  have hUseMembership : ∀ f, ∀ ψ ∈ use f, castEqLast p n (Φ := Φ) (Ψ := Ψ) (R f ψ) ∈
      smDep p (fun _ : Ext ι Φ Ψ => n) (ResGeo.PFC p) τ (t * (((E + lam f : ℕ) : ℝ) - mu f ψ)) := fun f ψ hψ => by
    have := (memRestrictSupportIffFinsupp p (ResGeo.PFC p) ι (Ext ι Φ Ψ) n Sum.inl (fun l => (w l : ℝ)) τ t _ ht
      (fun l => by rw [inlAux_60, mul_comm])).1 (Submodule.mem_map_of_mem (Submodule.mem_inf.1 (isLtAux_6 f ψ hψ)).2)
    rw [subfieldInl_2]
    exact this
  have hS : ∑ f, ∑ ψ ∈ use f, mvPolySubfield p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))) : Ext ι Φ Ψ)) *
      castEqLast p n (R f ψ) ∈ smDep p (fun _ : Ext ι Φ Ψ => n) (ResGeo.PFC p) 1 (1 + k) :=
    sum_mem fun f _ => sum_mem fun ψ hψ => mulDep (hb1 _) (aevalCoeff_5 f ψ hψ)
  have hZ1 : _ ∈ smDep p (fun _ : Ext ι Φ Ψ => n) (ResGeo.PFC p) 1 (k' : ℝ) := depBound (by linarith) (mulDep (hb1 (Sum.inr (Sum.inl 1))) hS)
  have hSumMemUse : ∑ f, ∑ ψ ∈ use f, mvPolySubfield p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))) : Ext ι Φ Ψ)) *
      castEqLast p n (R f ψ) ∈ smDep p (fun _ : Ext ι Φ Ψ => n) (ResGeo.PFC p) τ (G * t) :=
    sum_mem fun f _ => sum_mem fun ψ hψ => depBound (le_of_eq (by push_cast; ring))
      (mulDep (depBound (inrAux_39 f ψ) (hSubmodDepEq_2 _)) (hUseMembership f ψ hψ))
  have hOneLePowEq := hSubmodDepEq_2 (Sum.inr (Sum.inl 1))
  rw [inrInl_55] at hOneLePowEq
  have hMulEqMvPowerSeries : _ ∈ smDep p (fun _ : Ext ι Φ Ψ => n) (ResGeo.PFC p) τ (((G : ℝ) + 1) * t) :=
    depBound (le_of_eq (by ring)) (mulDep hOneLePowEq hSumMemUse)
  have mvPolyAux_1019 : submodSubfield_6 p n k' (fun i => map (Int.castRingHom (WittVectorSubfieldCarrier p)) (mvPolyExt ρ Λ μ use i))
      (fun _ => (Sum.inr (Sum.inl 0) : Ext ι Φ Ψ)) (fun _ => 1) τ (fun _ => ((G : ℝ) + 1) * t) 1 =
      null (φ := Unit) p (ResGeo.PFC p) n k' (fun i => symbol p n (mvPolyExt ρ Λ μ use i)) τ
        (fun _ => ((G : ℝ) + 1) * t) (fun _ _ => mvPolySubfield p n (X (Sum.inr (Sum.inl 0)))) (0 + 1) := by
    simp only [submodSubfield_6, symbolEqEval, mvPolySubfield, map_X, pow_one]
  rw [mvPolyAux_1019, null]
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hZ1, hMulEqMvPowerSeries⟩,
    (Submodule.mem_iInf _).2 fun _ => SetLike.le_def.1 (mul_le_mul' le_sup_left le_rfl) ?_⟩)
  have hkeyAux := useEq use (mvPolySubfield p n (X (Sum.inr (Sum.inl 0)))) (mvPolySubfield p n (X (Sum.inr (Sum.inl 1))))
    (mvPolySubfield p n (X (Sum.inr (Sum.inl 2)))) (mvPolySubfield p n (X (Sum.inr (Sum.inl 3))))
    (castEqLast p n (Φ := Φ) (Ψ := Ψ) P) (mvPolySubfield p n (mvPolyExt ρ Λ μ use (Sum.inr (Sum.inl ()))))
    (fun f => mvPolySubfield p n (X (Sum.inr (Sum.inr (Sum.inl (f, false))))))
    (fun f => mvPolySubfield p n (X (Sum.inr (Sum.inr (Sum.inl (f, true))))))
    (fun f => mvPolySubfield p n (rename Sum.inl (Λ f)))
    (fun f => castEqLast p n (Φ := Φ) (Ψ := Ψ) (mvPolySubfield p n (Λ f) * P - ∑ ψ ∈ use f, mvPolySubfield p n (μ f ψ) * R f ψ))
    (fun f => ∑ ψ ∈ use f, mvPolySubfield p n (rename Sum.inl (μ f ψ)) * castEqLast p n (Φ := Φ) (Ψ := Ψ) (R f ψ))
    (fun f ψ => mvPolySubfield p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))))))
    (fun f ψ => mvPolySubfield p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, true))))))
    (fun f ψ => mvPolySubfield p n (rename Sum.inl (μ f ψ)))
    (fun f ψ => castEqLast p n (Φ := Φ) (Ψ := Ψ) (R f ψ))
    (fun f ψ => mvPolySubfield p n (mvPolyExt ρ Λ μ use (Sum.inr (Sum.inr (f, ψ, false)))))
    (fun f ψ => mvPolySubfield p n (mvPolyExt ρ Λ μ use (Sum.inr (Sum.inr (f, ψ, true)))))
    (by simp [mvPolyExt, mvPolySubfield]) (fun f ψ hψ => by simp [mvPolyExt, hψ, mvPolySubfield])
    (fun f ψ hψ => by simp [mvPolyExt, hψ, mvPolySubfield]) (fun _ => rfl)
    (fun f => by simp only [map_sub, map_mul, map_sum, renameInl_5])
  beta_reduce at hkeyAux
  rw [hkeyAux]
  have hrel : ∀ j, mvPolySubfield p n (mvPolyExt ρ Λ μ use j) ∈ sm15 p (ResGeo.PFC p) n k' (fun i => symbol p n (mvPolyExt ρ Λ μ use i)) :=
    fun j => submodMembership_70 hn k' (by omega) _ j
  have hN : ∀ {x y : ExpSr p n (Ext ι Φ Ψ)}, x ∈ sm15 p (ResGeo.PFC p) n k' (fun i => symbol p n (mvPolyExt ρ Λ μ use i)) →
      y ∈ smDep p (fun _ : Ext ι Φ Ψ => n) (ResGeo.PFC p) 1 (k' : ℝ) →
      x * y ∈ (Submodule.span (ResGeo.PFC p) {mvPolySubfield p n (X (Sum.inr (Sum.inl 0) : Ext ι Φ Ψ))} ⊔
        sm15 p (ResGeo.PFC p) n k' (fun i => symbol p n (mvPolyExt ρ Λ μ use i))) * smDep p (fun _ : Ext ι Φ Ψ => n) (ResGeo.PFC p) 1 (k' : ℝ) :=
    fun hx hy => Submodule.mul_mem_mul (Submodule.mem_sup_right hx) hy
  have hW : mvPolySubfield p n (X (Sum.inr (Sum.inl 3))) * castEqLast p n (Φ := Φ) (Ψ := Ψ) P +
      ∑ f, ∑ ψ ∈ use f, mvPolySubfield p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, true))))) * castEqLast p n (R f ψ) -
      mvPolySubfield p n (X (Sum.inr (Sum.inl 2))) * mvPolySubfield p n (X (Sum.inr (Sum.inl 1))) *
        ∑ f, ∑ ψ ∈ use f, mvPolySubfield p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))))) * castEqLast p n (R f ψ) ∈
      smDep p (fun _ : Ext ι Φ Ψ => n) (ResGeo.PFC p) 1 (k' : ℝ) := sub_mem (add_mem (depBound (by linarith) (mulDep (hb1 _) coneAux_46))
      (sum_mem fun f _ => sum_mem fun ψ hψ => depBound (by linarith) (mulDep (hb1 _) (aevalCoeff_5 f ψ hψ))))
      (depBound (by linarith) (mulDep (mulDep (hb1 _) (hb1 _)) hS))
  have hSymbolEq : ∀ i, (fun i => symbol p n (mvPolyExt ρ Λ μ use i)) (Sum.inl i) =
      WittVector.map (renameElimInr (ResGeo.PFC p) n (Sum.inl : ι → Ext ι Φ Ψ)).toRingHom (symbol p n (ρ i)) := fun i => by
    show symbol p n (rename Sum.inl (ρ i)) = _
    rw [symbolEqEval, symbolEqEval, map_rename, mvPolyInductionOn_2]
  have hCutEqMin := zeroLeOneOneMul memRestrictSupportIffFinsupp aevalRename p (ResGeo.PFC p) ι (Ext ι Φ Ψ) κ _ n k k' Sum.inl Sum.inl
    (fun i => symbol p n (ρ i)) (fun i => symbol p n (mvPolyExt ρ Λ μ use i)) (by omega) hSymbolEq
  have hsmImpl : ∀ f, castEqLast p n (Φ := Φ) (Ψ := Ψ) (mvPolySubfield p n (Λ f) * P - ∑ ψ ∈ use f, mvPolySubfield p n (μ f ψ) * R f ψ) ∈
      sm15 p (ResGeo.PFC p) n k' (fun i => symbol p n (mvPolyExt ρ Λ μ use i)) * smDep p (fun _ : Ext ι Φ Ψ => n) (ResGeo.PFC p) 1 ((1 : ℝ) * k) := fun f => by
    rw [subfieldInl_2]
    have := Submodule.mem_map_of_mem (f := (renameElimInr (ResGeo.PFC p) n (Sum.inl : ι → Ext ι Φ Ψ)).toLinearMap) (relAux_22 f)
    rw [submodAux_57, Submodule.map_mul] at this
    exact SetLike.le_def.1 (mul_le_mul' hCutEqMin hSubfieldEq_24) this
  have hSubmodDepGtSubfield : smDep p (fun _ : Ext ι Φ Ψ => n) (ResGeo.PFC p) 1 ((1 : ℝ) * k) *
      smDep p (fun _ : Ext ι Φ Ψ => n) (ResGeo.PFC p) 1 2 ≤ smDep p (fun _ : Ext ι Φ Ψ => n) (ResGeo.PFC p) 1 (k' : ℝ) :=
    Submodule.mul_le.2 fun a ha b hb => depBound (by linarith) (mulDep ha hb)
  refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) hW) ?_
  refine add_mem (add_mem (add_mem (hN (hrel _) (depBound (by linarith) coneAux_46)) ?_) ?_) (sum_mem fun f _ => ?_)
  · exact sum_mem fun f _ => sum_mem fun ψ hψ => hN (hrel _) (depBound (by linarith) (aevalCoeff_5 f ψ hψ))
  · exact sum_mem fun f _ => sum_mem fun ψ hψ => hN (hrel _) (depBound (by linarith) (mulDep (hb1 _) (aevalCoeff_5 f ψ hψ)))
  · rw [show ∀ a b : ExpSr p n (Ext ι Φ Ψ), a * b = b * a from fun a b => mul_comm a b]
    have h2 : mvPolySubfield p n (X (Sum.inr (Sum.inr (Sum.inl (f, true))))) - mvPolySubfield p n (X (Sum.inr (Sum.inl 1))) *
        mvPolySubfield p n (X (Sum.inr (Sum.inr (Sum.inl (f, false))))) ∈ smDep p (fun _ : Ext ι Φ Ψ => n) (ResGeo.PFC p) 1 2 :=
      sub_mem (depBound (by norm_num) (hb1 _)) (depBound (by norm_num) (mulDep (hb1 _) (hb1 _)))
    have h3 := Submodule.mul_mem_mul (hsmImpl f) h2
    rw [mul_assoc] at h3
    exact SetLike.le_def.1 (mul_le_mul' le_sup_right le_rfl) (SetLike.le_def.1 (mul_le_mul' le_rfl hSubmodDepGtSubfield) h3)
/-- 由 p 推出 PrimeMvPolyCond_35。 -/ theorem lamUse : PrimeMvPolyCond_35 := by
  intro p _ n k k' G E ι κ Φ Ψ _ w ρ Λ lam μ mu use τ t P hn hk ht inlAux_60 inrInl_55 inrAux_39 hP hexpAux
  obtain ⟨R, h₁, h₂, -⟩ := inrMemUse p n k k' G E ι κ Φ Ψ w ρ Λ lam μ mu use τ t P hn hk ht inlAux_60 inrInl_55 inrAux_39 hP hexpAux
  exact ⟨R, h₁, h₂⟩
end Arithmetic.Flat
end
end

section -- P.M08984
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open APF APF.PPM.WCP MvPolynomial Arithmetic.AllDegreesForm
open APF.ResGeo (PFC)
namespace SpacePts
section SubgroupCoreConditionCondition
variable {K : Type} [Field K]
/-- 用反证法证明 q.IsHomogeneous n。 -/ lemma isHomogAux_82 {σ : Type} {m n : ℕ} {g q : MvPolynomial σ K} (hg : g.IsHomogeneous m) (hg0 : g ≠ 0)
    (h : (g * q).IsHomogeneous (m + n)) : q.IsHomogeneous n := by
  have key : ∀ k, homogeneousComponent (m + k) (g * q) = g * homogeneousComponent k q := by
    intro k
    conv_lhs => rw [← sum_homogeneousComponent q]
    rw [Finset.mul_sum, map_sum]
    have htermA : ∀ j ∈ Finset.range (q.totalDegree + 1), homogeneousComponent (m + k) (g * homogeneousComponent j q) =
          if k = j then g * homogeneousComponent k q else 0 := by
      intro j _
      rw [homogeneousComponent_of_mem (hg.mul (homogeneousComponent_isHomogeneous j q))]
      by_cases hjk : k = j
      · subst hjk; simp
      · rw [if_neg (by omega), if_neg hjk]
    rw [Finset.sum_congr rfl htermA, Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rw [homogeneousComponent_eq_zero k q (by simp at hk; omega), mul_zero]
  intro d hd
  have hdegAux : d.degree = (Finsupp.weight 1) d := by rw [Finsupp.degree_eq_weight_one]; rfl
  rw [← hdegAux]
  by_contra hNeA
  have h1 : homogeneousComponent d.degree q = 0 := by
    have h0 : g * homogeneousComponent d.degree q = 0 := by
      rw [← key, homogeneousComponent_of_mem h, if_neg (by omega)]
    exact (mul_eq_zero.mp h0).resolve_left hg0
  have h2 := congrArg (fun P => P.coeff d) h1
  simp only [MvPolynomial.coeff_homogeneousComponent, if_pos rfl] at h2
  exact hd (by simpa using h2)
/-- 改写后证明 (bind₁ g P).IsHomogeneous n。 -/ lemma bindIsHomog_8 {n : ℕ} {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous n)
    {g : Fin 2 → MvPolynomial (Fin 2) K} (hg : ∀ i, (g i).IsHomogeneous 1) : (bind₁ g P).IsHomogeneous n := by
  have h := hP.aeval g hg
  rw [one_mul] at h
  exact h
/-- 证明关于多元多项式的断言。 -/ lemma mvPolyIsHomog_39 : ∀ i, (![X 1, X 0] i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
  intro i; fin_cases i
  · exact isHomogeneous_X K 1
  · exact isHomogeneous_X K 0
/-- 证明关于多元多项式的断言。 -/ lemma mvPolyIsHomog_11 : ∀ i, (![X 1, X 0 - X 1] i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
  intro i; fin_cases i
  · exact isHomogeneous_X K 1
  · exact (isHomogeneous_X K 0).sub (isHomogeneous_X K 1)
variable {S : Type} [CommRing S] [Algebra K S]
/-- 求出 aeval ![x, y] (bind₁ ![X 1, X 0] P) 的等价表达式。 -/
lemma aevalEq_604 (x y : S) (P : MvPolynomial (Fin 2) K) : aeval ![x, y] (bind₁ ![X 1, X 0] P) = aeval ![y, x] P := by
  have hf : (fun i => aeval ![x, y] (![X 1, X 0] i : MvPolynomial (Fin 2) K)) = ![y, x] := by
    funext i; fin_cases i <;> simp
  rw [aeval_bind₁, hf]
/-- 求出 aeval ![x, y] (bind₁ ![X 1, X 0 - X 1] P) 的等价表达式。 -/ lemma aevalEq_410 (x y : S) (P : MvPolynomial (Fin 2) K) :
    aeval ![x, y] (bind₁ ![X 1, X 0 - X 1] P) = aeval ![y, x - y] P := by
  have hf : (fun i => aeval ![x, y] (![X 1, X 0 - X 1] i : MvPolynomial (Fin 2) K)) = ![y, x - y] := by
    funext i; fin_cases i <;> simp
  rw [aeval_bind₁, hf]
end SubgroupCoreConditionCondition
end SpacePts
open SpacePts in
/-- 用反证法证明条件 CardH。 -/ theorem sizeValue : CardH := by
  intro hSC hunitAux_7 p _ hp
  obtain ⟨redAux_15, hframesAux⟩ := hSC p hp
  obtain ⟨B, A, c, hc, hBA, hdetAux⟩ := hunitAux_7 p hp
  choose Q hQ using fun i => (hBA i).2
  have isIntegralAux_184 : (X 0 + X 1 : MvPolynomial (Fin 2) (PFC p)) ^ p = X 0 ^ p + X 1 ^ p := add_pow_char _ _ _
  refine ⟨fun i => ![B i, -bind₁ ![X 1, X 0] (B i), -bind₁ ![X 1, X 0 - X 1] (B i)],
    fun i => ![A i, bind₁ ![X 1, X 0] (A i), bind₁ ![X 1, X 0 - X 1] (Q i)], ?_, ?_, ?_⟩
  · intro i v
    obtain ⟨δ, hB, hA, h1, h2⟩ := (hBA i).1
    have hsum : (X 0 + X 1 : MvPolynomial (Fin 2) (PFC p)).IsHomogeneous 1 := (isHomogeneous_X _ 0).add (isHomogeneous_X _ 1)
    have hg : ((X 0 + X 1 : MvPolynomial (Fin 2) (PFC p)) ^ p).IsHomogeneous p := by
      have h := hsum.pow p
      rwa [one_mul] at h
    have hg0 : (X 0 + X 1 : MvPolynomial (Fin 2) (PFC p)) ^ p ≠ 0 := by
      apply pow_ne_zero
      intro h
      have h' := congrArg (eval ![1, 0]) h
      simp at h'
    have multinomialAux_2 : (Q i).IsHomogeneous δ := by
      refine isHomogAux_82 hg hg0 ?_
      rw [← hQ i]
      have h3 := (isHomogeneous_X_pow (R := PFC p) (1 : Fin 2) p).mul hA
      have h4 := hB.mul redAux_15
      rw [add_comm δ p] at h4
      exact h3.sub h4
    fin_cases v
    · exact ⟨δ, hB, hA, h1, h2⟩
    · exact ⟨δ, (bindIsHomog_8 hB mvPolyIsHomog_39).neg, bindIsHomog_8 hA mvPolyIsHomog_39, h1, h2⟩
    · exact ⟨δ, (bindIsHomog_8 hB mvPolyIsHomog_11).neg, bindIsHomog_8 multinomialAux_2 mvPolyIsHomog_11, h1, h2⟩
  · intro S _ _ a b i v
    fin_cases v
    · rfl
    · change natDegreeLtDerivative (-bind₁ ![X 1, X 0] (B i)) (bind₁ ![X 1, X 0] (A i)) b a = natDegreeLtDerivative (B i) (A i) a b
      simp only [natDegreeLtDerivative, addZeroUnfold, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, aevalEq_604]
      ring
    · change natDegreeLtDerivative (-bind₁ ![X 1, X 0 - X 1] (B i)) (bind₁ ![X 1, X 0 - X 1] (Q i)) (a + b) a = natDegreeLtDerivative (B i) (A i) a b
      have haddAux := ((hframesAux S a b).1)
      have hF : (a.coeff 0 + b.coeff 0) ^ p = a.coeff 0 ^ p + b.coeff 0 ^ p := by
        have h := congrArg (aeval ![a.coeff 0, b.coeff 0]) isIntegralAux_184
        simpa using h
      have comapAlgebraMap_11 := congrArg (aeval ![a.coeff 0, b.coeff 0]) (hQ i)
      simp only [map_sub, map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at comapAlgebraMap_11
      simp only [natDegreeLtDerivative, addZeroUnfold, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, aevalEq_410,
        WittVector.add_coeff_zero, add_sub_cancel_left, haddAux]
      linear_combination (-(aeval ![a.coeff 0, b.coeff 0] (B i)) * a.coeff 1) * hF - a.coeff 0 ^ p * comapAlgebraMap_11
  · intro a b hu
    by_contra hNeA
    push_neg at hNeA
    have ha : IsUnit a := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu)
    have hb : IsUnit b := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
    have hab : IsUnit (a + b) := isUnit_of_mul_isUnit_right hu
    have ha0 : a.coeff 0 ≠ 0 := (ha.map (WittVector.constantCoeff (p := p) (R := PFC p))).ne_zero
    have hb0Aux : b.coeff 0 ≠ 0 := (hb.map (WittVector.constantCoeff (p := p) (R := PFC p))).ne_zero
    have hAlgebraMapNeHv : a.coeff 0 + b.coeff 0 ≠ 0 := by
      have h := (hab.map (WittVector.constantCoeff (p := p) (R := PFC p))).ne_zero
      rwa [WittVector.constantCoeff_apply, WittVector.add_coeff_zero] at h
    have e0 := hNeA 0
    have e1 := hNeA 1
    simp only [natDegreeLtDerivative, Matrix.cons_val_zero] at e0 e1
    have hRangeNotMem := congrArg (aeval ![a.coeff 0, b.coeff 0]) hdetAux
    simp only [map_sub, map_mul, map_pow, map_add, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Algebra.algebraMap_self, RingHom.id_apply] at hRangeNotMem
    have hz : a.coeff 0 ^ p * b.coeff 0 ^ p * c * (a.coeff 0 + b.coeff 0) ^ p = 0 := by
      linear_combination (aeval ![a.coeff 0, b.coeff 0] (B 1)) * e0 - (aeval ![a.coeff 0, b.coeff 0] (B 0)) * e1 - (a.coeff 0 ^ p * b.coeff 0 ^ p) * hRangeNotMem
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hb0Aux)) hc) (pow_ne_zero _ hAlgebraMapNeHv) hz
end Arithmetic.Flat.SlopeTwoReduction
end
end

section -- P.M40540
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open APF NumberField modularCard Arithmetic.AllDegreesForm Module
open Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond.IdealBirationalCond (houseBound houseLeB logBound_21)
namespace NumFieldInfinitePlaceCond_26
/-- 改写后证明 x ≤ Real.exp (Real.posLog x)。 -/ private lemma xLeExp_4 {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.exp (Real.posLog x) := by
  rw [Real.posLog_eq_log_max_one hx, Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _
end NumFieldInfinitePlaceCond_26
open NumFieldInfinitePlaceCond_26 in
/-- 逐步推得条件 ArithFlatCond_10。 -/ theorem hfinCompHu : ArithFlatCond_10 := by
  intro hfinComp F _ _ Φ _ y u N b hu hb
  have hu' : (u : F) ≠ 0 := by exact_mod_cast hu
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hb0Aux : 0 ≤ (Fintype.card Φ : ℝ) * b := by
    rcases isEmpty_or_nonempty Φ with hΦ | ⟨⟨f⟩⟩
    · simp
    · refine mul_nonneg (Nat.cast_nonneg _) ?_
      have h0 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v (y f : F)) :=
        Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
      have h1 := hb f
      exact le_of_mul_le_mul_left (by linarith : finrank ℚ F * (0 : ℝ) ≤ finrank ℚ F * b) hd
  set A : ℝ := varLocalHeight u + Fintype.card Φ * b with hAEqAdd
  have hA : 0 ≤ A := add_nonneg (modularCard.valueNonneg_7 u) hb0Aux
  set s : InfinitePlace F → ℝ := fun w => ∑ f, Real.posLog (w (y f : F)) with hsdef
  have hs : ∀ w, 0 ≤ s w := fun w => Finset.sum_nonneg fun f _ => Real.posLog_nonneg
  set rangeFilter : InfinitePlace F → ℝ := fun w => Real.exp (A - s w)
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F := FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (u : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have hmult : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hS : ∑ w : InfinitePlace F, (w.mult : ℝ) * s w ≤ Fintype.card Φ * (finrank ℚ F * b) := by
    simp only [hsdef, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _f : Φ, finrank ℚ F * b := Finset.sum_le_sum fun f _ => hb f
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, rangeFilter w ^ w.mult := by
    have e : ((FractionalIdeal.absNorm I : ℚ) : ℝ) = ∏ w : InfinitePlace F, w (u : F) ^ w.mult := by
      rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
    have hexpAux : ∏ w : InfinitePlace F, rangeFilter w ^ w.mult = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * (A - s w)) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul]
    have hlinAux : ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - s w) = finrank ℚ F * A - ∑ w : InfinitePlace F, (w.mult : ℝ) * s w := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmult]
    rw [e, hexpAux, hlinAux]
    calc ∏ w : InfinitePlace F, w (u : F) ^ w.mult ≤ ∏ w : InfinitePlace F, Real.exp (varLocalHeight u) ^ w.mult := by
          refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (AbsoluteValue.nonneg _ _) _) fun w _ => ?_
          refine pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) ?_ _
          rw [varLocalHeight, Real.exp_log (lt_max_of_lt_left one_pos)]
          exact (houseBound w _).trans (le_max_right _ _)
      _ = Real.exp (finrank ℚ F * varLocalHeight u) := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have : finrank ℚ F * A = finrank ℚ F * varLocalHeight u + Fintype.card Φ * (finrank ℚ F * b) := by
            rw [hAEqAdd]; ring
          linarith
  obtain ⟨t, ht, aevalAux_80⟩ := hfinComp F I rangeFilter hI0 (fun w => Real.exp_pos _) hnorm (mixedEmbedding F (-(N : F)))
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp ht
  set a : 𝓞 F := (N : 𝓞 F) + c * u
  have hw : ∀ w : InfinitePlace F, w (a : F) ≤ finrankExp F * rangeFilter w := by
    intro w
    have h := aevalAux_80 w
    rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
    have e : (a : F) = -(-(N : F) - c • (u : F)) := by
      rw [Algebra.smul_def]
      change algebraMap (𝓞 F) F ((N : 𝓞 F) + c * u) = -(-(N : F) - algebraMap (𝓞 F) F c * algebraMap (𝓞 F) F u)
      rw [map_add, map_mul, map_intCast]
      ring
    calc w (a : F) = w (-(N : F) - c • (u : F)) := by rw [e]; exact w.1.map_neg _
      _ ≤ _ := h
  obtain ⟨-, coeffFinsupp_4, -⟩ := Arithmetic.AllDegreesForm.FpDual.Data.finrankBoundValueNonneg F
  have hμ : 0 < finrankExp F := by linarith
  have hB1 : 1 ≤ finrankExp F * Real.exp A := by
    have : 1 ≤ Real.exp A := Real.one_le_exp hA
    nlinarith
  have diffExp : Real.log (finrankExp F * Real.exp A) ≤ varLocalHeight u + Fintype.card Φ * b + Real.log (3 * finrankExp F) := by
    rw [Real.log_mul hμ.ne' (Real.exp_pos _).ne', Real.log_exp]
    have : Real.log (finrankExp F) ≤ Real.log (3 * finrankExp F) := Real.log_le_log hμ (by linarith)
    linarith
  have cplx7 : ∀ w, rangeFilter w ≤ Real.exp A := fun w => Real.exp_le_exp.mpr (by linarith [hs w])
  refine ⟨c, ?_, fun f => ?_⟩
  · refine (logBound_21 hB1 (houseLeB fun w => ?_)).trans diffExp
    exact (hw w).trans (mul_le_mul_of_nonneg_left (cplx7 w) hμ.le)
  · refine (logBound_21 hB1 (houseLeB fun w => ?_)).trans diffExp
    have e : ((a * y f : 𝓞 F) : F) = (a : F) * (y f : F) := by push_cast; ring
    rw [e, map_mul]
    have hy0 : 0 ≤ w (y f : F) := AbsoluteValue.nonneg _ _
    have hsfImpl : Real.posLog (w (y f : F)) ≤ s w := Finset.single_le_sum (f := fun g => Real.posLog (w (y g : F))) (fun g _ => Real.posLog_nonneg)
        (Finset.mem_univ f)
    have h1 : rangeFilter w * w (y f : F) ≤ Real.exp A := by
      calc rangeFilter w * w (y f : F) ≤ Real.exp (A - Real.posLog (w (y f : F))) * Real.exp (Real.posLog (w (y f : F))) :=
            mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (xLeExp_4 hy0) hy0 (Real.exp_pos _).le
        _ = Real.exp A := by rw [← Real.exp_add]; ring_nf
    calc w (a : F) * w (y f : F) ≤ finrankExp F * rangeFilter w * w (y f : F) := mul_le_mul_of_nonneg_right (hw w) hy0
      _ = finrankExp F * (rangeFilter w * w (y f : F)) := by ring
      _ ≤ finrankExp F * Real.exp A := mul_le_mul_of_nonneg_left h1 hμ.le
end Arithmetic.Flat
end
end

section -- P.M65944
noncomputable section
namespace Arithmetic.Flat
namespace ArithFlatCond_5
open NumberField IsDedekindDomain Module MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.AllDegreesForm.FpDual.Data (logAux_25)
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 选取 u 使 u ≠ 0。 -/ theorem uNeIdeal_4 (hB : NumFieldFractionalIdealCond) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = I * m ∧ (∀ w : InfinitePlace F, house (u : F) ≤ 3 * w (u : F)) ∧
      varLocalHeight u ≤ logAux_25 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F ∧ 0 < Ideal.absNorm m ∧
      Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * logAux_25 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ finrankExp F := (Arithmetic.AllDegreesForm.FpDual.Data.finrankBoundValueNonneg F).2.1
  have hIdealEqPosOfNeZero_2 : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hN : (0 : ℝ) < Ideal.absNorm I := Nat.cast_pos.2 hIdealEqPosOfNeZero_2
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm I := Nat.one_le_cast.2 hIdealEqPosOfNeZero_2
  set t : ℝ := (Ideal.absNorm I : ℝ) ^ ((1 : ℝ) / finrank ℚ F) with adicAbvAddLeMax_2
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have ht1Aux : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  have htd : t ^ finrank ℚ F = Ideal.absNorm I := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  obtain ⟨v, hSupportEqBy_2, hw⟩ := hB F (I : FractionalIdeal (𝓞 F)⁰ F) (fun _ => t)
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) (fun _ => ht) (by
      rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, htd]; simp)
  obtain ⟨u, hIntegerEq_2, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hSupportEqBy_2
  have hw1 : ∀ w : InfinitePlace F, 1 ≤ w (u : F) := fun w =>
    le_trans (by nlinarith) (hw w).1
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := hw1 (Classical.arbitrary _)
    norm_num at this
  have hupAux : ∀ w : InfinitePlace F, w (u : F) ≤ 3 * finrankExp F * t := fun w => (hw w).2
  have hB1 : 1 ≤ 3 * finrankExp F * t := by nlinarith
  have hLogEq_5 : Real.log (3 * finrankExp F * t) = logAux_25 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F := by
    rw [Real.log_mul (by positivity) ht.ne', adicAbvAddLeMax_2, Real.log_rpow hN, Arithmetic.AllDegreesForm.FpDual.Data.logAux_25]
    ring
  have hh : house (u : F) ≤ 3 * finrankExp F * t := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (u : F)) φ = φ (u : F) := by simp
    rw [e1]
    have := hupAux (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  have hspImpl : Ideal.span {u} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 hIntegerEq_2
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 hspImpl
  have hubAux : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact hubAux (by rw [hm, Ideal.mul_bot])
  have hMatrixBound_9 : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  refine ⟨u, m, hu0, hm, fun w => ?_, hLogEq_5 ▸ Arithmetic.AllDegreesForm.FpDual.Data.NumFieldLogCond_4.logBound_238 u hB1 hupAux, hMatrixBound_9, ?_⟩
  · have := (hw w).1
    nlinarith
  have hnorm := Arithmetic.AllDegreesForm.FpDual.Data.NumFieldLogCond_4.idealLeFinrank u hupAux
  rw [hm, map_mul, Nat.cast_mul, mul_pow, htd] at hnorm
  have hm' : (Ideal.absNorm m : ℝ) ≤ (3 * finrankExp F) ^ finrank ℚ F := by
    rw [mul_comm] at hnorm
    exact le_of_mul_le_mul_right (by linarith) hN
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc Real.log (Ideal.absNorm m : ℝ) ≤ Real.log ((3 * finrankExp F) ^ finrank ℚ F) := Real.log_le_log (Nat.cast_pos.2 hMatrixBound_9) hm'
    _ = finrank ℚ F * logAux_25 F := by rw [Real.log_pow, Arithmetic.AllDegreesForm.FpDual.Data.logAux_25]
/-- 改写后证明左端表达式等于 finrank ℚ F * logNorm x。 -/ theorem logEq_33 (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) = finrank ℚ F * logNorm x := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  exact Arithmetic.AllDegreesForm.FpDual.Data.NumFieldNormFinrankCond.logEqFinrank x hx
/-- 改写后证明 (0 : ℝ) < Ideal.absNorm (Ideal.span {x})。 -/ theorem idealStrictBound_2 (x : 𝓞 F) (hx : x ≠ 0) : (0 : ℝ) < Ideal.absNorm (Ideal.span {x}) := by
  refine Nat.cast_pos.2 (Nat.pos_of_ne_zero ?_)
  rw [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  exact hx
/-- 改写后证明绝对范数的归属条件。 -/ theorem logEqHeightOneSpectrum (S : Finset (HeightOneSpectrum (𝓞 F))) (e : HeightOneSpectrum (𝓞 F) → ℕ) {Δ Θ : 𝓞 F}
    (hΔ : Δ ≠ 0) (hΘ : Θ ≠ 0) : Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S, w.asIdeal ^ e w)) : ℝ) =
      finrank ℚ F * logNorm Δ + (finrank ℚ F * logNorm Θ + ∑ w ∈ S, (e w : ℝ) * eNNRealLeMetric w) := by
  have hw : ∀ w : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm w.asIdeal := fun w =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot))
  have hP : (Ideal.absNorm (∏ w ∈ S, w.asIdeal ^ e w) : ℝ) = ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ^ e w := by
    rw [map_prod, Nat.cast_prod]
    exact Finset.prod_congr rfl fun w _ => by rw [map_pow, Nat.cast_pow]
  have hPosOfMulPosRightEq : (0 : ℝ) < ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ^ e w := Finset.prod_pos fun w _ => pow_pos (hw w) _
  rw [map_mul, map_mul, Nat.cast_mul, Nat.cast_mul, hP, Real.log_mul (idealStrictBound_2 Δ hΔ).ne' (mul_pos (idealStrictBound_2 Θ hΘ) hPosOfMulPosRightEq).ne',
    Real.log_mul (idealStrictBound_2 Θ hΘ).ne' hPosOfMulPosRightEq.ne', logEq_33 Δ hΔ, logEq_33 Θ hΘ, Real.log_prod (fun w _ => (pow_pos (hw w) _).ne')]
  congr 2
  exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]; rfl
/-- 构造满足代入值条件的 e。 -/ theorem heightOneSpectrumEqFilter {n k : ℕ} {ι κ Φ Ψ : Type} (c : UniformlyEncardCond F n k ι κ Φ Ψ) :
    ∃ (e : HeightOneSpectrum (𝓞 F) → ℕ) (S' : Finset (HeightOneSpectrum (𝓞 F))),
      (∀ v, e v = c.up v - valIdL v (aeval c.z (c.Λ (c.fin v)))) ∧ S' = c.S.filter (fun v => 0 < e v) := ⟨_, _, fun _ => rfl, rfl⟩
end ArithFlatCond_5
open NumberField IsDedekindDomain Module MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.AllDegreesForm.FpDual.Data (logAux_25)
open ArithFlatCond_5 in
/-- 逐步推得条件 ArithFlatCond_5。 -/ theorem arithmeticAllDegreesForm_64 : ArithFlatCond_5 := by
  intro hB hR F _ _ ι κ Φ Ψ _ n k c Δ Θ hΔ hΘ hθ hdivAux
  classical
  have hC := Arithmetic.AllDegreesForm.FpDual.Data.finrankBoundValueNonneg F
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ finrankExp F := hC.2.1
  have hclAux : 0 ≤ logAux_25 F := by
    unfold Arithmetic.AllDegreesForm.FpDual.Data.logAux_25; exact Real.log_nonneg (by linarith)
  have hLogNonnegEq_2 : 0 ≤ varLocalHeight Δ := Real.log_nonneg (le_max_left _ _)
  have hLe_81 : logAux_25 F + varLocalHeight Δ ≤ c.θ / 4 := by
    unfold Arithmetic.AllDegreesForm.FpDual.Data.logAux_25; linarith
  have hValuePos_26 : 0 ≤ c.θ := by linarith
  have hΛ : ∀ f, aeval c.z (c.Λ f) ≠ 0 := fun f => (c.lead f).2.1
  have hENNRealGt : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ eNNRealLeMetric v := fun v => Real.log_natCast_nonneg _
  obtain ⟨e, S', he, hS'⟩ := heightOneSpectrumEqFilter c
  have hHSEq_2 : S' ⊆ c.S := hS' ▸ Finset.filter_subset _ _
  have hε : ∀ v ∈ S', ∃ ε : 𝓞 F, 1 - ε ∈ v.asIdeal ^ e v ∧ (∀ w ∈ S', w ≠ v → ε ∈ w.asIdeal ^ e w) ∧
      ∀ y ∈ v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {aeval c.z (c.Λ (c.fin v))}) + e v),
        ε * y ∈ Ideal.span {aeval c.z (c.Λ (c.fin v))} * ∏ w ∈ S', w.asIdeal ^ e w := fun v hvAux => asIdealMembership_6 S' e hvAux (hΛ _)
  choose! ε hSubMemPow hε2 hPowEqMinLeRight using hε
  have hP1 : 1 - ∑ v ∈ S', ε v ∈ ∏ w ∈ S', w.asIdeal ^ e w := sumMemAsIdeal S' e ε hSubMemPow hε2
  have hP0 : (∏ w ∈ S', w.asIdeal ^ e w) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact w.ne_bot)
  have hIdealEqBot : ∀ x : 𝓞 F, x ≠ 0 → Ideal.span {x} ≠ ⊥ := fun x hx => by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hI₁ : Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot] at hP0 ⊢
    refine mul_ne_zero ?_ (mul_ne_zero ?_ hP0)
    · rw [Ideal.zero_eq_bot]; exact hIdealEqBot Δ hΔ
    · rw [Ideal.zero_eq_bot]; exact hIdealEqBot Θ hΘ
  obtain ⟨U, m, hU0Aux, measurableSetAux_34, hFlat_2, hUSubsetIcc, hm0, _⟩ := uNeIdeal_4 hB _ hI₁
  have hm : m ≠ ⊥ := by
    intro h; rw [h, Ideal.absNorm_bot] at hm0; exact lt_irrefl _ hm0
  have hI₂ : Ideal.span {Δ} ^ 2 * m ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot] at hm ⊢
    refine mul_ne_zero (pow_ne_zero _ ?_) hm
    rw [Ideal.zero_eq_bot]; exact hIdealEqBot Δ hΔ
  obtain ⟨M, m₂, hM0Aux, monicAux_38, _, hHlist, _, _⟩ := uNeIdeal_4 hB _ hI₂
  have hIdeal11 : M ∈ Ideal.span {Δ} ^ 2 * m := (Ideal.span_singleton_le_iff_mem _).1 (monicAux_38 ▸ Ideal.mul_le_left)
  have hUmemImpl : U ∈ Ideal.span {Δ} := (Ideal.span_singleton_le_iff_mem _).1 (measurableSetAux_34 ▸ (Ideal.mul_le_left.trans Ideal.mul_le_left))
  have hIdealEq_44 : Δ ∣ U := Ideal.mem_span_singleton.1 hUmemImpl
  have hIdealEq_13 : Δ ∣ M := Ideal.mem_span_singleton.1 ((Ideal.mul_le_left.trans (Ideal.pow_le_self two_ne_zero)) hIdeal11)
  have hZeroEqBot_2 := logEqHeightOneSpectrum S' e hΔ hΘ
  have hArithEq_22 := Arithmetic.AllDegreesForm.FpDual.Data.finrankFinrankPos_5 F Δ Δ hΔ hΔ
  have hArithEq_33 := Arithmetic.AllDegreesForm.FpDual.Data.finrankFinrankPos_5 F Θ Θ hΘ hΘ
  have hLogBound_59 : Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) : ℝ) ≤ finrank ℚ F * logNorm U := by
    have hsplit : (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) * m) : ℝ) =
        Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) * Ideal.absNorm m := by
      rw [map_mul Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) m, Nat.cast_mul]
    rw [← logEq_33 U hU0Aux, measurableSetAux_34, hsplit, Real.log_mul (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff]))).ne'
        (Nat.cast_pos.2 hm0).ne']
    linarith [Real.log_natCast_nonneg (Ideal.absNorm m)]
  have hFinrankEqBy_26 : ∑ w ∈ S', (e w : ℝ) * eNNRealLeMetric w ≤ finrank ℚ F * (k ^ 3 * c.θ) := by
    have h1 : ∑ w ∈ S', (e w : ℝ) * eNNRealLeMetric w ≤ ∑ w ∈ c.S, (c.up w : ℝ) * eNNRealLeMetric w := by
      refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (hENNRealGt w)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hHSEq_2 fun w _ _ => mul_nonneg (Nat.cast_nonneg _) (hENNRealGt w))
      rw [he w]; exact_mod_cast Nat.sub_le _ _
    have h2 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * |c.V v| := Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    linarith [c.bounded]
  have hNormFinrankEq : logNorm Δ ≤ varLocalHeight Δ := hArithEq_22.2.1
  refine ⟨U, M, hU0Aux, hM0Aux, hIdealEq_44, hIdealEq_13, ?_, hFlat_2, ?_, ?_, fun x => ?_⟩
  ·
    have h1 : Real.log (Ideal.absNorm (Ideal.span {Δ} ^ 2 * m) : ℝ) ≤ 2 * (finrank ℚ F * varLocalHeight Δ) + finrank ℚ F * logAux_25 F := by
      rw [map_mul, map_pow, Nat.cast_mul, Nat.cast_pow, Real.log_mul (pow_pos (idealStrictBound_2 Δ hΔ) 2).ne'
        (Nat.cast_pos.2 hm0).ne', Real.log_pow, logEq_33 Δ hΔ]
      push_cast
      nlinarith [(by assumption : Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * logAux_25 F)]
    have h2 : Real.log (Ideal.absNorm (Ideal.span {Δ} ^ 2 * m) : ℝ) / finrank ℚ F ≤ 2 * varLocalHeight Δ + logAux_25 F := by
      rw [div_le_iff₀ hd]; linarith
    linarith
  ·
    have h1 : Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) : ℝ) /
        finrank ℚ F ≤ varLocalHeight Δ + logNorm Θ + k ^ 3 * c.θ := by
      rw [div_le_iff₀ hd, hZeroEqBot_2]; nlinarith
    nlinarith
  ·
    have h1 : ∑ v ∈ c.S, ((c.up v : ℝ) - valIdL v (aeval c.z (c.Λ (c.fin v)))) * eNNRealLeMetric v ≤ ∑ w ∈ S', (e w : ℝ) * eNNRealLeMetric w := by
      rw [hS', Finset.sum_filter_of_ne (fun v _ h => Nat.pos_of_ne_zero fun h0 => h (by rw [h0]; simp))]
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (hENNRealGt v)
      rw [he v, sub_le_iff_le_add]
      exact_mod_cast le_tsub_add
    nlinarith [hArithEq_22.1]
  ·
    have hAevalEq_56 : ∀ f, ∃ θ' : 𝓞 F, Θ = aeval c.z (c.Λ f) * θ' := fun f =>
      (Finset.dvd_prod_of_mem (fun g => aeval c.z (c.Λ g)) (Finset.mem_univ f)).trans hdivAux
    choose θ' hIcoMem using hAevalEq_56
    have hkeyAux : Ideal.span {Δ * U} = (Ideal.span {Δ} ^ 2 * m) * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) := by
      rw [← Ideal.span_singleton_mul_span_singleton, measurableSetAux_34]; ring
    have hmemU : ∀ y ∈ Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w, Δ * U ∣ M * y := fun y hy => by
      rw [← Ideal.mem_span_singleton, hkeyAux]; exact Ideal.mul_mem_mul hIdeal11 hy
    have h0 : Δ * U ∣ M * Θ * x * (1 - ∑ v ∈ S', ε v) := by
      have : M * Θ * x * (1 - ∑ v ∈ S', ε v) = M * (Θ * (x * (1 - ∑ v ∈ S', ε v))) := by ring
      rw [this]
      exact hmemU _ (Ideal.mem_span_singleton_mul.2 ⟨_, Ideal.mul_mem_left _ x hP1, rfl⟩)
    obtain ⟨a, ha⟩ := h0
    have hOneBound_30 : ∀ v ∈ S', ∀ ψ ∈ c.use (c.fin v), Δ * U ∣ M * θ' (c.fin v) * x * ε v * aeval c.z (c.μ (c.fin v) ψ) := by
      intro v hvAux ψ hψ
      have hvSAux : v ∈ c.S := hHSEq_2 hvAux
      have htRank : 0 < e v := by
        have hv' : v ∈ c.S.filter (fun v => 0 < e v) := hS' ▸ hvAux
        exact (Finset.mem_filter.1 hv').2
      have hupAux : valIdL v (aeval c.z (c.Λ (c.fin v))) + e v = c.up v := by
        have := he v; omega
      have valuationEvalSubring : aeval c.z (c.μ (c.fin v) ψ) ∈ v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {aeval c.z (c.Λ (c.fin v))}) + e v) := by
        show _ ∈ v.asIdeal ^ (valIdL v (aeval c.z (c.Λ (c.fin v))) + e v)
        rw [hupAux]; exact c.finite v hvSAux ψ hψ
      obtain ⟨π, hπ, hSumAlgEquivEq⟩ := Ideal.mem_span_singleton_mul.1 (hPowEqMinLeRight v hvAux _ valuationEvalSubring)
      have : M * θ' (c.fin v) * x * ε v * aeval c.z (c.μ (c.fin v) ψ) = M * (Θ * (x * π)) := by
        rw [hIcoMem (c.fin v)]; linear_combination (-(M * θ' (c.fin v) * x)) * hSumAlgEquivEq
      rw [this]
      exact hmemU _ (Ideal.mem_span_singleton_mul.2 ⟨_, Ideal.mul_mem_left _ x hπ, rfl⟩)
    obtain ⟨B, hB⟩ : ∃ B : Φ → 𝓞 F, B = fun f => ∑ v ∈ S' with c.fin v = f, M * θ' (c.fin v) * x * ε v :=
      ⟨_, rfl⟩
    have hsum : ∑ f, aeval c.z (c.Λ f) * B f = ∑ v ∈ S', M * Θ * x * ε v := by
      calc ∑ f, aeval c.z (c.Λ f) * B f
          = ∑ f, ∑ v ∈ S' with c.fin v = f, aeval c.z (c.Λ (c.fin v)) * (M * θ' (c.fin v) * x * ε v) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [hB, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v hvAux => ?_
            rw [(Finset.mem_filter.1 hvAux).2]
        _ = ∑ v ∈ S', aeval c.z (c.Λ (c.fin v)) * (M * θ' (c.fin v) * x * ε v) := Finset.sum_fiberwise_of_maps_to (fun v _ => Finset.mem_univ _) _
        _ = _ := Finset.sum_congr rfl fun v _ => by rw [hIcoMem (c.fin v)]; ring
    have e1 : M * Θ * x = a * (Δ * U) + ∑ f, aeval c.z (c.Λ f) * B f := by
      rw [hsum, ← Finset.mul_sum]
      linear_combination ha
    have hZeroEqBot : ∀ f, Δ ∣ B f := fun f => by
      rw [hB]; exact Finset.dvd_sum fun v _ => ((hIdealEq_13.mul_right _).mul_right _).mul_right _
    have hMulLeB_3 : ∀ f, ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ) := by
      intro f ψ hψ
      rw [hB]; dsimp only
      rw [Finset.sum_mul]
      refine Finset.dvd_sum fun v hvAux => ?_
      obtain ⟨hv1, rfl⟩ := Finset.mem_filter.1 hvAux
      exact hOneBound_30 v hv1 ψ hψ
    have hMulNeMulNeZero_11 : Δ * U ≠ 0 := mul_ne_zero hΔ hU0Aux
    choose cf hcf using fun f => hR F (B f) (Δ * U) hMulNeMulNeZero_11
    refine ⟨Δ * a + ∑ f, cf f * Δ * aeval c.z (c.Λ f), fun f => B f - cf f * (Δ * U), ?_, ?_, fun f => ⟨?_, ?_, ?_⟩⟩
    · have e2 : ∑ f, (B f - cf f * (Δ * U)) * aeval c.z (c.Λ f) = ∑ f, aeval c.z (c.Λ f) * B f - (∑ f, cf f * Δ * aeval c.z (c.Λ f)) * U := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun f _ => by ring
      rw [e2, e1]; ring
    · exact dvd_add (dvd_mul_right _ _) (Finset.dvd_sum fun f _ => (dvd_mul_left Δ (cf f)).mul_right _)
    · exact dvd_sub (hZeroEqBot f) ((dvd_mul_right Δ U).mul_left _)
    · have hb1 : 1 ≤ finrankExp F * Real.exp (varLocalHeight Δ + varLocalHeight U) := by
        have hLogEq_25 : 0 ≤ varLocalHeight U := Real.log_nonneg (le_max_left _ _)
        have := Real.one_le_exp (add_nonneg hLogNonnegEq_2 hLogEq_25)
        nlinarith
      have hplAux : ∀ w : InfinitePlace F, w ((B f - cf f * (Δ * U) : 𝓞 F) : F) ≤ finrankExp F * Real.exp (varLocalHeight Δ + varLocalHeight U) := by
        intro w
        refine (hcf f w).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        refine (Arithmetic.AllDegreesForm.FpDual.Data.NumFieldLogCond_4.expBound_26 w (Δ * U)).trans ?_
        exact Real.exp_le_exp.2 ((Arithmetic.AllDegreesForm.FpDual.arithmeticAllDegreesForm_7 F Δ U).1)
      have h1 := Arithmetic.AllDegreesForm.FpDual.Data.NumFieldLogCond_4.logBound_238 _ hb1 hplAux
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at h1
      have h2 : Real.log (finrankExp F) ≤ logAux_25 F := by
        unfold Arithmetic.AllDegreesForm.FpDual.Data.logAux_25
        exact Real.log_le_log (by linarith) (by linarith)
      linarith
    · intro ψ hψ
      rw [sub_mul]
      exact dvd_sub (hMulLeB_3 f ψ hψ) ((dvd_mul_left (Δ * U) (cf f)).mul_right _)
end Arithmetic.Flat
end
end

section -- P.M11180
open scoped BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain
namespace MvPolyNatDegreeCond_2
variable {F : Type} [Field F] [NumberField F]
/-- 证明 idealAux_15 F ≠ ⊥。 -/ theorem botDistinct_2 : idealAux_15 F ≠ ⊥ := by
  have hD : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hR : (differentIdeal ℤ (𝓞 F)).radical ≠ ⊥ := fun h => hD (le_bot_iff.1 (h ▸ Ideal.le_radical))
  intro h
  rcases Ideal.mul_eq_bot.1 h with h | h
  · exact hD h
  · exact hR h
/-- 给出 Real.log (Ideal.absNorm (idealAux_15 F)) 的上界。 -/ theorem logLeFinrank_11 :
    Real.log (Ideal.absNorm (idealAux_15 F)) ≤ 2 * (finrank ℚ F * logRootDiscr F) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hDn : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (discr F).natAbs := NumberField.absNorm_differentIdeal (K := F) (𝒪 := 𝓞 F)
  have hNNRealEq : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)) := by
    rw [hDn]; exact Int.natAbs_pos.2 (discr_ne_zero F)
  have hR : Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical ≤ Ideal.absNorm (differentIdeal ℤ (𝓞 F)) :=
    Nat.le_of_dvd hNNRealEq (Ideal.absNorm_dvd_absNorm_of_le Ideal.le_radical)
  have hIdealEqPosOfNeZero : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical := Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact fun h => (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F)) (le_bot_iff.1 (h ▸ Ideal.le_radical)))
  have diffExp : Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F))) = finrank ℚ F * logRootDiscr F := by
    rw [logRootDiscr, hDn, Nat.cast_natAbs, Int.cast_abs, mul_div_cancel₀ _ hd.ne']
  unfold idealAux_15
  rw [map_mul, Nat.cast_mul, Real.log_mul (by exact_mod_cast hNNRealEq.ne') (by exact_mod_cast hIdealEqPosOfNeZero.ne'), diffExp]
  have : Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical) ≤ finrank ℚ F * logRootDiscr F := by
    rw [← diffExp]
    exact Real.log_le_log (by exact_mod_cast hIdealEqPosOfNeZero) (by exact_mod_cast hR)
  linarith
end MvPolyNatDegreeCond_2
open MvPolyNatDegreeCond_2 Arithmetic.AllDegreesForm.FpDual.Data.NumFieldInfinitePlaceCond_10 Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond.IdealBirationalCond in
/-- 用反证法证明条件 ArithCond_30。 -/ theorem arithmeticAllDegreesForm_17 : ArithCond_30 := by
  intro hB F _ _ x hx0 hx1
  have hP : Arithmetic.BinaryForms.NumFieldFinrankCond_40 := Arithmetic.BinaryForms.hySumAddDistrib Arithmetic.F.finrankCastPos_2
  obtain ⟨hByEq_16, coeffFinsupp_4, -⟩ := Arithmetic.AllDegreesForm.FpDual.Data.finrankBoundValueNonneg F
  obtain ⟨p, q, hq0Aux, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero hq0Aux
  have hxe : x = (p : F) / q := hx.symm
  subst hxe
  have hCardEq_5 : (q : F) ≠ 0 := by exact_mod_cast hq
  have hpF : (p : F) ≠ 0 := by
    intro h; apply hx0; rw [h, zero_div]
  have hSubDistinct_8 : (q : F) - p ≠ 0 := by
    intro h; apply hx1; rw [sub_eq_zero] at h; rw [h, div_self hpF]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < finrankExp F := by linarith
  have hRkE : 0 ≤ AbcStatement.ht ((p : F) / q) := by unfold AbcStatement.ht; positivity
  have hfsImpl : 0 ≤ logFinrank_4 2 F := by unfold logFinrank_4; positivity
  have hMPos : ∀ w : InfinitePlace F, 0 < max (w (p : F)) (w (q : F)) := fun w =>
    lt_max_of_lt_right (w.pos_iff.2 hCardEq_5)
  have pair27 := hP F p q hq
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  obtain ⟨N, hXEq_2⟩ : ∃ N : InfinitePlace F → ℝ, N = fun w => Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2 -
      Real.log (finrankExp F) - Real.log (max (w (p : F)) (w (q : F)))) := ⟨_, rfl⟩
  have hNM : ∀ w, finrankExp F * N w * max (w (p : F)) (w (q : F)) = Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2) := by
    intro w
    rw [hXEq_2]; dsimp only
    rw [Real.exp_sub (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2 - Real.log (finrankExp F)),
      Real.exp_sub (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2), Real.exp_log hμ, Real.exp_log (hMPos w)]
    have := (hMPos w).ne'
    field_simp
  have hprodA : ∏ w, N w ^ w.mult = Real.exp (finrank ℚ F * (logFinrank_4 2 F - 2 - Real.log (finrankExp F))) *
      ((Ideal.absNorm (Ideal.span {p, q}) : ℕ) : ℝ)⁻¹ := by
    rw [hXEq_2]
    calc ∏ w : InfinitePlace F, Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2 -
          Real.log (finrankExp F) - Real.log (max (w (p : F)) (w (q : F)))) ^ w.mult
        = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) * (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2 -
          Real.log (finrankExp F) - Real.log (max (w (p : F)) (w (q : F))))) := Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
      _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2 -
          Real.log (finrankExp F) - Real.log (max (w (p : F)) (w (q : F))))) := (Real.exp_sum _ _).symm
      _ = Real.exp (finrank ℚ F * (logFinrank_4 2 F - 2 - Real.log (finrankExp F)) - Real.log ((Ideal.absNorm (Ideal.span {p, q}) : ℕ) : ℝ)) := by
          congr 1
          simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hm]
          linarith
      _ = _ := by rw [Real.exp_sub, Real.exp_log (idealStrictBound_2 hq), div_eq_mul_inv]
  have hSneImpl : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := idealNeZero_5 hq
  have hJne : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (idealAux_15 F : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hSneImpl) (FractionalIdeal.coeIdeal_ne_zero.2 botDistinct_2)
  have hnorm : ((FractionalIdeal.absNorm ((Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
      (idealAux_15 F : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    rw [hprodA, map_mul, Rat.cast_mul, fractionalIdealEqIdeal, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
    have hpos : (0 : ℝ) < Ideal.absNorm (idealAux_15 F) := by
      exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact botDistinct_2)
    have hLogEq_23 : Real.log (finrankExp F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + logRootDiscr F := by
      unfold finrankExp
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp]
      push_cast; ring
    have hl2Aux : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hLdNonneg : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have key : 2 * logRootDiscr F ≤ logFinrank_4 2 F - 2 - Real.log (finrankExp F) := by
      rw [hLogEq_23]; unfold logFinrank_4; push_cast
      nlinarith [sq_nonneg (Real.log (finrank ℚ F))]
    have hle : ((Ideal.absNorm (idealAux_15 F) : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * (logFinrank_4 2 F - 2 - Real.log (finrankExp F))) := by
      rw [← Real.exp_log hpos]
      refine Real.exp_le_exp.2 (le_trans logLeFinrank_11 ?_)
      nlinarith [mul_le_mul_of_nonneg_left key hd.le]
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right hle (inv_nonneg.2 (Nat.cast_nonneg _)))
  obtain ⟨u, hu, hw⟩ := hB F _ N hJne (fun w => by rw [hXEq_2]; exact Real.exp_pos _) hnorm
  have hJSubsetIci : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (idealAux_15 F : FractionalIdeal (𝓞 F)⁰ F) *
      (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F) = (idealAux_15 F : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [mul_right_comm, inv_mul_cancel₀ hSneImpl, one_mul]
  have hmemS : ∀ y : 𝓞 F, y ∈ Ideal.span {p, q} → u * y ∈ (idealAux_15 F : FractionalIdeal (𝓞 F)⁰ F) := by
    intro y hy
    rw [← hJSubsetIci]
    exact FractionalIdeal.mul_mem_mul hu ((FractionalIdeal.mem_coeIdeal _).2 ⟨y, hy, rfl⟩)
  obtain ⟨a, hALeL, ha⟩ := (FractionalIdeal.mem_coeIdeal _).1 (hmemS p (Ideal.subset_span (by simp)))
  obtain ⟨c, hAlgebraMapLeT, hc⟩ := (FractionalIdeal.mem_coeIdeal _).1 (hmemS q (Ideal.subset_span (by simp)))
  have ha' : (a : F) = u * p := ha
  have hc' : (c : F) = u * q := hc
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hNpos : ∀ w, 0 < N w := fun w => by rw [hXEq_2]; exact Real.exp_pos _
  have hu0 : u ≠ 0 := by
    intro h0
    have := (hw w₀).1
    rw [h0, map_zero] at this
    nlinarith [hNpos w₀]
  have hU : ∀ w : InfinitePlace F, Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2) ≤
      w u * max (w (p : F)) (w (q : F)) ∧ w u * max (w (p : F)) (w (q : F)) ≤ 3 * Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2) := by
    intro w
    rw [← hNM w]
    exact ⟨mul_le_mul_of_nonneg_right (hw w).1 (hMPos w).le, by nlinarith [mul_le_mul_of_nonneg_right (hw w).2 (hMPos w).le]⟩
  have hwa : ∀ w : InfinitePlace F, w (a : F) = w u * w (p : F) := fun w => by rw [ha', map_mul]
  have hwc : ∀ w : InfinitePlace F, w (c : F) = w u * w (q : F) := fun w => by rw [hc', map_mul]
  have hMaxEq_52 : ∀ w : InfinitePlace F, max (w (a : F)) (w (c : F)) = w u * max (w (p : F)) (w (q : F)) :=
    fun w => by rw [hwa, hwc, mul_max_of_nonneg _ _ (apply_nonneg w u)]
  have hExpEq_97 : ∀ w : InfinitePlace F, w (a : F) ≤ 3 * Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2) :=
    fun w => le_trans (by rw [← hMaxEq_52]; exact le_max_left _ _) (hU w).2
  have hExpEq_90 : ∀ w : InfinitePlace F, w (c : F) ≤ 3 * Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2) :=
    fun w => le_trans (by rw [← hMaxEq_52]; exact le_max_right _ _) (hU w).2
  have hSubEq_27 : ((c - a : 𝓞 F) : F) = (c : F) - a := by push_cast; ring
  have hwb : ∀ w : InfinitePlace F, w ((c - a : 𝓞 F) : F) ≤ w (c : F) + w (a : F) := by
    intro w
    rw [hSubEq_27, sub_eq_add_neg]
    calc w ((c : F) + -(a : F)) ≤ w (c : F) + w (-(a : F)) := AbsoluteValue.add_le _ _ _
      _ = w (c : F) + w (a : F) := congrArg (w (c : F) + ·) (AbsoluteValue.map_neg w.1 (a : F))
  have hca : ∀ w : InfinitePlace F, w (c : F) ≤ w (a : F) + w ((c - a : 𝓞 F) : F) := by
    intro w
    have : (c : F) = (a : F) + ((c - a : 𝓞 F) : F) := by rw [hSubEq_27]; ring
    calc w (c : F) = w ((a : F) + ((c - a : 𝓞 F) : F)) := by rw [← this]
      _ ≤ _ := AbsoluteValue.add_le _ _ _
  have hValuePos_26 : 0 ≤ AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F := by linarith
  have he : Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F) =
      Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2) * (Real.exp 1 * Real.exp 1) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have he1 := Real.exp_one_gt_d9
  have hE0 := Real.exp_pos (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2)
  have h6Aux : 6 * Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2) ≤ Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F) := by
    have memComplSingletonIff_3 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) he1
    have hExpEq_16 : (6 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith [memComplSingletonIff_3]
    rw [he, mul_comm 6]; exact mul_le_mul_of_nonneg_left hExpEq_16 hE0.le
  have hlh : ∀ z : 𝓞 F, (∀ w : InfinitePlace F, w (z : F) ≤ 6 * Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2)) →
      varLocalHeight z ≤ AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F := by
    intro z hz
    have := logBound_21 (Real.one_le_exp hValuePos_26) (houseLeB fun w => (hz w).trans h6Aux)
    rwa [Real.log_exp] at this
  have hac : a + (c - a) = c := add_sub_cancel a c
  refine ⟨a, c - a, ⟨?_, ?_⟩, ⟨hALeL, Ideal.sub_mem _ hAlgebraMapLeT hALeL⟩, ⟨?_, ?_, ?_, ?_⟩, fun w => ?_⟩
  · rw [hac, hc', ha']
    field_simp
  · rw [hac]
    intro h
    have h' : ((a * (c - a) * c : 𝓞 F) : F) = 0 := by rw [h]; rfl
    have hNeA : u * p * (u * (q - p)) * (u * q) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hpF) (mul_ne_zero hu0 hSubDistinct_8)) (mul_ne_zero hu0 hCardEq_5)
    apply hNeA
    rw [← h']
    push_cast
    simp only [ha, hc, ha', hc']
    ring
  · exact hlh a fun w => by linarith [hExpEq_97 w]
  · exact hlh (c - a) fun w => by linarith [hwb w, hExpEq_97 w, hExpEq_90 w]
  · rw [hac]; exact hlh c fun w => by linarith [hExpEq_90 w]
  · linarith
  · have hE : Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 3) * 2 ≤ Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2) := by
      have : Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2) = Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 3) * Real.exp 1 := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      nlinarith [Real.exp_pos (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 3)]
    by_contra hlt
    push_neg at hlt
    have h1 := (max_lt_iff.1 hlt).1
    have h2 := (max_lt_iff.1 hlt).2
    have h3 := hca w
    have h4 := (hU w).1
    rw [← hMaxEq_52] at h4
    rcases le_max_iff.1 h4 with h5 | h5 <;> linarith
end Arithmetic.Flat.SlopeTwoReduction
end
end

section -- P.M37674
open scoped BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain
namespace NumFieldIdealCond
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明 Real.exp (Real.posLog x) = max 1 x。 -/ theorem expEqMax_2 {x : ℝ} (hx : 0 ≤ x) : Real.exp (Real.posLog x) = max 1 x := by
  rw [Real.posLog_eq_log_max_one hx, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
/-- 逐步推得 j ≤ Ideal.absNorm I。 -/ theorem jLeIdeal (v : HeightOneSpectrum (𝓞 F)) {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) {j : ℕ}
    (h : v.asIdeal ^ j ∣ I) : j ≤ Ideal.absNorm I := by
  have h2 : 2 ≤ Ideal.absNorm v.asIdeal := by
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
      rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
    omega
  have hpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have hd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd h)
  rw [map_pow] at hd
  have hle := Nat.le_of_dvd hpos hd
  calc j ≤ 2 ^ j := (Nat.lt_two_pow_self).le
    _ ≤ Ideal.absNorm v.asIdeal ^ j := Nat.pow_le_pow_left h2 j
    _ ≤ Ideal.absNorm I := hle
/-- 构造满足乘方条件的 z₀。 -/ theorem asIdealMembership_9 (S : Finset (HeightOneSpectrum (𝓞 F))) (c : HeightOneSpectrum (𝓞 F) → 𝓞 F)
    (e : HeightOneSpectrum (𝓞 F) → ℕ) {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) : ∃ z₀ : 𝓞 F, (∀ v ∈ S, z₀ - c v ∈ v.asIdeal ^ e v) ∧
      ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ I → z₀ ∈ v.asIdeal ^ j := by
  classical
  set T : Finset (HeightOneSpectrum (𝓞 F)) := S ∪ (Ideal.finite_factors hI).toFinset
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T) (fun v => v.asIdeal)
    (fun v => if v ∈ S then e v else Ideal.absNorm I) (fun v _ => v.prime)
    (fun v _ w _ hvw h => hvw (HeightOneSpectrum.ext h)) (fun v => if v.1 ∈ S then c v.1 else 0)
  refine ⟨y, fun v hvAux => ?_, fun v hvAux j hj => ?_⟩
  · have := hy v (Finset.mem_union_left _ hvAux)
    simpa [hvAux] using this
  · rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp
    · have hRangeNotMem : v.asIdeal ∣ I := dvd_trans (dvd_pow_self _ hpos.ne') hj
      have hmem : v ∈ T := Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hRangeNotMem)
      have := hy v hmem
      simp only [hvAux, if_false, sub_zero] at this
      exact Ideal.pow_le_pow_right (jLeIdeal v hI hj) this
/-- 给出 target 的逐点定义。 -/ def target (r : InfinitePlace F → ℝ) : mixedEmbedding.mixedSpace F :=
  (fun w => r w.1, fun w => (r w.1 : ℂ))
/-- 求出 mixedEmbedding.normAtPlace w (target r) 的等价表达式。 -/ theorem mixedEmbeddingEq_3 (r : InfinitePlace F → ℝ) (hr : ∀ w, 0 ≤ r w) (w : InfinitePlace F) :
    mixedEmbedding.normAtPlace w (target r) = r w := by
  rcases w.isReal_or_isComplex with hw | hw
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hw]
    simp [target, Real.norm_eq_abs, abs_of_nonneg (hr w)]
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex hw]
    simp only [target]
    exact Complex.norm_of_nonneg (hr w)
end NumFieldIdealCond
open NumFieldIdealCond in
set_option maxHeartbeats 500000 in
/-- 逐步推得条件 SubmonoidCondCond_2。 -/ theorem hfinCompIdeal : SubmonoidCondCond_2 := by
  intro hfinComp F _ _ S c e I η ν hI hsum
  classical
  obtain ⟨z₀, hSlice_2, hMixedEmbedding_2⟩ := asIdealMembership_9 S c e hI
  set J : Ideal (𝓞 F) := (∏ v ∈ S, v.asIdeal ^ e v) * I with hJdef
  have hvne : ∀ v : HeightOneSpectrum (𝓞 F), Ideal.absNorm v.asIdeal ≠ 0 := fun v => by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have hIneImpl : Ideal.absNorm I ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have hIdealEq_28 : (Ideal.absNorm J : ℝ) = (∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ e v) * Ideal.absNorm I := by
    rw [hJdef, map_mul, map_prod]
    push_cast
    simp [map_pow]
  have hIdealEqBy : (0 : ℝ) < Ideal.absNorm J := by
    rw [hIdealEq_28]
    refine mul_pos (Finset.prod_pos fun v _ => pow_pos ?_ _) ?_
    · exact_mod_cast Nat.pos_of_ne_zero (hvne v)
    · exact_mod_cast Nat.pos_of_ne_zero hIneImpl
  have hJne : J ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot] at hIdealEqBy
    simp at hIdealEqBy
  have hLog9 : Real.log (Ideal.absNorm J) = ∑ v ∈ S, e v * eNNRealLeMetric v + Real.log (Ideal.absNorm I) := by
    rw [hIdealEq_28, Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (by exact_mod_cast hvne v))
      (by exact_mod_cast hIneImpl), Real.log_prod (fun v _ => pow_ne_zero _ (by exact_mod_cast hvne v))]
    simp [Real.log_pow, eNNRealLeMetric]
  set N : InfinitePlace F → ℝ := fun w => Real.exp (ν - Real.posLog (w η)) with hXEq_2
  have hNpos : ∀ w, 0 < N w := fun w => Real.exp_pos _
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have hprodA : ∏ w, N w ^ w.mult = Real.exp (finrank ℚ F * ν - ∑ w : InfinitePlace F, w.mult * Real.posLog (w η)) := by
    calc ∏ w, N w ^ w.mult = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) * (ν - Real.posLog (w η))) := by simp only [hXEq_2, Real.exp_nat_mul]
      _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * (ν - Real.posLog (w η))) := by rw [Real.exp_sum]
      _ = _ := by
          congr 1
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
  have hnorm : ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm, hprodA]
    push_cast
    rw [← Real.exp_log hIdealEqBy]
    exact Real.exp_le_exp.2 (by linarith)
  have hμ : 0 < finrankExp F := by
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    unfold finrankExp; positivity
  set t := target fun w => 2 * finrankExp F * N w with ht
  have subIff_4 : ∀ w, mixedEmbedding.normAtPlace w t = 2 * finrankExp F * N w := fun w =>
    mixedEmbeddingEq_3 _ (fun w => by have := hNpos w; positivity) w
  obtain ⟨u, hu, hcov⟩ := hfinComp F (J : FractionalIdeal (𝓞 F)⁰ F) N
    (FractionalIdeal.coeIdeal_ne_zero.2 hJne) hNpos hnorm (t - mixedEmbedding F (z₀ : F))
  obtain ⟨u', hFractionalIdealMemCoeIdeal, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  set z : 𝓞 F := z₀ + u' with hz
  have hdiff : ∀ w, mixedEmbedding.normAtPlace w (t - mixedEmbedding F (z : F)) ≤ finrankExp F * N w := by
    intro w
    have := hcov w
    have e1 : t - mixedEmbedding F (z₀ : F) - mixedEmbedding F ((algebraMap (𝓞 F) F) u') = t - mixedEmbedding F (z : F) := by
      have hzcImpl : ((z : 𝓞 F) : F) = (z₀ : F) + algebraMap (𝓞 F) F u' := rfl
      rw [hzcImpl, map_add]; abel
    rwa [e1] at this
  have hlowAux : ∀ w : InfinitePlace F, finrankExp F * N w ≤ w (z : F) := by
    intro w
    have h1 := mixedEmbedding.normAtPlace_add_le w (t - mixedEmbedding F (z : F)) (mixedEmbedding F (z : F))
    rw [sub_add_cancel, subIff_4, mixedEmbedding.normAtPlace_apply] at h1
    linarith [hdiff w]
  have hupAux : ∀ w : InfinitePlace F, w (z : F) ≤ 3 * finrankExp F * N w := by
    intro w
    have h1 := mixedEmbedding.normAtPlace_add_le w t (-(t - mixedEmbedding F (z : F)))
    have e1 : t + -(t - mixedEmbedding F (z : F)) = mixedEmbedding F (z : F) := by abel
    rw [e1, mixedEmbedding.normAtPlace_neg, subIff_4, mixedEmbedding.normAtPlace_apply] at h1
    linarith [hdiff w]
  refine ⟨z, ?_, fun v hvAux => ?_, fun v hvAux j hj => ?_, fun w => ?_⟩
  · obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
    intro h0
    have := hlowAux w₀
    rw [h0] at this
    simp only [map_zero] at this
    nlinarith [hNpos w₀]
  · have hJvAux : J ≤ v.asIdeal ^ e v := by
      rw [hJdef]
      exact le_trans (Ideal.mul_le_left (I := ∏ v ∈ S, v.asIdeal ^ e v) (J := I))
        (Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun v => v.asIdeal ^ e v) hvAux))
    have : z - c v = (z₀ - c v) + u' := by rw [hz]; ring
    rw [this]
    exact Ideal.add_mem _ (hSlice_2 v hvAux) (hJvAux hFractionalIdealMemCoeIdeal)
  · exact Ideal.add_mem _ (hMixedEmbedding_2 v hvAux j hj) (Ideal.le_of_dvd hj (Ideal.mul_le_right hFractionalIdealMemCoeIdeal))
  · have hx : N w * max 1 (w η) = Real.exp ν := by
      rw [hXEq_2]; dsimp only
      rw [Real.exp_sub, expEqMax_2 (apply_nonneg w η), div_mul_cancel₀ _ (by positivity)]
    calc w (z : F) * max 1 (w η) ≤ 3 * finrankExp F * N w * max 1 (w η) := mul_le_mul_of_nonneg_right (hupAux w) (by positivity)
      _ = 3 * finrankExp F * Real.exp ν := by rw [mul_assoc, hx]
end Arithmetic.Flat.SlopeTwoReduction
end
end

section -- P.M74105
namespace Arithmetic.Flat.SlopeTwoReduction
namespace ModelNumFieldCond
/-- 由位置 j 和有界参数 e、k 给出不含平移的局部模型。 -/ private abbrev sub9 {r : ℕ} (j : Fin 3) (e' k : ℕ) (he : e' < r ^ 2) (hk : k < r ^ 3 + 1) : FrameTopSideSideData r :=
  Sum.inl (j, false, ⟨e', he⟩, ⟨k, hk⟩)
/-- 将参数的不等式代入该模型，得到符合误差要求的局部选择。 -/ private lemma fieldEqEqLog {r m δ y : ℕ} (j : Fin 3) (e' k : ℕ) (he : e' < r ^ 2) (hk : k < r ^ 3 + 1)
    (h1 : δ + 1 ≤ (e' + 1) * y) (h2 : y ≤ max m (δ + 1)) (h3 : k * y ≤ m)
    (h4 : r * max ((e' + 1) * y) (δ + 1 + m - k * y) ≤ r * min m 1 + (r + 2) * δ + m) :
    ∃ (f : FrameTopSideSideData r) (y : ℕ), f.fldE = j ∧ SignVec f m δ y ∧ r * logA f m δ y ≤ r * min m 1 + (r + 2) * δ + m :=
  ⟨sub9 j e' k he hk, y, rfl, ⟨rfl, h1, h2, h3⟩, h4⟩
/-- 若 r 倍的两项分别有同一上界，则 r 倍的最大值也有此上界。 -/ private lemma maxLeC_3 {r a b c : ℕ} (ha : r * a ≤ c) (hb : r * b ≤ c) : r * max a b ≤ c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha
end ModelNumFieldCond
open ModelNumFieldCond in
/-- 依据重数差和不同理想的指数选择模型及整数 y，控制 r 倍的局部误差。 -/ theorem powLePowRightMax : ModelNumFieldCond := by
  intro r m δ j hr
  have hr2Aux : 4 ≤ r ^ 2 := by nlinarith
  have hPowEqPowLePowRight_72 : r ^ 2 ≤ r ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hrrAux : r ≤ r ^ 2 := by nlinarith
  -- 按条件 hA 是否成立分支。
  by_cases hA : max (r ^ 2) (r * (δ + 1)) ≤ m
  ·
    have hm1 : r ^ 2 ≤ m := le_trans (le_max_left _ _) hA
    have hm2Aux : r * (δ + 1) ≤ m := le_trans (le_max_right _ _) hA
    have hCompletionEqEqUnfold : 0 < r := by omega
    have hdm := Nat.div_add_mod m r
    have hmodAux := Nat.mod_lt m hCompletionEqEqUnfold
    set q := m / r
    set s := m % r
    have hq : δ + 1 ≤ q := by
      by_contra hc; push_neg at hc
      have : r * q ≤ r * δ := Nat.mul_le_mul_left r (by omega)
      nlinarith
    have hminAux : min m 1 = 1 := by rw [min_eq_right]; nlinarith
    refine fieldEqEqLog (y := q) j 0 r (by nlinarith) (by nlinarith) (by omega) ?_ ?_ ?_
    · exact le_trans (by nlinarith) (le_max_left _ _)
    · nlinarith
    · rw [hminAux]
      have hsub : δ + 1 + m - r * q = δ + 1 + s := by omega
      rw [hsub]
      apply maxLeC_3
      · nlinarith
      · have : r * (δ + 1 + s) ≤ r * (δ + r) := Nat.mul_le_mul_left r (by omega)
        nlinarith
  by_cases hB : r ^ 2 ≤ δ
  ·
    push_neg at hA
    have hCompletionEqEqUnfold : 0 < r := by omega
    have distAux_13 := Nat.div_add_mod (δ + r) r
    have hModLtEq_2 := Nat.mod_lt (δ + r) hCompletionEqEqUnfold
    set y := (δ + r) / r
    have hryImpl : r * y ≤ δ + r := by omega
    have hAddEq_426 : δ + 1 ≤ r * y := by omega
    have hypos : 0 < y := by
      rcases Nat.eq_zero_or_pos y with h | h
      · rw [h] at hAddEq_426; omega
      · exact h
    have hmlt : m < r * (δ + 1) := by
      rcases lt_max_iff.mp hA with h | h
      · nlinarith
      · exact h
    have hdm := Nat.div_add_mod m y
    have hmodAux := Nat.mod_lt m hypos
    set q := m / y
    set s := m % y
    have hk : q < r ^ 3 + 1 := by
      by_contra hc; push_neg at hc
      have h1 : r ^ 3 * y ≤ q * y := Nat.mul_le_mul_right y (by omega)
      have h2 : r * (δ + 1) ≤ r * (r * y) := Nat.mul_le_mul_left r hAddEq_426
      have h3 : r * (r * y) = r ^ 2 * y := by ring
      have h4 : r ^ 2 * y ≤ r ^ 3 * y := Nat.mul_le_mul_right y hPowEqPowLePowRight_72
      have h5 : q * y ≤ m := by nlinarith
      omega
    refine fieldEqEqLog (y := y) j (r - 1) q (by omega) hk ?_ ?_ ?_ ?_
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]; exact hAddEq_426
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith
    · nlinarith
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
      have hsub : δ + 1 + m - q * y = δ + 1 + s := by
        have : q * y + s = m := by rw [mul_comm]; exact hdm
        omega
      rw [hsub]
      apply maxLeC_3
      · have h1 : r * (r * y) ≤ r * (δ + r) := Nat.mul_le_mul_left r hryImpl
        have h2 : r * (δ + r) = r * δ + r ^ 2 := by ring
        have h3 : (r + 2) * δ = r * δ + 2 * δ := by ring
        omega
      · have h1 : r * (δ + 1 + s) ≤ r * (δ + y) := Nat.mul_le_mul_left r (by omega)
        have h2 : r * (δ + y) = r * δ + r * y := by ring
        have h3 : (r + 2) * δ = r * δ + 2 * δ := by ring
        omega
  push_neg at hA hB
  have hPowEqBy_550 : m < r ^ 3 + 1 := by
    rcases lt_max_iff.mp hA with h | h
    · omega
    · have : r * (δ + 1) ≤ r * r ^ 2 := Nat.mul_le_mul_left r (by omega)
      have : r * r ^ 2 = r ^ 3 := by ring
      omega
  rcases Nat.eq_zero_or_pos m with hm | hm
  ·
    subst hm
    refine ⟨Sum.inl (j, true, ⟨δ, hB⟩, ⟨1, by omega⟩), 1, rfl, ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
    · simp [FrameTopSideSideData.e]
    · simp
    · simp [FrameTopSideSideData.shift, FrameTopSideSideData.e, FrameTopSideSideData.k]
    · simp only [logA, FrameTopSideSideData.shift, Sum.elim_inl, if_true]
      have h3 : (r + 2) * δ = r * δ + 2 * δ := by ring
      omega
  ·
    have hminAux : min m 1 = 1 := by rw [min_eq_right]; omega
    refine fieldEqEqLog (y := 1) j δ m hB hPowEqBy_550 (by omega) (by simp) (by omega) ?_
    rw [hminAux]
    apply maxLeC_3
    · nlinarith
    · have : δ + 1 + m - m * 1 = δ + 1 := by omega
      rw [this]; nlinarith
end Arithmetic.Flat.SlopeTwoReduction
end

section -- P.M91498
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH
open APF APF.Ultralimits RMA Arithmetic.E.InlH
variable {A : AGG} {d : ArakDeg A} {n : ℕ}
/-- 要求存在 K 使 Disjoint I K。 -/ def DisjointRenamingCond (I : Finset MAI) (g : sgEquiv) : Prop := ∃ K : Finset MAI, Disjoint I K ∧ Renaming g.1 K
/-- 用存在条件刻画与距离有关的性质。 -/ def SmBd2 (S : PrimesPmin d n) (I : Finset MAI) (y : A.M.F) (e m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∃ (Γ : Type) (E : MSS → Γ) (w : (A.res P).M.F), Indep E (ResGeo.smSz I) ∧
    (∀ h : sgEquiv, moveVar h E = E → h • w = w) ∧ dist (A.reduceFil P y) w ≤ e
/-- 要求存在满足距离条件的 w。 -/ def NatDegreeBddDegreeCond_2 (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → sm16) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∀ E : σ → MSS → ZMod ((P : ℕ) ^ n), ZMod2 ((P : ℕ) ^ n) F E p →
    ∃ w : (A.res P).M.F, (∀ h : sgEquiv, (∀ α, moveVar h (E α) = E α) → h • w = w) ∧ dist (A.reduceFil P y) w ≤ e
/-- 用存在条件刻画与模整数环有关的性质。 -/
def LeadInlCarrier (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset MAI) (F : σ → sm16) (g : sgEquiv) (p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∃ E : σ → MSS → ZMod ((P : ℕ) ^ n), ZMod2 ((P : ℕ) ^ n) F E p ∧ Indep (fun ω α => moveVar g⁻¹ (E α) ω) (ResGeo.smSz I)
/-- 将 box、inv 等组织成一组数据。 -/ structure SubgroupEquivBoxPminData (S : PrimesPmin d n) (I : Finset MAI) (Φ : A.M.F → ℝ) (a a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.SmH y → S.SmH z → Φ y + Φ z - μ ≤ Φ (APF.RMA.box y z)
  inv : ∀ (g : sgEquiv) (y : A.M.F), DisjointRenamingCond I g → S.SmH y → Φ y - a' * radius y.negShift ≤ Φ (g • y)
  le : ∀ y : A.M.F, S.SmH y → Φ y ≤ a * radius y.negShift
end Arithmetic.E.UnivFilterH
end
end

section -- P.M82468
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory
open APF APF.Ultralimits RMA
variable {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 将 g、one 等组织成一组数据。 -/ structure Datum (Z : σ → sm16) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ) (π' : ℝ) where
  g : Fin k → sgEquiv
  one : ∀ v, N v = 0 → g v = 1
  off : ∀ v, saMvP (submodAux_21 (g v) Z) (sm42 Z α γ 1 (N v)) π'
  E : AGG.SuppDeg A k
  exIsFac : ∀ v, E.exIsFac v = PrimesMass.exMvIdeal (N v)
  lab : ∀ v, E.z v = g v • y
  range : ∀ v, E.R v = ρ
  diteEqLeftConstEq : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H
namespace Datum
variable {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : Datum Z α γ y ρ k N H π')
/-- 以 F.E.rHBd (atTopElim s) 定义此量。 -/ def rHBd (s : ℤ × ℤ) : A.M.F := F.E.rHBd (atTopElim s)
/-- 要求 IsCoprime s.1 s.2 等条件。 -/ def SrLam (_F : Datum Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop := IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2
/-- 用对数定义 suppLeUniv。 -/ def suppLeUniv (_F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) : ℝ :=
  k * d.D y + S.c₀ * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))
end Datum
end Arithmetic.E.PminBigOperatorsTheory
end
end

section -- P.M42999
namespace Arithmetic.E.ValMvP
/-- 由 postCarrier_2 推出 PostCarrier。 -/ theorem bGt : PostCarrier :=
  postCarrier_2 wordFin matrixDet_16 hsSub_2 boundCondLogRel unfoldAct
    hnLog logLogNatCastNonneg_2 valueNonnegDegBound subBoundSub hUUnfold unfoldBoundCond submonoidAux_19
    submodHN_3
end Arithmetic.E.ValMvP
end

section -- P.M18306
namespace Arithmetic
/-- 由 G.cardEq_88 推出 ComputableMonotoneCond。 -/ theorem cardHne : ComputableMonotoneCond :=
  G.cardEq_88 (G.depHne G.depDepE) (G.dataAux_8 _)
    (G.depHalfPos _) (G.depSmall _) (B.cardOneDivPos _)
end Arithmetic
end

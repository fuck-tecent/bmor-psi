import Conjectures.Goldbach.AlreadSlopeTwo.ScaleBounds3
import Conjectures.Goldbach.AlreadSlopeTwo.IdealNorms
import Conjectures.Goldbach.AlreadSlopeTwo.RankComparison2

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

/-! 迭代多项式的消失条件，寻找使零空间中各式同时消失的素数。 分解理想的绝对范数，比较有限素位的对数和与无穷位的大小。 -/

section -- P.M02278
namespace Arithmetic.ConstTuple
/-- 由定义直接得到 arTuple4 0 M = 0。 -/ theorem valueEqZero_848 (M : ℕ) : arTuple4 0 M = 0 := rfl
/-- 求出 arTuple4 (l + 1) M 的等价表达式。 -/ theorem addEqPow_48 (l M : ℕ) : arTuple4 (l + 1) M = 2 * M + arTuple4 l (8 * (2 * M + 1) ^ 2) := rfl
/-- 借助整数运算证明乘方的比较关系。 -/ theorem powLePowLeftLe : ∀ (l M M' : ℕ), M ≤ M' → arTuple4 l M ≤ arTuple4 l M'
  | 0, M, M', _ => by simp [valueEqZero_848]
  | l + 1, M, M', h => by
    rw [addEqPow_48, addEqPow_48]
    have h1 : 8 * (2 * M + 1) ^ 2 ≤ 8 * (2 * M' + 1) ^ 2 := by
      have : 2 * M + 1 ≤ 2 * M' + 1 := by omega
      have := Nat.pow_le_pow_left this 2
      omega
    have h2 := powLePowLeftLe l _ _ h1
    omega
/-- 用多项式估计证明 arTuple4 l M ≤ arTuple4 (l + 1) M。 -/ theorem addBound_555 (l M : ℕ) : arTuple4 l M ≤ arTuple4 (l + 1) M := by
  rw [addEqPow_48]
  have h1 : M ≤ 8 * (2 * M + 1) ^ 2 := by nlinarith
  have h2 := powLePowLeftLe l _ _ h1
  omega
/-- 用归纳法证明 arTuple4 l M ≤ arTuple4 l' M。 -/ theorem reflLeRflLe (M l l' : ℕ) (h : l ≤ l') : arTuple4 l M ≤ arTuple4 l' M := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (addBound_555 _ M)
/-- 用多项式估计证明乘方的比较关系。 -/ theorem powBoundAux_1756 (a b : ℕ) : ∀ k : ℕ, 1 ≤ k → a ^ k + b ≤ (a + b) ^ k
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := powBoundAux_1756 a b (k + 1) (by omega)
    have e1 : a ^ (k + 2) = a ^ (k + 1) * a := pow_succ a (k + 1)
    have e2 : (a + b) ^ (k + 2) = (a + b) ^ (k + 1) * (a + b) := pow_succ (a + b) (k + 1)
    have h3 : (a ^ (k + 1) + b) * (a + b) ≤ (a + b) ^ (k + 1) * (a + b) := Nat.mul_le_mul_right _ ih
    have h4 : b ≤ b * b := Nat.le_mul_self b
    rw [e1, e2]
    nlinarith [Nat.zero_le (a ^ (k + 1) * b), Nat.zero_le (b * a)]
/-- 给出 8 * (8 * (2 * M + 1) ^ 2) + 8 + 2 * M 的上界。 -/ theorem powBoundAux_1366 (M : ℕ) : 8 * (8 * (2 * M + 1) ^ 2) + 8 + 2 * M ≤ (8 * M + 8) ^ 3 := by
  nlinarith [Nat.zero_le (M * M * M), Nat.zero_le (M * M), Nat.zero_le M]
/-- 借助整数运算证明乘方的比较关系。 -/ theorem powBoundAux_1659 : ∀ (l M : ℕ), arTuple4 l M ≤ (8 * M + 8) ^ (3 ^ l)
  | 0, M => by simp [valueEqZero_848]
  | l + 1, M => by
    rw [addEqPow_48]
    set X := 8 * (2 * M + 1) ^ 2 with hX
    have ih := powBoundAux_1659 l X
    have hk : 1 ≤ 3 ^ l := Nat.one_le_pow _ _ (by norm_num)
    have h1 : (8 * X + 8) ^ (3 ^ l) + 2 * M ≤ (8 * X + 8 + 2 * M) ^ (3 ^ l) := powBoundAux_1756 _ _ _ hk
    have h2 : (8 * X + 8 + 2 * M) ^ (3 ^ l) ≤ ((8 * M + 8) ^ 3) ^ (3 ^ l) := Nat.pow_le_pow_left (by rw [hX]; exact powBoundAux_1366 M) _
    have h3 : ((8 * M + 8) ^ 3) ^ (3 ^ l) = (8 * M + 8) ^ (3 ^ (l + 1)) := by
      rw [← pow_mul, pow_succ 3 l, Nat.mul_comm (3 ^ l) 3]
    omega
/-- 由 l 推出 MatrixIntermediateFieldCond_3。 -/ theorem powBoundLeTrans : MatrixIntermediateFieldCond_3 := by
  refine ⟨fun l l' M M' hl hM => ?_, powBoundAux_1659⟩
  exact le_trans (powLePowLeftLe l M M' hM) (reflLeRflLe M' l l' hl)
end Arithmetic.ConstTuple
end

section -- P.M56307
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
section hsAux_3
open WVD MvPolynomial
open scoped Polynomial
/-- 选取 H 使 H ≠ 0。 -/ theorem constantCoeffEqZero_8 (l M : ℕ) : ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, LocSm2 w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → PolyH w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ PolyH w (arTuple4 l M) H ∧
        ∀ τ, ConstSaturation rk τ → TopConst T τ → SuppFinsupp w s (τ P) → constantCoeff (τ H) = 0 := by
  -- 对 l 作归纳，分别处理初始情形与归纳步骤。
  induction l generalizing M with
  | zero =>
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    refine ⟨1, one_ne_zero, ?_, ?_⟩
    · simpa [arTuple4] using PolyH.C (w := w) 0 (1 : k)
    · intro τ _ _ h
      exfalso
      have h0 : ({v | rk v < 0} : Set σ) = ∅ := by simp
      rw [h0, supported_empty, Algebra.mem_bot] at hl
      obtain ⟨c, rfl⟩ := hl
      rw [AlgHom.commutes] at h
      have hc : c ≠ 0 := by rintro rfl; simp at hP
      have := h 0 (by simp [mem_support_iff, hc])
      simp at this
      omega
  | succ l ih =>
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    obtain ⟨H, U, P₁, r, hH, hAevalEqAlgebraMap_4, hPU, hSphereMembership_3, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [hPU, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at hPU; exact hP hPU
    have hN₁ := hN.actA hP hd
    have hl₁ := qMemSupp hl hP hd
    obtain ⟨Q, hPQ, polyH12, hQl, hQ⟩ := evalEqZero13 (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, lastAux_6, commuteAux_56, hs'', latticeCondM, castAux_96⟩ :=
      elim hT.hValuePos_10 hT.iEqJ hP₁ hPQ hl₁ hQl hN₁ polyH12 hs' hM'
    obtain ⟨H', hHAux, hMulVecMulVecEq, hHHHs⟩ := ih (8 * (2 * M + 1) ^ 2) hT R N' s' hR lastAux_6 commuteAux_56 hs'' latticeCondM
    refine ⟨H * H', mul_ne_zero hH hHAux, ?_, fun τ ht hc h => ?_⟩
    · show PolyH w (2 * M + arTuple4 l (8 * (2 * M + 1) ^ 2)) (H * H')
      exact hAevalEqAlgebraMap_4.mul hMulVecMulVecEq
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := hSphereMembership_3
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [hPU, map_mul] at h
      have h₁ := h.aAux hU
      rw [hHHHs τ ht hc (castAux_96 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]
end hsAux_3
section hsAux_4
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
/-- 用反证法证明 Q = 0。 -/ theorem qEqZero_4 (d n M : ℕ) : ∀ (p : ℕ) [Fact p.Prime], arTuple2 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : psIdl K fun _ : Fin d => n), 0 < θ → N ≤ M * θ → Q ∈ smDep p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arTuple2 d n M) → Q ∈ smDep4 _ K (wittVec2 p K ω) 1 θ) → Q = 0 := by
  intro p _ hAdjoinMembership K _ _ _ N θ Q hθ hN hQ hω
  have hMulEq_149 : arTuple4 (n * d) M < p := hAdjoinMembership
  by_contra hAevalGtElim
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have hNsImpl : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, hAevalEqAlgebraMap_4, hPeriodicEq_2⟩ := constantCoeffEqZero_8 (n * d) M (WVD.dep37 (p := p) (n := d) (k := K)) (rename ArFm.polyMvP3 Q) _ _
    (fun h => hAevalGtElim (rename_injective ArFm.polyMvP3 ArFm.injInr3 (by simpa using h)))
    (ArFm.renameMemSupp Q) (ArFm.renameA hQ) (Nat.succ_pos _) hNsImpl
  obtain ⟨H₀, rfl, hdegAux⟩ := WVD.LeNeZeroRenameEq.renameEqDeg hMulEq_149 hAevalEqAlgebraMap_4
  refine hH ?_
  rw [ArFm.gEqZero3 hMulEq_149 hdegAux fun ω h => ?_, map_zero]
  have h2 := hPeriodicEq_2 (WVD.trans (wittVec2 p K ω)) (WVD.suppToSubr _) (WVD.shiftGt4 _) (by
    rw [ArFm.rename4]
    exact ArFm.rename2 hθ (hω ω h))
  rw [WVD.constCoeff3, WVD.ev, aeval_rename] at h2
  simpa [Function.comp_def, wittVecE8, aeval_eq_eval] using h2
/-- 分情况证明条件 C2Impl。 -/ theorem coeffEq_3 : C2Impl := by
  unfold C2Impl
  intro d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn powerSeriesCoeff_13 hθ hN hQ hω z
  refine depEqZero2.2 fun I hI => ?_
  have hdegAux : D p K I Q ∈ smDep p dep K 1 N := depIffSupp.2 fun a ha =>
    (depIffSupp.1 (depMem I hQ) a ha).trans (sub_le_self _ (degNonneg (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arTuple2 d n M) →
      D p K I Q ∈ smDep4 dep K (wittVec2 p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => depIffSupp5.2 fun a ha => by
    have h1 := depIffSupp5.1 (depMem14 I (hω ω h)) a ha
    have h2 : idlEqP p (valLtOne2 T) a ≤ idlEqP p 1 a := suppLeSumLe (fun l => by unfold valLtOne2; split_ifs <;> simp) a
    linarith
  have h0 := qEqZero_4 d n M p hp K _ θ _ hθ hN (ArFm.depMemMul hn powerSeriesCoeff_13 hdegAux)
    fun ω h => ArFm.depMem17 hn ω (hind ω h)
  rw [← ArFm.evalE45 hn z, h0, map_zero]
end hsAux_4
end Arithmetic.ConstTuple
end
end

section -- P.M01112
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
/-- 证明 1 ≤ constantSizeC k。 -/ theorem oneLeConstantSizeC (k : ℕ) : 1 ≤ constantSizeC k := Nat.one_le_two_pow
/-- 要求存在满足多元多项式条件的 𝒯。 -/ def CardConstantSizeCCond_2 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) : Prop :=
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∃ 𝒯 : List FinRules, (∀ T ∈ 𝒯, T.ArBd ∧ k < T.k ∧ T.k ≤ constantSizeC k) ∧
      ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
        (τ : ι → ℝ) (γ : ℕ → ℝ), (((Q + 1) * constantSizeC k : ℕ) : ℝ) ≤ J → EvalPairwise s k ((Q + 1) * constantSizeC k) J z ρ u g τ γ →
        ∃ T ∈ 𝒯, ∃ y : T.V → T.ι → ℤ, T.Val Q J y ∧ ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), T.k < p → T.k ≤ N → N ^ 3 ≤ p →
            T.RulesSumCond_2 p N y (fun v l => intHt (y v l) / J) → NullSF n s k p z ρ u g τ γ
/-- 借助整数运算证明 CardConstantSizeCCond constantSizeC。 -/
theorem constantSizeCAux_5 (h : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), CardConstantSizeCCond_2 ι κ φ n s k) :
    CardConstantSizeCCond constantSizeC := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 h6Aux
  obtain ⟨𝒯, hwf, flagA⟩ := h ι κ φ n s k h1 h2 h3 h4 h5 h6Aux
  refine ⟨𝒯, fun T hT => ⟨(hwf T hT).1, (hwf T hT).2.2⟩, fun J₀ Q hH => ?_⟩
  intro J z ρ u g τ γ M hJA hz hρ hu hM lam80
  have hPowEqOneLePow_4 := oneLeConstantSizeC k
  have hConstantSizeCEqBy : J₀ ≤ (J₀ + Q + 1) * constantSizeC k := by
    have := Nat.le_mul_of_pos_right (J₀ + Q + 1) hPowEqOneLePow_4
    omega
  have hConstantSizeCEqMulLeMulRight : (Q + 1) * constantSizeC k ≤ (J₀ + Q + 1) * constantSizeC k := Nat.mul_le_mul_right _ (by omega)
  have hJ0Aux : (J₀ : ℝ) ≤ J := le_trans (by exact_mod_cast hConstantSizeCEqBy) hJA
  have isCoprimeIdeal_4 : (((Q + 1) * constantSizeC k : ℕ) : ℝ) ≤ J := le_trans (by exact_mod_cast hConstantSizeCEqMulLeMulRight) hJA
  have hLeTransEq_72 : (0 : ℝ) ≤ J := le_trans (by positivity) isCoprimeIdeal_4
  obtain ⟨T, hT, y, hV, hK⟩ := flagA Q J z ρ u g τ γ isCoprimeIdeal_4 ⟨hz, hρ, hu⟩
  obtain ⟨_, hkT, _⟩ := hwf T hT
  have hMulEq_354 : intHt M ≤ T.k * J := le_trans lam80 (mul_le_mul_of_nonneg_right (by exact_mod_cast hkT.le) hLeTransEq_72)
  obtain ⟨p, hp, N, hPDvdM, hPowEqPoly, hN, hPowBd4, hr⟩ := hH T hT J hJ0Aux y hV M hM hMulEq_354
  exact ⟨p, hp, hPDvdM, lt_trans hkT hPowEqPoly, hK p N hPowEqPoly hN hPowBd4 hr⟩
end Arithmetic.ConstTuple
end
end

section -- P.M89925
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
/-- 规定商所需满足的全称条件。 -/ def MaxSubgroupCond (x : CardZModCond ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + eCImpl k / k ≤ maxSubgroup x l ∧ (maxSubgroup x l : ℝ) ≤ τ l + eCImpl k / k + 3 / constantSizeC k) ∧
  (∀ i : Fin s, γ i + 2 * eCImpl k ≤ subEvalEq x i)
open Classical in
/-- 规定和式所需满足的全称条件。 -/ def HeightGap (x : CardZModCond ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, intermediateFieldAux_14 k s (i + 1) (subEvalEq x i) + mvPolyBound k s (i + 1) * eCImpl k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) ≤ mvPolyBound k s (i + 1) * (k : ℝ) ^ 2 / 3)
/-- 要求 MaxSubgroupCond x g τ γ 等条件。 -/ def MatPosBits (x : CardZModCond ι φ s k) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) : Prop := MaxSubgroupCond x g τ γ ∧ HeightGap x (fun i f => intHt (eval z (u i f)) / J)
/-- 要求满足 y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]。 -/ def CoreH (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop := ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]
/-- 用子模定义 submodSubfield_8。 -/ def submodSubfield_8 (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n) (j : ℕ) : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n) :=
  smDep p _ _ 1 k ⊓ smDep p _ _ τ (γ j) ⊓ ⨅ f, (Submodule.span _ {U j f} ⊔ sm15 p _ n k r ⊔ null p _ n k r τ γ U j) * smDep p _ _ 1 k
end
/-- 规定对数所需满足的全称条件。 -/ def ConstantSizeCIntermediateField : Prop := ∀ k s : ℕ, 1 ≤ k → s ≤ k →
  arTuple k s s / constantSizeC k < (intermediateFieldAux_2 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) ∧ 0 < intermediateFieldAux_2 k s ∧ 2 ≤ intermediateFieldAux_2 k s * constantSizeC k ∧
  intermediateFieldIoc_2 k s 0 < 1 ∧ (∀ d n : ℕ, d ≤ k → n ≤ k → gBA d n k s < constantSizeC k ∧
    (k + 1 : ℝ) * Real.log ((gBA d n k s + 2) * (k + 1)) + 2 ≤ eCImpl k / k * constantSizeC k ∧
    (k + 2) ^ (2 * k + 2) * ((gBA d n k s + 2) ^ k + 8) ≤ constantSizeC k) ∧ (4 * k ^ 2 + 2 * k + 1) * k ≤ constantSizeC k ∧
  (k : ℝ) * Real.log (constantSizeC k) + k * Real.log (k + 1) + 2 ≤ constantSizeC k / (12 * (k : ℝ) ^ 3)
/-- 要求 k < constantSizeC k 等条件。 -/ def CardSubgroupElimCond : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  k < constantSizeC k ∧ ∀ x : CardZModCond ι φ s k, (subgroupElim_2 ι κ φ n s k x).ArBd
/-- 要求存在 x 使 MaxSubgroupCond x g τ γ。 -/
def CardCond_14 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (natIdealEq_2 : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ natIdealEq_2 j f ∧ natIdealEq_2 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * natIdealEq_2 j f) →
    ∃ x : CardZModCond ι φ s k, MaxSubgroupCond x g τ γ ∧ HeightGap x (fun i f => natIdealEq_2 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (constantSizeC k : ℝ) ≤ natIdealEq_2 i f)
/-- 限制 intHt (eval (fun m => (x m : ℤ)) F) 的上界。 -/
def MvPolyCardCond_23 : Prop := ∀ (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (x : ι → ℕ),
  Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → CharZeroH k Q J F → intHt (eval (fun m => (x m : ℤ)) F) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))
/-- 规定有限类型的基数所需满足的全称条件。 -/
def CardMvPolyCond_18 : Prop := MvPolyCardCond_23 → ConstantSizeCIntermediateField → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι φ s k), (((Q + 1) * constantSizeC k : ℕ) : ℝ) ≤ J →
    EvalPairwise s k ((Q + 1) * constantSizeC k) J z ρ u g τ γ → MaxSubgroupCond x g τ γ →
    (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 1 / (constantSizeC k : ℝ) ≤ intHt (eval z (u i f)) / J) →
    (subgroupElim_2 ι κ φ n s k x).Val Q J (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u)
/-- 用存在条件刻画与有限类型的基数有关的性质。 -/ def CardMvPolyCond_20 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), (((Q + 1) * constantSizeC k : ℕ) : ℝ) ≤ J → EvalPairwise s k ((Q + 1) * constantSizeC k) J z ρ u g τ γ →
    ∃ x : CardZModCond ι φ s k, (subgroupElim_2 ι κ φ n s k x).Val Q J (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) ∧ MatPosBits x J z u g τ γ
/-- 用存在条件刻画与有限类型的基数有关的性质。 -/ def CardMvPolyCond : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ), MaxSubgroupCond x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p → CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (max6 k s (i + 1) N) → psIdl (ResGeo.PFC p) (fun _ : ι => n)),
      (∀ a, P a ∈ submodSubfield_8 p n k (fun c => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c)) τ γ
          (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s), R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
        R ∈ smDep p _ _ 1 (intermediateFieldIoc_2 k s (i + 1) * N) →
        ∃ h : (∏ a, supId (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ smDep5 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) N,
          (⟨_, h⟩ : smDep5 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) N) ∈ smSm3 p (subgroupAux_11 ι κ φ n s) N y' (sgElim κ n x i)
/-- 要求以 arTuple k s i / constantSizeC k 为上界。 -/
def evalDistinct_5 : Prop := MvPolyAlgNumbers → PrimeDepCond_5 → C2Impl → ConstantSizeCIntermediateField → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (x : CardZModCond ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ) (dp : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ), (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p → CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → HeightGap x dq → (subgroupElim_2 ι κ φ n s k x).RulesSumCond_2 p N y' dp →
    ∀ i : Fin s, comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (sgElim κ n x i) ≤ arTuple k s i / constantSizeC k
/-- 要求满足 NullSF n s k p z ρ u g τ γ。 -/
def EvalDistinctCardCond : Prop := MvPolyAlgNumbers → PrimeDepCond_11 → PrimeDepCond_5 → C2Impl → CardMvPolyCond → evalDistinct_5 → ConstantSizeCIntermediateField → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ) (dp : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ), (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p → CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → HeightGap x dq → (subgroupElim_2 ι κ φ n s k x).RulesSumCond_2 p N y' dp →
    MaxSubgroupCond x g τ γ → NullSF n s k p z ρ u g τ γ
end Arithmetic.ConstTuple
end
end

section -- P.M72764
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime] (N : ℝ)
/-- 用存在条件刻画与h有关的性质。 -/ def IsSuppBelow (y : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ) (w : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))))
    (Q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ smDep5 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) N, (⟨Q, h⟩ : smDep5 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) N) ∈ smSm3 p _ N y w
variable (n) in
/-- 用inr定义 elimInrSubgroup_2。 -/
def elimInrSubgroup_2 (i : Fin s) (v : inrE (fun _ : ι => n)) : inrE (subgroupAux_11 ι κ φ n s) := ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
/-- 用rename定义 subfieldSubgroup。 -/
def subfieldSubgroup (i : Fin s) : psIdl (ResGeo.PFC p) (fun _ : ι => n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s) :=
  rename (elimInrSubgroup_2 (κ := κ) (φ := φ) n i)
/-- 用aevalId定义 subgroupSubfield。 -/
def subgroupSubfield : Pt p (sgA ι κ φ s) (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) := aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p)
/-- 给出 totalDegreeLeAeval 的逐点定义。 -/ def totalDegreeLeAeval (i : Fin s) : Pt p ι (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) :=
  fun l => subgroupSubfield (κ := κ) (φ := φ) (n := n) p (.inl l) - subgroupSubfield (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))
end
/-- 规定有限类型的基数所需满足的全称条件。 -/ def CardPrimeCond_2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    MaxSubgroupCond x g τ γ → (constantSizeC k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → psIdl (ResGeo.PFC p) (fun _ : ι => n)),
    (m : ℝ) ≤ mvPolyBound k s (i + 1) * N → (∀ a, P a ∈ smDep p _ _ 1 k ⊓ smDep p _ _ τ (γ i)) →
    ∀ R : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s), R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
      (∏ a, supId (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        smDep6 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (fun l => (subgroupAux_25 κ x i l : ℝ)) (intermediateFieldAux_14 k s (i + 1) (subEvalEq x i) * N)
/-- 规定有限类型的基数所需满足的全称条件。 -/ def CardMvPolyCond_6 : Prop := PrimeDepCond_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : ProjH (fun _ : κ => n)) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) (DA : ℝ),
      3 * intermediateFieldAux_2 k s * N < idlEqP p 1 B → A ∈ smDep p _ _ 1 DA → k * idlEqP p 1 B + DA < N →
      IsSuppBelow p N y' (singleLe κ n i ⊓ natAddZeta κ n) (supId (κ := κ) (φ := φ) (s := s) p n
        (ev (ResGeo.PFC p) (fun _ : κ => n) (fun c => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c))
          (monomial B 1)) * A)
/-- 规定有限类型的基数所需满足的全称条件。 -/ def CardMvPolyCond_7 : Prop := PrimeDepCond_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ), (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) (DA : ℝ),
      0 ≤ gg → (gg + 3 * intermediateFieldAux_2 k s) * N < E → A ∈ smDep p _ _ 1 DA → k * (E : ℝ) + DA < N →
      IsSuppBelow p N y' (singleLe κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + intermediateFieldAux_2 k s)))
        (supId (κ := κ) (φ := φ) (s := s) p n (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)
/-- 用存在条件刻画与有限类型的基数有关的性质。 -/ def CardMvPolyCond_8 : Prop := PrimeDepCond_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ),
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : psIdl (ResGeo.PFC p) (fun _ : ι => n)) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) (ElimCardValSubringCond DA : ℝ),
      0 < (i : ℕ) → C ∈ smDep p _ _ 1 ElimCardValSubringCond → A ∈ smDep p _ _ 1 DA → ElimCardValSubringCond + DA < N →
      ∃ S : Finset (ProjH (fun _ : ι => n)), (∀ J ∈ S, idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N ∧
          subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈ smDep p _ _ 1 ElimCardValSubringCond ∧
          ∀ i' : Fin s, i' < i → subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈
              smDep p _ _ (valLtOne2 (subgroupAux_10 κ i')) (2 * intermediateFieldAux_2 k s * N)) ∧
        IsSuppBelow p N y' (singleLe κ n i) (supId (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) * A)
/-- 规定多元多项式所需满足的全称条件。 -/ def MvPolyPrimeCond_2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, supId (κ := κ) (φ := φ) (s := s) p n (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) 1 k) ∧ ∀ B : ProjH (fun _ : κ => n), supId (κ := κ) (φ := φ) (s := s) p n
      (ev (ResGeo.PFC p) (fun _ : κ => n) (fun c => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c)) (monomial B 1)) ∈
    smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) 1 (k * idlEqP p 1 B)
/-- 要求满足 CardMvPolyCond。 -/
def ArithConstantTupleCond : Prop := PrimeDepCond_5 → ConstantSizeCIntermediateField → CardPrimeCond_2 → MvPolyPrimeCond_2 → CardMvPolyCond_6 → CardMvPolyCond_7 → CardMvPolyCond_8 → CardMvPolyCond
end Arithmetic.ConstTuple
end
end

section -- P.M11191
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
namespace RenameXSupportMonomSubsetTheory
open APF.PPM.WCP.SuppWt (qMemDep2 qDep4 depDep7 qDep2 univEqOne valNonneg21)
section gen
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {γ : ℝ}
/-- 改写后证明 WVD.AnalyticAtH Φ g m (a - b)。 -/ theorem subEqAddNeg_2 {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {g : ℤ} {a b : WittVector p S}
    (ha : WVD.AnalyticAtH Φ g m a) (hb : WVD.AnalyticAtH Φ g m b) : WVD.AnalyticAtH Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.exAlgClos
/-- 改写后证明左端元素属于 Φ.F (g * ∑ l, (domDeg p I l : ℤ))。 -/ theorem monomialMemSum {S : Type} [CommRing S] [Algebra K S] {Φ : WVD.MulSubgroups S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p σ S} {g : ℤ} (hz : ∀ l, WVD.AnalyticAtH Φ g m (z l))
    (I : ProjH (fun _ : σ => m + 1)) (c : K) : ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (domDeg p I l : ℤ)) :=
  depMem7 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]
/-- 改写后证明左端表达式等于 g * idlEqP p 1 I。 -/ theorem sumEqMul_10 (g : ℤ) (I : ProjH (fun _ : σ => m + 1)) :
    ((g * ∑ l, (domDeg p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * idlEqP p 1 I := by
  rw [depE]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring
/-- 改写后证明积的归属条件。 -/ theorem monomialMemDep_2 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p σ (psIdl K dep)} {g : ℤ}
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p dep K (m + 1) T) g m (z l)) (I : ProjH (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ smDep p dep K (valLtOne2 T) (g * idlEqP p 1 I) := by
  rw [← sumEqMul_10]
  exact qDep4 hn (monomialMemSum (Φ := dep4 p dep K (m + 1) T) (WVD.monotoneMvP _)
    (fun c => WVD.mvPMem _ c) hz I c)
/-- 改写后证明左端元素属于 smDep p dep K (valLtOne2 T) (g * γ)。 -/
theorem depMembership_18 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p σ (psIdl K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p dep K (m + 1) T) g m (z l)) {A : psIdl K (fun _ : σ => m + 1)}
    (hA : A ∈ smDep p _ K 1 γ) : ev K _ z A ∈ smDep p dep K (valLtOne2 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => qMemDep2 (fun _ => le_rfl) ?_ (monomialMemDep_2 hn hz a _)
  exact mul_le_mul_of_nonneg_left (depIffSupp.1 hA a ha) (by exact_mod_cast hg)
/-- 改写后证明左端元素属于 smDep4 dep K y (valLtOne2 T) γ。 -/ theorem monomialMemDep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : Pt p ι K} {z : Pt p σ (psIdl K dep)}
    (hz : ∀ l, WVD.AnalyticAtH (dep10 dep K (m + 1) T y) (-1) m (z l)) {I : ProjH (fun _ : σ => m + 1)}
    (hI : γ < idlEqP p 1 I) : ev K _ z (monomial I 1) ∈ smDep4 dep K y (valLtOne2 T) γ := by
  have h := monomialMemSum (K := K) (Φ := dep10 dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WVD.monotoneMvP _ hxy hP)
    (fun c => by
      show algIndepEqZero dep K y (algebraMap K _ c) ∈ (WVD.mvP14 K _).F 0
      rw [AlgHom.commutes]
      exact WVD.mvPMem _ c) hz I 1
  rw [neg_mul] at h
  have h' := depDep7 hn h
  rw [sumEqMul_10, Int.cast_one, one_mul] at h'
  exact qDep2 hI h'
end gen
/-- 用归纳法证明 q ∈ smSm3 p dep N y (sm6.sm45 x₀ l)。 -/
private theorem qMemDep_11 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : smDep5 p dep (ResGeo.PFC p) N} (x₀ : sm6 (IhCases ι V)) (l : List (sm6 (IhCases ι V)))
    (h0 : q ∈ smSm3 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ smSm3 p dep N y w) : q ∈ smSm3 p dep N y (sm6.sm45 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ smSm3 p dep N y a ⊓ smSm3 p dep N y (sm6.sm45 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩
section pts
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ} {p : ℕ} [Fact p.Prime]
variable (p) in
/-- 给出 ptSm 的逐点定义。 -/ def ptSm (i : Fin s) : Pt p ι (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) :=
  fun l => subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))
variable (p) in
/-- 给出 inlAux 的逐点定义。 -/ def inlAux : Pt p ι (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) :=
  fun l => subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p (.inl l)
/-- 逐点验证总次数的等式。 -/ theorem pointSubmod_3 (i : Fin s) : ptSm (ι := ι) (κ := κ) (φ := φ) (m := m) p i + totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i =
    inlAux (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, ptSm, inlAux, totalDegreeLeAeval]
  abel
/-- 改写后证明和的等式。 -/ theorem inlGt_2 (C : psIdl (ResGeo.PFC p) (fun _ : ι => m + 1)) :
    ev (ResGeo.PFC p) (fun _ : ι => m + 1) (inlAux (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) C = supId (κ := κ) (φ := φ) (s := s) p (m + 1) C := by
  have : ev (ResGeo.PFC p) (fun _ : ι => m + 1) (inlAux (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) = supId (κ := κ) (φ := φ) (s := s) p (m + 1) := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, supId, rename_X]
    show (aevalId p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (.inl v.1.1)).coeff v.1.2 = _
    simp only [aevalId, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < subgroupAux_11 ι κ φ (m + 1) s (.inl v.1.1) from v.2)]
    rfl
  rw [this]
/-- 改写后证明和的等式。 -/ theorem pointSubmodGt (i : Fin s) (C : psIdl (ResGeo.PFC p) (fun _ : ι => m + 1)) :
    ev (ResGeo.PFC p) (fun _ : ι => m + 1) (ptSm (ι := ι) (κ := κ) (φ := φ) (m := m) p i) C = subfieldSubgroup (κ := κ) (φ := φ) p i C := by
  have : ev (ResGeo.PFC p) (fun _ : ι => m + 1) (ptSm (ι := ι) (κ := κ) (φ := φ) (m := m) p i) = subfieldSubgroup (κ := κ) (φ := φ) p i := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, subfieldSubgroup, rename_X]
    show (aevalId p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
    simp only [aevalId, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < subgroupAux_11 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2)]
    rfl
  rw [this]
/-- 给出 subgroupAux_11 ι κ φ (m + 1) s t 的上界。 -/ private theorem addBound_32 : ∀ t, subgroupAux_11 ι κ φ (m + 1) s t ≤ m + 1 := by
  intro t
  unfold subgroupAux_11
  split <;> omega
/-- 改写后证明子域的归属条件。 -/ theorem univGt (T : Finset (sgA ι κ φ s)) (t : sgA ι κ φ s) (ht : subgroupAux_11 ι κ φ (m + 1) s t = m + 1) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) T) (if t ∈ T then 1 else 0) m
      (subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p t) := (depMem3 T t m).ofeqA (by rw [ht, Nat.sub_self, pow_zero])
/-- 分情况证明子域的等式。 -/ theorem depAux_88 (T : Finset (sgA ι κ φ s)) (t : sgA ι κ φ s) (ht : subgroupAux_11 ι κ φ (m + 1) s t = m + 1) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) T) 1 m
      (subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p t) := (univGt T t ht).mono (WVD.monotoneMvP _) (by split_ifs <;> norm_num)
/-- 证明总次数的等式。 -/ theorem depAux_42 (T : Finset (sgA ι κ φ s)) (i : Fin s) (l : ι) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) T) 1 m
      (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i l) := subEqAddNeg_2 (depAux_88 T _ rfl) (depAux_88 T _ rfl)
/-- 化简后得到和的等式。 -/ theorem depUniv (i : Fin s) (l : ι) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) Finset.univ) 1 m
      (ptSm (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) := (univGt Finset.univ _ rfl).ofeqA (by simp)
/-- 化简后得到和的等式。 -/ theorem depPointSubmod {i i' : Fin s} (hi : i' < i) (l : ι) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) (subgroupAux_10 κ i')) 0 m
      (ptSm (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : sgA ι κ φ s) ∉ subgroupAux_10 κ i' := by
    simp [subgroupAux_10, not_le.2 hi]
  exact (univGt (subgroupAux_10 κ i') _ rfl).ofeqA (by simp [h])
/-- 化简后得到左端元素属于 subgroupAux_10 κ i。 -/ theorem inlMembership_3 (i : Fin s) (l : ι) : (.inl l : sgA ι κ φ s) ∈ subgroupAux_10 κ i := by
  simp [subgroupAux_10]
/-- 化简后得到左端元素属于 subgroupAux_10 κ i。 -/ theorem inrMembership_4 (i : Fin s) (l : ι) : (.inr (.inr (.inr (.inl (i, l)))) : sgA ι κ φ s) ∈ subgroupAux_10 κ i := by
  simp [subgroupAux_10]
/-- 改写后证明总次数的等式。 -/ theorem depInl (i : Fin s) (y : sgA ι κ φ s → ℤ)
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) ≡ y (.inl l) [ZMOD (p : ℤ) ^ (m + 1)]) (l : ι) :
    WVD.AnalyticAtH (dep10 (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) (subgroupAux_10 κ i) (wittVec2 p _ y)) (-1) m
      (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i l) := by
  have hm := depMem9 (dep := subgroupAux_11 ι κ φ (m + 1) s) (K := ResGeo.PFC p) (n := m + 1) (subgroupAux_10 κ i)
    (wittVec2 p (ResGeo.PFC p) y) (.inl l : sgA ι κ φ s) (show m < subgroupAux_11 ι κ φ (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := depMem9 (dep := subgroupAux_11 ι κ φ (m + 1) s) (K := ResGeo.PFC p) (n := m + 1) (subgroupAux_10 κ i)
    (wittVec2 p (ResGeo.PFC p) y) (.inr (.inr (.inr (.inl (i, l)))) : sgA ι κ φ s)
    (show m < subgroupAux_11 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  rw [if_pos (inlMembership_3 i l)] at hm
  rw [if_pos (inrMembership_4 i l)] at hc
  have e1 : -(p : ℤ) ^ (m + 1 - subgroupAux_11 ι κ φ (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - subgroupAux_11 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  rw [Pt.wittVecE4] at hm hc
  have hE : WVD.AnalyticAtH (dep10 (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) (subgroupAux_10 κ i) (wittVec2 p _ y)) (-1) m
      (wittVec2 p (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) y (.inl l) -
        wittVec2 p (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    intro j hj
    have h1 : WittVector.truncate (m + 1)
          (wittVec2 p (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) =
        WittVector.truncate (m + 1) (wittVec2 p (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) (fun _ : sgA ι κ φ s => y (.inl l))
          (.inr (.inr (.inr (.inl (i, l)))))) := wittVecE5 (hy l)
    have ht : WittVector.truncate (m + 1)
        (wittVec2 p (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) y (.inl l) -
          wittVec2 p (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) = 0 := by
      rw [map_sub, h1, sub_eq_zero]
      rfl
    have h2 := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate] at h2
    rw [h2]
    simp
  have key : totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i l = ((aevalId p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (.inl l) -
          wittVec2 p (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) y (.inl l)) -
        (aevalId p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (.inr (.inr (.inr (.inl (i, l))))) -
          wittVec2 p (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l))))))) +
      (wittVec2 p (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) y (.inl l) -
        wittVec2 p (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [totalDegreeLeAeval, subgroupSubfield]
    abel
  rw [key]
  exact (subEqAddNeg_2 hm hc).add hE
end pts
end RenameXSupportMonomSubsetTheory
open APF.PPM.WCP.SuppWt (qMemDep2 valNonneg21) in
/-- 逐步推得条件 CardMvPolyCond_8。 -/ theorem hcongSupEq : CardMvPolyCond_8 := by
  intro hcongAux_5 ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' _ _ hcong i C A ElimCardValSubringCond DA _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have hZModEq_7 : supId (κ := κ) (φ := φ) (s := s) p (m + 1) C = ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support,
        subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
          ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) := by
    rw [← RenameXSupportMonomSubsetTheory.inlGt_2 (κ := κ) (φ := φ) (m := m) (s := s) (p := p) C,
      ← RenameXSupportMonomSubsetTheory.pointSubmod_3 (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i, eval10 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [RenameXSupportMonomSubsetTheory.pointSubmodGt]
  have hdegAux : ∀ J : ProjH (fun _ : ι => m + 1), subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
        ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈ smDep p _ _ 1 ElimCardValSubringCond := by
    intro J
    have hB := RenameXSupportMonomSubsetTheory.depMembership_18 (RenameXSupportMonomSubsetTheory.addBound_32 (ι := ι) (κ := κ) (φ := φ) (s := s)) zero_le_one
      (RenameXSupportMonomSubsetTheory.depUniv (p := p) i) (depMem J hC)
    have hH := RenameXSupportMonomSubsetTheory.monomialMemDep_2 (RenameXSupportMonomSubsetTheory.addBound_32 (ι := ι) (κ := κ) (φ := φ) (s := s))
      (RenameXSupportMonomSubsetTheory.depAux_42 (p := p) Finset.univ i) J 1
    rw [RenameXSupportMonomSubsetTheory.pointSubmodGt, APF.PPM.WCP.SuppWt.univEqOne] at hB
    rw [APF.PPM.WCP.SuppWt.univEqOne] at hH
    exact qMemDep2 (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mulDep hB hH)
  have hoff : ∀ J : ProjH (fun _ : ι => m + 1), idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N → ∀ i' : Fin s, i' < i →
      subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
        ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        smDep p _ _ (valLtOne2 (subgroupAux_10 κ i')) (2 * intermediateFieldAux_2 k s * N) := by
    intro J hJA i' hi'
    have hB := RenameXSupportMonomSubsetTheory.depMembership_18 (RenameXSupportMonomSubsetTheory.addBound_32 (ι := ι) (κ := κ) (φ := φ) (s := s)) le_rfl
      (RenameXSupportMonomSubsetTheory.depPointSubmod (p := p) hi') (depMem J hC)
    have hH := RenameXSupportMonomSubsetTheory.monomialMemDep_2 (RenameXSupportMonomSubsetTheory.addBound_32 (ι := ι) (κ := κ) (φ := φ) (s := s))
      (RenameXSupportMonomSubsetTheory.depAux_42 (p := p) (subgroupAux_10 κ i') i) J 1
    rw [RenameXSupportMonomSubsetTheory.pointSubmodGt] at hB
    exact qMemDep2 (fun _ => le_rfl) (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact hJA)
      (mulDep hB hH)
  refine ⟨(isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter (fun J => idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N), fun J hJA => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hJA).2
    exact ⟨hJ', hdegAux J, hoff J hJ'⟩
  ·
    have hsplit : supId (κ := κ) (φ := φ) (s := s) p (m + 1) C * A - ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N), subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => ¬ idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N), subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A := by
      rw [hZModEq_7, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support (fun J => idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have hOT : ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => ¬ idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N), subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        smDep5 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) N :=
      Submodule.sum_mem _ fun J _ => depIffSupp4.2 fun a ha => (depIffSupp.1 (mulDep (hdegAux J) hA) a ha).trans_lt hN
    have hptAux : ∀ g : ι → Fin (trEnd ι (m + 1) s k + 1), ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => ¬ idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N), subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        smDep4 (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (wittVec2 p _ (y' (.inr (.inr (i, g))))) (valLtOne2 (subgroupAux_10 κ i))
          (2 * intermediateFieldAux_2 k s * N) := by
      intro g
      have hy : ∀ l, y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
          y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
        intro l
        have h1 := hcong (.inr (.inr (i, g))) (.inl l)
        have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
        have e : eisensteinSeriesUpperHalfPlane (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
            eisensteinSeriesUpperHalfPlane (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inl l) := by
          simp [eisensteinSeriesUpperHalfPlane]
        rw [e] at h2
        exact h2.trans h1.symm
      refine Submodule.sum_mem _ fun J hJA => ?_
      have hJ' : 2 * intermediateFieldAux_2 k s * N < idlEqP p 1 J := not_le.1 (Finset.mem_filter.1 hJA).2
      have hI := RenameXSupportMonomSubsetTheory.monomialMemDep (RenameXSupportMonomSubsetTheory.addBound_32 (ι := ι) (κ := κ) (φ := φ) (s := s))
        (RenameXSupportMonomSubsetTheory.depInl (p := p) i _ hy) hJ'
      have := mulDep5 (valNonneg21 _) hI (subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) * A)
      convert this using 1
      ring
    refine ⟨hOT, ?_⟩
    unfold singleLe
    refine RenameXSupportMonomSubsetTheory.qMemDep_11 _ _ (hptAux _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hptAux g
end Arithmetic.ConstTuple
end
end

section -- P.M78817
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
namespace OfDvdSumNonposTheory
section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
/-- 求出 idlEqP p (fun l => ω₁ l + ω₂ l) a 的等价表达式。 -/ theorem addEq_540 (ω₁ ω₂ : ι → ℝ) (a : ProjH dep) :
    idlEqP p (fun l => ω₁ l + ω₂ l) a = idlEqP p ω₁ a + idlEqP p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb => rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
  | single v c => simp only [idlEqP, Finsupp.weight_single, nsmul_eq_mul]; ring
/-- 求出 idlEqP p (valLtOne2 T) a 的等价表达式。 -/ theorem finsuppEq_92 [DecidableEq ι] {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : ProjH dep) :
    idlEqP p (valLtOne2 T) a = (Finsupp.weight (dep3 p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  have h := finsuppEqPow (p := p) hn T a
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  rw [h]; field_simp
/-- 改写后证明左端元素属于 Φ.F (Finsupp.weight u a)。 -/ theorem depFinsupp2 {S : Type} [CommRing S] [Algebra K S] (Φ : WVD.MulSubgroups S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : inrE dep → ℤ) (z : Pt p ι S)
    (hz : ∀ v : inrE dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : ProjH dep) : ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  WVD.MulSubgroups.mvPEqMap2 Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
/-- 化简后得到左端元素属于 (WVD.mvP14 K fun v => -(w v : ℤ)).F 0。 -/ theorem pMembership_6 {σ : Type} (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (WVD.mvP14 K fun v => -(w v : ℤ)).F 0 := WVD.mvPIffSupp.2 fun a _ => by
  simp only [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonpos fun v _ => by simp [smul_eq_mul]; positivity
end gen
section saGt
variable {σ : Type}
/-- 求出 Finsupp.weight (fun v => -(w v : ℤ)) a 的等价表达式。 -/ theorem finsupp16 (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← WVD.finsupp2]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
/-- 求出 Finsupp.weight (fun v => c * (w v : ℤ)) a 的等价表达式。 -/ theorem finsuppEq_36 (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← WVD.finsupp2]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
end saGt
section subgroupElim_2
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} (p : ℕ) [Fact p.Prime]
/-- 以 fun _ => n 定义此量。 -/ def depAux_75 (κ : Type) (n : ℕ) : Bool × κ → ℕ := fun _ => n
variable {p} in
/-- 借助整数运算证明 subgroupAux_11 ι κ φ n s l ≤ n。 -/ theorem addBound_32 (hn : 0 < n) (l : sgA ι κ φ s) : subgroupAux_11 ι κ φ n s l ≤ n := by
  unfold subgroupAux_11; split <;> omega
variable (φ s) in
/-- 根据条件分段定义 subfieldSubgroup_3。 -/
def subfieldSubgroup_3 (ρ : κ → MvPolynomial ι ℤ) : Pt p (Bool × κ) (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) := fun toAffPt =>
  if toAffPt.1 then aeval (fun m => aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inl m)) (ρ toAffPt.2) -
      aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inr (.inl toAffPt.2))
  else aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inr (.inl toAffPt.2))
/-- 化简后得到关于WVD.AnalyticAtH的断言。 -/ theorem depSubfield {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    WVD.AnalyticAtH (dep4 p dep (ResGeo.PFC p) n Finset.univ) 1 m (aevalId p dep (ResGeo.PFC p) l) := by
  have h := depMem3 (p := p) (K := ResGeo.PFC p) (dep := dep) (n := n) Finset.univ l m
  simpa [hl] using h
/-- 分情况证明关于WVD.AnalyticAtH的断言。 -/ theorem depSubgroup_2 {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (toAffPt : Bool × κ) (m : ℕ) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) n Finset.univ) (k : ℤ) m (subfieldSubgroup_3 φ s p ρ toAffPt) := by
  have hm : Monotone (dep4 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) n Finset.univ).F := WVD.monotoneMvP _
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hy := (depSubfield (τ := sgA ι κ φ s) (dep := subgroupAux_11 ι κ φ n s) p (.inr (.inl toAffPt.2)) rfl m).mono hm hk'
  unfold subfieldSubgroup_3
  split_ifs
  · have hr := ArFm.totalEval hm zero_le_one
      (fun l => depSubfield (τ := sgA ι κ φ s) (dep := subgroupAux_11 ι κ φ n s) p (.inl l) rfl m) (hρ toAffPt.2)
    rw [sub_eq_add_neg]
    exact (hr.ofeqA (by ring)).add hy.exAlgClos
  · exact hy
end subgroupElim_2
section split
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]
variable (κ) in
/-- 给出 univFilter_12 的逐点定义。 -/ def univFilter_12 : Finset (Bool × κ) := Finset.univ.filter fun toAffPt => toAffPt.1 = false
variable (κ) in
/-- 给出 EsImpl 的逐点定义。 -/ def EsImpl : Finset (Bool × κ) := Finset.univ.filter fun toAffPt => toAffPt.1 = true
/-- 求出 (aevalId p dep (ResGeo.PFC p) l).coeff j 的等价表达式。 -/ theorem aevalEqEqElimInr_4 {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : j < dep l) :
    (aevalId p dep (ResGeo.PFC p) l).coeff j = X (⟨(l, j), hj⟩ : inrE dep) := by
  simp only [aevalId, WittVector.coeff_mk]; exact dif_pos hj
/-- 化简后得到 (aevalId p dep (ResGeo.PFC p) l).coeff j = 0。 -/ theorem aevalEqEqZero_8 {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : ¬ j < dep l) :
    (aevalId p dep (ResGeo.PFC p) l).coeff j = 0 := by
  simp only [aevalId, WittVector.coeff_mk]; exact dif_neg hj
/-- 分情况证明WVD.AnalyticAtH的等式。 -/ theorem subfieldGtDep {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 (ResGeo.PFC p) fun v : inrE dep => -(dep3 p n Finset.univ v : ℤ)) (-1) m
      (aevalId p dep (ResGeo.PFC p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [aevalEqEqElimInr_4 p l hj]
    have hw : -1 * (p : ℤ) ^ j = -(dep3 p n Finset.univ (⟨(l, j), hj⟩ : inrE dep) : ℤ) := by
      simp [dep3, hl]
    rw [hw]; exact WVD.mvPMem2 _ _
  · rw [aevalEqEqZero_8 p l hj]; exact zero_mem _
/-- 改写后证明系数的归属条件。 -/ theorem subfieldSubgroupMemSubfield_2 (ρ : κ → MvPolynomial ι ℤ) (v : inrE (depAux_75 κ n)) :
    (subfieldSubgroup_3 φ s p ρ v.1.1).coeff v.1.2 ∈ (WVD.mvP14 (ResGeo.PFC p) fun w : inrE (subgroupAux_11 ι κ φ n s) =>
        -(dep3 p n (subgroupAux_29 (ι := ι) (φ := φ) (s := s) κ) w : ℤ)).F (-(dep3 p n (univFilter_12 κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hj' : j < subgroupAux_11 ι κ φ n s (.inr (.inl c)) := hj
    have hc : (subfieldSubgroup_3 φ s p ρ (false, c)).coeff j = X (⟨(.inr (.inl c), j), hj'⟩ : inrE (subgroupAux_11 ι κ φ n s)) :=
      aevalEqEqElimInr_4 p (dep := subgroupAux_11 ι κ φ n s) (.inr (.inl c)) hj'
    have h1 : (false, c) ∈ univFilter_12 κ := by simp [univFilter_12]
    have h2 : (.inr (.inl c) : sgA ι κ φ s) ∈ subgroupAux_29 (ι := ι) (φ := φ) (s := s) κ := by simp [subgroupAux_29]
    have hw : (dep3 p n (univFilter_12 κ) (⟨((false, c), j), hj⟩ : inrE (depAux_75 κ n)) : ℤ) =
        dep3 p n (subgroupAux_29 (ι := ι) (φ := φ) (s := s) κ) (⟨(.inr (.inl c), j), hj'⟩ : inrE (subgroupAux_11 ι κ φ n s)) := by
      simp only [dep3]; rw [if_pos h1, if_pos h2]; rfl
    rw [hc, hw]; exact WVD.mvPMem2 _ _
  · have hw : (dep3 p n (univFilter_12 κ) (⟨((true, c), j), hj⟩ : inrE (depAux_75 κ n)) : ℤ) = 0 := by simp [dep3, univFilter_12]
    rw [hw]; exact pMembership_6 _ _
/-- 证明 (dep10 dep (ResGeo.PFC p) n T y).F 的单调性。 -/ theorem monotoneDep_2 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (ResGeo.PFC p)) : Monotone (dep10 dep (ResGeo.PFC p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (WVD.monotoneMvP _ h (AddSubgroup.mem_comap.1 hP))
/-- 证明 P ∈ (dep10 dep (ResGeo.PFC p) n T y).F 0。 -/ theorem pMemDep_5 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (ResGeo.PFC p)) (P : psIdl (ResGeo.PFC p) dep) : P ∈ (dep10 dep (ResGeo.PFC p) n T y).F 0 := AddSubgroup.mem_comap.2 (pMembership_6 _ _)
variable {p} in
/-- 逐点验证系数的归属条件。 -/ theorem subfieldSubgroupMemDep_2 (hn : 0 < n) {k : ℕ} (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (g : ι → Fin (trEnd ι n s k + 1)) (v : inrE (depAux_75 κ n)) : (subfieldSubgroup_3 φ s p ρ v.1.1).coeff v.1.2 ∈
      (dep10 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) n (subgroupAux_10 (ι := ι) (φ := φ) κ i)
        (wittVec2 p (ResGeo.PFC p) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))).F
        (-(dep3 p n (EsImpl κ) v : ℤ)) := by
  set y := wittVec2 p (ResGeo.PFC p) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) with hy
  have hmI := monotoneDep_2 p (n := n) (dep := subgroupAux_11 ι κ φ n s) (subgroupAux_10 (ι := ι) (φ := φ) κ i) y
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hw : (dep3 p n (EsImpl κ) (⟨((false, c), j), hj⟩ : inrE (depAux_75 κ n)) : ℤ) = 0 := by simp [dep3, EsImpl]
    rw [hw]; exact pMemDep_5 p _ _ _
  · have hU : ∀ l : sgA ι κ φ s, l ∈ subgroupAux_10 (ι := ι) (φ := φ) κ i → subgroupAux_11 ι κ φ n s l = n →
        WVD.AnalyticAtH (dep10 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) n (subgroupAux_10 (ι := ι) (φ := φ) κ i) y) (-1) (n - 1)
          (aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) l -
            Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) y l) := fun l hl hd => by
      have h := depMem9 (p := p) (K := ResGeo.PFC p) (dep := subgroupAux_11 ι κ φ n s) (n := n)
        (subgroupAux_10 (ι := ι) (φ := φ) κ i) y l (m := n - 1) (by rw [hd]; omega)
      simpa [hl, hd] using h
    have hmapAux : ∀ l, Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) y l =
        ((eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l : ℤ) : WittVector p _) := fun l => by
      simp [Pt.map, hy, wittVec2]
    have h3 : aeval (fun m => Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) y (.inl m)) (ρ c) =
        Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) y (.inr (.inl c)) := by
      have e1 : (fun m => Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) y (.inl m)) =
          wittVec2 p _ (fun m => eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) (.inl m)) := funext fun m => hmapAux (.inl m)
      rw [e1, ArFm.evalEqEval6, hmapAux]
      rfl
    have hsub := ArFm.evalAux10 hmI (by norm_num : (-1 : ℤ) ≤ 0)
      (c := fun m => Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) y (.inl m))
      (u := fun m => aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inl m))
      (fun m => by rw [hmapAux]; exact ArFm.wittVec34 _)
      (fun m => hU (.inl m) (by simp [subgroupAux_10]) rfl) (ρ c)
    have hE : WVD.AnalyticAtH (dep10 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) n (subgroupAux_10 (ι := ι) (φ := φ) κ i) y) (-1) (n - 1)
        (subfieldSubgroup_3 φ s p ρ (true, c)) := by
      have e : subfieldSubgroup_3 φ s p ρ (true, c) = (aeval (fun m => aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inl m)) (ρ c) -
            aeval (fun m => Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) y (.inl m)) (ρ c)) +
          -(aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inr (.inl c)) -
            Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) y (.inr (.inl c))) := by
        show aeval (fun m => aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inl m)) (ρ c) -
          aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inr (.inl c)) = _
        rw [h3]; ring
      rw [e]; exact hsub.add (hU _ (by simp [subgroupAux_10]) rfl).exAlgClos
    have hw : (-(dep3 p n (EsImpl κ) (⟨((true, c), j), hj⟩ : inrE (depAux_75 κ n)) : ℤ)) = -1 * (p : ℤ) ^ j := by
      simp [dep3, EsImpl, depAux_75]
    rw [hw]; exact hE j (by have : j < n := hj; omega)
end split
section depAux_154
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]
variable (κ n) in
/-- 给出 sinA 的逐点定义。 -/ def sinA : Pt p κ (psIdl (ResGeo.PFC p) (depAux_75 κ n)) := fun c =>
  aevalId p (depAux_75 κ n) (ResGeo.PFC p) (false, c) + aevalId p (depAux_75 κ n) (ResGeo.PFC p) (true, c)
/-- 由双向不等式得到Finsupp.weight的等式。 -/ theorem finsuppEq_63 (B : ProjH (fun _ : κ => n)) (a : ProjH (depAux_75 κ n))
    (ha : a ∈ (ev (ResGeo.PFC p) (fun _ : κ => n) (sinA κ n p) (monomial B 1)).support) : Finsupp.weight (dep3 p n (Finset.univ : Finset (Bool × κ))) a =
      Finsupp.weight (dep3 p n (Finset.univ : Finset κ)) B := by
  have hK : ∀ (u : inrE (depAux_75 κ n) → ℤ) (c : ResGeo.PFC p),
      algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (depAux_75 κ n)) c ∈ (WVD.mvP14 (ResGeo.PFC p) u).F 0 :=
    fun u c => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ c
  apply le_antisymm
  · have hV : ∀ c m, WVD.AnalyticAtH (dep4 p (depAux_75 κ n) (ResGeo.PFC p) n Finset.univ) 1 m (sinA κ n p c) :=
      fun c m => (depSubfield p (τ := Bool × κ) (dep := depAux_75 κ n) (false, c) rfl m).add
        (depSubfield p (τ := Bool × κ) (dep := depAux_75 κ n) (true, c) rfl m)
    have h := depFinsupp2 (dep4 p (depAux_75 κ n) (ResGeo.PFC p) n Finset.univ) (hK _)
      (fun v : inrE (fun _ : κ => n) => (dep3 p n Finset.univ v : ℤ)) (sinA κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : (dep3 p n Finset.univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 := by simp [dep3]
        rw [e]; exact h1) B
    have h2 := WVD.mvPIffSupp.1 h a ha
    rw [WVD.finsupp2, WVD.finsupp2] at h2
    exact_mod_cast h2
  · have hV : ∀ c m, WVD.AnalyticAtH (WVD.mvP14 (ResGeo.PFC p) fun v : inrE (depAux_75 κ n) => -(dep3 p n Finset.univ v : ℤ))
        (-1) m (sinA κ n p c) := fun c m => (subfieldGtDep p (τ := Bool × κ) (dep := depAux_75 κ n) (false, c) rfl m).add
        (subfieldGtDep p (τ := Bool × κ) (dep := depAux_75 κ n) (true, c) rfl m)
    have h := depFinsupp2 (WVD.mvP14 (ResGeo.PFC p) fun v : inrE (depAux_75 κ n) => -(dep3 p n Finset.univ v : ℤ)) (hK _)
      (fun v : inrE (fun _ : κ => n) => -(dep3 p n Finset.univ v : ℤ)) (sinA κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : -(dep3 p n Finset.univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 := by simp [dep3]
        rw [e]; exact h1) B
    have h2 := WVD.mvPIffSupp.1 h a ha
    rw [finsupp16, finsupp16] at h2
    exact_mod_cast neg_le_neg_iff.1 h2
/-- 分情况证明代入值的等式。 -/ theorem subfieldEqSupEq_2 (ρ : κ → MvPolynomial ι ℤ) (B : ProjH (fun _ : κ => n)) :
    ev (ResGeo.PFC p) (depAux_75 κ n) (subfieldSubgroup_3 φ s p ρ) (ev (ResGeo.PFC p) (fun _ : κ => n) (sinA κ n p) (monomial B 1)) =
      supId (κ := κ) (φ := φ) (s := s) p n (ev (ResGeo.PFC p) (fun _ : κ => n)
        (fun c => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c)) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : psIdl (ResGeo.PFC p) (depAux_75 κ n) →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s) :=
    (ev (ResGeo.PFC p) (depAux_75 κ n) (subfieldSubgroup_3 (n := n) φ s p ρ) : psIdl (ResGeo.PFC p) (depAux_75 κ n) →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s))
  let ε : psIdl (ResGeo.PFC p) (fun _ : ι => n) →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s) :=
    (supId (ι := ι) (κ := κ) (φ := φ) (s := s) p n : psIdl (ResGeo.PFC p) (fun _ : ι => n) →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s))
  have hb : ∀ b : Bool, WittVector.truncate n (WittVector.map σ (aevalId p (depAux_75 κ n) (ResGeo.PFC p) (b, c))) =
      WittVector.truncate n (subfieldSubgroup_3 φ s p ρ (b, c)) := fun b =>
    wittVecE2 (K := ResGeo.PFC p) (dep := depAux_75 κ n) (subfieldSubgroup_3 (n := n) φ s p ρ) (b, c)
  have hε : ∀ m, WittVector.map ε (aevalId p (fun _ : ι => n) (ResGeo.PFC p) m) = aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff]
    by_cases hjm : j < n
    · rw [aevalEqEqElimInr_4 p (dep := fun _ : ι => n) m hjm,
        aevalEqEqElimInr_4 p (dep := subgroupAux_11 ι κ φ n s) (.inl m) (show j < subgroupAux_11 ι κ φ n s (.inl m) from hjm)]
      show rename (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n)
        (X (⟨(m, j), hjm⟩ : inrE (fun _ : ι => n)) : psIdl (ResGeo.PFC p) (fun _ : ι => n)) = _
      exact rename_X _ _
    · rw [aevalEqEqZero_8 p (dep := fun _ : ι => n) m hjm,
        aevalEqEqZero_8 p (dep := subgroupAux_11 ι κ φ n s) (.inl m) (show ¬ j < subgroupAux_11 ι κ φ n s (.inl m) from hjm), map_zero]
  have htrAux : WittVector.truncate n (WittVector.map σ (sinA κ n p c)) =
      WittVector.truncate n (WittVector.map ε (aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c))) := by
    rw [ArFm.mvP7, funext hε, sinA, map_add, map_add, hb, hb, ← map_add]
    congr 1
    show aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inr (.inl c)) +
      (aeval (fun m => aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inl m)) (ρ c) -
        aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inr (.inl c))) = _
    ring
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) htrAux
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, WittVector.map_coeff] at h
  exact h
end depAux_154
section mono
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]
/-- 逐点验证积的归属条件。 -/ theorem subfieldSubfieldSubgroup_3 (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : ProjH (depAux_75 κ n)) : ev (ResGeo.PFC p) (depAux_75 κ n) (subfieldSubgroup_3 (n := n) φ s p ρ) (monomial a 1) ∈
      smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) 1 (k * idlEqP p (valLtOne2 (Finset.univ : Finset (Bool × κ))) a) := by
  have h := depFinsupp2 (K := ResGeo.PFC p) (dep := depAux_75 κ n) (dep4 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) n Finset.univ)
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ c)
    (fun v : inrE (depAux_75 κ n) => (k : ℤ) * (dep3 p n Finset.univ v : ℤ)) (subfieldSubgroup_3 (n := n) φ s p ρ) (fun v => by
      have h1 := (depSubgroup_2 (φ := φ) (s := s) (n := n) p hk ρ hρ v.1.1 v.1.2) v.1.2 le_rfl
      have e : (k : ℤ) * (dep3 p n Finset.univ v : ℤ) = (k : ℤ) * (p : ℤ) ^ v.1.2 := by simp [dep3, depAux_75]
      rw [e]; exact h1) a
  rw [finsuppEq_36] at h
  refine depIffSupp.2 fun b hb => ?_
  have h2 := WVD.mvPIffSupp.1 h b hb
  rw [WVD.finsupp2] at h2
  have h3 : (Finsupp.weight (dep3 p n (Finset.univ : Finset (sgA ι κ φ s))) b : ℝ) ≤
      k * (Finsupp.weight (dep3 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) := by exact_mod_cast h2
  have e1 : idlEqP p (1 : sgA ι κ φ s → ℝ) b = idlEqP p (valLtOne2 (Finset.univ : Finset (sgA ι κ φ s))) b := by
    congr 1; funext l; simp [valLtOne2]
  rw [e1, finsuppEq_92 (p := p) (dep := subgroupAux_11 ι κ φ n s) (n := n) (addBound_32 hn) Finset.univ b, finsuppEq_92 (p := p) (dep := depAux_75 κ n) (n := n) (fun _ => le_rfl) Finset.univ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  calc (Finsupp.weight (dep3 p n (Finset.univ : Finset (sgA ι κ φ s))) b : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (dep3 p n (Finset.univ : Finset (sgA ι κ φ s))) b : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ k * (Finsupp.weight (dep3 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := mul_le_mul_of_nonneg_right h3 hp
    _ = _ := by ring
/-- 逐步推得ev的归属条件。 -/ theorem subfieldSubfieldSubgroup_4 (hn : 0 < n) (ρ : κ → MvPolynomial ι ℤ) (a : ProjH (depAux_75 κ n)) :
    ev (ResGeo.PFC p) (depAux_75 κ n) (subfieldSubgroup_3 (n := n) φ s p ρ) (monomial a 1) ∈
      smDep3 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (valLtOne2 (subgroupAux_29 (ι := ι) (φ := φ) (s := s) κ)) (idlEqP p (valLtOne2 (univFilter_12 κ)) a) := by
  have h := depFinsupp2 (K := ResGeo.PFC p) (dep := depAux_75 κ n) (WVD.mvP14 (ResGeo.PFC p) fun w : inrE (subgroupAux_11 ι κ φ n s) =>
      -(dep3 p n (subgroupAux_29 (ι := ι) (φ := φ) (s := s) κ) w : ℤ))
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ c)
    (fun v : inrE (depAux_75 κ n) => -(dep3 p n (univFilter_12 κ) v : ℤ)) (subfieldSubgroup_3 (n := n) φ s p ρ) (subfieldSubgroupMemSubfield_2 p ρ) a
  rw [finsupp16] at h
  refine depIffSupp3.2 fun b hb => ?_
  have h2 := WVD.mvPIffSupp.1 h b hb
  rw [finsupp16] at h2
  have h3 : (Finsupp.weight (dep3 p n (univFilter_12 κ)) a : ℝ) ≤ (Finsupp.weight (dep3 p n (subgroupAux_29 (ι := ι) (φ := φ) (s := s) κ)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [finsuppEq_92 (p := p) (dep := subgroupAux_11 ι κ φ n s) (n := n) (addBound_32 hn) _ b, finsuppEq_92 (p := p) (dep := depAux_75 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (dep3 p n (univFilter_12 κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (dep3 p n (univFilter_12 κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
variable {p} in
/-- 逐步推得algIndepEqZero的归属条件。 -/ theorem subgroupSubfield_3 (hn : 0 < n) {k : ℕ} (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (g : ι → Fin (trEnd ι n s k + 1)) (a : ProjH (depAux_75 κ n)) :
    algIndepEqZero (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
             (ev (ResGeo.PFC p) (depAux_75 κ n) (subfieldSubgroup_3 (n := n) φ s p ρ) (monomial a 1)) ∈
      smDep3 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (valLtOne2 (subgroupAux_10 (ι := ι) (φ := φ) κ i)) (idlEqP p (valLtOne2 (EsImpl κ)) a) := by
  have h := depFinsupp2 (K := ResGeo.PFC p) (dep := depAux_75 κ n) (dep10 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) n (subgroupAux_10 (ι := ι) (φ := φ) κ i)
      (wittVec2 p (ResGeo.PFC p) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g))))))
    (fun c => pMemDep_5 p _ _ _) (fun v : inrE (depAux_75 κ n) => -(dep3 p n (EsImpl κ) v : ℤ)) (subfieldSubgroup_3 (n := n) φ s p ρ)
    (subfieldSubgroupMemDep_2 hn z ρ u i g) a
  rw [finsupp16] at h
  have h' := AddSubgroup.mem_comap.1 h
  refine depIffSupp3.2 fun b hb => ?_
  have h2 := WVD.mvPIffSupp.1 h' b hb
  rw [finsupp16] at h2
  have h3 : (Finsupp.weight (dep3 p n (EsImpl κ)) a : ℝ) ≤ (Finsupp.weight (dep3 p n (subgroupAux_10 (ι := ι) (φ := φ) κ i)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [finsuppEq_92 (p := p) (dep := subgroupAux_11 ι κ φ n s) (n := n) (addBound_32 hn) _ b, finsuppEq_92 (p := p) (dep := depAux_75 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (dep3 p n (EsImpl κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (dep3 p n (EsImpl κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
end mono
section main
open APF.PPM (sm6)
/-- 用归纳法证明 q ∈ smSm3 p dep N y (sm6.sm45 x₀ l)。 -/ theorem qMemDep_11 {τ V : Type} [Fintype τ] [DecidableEq τ] (p : ℕ) [Fact p.Prime] (dep : τ → ℕ) (N : ℝ)
    (y : V → τ → ℤ) (x₀ : sm6 (IhCases τ V)) (l : List (sm6 (IhCases τ V)))
    {q : smDep5 p dep (ResGeo.PFC p) N} (h₀ : q ∈ smSm3 p dep N y x₀) (h : ∀ x ∈ l, q ∈ smSm3 p dep N y x) : q ∈ smSm3 p dep N y (sm6.sm45 x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    show q ∈ smSm3 p dep N y x ⊓ smSm3 p dep N y (sm6.sm45 x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')⟩
/-- 求出 σ G * A 的等价表达式。 -/ theorem mulEqSupp2 {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S] (σ : MvPolynomial τ K →ₐ[K] S)
    (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop) [DecidablePred P] : σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial a (G.coeff a) = G.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
end main
end OfDvdSumNonposTheory
open OfDvdSumNonposTheory in
/-- 分情况证明条件 CardMvPolyCond_6。 -/ theorem sizedSupLeSupRight : CardMvPolyCond_6 := by
  intro hcongAux_6 ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ _ _ hcong i B A DA hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (sgA ι κ φ s)) l, 0 ≤ valLtOne2 T l := fun T l => by unfold valLtOne2; split_ifs <;> norm_num
  have hmodAux : ∀ v l, eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ subgroupAux_11 ι κ φ n s l] := fun v l =>
    ((hcong v l).symm).of_dvd (pow_dvd_pow _ (addBound_32 hn l))
  rw [← subfieldEqSupEq_2 p ρ B, mulEqSupp2 _ _ A (fun a => intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_12 κ)) a)]
  set G := ev (ResGeo.PFC p) (fun _ : κ => n) (sinA κ n p) (monomial B 1) with hG
  set σ := ev (ResGeo.PFC p) (depAux_75 κ n) (subfieldSubgroup_3 (n := n) φ s p ρ) with hσ
  have hdegAux : ∀ a ∈ G.support, idlEqP p (valLtOne2 (Finset.univ : Finset (Bool × κ))) a = idlEqP p 1 B := fun a ha => by
    have e1 : idlEqP p (1 : κ → ℝ) B = idlEqP p (valLtOne2 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [valLtOne2]
    rw [e1, finsuppEq_92 (p := p) (dep := depAux_75 κ n) (n := n) (fun _ => le_rfl) _ a,
      finsuppEq_92 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, finsuppEq_63 p B a ha]
  have hOT : ∀ S : Finset (ProjH (depAux_75 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ smDep5 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) N := fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := subfieldSubfieldSubgroup_3 (φ := φ) (s := s) p hn hk ρ hρ a
      rw [hdegAux a (hS ha)] at h1
      have h2 := mulDep (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact depIffSupp4.2 fun b hb => (depIffSupp.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_12 κ)) a), G.coeff a • σ (monomial a 1) * A ∈
      smDep4 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) (y' (.inl ())))
        (valLtOne2 (subgroupAux_29 (ι := ι) (φ := φ) (s := s) κ)) (intermediateFieldAux_2 k s * N) := by
    refine hcongAux_6 p (subgroupAux_11 ι κ φ n s) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inl ())) (y' (.inl ())) _ _ (intermediateFieldAux_2 k s * N)
      (fun l _ => hmodAux _ l) subset_rfl ?_
    have h0 : wittVec2 p (ResGeo.PFC p) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inl ())) = 0 :=
      funext fun l => by simp [wittVec2, eisensteinSeriesUpperHalfPlane]
    rw [h0, depE9]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ha2Aux := (Finset.mem_filter.1 ha).2
    have h1 := subfieldSubfieldSubgroup_4 (φ := φ) (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ smDep7 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p)
        (valLtOne2 (subgroupAux_29 (ι := ι) (φ := φ) (s := s) κ)) (intermediateFieldAux_2 k s * N) :=
      depIffSupp5.2 fun b hb => ha2Aux.trans_le (depIffSupp3.1 h1 b hb)
    have h3 := mulDep6 h2 (depIffSupp3.2 fun b _ => degNonneg (hω _) b : A ∈ smDep3 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have hspecA : ∀ g : ι → Fin (trEnd ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_12 κ)) a), G.coeff a • σ (monomial a 1) * A ∈
        smDep4 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) (y' (.inr (.inr (i, g)))))
          (valLtOne2 (subgroupAux_10 (ι := ι) (φ := φ) κ i)) (2 * intermediateFieldAux_2 k s * N) := by
    intro g
    refine hcongAux_6 p (subgroupAux_11 ι κ φ n s) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) (y' (.inr (.inr (i, g)))) _ _
      (2 * intermediateFieldAux_2 k s * N) (fun l _ => hmodAux _ l) subset_rfl ?_
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨ha1Aux, ha2Aux⟩ := Finset.mem_filter.1 ha
    have hsplit : idlEqP p (valLtOne2 (Finset.univ : Finset (Bool × κ))) a = idlEqP p (valLtOne2 (univFilter_12 κ)) a + idlEqP p (valLtOne2 (EsImpl κ)) a := by
      rw [← addEq_540]; congr 1; funext toAffPt
      rcases toAffPt with ⟨b, c⟩; cases b <;> simp [valLtOne2, univFilter_12, EsImpl]
    have hE : 2 * intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (EsImpl κ)) a := by
      have := hdegAux a ha1Aux; push_neg at ha2Aux; linarith
    have h1 := subgroupSubfield_3 (p := p) (φ := φ) (s := s) hn z ρ u i g a
    have h2 : σ (monomial a 1) ∈ smDep4 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p)
        (wittVec2 p (ResGeo.PFC p) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (valLtOne2 (subgroupAux_10 (ι := ι) (φ := φ) κ i)) (2 * intermediateFieldAux_2 k s * N) :=
      Submodule.mem_comap.2 (depIffSupp5.2 fun b hb => hE.trans_le (depIffSupp3.1 h1 b hb))
    have h3 := mulDep5 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold IsSuppBelow
  refine ⟨add_mem (hOT _ (Finset.filter_subset _ _)) (hOT _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ smSm3 p (subgroupAux_11 ι κ φ n s) N y' (singleLe κ n i) ⊔ smSm3 p (subgroupAux_11 ι κ φ n s) N y' (natAddZeta κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, hOT _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, hOT _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold singleLe
  refine qMemDep_11 p _ N y' _ _ (hspecA _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hspecA g
end Arithmetic.ConstTuple
end
end

section -- P.M20729
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
section lists
/-- 求出 (L.map fun f => w f * c f).sum 的等价表达式。 -/ theorem sumEq_80 {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, c f = D) :
    (L.map fun f => w f * c f).sum = (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun f hf => h f (List.mem_cons_of_mem a hf)), h a (by simp), add_mul]
/-- 求出 ((L.filter q).map a).sum 的等价表达式。 -/ theorem filterEqSum {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]
/-- 改写后证明和式的归属条件。 -/ theorem univEq_6 {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum = ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [filterEqSum, Finset.sum_filter]
  exact Finset.sum_map_toList _ _
end lists
section specIdentity
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ} {y : V → ι → ℤ}
/-- 证明 comapA p dep N y x x' 非负。 -/ theorem comapNonneg (h1 : MvPolyAlgNumbers) (x x' : sm6 (IhCases ι V)) : 0 ≤ comapA p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1
/-- 证明 comapA p dep N y x x' = 0。 -/ theorem comapEqZero (h1 : MvPolyAlgNumbers) {x x' : sm6 (IhCases ι V)} (h : smSm3 p dep N y x' ≤ smSm3 p dep N y x) :
    comapA p dep N y x x' = 0 := (h1 p dep N y x x' x').2.2.2.2.1 h
/-- 给出 comapA p dep N y x x'' 的上界。 -/ theorem comapBound_4 (h1 : MvPolyAlgNumbers) (x x' x'' : sm6 (IhCases ι V)) :
    comapA p dep N y x x'' ≤ comapA p dep N y x x' + comapA p dep N y x' x'' := (h1 p dep N y x x' x'').2.2.2.2.2.1
/-- 给出 comapA p dep N y x (x' ⊓ x'') 的上界。 -/ theorem comapBound_3 (h1 : MvPolyAlgNumbers) (x x' x'' : sm6 (IhCases ι V)) :
    comapA p dep N y x (x' ⊓ x'') ≤ comapA p dep N y x x' + comapA p dep N y x x'' := (h1 p dep N y x x' x'').2.2.2.2.2.2.1
/-- 给出 smSm3 p dep N y (.atom (.t v T θ)) 的上界。 -/ theorem depBound_16 (h1f : PrimeDepCond_5) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l ≡ y w l [ZMOD (p : ℤ) ^ dep l]) : smSm3 p dep N y (.atom (.t v T θ)) ≤ smSm3 p dep N y (.atom (.t w T' θ)) := by
  show (smDep4 dep _ (wittVec2 p _ (y v)) (valLtOne2 T) (θ * N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype ≤
    (smDep4 dep _ (wittVec2 p _ (y w)) (valLtOne2 T') (θ * N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype
  exact Submodule.comap_mono (h1f p dep (y v) (y w) T T' (θ * N) hc hT)
/-- 给出 smSm3 p dep N y (sm6.sm45 x₀ l) 的上界。 -/ theorem depBound_15 {x₀ b : sm6 (IhCases ι V)} {l : List (sm6 (IhCases ι V))} (hb : b ∈ l) :
    smSm3 p dep N y (sm6.sm45 x₀ l) ≤ smSm3 p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change smSm3 p dep N y a ⊓ smSm3 p dep N y (sm6.sm45 x₀ t) ≤ smSm3 p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)
/-- 改写后证明商的比较关系。 -/ theorem sumLeRel {r : SmRules ι V} {o : V} {dp : V → ι → ℝ} {R D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * comapA p dep N y r.S (r.K o) ≤ (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (comapA p dep N y r.S f.P + comapA p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / R)
    (hP : ∀ f ∈ r.pl, comapA p dep N y r.S f.P = D)
    (hz : ∀ f ∈ r.pl, comapA p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * comapA p dep N y r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + 1 / R := by
  have e : (r.pl.map fun f => dp r.z f.ϖ * f.g * (comapA p dep N y r.S f.P + comapA p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D := sumEq_80 r.pl (fun f => dp r.z f.ϖ * f.g)
      (fun f => comapA p dep N y r.S f.P + comapA p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [e] at hR
  exact hR
end specIdentity
section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
/-- 借助整数运算证明 subgroupAux_11 ι κ φ n s l ≤ n。 -/ private theorem addBound_32 (hn : 0 < n) (l : sgA ι κ φ s) : subgroupAux_11 ι κ φ n s l ≤ n := by
  rcases l with m | c | castGt | matrixMvPoly | u <;> simp [subgroupAux_11] <;> omega
/-- 化简后得到inr的归属条件。 -/ theorem inrMemSubgroup (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : sgA ι κ φ s) ∈ (subgroupAux_10 κ i : Finset (sgA ι κ φ s)) := by
  simp [subgroupAux_10]
/-- 逐步推得subgroupAux_10的包含关系。 -/ theorem subgroupInclusion {i j : Fin s} (h : j ≤ i) : (subgroupAux_10 κ j : Finset (sgA ι κ φ s)) ⊆ subgroupAux_10 κ i := by
  intro l hl
  rcases l with m | c | castGt | ⟨j', m⟩ | u <;> simp [subgroupAux_10] at hl ⊢
  exact hl.trans h
/-- 化简后得到subgroupAux_29的包含关系。 -/ theorem subgroupInclusion_2 (i : Fin s) : (subgroupAux_29 κ : Finset (sgA ι κ φ s)) ⊆ subgroupAux_10 κ i := by
  intro l hl
  rcases l with m | c | castGt | ⟨j', m⟩ | u <;> simp [subgroupAux_10, subgroupAux_29] at hl ⊢
/-- 用sgA定义 subgroupMvPoly。 -/ def subgroupMvPoly {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) :
    sgA ι κ φ s → MvPolynomial (Fin d) ℤ
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, f))) => rename e (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0
/-- 用sgA定义 sg22。 -/ def sg22 (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) (w : ι → ℤ) :
    sgA ι κ φ s → ℤ
  | .inl m => w m
  | .inr (.inl c) => eval w (ρ c)
  | .inr (.inr (.inl (j, f))) => eval w (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then w m else 0
  | .inr (.inr (.inr (.inr _))) => 0
/-- 分情况证明左端表达式等于 sg22 ρ u i w l。 -/ theorem evalEqSubgroup {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (w : ι → ℤ) (l : sgA ι κ φ s) : eval (fun a => w (e.symm a)) (subgroupMvPoly e ρ u i l) = sg22 ρ u i w l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> simp only [subgroupMvPoly, sg22] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]
/-- 分情况证明s的等式。 -/ theorem inrSubgroup (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (trEnd ι n s k + 1)) (l : sgA ι κ φ s) :
    eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l = sg22 ρ u i (fun m => (g m : ℤ)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  all_goals first
    | rfl
    | (simp only [eisensteinSeriesUpperHalfPlane, sg22]; split_ifs <;> rfl)
/-- 分情况证明乘方的等式。 -/ theorem subgroupAux_46 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (hρ : ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)) (l : sgA ι κ φ s) :
    sg22 ρ u i z l ≡ eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) l [ZMOD (p : ℤ) ^ n] := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.2 (hρ c)
  · exact Int.ModEq.refl _
  · simp only [sg22, eisensteinSeriesUpperHalfPlane]
    split_ifs <;> exact Int.ModEq.refl _
  · exact Int.ModEq.refl _
/-- 逐步推得s的等式。 -/ theorem inrInl_14 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {i j : Fin s} (h : j ≤ i) (l : sgA ι κ φ s) (hl : l ∈ (subgroupAux_10 κ j : Finset (sgA ι κ φ s))) :
    eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl j)) l = eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u'
  all_goals first
    | rfl
    | (simp [subgroupAux_10] at hl; simp [eisensteinSeriesUpperHalfPlane, hl, hl.trans h])
/-- 化简后得到s的等式。 -/ theorem inlInr_42 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (l : sgA ι κ φ s) (hl : l ∈ (subgroupAux_29 κ : Finset (sgA ι κ φ s))) :
    eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inl ()) l = eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u' <;> simp [subgroupAux_29] at hl <;> rfl
/-- 逐步推得关于乘方的断言。 -/ theorem elimTraceEnd_6 (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
    {y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ} (hy : CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u))
    {v w : elim6 ι s (trEnd ι n s k)} {l : sgA ι κ φ s}
    (h : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u v l = eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u w l) :
    y' v l ≡ y' w l [ZMOD (p : ℤ) ^ subgroupAux_11 ι κ φ n s l] := ((hy v l).trans (by rw [h]; exact (hy w l).symm)).of_dvd (pow_dvd_pow _ (addBound_32 hn l))
end spec
section main
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
/-- 证明smSm3的比较关系。 -/ theorem depBoundSubgroupInclusion (h1f : PrimeDepCond_5) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ}
    (hy : CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u)) (i : Fin s) :
    smSm3 p (subgroupAux_11 ι κ φ n s) N y' (natAddZeta (ι := ι) (φ := φ) (s := s) (k := k) κ n) ≤
      smSm3 p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 (ι := ι) (φ := φ) (k := k) κ n i) :=
  depBound_16 h1f (subgroupInclusion_2 i) (fun l hl => elimTraceEnd_6 hn hy (inlInr_42 z ρ u i l hl))
/-- 证明smSm3的比较关系。 -/ theorem depBoundSubgroupInclusion_2 (h1f : PrimeDepCond_5) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ}
    (hy : CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u)) {i j : Fin s} (h : j ≤ i) :
    smSm3 p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 (ι := ι) (φ := φ) (k := k) κ n j) ≤
      smSm3 p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 (ι := ι) (φ := φ) (k := k) κ n i) :=
  depBound_16 h1f (subgroupInclusion h) (fun l hl => elimTraceEnd_6 hn hy (inrInl_14 z ρ u h l hl))
/-- 分情况证明smSm3的比较关系。 -/ theorem constantSizeCUnfold_2 (h1f : PrimeDepCond_5) (h2 : C2Impl) (h11Aux : ConstantSizeCIntermediateField) (hk : 1 ≤ k) (hsk : s ≤ k)
    (hι : Fintype.card ι ≤ k) (hn : 0 < n) (hnk : n ≤ k) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) (hp : constantSizeC k < p) {N : ℝ} (hN : (constantSizeC k : ℝ) ≤ N)
    {y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ} (hy : CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u))
    (i : Fin s) : smSm3 p (subgroupAux_11 ι κ φ n s) N y' (singleLe (ι := ι) (φ := φ) (k := k) κ n i) ≤
      smSm3 p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 (ι := ι) (φ := φ) (k := k) κ n i) := by
  obtain ⟨-, hθ, -, -, hE, -, -⟩ := h11Aux k s hk hsk
  have hR : (0 : ℝ) < constantSizeC k := by unfold constantSizeC; positivity
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have hspecA : arTuple2 (Fintype.card ι) n (intermediateFieldAux_7 k s) < p := lt_trans (hE _ _ hι hnk).1 hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((intermediateFieldAux_7 k s : ℕ) : ℝ) * (intermediateFieldAux_2 k s * N) := by
    have h0 : (k : ℝ) / intermediateFieldAux_2 k s ≤ intermediateFieldAux_7 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
  have hdegAux : ∀ l, (subgroupMvPoly (Fintype.equivFin ι) ρ u i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
    · simp only [subgroupMvPoly, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · exact (totalDegree_rename_le _ _).trans (hu j j.2 f)
    · simp only [subgroupMvPoly]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [subgroupMvPoly]
  intro q hq
  change (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) ∈ smDep4 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p)
    (wittVec2 p (ResGeo.PFC p) (y' (.inr (.inl i)))) (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldAux_2 k s * N)
  have hQ : (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) ∈ smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) 1 N :=
    depIffSupp.2 fun a ha => (depIffSupp4.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤ arTuple2 (Fintype.card ι) n (intermediateFieldAux_7 k s)) →
      (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) ∈ smDep4 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p)
        (wittVec2 p (ResGeo.PFC p) fun l => eval ω (subgroupMvPoly (Fintype.equivFin ι) ρ u i l)) (valLtOne2 (subgroupAux_10 κ i))
        (intermediateFieldAux_2 k s * N + intermediateFieldAux_2 k s * N) := by
    intro ω hω
    let g : ι → Fin (trEnd ι n s k + 1) := fun m =>
      ⟨(ω (Fintype.equivFin ι m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    have hg : ∀ m, (g m : ℤ) = ω (Fintype.equivFin ι m) := fun m => Int.toNat_of_nonneg (hω _).1
    have hSc4 : ω = fun a => (g ((Fintype.equivFin ι).symm a) : ℤ) := by
      funext a
      rw [hg, Equiv.apply_symm_apply]
    have htRank : ∀ l, eval ω (subgroupMvPoly (Fintype.equivFin ι) ρ u i l) =
        eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l := by
      intro l
      rw [inrSubgroup, hSc4]
      exact evalEqSubgroup (Fintype.equivFin ι) ρ u i (fun m => (g m : ℤ)) l
    unfold singleLe at hq
    have hmem := depBound_15 (p := p) (dep := subgroupAux_11 ι κ φ n s) (N := N) (y := y')
      (List.mem_map.2 ⟨g, by simp, rfl⟩) hq
    change (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) ∈ smDep4 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p)
      (wittVec2 p (ResGeo.PFC p) (y' (.inr (.inr (i, g))))) (valLtOne2 (subgroupAux_10 κ i)) (2 * intermediateFieldAux_2 k s * N) at hmem
    have h3 := h1f p (subgroupAux_11 ι κ φ n s) (y' (.inr (.inr (i, g))))
      (fun l => eval ω (subgroupMvPoly (Fintype.equivFin ι) ρ u i l)) (subgroupAux_10 κ i) (subgroupAux_10 κ i) (2 * intermediateFieldAux_2 k s * N)
      (fun l _ => by
        show y' (.inr (.inr (i, g))) l ≡ eval ω (subgroupMvPoly (Fintype.equivFin ι) ρ u i l) [ZMOD (p : ℤ) ^ subgroupAux_11 ι κ φ n s l]
        rw [htRank]
        exact (hy _ l).of_dvd (pow_dvd_pow _ (addBound_32 hn l))) subset_rfl hmem
    rwa [show 2 * intermediateFieldAux_2 k s * N = intermediateFieldAux_2 k s * N + intermediateFieldAux_2 k s * N by ring] at h3
  have key := h2 (Fintype.card ι) n (intermediateFieldAux_7 k s) p hspecA (ResGeo.PFC p) (sgA ι κ φ s) (subgroupAux_11 ι κ φ n s)
    (subgroupMvPoly (Fintype.equivFin ι) ρ u i) k (subgroupAux_10 κ i) N (intermediateFieldAux_2 k s * N) (intermediateFieldAux_2 k s * N) q (addBound_32 hn) hdegAux
    (mul_pos hθ hNpos) hM hQ hgr (fun a => z ((Fintype.equivFin ι).symm a))
  refine h1f p (subgroupAux_11 ι κ φ n s) (fun l => eval (fun a => z ((Fintype.equivFin ι).symm a))
    (subgroupMvPoly (Fintype.equivFin ι) ρ u i l)) (y' (.inr (.inl i))) (subgroupAux_10 κ i) (subgroupAux_10 κ i) (intermediateFieldAux_2 k s * N)
    (fun l _ => ?_) subset_rfl key
  show eval (fun a => z ((Fintype.equivFin ι).symm a)) (subgroupMvPoly (Fintype.equivFin ι) ρ u i l) ≡
    y' (.inr (.inl i)) l [ZMOD (p : ℤ) ^ subgroupAux_11 ι κ φ n s l]
  rw [evalEqSubgroup]
  exact ((subgroupAux_46 (k := k) z ρ u i (fun c => (hρ c).2) l).trans (hy _ l).symm).of_dvd
    (pow_dvd_pow _ (addBound_32 hn l))
end main
section valEqZero23
/-- 以 (k : ℝ) ^ 2 / (3 * eCImpl k) 定义此量。 -/ def constantSizeCAux (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * eCImpl k)
/-- 用商定义 eRImpl。 -/ def eRImpl (k s : ℕ) : ℝ := 1 / ((constantSizeC k : ℝ) * (mvPolyBound k s 1 * eCImpl k))
/-- 证明 eCImpl k 为正。 -/ private theorem valuePos_28 {k : ℕ} (hk : 1 ≤ k) : 0 < eCImpl k := by
  have hk0Aux : (0 : ℝ) < k := by exact_mod_cast hk
  unfold eCImpl
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos hk0Aux 2))
/-- 用多项式估计证明 eCImpl k / (k : ℝ) ^ 2 ≤ 1。 -/ theorem powLeOne {k : ℕ} (hk : 1 ≤ k) : eCImpl k / (k : ℝ) ^ 2 ≤ 1 := by
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1Aux
  rw [div_le_one (by linarith)]
  unfold eCImpl
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith
/-- 改写后证明 mvPolyBound k s j 为正。 -/ private theorem valuePos_24 {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < mvPolyBound k s j := by
  have hk0Aux : (0 : ℝ) < k := by exact_mod_cast hk
  unfold mvPolyBound
  rw [if_neg hj]
  apply mul_pos
  · unfold mvPolyGt
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) hk0Aux))
  · exact pow_pos (div_pos (valuePos_28 hk) (pow_pos hk0Aux 2)) _
/-- 借助整数运算证明 mvPolyBound k s 1 ≤ mvPolyBound k s j。 -/ theorem unfoldIfNegLe {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : mvPolyBound k s 1 ≤ mvPolyBound k s j := by
  have hk0Aux : (0 : ℝ) < k := by exact_mod_cast hk
  unfold mvPolyBound
  rw [if_neg one_ne_zero, if_neg (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by unfold mvPolyGt; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (valuePos_28 hk).le (sq_nonneg _)) (powLeOne hk) (by omega)
end valEqZero23
/-- 用归纳法证明条件 evalDistinct_5。 -/ theorem valuePosOneNeZero : evalDistinct_5 := by
  intro h1 h1f h2 h11Aux ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk z ρ u x p _ N y' dp dq hρ hu hp hN hPowBd4 hy hdpImpl
    hMatBd hR
  have hk : 1 ≤ k := by omega
  have he := valuePos_28 hk
  have hc1 : 0 < mvPolyBound k s 1 := valuePos_24 hk one_ne_zero
  have hR0Aux : (0 : ℝ) < constantSizeC k := by unfold constantSizeC; positivity
  have hA : 0 ≤ constantSizeCAux k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ eRImpl k s := (one_div_pos.2 (mul_pos hR0Aux (mul_pos hc1 he))).le
  let r : ℕ → ℝ := fun j =>
    if h : j < s then comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n ⟨j, h⟩) (sgElim κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (sgElim κ n x i) := fun i => dif_pos i.2
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact comapNonneg h1 _ _
    · exact le_rfl
  have hSYImpl : ∀ i : Fin s, comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (natAddZeta κ n) = 0 :=
    fun i => comapEqZero h1 (depBoundSubgroupInclusion h1f hn hy i)
  have ext4 : ∀ i j : Fin s, j ≤ i → comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (submodSubgroup_2 κ n j) = 0 :=
    fun i j h => comapEqZero h1 (depBoundSubgroupInclusion_2 h1f hn hy h)
  have hSLeSubmodCompletion : ∀ i : Fin s, comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (singleLe κ n i) = 0 :=
    fun i => comapEqZero h1 (constantSizeCUnfold_2 h1f h2 h11Aux hk hsk hι hn hnk hρ hu hp hN hy i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero]
      exact (hSYImpl i).le
    | succ j ih =>
      intro hj
      have hi := i.2
      have hjs : j < s := by omega
      have hji : (⟨j, hjs⟩ : Fin s) ≤ i := show j ≤ (i : ℕ) by omega
      rw [subgroupElim_3, dif_pos hjs, Finset.sum_range_succ]
      refine (comapBound_3 h1 _ _ _).trans ?_
      have h2' := comapBound_4 (p := p) (dep := subgroupAux_11 ι κ φ n s) (N := N) (y := y') h1 (submodSubgroup_2 κ n i)
        (submodSubgroup_2 κ n ⟨j, hjs⟩) (sgElim κ n x ⟨j, hjs⟩)
      rw [ext4 i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have hstepA : ∀ i : Fin s, r i ≤ constantSizeCAux k * ∑ j ∈ Finset.range i, r j + eRImpl k s := by
    intro i
    rw [hrj i]
    have hRangeEqSumNonneg_2 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
    have hD : comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (comapBound_3 h1 _ _ _).trans ?_
      rw [hSYImpl i, add_zero]
      refine (comapBound_3 h1 _ _ _).trans ?_
      rw [hSLeSubmodCompletion i, add_zero]
      exact hpre i i le_rfl
    have hD0 := comapNonneg (p := p) (dep := subgroupAux_11 ι κ φ n s) (N := N) (y := y') h1 (submodSubgroup_2 κ n i)
      (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n)
    have hClBallMem := comapNonneg (p := p) (dep := subgroupAux_11 ι κ φ n s) (N := N) (y := y') h1 (submodSubgroup_2 κ n i) (sgElim κ n x i)
    have hmem : subgroupElim_4 κ n x i (subgroupElim_3 κ n x i) ∈ (subgroupElim_2 ι κ φ n s k x).rules := List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).pl.map fun f =>
        dp (subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) := by
      simp only [subgroupElim_4, List.map_map, Function.comp_def, hdpImpl]
      exact univEq_6 _ _
    have hrule : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) - intermediateFieldAux_14 k s (i + 1) (subEvalEq x i)) *
          comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (sgElim κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) *
          comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n) + 1 / (constantSizeC k : ℝ) := by
      have h := sumLeRel (dep := subgroupAux_11 ι κ φ n s) (N := N) (y := y') (o := (.inl () : elim6 ι s (trEnd ι n s k)))
        (dp := dp) (R := (constantSizeC k : ℝ))
        (D := comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n)) (hR _ hmem)
        (fun f hf => by obtain ⟨pairIdentity, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨pairIdentity, -, rfl⟩ := List.mem_map.1 hf
          exact comapEqZero h1 (depBound_16 h1f (Finset.singleton_subset_iff.2 (inrMemSubgroup i i pairIdentity))
            (fun l _ => Int.ModEq.refl _)))
      rw [hsum] at h
      exact h
    have hXAux_3 := hMatBd.2.1 i
    have hXAux_2 := hMatBd.2.2 i
    have hS0 : 0 ≤ ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) :=
      Finset.sum_nonneg fun f hf => mul_nonneg (hMatBd.1 i f (Finset.mem_filter.1 hf).2) (le_max_left _ _)
    have hc : mvPolyBound k s 1 ≤ mvPolyBound k s (i + 1) := unfoldIfNegLe hk (by omega)
    have hcpos : 0 < mvPolyBound k s (i + 1) := valuePos_24 hk (by omega)
    have heAux : eCImpl k ≠ 0 := he.ne'
    have hOneLeC_3 : mvPolyBound k s 1 ≠ 0 := hc1.ne'
    have hR' : (constantSizeC k : ℝ) ≠ 0 := hR0Aux.ne'
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)
    set X := comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (sgElim κ n x i)
    set D := comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n)
    set sr5 := ∑ j ∈ Finset.range i, r j
    set c := mvPolyBound k s (i + 1)
    have h3 : c * eCImpl k * X ≤ c * (k : ℝ) ^ 2 / 3 * sr5 + 1 / (constantSizeC k : ℝ) := by
      have h4 : c * eCImpl k * X ≤ (S0 - intermediateFieldAux_14 k s (i + 1) (subEvalEq x i)) * X := mul_le_mul_of_nonneg_right (by linarith) hClBallMem
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * sr5 := mul_le_mul hXAux_2 hD hD0 (by linarith)
      linarith
    have hce : 0 < c * eCImpl k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * eCImpl k * (constantSizeCAux k * sr5 + eRImpl k s) = c * (k : ℝ) ^ 2 / 3 * sr5 + c / ((constantSizeC k : ℝ) * mvPolyBound k s 1) := by
      unfold constantSizeCAux eRImpl
      field_simp
    have e2 : 1 / (constantSizeC k : ℝ) ≤ c / ((constantSizeC k : ℝ) * mvPolyBound k s 1) := by
      rw [div_le_div_iff₀ hR0Aux (mul_pos hR0Aux hc1)]
      nlinarith
    rw [e1]
    linarith
  have hExp4 : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + eRImpl k s ≤ (constantSizeCAux k + 2) ^ j * eRImpl k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ constantSizeCAux k * ∑ j' ∈ Finset.range j, r j' + eRImpl k s := hstepA ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ constantSizeCAux k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := hstepA i
  have h6Aux := hExp4 i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left h6Aux (by linarith : (0 : ℝ) ≤ constantSizeCAux k + 2)
  have bAux_3 : arTuple k s i / (constantSizeC k : ℝ) = (constantSizeCAux k + 2) ^ ((i : ℕ) + 1) * eRImpl k s := by
    unfold arTuple constantSizeCAux eRImpl
    rw [mul_one_div, div_div]
    ring
  rw [bAux_3, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]
end Arithmetic.ConstTuple
end
end

section -- P.M31250
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
namespace ContainsSpecialLinearNumField
section TotalTop
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ} {S S' S'' Z : Submodule K (psIdl K dep)}
/-- 逐步推得 smDep p dep K ω x ≤ smDep p dep K ω y。 -/ theorem depBound_3 (h : x ≤ y) : smDep p dep K ω x ≤ smDep p dep K ω y :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 给出 smDep p dep K ω x * smDep p dep K ω y 的上界。 -/ theorem depBound_13 : smDep p dep K ω x * smDep p dep K ω y ≤ smDep p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => mulDep h h'
/-- 用归纳法证明 S ^ b ≤ smDep p dep K ω (b * x)。 -/ theorem powLeDep (h : S ≤ smDep p dep K ω x) (b : ℕ) : S ^ b ≤ smDep p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using powDep (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans depBound_13
/-- 用归纳法证明 S ^ b ≤ smDep3 p dep K ω (b * x)。 -/ theorem powLeDep_2 (h : S ≤ smDep3 p dep K ω x) (b : ℕ) : S ^ b ≤ smDep3 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using powDep5 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => mulDep4 h h')
/-- 以 S ^ e * smDep p dep K ω (e * x + f * y) 为上界。 -/
theorem iteratedPreimage (e f : ℕ) : (S * smDep p dep K ω x) ^ e * smDep p dep K ω y ^ f ≤ S ^ e * smDep p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl ((mul_le_mul' (powLeDep le_rfl e) (powLeDep le_rfl f)).trans depBound_13)
/-- 以 Z 为上界。 -/ theorem pSExpand {E b c : ℕ} (h : S ≤ smDep p dep K ω y) (h' : S' ≤ smDep p dep K ω y) (h'' : S'' ≤ smDep p dep K ω y)
    (z₁ : S ^ E * smDep p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * smDep p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * smDep p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) : ((S ⊔ S' ⊔ S'') * smDep p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (psIdl K dep)}, T ≤ smDep p dep K ω y → T * smDep p dep K ω x ≤ smDep p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans depBound_13
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (powBoundAux_246 (sup_le (w h) (w h')) (w h'') _ _).trans (sup_le ?_ ((iteratedPreimage _ _).trans z₃))
  refine (mul_le_mul' (powBoundAux_246 (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((iteratedPreimage _ _).trans z₁) ((iteratedPreimage _ _).trans z₂)
end TotalTop
section CompletionCond
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ} {r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n}
/-- 求出 null p _ n k r τ γ U (j + 1) 的等价表达式。 -/
theorem nullEq (j : ℕ) : null p _ n k r τ γ U (j + 1) = null p _ n k r τ γ U j ⊔ submodSubfield_8 p n k r τ γ U j := rfl
/-- 给出 submodSubfield_8 p n k r τ γ U j 的上界。 -/
theorem infLeLeftNullLe (j : ℕ) : submodSubfield_8 p n k r τ γ U j ≤ smDep p _ _ 1 k := inf_le_left.trans inf_le_left
/-- 用归纳法证明 null p _ n k r τ γ U j ≤ smDep p _ _ 1 k。 -/ theorem nullBound_3 (j : ℕ) : null p _ n k r τ γ U j ≤ smDep p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => rw [nullEq]; exact sup_le ih (infLeLeftNullLe j)
/-- 以 Z 为上界。 -/ theorem nullLeZ (m : ℕ → ℕ) {Z : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n)} (i : ℕ) (y : ℝ)
    (h : ∀ j < i, submodSubfield_8 p n k r τ γ U j ^ m j * smDep p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    null p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * smDep p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [nullEq]
    refine (mul_le_mul' (powBoundAux_246 (nullBound_3 i) (infLeLeftNullLe i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    refine sup_le ?_ ?_
    · refine (mul_le_mul' le_rfl ((mul_le_mul' (powLeDep le_rfl _) le_rfl).trans depBound_13)).trans (ih _ fun j hj => ?_)
      refine le_trans (mul_le_mul' le_rfl (depBound_3 (le_of_eq ?_))) (h j (by omega))
      push_cast
      ring
    · refine le_trans (mul_le_mul' le_rfl (((mul_le_mul' (powLeDep le_rfl _) le_rfl).trans depBound_13).trans
        (depBound_3 ?_))) (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith
end CompletionCond
section CMProps
variable {L V : Type} [Fintype L] [DecidableEq L] (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ) (y : V → L → ℤ)
/-- 用smSm3定义 VecPow。 -/ def VecPow (w : sm6 (IhCases L V)) : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) dep) :=
  (smSm3 p dep N y w).map (smDep5 p dep (ResGeo.PFC p) N).subtype
variable {p dep N y}
/-- 证明Q的等价条件。 -/ theorem submodSubfieldIffDep {w : sm6 (IhCases L V)} {Q : psIdl (ResGeo.PFC p) dep} : Q ∈ VecPow p dep N y w ↔
    ∃ h : Q ∈ smDep5 p dep (ResGeo.PFC p) N, (⟨Q, h⟩ : smDep5 p dep (ResGeo.PFC p) N) ∈ smSm3 p dep N y w :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩
/-- 求出 VecPow p dep N y (w ⊓ w') 的等价表达式。 -/
theorem submodSubfieldEq_2 (w w' : sm6 (IhCases L V)) : VecPow p dep N y (w ⊓ w') = VecPow p dep N y w ⊔ VecPow p dep N y w' := Submodule.map_sup _ _ _
/-- 用归纳法证明 Q ∈ VecPow p dep N y (.sm45 w l)。 -/ theorem qMemSubmodSubfield_2 {w : sm6 (IhCases L V)} {l : List (sm6 (IhCases L V))} {Q : psIdl (ResGeo.PFC p) dep}
    (h : Q ∈ VecPow p dep N y w) (hl : ∀ x ∈ l, Q ∈ VecPow p dep N y x) : Q ∈ VecPow p dep N y (.sm45 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := submodSubfieldIffDep.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := submodSubfieldIffDep.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact submodSubfieldIffDep.2 ⟨h1, h2, h3⟩
end CMProps
section depAux_151
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
/-- 利用外延性证明supId的等价条件。 -/ theorem supEq_3 {Q : psIdl (ResGeo.PFC p) fun _ : ι => n} {x : ℝ} :
    supId (κ := κ) (φ := φ) (s := s) p n Q ∈ smDep p (subgroupAux_11 ι κ φ n s) _ 1 x ↔ Q ∈ smDep p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = subgroupAux_11 ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => depIffSupp.2 fun a ha => ?_, fun hQ => SigDep.renameSmDep h (ω := 1) hQ⟩
  have inj : Function.Injective (elimInrSubgroup (ι := ι) (κ := κ) (φ := φ) (s := s) n) := fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : sgA ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n v).1.2 = (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n w).1.2 := congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := depIffSupp.1 hQ (Finsupp.mapDomain (elimInrSubgroup n) a) (by
    rw [supId, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (SigDep.finsupp5 h 1 a).symm.trans_le this
/-- 给出 valLtOne2 (subgroupAux_10 κ j) l 的上界。 -/
theorem memFilterMemUnivLe {i j : Fin s} (h : j ≤ i) (l : sgA ι κ φ s) : valLtOne2 (subgroupAux_10 κ j) l ≤ valLtOne2 (subgroupAux_10 κ i) l := by
  have sub : l ∈ subgroupAux_10 (ι := ι) (φ := φ) κ j → l ∈ subgroupAux_10 (ι := ι) (φ := φ) κ i := by
    simp only [subgroupAux_10, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold valLtOne2
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]
/-- 用归纳法证明VecPow的比较关系。 -/ theorem submodSubfieldBound_2 {N : ℝ} {y : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ} (x : CardZModCond ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : VecPow p (subgroupAux_11 ι κ φ n s) N y (sgElim κ n x j) ≤ VecPow p (subgroupAux_11 ι κ φ n s) N y (subgroupElim_3 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [subgroupElim_3, dif_pos j.2, submodSubfieldEq_2]
    exact le_sup_right
  | succ i _ ih =>
    rw [subgroupElim_3]
    split_ifs
    · rw [submodSubfieldEq_2]
      exact le_sup_of_le_left ih
    · exact ih
end depAux_151
end ContainsSpecialLinearNumField
end Arithmetic.ConstTuple
end
end

section -- P.M31552
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
section depAux_159
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} {p : ℕ} [Fact p.Prime]
omit [Fintype ι] [Fintype κ] [Fintype φ] in
/-- 由定义直接得到supId的等式。 -/ theorem supEq_16 :
    supId (κ := κ) (φ := φ) (s := s) p n = rename (SigDep.elimInrDep2 (natural37 := fun _ : ι => n) (dep := subgroupAux_11 ι κ φ n s) (fun l => Sum.inl l)
        (fun _ => rfl)) := rfl
/-- 改写后证明supId的归属条件。 -/ theorem supEq_7 {γ : ℝ} {Q : psIdl (ResGeo.PFC p) (fun _ : ι => n)} (hQ : Q ∈ smDep p _ _ 1 γ) :
    supId (κ := κ) (φ := φ) (s := s) p n Q ∈ smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) 1 γ := by
  rw [supEq_16]
  exact SigDep.renameSmDep _ hQ
/-- 改写后证明左端元素属于 smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k。 -/
theorem grpOverMemDep (hn : 0 < n) {k : ℕ} (P : MvPolynomial ι (ResGeo.PFC p)) (hP : P.totalDegree ≤ k) :
    grpOver p (fun _ : ι => n) (ResGeo.PFC p) P ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k := by
  classical
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => ?_
  have h := grpDep (p := p) (K := ResGeo.PFC p) (dep := fun _ : ι => n) (fun _ => hn)
    (homogeneousComponent_isHomogeneous δ P)
  refine depIffSupp.2 fun a ha => ?_
  rw [depIffSupp2.1 h a ha]
  have hcomapAux_2 : δ ≤ k := Nat.le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hδ)) hP
  exact_mod_cast hcomapAux_2
/-- 借助整数运算证明代入值的归属条件。 -/ theorem subfieldMembership_16 (ρ : κ → MvPolynomial ι ℤ) {k : ℕ} (hρ : ∀ c, (ρ c).totalDegree ≤ k) (hn : 0 < n)
    (B : ProjH (fun _ : κ => n)) : ev (ResGeo.PFC p) (fun _ : κ => n) (fun c => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c))
      (monomial B 1) ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 (k * idlEqP p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) (ResGeo.PFC p) (m + 1) Finset.univ) 1 m
      (aevalId p (fun _ : ι => m + 1) (ResGeo.PFC p) l) := fun l => by
    have h := depMem3 (p := p) (dep := fun _ : ι => m + 1) (K := ResGeo.PFC p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) (ResGeo.PFC p) (m + 1) Finset.univ) ((k : ℕ) : ℤ) m
      (aeval (aevalId p (fun _ : ι => m + 1) (ResGeo.PFC p)) (ρ c)) := fun c => by
    have h := ArFm.totalEval (SigDep.monotoneDep (p := p)) zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : ResGeo.PFC p)) ∈ smDep p (fun _ : κ => m + 1) (ResGeo.PFC p) 1 (idlEqP p 1 B) := by
    refine depIffSupp.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact SigDep.depMemDep (fun _ => le_rfl) hz hA
end depAux_159
/-- 由 ι 推出 MvPolyPrimeCond_2。 -/ theorem mvPolyCastRingHom : MvPolyPrimeCond_2 := by
  intro ι κ φ _ _ _ n s k ρ u p _ hn hρ hu
  constructor
  · intro j hj f
    have h0 : (MvPolynomial.map (Int.castRingHom (ResGeo.PFC p)) (u j f)).support ⊆ (u j f).support := support_map_subset _ _
    have h1 : (MvPolynomial.map (Int.castRingHom (ResGeo.PFC p)) (u j f)).totalDegree ≤ k := by
      refine le_trans ?_ (hu j hj f)
      unfold totalDegree
      exact Finset.sup_mono h0
    exact supEq_7 (grpOverMemDep hn _ h1)
  · intro B
    exact supEq_7 (subfieldMembership_16 ρ hρ hn B)
end Arithmetic.ConstTuple
end
end

section -- P.M09941
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
/-- 由 F 推出 NumFieldLogDiscrCond。 -/ theorem arithmeticOneBound : NumFieldLogDiscrCond := fun F _ _ => Arithmetic.modularCard.oneBound_5 F
/-- 用多项式估计证明 (5 : ℝ) ≤ arithmeticAux_18 d r。 -/ theorem oneLePowSuccPosLe_2 (d r : ℕ) : (5 : ℝ) ≤ arithmeticAux_18 d r := by
  have h1 : 1 ≤ (d + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos d)
  have h : 5 ≤ arithmeticAux_18 d r := by
    simp only [arithmeticAux_18, arithmeticAbelianHeights_7]
    nlinarith [h1, Nat.zero_le ((d + 1) * r ^ 4)]
  exact_mod_cast h
/-- 证明关于NumFieldLmulCharpolyCond的断言。 -/
theorem hderivLiftFinrank (hderivLift : NumFieldLogDiscrCond) (hBd : BddDegA) (hunitAux_10 : RedData) : NumFieldLmulCharpolyCond arithmeticAux_18 := by
  intro F _ _ d r hd hr δ x hValueNonneg hδ1 _ _ hMatBd hbig
  subst hd
  have hl : 1 ≤ logDiscr F := hderivLift F
  have h5 : (5 : ℝ) ≤ arithmeticAux_18 (finrank ℚ F) r * logDiscr F := le_trans (oneLePowSuccPosLe_2 _ r) (le_mul_of_one_le_right (by positivity) hl)
  obtain ⟨X, hClBallMem, hX1, hInrMvPoly, hAddLeX, hGDivisibility⟩ := hBd F x δ hValueNonneg.le hδ1 hMatBd (le_trans h5 hbig)
  obtain ⟨z, hz⟩ := hunitAux_10 F r hr (δ / 2 ^ (finrank ℚ F + 2)) X hClBallMem hX1 hInrMvPoly hGDivisibility (le_trans hbig hAddLeX)
  exact ⟨AbcStatement.ht X, z, hAddLeX, hz⟩
/-- 由 F 推出 NumFieldAbcStatementCond_6。 -/
theorem hunitAux_3 (arithmeticAllDegreesForm : NumFieldMvPolyCond_46) (hU : NumFieldFinrankCond_237) (hL : NumFieldAbcStatementCond_5) : NumFieldAbcStatementCond_6 := by
  intro F _ _ r hr δ X R hAlgebraMapMemO hg hbig
  obtain ⟨hallAux, hHunit_5, hunit, finsuppSingle_53⟩ := hU F r hr X R hAlgebraMapMemO hbig
  obtain ⟨hc, hm, hnc, hlo, hhi⟩ := hL F r hr δ X R hAlgebraMapMemO hg hbig
  exact ⟨arithmeticAllDegreesForm F r R, ⟨hc, hm⟩, hallAux, hHunit_5, hunit, finsuppSingle_53, hnc, hlo, hhi⟩
/-- 由 F 推出 RedData。 -/ theorem arithmeticAux_326 (hR : NumFieldMvPolyCond_82) (hS : NumFieldAbcStatementCond_6) : RedData := by
  intro F _ _ r hr δ X hClBallMem hX1 hInrMvPoly hg hbig
  obtain ⟨R, hAlgebraMapMemO⟩ := hR F r hr X hClBallMem hX1 hInrMvPoly
  exact ⟨totalDegreeMul R, hS F r hr δ X R hAlgebraMapMemO hg hbig⟩
/-- 证明关于NumFieldLmulCharpolyCond的断言。 -/
theorem hunitAux (hunitAux_8 : MaxDerivationCond) (hMk : NumFieldIdealCond_8) (hunitAux_7 : NumFieldFinrankCond_62) (hunitAux_6 : CastRingHomSeparableCond_2)
    (hSo : PrimePowerGroupingBound) (hunitAux_5 : NumFieldLogCond_8) (hHL : NumMap) (hPN : NumFieldAbcStatementCond_3) (hPCImpl : ArithCond_161) (arithmeticAllDegreesForm : NumFieldMvPolyCond_46)
    (coeffAux_61 : BddDegreeCond_14) (hBd : BddDegreeCond_4) (hunitAux_4 : ArithCondCond_43) (hSp : ArithCondCond_4) (hNUImpl : ArithCond_272)
    (hunitAux_9 : ArithCondCond_31) (hSU : FinrankCond_9) (hSLImpl : FinrankCond_11) : NumFieldLmulCharpolyCond arithmeticAux_18 :=
  hderivLiftFinrank arithmeticOneBound (hBd (coeffAux_61 hHL) hPN hPCImpl)
    (arithmeticAux_326 (hunitAux_9 (hunitAux_4 hMk hunitAux_7 hunitAux_8) hunitAux_6 (hSp hSo hMk hunitAux_8) (hNUImpl hMk hunitAux_8) hunitAux_5) (hunitAux_3 arithmeticAllDegreesForm (hSU hunitAux_8) (hSLImpl hunitAux_8)))
end Arithmetic.F
end

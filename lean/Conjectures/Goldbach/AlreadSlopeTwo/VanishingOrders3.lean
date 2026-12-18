import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders
import Conjectures.Goldbach.AlreadSlopeTwo.LatticeRules
import Conjectures.Goldbach.AlreadSlopeTwo.IdealNorms2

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

/-! 迭代多项式的消失条件，寻找使零空间中各式同时消失的素数。 由二元齐次型各系数的共轭绝对值控制取值的大小与理想范数。 将 x 写成 a/(a+b)，按有限位的赋值和无穷位的绝对值选择辅助整数，再对加权齐次多项式应用消失估计。 -/

section -- P.M20063
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
/-- 将 sz、facBd 等组织成一组数据。 -/ class CardAbs where
  sz : ℕ → ℕ
  facBd : ∀ k, 100 * k ^ 3 + 24 ≤ sz k
  normLePow : ℕ → ℕ → ℕ → ℕ
  powBoundAux_92 : ∀ d n M, normLePow d n M ≤ arTuple2 d n M
variable [CardAbs]
/-- 用和定义 CardZModCond。 -/ abbrev CardZModCond (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (CardAbs.sz k)) × (Fin s → Fin (k * k * CardAbs.sz k + 1)) × (Fin s → φ → Fin (k + 1)) × (Fin s → φ → Bool)
/-- 用有限类型的基数定义 resultantIffRoots。 -/ def resultantIffRoots (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := CardAbs.normLePow (Fintype.card ι) n (intermediateFieldAux_7 k s)
/-- 用g定义 traceEnd_2。 -/ def traceEnd_2 {ι : Type} [Fintype ι] {n s k : ℕ} (g : ι → Fin (resultantIffRoots ι n s k + 1)) (m : ι) : Fin (trEnd ι n s k + 1) :=
  (g m).castLE (Nat.succ_le_succ (CardAbs.powBoundAux_92 _ _ _))
section subgroupElim_2
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
/-- 将 le、pos 等组织成一组数据。 -/ structure toAffPt2 : Prop where
  le : s ≤ k
  pos : 0 < intermediateFieldAux_2 k s
  count : arTuple k s s / CardAbs.sz k < (intermediateFieldAux_2 k s / 2) ^ Fintype.card (inrE (subgroupAux_11 ι κ φ n s))
  theta : 3 ≤ intermediateFieldAux_2 k s * CardAbs.sz k
  normLePow : resultantIffRoots ι n s k < CardAbs.sz k
  log : (k + 1 : ℝ) * Real.log ((gBA (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤ eCImpl k / k * CardAbs.sz k
  unifEqRoot : (k + 2) ^ s * ((1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 4) ≤ CardAbs.sz k
variable {ι κ φ s k}
/-- 用商定义 maxSubgroup。 -/ def maxSubgroup (x : CardZModCond ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) / (CardAbs.sz k : ℝ≥0)
/-- 用sgA定义 subgroupAux_14。 -/ def subgroupAux_14 (x : CardZModCond ι φ s k) : sgA ι κ φ s → ℝ≥0
  | .inl l => maxSubgroup x l
  | .inr (.inr (.inr (.inl (_, l)))) => maxSubgroup x l
  | _ => 1
/-- 以 (x.2.1 i : ℕ) / (CardAbs.sz k : ℝ) 定义此量。 -/ def subEvalEq (x : CardZModCond ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (CardAbs.sz k : ℝ)
variable (κ)
open Classical in
/-- 给出 singleLe 的逐点定义。 -/ def singleLe (i : Fin s) : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))) :=
  .sm45 (.atom (.t (.inr (.inr (i, fun _ => 0))) (subgroupAux_10 κ i) (2 * intermediateFieldAux_2 k s)))
    ((Finset.univ : Finset (ι → Fin (resultantIffRoots ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, traceEnd_2 g))) (subgroupAux_10 κ i) (2 * intermediateFieldAux_2 k s)))
open Classical in
/-- 根据条件分段定义 subgroupAux_25。 -/
def subgroupAux_25 (x : CardZModCond ι φ s k) (i : Fin s) : sgA ι κ φ s → ℝ≥0 := fun l => if l ∈ subgroupAux_10 κ i then subgroupAux_14 x l else 0
open Classical in
/-- 给出 subgroupElim_4 的逐点定义。 -/ def subgroupElim_4 (x : CardZModCond ι φ s k) (i : Fin s) (Pre : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) :
    SmRules (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)) where
  z := .inr (.inl i)
  T := subgroupAux_10 κ i
  θ := intermediateFieldAux_2 k s
  ω := subgroupAux_25 κ x i
  γ := intermediateFieldAux_14 k s (i + 1) (subEvalEq x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := maxIntermediateField k s (i + 1) (x.2.2.1 i f), P := Pre ⊓ singleLe κ n i ⊓ natAddZeta κ n }
/-- 用ℕ定义 subgroupElim_3。 -/ def subgroupElim_3 (x : CardZModCond ι φ s k) : ℕ → sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))
  | 0 => natAddZeta κ n
  | j + 1 => if h : j < s then subgroupElim_3 x j ⊓ (subgroupElim_4 κ n x ⟨j, h⟩ (subgroupElim_3 x j)).K (.inl ()) else subgroupElim_3 x j
/-- 用subgroupElim_4定义 sgElim。 -/ def sgElim (x : CardZModCond ι φ s k) (i : Fin s) : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))) :=
  (subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).K (.inl ())
variable (ι φ s k)
open Classical in
/-- 给出 subgroupElim_2 的逐点定义。 -/ def subgroupElim_2 (x : CardZModCond ι φ s k) : FinRules where
  ι := sgA ι κ φ s
  V := elim6 ι s (trEnd ι n s k)
  fin := inferInstance
  dec := decAux_2 ι κ φ s
  k := CardAbs.sz k
  n := n
  dep := subgroupAux_11 ι κ φ n s
  τ := subgroupAux_14 x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)
end subgroupElim_2
end Arithmetic.ConstTuple.RuleSystem
end
end

section -- P.M37448
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
/-- 用归纳法证明 n < 2 ^ n。 -/ theorem nLtPow_3 (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega
/-- 逐步推得 100 * k ^ 3 ≤ constantSizeC k。 -/ theorem powBoundAux_257 (k : ℕ) : 100 * k ^ 3 ≤ constantSizeC k := by
  have h1 : k ^ 3 ≤ 2 ^ (k * 3) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (nLtPow_3 k).le 3
  have exp148 : 2 ^ (k + 4) = 2 ^ k * 16 := by rw [pow_add]; norm_num
  have h2 : k * 3 + 7 ≤ 2 ^ (k + 4) := by
    have := nLtPow_3 k
    rw [exp148]; omega
  have h3 : 2 ^ (k + 4) ≤ 2 ^ 2 ^ (k + 4) := (nLtPow_3 _).le
  have h5 : 2 ^ (k * 3 + 7) ≤ constantSizeC k := by
    unfold constantSizeC; exact Nat.pow_le_pow_right (by norm_num) (h2.trans h3)
  calc 100 * k ^ 3 ≤ 2 ^ 7 * 2 ^ (k * 3) := Nat.mul_le_mul (by norm_num) h1
    _ = 2 ^ (k * 3 + 7) := by rw [← pow_add, add_comm]
    _ ≤ constantSizeC k := h5
/-- 用多项式估计证明 0 < mvPolyBound k s j 等条件。 -/ theorem powPos_5 (k s j : ℕ) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    0 < mvPolyBound k s j ∧ 0 ≤ mvPolyBound k s (j - 1) ∧ mvPolyBound k s (j - 1) ≤ mvPolyBound k s j * (1 / (12 * (k : ℝ) ^ 4)) ∧
      0 ≤ intermediateFieldAux_2 k s ∧ intermediateFieldAux_2 k s ≤ mvPolyBound k s j * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hq : 0 < 1 / (4 * mvPolyGt k) := by
    unfold mvPolyGt; apply one_div_pos.mpr; nlinarith
  have hr : eCImpl k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold eCImpl; ring
  have h12 : (0 : ℝ) < 12 * (k : ℝ) ^ 4 := mul_pos (by norm_num) (pow_pos hK0 4)
  have hr0 : 0 < 1 / (12 * (k : ℝ) ^ 4) := one_div_pos.mpr h12
  have hr1 : 1 / (12 * (k : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one h12]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
    linarith
  have hcj : mvPolyBound k s j = 1 / (4 * mvPolyGt k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - j) := by
    unfold mvPolyBound; rw [if_neg (by omega), hr]
  have hc1 : mvPolyBound k s 1 = 1 / (4 * mvPolyGt k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - 1) := by
    unfold mvPolyBound; rw [if_neg (by omega), hr]
  have hcpos : 0 < mvPolyBound k s j := by rw [hcj]; exact mul_pos hq (pow_pos hr0 _)
  have hMulPosEq_3 : 0 < mvPolyBound k s 1 := by rw [hc1]; exact mul_pos hq (pow_pos hr0 _)
  have hprev : 0 ≤ mvPolyBound k s (j - 1) ∧ mvPolyBound k s (j - 1) ≤ mvPolyBound k s j * (1 / (12 * (k : ℝ) ^ 4)) := by
    rcases Nat.lt_or_ge 1 j with h | h
    · have hc' : mvPolyBound k s (j - 1) = 1 / (4 * mvPolyGt k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - (j - 1)) := by
        unfold mvPolyBound; rw [if_neg (by omega), hr]
      have hsj : s - (j - 1) = s - j + 1 := by omega
      rw [hc', hsj, pow_succ, hcj]
      exact ⟨mul_nonneg hq.le (mul_nonneg (pow_nonneg hr0.le _) hr0.le), le_of_eq (by ring)⟩
    · have h0 : mvPolyBound k s (j - 1) = 0 := by
        have : j - 1 = 0 := by omega
        rw [this]; unfold mvPolyBound; simp
      rw [h0]
      exact ⟨le_refl 0, mul_nonneg hcpos.le hr0.le⟩
  have intermediateFieldAdjoin_53 : intermediateFieldAux_2 k s = mvPolyBound k s 1 * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
    unfold intermediateFieldAux_2; rw [← hr]; ring
  have hValEq_20 : mvPolyBound k s 1 ≤ mvPolyBound k s j := by
    rw [hc1, hcj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) hq.le
  refine ⟨hcpos, hprev.1, hprev.2, ?_, ?_⟩
  · rw [intermediateFieldAdjoin_53]; exact div_nonneg (mul_nonneg hMulPosEq_3.le hr0.le) (by norm_num)
  · rw [intermediateFieldAdjoin_53]
    have := mul_le_mul_of_nonneg_right hValEq_20 hr0.le
    linarith
/-- 以 S 为上界。 -/ theorem addLeS_2 (K R w c e c1 polyMvP mu ga placeMaxMembership S : ℝ) (hK : 1 ≤ K) (hR : 100 * K ^ 3 ≤ R) (hw : 0 ≤ w)
    (hc : c = 12 * K ^ 4 * w) (he : e = 1 / (12 * K ^ 2)) (hC1Nonneg : 0 ≤ c1) (hc1 : c1 ≤ w)
    (hValueNonneg_62 : 0 ≤ polyMvP) (intermediateFieldAdjoin_53 : polyMvP ≤ w / 20) (hmuImpl : mu ≤ (1 + 2 * K) * polyMvP) (hGaNonneg : 0 ≤ ga)
    (hga : ga ≤ K ^ 2 / 4) (hAddBound_25 : placeMaxMembership ≤ ga + 2 * e + 1 / R)
    (hS : (c - 2 * c1 - 4 * polyMvP) * (ga + 1 / K - K ^ 2 * (1 / R)) - K * polyMvP ≤ S) : c * placeMaxMembership + mu + polyMvP + c * e ≤ S := by
  subst hc he
  have hK0 : 0 < K := by linarith
  have subgroupAux_124 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have hR0Aux : 0 < R := by linarith
  have hv0Aux : 0 ≤ 1 / R := one_div_nonneg.mpr hR0Aux.le
  have hu1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have hKu : K * (1 / K) = 1 := mul_one_div_cancel hK0.ne'
  have h12 : 12 * K ^ 2 * (1 / (12 * K ^ 2)) = 1 := mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 2)).ne'
  have hF : 100 * K ^ 3 * (1 / R) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hR hv0Aux
    have hValueEqZero_16 : R * (1 / R) = 1 := mul_one_div_cancel hR0Aux.ne'
    linarith
  have hExpEqExpLeExp_2 : 0 ≤ K * w := mul_nonneg hK0.le hw
  have hPowEqMulNonneg_3 : 0 ≤ K ^ 3 * w := mul_nonneg (pow_nonneg hK0.le 3) hw
  have hcoordEach := mul_le_mul_of_nonneg_left hF hExpEqExpLeExp_2
  have NumLam := mul_le_mul_of_nonneg_left hF hPowEqMulNonneg_3
  have E1Impl : K ^ 4 * w * (1 / K) = K ^ 3 * w := by linear_combination (K ^ 3 * w) * hKu
  have E2 : K ^ 4 * w * (1 / (12 * K ^ 2)) = K ^ 2 * w / 12 := by
    linear_combination (K ^ 2 * w / 12) * h12
  have colEqMemValSubring : c1 * (1 / K) ≤ c1 := mul_le_of_le_one_right hC1Nonneg hu1
  have BinaryPolynomial : polyMvP * (1 / K) ≤ polyMvP := mul_le_of_le_one_right hValueNonneg_62 hu1
  have MumfordTateBounds : 0 ≤ c1 * (K ^ 2 * (1 / R)) := mul_nonneg hC1Nonneg (mul_nonneg (by positivity) hv0Aux)
  have ModelSpecCond : 0 ≤ polyMvP * (K ^ 2 * (1 / R)) := mul_nonneg hValueNonneg_62 (mul_nonneg (by positivity) hv0Aux)
  have ModelSpecCond_2 : c1 * ga ≤ w * (K ^ 2 / 4) := mul_le_mul hc1 hga hGaNonneg hw
  have AlgNumbersSubgroupCond : polyMvP * ga ≤ w / 20 * (K ^ 2 / 4) := mul_le_mul intermediateFieldAdjoin_53 hga hGaNonneg (by linarith)
  have logLeFinrank_2 : K * polyMvP ≤ K * (w / 20) := mul_le_mul_of_nonneg_left intermediateFieldAdjoin_53 hK0.le
  have NumFieldAlgNumbersCond_3 : polyMvP ≤ K * polyMvP := le_mul_of_one_le_left hValueNonneg_62 hK
  have hMulEqMulLeMulOfNonnegLeft : 12 * K ^ 4 * w * placeMaxMembership ≤ 12 * K ^ 4 * w * (ga + 2 * (1 / (12 * K ^ 2)) + 1 / R) :=
    mul_le_mul_of_nonneg_left hAddBound_25 (mul_nonneg (by positivity) hw)
  have M0 : K ≤ K ^ 2 := by nlinarith
  have M1Impl : K ^ 2 ≤ K ^ 3 := by nlinarith
  have M2 : K ^ 2 * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right M1Impl hw
  have M3Impl : K * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right (M0.trans M1Impl) hw
  have FrobeniusCongruences : w ≤ K ^ 3 * w := le_mul_of_one_le_left hw subgroupAux_124
  linarith
/-- 以 c * K ^ 2 / 3 为上界。 -/ theorem maxLePow_3 {φ : Type} [Fintype φ] (A : Finset φ) (K c b θ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hb : b ≤ c) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K) : ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ c * K ^ 2 / 3 := by
  have hKc : 0 ≤ K * c := mul_nonneg hK hc
  have htermA : ∀ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ 1 / 4 * (K * c) := by
    intro f
    have hG0Aux : (0 : ℝ) ≤ G f := Nat.cast_nonneg _
    have hm : max 0 ((G f : ℝ) * b - 4 * θ) ≤ K * c := by
      apply max_le hKc
      have : (G f : ℝ) * b ≤ (G f : ℝ) * c := mul_le_mul_of_nonneg_left hb hG0Aux
      have : (G f : ℝ) * c ≤ K * c := mul_le_mul_of_nonneg_right (hG f) hc
      linarith
    exact mul_le_mul (hd f).2 hm (le_max_left _ _) (by norm_num)
  have hMulNonnegEq_6 := mul_nonneg hK hKc
  calc ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ ∑ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun f _ _ => mul_nonneg (hd f).1 (le_max_left _ _))
    _ ≤ ∑ _f : φ, 1 / 4 * (K * c) := Finset.sum_le_sum (fun f _ => htermA f)
    _ = (Fintype.card φ : ℝ) * (1 / 4 * (K * c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * (1 / 4 * (K * c)) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ c * K ^ 2 / 3 := by linarith
/-- 给出 a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ 的上界。 -/ theorem powLeMax_5 {φ : Type} [Fintype φ] (A : Finset φ) (K R a θ γ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (hR0Aux : 0 < R) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K)
    (hA : ∀ f, f ∉ A → G f = 0 ∨ d f < 1 / R)
    (hsum : γ + 1 / K ≤ ∑ f, (G f : ℝ) * d f) : a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) := by
  classical
  have hMulDistinct_2 : 0 ≤ K * (1 / R) := mul_nonneg hK (one_div_nonneg.mpr hR0Aux.le)
  have hdA : ∑ f ∈ A, d f ≤ K / 4 := by
    calc ∑ f ∈ A, d f ≤ ∑ f, d f := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun f _ _ => (hd f).1)
      _ ≤ ∑ _f : φ, (1 / 4 : ℝ) := Finset.sum_le_sum (fun f _ => (hd f).2)
      _ = (Fintype.card φ : ℝ) * (1 / 4) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K / 4 := by linarith
  have hex : ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K ^ 2 * (1 / R) := by
    have htermA : ∀ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K * (1 / R) := by
      intro f hf
      rw [Finset.mem_compl] at hf
      rcases hA f hf with h | h
      · rw [h, Nat.cast_zero, zero_mul]; exact hMulDistinct_2
      · exact mul_le_mul (hG f) h.le (hd f).1 hK
    calc ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ ∑ _f ∈ Aᶜ, K * (1 / R) := Finset.sum_le_sum htermA
      _ ≤ ∑ _f : φ, K * (1 / R) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hMulDistinct_2)
      _ = (Fintype.card φ : ℝ) * (K * (1 / R)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (K * (1 / R)) := mul_le_mul_of_nonneg_right hcard hMulDistinct_2
      _ = K ^ 2 * (1 / R) := by ring
  have hsplit : ∑ f ∈ A, (G f : ℝ) * d f + ∑ f ∈ Aᶜ, (G f : ℝ) * d f = ∑ f, (G f : ℝ) * d f := Finset.sum_add_sum_compl A _
  have hinAux : γ + 1 / K - K ^ 2 * (1 / R) ≤ ∑ f ∈ A, (G f : ℝ) * d f := by linarith
  have hlowAux : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hd f).1)
  have hexpAux : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) = a * ∑ f ∈ A, (G f : ℝ) * d f - 4 * θ * ∑ f ∈ A, d f := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have h1 : a * (γ + 1 / K - K ^ 2 * (1 / R)) ≤ a * ∑ f ∈ A, (G f : ℝ) * d f := mul_le_mul_of_nonneg_left hinAux ha
  have h2 : 4 * θ * ∑ f ∈ A, d f ≤ 4 * θ * (K / 4) := mul_le_mul_of_nonneg_left hdA (by linarith)
  linarith
set_option maxHeartbeats 600000 in
/-- 分情况证明条件 CardCond_14。 -/ theorem oneLePow_2 : CardCond_14 := by
  intro ι φ _ _ s k _hι hφ hk _hs g τ γ natIdealEq_2 hτ hj
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have subgroupAux_124 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hK
  have hK2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hR : 100 * (k : ℝ) ^ 3 ≤ (constantSizeC k : ℝ) := by exact_mod_cast powBoundAux_257 k
  have hR0Aux : (0 : ℝ) < constantSizeC k := by linarith
  have hRangeMembership : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
  have heC : eCImpl k = 1 / (12 * (k : ℝ) ^ 2) := rfl
  have he0 : 0 ≤ eCImpl k := by rw [heC]; positivity
  have hOneDivEq : eCImpl k ≤ 1 / 12 := by
    rw [heC]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have mvPolyOptionEquivPoly : eCImpl k / k ≤ 1 / 12 := le_trans (div_le_self he0 hK) hOneDivEq
  have hMulEqMulNonneg_9 : 0 ≤ eCImpl k / k := div_nonneg he0 hK0.le
  have hZModEq_12 : ∀ j, j < s → ∑ f, (g j f : ℝ) * natIdealEq_2 j f ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h := hj j hj'
    calc ∑ f, (g j f : ℝ) * natIdealEq_2 j f ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) := Finset.sum_le_sum (fun f _ => mul_le_mul (by exact_mod_cast (h.1 f).1) (h.1 f).2.2
            (h.1 f).2.1 hK0.le)
      _ = (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) := mul_le_mul_of_nonneg_right hRangeMembership (by positivity)
      _ = (k : ℝ) ^ 2 / 4 := by ring
  have hCardEq_22 : ∀ j, j < s → γ j ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h1 := (hj j hj').2.2
    have h2 := hZModEq_12 j hj'
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have cardLeOfAddLeRight : ∀ l, ⌈(τ l + eCImpl k / k) * (constantSizeC k : ℝ)⌉₊ < constantSizeC k := by
    intro l
    have hy0 : 0 ≤ (τ l + eCImpl k / k) * (constantSizeC k : ℝ) := mul_nonneg (by linarith [(hτ l).1]) hR0Aux.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (τ l + eCImpl k / k) * (constantSizeC k : ℝ) ≤ (1 / 4 + 1 / 12) * (constantSizeC k : ℝ) := mul_le_mul_of_nonneg_right (by linarith [(hτ l).2]) hR0Aux.le
    have h3 : (⌈(τ l + eCImpl k / k) * (constantSizeC k : ℝ)⌉₊ : ℝ) < constantSizeC k := by linarith
    exact_mod_cast h3
  have hgq : ∀ i : Fin s, ⌈(γ i + 2 * eCImpl k) * (constantSizeC k : ℝ)⌉₊ ≤ k * k * constantSizeC k := by
    intro i
    have hIsLtEq := hCardEq_22 i i.isLt
    have hValueNonneg_24 := (hj i i.isLt).2.1
    have hy0 : 0 ≤ (γ i + 2 * eCImpl k) * (constantSizeC k : ℝ) := mul_nonneg (by linarith) hR0Aux.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (γ i + 2 * eCImpl k) * (constantSizeC k : ℝ) ≤ ((k : ℝ) ^ 2 / 4 + 1 / 6) * (constantSizeC k : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hR0Aux.le
    have h4 : (constantSizeC k : ℝ) ≤ (k : ℝ) ^ 2 * (constantSizeC k : ℝ) := le_mul_of_one_le_left hR0Aux.le hK2
    have h3 : (⌈(γ i + 2 * eCImpl k) * (constantSizeC k : ℝ)⌉₊ : ℝ) ≤ ((k * k * constantSizeC k : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast h3
  refine ⟨(fun l => ⟨⌈(τ l + eCImpl k / k) * (constantSizeC k : ℝ)⌉₊, cardLeOfAddLeRight l⟩,
      fun i => ⟨⌈(γ i + 2 * eCImpl k) * (constantSizeC k : ℝ)⌉₊, Nat.lt_succ_of_le (hgq i)⟩, fun i f => ⟨g i f, Nat.lt_succ_of_le ((hj i i.isLt).1 f).1⟩,
      fun i f => decide (1 ≤ g i f ∧ 1 / (constantSizeC k : ℝ) ≤ natIdealEq_2 i f)), ?_, ?_, ?_⟩
  · unfold MaxSubgroupCond
    refine ⟨?_, ?_, ?_⟩
    · intro i f h
      dsimp only at h ⊢
      simp only [decide_eq_true_eq] at h
      exact ⟨rfl, h.1⟩
    · intro l
      have hy0 : 0 ≤ (τ l + eCImpl k / k) * (constantSizeC k : ℝ) := mul_nonneg (by linarith [(hτ l).1]) hR0Aux.le
      have h1 := Nat.ceil_lt_add_one hy0
      have h0 := Nat.le_ceil ((τ l + eCImpl k / k) * (constantSizeC k : ℝ))
      have h3 : (τ l + eCImpl k / k + 3 / (constantSizeC k : ℝ)) * (constantSizeC k : ℝ) = (τ l + eCImpl k / k) * (constantSizeC k : ℝ) + 3 := by
        rw [add_mul, div_mul_cancel₀ (3 : ℝ) hR0Aux.ne']
      unfold maxSubgroup
      dsimp only
      push_cast
      constructor
      · rw [le_div_iff₀ hR0Aux]
        exact le_trans h0 (le_max_right _ _)
      · rw [div_le_iff₀ hR0Aux, h3]
        apply max_le <;> linarith
    · intro i
      unfold subEvalEq
      dsimp only
      rw [le_div_iff₀ hR0Aux]
      exact Nat.le_ceil _
  · unfold HeightGap
    refine ⟨?_, ?_, ?_⟩
    · intro i f _
      exact ((hj i i.isLt).1 f).2.1
    · intro i
      unfold intermediateFieldAux_14 maxIntermediateField maxAux_7 subEvalEq
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, hValueNonneg_36, hByEq_20, hValuePos_26, hEmbeddingEqNormEmbeddingLeHouse⟩ := powPos_5 k s (↑i + 1) hk (by omega) (by omega)
      have h12 : 12 * (k : ℝ) ^ 4 * (1 / (12 * (k : ℝ) ^ 4)) = 1 := mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 4)).ne'
      have hw : 0 ≤ mvPolyBound k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) := mul_nonneg hcpos.le (one_div_nonneg.mpr (by positivity))
      have hwc : mvPolyBound k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) ≤ mvPolyBound k s (↑i + 1) * (1 / 12) := by
        apply mul_le_mul_of_nonneg_left _ hcpos.le
        apply one_div_le_one_div_of_le (by norm_num)
        have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
        linarith
      have hmuImpl : intermediateFieldIoc k s (↑i + 1) ≤ (1 + 2 * (k : ℝ)) * intermediateFieldAux_2 k s := by
        unfold intermediateFieldIoc
        have : ((s - (↑i + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - (↑i + 1) ≤ k)
        exact mul_le_mul_of_nonneg_right (by linarith) hValuePos_26
      have hAddBound_25 : (⌈(γ ↑i + 2 * eCImpl k) * (constantSizeC k : ℝ)⌉₊ : ℝ) / (constantSizeC k : ℝ) ≤ γ ↑i + 2 * eCImpl k + 1 / (constantSizeC k : ℝ) := by
        have h5 : (γ ↑i + 2 * eCImpl k + 1 / (constantSizeC k : ℝ)) * (constantSizeC k : ℝ) = (γ ↑i + 2 * eCImpl k) * (constantSizeC k : ℝ) + 1 := by
          linear_combination one_div_mul_cancel hR0Aux.ne'
        rw [div_le_iff₀ hR0Aux, h5]
        exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hi.2.1]) hR0Aux.le)).le
      refine addLeS_2 (k : ℝ) (constantSizeC k : ℝ) (mvPolyBound k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4))) _ _
        (mvPolyBound k s (↑i + 1 - 1)) _ _ (γ ↑i) _ _ hK hR hw
        (by linear_combination (-mvPolyBound k s (↑i + 1)) * h12) heC hValueNonneg_36 hByEq_20 hValuePos_26 hEmbeddingEqNormEmbeddingLeHouse hmuImpl hi.2.1
        (hCardEq_22 i i.isLt) hAddBound_25 ?_
      refine powLeMax_5 _ (k : ℝ) (constantSizeC k : ℝ) _ (intermediateFieldAux_2 k s) (γ ↑i) (fun f => g ↑i f)
        (fun f => natIdealEq_2 ↑i f) hK0.le hR0Aux (by linarith) hValuePos_26 hRangeMembership (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩)
        (fun f => by exact_mod_cast (hi.1 f).1) (fun f hf => ?_) hi.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, not_and, not_le] at hf
      by_cases hg : g ↑i f = 0
      · exact Or.inl hg
      · exact Or.inr (hf (by omega))
    · intro i
      unfold maxIntermediateField maxAux_7
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, hValueNonneg_36, -, hValuePos_26, -⟩ := powPos_5 k s (↑i + 1) hk (by omega) (by omega)
      have hb : mvPolyBound k s (↑i + 1) - 2 * mvPolyBound k s (↑i + 1 - 1) - 4 * intermediateFieldAux_2 k s ≤ mvPolyBound k s (↑i + 1) := by linarith
      apply maxLePow_3
      · exact hK0.le
      · exact hcpos.le
      · exact hb
      · exact hValuePos_26
      · exact hRangeMembership
      · exact fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩
      · intro f
        exact_mod_cast (hi.1 f).1
  · intro i f
    simp only [decide_eq_true_eq]
end Arithmetic.ConstTuple
end
end

section -- P.M66725
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.Sized
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
/-- 将 sz、facBd组织成一组数据。 -/ class CardAbs where
  sz : ℕ → ℕ
  facBd : ∀ k, 100 * k ^ 3 + 24 ≤ sz k
variable [CardAbs]
/-- 用和定义 CardZModCond。 -/ abbrev CardZModCond (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (CardAbs.sz k)) × (Fin s → Fin (k * k * CardAbs.sz k + 1)) × (Fin s → φ → Fin (k + 1)) × (Fin s → φ → Bool)
section subgroupElim_2
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
/-- 将 le、pos 等组织成一组数据。 -/ structure toAffPt2 : Prop where
  le : s ≤ k
  pos : 0 < intermediateFieldAux_2 k s
  nu : intermediateFieldIoc_2 k s 0 < 1
  count : arTuple k s s / CardAbs.sz k < (intermediateFieldAux_2 k s / 2) ^ Fintype.card (inrE (subgroupAux_11 ι κ φ n s))
  theta : 3 ≤ intermediateFieldAux_2 k s * CardAbs.sz k
  normLePow : gBA (Fintype.card ι) n k s < CardAbs.sz k
  log : (k + 1 : ℝ) * Real.log ((gBA (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤ eCImpl k / k * CardAbs.sz k
  unifEqRoot : (k + 2) ^ s * ((1 + (trEnd ι n s k + 1) ^ Fintype.card ι) + 4) ≤ CardAbs.sz k
variable {ι κ φ s k}
/-- 用商定义 maxSubgroup。 -/ def maxSubgroup (x : CardZModCond ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) / (CardAbs.sz k : ℝ≥0)
/-- 用sgA定义 subgroupAux_14。 -/ def subgroupAux_14 (x : CardZModCond ι φ s k) : sgA ι κ φ s → ℝ≥0
  | .inl l => maxSubgroup x l
  | .inr (.inr (.inr (.inl (_, l)))) => maxSubgroup x l
  | _ => 1
/-- 以 (x.2.1 i : ℕ) / (CardAbs.sz k : ℝ) 定义此量。 -/ def subEvalEq (x : CardZModCond ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (CardAbs.sz k : ℝ)
variable (κ)
open Classical in
/-- 根据条件分段定义 subgroupAux_25。 -/
def subgroupAux_25 (x : CardZModCond ι φ s k) (i : Fin s) : sgA ι κ φ s → ℝ≥0 := fun l => if l ∈ subgroupAux_10 κ i then subgroupAux_14 x l else 0
open Classical in
/-- 给出 subgroupElim_4 的逐点定义。 -/ def subgroupElim_4 (x : CardZModCond ι φ s k) (i : Fin s) (Pre : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) :
    SmRules (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)) where
  z := .inr (.inl i)
  T := subgroupAux_10 κ i
  θ := intermediateFieldAux_2 k s
  ω := subgroupAux_25 κ x i
  γ := intermediateFieldAux_14 k s (i + 1) (subEvalEq x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := maxIntermediateField k s (i + 1) (x.2.2.1 i f), P := Pre ⊓ singleLe κ n i ⊓ natAddZeta κ n }
/-- 用ℕ定义 subgroupElim_3。 -/ def subgroupElim_3 (x : CardZModCond ι φ s k) : ℕ → sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))
  | 0 => natAddZeta κ n
  | j + 1 => if h : j < s then subgroupElim_3 x j ⊓ (subgroupElim_4 κ n x ⟨j, h⟩ (subgroupElim_3 x j)).K (.inl ()) else subgroupElim_3 x j
/-- 用subgroupElim_4定义 sgElim。 -/ def sgElim (x : CardZModCond ι φ s k) (i : Fin s) : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))) :=
  (subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).K (.inl ())
variable (ι φ s k)
open Classical in
/-- 给出 subgroupElim_2 的逐点定义。 -/ def subgroupElim_2 (x : CardZModCond ι φ s k) : FinRules where
  ι := sgA ι κ φ s
  V := elim6 ι s (trEnd ι n s k)
  fin := inferInstance
  dec := decAux_2 ι κ φ s
  k := CardAbs.sz k
  n := n
  dep := subgroupAux_11 ι κ φ n s
  τ := subgroupAux_14 x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)
end subgroupElim_2
end Arithmetic.ConstTuple.Sized
end
end

section -- P.M63528
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
section arith
/-- 逐步推得 2 ≤ constantSizeC k。 -/ theorem factorialBoundLe (k : ℕ) : 2 ≤ constantSizeC k := by
  unfold constantSizeC
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
/-- 逐步推得 36 * k ^ 3 ≤ constantSizeC k。 -/ theorem powBoundAux_271 (k : ℕ) : 36 * k ^ 3 ≤ constantSizeC k := by
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h3 : k ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left h1.le 3
  have exp148 : 2 ^ (k + 4) = 16 * 2 ^ k := by ring
  have h4 : 6 + 3 * k ≤ 2 ^ (k + 4) := by omega
  have h5 : 2 ^ (k + 4) ≤ 2 ^ 2 ^ (k + 4) := Nat.lt_two_pow_self.le
  unfold constantSizeC
  calc 36 * k ^ 3 ≤ 2 ^ 6 * (2 ^ k) ^ 3 := Nat.mul_le_mul (by norm_num) h3
    _ = 2 ^ (6 + 3 * k) := by ring
    _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) (h4.trans h5)
/-- 借助整数运算证明 (0 : ℝ) < constantSizeC k。 -/ private theorem arithmeticConstantTupleLt (k : ℕ) : (0 : ℝ) < constantSizeC k := by
  have := factorialBoundLe k
  exact_mod_cast (show 0 < constantSizeC k by omega)
/-- 用多项式估计证明 (3 * k : ℝ) / constantSizeC k ≤ eCImpl k。 -/ theorem mulBoundAux_62 {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / constantSizeC k ≤ eCImpl k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ constantSizeC k := by exact_mod_cast powBoundAux_271 k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hIdealEqPosOfNeZero := arithmeticConstantTupleLt k
  have hk2Aux : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [eCImpl, div_le_div_iff₀ hIdealEqPosOfNeZero hk2Aux]
  nlinarith
/-- 改写后证明 intermediateFieldAux_2 k s 为正。 -/ theorem valuePos_58 {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < intermediateFieldAux_2 k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < mvPolyGt k := by unfold mvPolyGt; positivity
  have he : 0 < eCImpl k := by unfold eCImpl; positivity
  have hc : 0 < mvPolyBound k s 1 := by
    unfold mvPolyBound
    rw [if_neg one_ne_zero]
    positivity
  unfold intermediateFieldAux_2
  positivity
end arith
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
/-- 改写后证明 (maxSubgroup x l : ℝ) ≤ 1。 -/ theorem oneBound_99 (x : CardZModCond ι φ s k) (l : ι) : (maxSubgroup x l : ℝ) ≤ 1 := by
  have h2 := factorialBoundLe k
  have hx : (x.1 l : ℕ) < constantSizeC k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ constantSizeC k := max_le h2 hx.le
  simp only [maxSubgroup, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (arithmeticConstantTupleLt k)]
  exact_mod_cast hle
/-- 化简后得到 (subgroupAux_14 x l : ℝ) ≤ 1。 -/ private theorem subgroupLeOne (x : CardZModCond ι φ s k) (l : sgA ι κ φ s) : (subgroupAux_14 x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact oneBound_99 x l
  · simp [subgroupAux_14]
  · simp [subgroupAux_14]
  · exact oneBound_99 x l
  · simp [subgroupAux_14]
/-- 求出 (subgroupAux_25 κ x i (.inl l) : ℝ) 的等价表达式。 -/
theorem inlEq_20 (x : CardZModCond ι φ s k) (i : Fin s) (l : ι) : (subgroupAux_25 κ x i (.inl l) : ℝ) = maxSubgroup x l := by
  have hT : (Sum.inl l : sgA ι κ φ s) ∈ subgroupAux_10 κ i := by simp [subgroupAux_10]
  simp only [subgroupAux_25, hT, ↓reduceIte]
  rfl
/-- 给出 (subgroupAux_25 κ x i l : ℝ) 的上界。 -/ theorem reduceIteLe (x : CardZModCond ι φ s k) (i : Fin s) (l : sgA ι κ φ s) :
    (subgroupAux_25 κ x i l : ℝ) ≤ valLtOne2 (subgroupAux_10 κ i) l := by
  by_cases h : l ∈ subgroupAux_10 κ i
  · simp only [subgroupAux_25, valLtOne2, h, ↓reduceIte]
    exact subgroupLeOne x l
  · simp [subgroupAux_25, valLtOne2, h]
/-- 求出 idlEqP p (fun l => τ l + c) b 的等价表达式。 -/ theorem addEq_154 {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : ProjH dep) :
    idlEqP p (fun l => τ l + c) b = idlEqP p τ b + c * idlEqP p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb =>
    rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
  | single v e =>
    simp only [idlEqP, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring
omit [Fact p.Prime] in
/-- 利用外延性证明Function.Injective的等式。 -/ theorem injectiveAux_53 : Function.Injective (elimInrSubgroup (ι := ι) (κ := κ) (φ := φ) (s := s) n) := by
  intro v w h
  have h' := congrArg (fun u : inrE (subgroupAux_11 ι κ φ n s) => u.1) h
  simp only [elimInrSubgroup, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)
/-- 用归纳法证明idlEqP的等式。 -/ theorem finsuppMapDomain_2 (ω : sgA ι κ φ s → ℝ) (b : ProjH (fun _ : ι => n)) :
    idlEqP p ω (Finsupp.mapDomain (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n) b) = idlEqP p (fun l => ω (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb => rw [Finsupp.mapDomain_add, mLeAdd, mLeAdd, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [idlEqP, Finsupp.weight_single]
    rfl
/-- 改写后证明supId的归属条件。 -/ theorem supEq_9 {ω : sgA ι κ φ s → ℝ} {γ : ℝ} {P : psIdl (ResGeo.PFC p) (fun _ : ι => n)}
    (h : P ∈ smDep p _ (ResGeo.PFC p) (fun l => ω (.inl l)) γ) : supId (κ := κ) (φ := φ) (s := s) p n P ∈ smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) ω γ := by
  classical
  refine depIffSupp.2 fun a ha => ?_
  change a ∈ (rename (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective injectiveAux_53] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [finsuppMapDomain_2]
  exact depIffSupp.1 h b hb
/-- 改写后证明子模的归属条件。 -/ theorem prodMemDep {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ} {γ : ℝ} :
    ∀ (m : ℕ) (Q : Fin m → psIdl K dep), (∀ a, Q a ∈ smDep p dep K ω γ) → ∏ a, Q a ∈ smDep p dep K ω (m * γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using powDep (Submodule.zero_mem (smDep p dep K ω γ)) 0
  | m + 1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := mulDep (h 0) (prodMemDep m (fun a => Q a.succ) fun a => h a.succ)
    have e : ((m + 1 : ℕ) : ℝ) * γ = γ + m * γ := by push_cast; ring
    rw [e]
    exact hh
end
/-- 清除分母后证明条件 CardPrimeCond_2。 -/ theorem ltOfLtOfLeUnfold : CardPrimeCond_2 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N elimSym_2 hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have hValueEqZero_15 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, hAevalNeZero_6⟩ := elimSym_2
  have hUnfoldEq_8 : 0 ≤ subEvalEq x i := by unfold subEvalEq; positivity
  have hExpEq_2 := mulBoundAux_62 hk
  have he : 0 ≤ eCImpl k := by unfold eCImpl; positivity
  have hfac : ∀ a, supId (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (fun l => (subgroupAux_25 κ x i l : ℝ)) (subEvalEq x i) := by
    intro a
    apply supEq_9
    refine depIffSupp.2 fun b hb => ?_
    have h1 : idlEqP p 1 b ≤ k := depIffSupp.1 (hP a).1 b hb
    have h2 : idlEqP p τ b ≤ γ i := depIffSupp.1 (hP a).2 b hb
    have hc : 0 ≤ eCImpl k / k + 3 / constantSizeC k := by unfold eCImpl; positivity
    have h3 : (eCImpl k / k + 3 / constantSizeC k) * idlEqP p 1 b ≤ (eCImpl k / k + 3 / constantSizeC k) * k := mul_le_mul_of_nonneg_left h1 hc
    have lamAux_86 : eCImpl k / k * k = eCImpl k := by field_simp
    have lamAux_87 : 3 / (constantSizeC k : ℝ) * k = 3 * k / constantSizeC k := by ring
    have h4 : (eCImpl k / k + 3 / constantSizeC k) * k = eCImpl k + 3 * k / constantSizeC k := by rw [add_mul, lamAux_86, lamAux_87]
    have h5 := hAevalNeZero_6 i
    have key : idlEqP p (fun l => τ l + (eCImpl k / k + 3 / constantSizeC k)) b ≤ subEvalEq x i := by
      rw [addEq_154]
      linarith
    refine (suppLeSumLe (fun l => ?_) b).trans key
    show (subgroupAux_25 κ x i (.inl l) : ℝ) ≤ _
    rw [inlEq_20]
    linarith [(hfτ l).2]
  have hprodA := prodMemDep m (fun a => supId (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := SuppWt.qMemDep2 (reduceIteLe (κ := κ) x i) le_rfl hR
  have hmul := mulDep hprodA hR'
  have hθ := valuePos_58 s hk
  have hNpos : 0 < N := lt_of_lt_of_le (arithmeticConstantTupleLt k) hN
  have hmgAux := mul_le_mul_of_nonneg_right hm hUnfoldEq_8
  have hNBound_7 := mul_pos hθ hNpos
  refine depIffSupp4.2 fun a ha => ?_
  have hd := depIffSupp.1 hmul a ha
  unfold intermediateFieldAux_14
  nlinarith
end Arithmetic.ConstTuple
end
end

section -- P.M35059
open scoped BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open MvPolynomial
/-- 证明 intHt c 非负。 -/ theorem valueNonneg_303 (c : ℤ) : 0 ≤ intHt c := Real.log_nonneg (le_max_left _ _)
/-- 逐步推得 |(c : ℝ)| ≤ Real.exp (J / Q)。 -/ theorem expHQ {Q : ℕ} {J : ℝ} {c : ℤ} (hQ : 0 < Q) (h : (Q : ℝ) * intHt c ≤ J) :
    |(c : ℝ)| ≤ Real.exp (J / Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : intHt c ≤ J / Q := by
    rw [le_div_iff₀ hQ']
    linarith [mul_comm (Q : ℝ) (intHt c)]
  have h2 : (0 : ℝ) < max 1 |(c : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc |(c : ℝ)| ≤ max 1 |(c : ℝ)| := le_max_right _ _
    _ = Real.exp (intHt c) := (Real.exp_log h2).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.mpr h1
/-- 逐步推得 F.support.card ≤ (k + 1) ^ k。 -/ theorem supportLePow_7 {ι : Type} [Fintype ι] {k : ℕ} (F : MvPolynomial ι ℤ) (hι : Fintype.card ι ≤ k)
    (hsum : ∀ d ∈ F.support, ∑ i, d i ≤ k) : F.support.card ≤ (k + 1) ^ k := by
  classical
  calc F.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun d : ι →₀ ℕ => (⇑d : ι → ℕ))
        · intro d hd
          simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range] at hd ⊢
          intro i
          have h1 : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
          have h2 := hsum d hd
          omega
        · intro a _ b _ h
          exact DFunLike.coe_injective h
    _ = (k + 1) ^ Fintype.card ι := by simp [Fintype.card_piFinset]
    _ ≤ (k + 1) ^ k := Nat.pow_le_pow_right (by omega) hι
/-- 利用单调性证明条件 MvPolyCardCond_23。 -/ theorem leTransMulNonneg : MvPolyCardCond_23 := by
  intro ι _ k Q B J F x hι hQ hx hS
  obtain ⟨hdegAux, hc⟩ := hS
  have hJA : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (valueNonneg_303 _)) (hc 0)
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hsum : ∀ d ∈ F.support, ∑ i, d i ≤ k := fun d hd => by
    have h := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    omega
  have hmono : ∀ d ∈ F.support, ∏ i, ((x i : ℝ)) ^ (d i) ≤ ((B : ℝ) + 1) ^ k := by
    intro d hd
    calc ∏ i, ((x i : ℝ)) ^ (d i) ≤ ∏ i, ((B : ℝ) + 1) ^ (d i) := by
          gcongr with i
          have h := hx i
          have h' : ((x i : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast h
          linarith
      _ = ((B : ℝ) + 1) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ((B : ℝ) + 1) ^ k := pow_le_pow_right₀ (by linarith) (hsum d hd)
  have hcard := supportLePow_7 F hι hsum
  have hvAux : |((eval (fun m => (x m : ℤ)) F : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by
    rw [eval_eq']
    push_cast
    calc |∑ d ∈ F.support, (F.coeff d : ℝ) * ∏ i, ((x i : ℝ)) ^ d i|
        ≤ ∑ d ∈ F.support, |(F.coeff d : ℝ) * ∏ i, ((x i : ℝ)) ^ d i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ F.support, Real.exp (J / Q) * ((B : ℝ) + 1) ^ k := by
          apply Finset.sum_le_sum
          intro d hd
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ∏ i, ((x i : ℝ)) ^ d i)]
          exact mul_le_mul (expHQ hQ (hc d)) (hmono d hd) (by positivity) (Real.exp_pos _).le
      _ = (F.support.card : ℝ) * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by ring
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ ((B : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h3 : (1 : ℝ) ≤ Real.exp (J / Q) := Real.one_le_exp (div_nonneg hJA (Nat.cast_nonneg Q))
  have hM1 : 1 ≤ ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have diffExp : intHt (eval (fun m => (x m : ℤ)) F) ≤ Real.log (((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
    unfold intHt
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hM1 hvAux)
  have n1 : ((k : ℝ) + 1) ^ k ≠ 0 := by positivity
  have n2A : ((B : ℝ) + 1) ^ k ≠ 0 := by positivity
  have hNe7 : ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k ≠ 0 := mul_ne_zero n1 n2A
  have toNNRealSubm : Real.exp (J / Q) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.log_mul hNe7 toNNRealSubm, Real.log_mul n1 n2A, Real.log_pow, Real.log_pow, Real.log_exp] at diffExp
  have powBdA3 : ((B : ℝ) + 2) ≠ 0 := by positivity
  have addLePow : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.log_mul powBdA3 addLePow]
  have la : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lb : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lc : Real.log ((B : ℝ) + 1) ≤ Real.log ((B : ℝ) + 2) := Real.log_le_log (by linarith) (by linarith)
  nlinarith [mul_nonneg hk0Aux (sub_nonneg.2 lc), la, lb, lc]
end Arithmetic.ConstTuple
end
end

section -- P.M68726
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
/-- 用反证法证明条件 CardMvPolyCond_20。 -/
theorem ltOfLtOfLeMulPos (hf : CardCond_14) (hvAux : CardMvPolyCond_18) (hs : MvPolyCardCond_23) (h11Aux : ConstantSizeCIntermediateField) : CardMvPolyCond_20 := by
  intro ι κ φ _ _ _ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg Q J z ρ u g τ γ hJA hH
  have hIdealEqBy : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos Q) (oneLeConstantSizeC k)) hJA
  obtain ⟨hz, hρ, hu⟩ := hH
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ intHt (z l) := Real.log_nonneg (le_max_left _ _)
    have : τ l * J < 0 := mul_neg_of_neg_of_pos h hIdealEqBy
    linarith [(hz l).1], (hz l).2⟩
  obtain ⟨x, hA, hG, hMvPEqK⟩ := hf ι φ s k c1 c3A (by omega) dvdRflAlg g τ γ (fun j f => intHt (eval z (u j f)) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hu j hj).1 f).2.1, div_nonneg (Real.log_nonneg (le_max_left _ _)) hIdealEqBy.le, by
      rw [div_le_iff₀ hIdealEqBy]; linarith [((hu j hj).1 f).2.2.2]⟩, (hu j hj).2.2.1, (hu j hj).2.2.2⟩)
  exact ⟨x, hvAux hs h11Aux ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg Q J z ρ u g τ γ x hJA ⟨hz, hρ, hu⟩ hA
    (fun i f hi => ((hMvPEqK i f).1 hi).2), hA, hG⟩
/-- 在给定条件下推出 CardConstantSizeCCond_2 ι κ φ n s k。 -/
theorem memMapLeRfl (h1 : MvPolyAlgNumbers) (lamAux_79 : PrimeDepCond_11) (h1f : PrimeDepCond_5) (h2 : C2Impl) (mulNegOfNegOfPos_8 : CardSubgroupElimCond) (cardCond_65 : CardCond_14) (mulNegOfNegOfPos_10 : CardMvPolyCond_18) (mulNegOfNegOfPos : MvPolyCardCond_23) (h9Aux : CardMvPolyCond) (h10Aux : evalDistinct_5) (mulNegOfNegOfPos_7 : EvalDistinctCardCond)
    (h11Aux : ConstantSizeCIntermediateField) : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), CardConstantSizeCCond_2 ι κ φ n s k := by
  intro ι κ φ _ _ _ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg
  obtain ⟨hk, hwf⟩ := mulNegOfNegOfPos_8 ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg
  refine ⟨univToList_3 ι κ φ n s k, ?_, ?_⟩
  · intro T hT
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hT
    exact ⟨hwf x, hk, le_rfl⟩
  · intro Q J z ρ u g τ γ hJA hH
    obtain ⟨x, hV, hF⟩ := ltOfLtOfLeMulPos cardCond_65 mulNegOfNegOfPos_10 mulNegOfNegOfPos h11Aux ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg Q J z ρ u g τ γ hJA hH
    refine ⟨subgroupElim_2 ι κ φ n s k x, List.mem_map.2 ⟨x, by simp, rfl⟩, eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u, hV, ?_⟩
    intro p _ N hp hN hPowBd4 hR
    exact mulNegOfNegOfPos_7 h1 lamAux_79 h1f h2 h9Aux h10Aux h11Aux ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u g τ γ x p N _ _
      (fun i f => intHt (eval z (u i f)) / J) (fun c => ⟨(hH.2.1 c).1.1, by rw [(hH.2.1 c).2]; exact dvd_zero _⟩)
      (fun j hj f => ((hH.2.2 j hj).1 f).1.1) hp hN hPowBd4 (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hF.2 hR hF.1
/-- 证明 CardConstantSizeCCond constantSizeC。 -/
theorem constantSizeCAux_6 (h1 : MvPolyAlgNumbers) (lamAux_79 : PrimeDepCond_11) (h1f : PrimeDepCond_5) (h2 : C2Impl) (mulNegOfNegOfPos_8 : CardSubgroupElimCond) (cardCond_65 : CardCond_14) (mulNegOfNegOfPos_10 : CardMvPolyCond_18) (mulNegOfNegOfPos : MvPolyCardCond_23) (h9Aux : CardMvPolyCond) (h10Aux : evalDistinct_5) (mulNegOfNegOfPos_7 : EvalDistinctCardCond)
    (h11Aux : ConstantSizeCIntermediateField) : CardConstantSizeCCond constantSizeC :=
  constantSizeCAux_5 (memMapLeRfl h1 lamAux_79 h1f h2 mulNegOfNegOfPos_8 cardCond_65 mulNegOfNegOfPos_10 mulNegOfNegOfPos h9Aux h10Aux mulNegOfNegOfPos_7 h11Aux)
/-- 证明 CardConstantSizeCCond constantSizeC。 -/
theorem constantSizeCAux_4 (h1 : MvPolyAlgNumbers) (lamAux_79 : PrimeDepCond_11) (h1f : PrimeDepCond_5) (h2 : C2Impl) (mulNegOfNegOfPos_8 : CardSubgroupElimCond) (cardCond_65 : CardCond_14) (mulNegOfNegOfPos_10 : CardMvPolyCond_18) (mulNegOfNegOfPos : MvPolyCardCond_23)
    (mulNegOfNegOfPos_9 : ArithConstantTupleCond) (mulNegOfNegOfPos_3 : CardPrimeCond_2) (mulNegOfNegOfPos_2 : MvPolyPrimeCond_2) (mulNegOfNegOfPos_4 : CardMvPolyCond_6) (mulNegOfNegOfPos_5 : CardMvPolyCond_7) (mulNegOfNegOfPos_6 : CardMvPolyCond_8) (h10Aux : evalDistinct_5) (mulNegOfNegOfPos_7 : EvalDistinctCardCond) (h11Aux : ConstantSizeCIntermediateField) :
    CardConstantSizeCCond constantSizeC :=
  constantSizeCAux_6 h1 lamAux_79 h1f h2 mulNegOfNegOfPos_8 cardCond_65 mulNegOfNegOfPos_10 mulNegOfNegOfPos (mulNegOfNegOfPos_9 h1f h11Aux mulNegOfNegOfPos_3 mulNegOfNegOfPos_2 mulNegOfNegOfPos_4 mulNegOfNegOfPos_5 mulNegOfNegOfPos_6) h10Aux mulNegOfNegOfPos_7 h11Aux
end Arithmetic.ConstTuple
end
end

section -- P.M75211
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
/-- 以 Real.log (3 * finrankExp F) 定义此量。 -/ def logAux_25 (F : Type) [Field F] [NumberField F] : ℝ := Real.log (3 * finrankExp F)
/-- 用维数定义 logFinrank_3。 -/ def logFinrank_3 (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log (finrank ℚ F) + logRootDiscr F
/-- 用eval定义 evalInl。 -/ def evalInl {F : Type} [Field F] [NumberField F] {r : ℕ} (j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (z : ArithAllDegreesFormCarrier r → 𝓞 F) : 𝓞 F := eval ![z (.inl 0), z (.inl 1)] (mvPolyAux_46 j G)
/-- 要求 0 ≤ logRootDiscr F 等条件。 -/ def NumFieldLogCond_3 : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ logRootDiscr F ∧ 2 ≤ finrankExp F ∧
  logAux_25 F ≤ 2 * logFinrank_3 F ∧ 1 ≤ logFinrank_3 F ∧ ∀ q : ℕ, Real.log (2 * (finrank ℚ F + q + 1)) ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log (q + 1))
/-- 要求 0 ≤ logNorm x 等条件。 -/ def NumFieldNormFinrankCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 → y ≠ 0 →
  0 ≤ logNorm x ∧ logNorm x ≤ varLocalHeight x ∧ logNorm (x * y) = logNorm x + logNorm y ∧ (∀ k : ℕ, logNorm (x ^ k) = k * logNorm x) ∧
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * logNorm x
/-- 限制 Real.log (2 * (finrank ℚ F + q + 1)) 的上界。 -/ def NumFieldLogCond_17 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (H : ℝ), 2 ≤ r → 0 ≤ H →
  Real.log (2 * (finrank ℚ F + q + 1)) ≤ logFinrank_7 q r F H
/-- 要求存在满足绝对范数条件的 a₁、b₁。 -/ def NumFieldInfinitePlaceCond_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ b₁ : 𝓞 F, b₁ ≠ 0 ∧ a₁ * b = b₁ * a ∧ (∀ w : InfinitePlace F, finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b))) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, b₁}) : ℝ) ≤ finrank ℚ F * logAux_25 F
/-- 要求存在 β、ζ、s₀ 使 ζ * β = s₀。 -/ def NumFieldLogCond_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ β ζ s₀ : 𝓞 F, ζ * β = s₀ ∧ s₀ ≠ 0 ∧ varLocalHeight s₀ ≤ 2 * logAux_25 F ∧
    r * varLocalHeight β ≤ varLocalHeight y - logNorm y + r * logAux_25 F ∧ varLocalHeight (y * ζ ^ r) ≤ logNorm y + 2 * r * logAux_25 F
/-- 要求存在满足维数条件的 u。 -/ def NumFieldLogCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n₀ y' : 𝓞 F), n₀ ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ n₀ * y = (∏ j, u j ^ ex r j) * y' ∧
    varLocalHeight n₀ ≤ (r ^ 4 + 1) * logAux_25 F ∧ varLocalHeight y' ≤ varLocalHeight y + (r ^ 4 + 1) * logAux_25 F ∧
    (∀ j, varLocalHeight (u j) ≤ logNorm y + logAux_25 F) ∧ varLocalHeight (∏ j, u j ^ (ex r j - 1)) ≤ logNorm y + r ^ 4 * logAux_25 F ∧
    (1 - 2 / (r : ℝ)) * logNorm y - Arithmetic.F.uniqueFactorMonoidAux (Ideal.span {y}) / finrank ℚ F ≤ logNorm (∏ j, u j ^ (ex r j - 1)) ∧
    ∀ (w : InfinitePlace F) j, 1 ≤ w (u j : F)
/-- 要求存在 ζ'、ρ' 使 ζ' * β + ρ' * φ = s₀。 -/ def NumFieldInfinitePlaceCond_15 : Prop := ∀ (F : Type) [Field F] [NumberField F] (β ζ s₀ φ : 𝓞 F), ζ * β = s₀ → φ ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (φ : F)) → ∃ ζ' ρ' : 𝓞 F, ζ' * β + ρ' * φ = s₀ ∧
    varLocalHeight ζ' ≤ varLocalHeight φ + logAux_25 F ∧ varLocalHeight ρ' ≤ varLocalHeight β + varLocalHeight s₀ + logAux_25 F
/-- 要求存在 s'、t'、M 使 s' * x + t' * y = M。 -/ def NumFieldInfinitePlaceCond_14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (x : F)) → Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logAux_25 F →
  ∃ s' t' M : 𝓞 F, s' * x + t' * y = M ∧ M ≠ 0 ∧ varLocalHeight M ≤ 2 * logAux_25 F ∧ varLocalHeight t' ≤ varLocalHeight x + logAux_25 F ∧
    varLocalHeight s' ≤ varLocalHeight y + 3 * logAux_25 F
/-- 要求存在 j 使 j ≤ finrank ℚ F + q。 -/ def NumFieldMvPolyCond_66 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ)
  (a b : 𝓞 F), G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 →
  eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ AbcStatement.ht ((a : F) / b) →
  ∃ (j : ℕ) (x y : 𝓞 F), j ≤ finrank ℚ F + q ∧ (x - j * y) * b = y * a ∧ y ≠ 0 ∧ eval ![0, 1] (mvPolyAux_46 j G) ≠ 0 ∧ eval ![x, y] (mvPolyAux_46 j G) ≠ 0 ∧
    (∀ w : InfinitePlace F, 1 ≤ w (x : F) ∧ AbcStatement.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (x : F))) ∧
    varLocalHeight x ≤ AbcStatement.ht ((a : F) / b) + logAux_25 F + Real.log (finrank ℚ F + q + 1) ∧ varLocalHeight y ≤ AbcStatement.ht ((a : F) / b) + logAux_25 F ∧
    Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logAux_25 F ∧
    varLocalHeight (eval ![x, y] (mvPolyAux_46 j G)) ≤ H + Real.log (q + 1) + q * (AbcStatement.ht ((a : F) / b) + logAux_25 F) ∧
    Arithmetic.F.uniqueFactorMonoidAux (Ideal.span {eval ![x, y] (mvPolyAux_46 j G)}) / finrank ℚ F ≤ heightOneSpectrumIntVal_2 q G a b + logAux_25 F ∧
    ∀ i, varLocalHeight ((mvPolyAux_46 j G).coeff i) ≤ H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)
/-- 将 rel、shift 等组织成一组数据。 -/ structure NumFieldMvPolyRelInfinite {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H h N : ℝ)
    (j : ℕ) (z : ArithAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (mvPolyAux_33 r K (mvPolyAux_46 j G) s₀ n₀ M i) = 0
  shift : j ≤ finrank ℚ F + q
  lead : eval ![0, 1] (mvPolyAux_46 j G) ≠ 0
  iffBasicOpen : evalInl j G z ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  coeff : ∀ i, varLocalHeight ((mvPolyAux_46 j G).coeff i) ≤ H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)
  const : varLocalHeight s₀ ≤ 2 * logAux_25 F ∧ varLocalHeight n₀ ≤ (r ^ 4 + 1) * logAux_25 F ∧ varLocalHeight M ≤ 2 * logAux_25 F
  value : varLocalHeight (evalInl j G z) ≤ H + Real.log (q + 1) + q * (h + logAux_25 F)
  point : varLocalHeight (z (.inl 0)) ≤ h + logAux_25 F + Real.log (finrank ℚ F + q + 1) ∧ varLocalHeight (z (.inl 1)) ≤ h + logAux_25 F ∧
    h - Real.log (2 * (finrank ℚ F + q + 1)) ≤ logNorm (z (.inl 0))
  unit : r * varLocalHeight (z (.inl 2)) ≤ varLocalHeight (evalInl j G z) - logNorm (evalInl j G z) + r * logAux_25 F ∧
    varLocalHeight (z (.inl 3)) ≤ logNorm (evalInl j G z) + 2 * r * logAux_25 F
  mvP4 : K * logNorm (z (.inl 0)) + ((1 - 2 / (r : ℝ)) * logNorm (evalInl j G z) - N - logAux_25 F) ≤ logNorm (z (.inl 7))
  hInlBound : varLocalHeight (z (.inl 7)) ≤ K * varLocalHeight (z (.inl 0)) + logNorm (evalInl j G z) + r ^ 4 * logAux_25 F
  sizes : varLocalHeight (z (.inl 4)) ≤ varLocalHeight (z (.inl 7)) + logAux_25 F ∧ varLocalHeight (z (.inl 5)) ≤ varLocalHeight (z (.inl 2)) + 3 * logAux_25 F ∧
    varLocalHeight (z (.inl 6)) ≤ varLocalHeight (evalInl j G z) + (r ^ 4 + 1) * logAux_25 F ∧
    varLocalHeight (z (.inl 8)) ≤ varLocalHeight (z (.inl 1)) + 3 * logAux_25 F ∧ varLocalHeight (z (.inl 9)) ≤ varLocalHeight (z (.inl 0)) + logAux_25 F ∧
    ∀ i, varLocalHeight (z (.inr i)) ≤ logNorm (evalInl j G z) + logAux_25 F
/-- 要求存在满足高度条件的 j。 -/ def NumFieldMvPolyCond_75 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (H : ℝ) (a b : 𝓞 F), 2 ≤ r → G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
  b ≠ 0 → eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ AbcStatement.ht ((a : F) / b) → ∃ (j : ℕ) (z : ArithAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
    NumFieldMvPolyRelInfinite q r K G H (AbcStatement.ht ((a : F) / b)) (heightOneSpectrumIntVal_2 q G a b) j z s₀ n₀ M
/-- 规定多元多项式所需满足的全称条件。 -/ def NumFieldMvPolyCond_60 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (H h N : ℝ) (j : ℕ) (z : ArithAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F), 2 ≤ r → 0 ≤ H → logFinrank_7 q r F H ≤ h →
  NumFieldMvPolyRelInfinite q r K G H h N j z s₀ n₀ M → NumFieldMvPolyRelInlData q r K (mvPolyAux_46 j G) h N (logNorm (evalInl j G z)) (logFinrank_7 q r F H) z s₀ n₀ M
end Arithmetic.AllDegreesForm.FpDual.Data
end
end

section -- P.M35350
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.modularCard Arithmetic.AllDegreesForm
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
open scoped nonZeroDivisors
namespace NumFieldLogCond_4
variable {F : Type} [Field F] [NumberField F]
/-- 用线性估计证明 varLocalHeight x ≤ Real.log B。 -/ theorem logBound_238 (x : 𝓞 F) {B : ℝ} (hB : 1 ≤ B) (h : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    varLocalHeight x ≤ Real.log B := by
  have hh : house (x : F) ≤ B := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (x : F)) φ = φ (x : F) := by simp
    rw [e1]
    have := h (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  exact Real.log_le_log (by positivity) (max_le hB hh)
/-- 逐步推得 w (x : F) ≤ Real.exp (varLocalHeight x)。 -/ theorem expBound_26 (w : InfinitePlace F) (x : 𝓞 F) : w (x : F) ≤ Real.exp (varLocalHeight x) := by
  rw [varLocalHeight, Real.exp_log (by positivity), ← InfinitePlace.norm_embedding_eq]
  exact (Arithmetic.F.NormEqProdEmbeddingsHxyTheory.normLeHouse _ _).trans (le_max_right _ _)
/-- 给出 (Ideal.absNorm (Ideal.span {x}) : ℝ) 的上界。 -/ theorem idealLeFinrank (x : 𝓞 F) {B : ℝ} (h : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ B ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  have h1 : (((Algebra.norm ℤ x : ℤ) : ℚ)) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← h1, Rat.cast_abs, Rat.cast_intCast]
  rw [h3, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ => pow_le_pow_left₀ (by positivity) (h w) _
/-- 选取 u 使 u ≠ 0。 -/ theorem uNeIdeal (hB : NumFieldFractionalIdealCond) (hC : NumFieldLogCond_3) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = I * m ∧ (∀ w : InfinitePlace F, 1 ≤ w (u : F)) ∧
      varLocalHeight u ≤ logAux_25 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F ∧ 0 < Ideal.absNorm m ∧
      Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * logAux_25 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ finrankExp F := (hC F).2.1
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
    rw [Real.log_mul (by positivity) ht.ne', adicAbvAddLeMax_2, Real.log_rpow hN, logAux_25]
    ring
  have hspImpl : Ideal.span {u} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 hIntegerEq_2
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 hspImpl
  have hubAux : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact hubAux (by rw [hm, Ideal.mul_bot])
  have hMatrixBound_9 : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  refine ⟨u, m, hu0, hm, hw1, hLogEq_5 ▸ logBound_238 u hB1 hupAux, hMatrixBound_9, ?_⟩
  have hnorm := idealLeFinrank u hupAux
  rw [hm, map_mul, Nat.cast_mul, mul_pow, htd] at hnorm
  have hm' : (Ideal.absNorm m : ℝ) ≤ (3 * finrankExp F) ^ finrank ℚ F := by
    rw [mul_comm] at hnorm
    exact le_of_mul_le_mul_right (by linarith) hN
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc Real.log (Ideal.absNorm m : ℝ) ≤ Real.log ((3 * finrankExp F) ^ finrank ℚ F) := Real.log_le_log (Nat.cast_pos.2 hMatrixBound_9) hm'
    _ = finrank ℚ F * logAux_25 F := by rw [Real.log_pow, logAux_25]
omit [NumberField F] in
/-- 改写后证明 1 ≤ w ((∏ j, u j ^ k j : 𝓞 F) : F)。 -/ theorem oneLeProd_3 {ι : Type} [Fintype ι] (w : InfinitePlace F) (u : ι → 𝓞 F) (k : ι → ℕ)
    (h : ∀ j, 1 ≤ w (u j : F)) : 1 ≤ w ((∏ j, u j ^ k j : 𝓞 F) : F) := by
  push_cast
  rw [map_prod]
  exact Finset.one_le_prod₀ fun j _ => by rw [map_pow]; exact one_le_pow₀ (h j)
end NumFieldLogCond_4
open NumFieldLogCond_4 in
/-- 在给定条件下推出 NumFieldLogCond_4。 -/
theorem arithmeticAux_133 : NumFieldFractionalIdealCond → Arithmetic.F.PrimePowerGroupingBound → NumFieldLogCond_3 → NumFieldNormFinrankCond → NumFieldLogCond_4 := by
  intro hB hS hC hL F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hℓ : 0 ≤ logAux_25 F := Real.log_nonneg (by linarith [(hC F).2.1])
  have hyb : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  obtain ⟨U, hdvd, hineq⟩ := hS F r hr _ hyb
  have hex : ∀ j, 1 ≤ ex r j := fun j => (APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory.mulMemBall (by omega) j).1
  have hU : ∀ j, U j ≠ ⊥ := by
    intro j hj
    apply hyb
    have h : U j ^ ex r j ∣ Ideal.span {y} := (Finset.dvd_prod_of_mem (fun i => U i ^ ex r i) (Finset.mem_univ j)).trans hdvd
    rw [hj, ← Ideal.zero_eq_bot, zero_pow (by have := hex j; omega), zero_dvd_iff] at h
    rw [h, Ideal.zero_eq_bot]
  have hInfinitePlaceEq_2 : ∀ j, 0 < Ideal.absNorm (U j) := fun j =>
    Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hU j)
  have hAlgebraMapBound_8 : ∀ j, 0 ≤ Real.log (Ideal.absNorm (U j) : ℝ) := fun j =>
    Real.log_nonneg (Nat.one_le_cast.2 (hInfinitePlaceEq_2 j))
  choose u m hu0 hum hw1 hlh hm0 hmdImpl using fun j => uNeIdeal hB hC (U j) (hU j)
  have indepAux_45 : Real.log (Ideal.absNorm (Ideal.span {y}) : ℝ) = finrank ℚ F * logNorm y := by
    rw [← Arithmetic.F.normFinrankEqLog]
    exact (hL F y y hy hy).2.2.2.2
  have hAy : ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ) ≤ finrank ℚ F * logNorm y := by
    have hpos : 0 < Ideal.absNorm (Ideal.span {y}) := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
    have hle : Ideal.absNorm (∏ j, U j ^ ex r j) ≤ Ideal.absNorm (Ideal.span {y}) := Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hdvd)
    have hc : (Ideal.absNorm (∏ j, U j ^ ex r j) : ℝ) = ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j := by
      rw [map_prod]; simp only [map_pow]; push_cast; rfl
    have hp : (0 : ℝ) < ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j := Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.2 (hInfinitePlaceEq_2 j)) _
    rw [← indepAux_45]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)
        = Real.log (∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j) := by
          rw [Real.log_prod (fun j _ => (pow_pos (Nat.cast_pos.2 (hInfinitePlaceEq_2 j)) _).ne')]
          simp only [Real.log_pow]
      _ ≤ _ := Real.log_le_log hp (by rw [← hc]; exact_mod_cast hle)
  have hsum : ((∑ j, ex r j : ℕ) : ℝ) ≤ (r : ℝ) ^ 4 := by exact_mod_cast Arithmetic.F.sumLePow_8 hr
  set m' : Ideal (𝓞 F) := ∏ j, m j ^ ex r j with idealAux_79
  have hIdealEqBy_19 : 0 < Ideal.absNorm m' := by
    rw [idealAux_79, map_prod]
    exact Finset.prod_pos fun j _ => by rw [map_pow]; exact pow_pos (hm0 j) _
  have hNeEqDistinct : m' ≠ ⊥ := by rw [ne_eq, ← Ideal.absNorm_eq_zero_iff]; omega
  have hLogEqBy_116 : Real.log (Ideal.absNorm m' : ℝ) ≤ (r : ℝ) ^ 4 * (finrank ℚ F * logAux_25 F) := by
    have diffExp : Real.log (Ideal.absNorm m' : ℝ) = ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ) := by
      rw [idealAux_79, map_prod]
      push_cast
      rw [Real.log_prod (fun j _ => by rw [map_pow]; exact_mod_cast (pow_pos (hm0 j) _).ne')]
      simp only [map_pow, Nat.cast_pow, Real.log_pow]
    rw [diffExp]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ)
        ≤ ∑ j, (ex r j : ℝ) * (finrank ℚ F * logAux_25 F) := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmdImpl j) (Nat.cast_nonneg _)
      _ = ((∑ j, ex r j : ℕ) : ℝ) * (finrank ℚ F * logAux_25 F) := by push_cast; rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (mul_nonneg hd.le hℓ)
  obtain ⟨n₀, mm, hn0Aux, hAbsNorm_10, -, hAbsNorm_9, -, -⟩ := uNeIdeal hB hC m' hNeEqDistinct
  have hLogEqBy_166 : varLocalHeight n₀ ≤ ((r : ℝ) ^ 4 + 1) * logAux_25 F := by
    have : Real.log (Ideal.absNorm m' : ℝ) / finrank ℚ F ≤ (r : ℝ) ^ 4 * logAux_25 F := by
      rw [div_le_iff₀ hd]; linarith
    linarith
  have hspanA : Ideal.span {∏ j, u j ^ ex r j} = (∏ j, U j ^ ex r j) * m' := by
    rw [← Ideal.prod_span_singleton, idealAux_79, ← Finset.prod_mul_distrib]
    simp only [← Ideal.span_singleton_pow, hum, mul_pow]
  have argumentAux_7 : (∏ j, u j ^ ex r j) ∣ n₀ * y := by
    rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd, hspanA, ← Ideal.span_singleton_mul_span_singleton, mul_comm (Ideal.span {n₀})]
    exact mul_dvd_mul hdvd (by rw [hAbsNorm_10]; exact dvd_mul_right _ _)
  obtain ⟨y', hy'⟩ := argumentAux_7
  have hwy' : ∀ w : InfinitePlace F, w (y' : F) ≤ Real.exp (varLocalHeight n₀) * Real.exp (varLocalHeight y) := by
    intro w
    have hP := oneLeProd_3 w u (fun j => ex r j) fun j => hw1 j w
    have he : w (n₀ : F) * w (y : F) = w ((∏ j, u j ^ ex r j : 𝓞 F) : F) * w (y' : F) := by
      calc w (n₀ : F) * w (y : F) = w ((n₀ * y : 𝓞 F) : F) := by rw [← map_mul w]; rfl
        _ = w (((∏ j, u j ^ ex r j) * y' : 𝓞 F) : F) := by rw [hy']
        _ = _ := by rw [← map_mul w]; rfl
    have hy0 : 0 ≤ w (y' : F) := apply_nonneg w _
    calc w (y' : F) ≤ w ((∏ j, u j ^ ex r j : 𝓞 F) : F) * w (y' : F) := le_mul_of_one_le_left hy0 hP
      _ = w (n₀ : F) * w (y : F) := he.symm
      _ ≤ _ := mul_le_mul (expBound_26 w n₀) (expBound_26 w y) (apply_nonneg w _) (Real.exp_pos _).le
  have hAddEqBy_83 : varLocalHeight y' ≤ varLocalHeight n₀ + varLocalHeight y := by
    have h := logBound_238 y' (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (Arithmetic.F.finrankBoundFinrankNonneg F n₀ 0).2.2.2.1) (Real.one_le_exp (Arithmetic.F.finrankBoundFinrankNonneg F y 0).2.2.2.1)) hwy'
    rwa [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h
  have hUy : ∀ j, Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F ≤ logNorm y := by
    intro j
    rw [div_le_iff₀ hd, mul_comm]
    refine le_trans ?_ hAy
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hAlgebraMapBound_8 i)) (Finset.mem_univ j))
    exact le_mul_of_one_le_left (hAlgebraMapBound_8 j) (Nat.one_le_cast.2 (hex j))
  have finsuppSingle_54 : (∏ j, u j ^ (ex r j - 1)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hu0 j)
  refine ⟨u, n₀, y', hn0Aux, hu0, hy', hLogEqBy_166, ?_, fun j => (hlh j).trans (by linarith [hUy j]), ?_, ?_, fun w j => hw1 j w⟩
  · linarith [(Arithmetic.F.finrankBoundFinrankNonneg F y 0).2.2.2.1]
  · refine (Arithmetic.F.prodLeSum_4 Arithmetic.F.finrankBoundFinrankNonneg Finset.univ u (fun j => ex r j - 1)).trans ?_
    have hj : ∀ j, ((ex r j - 1 : ℕ) : ℝ) * varLocalHeight (u j) ≤ (ex r j : ℝ) * logAux_25 F + (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F := by
      intro j
      have hb : 0 ≤ logAux_25 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F := (add_nonneg) hℓ (div_nonneg (hAlgebraMapBound_8 j) hd.le)
      have hk : ((ex r j - 1 : ℕ) : ℝ) ≤ ex r j := by exact_mod_cast Nat.sub_le _ _
      calc ((ex r j - 1 : ℕ) : ℝ) * varLocalHeight (u j)
          ≤ ((ex r j - 1 : ℕ) : ℝ) * (logAux_25 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) := mul_le_mul_of_nonneg_left (hlh j) (Nat.cast_nonneg _)
        _ ≤ (ex r j : ℝ) * (logAux_25 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) := mul_le_mul_of_nonneg_right hk hb
        _ = _ := by ring
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    have h1 : (∑ j, (ex r j : ℝ)) * logAux_25 F ≤ (r : ℝ) ^ 4 * logAux_25 F := mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) hℓ
    have h2 : (∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)) / finrank ℚ F ≤ logNorm y := by
      rw [div_le_iff₀ hd, mul_comm]; exact hAy
    linarith
  · have hF : Arithmetic.F.logNorm (∏ j, u j ^ (ex r j - 1)) = finrank ℚ F * logNorm (∏ j, u j ^ (ex r j - 1)) := (hL F _ _ finsuppSingle_54 finsuppSingle_54).2.2.2.2
    have hG : ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ) ≤ Arithmetic.F.logNorm (∏ j, u j ^ (ex r j - 1)) := by
      rw [Arithmetic.F.normFinrankEq u (fun j => ex r j - 1) hu0]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Nat.cast_sub (hex j), Nat.cast_one]
      have hm1 : 0 ≤ Real.log (Ideal.absNorm (m j) : ℝ) := Real.log_nonneg (Nat.one_le_cast.2 (hm0 j))
      have he1 : (1 : ℝ) ≤ ex r j := Nat.one_le_cast.2 (hex j)
      have hlu : Real.log (Ideal.absNorm (U j) : ℝ) ≤ Arithmetic.F.logNorm (u j) := by
        rw [Arithmetic.F.normFinrankEqLog, hum j, map_mul, Nat.cast_mul, Real.log_mul (Nat.cast_pos.2 (hInfinitePlaceEq_2 j)).ne' (Nat.cast_pos.2 (hm0 j)).ne']
        linarith
      exact mul_le_mul_of_nonneg_left hlu (by linarith)
    have key := hineq.trans (hG.trans hF.le)
    rw [indepAux_45] at key
    have e : (1 - 2 / (r : ℝ)) * logNorm y - Arithmetic.F.uniqueFactorMonoidAux (Ideal.span {y}) / finrank ℚ F =
        ((1 - 2 / (r : ℝ)) * (finrank ℚ F * logNorm y) - Arithmetic.F.uniqueFactorMonoidAux (Ideal.span {y})) / finrank ℚ F := by
      field_simp
    rw [e, div_le_iff₀ hd]
    linarith
end Arithmetic.AllDegreesForm.FpDual.Data
end
end

section -- P.M44107
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.AllDegreesForm
open scoped nonZeroDivisors
namespace NumFieldInfinitePlaceCond_10
variable {F : Type} [Field F] [NumberField F]
omit [NumberField F] in
/-- 改写后证明 Ideal.span {a, b} ≠ ⊥。 -/ theorem idealNeBot {a b : 𝓞 F} (hb : b ≠ 0) : Ideal.span {a, b} ≠ ⊥ := by
  rw [Ne, Ideal.span_eq_bot]
  push Not
  exact ⟨b, by simp, hb⟩
/-- 给出 (0 : ℝ) 的上界。 -/ theorem idealStrictBound_2 {a b : 𝓞 F} (hb : b ≠ 0) : (0 : ℝ) < Ideal.absNorm (Ideal.span {a, b}) := by
  have h := idealNeBot (a := a) hb
  rw [Ne, ← Ideal.absNorm_eq_zero_iff] at h
  exact_mod_cast Nat.pos_of_ne_zero h
/-- 证明理想的不等关系。 -/ theorem idealNeZero_5 {a b : 𝓞 F} (hb : b ≠ 0) :
    (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 (idealNeBot hb)
/-- 改写后证明绝对范数的等式。 -/ theorem fractionalIdealEqIdeal (a b : 𝓞 F) :
    ((FractionalIdeal.absNorm ((Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) : ℚ) : ℝ) = ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  rw [map_inv₀, FractionalIdeal.coeIdeal_absNorm]
  push_cast
  rfl
/-- 逐步推得绝对范数的等式。 -/ theorem infinitePlaceEqIdeal (hP : Arithmetic.BinaryForms.NumFieldFinrankCond_40) {a b : 𝓞 F} (hb : b ≠ 0) :
    ∏ w : InfinitePlace F, Real.exp (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) ^ w.mult =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  have key := hP F a b hb
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) =
      -Real.log (Ideal.absNorm (Ideal.span {a, b}) : ℝ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
    linarith
  calc ∏ w : InfinitePlace F, Real.exp (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) ^ w.mult
      = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) * (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) :=
        Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
    _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) := (Real.exp_sum _ _).symm
    _ = _ := by rw [hsum, Real.exp_neg, Real.exp_log (idealStrictBound_2 hb)]
/-- 改写后证明 (∃ a₁ : 𝓞 F, (a₁ : F) = u * a) 等条件。 -/ theorem mulEq_747 {a b : 𝓞 F} (hb : b ≠ 0) {u : F}
    (hu : u ∈ (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) : (∃ a₁ : 𝓞 F, (a₁ : F) = u * a) ∧ ∃ b₁ : 𝓞 F, (b₁ : F) = u * b := by
  rw [FractionalIdeal.mem_inv_iff (idealNeZero_5 hb)] at hu
  have ha := hu (a : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨a, Ideal.subset_span (by simp), rfl⟩)
  have hb' := hu (b : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨b, Ideal.subset_span (by simp), rfl⟩)
  obtain ⟨a₁, ha₁⟩ := (FractionalIdeal.mem_one_iff _).1 ha
  obtain ⟨b₁, hb₁⟩ := (FractionalIdeal.mem_one_iff _).1 hb'
  exact ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩
end NumFieldInfinitePlaceCond_10
open NumFieldInfinitePlaceCond_10 in
/-- 逐步推得条件 NumFieldInfinitePlaceCond_10。 -/
theorem infinitePlaceMax (hB : NumFieldFractionalIdealCond) (hP : Arithmetic.BinaryForms.NumFieldFinrankCond_40) (hC : NumFieldLogCond_3) :
    NumFieldInfinitePlaceCond_10 := by
  intro F _ _ a b hb
  have hμ : 0 < finrankExp F := by linarith [(hC F).2.1]
  have hM : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (b : F)) := fun w =>
    lt_max_of_lt_right (w.pos_iff.2 (by exact_mod_cast hb))
  obtain ⟨u, hu, hw⟩ := hB F _ (fun w => Real.exp (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))))
    (inv_ne_zero (idealNeZero_5 hb)) (fun w => Real.exp_pos _)
    (by rw [fractionalIdealEqIdeal, infinitePlaceEqIdeal hP hb])
  obtain ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩ := mulEq_747 hb hu
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hu0 : u ≠ 0 := by
    intro h0
    have := (hw w₀).1
    rw [h0, map_zero] at this
    exact absurd this (not_le.2 (mul_pos hμ (Real.exp_pos _)))
  have hHbounds : b₁ ≠ 0 := by
    intro h0
    have : (b₁ : F) = 0 := by rw [h0]; rfl
    rw [hb₁] at this
    exact mul_ne_zero hu0 (by exact_mod_cast hb) this
  have hmax : ∀ w : InfinitePlace F, max (w (a₁ : F)) (w (b₁ : F)) = w u * max (w (a : F)) (w (b : F)) := by
    intro w
    rw [ha₁, hb₁, map_mul, map_mul, mul_max_of_nonneg _ _ (apply_nonneg w u)]
  have evalEqNatDegree : ∀ w : InfinitePlace F, Real.exp (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) *
      max (w (a : F)) (w (b : F)) = Real.exp (AbcStatement.ht ((a : F) / b)) := by
    intro w
    rw [Real.exp_sub, Real.exp_log (hM w), div_mul_cancel₀ _ (hM w).ne']
  have hbounds : ∀ w : InfinitePlace F, finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b)) := by
    intro w
    rw [hmax w, ← evalEqNatDegree w, ← mul_assoc, ← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right (hw w).1 (hM w).le, mul_le_mul_of_nonneg_right (hw w).2 (hM w).le⟩
  have hdivAux : (a₁ : F) / b₁ = (a : F) / b := by
    rw [ha₁, hb₁, mul_div_mul_left _ _ hu0]
  refine ⟨a₁, b₁, hHbounds, ?_, hbounds, ?_⟩
  · exact_mod_cast (show (a₁ : F) * b = b₁ * a by rw [ha₁, hb₁]; ring)
  · have key := hP F a₁ b₁ hHbounds
    rw [hdivAux] at key
    have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
    have hle : ∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤ logAux_25 F + AbcStatement.ht ((a : F) / b) := by
      intro w
      have hpos : 0 < finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b)) := mul_pos hμ (Real.exp_pos _)
      calc Real.log (max (w (a₁ : F)) (w (b₁ : F)))
          ≤ Real.log (3 * finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b))) := Real.log_le_log (lt_of_lt_of_le hpos (hbounds w).1) (hbounds w).2
        _ = logAux_25 F + AbcStatement.ht ((a : F) / b) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, logAux_25]
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤ finrank ℚ F * (logAux_25 F + AbcStatement.ht ((a : F) / b)) := by
      rw [← hm, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle w) (Nat.cast_nonneg _)
    nlinarith
end Arithmetic.AllDegreesForm.FpDual.Data
end
end

section -- P.M52525
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.AllDegreesForm
/-- 用多项式估计证明 (6 : ℝ) < Real.exp 2。 -/ private lemma expStrictBound_8 : (6 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith
/-- 证明 Real.log 6 < 2。 -/ private lemma logStrictBound_5 : Real.log 6 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr expStrictBound_8
/-- 用线性估计证明 Real.log 4 < 2。 -/ private lemma logStrictBound_4 : Real.log 4 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [expStrictBound_8])
/-- 证明 (1 : ℝ) ≤ finrank ℚ F。 -/ private lemma rkBd28 (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos
/-- 改写后证明 logRootDiscr F 非负。 -/ private lemma valueNonneg_11 (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscr F := by
  unfold logRootDiscr
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
/-- 求出 logAux_25 F 的等价表达式。 -/ private lemma logEq_88 (F : Type) [Field F] [NumberField F] :
    logAux_25 F = Real.log 6 + 2 * Real.log (finrank ℚ F) + logRootDiscr F := by
  have hd : (0 : ℝ) < finrank ℚ F := by linarith [rkBd28 F]
  unfold logAux_25 finrankExp
  have e : (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)) = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F) := by ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast; ring
/-- 逐步推得条件 NumFieldLogCond_3。 -/ theorem finrankBoundValueNonneg : NumFieldLogCond_3 := by
  intro F _ _
  have hd := rkBd28 F
  have hL := valueNonneg_11 F
  have hLogEqBy : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hprodA : 0 ≤ Real.log (finrank ℚ F) * logRootDiscr F := mul_nonneg hLogEqBy hL
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · unfold finrankExp
    have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp hL
    nlinarith
  · rw [logEq_88]
    unfold logFinrank_3
    nlinarith [logStrictBound_5]
  · unfold logFinrank_3
    nlinarith
  · intro q
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hq1Aux : (0 : ℝ) < (q : ℝ) + 1 := by linarith
    have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hle : 2 * ((finrank ℚ F : ℝ) + q + 1) ≤ 4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1) := by nlinarith
    have hpos : (0 : ℝ) < 2 * ((finrank ℚ F : ℝ) + q + 1) := by linarith
    calc Real.log (2 * ((finrank ℚ F : ℝ) + q + 1))
        ≤ Real.log (4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1)) := Real.log_le_log hpos hle
      _ = Real.log 4 + Real.log (finrank ℚ F) + Real.log ((q : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) hq1Aux.ne', Real.log_mul (by norm_num) (by linarith)]
      _ ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) := by
        nlinarith [logStrictBound_4, mul_nonneg hLogEqBy hlq]
end Arithmetic.AllDegreesForm.FpDual.Data
end
end

section -- P.M31113
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.modularCard Arithmetic.AllDegreesForm
namespace NumFieldNormFinrankCond
variable {F : Type} [Field F] [NumberField F]
/-- 求出 Arithmetic.intHt (Algebra.norm ℤ x) 的等价表达式。 -/ theorem normEqInfinitePlace (x : 𝓞 F) (hx : x ≠ 0) :
    Arithmetic.intHt (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 := Arithmetic.F.NormEqProdEmbeddingsHxyTheory.absNormBound x hx
  unfold Arithmetic.intHt
  rw [max_eq_right h1]
/-- 改写后证明左端表达式等于 finrank ℚ F * logNorm x。 -/ theorem logEqFinrank (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * logNorm x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm
  rw [normEqInfinitePlace x hx, mul_div_cancel₀ _ hd.ne']
/-- 求出 logNorm x 的等价表达式。 -/ theorem arithmeticEqLog_2 (x : 𝓞 F) (hx : x ≠ 0) :
    logNorm x = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| / finrank ℚ F := by
  unfold logNorm
  rw [normEqInfinitePlace x hx]
end NumFieldNormFinrankCond
open NumFieldNormFinrankCond in
/-- 改写后证明条件 NumFieldNormFinrankCond。 -/ theorem finrankFinrankPos_5 : NumFieldNormFinrankCond := by
  intro F _ _ x y hx hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlo, hhi⟩ := (Arithmetic.F.finrankBoundFinrankNonneg F x y).2.2.2.2.2.1 hx
  refine ⟨?_, ?_, ?_, ?_, logEqFinrank x hx⟩
  · rw [arithmeticEqLog_2 x hx]
    exact div_nonneg hlo hd.le
  · rw [arithmeticEqLog_2 x hx, div_le_iff₀ hd, mul_comm]
    exact hhi
  · rw [arithmeticEqLog_2 x hx, arithmeticEqLog_2 y hy, arithmeticEqLog_2 (x * y) (mul_ne_zero hx hy), ← add_div, map_mul, Int.cast_mul, abs_mul, Real.log_mul]
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx))
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hy))
  · intro k
    rw [arithmeticEqLog_2 x hx, arithmeticEqLog_2 (x ^ k) (pow_ne_zero k hx), map_pow, Int.cast_pow, abs_pow, Real.log_pow, mul_div_assoc]
end Arithmetic.AllDegreesForm.FpDual.Data
end
end

section -- P.M49028
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial
/-- 要求以 null p K n k' r' τ' γ' U' s 为上界。 -/ def PrimeCond_18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν ν' κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : psIdl K (fun _ : ν => n) →ₐ[K] psIdl K (fun _ : ν' => n)) (r : Pt p κ (psIdl K fun _ : ν => n))
    (r' : Pt p κ' (psIdl K fun _ : ν' => n)) (τ : ν → ℝ) (τ' : ν' → ℝ) (γ γ' : ℕ → ℝ)
    (U : ℕ → φ → psIdl K fun _ : ν => n) (U' : ℕ → φ → psIdl K fun _ : ν' => n), (smDep p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ smDep p (fun _ : ν' => n) K 1 k' →
    (∀ j < s, (smDep p (fun _ : ν => n) K 1 k ⊓ smDep p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      smDep p (fun _ : ν' => n) K 1 k' ⊓ smDep p (fun _ : ν' => n) K τ' (γ' j)) → (sm15 p K n k r).map ψ.toLinearMap ≤ sm15 p K n k' r' →
    (∀ j < s, ∀ f, Submodule.span K {ψ (U j f)} * (smDep p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤
      (Submodule.span K {U' j f} ⊔ sm15 p K n k' r') * smDep p (fun _ : ν' => n) K 1 k') → (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s
/-- 规定线性映射所需满足的全称条件。 -/ def PrimeSubmodDepCond_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (ω : ι → ℝ) (ω' : ι' → ℝ)
    (c γ : ℝ), 0 ≤ c → (∀ l, ω' (f l) = c * ω l) → (smDep p (fun _ : ι => n) K ω γ).map (renameElimInr K n f).toLinearMap ≤ smDep p (fun _ : ι' => n) K ω' (c * γ) ∧
    (smDep3 p (fun _ : ι => n) K ω γ).map (renameElimInr K n f).toLinearMap ≤ smDep3 p (fun _ : ι' => n) K ω' (c * γ)
/-- 要求左端表达式等于 ev K (fun _ : ι => n) (fun l => z (f l)) G。 -/ def PrimeCond_12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] (ι ι' : Type) (n : ℕ)
    (f : ι → ι') (z : Pt p ι' S) (G : psIdl K fun _ : ι => n), ev K (fun _ : ι' => n) z (renameElimInr K n f G) = ev K (fun _ : ι => n) (fun l => z (f l)) G
/-- 要求左端表达式等于 grpOver p (fun _ : ι' => n) K (X (f l))。 -/ def PrimeGrpOverCond : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (l : ι),
    renameElimInr K n f (grpOver p (fun _ : ι => n) K (X l)) = grpOver p (fun _ : ι' => n) K (X (f l))
/-- 规定维特向量所需满足的全称条件。 -/ def PrimeMvPolyCond_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι ι' : Type) (n : ℕ) (f : ι → ι') (P : MvPolynomial ι (WittVectorSubfieldCarrier p)),
    eval₂ (WittVector.map C) (aevalId p (fun _ : ι' => n) (ResGeo.PFC p)) (rename f P) = WittVector.map (renameElimInr (ResGeo.PFC p) n f).toRingHom
        (eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) P)
/-- 要求以 sm15 p K n k' r' 为上界。 -/ def PrimeWittVectorCond_16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' κ κ' : Type) (n k k' : ℕ) (f : ι → ι') (e : κ → κ')
    (r : Pt p κ (psIdl K fun _ : ι => n)) (r' : Pt p κ' (psIdl K fun _ : ι' => n)), k ≤ k' → (∀ i, r' (e i) = WittVector.map (renameElimInr K n f).toRingHom (r i)) →
    (sm15 p K n k r).map (renameElimInr K n f).toLinearMap ≤ sm15 p K n k' r'
/-- 规定子模所需满足的全称条件。 -/ def PrimeSubfieldCond_18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν κ : Type) (n k k' g : ℕ) (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ν => n)) (i : κ)
    (m : WittVectorSubfieldCarrier p) (a b c : ν), 0 < n → IsUnit m → g ≤ k → 3 * k ≤ k' →
    r i = eval₂ (WittVector.map C) (aevalId p (fun _ : ν => n) (ResGeo.PFC p)) (C m * X a - X b * X c) →
    Submodule.span (ResGeo.PFC p) {grpOver p (fun _ : ν => n) (ResGeo.PFC p) (X a) ^ g} * smDep p (fun _ : ν => n) (ResGeo.PFC p) 1 k ≤
      (Submodule.span (ResGeo.PFC p) {grpOver p (fun _ : ν => n) (ResGeo.PFC p) (X b) ^ g} ⊔ sm15 p (ResGeo.PFC p) n k' r) * smDep p (fun _ : ν => n) (ResGeo.PFC p) 1 k'
/-- 规定维特向量所需满足的全称条件。 -/ def PrimeMvPolyCond_20 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) (n s k k' : ℕ) (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (U V m : Fin s → WittVectorSubfieldCarrier p), 0 < n → 3 * k ≤ k' → (∀ j, IsUnit (m j)) → (∀ j < s, g j ≤ k) →
    SubmodSubfieldSubfieldCond p n s k' (elimAux_25 z U V) (mvPolyAux_129 ρ u m) (inrInl_11 u s) g (elimAux_28 τ) (fun j => γ j / 2) →
    SubmodSubfieldSubfieldCond p n s k z ρ u g τ γ
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end

section -- P.M33298
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial
namespace PrimeWittVectorCond_16
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι ι' κ κ' : Type} {n : ℕ}
/-- 求出 ψ (ev K (fun _ : κ => n) r G) 的等价表达式。 -/ theorem sfE {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (ψ : S →ₐ[K] S')
    (r : Pt p κ S) (G : psIdl K fun _ : κ => n) : ψ (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ => n) (fun i => WittVector.map ψ.toRingHom (r i)) G := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1
/-- 逐点验证renameElimInr的等式。 -/ theorem subfieldEqWittVectorGt (h₂ : PrimeCond_12) (f : ι → ι') (e : κ → κ') (r : Pt p κ (psIdl K fun _ : ι => n))
    (r' : Pt p κ' (psIdl K fun _ : ι' => n)) (hr : ∀ i, r' (e i) = WittVector.map (renameElimInr K n f).toRingHom (r i))
    (G : psIdl K fun _ : κ => n) : renameElimInr K n f (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ' => n) r' (renameElimInr K n e G) := by
  rw [h₂ p K (psIdl K fun _ : ι' => n) κ κ' n e r' G, sfE]
  have hreImpl : (fun i => r' (e i)) = fun i => WittVector.map (renameElimInr K n f).toRingHom (r i) := funext hr
  rw [hreImpl]
end PrimeWittVectorCond_16
open PrimeWittVectorCond_16 in
/-- 逐步推得条件 PrimeWittVectorCond_16。 -/ theorem zeroLeOneOneMul (h₁ : PrimeSubmodDepCond_2) (h₂ : PrimeCond_12) : PrimeWittVectorCond_16 := by
  intro p _ K _ ι ι' κ κ' n k k' f e r r' hk hr
  rintro _ ⟨x, ⟨G, hG, rfl⟩, rfl⟩
  obtain ⟨logSc, hLe⟩ := hG
  refine ⟨renameElimInr K n e G, ⟨?_, ?_⟩, (subfieldEqWittVectorGt h₂ f e r r' hr G).symm⟩
  · have h := (h₁ p K κ κ' n e 1 1 1 1 zero_le_one fun _ => (one_mul _).symm).2 ⟨G, logSc, rfl⟩
    rwa [one_mul] at h
  · have h := (h₁ p K κ κ' n e 1 1 1 k zero_le_one fun _ => (one_mul _).symm).1 ⟨G, hLe, rfl⟩
    rw [one_mul] at h
    have hmono : smDep p (fun _ : κ' => n) K 1 (k : ℝ) ≤ smDep p (fun _ : κ' => n) K 1 (k' : ℝ) := by
      unfold smDep
      exact restrictSupport_mono K fun a (ha : idlEqP p 1 a ≤ (k : ℝ)) => ha.trans (by exact_mod_cast hk)
    exact hmono h
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end

section -- P.M46725
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial
/-- 求出 idlEqP p ω' (a.mapDomain e) 的等价表达式。 -/ private lemma finsupp5 (p : ℕ) {ι ι' : Type} (n : ℕ) (f : ι → ι') (ω : ι → ℝ) (ω' : ι' → ℝ) (c : ℝ)
    (hω : ∀ l, ω' (f l) = c * ω l) (e : inrE (fun _ : ι => n) → inrE (fun _ : ι' => n))
    (he : ∀ v, (e v).1 = (f v.1.1, v.1.2)) (a : ProjH fun _ : ι => n) : idlEqP p ω' (a.mapDomain e) = c * idlEqP p ω a := by
  unfold idlEqP
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_smul]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun v _ => ?_
  simp only [natBd, he, hω, nsmul_eq_mul]
  ring
/-- 选取 a 使 a.mapDomain e = d。 -/ private lemma bEqDom {σ τ K : Type} [CommRing K] (e : σ → τ) (G : MvPolynomial σ K)
    {d : τ →₀ ℕ} (hd : d ∈ (rename e G).support) : ∃ a ∈ G.support, a.mapDomain e = d := by
  obtain ⟨a, ha, hG⟩ := coeff_rename_ne_zero e G d (mem_support_iff.1 hd)
  exact ⟨a, mem_support_iff.2 hG, ha⟩
/-- 由 p 推出 PrimeSubmodDepCond_2。 -/ theorem memRestrictSupportIffFinsupp : PrimeSubmodDepCond_2 := by
  intro p _ K _ ι ι' n f ω ω' c γ hc hω
  constructor
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := bEqDom _ G hd
    have h : idlEqP p ω a ≤ γ := (mem_restrictSupport_iff K).1 hG ha
    refine (finsupp5 p n f ω ω' c hω _ ?_ a).trans_le (mul_le_mul_of_nonneg_left h hc)
    exact fun _ => rfl
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := bEqDom _ G hd
    have h : γ ≤ idlEqP p ω a := (mem_restrictSupport_iff K).1 hG ha
    refine (mul_le_mul_of_nonneg_left h hc).trans_eq (finsupp5 p n f ω ω' c hω _ ?_ a).symm
    exact fun _ => rfl
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end

section -- P.M70694
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial
namespace RenameCRenameXTheory
/-- 分情况证明左端表达式等于 aevalId p (fun _ : ι' => n) K (f l)。 -/ theorem wittEqEval2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι') (l : ι) :
    WittVector.map (renameElimInr K n f).toRingHom (aevalId p (fun _ : ι => n) K l) = aevalId p (fun _ : ι' => n) K (f l) := by
  refine WittVector.ext fun j => ?_
  simp only [WittVector.map_coeff, aevalId, WittVector.coeff_mk]
  split_ifs with h
  · simp only [renameElimInr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X _ _
  · simp
/-- 利用外延性证明维特向量的等式。 -/ theorem wittVectorEq_12 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (a : WittVector p K) : WittVector.map (renameElimInr K n f).toRingHom (WittVector.map (C : K →+* psIdl K fun _ : ι => n) a) =
      WittVector.map (C : K →+* psIdl K fun _ : ι' => n) a := by
  refine WittVector.ext fun j => ?_
  simp [WittVector.map_coeff, renameElimInr]
end RenameCRenameXTheory
/-- 用归纳法证明条件 PrimeMvPolyCond_11。 -/ theorem mvPolyInductionOn_2 : PrimeMvPolyCond_11 := by
  intro p _ ι ι' n f P
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, eval₂_C, RenameCRenameXTheory.wittVectorEq_12]
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P l hP => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hP, RenameCRenameXTheory.wittEqEval2]
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end

section -- P.M57867
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial
namespace RenameXCoeffMkTheory
/-- 分情况证明系数的等式。 -/ theorem aevalEqEq_73 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (l : ι) : renameElimInr K n f ((aevalId p (fun _ : ι => n) K l).coeff 0) = (aevalId p (fun _ : ι' => n) K (f l)).coeff 0 := by
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with h
  · exact rename_X _ _
  · exact map_zero _
end RenameXCoeffMkTheory
/-- 改写后证明条件 PrimeGrpOverCond。 -/ theorem grpOverAevalX : PrimeGrpOverCond := by
  intro p _ K _ ι ι' n f l
  rw [grpOver, grpOver, aeval_X, aeval_X, map_pow, RenameXCoeffMkTheory.aevalEqEq_73]
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end

section -- P.M47393
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial
/-- 逐步推得条件 PrimeCond_12。 -/ theorem aevalRename : PrimeCond_12 := by
  intro p _ K _ S _ _ ι ι' n f z G
  exact (aeval_rename _ _ G).trans rfl
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end

section -- P.M01500
open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF MvPolynomial NumberField modularCard
/-- 要求存在 u 使 finrankExp_3 F * N w ≤ w u。 -/ def NumFieldFractionalIdealCond_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 →
    (∀ w, 0 < N w) → ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, finrankExp_3 F * N w ≤ w u ∧ w u ≤ 3 * finrankExp_3 F * N w
/-- 要求存在 v 使 v ≠ 0。 -/ def NumFieldExpCond_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 → ∃ v : 𝓞 F, v ≠ 0 ∧ InfinitePlaceFinrankExpCond (u * v) (Real.exp (logNorm u))
/-- 规定共轭绝对值所需满足的全称条件。 -/ def NumFieldHouseCond_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ), 1 ≤ finrankExp_3 F * c → InfinitePlaceFinrankExpCond x c →
    (∀ φ : F →+* ℂ, house (x : F) ≤ 3 * ‖φ x‖) ∧ house (x : F) ≤ 3 * finrankExp_3 F * c ∧
    Real.log (finrankExp_3 F * c) ≤ logNorm x ∧ logNorm x ≤ Real.log (3 * finrankExp_3 F * c)
/-- 要求存在 U、V、M 使 M * u = U * V。 -/ def NumFieldHouseCond_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 → ∃ U V M : 𝓞 F, M * u = U * V ∧ M ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ logNorm u ≤ logNorm U ∧
    varLocalHeight U ≤ varLocalHeight u + Real.log (9 * finrankExp_3 F) ∧ varLocalHeight V ≤ varLocalHeight u + Real.log (9 * finrankExp_3 F) ∧
    varLocalHeight M ≤ Real.log (9 * finrankExp_3 F ^ 2) ∧ logNorm M ≤ Real.log (9 * finrankExp_3 F ^ 2)
/-- 要求 2 ≤ finrankExp_3 F 等条件。 -/ def NumFieldLogCond_25 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k → sizeMvPoly (arithmeticAllDegreesForm_9 B k) F ≤ J →
    2 ≤ finrankExp_3 F ∧ 0 < J ∧ sizeMvPoly (B (arithmeticAllDegreesForm_12 k)) F ≤ 2 * J ∧
    (B (arithmeticAllDegreesForm_12 k) : ℝ) * Real.log (9 * finrankExp_3 F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * finrankExp_3 F ^ 2) ≤ J ∧ Real.log (9 * finrankExp_3 F) ≤ J / 4
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end

section -- P.M10255
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF NumberField modularCard
namespace IdealBirationalCond
variable {F : Type} [Field F] [NumberField F]
/-- 用多项式估计证明 2 ≤ finrankExp_3 F。 -/ theorem finrankFinrankPosLe_2 : 2 ≤ finrankExp_3 F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hr : 0 ≤ logRootDiscr F := div_nonneg (Real.log_nonneg hD) (by positivity)
  have he : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp hr
  unfold finrankExp_3
  nlinarith [one_le_pow₀ (n := 2) hd]
/-- 证明 logNorm x 非负。 -/ theorem logNonneg_3 (x : 𝓞 F) : 0 ≤ logNorm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)
/-- 改写后证明 Algebra.norm ℤ x 非零。 -/ theorem normNeZero_2 {x : 𝓞 F} (hx : x ≠ 0) : Algebra.norm ℤ x ≠ 0 := by
  intro h
  have h' : Algebra.norm ℚ (x : F) = 0 := by
    rw [← Algebra.coe_norm_int, h, Int.cast_zero]
  exact hx (by simpa using (Algebra.norm_eq_zero_iff (R := ℚ)).mp h')
/-- 求出 intHt (Algebra.norm ℤ x) 的等价表达式。 -/ theorem normEqInfinitePlace {x : 𝓞 F} (hx : x ≠ 0) :
    intHt (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  unfold intHt
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs (normNeZero_2 hx)
/-- 改写后证明 logNorm (a * b) = logNorm a + logNorm b。 -/ theorem mulEqAdd_7 {a b : 𝓞 F} (ha : a ≠ 0) (hb : b ≠ 0) :
    logNorm (a * b) = logNorm a + logNorm b := by
  unfold logNorm
  rw [normEqInfinitePlace (mul_ne_zero ha hb), normEqInfinitePlace ha, normEqInfinitePlace hb, ← add_div, map_mul, Int.cast_mul, abs_mul, Real.log_mul]
  · exact abs_ne_zero.mpr (by exact_mod_cast normNeZero_2 ha)
  · exact abs_ne_zero.mpr (by exact_mod_cast normNeZero_2 hb)
/-- 给出 |((Algebra.norm ℤ x : ℤ) : ℝ)| 的上界。 -/ theorem normLeHouse_2 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) := norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) := mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]
/-- 逐步推得 logNorm x ≤ varLocalHeight x。 -/ theorem finrankFinrankPosLe (x : 𝓞 F) : logNorm x ≤ varLocalHeight x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm intHt varLocalHeight
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F := max_le (one_le_pow₀ (le_max_left _ _))
      ((normLeHouse_2 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) := Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]
/-- 改写后证明 w x ≤ house x。 -/ theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _
/-- 逐步推得 house x ≤ B。 -/ theorem houseLeB {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _
/-- 证明 varLocalHeight x ≤ Real.log B。 -/ theorem logBound_21 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : varLocalHeight x ≤ Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)
/-- 改写后证明 Real.log (c * Real.exp t) = Real.log c + t。 -/ theorem logEq_79 {c : ℝ} (hc : 0 < c) (t : ℝ) : Real.log (c * Real.exp t) = Real.log c + t := by
  rw [Real.log_mul hc.ne' (Real.exp_pos t).ne', Real.log_exp]
end IdealBirationalCond
open IdealBirationalCond in
/-- 逐步推得条件 NumFieldHouseCond_5。 -/ theorem expOneLeExp (h₁ : NumFieldExpCond_5) (h₂ : NumFieldHouseCond_6) : NumFieldHouseCond_5 := by
  intro F _ _ u hu
  obtain ⟨v, hvAux, hU⟩ := h₁ F u hu
  obtain ⟨V, hV, hM⟩ := h₁ F v hvAux
  have hμ : 2 ≤ finrankExp_3 F := finrankFinrankPosLe_2
  have hcu : 1 ≤ Real.exp (logNorm u) := Real.one_le_exp (logNonneg_3 u)
  have hcvImpl : 1 ≤ Real.exp (logNorm v) := Real.one_le_exp (logNonneg_3 v)
  obtain ⟨hUbImpl, hMem_28, hLogEqBy_26, hArtinLSeriesEq_5⟩ := h₂ F (u * v) _ (by nlinarith) hU
  obtain ⟨-, hValuePos_36, -, hFlipCondBound⟩ := h₂ F (v * V) _ (by nlinarith) hM
  have hμ0 : 0 < finrankExp_3 F := by linarith
  have hOne14 : logNorm v ≤ Real.log (3 * finrankExp_3 F) := by
    have := hArtinLSeriesEq_5
    rw [mulEqAdd_7 hu hvAux, logEq_79 (by positivity)] at this
    linarith
  have hExpEqBy_62 : Real.exp (logNorm v) ≤ 3 * finrankExp_3 F := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * finrankExp_3 F)]
    exact Real.exp_le_exp.mpr hOne14
  have hPowEqPowSucc_5 : 3 * finrankExp_3 F * Real.exp (logNorm v) ≤ 9 * finrankExp_3 F ^ 2 := by nlinarith
  have diffExp : Real.log (3 * finrankExp_3 F) ≤ Real.log (9 * finrankExp_3 F) := Real.log_le_log (by positivity) (by linarith)
  refine ⟨u * v, V, v * V, by ring, mul_ne_zero hvAux hV, hUbImpl, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [logEq_79 hμ0] at hLogEqBy_26
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ finrankExp_3 F)
    linarith
  ·
    have h := logBound_21 (by nlinarith) hMem_28
    rw [logEq_79 (by positivity)] at h
    linarith [finrankFinrankPosLe u]
  ·
    set m := max 1 (house (u : F)) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hMulEqBy_8 : ∀ w : InfinitePlace F, w (V : F) ≤ 9 * finrankExp_3 F * m := by
      intro w
      have hIccMembership := (hU w).1
      have hInlEq_3 := (hM w).2
      have hwu : w (u : F) ≤ m := (houseBound w _).trans (le_max_right _ _)
      have hwv : 0 ≤ w (v : F) := AbsoluteValue.nonneg _ _
      have hwV : 0 ≤ w (V : F) := AbsoluteValue.nonneg _ _
      push_cast at hIccMembership hInlEq_3
      rw [map_mul] at hIccMembership hInlEq_3
      have h1 : finrankExp_3 F ≤ m * w (v : F) := by nlinarith [mul_le_mul_of_nonneg_right hwu hwv]
      have h2 : finrankExp_3 F * w (V : F) ≤ finrankExp_3 F * (9 * finrankExp_3 F * m) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hwV]
      exact le_of_mul_le_mul_left h2 hμ0
    have h := logBound_21 (by nlinarith) (houseLeB hMulEqBy_8)
    rw [Real.log_mul (by positivity) (by positivity)] at h
    exact h.trans_eq (add_comm _ _)
  · exact logBound_21 (by nlinarith) (hValuePos_36.trans hPowEqPowSucc_5)
  · exact hFlipCondBound.trans (Real.log_le_log (by positivity) hPowEqPowSucc_5)
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end

section -- P.M08980
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.modularCard Arithmetic.BinaryForms
/-- 给出 elimInl 的逐点定义。 -/ def elimInl (r : ℕ) : BinaryForms.IhCases r → ArithAllDegreesFormCarrier r :=
  Sum.elim (fun i => Sum.inl ((5 : Fin 10).succAbove i)) Sum.inr
/-- 用ℕ定义 inlAux_19。 -/ def inlAux_19 (r : ℕ) : ℕ → ArithAllDegreesFormCarrier r
  | 0 => .inl 7
  | _ + 1 => .inl 0
/-- 用ℕ定义 submodAux_151。 -/ def submodAux_151 (q s l m κ : ℕ) : ℕ → ℕ
  | 0 => submodAux_77 s l m
  | _ + 1 => submodMaxBeta_3 1 q s l m κ 1
/-- 以 C g₀ * ∏ v, (X 1 - C (θ v) * X 0) 定义此量。 -/ def mvPolyAux_67 {R : Type} [CommRing R] {q : ℕ} (g₀ : R) (θ : Fin q → R) : MvPolynomial (Fin 2) R :=
  C g₀ * ∏ v, (X 1 - C (θ v) * X 0)
/-- 要求存在满足子域条件的 E。 -/ def PrimeIsUnitCond : Prop :=
  ∀ q s l m κ r k : ℕ, PrimeInfiniteCond_2 q s l m κ → 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardAux 1 q r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : WittVectorSubfieldCarrier p) (θ : Fin q → WittVectorSubfieldCarrier p) (s₀ n₀ M : WittVectorSubfieldCarrier p), IsUnit g₀ →
      Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M → ∀ τ : ArithAllDegreesFormCarrier r → ℝ, (∀ x, 0 ≤ τ x) →
      ∃ E : ℕ, grpOver p (fun _ : ArithAllDegreesFormCarrier r => m + 1) (ResGeo.PFC p) (X (.inl 0) ^ E) ∈
        submodSubfield_6 p (m + 1) k (mvPolyAux_33 r (submodMaxBeta_2 q m) (mvPolyAux_67 g₀ θ) s₀ n₀ M) (inlAux_19 r)
          (submodAux_151 q s l m κ) τ (stageDegreeBound 1 q r s l m κ (τ ∘ elimInl r)) 2
end Arithmetic.AllDegreesForm.FpDual
end
end

section -- P.M47644
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.modularCard Arithmetic.BinaryForms
/-- 规定 map f (mvPolyAux_33 r K G s₀ n₀ M i) 的等价表达式。 -/ def MvPolyMvPolyCond_3 : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (r K : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) (i : Fin 5),
    map f (mvPolyAux_33 r K G s₀ n₀ M i) = mvPolyAux_33 r K (map f G) (f s₀) (f n₀) (f M) i
/-- 规定多元多项式所需满足的全称条件。 -/ def NumFieldMvPolyCond_84 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : 𝓞 F) (o : ℝ), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ o → (∀ c, varLocalHeight (G.coeff c) ≤ o) → r * varLocalHeight s₀ ≤ o → varLocalHeight n₀ ≤ o → varLocalHeight M ≤ o →
    ∀ i, (mvPolyAux_33 r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 ∧ ∀ c, varLocalHeight ((mvPolyAux_33 r K G s₀ n₀ M i).coeff c) ≤ 2 * o
/-- 规定和所需满足的全称条件。 -/ def NumFieldExpCond_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y ∧ logNorm x ≤ varLocalHeight x
/-- 规定维特向量所需满足的全称条件。 -/ def PrimeIsUnitCond_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (z : ι → WittVectorSubfieldCarrier p) (a : ι) (E : ℕ), 0 < n → IsUnit (z a) →
    ev (ResGeo.PFC p) (fun _ : ι => n) z (grpOver p (fun _ : ι => n) (ResGeo.PFC p) (X a ^ E)) ≠ 0
/-- 要求存在 wittVectorSubfield_16 使 wittVectorSubfield_16 ≠ 0。 -/ def NumFieldMvPolyCond_81 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ), 1 ≤ q → G.IsHomogeneous q →
    Squarefree (map (algebraMap (𝓞 F) F) G) → eval ![0, 1] (mvPolyAux_46 j G) ≠ 0 → 0 ≤ B → (∀ i, varLocalHeight ((mvPolyAux_46 j G).coeff i) ≤ B) →
    ∃ (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), wittVectorSubfield_16 ≠ 0 ∧
      u * polynomialAux_7 (mvPolyAux_46 j G) + w * Polynomial.derivative (polynomialAux_7 (mvPolyAux_46 j G)) = Polynomial.C wittVectorSubfield_16 ∧
      varLocalHeight wittVectorSubfield_16 ≤ 8 * q ^ 2 * (B + 1)
/-- 用存在条件刻画与维特向量有关的性质。 -/ def NumFieldPrimeCond_17 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVectorSubfieldCarrier p) (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), 1 ≤ q → G.IsHomogeneous q →
    u * polynomialAux_7 G + w * Polynomial.derivative (polynomialAux_7 G) = Polynomial.C wittVectorSubfield_16 → IsUnit (σ (eval ![0, 1] G)) →
    IsUnit (σ wittVectorSubfield_16) → ∃ θ : Fin q → WittVectorSubfieldCarrier p, Function.Injective (fun v => (θ v).coeff 0) ∧
      map σ G = mvPolyAux_67 (σ (eval ![0, 1] G)) θ
/-- 用s定义 arithmeticAllDegreesForm_5。 -/ def arithmeticAllDegreesForm_5 (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  arithmeticAbelianHeights_8 s (memSupportIffCoeffSum (cardMaxCandidateOrder s q n)) (kf (cardMaxCandidateOrder s q n)) 1 q n
/-- 用乘方定义 maxCandidateOrder_2。 -/ def maxCandidateOrder_2 (B : ℕ → ℕ) (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  100 * (q + maxCandidateOrder q n) ^ 5 * (3 * submodMaxBeta q s (cardMaxCandidateOrder s q n) (memSupportIffCoeffSum (cardMaxCandidateOrder s q n)) + 9 + B (arithmeticAllDegreesForm_5 s memSupportIffCoeffSum kf q n)) +
    B (arithmeticAllDegreesForm_5 s memSupportIffCoeffSum kf q n)
/-- 规定商所需满足的全称条件。 -/ def ArithAllDegreesFormCond_98 : Prop :=
  NumFieldMvPolyCond_14 → PrimeIsUnitCond → NumFieldLogCond → ∀ (B : ℕ → ℕ) (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (q n : ℕ), 3 ≤ q →
    IhCasesCond q s memSupportIffCoeffSum kf → HouseCondCond B → NumFieldMvPolyCond_15 q (1 / (n + 1)) (maxCandidateOrder_2 B s memSupportIffCoeffSum kf q n)
/-- 要求满足 ArithAllDegreesFormCond_98。 -/ def ArithAllDegreesFormCond_90 : Prop :=
  MvPolyMvPolyCond_3 → NumFieldMvPolyCond_84 → NumFieldExpCond_2 → PrimeIsUnitCond_2 → NumFieldMvPolyCond_81 → NumFieldPrimeCond_17 → ArithAllDegreesFormCond_98
end Arithmetic.AllDegreesForm.FpDual
end
end

section -- P.M89165
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open NumberField Arithmetic.modularCard
variable {F : Type} [Field F] [NumberField F]
/-- 证明 max 1 (house x) 为正。 -/ private theorem maxPos_7 (x : F) : 0 < max 1 (house x) :=
  lt_max_of_lt_left one_pos
/-- 逐步推得 max 1 (u * v) ≤ max 1 u * max 1 v。 -/ private theorem maxBound_14 {u v : ℝ} (hvAux : 0 ≤ v) :
    max 1 (u * v) ≤ max 1 u * max 1 v := max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hvAux (zero_le_one.trans (le_max_left _ _)))
/-- 给出 varLocalHeight (x * y) 的上界。 -/ private theorem mulLeAdd_3 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := by
  unfold varLocalHeight
  rw [← Real.log_mul (maxPos_7 _).ne' (maxPos_7 _).ne']
  refine Real.log_le_log (maxPos_7 _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans
    (maxBound_14 (house_nonneg _))
/-- 给出 |((Algebra.norm ℤ x : ℤ) : ℝ)| 的上界。 -/ private theorem normLeHouse_2 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) := norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) := mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]
/-- 逐步推得 logNorm x ≤ varLocalHeight x。 -/ private theorem finrankFinrankPosLe (x : 𝓞 F) : logNorm x ≤ varLocalHeight x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm intHt varLocalHeight
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F := max_le (one_le_pow₀ (le_max_left _ _))
      ((normLeHouse_2 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) := Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]
/-- 由 x 推出 NumFieldExpCond_2。 -/ theorem arithmeticAllDegreesForm_7 : NumFieldExpCond_2 := fun _ _ _ x y => ⟨mulLeAdd_3 x y, finrankFinrankPosLe x⟩
end Arithmetic.AllDegreesForm.FpDual
end
end

section -- P.M17778
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open APF APF.PPM.WCP MvPolynomial
namespace PrimeIsUnitCond_2
/-- 改写后证明左端表达式等于 (ζ x).coeff 0 ^ p ^ m。 -/ theorem coeffEq_8 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : Pt p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (grpOver p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (aevalId p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [aevalId, WittVector.coeff_mk]
  rw [grpOver, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (depEqCoeff (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)
/-- 证明 w.coeff 0 非零。 -/ theorem coeffNeZero {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {w : WittVector p K} (hw : IsUnit w) :
    w.coeff 0 ≠ 0 := (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero
end PrimeIsUnitCond_2
/-- 借助整数运算证明条件 PrimeIsUnitCond_2。 -/ theorem mapPowCoeffEq : PrimeIsUnitCond_2 := by
  intro p _ ι n z a E hn ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [map_pow, map_pow, PrimeIsUnitCond_2.coeffEq_8]
  exact pow_ne_zero _ (pow_ne_zero _ (PrimeIsUnitCond_2.coeffNeZero ha))
end Arithmetic.AllDegreesForm.FpDual
end
end

section -- P.M63969
noncomputable section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6 UFRep)
/-- 化简后得到up的比较关系。 -/ theorem evalLeSubmod (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏)
    (b : Bool) (x₀ : sm6 (Arithmetic.IhCases T.ι T.V)) (l : List (sm6 (Arithmetic.IhCases T.ι T.V))) : (up T s b x₀).eval val ≤ (up T s b (sm6.sm45 x₀ l)).eval val ∧
      ∀ x ∈ l, (up T s b x).eval val ≤ (up T s b (sm6.sm45 x₀ l)).eval val := by
  simp only [up, sm6.evalId8]
  exact (sm6.smIffEval _).1 (le_refl _)
/-- 由 T 推出 ArithLatticeCond_2。 -/ theorem atomMemMap : ArithLatticeCond_2 := by
  intro T s 𝔏 _ val r
  obtain ⟨h₀, hl⟩ := evalLeSubmod T s val false (.atom (.c r.ω r.γ))
    (r.pl.map fun f => f.P ⊓ .atom (.t T.o {f.ϖ} (f.g + r.θ)))
  refine ⟨h₀, fun f hf => ?_⟩
  exact hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)
end Arithmetic.E.AtomRulesTh.WinWt
end
end

section -- P.M79067
namespace Arithmetic.E.AtomRulesTh
/-- 由 arithmeticAux_243 推出 Arithmetic.E.ConstantMCondConstantMCond。 -/ theorem arithmeticAux_191 : Arithmetic.E.ConstantMCondConstantMCond :=
  arithmeticAux_243 WinWt.ruleForAllData tauArithNonneg primeCond WinWt.sumCond_2 sumCond eqZeroOrPos eqZeroOrPosLeSelfPow eqZeroOrPos_2
/-- 由 arithmeticAux_231 推出 ArithCondArith。 -/ theorem cardDepRuleUnfold : ArithCondArith :=
  arithmeticAux_231 cardDep ruleUnfold depAux_43 relativeInequalityAtDistCond hokRelativeInequalityAt WinWt.submodEvalEq WinWt.univDep WinWt.atomMemMap
    WinWt.atomSup WinWt.hxSubmod eqZeroOrPosAbsurd_2 unfoldAtom leRflValuePos zModUnfold zModEqZero_2 WinWt.rulesForAllData relAbsSub
    ExpBd.sumCond_4 sumCond_3 leTransPushNeg WinWt.ruleForAllData tauArithNonneg primeCond sumCond
end Arithmetic.E.AtomRulesTh
end

section -- P.M18430
namespace Arithmetic.WittVan
/-- 用乘方定义 factorialAux_119。 -/ def factorialAux_119 (s m l : ℕ) : ℕ := fac5 2 m (2 * (8 * (m + 1) ^ 2 * (l + s)))
/-- 用和定义 factorialAux_7。 -/ def factorialAux_7 (l : ℕ) : ℕ := factorialAux_119 (E.MonicCond.isAdicIdeal2 + 2) (E.MonicCond.inlAux_6 l) l
end Arithmetic.WittVan
open MvPolynomial
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 要求存在 P 使 P ≠ 0。 -/ def PrimeInfiniteCond (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p → ∃ P, P ≠ 0 ∧ P ∈ sm14 p K m r l (8 * (m + 1) ^ 2 : ℕ) s
/-- 规定和所需满足的全称条件。 -/ def FactorialCond : Prop := ∀ s m l : ℕ, 0 < s → PrimeInfiniteCond s m l → modularCard.IsDomIsUnit (s + 1) l m (factorialAux_119 s m l)
end Arithmetic.WittVan
end
end

section -- P.M00775
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 要求满足 FactorialCond。 -/ def FactorialReduction : Prop := MvPIsHom → FactorialCond
/-- 记录与MvPMonic有关的约束。 -/ def MonicReduction : Prop := FactorialCond → MvPMonic E.MonicCond.submodAux_50 E.MonicCond.inlAux_6 factorialAux_7
end Arithmetic.WittVan
end
end

section -- P.M82817
open MvPolynomial Finsupp APF.PPM.WCP
noncomputable section
namespace Arithmetic.WittVan
/-- 用多项式估计证明条件 FactorialReduction。 -/ theorem submodDistinctSupportNonempty : FactorialReduction := by
  intro hE s m l hs hC p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hC p K r hr
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := submodDistinct hP hP0
  have hExpLeN : γ ≤ ((2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := depIffSupp.1 (submodLeAdd h1) a ha
    rw [depIffSupp2.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  have hN : 1 ≤ 2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) := by
    have : 0 < 8 * (m + 1) ^ 2 := by positivity
    have : 1 ≤ l + s := by omega
    nlinarith
  obtain ⟨h, δ, listHeightLog, hh, hδ, hI⟩ := hE p K 2 m _ P₁ γ hN hp h0 hγ hExpLeN
  refine ⟨h, δ, listHeightLog, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (rMemSm hγ (grpDep (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := submodMembership_23 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this
end Arithmetic.WittVan
end
end

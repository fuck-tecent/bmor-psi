import Conjectures.Goldbach.AlreadFieldsGeneral.GeneralPosition
import Conjectures.Goldbach.AlreadFieldsGeneral.TowerStepDistances

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M28530 -/
/- 在维特坐标中验证消失条件与加权次数界。 -/
section
namespace Arithmetic.E.MonicCond
/-- 用幂运算定义mBCore。 -/
def mBCore (b l : ℕ) : ℕ := 4 ^ ((l + b + 1) / 2) - 1
/-- 取boundedDegreeMvPoly_6为6。 -/
def boundedDegreeMvPoly_6 : ℕ := 6
/-- 取mvPolyBound为22。 -/
def mvPolyBound : ℕ := 22
/-- 由mvPolyBound构造isAdicCompleteIdeal_2。 -/
def isAdicCompleteIdeal_2 : ℕ := boundedDegreeMvPoly_6 + 1 + 2 * mvPolyBound
/-- 取submAux_50为isAdicCompleteIdeal_2 + 3。 -/
def submAux_50 : ℕ := isAdicCompleteIdeal_2 + 3
/-- 取inlAux_6为mBCore boundedDegreeMvPoly_6 l。 -/
def inlAux_6 (l : ℕ) : ℕ := mBCore boundedDegreeMvPoly_6 l
end Arithmetic.E.MonicCond
end

/- P.M98974 -/
/- 在维特坐标中验证消失条件与加权次数界。 -/
section
open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCond
open APF.PPM.WCP
/-- 要求所需的x存在。 -/
def ArithMonicCondCond_4 (n q c m l : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ T : ℕ, (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
    (q : ℝ≥0∞) * (∑ i : Fin n, WVD.eNNRealLeMetric (m := m) x (WVD.wittVector_10 p)
        (fun a => WVD.ProjH.wt (WVD.wittVector_8 p i) a < l * T)
      + ∑ i : Fin n, WVD.eNNRealLeMetric (m := m) x (WVD.wittVector_10 p)
          (fun a => (l + c) * T < WVD.ProjH.wt (WVD.wittVector_8 p i) a)
      + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, WVD.eNNRealLeMetric (m := m) x (WVD.wittVector_18 p)
          (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i,
              e i < WVD.ProjH.wt (WVD.wyA p i0) a))
    < WVD.eNNRealLeMetric (n := n) (m := m) x (WVD.wittVector_10 p) (fun _ => True)
/-- 要求ArithMonicCondCond_4。 -/
def ArithMonicCondCond_6 (n q b c' : ℕ) : Prop :=
  8 * q * n ≤ 2 ^ b → 8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) ≤ 2 ^ c' →
    ∀ l : ℕ, ArithMonicCondCond_4 n q (b + 1 + 2 * c') (mBCore b l) l
/-- 要求ArithMonicCondCond_6。 -/
def LiftCountCond : Prop := ∀ n q b c' : ℕ, ArithMonicCondCond_6 n q b c'
/-- 要求所需的P存在。 -/
def PrimeCharPCond_189 (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T →
      ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P,
        WVD.elim2 B' m (l * T) ((l + c) * T) T P
/-- 要求PrimeCharPCond_189。 -/
def ArithMonicCondCond_3 : Prop := ∀ n q c m l : ℕ, ArithMonicCondCond_4 n (q + 1) c m l → PrimeCharPCond_189 n q c m l
/-- 要求所需的P存在。 -/
def PrimeInfiniteCond_3 (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r T : ℕ), r < p →
    (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ sm14 p K m r l T s
/-- 要求PrimeInfiniteCond_3。 -/
def ArithMonicCondCond_2 : Prop := ∀ c m l : ℕ, PrimeCharPCond_189 2 3 c m l → PrimeInfiniteCond_3 (c + 2) m l
end Arithmetic.E.MonicCond
end
end

/- P.M40608 -/
/- 在维特坐标中验证消失条件与加权次数界。 -/
section
section
open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCond.WinWt
open Arithmetic.E.MonicCond
open WVD WVD.CountCore
/-- 用反证法证明LiftCountCond。 -/
theorem arithBoundedDegree : LiftCountCond := by
  intro n q b c' hb hc' l p hp T hT
  classical
  have h1 : l + b ≤ 2 * ((l + b + 1) / 2) := by omega
  have h2 : 2 * ((l + b + 1) / 2) ≤ l + b + 1 := by omega
  unfold mBCore at hT ⊢
  generalize (l + b + 1) / 2 = h at h1 h2 hT ⊢
  set m := 4 ^ h - 1 with hm
  have h4 : m + 1 = 4 ^ h := by have := Nat.one_le_pow h 4 (by norm_num); omega
  have h4Core : (4 : ℕ) ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
  have hT0Aux : 0 < T := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos hp _)) hT
  set z : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((1 : ℝ) / ((2 * T : ℕ) : ℝ)) with ratFunc_83
  have hz : z ^ (2 * T) = 2⁻¹ := by
    rw [ratFunc_83, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have : (1 : ℝ) / ((2 * T : ℕ) : ℝ) * ((2 * T : ℕ) : ℝ) = 1 := by
      rw [div_mul_cancel₀]; exact_mod_cast (by omega : 2 * T ≠ 0)
    rw [this, ENNReal.rpow_one]
  have hz0Aux : 0 < z := ENNReal.rpow_pos (by simp) (by simp)
  have hz1Aux : z < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num))
    (div_pos one_pos (by exact_mod_cast (by omega : 0 < 2 * T)))
  have hx0 : 0 < z ^ 2 := pos_iff_ne_zero.2 (pow_ne_zero 2 hz0Aux.ne')
  have hx1 : z ^ 2 < 1 := pow_lt_one₀ (by positivity) hz1Aux two_ne_zero
  have hxTAux : (z ^ 2) ^ T = 2⁻¹ := by rw [← pow_mul]; exact hz
  obtain ⟨hF0, hFtCore⟩ := valueNeZero_59 (n := n) (m := m) hp hx1
  set F := eNNRealLeMetric (n := n) (m := m) (z ^ 2) (wittVector_10 p) (fun _ => True) with hArgEq
  refine ⟨z ^ 2, hx0, hx1, ?_⟩
  have t1 : ∀ i : Fin n, 2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => a.wt (wittVector_8 p i) < l * T) ≤ 2 * F := by
    intro i
    have hl := addGeMul (l := l) hp hxTAux hT i
    apply equivEqZero l
    have hc : (2 : ℝ≥0∞) ^ (l + b) ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
      have : 2 ^ (l + b) ≤ m + 2 := by
        calc 2 ^ (l + b) ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) h1
          _ = m + 1 := by rw [h4, h4Core]
          _ ≤ m + 2 := by omega
      exact_mod_cast this
    calc 2 ^ l * (2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T))
        = 2 ^ (l + b) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T) := by
          rw [pow_add, mul_assoc]
      _ ≤ ((m + 2 : ℕ) : ℝ≥0∞) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T) := by gcongr
      _ ≤ 2 * 2 ^ l * F := hl
      _ = 2 ^ l * (2 * F) := by ring
  have t2 : ∀ i : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) ≤ 2 * F := by
    intro i
    have hu := mat88 (u := h + c') hp hz h4.le i
    apply equivEqZero h
    have hmono := sumLeSumOfSubsetOfNonnegLogNonnegLe (m := m) (z ^ 2) (wittVector_10 p)
      (A := fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))
      (B := fun a => 2 * (h + c') * T < a.wt (wittVector_8 p i)) (fun a ha => lt_of_le_of_lt (by
        calc 2 * (h + c') * T = 2 * h * T + 2 * c' * T := by ring
          _ ≤ (l + b + 1) * T + 2 * c' * T := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T := by ring) ha)
    calc 2 ^ h * (2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)))
        = 2 ^ (h + c') * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) := by rw [pow_add, mul_assoc]
      _ ≤ 2 ^ (h + c') * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => 2 * (h + c') * T < a.wt (wittVector_8 p i)) := by gcongr
      _ ≤ 2 * 2 ^ h * F := hu
      _ = 2 ^ h * (2 * F) := by ring
  have hcast : ((m + 1 : ℕ) : ℝ≥0∞) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
    have : (m + 1) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
      rw [h4, h4Core, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num)
        (le_of_le_of_eq (Nat.mul_le_mul_right n h2) (by ring))
    exact_mod_cast this
  have t3A : ∀ (e : Fin n → ℕ) (i0 : Fin n), 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))
      ≤ (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
    intro e i0
    set E := ∑ i, e i with hE
    have hu := wittVector_35 (u := h + c' + E) (l := l) hp hz h4.le i0
    have hmono := sumLeSumOfSubsetOfNonnegLogNonnegLe (m := m) (z ^ 2) (wittVector_18 p)
      (A := fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (wyA p i0))
      (B := fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (wyA p i0))
      (fun a ha => ⟨ha.1, lt_of_le_of_lt (by
        calc 2 * (h + c' + E) * T = 2 * h * T + (2 * c' * T + 2 * T * E) := by ring
          _ ≤ (l + b + 1) * T + (2 * c' * T + 2 * T * E) := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T + 2 * T * E := by ring) ha.2⟩)
    set S := eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (wyA p i0)) with hS
    have hE2Core : 2 ^ E * (2 ^ c' * S) ≤ 2 * 2 ^ ((b + 1) * n) * F := by
      apply equivEqZero (h + l * n)
      calc 2 ^ (h + l * n) * (2 ^ E * (2 ^ c' * S)) = 2 ^ (h + c' + E) * 2 ^ (l * n) * S := by ring
        _ ≤ 2 ^ (h + c' + E) * 2 ^ (l * n) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (wyA p i0)) := by
          gcongr
        _ ≤ 2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * F := hu
        _ ≤ 2 * 2 ^ h * (2 ^ (l * n) * 2 ^ ((b + 1) * n)) * F := by gcongr
        _ = 2 ^ (h + l * n) * (2 * 2 ^ ((b + 1) * n) * F) := by ring
    calc 2 ^ c' * S = (2⁻¹) ^ E * (2 ^ E * (2 ^ c' * S)) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_pow, one_mul]
      _ ≤ _ := by gcongr
  have s1 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => a.wt (wittVector_8 p i) < l * T)) ≤ F := by
    apply equivEqZero b
    calc 2 ^ b * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T)))
        = 4 * q * ∑ i : Fin n, 2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T) := by rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t1 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ b * F := by gcongr; exact_mod_cast hb
  have s2 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))) ≤ F := by
    apply equivEqZero c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))))
        = 4 * q * ∑ i : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t2 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ c' * F := by
          gcongr
          exact_mod_cast le_trans (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
            (Nat.le_mul_of_pos_right _ (by positivity))) hc'
  have s3A : 4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))) ≤ F := by
    apply equivEqZero c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2)
          (wittVector_18 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))))
        = 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2)
          (wittVector_18 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0)) := by
          simp_rw [← Finset.mul_sum]; rw [ENNReal.tsum_mul_left]; ring
      _ ≤ 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n,
          (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
          gcongr 4 * q * ?_
          exact ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i0 _ => t3A e i0
      _ = 4 * q * (n * (2 * 2 ^ ((b + 1) * n) * F) *
          ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun e => by ring
      _ = ((8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) : ℕ) : ℝ≥0∞) * F := by
          rw [sumEqPow_3]; push_cast; ring
      _ ≤ 2 ^ c' * F := by gcongr; exact_mod_cast hc'
  have key := add_le_add (add_le_add s1 s2) s3A
  have ltTransPolyEqLt : 3 * F < 4 * F := by
    rw [mul_comm 3, mul_comm 4]; exact ENNReal.mul_lt_mul_right hF0 hFtCore (by norm_num)
  by_contra hNeA
  push Not at hNeA
  have : 4 * F ≤ 3 * F := by
    calc 4 * F ≤ 4 * ((q : ℝ≥0∞) * (∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T)
        + ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0)))) := by
          gcongr
      _ = _ := by ring
      _ ≤ F + F + F := key
      _ = 3 * F := by ring
  exact absurd ltTransPolyEqLt (not_lt.2 this)
end Arithmetic.E.MonicCond.WinWt
end
end
section
open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCond.WinWt
open Arithmetic.E.MonicCond
open WVD WVD.EmbDomainInjectiveTsumSum in
/-- 逐步推得ArithMonicCondCond_3。 -/
theorem outPrime_3 : ArithMonicCondCond_3 := by
  classical
  intro n q c m l hm p _ T hT k _ _ B'
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := actEqY (A := ProjH n m) (C := Option (Fin q) × IsCMCond_2 p n m l c T)
    (k := k) (fun a => a.wt (wittVector_10 p)) (fun cc => subMemL p n m l c T cc.2) hx0 hx1
    (by rw [isCMCondEqSum]; simpa [eNNRealLeMetric] using hx)
    (fun cc a' => algebraMapLeMul p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => subMembershipBound_2 _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨starRingEndEqPadicAlgCl u, valueNeZero_61 hu0, supportedMembership_4 u, ?_, fun b i => polynomialCondArith (hsome b) i,
    fun b e i0 i => arithActionChart (B' b) e i0 i (insertGtMul (hsome b) i),
    fun b e i0 => polynomialCondArith_2 (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := supEqEqD (supportedMembership_4 u) hd
  have hupAux : ∀ i, a.wt (wittVector_8 p i) ≤ (l + c) * T := fun i => by
    have := polynomialCondArith hnone i (supId a) (by rwa [arEqEval, depEqQ])
    rwa [finsuppEq_24] at this
  rw [finsuppEq_24, depEqSum]
  calc ∑ i, a.wt (wittVector_8 p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => hupAux i
    _ = n * ((l + c) * T) := by simp
open APF.PPM.WCP in
/-- 由多项式不等式推出ArithMonicCondCond_2。 -/
theorem mulLeMulRightMatrix : ArithMonicCondCond_2 := by
  intro c m l hm p _ K _ _ _ r T hr hT
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K
      (XNeZeroWt.mat227 (WittVector p K))
  obtain ⟨Q, rfl⟩ := XNeZeroWt.elimInrIffLab hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hT0Aux : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), pMemSm.2 ⟨fun i => depIffSupp.2 fun a ha => ?_, ?_⟩⟩
  · have hupAux := hP.up 0 i
    rw [show XNeZeroWt.mat227 (WittVector p K) 0 = 1 from rfl, WVD.arEqEval, WVD.depEqQ] at hupAux
    have hinj : Function.Injective fun v : inrE (depA 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hupAux _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [XNeZeroWt.finsuppEq_14, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · intro v e he torsionPoints_2
    refine smIffSig.2 fun I a ha => ?_
    have h := XNeZeroWt.addLeSuccPos hP v (Nat.not_dvd_of_pos_of_lt he (torsionPoints_2.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg hT0Aux (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [XNeZeroWt.sum14, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _),
        div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith
end Arithmetic.E.MonicCond.WinWt
end
end
end

/- P.M18430 -/
/- 逐个消去维特坐标，控制导数理想与加权次数。 -/
section
namespace Arithmetic.WittVan
/-- 用幂运算定义factorialAux_119。 -/
def factorialAux_119 (s m l : ℕ) : ℕ := fac5 2 m (2 * (8 * (m + 1) ^ 2 * (l + s)))
/-- 由factorialAux_119构造factorialAux_7。 -/
def factorialAux_7 (l : ℕ) : ℕ := factorialAux_119 (E.MonicCond.isAdicCompleteIdeal_2 + 2) (E.MonicCond.inlAux_6 l) l
end Arithmetic.WittVan
open MvPolynomial
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 要求所需的P存在。 -/
def PrimeInfiniteCond (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p →
    ∃ P, P ≠ 0 ∧ P ∈ sm14 p K m r l (8 * (m + 1) ^ 2 : ℕ) s
/-- 要求IsDomIsUnit。 -/
def FactorialCond : Prop := ∀ s m l : ℕ, 0 < s → PrimeInfiniteCond s m l →
    modularCard.IsDomIsUnit (s + 1) l m (factorialAux_119 s m l)
end Arithmetic.WittVan
end
end

/- P.M00775 -/
/- 逐个消去维特坐标，控制导数理想与加权次数。 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 要求FactorialCond。 -/
def FactorialCondMonicCond_6 : Prop := MvPIsHom → FactorialCond
/-- 要求MvPMonic。 -/
def FactorialCondMonicCond_3 : Prop := FactorialCond → MvPMonic E.MonicCond.submAux_50 E.MonicCond.inlAux_6 factorialAux_7
end Arithmetic.WittVan
end
end

/- P.M58460 -/
/- 逐个消去维特坐标，控制导数理想与加权次数。 -/
section
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
section mvPolyAux_91
variable {σ K L : Type} [CommRing K] [CommRing L] [Algebra K L]
/-- 以求和定义mvPolyAux_91。 -/
private def mvPolyAux_91 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ a ∈ F.support, monomial a (ℓ (F.coeff a))
/-- 改写后证明系数恒等式。 -/
private theorem mvPolyEqCoeff_4 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) (b : σ →₀ ℕ) :
    (mvPolyAux_91 ℓ F).coeff b = ℓ (F.coeff b) := by
  classical
  simp only [mvPolyAux_91, coeff_sum, coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]
/-- 用外延性验证和式恒等式。 -/
private theorem mvPolyEq_126 (ℓ : L →ₗ[K] K) (F G : MvPolynomial σ L) :
    mvPolyAux_91 ℓ (F + G) = mvPolyAux_91 ℓ F + mvPolyAux_91 ℓ G := by
  ext b
  simp [mvPolyEqCoeff_4]
/-- 用外延性验证mvPolyAux_91恒等式。 -/
private theorem mvPolyEqMonomial_14 (ℓ : L →ₗ[K] K) (a : σ →₀ ℕ) (c : L) :
    mvPolyAux_91 ℓ (monomial a c) = monomial a (ℓ c) := by
  classical
  ext b
  rw [mvPolyEqCoeff_4, coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero ℓ
/-- 用外延性验证乘积恒等式。 -/
private theorem mvPolyEq_243 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ K) (G : MvPolynomial σ L) :
    mvPolyAux_91 ℓ (map (algebraMap K L) F * G) = F * mvPolyAux_91 ℓ G := by
  classical
  ext b
  rw [mvPolyEqCoeff_4, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, mvPolyEqCoeff_4, ← Algebra.smul_def, map_smul, smul_eq_mul]
end mvPolyAux_91
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K L : Type} [Field K] [Field L]
  [Algebra K L]
omit [Fact p.Prime] in
/-- 改写后证明grpOver恒等式。 -/
private theorem grpOverEq_5 (R : Type) [Field R] (c : R) : grpOver p dep R (C c) = C c := by
  rw [grpOver, aeval_C, algebraMap_eq]
omit [Fact p.Prime] in
/-- 化简后证明系数恒等式。 -/
private theorem algebraMapEqAevalEq (l : ι) :
    map (algebraMap K L) ((aevalId p dep K l).coeff 0) = (aevalId p dep L l).coeff 0 := by
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _
omit [Fact p.Prime] in
/-- 用归纳法证明map恒等式。 -/
private theorem algebraMapEqGrpOver (g : MvPolynomial ι K) :
    map (algebraMap K L) (grpOver p dep K g) = grpOver p dep L (map (algebraMap K L) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [grpOver, algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X g l ih =>
    rw [map_mul, map_mul, ih, map_mul, map_X, map_mul]
    simp only [grpOver, aeval_X, map_pow, algebraMapEqAevalEq]
omit [Fact p.Prime] in
/-- 用归纳法证明mvPolyAux_91恒等式。 -/
private theorem mvPolyEqGrpOver_2 (ℓ : L →ₗ[K] K) (h : MvPolynomial ι L) :
    mvPolyAux_91 ℓ (grpOver p dep L h) = grpOver p dep K (mvPolyAux_91 ℓ h) := by
  induction h using MvPolynomial.induction_on' with
  | monomial a c =>
    have e : ∀ (R : Type) [CommRing R] (c : R), (monomial a c : MvPolynomial ι R) =
        C c * monomial a 1 :=
      fun R _ c => by rw [C_mul_monomial, mul_one]
    rw [mvPolyEqMonomial_14, e L c, e K (ℓ c), map_mul, map_mul, grpOverEq_5, grpOverEq_5]
    have h1 : (monomial a 1 : MvPolynomial ι L) = map (algebraMap K L) (monomial a 1) := by
      rw [map_monomial, (algebraMap K L).map_one]
    rw [h1, ← algebraMapEqGrpOver, mul_comm, mvPolyEq_243, ← monomial_zero', mvPolyEqMonomial_14,
        monomial_zero', mul_comm]
  | add f g hf hg => rw [map_add, mvPolyEq_126, hf, hg, mvPolyEq_126, map_add]
/-- 用归纳法证明属于idealDep。 -/
private theorem mvPolyMemIdealDep (ℓ : L →ₗ[K] K) {c : ℝ} {Q : psIdl K dep} {x : psIdl L dep}
    (hx : x ∈ idealDep p c (map (algebraMap K L) Q)) : mvPolyAux_91 ℓ x ∈ idealDep p c Q := by
  suffices h : ∀ G : psIdl L dep, mvPolyAux_91 ℓ (G * x) ∈ idealDep p c Q by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, hI, rfl⟩ := hy
    intro G
    rw [mvP45, mul_comm, mvPolyEq_243]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨I, hI, rfl⟩)
  | zero =>
    intro G
    rw [mul_zero, show mvPolyAux_91 ℓ (0 : psIdl L dep) = 0 by ext b; simp [mvPolyEqCoeff_4]]
    exact zero_mem _
  | add y z _ _ hy hz => intro G; rw [mul_add, mvPolyEq_126]; exact add_mem (hy G) (hz G)
  | smul a y _ ih => intro G; rw [smul_eq_mul, ← mul_assoc]; exact ih _
/-- 用反证法证明FacMonic2。 -/
theorem algebraicClosureCharP : FacMonic2 := by
  intro hc p _ K _ _ r m N Q γ hN hb hQ hγ hExpLeN
  let L := AlgebraicClosure K
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hQ' : map (algebraMap K L) Q ≠ 0 := by
    rw [Ne, ← map_zero (map (algebraMap K L) : MvPolynomial _ K →+* _)]
    exact (map_injective _ (algebraMap K L).injective).ne hQ
  have hγ' : map (algebraMap K L) Q ∈ smDep2 p _ L 1 γ := by
    rw [smDep2, mem_restrictSupport_iff, support_map_of_injective _ (algebraMap K L).injective]
    exact (mem_restrictSupport_iff K).1 hγ
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hc p L r m N _ γ hN hb hQ' hγ' hExpLeN
  obtain ⟨a, ha⟩ := ne_zero_iff.1 h0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K L, ℓ (h.coeff a) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ha ((Module.forall_dual_apply_eq_zero_iff K _).1 hn)
  refine ⟨mvPolyAux_91 ℓ h, δ, fun e => hℓ ?_, fun d hd => hh fun e => hd ?_, hδ, ?_⟩
  · rw [← mvPolyEqCoeff_4, e]
    rfl
  · rw [mvPolyEqCoeff_4, e, map_zero]
  · rw [← mvPolyEqGrpOver_2]
    exact mvPolyMemIdealDep ℓ hmem
end Arithmetic.WittVan
end
end
section
open MvPolynomial Finsupp APF.PPM.WCP
noncomputable section
namespace Arithmetic.WittVan
/-- 由多项式不等式推出该结论。 -/
theorem submDistinctSupportNonempty : FactorialCondMonicCond_6 := by
  intro hE s m l hs hC p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hC p K r hr
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := submDistinct hP hP0
  have hExpLeN : γ ≤ ((2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := depIffSupp.1 (submLeAdd h1) a ha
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
  have := submMembership_23 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this
end Arithmetic.WittVan
end
end
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
/-- 由多项式不等式推出该结论。 -/
theorem monicCondInl : FactorialCondMonicCond_3 := by
  intro hc l
  have hpc : E.MonicCond.PrimeInfiniteCond_3 (E.MonicCond.isAdicCompleteIdeal_2 + 2) (E.MonicCond.inlAux_6 l) l :=
    E.MonicCond.WinWt.mulLeMulRightMatrix _ _ _ (E.MonicCond.WinWt.outPrime_3 2 3 _ _ _ (E.MonicCond.WinWt.arithBoundedDegree 2 4 E.MonicCond.boundedDegreeMvPoly_6 E.MonicCond.mvPolyBound
      (by norm_num [E.MonicCond.boundedDegreeMvPoly_6]) (by norm_num [E.MonicCond.boundedDegreeMvPoly_6, E.MonicCond.mvPolyBound]) l))
  refine hc (E.MonicCond.isAdicCompleteIdeal_2 + 2) (E.MonicCond.inlAux_6 l) l (Nat.succ_pos _) fun p _ K _ _ _ r hr => ?_
  exact hpc p K r _ hr (by nlinarith)
end Arithmetic.WittVan
end
end
end

/- P.M81542 -/
/- 逐个消去维特坐标，控制导数理想与加权次数。 -/
section
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP APF.PPM.WCP.DepVec
/-- 由mapAlgHom构造subalgebraAux_131。 -/
private abbrev subalgebraAux_131 (K : Type) [Field K] {r n : ℕ} (S : Set (inrE (depA r n))) :
    Subalgebra K (psIdl (psIdl K (depA r n)) (depA r n)) :=
  (MvPolynomial.mapAlgHom (σ := inrE (depA r n)) (supported K S).val).range
/-- 整理多项式得属于subalgebraAux_131。 -/
private theorem subalgebraMembership_14 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {r n : ℕ}
    {S : Set (inrE (depA r n))}
    (hS : ElimInrH S) {u : inrE (depA r n)} (hu : u ∈ S) :
    isRelBind p (depA r n) K (X u) ∈ subalgebraAux_131 K S := by
  have hC : ∀ t ∈ S, C (X t) ∈ subalgebraAux_131 K S := fun t ht =>
    ⟨C ⟨X t, mvPSupported2 ht⟩, by simp⟩
  have hX : ∀ t, (X t : psIdl (psIdl K (depA r n)) (depA r n)) ∈ subalgebraAux_131 K S :=
      fun t => ⟨X t, by simp⟩
  have hc : dep6 p K u ∈ subalgebraAux_131 K S :=
    depMemA u (subalgebraAux_131 K S).toSubring
      (fun t ht => hC t (hS u hu t ht.1 ht.2.le)) fun t _ => hX t
  have h : isRelBind p (depA r n) K (X u) = dep6 p K u + C (X u) + X u := by rw [dep6]; ring
  rw [h]
  exact add_mem (add_mem hc (hC u hu)) (hX u)
/-- 改写后证明PrSupported。 -/
theorem supportedSubalgebra : PrSupported := by
  intro p _ K _ r n S hS I F hF
  have hle : supported K S ≤ (subalgebraAux_131 K S).comap (isRelBind p (depA r n) K) :=
    Algebra.adjoin_le (by rintro _ ⟨u, hu, rfl⟩; exact subalgebraMembership_14 p K hS hu)
  obtain ⟨G, hG⟩ := hle hF
  have hG' : MvPolynomial.mapAlgHom (supported K S).val G = isRelBind p (depA r n) K F := hG
  change ((isRelBind p (depA r n) K) F).coeff I ∈ supported K S
  rw [← hG']
  simp [MvPolynomial.mapAlgHom]
end Arithmetic.WittVan
end
end
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 用归纳法证明系数恒等式。 -/
private theorem killComplEqCoeff {R σ τ : Type} [CommRing R] {f : σ → τ} (hf : Function.Injective f)
    (β : σ →₀ ℕ) (G : MvPolynomial τ R) : (killCompl hf G).coeff β = G.coeff (β.mapDomain f) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [← mapDomain_comapDomain f hf s hs, killCompl_monomial_mapDomain, coeff_monomial,
          coeff_monomial]
      simp only [(mapDomain_injective hf).eq_iff]
    · have hNeA : s ≠ β.mapDomain f := by
        rintro rfl
        refine hs fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
        exact ⟨y, rfl⟩
      rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, coeff_monomial]
      simp [hNeA]
  | add G H hG hH => simp [hG, hH]
/-- 改写后证明weight恒等式。 -/
private theorem finsupp6 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (β : σ →₀ ℕ) :
    weight w (β.mapDomain g) = weight (w ∘ g) β := by
  rw [weight_apply, weight_apply, sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl
/-- 改写后证明幂恒等式。 -/
private theorem finsuppEqSum5 (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (a : ProjH dep) :
    weight (fun v : inrE dep => p ^ v.1.2) a = ∑ l, domDeg p a l := by
  simp only [domDeg, weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
/-- 改写后证明幂恒等式。 -/
private theorem weightEq_2 (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    {a b c : ProjH dep}
    (h : domDeg p b = domDeg p a + domDeg p c) :
    weight (fun v : inrE dep => p ^ v.1.2) b =
      weight (fun v : inrE dep => p ^ v.1.2) a + weight (fun v : inrE dep => p ^ v.1.2) c := by
  rw [finsuppEqSum5, finsuppEqSum5, finsuppEqSum5, h, ← Finset.sum_add_distrib]
  rfl
/-- 化简后证明幂的上界。 -/
private theorem powBoundAux_803 (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : ProjH dep}
    {u : inrE dep}
    (hu : a u ≠ 0) : p ^ u.1.2 ≤ domDeg p a u.1.1 := by
  have h := le_weight_of_ne_zero' (fun v : inrE dep => if v.1.1 = u.1.1 then p ^ v.1.2 else 0) hu
  simpa [domDeg] using h
/-- 化简后证明domDeg恒等式。 -/
private theorem finsuppEqSingle (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (v : inrE dep) (l : ι) :
    domDeg p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  simp [domDeg, weight_single]
/-- 改写后证明domDeg恒等式。 -/
private theorem finsuppEqAdd_11 {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type}
    [Field K]
    {I a : ProjH dep} {v : inrE dep} (ha : a ∈ (D p K I (X v)).support) :
    domDeg p (Finsupp.single v 1) = domDeg p a + domDeg p I := by
  obtain ⟨b, hb, e⟩ := add12 ha
  rw [support_X, Finset.mem_singleton] at hb
  rwa [hb] at e
/-- 由killCompl构造depMvPoly_3。 -/
private def depMvPoly_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (inrE dep)) :
    psIdl K dep →ₐ[K] MvPolynomial {v // v ∉ S} (psIdl K dep) :=
  ((killCompl (R := psIdl K dep) Subtype.val_injective).restrictScalars K).comp (isRelBind p dep K)
/-- 验证系数恒等式。 -/
private theorem coeffEqMapDomain {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (inrE dep)) (Q : psIdl K dep) (β : {v // v ∉ S} →₀ ℕ) :
    (depMvPoly_3 p K S Q).coeff β = D p K (β.mapDomain Subtype.val) Q :=
  killComplEqCoeff _ _ _
/-- 用反证法证明PrMvP13。 -/
theorem coeffCMapDomainZero : PrMvP13 := by
  intro p _ K _ r n S hS
  classical
  refine ⟨depMvPoly_3 p K S, ⟨fun v hvAux => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩,
      coeffEqMapDomain S⟩
  · have hvSCore : v ∈ S := by
      by_contra h
      exact hvAux ⟨⟨v, h⟩, rfl⟩
    ext β : 1
    rw [coeffEqMapDomain, coeff_C]
    split_ifs with h0
    · subst h0
      rw [mapDomain_zero, depEqOne]
      rfl
    · by_contra hNeA
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hNeA
      obtain ⟨u, hu⟩ : ∃ u, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Finsupp.ext fun u => (h u).symm)
      have e := congrFun (finsuppEqAdd_11 (MvPolynomial.mem_support_iff.2 ha)) u.1.1.1
      have h1 := powBoundAux_803 p (a := β.mapDomain Subtype.val) (u := u.1)
        (by rwa [mapDomain_apply_of_injective Subtype.val_injective])
      rw [finsuppEqSingle, Pi.add_apply] at e
      have hp := (Fact.out : p.Prime).one_lt
      split_ifs at e with ht
      · have hlt : v.1.2 < u.1.1.2 := by
          by_contra hle
          exact u.2 (hS v hvSCore u.1 ht.symm (not_lt.1 hle))
        have := Nat.pow_lt_pow_right hp hlt
        omega
      · have : 0 < p ^ u.1.1.2 := Nat.pow_pos (by omega)
        omega
  · simp only [Function.Embedding.coe_subtype] at hβ ⊢
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeffEqMapDomain] at hβ
    rw [← finsupp6]
    by_cases hb : β = Finsupp.single v 1
    · subst hb
      rw [mapDomain_single, (finsupp18 (p := p) (K := K) v.1 v.1).1 rfl, coeff_X] at hβ
      simp at hβ
    · have hX : (X v : MvPolynomial {v // v ∉ S} (psIdl K (depA r n))).coeff β = 0 := by
        rw [coeff_X]
        simp [Ne.symm hb]
      rw [hX, sub_zero] at hβ
      have hI : β.mapDomain Subtype.val ≠ Finsupp.single v.1 1 := by
        rw [← mapDomain_single]
        exact fun h => hb (mapDomain_injective Subtype.val_injective h)
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hβ
      have e := weightEq_2 p (finsuppEqAdd_11 (MvPolynomial.mem_support_iff.2 ha))
      rw [weight_single, smul_eq_mul, one_mul] at e
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [← constantCoeff_eq, constEqCoeff, coeff_X] at ha
        simp [Ne.symm hI] at ha
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 ha0
      have h1 := le_weight_of_ne_zero' (fun v : inrE (depA r n) => p ^ v.1.2)
          (Finsupp.mem_support_iff.1 hu)
      have : 0 < p ^ u.1.2 := Nat.pow_pos (Fact.out : p.Prime).pos
      beta_reduce at h1 e ⊢
      omega
  · simp only [Function.Embedding.coe_subtype]
    rw [coeffEqMapDomain] at ha
    obtain ⟨b, hb, e⟩ := add12 ha
    rw [← finsupp6, ← weightEq_2 p e]
    exact hQ b hb
end Arithmetic.WittVan
end
end
end

/- P.M71548 -/
/- 逐个消去维特坐标，控制导数理想与加权次数。 -/
section
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
end Arithmetic.WittVan
end
end
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} {q : Ideal (psIdl K (depA r n))}
/-- 改写后证明Ar40。 -/
private theorem mapAddAddMem {θ : ℝ} {A B : psIdl K (depA r n)} (hA : Ar40 p q θ A)
    (hB : Ar40 p q θ B) :
    Ar40 p q θ (A + B) := fun I hI => by
  rw [map_add]
  exact q.add_mem (hA I hI) (hB I hI)
/-- 分情形证明Ar40。 -/
private theorem idealSumMem {s t : ℝ} {A B : psIdl K (depA r n)} (hA : Ar40 p q s A)
    (hB : Ar40 p q t B) :
    Ar40 p q (s + t) (A * B) := by
  classical
  intro I hI
  rw [mulEqHasAntidiagonal]
  refine Ideal.sum_mem _ fun x hx => ?_
  have hdegAux : idlEqP p 1 x.1 + idlEqP p 1 x.2 = idlEqP p 1 I := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, mLeAdd]
  by_cases h₁ : idlEqP p 1 x.1 ≤ s
  · exact Ideal.mul_mem_right _ _ (hA _ h₁)
  · exact Ideal.mul_mem_left _ _ (hB _ (by linarith))
/-- 用归纳法证明PrIdeal。 -/
theorem baseExistsEqAddOfLe : PrIdeal := by
  intro p _ K _ r n q Q R c δ ρ hρ hq hR
  have base : ∀ A ∈ idealDep p c Q, Ar40 p q δ A := fun A hA I hI =>
    hq (FinsuppWt.idealBd (by linarith) Q (FinsuppWt.idealDepMem hA I))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  induction k generalizing R with
  | zero => simpa using base R (by simpa using hR)
  | succ k ih =>
    rw [pow_succ] at hR
    have h : Ar40 p q ((k + 1 : ℕ) * δ + δ) R :=
      Submodule.mul_induction_on hR (fun a ha b hb =>
          idealSumMem (ih a (Nat.succ_pos k) ha) (base b hb))
        fun x y hx hy => mapAddAddMem hx hy
    convert h using 2
    push_cast
    ring
end Arithmetic.WittVan
end
end
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
variable {σ A : Type} [CommRing A]
/-- 分情形证明系数恒等式。 -/
private theorem coeffEqWeightedHomogeneous (w : σ → ℝ) (F G : MvPolynomial σ A) (m n : ℝ)
    (hF : ∀ x ∈ F.support, m ≤ weight w x) (hG : ∀ y ∈ G.support, n ≤ weight w y) (c : σ →₀ ℕ)
    (hc : weight w c = m + n) :
    (F * G).coeff c = (weightedHomogeneousComponent w m F * weightedHomogeneousComponent w n
        G).coeff c := by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun idealQuotient hxy => ?_
  have hsum : weight w idealQuotient.1 + weight w idealQuotient.2 = m + n := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hxy, hc]
  rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
  by_cases hx : F.coeff idealQuotient.1 = 0
  · simp [hx]
  by_cases hy : G.coeff idealQuotient.2 = 0
  · simp [hy]
  have h1 := hF _ (MvPolynomial.mem_support_iff.mpr hx)
  have h2 := hG _ (MvPolynomial.mem_support_iff.mpr hy)
  simp [show weight w idealQuotient.1 = m by linarith, show weight w idealQuotient.2 = n by linarith]
/-- 改写后证明所需的c存在。 -/
private theorem weightBound [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A) (a : σ →₀ ℕ)
    (ha : a ∈ F.support) (b : σ →₀ ℕ) (hb : b ∈ G.support) :
    ∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b := by
  classical
  obtain ⟨a₀, ha₀, hminAux⟩ := F.support.exists_min_image (weight w) ⟨a, ha⟩
  obtain ⟨b₀, hb₀, hSupportExistsMinImage⟩ := G.support.exists_min_image (weight w) ⟨b, hb⟩
  set F₀ := weightedHomogeneousComponent w (weight w a₀) F
  set G₀ := weightedHomogeneousComponent w (weight w b₀) G
  have hF₀ : F₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff a₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp ha₀ this
  have hG₀ : G₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff b₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp hb₀ this
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr
      (mt MvPolynomial.support_eq_empty.mp (mul_ne_zero hF₀ hG₀))
  have hwc : weight w c = weight w a₀ + weight w b₀ :=
    ((weightedHomogeneousComponent_isWeightedHomogeneous _ F).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous _ G)) (MvPolynomial.mem_support_iff.mp hc)
  refine ⟨c, ?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, coeffEqWeightedHomogeneous w F G _ _ hminAux hSupportExistsMinImage c hwc]
    exact MvPolynomial.mem_support_iff.mp hc
  · rw [hwc]
    exact add_le_add (hminAux a ha) (hSupportExistsMinImage b hb)
/-- 化简后证明weight恒等式。 -/
private theorem finsuppEq_38 (w : σ → ℝ) (c : σ →₀ ℕ) : weight (-w) c = -weight w c := by
  simp [weight_apply, Finsupp.sum]
/-- 由线性关系推出IsDomMvP。 -/
theorem weightBoundFinsuppEq : IsDomMvP := by
  intro σ A _ _ w F G a ha b hb
  refine ⟨weightBound w F G a ha b hb, ?_⟩
  obtain ⟨c, hc, hle⟩ := weightBound (-w) F G a ha b hb
  refine ⟨c, hc, ?_⟩
  simp only [finsuppEq_38] at hle
  linarith
end Arithmetic.WittVan
end
end
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}
variable (p K) in
/-- 由MvPolynomial.map构造mvPolyElimInr_9。 -/
private def mvPolyElimInr_9 (q : Ideal (psIdl K (depA r n))) :
    psIdl K (depA r n) →+* MvPolynomial (inrE (depA r n)) (psIdl K (depA r n) ⧸ q) :=
  (MvPolynomial.map (Ideal.Quotient.mk q)).comp (isRelBind p (depA r n) K).toRingHom
/-- 改写后证明属于mvPolyElimInr_9。 -/
private theorem supportIff_8 (q : Ideal (psIdl K (depA r n))) (F : psIdl K (depA r n))
    (I : ProjH (depA r n)) :
    I ∈ (mvPolyElimInr_9 p K q F).support ↔ D p K I F ∉ q := by
  rw [MvPolynomial.mem_support_iff, Ne, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl
variable (p K) in
/-- 要求所需的I存在。 -/
private def SupportCond_2 (q : Ideal (psIdl K (depA r n))) (F : psIdl K (depA r n)) : Prop :=
  ∃ I ∈ (mvPolyElimInr_9 p K q F).support, ∃ a ∈ F.support, idlEqP p 1 I ≤ idlEqP p 1 a / p
/-- 用反证法证明Ar96。 -/
theorem outPrime_5 : Ar96 := by
  intro ext p _ K _ r n q R θ hq hR hdegAux hind
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set w : inrE (depA r n) → ℝ := fun v => (1 : Fin r → ℝ) v.1.1 * natBd p v
  have hw : ∀ a : ProjH (depA r n), idlEqP p 1 a = weight w a := fun _ => rfl
  by_contra hcon
  push Not at hcon
  have key : ∀ x : psIdl K (depA r n), x ≠ 0 → x ∣ R → SupportCond_2 p K q x := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x (fun h => absurd rfl h) ?_ ?_
    · intro x hx _ _
      obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
      have hValueNonneg_47 : C c ∉ q := fun h => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h (hc.map C))
      refine ⟨0, (supportIff_8 q _ 0).2 ?_, 0, ?_, by simp [idlEqP]⟩
      · have hcop : isRelBind p (depA r n) K (C c) = C (C c) := by
          rw [← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, algebraMap_eq]
        change (isRelBind p (depA r n) K (C c)).coeff 0 ∉ q
        rwa [hcop, coeff_zero_C]
      · rw [MvPolynomial.mem_support_iff, coeff_zero_C]
        exact hc.ne_zero
    · intro a f ha hf ih hfaCore hdivAux
      obtain ⟨I₂, hI₂, a₂, ha₂, hle₂⟩ := ih ha ((dvd_mul_left a f).trans hdivAux)
      obtain ⟨a₁, ha₁, hUnivGtGood⟩ := hcon f hf.irreducible ((dvd_mul_right f a).trans hdivAux)
      unfold Ar40 at hUnivGtGood
      push Not at hUnivGtGood
      obtain ⟨I₁, hle₁, hI₁⟩ := hUnivGtGood
      rw [← supportIff_8] at hI₁
      obtain ⟨c, hc, hcle⟩ := (ext _ _ w _ _ I₁ hI₁ I₂ hI₂).1
      obtain ⟨c', hc', hAlgebraMapEqBy_8⟩ := (ext _ _ w _ _ a₁ ha₁ a₂ ha₂).2
      refine ⟨c, by rwa [map_mul], c', hc', ?_⟩
      rw [hw, hw] at hle₁ hle₂ ⊢
      have h : (weight w a₁ + weight w a₂) / (p : ℝ) ≤ weight w c' / p := by gcongr
      rw [add_div] at h
      linarith
  obtain ⟨I, hI, a, ha, hle⟩ := key R hR dvd_rfl
  have hda : idlEqP p 1 a ≤ p * θ := ((mem_restrictSupport_iff K).1 hdegAux) ha
  have hθ : idlEqP p 1 I ≤ θ := by
    calc idlEqP p 1 I ≤ idlEqP p 1 a / p := hle
      _ ≤ p * θ / p := by gcongr
      _ = θ := by field_simp
  exact (supportIff_8 q R I).1 hI (hind I hθ)
end Arithmetic.WittVan
end
end
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 用外延性验证所需的G存在。 -/
private theorem powEqF {p : ℕ} [Fact p.Prime] {σ K : Type} [Field K] [CharP K p]
    [PerfectRing K p]
    (F : MvPolynomial σ K) (h : ∀ a ∈ F.support, ∀ v, p ∣ a v) : ∃ G : MvPolynomial σ K,
        G ^ p = F := by
  classical
  refine ⟨∑ a ∈ F.support, monomial (a.mapRange (· / p) (Nat.zero_div p))
      ((frobeniusEquiv K p).symm (F.coeff a)),
    ?_⟩
  rw [sum_pow_char]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : p • a.mapRange (· / p) (Nat.zero_div p) = a := by
    ext v
    simp [Nat.mul_div_cancel' (h a ha v)]
  rw [monomial_pow, ha', ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]
/-- 用反证法证明PrIsCl4。 -/
theorem pushNotAux_2 : PrIsCl4 := by
  intro p _ K _ _ _ r n F hF
  by_contra h
  push Not at h
  have hD : ∀ v : inrE (depA r n), D p K (single v 1) F = 0 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have h0 : 0 < depA r n l := by dsimp only at hj; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    have hz : D p K (single (⟨(l, 0), h0⟩ : inrE (depA r n)) 1) F = 0 := h _ rfl
    rw [← FinsuppWt.finsupp34 l h0 j hj, hk, pow_succ, Module.End.mul_apply]
    erw [hz, map_zero]
  have hdvd : ∀ a ∈ F.support, ∀ v, p ∣ a v := fun a ha v =>
    FinsuppWt.pDvd (pderivEqZero5 (p := p) (fun u _ => hD u) v rfl) ha
  obtain ⟨G, rfl⟩ := powEqF F hdvd
  exact not_irreducible_pow (Fact.out : p.Prime).one_lt.ne' hF
end Arithmetic.WittVan
end
end
end

/- P.M77111 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.PerfectRingCoprimeTwoLeft
open RMA APF.ResGeo
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
/-- 改写后证明triA恒等式。 -/
theorem triEqEvalEq (x y z : M.F) : triA p x y z = evalE7 p (onePt2 K) ![x, y, z] OnePoint.infty := by
  classical
  have nodes : Finset.univ.image (onePt2 K) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [Fin.univ_succ, onePt2]
  rw [triA, evalE7, nodes]
  refine rangeOnePtEq p _ _ _ _ fun v hvAux => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (nodes ▸ hvAux)
  rw [injectiveOnePoint.extend_apply]
  fin_cases i <;> simp [onePt2]
/-- 改写后证明RMA.radius恒等式。 -/
theorem evalEqEqTri (hM : M.mass = 1) (x y z : M.F) (s : OnePoint K) :
    RMA.radius (evalE7 p (onePt2 K) ![x, y, z] s) = RMA.radius (triA p x y z) := by
  rw [triEqEvalEq, evalEqEq_10 hM p injectiveOnePoint _ s]
/-- 逐点验证triA恒等式。 -/
theorem triEq_2 (W : GsGeo K) (g : APF.Ultralimits.sgEquiv) (x y z : W.M.F) : g • triA p x y z = triA p (g • x) (g • y) (g • z) := by
  rw [triEqEvalEq, triEqEvalEq, evalEqEq_7 p W g injectiveOnePoint]
  congr 1
  funext v
  fin_cases v <;> rfl
/-- 化简后证明triA为零。 -/
theorem triEqZero : triA p (0 : M.F) 0 0 = 0 := by
  simp only [triA, ite_self, valEqZero45]
set_option maxHeartbeats 1200000 in
/-- 改写后证明triA恒等式。 -/
theorem triEq_4 {n n' x y z : M.F} (hn : L2F.IsOpp n n') (hx : L2F.stepCan n n' x) (hy : L2F.stepCan n n' y)
    (hz : L2F.stepCan n n' z) (a b c : ℝ≥0) :
    triA p ((APF.RMA.box (x) (a • n))) ((APF.RMA.box (y) (b • n))) ((APF.RMA.box (z) (c • n))) = (APF.RMA.box (triA p x y z) ((a + b + c) • n)) := by
  classical
  have one : ((1 : K) : OnePoint K) ≠ (0 : K) := by simp
  have keep := sum6 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty hn
    (fun v _ => by split_ifs; exacts [hx, hy, hz]) fun v => if v = (0 : K) then a else if v = (1 : K) then b else c
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)] at keep
  simp only [one, OnePoint.infty_ne_coe, ite_true, ite_false, ← add_assoc] at keep
  rw [triA, triA]
  refine Eq.trans (rangeOnePtEq p _ _ _ _ fun v _ => ?_) keep
  split_ifs <;> rfl
/-- 改写后证明triA恒等式。 -/
theorem triEq_6 {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : L2F.IsOpp x₁ y₁) (o₂ : L2F.IsOpp x₂ y₂) (curAux : L2F.IsOpp x₃ y₃)
    (keepAux : L2F.stepCan x₂ y₂ x₁) (keepAux_2 : L2F.stepCan x₃ y₃ x₁) (keepAux_3 : L2F.stepCan x₃ y₃ x₂) :
    triA p ((APF.RMA.box (x₁) (x₃))) ((APF.RMA.box (x₂) (x₃))) ((APF.RMA.box (x₁) (x₂))) = (APF.RMA.box ((APF.RMA.box ((2 : ℝ≥0) • x₁) ((2 : ℝ≥0) • x₂))) ((2 : ℝ≥0) • x₃)) := by
  have zero : ∀ {n n' : M.F}, L2F.IsOpp n n' → L2F.stepCan n n' 0 := fun h => h.iffStepComm.2 (evalIff_2 _ _)
  have e₁ := triEq_4 p o₁ (zero o₁) (zero o₁) (zero o₁) 1 0 1
  have e₂ := triEq_4 p o₂ keepAux (zero o₂) keepAux 0 1 1
  have e₃ := triEq_4 p curAux keepAux_2 keepAux_3 (curAux.stepA keepAux_2 keepAux_3) 1 1 0
  simp only [one_smul, RMA.valEqZero3, boxEqTop, xIdL, triEqZero, add_zero, zero_add, one_add_one_eq_two]
    at e₁ e₂ e₃
  rw [e₃, e₂, e₁]
/-- 整理多项式得幂恒等式。 -/
theorem triEqPow {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : L2F.IsOpp x₁ y₁) (o₂ : L2F.IsOpp x₂ y₂) (curAux : L2F.IsOpp x₃ y₃)
    (keepAux : L2F.stepCan x₂ y₂ x₁) (keepAux_2 : L2F.stepCan x₃ y₃ x₁) (keepAux_3 : L2F.stepCan x₃ y₃ x₂)
    (i₁₂ : RMA.cPair x₁ x₂ = 0) (hMatrixEqZero_8 : RMA.cPair x₃ x₁ = 0) (hMatrixEqZero_9 : RMA.cPair x₃ x₂ = 0) :
    RMA.radius (triA p ((APF.RMA.box (x₁) (x₃))) ((APF.RMA.box (x₂) (x₃))) ((APF.RMA.box (x₁) (x₂)))) ^ 2 =
      4 * (RMA.radius x₁ ^ 2 + RMA.radius x₂ ^ 2 + RMA.radius x₃ ^ 2) := by
  rw [triEq_6 p o₁ o₂ curAux keepAux keepAux_2 keepAux_3, ← boxE, ← boxE, val3, mul_pow, powEqMat, powEqMat,
    RMA.matE _ x₃, curAux.matE15 keepAux_2 keepAux_3, i₁₂, hMatrixEqZero_8, hMatrixEqZero_9]
  push_cast
  ring
end APF.Ultralimits.PerfectRingCoprimeTwoLeft
end
end

/- P.M71135 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.PerfectRingCoprimeTwoLeft
open RMA APF.ResGeo
variable {K : Type} [Field K] (W : GsGeo K) (l : ℝ≥0) {q : ℕ} [NeZero q]
/-- 由定义得lab恒等式。 -/
theorem oneInfty4 {Γ : Type} (Z : MSS → Γ) : lab W l Z = l • entF W Z := rfl
omit [Field K] in
/-- 由h.comp推出LocU。 -/
theorem addMonoidHomMkGt {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {E : MSS → Γ} (h : LocU E)
    (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b) (gEqInl : Function.Surjective f) : LocU fun ω => f (E ω) :=
  h.comp (cardEqSubtype (AddMonoidHom.mk' f add) gEqInl)
section IsCMCond
variable {U V : MSS → ZMod q}
/-- 改写后证明幂恒等式。 -/
theorem labEqLog (h : LocU U) : RMA.radius (lab W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [labEqPow W l h.1, h.H, ZMod.card]
omit [Field K] in
/-- 由a.1推出LocU。 -/
theorem addGt2 (h : LocU (pairV U V)) : LocU (U + V) :=
  addMonoidHomMkGt h (fun a => a.1 + a.2) (fun _ _ => add_add_add_comm _ _ _ _) fun c => ⟨(c, 0), add_zero c⟩
/-- 改写后证明APF.RMA.box恒等式。 -/
theorem labEq_10 (h : LocU (pairV U V)) : (APF.RMA.box (lab W l U) (lab W l V)) = lab W l (pairV U V) := by
  rw [oneInfty4, oneInfty4, oneInfty4, (entropyindep (indepIff.1 h).2.2).1, boxE]
/-- 用外延性验证和式恒等式。 -/
theorem labEq_12 (ho : Odd q) (h : LocU (pairV U V)) :
    (APF.RMA.box (lab W l (U - V)) (lab W l (U + V))) = (APF.RMA.box (lab W l U) (lab W l V)) := by
  have two : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).2 (Nat.coprime_two_left.2 ho)
  let f : ZMod q × ZMod q → ZMod q × ZMod q := fun a => (a.1 - a.2, a.1 + a.2)
  have inj : Function.Injective f := fun a b e => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    exact Prod.ext (two.mul_left_cancel (by linear_combination h₁ + h₂))
      (two.mul_left_cancel (by linear_combination h₂ - h₁))
  have valE2 : LocU (pairV (U - V) (U + V)) := addMonoidHomMkGt h f
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) (Finite.surjective_of_injective inj)
  rw [labEq_10 W l valE2, labEq_10 W l h, oneInfty4, oneInfty4]
  exact congrArg _ (leBdEq (fun _ _ e => congrArg f e) fun _ _ e => inj e)
variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
/-- 逐点验证和式恒等式。 -/
theorem triEq_7 {U' V' : MSS → ZMod q} (h : LocU (pairV U V)) (h' : LocU (pairV U' V')) :
    RMA.radius (triA p (lab W l U') (lab W l (U' + V')) (lab W l V')) =
      RMA.radius (triA p (lab W l U) (lab W l (U + V)) (lab W l V)) := by
  obtain ⟨g, hg⟩ := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
  obtain rfl : moveVar g U = U' := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : moveVar g V = V' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  obtain ⟨hU, hV, -⟩ := indepIff.1 h
  rw [← labEqZ W g l hU.1, ← labEqZ W g l hV.1, show moveVar g U + moveVar g V = moveVar g (U + V) from rfl,
    ← labEqZ W g l (addGt2 h).1, ← triEq_2, RMA.radius, RMA.radius, ← dist_smul g (triA p _ _ _), valEqZero4]
end IsCMCond
section NameKind
omit [NeZero q]
variable {W} (hq : 2 ≤ q)
include hq
/-- 由congrArg推出entF恒等式。 -/
theorem coordEqValuationBound (a : ℕ) : entF W (coordVar q a) = W.F (PathP.F (coordPart {coordIdx q a})) :=
  congrArg (fun Y => W.F (PathP.F Y)) (coordAuxL hq a)
/-- 改写后证明L2F.IsOpp。 -/
theorem labCoord (a : ℕ) : L2F.IsOpp (lab W l (coordVar q a)) (l • negFil W {coordIdx q a}) := by
  rw [oneInfty4, coordEqValuationBound hq]
  exact (W.valBd30 _).smul l
/-- 改写后证明L2F.stepCan。 -/
theorem labCoord_2 {a b : ℕ} (h : a ≠ b) :
    L2F.stepCan (lab W l (coordVar q a)) (l • negFil W {coordIdx q a}) (lab W l (coordVar q b)) := by
  have hd : Disjoint ({coordIdx q a} : Finset MAI) {coordIdx q b} :=
    Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)
  have comapBdL := W.valBd40 PathP.evalIff6 (PathP.zeroLeOneMove (Y := coordPart {coordIdx q b}) le_rfl) hd
  rw [PathP.add_comm', PathP.aevalIffEqX] at comapBdL
  rw [oneInfty4, oneInfty4, coordEqValuationBound hq, coordEqValuationBound hq]
  exact (W.valBd30 _).smulStepH ((W.valBd30 _).smulStep comapBdL l) l
end NameKind
/-- 定义natDeg的取值规则。 -/
def natDeg (X Y Z : MSS → ZMod q) : Fin 4 → Fin 4 → MSS → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z], ![Y - X, Y + Z, X + Z, 0]]
omit [NeZero q] in
/-- 由定义得natDeg恒等式。 -/
theorem finCasesEq_7 (X Y Z : MSS → ZMod q) (i j : Fin 4) : natDeg X Y Z i j = natDeg X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl
variable [Infinite K] [CharP K 2] [PerfectRing K 2]
/-- 用外延性验证幂的上界。 -/
theorem triLeLog (hq : 2 ≤ q) (ho : Odd q) {U V : MSS → ZMod q} (h : LocU (pairV U V)) :
    RMA.radius (triA 2 (lab W l U) (lab W l (U + V)) (lab W l V)) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have valE2 : LocU fun ω (α : Fin 3) => coordVar q α ω := coordGt hq Fin.valEmbedding
  set X := coordVar q 0
  set Y := coordVar q 1
  set Z := coordVar q 2
  have p₀ : LocU (pairV (X - Z) (Y - X)) := addMonoidHomMkGt valE2 (fun w => (w 0 - w 2, w 1 - w 0))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_sub_add_comm _ _ _ _)) fun c => ⟨![0, c.2, -c.1], by simp⟩
  have p₁ : LocU (pairV (X - Z) (Y + Z)) := addMonoidHomMkGt valE2 (fun w => (w 0 - w 2, w 1 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.1, c.2, 0], by simp⟩
  have p₂ : LocU (pairV (Y - Z) (X + Z)) := addMonoidHomMkGt valE2 (fun w => (w 1 - w 2, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.2, c.1, 0], by simp⟩
  have p₃ : LocU (pairV (Y - X) (X + Z)) := addMonoidHomMkGt valE2 (fun w => (w 1 - w 0, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![0, c.1, c.2], by simp⟩
  have hPowEqLeMulOfOneLeLeft_3 : LocU (pairV X Z) := addMonoidHomMkGt valE2 (fun w => (w 0, w 2)) (fun _ _ => rfl) fun c => ⟨![c.1, 0, c.2], rfl⟩
  have hFinrankEqEq : LocU (pairV Y Z) := addMonoidHomMkGt valE2 (fun w => (w 1, w 2)) (fun _ _ => rfl) fun c => ⟨![0, c.1, c.2], rfl⟩
  have hValuationEqEq_4 : LocU (pairV Y X) := addMonoidHomMkGt valE2 (fun w => (w 1, w 0)) (fun _ _ => rfl) fun c => ⟨![c.2, c.1, 0], rfl⟩
  have t₀ := triEq_7 W l 2 h p₀
  have t₁ := triEq_7 W l 2 h p₁
  have t₂ := triEq_7 W l 2 h p₂
  have t₃ := triEq_7 W l 2 h p₃
  rw [show X - Z + (Y - X) = Y - Z by ring] at t₀
  rw [show X - Z + (Y + Z) = Y + X by ring] at t₁
  rw [show Y - Z + (X + Z) = Y + X by ring] at t₂
  rw [show Y - X + (X + Z) = Y + Z by ring] at t₃
  have fst : ∀ {A B : MSS → ZMod q}, LocU (pairV A B) → RMA.radius (lab W l A) ^ 2 = l ^ 2 * Real.log q :=
    fun h => labEqLog W l (indepIff.1 h).1
  have snd : ∀ {A B : MSS → ZMod q}, LocU (pairV A B) → RMA.radius (lab W l B) ^ 2 = l ^ 2 * Real.log q :=
    fun h => labEqLog W l (indepIff.1 h).2.1
  have suppE : ∀ {A B : MSS → ZMod q}, LocU (pairV A B) → RMA.cPair (lab W l A) (lab W l B) = 0 := fun h => by
    rw [oneInfty4, oneInfty4, mat9, (entropyindep (indepIff.1 h).2.2).2, mul_zero]
  have h₀ := triEqPow 2 (labCoord (W := W) l hq 0) (labCoord l hq 1) (labCoord l hq 2)
    (labCoord_2 l hq (by decide)) (labCoord_2 l hq (by decide)) (labCoord_2 l hq (by decide))
    ((RMA.matE _ _).trans (suppE hValuationEqEq_4)) ((RMA.matE _ _).trans (suppE hPowEqLeMulOfOneLeLeft_3))
    ((RMA.matE _ _).trans (suppE hFinrankEqEq))
  have count := triBound W.mass (fun i j => lab W l (natDeg X Y Z i j)) fun i j => by rw [finCasesEq_7]
  simp only [natDeg, Matrix.cons_val] at count
  rw [t₀, t₁, t₂, t₃, labEq_12 W l ho hPowEqLeMulOfOneLeLeft_3, labEq_12 W l ho hFinrankEqEq, labEq_12 W l ho hValuationEqEq_4,
    boxMidEqL (lab W l Y) (lab W l X), h₀, powEqMat, powEqMat, powEqMat, suppE hPowEqLeMulOfOneLeLeft_3, suppE hFinrankEqEq,
    RMA.matE, suppE hValuationEqEq_4, fst hPowEqLeMulOfOneLeLeft_3, fst hFinrankEqEq, snd hPowEqLeMulOfOneLeLeft_3, fst p₀, fst p₂, fst p₃, snd p₁, snd p₂,
    labEqLog W l (addGt2 hValuationEqEq_4)] at count
  linarith
end APF.Ultralimits.PerfectRingCoprimeTwoLeft
end
end

/- P.M02445 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
/-- 改写后证明suppMonomialD3恒等式。 -/
theorem oneSmulEq_2 {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} (hM : M.mass = 1) {k : ℕ} (D : BinFm.Data M k)
    {N : Fin k → OnePoint K} (hg : ∀ v, D.g v = BinFm.toZeroMat (N v)) {s : K × K} (hs : s ≠ 0) :
    suppMonomialD3 hM N D.z s = (D.h hM).fiber s :=
  suppMonomialEq hM D N (fun v => ⟨1, by rw [hg, one_smul]⟩) hs
/-- 定义mat228的取值规则。 -/
def mat228 : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 1], !![1, -1; 0, 1], !![0, 1; -1, 0]]
/-- 用外延性验证BinFm.toZeroMat恒等式。 -/
theorem matrixEq_237 (K : Type) [Field K] (v : Fin 3) : BinFm.toZeroMat (onePt2 K v) = matZ K (mat228 v) := by
  ext i j
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [onePt2, BinFm.toZeroMat, mat228, matZ]
/-- 化简后证明mat228为一。 -/
theorem matrixEqOne_34 (v : Fin 3) : (mat228 v).det = 1 := by
  fin_cases v <;> simp [mat228]
/-- 化简后证明maxAbs至多为一。 -/
theorem matLeOne (v : Fin 3) : maxAbs (mat228 v) ≤ 1 := by
  refine Finset.sup_le fun p _ => ?_
  obtain ⟨i, j⟩ := p
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [mat228]
/-- 由one_ne_zero推出两项非零。 -/
theorem valueNeZero_108 (K : Type) [Field K] : ((0, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
variable {A : AGG} {Γ : Type} {Z : MSS → Γ} {I : Finset MAI} {l : ℝ≥0} {ρ : ℕ}
/-- 改写后证明A.reduceFil恒等式。 -/
theorem labEq_8 (P : Nat.Primes) (h : Loc Z) : A.reduceFil P (lab A.toGsGeo l Z) = lab (A.res P) l Z := by
  rw [lab, AGG.resE, AGG.resEq_18 P (ResGeo.setoidKer h), lab]
/-- 改写后证明A.reduceFil恒等式。 -/
theorem resEqMatrix_2 (P : Nat.Primes) (y : A.M.F) : A.reduceFil P (mat12 ρ y) = mat12 ρ (A.reduceFil P y) := by
  rw [mat12, mat12, AGG.res10, AGG.resEq_24]
/-- 改写后证明A.IsFinGenerated等条件同时成立。 -/
theorem labBound {d : ArakDeg A} {C : ℝ} (hA : d.NumMap C) (hl : l ≠ 0) (h : DependsOn Z (I : Set MAI)) :
    A.IsFinGenerated (mat12 ρ (lab A.toGsGeo l Z)) ∧
    d.D (mat12 ρ (lab A.toGsGeo l Z)) ≤ C * (RMA.radius (lab A.toGsGeo l Z) + 1) ∧
    ∀ a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) Unit ((mat12 ρ (lab A.toGsGeo l Z)).step a) := by
  have on := PathP.zeroLeOneMove (ResGeo.dependsIffInr.1 h)
  have hcovA := on.evalIff (ξ := l) (by positivity)
  rw [lab, ← A.scale l _ hl ⟨I, on⟩]
  obtain ⟨h₁, h₂⟩ := hA.filterLoc _ 1 0 one_pos ρ ⟨I, hcovA⟩
  refine ⟨h₁, h₂, fun a => ?_⟩
  rw [mat12, L2F.stepE]
  split_ifs
  exacts [SMS.GeneratedBy.top _, .gen ⟨_, _, ⟨I, hcovA⟩, hcovA, rfl⟩, .bot _]
/-- 改写后证明A.IsFinGenerated。 -/
theorem lab_5 {d : ArakDeg A} {C : ℝ} (hA : d.NumMap C) (h : Loc Z) : A.IsFinGenerated (mat12 ρ (lab A.toGsGeo l Z)) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [lab, RMA.valEqZero3]
    exact (AGG.IsFinGenerated.aevalIff.inlBd 0 one_pos).inlLeDist ρ
  · exact (labBound hA hl h.choose_spec).1
/-- 由线性关系推出RMA.radius的上界。 -/
theorem massBound {d : ArakDeg A} {C : ℝ} (hA : d.NumMap C) {y : Fin 3 → A.M.F} (hf : ∀ v, A.IsFinGenerated (y v))
    (hρ : ∀ v, BinFm.IntStep (y v) ρ) (P : Nat.Primes) : RMA.radius (suppMonomialD3 A.mass (onePt2 ℚ) y (0, 1)) ≤
      RMA.radius (evalE7 (K := AlgebraicClosure (ZMod P)) P (onePt2 _) (fun v => A.reduceFil P (y v))
        (0 : AlgebraicClosure (ZMod P))) := by
  obtain ⟨D, hg, rfl, hR⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hρ
  obtain ⟨D', hg', hz', hR'⟩ := equivFinE (M := (A.res P).M) injectiveOnePoint (ρ := fun _ => ρ)
    fun v => AGG.suppRes P (hρ v)
  let E : AGG.SuppDeg A 3 := ⟨D, mat228, fun v => (hg v).trans (matrixEq_237 ℚ v), matrixEqOne_34, hf, 1, matLeOne⟩
  obtain ⟨evalA2, h0, -, hP⟩ := hA.goodReduction E
  have completionE := (hP P D' ⟨fun v => (hg' v).trans (matrixEq_237 _ v), congrFun hz', hR'.trans hR.symm⟩).1
    (0, 1) (0, 1) (valueNeZero_108 ℚ) (valueNeZero_108 _)
  rw [← oneSmulEq_2 _ D' hg' (valueNeZero_108 _), ← oneSmulEq_2 _ D hg (valueNeZero_108 ℚ), hz'] at completionE
  rw [evalEqMonomial (A.res P).mass P injectiveOnePoint fun v => ⟨ρ, AGG.suppRes P (hρ v)⟩]
  exact le_of_sq_le_sq (completionE.ge.trans' (by linarith [h0 P])) (valNN _)
end APF.Ultralimits
end
end

/- P.M54745 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
/-- 逐点定义sigmaAux。 -/
def sigmaAux (q l : ℕ) : MSS → ℕ := fun ω => ω (ResGeo.coordIdx q l)
/-- 逐点定义filterAux_4。 -/
def filterAux_4 {K : Type} [Field K] (W : GsGeo K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : Fin 3 → W.M.F :=
  ![lab W l (sigmaAux q l₁), lab W l fun ω => (sigmaAux q l₁ ω + sigmaAux q l₂ ω) % q, lab W l (sigmaAux q l₂)]
/-- 由比值定义labSigma。 -/
def labSigma {K : Type} [Field K] (W : GsGeo K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : W.M.F :=
  lab W (3 / 2 * l) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂))
/-- 逐点定义submAux_226。 -/
def submAux_226 (q l₁ l₂ : ℕ) : Fin 3 → MSS → ℕ := ![sigmaAux q l₁, fun ω => (sigmaAux q l₁ ω + sigmaAux q l₂ ω) % q, sigmaAux q l₂]
/-- 由ResGeo.coordIdx构造filterLab。 -/
def filterLab (q l₁ l₂ : ℕ) : Finset MAI := {ResGeo.coordIdx q l₁, ResGeo.coordIdx q l₂}
section NameKind
variable {q l₁ l₂ : ℕ} {l : ℝ≥0}
/-- 由定义得filterAux_4恒等式。 -/
theorem filterEqLab {K : Type} [Field K] (W : GsGeo K) (v : Fin 3) : filterAux_4 W l q l₁ l₂ v = lab W l (submAux_226 q l₁ l₂ v) := by
  fin_cases v <;> rfl
/-- 化简后证明DependsOn。 -/
theorem dependsOnA : DependsOn (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) (filterLab q l₁ l₂ : Set MAI) := fun ω ω' h => by
  simp only [ResGeo.pairV, sigmaAux, h (ResGeo.coordIdx q l₁) (by simp [filterLab]), h (ResGeo.coordIdx q l₂) (by simp [filterLab])]
/-- 化简后证明DependsOn。 -/
theorem dependsOnSubm_3 (v : Fin 3) : DependsOn (submAux_226 q l₁ l₂ v) (filterLab q l₁ l₂ : Set MAI) := fun ω ω' h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (dependsOnA h)
  fin_cases v <;> simp [submAux_226, h₁, h₂]
/-- 改写后证明A.reduceFil恒等式。 -/
theorem resEqFilter {A : AGG} (P : Nat.Primes) (v : Fin 3) :
    A.reduceFil P (filterAux_4 A.toGsGeo l q l₁ l₂ v) = filterAux_4 (A.res P) l q l₁ l₂ v := by
  rw [filterEqLab, filterEqLab, labEq_8 P ⟨_, dependsOnSubm_3 v⟩]
/-- 由labEq_8推出A.reduceFil恒等式。 -/
theorem resEqLabSigma {A : AGG} (P : Nat.Primes) :
    A.reduceFil P (labSigma A.toGsGeo l q l₁ l₂) = labSigma (A.res P) l q l₁ l₂ :=
  labEq_8 P ⟨_, dependsOnA⟩
/-- 逐点验证sigmaAux恒等式。 -/
private theorem sigmaEqCoord (hq : 2 ≤ q) (a : ℕ) : sigmaAux q a = fun ω => (ResGeo.coordVar q a ω).val := funext fun ω => by
  have lt : (ω (ResGeo.coordIdx q a) : ℕ) < q - 2 + 2 := (ω (ResGeo.coordIdx q a)).2
  exact (ZMod.val_cast_of_lt (lt.trans_eq (Nat.sub_add_cancel hq))).symm
/-- 化简后证明LocU。 -/
private theorem coordAux_6 [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) : LocU (ResGeo.pairV (ResGeo.coordVar q l₁) (ResGeo.coordVar q l₂)) :=
  PerfectRingCoprimeTwoLeft.addMonoidHomMkGt (ResGeo.coordGt hq ⟨![l₁, l₂], by simp [h]⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩
variable {K : Type} [Field K] (W : GsGeo K)
/-- 由congrArg推出lab恒等式。 -/
private theorem labEq_11 {Γ Δ : Type} (Z : MSS → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    lab W l (fun ω => f (Z ω)) = lab W l Z :=
  congrArg (l • ·) (ResGeo.leBdEq (fun _ _ e => congrArg f e) fun _ _ e => hf e)
/-- 化简后证明filterAux_4恒等式。 -/
private theorem filterEqLab_2 [NeZero q] (hq : 2 ≤ q) : filterAux_4 W l q l₁ l₂ =
    ![lab W l (ResGeo.coordVar q l₁), lab W l (ResGeo.coordVar q l₁ + ResGeo.coordVar q l₂), lab W l (ResGeo.coordVar q l₂)] := by
  simp only [filterAux_4, sigmaEqCoord hq, ← ZMod.val_add, labEq_11 W _ (ZMod.val_injective q)]
  rfl
/-- 改写后证明labSigma恒等式。 -/
private theorem labSigmaEqLab [NeZero q] (hq : 2 ≤ q) :
    labSigma W l q l₁ l₂ = lab W (3 / 2 * l) (ResGeo.pairV (ResGeo.coordVar q l₁) (ResGeo.coordVar q l₂)) := by
  rw [labSigma, sigmaEqCoord hq, sigmaEqCoord hq]
  exact labEq_11 W (ResGeo.pairV (ResGeo.coordVar q l₁) (ResGeo.coordVar q l₂)) ((ZMod.val_injective q).prodMap (ZMod.val_injective q))
end NameKind
/-- 由整数约束推出幂恒等式。 -/
theorem labSigmaEqLog {K : Type} [Field K] (W : GsGeo K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂) :
    RMA.radius (labSigma W l q l₁ l₂) ^ 2 = 9 / 2 * (l ^ 2 * Real.log q) ∧
    ∀ v, RMA.radius (filterAux_4 W l q l₁ l₂ v) ^ 2 = l ^ 2 * Real.log q ∧
      RMA.cPair (filterAux_4 W l q l₁ l₂ v) (labSigma W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  have valE2 := coordAux_6 hq h
  have nested : ∀ {Z : MSS → ZMod q}, LocU Z → ResGeo.DetBy Z (ResGeo.pairV (ResGeo.coordVar q l₁) (ResGeo.coordVar q l₂)) →
      RMA.radius (lab W l Z) ^ 2 = l ^ 2 * Real.log q ∧
        RMA.cPair (lab W l Z) (labSigma W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := fun hZImpl fn => by
    rw [labSigmaEqLab W hq, RMA.matE, matrixEqMul_26 W _ _ valE2.1 fn, hZImpl.H, ZMod.card]
    exact ⟨PerfectRingCoprimeTwoLeft.labEqLog W l hZImpl, by push_cast; ring⟩
  refine ⟨?_, fun v => ?_⟩
  · rw [labSigmaEqLab W hq, labEqPow W _ valE2.1, valE2.H, Fintype.card_prod, ZMod.card, Nat.cast_mul,
      Real.log_mul (NeZero.ne _) (NeZero.ne _)]
    push_cast
    ring
  · rw [filterEqLab_2 W hq]
    fin_cases v
    · exact nested (ResGeo.indepIff.1 valE2).1 fun _ _ e => congrArg Prod.fst e
    · exact nested (PerfectRingCoprimeTwoLeft.addGt2 valE2) fun _ _ e => congrArg (fun a => a.1 + a.2) e
    · exact nested (ResGeo.indepIff.1 valE2).2.1 fun _ _ e => congrArg Prod.snd e
/-- 改写后证明距离的上界。 -/
theorem distLeLog_3 {K : Type} [Field K] (W : GsGeo K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) (v : Fin 3) :
    dist (mat12 ρ (filterAux_4 W l q l₁ l₂ v)) (filterAux_4 W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  have loc : Loc (submAux_226 q l₁ l₂ v) := ⟨_, dependsOnSubm_3 v⟩
  rw [← ((labSigmaEqLog W l hq h).2 v).1, filterEqLab, labEqPow _ _ loc, dist_comm]
  exact distLePow_11 _ l loc hρ
/-- 由整数约束推出幂的上界。 -/
theorem evalEqLeLog {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] (W : GsGeo K) (l : ℝ≥0)
    {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (s : OnePoint K) :
    RMA.radius (evalE7 2 (onePt2 K) (filterAux_4 W l q l₁ l₂) s) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  rw [filterEqLab_2 W (by omega), PerfectRingCoprimeTwoLeft.evalEqEqTri 2 W.mass]
  exact PerfectRingCoprimeTwoLeft.triLeLog W l (by omega) ho (coordAux_6 (by omega) h)
/-- 由整数约束推出RMA.radius的上界。 -/
theorem massLeLog {A : AGG} {d : ArakDeg A} {C} (hA : d.NumMap C) (l : ℝ≥0) {q l₁ l₂ ρ : ℕ} (hq : 3 ≤ q)
    (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) :
    RMA.radius (suppMonomialD3 A.mass (onePt2 ℚ) (fun v => mat12 ρ (filterAux_4 A.toGsGeo l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  let P : Nat.Primes := ⟨2, Nat.prime_two⟩
  have red := massBound hA (y := fun v => mat12 ρ (filterAux_4 A.toGsGeo l q l₁ l₂ v))
    (fun v => filterEqLab A.toGsGeo v ▸ lab_5 hA ⟨_, dependsOnSubm_3 v⟩) (fun v => supportMonomialMatrix ρ _) P
  simp only [resEqMatrix_2, resEqFilter] at red
  have opTgt := (distBd22 P injectiveOnePoint (fun v => mat12 ρ (filterAux_4 (A.res P) l q l₁ l₂ v))
    (filterAux_4 (A.res P) l q l₁ l₂) (0 : AlgClosZMod P)).1.trans
    (Finset.sum_le_card_nsmul _ _ _ fun v _ => distLeLog_3 (A.res P) (by omega) h hρ v)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at opTgt
  have hLeSqrtOfSqLeEq_3 := Real.le_sqrt_of_sq_le (evalEqLeLog (K := AlgebraicClosure (ZMod 2)) (A.res P) l hq ho h (0 : AlgClosZMod P))
  exact red.trans ((dist_triangle _ _ 0).trans ((add_le_add opTgt hLeSqrtOfSqLeEq_3).trans_eq (add_comm _ _)))
end APF.Ultralimits
end
end

/- P.M84723 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {A : AGG}
/-- 由suppMonomialD3构造massOnePoint。 -/
abbrev massOnePoint (A : AGG) (y : Fin 3 → A.M.F) : A.M.F := suppMonomialD3 A.mass (onePt2 ℚ) y (0, 1)
/-- 由evalE7构造resAux_9。 -/
abbrev resAux_9 (A : AGG) (P : Nat.Primes) (w : Fin 3 → (A.res P).M.F) : (A.res P).M.F :=
  evalE7 (K := AlgebraicClosure (ZMod P)) P (onePt2 _) w (0 : AlgebraicClosure (ZMod P))
/-- 以求和定义logAux_66。 -/
def logAux_66 (d : ArakDeg A) (C : ℝ) (y : Fin 3 → A.M.F) (ρ : ℕ) : ℝ :=
  C * (3 * ρ + 1) ^ 2 * (∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)))
/-- 整理多项式得A.IsFinGenerated等条件同时成立。 -/
theorem errBound_3 {d : ArakDeg A} {C : ℝ} (hA : d.NumMap C) {y : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, A.IsFinGenerated (y v))
    (hρ : ∀ v, BinFm.IntStep (y v) ρ) :
    A.IsFinGenerated (massOnePoint A y) ∧ BinFm.IntStep (massOnePoint A y) (3 * ρ) ∧ d.D (massOnePoint A y) ≤ logAux_66 d C y ρ ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ logAux_66 d C y ρ) ∧
      ∀ P, dist (A.reduceFil P (massOnePoint A y)) (resAux_9 A P fun v => A.reduceFil P (y v)) ^ 2 ≤ 12 * ρ * err P := by
  obtain ⟨D, hg, rfl, hR⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hρ
  let E : AGG.SuppDeg A 3 := ⟨D, mat228, fun v => (hg v).trans (matrixEq_237 ℚ v), matrixEqOne_34, hf, 1, matLeOne⟩
  have dEqAdd : D.sumR = 3 * ρ := by simp [BinFm.Data.sumR, hR]
  have e : massOnePoint A D.z = (D.h A.mass).fiber (atTopElim (0, 1)) := by
    rw [show atTopElim (0, 1) = (0, 1) by simp [atTopElim]]
    exact oneSmulEq_2 _ D hg (valueNeZero_108 ℚ)
  have eβ : d.log14 C E (0, 1) = logAux_66 d C D.z ρ := by
    simp [ArakDeg.log14, logAux_66, E, dEqAdd, ht]
  obtain ⟨fin, hD, err, h0, hs, hd⟩ := hA.node E (0, 1) isCoprime_one_right
  rw [eβ] at hD hs
  refine ⟨e ▸ fin, ?_, e ▸ hD, err, h0, hs, fun P => ?_⟩
  · rw [massOnePoint, oneSmulEq_2 _ D hg (valueNeZero_108 ℚ), ← dEqAdd]
    exact D.oneInfty (valueNeZero_108 ℚ)
  · obtain ⟨D', hg', hz', hR'⟩ := equivFinE (M := (A.res P).M) injectiveOnePoint (ρ := fun _ => ρ)
      fun v => AGG.suppRes P (hρ v)
    have h := hd P D' ⟨fun v => (hg' v).trans (matrixEq_237 _ v), fun v => congrFun hz' v, hR'.trans hR.symm⟩
    have e' : (resAux_9 A P fun v => A.reduceFil P (D.z v)) =
        (D'.h (A.res P).mass).fiber (((0 : ℤ) : AlgClosZMod P), ((1 : ℤ) : AlgClosZMod P)) := by
      rw [Int.cast_zero, Int.cast_one, ← oneSmulEq_2 _ D' hg' (valueNeZero_108 _), hz']
      exact evalEqMonomial (A.res P).mass P injectiveOnePoint (fun v => ⟨ρ, AGG.suppRes P (hρ v)⟩) _
    rw [e, e']
    refine h.trans_eq ?_
    change 4 * (D.sumR : ℝ) * _ = _
    rw [dEqAdd]
    push_cast
    ring
/-- 逐点验证massOnePoint恒等式。 -/
theorem dBoxGt {y f : Fin 3 → A.M.F} {ρ : ℕ} (hy : ∀ v, BinFm.IntStep (y v) ρ) (hf : ∀ v, BinFm.IntStep (f v) ρ)
    {I I' : Finset MAI} (hI' : Disjoint I I')
    (wyA : ∀ v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) Unit ((y v).step a))
    (wf : ∀ v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I') Unit ((f v).step a)) :
    massOnePoint A (fun v => (APF.RMA.box (y v) (f v))) = (APF.RMA.box (massOnePoint A y) (massOnePoint A f)) := by
  obtain ⟨D'', hAlgebraicIndependentEqBy, complexAux_12, -⟩ := equivFinE (M := A.M) injectiveOnePoint fun v => (hy v).box (hf v)
  obtain ⟨D, hg, rfl, -⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hy
  obtain ⟨D', hg', rfl, -⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hf
  rw [← complexAux_12, massOnePoint, massOnePoint, massOnePoint, oneSmulEq_2 _ D hg (valueNeZero_108 ℚ), oneSmulEq_2 _ D' hg' (valueNeZero_108 ℚ),
    oneSmulEq_2 _ D'' hAlgebraicIndependentEqBy (valueNeZero_108 ℚ)]
  exact A.eEqMass D D' D'' I I' hI' wyA wf ⟨funext fun v => (hg' v).trans (hg v).symm,
    funext fun v => (hAlgebraicIndependentEqBy v).trans (hg v).symm⟩ (congrFun complexAux_12) _ (valueNeZero_108 ℚ)
/-- 改写后证明和式的上界。 -/
theorem matrixBound_76 {f : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, BinFm.IntStep (f v) ρ) (u : A.M.F) :
    ∑ v, RMA.cPair (f v) u ≤ RMA.cPair (massOnePoint A f) u := by
  obtain ⟨D, hg, rfl, -⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hf
  rw [massOnePoint, oneSmulEq_2 _ D hg (valueNeZero_108 ℚ)]
  exact BinFm.aId D _ (valueNeZero_108 ℚ) u
end APF.Ultralimits
end
end

/- P.M27851 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {A : AGG} {q l₁ l₂ ρ : ℕ} {l : ℝ≥0}
variable (A) in
/-- 由mat12构造finiteTypeEqSpec。 -/
abbrev finiteTypeEqSpec (l : ℝ≥0) (q l₁ l₂ ρ : ℕ) (v : Fin 3) : A.M.F := mat12 ρ (filterAux_4 A.toGsGeo l q l₁ l₂ v)
/-- 由distLeLog_3推出距离的上界。 -/
theorem distLeLog_4 (hq : 2 ≤ q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (finiteTypeEqSpec A l q l₁ l₂ ρ v) (filterAux_4 A.toGsGeo l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ :=
  distLeLog_3 _ hq h hρ v
/-- 由多项式不等式推出距离的上界。 -/
theorem distLeLog_5 {d : ArakDeg A} {C : ℝ} (hA : d.NumMap C) (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) {δ : ℝ} (hδ : 2 + 2 * (l ^ 2 * Real.log q) / ρ ≤ δ) :
    dist (massOnePoint A (finiteTypeEqSpec A l q l₁ l₂ ρ)) (labSigma A.toGsGeo l q l₁ l₂) ^ 2 ≤
      12 * δ * √(9 / 2 * (l ^ 2 * Real.log q)) + 9 * δ ^ 2 := by
  obtain ⟨hs, hvAux⟩ := labSigmaEqLog A.toGsGeo l (by omega : 2 ≤ q) h
  set u := labSigma A.toGsGeo l q l₁ l₂
  have up : RMA.radius (massOnePoint A (finiteTypeEqSpec A l q l₁ l₂ ρ)) ≤ RMA.radius u + 3 * δ := by
    have := massLeLog hA l hq ho h hρ
    rw [← hs, Real.sqrt_sq (valNN u)] at this
    exact this.trans (by linarith)
  have one : ∀ v, 3 / 2 * (l ^ 2 * Real.log q) - RMA.radius u * δ ≤ RMA.cPair (finiteTypeEqSpec A l q l₁ l₂ ρ v) u := fun v => by
    have h₁ := matLeDist u (filterAux_4 A.toGsGeo l q l₁ l₂ v) (finiteTypeEqSpec A l q l₁ l₂ ρ v)
    have h₂ := mul_le_mul_of_nonneg_left ((distLeLog_4 (A := A) (l := l) (by omega : 2 ≤ q) h hρ v).trans hδ) (valNN u)
    rw [RMA.matE u, RMA.matE u, (hvAux v).2, dist_comm] at h₁
    linarith
  have low := matrixBound_76 (f := finiteTypeEqSpec A l q l₁ l₂ ρ) (fun v => supportMonomialMatrix ρ _) u
  rw [Fin.sum_univ_three] at low
  rw [← hs, Real.sqrt_sq (valNN u), intIoi]
  have := pow_le_pow_left₀ (valNN _) up 2
  nlinarith [one 0, one 1, one 2]
/-- 由线性关系推出距离的上界。 -/
theorem distBound_139 (P : Nat.Primes) {y f f' : Fin 3 → A.M.F} {u : A.M.F} {w : Fin 3 → (A.res P).M.F} {δ : ℝ}
    (add : massOnePoint A (fun v => (APF.RMA.box (y v) (f v))) = (APF.RMA.box (massOnePoint A y) (massOnePoint A f))) (hδ : ∀ v, dist (f v) (f' v) ≤ δ)
    (h₁ : ∀ v, dist (A.reduceFil P ((APF.RMA.box (y v) (f v)))) ((APF.RMA.box (A.reduceFil P (y v)) (A.reduceFil P (f v)))) ≤ 1)
    (h₂ : dist (A.reduceFil P (massOnePoint A fun v => (APF.RMA.box (y v) (f v)))) (resAux_9 A P fun v => A.reduceFil P ((APF.RMA.box (y v) (f v)))) ≤ 1)
    (h₃ : dist (A.reduceFil P ((APF.RMA.box (massOnePoint A y) (massOnePoint A f)))) ((APF.RMA.box (A.reduceFil P (massOnePoint A y)) (A.reduceFil P (massOnePoint A f)))) ≤ 1)
    (h₄ : dist (A.reduceFil P (massOnePoint A y)) (resAux_9 A P fun v => A.reduceFil P (y v)) ≤ 1) :
    dist (resAux_9 A P fun v => (APF.RMA.box (w v) (A.reduceFil P (f' v)))) ((APF.RMA.box (resAux_9 A P w) (A.reduceFil P u))) ≤
      2 * ∑ v, dist (A.reduceFil P (y v)) (w v) + (6 + 3 * δ + dist (massOnePoint A f) u) := by
  have red : ∀ x x', dist (A.reduceFil P x) (A.reduceFil P x') ≤ dist x x' := fun x x' => by
    simpa using (AGG.distBd3 P).dist_le_mul x x'
  have evalBd : ∀ z z', dist (resAux_9 A P z) (resAux_9 A P z') ≤ ∑ v, dist (z v) (z' v) := fun z z' =>
    (distBd22 P injectiveOnePoint z z' _).1
  have lab : ∀ v, dist (A.reduceFil P ((APF.RMA.box (y v) (f v)))) ((APF.RMA.box (w v) (A.reduceFil P (f' v)))) ≤
      dist (A.reduceFil P (y v)) (w v) + (1 + δ) := fun v => by
    have := dist_triangle (A.reduceFil P ((APF.RMA.box (y v) (f v)))) ((APF.RMA.box (A.reduceFil P (y v)) (A.reduceFil P (f v)))) ((APF.RMA.box (w v) (A.reduceFil P (f' v))))
    linarith [distBd (A.reduceFil P (y v)) (A.reduceFil P (f v)) (w v) (A.reduceFil P (f' v)), red (f v) (f' v), hδ v, h₁ v]
  have s₁ := evalBd (fun v => A.reduceFil P ((APF.RMA.box (y v) (f v)))) fun v => (APF.RMA.box (w v) (A.reduceFil P (f' v)))
  have s₂ := evalBd (fun v => A.reduceFil P (y v)) w
  have s₃ := distBd (A.reduceFil P (massOnePoint A y)) (A.reduceFil P (massOnePoint A f)) (resAux_9 A P w) (A.reduceFil P u)
  have s₄ := dist_triangle (A.reduceFil P (massOnePoint A y)) (resAux_9 A P fun v => A.reduceFil P (y v)) (resAux_9 A P w)
  have s₅ := dist_triangle4 (resAux_9 A P fun v => (APF.RMA.box (w v) (A.reduceFil P (f' v)))) (A.reduceFil P ((APF.RMA.box (massOnePoint A y) (massOnePoint A f))))
    ((APF.RMA.box (A.reduceFil P (massOnePoint A y)) (A.reduceFil P (massOnePoint A f)))) ((APF.RMA.box (resAux_9 A P w) (A.reduceFil P u)))
  have s₆ := dist_triangle_left (resAux_9 A P fun v => (APF.RMA.box (w v) (A.reduceFil P (f' v)))) (A.reduceFil P ((APF.RMA.box (massOnePoint A y) (massOnePoint A f))))
    (resAux_9 A P fun v => A.reduceFil P ((APF.RMA.box (y v) (f v))))
  rw [add, dist_comm] at h₂
  rw [Fin.sum_univ_three] at s₁ s₂ ⊢
  linarith [lab 0, lab 1, lab 2, red (massOnePoint A f) u]
end APF.Ultralimits
end
end

/- P.M73236 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace UFTopUnif
variable (R : UFTopUnif)
/-- 用幂运算定义sumEv。 -/
def sumEv (i : ℕ) : ℝ := R.J i ^ (1 / 20 : ℝ)
/-- 取matZMod为⌈R.sumEv i ^ 3⌉₊。 -/
def matZMod (i : ℕ) : ℕ := ⌈R.sumEv i ^ 3⌉₊
/-- 由norm_num推出R.sumEv的上界。 -/
theorem cBound_7 (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ R.sumEv i :=
  ((tendsto_rpow_atTop (by norm_num)).comp tendstoFilter).eventually_ge_atTop c
/-- 沿滤子验证R.J恒等式。 -/
theorem powEq_142 : ∀ᶠ i in (R.U : Filter ℕ), R.J i = R.sumEv i ^ 20 ∧ R.J i ^ (1 / 10 : ℝ) = R.sumEv i ^ 2 := by
  filter_upwards [tendstoFilter.eventually_ge_atTop 0] with i h
  constructor
  · rw [sumEv, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
  · rw [sumEv, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
/-- 由线性关系推出幂至少为一。 -/
theorem oneLeMatrixZMod : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.matZMod i ∧ R.sumEv i ^ 3 ≤ R.matZMod i ∧ (R.matZMod i : ℝ) ≤ 2 * R.sumEv i ^ 3 := by
  filter_upwards [R.cBound_7 1] with i h
  have h₁ : 1 ≤ R.sumEv i ^ 3 := one_le_pow₀ h
  exact ⟨Nat.one_le_ceil_iff.2 (by linarith), Nat.le_ceil _,
    (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩
end UFTopUnif
/-- 借助单调性证明幂的上界。 -/
theorem powBoundAux_25 {c t : ℝ} {a b : ℕ} (hc : c ≤ t) (ht : 1 ≤ t) (hab : a < b) : c * t ^ a ≤ t ^ b :=
  calc c * t ^ a ≤ t * t ^ a := by gcongr
    _ = t ^ (a + 1) := by ring
    _ ≤ t ^ b := pow_le_pow_right₀ ht hab
/-- 由线性关系推出logAux_66的上界。 -/
theorem powBoundAux_603 {A : AGG} {d : ArakDeg A} {C t : ℝ} (hC : 0 ≤ C) {y : Fin 3 → A.M.F} {ρ : ℕ} (ht : 13 ≤ t)
    (hCt : 5 * C ≤ t) (hρ : (ρ : ℝ) ≤ 4 * t ^ 3) (hD : ∀ v, d.D (y v) ≤ t ^ 24) : logAux_66 d C y ρ ≤ t ^ 60 := by
  have t1 : 1 ≤ t := by linarith
  have r : (3 * ρ + 1 : ℝ) ≤ t ^ 4 := by
    have := powBoundAux_25 ht t1 (by norm_num : 3 < 4)
    linarith [one_le_pow₀ (n := 3) t1]
  have logAbs : Real.log (2 * (3 * ρ + 1)) ≤ 2 * t ^ 4 :=
    (Real.log_le_self (by positivity)).trans (by linarith)
  have wEq_5 : 0 ≤ Real.log (2 * (3 * ρ + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ρ])
  have inner : ∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ 5 * t ^ 24 := by
    have : (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ (t ^ 4) ^ 2 * (2 * t ^ 4) := by gcongr
    have := pow_le_pow_right₀ t1 (by norm_num : 12 ≤ 24)
    rw [Fin.sum_univ_three]
    linarith [hD 0, hD 1, hD 2]
  calc logAux_66 d C y ρ ≤ C * (3 * ρ + 1) ^ 2 * (5 * t ^ 24) := mul_le_mul_of_nonneg_left inner (by positivity)
    _ ≤ C * (t ^ 4) ^ 2 * (5 * t ^ 24) := by gcongr
    _ = 5 * C * t ^ 32 := by ring
    _ ≤ t ^ 60 := powBoundAux_25 hCt t1 (by norm_num)
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 由S.powBd15.and推出对数的上界。 -/
theorem logLeLam_2 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (R.J i) ≤ S.lam i ∧ (S.lam i : ℝ) ≤ R.sumEv i :=
  (S.powBd15.and S.lamLeExp).filter_mono R.hU
/-- 由comp推出Tendsto。 -/
theorem tendstoGtLam_11 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.tendstoGtLam_2).mono_left R.hU
/-- 要求S.A.IsFinGenerated等条件同时成立。 -/
def SubmCond_8 (k : ℕ) (y : ℕ → S.A.M.F) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) (k * R.matZMod i) ∧ S.d.D (y i) ≤ R.sumEv i ^ (22 + k)
variable {S} {y z : ℕ → S.A.M.F}
/-- 借助单调性证明S.SubmCond_8。 -/
theorem submCond_7 (h : S.IntLog y) : S.SubmCond_8 1 y := by
  obtain ⟨ρ, hρ, hO⟩ := h.range
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨c', hc'⟩ := h.height.bound
  filter_upwards [hc, hc', R.cBound_7 c, R.cBound_7 (max c' 0), R.cBound_7 1, R.powEq_142, R.oneLeMatrixZMod, S.logLeLam_2] with
    i hc hc' algMap3 hcAux_4 t1 ⟨e₁, e₂⟩ ⟨_, r, _⟩ ⟨_, hl⟩
  refine ⟨h.fin i, (hρ i).mono ?_, ?_⟩
  · rw [e₂, Real.norm_natCast, Real.norm_of_nonneg (by positivity)] at hc
    have := hc.trans ((powBoundAux_25 algMap3 t1 (by norm_num)).trans r)
    rw [one_mul]
    exact_mod_cast this
  · rw [e₁, Real.norm_of_nonneg (r := _ * _) (by positivity)] at hc'
    calc S.d.D (y i) ≤ c' * (S.lam i ^ 2 * R.sumEv i ^ 20) := (le_abs_self _).trans hc'
      _ ≤ max c' 0 * (R.sumEv i ^ 2 * R.sumEv i ^ 20) := by gcongr; exact le_max_left _ _
      _ = max c' 0 * R.sumEv i ^ 22 := by ring
      _ ≤ _ := powBoundAux_25 hcAux_4 t1 (by norm_num)
/-- 由线性关系推出S.SubmCond_8。 -/
theorem SubmCond_8.box (h : S.SubmCond_8 1 y) (h' : S.SubmCond_8 1 z) : S.SubmCond_8 2 fun i => (APF.RMA.box (y i) (z i)) := by
  filter_upwards [h, h', R.cBound_7 (2 + 8 * S.c₀), R.cBound_7 1, R.oneLeMatrixZMod] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ algMap3 t1
    ⟨r₁, _, r₂⟩
  rw [one_mul] at r r'
  refine ⟨f.box f', two_mul (R.matZMod i) ▸ r.box r', ?_⟩
  have box := S.d.logBd30 (AGG.CharZeroInj.triv S.A) S.hA.box one_pos (by exact_mod_cast r₁) f f'
    (suppMonomialIff.2 r) (suppMonomialIff.2 r')
  simp only [ArakDeg.trivE, div_one] at box
  have c0 := S.hA.nonneg
  have logAbs : Real.log (2 * R.matZMod i) ≤ 4 * R.sumEv i ^ 3 := (Real.log_le_self (by positivity)).trans (by linarith)
  calc S.d.D ((APF.RMA.box (y i) (z i))) ≤ R.sumEv i ^ 23 + R.sumEv i ^ 23 + S.c₀ * (2 * R.sumEv i ^ 3) * (4 * R.sumEv i ^ 3) := by
        refine box.trans (add_le_add (add_le_add hD hD') ?_)
        refine (mul_le_mul_of_nonneg_left logAbs (by positivity)).trans ?_
        gcongr
    _ = 2 * R.sumEv i ^ 23 + 8 * S.c₀ * R.sumEv i ^ 6 := by ring
    _ ≤ 2 * R.sumEv i ^ 23 + 8 * S.c₀ * R.sumEv i ^ 23 := by gcongr; norm_num
    _ = (2 + 8 * S.c₀) * R.sumEv i ^ 23 := by ring
    _ ≤ _ := powBoundAux_25 algMap3 t1 (by norm_num)
set_option maxRecDepth 4000 in
/-- 由线性关系推出距离至多为一。 -/
theorem distLeOne_3 (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) (3 * R.matZMod i) ∧
      S.d.D (y i) ≤ R.sumEv i ^ 60)
    (h' : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (z i) ∧ BinFm.IntStep (z i) (3 * R.matZMod i) ∧ S.d.D (z i) ≤ R.sumEv i ^ 60) :
    ∀ᶠ p in R.filterPrimes, dist (S.A.reduceFil p.2 ((APF.RMA.box (y p.1) (z p.1)))) ((APF.RMA.box (S.A.reduceFil p.2 (y p.1)) (S.A.reduceFil p.2 (z p.1)))) ≤ 1 := by
  refine (scalarColumnImageLeDist (ρ := fun i => 3 * R.matZMod i) ?_).mono fun p hp => hp.2
  filter_upwards [h, h', R.cBound_7 6, R.powEq_142, R.oneLeMatrixZMod] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ powBd10 ⟨e, _⟩ ⟨r₁, _, r₂⟩
  have e' : R.J i ^ 3 = R.sumEv i ^ 60 := by rw [e]; ring
  refine ⟨f, f', r, r', by omega, ?_, e' ▸ hD, e' ▸ hD'⟩
  have := powBoundAux_25 powBd10 (by linarith) (by norm_num : 3 < 20)
  push_cast
  linarith
/-- 由整数约束推出S.A.IsFinGenerated等条件同时成立。 -/
theorem SubmCond_8.tendstoGtCompletion_2 (h : S.SubmCond_8 1 y) : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) (3 * R.matZMod i) ∧
    S.d.D (y i) ≤ R.sumEv i ^ 60 := by
  filter_upwards [h, R.cBound_7 1] with i ⟨f, r, hD⟩ t1
  exact ⟨f, r.mono (by omega), hD.trans (pow_le_pow_right₀ t1 (by norm_num))⟩
/-- 由线性关系推出in等条件同时成立。 -/
theorem filterLeOne {k : ℕ} (hk : k ≤ 2) {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.SubmCond_8 k (y v)) :
    (∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (massOnePoint S.A (y · i)) ∧ BinFm.IntStep (massOnePoint S.A (y · i)) (3 * (k * R.matZMod i)) ∧
      S.d.D (massOnePoint S.A (y · i)) ≤ R.sumEv i ^ 60) ∧
    ∀ᶠ p in R.filterPrimes, dist (S.A.reduceFil p.2 (massOnePoint S.A (y · p.1))) (resAux_9 S.A p.2 fun v => S.A.reduceFil p.2 (y v p.1)) ≤ 1 := by
  have range : ∀ᶠ i in (R.U : Filter ℕ), ((k * R.matZMod i : ℕ) : ℝ) ≤ 4 * R.sumEv i ^ 3 := by
    filter_upwards [R.oneLeMatrixZMod] with i ⟨_, _, r⟩
    have : (k : ℝ) * R.matZMod i ≤ 2 * R.matZMod i := by gcongr; exact_mod_cast hk
    push_cast
    linarith
  have β : ∀ᶠ i in (R.U : Filter ℕ), logAux_66 S.d S.c₀ (y · i) (k * R.matZMod i) ≤ R.sumEv i ^ 60 := by
    filter_upwards [eventually_all.2 h, range, R.cBound_7 13, R.cBound_7 (5 * S.c₀)] with i h r t₁ t₂
    exact powBoundAux_603 S.hA.nonneg t₁ t₂ r fun v => (h v).2.2.trans (pow_le_pow_right₀ (by linarith) (by omega))
  have node := (eventually_all.2 h).mono fun i h => errBound_3 S.hA (fun v => (h v).1) fun v => (h v).2.1
  refine ⟨?_, ?_⟩
  · filter_upwards [node, β] with i h β using ⟨h.1, h.2.1, h.2.2.1.trans β⟩
  obtain ⟨err, hErrBd⟩ := (node.mono fun i h => h.2.2.2).choice
  have small := R.powBoundAux_58 err (hErrBd.mono fun i h => h.1) (by
    filter_upwards [hErrBd, β, R.cBound_7 1, R.powEq_142] with i h β t1 ⟨e, _⟩ s
    rw [e, ← pow_mul]
    exact (h.2.1 s).trans (β.trans (pow_le_pow_right₀ t1 (by norm_num))))
  filter_upwards [small, R.tendstoFilterPrimes.eventually (hErrBd.and (range.and ((R.cBound_7 48).and R.powEq_142)))] with
    p hp ⟨h, r, t, e, _⟩
  have evalEqAbove : 0 < R.sumEv p.1 := by linarith
  refine pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero |>.1 ((h.2.2 p.2).trans ?_)
  calc 12 * ((k * R.matZMod p.1 : ℕ) : ℝ) * err p.1 p.2 ≤ 12 * (4 * R.sumEv p.1 ^ 3) * (1 / R.J p.1 ^ 2) := by
        gcongr; exact h.1 _
    _ = 48 * R.sumEv p.1 ^ 3 / R.sumEv p.1 ^ 40 := by rw [e]; ring
    _ ≤ 1 := (div_le_one (by positivity)).2 (powBoundAux_25 t (by linarith) (by norm_num))
variable (S) in
/-- 由2推出R.filterPrimes恒等式。 -/
theorem filterPrimesEq (c : ℝ) : (fun _ => c) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (S.tendstoGtLam_11.comp R.tendstoFilterPrimes)))
/-- 化简后证明S.SuccH。 -/
theorem isBigOOfBound {w w' : S.TorH} (h : ∀ᶠ p in R.filterPrimes, dist (w p) (w' p) ≤ 1) : S.SuccH w w' :=
  (IsBigO.of_bound 1 (h.mono fun p hp => by simpa using hp)).trans_isLittleO (S.filterPrimesEq 1)
/-- 逐点验证S.triA恒等式。 -/
theorem triE (y : Fin 3 → S.A.M.F) : S.triA (y 0) (y 1) (y 2) = massOnePoint S.A y := by
  rw [triA]
  congr
  funext v
  fin_cases v <;> rfl
end IndepH
end APF.Ultralimits
end
end

/- P.M37323 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.NatLtLtMul
open ResGeo
section LocU
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
/-- 由h.comp推出LocU。 -/
theorem smIndep {E : MSS → Γ} (h : LocU E) (e : Γ ≃ Δ) : LocU fun ω => e (E ω) := h.comp (uniqueSymmApply e)
/-- 由smIndep推出LocU。 -/
theorem singleSumEqSingleGt {E : MSS → Γ} (h : LocU E) : LocU fun ω (_ : Unit) => E ω :=
  smIndep h (Equiv.funUnique Unit Γ).symm
/-- 逐点验证LocU的等价刻画。 -/
theorem coordGt2 {E : Fin 2 → MSS → Γ} : (LocU fun ω α => E α ω) ↔ LocU (pairV (E 0) (E 1)) := by
  refine ⟨fun h => smIndep h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert smIndep h (finTwoArrowEquiv Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl
/-- 由hA推出LocU。 -/
theorem addGt2 [AddCommGroup Γ] {A B : MSS → Γ} (h : LocU (pairV A B)) : LocU (pairV (fun ω => A ω + B ω) B) := by
  obtain ⟨hA, hB, hi⟩ := indepIff.1 h
  obtain ⟨h₁, h₂⟩ := hi.mvPDvdEval hA fun b => Equiv.addRight b
  exact indepIff.2 ⟨h₁, hB, h₂⟩
/-- 用外延性验证eventProb的上界。 -/
theorem cardBound_28 {E : MSS → Γ} (h : LocU E) (A : Finset Γ) :
    eventProb (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  have e : {ω | E ω ∈ A} = ⋃ c ∈ A, {ω | E ω = c} := by ext ω; simp
  have one : ∀ c, prodMes.real {ω | E ω = c} = 1 / Fintype.card Γ := h.2
  rw [eventProb, e]
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  simp [one, div_eq_mul_inv]
end LocU
/-- 验证eventProb非负。 -/
theorem valNonneg6 (A : MSS → Prop) : 0 ≤ eventProb A := measureReal_nonneg
/-- 验证eventProb的上界。 -/
theorem mesSmLe {A A' : MSS → Prop} (h : ∀ ω, A ω → A' ω) : eventProb A ≤ eventProb A' := measureReal_mono h
/-- 由线性关系推出差的上界。 -/
theorem subLeLog_3 {S : MSS → ℕ} (h : Loc S) {q : ℕ} (hS : ∀ ω, S ω < 2 * q) :
    H S - H (fun ω => S ω % q) ≤ Real.log 2 := by
  have hLocEq_63 : Loc fun ω => S ω % q := h.comp (· % q)
  have locGt : Loc fun ω => ((S ω / q : ℕ) : ZMod 2) := h.comp fun s => ((s / q : ℕ) : ZMod 2)
  have h₁ : H S ≤ H (pairV (fun ω => S ω % q) fun ω => ((S ω / q : ℕ) : ZMod 2)) :=
    logBdLe (hLocEq_63.evalEqZero locGt) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      have small : ∀ ω, S ω / q % 2 = S ω / q := fun ω =>
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS ω))
      rw [ZMod.natCast_eq_natCast_iff', small, small] at e₂
      rw [← Nat.div_add_mod (S ω) q, ← Nat.div_add_mod (S ω') q, e₂, show S ω % q = S ω' % q from e₁]
  have h₂ := addBd24 hLocEq_63 locGt
  have h₃ := logBd28 locGt
  rw [ZMod.card, Nat.cast_ofNat] at h₃
  linarith
/-- 由线性关系推出乘积的上界。 -/
theorem powLeBinEntropy {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b :=
  (add_le_add) (Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans h, by linarith⟩ h)
    (mul_le_mul h hab ha (h0.trans h))
/-- 由coordIdx推出sigmaAux的上界。 -/
theorem sigmaLtQ {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : MSS) : sigmaAux q l ω < q :=
  (ω (coordIdx q l)).2.trans_eq (Nat.sub_add_cancel hq)
/-- 组合各分量定义zMod_115。 -/
def zMod_115 (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun y := (y : ℕ)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext (ZMod.val_cast_of_lt y.2)
/-- 组合各分量定义wfDvdComap。 -/
def wfDvdComap {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : MSS) : Fin q := ⟨sigmaAux q l ω, sigmaLtQ hq l ω⟩
/-- 用外延性验证LocU。 -/
theorem neZeroInj {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) : LocU (pairV (wfDvdComap hq l₁) (wfDvdComap hq l₂)) := by
  have : NeZero q := ⟨by omega⟩
  have inj : Function.Injective ![l₁, l₂] := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have he : ∀ l ω, zMod_115 q (coordVar q l ω) = wfDvdComap hq l ω := fun l ω => Fin.ext (ZMod.val_cast_of_lt (sigmaLtQ hq l ω))
  have := smIndep (coordGt2.1 (coordGt hq ⟨_, inj⟩)) ((zMod_115 q).prodCongr (zMod_115 q))
  simpa [he] using this
/-- 按条件分段定义zModInr。 -/
def zModInr {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]
/-- 用反证法证明所需的Y存在。 -/
theorem pderivEqAeval {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : MSS → Γ} {X : MSS → Fin q}
    {Z : MSS → Δ} (hu : LocU (pairV X Z)) (hi : Indep E (pairV X Z)) :
    ∃ Y : MSS → Fin M, LocU (pairV Y Z) ∧ Indep E (pairV Y Z) ∧ eventProb (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨U, hU, hIndepEqAlgebraicIndependent⟩ := isRatLeSqrt (Fin M) (hi.1.evalEqZero hu.1)
  have h₁ : LocU (pairV U (pairV X Z)) :=
    indepIff.2 ⟨hU, hu, hIndepEqAlgebraicIndependent.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e⟩
  let e : Fin M × Fin q × Δ ≃ (Fin M × Δ) × Fin q :=
    (Equiv.prodAssoc _ _ _).symm.trans (((Equiv.prodComm _ _).trans (zModInr h)).prodCongr (Equiv.refl Δ)) |>.trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
        (Equiv.prodAssoc _ _ _).symm))
  refine ⟨fun ω => (zModInr h (X ω, U ω)).1, ?_, ?_, ?_⟩
  · exact (indepIff (E' := fun ω => (zModInr h (X ω, U ω)).2).1 (smIndep h₁ e)).1
  · refine (hIndepEqAlgebraicIndependent.elimA hi).2.mono (fun _ _ e => e) fun ω ω' e => ?_
    simp only [pairV, Prod.mk.injEq] at e ⊢
    exact ⟨by rw [e.1, e.2.1], e.2.2⟩
  · have hX := (indepIff.1 hu).1
    refine (mesSmLe fun ω hω => ?_).trans ((cardBound_28 hX (Finset.univ.filter fun x => M ≤ (x : ℕ))).trans ?_)
    · rw [Finset.mem_filter_univ]
      by_contra hx
      exact hω (by simp [zModInr, not_le.1 hx])
    · rw [Fintype.card_fin, ← Nat.card_Ico]
      gcongr
      exact Finset.card_le_card_of_injOn Fin.val (fun x hx => by simpa using hx) Fin.val_injective.injOn
/-- 由整数约束推出所需的Y存在。 -/
theorem flatLeCard {Γ : Type} {N q l₁ l₂ : ℕ} [NeZero N] (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hN : N ≤ q) {E : MSS → Γ}
    (hi : Indep E (pairV (sigmaAux q l₁) (sigmaAux q l₂))) : ∃ Y : MSS → ℕ, (∀ ω, Y ω < q) ∧ LocU (fun ω => (Y ω : ZMod N)) ∧
      Indep (fun ω => (Y ω : ZMod N)) (pairV (fun ω => Y ω / N) (sigmaAux q l₂)) ∧ Indep E (pairV Y (sigmaAux q l₂)) ∧
      eventProb (fun ω => sigmaAux q l₁ ω ≠ Y ω) ≤ N / q := by
  have inlInr := NeZero.pos N
  obtain ⟨Y, hu, hY, opTgt⟩ := pderivEqAeval (M := q / N * N) (Nat.mul_pos (Nat.div_pos hN inlInr) inlInr)
    (Nat.div_mul_le_self q N) (neZeroInj hq hl) (hi.mono (fun _ _ e => e) fun ω ω' e => by
      simp only [pairV, Prod.mk.injEq, wfDvdComap, Fin.mk.injEq] at e ⊢
      exact e)
  let e : Fin (q / N * N) × Fin q ≃ ZMod N × Fin (q / N) × Fin q :=
    ((finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
      ((zMod_115 N).symm.prodCongr (Equiv.refl _)))).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have res : ∀ ω, (zMod_115 N).symm (Y ω).modNat = ((Y ω : ℕ) : ZMod N) := fun ω => ZMod.natCast_mod _ N
  obtain ⟨h₁, -, h₂⟩ := (indepIff (E := fun ω => (zMod_115 N).symm (Y ω).modNat)
    (E' := pairV (fun ω => (Y ω).divNat) (wfDvdComap hq l₂))).1 (smIndep hu e)
  simp only [res] at h₁ h₂
  refine ⟨fun ω => Y ω, fun ω => (Y ω).2.trans_le (Nat.div_mul_le_self q N), h₁,
    h₂.mono (fun _ _ e => e) fun ω ω' e => ?_, hY.mono (fun _ _ e => e) fun ω ω' e => ?_, opTgt.trans ?_⟩
  · simpa only [pairV, Prod.mk.injEq, wfDvdComap, Fin.ext_iff, Fin.coe_divNat] using e
  · simpa only [pairV, Prod.mk.injEq, wfDvdComap, Fin.ext_iff] using e
  · gcongr
    have := Nat.lt_div_mul_add (a := q) inlInr
    omega
end APF.Ultralimits.NatLtLtMul
end
end

/- P.M35848 -/
/- 通过有界滤过及其积分估计几何量。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.NatLtLtMul
open RMA ResGeo
section Weights
variable {n : ℕ} {σ : Type}
/-- 逐点定义szpiroCount。 -/
def szpiroCount (n : ℕ) (t : σ → ℝ≥0) : σ × Fin n → ℝ≥0 := fun q => top n (t q.1) q.2
/-- 化简后证明和式恒等式。 -/
theorem topEqLast (t : ℝ≥0) (j : Fin (n + 1)) : top (n + 1) t j = if j = Fin.last n then t else 0 := by
  simp [top, Fin.ext_iff]
/-- 逐点验证和式恒等式。 -/
theorem szpiroCountEq (s t : σ → ℝ≥0) : szpiroCount n (s + t) = szpiroCount n s + szpiroCount n t := by
  funext q
  simp only [szpiroCount, top, Pi.add_apply]
  split_ifs <;> simp
/-- 化简后证明和式至多为一。 -/
theorem topLeOne : ∑ j, top n 1 j ≤ 1 := by
  cases n <;> simp [topEqLast]
/-- 化简后证明eNNRealLeMetric恒等式。 -/
theorem topEqMul (κ : ℝ) : eNNRealLeMetric n κ (top n 1) = n * κ := by
  cases n <;> simp [eNNRealLeMetric, topEqLast, apply_ite NNReal.toReal]
/-- 整理多项式得和式恒等式。 -/
theorem szpiroCountEqSum [Fintype σ] [DecidableEq σ] (κ : ℝ) (s t : σ → ℝ≥0) :
    ∑ x, ∑ y, (szpiroCount n s x : ℝ) * cardEqT σ n κ x y * szpiroCount n t y = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Fintype.sum_prod_type, szpiroCount, topEqLast, apply_ite NNReal.toReal, cardEqT, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp
    ring
end Weights
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {ζ : BotCases W n} {κ κ₁ : ℝ} {l : ℝ≥0}
/-- 逐点定义zeta。 -/
def zeta (ζ : BotCases W n) (E : MSS → ZMod (p ^ n)) : W.M.F := ζ (fun _ : Unit => E) fun q => top n 1 q.2
omit [NeZero p] in
/-- 改写后证明SmComb。 -/
theorem lab_7 (c : ℝ≥0) {Δ : Type} {Z : MSS → Δ} (h : Loc Z) : SmComb W Z (lab W c Z) :=
  ⟨(topBot7 _).stepBd c fun t => FMS.sMem3 (.gen ⟨_, t, setoidKer h, rfl⟩),
    fun g hg => by rw [labEqZ W g c h, hg]⟩
omit [NeZero p] in
/-- 由topBot7推出SmComb。 -/
theorem topBot_9 {Δ : Type} (Z : MSS → Δ) : SmComb W Z 0 := ⟨(topBot7 _).stepEqBot, fun g _ => valEqZero4 g⟩
variable (h : SmOnePt ζ κ κ₁ l)
include h
section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω)
include hE
/-- 改写后证明两项为零。 -/
theorem valEqZero87 : ζ E 0 = 0 := by
  rw [← RMA.valEqZero3 (ζ E 0), ← h.smul E 0 0 hE, smul_zero]
/-- 改写后证明RMA.cPair恒等式。 -/
theorem matrixEqSum_12 (s t : σ → ℝ≥0) :
    RMA.cPair (ζ E (szpiroCount n s)) (ζ E (szpiroCount n t)) = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  rw [h.gram E _ _ hE, szpiroCountEqSum]
/-- 化简后证明和式恒等式。 -/
theorem mat173 (a b c : σ × Fin n → ℝ≥0) :
    RMA.cPair (ζ E a) (ζ E (b + c)) = RMA.cPair (ζ E a) (ζ E b) + RMA.cPair (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
/-- 逐点验证szpiroCount恒等式。 -/
theorem szpiroCountEqZeta (α : σ) : ζ E (szpiroCount n (Pi.single α 1)) = zeta ζ (E α) := by
  rw [h.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => ?_]
  · exact congrArg (ζ _) (funext fun q => congrArg (top n · q.2) (Pi.single_eq_same α 1))
  · have : q.1 ≠ α := fun e => hq ⟨(), e.symm⟩
    simp [szpiroCount, top, this]
variable {Δ : Type} {Z : MSS → Δ} (hi : Indep (fun ω α => E α ω) Z) {y y' : W.M.F}
include hi
/-- 整理多项式得RMA.cPair恒等式。 -/
theorem matrixEq_287 (hy : SmComb W Z y) (hy' : SmComb W Z y') (a b : σ × Fin n → ℝ≥0) :
    RMA.cPair ((APF.RMA.box (ζ E a) (y))) ((APF.RMA.box (ζ E b) (y'))) = RMA.cPair (ζ E a) (ζ E b) + RMA.cPair y y' := by
  have norm : ∀ a {y}, SmComb W Z y → RMA.radius ((APF.RMA.box (ζ E a) (y))) ^ 2 = RMA.radius (ζ E a) ^ 2 + RMA.radius y ^ 2 := by
    intro a y hy
    have := h.prod E Z a 0 y 0 hE hi hy (topBot_9 Z)
    rwa [valEqZero87 h hE, boxEqTop] at this
  rw [RMA.cPair, RMA.cPair, RMA.cPair, norm a hy, norm b hy', h.prod E Z a b y y' hE hi hy hy']
  ring
/-- 整理多项式得APF.RMA.box恒等式。 -/
theorem addEq_278 (hy : SmComb W Z y) (a b : σ × Fin n → ℝ≥0) : (APF.RMA.box ((APF.RMA.box (ζ E a) (y))) (ζ E b)) = (APF.RMA.box (ζ E (a + b)) (y)) := by
  have left := fun a => matrixEq_287 h hE hi hy hy a
  have right := fun a b => matrixEq_287 h hE hi hy (topBot_9 Z) a b
  simp only [boxEqTop, matEqZero, add_zero] at right
  have add := mat173 h hE (a + b) a b
  have sq : RMA.radius ((APF.RMA.box ((APF.RMA.box (ζ E a) (y))) (ζ E b))) ^ 2 = RMA.radius ((APF.RMA.box (ζ E (a + b)) (y))) ^ 2 := by
    rw [powEqMat, ← matEqPow, ← matEqPow ((APF.RMA.box (_) (y))), left, left, right, matEqPow (ζ E (a + b)), h.add E a b hE,
      powEqMat, matEqPow]
    ring
  refine (wId ((sq_le_sq₀ (valNN _) (valNN _)).1 sq.ge) (le_of_eq ?_)).symm
  rw [sq, ← matEqPow, left, left, right, add]
  ring
end Family
section One
variable {E : MSS → ZMod (p ^ n)} (hE : LocU E)
include hE
/-- 化简后证明幂恒等式。 -/
theorem zetaEqMul : RMA.radius (zeta ζ E) ^ 2 = n * κ := by
  simpa [matEqPow] using! matrixEqSum_12 h (E := fun _ : Unit => E) (singleSumEqSingleGt hE) 1 1
/-- 改写后证明RMA.radius恒等式。 -/
theorem zetaEqMul_2 : RMA.radius (zeta ζ E) = √(n * κ) := by
  rw [← zetaEqMul h hE, Real.sqrt_sq (valNN _)]
/-- 由h.zMod_5推出zeta恒等式。 -/
theorem zetaEq (g : sgEquiv) : g • zeta ζ E = zeta ζ (moveVar g E) := h.zMod_5 _ _ g (singleSumEqSingleGt hE)
/-- 改写后证明SmComb。 -/
theorem zetaAux_3 {Δ : Type} {Z : MSS → Δ} (hZImpl : DetBy E Z) : SmComb W Z (zeta ζ E) :=
  ⟨h.yMembership _ _ (singleSumEqSingleGt hE), StabFix.mono (fun g hg => by rw [zetaEq h hE, hg]) hZImpl⟩
/-- 由hE推出和式恒等式。 -/
theorem zetaEq_3 {Δ : Type} {Z : MSS → Δ} (hi : Indep E Z) (f : Δ → ZMod (p ^ n)) :
    (APF.RMA.box (zeta ζ (fun ω => E ω + f (Z ω))) (lab W l Z)) = (APF.RMA.box (zeta ζ E) (lab W l Z)) := h.submoduleZMod_22 E Z f _ hE hi topLeOne
/-- 借助单调性证明距离的上界。 -/
theorem distLeMul_36 {E' : MSS → ZMod (p ^ n)} (hEImpl : LocU E') :
    dist (zeta ζ E) (zeta ζ E') ≤ 4 * l * √(H fun ω => E ω - E' ω) := by
  refine (h.mod E E' _ hE hEImpl).trans ?_
  have : ((∑ j, top n 1 j : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast topLeOne
  gcongr
  exact mul_le_of_le_one_right l.2 this
/-- 改写后证明RMA.cPair恒等式。 -/
theorem matrixEqMul_31 {Δ : Type} {Z : MSS → Δ} (hi : Indep E Z) (c : ℝ≥0) :
    RMA.cPair (zeta ζ E) (lab W c (pairV E Z)) = c * (n * κ₁) := by
  have := h.submoduleZMod_45 E Z (fun q => top n 1 q.2) hE hi
  rw [lab, one_smul, topEqMul] at this
  rw [lab, matE2, ← this]
  rfl
end One
section Two
/-- 逐点验证APF.RMA.box恒等式。 -/
theorem zetaEqSzpiroCount {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω) :
    (APF.RMA.box (zeta ζ (E 0)) (zeta ζ (E 1))) = ζ E (szpiroCount n 1) := by
  rw [← szpiroCountEqZeta h hE, ← szpiroCountEqZeta h hE, ← h.add E _ _ hE, ← szpiroCountEq]
  congr 2
  funext α
  fin_cases α <;> simp
/-- 逐点验证和式恒等式。 -/
theorem zetaEq_2 {A B : MSS → ZMod (p ^ n)} (hu : LocU (pairV A B)) :
    (APF.RMA.box (zeta ζ (fun ω => A ω + B ω)) (zeta ζ B)) = (APF.RMA.box (zeta ζ A) (zeta ζ B)) := by
  have h₁ : LocU fun ω α => ![A, B] α ω := coordGt2.2 hu
  have h₂ : LocU fun ω α => ![fun ω => A ω + B ω, B] α ω := coordGt2.2 (addGt2 hu)
  refine (zetaEqSzpiroCount h h₂).trans (Eq.trans ?_ (zetaEqSzpiroCount h h₁).symm)
  rw [← h.mvPDvdEval ![A, B] (szpiroCount n 1) 0 1 1 1 zero_ne_one isUnit_one h₁ fun _ => le_rfl]
  congr 1
  funext α
  fin_cases α <;> simp
end Two
end APF.Ultralimits.NatLtLtMul
end
end

/- P.M74502 -/
/- 通过有界滤过及其积分估计几何量。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA NatLtLtMul
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {κ κ₁ : ℝ} {l : ℝ≥0}
/-- 逐点定义该量。 -/
def isHomogeneousDvdCastRingHom (ζ : BotCases W n) (E : Fin 2 → MSS → ZMod (p ^ n)) (v : Fin 3) : W.M.F :=
  ζ (fun _ : Unit => ![E 0, E 0 + E 1, E 1] v) fun q => top n 1 q.2
/-- 逐点定义valuationBound_7。 -/
def valuationBound_7 (ζ : BotCases W n) (E : Fin 2 → MSS → ZMod (p ^ n)) : W.M.F := ζ E fun q => top n (![2, 1] q.1) q.2
omit [NeZero p] in
/-- 逐点验证和式恒等式。 -/
private theorem zetaEq_4 (E : Fin 2 → MSS → ZMod (p ^ n)) :
    isHomogeneousDvdCastRingHom ζ E = ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] := by
  funext v
  fin_cases v <;> rfl
omit [NeZero p] in
/-- 由定义得赋值恒等式。 -/
private theorem valuationBoundEqSzpiroCount (E : Fin 2 → MSS → ZMod (p ^ n)) : valuationBound_7 ζ E = ζ E (szpiroCount n ![2, 1]) := rfl
/-- 改写后证明赋值恒等式。 -/
private theorem valuationBoundEqMul_3 (h : SmOnePt ζ κ κ₁ l) {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω) :
    RMA.radius (valuationBound_7 ζ E) ^ 2 = 5 * (n * κ) := by
  rw [← matEqPow, valuationBoundEqSzpiroCount, matrixEqSum_12 h hE]
  norm_num
/-- 逐点验证hP。 -/
theorem evalEqOnePoint_2 (h : SmOnePt ζ κ κ₁ l) {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω) :
    let hP := evalE7 p (onePt2 _) (isHomogeneousDvdCastRingHom ζ E) (0 : AlgebraicClosure (ZMod p))
    dist hP (valuationBound_7 ζ E) ^ 2 ≤ 5 * (n * κ) - RMA.radius hP ^ 2 := by
  intro hP
  have three := evalEqOnePoint W.mass p (zeta ζ (E 0)) (zeta ζ fun ω => E 0 ω + E 1 ω) (zeta ζ (E 1))
  have split : valuationBound_7 ζ E = (APF.RMA.box (zeta ζ (E 0)) (((APF.RMA.box (zeta ζ (E 0)) (zeta ζ (E 1)))))) := by
    rw [zetaEqSzpiroCount h hE, ← szpiroCountEqZeta h hE, ← h.add E _ _ hE, ← szpiroCountEq, valuationBoundEqSzpiroCount]
    congr 2
    funext α
    fin_cases α <;> norm_num
  rw [zetaEq_2 h (coordGt2.1 hE), ← zetaEq_4] at three
  have hcoordEach := matBd hP (zeta ζ (E 0)) ((APF.RMA.box (zeta ζ (E 0)) (zeta ζ (E 1))))
  rw [← split, matE hP (zeta ζ _), matE hP ((APF.RMA.box (_) (_)))] at hcoordEach
  rw [intIoi, valuationBoundEqMul_3 h hE]
  linarith
section zetaAux_14
variable (h : SmOnePt ζ κ κ₁ l) {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω)
  {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hi : Indep (fun ω α => E α ω) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)))
/-- 逐点定义submAux_480。 -/
private def submAux_480 (q l₁ l₂ : ℕ) : Fin 3 → MSS → ℕ := ![sigmaAux q l₁, fun ω => sigmaAux q l₁ ω + sigmaAux q l₂ ω, sigmaAux q l₂]
/-- 化简后证明ResGeo.DetBy。 -/
private theorem submSigma (v : Fin 3) : ResGeo.DetBy (submAux_480 q l₁ l₂ v) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  fin_cases v <;> simp [submAux_480, e₁, e₂]
/-- 用幂运算定义shift。 -/
private def shift (E : Fin 2 → MSS → ZMod (p ^ n)) (q l₁ l₂ : ℕ) (α : Fin 2) (ω : MSS) : ZMod (p ^ n) :=
  E α ω + ![(sigmaAux q l₁ ω : ZMod (p ^ n)), sigmaAux q l₂ ω] α
omit [NeZero p] in
include hq hi in
/-- 由线性关系推出和式的上界。 -/
private theorem distLeLog_16 (z : Fin 3 → W.M.F) :
    ∑ v, dist ((APF.RMA.box (z v) (lab W l (submAux_480 q l₁ l₂ v)))) ((APF.RMA.box (z v) (filterAux_4 W l q l₁ l₂ v))) ≤ l * √(Real.log 2) := by
  have loc : Loc fun ω => sigmaAux q l₁ ω + sigmaAux q l₂ ω := hi.2.1.rootConjecture (submSigma 1)
  have carry : dist (ResGeo.entF W fun ω => sigmaAux q l₁ ω + sigmaAux q l₂ ω) (ResGeo.entF W fun ω => (sigmaAux q l₁ ω + sigmaAux q l₂ ω) % q) ≤
      √(Real.log 2) := by
    refine Real.le_sqrt_of_sq_le ((ResGeo.distEqSub_2 loc fun _ _ e => congrArg (· % q) e).trans_le (subLeLog_3 loc ?_))
    intro ω
    linarith [sigmaLtQ hq l₁ ω, sigmaLtQ hq l₂ ω]
  have one := distBd (z 1) (lab W l (submAux_480 q l₁ l₂ 1)) (z 1) (filterAux_4 W l q l₁ l₂ 1)
  rw [dist_self, zero_add] at one
  rw [Fin.sum_univ_three, show filterAux_4 W l q l₁ l₂ 0 = lab W l (submAux_480 q l₁ l₂ 0) from rfl,
    show filterAux_4 W l q l₁ l₂ 2 = lab W l (submAux_480 q l₁ l₂ 2) from rfl, dist_self, dist_self, zero_add, add_zero]
  exact one.trans ((RMA.distE l _ _).trans_le (mul_le_mul_of_nonneg_left carry l.2))
include h hE hi in
/-- 逐点验证APF.RMA.box恒等式。 -/
private theorem labEq_21 {g : APF.Ultralimits.sgEquiv} (hg : ∀ α, moveVar g (E α) = shift E q l₁ l₂ α)
    (hW : moveVar g (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) = ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) (v : Fin 3) :
    g • ((APF.RMA.box (isHomogeneousDvdCastRingHom ζ E v) (lab W l (submAux_480 q l₁ l₂ v)))) = (APF.RMA.box (isHomogeneousDvdCastRingHom ζ E v) (lab W l (submAux_480 q l₁ l₂ v))) := by
  obtain ⟨u₀, u₁, -⟩ := ResGeo.indepIff.1 (coordGt2.1 hE)
  have u : ∀ v, LocU (![E 0, E 0 + E 1, E 1] v) := fun v => by
    fin_cases v
    exacts [u₀, (ResGeo.indepIff.1 (addGt2 (coordGt2.1 hE))).1, u₁]
  have ind : Indep (![E 0, E 0 + E 1, E 1] v) (submAux_480 q l₁ l₂ v) := hi.mono (fun ω ω' e => by
    fin_cases v <;> simp [congrFun e 0, congrFun e 1]) (submSigma v)
  have move : moveVar g (![E 0, E 0 + E 1, E 1] v) = fun ω => ![E 0, E 0 + E 1, E 1] v ω + submAux_480 q l₁ l₂ v ω := by
    funext ω
    have h₀ := congrFun (hg 0) ω
    have h₁ := congrFun (hg 1) ω
    simp only [Function.comp_apply, shift] at h₀ h₁
    fin_cases v <;> simp [submAux_480, h₀, h₁, add_add_add_comm]
  rw [ResGeo.isoWithEq, (lab_7 l ind.2.1).2.mono (submSigma v) g hW]
  exact (congrArg (fun x => APF.RMA.box x (lab W l (submAux_480 q l₁ l₂ v))) ((zetaEq h (u v) g).trans (congrArg _ move))).trans (zetaEq_3 h (u v) ind Nat.cast)
omit [Fact p.Prime] in
include hE hi in
/-- 由hi.mvPDvdEval推出LocU等条件同时成立。 -/
private theorem shiftGt : (LocU fun ω α => shift E q l₁ l₂ α ω) ∧
    Indep (fun ω α => shift E q l₁ l₂ α ω) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) :=
  hi.mvPDvdEval hE fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]
include h hE hq hi in
/-- 逐点验证赋值的上界。 -/
private theorem distLeLog_9 {δ : ℝ}
    (hδ : dist (evalE7 p (onePt2 _) (fun v => (APF.RMA.box (isHomogeneousDvdCastRingHom ζ E v) (filterAux_4 W l q l₁ l₂ v))) (0 : AlgebraicClosure (ZMod p)))
      ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) ≤ δ) :
    dist ((APF.RMA.box (valuationBound_7 ζ (shift E q l₁ l₂)) (labSigma W l q l₁ l₂))) ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) ≤
      2 * δ + 2 * l * √(Real.log 2) := by
  obtain ⟨g, hg, hW⟩ := ResGeo.locE5 hE hi fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]
  have hg' : ∀ α, moveVar g (E α) = shift E q l₁ l₂ α := fun α => funext fun ω => congrFun (congrFun hg ω) α
  set h₀ := evalE7 p (onePt2 _) (fun v => (APF.RMA.box (isHomogeneousDvdCastRingHom ζ E v) (lab W l (submAux_480 q l₁ l₂ v)))) (0 : AlgebraicClosure (ZMod p)) with hh₀
  have fix : g • h₀ = h₀ := by
    rw [hh₀, evalEqEq_7 p W g injectiveOnePoint]
    simp only [labEq_21 h hE hi hg' hW]
  have move : g • ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) = (APF.RMA.box (valuationBound_7 ζ (shift E q l₁ l₂)) (labSigma W l q l₁ l₂)) := by
    rw [ResGeo.isoWithEq, labSigma, (lab_7 _ hi.2.1).2 g hW, valuationBoundEqSzpiroCount, h.zMod_5 E _ g hE, funext hg', valuationBoundEqSzpiroCount]
  have opTgt : dist h₀ ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) ≤ l * √(Real.log 2) + δ := (dist_triangle _ _ _).trans
    (add_le_add ((distBd22 p injectiveOnePoint _ _ _).1.trans (distLeLog_16 hq hi _)) hδ)
  have valuationIff_2 : dist h₀ (g • ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)))) = dist h₀ ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) := by
    rw [← dist_smul g h₀ ((APF.RMA.box (_) (_))), fix]
  rw [← move]
  linarith [dist_triangle_left (g • ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)))) ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) h₀]
include h hE hi in
/-- 改写后证明赋值恒等式。 -/
private theorem matrixEqMul_44 : RMA.cPair (zeta ζ (E 0)) ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) = 2 * (n * κ) := by
  have := matrixEq_287 h hE hi (topBot_9 _) (lab_7 (3 / 2 * l) hi.2.1) (szpiroCount n (Pi.single 0 1)) (szpiroCount n ![2, 1])
  rw [boxEqTop, matrixEqSum_12 h hE, szpiroCountEqZeta h hE] at this
  simpa using! this
include h hE in
/-- 由线性关系推出赋值的上界。 -/
private theorem matrixLeMul_8 {Δ : Type} {A : MSS → ZMod (p ^ n)} {Z : MSS → Δ} (hA : LocU A) (hAZ : Indep A Z)
    (hi : Indep (fun ω α => E α ω) (ResGeo.pairV A Z)) (c : ℝ≥0) :
    RMA.cPair (zeta ζ fun ω => A ω + E 0 ω) ((APF.RMA.box (valuationBound_7 ζ E) (lab W c (ResGeo.pairV A Z)))) ≤ c * (n * κ₁) := by
  have u₀ : LocU (E 0) := (ResGeo.indepIff.1 (coordGt2.1 hE)).1
  have u : LocU (ResGeo.pairV A (E 0)) := ResGeo.indepIff.2
    ⟨hA, u₀, hi.symm.mono (fun _ _ e => congrArg Prod.fst e) fun _ _ e => congrFun e 0⟩
  have specA : ResGeo.SmComb W (ResGeo.pairV A Z) (zeta ζ A) := zetaAux_3 h hA fun _ _ e => congrArg Prod.fst e
  have fL : ResGeo.SmComb W (ResGeo.pairV A Z) (lab W c (ResGeo.pairV A Z)) := lab_7 c hi.2.1
  have evalBd := distBd (zeta ζ fun ω => A ω + E 0 ω) (zeta ζ (E 0)) ((APF.RMA.box (valuationBound_7 ζ E) (lab W c (ResGeo.pairV A Z)))) (zeta ζ (E 0))
  rw [dist_self, add_zero, zetaEq_2 h u, boxMidEqL (zeta ζ A), ← szpiroCountEqZeta h hE, valuationBoundEqSzpiroCount, addEq_278 h hE hi fL] at evalBd
  have sq := pow_le_pow_left₀ dist_nonneg evalBd 2
  rw [h.prod E _ _ _ _ _ hE hi specA fL, h.add E _ _ hE, boxMidEqL (ζ E _), dist4, intIoi, intIoi,
    matrixEqMul_31 h hA hAZ, zetaEqMul h hA, zetaEqMul h (ResGeo.indepIff.1 (addGt2 u)).1,
    ← matEqPow ((APF.RMA.box (_) (_))), matrixEq_287 h hE hi fL fL, matEqPow, matEqPow] at sq
  rw [valuationBoundEqSzpiroCount]
  linarith
include h hE hq hi in
/-- 用外延性验证赋值的上界。 -/
private theorem matrixLeBinEntropy (hl : l₁ ≠ l₂) {ε : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2) :
    RMA.cPair (zeta ζ (shift E q l₁ l₂ 0)) ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) ≤ 3 / 2 * l * (n * κ₁) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  have q0 : (0 : ℝ) < q := by positivity
  have hN : ((p ^ n : ℕ) : ℝ) ≤ q := by push_cast; linarith [mul_le_mul_of_nonneg_right hε' q0.le]
  have padicNormPLtOne : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  obtain ⟨Y, hYDvdQ, hA, hAZ, hY, opTgt⟩ := flatLeCard (N := p ^ n) hq hl (by exact_mod_cast hN) hi
  replace opTgt := opTgt.trans ((div_le_iff₀ q0).2 ((Nat.cast_pow p n).trans_le hε))
  set η := √(Real.binEntropy ε + 3 * ε * Real.log q)
  have binBd : ∀ {H π a : ℝ}, H ≤ Real.binEntropy π + π * a → 0 ≤ π → π ≤ ε → 0 ≤ a → a ≤ 3 * Real.log q →
      √H ≤ η := fun hH h0 hπ ha ha' =>
    Real.sqrt_le_sqrt (hH.trans ((powLeBinEntropy h0 hπ hε' ha ha').trans_eq (by ring)))
  have back : ResGeo.DetBy (ResGeo.pairV Y (sigmaAux q l₂))
      (ResGeo.pairV (fun ω => (Y ω : ZMod (p ^ n))) (ResGeo.pairV (fun ω => Y ω / p ^ n) (sigmaAux q l₂))) := fun ω ω' e => by
    simp only [ResGeo.pairV, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff'] at e ⊢
    exact ⟨by rw [← Nat.div_add_mod (Y ω) (p ^ n), e.1, e.2.1, Nat.div_add_mod], e.2.2⟩
  have univ6 : ResGeo.DetBy (ResGeo.pairV (fun ω => (Y ω : ZMod (p ^ n))) (ResGeo.pairV (fun ω => Y ω / p ^ n) (sigmaAux q l₂)))
      (ResGeo.pairV Y (sigmaAux q l₂)) := fun ω ω' e => by
    simp only [ResGeo.pairV, Prod.mk.injEq] at e ⊢
    simp only [e.1, e.2, and_self]
  have exact := matrixLeMul_8 h hE hA hAZ (hY.mono (fun _ _ e => e) univ6) (3 / 2 * l)
  rw [show lab W _ _ = lab W _ (ResGeo.pairV Y (sigmaAux q l₂)) from congrArg (_ • ·) (ResGeo.leBdEq univ6 back)] at exact
  have impMulDivCan : LocU (shift E q l₁ l₂ 0) := (ResGeo.indepIff.1 (coordGt2.1 (shiftGt hE hi).1)).1
  have hZModEqIndepIff : LocU fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω := (ResGeo.indepIff.1 (addGt2 (ResGeo.indepIff.2
    ⟨hA, (ResGeo.indepIff.1 (coordGt2.1 hE)).1, hY.symm.mono (fun _ _ e => congrArg Prod.fst (univ6 _ _ e))
      fun _ _ e => congrFun e 0⟩))).1
  have derivationRatFunc_2 : dist (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) ≤ 4 * l * η := by
    refine (distLeMul_36 h impMulDivCan hZModEqIndepIff).trans (mul_le_mul_of_nonneg_left (binBd
      (ResGeo.binBd2 ((impMulDivCan.1.evalEqZero hZModEqIndepIff.1).comp fun x => x.1 - x.2) 0) (valNonneg6 _)
      ((mesSmLe fun ω hω e => hω ?_).trans opTgt) (Real.log_natCast_nonneg _) ?_) (by positivity))
    · rw [ZMod.card]
      linarith [Real.log_le_log (by exact_mod_cast NeZero.pos (p ^ n)) hN]
    · simp [shift, e, add_comm]
  have mvPLeRk : ∀ {Z : MSS → ℕ}, (∀ ω, Z ω < q) → (Set.range (ResGeo.pairV Z (sigmaAux q l₂))).ncard ≤ q ^ 2 := fun hZImpl => by
    refine (Set.ncard_le_ncard (t := ↑(Finset.range q ×ˢ Finset.range q)) ?_).trans_eq (by simp [sq])
    rintro _ ⟨ω, rfl⟩
    simp [hZImpl ω, sigmaLtQ hq]
  have logLePow_31 : Real.log (q ^ 2 : ℕ) ≤ 3 * Real.log q := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  have differentiableOnGtEval : dist (labSigma W l q l₁ l₂) (lab W (3 / 2 * l) (ResGeo.pairV Y (sigmaAux q l₂))) ≤ 3 * l * η := by
    have h₁ := binBd (ResGeo.subLeBinEntropy hi.2.1 hY.2.1 (mvPLeRk (sigmaLtQ hq l₁))) (valNonneg6 _)
      ((mesSmLe fun ω hω e => hω (Prod.ext e rfl)).trans opTgt) (Real.log_natCast_nonneg _) logLePow_31
    have h₂ := binBd (ResGeo.subLeBinEntropy hY.2.1 hi.2.1 (mvPLeRk hYDvdQ)) (valNonneg6 _)
      ((mesSmLe fun ω hω e => hω (Prod.ext e.symm rfl)).trans opTgt) (Real.log_natCast_nonneg _) logLePow_31
    have swap := ResGeo.logBdLe (hY.2.1.evalEqZero hi.2.1) (Z' := ResGeo.pairV (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) (ResGeo.pairV Y (sigmaAux q l₂)))
      fun _ _ e => congrArg Prod.swap e
    replace h₂ := (Real.sqrt_le_sqrt (sub_le_sub_right swap _)).trans h₂
    refine (distBd73 W _ hi.2.1 hY.2.1).trans
      ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (NNReal.coe_nonneg _)).trans_eq ?_)
    push_cast
    ring
  have val7 : RMA.radius ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) ≤ 3 * (√(n * κ) + l * √(Real.log q)) := by
    have hOnePointDistinct_2 : 0 ≤ n * κ := zetaEqMul h impMulDivCan ▸ sq_nonneg _
    have h₁ : RMA.radius (valuationBound_7 ζ E) ≤ 3 * √(n * κ) := abs_le_of_sq_le_sq' (by
      rw [valuationBoundEqMul_3 h hE, mul_pow, Real.sq_sqrt hOnePointDistinct_2]; linarith) (by positivity) |>.2
    have h₂ : RMA.radius (labSigma W l q l₁ l₂) ≤ 3 * (l * √(Real.log q)) := abs_le_of_sq_le_sq' (by
      rw [(labSigmaEqLog W l hq hl).1, mul_pow, mul_pow, Real.sq_sqrt padicNormPLtOne]
      linarith [mul_nonneg (sq_nonneg (l : ℝ)) padicNormPLtOne]) (by positivity) |>.2
    have h₃ := distBd (valuationBound_7 ζ E) (labSigma W l q l₁ l₂) 0 0
    rw [boxEqTop] at h₃
    exact h₃.trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have c₁ := matLeDist ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) (zeta ζ (shift E q l₁ l₂ 0))
    (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω)
  have c₂ := matLeDist (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)))
    ((APF.RMA.box (valuationBound_7 ζ E) (lab W (3 / 2 * l) (ResGeo.pairV Y (sigmaAux q l₂)))))
  have dp := distBd (valuationBound_7 ζ E) (labSigma W l q l₁ l₂) (valuationBound_7 ζ E) (lab W (3 / 2 * l) (ResGeo.pairV Y (sigmaAux q l₂)))
  rw [dist_self, zero_add] at dp
  rw [matE ((APF.RMA.box (_) (_))), matE ((APF.RMA.box (_) (_)))] at c₁
  rw [zetaEqMul_2 h hZModEqIndepIff] at c₂
  replace c₁ := c₁.trans (mul_le_mul val7 derivationRatFunc_2 dist_nonneg (by positivity))
  replace c₂ := c₂.trans (mul_le_mul_of_nonneg_left (dp.trans differentiableOnGtEval) (Real.sqrt_nonneg _))
  have pos₁ : 0 ≤ l * η * √(n * κ) := by positivity
  have pos₂ : 0 ≤ l * η * (l * √(Real.log q)) := by positivity
  push_cast at exact
  linarith
end zetaAux_14
/-- 由线性关系推出乘积的上界。 -/
theorem mulLeLog_6 (h : SmOnePt ζ κ κ₁ l) {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)))
    {ε δ : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2)
    (hδ : dist (evalE7 p (onePt2 _) (fun v => (APF.RMA.box (isHomogeneousDvdCastRingHom ζ E v) (filterAux_4 W l q l₁ l₂ v))) (0 : AlgebraicClosure (ZMod p)))
      ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) ≤ δ) :
    2 * (n * κ) - 3 / 2 * l * (n * κ₁) ≤ √(n * κ) * (2 * δ + 2 * l * √(Real.log 2)) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  obtain ⟨hEImpl, hi'⟩ := shiftGt hE hi
  have evalBd := matLeDist (zeta ζ (shift E q l₁ l₂ 0)) ((APF.RMA.box (valuationBound_7 ζ (shift E q l₁ l₂)) (labSigma W l q l₁ l₂)))
    ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)))
  rw [matrixEqMul_44 h hEImpl hi', zetaEqMul_2 h (ResGeo.indepIff.1 (coordGt2.1 hEImpl)).1] at evalBd
  linarith [matrixLeBinEntropy h hE hq hi hl hε hε',
    mul_le_mul_of_nonneg_left (distLeLog_9 h hE hq hi hδ) (Real.sqrt_nonneg (n * κ))]
end APF.Ultralimits
end
end

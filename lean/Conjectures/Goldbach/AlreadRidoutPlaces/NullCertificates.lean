import Mathlib
import Conjectures.Goldbach.AlreadRidoutPlaces.FormCoefficients

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 利用代数运算和次数界组装消失判据。 -/

/- P.M28530 → P.AbcPolynomialMethod.AbcNullCertificates.PolynomialAlgebraLemmas
   直接导入 P.M98778。-/
section
namespace Arithmetic.E.MonicCondition
/-- 以层数和偏移量的半和向上取整为指数，取四的幂减一。 原名 w439130.E.v692232.w734432。-/
def layerCapacity (b l : ℕ) : ℕ := 4 ^ ((l + b + 1) / 2) - 1
/-- 固定层容量计算中的起始偏移量为六。 原名 w439130.E.v692232.w932599。-/
def initialOffset : ℕ := 6
/-- 固定辅助宽度参数为二十二。 原名 w439130.E.v692232.w591178。-/
def auxiliaryWidth : ℕ := 22
/-- 将初始偏移量加一，再加两倍辅助宽度。 原名 w439130.E.v692232.w929975。-/
def firstThreshold : ℕ := initialOffset + 1 + 2 * auxiliaryWidth
/-- 在第一道阈值上增加三。 原名 w439130.E.v692232.v356608。-/
def finalThreshold : ℕ := firstThreshold + 3
/-- 使用固定偏移量计算指定层的容量。 原名 w439130.E.v692232.w053105。-/
def capacityAtLevel (l : ℕ) : ℕ := layerCapacity initialOffset l
end Arithmetic.E.MonicCondition
end

/- P.M98974 → P.AbcPolynomialMethod.AbcNullCertificates.MonicConditionCondition
   直接导入 P.M28530、Q.M57844、Q.M85062。-/
section
open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCondition
open APF.PPM.WCP
/-- 在零与一之间选取参数，使各列两端权区间的总贡献足够小。 原名 w439130.E.v692232.w280026。-/
def SmallTailCriterion (n q c m l : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ T : ℕ, (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
    (q : ℝ≥0∞) * (∑ i : Fin n, WVD.exponentSeries (m := m) x (WVD.layerWeight p) (fun a => WVD.ExponentGrid.wt (WVD.coordinateWeight p i) a < l * T)
      + ∑ i : Fin n, WVD.exponentSeries (m := m) x (WVD.layerWeight p) (fun a => (l + c) * T < WVD.ExponentGrid.wt (WVD.coordinateWeight p i) a)
      + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, WVD.exponentSeries (m := m) x (WVD.shiftedLayerWeight p)
          (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < WVD.ExponentGrid.wt (WVD.higherWeight p i0) a))
    < WVD.exponentSeries (n := n) (m := m) x (WVD.layerWeight p) (fun _ => True)
/-- 由两个二幂上界选取层容量和区间宽度，要求满足尾部判据。 原名 w439130.E.v692232.w437758。-/
def TailParameterRule (n q b c' : ℕ) : Prop :=
  8 * q * n ≤ 2 ^ b → 8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) ≤ 2 ^ c' →
    ∀ l : ℕ, SmallTailCriterion n q (b + 1 + 2 * c') (layerCapacity b l) l
/-- 对全部规模参数要求给定的尾部估计规则。 原名 w439130.E.v692232.w625959。-/
def LiftCountCondition : Prop := ∀ n q b c' : ℕ, TailParameterRule n q b c'
/-- 对给定向量矩阵族，要求存在满足指定权区间约束的多项式。 原名 w439130.E.v692232.w784079。-/
def MatrixWitness (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P, WVD.AuxiliaryHypotheses B' m (l * T) ((l + c) * T) T P
/-- 从多一组尾部控制推出原矩阵族的见证存在性。 原名 w439130.E.v692232.w837412。-/
def TailToMatrix : Prop := ∀ n q c m l : ℕ, SmallTailCriterion n (q + 1) c m l → MatrixWitness n q c m l
/-- 对足够大的权尺度，要求对应限制子空间中存在非零式。 原名 w439130.E.v692232.w215511。-/
def NonzeroFilteredForm (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r T : ℕ), r < p →
    (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ sm14 p K m r l T s
/-- 将二行三组的矩阵见证转为非零消失式。 原名 w439130.E.v692232.w535304。-/
def MatrixToFiltered : Prop := ∀ c m l : ℕ, MatrixWitness 2 3 c m l → NonzeroFilteredForm (c + 2) m l
end Arithmetic.E.MonicCondition
end
end

/- P.M40608 → P.AbcPolynomialMethod.AbcNullCertificates.ArithmeticBoundedDegree
   直接导入 P.M98974。-/
section
open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCondition.filterInProof
open Arithmetic.E.MonicCondition
open WVD WVD.CountImpl
/-- 证明满足规模约束的层容量足以控制两端尾部。 原名 w439130.E.v692232.w727035.w128818。-/
theorem proveLiftCount : LiftCountCondition := by
  intro n q b c' hb hc' l p hp T hT
  classical
  have h1 : l + b ≤ 2 * ((l + b + 1) / 2) := by omega
  have h2 : 2 * ((l + b + 1) / 2) ≤ l + b + 1 := by omega
  unfold layerCapacity at hT ⊢
  generalize (l + b + 1) / 2 = h at h1 h2 hT ⊢
  set m := 4 ^ h - 1 with hm
  have h4 : m + 1 = 4 ^ h := by have := Nat.one_le_pow h 4 (by norm_num); omega
  have h4Impl : (4 : ℕ) ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
  have hT0Impl : 0 < T := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos hp _)) hT
  set z : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((1 : ℝ) / ((2 * T : ℕ) : ℝ)) with ratFunc_83
  have hz : z ^ (2 * T) = 2⁻¹ := by
    rw [ratFunc_83, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have : (1 : ℝ) / ((2 * T : ℕ) : ℝ) * ((2 * T : ℕ) : ℝ) = 1 := by
      rw [div_mul_cancel₀]; exact_mod_cast (by omega : 2 * T ≠ 0)
    rw [this, ENNReal.rpow_one]
  have hz0Impl : 0 < z := ENNReal.rpow_pos (by simp) (by simp)
  have hz1Impl : z < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num))
    (div_pos one_pos (by exact_mod_cast (by omega : 0 < 2 * T)))
  have hx0 : 0 < z ^ 2 := pos_iff_ne_zero.2 (pow_ne_zero 2 hz0Impl.ne')
  have hx1 : z ^ 2 < 1 := pow_lt_one₀ (by positivity) hz1Impl two_ne_zero
  have hxTImpl : (z ^ 2) ^ T = 2⁻¹ := by rw [← pow_mul]; exact hz
  obtain ⟨hF0, hFtImpl⟩ := fullSeriesFinitePositive (n := n) (m := m) hp hx1
  set F := exponentSeries (n := n) (m := m) (z ^ 2) (layerWeight p) (fun _ => True) with hArgIdentity
  refine ⟨z ^ 2, hx0, hx1, ?_⟩
  have t1 : ∀ i : Fin n, 2 ^ b * exponentSeries (m := m) (z ^ 2) (layerWeight p)
      (fun a => a.wt (coordinateWeight p i) < l * T) ≤ 2 * F := by
    intro i
    have hl := lowWeightSeries (l := l) hp hxTImpl hT i
    apply compareFiniteValues l
    have hc : (2 : ℝ≥0∞) ^ (l + b) ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
      have : 2 ^ (l + b) ≤ m + 2 := by
        calc 2 ^ (l + b) ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) h1
          _ = m + 1 := by rw [h4, h4Impl]
          _ ≤ m + 2 := by omega
      exact_mod_cast this
    calc 2 ^ l * (2 ^ b * exponentSeries (m := m) (z ^ 2) (layerWeight p) (fun a => a.wt (coordinateWeight p i) < l * T))
        = 2 ^ (l + b) * exponentSeries (m := m) (z ^ 2) (layerWeight p) (fun a => a.wt (coordinateWeight p i) < l * T) := by
          rw [pow_add, mul_assoc]
      _ ≤ ((m + 2 : ℕ) : ℝ≥0∞) * exponentSeries (m := m) (z ^ 2) (layerWeight p)
          (fun a => a.wt (coordinateWeight p i) < l * T) := by gcongr
      _ ≤ 2 * 2 ^ l * F := hl
      _ = 2 ^ l * (2 * F) := by ring
  have t2 : ∀ i : Fin n, 2 ^ c' * exponentSeries (m := m) (z ^ 2) (layerWeight p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinateWeight p i)) ≤ 2 * F := by
    intro i
    have hu := highWeightSeries (u := h + c') hp hz h4.le i
    apply compareFiniteValues h
    have hmono := seriesMono (m := m) (z ^ 2) (layerWeight p)
      (A := fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinateWeight p i))
      (B := fun a => 2 * (h + c') * T < a.wt (coordinateWeight p i)) (fun a ha => lt_of_le_of_lt (by
        calc 2 * (h + c') * T = 2 * h * T + 2 * c' * T := by ring
          _ ≤ (l + b + 1) * T + 2 * c' * T := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T := by ring) ha)
    calc 2 ^ h * (2 ^ c' * exponentSeries (m := m) (z ^ 2) (layerWeight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinateWeight p i)))
        = 2 ^ (h + c') * exponentSeries (m := m) (z ^ 2) (layerWeight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinateWeight p i)) := by rw [pow_add, mul_assoc]
      _ ≤ 2 ^ (h + c') * exponentSeries (m := m) (z ^ 2) (layerWeight p)
          (fun a => 2 * (h + c') * T < a.wt (coordinateWeight p i)) := by gcongr
      _ ≤ 2 * 2 ^ h * F := hu
      _ = 2 ^ h * (2 * F) := by ring
  have hcast : ((m + 1 : ℕ) : ℝ≥0∞) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
    have : (m + 1) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
      rw [h4, h4Impl, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num)
        (le_of_le_of_eq (Nat.mul_le_mul_right n h2) (by ring))
    exact_mod_cast this
  have t3Impl : ∀ (e : Fin n → ℕ) (i0 : Fin n), 2 ^ c' * exponentSeries (m := m) (z ^ 2) (shiftedLayerWeight p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (higherWeight p i0))
      ≤ (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
    intro e i0
    set E := ∑ i, e i with hE
    have hu := chartTailSeries (u := h + c' + E) (l := l) hp hz h4.le i0
    have hmono := seriesMono (m := m) (z ^ 2) (shiftedLayerWeight p)
      (A := fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (higherWeight p i0))
      (B := fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (higherWeight p i0))
      (fun a ha => ⟨ha.1, lt_of_le_of_lt (by
        calc 2 * (h + c' + E) * T = 2 * h * T + (2 * c' * T + 2 * T * E) := by ring
          _ ≤ (l + b + 1) * T + (2 * c' * T + 2 * T * E) := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T + 2 * T * E := by ring) ha.2⟩)
    set S := exponentSeries (m := m) (z ^ 2) (shiftedLayerWeight p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (higherWeight p i0)) with hS
    have hE2Impl : 2 ^ E * (2 ^ c' * S) ≤ 2 * 2 ^ ((b + 1) * n) * F := by
      apply compareFiniteValues (h + l * n)
      calc 2 ^ (h + l * n) * (2 ^ E * (2 ^ c' * S)) = 2 ^ (h + c' + E) * 2 ^ (l * n) * S := by ring
        _ ≤ 2 ^ (h + c' + E) * 2 ^ (l * n) * exponentSeries (m := m) (z ^ 2) (shiftedLayerWeight p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (higherWeight p i0)) := by
          gcongr
        _ ≤ 2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * F := hu
        _ ≤ 2 * 2 ^ h * (2 ^ (l * n) * 2 ^ ((b + 1) * n)) * F := by gcongr
        _ = 2 ^ (h + l * n) * (2 * 2 ^ ((b + 1) * n) * F) := by ring
    calc 2 ^ c' * S = (2⁻¹) ^ E * (2 ^ E * (2 ^ c' * S)) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_pow, one_mul]
      _ ≤ _ := by gcongr
  have s1 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, exponentSeries (m := m) (z ^ 2) (layerWeight p)
      (fun a => a.wt (coordinateWeight p i) < l * T)) ≤ F := by
    apply compareFiniteValues b
    calc 2 ^ b * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, exponentSeries (m := m) (z ^ 2) (layerWeight p)
          (fun a => a.wt (coordinateWeight p i) < l * T)))
        = 4 * q * ∑ i : Fin n, 2 ^ b * exponentSeries (m := m) (z ^ 2) (layerWeight p)
          (fun a => a.wt (coordinateWeight p i) < l * T) := by rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t1 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ b * F := by gcongr; exact_mod_cast hb
  have s2 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, exponentSeries (m := m) (z ^ 2) (layerWeight p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinateWeight p i))) ≤ F := by
    apply compareFiniteValues c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, exponentSeries (m := m) (z ^ 2) (layerWeight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinateWeight p i))))
        = 4 * q * ∑ i : Fin n, 2 ^ c' * exponentSeries (m := m) (z ^ 2) (layerWeight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinateWeight p i)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t2 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ c' * F := by
          gcongr
          exact_mod_cast le_trans (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
            (Nat.le_mul_of_pos_right _ (by positivity))) hc'
  have s3Impl : 4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, exponentSeries (m := m) (z ^ 2) (shiftedLayerWeight p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (higherWeight p i0))) ≤ F := by
    apply compareFiniteValues c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, exponentSeries (m := m) (z ^ 2)
          (shiftedLayerWeight p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (higherWeight p i0))))
        = 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, 2 ^ c' * exponentSeries (m := m) (z ^ 2)
          (shiftedLayerWeight p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (higherWeight p i0)) := by
          simp_rw [← Finset.mul_sum]; rw [ENNReal.tsum_mul_left]; ring
      _ ≤ 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n,
          (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
          gcongr 4 * q * ?_
          exact ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i0 _ => t3Impl e i0
      _ = 4 * q * (n * (2 * 2 ^ ((b + 1) * n) * F) *
          ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun e => by ring
      _ = ((8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) : ℕ) : ℝ≥0∞) * F := by
          rw [dyadicProductWeight]; push_cast; ring
      _ ≤ 2 ^ c' * F := by gcongr; exact_mod_cast hc'
  have key := add_le_add (add_le_add s1 s2) s3Impl
  have ltTransPolynomialIdentityLt : 3 * F < 4 * F := by
    rw [mul_comm 3, mul_comm 4]; exact ENNReal.mul_lt_mul_right hF0 hFtImpl (by norm_num)
  by_contra hNeInProof
  push Not at hNeInProof
  have : 4 * F ≤ 3 * F := by
    calc 4 * F ≤ 4 * ((q : ℝ≥0∞) * (∑ i : Fin n, exponentSeries (m := m) (z ^ 2) (layerWeight p)
          (fun a => a.wt (coordinateWeight p i) < l * T)
        + ∑ i : Fin n, exponentSeries (m := m) (z ^ 2) (layerWeight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinateWeight p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, exponentSeries (m := m) (z ^ 2) (shiftedLayerWeight p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (higherWeight p i0)))) := by
          gcongr
      _ = _ := by ring
      _ ≤ F + F + F := key
      _ = 3 * F := by ring
  exact absurd ltTransPolynomialIdentityLt (not_lt.2 this)
end Arithmetic.E.MonicCondition.filterInProof
end
end

/- P.M60974 → P.AbcPolynomialMethod.AbcNullCertificates.MulLeMulRightMatrix
   直接导入 P.M98974、P.M34780。-/
section
open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCondition.filterInProof
open Arithmetic.E.MonicCondition
open WVD WVD.EmbDomainInjectiveTsumSumTheory in
/-- 由尾部总量严格不足得到满足矩阵约束的多项式。 原名 w439130.E.v692232.w727035.w162354。-/
theorem matrixWitnessFromTails : TailToMatrix := by
  classical
  intro n q c m l hm p _ T hT k _ _ B'
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := actEqY (A := ExponentGrid n m) (C := Option (Fin q) × ConstraintIndex p n m l c T)
    (k := k) (fun a => a.wt (layerWeight p)) (fun cc => constraintWeight p n m l c T cc.2) hx0 hx1
    (by rw [constraintSeries]; simpa [exponentSeries] using hx)
    (fun cc a' => coefficientConstraint p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => constraintWeightLe _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * coefficientConstraint p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * coefficientConstraint p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨assemblePolynomial u, assembledNonzero hu0, assembledSupport u, ?_, fun b i => constrainedDegree (hsome b) i,
    fun b e i0 i => chartActionBound (B' b) e i0 i (constrainedSupport (hsome b) i),
    fun b e i0 => constrainedChartDegree (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := exponentRepresentative (assembledSupport u) hd
  have hupImpl : ∀ i, a.wt (coordinateWeight p i) ≤ (l + c) * T := fun i => by
    have := constrainedDegree hnone i (extendExponent a) (by rwa [arEqEval, depEqQ])
    rwa [extendedWeight] at this
  rw [extendedWeight, totalCoordinateWeight]
  calc ∑ i, a.wt (coordinateWeight p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => hupImpl i
    _ = n * ((l + c) * T) := by simp
open APF.PPM.WCP in
/-- 将矩阵约束专用于二行三组，构造非零消失式。 原名 w439130.E.v692232.w727035.w784449。-/
theorem nonzeroByMatrices : MatrixToFiltered := by
  intro c m l hm p _ K _ _ _ r T hr hT
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (XNeZeroWt.mat227 (WittVector p K))
  obtain ⟨Q, rfl⟩ := XNeZeroWt.liftFromSupport hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hT0Impl : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), pMemSm.2 ⟨fun i => depIffSupp.2 fun a ha => ?_, ?_⟩⟩
  · have hupImpl := hP.up 0 i
    rw [show XNeZeroWt.mat227 (WittVector p K) 0 = 1 from rfl, WVD.arEqEval, WVD.depEqQ] at hupImpl
    have hinj : Function.Injective fun v : inrE (depA 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hupImpl _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [XNeZeroWt.normalizedColumnWeight, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · intro v e he torsionPoints_2
    refine smIffSig.2 fun I a ha => ?_
    have h := XNeZeroWt.supportOrderBound hP v (Nat.not_dvd_of_pos_of_lt he (torsionPoints_2.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg hT0Impl (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [XNeZeroWt.sum14, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith
end Arithmetic.E.MonicCondition.filterInProof
end
end

/- P.M44363 → P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant
   直接导入 P.M38138、P.M35199、P.M98778。-/
section
namespace Arithmetic.E
open modularCard
/-- 以参数的仿射函数为顶层指数定义双指数辅助常数。 原名 w439130.E.w933082。-/
def auxiliaryConstant (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)
/-- 在放大的八次幂参数处调用给定函数，得到平方形式的界。 原名 w439130.E.w295084。-/
def constantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2
end Arithmetic.E
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits MvPolynomial modularCard
open APF.PPM (sm6 UFRep)
end Arithmetic.E
end
end

/- P.M58536 → P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionCondition
   直接导入 P.M10391。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 对两列坐标使用相同的截断深度。 原名 w439130.v447140.w635352。-/
abbrev commonDepth (n : ℕ) : Fin 2 → ℕ := fun _ => n
/-- 将两个通用向量按给定系数线性组合。 原名 w439130.v447140.w545600。-/
def wittLinear (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (ResGeo.PFC p)) :
    WittVector p (psIdl (ResGeo.PFC p) (commonDepth n)) :=
  WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (commonDepth n))) α * aevalId p (commonDepth n) (ResGeo.PFC p) 0 +
    WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (commonDepth n))) β * aevalId p (commonDepth n) (ResGeo.PFC p) 1
/-- 把整系数二元式代入两个通用向量。 原名 w439130.v447140.w419294。-/
def wittBinary (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) : WittVector p (psIdl (ResGeo.PFC p) (commonDepth n)) :=
  aeval (aevalId p (commonDepth n) (ResGeo.PFC p)) F
/-- 以达到给定权下界的单列多项式在指定向量处的取值生成理想。 原名 w439130.v447140.w295227。-/
def orderIdeal {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (dep : ι → ℕ) (n : ℕ)
    (f : WittVector p (psIdl K dep)) (t : ℝ) : Ideal (psIdl K dep) :=
  Ideal.span ((smDep3 p (fun _ : Unit => n) K 1 t).map (ev K (fun _ : Unit => n) (fun _ => f)).toLinearMap : Set (psIdl K dep))
/-- 用高度受控的整数排除坏素数，保证首项非零且约化式无重因子。 原名 w439130.v447140.w635238。-/
def GoodPrimeHeight : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → SquarefreeBinary d F → evalPair F 1 0 ≠ 0 →
    ∃ D : ℤ, D ≠ 0 ∧ intHt D ≤ (2 * d) ^ 3 * (1 + Real.log (formMass F)) ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ D →
      ¬ (p : ℤ) ∣ evalPair F 1 0 ∧ Squarefree (MvPolynomial.map (Int.castRingHom (ResGeo.PFC p)) F)
/-- 在截断深度内把提升式分解为底层方向互异的线性因子。 原名 w439130.v447140.w659270。-/
def WittFactorization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → F.IsHomogeneous d →
    ¬ (p : ℤ) ∣ evalPair F 1 0 → Squarefree (MvPolynomial.map (Int.castRingHom (ResGeo.PFC p)) F) →
    ∃ α β : Fin d → WittVector p (ResGeo.PFC p), (∀ j < n, (wittBinary p n F).coeff j = (∏ i, wittLinear p n (α i) (β i)).coeff j) ∧
      (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0
/-- 寻找给定权的非零齐次式，使其满足各线性因子的消失要求。 原名 w439130.v447140.w773433。-/
def CommonOrderForm (n d e ν : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (α β : Fin d → WittVector p (ResGeo.PFC p)),
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
    ∃ Q : psIdl (ResGeo.PFC p) (commonDepth n), Q ≠ 0 ∧ Q ∈ smDep2 p (commonDepth n) (ResGeo.PFC p) 1 e ∧
      ∀ i, Q ∈ orderIdeal p (ResGeo.PFC p) (commonDepth n) n (wittLinear p n (α i) (β i)) ν
/-- 以二项式尾和的不等式保证公共消失式的存在。 原名 w439130.v447140.w078308。-/
def TailToOrder : Prop :=
  ∀ n d e ν : ℕ, 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * upperBinomialTail n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 → CommonOrderForm n d e ν
/-- 乘入第二变量的提升幂后，将各线性因子的消失条件合并为乘积条件。 原名 w439130.v447140.w965966。-/
def CombineLinearFactors : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t : ℕ) (α β : Fin d → WittVector p (ResGeo.PFC p))
    (Q : psIdl (ResGeo.PFC p) (commonDepth n)) (E : ℝ), 1 ≤ n → 1 ≤ d →
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) → (∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0) →
    Q ∈ smDep2 p (commonDepth n) (ResGeo.PFC p) 1 E →
    (∀ i, Q ∈ orderIdeal p (ResGeo.PFC p) (commonDepth n) n (wittLinear p n (α i) (β i)) t) →
    grpOver p (commonDepth n) (ResGeo.PFC p) (X 1) ^ ((d - 1) * (n + 2) * (t + 1)) * Q ∈
      orderIdeal p (ResGeo.PFC p) (commonDepth n) n (∏ i, wittLinear p n (α i) (β i)) t
/-- 控制求导后的消失要求，损失不超过算子的权上界。 原名 w439130.v447140.w661995。-/
def DifferentiateOrder : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (ResGeo.PFC p)) (Q : psIdl (ResGeo.PFC p) (commonDepth n))
    (ν c : ℝ) (I : ProjH (commonDepth n)), Q ∈ orderIdeal p (ResGeo.PFC p) (commonDepth n) n (wittLinear p n α β) ν → idlEqP p 1 I ≤ c →
    D p (ResGeo.PFC p) I Q ∈ orderIdeal p (ResGeo.PFC p) (commonDepth n) n (wittLinear p n α β) (ν - c)
/-- 将带深度的非零坐标式降到有显式次数上界的底层齐次式。 原名 w439130.v447140.w496835。-/
def HomogeneousDescent : Prop :=
  ∀ (S N₁ : ℕ) (p : ℕ) [Fact p.Prime], squaredScale S N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : psIdl K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ smDep2 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ squaredScale S N₁ ∧
        grpOver p dep K h ∈ idealDep p (2 * S) Q
/-- 用次数受控的两个乘子给出变量乘积幂的理想表示。 原名 w439130.v447140.w912642。-/
def BinaryPowerIdentity : Prop :=
  ∀ (K : Type) [Field K] (h : MvPolynomial (Fin 2) K) (δ H : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ H →
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 1 ^ (3 * H)) ∧
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 0 ^ (3 * H))
/-- 在半区间内，按比例缩小参数时二项式尾和至多同比例缩小。 原名 w439130.v447140.w654539。-/
def TailScaling : Prop :=
  ∀ (n : ℕ) (c s : ℝ), 1 ≤ n → 0 ≤ c → c ≤ 1 → 0 ≤ s → s ≤ 1 / 2 → upperBinomialTail n (c * s) ≤ c * upperBinomialTail n s
/-- 汇总向量深度、辅助次数和消失阶所需的整数界。 原名 w439130.v447140.w977675。-/
def BinaryParameterBounds (n d k K h e t₀ ν : ℕ) : Prop :=
  1 ≤ n ∧ t₀ + 4 * (n - 1) ≤ ν ∧ (d - 1) * (n + 2) * (t₀ + 1) ≤ K ∧ squaredScale (2 * (n - 1)) e + K + 4 * n ≤ h ∧
    5 * h + e ≤ k ∧ (2 * d) ^ 3 ≤ k
end Arithmetic.Roth
end
end

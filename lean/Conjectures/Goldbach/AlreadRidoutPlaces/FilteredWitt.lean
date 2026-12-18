import Mathlib
import Conjectures.Goldbach.AlreadRationalRadical.WeightedWittCoordinates

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 对 Witt 坐标定义权重，研究辅助多项式的中心及相应的滤过。 -/

/- Q.M32042 → Q.WittVectorsAndTensors.FilteredWittVectors.MulCompatibleAddSubgroups
   直接导入 Q.M94296。-/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
/-- 只在指定坐标保留以 p 的层数次幂为权的次数。 原名 w548559.w587820。-/
def coordinateWeight (p : ℕ) {n : ℕ} (i : Fin n) (v : V n) : ℕ := if v.1 = i then p ^ v.2 else 0
/-- 只计指定坐标的正层权重。 原名 w548559.w961203。-/
def higherWeight (p : ℕ) {n : ℕ} (i : Fin n) (v : V n) : ℕ := if v.1 = i ∧ v.2 ≠ 0 then p ^ v.2 else 0
/-- 检测指定坐标的零层位置。 原名 w548559.w579066。-/
def constantIndicator {n : ℕ} (i : Fin n) (v : V n) : ℕ := if v = (i, 0) then 1 else 0
/-- 将 p 的层数次幂乘以层数加一。 原名 w548559.w544706。-/
def layerWeight (p : ℕ) {n : ℕ} (v : V n) : ℕ := (v.2 + 1) * p ^ v.2
/-- 零层赋权一，其余层将层数乘以对应素数幂。 原名 w548559.w246166。-/
def shiftedLayerWeight (p : ℕ) {n : ℕ} (v : V n) : ℕ := if v.2 = 0 then 1 else v.2 * p ^ v.2
section Witt
variable (p : ℕ) [Fact p.Prime] {n : ℕ}
/-- 将 Teichmüller 代表与修正后的高层向量相乘。 原名 w548559.w667821。-/
def wittChart {S : Type*} [CommRing S] (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector p S :=
  WittVector.teichmuller p (y (i, 0)) * wittVec7 p (fun j => y (i0, j)) ^ e i *
    (if i = i0 then 1 else wittVec7 p fun j => y (i, j))
/-- 汇集辅助多项式在截断层和矩阵作用下的限制。 原名 w548559.v052606。-/
structure AuxiliaryHypotheses {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] {β : Type*}
    (B' : β → Matrix (Fin n) (Fin n) (WittVector p k)) (m μ₁ μ₂ T : ℕ)
    (P : MvPolynomial (V n) k) : Prop where
  ne : P ≠ 0
  supp : P ∈ supported k {v : V n | v.2 ≤ m}
  deg : PolyH (dep15 p) (n * μ₂) P
  up : ∀ b i, PolyH (coordinateWeight p i) μ₂ (ev k (arActA (B' b) (aevalId p k)) P)
  lo : ∀ b e i0 i, SuppFinsupp (constantIndicator i) μ₁
    (ev k (arActA (B' b) (wittChart p e i0 (X : V n → MvPolynomial (V n) k))) P)
  pole : ∀ b e i0, PolyH (higherWeight p i0) (μ₂ + 2 * T * ∑ i, e i)
    (ev k (arActA (B' b) (wittChart p e i0 (X : V n → MvPolynomial (V n) k))) P)
end Witt
section Abstract
variable {σ α k : Type*} [CommRing k]
end Abstract
section Count
/-- 用有限坐标和最大层数索引单项式的指数表。 原名 w548559.v174850。-/
abbrev ExponentGrid (n m : ℕ) := Fin n × Fin (m + 1) → ℕ
/-- 用变量权重对指数表求加权和。 原名 w548559.v174850.wt。-/
def ExponentGrid.wt {n m : ℕ} (w : V n → ℕ) (a : ExponentGrid n m) : ℕ := ∑ v, a v * w (v.1, v.2.val)
open Classical in
/-- 按指定位权累加满足条件的指数表对应的非负项。 原名 w548559.v296260。-/
def exponentSeries {n m : ℕ} (x : ℝ≥0∞) (w : V n → ℕ) (A : ExponentGrid n m → Prop) : ℝ≥0∞ :=
  ∑' a : ExponentGrid n m, if A a then x ^ a.wt w else 0
end Count
end WVD
end
end

/- Q.M15210 → Q.WittVectorsAndTensors.FilteredWittVectors.AddGeMul
   直接导入 Q.M32042。-/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
namespace MatZeroLocus
/-- 将有限维自然数向量的几何级数分解为单变量级数的乘积。 原名 w548559.w207321.w320817。-/
theorem geometricProductFin (n : ℕ) (r : Fin n → ℝ≥0∞) :
    ∑' a : Fin n → ℕ, ∏ v, r v ^ a v = ∏ v, (1 - r v)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ => ℕ)).tsum_eq, ENNReal.tsum_prod', Fin.prod_univ_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, ih (fun j => r j.succ), ENNReal.tsum_mul_right,
      ENNReal.tsum_geometric]
/-- 每项不大于一，故等比部分和不超过项数。 原名 w548559.w207321.v965844。-/
theorem partialSumLeLength (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (α : ℕ) :
    ∑ i ∈ Finset.range α, t ^ i ≤ α := by
  have : ∀ i ∈ Finset.range α, t ^ i ≤ 1 := fun i _ => pow_le_one₀ h0 h1
  have h := Finset.sum_le_card_nsmul _ _ _ this
  simpa [nsmul_eq_mul] using h
/-- 通过比较两段等比和来比较两个幂的余量。 原名 w548559.w207321.w179169。-/
theorem scaledPowerDifference (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (α β : ℕ) :
    (β : ℝ) * t ^ β * (1 - t ^ α) ≤ α * (1 - t ^ β) := by
  rw [← mul_neg_geom_sum, ← mul_neg_geom_sum]
  have ha := partialSumLeLength t h0 h1 α
  have hb := powLeRange3 t h0 h1 β
  have h2 : 0 ≤ 1 - t := by linarith
  have h3 : 0 ≤ (β : ℝ) * t ^ β := by positivity
  have h4 : 0 ≤ (α : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left ha (mul_nonneg h3 h2),
    mul_le_mul_of_nonneg_left hb (mul_nonneg h4 h2)]
/-- 有限值的幂可先映到实数取幂，再嵌回非负扩展实数。 原名 w548559.w207321.v795506。-/
theorem powerViaReal {x : ℝ≥0∞} (hx : x < 1) (k : ℕ) : x ^ k = ENNReal.ofReal (x.toReal ^ k) := by
  have hxt : x ≠ ⊤ := (hx.trans ENNReal.one_lt_top).ne
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hxt]
end MatZeroLocus
open MatZeroLocus
/-- 把几何乘积公式推广到任意有限指标类型。 原名 w548559.w109562。-/
theorem geometricProduct {ι : Type*} [Fintype ι] (r : ι → ℝ≥0∞) :
    ∑' a : ι → ℕ, ∏ v, r v ^ a v = ∏ v, (1 - r v)⁻¹ := by
  classical
  set e := Fintype.equivFin ι
  have h := geometricProductFin (Fintype.card ι) (fun j => r (e.symm j))
  rw [← (Equiv.arrowCongr e (Equiv.refl ℕ)).symm.tsum_eq]
  have h2 : ∏ v, (1 - r v)⁻¹ = ∏ j, (1 - r (e.symm j))⁻¹ :=
    Fintype.prod_equiv e _ _ (fun v => by simp)
  rw [h2, ← h]
  congr 1; funext c
  exact Fintype.prod_equiv e _ _ (fun v => by simp [Equiv.arrowCongr])
/-- 取无约束条件，将指数表级数化为几何因子乘积。 原名 w548559.w077335。-/
theorem fullSeriesProduct {n m : ℕ} (x : ℝ≥0∞) (w : V n → ℕ) :
    exponentSeries (m := m) x w (fun _ => True) = ∏ v : Fin n × Fin (m + 1), (1 - x ^ w (v.1, v.2.val))⁻¹ := by
  rw [← geometricProduct]
  simp only [exponentSeries, if_true, ExponentGrid.wt]
  congr 1; funext a
  rw [← Finset.prod_pow_eq_pow_sum]
  congr 1; funext v
  rw [← pow_mul, mul_comm]
/-- 比较两个步长处的等比级数和及其加权首项。 原名 w548559.w604346。-/
theorem compareGeometricRatios {x : ℝ≥0∞} (hx : x < 1) {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) :
    (β : ℝ≥0∞) * x ^ β * (1 - x ^ β)⁻¹ ≤ α * (1 - x ^ α)⁻¹ := by
  have ht0Impl : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  have ht1Impl := toRealLtOne hx
  rw [powEqReal2 hx hβ, powEqReal2 hx hα, powerViaReal hx, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_natCast (α : ℕ), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hb : 0 < 1 - x.toReal ^ β := by have := pow_lt_one₀ ht0Impl ht1Impl hβ.ne'; linarith
  have ha : 0 < 1 - x.toReal ^ α := by have := pow_lt_one₀ ht0Impl ht1Impl hα.ne'; linarith
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hb ha]
  exact scaledPowerDifference _ ht0Impl ht1Impl.le α β
/-- 将坐标次数偏小的项嵌入全体指数表，控制其级数。 原名 w548559.w456075。-/
theorem lowWeightSeries {n m p T l : ℕ} (hp : 0 < p) {x : ℝ≥0∞} (hx : x ^ T = 2⁻¹)
    (hT : (m + 1) * (m + 2) * p ^ m ≤ T) (i : Fin n) :
    ((m + 2 : ℕ) : ℝ≥0∞) * exponentSeries (m := m) x (layerWeight p) (fun a => a.wt (coordinateWeight p i) < l * T) ≤
      2 * 2 ^ l * exponentSeries (n := n) (m := m) x (layerWeight p) (fun _ => True) := by
  classical
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hx1 : x < 1 := by
    by_contra h
    push Not at h
    have h1 := one_le_pow₀ (n := T) h
    rw [hx] at h1
    exact absurd h1 (not_le.2 (ENNReal.inv_lt_one.2 (by norm_num : (1 : ℝ≥0∞) < 2)))
  have step1A : exponentSeries (m := m) x (layerWeight p) (fun a => a.wt (coordinateWeight p i) < l * T) ≤
      2 ^ l * exponentSeries (m := m) x (fun v => layerWeight p v + coordinateWeight p i v) (fun _ => True) := by
    simp only [exponentSeries, if_true]
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun a => ?_
    split_ifs with h
    · have hwt : a.wt (fun v => layerWeight p v + coordinateWeight p i v) = a.wt (layerWeight p) + a.wt (coordinateWeight p i) := by
        simp only [ExponentGrid.wt, mul_add, Finset.sum_add_distrib]
      have honeImpl : (1 : ℝ≥0∞) ≤ x ^ a.wt (coordinateWeight p i) * 2 ^ l := by
        calc (1 : ℝ≥0∞) = x ^ (l * T) * 2 ^ l := by
              rw [mul_comm l T, pow_mul, hx, ← ENNReal.inv_pow,
                ENNReal.inv_mul_cancel (pow_ne_zero _ two_ne_zero)
                  (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
          _ ≤ x ^ a.wt (coordinateWeight p i) * 2 ^ l :=
              mul_le_mul_left (pow_le_pow_of_le_one zero_le hx1.le h.le) _
      calc x ^ a.wt (layerWeight p) = x ^ a.wt (layerWeight p) * 1 := (mul_one _).symm
        _ ≤ x ^ a.wt (layerWeight p) * (x ^ a.wt (coordinateWeight p i) * 2 ^ l) := by gcongr
        _ = 2 ^ l * x ^ a.wt (fun v => layerWeight p v + coordinateWeight p i v) := by rw [hwt, pow_add]; ring
    · exact zero_le
  have hf : ∀ v : Fin n × Fin (m + 1),
      ((if v.1 = i then v.2.val + 2 else 1 : ℕ) : ℝ≥0∞) *
        x ^ (if v.1 = i then (v.2.val + 2) * p ^ v.2.val else 0) *
        (1 - x ^ (layerWeight p (v.1, v.2.val) + coordinateWeight p i (v.1, v.2.val)))⁻¹ ≤
      ((if v.1 = i then v.2.val + 1 else 1 : ℕ) : ℝ≥0∞) * (1 - x ^ layerWeight p (v.1, v.2.val))⁻¹ := by
    rintro ⟨i', j⟩
    by_cases hi : i' = i
    · subst hi
      simp only [layerWeight, coordinateWeight, ↓reduceIte]
      have hpj : 0 < p ^ (j : ℕ) := pow_pos hp _
      have hg := compareGeometricRatios hx1 (α := (j + 1) * p ^ (j : ℕ)) (β := (j + 2) * p ^ (j : ℕ))
        (by positivity) (by positivity)
      have heq : (j.val + 1) * p ^ j.val + p ^ j.val = (j.val + 2) * p ^ j.val := by ring
      rw [heq]
      push_cast at hg ⊢
      have hp0 : (p : ℝ≥0∞) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
      have hptImpl : (p : ℝ≥0∞) ^ (j : ℕ) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
      rw [← ENNReal.mul_le_mul_iff_right hp0 hptImpl]
      convert hg using 1 <;> ring
    · simp [hi, coordinateWeight]
  have hprodImpl := Finset.prod_le_prod (fun v (_ : v ∈ Finset.univ) => hf v)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Nat.cast_prod, ← Nat.cast_prod] at hprodImpl
  have hC : ∀ c : ℕ, ∏ v : Fin n × Fin (m + 1), (if v.1 = i then v.2.val + c else 1) =
      ∏ k ∈ Finset.range (m + 1), (k + c) := by
    intro c
    rw [Fintype.prod_prod_type]
    have : ∀ i' : Fin n, ∏ j : Fin (m + 1), (if i' = i then j.val + c else 1) =
        if i' = i then ∏ j : Fin (m + 1), (j.val + c) else 1 := by
      intro i'; split_ifs <;> simp
    rw [Finset.prod_congr rfl (fun i' _ => this i'), Finset.prod_ite_eq' Finset.univ i]
    simp [Fin.prod_univ_eq_prod_range (fun k => k + c)]
  have hRangeEqFactorial : ∀ N : ℕ, ∏ k ∈ Finset.range N, (k + 2) = (N + 1).factorial := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ (N + 1)]; ring
  have hfac2 : ∏ k ∈ Finset.range (m + 1), (k + 2) = (m + 2).factorial := hRangeEqFactorial (m + 1)
  rw [hC 2, hC 1, hfac2, Finset.prod_range_add_one_eq_factorial] at hprodImpl
  have hE : ∑ v : Fin n × Fin (m + 1), (if v.1 = i then (v.2.val + 2) * p ^ v.2.val else 0) ≤ T := by
    rw [Fintype.sum_prod_type]
    have : ∀ i' : Fin n, ∑ j : Fin (m + 1), (if i' = i then (j.val + 2) * p ^ j.val else 0) =
        if i' = i then ∑ j : Fin (m + 1), (j.val + 2) * p ^ j.val else 0 := by
      intro i'; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun i' _ => this i'), Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, if_true]
    calc ∑ j : Fin (m + 1), (j.val + 2) * p ^ j.val ≤ ∑ _j : Fin (m + 1), (m + 2) * p ^ m :=
          Finset.sum_le_sum fun j _ => by
            have := j.isLt
            exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hp (by omega))
      _ = (m + 1) * (m + 2) * p ^ m := by simp [Finset.sum_const]; ring
      _ ≤ T := hT
  have hxE : 2⁻¹ ≤ x ^ ∑ v : Fin n × Fin (m + 1),
      (if v.1 = i then (v.2.val + 2) * p ^ v.2.val else 0) :=
    hx ▸ pow_le_pow_of_le_one zero_le hx1.le hE
  have hfac : (m + 2).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ (m + 1)
  have hF0 : ((m + 1).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hFtImpl : ((m + 1).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  set InrGtCondition := ∏ v : Fin n × Fin (m + 1), (1 - x ^ (layerWeight p (v.1, v.2.val) + coordinateWeight p i (v.1, v.2.val)))⁻¹
  set PB := ∏ v : Fin n × Fin (m + 1), (1 - x ^ layerWeight p (v.1, v.2.val))⁻¹
  set oneLtTop := x ^ ∑ v : Fin n × Fin (m + 1), (if v.1 = i then (v.2.val + 2) * p ^ v.2.val else 0)
  have h3 : oneLtTop * (((m + 2 : ℕ) : ℝ≥0∞) * InrGtCondition) ≤ PB := by
    rw [← ENNReal.mul_le_mul_iff_right hF0 hFtImpl]
    calc ((m + 1).factorial : ℝ≥0∞) * (oneLtTop * (((m + 2 : ℕ) : ℝ≥0∞) * InrGtCondition)) =
        (((m + 2).factorial : ℕ) : ℝ≥0∞) * oneLtTop * InrGtCondition := by rw [hfac]; push_cast; ring
      _ ≤ _ := hprodImpl
  have key : ((m + 2 : ℕ) : ℝ≥0∞) * InrGtCondition ≤ 2 * PB := by
    calc ((m + 2 : ℕ) : ℝ≥0∞) * InrGtCondition = 2 * (2⁻¹ * (((m + 2 : ℕ) : ℝ≥0∞) * InrGtCondition)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ 2 * PB := by
          gcongr
          calc 2⁻¹ * (((m + 2 : ℕ) : ℝ≥0∞) * InrGtCondition) ≤ oneLtTop * (((m + 2 : ℕ) : ℝ≥0∞) * InrGtCondition) := by gcongr
            _ ≤ PB := h3
  calc ((m + 2 : ℕ) : ℝ≥0∞) * exponentSeries (m := m) x (layerWeight p) (fun a => a.wt (coordinateWeight p i) < l * T)
      ≤ ((m + 2 : ℕ) : ℝ≥0∞) * (2 ^ l * exponentSeries (m := m) x (fun v => layerWeight p v + coordinateWeight p i v)
          (fun _ => True)) := by gcongr
    _ = 2 ^ l * (((m + 2 : ℕ) : ℝ≥0∞) * InrGtCondition) := by rw [fullSeriesProduct]; ring
    _ ≤ 2 ^ l * (2 * PB) := by gcongr
    _ = 2 * 2 ^ l * exponentSeries (n := n) (m := m) x (layerWeight p) (fun _ => True) := by rw [fullSeriesProduct]; ring
end WVD
end
end

/- Q.M18194 → Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WeightedTotalDegreeMemVars
   直接导入 Q.M32042。-/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
variable {σ R : Type*} [CommRing R] {w : σ → ℕ}
namespace WtEqZero
end WtEqZero
open WtEqZero
namespace WtEqZero
end WtEqZero
/-- 由加权次数刻画对应滤过的隶属关系。 原名 w548559.w335715。-/
theorem degreeFiltrationIff {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ (mvP14 R fun v => (w v : ℤ)).F N ↔ PolyH w N P := by
  rw [mvPIffSupp]
  refine forall₂_congr fun a _ => ?_
  rw [finsupp2, Nat.cast_le]
/-- 把负指标的滤过条件化为支集上指数的下界。 原名 w548559.w978790。-/
theorem negativeLevelIff {s : ℕ} {P : MvPolynomial σ R} :
    P ∈ (mvP14 R fun v => -(w v : ℤ)).F (-s) ↔ SuppFinsupp w s P := by
  rw [mvPIffSupp]
  refine forall₂_congr fun a _ => ?_
  have : Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
    rw [← finsupp2]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
  rw [this, neg_le_neg_iff, Nat.cast_le]
namespace WtEqZero
end WtEqZero
end WVD
end
end

/- Q.M56457 → Q.WittVectorsAndTensors.FilteredWittVectors.WittVector
   直接导入 Q.M15210。-/
section
noncomputable section
namespace WVD
open MvPolynomial Finset
open scoped Polynomial ENNReal
namespace ProdUnivEqProdRangeAddOneNeZeroTheory
/-- 比较连续偶数乘积的平方与相邻奇数乘积。 原名 w548559.w023155.w594090。-/
theorem evenOddSquareBound (m : ℕ) :
    (∏ j ∈ range (m + 1), (2 * j + 2)) ^ 2 ≤ 4 * (m + 1) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, prod_range_succ (fun j => 2 * j + 1), mul_pow, mul_pow]
    have key : 4 * (m + 1) * (2 * (m + 1) + 2) ^ 2 ≤ 4 * (m + 1 + 1) * (2 * (m + 1) + 1) ^ 2 := by
      ring_nf; nlinarith
    calc (∏ j ∈ range (m + 1), (2 * j + 2)) ^ 2 * (2 * (m + 1) + 2) ^ 2
        ≤ 4 * (m + 1) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 * (2 * (m + 1) + 2) ^ 2 :=
          Nat.mul_le_mul_right _ ih
      _ = (4 * (m + 1) * (2 * (m + 1) + 2) ^ 2) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := by ring
      _ ≤ (4 * (m + 1 + 1) * (2 * (m + 1) + 1) ^ 2) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 :=
          Nat.mul_le_mul_right _ key
      _ = _ := by ring
/-- 用二进制尺度放宽偶数与奇数乘积之比的平方根界。 原名 w548559.w023155.w872700。-/
theorem evenOddDyadicBound {m h : ℕ} (hh : m + 1 ≤ 4 ^ h) :
    ∏ j ∈ range (m + 1), (2 * j + 2) ≤ 2 * 2 ^ h * ∏ j ∈ range (m + 1), (2 * j + 1) := by
  rw [← Nat.pow_le_pow_iff_left two_ne_zero]
  calc _ ≤ 4 * (m + 1) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := evenOddSquareBound m
    _ ≤ 4 * 4 ^ h * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, mul_comm h 2, pow_mul]; norm_num
/-- 将前一乘积比较改成长度为 m 的形式。 原名 w548559.w023155.w578187。-/
theorem evenOddProductBound {m h : ℕ} (hh : m + 1 ≤ 4 ^ h) :
    ∏ j ∈ range m, (2 * j + 2) ≤ 2 * 2 ^ h * ∏ j ∈ range m, (2 * j + 1) := by
  rcases m with _ | m
  · have := Nat.one_le_two_pow (n := h); simp; omega
  · exact evenOddDyadicBound (by omega)
/-- 抵消相邻公共因子，得到向右平移后的偶数乘积。 原名 w548559.w023155.w531782。-/
theorem shiftedEvenProduct (m : ℕ) :
    ∏ j ∈ range m, (2 * j + 4) = (m + 1) * ∏ j ∈ range m, (2 * j + 2) := by
  induction m with
  | zero => simp
  | succ m ih => rw [prod_range_succ, prod_range_succ, ih]; ring
/-- 逐项不等式相乘，保留因子的基数次幂。 原名 w548559.w023155.w011875。-/
theorem compareProductsByFactor {ι : Type*} (s : Finset ι) (A B : ι → ℕ) (c : ℕ) (hB : ∀ j ∈ s, 0 < B j)
    (F F' : ι → ℝ≥0∞) (h : ∀ j ∈ s, (B j : ℝ≥0∞) * F' j ≤ A j * F j)
    (hc : ∏ j ∈ s, A j ≤ c * ∏ j ∈ s, B j) : ∏ j ∈ s, F' j ≤ c * ∏ j ∈ s, F j := by
  have h1 : (∏ j ∈ s, (B j : ℝ≥0∞)) * ∏ j ∈ s, F' j ≤ (∏ j ∈ s, (B j : ℝ≥0∞)) * (c * ∏ j ∈ s, F j) := by
    rw [← prod_mul_distrib]
    calc _ ≤ ∏ j ∈ s, ((A j : ℝ≥0∞) * F j) := prod_le_prod h
      _ = (∏ j ∈ s, (A j : ℝ≥0∞)) * ∏ j ∈ s, F j := prod_mul_distrib
      _ ≤ (c * ∏ j ∈ s, (B j : ℝ≥0∞)) * ∏ j ∈ s, F j := by
          gcongr; exact_mod_cast hc
      _ = _ := by ring
  have hNeInProof : (∏ j ∈ s, (B j : ℝ≥0∞)) ≠ 0 := by
    rw [prod_ne_zero_iff]; intro j hj; exact_mod_cast (hB j hj).ne'
  have hnt : (∏ j ∈ s, (B j : ℝ≥0∞)) ≠ ⊤ := ENNReal.prod_ne_top (fun j _ => ENNReal.natCast_ne_top _)
  exact (ENNReal.mul_le_mul_iff_right hNeInProof hnt).1 h1
/-- 正整数次幂等于二分之一时底数严格小于一。 原名 w548559.w023155.w557721。-/
theorem zLtOne {z : ℝ≥0∞} {T : ℕ} (hz : z ^ (2 * T) = 2⁻¹) : z < 1 := by
  by_contra hc; push Not at hc
  have : 1 ≤ z ^ (2 * T) := one_le_pow₀ hc
  rw [hz] at this
  exact absurd this (by norm_num)
/-- 清除非负分母，控制两个不同倍数的几何因子。 原名 w548559.w023155.v455516。-/
theorem compareGeometricDenominators {x : ℝ≥0∞} (hx : x < 1) {c d e : ℕ} (he : 0 < e) (hc : 0 < c) (hcd : c ≤ d) :
    (c : ℝ≥0∞) * (1 - x ^ (c * e))⁻¹ ≤ d * (1 - x ^ (d * e))⁻¹ := by
  have := powBd158 hx (α := d * e) (β := c * e) (Nat.mul_pos hc he) (Nat.mul_le_mul_right _ hcd)
  push_cast at this
  have hNeInProof : (e : ℝ≥0∞) ≠ 0 := by exact_mod_cast he.ne'
  rw [mul_comm (c : ℝ≥0∞) e, mul_comm (d : ℝ≥0∞) e, mul_assoc, mul_assoc] at this
  exact (ENNReal.mul_le_mul_iff_right hNeInProof (ENNReal.natCast_ne_top _)).1 this
/-- 指数表相加时加权次数也相加。 原名 w548559.w023155.w406458。-/
theorem weightAdd {n m : ℕ} (w : V n → ℕ) (a b : ExponentGrid n m) : ExponentGrid.wt w (a + b) = ExponentGrid.wt w a + ExponentGrid.wt w b := by
  unfold ExponentGrid.wt; simp [add_mul, sum_add_distrib]
/-- 控制改变单个方向权重后几何乘积增加的倍数。 原名 w548559.w023155.w474159。-/
theorem modifiedWeightsProduct {n m : ℕ} {x c : ℝ≥0∞} (hx : x ≤ 1) (w D : V n → ℕ) (K : ℕ) (A : ExponentGrid n m → Prop)
    (hD : ∀ v, D v ≤ 2 * w v) (hA : ∀ a, A a → K ≤ a.wt D) (hc : c * x ^ K ≤ 1) :
    c * exponentSeries (x ^ 2) w A ≤
      ∏ v : Fin n × Fin (m + 1), (1 - x ^ (2 * w (v.1, v.2.val) - D (v.1, v.2.val)))⁻¹ := by
  rw [← fullSeriesProduct x (fun v => 2 * w v - D v)]
  unfold exponentSeries
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun a => ?_
  have hsum : a.wt (fun v => 2 * w v - D v) + a.wt D = 2 * a.wt w := by
    unfold ExponentGrid.wt; rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← mul_add, Nat.sub_add_cancel (hD _)]; ring
  by_cases h1 : A a
  · rw [if_pos h1, if_pos trivial]
    calc c * (x ^ 2) ^ a.wt w = x ^ a.wt (fun v => 2 * w v - D v) * (c * x ^ a.wt D) := by
          rw [← pow_mul, ← hsum, pow_add]; ring
      _ ≤ x ^ a.wt (fun v => 2 * w v - D v) * (c * x ^ K) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' hx (hA a h1)))
      _ ≤ x ^ a.wt (fun v => 2 * w v - D v) * 1 := mul_le_mul' le_rfl hc
      _ = _ := mul_one _
  · rw [if_neg h1]; simp
/-- 利用规定的幂等式抵消二的幂。 原名 w548559.w023155.w835592。-/
theorem cancelDyadicPower {z : ℝ≥0∞} {T : ℕ} (hz : z ^ (2 * T) = 2⁻¹) (u : ℕ) :
    (2 : ℝ≥0∞) ^ u * z ^ (2 * u * T) = 1 := by
  rw [show 2 * u * T = 2 * T * u by ring, pow_mul, hz, ← mul_pow,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
/-- 以指数阈值吸收缩放级数引入的常数。 原名 w548559.w023155.w502937。-/
theorem rescaleSeries {n m : ℕ} (z : ℝ≥0∞) (w : V n → ℕ) :
    exponentSeries (n := n) (m := m) (z ^ 2) w (fun _ => True) =
      ∏ v : Fin n × Fin (m + 1), (1 - z ^ (2 * w (v.1, v.2.val)))⁻¹ := by
  rw [fullSeriesProduct]; simp only [← pow_mul]
end ProdUnivEqProdRangeAddOneNeZeroTheory
open ProdUnivEqProdRangeAddOneNeZeroTheory in
/-- 以修改后的权重估计坐标次数过高的项。 原名 w548559.w373365。-/
theorem highWeightSeries {n m p T u h : ℕ} (hp : 0 < p) {z : ℝ≥0∞} (hz : z ^ (2 * T) = 2⁻¹)
    (hh : m + 1 ≤ 4 ^ h) (i : Fin n) :
    2 ^ u * exponentSeries (m := m) (z ^ 2) (layerWeight p) (fun a => 2 * u * T < a.wt (coordinateWeight p i)) ≤
      2 * 2 ^ h * exponentSeries (n := n) (m := m) (z ^ 2) (layerWeight p) (fun _ => True) := by
  have hz1Impl := zLtOne hz
  have hD : ∀ v : V n, coordinateWeight p i v ≤ 2 * layerWeight p v := by
    intro v; unfold coordinateWeight layerWeight; split_ifs
    · have : p ^ v.2 ≤ (v.2 + 1) * p ^ v.2 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · exact Nat.zero_le _
  refine (modifiedWeightsProduct hz1Impl.le (layerWeight p) (coordinateWeight p i) (2 * u * T) _ hD (fun a ha => ha.le)
    (cancelDyadicPower hz u).le).trans ?_
  rw [rescaleSeries]
  have key := compareProductsByFactor (univ : Finset (Fin n × Fin (m + 1)))
    (fun v => if v.1 = i then 2 * v.2.val + 2 else 1) (fun v => if v.1 = i then 2 * v.2.val + 1 else 1)
    (2 * 2 ^ h) (fun v _ => by split_ifs <;> omega)
    (fun v => (1 - z ^ (2 * layerWeight p (v.1, v.2.val)))⁻¹)
    (fun v => (1 - z ^ (2 * layerWeight p (v.1, v.2.val) - coordinateWeight p i (v.1, v.2.val)))⁻¹) ?_ ?_
  · push_cast at key; exact key
  · intro v _
    by_cases hvAux : v.1 = i
    · simp only [hvAux, if_true, coordinateWeight, layerWeight]
      have e1 : 2 * ((v.2.val + 1) * p ^ v.2.val) - p ^ v.2.val = (2 * v.2.val + 1) * p ^ v.2.val := by
        apply Nat.sub_eq_of_eq_add; ring
      have e2 : 2 * ((v.2.val + 1) * p ^ v.2.val) = (2 * v.2.val + 2) * p ^ v.2.val := by ring
      rw [e1, e2]
      have := compareGeometricDenominators hz1Impl (c := 2 * v.2.val + 1) (d := 2 * v.2.val + 2) (e := p ^ v.2.val)
        (pow_pos hp _) (by omega) (by omega)
      push_cast at this ⊢; exact this
    · simp [hvAux, coordinateWeight]
  · rw [Fintype.prod_prod_type, Fintype.prod_prod_type,
      Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp),
      Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp only [if_true]
    rw [Fin.prod_univ_eq_prod_range (fun j => 2 * j + 2), Fin.prod_univ_eq_prod_range (fun j => 2 * j + 1)]
    exact evenOddDyadicBound hh
open ProdUnivEqProdRangeAddOneNeZeroTheory in
/-- 将零层下界与正层上尾同时纳入级数估计。 原名 w548559.w484346。-/
theorem chartTailSeries {n m p T u h l : ℕ} (hp : 0 < p) {z : ℝ≥0∞} (hz : z ^ (2 * T) = 2⁻¹)
    (hh : m + 1 ≤ 4 ^ h) (i0 : Fin n) :
    2 ^ u * 2 ^ (l * n) * exponentSeries (m := m) (z ^ 2) (shiftedLayerWeight p)
        (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * u * T < a.wt (higherWeight p i0)) ≤
      2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * exponentSeries (n := n) (m := m) (z ^ 2) (layerWeight p) (fun _ => True) := by
  have hz1Impl := zLtOne hz
  set s : ExponentGrid n m := fun v => if (v.2 : ℕ) = 0 then l * T else 0 with hs
  have hws : ExponentGrid.wt (shiftedLayerWeight p) s = n * (l * T) := by
    unfold ExponentGrid.wt; rw [Fintype.sum_prod_type]; simp [hs, Fin.sum_univ_succ, shiftedLayerWeight]
  have hwy : ExponentGrid.wt (higherWeight p i0) s = 0 := by
    unfold ExponentGrid.wt; refine Finset.sum_eq_zero fun v _ => ?_
    simp only [hs, higherWeight]; split_ifs <;> simp_all
  have hreImpl : 2 ^ (l * n) * exponentSeries (m := m) (z ^ 2) (shiftedLayerWeight p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * u * T < a.wt (higherWeight p i0)) ≤
      exponentSeries (m := m) (z ^ 2) (shiftedLayerWeight p) (fun a => 2 * u * T < a.wt (higherWeight p i0)) := by
    unfold exponentSeries
    rw [← ENNReal.tsum_mul_left, ← (add_left_injective s).tsum_eq]
    · refine ENNReal.tsum_le_tsum fun b => ?_
      by_cases hb : (∀ i, l * T ≤ (b + s) (i, 0)) ∧ 2 * u * T < (b + s).wt (higherWeight p i0)
      · rw [if_pos hb]
        rw [weightAdd, hwy, add_zero] at hb
        rw [if_pos hb.2, weightAdd, hws, pow_add]
        have e : (z ^ 2) ^ (n * (l * T)) = z ^ (2 * (l * n) * T) := by
          rw [← pow_mul]; congr 1; ring
        rw [e, mul_left_comm, cancelDyadicPower hz, mul_one]
      · rw [if_neg hb]; simp
    · intro a ha
      have hP : (∀ i, l * T ≤ a (i, 0)) ∧ 2 * u * T < a.wt (higherWeight p i0) := by
        by_contra hc; exact ha (by simp only; rw [if_neg hc, mul_zero])
      refine ⟨a - s, ?_⟩
      funext v
      simp only [Pi.add_apply, Pi.sub_apply, hs]
      split_ifs with hvAux
      · have : v = (v.1, 0) := Prod.ext rfl (Fin.ext hvAux)
        have h2 := hP.1 v.1
        rw [← this] at h2
        omega
      · simp
  rw [mul_assoc]
  refine (mul_le_mul' le_rfl hreImpl).trans ?_
  have hD : ∀ v : V n, higherWeight p i0 v ≤ 2 * shiftedLayerWeight p v := by
    intro v; unfold higherWeight shiftedLayerWeight; split_ifs with h1 h2
    · exact absurd h2 h1.2
    · have : p ^ v.2 ≤ v.2 * p ^ v.2 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  refine (modifiedWeightsProduct hz1Impl.le (shiftedLayerWeight p) (higherWeight p i0) (2 * u * T) _ hD (fun a ha => ha.le)
    (cancelDyadicPower hz u).le).trans ?_
  rw [rescaleSeries]
  have hc : ∏ v : Fin n × Fin (m + 1), (if (v.2 : ℕ) = 0 then 1 else 2 * (v.2 : ℕ) + 2) ≤
      2 * 2 ^ h * (m + 1) ^ n * ∏ v : Fin n × Fin (m + 1),
        (if (v.2 : ℕ) = 0 then 1 else if v.1 = i0 then 2 * (v.2 : ℕ) - 1 else 2 * (v.2 : ℕ)) := by
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
    have towerImpl : ∀ i : Fin n, ∏ j : Fin (m + 1), (if (j : ℕ) = 0 then 1 else 2 * (j : ℕ) + 2) ≤
        ((m + 1) * if i = i0 then 2 * 2 ^ h else 1) * ∏ j : Fin (m + 1),
          (if (j : ℕ) = 0 then 1 else if i = i0 then 2 * (j : ℕ) - 1 else 2 * (j : ℕ)) := by
      intro i
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.val_zero, if_true, one_mul, Fin.val_succ, Nat.add_one_ne_zero, if_false]
      have hA : ∏ k : Fin m, (2 * ((k : ℕ) + 1) + 2) = ∏ k ∈ range m, (2 * k + 4) := by
        rw [← Fin.prod_univ_eq_prod_range]; exact prod_congr rfl fun k _ => by ring
      rw [hA, shiftedEvenProduct]
      split_ifs with hi
      · have hB : ∏ k : Fin m, (2 * ((k : ℕ) + 1) - 1) = ∏ k ∈ range m, (2 * k + 1) := by
          rw [← Fin.prod_univ_eq_prod_range]; exact prod_congr rfl fun k _ => by omega
        rw [hB]
        calc (m + 1) * ∏ k ∈ range m, (2 * k + 2) ≤ (m + 1) * (2 * 2 ^ h * ∏ k ∈ range m, (2 * k + 1)) :=
              Nat.mul_le_mul_left _ (evenOddProductBound hh)
          _ = _ := by ring
      · have hB : ∏ k : Fin m, (2 * ((k : ℕ) + 1)) = ∏ k ∈ range m, (2 * k + 2) := by
          rw [← Fin.prod_univ_eq_prod_range]; exact prod_congr rfl fun k _ => by ring
        rw [hB, mul_one]
    calc _ ≤ ∏ i : Fin n, (((m + 1) * if i = i0 then 2 * 2 ^ h else 1) * ∏ j : Fin (m + 1),
          (if (j : ℕ) = 0 then 1 else if i = i0 then 2 * (j : ℕ) - 1 else 2 * (j : ℕ))) :=
          prod_le_prod fun i _ => towerImpl i
      _ = _ := by
          rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
            prod_ite_eq' univ i0]
          simp only [mem_univ, if_true]; ring
  have key := compareProductsByFactor (univ : Finset (Fin n × Fin (m + 1)))
    (fun v => if (v.2 : ℕ) = 0 then 1 else 2 * (v.2 : ℕ) + 2)
    (fun v => if (v.2 : ℕ) = 0 then 1 else if v.1 = i0 then 2 * (v.2 : ℕ) - 1 else 2 * (v.2 : ℕ))
    (2 * 2 ^ h * (m + 1) ^ n) (fun v _ => by split_ifs <;> omega)
    (fun v => (1 - z ^ (2 * layerWeight p (v.1, v.2.val)))⁻¹)
    (fun v => (1 - z ^ (2 * shiftedLayerWeight p (v.1, v.2.val) - higherWeight p i0 (v.1, v.2.val)))⁻¹) ?_ hc
  · push_cast at key ⊢; exact key
  · intro v _
    have hw2Impl : 2 * layerWeight p (v.1, v.2.val) = (2 * v.2.val + 2) * p ^ v.2.val := by unfold layerWeight; ring
    by_cases hj : (v.2 : ℕ) = 0
    · have hw1 : 2 * shiftedLayerWeight p (v.1, v.2.val) - higherWeight p i0 (v.1, v.2.val) = 2 := by
        unfold shiftedLayerWeight higherWeight; rw [if_pos hj, if_neg (fun h => h.2 hj)]
      rw [if_pos hj, if_pos hj, hw1, hw2Impl, hj]; simp
    · rw [if_neg hj, if_neg hj, hw2Impl]
      have hq : 0 < p ^ v.2.val := pow_pos hp _
      by_cases hvAux : v.1 = i0
      · have hw1 : 2 * shiftedLayerWeight p (v.1, v.2.val) - higherWeight p i0 (v.1, v.2.val) =
            (2 * v.2.val - 1) * p ^ v.2.val := by
          unfold shiftedLayerWeight higherWeight; rw [if_neg hj, if_pos ⟨hvAux, hj⟩, Nat.sub_mul, one_mul, mul_assoc]
        rw [if_pos hvAux, hw1]
        have := compareGeometricDenominators hz1Impl (c := 2 * v.2.val - 1) (d := 2 * v.2.val + 2) (e := p ^ v.2.val)
          hq (by omega) (by omega)
        push_cast at this ⊢; exact this
      · have hw1 : 2 * shiftedLayerWeight p (v.1, v.2.val) - higherWeight p i0 (v.1, v.2.val) =
            (2 * v.2.val) * p ^ v.2.val := by
          unfold shiftedLayerWeight higherWeight; rw [if_neg hj, if_neg (fun h => hvAux h.1), Nat.sub_zero]; ring
        rw [if_neg hvAux, hw1]
        have := compareGeometricDenominators hz1Impl (c := 2 * v.2.val) (d := 2 * v.2.val + 2) (e := p ^ v.2.val)
          hq (by omega) (by omega)
        push_cast at this ⊢; exact this
end WVD
end
end

/- Q.M38002 → Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.Loc
   直接导入 Q.M18194。-/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
namespace MulDvdMulIffRightIrreducibleXSubCTheory
/-- 逐个单项式展开代换，再把线性取系数运算移入求值。 原名 w548559.w107842.w251190。-/
theorem coefficientAfterEvaluation {σ k : Type*} [Field k] (u : σ → ℕ) (τ : k[X]) (G : MvPolynomial σ k[X])
    (L : k[X] →ₗ[k] k) (ξ : σ → k) :
    L (eval (fun v => τ ^ u v * Polynomial.C (ξ v)) G) =
      eval ξ (∑ I ∈ G.support, monomial I (L (G.coeff I * τ ^ Finsupp.weight u I))) := by
  rw [eval_eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [eval_monomial]
  have h1 : (∏ v ∈ I.support, (τ ^ u v * Polynomial.C (ξ v)) ^ I v) =
      Polynomial.C (I.prod fun v e => ξ v ^ e) * τ ^ Finsupp.weight u I := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finsupp.prod, map_prod, Polynomial.C_pow,
      ← pow_mul, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    rw [mul_comm]
    congr 2
    exact Finset.sum_congr rfl fun v _ => mul_comm _ _
  rw [h1, ← mul_assoc, mul_comm (G.coeff I), mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul,
    smul_eq_mul, mul_comm]
/-- 以在指定点非零的分母描述局部有理函数所成加法子群。 原名 w548559.w107842.w672367。-/
def regularAtGroup {k : Type*} [Field k] (a : k) (x : ℤ) : AddSubgroup (RatFunc k) :=
  { carrier := {c | ∃ f g : k[X], g.eval a ≠ 0 ∧
      c * algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a) ^ x *
        algebraMap k[X] (RatFunc k) g = algebraMap k[X] (RatFunc k) f}
    zero_mem' := ⟨0, 1, by simp, by simp⟩, add_mem' := by
      rintro c d ⟨f, g, hg, h1⟩ ⟨f', g', hg', h2⟩
      refine ⟨f * g' + f' * g, g * g', by rw [Polynomial.eval_mul]; exact mul_ne_zero hg hg', ?_⟩
      simp only [map_add, map_mul]
      linear_combination (algebraMap k[X] (RatFunc k) g') * h1 + (algebraMap k[X] (RatFunc k) g) * h2
    neg_mem' := by
      rintro c ⟨f, g, hg, h⟩
      refine ⟨-f, g, hg, ?_⟩
      simp only [map_neg]
      linear_combination -h }
/-- 一次式不为零，嵌入有理函数域后仍不为零。 原名 w548559.w107842.w087482。-/
theorem localParameterNonzero {k : Type*} [Field k] (a : k) :
    algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a) ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 (Polynomial.X_sub_C_ne_zero a)
/-- 以局部参数的整数次幂定义和乘法相容的滤过。 原名 w548559.w107842.w513031。-/
def localFiltration {k : Type*} [Field k] (a : k) : MulSubgroups (RatFunc k) where
  F := regularAtGroup a
  one := ⟨1, 1, by simp, by simp⟩
  mul := by
    rintro x y c d ⟨f, g, hg, h1⟩ ⟨f', g', hg', h2⟩
    refine ⟨f * f', g * g', by rw [Polynomial.eval_mul]; exact mul_ne_zero hg hg', ?_⟩
    rw [zpow_add₀ (localParameterNonzero a)]
    simp only [map_mul]
    linear_combination (d * algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a) ^ y *
      algebraMap k[X] (RatFunc k) g') * h1 + algebraMap k[X] (RatFunc k) f * h2
end MulDvdMulIffRightIrreducibleXSubCTheory
/-- 非零元素及其逆元都在零层时称其为滤过单位。 原名 w548559.w560912.U。-/
def MulSubgroups.U {K : Type*} [Field K] (Φ : MulSubgroups K) (c : K) : Prop := c ≠ 0 ∧ c ∈ Φ.F 0 ∧ c⁻¹ ∈ Φ.F 0
/-- 记录局部参数的非零性、所在层数和相应的单位分解。 原名 w548559.Loc。-/
structure Loc {K : Type*} [Field K] (Φ : MulSubgroups K) (τ : K) : Prop where
  mono : Monotone Φ.F
  ne : τ ≠ 0
  mem : τ ∈ Φ.F (-1)
  inv : τ⁻¹ ∈ Φ.F 1
  loc : ∀ c d, Φ.U c → d ∈ Φ.F (-1) → Φ.U (c + d)
/-- 将有理函数滤过的隶属关系转成局部参数幂的整除。 原名 w548559.w724722。-/
theorem vanishingOrderDivides {k : Type*} [Field k] (a : k) : ∃ Φ : MulSubgroups (RatFunc k),
    Loc Φ (algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a)) ∧
    (∀ f : k[X], algebraMap k[X] (RatFunc k) f ∈ Φ.F 0) ∧
    (∀ f : k[X], f.eval a ≠ 0 → Φ.U (algebraMap k[X] (RatFunc k) f)) ∧
    ∀ (f : k[X]) (M : ℕ), algebraMap k[X] (RatFunc k) f ∈ Φ.F (-(M : ℤ)) →
      (Polynomial.X - Polynomial.C a) ^ M ∣ f := by
  classical
  have hinj : Function.Injective (algebraMap k[X] (RatFunc k)) := RatFunc.algebraMap_injective k
  have hτ : (algebraMap k[X] (RatFunc k)) (Polynomial.X - Polynomial.C a) ≠ 0 := MulDvdMulIffRightIrreducibleXSubCTheory.localParameterNonzero a
  refine ⟨MulDvdMulIffRightIrreducibleXSubCTheory.localFiltration a, ⟨?_, hτ, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x y hxy c hc
    obtain ⟨f, g, hg, h⟩ := hc
    obtain ⟨m, rfl⟩ := Int.le.dest hxy
    refine ⟨f * (Polynomial.X - Polynomial.C a) ^ m, g, hg, ?_⟩
    rw [zpow_add₀ hτ, zpow_natCast, map_mul, map_pow]
    linear_combination ((algebraMap k[X] (RatFunc k)) (Polynomial.X - Polynomial.C a)) ^ m * h
  · refine ⟨1, 1, by simp, ?_⟩
    rw [zpow_neg_one, mul_inv_cancel₀ hτ]; simp
  · refine ⟨1, 1, by simp, ?_⟩
    rw [zpow_one, inv_mul_cancel₀ hτ]; simp
  · rintro c d ⟨hc0, ⟨f, g, hg, h1⟩, ⟨f', g', hg', h2⟩⟩ ⟨f'', g'', hAlgebraicIndependentEqBy, h3⟩
    simp only [zpow_zero, mul_one] at h1 h2
    rw [zpow_neg_one] at h3
    have hff : f * f' = g * g' := by
      apply hinj
      rw [map_mul, map_mul, ← h1, ← h2]
      field_simp
    have hfaImpl : f.eval a ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval a) hff
      rw [Polynomial.eval_mul, Polynomial.eval_mul, h0, zero_mul] at this
      exact mul_ne_zero hg hg' this.symm
    set N := f * g'' + (Polynomial.X - Polynomial.C a) * f'' * g with hN
    have hNa : N.eval a ≠ 0 := by
      simp only [hN, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
      exact mul_ne_zero hfaImpl hAlgebraicIndependentEqBy
    have hsum : (c + d) * (algebraMap k[X] (RatFunc k)) (g * g'') = (algebraMap k[X] (RatFunc k)) N := by
      have h3Impl : d * (algebraMap k[X] (RatFunc k)) g'' = (algebraMap k[X] (RatFunc k)) (Polynomial.X - Polynomial.C a) * (algebraMap k[X] (RatFunc k)) f'' := by
        rw [← h3]; field_simp
      simp only [hN, map_add, map_mul]
      linear_combination ((algebraMap k[X] (RatFunc k)) g'') * h1 + ((algebraMap k[X] (RatFunc k)) g) * h3Impl
    have hg0 : (algebraMap k[X] (RatFunc k)) (g * g'') ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 (fun h0 => by
        have := congrArg (Polynomial.eval a) h0
        rw [Polynomial.eval_mul, Polynomial.eval_zero] at this
        exact mul_ne_zero hg hAlgebraicIndependentEqBy this)
    have inlInr : (algebraMap k[X] (RatFunc k)) N ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 (fun h0 => hNa (by rw [h0, Polynomial.eval_zero]))
    have hcd : c + d ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hsum; exact inlInr hsum.symm
    refine ⟨hcd, ⟨N, g * g'', by rw [Polynomial.eval_mul]; exact mul_ne_zero hg hAlgebraicIndependentEqBy, ?_⟩,
      ⟨g * g'', N, hNa, ?_⟩⟩
    · rw [zpow_zero, mul_one, hsum]
    · rw [zpow_zero, mul_one, ← hsum]; field_simp
  · intro f; exact ⟨f, 1, by simp, by simp⟩
  · intro f hf
    have rEqZero : (algebraMap k[X] (RatFunc k)) f ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 (fun h0 => hf (by rw [h0, Polynomial.eval_zero]))
    exact ⟨rEqZero, ⟨f, 1, by simp, by simp⟩,
      ⟨1, f, hf, by rw [zpow_zero, mul_one, inv_mul_cancel₀ rEqZero, map_one]⟩⟩
  · rintro f M ⟨f1, g1, hg1, h⟩
    have hfg : f * g1 = (Polynomial.X - Polynomial.C a) ^ M * f1 := by
      apply hinj
      rw [map_mul, map_mul, map_pow, ← h, zpow_neg, zpow_natCast]
      field_simp
    have hcop : IsCoprime (Polynomial.X - Polynomial.C a) g1 :=
      (Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.2
        (fun hd => hg1 (Polynomial.dvd_iff_isRoot.1 hd))
    exact (hcop.pow_left).dvd_of_dvd_mul_right ⟨f1, hfg⟩
/-- 按各单项式的权从系数中提取局部参数的幂因子。 原名 w548559.w179378。-/
theorem weightDividesCoefficient {σ k : Type*} [Field k] [Infinite k] (u : σ → ℕ) {τ : k[X]} (hτ : τ ≠ 0)
    (G : MvPolynomial σ k[X]) (M : ℕ)
    (h : ∀ ξ : σ → k, τ ^ M ∣ eval (fun v => τ ^ u v * Polynomial.C (ξ v)) G) (I : σ →₀ ℕ) :
    τ ^ (M - Finsupp.weight u I) ∣ G.coeff I := by
  classical
  set J : Ideal k[X] := Ideal.span {τ ^ M}
  have key : τ ^ M ∣ G.coeff I * τ ^ Finsupp.weight u I := by
    have hmem : G.coeff I * τ ^ Finsupp.weight u I ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have := (Module.forall_dual_apply_eq_zero_iff k
        (Ideal.Quotient.mkₐ k J (G.coeff I * τ ^ Finsupp.weight u I))).1
      apply this
      intro φ
      set L : k[X] →ₗ[k] k := φ ∘ₗ (Ideal.Quotient.mkₐ k J).toLinearMap
      have hP : (∑ I ∈ G.support, monomial I (L (G.coeff I * τ ^ Finsupp.weight u I))) = 0 := by
        apply MvPolynomial.funext
        intro ξ
        rw [← MulDvdMulIffRightIrreducibleXSubCTheory.coefficientAfterEvaluation, map_zero]
        have hz : Ideal.Quotient.mkₐ k J (eval (fun v => τ ^ u v * Polynomial.C (ξ v)) G) = 0 := by
          rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_span_singleton.2 (h ξ)
        simp only [L, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, hz,
          map_zero]
      have hc := coeff35 I hP
      simp only [coeff_sum, hahnEqPS] at hc
      rw [Finset.sum_eq_single I (fun b _ hb => by rw [coeff_monomial, if_neg hb])
        (fun hI => by rw [coeff_monomial, if_pos rfl, notMem_support_iff.1 hI, zero_mul,
          map_zero]), coeff_monomial, if_pos rfl] at hc
      simpa [L] using hc
    exact Ideal.mem_span_singleton.1 hmem
  rcases le_total M (Finsupp.weight u I) with hle | hle
  · rw [Nat.sub_eq_zero_of_le hle, pow_zero]; exact one_dvd _
  · have : τ ^ M = τ ^ (M - Finsupp.weight u I) * τ ^ Finsupp.weight u I := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [this] at key
    exact (mul_dvd_mul_iff_right (pow_ne_zero _ hτ)).1 key
end WVD
end
end

/- Q.M54411 → Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction2
   直接导入 Q.M31110。-/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : MulSubgroups S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}
namespace ToSum
end ToSum
/-- 移动滤过指标后得到所需的局部解析条件。 原名 w548559.w790130.toI。-/
theorem Coeff3.translateAnalyticCondition (hm : Monotone Φ.F) (ha : Coeff3 Φ γ m a) : AnalyticAtH Φ (γ + m) m a := fun j hj =>
  hm (mul_le_mul_of_nonneg_right (by
    have : (j : ℤ) ≤ m := by exact_mod_cast hj
    linarith) (by positivity)) (ha j hj)
end WVD
end
end

/- Q.M97701 → Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WittVectorIdentity
   直接导入 Q.M31110。-/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k S S' : Type*} [CommRing k] [CommRing S] [CommRing S']
  [Algebra k S] [Algebra k S']
/-- Witt 向量的环映射与坐标图代换相容。 原名 w548559.w126144。-/
theorem mapChart (φ : S →+* S') (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector.map φ (wittChart p e i0 y i) = wittChart p e i0 (fun v => φ (y v)) i := by
  by_cases h : i = i0 <;> simp [wittChart, h, wittVec36]
/-- 在所需层数内坐标一致时，多项式求值相同。 原名 w548559.w480998。-/
theorem evaluateTruncated {m : ℕ} {z z' : Fin n → WittVector p S} {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m})
    (h : ∀ i, WittVector.truncate (m + 1) (z i) = WittVector.truncate (m + 1) (z' i)) :
    ev k z P = ev k z' P := by
  rw [mem_supported] at hP
  refine MvPolynomial.hom_congr_vars (f₁ := (ev k z : MvPolynomial (V n) k →+* S))
    (f₂ := (ev k z' : MvPolynomial (V n) k →+* S)) ?_ ?_ rfl
  · ext c; simp [ev]
  · intro v hvAux _
    simpa [ev] using wittIffCoeff.1 (h v.1) v.2 (hP hvAux)
end WVD
end
end

/- Q.M28486 → Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.MvPolynomial2
   直接导入 Q.M97701、Q.M54411。-/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]
namespace XMemSupportedMemSupportedTheory
/-- 以层数受限的变量支集构成常值滤过。 原名 w548559.w557959.w844877。-/
def supportFiltration (k : Type*) [Field k] (n m : ℕ) : MulSubgroups (MvPolynomial (V n) k) where
  F _ := (supported k {v : V n | v.2 ≤ m}).toSubring.toAddSubgroup
  one := Subalgebra.one_mem _
  mul := fun ha hb => Subalgebra.mul_mem _ ha hb
/-- 把滤过层的成员资格改写成变量支集条件。 原名 w548559.w557959.w508615。-/
theorem levelIffSupported {m : ℕ} {x : ℤ} {P : MvPolynomial (V n) k} :
    P ∈ (supportFiltration k n m).F x ↔ P ∈ supported k {v : V n | v.2 ≤ m} := Iff.rfl
/-- 常值子群族随指标单调。 原名 w548559.w557959.w528004。-/
theorem supportMonotone (m : ℕ) : Monotone (supportFiltration k n m).F := fun _ _ _ => le_rfl
/-- 常数不需要变量，故属于受限支集。 原名 w548559.w557959.w597337。-/
theorem constantSupported (m : ℕ) (c : k) : algebraMap k (MvPolynomial (V n) k) c ∈ (supportFiltration k n m).F 0 :=
  (supported k _).algebraMap_mem c
/-- 满足层数限制的变量属于相应子群。 原名 w548559.w557959.w556221。-/
theorem variableSupported {m : ℕ} {v : V n} (hvAux : v.2 ≤ m) (x : ℤ) :
    (X v : MvPolynomial (V n) k) ∈ (supportFiltration k n m).F x :=
  levelIffSupported.2 (X_mem_supported.2 hvAux)
/-- 验证从变量形成的 Witt 向量逐层满足支集约束。 原名 w548559.w557959.w031479。-/
theorem vectorInSupport (m : ℕ) (i : Fin n) :
    AnalyticAtH (supportFiltration k n m) 0 m (wittVec7 p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j hj
  by_cases h : j = 0
  · simp only [wittVec7, WittVector.coeff_mk, h, if_true]
    exact (supportFiltration k n m).one |> fun h1 => by simpa using h1
  · simp only [wittVec7, WittVector.coeff_mk, h, if_false]
    exact variableSupported hj _
/-- 把支集限制传给坐标图中的 Witt 分量。 原名 w548559.w557959.w572376。-/
theorem chartInSupport (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    AnalyticAtH (supportFiltration k n m) 0 m (wittChart p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have h1 : AnalyticAtH (supportFiltration k n m) 0 m (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) :=
    AnalyticAtH.lamVec (variableSupported (Nat.zero_le m) 0)
  have h2 := AnalyticAtH.pow (vectorInSupport (p := p) (k := k) m i0) (e i)
  have h3 : AnalyticAtH (supportFiltration k n m) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else wittVec7 p fun j => X (i, j)) := by
    split_ifs
    · exact AnalyticAtH.ackMem
    · exact vectorInSupport m i
  have := AnalyticAtH.mul (AnalyticAtH.mul h1 h2) h3
  simpa [wittChart] using this
end XMemSupportedMemSupportedTheory
open XMemSupportedMemSupportedTheory in
/-- 在算术作用后，给定层的变量范围仍受控。 原名 w548559.w548073。-/
theorem actionSupported {m : ℕ} {z : Fin n → WittVector p (MvPolynomial (V n) k)}
    (hz : ∀ i, ∀ j ≤ m, (z i).coeff j ∈ supported k {v : V n | v.2 ≤ m})
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m}) :
    ev k (arActA B z) P ∈ supported k {v : V n | v.2 ≤ m} := by
  have hz' : ∀ i, AnalyticAtH (supportFiltration k n m) 0 m (z i) := fun i j hj => levelIffSupported.2 (hz i j hj)
  have hact := fun i => AnalyticAtH.arActA (constantSupported m) B hz' i
  have : ev k (arActA B z) P ∈ (supportFiltration k n m).F 0 := by
    refine MulSubgroups.mvPLeSupp (supportFiltration k n m) (supportMonotone m) (constantSupported m) (fun _ => 0) _ 0 P ?_ ?_
    · intro v hvAux
      have hv2Impl : v.2 ≤ m := (mem_supported.1 hP) hvAux
      exact levelIffSupported.2 (levelIffSupported.1 (hact v.1 v.2 hv2Impl))
    · intro a _; simp [Finsupp.weight_apply]
  exact levelIffSupported.1 this
/-- 利用求值同态的支集规则保持层数限制。 原名 w548559.w841167。-/
theorem evaluationSupported (m : ℕ) (i : Fin n) :
    ∀ j ≤ m, (aevalId p k i).coeff j ∈ supported k {v : V n | v.2 ≤ m} := by
  intro j hj
  simp only [aevalId, WittVector.coeff_mk]
  exact X_mem_supported.2 hj
open XMemSupportedMemSupportedTheory in
/-- 对坐标图代换后的多项式验证支集条件。 原名 w548559.w578063。-/
theorem chartPolynomialSupported (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    ∀ j ≤ m, (wittChart p e i0 (X : V n → MvPolynomial (V n) k) i).coeff j ∈
      supported k {v : V n | v.2 ≤ m} := fun j hj =>
  levelIffSupported.1 (chartInSupport m e i0 i j hj)
namespace XMemSupportedMemSupportedTheory
variable {s : ℕ}
/-- 由分量界推出算术作用下多项式求值所属的滤过层。 原名 w548559.w557959.w715886。-/
theorem actionInFiltration (Φ : MulSubgroups (MvPolynomial (V n) k)) (hm : Monotone Φ.F)
    (hk : ∀ c : k, algebraMap k (MvPolynomial (V n) k) c ∈ Φ.F 0)
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p (MvPolynomial (V n) k))
    (hz : ∀ i m, Coeff3 Φ 1 m (z i)) {P : MvPolynomial (V n) k} (hP : PolyH (layerWeight p) s P) :
    ev k (arActA B z) P ∈ Φ.F s := by
  refine MulSubgroups.mvPLeSupp Φ hm hk (fun v => (layerWeight p v : ℤ)) _ s P ?_ ?_
  · intro v _
    have := Coeff3.arActA hm hk B (fun i => hz i v.2) v.1 v.2 le_rfl
    convert this using 2
    simp only [layerWeight]; push_cast; ring
  · intro a ha
    rw [finsupp2 (w := layerWeight p)]
    exact_mod_cast hP a ha
/-- 常数项属于加权次数滤过的相应层。 原名 w548559.w557959.w585280。-/
theorem constantInWeight (u : V n → ℤ) (c : k) :
    algebraMap k (MvPolynomial (V n) k) c ∈ (mvP14 k u).F 0 := by
  rw [algebraMap_eq]; exact mvPMem u c
/-- 比较 Witt 向量各坐标与权重所界定的层。 原名 w548559.w557959.w964158。-/
theorem vectorWeightBound (m : ℕ) (i : Fin n) :
    Coeff3 (mvP14 k fun v : V n => (shiftedLayerWeight p v : ℤ)) 0 m
      (wittVec7 p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [wittVec7, WittVector.coeff_mk, if_true]
    simpa using (mvP14 k fun v : V n => (shiftedLayerWeight p v : ℤ)).one
  · simp only [wittVec7, WittVector.coeff_mk, h, if_false]
    convert mvPMem2 (R := k) (fun v : V n => (shiftedLayerWeight p v : ℤ)) (i, j) using 2
    simp [shiftedLayerWeight, h]
/-- 将分量的加权次数控制传至坐标图。 原名 w548559.w557959.w756002。-/
theorem chartWeightBound (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    Coeff3 (mvP14 k fun v : V n => (shiftedLayerWeight p v : ℤ)) 1 m
      (wittChart p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have hm := monotoneMvP (R := k) fun v : V n => (shiftedLayerWeight p v : ℤ)
  have h1 : Coeff3 (mvP14 k fun v : V n => (shiftedLayerWeight p v : ℤ)) 1 m
      (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) := by
    refine AnalyticAtH.toR hm (AnalyticAtH.lamVec ?_)
    convert mvPMem2 (R := k) (fun v : V n => (shiftedLayerWeight p v : ℤ)) (i, 0) using 2
    simp [shiftedLayerWeight]
  have h2 := Coeff3.pow hm (vectorWeightBound (p := p) (k := k) m i0) (e i)
  have h3 : Coeff3 (mvP14 k fun v : V n => (shiftedLayerWeight p v : ℤ)) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else wittVec7 p fun j => X (i, j)) := by
    split_ifs
    · exact AnalyticAtH.toR hm AnalyticAtH.ackMem
    · exact vectorWeightBound m i
  have := Coeff3.mul hm (Coeff3.mul hm h1 h2) h3
  simpa [wittChart] using this
/-- 按单个坐标的权重限制向量取值。 原名 w548559.w557959.w191354。-/
theorem vectorCoordinateBound (m : ℕ) (i i1A : Fin n) :
    AnalyticAtH (mvP14 k fun v : V n => -(constantIndicator i v : ℤ)) 0 m
      (wittVec7 p fun j => (X (i1A, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [wittVec7, WittVector.coeff_mk, if_true]
    simpa using (mvP14 k fun v : V n => -(constantIndicator i v : ℤ)).one
  · simp only [wittVec7, WittVector.coeff_mk, h, if_false]
    convert mvPMem2 (R := k) (fun v : V n => -(constantIndicator i v : ℤ)) (i1A, j) using 2
    simp [constantIndicator, h]
/-- 分离指定坐标后核对坐标图中的权重界。 原名 w548559.w557959.w443048。-/
theorem chartCoordinateBound (m : ℕ) (e : Fin n → ℕ) (i0 i i' : Fin n) :
    AnalyticAtH (mvP14 k fun v : V n => -(constantIndicator i v : ℤ)) (if i' = i then -1 else 0) m
      (wittChart p e i0 (X : V n → MvPolynomial (V n) k) i') := by
  have h1 : AnalyticAtH (mvP14 k fun v : V n => -(constantIndicator i v : ℤ)) (if i' = i then -1 else 0) m
      (WittVector.teichmuller p (X (i', 0) : MvPolynomial (V n) k)) := by
    refine AnalyticAtH.lamVec ?_
    convert mvPMem2 (R := k) (fun v : V n => -(constantIndicator i v : ℤ)) (i', 0) using 2
    by_cases h : i' = i <;> simp [constantIndicator, h]
  have h2 := AnalyticAtH.pow (vectorCoordinateBound (p := p) (k := k) m i i0) (e i')
  have h3 : AnalyticAtH (mvP14 k fun v : V n => -(constantIndicator i v : ℤ)) 0 m
      (if i' = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else wittVec7 p fun j => X (i', j)) := by
    split_ifs
    · exact AnalyticAtH.ackMem
    · exact vectorCoordinateBound m i i'
  have := AnalyticAtH.mul (AnalyticAtH.mul h1 h2) h3
  simpa [wittChart] using this
end XMemSupportedMemSupportedTheory
open XMemSupportedMemSupportedTheory in
/-- 控制算术作用后按层加权的多项式次数。 原名 w548559.w287211。-/
theorem actionLayerDegree (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k} {s : ℕ}
    (hP : PolyH (layerWeight p) s P) : PolyH (layerWeight p) s (ev k (arActA B (aevalId p k)) P) := by
  have hz : ∀ i m, Coeff3 (mvP14 k fun v : V n => (layerWeight p v : ℤ)) 1 m (aevalId p k i) := by
    intro i m j _
    simp only [aevalId, WittVector.coeff_mk]
    convert mvPMem2 (R := k) (fun v : V n => (layerWeight p v : ℤ)) (i, j) using 2
    simp only [layerWeight]; push_cast; ring
  exact degreeFiltrationIff.1 (actionInFiltration _ (monotoneMvP _) (constantInWeight _) B _ hz hP)
open XMemSupportedMemSupportedTheory in
/-- 先作坐标图代换，再估计算术作用后的加权次数。 原名 w548559.w839638。-/
theorem chartActionDegree (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 : Fin n)
    {P : MvPolynomial (V n) k} {s : ℕ} (hP : PolyH (layerWeight p) s P) :
    PolyH (shiftedLayerWeight p) s (ev k (arActA B (wittChart p e i0 (X : V n → MvPolynomial (V n) k))) P) :=
  degreeFiltrationIff.1 (actionInFiltration _ (monotoneMvP _) (constantInWeight _) B _
    (fun i m => chartWeightBound m e i0 i) hP)
open XMemSupportedMemSupportedTheory in
/-- 对指定方向给出坐标图与算术变换复合后的次数条件。 原名 w548559.w845383。-/
theorem chartActionBound (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 i : Fin n)
    {P : MvPolynomial (V n) k} {μ : ℕ} (hP : SuppFinsupp (coordinateWeight p i) μ (ev k (arActA B (aevalId p k)) P)) :
    SuppFinsupp (constantIndicator i) μ (ev k (arActA B (wittChart p e i0 (X : V n → MvPolynomial (V n) k))) P) := by
  set z := wittChart p e i0 (X : V n → MvPolynomial (V n) k) with ratFunc_83
  have heq : ev k (arActA B z) P = ev k z (ev k (arActA B (aevalId p k)) P) := by
    rw [sfE]; simp only [wittEqAct, wittEqEval2]
  rw [heq]
  refine negativeLevelIff.1 ?_
  refine MulSubgroups.mvPLeSupp _ (monotoneMvP _) (constantInWeight _) (fun v => -(coordinateWeight p i v : ℤ)) _ (-μ) _ ?_
    (mvPIffSupp.1 (negativeLevelIff.2 hP))
  intro v _
  have := chartCoordinateBound (p := p) (k := k) v.2 e i0 i v.1 v.2 le_rfl
  convert this using 2
  by_cases h : v.1 = i <;> simp [coordinateWeight, h]
end WVD
end
end

/- Q.M43683 → Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WittVectorIdentity2
   直接导入 Q.M38002、Q.M54411。-/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type*} [Field K] [CharP K p] {Φ : MulSubgroups K} {τ : K}
namespace ToIZero
omit [Fact p.Prime] in
/-- 由各分量系数重建原 Witt 向量。 原名 w548559.w867448.w395379。-/
theorem wittFromCoefficients {S : Type*} [CommRing S] (a : WittVector p S) (ha : a.coeff 0 = 1) :
    wittVec7 p (fun j => a.coeff j) = a := by
  ext j
  simp only [wittVec7, WittVector.coeff_mk]
  split_ifs with h
  · subst h; exact ha.symm
  · rfl
end ToIZero
open ToIZero in
/-- 分离零层与正层坐标，构造截断后相等并满足滤过条件的坐标图参数。 原名 w548559.w345638。-/
theorem chartTruncation (hΦ : Loc Φ τ) {m E : ℕ} {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0)
    (hE : ∀ i, e i + m + 1 ≤ E) {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (hZImpl : AnalyticAtH Φ 0 m Z) (hZ0 : Z.coeff 0 = τ) (hS : ∀ i, AnalyticAtH Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, AnalyticAtH Φ (-(E : ℤ)) m (η i)) :
    ∃ y : V n → K, (∀ i, y (i, 0) ∈ Φ.F (-(e i : ℤ))) ∧
      (∀ i j, 1 ≤ j → j ≤ m → y (i, j) ∈ Φ.F (higherWeight p i0 (i, j))) ∧
      ∀ i, WittVector.truncate (m + 1) (Z ^ e i * S i + η i) =
        WittVector.truncate (m + 1) (wittChart p e i0 y i) := by
  classical
  have hp : p.Prime := Fact.out
  have hm := hΦ.mono
  let T : WittVector p K →+* TruncatedWittVector p (m + 1) K := WittVector.truncate (m + 1)
  let t : K → WittVector p K := WittVector.teichmuller p
  have httImpl : t τ * t τ⁻¹ = 1 := by
    simp only [t]; rw [← map_mul, mul_inv_cancel₀ hΦ.ne, map_one]
  set u : WittVector p K := t τ⁻¹ * Z with hu
  have hZu : Z = t τ * u := by rw [hu, ← mul_assoc, httImpl, one_mul]
  have hu0 : u.coeff 0 = 1 := by
    rw [hu, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, hZ0,
      inv_mul_cancel₀ hΦ.ne]
  have hIntegerIdentity_2 : AnalyticAtH Φ 1 m u := by
    have := (AnalyticAtH.lamVec (p := p) (m := m) hΦ.inv).mul hZImpl
    simpa using this
  have hSpecEqFromSpec : Coeff3 Φ 0 m u := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa [hu0] using Φ.one
    · refine hm ?_ (hIntegerIdentity_2 j hj)
      have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
      have h2 : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      nlinarith
  have hpmImpl : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp.pos
  have coefficientNormInProof : ∀ r : ℕ, T (u ^ r * u ^ ((p ^ m - 1) * r)) = 1 := by
    intro r
    rw [← pow_add, show r + (p ^ m - 1) * r = p ^ m * r by
      rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left r (by omega))],
      pow_mul, map_pow, wittEqOne hu0, one_pow]
  have hPowEqBy_776 : ∀ r : ℕ, AnalyticAtH Φ m m (u ^ ((p ^ m - 1) * r)) := by
    intro r
    simpa using (Coeff3.pow hm hSpecEqFromSpec ((p ^ m - 1) * r)).translateAnalyticCondition hm
  set ζ : Fin n → WittVector p K := fun i => t τ⁻¹ ^ e i * u ^ ((p ^ m - 1) * e i) * η i with hζ
  have hMinimalPeriod_4 : ∀ i, AnalyticAtH Φ (-1) m (ζ i) := by
    intro i
    have h := ((AnalyticAtH.pow (AnalyticAtH.lamVec (p := p) (m := m) hΦ.inv) (e i)).mul (hPowEqBy_776 (e i))).mul (hη i)
    refine AnalyticAtH.mono hm h ?_
    have := hE i
    push_cast
    omega
  have hDotProductCommIdentity : ∀ i, T (t τ ^ e i * u ^ e i * ζ i) = T (η i) := by
    intro i
    have : t τ ^ e i * u ^ e i * ζ i = (t τ * t τ⁻¹) ^ e i * (u ^ e i * u ^ ((p ^ m - 1) * e i)) * η i := by
      simp only [hζ]; rw [mul_pow]; ring
    rw [this, httImpl, one_pow, one_mul, map_mul, coefficientNormInProof, one_mul]
  set S' : Fin n → WittVector p K := fun i => S i + ζ i with hS'
  have hMonoIdentity_67 : ∀ i, AnalyticAtH Φ 0 m (S' i) := fun i => (hS i).add ((hMinimalPeriod_4 i).mono hm (by norm_num))
  set σ : Fin n → K := fun i => (S' i).coeff 0 with hσ
  have hLocEqU : ∀ i, Φ.U (σ i) := by
    intro i
    simp only [hσ, hS', WittVector.add_coeff_zero]
    refine hΦ.loc _ _ (hS0 i) ?_
    simpa using hMinimalPeriod_4 i 0 (Nat.zero_le _)
  set v : Fin n → WittVector p K := fun i => t (σ i)⁻¹ * S' i with hvAux
  have hv0Impl : ∀ i, (v i).coeff 0 = 1 := by
    intro i
    simp only [hvAux, t, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    exact inv_mul_cancel₀ (hLocEqU i).1
  have hSupportEqBy_2 : ∀ i, AnalyticAtH Φ 0 m (v i) := by
    intro i
    simpa using (AnalyticAtH.lamVec (p := p) (m := m) (hLocEqU i).2.2).mul (hMonoIdentity_67 i)
  set lam : Fin n → K := fun i => τ ^ e i * σ i with hlam
  have hmainImpl : ∀ i, T (Z ^ e i * S i + η i) = T (t (lam i) * u ^ e i * v i) := by
    intro i
    have h1 : t (lam i) * u ^ e i * v i = t τ ^ e i * u ^ e i * S i + t τ ^ e i * u ^ e i * ζ i := by
      have hs : t (σ i) * t (σ i)⁻¹ = 1 := by
        simp only [t]; rw [← map_mul, mul_inv_cancel₀ (hLocEqU i).1, map_one]
      have : t (lam i) = t τ ^ e i * t (σ i) := by simp only [hlam, t]; rw [map_mul, map_pow]
      rw [this]; simp only [hvAux, hS']
      linear_combination (t τ ^ e i * u ^ e i * (S i + ζ i)) * hs
    rw [h1, map_add, map_add, hDotProductCommIdentity, hZu, mul_pow]
  have hcop : Nat.Coprime (e i0) (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 he).symm
  set e' := e i0 ^ (Nat.totient (p ^ m) - 1) with heImpl
  have hee : e i0 * e' % p ^ m = 1 % p ^ m := by
    have coeffInProof_52 : 0 < Nat.totient (p ^ m) := Nat.totient_pos.2 (by omega)
    have := Nat.ModEq.pow_totient hcop
    rw [heImpl, ← pow_succ', Nat.sub_add_cancel coeffInProof_52]
    exact this
  set ρ := v i0 ^ e' with hρ
  have kInProof : ρ.coeff 0 = 1 := by rw [hρ, coeff24, hv0Impl, one_pow]
  set u' := u * ρ with hu'
  have hCoeffEqHu : u'.coeff 0 = 1 := by rw [hu', WittVector.mul_coeff_zero, hu0, kInProof, one_mul]
  have hByIdentity_523 : AnalyticAtH Φ 1 m u' := by
    simpa using hIntegerIdentity_2.mul (AnalyticAtH.pow (hSupportEqBy_2 i0) e' : AnalyticAtH Φ (e' * 0) m ρ)
  set v' : Fin n → WittVector p K := fun i => v i * ρ ^ ((p ^ m - 1) * e i) with hv'
  have hNeZeroDistinct_2 : ∀ i, (v' i).coeff 0 = 1 := by
    intro i; rw [hv', WittVector.mul_coeff_zero, hv0Impl, coeff24, kInProof, one_pow, one_mul]
  have hByIdentity_673 : ∀ i, AnalyticAtH Φ 0 m (v' i) := by
    intro i
    simpa using (hSupportEqBy_2 i).mul (AnalyticAtH.pow (AnalyticAtH.pow (hSupportEqBy_2 i0) e') ((p ^ m - 1) * e i))
  clear_value u' v' ρ v lam σ S' ζ u
  let y : V n → K := fun w => if w.2 = 0 then lam w.1 else
    if w.1 = i0 then u'.coeff w.2 else (v' w.1).coeff w.2
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i
    simp only [y, if_pos rfl, hlam]
    have := Φ.mul (Φ.pow hΦ.mem (e i)) (hLocEqU i).2.1
    simpa using this
  · intro i j hj1 hjm
    have hj0 : j ≠ 0 := by omega
    simp only [y, if_neg hj0, higherWeight]
    by_cases hi : i = i0
    · subst hi
      simp only [if_true, true_and, if_pos hj0]
      simpa using hByIdentity_523 j hjm
    · rw [if_neg (fun h => hi h.1), if_neg hi]
      simpa using hByIdentity_673 i j hjm
  · intro i
    have honeImpl : wittVec7 p (fun j => y (i0, j)) = u' := by
      rw [← wittFromCoefficients u' hCoeffEqHu]; ext j
      rcases j with _ | j
      · simp [wittVec7, WittVector.coeff_mk]
      · simp [wittVec7, WittVector.coeff_mk, y]
    have hy0 : y (i, 0) = lam i := by simp [y]
    rw [hmainImpl i]
    simp only [wittChart, honeImpl, hy0]
    by_cases hi : i = i0
    · subst hi
      rw [if_pos rfl, mul_one, hu', mul_pow, hρ, ← pow_mul, map_mul, map_mul, map_mul, map_mul,
        wittVec9 (hv0Impl i) (e' * e i), mul_comm e' (e i), hee, ← wittVec9 (hv0Impl i), pow_one]
      simp only [T, t, mul_assoc]
    · have hone' : wittVec7 p (fun j => y (i, j)) = v' i := by
        rw [← wittFromCoefficients (v' i) (hNeZeroDistinct_2 i)]; ext j
        rcases j with _ | j
        · simp [wittVec7, WittVector.coeff_mk]
        · simp [wittVec7, WittVector.coeff_mk, y, hi]
      rw [if_neg hi, hone', hu', hv']
      have : t (lam i) * (u * ρ) ^ e i * (v i * ρ ^ ((p ^ m - 1) * e i)) =
          t (lam i) * u ^ e i * v i * (ρ ^ e i * ρ ^ ((p ^ m - 1) * e i)) := by ring
      rw [this, map_mul (WittVector.truncate (m + 1)) _ (ρ ^ e i * _), ← pow_add,
        show e i + (p ^ m - 1) * e i = p ^ m * e i by
          rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ (by omega))],
        pow_mul, map_pow, wittEqOne kInProof, one_pow, mul_one]
end WVD
end
end

/- Q.M57844 → Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.Count
   直接导入 Q.M56457。-/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
namespace CountImpl
/-- 扩大允许的指数表集合使非负级数不减。 原名 w548559.v028199.w599539。-/
lemma seriesMono {n m : ℕ} (x : ℝ≥0∞) (w : V n → ℕ) {A B : ExponentGrid n m → Prop}
    (h : ∀ a, A a → B a) : exponentSeries x w A ≤ exponentSeries x w B := by
  classical
  unfold exponentSeries
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : A a
  · simp [ha, h a ha]
  · simp [ha]
/-- 将有限非负扩展实数的比较还原到实数。 原名 w548559.v028199.v193183。-/
lemma compareFiniteValues {a b : ℝ≥0∞} (k : ℕ) (h : 2 ^ k * a ≤ 2 ^ k * b) : a ≤ b :=
  (ENNReal.mul_le_mul_iff_right (pow_ne_zero _ two_ne_zero)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).1 h
/-- 几何乘积公式给出无约束级数非零且有限。 原名 w548559.v028199.w905617。-/
lemma fullSeriesFinitePositive {n m p : ℕ} (hp : 0 < p) {x : ℝ≥0∞} (hx : x < 1) :
    exponentSeries (n := n) (m := m) x (layerWeight p) (fun _ => True) ≠ 0 ∧
    exponentSeries (n := n) (m := m) x (layerWeight p) (fun _ => True) ≠ ⊤ := by
  rw [fullSeriesProduct]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : layerWeight p (v.1, v.2.val) ≠ 0 := by
    simp only [layerWeight]; exact mul_ne_zero (by omega) (pow_ne_zero _ hp.ne')
  exact (tsub_pos_of_lt (pow_lt_one₀ (by positivity) hx hw)).ne'
/-- 把各方向指数的总和代入二的幂。 原名 w548559.v028199.w482107。-/
lemma dyadicProductWeight (n : ℕ) : ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i) = 2 ^ n := by
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  have := geometricProduct (ι := Fin n) (fun _ => (2⁻¹ : ℝ≥0∞))
  rw [this]
  simp [ENNReal.one_sub_inv_two]
end CountImpl
end WVD
end
end

/- Q.M63779 → Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.CenterInvariant2
   直接导入 Q.M43683、Q.M28486。-/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
namespace MemSupportedPoleTheory
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}
/-- 以高层次数减去零层指数线性组合，形成带符号的权。 原名 w548559.w786859.w585824。-/
def torusWeight (p : ℕ) {n : ℕ} (e : Fin n → ℕ) (i0 : Fin n) (v : V n) : ℤ :=
  (higherWeight p i0 v : ℤ) - ∑ i, (e i : ℤ) * (constantIndicator i v : ℤ)
/-- 将带符号权的加权和展开为高层权与各零层项之差。 原名 w548559.w786859.w495409。-/
theorem torusWeightFormula (e : Fin n → ℕ) (i0 : Fin n) (a : V n →₀ ℕ) :
    Finsupp.weight (torusWeight p e i0) a =
      (Finsupp.weight (higherWeight p i0) a : ℤ) - ∑ i, (e i : ℤ) * (Finsupp.weight (constantIndicator i) a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, torusWeight, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, Nat.cast_mul]; ring
/-- 在第 i 个零层坐标，带符号权是相应指数的相反数。 原名 w548559.w786859.w559643。-/
theorem torusConstant (e : Fin n → ℕ) (i0 i : Fin n) : torusWeight p e i0 (i, 0) = -(e i : ℤ) := by
  simp [torusWeight, higherWeight, constantIndicator]
/-- 正层不受零层修正项影响。 原名 w548559.w786859.w558899。-/
theorem torusPositiveLayer (e : Fin n → ℕ) (i0 : Fin n) (v : V n) (hvAux : v.2 ≠ 0) :
    torusWeight p e i0 v = (higherWeight p i0 v : ℤ) := by
  have : ∀ i : Fin n, constantIndicator i v = 0 := fun i => by
    simp only [constantIndicator]; rw [if_neg]; rintro rfl; exact hvAux rfl
  simp [torusWeight, this]
/-- 用零层和高层次数的限制控制中心变换后的滤过层。 原名 w548559.w786859.v233583。-/
theorem centerInvariant {K : Type*} [Field K] [CharP K p] [Algebra k K] {Φ : MulSubgroups K} {τ : K} (hΦ : Loc Φ τ)
    (hk : ∀ c : k, algebraMap k K c ∈ Φ.F 0) (hP : AuxiliaryHypotheses B' m μ₁ μ₂ T P) (b : β)
    {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0) {E : ℕ} (hE : ∀ i, e i + m + 1 ≤ E)
    {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (hZImpl : AnalyticAtH Φ 0 m Z) (hZ0 : Z.coeff 0 = τ) (hS : ∀ i, AnalyticAtH Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, AnalyticAtH Φ (-(E : ℤ)) m (η i))
    (hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i) :
    ev k (arActA (B' b) (fun i => Z ^ e i * S i + η i)) P ∈
      Φ.F (-((μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) : ℕ) : ℤ)) := by
  classical
  obtain ⟨y, hy0, hyjImpl, htrImpl⟩ := chartTruncation hΦ he hE hZImpl hZ0 hS hS0 hη
  rw [evaluateTruncated hP.supp (z' := arActA (B' b) (wittChart p e i0 y))
    (fun i => wittVecE7 (B' b) (z := fun i => Z ^ e i * S i + η i) htrImpl i)]
  set Q := ev k (arActA (B' b) (wittChart p e i0 (X : V n → MvPolynomial (V n) k))) P with hQEqAdd
  have h1 : ev k (arActA (B' b) (wittChart p e i0 y)) P = aeval y Q := by
    rw [hQEqAdd, sfE]
    congr 2
    funext i
    rw [wittEqAct]
    congr 2
    funext i'
    rw [mapChart]
    simp
  rw [h1]
  have hQs : Q ∈ supported k {v : V n | v.2 ≤ m} :=
    actionSupported (fun i => chartPolynomialSupported m e i0 i) (B' b) hP.supp
  refine MulSubgroups.mvPLeSupp Φ hΦ.mono hk (torusWeight p e i0) y _ Q ?_ ?_
  · intro v hvAux
    have hvm : v.2 ≤ m := (mem_supported.1 hQs) hvAux
    obtain ⟨i, j⟩ := v
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [torusConstant]; exact hy0 i
    · rw [torusPositiveLayer e i0 (i, j) (Nat.pos_iff_ne_zero.1 hj)]
      exact hyjImpl i j hj hvm
  · intro a ha
    rw [torusWeightFormula]
    have valuationWithZero_4 := hP.pole b e i0 a ha
    have hlo : μ₁ * ∑ i, e i ≤ ∑ i, e i * Finsupp.weight (constantIndicator i) a := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (hP.lo b e i0 i a ha)
    have hScIdentity_5 : ((μ₁ * ∑ i, e i : ℕ) : ℤ) ≤ ∑ i, (e i : ℤ) * (Finsupp.weight (constantIndicator i) a : ℤ) := by
      exact_mod_cast hlo
    have hFinsuppEqBy_2 : (Finsupp.weight (higherWeight p i0) a : ℤ) ≤ ((μ₂ + 2 * T * ∑ i, e i : ℕ) : ℤ) := by
      exact_mod_cast valuationWithZero_4
    rw [Nat.cast_sub hM]
    linarith
end MemSupportedPoleTheory
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}
end WVD
end
end

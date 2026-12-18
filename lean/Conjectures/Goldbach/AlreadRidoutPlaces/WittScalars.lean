import Mathlib
import Conjectures.Goldbach.AlreadRidoutPlaces.FilteredWitt

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 估计基环映射后辅助多项式及其系数的次数。 -/

/- Q.M85062 → Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.AlgebraMapLeMul
   直接导入 Q.M28486、Q.M57844、Q.M49862。-/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
namespace EmbDomainInjectiveTsumSumTheory
/-- 把有限层的变量索引嵌入全部层的指标集。 原名 w548559.w992120.w441847。-/
def variableEmbedding (n m : ℕ) : Fin n × Fin (m + 1) ↪ V n :=
  ⟨fun v => (v.1, v.2.val), fun x y h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)⟩
/-- 将指数表沿索引嵌入延拓为有限支集指数。 原名 w548559.w992120.v602423。-/
def extendExponent {n m : ℕ} (a : ExponentGrid n m) : V n →₀ ℕ :=
  Finsupp.embDomain (variableEmbedding n m) (Finsupp.equivFunOnFinite.symm a)
variable {n m : ℕ}
/-- 指标嵌入单射保证延拓指数唯一。 原名 w548559.w992120.w624309。-/
theorem extendExponentInjective : Function.Injective (extendExponent (n := n) (m := m)) := fun _ _ h =>
  Finsupp.equivFunOnFinite.symm.injective (Finsupp.embDomain_injective _ h)
/-- 计算延拓的指数在原网格坐标上的值。 原名 w548559.w992120.w015062。-/
theorem extendExponentApply (a : ExponentGrid n m) (v : Fin n × Fin (m + 1)) : extendExponent a (v.1, v.2.val) = a v :=
  (Finsupp.embDomain_apply_self (variableEmbedding n m) _ v).trans (by simp)
/-- 延拓不改变多重指数的加权和。 原名 w548559.w992120.w862201。-/
theorem extendedWeight (w : V n → ℕ) (a : ExponentGrid n m) : Finsupp.weight w (extendExponent a) = a.wt w := by
  rw [Finsupp.weight_apply, extendExponent, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
  simp [ExponentGrid.wt, smul_eq_mul]
  rfl
/-- 从支集受限的指数恢复有限指数表。 原名 w548559.w992120.w513030。-/
theorem liftSupportedExponent {d : V n →₀ ℕ} (hd : ∀ v ∈ d.support, v.2 ≤ m) : ∃ a : ExponentGrid n m, extendExponent a = d := by
  refine ⟨fun v => d (v.1, v.2.val), ?_⟩
  ext ⟨i, j⟩
  by_cases hj : j ≤ m
  · exact extendExponentApply (fun v => d (v.1, v.2.val)) (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  · rw [extendExponent, Finsupp.embDomain_of_notMem_range]
    · by_contra h
      exact hj (hd _ (Finsupp.mem_support_iff.2 (Ne.symm h)))
    · rintro ⟨v, hvAux⟩
      apply hj
      have h2 : (v.2 : ℕ) = j := congrArg Prod.snd hvAux
      rw [← h2]; exact Nat.le_of_lt_succ v.2.2
/-- 用有限表表示符合支集限制的单项式指数。 原名 w548559.w992120.w293948。-/
theorem exponentRepresentative {k : Type*} [CommRing k] {Q : MvPolynomial (V n) k}
    (hQ : Q ∈ supported k {v : V n | v.2 ≤ m}) {d : V n →₀ ℕ} (hd : d ∈ Q.support) :
    ∃ a : ExponentGrid n m, extendExponent a = d :=
  liftSupportedExponent fun v hvAux => by
    rw [mem_supported] at hQ
    exact hQ (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨d, hd, hvAux⟩))
/-- 零层示性权的加权和正好是对应的指数。 原名 w548559.w992120.w683020。-/
theorem zeroLayerWeight (a : ExponentGrid n m) (i : Fin n) : a.wt (constantIndicator i) = a (i, 0) := by
  rw [ExponentGrid.wt, Fintype.sum_eq_single (i, 0)]
  · simp [constantIndicator]
  · intro v hvAux
    have : ((v.1, v.2.val) : V n) ≠ (i, 0) := by
      intro h; apply hvAux; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)
    simp [constantIndicator, this]
/-- 把总权重按各个坐标方向分拆求和。 原名 w548559.w992120.w680238。-/
theorem totalCoordinateWeight (p : ℕ) (a : ExponentGrid n m) : a.wt (dep15 p) = ∑ i, a.wt (coordinateWeight p i) := by
  simp only [ExponentGrid.wt, dep15, coordinateWeight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
/-- 计算由延拓指数指定的单项式。 原名 w548559.w992120.w408529。-/
theorem extendedMonomial {k : Type*} [CommRing k] (w : V n → ℕ) (a : ExponentGrid n m) :
    PolyH w (a.wt w) (monomial (extendExponent a) (1 : k)) := by
  intro d hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), extendedWeight]
section Poly
variable {k : Type*} [CommRing k]
/-- 对有限支集上的系数逐项构造多项式。 原名 w548559.w992120.v185148。-/
def assemblePolynomial (u : ExponentGrid n m →₀ k) : MvPolynomial (V n) k :=
  ∑ a ∈ u.support, monomial (extendExponent a) (u a)
/-- 在给定的延拓指数处读回原系数。 原名 w548559.w992120.w241109。-/
theorem assembledCoefficient (u : ExponentGrid n m →₀ k) (a : ExponentGrid n m) : AddMonoidAlgebra.coeff (assemblePolynomial u) (extendExponent a) = u a := by
  classical
  rw [assemblePolynomial, coeff_sum, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [coeff_monomial, if_neg]
    exact fun h => hb (extendExponentInjective h)
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]
/-- 从非零系数推出组装的多项式不为零。 原名 w548559.w992120.w284890。-/
theorem assembledNonzero {u : ExponentGrid n m →₀ k} (hu : u ≠ 0) : assemblePolynomial u ≠ 0 := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hu
  intro h
  apply ha
  rw [← assembledCoefficient u a, h]
  simp
/-- 组装多项式只涉及有限网格上的变量。 原名 w548559.w992120.w087870。-/
theorem assembledSupport (u : ExponentGrid n m →₀ k) : assemblePolynomial u ∈ supported k {v : V n | v.2 ≤ m} := by
  refine Subalgebra.sum_mem _ fun a _ => ?_
  rw [mem_supported]
  intro v hvAux
  obtain ⟨d, hd, hvAux⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 hvAux)
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), extendExponent, Finsupp.support_embDomain,
    Finset.mem_map] at hvAux
  obtain ⟨w, _, rfl⟩ := hvAux
  exact Nat.le_of_lt_succ w.2.2
/-- 展开线性作用后单项式系数的有限和表示。 原名 w548559.w992120.w580403。-/
theorem mappedCoefficient (φ : MvPolynomial (V n) k →ₐ[k] MvPolynomial (V n) k) (u : ExponentGrid n m →₀ k)
    (d : V n →₀ ℕ) :
    AddMonoidAlgebra.coeff (φ (assemblePolynomial u)) d = u.sum fun a t => t * AddMonoidAlgebra.coeff (φ (monomial (extendExponent a) 1)) d := by
  rw [assemblePolynomial, map_sum, coeff_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : monomial (extendExponent a) (u a) = u a • monomial (extendExponent a) (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, coeff_smul, smul_eq_mul]
end Poly
section ConstraintIndex
variable (p n m l c T : ℕ)
/-- 编录某个坐标方向的权重低于下限的指数表。 原名 w548559.w992120.w714813。-/
abbrev LowIndices := Σ i : Fin n, {a : ExponentGrid n m // a.wt (coordinateWeight p i) < l * T}
/-- 编录某个坐标方向的权重高于上限的指数表。 原名 w548559.w992120.w088129。-/
abbrev HighIndices := Σ i : Fin n, {a : ExponentGrid n m // (l + c) * T < a.wt (coordinateWeight p i)}
/-- 编录零层达到下限而坐标图中正层权重过大的指数表。 原名 w548559.w992120.w523937。-/
abbrev ChartIndices := Σ (e : Fin n → ℕ) (i0 : Fin n),
  {a : ExponentGrid n m // (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (higherWeight p i0)}
/-- 合并上下阈值与坐标图三类限制的指标。 原名 w548559.w992120.w895908。-/
abbrev ConstraintIndex := LowIndices p n m l T ⊕ HighIndices p n m l c T ⊕ ChartIndices p n m l c T
/-- 分情况指定每个系数约束对应的权重。 原名 w548559.w992120.w499190。-/
def constraintWeight : ConstraintIndex p n m l c T → ℕ
  | .inl x => x.2.1.wt (layerWeight p)
  | .inr (.inl x) => x.2.1.wt (layerWeight p)
  | .inr (.inr x) => x.2.2.1.wt (shiftedLayerWeight p)
/-- 用矩阵作用后的系数定义关于指数表的线性约束。 原名 w548559.w992120.v152324。-/
def coefficientConstraint [Fact p.Prime] {k : Type*} [CommRing k] (BbImpl : Matrix (Fin n) (Fin n) (WittVector p k)) :
    ConstraintIndex p n m l c T → ExponentGrid n m → k
  | .inl x, a' => AddMonoidAlgebra.coeff (ev k (arActA BbImpl (aevalId p k)) (monomial (extendExponent a') 1)) (extendExponent x.2.1)
  | .inr (.inl x), a' => AddMonoidAlgebra.coeff (ev k (arActA BbImpl (aevalId p k)) (monomial (extendExponent a') 1)) (extendExponent x.2.1)
  | .inr (.inr x), a' => AddMonoidAlgebra.coeff (ev k (arActA BbImpl (wittChart p x.1 x.2.1 (X : V n → MvPolynomial (V n) k))) (monomial (extendExponent a') 1)) (extendExponent x.2.2.1)
/-- 将满足谓词的子类型之和改写成带示性条件的级数。 原名 w548559.w992120.v200928。-/
theorem subtypeSeries (x : ℝ≥0∞) (w : V n → ℕ) (P : ExponentGrid n m → Prop) :
    ∑' a : {a : ExponentGrid n m // P a}, x ^ a.1.wt w = exponentSeries x w P := by
  rw [exponentSeries]
  exact (tsum_subtype {a | P a} (fun a => x ^ a.wt w)).trans
    (tsum_congr fun _ => rfl)
/-- 按指标类型展开各组权重的生成级数。 原名 w548559.w992120.w990455。-/
theorem constraintSeries (q : ℕ) (x : ℝ≥0∞) :
    ∑' cc : Option (Fin q) × ConstraintIndex p n m l c T, x ^ constraintWeight p n m l c T cc.2 =
      ((q + 1 : ℕ) : ℝ≥0∞) *
        (∑ i : Fin n, exponentSeries (m := m) x (layerWeight p) (fun a => a.wt (coordinateWeight p i) < l * T)
        + ∑ i : Fin n, exponentSeries (m := m) x (layerWeight p) (fun a => (l + c) * T < a.wt (coordinateWeight p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, exponentSeries (m := m) x (shiftedLayerWeight p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (higherWeight p i0))) := by
  rw [ENNReal.tsum_prod', tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.summable.tsum_sum ENNReal.summable,
    ← add_assoc]
  congr 1
  · congr 1
    · rw [ENNReal.tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => subtypeSeries n m x (layerWeight p) _
    · rw [ENNReal.tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => subtypeSeries n m x (layerWeight p) _
  · rw [ENNReal.tsum_sigma']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_sigma', tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => subtypeSeries n m x (shiftedLayerWeight p) _
end ConstraintIndex
section Main
variable {p : ℕ} [Fact p.Prime] {n m l c T : ℕ} {k : Type*} [Field k] [CharP k p]
/-- 将有效约束的权重与原单项式的层权比较。 原名 w548559.w992120.w648972。-/
theorem constraintWeightLe (BbImpl : Matrix (Fin n) (Fin n) (WittVector p k)) (cc : ConstraintIndex p n m l c T)
    (a' : ExponentGrid n m) (h : coefficientConstraint p n m l c T BbImpl cc a' ≠ 0) : constraintWeight p n m l c T cc ≤ a'.wt (layerWeight p) := by
  rcases cc with x | x | x
  · have := actionLayerDegree BbImpl (extendedMonomial (k := k) (layerWeight p) a') _ (mem_support_iff.2 h)
    rwa [extendedWeight] at this
  · have := actionLayerDegree BbImpl (extendedMonomial (k := k) (layerWeight p) a') _ (mem_support_iff.2 h)
    rwa [extendedWeight] at this
  · have := chartActionDegree BbImpl x.1 x.2.1 (extendedMonomial (k := k) (layerWeight p) a') _ (mem_support_iff.2 h)
    rwa [extendedWeight] at this
variable {BbImpl : Matrix (Fin n) (Fin n) (WittVector p k)} {u : ExponentGrid n m →₀ k}
/-- 从高权系数消失推出给定方向的次数上界。 原名 w548559.w992120.w920545。-/
theorem constrainedDegree (hu : ∀ cc, (u.sum fun a t => t * coefficientConstraint p n m l c T BbImpl cc a) = 0) (i : Fin n) :
    PolyH (coordinateWeight p i) ((l + c) * T) (ev k (arActA BbImpl (aevalId p k)) (assemblePolynomial u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := exponentRepresentative (actionSupported (evaluationSupported m) BbImpl (assembledSupport u)) hd
  rw [extendedWeight]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [mappedCoefficient]
  exact hu (.inr (.inl ⟨i, a, h⟩))
/-- 从低权系数消失推出单项式支集的次数下界。 原名 w548559.w992120.w478423。-/
theorem constrainedSupport (hu : ∀ cc, (u.sum fun a t => t * coefficientConstraint p n m l c T BbImpl cc a) = 0) (i : Fin n) :
    SuppFinsupp (coordinateWeight p i) (l * T) (ev k (arActA BbImpl (aevalId p k)) (assemblePolynomial u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := exponentRepresentative (actionSupported (evaluationSupported m) BbImpl (assembledSupport u)) hd
  rw [extendedWeight]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [mappedCoefficient]
  exact hu (.inl ⟨i, a, h⟩)
/-- 从坐标图上的系数约束推出代换后的加权次数界。 原名 w548559.w992120.w195994。-/
theorem constrainedChartDegree (hu : ∀ cc, (u.sum fun a t => t * coefficientConstraint p n m l c T BbImpl cc a) = 0)
    (e : Fin n → ℕ) (i0 : Fin n) :
    PolyH (higherWeight p i0) ((l + c) * T + 2 * T * ∑ i, e i)
      (ev k (arActA BbImpl (wittChart p e i0 (X : V n → MvPolynomial (V n) k))) (assemblePolynomial u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ :=
    exponentRepresentative (actionSupported (chartPolynomialSupported m e i0) BbImpl (assembledSupport u)) hd
  have hlo : ∀ i, l * T ≤ a (i, 0) := fun i => by
    have := chartActionBound BbImpl e i0 i (constrainedSupport hu i) _ hd
    rwa [extendedWeight, zeroLayerWeight] at this
  rw [extendedWeight]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [mappedCoefficient]
  exact hu (.inr (.inr ⟨e, i0, a, hlo, h⟩))
end Main
end EmbDomainInjectiveTsumSumTheory
end WVD
end
end

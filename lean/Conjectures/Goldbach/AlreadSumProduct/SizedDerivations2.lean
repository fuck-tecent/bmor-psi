import Conjectures.Goldbach.AlreadSumProduct.SizedDerivations

set_option maxHeartbeats 2000000 in
section

/-
原证明由 Levent Alpöge、匿名合作者与 Claude 完成。
原版 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
原始项目 Arithmetic/project-03/src，节首 P.M 编号对应 P 目录内的原文件。
本版按证明依赖合并文件，重命名并适配 4.36.0，补充中文说明。
完整许可与声明见 AlreadSumProduct.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 追踪导子及其李括号的规模。 -/

/- P.M49938 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc MvPolynomial
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
open Arithmetic.V.SharpForm.SizedCommutatorApplyTheory
open Fintype (card)
namespace LiftBoundCondCond_2
section Norm
variable {σ : Type}
/-- 估计 supportCoeff (P + Q) 的上界。 -/ theorem supportCoeffBound_3 (P Q : MvPolynomial σ ℤ) : supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := by
  classical
  unfold supportCoeff
  calc ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs
      ≤ ∑ m ∈ P.support ∪ Q.support, ((P + Q).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg support_add (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ m ∈ P.support ∪ Q.support, ((P.coeff m).natAbs + (Q.coeff m).natAbs) :=
        Finset.sum_le_sum fun m _ => by
          rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]; exact Int.natAbs_add_le _ _
    _ = ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact (Finset.sum_subset (s₁ := P.support) Finset.subset_union_left
            (fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm])).symm
        · exact (Finset.sum_subset (s₁ := Q.support) Finset.subset_union_right
            (fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm])).symm
/-- 证明 supportCoeff (-P) = supportCoeff P。 -/ theorem supportCoeffEq (P : MvPolynomial σ ℤ) : supportCoeff (-P) = supportCoeff P := by
  simp [supportCoeff, support_neg]
/-- 化简左端为 1。 -/ theorem supportCoeffEqOne_2 (i : σ) : supportCoeff (X i : MvPolynomial σ ℤ) = 1 := by
  classical
  simp [supportCoeff, support_X, coeff_X]
/-- 化简左端为 1。 -/ theorem supportCoeffLeOne_5 (i j : σ) : supportCoeff (X i * X j : MvPolynomial σ ℤ) = 1 := by
  classical
  rw [MvPolynomial.X, MvPolynomial.X, monomial_mul_monomial, mul_one]
  simp [supportCoeff, support_monomial, coeff_monomial]
/-- 以 card κ 作为系数大小的上界。 -/ theorem supportCoeffLeCard_3 {κ : Type} [Fintype κ] :
    supportCoeff (∑ i : κ, X i : MvPolynomial κ ℤ) ≤ card κ := by
  classical
  rw [Finset.card_univ.symm]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [supportCoeff]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact (supportCoeffBound_3 _ _).trans (by rw [supportCoeffEqOne_2]; omega)
/-- 证明多项式的次数及系数界。 -/ theorem matrixAux_192 {X M a : ℕ} (hX : 2 ≤ X) (haM : a ≤ M) (P : MvPolynomial σ ℤ)
    (hd : P.totalDegree ≤ 2)
    (hn : supportCoeff P ≤ a + 2) : MatDer X (size M) P := by
  refine ⟨hd.trans (sizeBound_4P2377 M), hn.trans ?_⟩
  have h1 : M < 2 ^ M := Nat.lt_two_pow_self
  have h2 : 2 ^ M < 2 ^ 2 ^ M := Nat.lt_two_pow_self
  have h3 : size M < X ^ size M := Nat.lt_pow_self (by omega)
  unfold size at h3 ⊢
  omega
end Norm
section CoeffEvalH
variable {𝒢 : Germ ℚ} {a X M : ℕ}
/-- 证明条件 𝒢.MidMask a X M' k'。 -/ theorem sizeDim {M' k k' : ℕ} (h : 𝒢.MidMask a X M k) (ha : a ≤ M')
    (hle : M' + dimA a k' ≤ M + dimA a k) :
    𝒢.MidMask a X M' k' := by
  obtain ⟨h1, -, h3, h4⟩ := h
  exact ⟨h1, ha, h3, fun H hH hS => h4 H hH ⟨hS.1.trans (sizeBound_2 hle),
    hS.2.trans (Nat.pow_le_pow_right (by omega) (sizeBound_2 hle))⟩⟩
variable (hR : CharZeroGermCond)
include hR
/-- 证明函数属于指定子环且规模受控。 -/ theorem polynomialEq_5 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) {f g : 𝒢.K}
    (hf : 𝒢.CoeffEvalH X M f) (hg : 𝒢.CoeffEvalH X M g) : 𝒢.CoeffEvalH X (M + dimA a 1) (f * g) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 (Fin 2) ![f, g] (MvPolynomial.X 0 * MvPolynomial.X 1) hs haM hX
    (by simp only [Fintype.card_fin]
        exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num))
    (fun l => by fin_cases l <;> simpa) (matrixAux_192 hX haM _ ((totalDegree_mul _ _).trans (by simp))
      (by rw [supportCoeffLeOne_5]; omega))
  simpa using h
/-- 证明函数属于指定子环且规模受控。 -/ theorem dimAux_12 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) {f g : 𝒢.K}
    (hf : 𝒢.CoeffEvalH X M f) (hg : 𝒢.CoeffEvalH X M g) : 𝒢.CoeffEvalH X (M + dimA a 1) (f - g) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 (Fin 2) ![f, g] (MvPolynomial.X 0 - MvPolynomial.X 1) hs haM hX
    (by simp only [Fintype.card_fin]
        exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num))
    (fun l => by fin_cases l <;> simpa) (matrixAux_192 hX haM _ ((totalDegree_sub _ _).trans (by simp))
      (by rw [sub_eq_add_neg]
          refine (supportCoeffBound_3 _ _).trans ?_
          rw [supportCoeffEq, supportCoeffEqOne_2, supportCoeffEqOne_2]
          omega))
  simpa using h
/-- 证明有限和满足 CoeffEvalH 条件。 -/ theorem cardMembership_4 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) {κ : Type} [Fintype κ] (hκ : card κ ≤ a)
    {t : κ → 𝒢.K} (ht : ∀ i, 𝒢.CoeffEvalH X M (t i)) : 𝒢.CoeffEvalH X (M + dimA a 1) (∑ i, t i) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 κ t (∑ i, MvPolynomial.X i) hs haM hX
    (hκ.trans Nat.lt_two_pow_self.le) ht
    (matrixAux_192 hX haM _ ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => by simp))
      (supportCoeffLeCard_3.trans (by omega)))
  simpa using h
/-- 证明函数属于指定子环且规模受控。 -/ theorem dimAux_15 {f : 𝒢.K} {d : Derivation ℚ 𝒢.K 𝒢.K} (hr : 𝒢.MidMask a X M 2) (hf : 𝒢.CoeffEvalH X M f)
    (hd : ∀ i, 𝒢.CoeffEvalH X M (d (𝒢.T i))) : 𝒢.CoeffEvalH X (M + dimA a 2) (d f) :=
  (hR ℚ 𝒢 a X M).2.2.2.2.2.1 f d hr hf hd
/-- 证明函数属于指定子环且规模受控。 -/ theorem addDistinct {f : 𝒢.K} (hr : 𝒢.MidMask a X M 0) (hf : 𝒢.CoeffEvalH X M f) : 𝒢.CoeffEvalH X (M + 1) f⁻¹ :=
  ((hR ℚ 𝒢 a X M).2.2.2.2.1 f hr hf).2
/-- 证明 𝒢.z.val f 非零。 -/ theorem valuationNeZero {f : 𝒢.K} (hr : 𝒢.MidMask a X M 0) (hf : 𝒢.CoeffEvalH X M f) (h : f ≠ 0) :
    𝒢.z.val f ≠ 0 :=
  ((hR ℚ 𝒢 a X M).2.2.2.2.1 f hr hf).1 h
end CoeffEvalH
section Values
variable {𝒢 : Germ ℚ}
/-- 证明 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩。 -/ theorem pointEq {y : 𝒢.K} (h : y ∈ 𝒢.z.A) : 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := by
  simp [PtA.val, h]
/-- 给出 𝒢.z.val (y + y') 的等价表达式。 -/ theorem addNeRat {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y + y') = 𝒢.z.val y + 𝒢.z.val y' := by
  rw [pointEq h, pointEq h', pointEq (add_mem h h'), ← map_add]; rfl
/-- 给出 𝒢.z.val (y * y') 的等价表达式。 -/ theorem algMap2 {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y * y') = 𝒢.z.val y * 𝒢.z.val y' := by
  rw [pointEq h, pointEq h', pointEq (mul_mem h h'), ← map_mul]; rfl
/-- 给出 𝒢.z.val (y - y') 的等价表达式。 -/ theorem valuationBound_11 {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y - y') = 𝒢.z.val y - 𝒢.z.val y' := by
  rw [pointEq h, pointEq h', pointEq (sub_mem h h'), ← map_sub]; rfl
/-- 证明 𝒢.z.val 0 = 0。 -/ theorem valEqZero2 : 𝒢.z.val 0 = 0 := by
  rw [pointEq (zero_mem _), ← map_zero 𝒢.z.φ]; rfl
/-- 证明 𝒢.z.val 1 = 1。 -/ theorem valEqOne : 𝒢.z.val 1 = 1 := by
  rw [pointEq (one_mem _), ← map_one 𝒢.z.φ]; rfl
/-- 归纳得所列各项有限和条件。 -/ theorem algebraMapEqSum {β : Type} (s : Finset β) {t : β → 𝒢.K} (h : ∀ j, t j ∈ 𝒢.z.A) :
    (∑ j ∈ s, t j) ∈ 𝒢.z.A ∧ 𝒢.z.val (∑ j ∈ s, t j) = ∑ j ∈ s, 𝒢.z.val (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [valEqZero2]⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨add_mem (h i) ih.1, by rw [addNeRat (h i) ih.1, ih.2]⟩
/-- 分类得 𝒢.z.val y⁻¹ = (𝒢.z.val y)⁻¹。 -/ theorem eqOrNeInvZeroEq {y : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y⁻¹ ∈ 𝒢.z.A) : 𝒢.z.val y⁻¹ = (𝒢.z.val y)⁻¹ := by
  by_cases hy : y = 0
  · simp [hy, valEqZero2]
  · refine (eq_inv_of_mul_eq_one_right ?_)
    rw [← algMap2 h h', mul_inv_cancel₀ hy, valEqOne]
/-- 证明 y⁻¹ ∈ 𝒢.z.A。 -/ theorem isLocalMem {y : 𝒢.K} (h : y ∈ 𝒢.z.A) (hvAux : 𝒢.z.val y ≠ 0) : y⁻¹ ∈ 𝒢.z.A :=
  𝒢.isLocal y h hvAux
/-- 证明所列各项条件。 -/ theorem nEq_39 (n : ℤ) : (n : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (n : 𝒢.K) = n := by
  refine ⟨intCast_mem _ n, ?_⟩
  rw [pointEq (intCast_mem _ n), show (⟨(n : 𝒢.K), intCast_mem _ n⟩ : 𝒢.z.A) = (n : 𝒢.z.A) from
    Subtype.ext (by simp), map_intCast]
/-- 证明所列各项条件。 -/ theorem rEq_5 (q : ℚ) : (q : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (q : 𝒢.K) = q := by
  obtain ⟨hn, hValLeOne⟩ := nEq_39 (𝒢 := 𝒢) q.num
  obtain ⟨hd, hRangeNotMem⟩ := nEq_39 (𝒢 := 𝒢) q.den
  have hd0Aux : 𝒢.z.val ((q.den : ℤ) : 𝒢.K) ≠ 0 := by rw [hRangeNotMem]; exact_mod_cast q.den_ne_zero
  have hi := isLocalMem hd hd0Aux
  have hq : (q : 𝒢.K) = (q.num : 𝒢.K) * ((q.den : ℤ) : 𝒢.K)⁻¹ := by
    rw [Rat.cast_def, div_eq_mul_inv]; norm_cast
  rw [hq]
  refine ⟨mul_mem hn hi, ?_⟩
  rw [algMap2 hn hi, eqOrNeInvZeroEq hd hi, hValLeOne, hRangeNotMem]
  push_cast
  rw [← div_eq_mul_inv, Rat.num_div_den]
/-- 证明所列各项积条件。 -/ theorem mulEq_741 (q : ℚ) {y : 𝒢.K} (h : y ∈ 𝒢.z.A) :
    (q : 𝒢.K) * y ∈ 𝒢.z.A ∧ 𝒢.z.val ((q : 𝒢.K) * y) = q * 𝒢.z.val y := by
  obtain ⟨hq, hqv⟩ := rEq_5 (𝒢 := 𝒢) q
  exact ⟨mul_mem hq h, by rw [algMap2 hq h, hqv]⟩
/-- 给出 (∑ j, e j • v j) y 的等价表达式。 -/ theorem lamEq_33 {β : Type} [Fintype β] (e : β → ℚ) (v : β → Derivation ℚ 𝒢.K 𝒢.K) (y : 𝒢.K) :
    (∑ j, e j • v j) y = ∑ j, (e j : 𝒢.K) * v j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, Rat.smul_def]
/-- 证明所列各项有限和条件。 -/ theorem evalEvalEqMap {β : Type} [Fintype β] (e : β → ℚ) (v : β → Derivation ℚ 𝒢.K 𝒢.K) {y : 𝒢.K}
    (h : ∀ j, v j y ∈ 𝒢.z.A) :
    (∑ j, e j • v j) y ∈ 𝒢.z.A ∧ 𝒢.z.val ((∑ j, e j • v j) y) = ∑ j, e j * 𝒢.z.val (v j y) := by
  rw [lamEq_33]
  obtain ⟨h1, h2⟩ := algebraMapEqSum (𝒢 := 𝒢) Finset.univ fun j => (mulEq_741 (e j) (h j)).1
  exact ⟨h1, by rw [h2]; exact Finset.sum_congr rfl fun j _ => (mulEq_741 (e j) (h j)).2⟩
/-- 证明 𝒢.z.val M.det = (M.map 𝒢.z.val).det。 -/ theorem detEqMatrix {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n 𝒢.K)
    (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    𝒢.z.val M.det = (M.map 𝒢.z.val).det := by
  let MA : Matrix n n 𝒢.z.A := Matrix.of fun i j => ⟨M i j, h i j⟩
  have hM : M = 𝒢.z.A.subtype.mapMatrix MA := by ext i j; rfl
  have hdetAux : M.det = 𝒢.z.A.subtype MA.det := by rw [hM, RingHom.map_det]
  have hmem : 𝒢.z.A.subtype MA.det ∈ 𝒢.z.A := MA.det.2
  rw [hdetAux, pointEq hmem, show (⟨𝒢.z.A.subtype MA.det, hmem⟩ : 𝒢.z.A) = MA.det from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [MA, pointEq (h i j)]
end Values
section SubgroupCoreConditionCondition
variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
/-- 用多项式取值定义 derivationAux_100。 -/ def derivationAux_100 (f g : ι → K) : Derivation ℚ K K →ₗ[K] K where
  toFun := aevalAux_2 f g
  map_add' d e := by
    simp only [aevalAux_2, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]
  map_smul' k d := by
    simp only [aevalAux_2, Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
/-- 由外延性得 q • d = (q : K) • d。 -/ theorem derivationSmulApplyEq (q : ℚ) (d : Derivation ℚ K K) : q • d = (q : K) • d := by
  ext y; simp [Derivation.smul_apply, Rat.smul_def]
/-- 给出 aevalAux_2 f g (q • d) 的等价表达式。 -/ theorem aevalEq_355 (f g : ι → K) (q : ℚ) (d : Derivation ℚ K K) :
    aevalAux_2 f g (q • d) = (q : K) * aevalAux_2 f g d := by
  rw [derivationSmulApplyEq]; exact (derivationAux_100 f g).map_smul _ _
/-- 给出 aevalAux_2 f g (∑ j ∈ s, d j) 的等价表达式。 -/ theorem aevalEq_352 (f g : ι → K) {β : Type} (s : Finset β) (d : β → Derivation ℚ K K) :
    aevalAux_2 f g (∑ j ∈ s, d j) = ∑ j ∈ s, aevalAux_2 f g (d j) := map_sum (derivationAux_100 f g) d s
/-- 证明 aevalAux_2 f g (-d) = -aevalAux_2 f g d。 -/ theorem aevalEq_233 (f g : ι → K) (d : Derivation ℚ K K) : aevalAux_2 f g (-d) = -aevalAux_2 f g d :=
  map_neg (derivationAux_100 f g) d
/-- 化简左端为 c⁻¹ * aevalAux_2 f g d。 -/ theorem aevalEq_391 (f g : ι → K) (c : K) (d : Derivation ℚ K K) :
    aevalAux_2 f (fun i => g i / c) d = c⁻¹ * aevalAux_2 f g d := by
  simp only [aevalAux_2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
/-- 证明 aevalAux_2 f g d = aevalAux_2 f' g' d。 -/ theorem aevalEq_271 {κ' : Type} [Fintype κ'] (f g : ι → K) (f' g' : κ' → K) {β : Type}
    (b : β → Derivation ℚ K K) (h : ∀ x, aevalAux_2 f g (b x) = aevalAux_2 f' g' (b x))
    {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K (Set.range b)) :
    aevalAux_2 f g d = aevalAux_2 f' g' d :=
  LinearMap.eqOn_span (f := derivationAux_100 f g) (g := derivationAux_100 f' g')
    (by rintro _ ⟨x, rfl⟩; exact h x) hd
end SubgroupCoreConditionCondition
section hFAux_6
variable {𝒢 : Germ ℚ} {κ : Type} [Fintype κ]
/-- 给出 𝒢.z.val (aevalAux_2 F G d) 的等价表达式。 -/ theorem aevalEqSum_7 (F G : κ → 𝒢.K) (d : Derivation ℚ 𝒢.K 𝒢.K) (hG : ∀ i, G i ∈ 𝒢.z.A)
    (hd : ∀ i, d (F i) ∈ 𝒢.z.A) (hF : ∀ i, F i ∈ 𝒢.z.A) (hF' : ∀ i, (F i)⁻¹ ∈ 𝒢.z.A) :
    𝒢.z.val (aevalAux_2 F G d) = ∑ i, 𝒢.z.val (G i) * (𝒢.z.val (d (F i)) / 𝒢.z.val (F i)) := by
  have he : aevalAux_2 F G d = ∑ i, G i * (d (F i) * (F i)⁻¹) := by simp [aevalAux_2, div_eq_mul_inv]
  have hm : ∀ i, d (F i) * (F i)⁻¹ ∈ 𝒢.z.A := fun i => mul_mem (hd i) (hF' i)
  rw [he, (algebraMapEqSum Finset.univ fun i => mul_mem (hG i) (hm i)).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [algMap2 (hG i) (hm i), algMap2 (hd i) (hF' i), eqOrNeInvZeroEq (hF i) (hF' i), div_eq_mul_inv]
/-- 证明 submodDerivation F G v h ∈ 𝒢.z.A 等条件。 -/ theorem submodDerivationEqSum (F G : κ → 𝒢.K) (v h : Derivation ℚ 𝒢.K 𝒢.K) (hFAux_4 : ∀ i, v (G i) ∈ 𝒢.z.A)
    (hFAux_3 : ∀ i, h (G i) ∈ 𝒢.z.A) (hFAux_2 : ∀ i, v (F i) ∈ 𝒢.z.A) (hFAux_5 : ∀ i, h (F i) ∈ 𝒢.z.A)
    (hF : ∀ i, F i ∈ 𝒢.z.A) (hF' : ∀ i, (F i)⁻¹ ∈ 𝒢.z.A) :
    submodDerivation F G v h ∈ 𝒢.z.A ∧ 𝒢.z.val (submodDerivation F G v h) =
      ∑ i, (𝒢.z.val (h (G i)) * (𝒢.z.val (v (F i)) / 𝒢.z.val (F i)) -
        𝒢.z.val (v (G i)) * (𝒢.z.val (h (F i)) / 𝒢.z.val (F i))) := by
  have he : submodDerivation F G v h =
      ∑ i, (h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹)) := by
    simp [submodDerivation, div_eq_mul_inv]
  have hm : ∀ i, h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹) ∈ 𝒢.z.A := fun i =>
    sub_mem (mul_mem (hFAux_3 i) (mul_mem (hFAux_2 i) (hF' i))) (mul_mem (hFAux_4 i) (mul_mem (hFAux_5 i) (hF' i)))
  obtain ⟨h1, h2⟩ := algebraMapEqSum Finset.univ hm
  rw [he]
  refine ⟨h1, h2.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [valuationBound_11 (mul_mem (hFAux_3 i) (mul_mem (hFAux_2 i) (hF' i)))
      (mul_mem (hFAux_4 i) (mul_mem (hFAux_5 i) (hF' i))),
    algMap2 (hFAux_3 i) (mul_mem (hFAux_2 i) (hF' i)), algMap2 (hFAux_4 i) (mul_mem (hFAux_5 i) (hF' i)),
    algMap2 (hFAux_2 i) (hF' i), algMap2 (hFAux_5 i) (hF' i), eqOrNeInvZeroEq (hF i) (hF' i), div_eq_mul_inv,
    div_eq_mul_inv]
variable {a X M : ℕ} (hR : CharZeroGermCond)
include hR
/-- 证明函数属于指定子环且规模受控。 -/ theorem dimAeval (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) (hκ : card κ ≤ a)
    (hr : 𝒢.MidMask a X M 2) {F G : κ → 𝒢.K} (hF : ∀ i, 𝒢.CoeffEvalH X M (F i)) (hG : ∀ i, 𝒢.CoeffEvalH X M (G i))
    {v : Derivation ℚ 𝒢.K 𝒢.K} (hvAux : ∀ j, 𝒢.CoeffEvalH X M (v (𝒢.T j))) :
    𝒢.CoeffEvalH X (M + dimA a 2 + 4 * dimA a 1) (aevalAux_2 F G v) := by
  have hr0 : 𝒢.MidMask a X M 0 :=
    sizeDim hr haM (by have := dimBound_2 a (show 0 ≤ 2 by omega); omega)
  have h1 : 1 ≤ dimA a 2 := oneLeLog_3 a 2
  have hFAux_2 : ∀ i, 𝒢.CoeffEvalH X (M + dimA a 2) (v (F i)) := fun i => dimAux_15 hR hr (hF i) hvAux
  have hFi : ∀ i, 𝒢.CoeffEvalH X (M + dimA a 2) (F i)⁻¹ := fun i =>
    sizedAux_2 (by omega) le_rfl (by omega) (addDistinct hR hr0 (hF i))
  have ht : ∀ i, 𝒢.CoeffEvalH X (M + dimA a 2 + dimA a 1 + dimA a 1) (G i * (v (F i) * (F i)⁻¹)) :=
    fun i =>
    polynomialEq_5 hR hs (by omega) hX ha (sizedAux_2 (by omega) le_rfl (by omega) (hG i))
      (polynomialEq_5 hR hs (by omega) hX ha (hFAux_2 i) (hFi i))
  have hsum := cardMembership_4 hR hs (by omega) hX hκ ht
  have he : aevalAux_2 F G v = ∑ i, G i * (v (F i) * (F i)⁻¹) := by simp [aevalAux_2, div_eq_mul_inv]
  rw [he]
  exact sizedAux_2 (by omega) le_rfl (by omega) hsum
/-- 证明函数属于指定子环且规模受控。 -/ theorem dimSubmodDerivation (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) (hκ : card κ ≤ a)
    (hr : 𝒢.MidMask a X M 2) {F G : κ → 𝒢.K} (hF : ∀ i, 𝒢.CoeffEvalH X M (F i)) (hG : ∀ i, 𝒢.CoeffEvalH X M (G i))
    {v h : Derivation ℚ 𝒢.K 𝒢.K} (hvAux : ∀ j, 𝒢.CoeffEvalH X M (v (𝒢.T j)))
    (hh : ∀ j, 𝒢.CoeffEvalH X M (h (𝒢.T j))) :
    𝒢.CoeffEvalH X (M + dimA a 2 + 4 * dimA a 1) (submodDerivation F G v h) := by
  have hr0 : 𝒢.MidMask a X M 0 :=
    sizeDim hr haM (by have := dimBound_2 a (show 0 ≤ 2 by omega); omega)
  have h1 : 1 ≤ dimA a 2 := oneLeLog_3 a 2
  have hFi : ∀ i, 𝒢.CoeffEvalH X (M + dimA a 2) (F i)⁻¹ := fun i =>
    sizedAux_2 (by omega) le_rfl (by omega) (addDistinct hR hr0 (hF i))
  have hq : ∀ (d e : Derivation ℚ 𝒢.K 𝒢.K), (∀ j, 𝒢.CoeffEvalH X M (d (𝒢.T j))) →
      (∀ j, 𝒢.CoeffEvalH X M (e (𝒢.T j))) →
      ∀ i, 𝒢.CoeffEvalH X (M + dimA a 2 + dimA a 1 + dimA a 1) (d (G i) * (e (F i) * (F i)⁻¹)) :=
    fun d e hd he i => polynomialEq_5 hR hs (by omega) hX ha
      (sizedAux_2 (by omega) le_rfl (by omega) (dimAux_15 hR hr (hG i) hd))
      (polynomialEq_5 hR hs (by omega) hX ha (dimAux_15 hR hr (hF i) he) (hFi i))
  have ht := fun i => dimAux_12 hR hs (by omega) hX ha (hq h v hh hvAux i) (hq v h hvAux hh i)
  have hsum := cardMembership_4 hR hs (by omega) hX hκ ht
  have he : submodDerivation F G v h =
      ∑ i, (h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹)) := by
    simp [submodDerivation, div_eq_mul_inv]
  rw [he]
  exact sizedAux_2 (by omega) le_rfl (by omega) hsum
end hFAux_6
/-- 由外延性得 ⁅q • d, e⁆ = q • ⁅d, e⁆。 -/ theorem derivationCommutatorApplyEq_2 {K : Type} [Field K] [CharZero K] (q : ℚ) (d e : Derivation ℚ K K) :
    ⁅q • d, e⁆ = q • ⁅d, e⁆ := by
  ext t
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_sub,
    Derivation.map_smul_of_tower]
/-- 由外延性得 ⁅d, q • e⁆ = q • ⁅d, e⁆。 -/ theorem derivationCommutatorApplyEq_3 {K : Type} [Field K] [CharZero K] (q : ℚ) (d e : Derivation ℚ K K) :
    ⁅d, q • e⁆ = q • ⁅d, e⁆ := by
  ext t
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_sub,
    Derivation.map_smul_of_tower]
/-- 给出 aevalAux_2 的计算公式。 -/ theorem aevalEq_354 {K κ : Type} [Field K] [CharZero K] [Fintype κ] {r c : ℕ} (f g : κ → K)
    (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ K K)
    (hradAux : ∀ a x, aevalAux_2 f g ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0)
    (isUnitComap toExtAux_23 : Fin r → ℚ) (y y' : Fin c → ℚ) :
    aevalAux_2 f g ⁅∑ x, Sum.elim isUnitComap y x • b (.inl x), ∑ x, Sum.elim toExtAux_23 y' x • b (.inl x)⁆ =
      ∑ i, ∑ j, (y i : K) * ((y' j : K) * aevalAux_2 f g ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆) := by
  have hAevalEq_90 : ∀ i a, aevalAux_2 f g ⁅b (.inl (.inr i)), b (.inl (.inl a))⁆ = 0 := fun i a => by
    rw [← lie_skew, aevalEq_233, hradAux, neg_zero]
  have hinAux : ∀ d : Derivation ℚ K K, aevalAux_2 f g ⁅d, ∑ x, Sum.elim toExtAux_23 y' x • b (.inl x)⁆ =
      ∑ x, ((Sum.elim toExtAux_23 y' x : ℚ) : K) * aevalAux_2 f g ⁅d, b (.inl x)⁆ := fun d => by
    rw [lie_sum, aevalEq_352]
    exact Finset.sum_congr rfl fun x _ => by rw [derivationCommutatorApplyEq_3, aevalEq_355]
  rw [sum_lie, aevalEq_352, Fintype.sum_sum_type]
  have h1 : ∀ a, aevalAux_2 f g
      ⁅Sum.elim isUnitComap y (.inl a) • b (.inl (.inl a)), ∑ x, Sum.elim toExtAux_23 y' x • b (.inl x)⁆ = 0 := by
    intro a
    rw [derivationCommutatorApplyEq_2, aevalEq_355, hinAux, Finset.sum_eq_zero fun x _ => by rw [hradAux, mul_zero],
      mul_zero]
  rw [Finset.sum_eq_zero fun a _ => h1 a, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivationCommutatorApplyEq_2, aevalEq_355, hinAux, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun a _ => by rw [hAevalEq_90, mul_zero], zero_add, Finset.mul_sum]
  rfl
/-- 证明条件 ComputableFactorialCond x V U G'。 -/ theorem germAux_3 {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (h : ComputableFactorialCond x V U G) (hle : G' ≤ G) :
    ComputableFactorialCond x V U G' := by
  obtain ⟨o, h1, h2, h3⟩ := h
  exact ⟨o, h1, hle.trans h2, h3⟩
/-- 证明 D (n * t) = n * D t。 -/ theorem mulEq_773 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (n : ℤ) (t : K) :
    D (n * t) = n * D t := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
/-- 证明所列各项积条件。 -/ theorem mulEq_727 {𝒢 : Germ ℚ} (n : ℤ) {y : 𝒢.K} (h : y ∈ 𝒢.z.A) :
    (n : 𝒢.K) * y ∈ 𝒢.z.A ∧ 𝒢.z.val ((n : 𝒢.K) * y) = n * 𝒢.z.val y := by
  have := mulEq_741 (𝒢 := 𝒢) (n : ℚ) h
  push_cast at this
  exact this
end LiftBoundCondCond_2
end Arithmetic.V.SharpForm
end
end

/- P.M89604 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.MatrixCondCond_5
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc
open Fintype (card)
/-- 证明条件 𝒢.MidMask a X L 0。 -/ private theorem sizeDim_5 {F : Type} [Field F] {𝒢 : Germ F} {a X L : ℕ} (h : 𝒢.MidMask a X L 2) : 𝒢.MidMask a X L 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun H hH hS => h4 H hH ?_⟩
  obtain ⟨hd, hn⟩ := hS
  have htLeRk : size (L + dimA a 0) ≤ size (L + dimA a 2) :=
    SizedCommutatorApplyTheory.sizeBound_2 (Nat.add_le_add_left (SizedCommutatorApplyTheory.dimBound_2 a (by norm_num)) L)
  exact ⟨hd.trans htLeRk, hn.trans (Nat.pow_le_pow_right (by omega) htLeRk)⟩
open MvPolynomial in
/-- 证明给定的系数界。 -/ private theorem supportCoeffBound_3 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    submoduleMatrix.NumberFieldSide.supportCoeff (P + Q) ≤ submoduleMatrix.NumberFieldSide.supportCoeff P + submoduleMatrix.NumberFieldSide.supportCoeff Q := by
  classical
  have key : ∀ (R : MvPolynomial σ ℤ) (S : Finset (σ →₀ ℕ)), R.support ⊆ S →
      submoduleMatrix.NumberFieldSide.supportCoeff R = ∑ m ∈ S, (R.coeff m).natAbs := fun R S hS =>
    Finset.sum_subset hS fun m _ hm => by rw [mem_support_iff, not_not] at hm; rw [hm, Int.natAbs_zero]
  rw [key _ _ (support_add (p := P) (q := Q)), key P _ Finset.subset_union_left,
    key Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)
open MvPolynomial in
/-- 证明多项式的次数及系数界。 -/ private theorem submodMatrixSize {κ : Type} [Fintype κ] {X L : ℕ} (hX : 2 ≤ X) (hL : 1 ≤ L) (hκ : card κ ≤ 2 ^ L) :
    submoduleMatrix.NumberFieldSide.MatDer X (size L) (∑ i : κ, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) * MvPolynomial.X (Sum.inr (Sum.inr i)) :
      MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) := by
  classical
  have h4 : 4 ≤ size L := SizedCommutatorApplyTheory.sizeBound_2 hL
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
    simp only [totalDegree_X]
    omega
  · have htermA : ∀ i : κ, submoduleMatrix.NumberFieldSide.supportCoeff (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) * MvPolynomial.X (Sum.inr (Sum.inr i)) :
        MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) ≤ 1 := by
      intro i
      simp only [MvPolynomial.X, monomial_mul_monomial, mul_one]
      unfold submoduleMatrix.NumberFieldSide.supportCoeff
      rw [support_monomial]
      split_ifs <;> simp [coeff_monomial]
    have hsum : ∀ s : Finset κ, submoduleMatrix.NumberFieldSide.supportCoeff (∑ i ∈ s, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) *
        MvPolynomial.X (Sum.inr (Sum.inr i)) : MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) ≤ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [submoduleMatrix.NumberFieldSide.supportCoeff]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
        exact (supportCoeffBound_3 _ _).trans (by have := htermA j; omega)
    have hBaseChangeEq_2 : L ≤ size L := by
      unfold size
      exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le)
    calc submoduleMatrix.NumberFieldSide.supportCoeff _ ≤ (Finset.univ : Finset κ).card := hsum _
      _ = card κ := Finset.card_univ
      _ ≤ 2 ^ L := hκ
      _ ≤ X ^ L := Nat.pow_le_pow_left hX L
      _ ≤ X ^ size L := Nat.pow_le_pow_right (by omega) hBaseChangeEq_2
/-- 证明函数属于指定子环且规模受控。 -/ theorem dimAeval (injectiveAlgebraMap_25 : CharZeroGermCond) {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} {a X L : ℕ} {κ : Type}
    [Fintype κ] (t g : κ → 𝒢.K) (d : Derivation ℚ 𝒢.K 𝒢.K) (hR : 𝒢.MidMask a X L 2) (hκ : 3 * card κ ≤ 2 ^ a)
    (ht : ∀ i, 𝒢.CoeffEvalH X L (t i)) (hg : ∀ i, 𝒢.CoeffEvalH X L (g i)) (hd : ∀ i, 𝒢.CoeffEvalH X L (d (𝒢.T i))) :
    𝒢.CoeffEvalH X (L + dimA a 3) (aevalAux_2 t g d) := by
  classical
  obtain ⟨hsa, hALeL, hX, -⟩ := id hR
  have hframesAux := injectiveAlgebraMap_25 F 𝒢 a X L
  have hc1 : 1 ≤ dimA a 2 := SizedCommutatorApplyTheory.oneLeLog_3 a 2
  set L₁ := L + dimA a 2 with hL₁
  let y : κ ⊕ κ ⊕ κ → 𝒢.K := Sum.elim g (Sum.elim (fun i => d (t i)) fun i => (t i)⁻¹)
  have hy : ∀ l, 𝒢.CoeffEvalH X L₁ (y l) := by
    rintro (i | i | i)
    · exact SizedCommutatorApplyTheory.sizedAux_2 (by omega) le_rfl (by omega) (hg i)
    · exact hframesAux.2.2.2.2.2.1 (t i) d hR (ht i) hd
    ·
      exact SizedCommutatorApplyTheory.sizedAux_2 (by omega) le_rfl (by omega) (hframesAux.2.2.2.2.1 (t i) (sizeDim_5 hR) (ht i)).2
  have hcard : card (κ ⊕ κ ⊕ κ) ≤ 2 ^ a := by simp only [Fintype.card_sum]; omega
  have h2aImpl : card κ ≤ 2 ^ L₁ := (by omega : card κ ≤ 2 ^ a).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hP := (injectiveAlgebraMap_25 F 𝒢 a X L₁).2.2.2.1 (κ ⊕ κ ⊕ κ) y _ hsa (by omega) hX hcard hy
    (submodMatrixSize hX (by omega) h2aImpl)
  have heq : MvPolynomial.aeval y (∑ i : κ, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) *
      MvPolynomial.X (Sum.inr (Sum.inr i)) : MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) = aevalAux_2 t g d := by
    simp [aevalAux_2, y, div_eq_mul_inv, mul_assoc]
  rw [heq] at hP
  have hLogNonneg_2 : dimA a 2 + dimA a 1 ≤ dimA a 3 := SizedCommutatorApplyTheory.dimBound_12 a 2 1
  exact SizedCommutatorApplyTheory.sizedAux_2 (by omega) le_rfl (by omega) hP
/-- 给出 M.submatrix σ id 的等价表达式。 -/ theorem submatrixEqMatrix_2 {m m' n : Type} [Fintype m] [DecidableEq m] (M : Matrix m n ℚ) (σ : m' → m) :
    M.submatrix σ id = (Matrix.of fun y i => if i = σ y then (1 : ℚ) else 0) * M := by
  ext y l
  simp [Matrix.mul_apply]
/-- 证明条件 ComputableFactorialCond。 -/ theorem submatrixAux_7 (logMax_19 : MatrixCond_19) {ι ι' κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] (e : ι' ≃ ι)
    {x : ι → ℚ} {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G : ℝ} (h : ComputableFactorialCond x V U G) :
    ComputableFactorialCond (x ∘ e) (V.submatrix id e) (U.submatrix id e) G := by
  classical
  have hx : (x ∘ e) ∘ e.symm = x := by funext l; simp
  refine logMax_19.1 ι ι' κ κ β β (x ∘ e) e.symm V U (V.submatrix id e) (U.submatrix id e) 1 0 1 (Equiv.refl β) G G
    le_rfl ?_ ?_ (by simp) (by rw [hx]; exact h)
  · ext k l; simp
  · ext k l; simp
/-- 证明条件 LinearIndependentRowCond。 -/ theorem hcardCardCongr {𝒢 : Germ ℚ} {a X L : ℕ} {J : ℝ} {ι ι' β : Type} [Fintype ι] [Fintype ι'] [Fintype β]
    [DecidableEq β] {r : ℕ} {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K}
    (e : ι' ≃ ι) (h : 𝒢.LinearIndependentRowCond a X L J f v u) : 𝒢.LinearIndependentRowCond a X L J (f ∘ e) v u := by
  obtain ⟨⟨⟨hcard, hreg⟩, hsum⟩, hind, hB, hinv⟩ := h
  refine ⟨⟨⟨(Fintype.card_congr e).le.trans hcard, fun l => hreg (e l)⟩, ?_⟩, ?_, hB, hinv⟩
  · rw [show (∑ l : ι', Height.logHeight₁ (𝒢.z.val ((f ∘ e) l))) = ∑ l : ι, Height.logHeight₁ (𝒢.z.val (f l)) from
      Equiv.sum_comp e fun l => Height.logHeight₁ (𝒢.z.val (f l))]
    exact hsum
  · have hkerAux : LinearMap.ker (LinearMap.funLeft ℚ ℚ e) = ⊥ :=
      LinearMap.ker_eq_bot.2 (LinearMap.funLeft_injective_of_surjective ℚ ℚ e e.surjective)
    exact hind.map' (LinearMap.funLeft ℚ ℚ e) hkerAux
end Arithmetic.V.SharpForm.MatrixCondCond_5
end
end

/- P.M54419 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc MatrixCondCond_5 SizedCommutatorApplyTheory
open Fintype (card)
/-- 证明条件 MatrixCondCond_5。 -/ theorem uniformPointsHlength : MatrixCondCond_5 := by
  intro hPL hAlgMap8 uniformPoints_4 logMax_19 encodeAux_10 hFH coeEvalRingHom injectiveAlgebraMap_25 hlength liminfAux depthAux_20 germAux_20 hDF schemeAux_24 hCB inclAux_2 hAddOrderOfEqN 𝒢 a a' k A X L r J G Λ ι β _ _ _ f v u hk hka hupAux hA hTypeAux_9 hDerivationEqBy hG hMvPolyEq_14 hΛ hCompAux_8
  obtain ⟨frobFiber, hGerm_5, hHfv_12, hInv⟩ := hDerivationEqBy
  obtain ⟨θ, hValuePos_26, hθ⟩ := hCompAux_8
  have hX : 2 ≤ X := hTypeAux_9.2.2.2.1
  have hHbasis : 𝒢.s ≤ a' := hTypeAux_9.1
  have hHbasis_2 : a' ≤ L := hTypeAux_9.2.1
  have hL0Aux : 0 < L := hTypeAux_9.2.2.1
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · exact absurd (funext fun i => i.elim0) hValuePos_26
    · exact h
  have hCardEqFintypeCardLeFinrank : 𝒢.s ≤ card ι := by simpa using hGerm_5.fintype_card_le_finrank
  have hAlgebraMapEqPowerSeries : card ι ≤ a := frobFiber.1.1
  have hrs : r + card β = 𝒢.s := by simpa using hHfv_12.2
  have hra : r ≤ a := by omega
  have hNormE := (powBoundAux_797 hra hka).trans hupAux
  obtain ⟨h4, h2aImpl, hbig⟩ : 4 ^ r ≤ a' ∧ 2 * a ≤ a' ∧
      (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) ≤ a' := by
    generalize 4 ^ r = P at hNormE ⊢
    generalize (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) = Q at hNormE ⊢
    omega
  have ha0 : 0 < a := by omega
  have hA1 : 1 ≤ A := (oneLeLog_3 a' 10).trans hA
  have hIntegrableGtMul_2 : dimA a' 10 ≤ A ^ (2 * r + 3) := hA.trans (Nat.le_self_pow (by omega) A)
  have hC1Nonneg : ∀ N, N ≤ dimA a' 10 → N ≤ A ^ (2 * r + 3) * L := fun N hN =>
    (hN.trans hIntegrableGtMul_2).trans (Nat.le_mul_of_pos_right _ hL0Aux)
  have hPowEq_851 : ∀ N, N ≤ dimA a' 10 → N * L ≤ A ^ (2 * r + 3) * L := fun N hN =>
    Nat.mul_le_mul_right _ (hN.trans hIntegrableGtMul_2)
  have hPowEqRpowNonneg_2 : 1 + dimA a' 9 ≤ dimA a' 10 := by simpa [dimEqOne] using dimBound_12 a' 0 9
  have hAlgebraMapLeT : ∀ N, N ≤ dimA a' 9 → L + N ≤ A ^ (2 * r + 3) * L := fun N hN =>
    calc L + N ≤ L + N * L := Nat.add_le_add_left (Nat.le_mul_of_pos_right N hL0Aux) L
      _ = (1 + N) * L := by ring
      _ ≤ A ^ (2 * r + 3) * L := Nat.mul_le_mul_right _ ((Nat.add_le_add_left hN 1).trans (hPowEqRpowNonneg_2.trans hIntegrableGtMul_2))
  have hsq : ∀ N, N ≤ a' → N ^ 2 ≤ dimA a' 10 := fun N hN =>
    have h1 : a' ≤ dimA a' 1 := aLeDim le_rfl
    calc N ^ 2 = N * N := sq N
      _ ≤ dimA a' 1 * dimA a' 1 := Nat.mul_le_mul (hN.trans h1) (hN.trans h1)
      _ = dimA a' 2 := (dimEq_6 a' 1 1).symm
      _ ≤ dimA a' 10 := dimBound_2 a' (by norm_num)
  have hJA : ∀ N, N ≤ dimA a' 10 → (N : ℝ) ≤ J := fun N hN => jBound hTypeAux_9 (hC1Nonneg N hN)
  have primeCond_24 := ((injectiveAlgebraMap_25 ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ hTypeAux_9).2
  have hx : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (frobFiber.1.2 l).2
  have hfR : ∀ l, 𝒢.CoeffEvalH X L (f l) := fun l => (frobFiber.1.2 l).1
  have hDimBoundEq_5 : 𝒢.MidMask a' X L 4 := (primeCond_24 a' L 0 hHbasis hHbasis_2 hL0Aux).2.1 4 (hAlgebraMapLeT _ (dimBound_2 a' (by norm_num)))
  have hSubmodEq_111 : ∀ (germ17 : Germ ℚ) (d : Derivation ℚ germ17.K germ17.K), d ∈ Submodule.span germ17.K (Set.range germ17.D) :=
    fun germ17 d => by
      rw [(injectiveAlgebraMap_25 ℚ germ17 0 0 0).2.2.1 d]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hLinearIndependentEq_16 : LinearIndependent ℚ (𝒢.mvPIffEval (Sum.elim v u) f).row :=
    linearIndependentGtRow injectiveAlgebraMap_25 hlength hDimBoundEq_5 (by simpa using hHbasis) hHfv_12.1 (lawsAux injectiveAlgebraMap_25 𝒢 hX) hfR
      (fun _ => hSubmodEq_111 𝒢 _) hGerm_5
  have hLinearIndependentEqBy_5 : LinearIndependent ℚ (𝒢.mvPIffEval v f).row := by
    rw [elimEqMatrix_3] at hLinearIndependentEq_16
    exact hLinearIndependentEq_16.comp Sum.inl Sum.inl_injective
  have hng : ¬ ComputableFactorialCond (𝒢.z.val ∘ f) (matrixEmpty ι) (𝒢.mvPIffEval v f) (2 * J) :=
    notCardDim germAux_20 encodeAux_10 logMax_19 injectiveAlgebraMap_25 hlength ha0
      ((primeCond_24 a L _ (hCardEqFintypeCardLeFinrank.trans hAlgebraMapEqPowerSeries) (by omega) hL0Aux).1
        (hPowEq_851 _ ((dimBound_10 9 (by omega)).trans (dimBound_2 a' (by norm_num)))))
      ⟨frobFiber, hGerm_5, hHfv_12, hInv⟩ hG hMvPolyEq_14
  have hRkE := logHeightLeAdd hFH _ _ θ hx frobFiber.2 (hJA _ (hsq r (by omega))) hΛ hθ hng
  obtain ⟨I₀, hI₀, -⟩ := matrixDistinct_6 hPL hAlgMap8 uniformPoints_4 _ _ θ _ hx hLinearIndependentEqBy_5 hθ none
  set M₀ := matrixAux_80 (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) I₀ with hOneBound_23
  set γ₀ := M₀⁻¹ *ᵥ θ with linkA2
  have hHfv_3 : M₀ *ᵥ γ₀ = θ := by
    rw [linkA2, mulVec_mulVec, Matrix.mul_nonsing_inv M₀ (isUnit_iff_ne_zero.2 hI₀), one_mulVec]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (show γ₀ ≠ 0 from fun h => hValuePos_26 (by rw [← hHfv_3, h, mulVec_zero]))
  
  have hτ : card {i : Fin r // i ≠ i₀} ≤ r - 1 := by
    have := Fintype.card_subtype_lt (p := fun i : Fin r => i ≠ i₀) (x := i₀) (by simp)
    rw [Fintype.card_fin] at this
    omega
  have frameAux_14 : 0 < dimA a' 6 * L := Nat.mul_pos (dimPos a' 6) hL0Aux
  obtain ⟨𝒢', ε, c, X', L', hMulEqBy_13, hCardinalEq_2, -, hs', hc, hT, hFHr⟩ :=
    depthAux_20 𝒢 a' X (dimA a' 6 * L) (2 * A) J {i : Fin r // i ≠ i₀} (fun i => γ₀ i / γ₀ i₀) (by omega)
      (by have := dimBound_2 a' (show 3 ≤ 10 by norm_num); omega)
      ((primeCond_24 a' _ _ hHbasis (hHbasis_2.trans (Nat.le_mul_of_pos_left L (dimPos a' 6))) frameAux_14).1
        ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))).trans (dimLePow hr h4 hA)))
  have hX' : 2 ≤ X' := hFHr.2.2.2.1
  have hHfv_7 : 𝒢'.s ≤ a' := hFHr.1
  have hLatticeEq_2 : L ≤ L' := (Nat.le_mul_of_pos_left L (dimPos a' 6)).trans hCardinalEq_2
  have hDimEqLeMulOfPosRight : dimA a' 6 ≤ L' := (Nat.le_mul_of_pos_right _ hL0Aux).trans hCardinalEq_2
  have hHfv_10 : a' ≤ L' := hHbasis_2.trans hLatticeEq_2
  have hHLNonneg : 0 < L' := hL0Aux.trans_le hLatticeEq_2
  have hHfv := ((injectiveAlgebraMap_25 ℚ 𝒢' a' X' L').2.2.2.2.2.2 _ _ hFHr).2
  have hDimEq_18 : L' + dimA a' 6 ≤ 2 * A * L' :=
    calc L' + dimA a' 6 ≤ L' + L' := Nat.add_le_add_left hDimEqLeMulOfPosRight _
      _ = 2 * 1 * L' := by ring
      _ ≤ 2 * A * L' := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hA1)
  have hDim_12 : ∀ L₁ k₁, L₁ + dimA a' k₁ ≤ L' + dimA a' 6 → L' ≤ L₁ → 𝒢'.MidMask a' X' L₁ k₁ := fun L₁ k₁ h h' =>
    (hHfv a' L₁ 0 hHfv_7 (hHfv_10.trans h') (hHLNonneg.trans_le h')).2.1 k₁ (h.trans hDimEq_18)
  have hc3 : ∀ j, j ≤ 5 → L' + dimA a' j + dimA a' 1 ≤ L' + dimA a' 6 := fun j hj => by
    have h1 := dimBound_12 a' j 1
    have h2 : dimA a' (max j 1 + 1) ≤ dimA a' 6 := dimBound_2 a' (by omega)
    omega
  have hDimEqHj : ∀ j j', j ≤ 4 → j' ≤ 4 → L' + dimA a' j + dimA a' j' ≤ L' + dimA a' 5 := fun j j' hj hj' => by
    have h1 := dimBound_12 a' j j'
    have h2 : dimA a' (max j j' + 1) ≤ dimA a' 5 := dimBound_2 a' (by omega)
    omega
  have hDimEq_12 : ∀ j, j ≤ 5 → L' + dimA a' 5 + dimA a' j ≤ L' + dimA a' 6 := fun j hj => by
    have h1 := dimBound_12 a' 5 j
    have h2 : dimA a' (max 5 j + 1) ≤ dimA a' 6 := dimBound_2 a' (by omega)
    omega
  have hDetDistinct : ∀ germ17 : Germ ℚ, germ17.z.val 0 = 0 := fun germ17 => by
    simp only [Arithmetic.V.PtA.val, germ17.z.A.zero_mem, ↓reduceDIte]
    exact map_zero germ17.z.φ
  have hValBound : ∀ germ17 : Germ ℚ, germ17.z.val 1 = 1 := fun germ17 => by
    simp only [Arithmetic.V.PtA.val, germ17.z.A.one_mem, ↓reduceDIte]
    exact map_one germ17.z.φ
  obtain ⟨n₁, v', u', hB', hlift, hHBHlift⟩ :=
    schemeAux_24 𝒢 𝒢' ε X' L' (Fin r) β v u hX' ⟨sizedAux_5 (by omega) hMulEqBy_13 hLatticeEq_2 hHfv_12.1, hHfv_12.2⟩
  have hInlEqHlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y) := fun y i => (hlift y).1 i
  have hnew : ∀ y i, v' (.inr i) (ε.j y) = 0 := fun y i => (hlift y).2.1 i
  have hDimBoundEq_4 : 𝒢.MidMask a' X L 2 := (primeCond_24 a' L 0 hHbasis hHbasis_2 hL0Aux).2.1 2 (hAlgebraMapLeT _ (dimBound_2 a' (by norm_num)))
  have hFAux_2 : 𝒢.LeadInlCarrier X L v := arithmeticAux_89 hHfv_12.1 Sum.inl Sum.inl_injective
  have hfU : 𝒢.NormalizedUnitProximity a' X L f := lenAux_2 (by omega) (by omega) le_rfl le_rfl frobFiber.1
  have hHfv_5 : ∀ i l, v i (f l) ∈ 𝒢.z.A := fun i l =>
    ((injectiveAlgebraMap_25 ℚ 𝒢 a' X L).2.2.2.2.2.1 (f l) (v i) hDimBoundEq_4 (hfR l) (fun m => hFAux_2.2 i m)).1
  have hInjEqEq : ∀ l, 𝒢'.CoeffEvalH X' L' (ε.j (f l)) := fun l =>
    liminfAux.1 ℚ ℚ 𝒢 𝒢' ε X' L' _ (sizedAux_2 (by omega) hMulEqBy_13 hLatticeEq_2 (hfR l))
  have hfv' : ∀ l, 𝒢'.z.val (ε.j (f l)) = 𝒢.z.val (f l) := fun l => (arithmeticMem_4 ε (hfR l).1).2
  have hHfvEq : 𝒢'.NormalizedUnitProximity a' X' L' (ε.j ∘ f) := ⟨by omega, fun l => ⟨hInjEqEq l, by simp [hfv', hx]⟩⟩
  have hfne : ∀ l, ε.j (f l) ≠ 0 := fun l h0 => (hHfvEq.2 l).2 (by simp [h0, hDetDistinct])
  set g₀ : Fin r → 𝒢'.K := fun i => if h : i = i₀ then 1 else c ⟨i, h⟩ with hg₀
  have hHfv_2 : ∀ i, 𝒢'.CoeffEvalH X' L' (g₀ i) := fun i => by
    by_cases h : i = i₀
    · simpa [hg₀, h] using matrixEqOne_12 (𝒢 := 𝒢') (L := L') hX'
    · simpa [hg₀, h] using (hc ⟨i, h⟩).1
  have hHfv_4 : 𝒢'.z.val ∘ g₀ = (γ₀ i₀)⁻¹ • γ₀ := funext fun i => by
    by_cases h : i = i₀
    · subst h
      simp [hg₀, inv_mul_cancel₀ hi₀, hValBound]
    · simp [hg₀, h, (hc ⟨i, h⟩).2, div_eq_inv_mul]
  have hHBEq_2 : 𝒢'.LeadInlCarrier X' L' v' := arithmeticAux_89 hB'.1 Sum.inl Sum.inl_injective
  
  obtain ⟨normLeC, cbA, b, hbF, hbspanImpl, htargetAux_3⟩ := hCB 𝒢' a' X' L' (Fin r) (Fin r ⊕ Fin n₁) (ε.j ∘ f ∘ I₀) g₀ v'
    (hDim_12 L' 4 (by have := dimBound_2 a' (show 4 ≤ 6 by norm_num); omega) le_rfl)
    ⟨by simp; omega, fun i => hHfvEq.2 (I₀ i)⟩ hHfv_2 hHBEq_2 (hHBHlift hInv) ⟨i₀, by simp [hg₀]⟩
    (fun y => existsSubmodSpan_4 ε f I₀ v v' injectiveAlgebraMap_25 hDimBoundEq_4 hFAux_2 hfU hInlEqHlift hI₀ y)
    (fun d hd h => dEqZero_14 ε f I₀ v v' injectiveAlgebraMap_25 hDimBoundEq_4 hFAux_2 hfU hInlEqHlift hnew hI₀ c hT d hd
      (fun i => by
        have := (h i).1
        rw [div_eq_zero_iff] at this
        exact this.resolve_right (hfne (I₀ i)))
      (fun i => by simpa [hg₀, i.2] using (h i.1).2))
  set R := 2 * r * a * k with hSmEqMaxSm
  have hR0Aux : 0 < R := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos two_pos hr) ha0) hk
  set Y := a + r * (a * (2 * R + 1)) ^ r with hY
  have hLeadingCoeffEqHcoef : a * (2 * R + 1) ≤ Y :=
    ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_add_left _ _)
  have hLeMulOfPosLeftEq_5 : Y ≤ a' := (Nat.le_mul_of_pos_left Y (by omega)).trans hbig
  have hLeSuccOfLeEq : R ≤ a' := ((Nat.le_succ_of_le (Nat.le_mul_of_pos_left R two_pos)).trans (Nat.le_mul_of_pos_left _ ha0)).trans (hLeadingCoeffEqHcoef.trans hLeMulOfPosLeftEq_5)
  have hLogEqMulLeMulOfNonnegLeft_2 : 3 * card (Fin r) ≤ 2 ^ a' := by
    rw [Fintype.card_fin]
    have : 3 * r ≤ (2 * a + 5) * Y :=
      calc 3 * r ≤ 5 * a := by omega
        _ ≤ (2 * a + 5) * a := Nat.mul_le_mul_right a (by omega)
        _ ≤ (2 * a + 5) * Y := Nat.mul_le_mul_left _ (Nat.le_add_right a _)
    exact (this.trans hbig).trans (Nat.lt_two_pow_self).le
  set g : Fin r → 𝒢'.K := fun i => aevalAux_2 (ε.j ∘ f ∘ I₀) g₀ (v' (.inl i)) with hg
  have hgA := fun i => aevalEqMatrix_4 ε f I₀ v v' injectiveAlgebraMap_25 hDimBoundEq_4 hFAux_2 hfU hInlEqHlift g₀ (fun i => (hHfv_2 i).1) i
  have hgvImpl : 𝒢'.z.val ∘ g = (γ₀ i₀)⁻¹ • θ := funext fun i => by
    rw [Function.comp_apply, (hgA i).2, hHfv_4, mulVec_smul, ← hOneBound_23, hHfv_3]
  have hXEqDivMulCancel : 𝒢'.z.val ∘ (ε.j ∘ f) = 𝒢.z.val ∘ f := funext fun l => hfv' l
  have hVeqImpl : 𝒢'.mvPIffEval (v' ∘ Sum.inl) (ε.j ∘ f) = 𝒢.mvPIffEval v f := by
    ext i l
    simp only [Germ.mvPIffEval, Matrix.of_apply, Function.comp_apply, hInlEqHlift]
    exact (arithmeticMem_4 ε (hHfv_5 i l)).2
  obtain ⟨n, f', hDim_20, hDim_22, hγ⟩ := hAddOrderOfEqN 𝒢' a' X' (L' + dimA a' 3) R ((2 * a + 4) * J) ι (Fin r) (ε.j ∘ f)
    (v' ∘ Sum.inl) g (hDim_12 _ 4 (by have := hDimEqHj 3 4 (by norm_num) (by norm_num); have := dimBound_2 a' (show 5 ≤ 6 by norm_num); omega) (by omega))
    hLeSuccOfLeEq (lenAux_2 (by omega) le_rfl le_rfl (by omega) hHfvEq)
    (sizedAux_5 (by omega) le_rfl (by omega) (arithmeticAux_89 hHBEq_2 Sum.inl Sum.inl_injective))
    (fun i => dimAeval injectiveAlgebraMap_25 _ _ _ (hDim_12 L' 2 (by have := dimBound_2 a' (show 2 ≤ 6 by norm_num); omega) le_rfl)
      hLogEqMulLeMulOfNonnegLeft_2 (fun i => hInjEqEq _) hHfv_2 (fun m => hHBEq_2.2 _ m))
    (fun I hI => by
      rw [hXEqDivMulCancel, hVeqImpl] at hI ⊢
      rw [hgvImpl, mulVec_smul, logHeight_smul_eq_logHeight _ (inv_ne_zero hi₀)]
      exact hRkE I hI)
  
  have frameAux_10 : L' + dimA a' 3 + dimA a' 4 ≤ L' + dimA a' 5 := hDimEqHj 3 4 (by norm_num) (by norm_num)
  have hcc : ∀ j j', j ≤ 4 → j' ≤ 4 → L' + dimA a' j + dimA a' j' ≤ L' + dimA a' 6 := fun j j' hj hj' => by
    have := hDimEqHj j j' hj hj'
    have := dimBound_2 a' (show 5 ≤ 6 by norm_num)
    omega
  set L₂ := L' + dimA a' 5 with hL₂
  have hLeAddRightEq_4 : L' ≤ L₂ := Nat.le_add_right _ _
  set F : ι ⊕ Fin n → 𝒢'.K := Sum.elim (ε.j ∘ f) f' with hF
  have hγ' : ∀ I, (matrixAux_80 (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) I).det ≠ 0 → ∃ γ : Fin r → 𝒢'.K,
      (∀ i, 𝒢'.CoeffEvalH X' L₂ (γ i)) ∧
      𝒢'.z.val ∘ γ = (γ₀ i₀)⁻¹ • ((matrixAux_80 (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) I)⁻¹ *ᵥ θ) ∧
      (∀ i, aevalAux_2 (ε.j ∘ f ∘ I) γ (v' (.inl i)) = g i) ∧ RangeCond_8 R F γ := fun I hI => by
    obtain ⟨γ, hCard18, hDetEqNorm, hPowEqAdd, hγt⟩ := hγ I (by rwa [hXEqDivMulCancel, hVeqImpl])
    refine ⟨γ, fun i => sizedAux_2 (by omega) le_rfl frameAux_10 (hCard18 i), ?_, hPowEqAdd, ?_⟩
    · rw [hDetEqNorm, hXEqDivMulCancel, hVeqImpl, hgvImpl, mulVec_smul]
    · intro l e he
      rcases hγt l e he with h | ⟨m, hm⟩
      · exact Or.inl h
      · exact Or.inr ⟨.inr m, hm⟩
  have hcF : ∀ i, c i ∈ Set.range F ∨ c i + 1 ∈ Set.range F := by
    obtain ⟨γ, -, -, hPowEqAdd, hγt⟩ := hγ' I₀ hI₀
    have hCardLeG_3 : γ = g₀ := gEq_26 ε f I₀ v v' injectiveAlgebraMap_25 hDimBoundEq_4 hFAux_2 hfU hInlEqHlift hI₀ γ g₀ hPowEqAdd
    rw [hCardLeG_3] at hγt
    intro i
    simpa [hg₀, i.2] using rangeMembership_18 hR0Aux F g₀ i₀ (by simp [hg₀]) hγt i.1 i.2
  obtain ⟨S, hSo, hVal2⟩ := coeEvalRingHom ι (𝒢.z.val ∘ f) R
  have hHfv_6 : 𝒢'.MidMask a' X' L₂ 4 := hDim_12 L₂ 4 (hDimEq_12 4 (by norm_num)) hLeAddRightEq_4
  have hn : n ≤ r * (a * (2 * R + 1)) ^ r := by
    have := hDim_20.1
    simp only [Fintype.card_fin] at this
    exact this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hAlgebraMapEqPowerSeries) _))
  have hSubMemIdeal : ∀ l, 𝒢'.CoeffEvalH X' L₂ (F l) ∧ 𝒢'.z.val (F l) ≠ 0 := by
    rintro (l | l)
    · exact ⟨sizedAux_2 (by omega) le_rfl hLeAddRightEq_4 (hInjEqEq l), (hHfvEq.2 l).2⟩
    · exact ⟨sizedAux_2 (by omega) le_rfl frameAux_10 (hDim_20.2 l).1, (hDim_20.2 l).2⟩
  have hFUImpl : 𝒢'.NormalizedUnitProximity a' X' L₂ F := ⟨by simp; omega, hSubMemIdeal⟩
  have hHfv_11 : 𝒢'.LeadInlCarrier X' L₂ b :=
    sizedAux_5 (by omega) le_rfl (by have := dimBound_2 a' (show 4 ≤ 5 by norm_num); omega) hbF
  have hDimEqSized : 𝒢'.LeadInlCarrier X' (L' + dimA a' 4) v' := sizedAux_5 (by omega) le_rfl (Nat.le_add_right _ _) hHBEq_2
  have hSubmodEq_41 : ∀ y, b y ∈ Submodule.span 𝒢'.K (Set.range v') := fun y => by
    rw [← hbspanImpl]
    exact Submodule.subset_span ⟨y, rfl⟩
  obtain ⟨N, real33, hMulEqEqSqrt⟩ := mvPolyNeRange hlength (hDim_12 _ 2 (hcc 4 2 (by norm_num) (by norm_num)) (Nat.le_add_right _ _))
    hDimEqSized hbF.2 hSubmodEq_41
  have hCardEqBy_118 : card ((Fin r ⊕ Fin n₁) ⊕ β) ≤ a' := by
    rw [Fintype.card_sum, hB'.2]
    exact hHfv_7
  have hElimEqSized : 𝒢'.LeadInlCarrier X' L₂ (Sum.elim v' u') := sizedAux_5 (by omega) le_rfl hLeAddRightEq_4 hB'.1
  have hLinearIndependentEq_17 : LinearIndependent ℚ (𝒢'.mvPIffEval (Sum.elim v' u') F).row :=
    linearIndependentElim_2 injectiveAlgebraMap_25 hlength ε f F Sum.inl (fun l => rfl) v u v' u' hlift c hT hcF hDimBoundEq_4 hHfv_6
      (by omega) hfR hHfv_12 ⟨hElimEqSized, hB'.2⟩ (fun i => sizedAux_2 (by omega) le_rfl hLeAddRightEq_4 (hc i).1) hLinearIndependentEq_16
  have hspan' := dMemSubmod_2 injectiveAlgebraMap_25 (⟨hElimEqSized, hB'.2⟩ : 𝒢'.Eval2 X' L₂ v' u')
  have hLinearIndependentEq_23 : LinearIndependent ℚ (𝒢'.mvPIffEval b F).row :=
    linearIndependentGtRow injectiveAlgebraMap_25 hlength hHfv_6 hCardEqBy_118 hHfv_11 hElimEqSized (fun l => (hSubMemIdeal l).1) (fun i => hspan' _) hLinearIndependentEq_17
  
  have hHfv_9 : 𝒢'.MidMask a' X' L₂ 2 := hDim_12 L₂ 2 (hDimEq_12 2 (by norm_num)) hLeAddRightEq_4
  have germAux_15 : ∀ m l, v' m (F l) ∈ 𝒢'.z.A := fun m l =>
    ((injectiveAlgebraMap_25 ℚ 𝒢' a' X' L₂).2.2.2.2.2.1 (F l) (v' m) hHfv_9 (hSubMemIdeal l).1 (fun i => hElimEqSized.2 (.inl m) i)).1
  have hvl : ∀ i l, 𝒢'.z.val (ε.j (v i (f l))) = 𝒢.z.val (v i (f l)) := fun i l => (arithmeticMem_4 ε (hHfv_5 i l)).2
  have huF : 𝒢.LeadInlCarrier X L u := arithmeticAux_89 hHfv_12.1 Sum.inr Sum.inr_injective
  have hul : ∀ i l, 𝒢'.z.val (ε.j (u i (f l))) = 𝒢.z.val (u i (f l)) := fun i l =>
    (arithmeticMem_4 ε ((injectiveAlgebraMap_25 ℚ 𝒢 a' X L).2.2.2.2.2.1 (f l) (u i) hDimBoundEq_4 (hfR l) (fun m => huF.2 i m)).1).2
  set P : Matrix (Fin r ⊕ Fin n₁) (Fin r) ℚ := Matrix.of fun m a => if m = Sum.inl a then 1 else 0 with hPdef
  have hP : (𝒢'.mvPIffEval v' F).submatrix id Sum.inl = P * 𝒢.mvPIffEval v f := by
    ext (m | m) l
    · simp [hPdef, Matrix.mul_apply, Germ.mvPIffEval, hF, hInlEqHlift, hvl]
    · simp [hPdef, Matrix.mul_apply, Germ.mvPIffEval, hF, hnew, hDetDistinct]
  have hAsIdealIff : (𝒢'.mvPIffEval u' F).submatrix id Sum.inl =
      (0 : Matrix β (Fin r) ℚ) * 𝒢.mvPIffEval v f + (1 : Matrix β β ℚ) * (𝒢.mvPIffEval u f).submatrix (Equiv.refl β) id := by
    ext m l
    simp [Germ.mvPIffEval, hF, (hlift _).2.2, hul]
  have hω : ∀ m, aevalAux_2 (ε.j ∘ f ∘ I₀) g₀ (v' m) ∈ 𝒢'.z.A ∧
      γ₀ i₀ * 𝒢'.z.val (aevalAux_2 (ε.j ∘ f ∘ I₀) g₀ (v' m)) = (P *ᵥ θ) m := by
    rintro (m | m)
    · refine ⟨(hgA m).1, ?_⟩
      have hgm : 𝒢'.z.val (aevalAux_2 (ε.j ∘ f ∘ I₀) g₀ (v' (.inl m))) = (γ₀ i₀)⁻¹ * θ m := congrFun hgvImpl m
      rw [hgm, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
      simp [hPdef, mulVec, dotProduct]
    · have h0 : aevalAux_2 (ε.j ∘ f ∘ I₀) g₀ (v' (.inr m)) = 0 := by simp [aevalAux_2, hnew]
      rw [h0, hDetDistinct]
      exact ⟨𝒢'.z.A.zero_mem, by simp [hPdef, mulVec, dotProduct]⟩
  have hMulGtEq_2 := mulGt_35 F Sum.inl (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) θ (Real.exp (-Λ)) hθ (fun l => (hfv' l).symm)
    v' P hP germAux_15 (ε.j ∘ f ∘ I₀) g₀ (γ₀ i₀) hω b N (fun y m => (real33 y m).1) hMulEqEqSqrt
  have hper : ∀ w, ∃ (I : Fin r → ι ⊕ Fin n) (γ : Fin r → 𝒢'.K),
      (∀ y, aevalAux_2 (F ∘ I) γ (b y) = aevalAux_2 (ε.j ∘ f ∘ I₀) g₀ (b y)) ∧ RangeCond_8 R F γ ∧
      ∀ i, 𝒢'.CoeffEvalH X' L₂ (γ i) ∧ (elimPadicNorm w (γ₀ i₀ * 𝒢'.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
        ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢'.z.val (F (I i)))| ≤ R := fun w => by
    obtain ⟨I, hI, hIEqIdeal⟩ := matrixDistinct_6 hPL hAlgMap8 uniformPoints_4 _ _ θ _ hx hLinearIndependentEqBy_5 hθ w
    obtain ⟨γ, hCard18, hDetEqNorm, hPowEqAdd, hγt⟩ := hγ' I hI
    refine ⟨Sum.inl ∘ I, γ, fun y => aevalEq_146 _ _ _ _ v' (fun m => ?_) (hSubmodEq_41 y), hγt,
      fun i => ⟨hCard18 i, ?_, fun q hq => ?_⟩⟩
    · rcases m with m | m
      · exact hPowEqAdd m
      · simp [aevalAux_2, hnew, hF]
    · have hIsLtEq : 𝒢'.z.val (γ i) = (γ₀ i₀)⁻¹ * ((matrixAux_80 (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) I)⁻¹ *ᵥ θ) i :=
        congrFun hDetEqNorm i
      rw [hIsLtEq, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
      exact hIEqIdeal i
    · simpa [hF, hfv'] using hSo q hq (I i)
  have hHfv_8 := inclAux_2 𝒢' a' X' L₂ R normLeC cbA (ι ⊕ Fin n) (Fin r) F (ε.j ∘ f ∘ I₀) g₀ b (γ₀ i₀) Λ S hHfv_6 hFUImpl
    ⟨by simp; omega, fun i => ⟨sizedAux_2 (by omega) le_rfl hLeAddRightEq_4 (hInjEqEq _), (hHfvEq.2 _).2⟩⟩
    (fun i => sizedAux_2 (by omega) le_rfl hLeAddRightEq_4 (hHfv_2 i)) hHfv_11 hLinearIndependentEq_23 htargetAux_3 hi₀ hR0Aux hMulGtEq_2 hper
  
  have hxF : (𝒢'.z.val ∘ F) ∘ Sum.inl = 𝒢.z.val ∘ f := funext fun l => hfv' l
  have hG1Aux : ComputableFactorialCond (𝒢'.z.val ∘ F) (𝒢'.mvPIffEval v' F) (𝒢'.mvPIffEval u' F) G :=
    logMax_19.1 ι (ι ⊕ Fin n) (Fin r) (Fin r ⊕ Fin n₁) β β (𝒢'.z.val ∘ F) Sum.inl (𝒢.mvPIffEval v f) (𝒢.mvPIffEval u f)
      (𝒢'.mvPIffEval v' F) (𝒢'.mvPIffEval u' F) P 0 1 (Equiv.refl β) G G le_rfl hP hAsIdealIff (by simp) (by rw [hxF]; exact hMvPolyEq_14)
  have hMulEqEq_10 := mulEq_466 𝒢' b v' N F hMulEqEqSqrt (fun y m => (real33 y m).1) germAux_15
  have hG2Aux : ComputableFactorialCond (𝒢'.z.val ∘ F) (𝒢'.mvPIffEval b F) (𝒢'.mvPIffEval u' F) G :=
    logMax_19.1 _ _ _ _ β β (𝒢'.z.val ∘ F) id (𝒢'.mvPIffEval v' F) (𝒢'.mvPIffEval u' F) (𝒢'.mvPIffEval b F) (𝒢'.mvPIffEval u' F)
      (N.map 𝒢'.z.val) 0 1 (Equiv.refl β) G G le_rfl (by simpa using hMulEqEq_10) (by simp) (by simp) hG1Aux
  have hσ : Matrix.fromRows (𝒢'.mvPIffEval (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.mvPIffEval (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F) =
      (𝒢'.mvPIffEval b F).submatrix (Equiv.sumAssoc _ _ _).symm id := by
    ext (i | i | i) l <;> rfl
  have hG3 := logMax_19.1 _ _ _ _ β β (𝒢'.z.val ∘ F) id (𝒢'.mvPIffEval b F) (𝒢'.mvPIffEval u' F)
    (Matrix.fromRows (𝒢'.mvPIffEval (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.mvPIffEval (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)) (𝒢'.mvPIffEval u' F)
    (Matrix.of fun y m => if m = (Equiv.sumAssoc _ _ _).symm y then (1 : ℚ) else 0) 0 1
    (Equiv.refl β) G G le_rfl (by rw [Matrix.submatrix_id_id, hσ]; exact submatrixEqMatrix_2 _ _) (by simp) (by simp) hG2Aux
  have hΨ : LinearIndependent 𝒢'.K (Sum.elim b u') :=
    linearIndependentElim hbF.1 hbspanImpl hB'.1.1
  set Φ : (Fin normLeC ⊕ (Fin cbA ⊕ Unit)) ⊕ β → Derivation ℚ 𝒢'.K 𝒢'.K :=
    Sum.elim (Sum.elim (b ∘ Sum.inl ∘ Sum.inl) (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr))) u' with hΦ
  set e₁ := Equiv.sumCongr (Equiv.sumAssoc (Fin normLeC) (Fin cbA) Unit).symm (Equiv.refl β) with he₁
  have hMatrixEq_33 : Φ = Sum.elim b u' ∘ e₁ := by
    funext z
    rcases z with (i | i | i) | i <;> rfl
  have hAlgebraMapEq_53 : 𝒢'.LeadInlCarrier X' L₂ Φ := by
    refine ⟨hMatrixEq_33 ▸ hΨ.comp e₁ e₁.injective, ?_⟩
    rintro ((i | i | i) | i) m
    exacts [hHfv_11.2 _ m, hHfv_11.2 _ m, hHfv_11.2 _ m, hElimEqSized.2 (.inr i) m]
  have hMatrixEq_132 : 𝒢'.mvPIffEval Φ F = Matrix.fromRows (Matrix.fromRows (𝒢'.mvPIffEval (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.mvPIffEval (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)) (𝒢'.mvPIffEval u' F) := by
    ext ((i | i | i) | i) l <;> rfl
  have hLinearIndependentEq_13 : LinearIndependent ℚ (𝒢'.mvPIffEval Φ F).row :=
    linearIndependentGtRow injectiveAlgebraMap_25 hlength hHfv_6 hCardEqBy_118 hAlgebraMapEq_53 hElimEqSized (fun l => (hSubMemIdeal l).1) (fun i => hspan' _) hLinearIndependentEq_17
  rw [hMatrixEq_132] at hLinearIndependentEq_13
  have subgroupAux_13 := encodeAux_10 (ι ⊕ Fin n) (Fin normLeC) (Fin cbA ⊕ Unit) β (𝒢'.z.val ∘ F) _ _ (𝒢'.mvPIffEval u' F) G _
    (fun l => (hSubMemIdeal l).2) hLinearIndependentEq_13 hG3 hHfv_8
  set evalIdentity := (Fintype.equivFin ((Fin cbA ⊕ Unit) ⊕ β)).symm with get2
  set u'' : Fin (card ((Fin cbA ⊕ Unit) ⊕ β)) → Derivation ℚ 𝒢'.K 𝒢'.K :=
    fun i => Sum.elim (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) u' (evalIdentity i) with hu''
  have hUEqMatrix : 𝒢'.mvPIffEval u'' F = (Matrix.fromRows (𝒢'.mvPIffEval (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)
      (𝒢'.mvPIffEval u' F)).submatrix evalIdentity id := by
    ext i l
    simp only [Matrix.submatrix_apply, id, hu'', Germ.mvPIffEval, Matrix.of_apply]
    generalize evalIdentity i = z
    rcases z with (z | z) | z <;> rfl
  have hcards : card (Fin normLeC) + card (Fin cbA ⊕ Unit) + card β = 𝒢'.s := by
    have h1 := cardEq_122 hbF.1 hHBEq_2.1 hbspanImpl
    have h2 := hB'.2
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1 h2 ⊢
    omega
  have integerAux_15 : k * (9 * (a' + 1) ^ 2 + 4 * (card (Fin normLeC) + card (Fin cbA ⊕ Unit) + card β + 1) ^ 2) ≤ dimA a' 10 := by
    have h1 : card (Fin normLeC) + card (Fin cbA ⊕ Unit) + card β + 1 ≤ a' + 1 := by omega
    have h2 : k ≤ a' + 1 := by omega
    calc k * (9 * (a' + 1) ^ 2 + 4 * (card (Fin normLeC) + card (Fin cbA ⊕ Unit) + card β + 1) ^ 2)
        ≤ (a' + 1) * (9 * (a' + 1) ^ 2 + 4 * (a' + 1) ^ 2) :=
          Nat.mul_le_mul h2 (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)) _)
      _ = 13 * (a' + 1) ^ 3 := by ring
      _ ≤ 1000 ^ 3 * (a' + 1) ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
      _ = dimA a' 3 := by rw [dimA]; ring
      _ ≤ dimA a' 10 := dimBound_2 a' (by norm_num)
  have evalHom6 : ComputableFactorialCond (𝒢'.z.val ∘ F) (𝒢'.mvPIffEval (b ∘ Sum.inl ∘ Sum.inl) F) (𝒢'.mvPIffEval u'' F)
      (G + min Λ (r * Λ) - 2 * J / k) := by
    refine germAux_3 (logMax_19.1 _ _ _ _ _ _ (𝒢'.z.val ∘ F) id _ _ (𝒢'.mvPIffEval (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.mvPIffEval u'' F) 1 0 1 evalIdentity _ _ le_rfl (by simp) (by simp [hUEqMatrix]) (by simp) subgroupAux_13) ?_
    have hc : cbA + 2 ≤ 2 * r := by simpa using htargetAux_3.rank.2
    have hSm' : ((2 * r * a * k : ℕ) : ℝ) * ∑ q ∈ S, Real.log (q : ℕ) ≤ 2 * (a * J) :=
      hVal2.trans (by simpa using mul_le_mul_of_nonneg_left frobFiber.2 (by norm_num : (0 : ℝ) ≤ 2))
    have hJLeLog := hJA _ integerAux_15
    have := minLeAdd_2 (G := G) (Λ := Λ) hr hc ha0 hk hSm' (C₁ := 9 * ((a' : ℝ) + 1) ^ 2)
      (C₂ := 4 * (((card (Fin normLeC) + card (Fin cbA ⊕ Unit) + card β + 1 : ℕ) : ℝ)) ^ 2) (by positivity) (by positivity)
      (by push_cast at hJLeLog ⊢; linarith)
    push_cast at this ⊢
    linarith
  
  have hMulEq_285 : 𝒢'.DisjointSubgroupEquivCond a' X' L₂ (A * L₂) J :=
    (hHfv a' L₂ (A * L₂) hHfv_7 (hHfv_10.trans hLeAddRightEq_4) (hHLNonneg.trans_le hLeAddRightEq_4)).1
      (calc A * L₂ ≤ A * (L' + L') :=
            Nat.mul_le_mul_left A (Nat.add_le_add_left ((dimBound_2 a' (by norm_num)).trans hDimEqLeMulOfPosRight) L')
        _ = 2 * A * L' := by ring)
  have hrR : ((r * R : ℕ) : ℝ) ≤ J := by
    have h1 : a' ≤ dimA a' 1 := aLeDim le_rfl
    have h2 : r * R ≤ dimA a' 1 * dimA a' 1 := Nat.mul_le_mul (by omega) (by omega)
    exact hJA _ (h2.trans ((dimEq_6 a' 1 1).symm.le.trans (dimBound_2 a' (by norm_num))))
  have hn' : a + (2 * a + 5) * n ≤ a' :=
    calc a + (2 * a + 5) * n ≤ (2 * a + 5) * (a + n) := by
          rw [Nat.mul_add]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_left a (by omega)) _
      _ ≤ (2 * a + 5) * Y := Nat.mul_le_mul_left _ (by omega)
      _ ≤ a' := hbig
  have hJ0Aux : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans (hJA 0 (Nat.zero_le _))
  have hDimEqBy_2 : 𝒢'.GenElim a' X' L₂ J F := by
    refine ⟨hFUImpl, ?_⟩
    rw [Fintype.sum_sum_type]
    refine addLeMul_27 hJ0Aux ?_ ?_ hrR hn'
    · simpa [hF, hfv'] using frobFiber.2
    · refine (Finset.sum_le_sum (g := fun _ => (2 * (a : ℝ) + 4) * J + r * R) fun m _ => ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      simpa [hF] using hDim_22 m
  have hDF : LinearIndependent ℚ (𝒢'.mvPIffEval 𝒢'.D F).row :=
    linearIndependentGtRow injectiveAlgebraMap_25 hlength hHfv_6 hCardEqBy_118 (lawsAux injectiveAlgebraMap_25 𝒢' hX') hElimEqSized (fun l => (hSubMemIdeal l).1)
      (fun i => hspan' _) hLinearIndependentEq_17
  set e₂ := (Equiv.sumCongr (Equiv.refl (Fin normLeC)) evalIdentity).trans (Equiv.sumAssoc _ _ _).symm with he₂
  have hΦ₂ : Sum.elim (b ∘ Sum.inl ∘ Sum.inl) u'' = Φ ∘ e₂ := by
    funext z
    rcases z with z | z
    · rfl
    · simp only [Function.comp_apply, he₂, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, hu'', Sum.elim_inr]
      generalize evalIdentity z = w
      rcases w with w | w <;> rfl
  have hInlEqBy_4 : 𝒢'.LinearIndependentRowCond a' X' L₂ J F (b ∘ Sum.inl ∘ Sum.inl) u'' := by
    refine ⟨hDimEqBy_2, hDF, ⟨hΦ₂ ▸ arithmeticAux_89 hAlgebraMapEq_53 e₂ e₂.injective, ?_⟩, htargetAux_3.hSubmodGtInl⟩
    simp only [Fintype.card_fin, Fintype.card_sum] at hcards ⊢
    omega
  set iooCarrier := (Fintype.equivFin (ι ⊕ Fin n)).symm with heF
  refine ⟨𝒢', X', L₂, card (ι ⊕ Fin n), normLeC, card ((Fin cbA ⊕ Unit) ⊕ β), F ∘ iooCarrier, b ∘ Sum.inl ∘ Sum.inl, u'',
    by simpa using htargetAux_3.rank.1, hMulEq_285, hcardCardCongr iooCarrier hInlEqBy_4, ?_⟩
  have h1 : 𝒢'.mvPIffEval (b ∘ Sum.inl ∘ Sum.inl) (F ∘ iooCarrier) = (𝒢'.mvPIffEval (b ∘ Sum.inl ∘ Sum.inl) F).submatrix id iooCarrier := rfl
  have h2 : 𝒢'.mvPIffEval u'' (F ∘ iooCarrier) = (𝒢'.mvPIffEval u'' F).submatrix id iooCarrier := rfl
  unfold Germ.GermCond_3
  rw [h1, h2, ← Function.comp_assoc 𝒢'.z.val F iooCarrier]
  exact submatrixAux_7 logMax_19 iooCarrier evalHom6
end Arithmetic.V.SharpForm
end
end

/- P.M27164 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.LiftCond_10
open Matrix hiding zpow_neg zpow_mul inv_zpow'
open Arithmetic.V.RationalAbc
open Fintype (card)
/-- 用幂定义 elimLog。 -/ def elimLog (n M : ℕ) (w : Option Nat.Primes) : ℚ :=
  w.elim (1 / (M : ℚ) ^ 2) fun q => if (q : ℕ) ≤ n then ((q : ℕ) : ℚ) ^ (Nat.log q (M ^ 2) + 2) else 1
/-- 证明 elimLog n M w 非零。 -/ theorem elimLogNeZero (n M : ℕ) (hM : 1 ≤ M) (w : Option Nat.Primes) : elimLog n M w ≠ 0 := by
  rcases w with _ | q
  · have : (M : ℚ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    simp [elimLog, this]
  · have : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
    simp only [elimLog, Option.elim]
    split_ifs <;> simp [this]
/-- 取值为 (Finset.range (n + 1)).subtype Nat.Prime。 -/ private def primesAux_22 (n : ℕ) : Finset Nat.Primes := (Finset.range (n + 1)).subtype Nat.Prime
/-- 证明两组条件等价。 -/ private theorem primesIff_4 {n : ℕ} {q : Nat.Primes} : q ∈ primesAux_22 n ↔ (q : ℕ) ≤ n := by
  exact Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)
/-- 用素数定义 primesAux_18。 -/ private def primesAux_18 (n : ℕ) : Finset (Option Nat.Primes) :=
  insert none ((primesAux_22 n).map Function.Embedding.some)
/-- 证明 w ∈ primesAux_18 n。 -/ private theorem wMemPrimes {n M : ℕ} {w : Option Nat.Primes} (h : elimLog n M w ≠ 1) :
    w ∈ primesAux_18 n := by
  rcases w with _ | q
  · simp [primesAux_18]
  · have hq : (q : ℕ) ≤ n := by
      by_contra hq
      exact h (by simp [elimLog, hq])
    simp [primesAux_18, primesIff_4, hq]
/-- 证明集合的有限性。 -/ theorem supportGtElimLog (n M : ℕ) : (Function.support fun w => elimLog n M w - 1).Finite := by
  refine (primesAux_18 n).finite_toSet.subset fun w hw => wMemPrimes (M := M) ?_
  intro h
  exact hw (by simp [h])
/-- 证明 elimPadicNorm w 1 = 1。 -/ private theorem oneEq_62 (w : Option Nat.Primes) : elimPadicNorm w 1 = 1 := by
  rcases w with _ | q <;> simp [elimPadicNorm]
/-- 给出 padicNorm q ((q : ℚ) ^ k) 的等价表达式。 -/ private theorem padicNormEqPow (q : ℕ) [Fact q.Prime] (k : ℕ) : padicNorm q ((q : ℚ) ^ k) = ((q : ℚ) ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, mul_inv]
/-- 证明 (primesAux_22 n).card ≤ n + 1。 -/ private theorem primesLeAdd_3 (n : ℕ) : (primesAux_22 n).card ≤ n + 1 :=
  calc (primesAux_22 n).card = ((Finset.range (n + 1)).filter Nat.Prime).card := Finset.card_subtype _ _
    _ ≤ (Finset.range (n + 1)).card := Finset.card_filter_le _ _
    _ = n + 1 := Finset.card_range _
/-- 证明给定的对数界。 -/ private theorem logBound_529 {n M : ℕ} (hM : 1 ≤ M) {q : Nat.Primes} (hq : (q : ℕ) ≤ n) :
    -(2 * Real.log M + 2 * Real.log (n + 1)) ≤ Real.log (elimPadicNorm (some q) (elimLog n M (some q))) := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  set m := Nat.log q (M ^ 2)
  have hq1Aux : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  have hvalAux : Real.log (elimPadicNorm (some q) (elimLog n M (some q))) = -((m + 2 : ℕ) * Real.log (q : ℕ)) := by
    simp only [elimPadicNorm, elimLog, Option.elim, hq, ↓reduceIte, padicNormEqPow]
    push_cast
    rw [Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hpowA : ((q : ℕ) : ℝ) ^ m ≤ (M : ℝ) ^ 2 := by
    exact_mod_cast Nat.pow_log_le_self (q : ℕ) (pow_ne_zero 2 (by omega : M ≠ 0))
  have hm : (m : ℝ) * Real.log (q : ℕ) ≤ 2 * Real.log M := by
    have := Real.log_le_log (by positivity) hpowA
    rwa [Real.log_pow, Real.log_pow] at this
  have hlq : Real.log (q : ℕ) ≤ Real.log (n + 1) :=
    Real.log_le_log (by linarith) (by exact_mod_cast (show (q : ℕ) ≤ n + 1 by omega))
  rw [hvalAux]
  push_cast
  linarith
/-- 证明给定的对数界。 -/ theorem logBound_344 (n M : ℕ) (hM : 1 ≤ M) :
    -((n + 2) * (2 * Real.log M + 2 * Real.log (n + 1))) ≤ ∑ᶠ w, Real.log (elimPadicNorm w (elimLog n M w)) := by
  set T := 2 * Real.log M + 2 * Real.log (n + 1)
  have hMDivisibility_2 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hln : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hsub : (Function.support fun w => Real.log (elimPadicNorm w (elimLog n M w))) ⊆ ↑(primesAux_18 n) := by
    intro w hw
    refine wMemPrimes (M := M) fun h => hw ?_
    simp [h, oneEq_62]
  rw [finsum_eq_sum_of_support_subset _ hsub, primesAux_18, Finset.sum_insert (by simp), Finset.sum_map]
  have hnone : Real.log (elimPadicNorm none (elimLog n M none)) = -(2 * Real.log M) := by
    simp only [elimPadicNorm, elimLog, Option.elim]
    push_cast
    rw [abs_of_nonneg (by positivity), one_div, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hsum : ((primesAux_22 n).card : ℝ) * (-T) ≤
      ∑ q ∈ primesAux_22 n, Real.log (elimPadicNorm (Function.Embedding.some q) (elimLog n M (Function.Embedding.some q))) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun q hq => logBound_529 hM (primesIff_4.1 hq)
  have hcard : ((primesAux_22 n).card : ℝ) * T ≤ (n + 1) * T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast primesLeAdd_3 n) (by positivity)
  rw [hnone]
  nlinarith
/-- 给出 elimPadicNorm w (s * t) 的等价表达式。 -/ private theorem mulEq_181 (w : Option Nat.Primes) (s t : ℚ) : elimPadicNorm w (s * t) = elimPadicNorm w s * elimPadicNorm w t := by
  rcases w with _ | q
  · simp [elimPadicNorm, abs_mul]
  · simp [elimPadicNorm, padicNorm.mul]
section Prime
variable (q : Nat.Primes) [Fact (q : ℕ).Prime]
/-- 给出 elimPadicNorm (some q) (q : ℕ) 的等价表达式。 -/ private theorem padicNormPadicNormPOfPrimeEq : elimPadicNorm (some q) (q : ℕ) = (((q : ℕ) : ℝ))⁻¹ := by
  simp [elimPadicNorm, padicNorm.padicNorm_p_of_prime]
omit [Fact (q : ℕ).Prime] in
/-- 分类得 elimPadicNorm (some q) t ≤ 1。 -/ private theorem oneBound_296 {t : ℚ} (h : 0 ≤ padicValRat q t) : elimPadicNorm (some q) t ≤ 1 := by
  by_cases ht : t = 0
  · simp [elimPadicNorm, ht]
  simp only [elimPadicNorm, Option.elim]
  rw [padicNorm.eq_zpow_of_ne_zero ht]
  have hq : (1 : ℚ) ≤ (q : ℕ) := by exact_mod_cast q.2.one_lt.le
  exact_mod_cast zpow_le_one_of_nonpos₀ hq (neg_nonpos.2 h)
/-- 给出 elimPadicNorm (some q) t 的等价表达式。 -/ private theorem padicValRatEq_3 {t : ℚ} (ht : t ≠ 0) : elimPadicNorm (some q) t = elimPadicNorm (some q) (q : ℕ) ^ padicValRat q t := by
  rw [padicNormPadicNormPOfPrimeEq]
  simp only [elimPadicNorm, Option.elim]
  rw [padicNorm.eq_zpow_of_ne_zero ht, inv_zpow']
  push_cast
  rfl
/-- 分类得 padicValRat q t 非负。 -/ private theorem padicValRatNonneg_5 {t : ℚ} (h : elimPadicNorm (some q) ((q : ℕ) * t) < 1) : 0 ≤ padicValRat q t := by
  by_cases ht : t = 0
  · simp [ht]
  have hq0Aux : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
  rw [padicValRatEq_3 q (mul_ne_zero hq0Aux ht), padicNormPadicNormPOfPrimeEq, padicValRat.mul hq0Aux ht, padicValRat.self q.2.one_lt] at h
  have hq1Aux : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  rw [inv_zpow'] at h
  have := (zpow_lt_one_iff_right₀ hq1Aux).1 h
  omega
omit [Fact (q : ℕ).Prime] in
/-- 证明 1 ≤ elimPadicNorm (some q) j * (j : ℝ)。 -/ private theorem oneLeMul_11 {j : ℕ} (hj : j ≠ 0) : 1 ≤ elimPadicNorm (some q) j * (j : ℝ) := by
  have hq0Aux : (0 : ℚ) < (q : ℕ) := by exact_mod_cast q.2.pos
  have hle : ((q : ℕ) : ℚ) ^ multiplicity (q : ℕ) j ≤ j := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hj) (pow_multiplicity_dvd _ _)
  have key : (1 : ℚ) ≤ padicNorm q j * j := by
    rw [padicNorm.eq_zpow_of_ne_zero (by exact_mod_cast hj), ← padicValRat_of_nat, zpow_neg, zpow_natCast,
      inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
    exact hle
  simp only [elimPadicNorm, Option.elim]
  exact_mod_cast key
end Prime
/-- 选取满足所列约束的 y'。 -/ theorem existsCoeffCondElimLog (hP : ModularFormHeights.NumFieldPlaceCond) (hB : PrimesMatrixCond_2) {𝒢 : Germ ℚ} {n M : ℕ} (hM : 1 ≤ M)
    {ι μ κ β : Type} [Fintype ι] [Fintype μ] [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (hξ : ∀ l, 𝒢.z.val (ξ l) ≠ 0)
    (hf : ∀ l, 𝒢.z.val (f l) ≠ 0) (h : 𝒢.AbsCast n M ξ f v u) (w : Option Nat.Primes) (y : β → ℚ)
    (hy : CoeffCond_6 w 1 (𝒢.z.val ∘ f) (y ᵥ* 𝒢.mvPIffEval u f)) :
    ∃ y' : κ → ℚ, CoeffCond_6 w 1 (𝒢.z.val ∘ ξ) (y' ᵥ* 𝒢.mvPIffEval v ξ + (elimLog n M w • y) ᵥ* 𝒢.mvPIffEval u ξ) := by
  classical
  have hcast : ∀ C : β → ℚ, (Rat.cast ∘ C : β → ℚ) = C := fun C => funext fun _ => Rat.cast_id _
  obtain ⟨-, hBf⟩ := hB μ (𝒢.z.val ∘ f) hf
  obtain ⟨-, hSumEqBy_3⟩ := hB ι (𝒢.z.val ∘ ξ) hξ
  have hM0Aux : (0 : ℝ) < M := by exact_mod_cast hM
  rcases w with _ | q
  ·
    have hw := h (ModularFormHeights.surjIffVal none) y
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have hj : ∀ j : ℕ, j ≠ 0 → 1 ≤ elimPadicNorm none j * (j : ℝ) ^ 1 := by
      intro j hj
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
      simp only [elimPadicNorm, Option.elim, Rat.cast_natCast, pow_one]
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    obtain ⟨C', hC'⟩ := hw.1 1 hj (fun l => hy l)
    · refine ⟨((M : ℚ) ^ 2)⁻¹ • C', (hSumEqBy_3 none 1 _).2 fun l => ?_⟩
      have hs : elimLog n M none = ((M : ℚ) ^ 2)⁻¹ := by simp [elimLog]
      rw [hs, smul_vecMul, smul_vecMul, ← smul_add, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mulEq_181]
      have hvalAux : elimPadicNorm none ((M : ℚ) ^ 2)⁻¹ = ((M : ℝ) ^ 2)⁻¹ := by simp [elimPadicNorm]
      rw [hvalAux, inv_mul_le_iff₀ (by positivity), mul_one]
      simpa using hC' l
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have hq0Aux : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
  by_cases hqnAux : (q : ℕ) ≤ n
  ·
    set m := Nat.log q (M ^ 2)
    have hw := h (ModularFormHeights.surjIffVal (some q)) (((q : ℕ) : ℚ) • y)
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have ha : ∀ l, elimPadicNorm (some q) (((((q : ℕ) : ℚ) • y) ᵥ* 𝒢.mvPIffEval u f) l / 𝒢.z.val (f l)) ≤ 1 := by
      intro l
      have hl := ((hBf (some q) 1 _).1 hy l).2
      simp only [Option.elim] at hl
      rw [smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mulEq_181, padicNormPadicNormPOfPrimeEq, inv_mul_le_iff₀ hq0Aux,
        mul_one]
      exact hl
    obtain ⟨C', hC'⟩ := hw.1 1 (fun j hj => by simpa using oneLeMul_11 q hj) ha
    · refine ⟨(((q : ℕ) : ℚ) ^ (m + 1)) • C', (hSumEqBy_3 (some q) 1 _).2 fun l => ?_⟩
      have hs : elimLog n M (some q) • y = (((q : ℕ) : ℚ) ^ (m + 1)) • (((q : ℕ) : ℚ) • y) := by
        rw [smul_smul, ← pow_succ]
        simp [elimLog, hqnAux, m]
      rw [hs, smul_vecMul, smul_vecMul, ← smul_add, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mulEq_181]
      have hvalAux : elimPadicNorm (some q) (((q : ℕ) : ℚ) ^ (m + 1)) = ((((q : ℕ) : ℝ)) ^ (m + 1))⁻¹ := by
        simp [elimPadicNorm, padicNormEqPow]
      have hlt : (M : ℝ) ^ 2 < ((q : ℕ) : ℝ) ^ (m + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self q.2.one_lt (M ^ 2)
      rw [hvalAux, inv_mul_le_iff₀ (by positivity), mul_one]
      exact (hC' l).trans hlt.le
  ·
    have hqn' : n < (q : ℕ) := by omega
    have hs : elimLog n M (some q) = 1 := by simp [elimLog, hqnAux]
    rw [hs, one_smul]
    obtain ⟨c, hc0, hc⟩ := hy
    have hw := h (ModularFormHeights.surjIffVal (some q)) y
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have hlt : elimPadicNorm (some q) (q : ℕ) < 1 := by
      rw [padicNormPadicNormPOfPrimeEq]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast q.2.one_lt)
    obtain ⟨C', hC'⟩ := (hw.2 q q.2 hqn' (hP.2.1 q) hlt).2 c (oneBound_296 q hc0)
      fun l => ⟨padicValRat q (𝒢.z.val (f l)), padicValRatEq_3 q (hf l), oneBound_296 q (hc l)⟩
    exact ⟨C', c, hc0, fun l => padicValRatNonneg_5 q ((hC' l).2 _ (padicValRatEq_3 q (hξ l)))⟩
end Arithmetic.V.SharpForm.LiftCond_10
end
end

/- P.M67427 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.LiftCond_10
open MvPolynomial
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
variable {K : Type} [Field K] [CharZero K]
variable {K : Type} [Field K] [CharZero K]
/-- 用导子定义 constants。 -/ private def constants (D : Derivation ℚ K K) : Subring K :=
  { carrier := {x | D x = 0}
    mul_mem' {a b} ha hb := by
      change D a = 0 at ha
      change D b = 0 at hb
      change D (a * b) = 0
      rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    one_mem' := D.map_one_eq_zero
  , add_mem' {a b} ha hb := by
      change D a = 0 at ha
      change D b = 0 at hb
      change D (a + b) = 0
      rw [map_add, ha, hb, add_zero]
    zero_mem' := D.map_zero
    neg_mem' {a} ha := by
      change D a = 0 at ha
      change D (-a) = 0
      rw [map_neg, ha, neg_zero] }
/-- 证明两组条件等价。 -/ private theorem constantsIff {D : Derivation ℚ K K} {x : K} : x ∈ constants D ↔ D x = 0 := Iff.rfl
/-- 证明 D (MvPolynomial.eval t P) = 0。 -/ theorem mvPolyEqZero_98 {σ : Type} (D : Derivation ℚ K K) (P : MvPolynomial σ K) (t : σ → K)
    (hP : ∀ α, D (P.coeff α) = 0) (ht : ∀ i, D (t i) = 0) : D (MvPolynomial.eval t P) = 0 :=
  constantsIff.1 (MvPolynomial.eval_mem (s := constants D) (fun α _ => hP α) ht)
/-- 给出 D (p.eval x) 的等价表达式。 -/ private theorem evalEqPoly_6 (D : Derivation ℚ K K) (p : Polynomial K) (hc : ∀ n, D (p.coeff n) = 0)
    (x : K) : D (p.eval x) = (Polynomial.derivative p).eval x * D x := by
  rw [Polynomial.eval_eq_sum, Polynomial.derivative_eval, Polynomial.sum_def, Polynomial.sum_def, map_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, hc n, smul_zero, add_zero, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
  ring
/-- 归纳得 D x = 0。 -/ theorem valueEqZero_1010 (D : Derivation ℚ K K) {p : Polynomial K} (hp : p ≠ 0)
    (hc : ∀ n, D (p.coeff n) = 0) {x : K} (hx : p.eval x = 0) : D x = 0 := by
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    by_contra hDx
    have hd : p.natDegree ≠ 0 := by
      intro h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval_C] at hx
      exact hp (Polynomial.eq_C_of_natDegree_eq_zero h0 ▸ by rw [hx, Polynomial.C_0])
    have hdx : (Polynomial.derivative p).eval x = 0 := by
      have := evalEqPoly_6 D p hc x
      rw [hx, D.map_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right hDx
    have hNeA : Polynomial.derivative p ≠ 0 := fun h0 =>
      hd (Polynomial.derivative_eq_zero.1 h0)
    have hc' : ∀ n, D ((Polynomial.derivative p).coeff n) = 0 := fun n => by
      have : ((n : K) + 1) = ((n + 1 : ℕ) : K) := by push_cast; ring
      rw [Polynomial.coeff_derivative, Derivation.leibniz, hc, smul_zero, add_zero, this, D.map_natCast, smul_zero]
    exact hDx (ih _ (h ▸ Polynomial.natDegree_derivative_lt hd) hNeA hc' hdx rfl)
omit [CharZero K] in
/-- 给出 MvPolynomial.eval w (subst y G) 的等价表达式。 -/ private theorem mvPolyEq_31 {γ ι : Type} (y : γ → K) (w : ι → K) (G : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial.eval w (subst y G) = MvPolynomial.aeval (Sum.elim y w) G := by
  have : (MvPolynomial.eval w).comp
      (aeval (Sum.elim (fun k => C (y k)) X) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι K).toRingHom
      = (aeval (Sum.elim y w) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] K).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp) (fun i => by cases i <;> simp)
  exact RingHom.congr_fun this G
/-- 归纳得 (subst y G).coeff m ∈ constants E。 -/ private theorem coeffMemConstants {γ ι : Type} (E : Derivation ℚ K K) (y : γ → K) (hy : ∀ k, E (y k) = 0)
    (G : MvPolynomial (γ ⊕ ι) ℤ) (m : ι →₀ ℕ) : (subst y G).coeff m ∈ constants E := by
  classical
  induction G using MvPolynomial.induction_on generalizing m with
  | C a =>
    have : subst y (C a : MvPolynomial (γ ⊕ ι) ℤ) = C (a : K) := by simp [subst]
    rw [this, coeff_C]
    split_ifs
    · exact intCast_mem _ a
    · exact zero_mem _
  | add p q hp hq =>
    have : subst y (p + q) = subst y p + subst y q := by simp [subst]
    rw [this, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hp m) (hq m)
  | mul_X p n hp =>
    cases n with
    | inl k =>
      have : subst y (p * X (Sum.inl k)) = subst y p * C (y k) := by simp [subst]
      rw [this, mul_comm, coeff_C_mul, mul_comm]
      exact mul_mem (hp m) (hy k)
    | inr i =>
      have : subst y (p * X (Sum.inr i)) = subst y p * X i := by simp [subst]
      rw [this, coeff_mul_X']
      split_ifs
      · exact hp _
      · exact zero_mem _
/-- 证明 D ξ = 0。 -/ theorem valueEqZero_569 (hC : CharZeroDerivationCond_10) {γ κ : Type} (y : γ → K) (t : κ → K)
    (v : κ → Derivation ℚ K K) (hvAux : ∀ i k, v i (t k) = 0 ↔ i ≠ k) (hvy : ∀ i k, v i (y k) = 0)
    (G : MvPolynomial (γ ⊕ Option κ) ℤ) (hG : subst y G ≠ 0) (ξ : K)
    (hξ : MvPolynomial.aeval (Sum.elim y fun o : Option κ => o.elim ξ t) G = 0) (D : Derivation ℚ K K)
    (hDy : ∀ k, D (y k) = 0) (hDt : ∀ i, D (t i) = 0) : D ξ = 0 := by
  set q := optionEquivLeft K κ (subst y G) with hq
  have hE : ∀ E : Derivation ℚ K K, (∀ k, E (y k) = 0) → ∀ n d, E ((q.coeff n).coeff d) = 0 := fun E hy n d => by
    rw [hq, optionEquivLeft_coeff_coeff]
    exact coeffMemConstants E y hy G _
  have hq0Aux : q ≠ 0 := fun h0 => hG ((optionEquivLeft K κ).injective (h0.trans (map_zero _).symm))
  set p := Polynomial.map (MvPolynomial.eval t) q with hSpanEq
  have hp : p ≠ 0 := by
    intro h0
    have hlc : MvPolynomial.eval t q.leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map, ← hSpanEq, h0, Polynomial.coeff_zero]
    exact Polynomial.leadingCoeff_ne_zero.2 hq0Aux
      (hC K κ t v q.leadingCoeff hvAux (fun i α => hE (v i) (hvy i) _ α) hlc)
  have hc : ∀ n, D (p.coeff n) = 0 := fun n => by
    rw [hSpanEq, Polynomial.coeff_map]
    exact mvPolyEqZero_98 D _ t (fun α => hE D hDy n α) hDt
  have hx : p.eval ξ = 0 := by
    rw [hSpanEq, hq, ← optionEquivLeft_elim_eval, mvPolyEq_31]
    exact hξ
  exact valueEqZero_1010 D hp hc hx
end Arithmetic.V.SharpForm.LiftCond_10
end
end

/- P.M90291 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.ArithCond_122
open Arithmetic.V.RationalAbc Submodule
section SubgroupCoreConditionCondition
variable {K κ : Type} [Field K] [CharZero K] [Fintype κ] (f g : κ → K)
/-- 用多项式取值定义 derivationAux_26。 -/ def derivationAux_26 : Derivation ℚ K K →ₗ[K] K where
  toFun := aevalAux_2 f g
  map_add' v w := by
    simp only [aevalAux_2, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [aevalAux_2, Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
/-- 由定义得 derivationAux_26 f g v = aevalAux_2 f g v。 -/ @[simp] theorem derivationEqAeval_4 (v : Derivation ℚ K K) : derivationAux_26 f g v = aevalAux_2 f g v := rfl
/-- 用导子定义 derivationAux_28。 -/ def derivationAux_28 : Derivation ℚ K K →ₗ[K] Derivation ℚ K K →ₗ[K] K :=
  LinearMap.mk₂ K (submodDerivation f g)
    (fun v v' h => by
      simp only [submodDerivation, Derivation.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [submodDerivation, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun v h h' => by
      simp only [submodDerivation, Derivation.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [submodDerivation, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
/-- 给出 derivationAux_28 f g v h 的等价表达式。 -/ @[simp] theorem derivationEqSubmodDerivation (v h : Derivation ℚ K K) : derivationAux_28 f g v h = submodDerivation f g v h := rfl
/-- 给出 derivationAux_28 f g h v 的等价表达式。 -/ theorem derivationEq_42 (v h : Derivation ℚ K K) : derivationAux_28 f g h v = -derivationAux_28 f g v h := by
  simp only [derivationEqSubmodDerivation, submodDerivation, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
end SubgroupCoreConditionCondition
section Abstract
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
/-- 给出 span K (Set.range (b ∘ Sum.inl)) 的等价表达式。 -/ theorem spanEq_106 {ι : Type} [Fintype ι] (φ : M →ₗ[K] K) (b : ι ⊕ Unit → M)
    (h0 : ∀ x, φ (b (.inl x)) = 0) (h1 : φ (b (.inr ())) ≠ 0) :
    span K (Set.range (b ∘ Sum.inl)) = span K (Set.range b) ⊓ LinearMap.ker φ := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨subset_span ⟨_, rfl⟩, h0 x⟩
  · rintro d ⟨hd, hk⟩
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hd
    replace hk : φ (∑ i, c i • b i) = 0 := hk
    rw [map_sum, Fintype.sum_sum_type] at hk
    simp only [Finset.univ_unique, Finset.sum_singleton, map_smul, h0, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, zero_add] at hk
    have hc : c (.inr ()) = 0 := (mul_eq_zero.1 hk).resolve_right h1
    rw [Fintype.sum_sum_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    change _ + c (.inr ()) • _ ∈ _
    rw [hc, zero_smul, add_zero]
    exact sum_mem fun x _ => smul_mem _ _ (subset_span ⟨x, rfl⟩)
/-- 由反对称性得 span K (Set.range b) = W。 -/ theorem spanEqW {ι : Type} (φ : M →ₗ[K] K) (W : Submodule K M) (b : ι ⊕ Unit → M)
    (hH : span K (Set.range (b ∘ Sum.inl)) = W ⊓ LinearMap.ker φ) (hW : b (.inr ()) ∈ W)
    (h1 : φ (b (.inr ())) ≠ 0) : span K (Set.range b) = W := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨x | u, rfl⟩
    · exact (hH ▸ subset_span ⟨x, rfl⟩ : b (.inl x) ∈ W ⊓ LinearMap.ker φ).1
    · exact hW
  · intro d hd
    have hk : d - (φ d / φ (b (.inr ()))) • b (.inr ()) ∈ W ⊓ LinearMap.ker φ :=
      ⟨W.sub_mem hd (W.smul_mem _ hW), by
        show φ _ = 0
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h1, sub_self]⟩
    rw [← hH] at hk
    have := add_mem (span_mono (Set.range_comp_subset_range Sum.inl b) hk)
      (smul_mem _ (φ d / φ (b (.inr ()))) (subset_span ⟨.inr (), rfl⟩ : b (.inr ()) ∈ span K (Set.range b)))
    simpa using this
/-- 证明向量族的线性无关性。 -/ theorem linearIndependentAux_18 {ι : Type} [Fintype ι] (φ : M →ₗ[K] K) (b : ι ⊕ Unit → M)
    (hl : LinearIndependent K (b ∘ Sum.inl)) (h0 : ∀ x, φ (b (.inl x)) = 0) (h1 : φ (b (.inr ())) ≠ 0) :
    LinearIndependent K b := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hk := congrArg φ hc
  rw [map_sum, Fintype.sum_sum_type, map_zero] at hk
  simp only [Finset.univ_unique, Finset.sum_singleton, map_smul, h0, smul_eq_mul, mul_zero,
    Finset.sum_const_zero, zero_add] at hk
  have hu : c (.inr ()) = 0 := (mul_eq_zero.1 hk).resolve_right h1
  rw [Fintype.sum_sum_type] at hc
  simp only [Finset.univ_unique, Finset.sum_singleton] at hc
  change _ + c (.inr ()) • _ = _ at hc
  rw [hu, zero_smul, add_zero] at hc
  have hx := Fintype.linearIndependent_iff.1 hl (fun x => c (.inl x)) hc
  rintro (x | u)
  · exact hx x
  · exact hu
variable (B : M →ₗ[K] M →ₗ[K] K)
/-- 证明两组条件等价。 -/ theorem spanIff_4 {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂] (b : ι₁ ⊕ ι₂ → M)
    (hradAux : ∀ a y, B (b (.inl a)) (b y) = 0) (hdetAux : (Matrix.of fun c c' => B (b (.inr c)) (b (.inr c'))).det ≠ 0)
    (d : M) : d ∈ span K (Set.range (b ∘ Sum.inl)) ↔
      d ∈ span K (Set.range b) ∧ ∀ x ∈ span K (Set.range b), B d x = 0 := by
  constructor
  · intro hd
    refine ⟨span_mono (Set.range_comp_subset_range _ _) hd, fun x hx => ?_⟩
    obtain ⟨α, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hd
    obtain ⟨γ, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hx
    simp [map_sum, map_smul, hradAux]
  · rintro ⟨hd, h⟩
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hd
    have hβ : Matrix.vecMul (fun k => c (.inr k)) (Matrix.of fun c c' => B (b (.inr c)) (b (.inr c'))) = 0 := by
      funext c'
      have := h (b (.inr c')) (subset_span ⟨_, rfl⟩)
      rw [map_sum, LinearMap.sum_apply, Fintype.sum_sum_type] at this
      simpa [Matrix.vecMul, dotProduct, hradAux] using this
    have h0 := Matrix.eq_zero_of_vecMul_eq_zero hdetAux hβ
    rw [Fintype.sum_sum_type]
    have : ∑ k, c (.inr k) • b (.inr k) = 0 := by
      simp [show ∀ k, c (.inr k) = 0 from fun k => congrFun h0 k]
    rw [this, add_zero]
    exact sum_mem fun a _ => smul_mem _ _ (subset_span ⟨a, rfl⟩)
/-- 证明左端非零。 -/ theorem matNeZero4 {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂] (b : ι₁ ⊕ ι₂ → M)
    (hb : LinearIndependent K b)
    (hR : ∀ d, d ∈ span K (Set.range (b ∘ Sum.inl)) ↔
      d ∈ span K (Set.range b) ∧ ∀ x ∈ span K (Set.range b), B d x = 0)
    (hanti : ∀ x ∈ span K (Set.range b), ∀ y ∈ span K (Set.range b), B y x = -B x y) :
    (Matrix.of fun c c' => B (b (.inr c)) (b (.inr c'))).det ≠ 0 := by
  intro hdetAux
  obtain ⟨β, filter54, hβ⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdetAux
  have hdSImpl : ∑ k, β k • b (.inr k) ∈ span K (Set.range b) :=
    sum_mem fun k _ => smul_mem _ _ (subset_span ⟨_, rfl⟩)
  have hdR : ∑ k, β k • b (.inr k) ∈ span K (Set.range (b ∘ Sum.inl)) := by
    refine (hR _).2 ⟨hdSImpl, fun x hx => ?_⟩
    obtain ⟨γ, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hx
    have h1 : ∀ a, B (∑ k, β k • b (.inr k)) (b (.inl a)) = 0 := fun a => by
      rw [hanti _ (subset_span ⟨_, rfl⟩) _ hdSImpl, neg_eq_zero]
      exact ((hR _).1 (subset_span ⟨a, rfl⟩ : (b ∘ Sum.inl) a ∈ span K (Set.range (b ∘ Sum.inl)))).2 _ hdSImpl
    have h2 : ∀ k', B (∑ k, β k • b (.inr k)) (b (.inr k')) = 0 := fun k' => by
      have := congrFun hβ k'
      simpa [Matrix.vecMul, dotProduct, map_sum, map_smul] using this
    rw [map_sum, Fintype.sum_sum_type]
    simp only [map_smul, h1, h2, smul_zero, Finset.sum_const_zero, add_zero]
  have hdisj := (linearIndependent_sum.1 hb).2.2
  have hd0Aux := Submodule.disjoint_def.1 hdisj _ hdR (sum_mem fun k _ => smul_mem _ _ (subset_span ⟨k, rfl⟩))
  exact filter54 (funext fun k => Fintype.linearIndependent_iff.1 (linearIndependent_sum.1 hb).2.1 β hd0Aux k)
/-- 证明两组条件等价。 -/ theorem spanIffMul {μ : Type} [Fintype μ] (φ : M →ₗ[K] K) (v : μ → M) {a₀ : μ} (ha₀ : φ (v a₀) ≠ 0)
    (d : M) : (∀ x ∈ span K (Set.range v) ⊓ LinearMap.ker φ, B d x = 0) ↔
      ∀ a b, B d (v a) * φ (v b) - B d (v b) * φ (v a) = 0 := by
  constructor
  · intro h a b
    have hx : φ (v b) • v a - φ (v a) • v b ∈ span K (Set.range v) ⊓ LinearMap.ker φ :=
      ⟨sub_mem (smul_mem _ _ (subset_span ⟨a, rfl⟩)) (smul_mem _ _ (subset_span ⟨b, rfl⟩)), by
        show φ _ = 0
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring⟩
    have := h _ hx
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    linear_combination this
  · rintro h x ⟨hxW, hx0⟩
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hxW
    replace hx0 : φ (∑ a, c a • v a) = 0 := hx0
    rw [map_sum] at hx0
    simp only [map_smul, smul_eq_mul] at hx0
    have key : φ (v a₀) * B d (∑ a, c a • v a) = 0 := by
      rw [map_sum, Finset.mul_sum]
      calc ∑ a, φ (v a₀) * B d (c a • v a)
          = ∑ a, B d (v a₀) * (c a * φ (v a)) :=
            Finset.sum_congr rfl fun a _ => by
              rw [map_smul, smul_eq_mul]
              linear_combination c a * h a a₀
        _ = 0 := by rw [← Finset.mul_sum, hx0, mul_zero]
    exact (mul_eq_zero.1 key).resolve_left ha₀
end Abstract
end Arithmetic.V.SharpForm.ArithCond_122
end
end

/- P.M02678 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.LiftCond_10
open MvPolynomial Height Arithmetic.V Arithmetic.V.EffectiveForm
/-- 证明 MvPolynomial.aeval y P ∈ z.A 等条件。 -/ theorem mvPolyEq_3 {K F γ : Type} [Field K] [Field F] (z : PtA K F) (y : γ → K) (hy : ∀ k, y k ∈ z.A)
    (P : MvPolynomial γ ℤ) : MvPolynomial.aeval y P ∈ z.A ∧ z.val (MvPolynomial.aeval y P) = MvPolynomial.aeval (z.val ∘ y) P := by
  set w : γ → z.A := fun k => ⟨y k, hy k⟩
  have hsub : (MvPolynomial.aeval w P : K) = MvPolynomial.aeval y P := by
    have := congrArg (fun f => f P) (MvPolynomial.comp_aeval (R := ℤ) (f := w) z.A.subtype.toIntAlgHom)
    simpa [w] using this
  have hvalAux : z.val ∘ y = z.φ ∘ w := by
    funext k
    simp [PtA.val, hy k, w]
  refine ⟨hsub ▸ (MvPolynomial.aeval w P).2, ?_⟩
  have hφ := congrArg (fun f => f P) (MvPolynomial.comp_aeval (R := ℤ) (f := w) z.φ.toIntAlgHom)
  simp only [AlgHom.comp_apply, RingHom.toIntAlgHom_apply] at hφ
  rw [hvalAux, ← hsub]
  refine Eq.trans ?_ hφ
  simp [PtA.val]
/-- 证明 max q.num.natAbs q.den ≤ max Z.natAbs D。 -/ private theorem maxBound_192 {q : ℚ} {Z : ℤ} {D : ℕ} (hD : 0 < D) (h : (Z : ℚ) = D * q) :
    max q.num.natAbs q.den ≤ max Z.natAbs D := by
  have hD' : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  have hq : q = Rat.divInt Z D := by
    rw [Rat.divInt_eq_div, h]
    field_simp
    push_cast
    ring
  refine max_le_max ?_ ?_
  · rcases eq_or_ne Z 0 with rfl | hZImpl
    · simp [hq]
    · rw [hq]
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hZImpl) (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd Z hD'))
  · rw [hq]
    have := Rat.den_dvd Z D
    exact Nat.le_of_dvd hD (by exact_mod_cast this)
/-- 估计 logHeight₁ (MvPolynomial.aeval y P) 的上界。 -/ theorem logHeightLeFinrank_7 {γ : Type} [Fintype γ] {g : ℕ} {P : MvPolynomial γ ℤ} (hP : BddDegA g P) (y : γ → ℚ) :
    logHeight₁ (MvPolynomial.aeval y P) ≤ g * Real.log 2 + 2 * g * ∑ k, logHeight₁ (y k) := by
  set H : γ → ℕ := fun k => max (y k).num.natAbs (y k).den
  have exp149 : ∀ k, 1 ≤ H k := fun k => le_max_of_le_right (y k).den_pos
  set D : ℕ := ∏ k, (y k).den ^ g with den12
  have hD : 0 < D := Finset.prod_pos fun k _ => pow_pos (y k).den_pos g
  have hdegAux : ∀ a ∈ P.support, ∀ k, a k ≤ g := fun a ha k =>
    ((le_degreeOf_of_mem_support k ha).trans (degreeOf_le_totalDegree P k)).trans hP.1
  set Z : ℤ := ∑ a ∈ P.support, P.coeff a * ∏ k, (y k).num ^ a k * ((y k).den : ℤ) ^ (g - a k) with hZImpl
  have hmaxIdx : (Z : ℚ) = D * MvPolynomial.aeval y P := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, hZImpl]
    push_cast
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [den12]
    push_cast
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Rat.mul_den_eq_num, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le (hdegAux a ha k)]
    ring
  have hZLePow : Z.natAbs ≤ 2 ^ g * ∏ k, H k ^ g := by
    have htermA : ∀ a ∈ P.support,
        |∏ k, (y k).num ^ a k * ((y k).den : ℤ) ^ (g - a k)| ≤ ∏ k, (H k : ℤ) ^ g := by
      intro a ha
      rw [Finset.abs_prod]
      refine Finset.prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => ?_
      calc _ ≤ (H k : ℤ) ^ a k * (H k : ℤ) ^ (g - a k) := by
            rw [abs_mul, abs_pow, abs_pow]
            gcongr
            · rw [← Int.natCast_natAbs]
              exact_mod_cast le_max_left _ _
            · rw [Nat.abs_cast]
              exact_mod_cast le_max_right _ _
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le (hdegAux a ha k)]
    have hsum : (∑ a ∈ P.support, |P.coeff a| : ℤ) ≤ 2 ^ g := by
      have h := hP.2
      have h' : ((∑ a ∈ P.support, (P.coeff a).natAbs : ℕ) : ℤ) ≤ 2 ^ g := by exact_mod_cast h
      simpa [Int.natCast_natAbs] using h'
    have habs : |Z| ≤ 2 ^ g * ∏ k, (H k : ℤ) ^ g := by
      calc |Z| ≤ ∑ a ∈ P.support, |P.coeff a| * ∏ k, (H k : ℤ) ^ g := by
            rw [hZImpl]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (htermA a ha) (abs_nonneg _)
        _ = (∑ a ∈ P.support, |P.coeff a|) * ∏ k, (H k : ℤ) ^ g := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hsum (Finset.prod_nonneg fun k _ => by positivity)
    have h2 : ((Z.natAbs : ℕ) : ℤ) ≤ ((2 ^ g * ∏ k, H k ^ g : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      push_cast
      exact habs
    exact_mod_cast h2
  have hDle : D ≤ 2 ^ g * ∏ k, H k ^ g :=
    calc D ≤ ∏ k, H k ^ g := Finset.prod_le_prod fun k _ => Nat.pow_le_pow_left (le_max_right _ _) g
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  have hmax := (maxBound_192 hD hmaxIdx).trans (max_le hZLePow hDle)
  have hH0 : ∀ k, (H k : ℝ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (by have := exp149 k; omega)
  have hpos : (0 : ℝ) < ((max (MvPolynomial.aeval y P).num.natAbs (MvPolynomial.aeval y P).den : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (MvPolynomial.aeval y P).den_pos (le_max_right _ _)
  have hS : 0 ≤ ∑ k, logHeight₁ (y k) := Finset.sum_nonneg fun k _ => by positivity
  have hg : (0 : ℝ) ≤ g := by positivity
  rw [Rat.logHeight₁_eq_log_max]
  calc _ ≤ Real.log ((2 ^ g * ∏ k, H k ^ g : ℕ) : ℝ) := Real.log_le_log hpos (by exact_mod_cast hmax)
    _ = g * Real.log 2 + g * ∑ k, logHeight₁ (y k) := by
        push_cast
        rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hH0 k)),
          Real.log_pow, Real.log_prod (fun k _ => pow_ne_zero _ (hH0 k)), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Real.log_pow, Rat.logHeight₁_eq_log_max]
    _ ≤ _ := by nlinarith
end Arithmetic.V.SharpForm.LiftCond_10
end
end

/- P.M58117 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.ArithCond_122
open MvPolynomial Arithmetic.submoduleMatrix.NumberFieldSide Arithmetic.V.SharpForm.SizedCommutatorApplyTheory
open Fintype (card)
/-- 估计 supportCoeff (P + Q) 的上界。 -/ theorem supportCoeffBound_3 {σ : Type} (P Q : MvPolynomial σ ℤ) : supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := by
  classical
  unfold supportCoeff
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [show (P + Q).coeff a = P.coeff a + Q.coeff a from by simp]
      exact Int.natAbs_add_le _ _
/-- 化简左端为 1。 -/ theorem supportCoeffEqOne_2 {σ : Type} (i : σ) : supportCoeff (X i : MvPolynomial σ ℤ) = 1 := by
  classical
  unfold supportCoeff
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  simp
/-- 证明 supportCoeff (-P) = supportCoeff P。 -/ theorem supportCoeffEq {σ : Type} (P : MvPolynomial σ ℤ) : supportCoeff (-P) = supportCoeff P := by
  unfold supportCoeff
  rw [MvPolynomial.support_neg]
  simp only [MvPolynomial.coeff_neg, Int.natAbs_neg]
/-- 化简左端为 1。 -/ theorem supportCoeffLeOne_5 {σ : Type} (i j : σ) : supportCoeff (X i * X j : MvPolynomial σ ℤ) = 1 := by
  classical
  unfold supportCoeff
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  simp [MvPolynomial.support_monomial, MvPolynomial.coeff_monomial]
/-- 以 card ι 作为系数大小的上界。 -/ theorem supportCoeffLeCard_3 {ι : Type} [Fintype ι] : supportCoeff (∑ i, X i : MvPolynomial ι ℤ) ≤ card ι := by
  classical
  have key : ∀ s : Finset ι, supportCoeff (∑ i ∈ s, X i : MvPolynomial ι ℤ) ≤ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [supportCoeff]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      have := supportCoeffBound_3 (X i) (∑ i ∈ s, X i)
      rw [supportCoeffEqOne_2] at this
      omega
  simpa using key Finset.univ
/-- 证明 L ≤ size L。 -/ theorem szBd3 (L : ℕ) : L ≤ size L :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le)
/-- 证明多项式的次数及系数界。 -/ theorem aLePow2 {σ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (hdegAux : P.totalDegree ≤ b)
    (hnorm : supportCoeff P ≤ b) : MatDer X b P :=
  ⟨hdegAux, hnorm.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX b))⟩
/-- 证明多项式的次数及系数界。 -/ theorem sizeAux_2 {σ : Type} {X b b' : ℕ} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (h : b ≤ b') (hP : MatDer X b P) :
    MatDer X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩
variable {F : Type} [Field F] {𝒢 : Germ F} {a X L : ℕ}
/-- 证明条件 𝒢.MidMask a X L' k'。 -/ theorem sizeDim {L' k k' : ℕ} (h : 𝒢.MidMask a X L k) (hL : L ≤ L') (hk : L' + dimA a k' ≤ L + dimA a k) :
    𝒢.MidMask a X L' k' :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (sizeAux_2 (by have := h.2.2.1; omega) (sizeBound_2 hk) hs)⟩
variable [CharZero F]
/-- 证明有限和满足 CoeffEvalH 条件。 -/ theorem cardMembership_4 (hR : CharZeroGermCond) (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) {ι : Type} [Fintype ι]
    (hι : card ι ≤ a) (t : ι → 𝒢.K) (ht : ∀ i, 𝒢.CoeffEvalH X L (t i)) : 𝒢.CoeffEvalH X (L + dimA a 1) (∑ i, t i) := by
  classical
  have h := (hR F 𝒢 a X L).2.2.2.1 ι t (∑ i, MvPolynomial.X i) hs hALeL hX (hι.trans (Nat.lt_two_pow_self).le) ht
    (aLePow2 hX ((MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => by
      rw [MvPolynomial.totalDegree_X]; have := sizeBound_4P2377 L; omega))
      (supportCoeffLeCard_3.trans (hι.trans (hALeL.trans (szBd3 L)))))
  simpa [map_sum, MvPolynomial.aeval_X] using h
/-- 证明函数属于指定子环且规模受控。 -/ theorem dimAeval_2 (hR : CharZeroGermCond) (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a)
    (P : MvPolynomial (Fin 2) ℤ) (hdegAux : P.totalDegree ≤ 2) (hnorm : supportCoeff P ≤ 2) {x y : 𝒢.K} (hx : 𝒢.CoeffEvalH X L x)
    (hy : 𝒢.CoeffEvalH X L y) : 𝒢.CoeffEvalH X (L + dimA a 1) (aeval ![x, y] P) :=
  (hR F 𝒢 a X L).2.2.2.1 (Fin 2) ![x, y] P hs hALeL hX
    (by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) ha) (fun l => by fin_cases l <;> assumption)
    (aLePow2 hX (hdegAux.trans (sizeBound_4P2377 L)) (hnorm.trans (sizeBound_4P2377 L)))
/-- 证明函数属于指定子环且规模受控。 -/ theorem dimAux_12 (hR : CharZeroGermCond) (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a) {x y : 𝒢.K}
    (hx : 𝒢.CoeffEvalH X L x) (hy : 𝒢.CoeffEvalH X L y) : 𝒢.CoeffEvalH X (L + dimA a 1) (x - y) := by
  have h := dimAeval_2 hR hs hALeL hX ha (MvPolynomial.X 0 + -MvPolynomial.X 1)
    ((MvPolynomial.totalDegree_add _ _).trans (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_neg]))
    ((supportCoeffBound_3 _ _).trans (by simp [supportCoeffEqOne_2, supportCoeffEq])) hx hy
  simpa [sub_eq_add_neg] using h
/-- 证明函数属于指定子环且规模受控。 -/ theorem polynomialEq_5 (hR : CharZeroGermCond) (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a) {x y : 𝒢.K}
    (hx : 𝒢.CoeffEvalH X L x) (hy : 𝒢.CoeffEvalH X L y) : 𝒢.CoeffEvalH X (L + dimA a 1) (x * y) := by
  have h := dimAeval_2 hR hs hALeL hX ha (MvPolynomial.X 0 * MvPolynomial.X 1)
    ((MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])) (by rw [supportCoeffLeOne_5]; omega)
    hx hy
  simpa using h
end Arithmetic.V.SharpForm.ArithCond_122
end
end

end

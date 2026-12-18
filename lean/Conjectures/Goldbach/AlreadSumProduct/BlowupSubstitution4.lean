import Conjectures.Goldbach.AlreadSumProduct.CrossRatioHeights
import Conjectures.Goldbach.AlreadSumProduct.BlowupSubstitution2
import Conjectures.Goldbach.AlreadSumProduct.BlowupSubstitution3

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

/-! 控制局部坐标代换产生的次数变化。控制代入数域元素后的多项式高度。研究绝对值与一阶形变。 -/

/- P.M56047 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.ExplicitInequalities
open Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.NumberFieldSide Polynomial IntermediateField Module
namespace HEfinHouseTheory
/-- 给出 arithmeticSubmodMatrix_54 (k + 1) b 的等价表达式。 -/ theorem addEqPow_50 (k b : ℕ) : arithmeticSubmodMatrix_54 (k + 1) b = 2 ^ arithmeticSubmodMatrix_54 k b := by
  rw [arithmeticSubmodMatrix_54, arithmeticSubmodMatrix_54, Function.iterate_succ_apply']
/-- 由定义得 arithmeticSubmodMatrix_54 0 b = b + 1。 -/ theorem addEq_700 (b : ℕ) : arithmeticSubmodMatrix_54 0 b = b + 1 := rfl
/-- 证明单调性。 -/ theorem monotoneAux_89 (k : ℕ) : Monotone (arithmeticSubmodMatrix_54 k) := fun a c h =>
  (Monotone.iterate (fun x y hxy => Nat.pow_le_pow_right (by norm_num) hxy) k) (Nat.succ_le_succ h)
/-- 估计 4 * (b + 1) ^ 2 的上界。 -/ theorem powBoundAux_1032 (b : ℕ) : 4 * (b + 1) ^ 2 ≤ arithmeticSubmodMatrix_54 2 b := by
  have h1 : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  have h2 : 2 * (b + 1) ≤ 2 ^ (b + 1) := by rw [pow_succ]; omega
  have h3 : 2 ^ (2 * (b + 1)) ≤ arithmeticSubmodMatrix_54 2 b := by
    rw [addEqPow_50, addEqPow_50, addEq_700]; exact Nat.pow_le_pow_right (by norm_num) h2
  have h4 : 2 ^ (2 * (b + 1)) = 4 * (2 ^ b) ^ 2 := by ring
  rw [h4] at h3
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)).trans h3
/-- 估计 b ^ ((2 * b + 1) * (b + 1)) 的上界。 -/ theorem powBoundAux_1630 (b : ℕ) : b ^ ((2 * b + 1) * (b + 1)) ≤ arithmeticSubmodMatrix_54 4 b := by
  set e := (2 * b + 1) * (b + 1)
  have h0 : b + e ≤ arithmeticSubmodMatrix_54 2 b := le_trans (by simp only [e]; nlinarith) (powBoundAux_1032 b)
  have h1 : b * e ≤ arithmeticSubmodMatrix_54 3 b := by
    rw [addEqPow_50]
    calc b * e ≤ 2 ^ b * 2 ^ e := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
      _ = 2 ^ (b + e) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h0
  rw [addEqPow_50]
  calc b ^ e ≤ (2 ^ b) ^ e := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (b * e) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h1
/-- 证明 x ≤ arithmeticSubmodMatrix_54 5 b - 1。 -/ theorem xLeSub {x b : ℕ} (h : x ≤ arithmeticSubmodMatrix_54 4 b) : x ≤ arithmeticSubmodMatrix_54 5 b - 1 := by
  have : arithmeticSubmodMatrix_54 4 b < arithmeticSubmodMatrix_54 5 b := by rw [addEqPow_50]; exact Nat.lt_two_pow_self
  omega
/-- 化简左端为 framesAux_2 b。 -/ theorem subEq_200 (b : ℕ) : framesAux_6 (arithmeticSubmodMatrix_54 5 b - 1) = framesAux_2 b := by
  have : 0 < arithmeticSubmodMatrix_54 5 b := by rw [addEqPow_50]; positivity
  rw [framesAux_6, framesAux_2, show arithmeticSubmodMatrix_54 3 (arithmeticSubmodMatrix_54 5 b - 1) = (fun x => 2 ^ x)^[3] (arithmeticSubmodMatrix_54 5 b) by
    rw [arithmeticSubmodMatrix_54, Nat.sub_add_cancel this], arithmeticSubmodMatrix_54, arithmeticSubmodMatrix_54, ← Function.iterate_add_apply]
/-- 估计 finrank K (adjoin K (s : Set L)) 的上界。 -/ theorem finrankLeMinpoly_4 {K L : Type*} [Field K] [Field L] [Algebra K L] (s : Finset L)
    (hs : ∀ x ∈ s, IsIntegral K x) :
    finrank K (adjoin K (s : Set L)) ≤ ∏ x ∈ s, (minpoly K x).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, adjoin_empty, IntermediateField.finrank_bot]; simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, adjoin_union, Finset.prod_insert ha]
    refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (adjoin.finrank (hs a (by simp))).le ?_)
    exact ih fun x hx => hs x (by simp [hx])
/-- 估计 (minpoly K x).natDegree 的上界。 -/ theorem minpolyBound_2 {K L : Type*} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L)
    [FiniteDimensional K E] {x : L} {p : E[X]} (hp : p ≠ 0) (hx : aeval x p = 0) :
    (minpoly K x).natDegree ≤ finrank K E * p.natDegree := by
  by_cases hxK : IsIntegral K x
  swap
  · simp [minpoly.eq_zero hxK]
  have hxE : IsIntegral E x := IsAlgebraic.isIntegral ⟨p, hp, hx⟩
  have : FiniteDimensional E E⟮x⟯ := adjoin.finiteDimensional hxE
  have : FiniteDimensional K E⟮x⟯ := FiniteDimensional.trans K E E⟮x⟯
  have : FiniteDimensional K (E⟮x⟯.restrictScalars K) := ‹FiniteDimensional K E⟮x⟯›
  have : Module.Free E E⟮x⟯ := Module.Free.of_divisionRing _ _
  have hle : K⟮x⟯ ≤ E⟮x⟯.restrictScalars K := adjoin_simple_le_iff.2 (mem_adjoin_simple_self E x)
  rw [← adjoin.finrank hxK]
  calc finrank K K⟮x⟯ ≤ finrank K (E⟮x⟯.restrictScalars K) := finrank_le_of_le_right hle
    _ = finrank K E * finrank E E⟮x⟯ := (Module.finrank_mul_finrank K E E⟮x⟯).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      rw [adjoin.finrank hxE]; exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E x hp hx))
/-- 化简左端为 ∏ i, (X - C (σ i x₀))。 -/ theorem lmulEqProd {F : Type} [Field F] [NumberField F] (x₀ : F) {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) :
    (Algebra.lmul ℚ F x₀).charpoly.map (algebraMap ℚ ℂ) = ∏ i, (X - C (σ i x₀)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun q : ℚ => (q : ℂ)) Rat.cast_injective
  intro q
  have hq : (q : ℂ) = algebraMap ℚ ℂ q := by simp
  have hl : algebraMap ℚ (Module.End ℚ F) q - Algebra.lmul ℚ F x₀ = Algebra.lmul ℚ F (algebraMap ℚ F q - x₀) := by
    rw [map_sub, AlgHom.commutes]
  show eval _ _ = eval _ _
  rw [eval_map, hq, eval₂_at_apply, LinearMap.eval_charpoly, hl, ← Algebra.norm_apply,
    Algebra.norm_eq_prod_embeddings ℚ ℂ, ← Equiv.prod_comp σ, eval_prod]
  simp
/-- 归纳得 x ≤ arithmeticSubmodMatrix_54 k x。 -/ theorem xBound_33 (k x : ℕ) : x ≤ arithmeticSubmodMatrix_54 k x := by
  induction k with
  | zero => rw [addEq_700]; omega
  | succ k ih => rw [addEqPow_50]; exact ih.trans Nat.lt_two_pow_self.le
/-- 给出系数的等价表达式。 -/ theorem rangeEqAdd_28 {R : Type*} [Semiring R] (d : ℕ) (c : ℕ → R) (k : ℕ) :
    (X ^ d + ∑ l ∈ Finset.range d, C (c l) * X ^ l).coeff k = (if k = d then 1 else 0) + (if k < d then c k else 0) := by
  simp [coeff_X_pow]
/-- 证明首项系数为一。 -/ theorem sumMemRange_19 {R : Type*} [CommRing R] [Nontrivial R] (d : ℕ) (c : ℕ → R) :
    (X ^ d + ∑ l ∈ Finset.range d, C (c l) * X ^ l).Monic := by
  apply monic_X_pow_add
  rw [← Fin.sum_univ_eq_sum_range (fun l => C (c l) * X ^ l)]
  exact degree_sum_fin_lt _
/-- 给出 ∏ i, (X - C (g * z i)) 的等价表达式。 -/ theorem prodEqRange_3 {K : Type*} [Field K] [Infinite K] {d : ℕ} {g : K} (hg : g ≠ 0) (z : Fin d → K) (a : ℕ → K)
    (h : ∏ i, (X - C (z i)) = X ^ d + ∑ l ∈ Finset.range d, C (a l) * X ^ l) :
    ∏ i, (X - C (g * z i)) = X ^ d + ∑ l ∈ Finset.range d, C (g ^ (d - l) * a l) * X ^ l := by
  apply Polynomial.funext
  intro u
  have hu := congrArg (eval (u / g)) h
  simp only [eval_prod, eval_sub, eval_X, eval_C, eval_add, eval_pow, eval_finsetSum, eval_mul] at hu ⊢
  have e1 : ∏ i, (u - g * z i) = g ^ d * ∏ i, (u / g - z i) := by
    rw [show g ^ d = ∏ _i : Fin d, g by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    field_simp
  rw [e1, hu, mul_add, Finset.mul_sum, ← mul_pow, mul_div_cancel₀ _ hg]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  rw [show g ^ d = g ^ (d - l) * g ^ l by rw [← pow_add, Nat.sub_add_cancel hl.le], div_pow]
  field_simp
section House
variable {X : ℕ} (scaleAux_6 : MaxDerivationCond) (hX : 2 ≤ X)
include scaleAux_6 hX
/-- 证明各复数值环同态下的模长界。 -/ theorem lmulAux {s a b : ℕ} {y : integralClosureIntermediateField s} (h : DerivationMvPolyCond X a y) (hab : a ≤ b) : DerivationMvPolyCond X b y :=
  (scaleAux_6 s X a b y 0 hX).1 h hab
/-- 证明各复数值环同态下的模长界。 -/ theorem maxAux_41 {s a b : ℕ} {y y' : integralClosureIntermediateField s} (h : DerivationMvPolyCond X a y) (h' : DerivationMvPolyCond X b y') :
    DerivationMvPolyCond X (max a b + 1) (y + y') :=
  (scaleAux_6 s X a b y y' hX).2.2.1 h h'
/-- 证明各复数值环同态下的模长界。 -/ theorem lmulAux_2 {s a b : ℕ} {y y' : integralClosureIntermediateField s} (h : DerivationMvPolyCond X a y) (h' : DerivationMvPolyCond X b y') : DerivationMvPolyCond X (a + b) (y * y') :=
  (scaleAux_6 s X a b y y' hX).2.2.2.1 h h'
/-- 证明各复数值环同态下的模长界。 -/ theorem mvPolyTotalDegreeC {s b : ℕ} (n : ℤ) (hn : n.natAbs ≤ X ^ b) : DerivationMvPolyCond X b (n : integralClosureIntermediateField s) := by
  have hS : MatDer X b (MvPolynomial.C n : mvPolyFractionRing_2 s) := by
    classical
    refine ⟨(MvPolynomial.totalDegree_C n).le.trans (Nat.zero_le _), ?_⟩
    by_cases h0 : n = 0
    · simp [supportCoeff, h0]
    · rw [supportCoeff, MvPolynomial.support_C]
      simp only [h0, ↓reduceIte, Finset.sum_singleton, MvPolynomial.coeff_C]
      exact hn
  simpa using (scaleAux_6 s X 0 b 0 0 hX).2.2.2.2.1 _ hS
/-- 证明各复数值环同态下的模长界。 -/ theorem derivationMvPoly_9 {s : ℕ} (j : Fin s) : DerivationMvPolyCond X 1 (derivationAux_4 (MvPolynomial.X j) : integralClosureIntermediateField s) := by
  have hS : MatDer X 1 (MvPolynomial.X j : mvPolyFractionRing_2 s) := by
    refine ⟨by simp, ?_⟩
    simp [supportCoeff, MvPolynomial.support_X]
    omega
  exact (scaleAux_6 s X 0 1 0 0 hX).2.2.2.2.1 _ hS
/-- 归纳得各复数值环同态下的模长界。 -/ theorem cardMembership_8 {s a : ℕ} {ι : Type*} (u : Finset ι) (f : ι → integralClosureIntermediateField s) (h : ∀ k ∈ u, DerivationMvPolyCond X a (f k)) :
    DerivationMvPolyCond X (a + u.card) (∑ k ∈ u, f k) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using mvPolyTotalDegreeC scaleAux_6 hX (s := s) (b := a) 0 (by simp)
  | insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine lmulAux scaleAux_6 hX (maxAux_41 scaleAux_6 hX (h i (by simp)) (ih fun k hk => h k (by simp [hk]))) ?_
    omega
end House
/-- 选取 y 使 q.IsRoot y。 -/ theorem evalEq_291 (injectiveAlgebraMap_25 : PolyMonicCond_4) {s : ℕ} (q : Polynomial (integralClosureIntermediateField s)) (χ : integralClosureIntermediateField s →+* ℂ) {c : ℂ}
    (hq : q.Monic) (hc : (q.map χ).IsRoot c) : ∃ y, q.IsRoot y ∧ χ y = c := by
  set l := ((q.map χ).roots).toList
  have hsplit : q.map χ = ∏ k : Fin l.length, (X - C l[k.1]) := by
    rw [Fin.prod_univ_fun_getElem l (fun z => X - C z), ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.map χ) IsAlgClosed.card_roots_eq_natDegree).symm
  obtain ⟨y, hy, hyc⟩ := injectiveAlgebraMap_25 s l.length q χ (fun k => l[k.1]) hq hsplit
  have hmem : c ∈ l := by
    rw [Multiset.mem_toList, mem_roots (hq.map χ).ne_zero]; exact hc
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 hmem
  refine ⟨y k, ?_, by rw [hyc]; exact hk⟩
  rw [hy, IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
/-- 估计 arithmeticSubmodMatrix_54 k b 的上界。 -/ theorem addBound_539 (k j b : ℕ) : arithmeticSubmodMatrix_54 k b ≤ arithmeticSubmodMatrix_54 (k + j) b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (by rw [← add_assoc, addEqPow_50]; exact Nat.lt_two_pow_self.le)
/-- 证明左端非零。 -/ theorem valueNeZero_501 {s : ℕ} {n : ℤ} (hn : n ≠ 0) : (n : algebraicClosureIntegralClosure s) ≠ 0 := by
  have h : (n : algebraicClosureIntegralClosure s) = algebraMap (fractionRingAlgClosure s) (algebraicClosureIntegralClosure s) (algebraMap (mvPolyFractionRing_2 s) (fractionRingAlgClosure s) (MvPolynomial.C n)) := by
    simp
  rw [h]
  refine (map_ne_zero_iff _ (algebraMap (fractionRingAlgClosure s) (algebraicClosureIntegralClosure s)).injective).2
    ((map_ne_zero_iff _ (IsFractionRing.injective (mvPolyFractionRing_2 s) (fractionRingAlgClosure s))).2 ?_)
  exact (map_ne_zero_iff _ (MvPolynomial.C_injective (Fin s) ℤ)).2 hn
/-- 证明 b + 2 ≤ 4 * (b + 1) ^ 2 等条件。 -/ theorem addLePow_114 (b : ℕ) : b + 2 ≤ 4 * (b + 1) ^ 2 ∧ b * b + 3 * b + 3 ≤ 4 * (b + 1) ^ 2 :=
  ⟨by nlinarith, by nlinarith⟩
end HEfinHouseTheory
open HEfinHouseTheory
set_option synthInstance.maxHeartbeats 100000 in
/-- 证明条件 HermiteCondFramesCond。 -/ theorem scaleLmulCharpoly : HermiteCondFramesCond := by
  intro scaleAux_5 scaleAux_6 computableAux_142 injectiveAlgebraMap_25 pr32 G _ hDetEqBy N b s r d F _ _ x₀ S σ hfin hsr hd hX hdb
  classical
  have hb : 1 ≤ b := by omega
  set g₀ : ℤ := S.scale with hg₀
  have hg0 : g₀ ≠ 0 := S.hScaleDistinct.1
  set w : Fin s ⊕ Fin r → ℚ := fun k => ∑ l, (S.left k l : ℚ) * lmulCharpoly d x₀ l with hw
  obtain ⟨χ, hχ⟩ := scaleAux_5 s (fun j => (S.imEqLm j : ℂ))
  have hDerivationEqAlgebraMap : χ.comp derivationAux_4 = (algebraMap ℚ ℂ).comp (MvPolynomial.aeval S.imEqLm).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · intro j; simp [hχ]
  have hlift : ∀ i : Fin r, ∃ y : integralClosureIntermediateField s, ((S.eqn i).map derivationAux_4).IsRoot y ∧
      χ y = algebraMap ℚ ℂ (g₀ * w (.inr i)) := by
    intro i
    refine evalEq_291 injectiveAlgebraMap_25 _ χ ((S.eqnMonic i).1.map _) ?_
    have h0 := congrArg (algebraMap ℚ ℂ) (S.eqnMonic i).2.2
    rw [map_zero, hom_eval₂] at h0
    rw [Polynomial.map_map, hDerivationEqAlgebraMap, IsRoot, eval_map]
    exact h0
  choose t' hliftAux_12 hliftAux_9 using hlift
  have hAddEq_451 : ∀ i, DerivationMvPolyCond N (b + 1) (t' i) := fun i =>
    computableAux_142 N b s _ _ hX ((S.eqnMonic i).1.map _)
      (fun k => by rw [coeff_map]; exact (scaleAux_6 s N 0 b 0 0 hX).2.2.2.2.1 _ ((S.eqnMonic i).2.1.2 k)) (hliftAux_12 i)
  set v : Fin s ⊕ Fin r → integralClosureIntermediateField s := Sum.elim (fun j => (g₀ : integralClosureIntermediateField s) * derivationAux_4 (MvPolynomial.X j)) t' with hvAux
  have hAlgebraMapEq_77 : ∀ k, χ (v k) = algebraMap ℚ ℂ (g₀ * w k) := by
    rintro (j | i)
    · simp [hvAux, hχ, hw, MvPIsLeft.imEqLm]
    · exact hliftAux_9 i
  have hAddEqBy_138 : ∀ k, DerivationMvPolyCond N (b + 1) (v k) := by
    rintro (j | i)
    · simpa [hvAux] using lmulAux_2 scaleAux_6 hX (mvPolyTotalDegreeC scaleAux_6 hX (s := s) (b := b) g₀ S.hScaleDistinct.2) (derivationMvPoly_9 scaleAux_6 hX j)
    · exact hAddEq_451 i
  set A : Fin d → integralClosureIntermediateField s := fun l => ∑ k, (S.right l k : integralClosureIntermediateField s) * v k with hA
  have hAlgebraMapEq_222 : ∀ l, χ (A l) = algebraMap ℚ ℂ (g₀ * lmulCharpoly d x₀ l) := by
    intro l
    have hMulEqMulAssoc : ∀ m, ∑ k, (S.right l k : ℚ) * S.left k m = if l = m then 1 else 0 := by
      intro m
      have h := congrFun (congrFun S.inv.2.1 l) m
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact_mod_cast h
    have key : ∑ k, (S.right l k : ℚ) * (g₀ * w k) = g₀ * lmulCharpoly d x₀ l := by
      calc ∑ k, (S.right l k : ℚ) * (g₀ * w k) = ∑ k, ∑ m, (g₀ : ℚ) * ((S.right l k : ℚ) * S.left k m) * lmulCharpoly d x₀ m := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [hw, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            ring
        _ = ∑ m, (g₀ : ℚ) * (∑ k, (S.right l k : ℚ) * S.left k m) * lmulCharpoly d x₀ m := by
            rw [Finset.sum_comm]; simp only [Finset.mul_sum, Finset.sum_mul]
        _ = g₀ * lmulCharpoly d x₀ l := by simp [hMulEqMulAssoc]
    rw [← key]
    simp [hA, hAlgebraMapEq_77]
  have hAddEqBy_194 : ∀ l, DerivationMvPolyCond N (3 * b + 1) (A l) := by
    intro l
    have h := cardMembership_8 scaleAux_6 hX (a := b + (b + 1)) Finset.univ (fun k => (S.right l k : integralClosureIntermediateField s) * v k) fun k _ =>
      lmulAux_2 scaleAux_6 hX (mvPolyTotalDegreeC scaleAux_6 hX (s := s) (b := b) _ (S.inv.2.2.2 l k)) (hAddEqBy_138 k)
    refine lmulAux scaleAux_6 hX h ?_
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  set cN : ℕ → integralClosureIntermediateField s := fun l => if h : l < d then (g₀ : integralClosureIntermediateField s) ^ (d - 1 - l) * A ⟨l, h⟩ else 0 with cardAux_126
  set q : Polynomial (integralClosureIntermediateField s) := X ^ d + ∑ l ∈ Finset.range d, C (cN l) * X ^ l with circleMapAux_6
  have hq : q.Monic := sumMemRange_19 d cN
  have hAddEqBy_140 : ∀ l, DerivationMvPolyCond N (b * b + 3 * b + 1) (cN l) := by
    intro l
    by_cases hl : l < d
    · have hpowA : DerivationMvPolyCond N (b * b) (((g₀ ^ (d - 1 - l) : ℤ)) : integralClosureIntermediateField s) := by
        refine mvPolyTotalDegreeC scaleAux_6 hX _ ?_
        rw [Int.natAbs_pow, pow_mul]
        exact (Nat.pow_le_pow_left S.hScaleDistinct.2 _).trans
          (Nat.pow_le_pow_right (by positivity) (by omega))
      have h := lmulAux_2 scaleAux_6 hX hpowA (hAddEqBy_194 ⟨l, hl⟩)
      simp only [cardAux_126, hl, ↓reduceDIte]
      push_cast at h
      exact lmulAux scaleAux_6 hX h (by omega)
    · simp only [cardAux_126, hl, ↓reduceDIte]
      simpa using mvPolyTotalDegreeC scaleAux_6 hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
  have hCoeffEqBy_17 : ∀ k, DerivationMvPolyCond N (b * b + 3 * b + 2) (q.coeff k) := by
    intro k
    rw [circleMapAux_6, rangeEqAdd_28]
    have h1 : DerivationMvPolyCond N (b * b + 3 * b + 1) (if k = d then (1 : integralClosureIntermediateField s) else 0) := by
      split_ifs
      · simpa using mvPolyTotalDegreeC scaleAux_6 hX (s := s) (b := b * b + 3 * b + 1) 1 (by simp; exact Nat.one_le_pow _ _ (by omega))
      · simpa using mvPolyTotalDegreeC scaleAux_6 hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
    have h2 : DerivationMvPolyCond N (b * b + 3 * b + 1) (if k < d then cN k else 0) := by
      split_ifs
      · exact hAddEqBy_140 k
      · simpa using mvPolyTotalDegreeC scaleAux_6 hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
    simpa using maxAux_41 scaleAux_6 hX h1 h2
  set P := (Algebra.lmul ℚ F x₀).charpoly with lmulCharpoly_5
  have hPdeg : (P.map (algebraMap ℚ ℂ)).natDegree = d := by
    rw [(LinearMap.charpoly_monic _).natDegree_map, LinearMap.charpoly_natDegree, hfin]
  have hAevalEq_9 : ∏ i, (X - C (σ i x₀)) = X ^ d + ∑ l ∈ Finset.range d, C (algebraMap ℚ ℂ (P.coeff l)) * X ^ l := by
    rw [← lmulEqProd x₀ σ]
    conv_lhs => rw [((LinearMap.charpoly_monic _).map (algebraMap ℚ ℂ)).as_sum, hPdeg]
    simp only [coeff_map]
    rfl
  have hProdEq_10 : q.map χ = ∏ i, (X - C ((g₀ : ℂ) * σ i x₀)) := by
    rw [prodEqRange_3 (Int.cast_ne_zero.2 hg0) _ _ hAevalEq_9, circleMapAux_6]
    simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum, Polynomial.map_mul, map_C]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    congr 2
    simp only [cardAux_126, hl, ↓reduceDIte, map_mul, map_pow, map_intCast, hAlgebraMapEq_222]
    rw [show d - l = d - 1 - l + 1 by omega, pow_succ]
    simp only [lmulCharpoly, lmulCharpoly_5]
    ring
  obtain ⟨y, hqyImpl, hScale_3⟩ := injectiveAlgebraMap_25 s d q χ (fun i => (g₀ : ℂ) * σ i x₀) hq hProdEq_10
  have hMinpolyEqBy_2 : ∀ i, q.IsRoot (y i) := fun i => by
    rw [hqyImpl, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hAddEq_311 : ∀ i, DerivationMvPolyCond N (b * b + 3 * b + 3) (y i) := fun i => computableAux_142 N _ s q (y i) hX hq hCoeffEqBy_17 (hMinpolyEqBy_2 i)
  have hfac : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  have hprim := Complex.isPrimitiveRoot_exp d.factorial hfac
  obtain ⟨ζ, hIsAlgClosedExistsRoot, hDown⟩ := evalEq_291 injectiveAlgebraMap_25 (X ^ d.factorial - C (1 : integralClosureIntermediateField s)) χ (monic_X_pow_sub_C _ hfac)
    (c := Complex.exp (2 * Real.pi * Complex.I / d.factorial)) (by simp [hprim.pow_eq_one])
  have hFactorialEq_14 : ζ ^ d.factorial = 1 := by
    simpa [sub_eq_zero] using hIsAlgClosedExistsRoot
  have hByEq_366 : DerivationMvPolyCond N 2 ζ := by
    refine computableAux_142 N 1 s _ ζ hX (monic_X_pow_sub_C _ hfac) (fun k => ?_) hIsAlgClosedExistsRoot
    rw [coeff_sub, sub_eq_add_neg]
    have h0 : ∀ p : Prop, [Decidable p] → DerivationMvPolyCond N 0 (if p then (1 : integralClosureIntermediateField s) else 0) := by
      intro p _
      split_ifs
      · simpa using mvPolyTotalDegreeC scaleAux_6 hX (s := s) (b := 0) 1 (by simp)
      · simpa using mvPolyTotalDegreeC scaleAux_6 hX (s := s) (b := 0) 0 (by simp)
    have h1 := maxAux_41 scaleAux_6 hX (h0 (k = d.factorial)) ((scaleAux_6 s N 0 0 _ 0 hX).2.1 (h0 (k = 0)))
    rw [coeff_X_pow, coeff_C]
    simpa [eq_comm] using h1
  set K := fractionRingAlgClosure s
  have hint : ∀ z : integralClosureIntermediateField s, IsIntegral K (z : algebraicClosureIntegralClosure s) := fun z => z.2.tower_top
  set E := adjoin K ((Finset.univ.image fun i => (t' i : algebraicClosureIntegralClosure s) : Finset _) : Set (algebraicClosureIntegralClosure s)) with hE
  have hEfin : FiniteDimensional K E := finiteDimensional_adjoin fun x hx => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact hint _
  have hMinpolyEqBy_6 : ∀ i, (minpoly K (t' i : algebraicClosureIntegralClosure s)).natDegree ≤ b := by
    intro i
    have hm := (S.eqnMonic i).1.map (algebraMap (mvPolyFractionRing_2 s) K)
    refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K _ hm.ne_zero ?_)).trans
      (natDegree_map_le.trans (S.eqnMonic i).2.1.1)
    have h := hliftAux_12 i
    rw [IsRoot, eval_map_algebraMap] at h
    rw [aeval_map_algebraMap, show (t' i : algebraicClosureIntegralClosure s) = (integralClosureIntermediateField s).val (t' i) from rfl, aeval_algHom_apply, h, map_zero]
  have hFinrankEqBy_6 : finrank K E ≤ b ^ b := by
    refine (finrankLeMinpoly_4 _ fun x hx => ?_).trans ((Finset.prod_le_pow_card _ _ _ fun x hx => ?_).trans
      (Nat.pow_le_pow_right hb (Finset.card_image_le.trans (by simp; omega))))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hint _
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hMinpolyEqBy_6 i
  set R : Subring (integralClosureIntermediateField s) := E.toSubalgebra.toSubring.comap (integralClosureIntermediateField s).val.toRingHom
  have aevalPderiv_4 : ∀ k, v k ∈ R := by
    rintro (j | i)
    · refine R.mul_mem (intCast_mem R _) ?_
      show ((derivationAux_4 (MvPolynomial.X j) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) ∈ E
      rw [show ((derivationAux_4 (MvPolynomial.X j) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) =
        algebraMap K (algebraicClosureIntegralClosure s) (algebraMap (mvPolyFractionRing_2 s) K (MvPolynomial.X j)) from
        (IsScalarTower.algebraMap_apply (mvPolyFractionRing_2 s) K (algebraicClosureIntegralClosure s) _)]
      exact E.algebraMap_mem _
    · show (t' i : algebraicClosureIntegralClosure s) ∈ E
      exact subset_adjoin K _ (by simp)
  have hByEq_602 : ∀ l, cN l ∈ R := by
    intro l
    by_cases hl : l < d
    · simp only [cardAux_126, hl, ↓reduceDIte, hA]
      exact R.mul_mem (R.pow_mem (intCast_mem R _) _) (R.sum_mem fun k _ => R.mul_mem (intCast_mem R _) (aevalPderiv_4 k))
    · simp only [cardAux_126, hl, ↓reduceDIte]
      exact R.zero_mem
  have hMinpolyEqBy_5 : ∀ i, (minpoly K (y i : algebraicClosureIntegralClosure s)).natDegree ≤ b ^ b * b := by
    intro i
    have hlifts : q.map (algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s)) ∈ lifts (algebraMap E (algebraicClosureIntegralClosure s)) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      rw [coeff_map, circleMapAux_6, rangeEqAdd_28]
      have hmem : (if n = d then (1 : integralClosureIntermediateField s) else 0) + (if n < d then cN n else 0) ∈ R := by
        refine R.add_mem ?_ ?_ <;> split_ifs
        exacts [R.one_mem, R.zero_mem, hByEq_602 n, R.zero_mem]
      exact ⟨⟨_, hmem⟩, rfl⟩
    obtain ⟨p, hMaximalIdealEq_2, hpdeg, hHpdegLiftsAndNatDegreeEqAndMonic⟩ := lifts_and_natDegree_eq_and_monic hlifts (hq.map _)
    have hPolyIntegral : q.natDegree = d := by
      rw [hqyImpl, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
    have hpe : aeval (y i : algebraicClosureIntegralClosure s) p = 0 := by
      rw [aeval_def, ← eval_map, hMaximalIdealEq_2, eval_map,
        show (y i : algebraicClosureIntegralClosure s) = algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s) (y i) from rfl, eval₂_at_apply, (hMinpolyEqBy_2 i).eq_zero,
        map_zero]
    refine (minpolyBound_2 E hHpdegLiftsAndNatDegreeEqAndMonic.ne_zero hpe).trans ?_
    rw [hpdeg, (hq.natDegree_map _), hPolyIntegral]
    exact Nat.mul_le_mul hFinrankEqBy_6 hdb
  have hMinpolyEqBy_8 : (minpoly K (ζ : algebraicClosureIntegralClosure s)).natDegree ≤ b ^ b := by
    have hm : (X ^ d.factorial - C (1 : K)).Monic := monic_X_pow_sub_C _ hfac
    refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K _ hm.ne_zero ?_)).trans ?_
    · have h : ((ζ : algebraicClosureIntegralClosure s)) ^ d.factorial = 1 := by
        rw [← SubmonoidClass.coe_pow, hFactorialEq_14]; rfl
      simp [h]
    · rw [natDegree_X_pow_sub_C]
      exact d.factorial_le_pow.trans ((Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb))
  set inrLeVal : Fin (d + 1) → integralClosureIntermediateField s := Fin.snoc (α := fun _ => integralClosureIntermediateField s) y ζ with hgvImpl
  have hMinpolyEqBy_11 : ∀ k, (minpoly K (inrLeVal k : algebraicClosureIntegralClosure s)).natDegree ≤ b ^ b * b * b ^ b := by
    intro k
    induction k using Fin.lastCases with
    | last => simp only [hgvImpl, Fin.snoc_last]; exact hMinpolyEqBy_8.trans (Nat.le_mul_of_pos_left _ (by positivity))
    | cast i => simp only [hgvImpl, Fin.snoc_castSucc]; exact (hMinpolyEqBy_5 i).trans (Nat.le_mul_of_pos_right _ (by positivity))
  set b' := arithmeticSubmodMatrix_54 5 b - 1 with hb'
  have hMap_7 : arithmeticSubmodMatrix_54 2 b ≤ arithmeticSubmodMatrix_54 4 b := addBound_539 2 2 b
  have hsq : 4 * (b + 1) ^ 2 ≤ b' := xLeSub ((powBoundAux_1032 b).trans hMap_7)
  obtain ⟨hsq1, hsq2⟩ := addLePow_114 b
  have hrank : finrank K (adjoin K (Set.range fun k => (inrLeVal k : algebraicClosureIntegralClosure s))) ≤ b' := by
    have hT : Set.range (fun k => (inrLeVal k : algebraicClosureIntegralClosure s)) = ↑(Finset.univ.image fun k => (inrLeVal k : algebraicClosureIntegralClosure s)) := by simp
    rw [hT]
    refine (finrankLeMinpoly_4 _ fun x hx => ?_).trans
      ((Finset.prod_le_pow_card _ _ (b ^ b * b * b ^ b) fun x hx => ?_).trans ?_)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hint _
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hMinpolyEqBy_11 i
    · calc (b ^ b * b * b ^ b) ^ (Finset.univ.image fun k => (inrLeVal k : algebraicClosureIntegralClosure s)).card ≤ (b ^ b * b * b ^ b) ^ (d + 1) :=
            pow_le_pow_right₀ (Nat.one_le_iff_ne_zero.2 (by positivity)) (Finset.card_image_le.trans (by simp))
        _ ≤ b' := ?_
      refine xLeSub (le_trans ?_ (powBoundAux_1630 b))
      rw [show b ^ b * b * b ^ b = b ^ (2 * b + 1) by ring, ← pow_mul]
      exact Nat.pow_le_pow_right hb (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨Θ, hFramesMonotone_3, hFramesMonotone_2, hFramesMonotone⟩ := pr32 framesAux_6 (monotoneAux_89 3) (fun _ => le_rfl) N b' s (d + 1) inrLeVal hX
    (by omega) (fun k => by
      induction k using Fin.lastCases with
      | last => simp only [hgvImpl, Fin.snoc_last]; exact lmulAux scaleAux_6 hX hByEq_366 (by omega)
      | cast i => simp only [hgvImpl, Fin.snoc_castSucc]; exact lmulAux scaleAux_6 hX (hAddEq_311 i) (by omega)) hrank
  rw [subEq_200] at hFramesMonotone_3
  have hSubLeEq_2 : b' ≤ G b := (Nat.sub_le _ _).trans ((addBound_539 5 3 b).trans (hDetEqBy b))
  have hbG : b ≤ G b := le_trans (by omega) hSubLeEq_2
  refine ⟨⟨Θ, ⟨lmulAux scaleAux_6 hX hFramesMonotone_3 (hDetEqBy b), hFramesMonotone_2.trans hSubLeEq_2⟩, χ, hχ, g₀,
    ⟨hg0, S.hScaleDistinct.2.trans (Nat.pow_le_pow_right (by omega) hbG)⟩, y,
    fun i => ⟨by have h := hFramesMonotone (Fin.castSucc i); simp only [hgvImpl, Fin.snoc_castSucc] at h; exact h, lmulAux scaleAux_6 hX (hAddEq_311 i) (by omega), hScale_3 i⟩,
    ζ, ⟨by have h := hFramesMonotone (Fin.last d); simp only [hgvImpl, Fin.snoc_last] at h; exact h, hFactorialEq_14, by rw [hDown]; exact hprim⟩, fun j => ?_⟩⟩
  set ι := algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s) with hι
  have maxAux_7 : ((g₀ : ℤ) : algebraicClosureIntegralClosure s) ≠ 0 := valueNeZero_501 hg0
  have hqCImpl : ∏ i, (X - C (ι (y i))) = X ^ d + ∑ l ∈ Finset.range d, C (ι (cN l)) * X ^ l := by
    have h := congrArg (Polynomial.map ι) hqyImpl
    rw [circleMapAux_6] at h
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_sum, Polynomial.map_mul] at h
    exact h.symm
  set x : Fin d → algebraicClosureIntegralClosure s := fun i => ((g₀ : ℤ) : algebraicClosureIntegralClosure s)⁻¹ * ι (y i) with gramSchmidtNormedAux
  have hx := prodEqRange_3 (inv_ne_zero maxAux_7) (fun i => ι (y i)) (fun l => ι (cN l)) hqCImpl
  have hcoefA : ∀ l : Fin d, (∏ i, (X - C (x i))).coeff l = ι (A l) / (g₀ : algebraicClosureIntegralClosure s) := by
    intro l
    rw [hx, rangeEqAdd_28]
    simp only [l.2, l.2.ne, ↓reduceIte, ↓reduceDIte, cardAux_126, zero_add, map_mul, map_pow, map_intCast, Fin.eta]
    rw [show d - l = d - 1 - l + 1 by omega, pow_succ]
    field_simp
    rw [← mul_pow, one_div, inv_mul_cancel₀ maxAux_7, one_pow, one_mul]
  have hCoeffEq_53 : ∀ l : Fin d, (∏ i, (X - C (x i))).coeff l =
      (-1) ^ (d - l) * MvPolynomial.aeval x (MvPolynomial.esymm (Fin d) ℤ (d - l)) := by
    intro l
    have hp : ∏ i, (X - C (x i)) = ((Finset.univ.val.map x).map fun t => X - C t).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    have hcard : Multiset.card (Finset.univ.val.map x) = d := by simp
    rw [hp, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact l.2.le), hcard, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have hmat : ∑ l, (S.left (.inl j) l : algebraicClosureIntegralClosure s) * ι (A l) = (g₀ : algebraicClosureIntegralClosure s) * ι (derivationAux_4 (MvPolynomial.X j)) := by
    have indepAux_39 : ∀ k, ∑ l, (S.left (.inl j) l : integralClosureIntermediateField s) * S.right l k = if Sum.inl j = k then 1 else 0 := by
      intro k
      have h := congrFun (congrFun S.inv.1 (.inl j)) k
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact_mod_cast h
    have h : ∑ l, (S.left (.inl j) l : integralClosureIntermediateField s) * A l = (g₀ : integralClosureIntermediateField s) * derivationAux_4 (MvPolynomial.X j) := by
      simp only [hA, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, indepAux_39]
      simp [hvAux]
    simpa [map_sum, map_mul, map_intCast] using congrArg ι h
  refine ⟨∑ l : Fin d, MvPolynomial.C (S.left (.inl j) l * (-1) ^ (d - (l : ℕ))) *
    MvPolynomial.esymm (Fin d) ℤ (d - l), ?_⟩
  have hLmul_4 : (fun i => (y i : algebraicClosureIntegralClosure s) / (g₀ : algebraicClosureIntegralClosure s)) = x := funext fun i => by
    simp [gramSchmidtNormedAux, hι, div_eq_inv_mul]
  rw [hLmul_4]
  simp only [map_sum, map_mul, map_intCast, map_pow, map_neg, map_one, eq_intCast]
  calc ∑ l : Fin d, (S.left (.inl j) l : algebraicClosureIntegralClosure s) * (-1) ^ (d - (l : ℕ)) *
        MvPolynomial.aeval x (MvPolynomial.esymm (Fin d) ℤ (d - l))
      = ∑ l : Fin d, (S.left (.inl j) l : algebraicClosureIntegralClosure s) * (ι (A l) / (g₀ : algebraicClosureIntegralClosure s)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_assoc, ← hCoeffEq_53, hcoefA]
    _ = (derivationAux_4 (MvPolynomial.X j) : algebraicClosureIntegralClosure s) := by
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div, hmat, mul_div_cancel_left₀ _ maxAux_7]
        rfl
end Arithmetic.submoduleMatrix.ExplicitInequalities
end
end

/- P.M66164 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.PolynomialElimination
open MvPolynomial AbcStatement Arithmetic.V.EffectiveForm
open Fintype (card)
namespace ArithCond_570
/-- 估计 (e + 1) * (1 + S + M * L) 的上界。 -/ theorem addLePow_144 {e M S L : ℝ} (hM0Aux : 0 ≤ M) (hM : M + 2 ≤ e) (hL0Aux : 0 ≤ L) (hL : L ≤ e - 1)
    (hS : 0 ≤ S) : (e + 1) * (1 + S + M * L) ≤ e ^ 3 * (1 + S) := by
  have hML : M * L ≤ (e - 2) * (e - 1) := mul_le_mul (by linarith) hL hL0Aux (by linarith)
  have toIntegerAux : (e + 1) * (1 + M * L) ≤ e ^ 3 := by nlinarith
  have hprodA : 0 ≤ (e + 1) * (M * L) * S := mul_nonneg (mul_nonneg (by linarith) (mul_nonneg hM0Aux hL0Aux)) hS
  calc (e + 1) * (1 + S + M * L) ≤ (e + 1) * (1 + M * L) * (1 + S) := by nlinarith
    _ ≤ e ^ 3 * (1 + S) := mul_le_mul_of_nonneg_right toIntegerAux (by linarith)
/-- 证明 ht x 非负。 -/ theorem valNonneg2 {E : Type} [Field E] [NumberField E] (x : E) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 证明 ht (n : E) ≤ Real.log e。 -/ theorem logBound_10 {E : Type} [Field E] [NumberField E] {n e : ℕ} (hn : n ≤ e) : ht (n : E) ≤ Real.log e := by
  rw [← map_natCast (algebraMap ℚ E), Corollaries.algebraMapEq_10]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa [ht] using Real.log_natCast_nonneg e
  · have : NeZero n := ⟨hpos.ne'⟩
    rw [ht, Rat.logHeight₁_natCast, Module.finrank_self, Nat.cast_one, div_one]
    exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn)
/-- 估计 M + 2 的上界。 -/ theorem addLeArith_4 (M g : ℕ) : M + 2 ≤ Arithmetic.PolynomialElimination.arithmeticAux_13 M g :=
  (by omega : M + 2 ≤ g + M + 3).trans (Nat.le_self_pow (by positivity) _)
end ArithCond_570
open ArithCond_570 in
/-- 证明条件 ArithCond_570。 -/ theorem arithmeticCond_61 : ArithCond_570 := by
  classical
  intro polynomialPadicAlgCl_2 oneLeExpExp γ ι κ F _ _ _ _ _ M g Y c hM hY aevalElim_16
  obtain ⟨y, n, P, hy, hl⟩ := polynomialPadicAlgCl_2 γ ι κ F M g Y c hM hY aevalElim_16
  have he2Impl := addLeArith_4 M g
  set e := Arithmetic.PolynomialElimination.arithmeticAux_13 M g
  have hdegAux : ∀ l, IsIntegral F (y l) ∧ (minpoly F (y l)).natDegree ≤ e := by
    intro l
    refine ⟨Algebra.IsIntegral.isIntegral _, ?_⟩
    obtain ⟨-, h | ⟨hPdeg, -, hNeA, htRank⟩⟩ := hl l
    · rw [h, ← map_natCast (algebraMap F (AlgebraicClosure F)), minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C]
      omega
    · exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F (y l) hNeA htRank)).trans
        ((Polynomial.natDegree_map_le).trans hPdeg)
  set K := IntermediateField.adjoin F (Set.range y) with hK
  have hint : ∀ x ∈ Set.range y, IsIntegral F x := by
    rintro _ ⟨l, rfl⟩
    exact (hdegAux l).1
  have : FiniteDimensional F K := IntermediateField.finiteDimensional_adjoin hint
  have : NumberField K := NumberField.of_module_finite F K
  have hrank : Module.finrank F K ≤ e ^ M := by
    have hs : Set.range y = ((Finset.univ.image y : Finset _) : Set (AlgebraicClosure F)) := by simp
    rw [hK, hs]
    refine (Arithmetic.submoduleMatrix.ExplicitInequalities.HEfinHouseTheory.finrankLeMinpoly_4 _ fun x hx => ?_).trans
      ((Finset.prod_le_pow_card _ _ e fun x hx => ?_).trans
        (Nat.pow_le_pow_right (by omega) (Finset.card_image_le.trans (by rw [Finset.card_univ]; exact hM))))
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact (hdegAux l).1
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact (hdegAux l).2
  let z : ι → K := fun l => ⟨y l, IntermediateField.subset_adjoin F _ ⟨l, rfl⟩⟩
  have hz : ∀ l, algebraMap K (AlgebraicClosure F) (z l) = y l := fun l => rfl
  have hvalAux : ∀ p : MvPolynomial (γ ⊕ ι) ℤ, algebraMap K (AlgebraicClosure F)
      (aeval (Sum.elim (algebraMap F K ∘ c) z) p) = aeval (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) y) p := by
    intro p
    rw [← MvPolynomial.aeval_algebraMap_apply]
    congr 2
    funext j
    rcases j with j | l <;> rfl
  set S := ∑ j, ht (c j)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => valNonneg2 _
  have hLogNonneg : 0 ≤ Real.log e := Real.log_natCast_nonneg e
  have hLogEq_38 : Real.log e ≤ e - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < e))
  have hM2 : (M : ℝ) + 2 ≤ e := by exact_mod_cast he2Impl
  have hfinalImpl := addLePow_144 (Nat.cast_nonneg M) hM2 hLogNonneg hLogEq_38 hS0
  refine ⟨K, inferInstance, inferInstance, inferInstance, z, hrank, fun l => ?_, fun i => ?_⟩
  · obtain ⟨hnl, h | ⟨-, hPb, hNeA, htRank⟩⟩ := hl l
    · have hzlImpl : z l = (n l : K) := Subtype.ext (by simpa using h)
      rw [hzlImpl]
      have he1 : (1 : ℝ) ≤ e := by linarith
      calc ht (n l : K) ≤ Real.log e := logBound_10 hnl
        _ ≤ e := by linarith
        _ ≤ e ^ 3 := le_self_pow₀ he1 (by norm_num)
        _ ≤ e ^ 3 * (1 + S) := le_mul_of_one_le_right (by positivity) (by linarith)
    · set c' : γ ⊕ ι → K := Sum.elim (algebraMap F K ∘ c) fun i => (n i : K) with hc'
      have hmapAux : (P l).map (aeval c').toRingHom =
          ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom).map (algebraMap F K) := by
        rw [Polynomial.map_map]
        congr 1
        apply RingHom.ext
        intro p
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom]
        rw [← MvPolynomial.aeval_algebraMap_apply]
        congr 2
        funext j
        rcases j with j | i <;> simp [hc']
      have hne' := Polynomial.map_ne_zero (f := algebraMap F K) hNeA
      rw [← hmapAux] at hne'
      have hMvPolyEq_3 : Polynomial.eval (z l)
          (((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom).map (algebraMap F K)) = 0 := by
        rw [Polynomial.eval_map_algebraMap]
        apply (algebraMap K (AlgebraicClosure F)).injective
        rw [← Polynomial.aeval_algebraMap_apply, hz, map_zero]
        exact htRank
      rw [← hmapAux] at hMvPolyEq_3
      have hb := oneLeExpExp (γ ⊕ ι) K e (P l) c' (z l) hPb hne' hMvPolyEq_3
      have hsum : ∑ j, ht (c' j) ≤ S + M * Real.log e := by
        rw [Fintype.sum_sum_type]
        simp only [hc', Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Corollaries.algebraMapEq_10]
        have hn : ∑ i, ht (n i : K) ≤ ∑ _i : ι, Real.log e :=
          Finset.sum_le_sum fun i _ => logBound_10 (hl i).1
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hn
        have hcard : (card ι : ℝ) ≤ M := by exact_mod_cast hM
        nlinarith
      calc ht (z l) ≤ (e + 1) * (1 + ∑ j, ht (c' j)) := hb
        _ ≤ (e + 1) * (1 + S + M * Real.log e) := by
          have : (0 : ℝ) ≤ e + 1 := by positivity
          nlinarith
        _ ≤ e ^ 3 * (1 + S) := hfinalImpl
  · apply (algebraMap K (AlgebraicClosure F)).injective
    exact ((hvalAux (Y i)).trans (hy i)).trans (map_zero _).symm
end Arithmetic.Variants.TowerComparisons.SubEqCases.PolynomialElimination
end
end

/- P.M99353 -/
section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.PolynomialElimination
/-- 证明条件 LiftCond_19。 -/ theorem arithmeticLiftCond : Arithmetic.PolynomialElimination.LiftCond_19 :=
  fun hR => arithmeticCond_61 (hstepUniv (arithmeticCond_65 hR)) aevalToRingHom_6
end Arithmetic.Variants.TowerComparisons.SubEqCases.PolynomialElimination
end

/- P.M19078 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.ExplicitInequalities.CoprimeOrdComplOrdProjMulOrdComplTheory
open NumberField IsDedekindDomain Arithmetic.submoduleMatrix.Core
variable {L : Type} [Field L] [NumberField L]
/-- 给出 valIdL w (y * y') 的等价表达式。 -/ private theorem valuationEqEq_20 (w : PrA L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    valIdL w (y * y') = valIdL w y + valIdL w y' := by
  unfold valIdL
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hy')]
  ring
/-- 给出 valIdL w (y / y') 的等价表达式。 -/ private theorem valuationEqEq_21 (w : PrA L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    valIdL w (y / y') = valIdL w y - valIdL w y' := by
  have h := valuationEqEq_20 w (div_ne_zero hy hy') hy'
  rw [div_mul_cancel₀ y hy'] at h
  omega
/-- 证明 valIdL w (y ^ n) = n * valIdL w y。 -/ private theorem valuationEqEq_19 (w : PrA L) (y : L) (n : ℕ) : valIdL w (y ^ n) = n * valIdL w y := by
  unfold valIdL
  rw [map_pow, WithZero.log_pow]
  ring
/-- 证明 valIdL w (-y) = valIdL w y。 -/ private theorem valuationEqEq_26 (w : PrA L) (y : L) : valIdL w (-y) = valIdL w y := by
  unfold valIdL
  rw [Valuation.map_neg]
/-- 证明关于赋值的条件。 -/ private theorem valuationIffValEq_2 (w : PrA L) {y : L} (hy : y ≠ 0) :
    (w.valuation L y ≤ 1 ↔ 0 ≤ valIdL w y) ∧ (w.valuation L y = 1 ↔ valIdL w y = 0) := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold valIdL
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_le_exp]
    constructor <;> intro h <;> omega
  · constructor
    · intro h1
      simp [h1]
    · intro h0
      rw [← he, show WithZero.log (w.valuation L y) = 0 by omega, WithZero.exp_zero]
/-- 证明 valIdL w (q : L) 为正。 -/ private theorem valuationEqPos_2 {w : PrA L} {q : ℕ} (hw : Over w q) : 0 < valIdL w (q : L) := by
  have hq0Aux : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    have h : w.valuation L (algebraMap (𝓞 L) L (q : 𝓞 L)) < 1 := (w.valuation_lt_one_iff_mem _).2 hw.2
    simpa using h
  have h := valuationIffValEq_2 w hq0Aux
  have h1 := h.1.1 hlt.le
  have h2 : valIdL w (q : L) ≠ 0 := fun h0 => hlt.ne (h.2.2 h0)
  omega
/-- 证明 valIdL w (m : L) = 0。 -/ private theorem valuationEqEqZero {w : PrA L} {q : ℕ} (hw : Over w q) {m : ℕ} (hm : ¬ q ∣ m) :
    valIdL w (m : L) = 0 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero q)
  have hmem : (m : 𝓞 L) ∉ w.asIdeal := by
    intro hmem
    obtain ⟨a, b, hab⟩ :=
      (Nat.isCoprime_iff_coprime.2 (hw.1.coprime_iff_not_dvd.2 hm)).map (Int.castRingHom (𝓞 L))
    simp only [eq_intCast, Int.cast_natCast] at hab
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← hab]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ a hw.2) (Ideal.mul_mem_left _ b hmem)
  have h1 : w.valuation L (m : L) = 1 := by
    have hle : w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) ≤ 1 := w.valuation_le_one _
    have hnlt : ¬ w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) < 1 :=
      fun h => hmem ((w.valuation_lt_one_iff_mem _).1 h)
    simp only [map_natCast] at hle hnlt
    exact le_antisymm hle (not_lt.1 hnlt)
  exact (valuationIffValEq_2 w (Nat.cast_ne_zero.2 hm0)).2.1 h1
/-- 给出 valIdL w (n : L) 的等价表达式。 -/ private theorem valuationEqEqAsIdeal {w : PrA L} {q : ℕ} (hw : Over w q) {n : ℕ} (hn : n ≠ 0) :
    valIdL w (n : L) = multiplicity q n * valIdL w (q : L) := by
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n q
  have hPrimeNatAbs : ¬ q ∣ n / q ^ n.factorization q :=
    hw.1.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl hw.1 hn)
  have hm0 : ((n / q ^ n.factorization q : ℕ) : L) ≠ 0 := by
    refine Nat.cast_ne_zero.2 fun h => ?_
    rw [h] at hPrimeNatAbs
    exact hPrimeNatAbs (dvd_zero q)
  have hq0Aux : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  conv_lhs => rw [← hsplit]
  rw [Nat.cast_mul, Nat.cast_pow, valuationEqEq_20 w (pow_ne_zero _ hq0Aux) hm0, valuationEqEq_19,
    valuationEqEqZero hw hPrimeNatAbs, Nat.factorization_def n hw.1, add_zero]
/-- 给出 valIdL w (m : L) 的等价表达式。 -/ private theorem valuationEqEqPadicValInt {w : PrA L} {q : ℕ} (hw : Over w q) {m : ℤ} (hm : m ≠ 0) :
    valIdL w (m : L) = padicValInt q m * valIdL w (q : L) := by
  have key : valIdL w (m : L) = valIdL w (m.natAbs : L) := by
    rcases Int.natAbs_eq m with h | h
    · conv_lhs => rw [h]
      rw [Int.cast_natCast]
    · conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, valuationEqEq_26]
  rw [key, valuationEqEqAsIdeal hw (Int.natAbs_ne_zero.2 hm)]
  rfl
/-- 给出 valIdL w (a : L) 的等价表达式。 -/ private theorem valuationEqEqPadicValRat {w : PrA L} {q : ℕ} (hw : Over w q) {a : ℚ} (ha : a ≠ 0) :
    valIdL w (a : L) = padicValRat q a * valIdL w (q : L) := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  rw [Rat.cast_def, valuationEqEq_21 w (Int.cast_ne_zero.2 hnum) (Nat.cast_ne_zero.2 a.den_nz),
    valuationEqEqPadicValInt hw hnum, valuationEqEqAsIdeal hw a.den_nz, padicValRat]
  ring
end Arithmetic.submoduleMatrix.ExplicitInequalities.CoprimeOrdComplOrdProjMulOrdComplTheory
namespace Arithmetic.submoduleMatrix.ExplicitInequalities
open NumberField IsDedekindDomain Arithmetic.submoduleMatrix.Core CoprimeOrdComplOrdProjMulOrdComplTheory
/-- 证明条件 NumFieldOverCond_2。 -/ theorem arithmeticSubmodMatrix_35 : Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.NumFieldOverCond_2 := by
  intro L _ _ w q hw
  have hq : (0 : ℝ) < valIdL w (q : L) := Int.cast_pos.2 (valuationEqPos_2 hw)
  refine ⟨fun a ha => ?_, fun y y' hy hy' => ?_, fun y hy => ?_⟩
  · unfold pMemIdeal
    rw [valuationEqEqPadicValRat hw ha, Int.cast_mul, mul_div_assoc, div_self hq.ne', mul_one]
  · unfold pMemIdeal
    rw [valuationEqEq_20 w hy hy', Int.cast_add, add_div]
  · obtain ⟨h1, h2⟩ := valuationIffValEq_2 w hy
    unfold pMemIdeal
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · rw [le_div_iff₀ hq, zero_mul]
      constructor <;> intro h <;> exact_mod_cast h
    · rw [div_eq_zero_iff, or_iff_left hq.ne']
      constructor <;> intro h <;> exact_mod_cast h
end Arithmetic.submoduleMatrix.ExplicitInequalities
end
end

/- P.M96257 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
section initAux_5
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R]
omit hp in
/-- 证明关于维特向量的条件。 -/ private theorem wittVectorEqCoeff_7 (x : WittVector p R) (n i : ℕ) :
    (WittVector.init n x).coeff i = if i < n then x.coeff i else 0 := by
  simp [WittVector.init, WittVector.select, WittVector.coeff_mk]
/-- 给出 WittVector.verschiebung^[n] (a + b) 的等价表达式。 -/ private theorem wittVectorEq_16 (a b : WittVector p R) (n : ℕ) :
    WittVector.verschiebung^[n] (a + b) =
      WittVector.verschiebung^[n] a + WittVector.verschiebung^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]
/-- 用维特向量定义 wittVector_37。 -/ private def wittVector_37 (n : ℕ) (x : WittVector p R) : WittVector p R :=
  WittVector.mk p fun i => x.coeff (i + n)
/-- 给出 x 的等价表达式。 -/ private theorem xEqWittVector (x : WittVector p R) (n : ℕ) :
    x = WittVector.init n x + WittVector.verschiebung^[n] (wittVector_37 n x) := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · rw [wittVectorEqCoeff_7]
    split_ifs with h
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ h, add_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + n := ⟨i - n, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, zero_add, wittVector_37, WittVector.coeff_mk]
  · intro k
    rw [wittVectorEqCoeff_7]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl
/-- 化简左端为 x.coeff n + γ.coeff 0。 -/ private theorem wittVectorEqCoeff_19 (x γ : WittVector p R) (n : ℕ) :
    (x + WittVector.verschiebung^[n] γ).coeff n = x.coeff n + γ.coeff 0 := by
  conv_lhs => rw [xEqWittVector x n]
  rw [add_assoc, ← wittVectorEq_16, WittVector.coeff_add_of_disjoint]
  · simp only [wittVectorEqCoeff_7, lt_irrefl, ↓reduceIte, zero_add]
    have := WittVector.iterate_verschiebung_coeff (wittVector_37 n x + γ) n 0
    rw [zero_add] at this
    rw [this, WittVector.add_coeff_zero, wittVector_37, WittVector.coeff_mk, zero_add]
  · intro k
    rw [wittVectorEqCoeff_7]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl
/-- 给出 (a + b).coeff n 的等价表达式。 -/ private theorem coeffEq_112 (a b : WittVector p R) (n : ℕ) :
    (a + b).coeff n = a.coeff n + b.coeff n +
      (WittVector.init n a + WittVector.init n b).coeff n := by
  have hV := wittVectorEq_16 (wittVector_37 n a) (wittVector_37 n b) n
  have e : a + b = (WittVector.init n a + WittVector.init n b) +
      WittVector.verschiebung^[n] (wittVector_37 n a + wittVector_37 n b) := by
    conv_lhs => rw [xEqWittVector a n, xEqWittVector b n]
    rw [hV]; ring
  rw [e, wittVectorEqCoeff_19, WittVector.add_coeff_zero, wittVector_37, wittVector_37,
    WittVector.coeff_mk, WittVector.coeff_mk]
  simp only [zero_add]
  ring
/-- 给出 (a + b).coeff n 的等价表达式。 -/ private theorem coeffEqWittVector (a b : WittVector p R) (n : ℕ) :
    (a + b).coeff n = (WittVector.init (n + 1) a + WittVector.init (n + 1) b).coeff n := by
  have h := congrArg (fun z => WittVector.coeff z n) (WittVector.init_add a b (n + 1))
  simp only [wittVectorEqCoeff_7, Nat.lt_succ_self, ↓reduceIte] at h
  exact h
/-- 给出 (a * b).coeff n 的等价表达式。 -/ private theorem coeffEqWittVector_2 (a b : WittVector p R) (n : ℕ) :
    (a * b).coeff n = (WittVector.init (n + 1) a * WittVector.init (n + 1) b).coeff n := by
  have h := congrArg (fun z => WittVector.coeff z n) (WittVector.init_mul a b (n + 1))
  simp only [wittVectorEqCoeff_7, Nat.lt_succ_self, ↓reduceIte] at h
  exact h
variable [CharP R p]
/-- 化简左端为 t ^ p ^ n * g.coeff n。 -/ private theorem wittVectorEqCoeff_12 (t : R) (g : WittVector p R) (n : ℕ) :
    (WittVector.teichmuller p t * g).coeff n = t ^ p ^ n * g.coeff n := by
  induction n generalizing t g with
  | zero => simp [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  | succ n ih =>
    have hg := xEqWittVector g 1
    have h1 : WittVector.init 1 g = WittVector.teichmuller p (g.coeff 0) := by
      ext i
      rw [wittVectorEqCoeff_7]
      rcases i with _ | i
      · simp [WittVector.teichmuller_coeff_zero]
      · simp only [show ¬ (i + 1 < 1) by omega, ↓reduceIte]
        rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega)]
    have hF : WittVector.frobenius (WittVector.teichmuller p t) =
        WittVector.teichmuller p (t ^ p) := by
      ext i
      rw [WittVector.coeff_frobenius_charP]
      rcases i with _ | i
      · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
      · rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega),
          WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega), zero_pow hp.out.ne_zero]
    have key : WittVector.teichmuller p t * g = WittVector.teichmuller p (t * g.coeff 0) +
        WittVector.verschiebung (WittVector.teichmuller p (t ^ p) * wittVector_37 1 g) := by
      conv_lhs => rw [hg, h1]
      rw [mul_add, ← map_mul, Function.iterate_one, mul_comm (WittVector.teichmuller p t),
        ← WittVector.verschiebung_mul_frobenius, hF, mul_comm (wittVector_37 1 g)]
    rw [key, WittVector.coeff_add_of_disjoint, WittVector.teichmuller_coeff_pos p _ (n + 1)
      (by omega), zero_add, WittVector.verschiebung_coeff_succ, ih, wittVector_37,
      WittVector.coeff_mk, ← pow_mul, ← pow_succ']
    intro k
    rcases k with _ | k
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos p _ (k + 1) (by omega))
end initAux_5
section Weights
variable {p : ℕ} {m : ℕ} {ι S : Type} [CommRing S]
/-- 证明条件 HermiteH p m 0 P。 -/ private theorem zeroLe_4 (P : psIdl S fun _ : ι => m + 1) : HermiteH p m 0 P :=
  fun _ _ => Nat.zero_le _
/-- 证明条件 HermiteH p m e' P。 -/ private theorem HermiteH.mono {e e' : ℕ} {P : psIdl S fun _ : ι => m + 1} (h : e' ≤ e)
    (hP : HermiteH p m e P) : HermiteH p m e' P :=
  fun a ha => h.trans (hP a ha)
/-- 证明条件 HermiteH。 -/ private theorem hermiteCondGtAdd (e : ℕ) : HermiteH p m e (0 : psIdl S fun _ : ι => m + 1) := by
  simp [HermiteH]
/-- 证明条件 HermiteH p m e (P + Q)。 -/ private theorem HermiteH.add {e : ℕ} {P Q : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m e P)
    (hQ : HermiteH p m e Q) : HermiteH p m e (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  · exact hP a h
  · exact hQ a h
/-- 证明条件 HermiteH p m (e + e') (P * Q)。 -/ private theorem HermiteH.mul {e e' : ℕ} {P Q : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m e P)
    (hQ : HermiteH p m e' Q) : HermiteH p m (e + e') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)
/-- 归纳得条件 HermiteH p m (n * e) (P ^ n)。 -/ private theorem HermiteH.pow {e : ℕ} {P : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m e P) (n : ℕ) :
    HermiteH p m (n * e) (P ^ n) := by
  induction n with
  | zero => simpa using zeroLe_4 (p := p) (1 : psIdl S fun _ : ι => m + 1)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hP
/-- 证明条件 HermiteH p m e (Q * P)。 -/ private theorem HermiteH.pivotA {e : ℕ} (Q : psIdl S fun _ : ι => m + 1) {P : psIdl S fun _ : ι => m + 1}
    (hP : HermiteH p m e P) : HermiteH p m e (Q * P) := by
  simpa using (zeroLe_4 (p := p) Q).mul hP
/-- 证明条件 HermiteH p m e (P * Q)。 -/ private theorem HermiteH.zXH {e : ℕ} {P : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m e P)
    (Q : psIdl S fun _ : ι => m + 1) : HermiteH p m e (P * Q) := by
  simpa using hP.mul (zeroLe_4 (p := p) Q)
/-- 归纳得条件 HermiteH p m e (∑ i ∈ s, f i)。 -/ private theorem sumMembership_6 {α : Type} {e : ℕ} (s : Finset α) (f : α → psIdl S fun _ : ι => m + 1)
    (h : ∀ i ∈ s, HermiteH p m e (f i)) : HermiteH p m e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hermiteCondGtAdd (p := p) (m := m) (ι := ι) (S := S) e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 证明条件 HermiteH。 -/ private theorem addGt_23 (v : inrE fun _ : ι => m + 1) :
    HermiteH p m (depAux_2 p m v.1.2) (X v : psIdl S fun _ : ι => m + 1) := by
  intro a ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [Finsupp.weight_apply]
variable (p m) in
/-- 用代入值定义 evalIff。 -/ private def evalIff : (psIdl S fun _ : ι => m + 1) →ₐ[S] Polynomial (psIdl S fun _ : ι => m + 1) :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ depAux_2 p m v.1.2
/-- 给出 evalIff p m (monomial u a) 的等价表达式。 -/ private theorem evalIffEqPoly (u : inrE (fun _ : ι => m + 1) →₀ ℕ) (a : S) :
    evalIff p m (monomial u a) = Polynomial.C (monomial u a) *
      Polynomial.X ^ Finsupp.weight (fun v => depAux_2 p m v.1.2) u := by
  rw [evalIff, aeval_monomial, monomial_eq]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.weight_apply, Finsupp.sum, map_mul, map_prod, map_pow, smul_eq_mul]
  rw [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, mul_assoc]
  congr 3
  exact Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _
/-- 给出 (evalIff p m P).coeff d 的等价表达式。 -/ private theorem aevalEqHomogComponent (P : psIdl S fun _ : ι => m + 1) (d : ℕ) :
    (evalIff p m P).coeff d = weightedHomogeneousComponent (fun v => depAux_2 p m v.1.2) d P := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [evalIffEqPoly, Polynomial.coeff_C_mul_X_pow, weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial _ _ _ rfl))]
  | add P Q hP hQ => rw [map_add, Polynomial.coeff_add, hP, hQ, map_add]
/-- 证明两组条件等价。 -/ private theorem polynomialIff_3 (e : ℕ) (P : psIdl S fun _ : ι => m + 1) :
    HermiteH p m e P ↔ (Polynomial.X : Polynomial (psIdl S fun _ : ι => m + 1)) ^ e ∣ evalIff p m P := by
  classical
  rw [Polynomial.X_pow_dvd_iff]
  simp_rw [aevalEqHomogComponent]
  constructor
  · intro h d hd
    ext a
    rw [coeff_weightedHomogeneousComponent]
    split_ifs with ha
    · by_contra hNeA
      exact absurd (h a (mem_support_iff.2 (by simpa using hNeA))) (by omega)
    · simp
  · intro h a ha
    by_contra hlt
    have h0 := congrArg (fun P : psIdl S (fun _ : ι => m + 1) => P.coeff a) (h _ (Nat.lt_of_not_le hlt))
    simp only [coeff_weightedHomogeneousComponent, ite_true] at h0
    exact (mem_support_iff.1 ha) (by simpa using h0)
end Weights
section Taylor
/-- 归纳得左端属于 I * I。 -/ private theorem evalMemMul_2 {A B ι : Type} [CommRing A] [CommRing B] [Fintype ι] (f : A →+* B)
    (x δ : ι → B) (I : Ideal B) (hδ : ∀ l, δ l ∈ I) (F : MvPolynomial ι A) :
    eval₂ f (x + δ) F - eval₂ f x F - ∑ l, eval₂ f x (pderiv l F) * δ l ∈ I * I := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    have e : eval₂ f (x + δ) (P + Q) - eval₂ f x (P + Q) - ∑ l, eval₂ f x (pderiv l (P + Q)) * δ l
        = (eval₂ f (x + δ) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * δ l) +
          (eval₂ f (x + δ) Q - eval₂ f x Q - ∑ l, eval₂ f x (pderiv l Q) * δ l) := by
      simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [e]; exact Ideal.add_mem _ hP hQ
  | mul_X P n hP =>
    set T := eval₂ f (x + δ) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * δ l with hT
    have hsum : ∑ l, eval₂ f x (pderiv l (P * X n)) * δ l =
        (∑ l, eval₂ f x (pderiv l P) * δ l) * x n + eval₂ f x P * δ n := by
      have h1 : ∀ l, eval₂ f x (pderiv l (P * X n)) * δ l =
          eval₂ f x (pderiv l P) * δ l * x n +
            eval₂ f x P * (eval₂ f x (pderiv l (X n)) * δ l) := by
        intro l; rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X]; ring
      simp only [h1, Finset.sum_add_distrib, Finset.sum_mul, ← Finset.mul_sum]
      congr 2
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; rw [pderiv_X_of_ne (Ne.symm hb)]; simp
      · simp
    have e : eval₂ f (x + δ) (P * X n) - eval₂ f x (P * X n) -
        ∑ l, eval₂ f x (pderiv l (P * X n)) * δ l =
          T * x n + (eval₂ f (x + δ) P - eval₂ f x P) * δ n := by
      rw [hsum, hT]; simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hP) (Ideal.mul_mem_mul ?_ (hδ n))
    have hs : ∑ l, eval₂ f x (pderiv l P) * δ l ∈ I :=
      Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hδ l)
    have : eval₂ f (x + δ) P - eval₂ f x P = T + ∑ l, eval₂ f x (pderiv l P) * δ l := by
      rw [hT]; ring
    rw [this]; exact Ideal.add_mem _ (Ideal.mul_le_right hP) hs
end Taylor
section Main
variable {p : ℕ} [hp : Fact p.Prime] {m : ℕ} {S κ : Type} [CommRing S] [CharP S p]
/-- 规定条件 HermiteH p m (c * p ^ i) (h.coeff i)。 -/ private def SubgroupEquivBoxPminData (c : ℕ) (h : WittVector p (psIdl S fun _ : κ => m + 1)) : Prop :=
  ∀ i, HermiteH p m (c * p ^ i) (h.coeff i)
/-- 证明两组条件等价。 -/ private theorem wittVectorIff_2 (c : ℕ) (h : WittVector p (psIdl S fun _ : κ => m + 1)) :
    SubgroupEquivBoxPminData c h ↔ ∃ g, WittVector.map (evalIff p m).toRingHom h =
      WittVector.teichmuller p (Polynomial.X ^ c) * g := by
  constructor
  · intro hh
    choose g hg using fun i => (polynomialIff_3 _ _).1 (hh i)
    refine ⟨WittVector.mk p g, ?_⟩
    ext n
    rw [WittVector.map_coeff, wittVectorEqCoeff_12, WittVector.coeff_mk]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hg n, pow_mul]
  · rintro ⟨g, hg⟩ i
    rw [polynomialIff_3]
    have hc := congrArg (fun y => y.coeff i) hg
    simp only [WittVector.map_coeff, wittVectorEqCoeff_12, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hc
    rw [hc, ← pow_mul]
    exact dvd_mul_right _ _
/-- 证明条件 SubgroupEquivBoxPminData c (a + b)。 -/ private theorem SubgroupEquivBoxPminData.add {c : ℕ} {a b : WittVector p (psIdl S fun _ : κ => m + 1)} (ha : SubgroupEquivBoxPminData c a)
    (hb : SubgroupEquivBoxPminData c b) : SubgroupEquivBoxPminData c (a + b) := by
  obtain ⟨g, hg⟩ := (wittVectorIff_2 c a).1 ha
  obtain ⟨g', hg'⟩ := (wittVectorIff_2 c b).1 hb
  exact (wittVectorIff_2 c _).2 ⟨g + g', by rw [map_add, hg, hg', mul_add]⟩
/-- 证明条件 SubgroupEquivBoxPminData c (y * a)。 -/ private theorem SubgroupEquivBoxPminData.pivotA {c : ℕ} {a : WittVector p (psIdl S fun _ : κ => m + 1)} (ha : SubgroupEquivBoxPminData c a)
    (y : WittVector p (psIdl S fun _ : κ => m + 1)) : SubgroupEquivBoxPminData c (y * a) := by
  obtain ⟨g, hg⟩ := (wittVectorIff_2 c a).1 ha
  exact (wittVectorIff_2 c _).2 ⟨WittVector.map (evalIff p m).toRingHom y * g, by rw [map_mul, hg]; ring⟩
/-- 证明条件 SubgroupEquivBoxPminData。 -/ private theorem SubgroupEquivBoxPminData.mul {c d : ℕ} {a b : WittVector p (psIdl S fun _ : κ => m + 1)} (ha : SubgroupEquivBoxPminData c a)
    (hb : SubgroupEquivBoxPminData d b) : SubgroupEquivBoxPminData (c + d) (a * b) := by
  obtain ⟨g, hg⟩ := (wittVectorIff_2 c a).1 ha
  obtain ⟨g', hg'⟩ := (wittVectorIff_2 d b).1 hb
  refine (wittVectorIff_2 _ _).2 ⟨g * g', ?_⟩
  rw [map_mul, hg, hg', pow_add, map_mul]
  ring
omit [CharP S p] hp in
/-- 证明条件 SubgroupEquivBoxPminData。 -/ private theorem wittVectorInit {c n : ℕ} {x : WittVector p (psIdl S fun _ : κ => m + 1)}
    (h : ∀ i < n, HermiteH p m (c * p ^ i) (x.coeff i)) : SubgroupEquivBoxPminData c (WittVector.init n x) := by
  intro i
  rw [wittVectorEqCoeff_7]
  split_ifs with hi
  · exact h i hi
  · exact hermiteCondGtAdd _
omit [CharP S p] hp in
/-- 证明 (m + 1 - n) * p ^ i ≤ depAux_2 p m i。 -/ private theorem powLeDep_3 {i n : ℕ} (h : i ≤ n) : (m + 1 - n) * p ^ i ≤ depAux_2 p m i := by
  rw [depAux_2, mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)
omit [CharP S p] hp in
/-- 证明 depAux_2 p m n = (m + 1 - n) * p ^ n。 -/ private theorem depEqPow_3 (n : ℕ) : depAux_2 p m n = (m + 1 - n) * p ^ n := by
  rw [depAux_2, mul_comm]
omit [CharP S p] hp in
/-- 证明 (m + 2 - j) * p ^ i ≤ depAux_2 p m i。 -/ private theorem powLeDep_4 {i j : ℕ} (h : i < j) : (m + 2 - j) * p ^ i ≤ depAux_2 p m i :=
  le_trans (Nat.mul_le_mul_right _ (by omega : m + 2 - j ≤ m + 1 - (j - 1)))
    (powLeDep_3 (n := j - 1) (by omega))
omit [CharP S p] in
/-- 证明 depAux_2 p m j + 1 ≤ (m + 2 - j) * p ^ j。 -/ private theorem depLePow_8 {j : ℕ} (hj : j ≤ m) :
    depAux_2 p m j + 1 ≤ (m + 2 - j) * p ^ j := by
  have h1 : m + 2 - j = (m + 1 - j) + 1 := by omega
  have h2 := Nat.one_le_pow j p hp.out.pos
  rw [h1, add_mul, one_mul, depAux_2, mul_comm]
  omega
omit [CharP S p] in
/-- 估计 depAux_2 p m j + 1 的上界。 -/ private theorem depLePow_7 {j : ℕ} (hj : j ≤ m) :
    depAux_2 p m j + 1 ≤ ((m + 1 - j) + (m + 1 - j)) * p ^ j :=
  (depLePow_8 hj).trans (Nat.mul_le_mul_right _ (by omega))
variable (p m S κ) in
/-- 用维特向量定义 powerSeriesDualNumber。 -/ private def powerSeriesDualNumber : Ideal (WittVector p (psIdl S fun _ : κ => m + 1)) :=
  { carrier := {h | ∀ i, HermiteH p m (depAux_2 p m i) (h.coeff i)}
  , add_mem' {a b} ha hb n := by
      rw [coeffEqWittVector]
      have hs := (wittVectorInit (c := m + 1 - n) (n := n + 1) (x := a)
        fun i hi => (ha i).mono (powLeDep_3 (n := n) (by omega))).add
        (wittVectorInit (c := m + 1 - n) (n := n + 1) (x := b)
          fun i hi => (hb i).mono (powLeDep_3 (n := n) (by omega)))
      exact (hs n).mono (depEqPow_3 n).le
    zero_mem' n := by rw [WittVector.zero_coeff]; exact hermiteCondGtAdd _
    smul_mem' y a ha n := by
      rw [smul_eq_mul, coeffEqWittVector_2]
      have hs := (wittVectorInit (c := m + 1 - n) (n := n + 1) (x := a)
        fun i hi => (ha i).mono (powLeDep_3 (n := n) (by omega))).pivotA
          (WittVector.init (n + 1) y)
      exact (hs n).mono (depEqPow_3 n).le }
/-- 证明 a ∈ powerSeriesDualNumber p m S κ。 -/ private theorem aMembership_25 {a : WittVector p (psIdl S fun _ : κ => m + 1)}
    (ha : ∀ j ≤ m, HermiteH p m (depAux_2 p m j + 1) (a.coeff j)) : a ∈ powerSeriesDualNumber p m S κ := by
  intro i
  by_cases hi : i ≤ m
  · exact (ha i hi).mono (Nat.le_succ _)
  · rw [depEqPow_3, show m + 1 - i = 0 by omega, zero_mul]; exact zeroLe_4 _
/-- 证明条件 HermiteH。 -/ private theorem depWittVector_2 {a b : WittVector p (psIdl S fun _ : κ => m + 1)}
    (ha : a ∈ powerSeriesDualNumber p m S κ) (hb : b ∈ powerSeriesDualNumber p m S κ) {j : ℕ} (hj : j ≤ m) :
    HermiteH p m (depAux_2 p m j + 1) ((WittVector.init j a + WittVector.init j b).coeff j) := by
  have hl := fun i (hi : i < j) => powLeDep_4 (p := p) (m := m) hi
  have hs := (wittVectorInit (c := m + 2 - j) (n := j) (x := a) fun i hi => (ha i).mono (hl i hi)).add
    (wittVectorInit fun i hi => (hb i).mono (hl i hi))
  exact (hs j).mono (depLePow_8 hj)
/-- 证明条件 HermiteH。 -/ private theorem depCoeff {a b : WittVector p (psIdl S fun _ : κ => m + 1)}
    (ha : a ∈ powerSeriesDualNumber p m S κ) (hb : b ∈ powerSeriesDualNumber p m S κ) {j : ℕ} (hj : j ≤ m) :
    HermiteH p m (depAux_2 p m j + 1) ((a + b).coeff j - (a.coeff j + b.coeff j)) := by
  rw [coeffEq_112, add_sub_cancel_left]
  exact depWittVector_2 ha hb hj
variable (p m S κ) in
/-- 用维特向量定义 idealWittVector。 -/ private def idealWittVector : Ideal (WittVector p (psIdl S fun _ : κ => m + 1)) :=
  { carrier := {h | ∀ j ≤ m, HermiteH p m (depAux_2 p m j + 1) (h.coeff j)}
  , add_mem' {a b} ha hb j hj := by
      rw [coeffEq_112]
      exact ((ha j hj).add (hb j hj)).add (depWittVector_2 (aMembership_25 ha) (aMembership_25 hb) hj)
    zero_mem' j _ := by rw [WittVector.zero_coeff]; exact hermiteCondGtAdd _
    smul_mem' y a ha j hj := by
      have ha' := aMembership_25 ha
      rw [smul_eq_mul, xEqWittVector a j, mul_add, mul_comm y (WittVector.verschiebung^[j] _),
        WittVector.iterate_verschiebung_mul_left, wittVectorEqCoeff_19, WittVector.mul_coeff_zero]
      have hl := fun i (hi : i < j) => powLeDep_4 (p := p) (m := m) hi
      have hs := (wittVectorInit (c := m + 2 - j) (n := j) (x := a)
        fun i hi => (ha' i).mono (hl i hi)).pivotA y
      refine ((hs j).mono (depLePow_8 hj)).add (HermiteH.zXH ?_ _)
      simpa [wittVector_37] using ha j hj }
/-- 证明条件 HermiteH。 -/ private theorem depCoeff_2 (A : WittVector p (psIdl S fun _ : κ => m + 1))
    {δ : WittVector p (psIdl S fun _ : κ => m + 1)} (hδ : δ ∈ powerSeriesDualNumber p m S κ) {j : ℕ} (hj : j ≤ m) :
    HermiteH p m (depAux_2 p m j + 1) ((A * δ).coeff j - A.coeff 0 ^ p ^ j * δ.coeff j) := by
  have hA : A * δ = WittVector.init 1 A * δ + WittVector.verschiebung^[1] (wittVector_37 1 A) * δ := by
    rw [← add_mul, ← xEqWittVector]
  have hT : WittVector.init 1 A = WittVector.teichmuller p (A.coeff 0) := by
    ext i
    rw [wittVectorEqCoeff_7]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [WittVector.teichmuller_coeff_zero]
    · rw [ite_eq_right_iff.2 (by omega), WittVector.teichmuller_coeff_pos _ _ _ hi]
  have h1 := depCoeff ((powerSeriesDualNumber p m S κ).mul_mem_left (WittVector.init 1 A) hδ)
    ((powerSeriesDualNumber p m S κ).mul_mem_left (WittVector.verschiebung^[1] (wittVector_37 1 A)) hδ) hj
  rw [← hA, hT, wittVectorEqCoeff_12] at h1
  have h2 : HermiteH p m (depAux_2 p m j + 1)
      ((WittVector.verschiebung^[1] (wittVector_37 1 A) * δ).coeff j) := by
    rw [WittVector.iterate_verschiebung_mul_left]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ (by omega)]
      exact hermiteCondGtAdd _
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, coeffEqWittVector_2]
      have hF : SubgroupEquivBoxPminData (p * (m + 1 - j'))
          (WittVector.init (j' + 1) (WittVector.frobenius^[1] δ)) := by
        refine wittVectorInit fun i hi => ?_
        rw [WittVector.iterate_frobenius_coeff]
        refine ((hδ i).pow (p ^ 1)).mono ?_
        simp only [depEqPow_3, pow_one]
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      have hs := hF.pivotA (WittVector.init (j' + 1) (wittVector_37 1 A))
      refine (hs j').mono ?_
      have h2 := Nat.one_le_pow (j' + 1) p hp.out.pos
      have h3 : m + 1 - j' = (m + 1 - (j' + 1)) + 1 := by omega
      rw [depEqPow_3, show p * (m + 1 - j') * p ^ j' = (m + 1 - j') * p ^ (j' + 1) by ring, h3,
        (add_mul), one_mul]
      omega
  convert h1.add h2 using 1
  ring
/-- 证明 a * b ∈ idealWittVector p m S κ。 -/ private theorem mulMembership_21 {a b : WittVector p (psIdl S fun _ : κ => m + 1)}
    (ha : a ∈ powerSeriesDualNumber p m S κ) (hb : b ∈ powerSeriesDualNumber p m S κ) : a * b ∈ idealWittVector p m S κ := by
  intro j hj
  rw [coeffEqWittVector_2]
  have hs := (wittVectorInit (c := m + 1 - j) (n := j + 1) (x := a)
      fun i hi => (ha i).mono (powLeDep_3 (n := j) (by omega))).mul
    (wittVectorInit (c := m + 1 - j) (n := j + 1) (x := b)
      fun i hi => (hb i).mono (powLeDep_3 (n := j) (by omega)))
  exact (hs j).mono (depLePow_7 hj)
/-- 归纳得条件 HermiteH。 -/ private theorem depMemCoeff {α : Type} (s : Finset α)
    (u : α → WittVector p (psIdl S fun _ : κ => m + 1))
    (hu : ∀ a, u a ∈ powerSeriesDualNumber p m S κ) {j : ℕ} (hj : j ≤ m) :
    HermiteH p m (depAux_2 p m j + 1) ((∑ a ∈ s, u a).coeff j - ∑ a ∈ s, (u a).coeff j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hermiteCondGtAdd (p := p) (m := m) (S := S) (ι := κ) _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h := depCoeff (b := ∑ b ∈ s, u b) (hu a) (Ideal.sum_mem _ fun b _ => hu b) hj
    convert h.add ih using 1
    ring
end Main
/-- 证明条件 PrimeCharPCond_4。 -/ theorem aevalX : PrimeCharPCond_4 := by
  intro p _ m S ι κ _ _ _ _ x J
  have hAddStrictBound_4 : ∀ {ι' : Type} (J' : ι' → κ → S) (l : ι') (j : ℕ) (hj : j < m + 1),
      degNeEval p m J' (X ⟨(l, j), hj⟩) = ∑ k, C (J' l k ^ p ^ j) * X ⟨(k, j), hj⟩ :=
    fun _ _ _ _ => aeval_X _ _
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨l, j⟩, hj⟩
    have hjm : j ≤ m := by simp only at hj; omega
    dsimp only
    rw [add_sub_cancel_left]
    have hu : ∀ k, WittVector.teichmuller p (C (J l k)) * aevalId p (fun _ : κ => m + 1) S k ∈
        powerSeriesDualNumber p m S κ := by
      intro k i
      rw [wittVectorEqCoeff_12]
      simp only [aevalId, WittVector.coeff_mk]
      split_ifs with hi
      · exact HermiteH.pivotA _ (addGt_23 (p := p) ⟨(k, i), hi⟩)
      · rw [mul_zero]; exact hermiteCondGtAdd _
    have hc : ∀ k, (WittVector.teichmuller p (C (J l k)) * aevalId p (fun _ : κ => m + 1) S k).coeff j =
        C (J l k ^ p ^ j) * X ⟨(k, j), hj⟩ := fun k => by
      rw [wittVectorEqCoeff_12]; simp [aevalId, WittVector.coeff_mk, hjm, map_pow]
    rw [hAddStrictBound_4, ← Finset.sum_congr rfl fun k _ => hc k]
    exact depMemCoeff _ _ hu hjm
  · intro x' hx' μ f
    rintro ⟨⟨i, j⟩, hj⟩
    have hjm : j ≤ m := by simp only at hj; omega
    dsimp only
    set δ : ι → WittVector p (psIdl S fun _ : κ => m + 1) := fun l => x' l - WittVector.map C (x l)
    have hδ : ∀ l, δ l ∈ powerSeriesDualNumber p m S κ := by
      intro l i'
      by_cases hi : i' < m + 1
      · have h := hx' ⟨(l, i'), hi⟩
        have hL : HermiteH p m (depAux_2 p m i') (degNeEval p m J (X ⟨(l, i'), hi⟩)) := by
          rw [hAddStrictBound_4]
          exact sumMembership_6 _ _ fun k _ => HermiteH.pivotA _ (addGt_23 (p := p) ⟨(k, i'), hi⟩)
        have h2 := (h.mono (Nat.le_succ _)).add hL
        simpa [δ] using h2
      · rw [depEqPow_3, show m + 1 - i' = 0 by omega, zero_mul]; exact zeroLe_4 _
    have hWittVectorEq_4 : x' = (fun l => WittVector.map C (x l)) + δ := funext fun l => by simp [δ]
    have htRank : ∀ G : MvPolynomial ι (WittVector p S),
        eval₂ (WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1))
          (fun l => WittVector.map C (x l)) G =
          WittVector.map C (eval x G) := fun G => by
      rw [show eval x G = eval₂ (RingHom.id _) x G from rfl, eval₂_comp_left]
      simp [Function.comp_def]
    have hT := evalMemMul_2 (WittVector.map C) (fun l => WittVector.map C (x l)) δ
      (powerSeriesDualNumber p m S κ) hδ (f i)
    rw [← hWittVectorEq_4] at hT
    simp only [htRank] at hT
    have hT2Impl := Ideal.mul_le.2 (fun a ha b hb => mulMembership_21 ha hb) hT
    set A : ι → WittVector p (psIdl S fun _ : κ => m + 1) :=
      fun l => WittVector.map C (eval x (pderiv l (f i))) with hAEqAdd
    set E := eval₂ (WittVector.map C) x' (f i) - WittVector.map C (eval x (f i)) - ∑ l, A l * δ l
      with hBall2
    have hclosedAux : ∑ l, A l * δ l ∈ powerSeriesDualNumber p m S κ :=
      Ideal.sum_mem _ fun l _ => (powerSeriesDualNumber p m S κ).mul_mem_left _ (hδ l)
    have n1 := depCoeff hclosedAux (aMembership_25 hT2Impl) hjm
    have n2A := hT2Impl j hjm
    have toNNRealSubm := depMemCoeff Finset.univ (fun l => A l * δ l)
      (fun l => (powerSeriesDualNumber p m S κ).mul_mem_left _ (hδ l)) hjm
    have powBdA3 := fun l => depCoeff_2 (A l) (hδ l) hjm
    have addLePow := fun l => HermiteH.pivotA ((A l).coeff 0 ^ p ^ j) (hx' ⟨(l, j), hj⟩)
    have hfin :
        degNeEval p m (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k) (X ⟨(i, j), hj⟩) =
        ∑ l, (A l).coeff 0 ^ p ^ j * degNeEval p m J (X ⟨(l, j), hj⟩) := by
      rw [hAddStrictBound_4]
      simp only [hAddStrictBound_4, hAEqAdd, WittVector.map_coeff]
      simp_rw [sum_pow_char_pow, mul_pow, map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [map_mul, map_pow]; ring
    have hD : eval₂ (WittVector.map C) x' (f i) - WittVector.map C (eval x (f i)) =
        ∑ l, A l * δ l + E := by rw [hBall2]; ring
    rw [hD, hfin]
    convert (((n1.add n2A).add toNNRealSubm).add (sumMembership_6 Finset.univ _ fun l _ => powBdA3 l)).add
      (sumMembership_6 Finset.univ _ fun l _ => addLePow l) using 1
    simp only [mul_sub, Finset.sum_sub_distrib, δ]; ring
end Arithmetic.V.SubIffFam
end
end

/- P.M73024 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
variable {p : ℕ} {m : ℕ}
/-- 证明 depAux_2 p m v.1.2 为正。 -/ private lemma valuePos_35 [Fact p.Prime] {σ : Type} (v : inrE fun _ : σ => m + 1) :
    0 < depAux_2 p m v.1.2 :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by have h := v.2; dsimp only at h; omega)
/-- 证明条件 HermiteH p m b P。 -/ private lemma hermiteCond {σ S : Type} [CommRing S] {a b : ℕ} {P : psIdl S fun _ : σ => m + 1}
    (h : HermiteH p m a P) (hb : b ≤ a) : HermiteH p m b P :=
  fun d hd => hb.trans (h d hd)
/-- 证明条件 HermiteH p m a (P + R)。 -/ private lemma memUnionSupportAdd {σ S : Type} [CommRing S] {a : ℕ} {P R : psIdl S fun _ : σ => m + 1}
    (hP : HermiteH p m a P) (hR : HermiteH p m a R) : HermiteH p m a (P + R) := by
  classical
  intro d hd
  rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h | h
  exacts [hP d h, hR d h]
/-- 归纳得条件 HermiteH p m a (∑ i ∈ s, P i)。 -/ private lemma hermiteWeightOfSum {σ S α : Type} [CommRing S] {a : ℕ} (s : Finset α)
    (P : α → psIdl S fun _ : σ => m + 1) (h : ∀ i ∈ s, HermiteH p m a (P i)) :
    HermiteH p m a (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d hd; simp at hd
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact memUnionSupportAdd (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 证明条件 HermiteH p m (a + b) (P * R)。 -/ private lemma memAddSupportMul {σ S : Type} [CommRing S] {a b : ℕ} {P R : psIdl S fun _ : σ => m + 1}
    (hP : HermiteH p m a P) (hR : HermiteH p m b R) : HermiteH p m (a + b) (P * R) := by
  classical
  intro d hd
  obtain ⟨e, he, f, hf, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P R hd)
  rw [map_add]
  exact Nat.add_le_add (hP e he) (hR f hf)
/-- 证明条件 HermiteH。 -/ private lemma finsuppGtDep_2 {σ S : Type} [CommRing S] (d : ProjH fun _ : σ => m + 1) (r : S) :
    HermiteH p m (Finsupp.weight (fun v => depAux_2 p m v.1.2) d) (monomial d r) := by
  intro e he
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset he)]
/-- 由外延性得 zRange p m w P = 0。 -/ private lemma valueEqZero_350 {σ S : Type} [CommRing S] {w : ℕ} {P : psIdl S fun _ : σ => m + 1}
    (h : HermiteH p m (w + 1) P) : zRange p m w P = 0 := by
  ext d
  simp only [zRange, coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · by_contra hc
    have := h d (MvPolynomial.mem_support_iff.2 (fun h' => hc (by simpa using h')))
    omega
  · simp
/-- 证明条件 HermiteH p m 1 P。 -/ private lemma mvPolyMemSupportIff [Fact p.Prime] {σ S : Type} [CommRing S]
    {P : psIdl S fun _ : σ => m + 1} (h : constantCoeff P = 0) : HermiteH p m 1 P := by
  classical
  intro d hd
  have hd0Aux : d ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.1 hd) (by rw [← constantCoeff_eq]; exact h)
  obtain ⟨v, hvAux⟩ := Finsupp.ne_iff.1 hd0Aux
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hv' : v ∈ d.support := Finsupp.mem_support_iff.2 hvAux
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => d i • depAux_2 p m i.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  simp only [smul_eq_mul]
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hvAux (valuePos_35 v).ne')
/-- 证明 constantCoeff P = 0。 -/ private lemma constantCoeffEqZero {σ S : Type} [CommRing S] {P : psIdl S fun _ : σ => m + 1}
    (h : HermiteH p m 1 P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra hc
  have := h 0 (MvPolynomial.mem_support_iff.2 hc)
  simp at this
/-- 证明条件 HermiteH p m a (rename R P)。 -/ private lemma renameElimInr_2 {σ τ S : Type} [CommRing S] {a : ℕ}
    (R : (inrE fun _ : σ => m + 1) → inrE fun _ : τ => m + 1) (hR : ∀ v, (R v).1.2 = v.1.2)
    {P : psIdl S fun _ : σ => m + 1} (h : HermiteH p m a P) : HermiteH p m a (rename R P) := by
  classical
  rw [P.as_sum, map_sum]
  refine hermiteWeightOfSum _ _ fun d hd => ?_
  rw [rename_monomial]
  refine hermiteCond (finsuppGtDep_2 _ _) ((h d hd).trans (le_of_eq ?_))
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp)
    (by intros; simp [add_mul])]
  simp [hR]
/-- 给出 degNeEval p m J (X v) 的等价表达式。 -/ private lemma sumEq_35 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : inrE fun _ : ι => m + 1) :
    degNeEval p m J (X v) =
      ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : inrE fun _ : κ => m + 1) :=
  aeval_X _ _
/-- 化简左端为 C a。 -/ private lemma coeffEqZero_3 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S) :
    degNeEval p m J (C a : psIdl S fun _ : ι => m + 1) = C a := by
  unfold degNeEval
  rw [aeval_C, algebraMap_eq]
/-- 给出 degNeEval p m J (C a * X v) 的等价表达式。 -/ private lemma mulEqElimInr {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S)
    (v : inrE fun _ : ι => m + 1) :
    degNeEval p m J (C a * X v) =
      ∑ k, C a * (C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : inrE fun _ : κ => m + 1)) := by
  rw [map_mul, coeffEqZero_3, sumEq_35, Finset.mul_sum]
  rfl
/-- 给出 (degNeEval p m A P).map f 的等价表达式。 -/ private lemma mvPolyEq_63 {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (A : ι → κ → S) (P : psIdl S fun _ : ι => m + 1) :
    (degNeEval p m A P).map f = degNeEval p m (fun l k => f (A l k)) (P.map f) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [coeffEqZero_3, MvPolynomial.map_C, MvPolynomial.map_C, coeffEqZero_3]
  | add P R hP hR => simp only [map_add, hP, hR]
  | mul_X P v hP =>
    simp only [map_mul, hP]
    refine congrArg _ ?_
    refine ((congrArg (map f) (sumEq_35 A v)).trans ?_).trans
      (congrArg (degNeEval p m fun l k => f (A l k)) (MvPolynomial.map_X f v)).symm
    rw [sumEq_35, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ (MvPolynomial.map_X _ _))
    exact (MvPolynomial.map_C _ _).trans (congrArg C (map_pow _ _ _))
/-- 给出 degNeEval p m B (degNeEval p m A P) 的等价表达式。 -/ private lemma sumEq_25 [Fact p.Prime] {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S]
    [CharP S p] (A : ι → κ → S) (B : κ → μ → S) (P : psIdl S fun _ : ι => m + 1) :
    degNeEval p m B (degNeEval p m A P) = degNeEval p m (fun l a => ∑ k, A l k * B k a) P := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, sumEq_35, sumEq_35, map_sum]
  refine (Finset.sum_congr rfl fun k _ =>
    mulEqElimInr B _ (⟨(k, v.1.2), v.2⟩ : inrE fun _ : κ => m + 1)).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => ?_)
  simp only [sum_pow_char_pow, mul_pow, map_sum, map_mul]
  refine Eq.trans ?_ (Finset.sum_mul _ _ _).symm
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
/-- 取值为 ⟨(Sum.inr v.1.1, v.1.2), v.2⟩。 -/ private def elimInr_48 {σ τ : Type} (v : inrE fun _ : τ => m + 1) : inrE fun _ : σ ⊕ τ => m + 1 :=
  ⟨(Sum.inr v.1.1, v.1.2), v.2⟩
/-- 根据输入逐点分情况定义 detNeZero2。 -/ private def detNeZero2 {ι κ S : Type} [DecidableEq ι] [CommRing S] (J : ι → κ → S) : ι → ι ⊕ κ → S :=
  fun l c => Sum.elim (fun l' => if l' = l then 1 else 0) (J l) c
/-- 证明条件 EffectiveCurveHeights。 -/ private lemma ofFiniteElim [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (pAux : PrimeCharPCond_4) {x : Pt p ι S} {A B : ι → κ → S}
    {y y' : Pt p ι (psIdl S fun _ : κ => m + 1)} (hy : EffectiveCurveHeights p m x A y) (hy' : EffectiveCurveHeights p m 0 B y') :
    EffectiveCurveHeights p m x (fun l k => A l k + B l k) (y + y') := by
  classical
  have := Fintype.ofFinite ι
  have hs : EffectiveCurveHeights p m (Sum.elim x 0) (Sum.elim A B) (Sum.elim y y') := by
    rintro ⟨⟨l | l, j⟩, h⟩
    · have e : degNeEval p m (Sum.elim A B) (X (⟨(Sum.inl l, j), h⟩ : inrE fun _ : ι ⊕ ι => m + 1)) =
          degNeEval p m A (X (⟨(l, j), h⟩ : inrE fun _ : ι => m + 1)) :=
        (sumEq_35 _ _).trans (sumEq_35 A ⟨(l, j), h⟩).symm
      change HermiteH _ _ _ (_ - _)
      rw [e]
      exact hy ⟨(l, j), h⟩
    · have e : degNeEval p m (Sum.elim A B) (X (⟨(Sum.inr l, j), h⟩ : inrE fun _ : ι ⊕ ι => m + 1)) =
          degNeEval p m B (X (⟨(l, j), h⟩ : inrE fun _ : ι => m + 1)) :=
        (sumEq_35 _ _).trans (sumEq_35 B ⟨(l, j), h⟩).symm
      change HermiteH _ _ _ (_ - _)
      rw [e]
      exact hy' ⟨(l, j), h⟩
  have h := (pAux p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim A B)).2 (Sum.elim y y') hs ι
    (fun l => X (Sum.inl l) + X (Sum.inr l))
  convert h using 1
  · funext l
    simp
  · funext l k
    simp [Pi.single_apply, Fintype.sum_sum_type, apply_ite (fun z : WittVector p S => z.coeff 0),
      ite_mul]
  · funext l
    simp
/-- 证明条件 EffectiveCurveHeights。 -/ private lemma addGt_52 [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (pAux : PrimeCharPCond_4) (x : Pt p ι S) :
    EffectiveCurveHeights p m x (fun _ _ => (0 : S)) (Pt.map C x : Pt p ι (psIdl S fun _ : κ => m + 1)) := by
  have := Fintype.ofFinite ι
  have h := (pAux p m S ι κ x fun _ _ => 0).1
  convert h using 1
  funext l
  simp [Pt.map]
/-- 证明条件 EffectiveCurveHeights。 -/ private lemma elimGt_27 [Fact p.Prime] {ι κ S : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [CommRing S] [CharP S p] (pAux : PrimeCharPCond_4) :
    EffectiveCurveHeights p m (0 : Pt p ι S)
      (fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c)
      (fun l => aevalId p (fun _ : ι ⊕ κ => m + 1) S (Sum.inl l)) := by
  have h := (pAux p m S ι (ι ⊕ κ) 0
    fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c).1
  convert h using 1
  funext l
  simp [Fintype.sum_sum_type, apply_ite, ite_mul]
/-- 用和定义 renameElimInr_4。 -/ private def renameElimInr_4 (K : Type) (ι : Type) {κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] :
    (psIdl Ω fun _ : κ => m + 1) →ₐ[K] psIdl Ω fun _ : ι ⊕ κ => m + 1 :=
  (rename (elimInr_48 (σ := ι) (m := m))).restrictScalars K
/-- 证明条件 EffectiveCurveHeights。 -/ private lemma wittVectorGt_2 [Fact p.Prime] (K : Type) {ι κ Ω : Type} [Fintype ι] [Fintype κ]
    [Field K] [Field Ω] [Algebra K Ω] {x : Pt p ι Ω} {J : ι → κ → Ω}
    {x' : Pt p ι (psIdl Ω fun _ : κ => m + 1)}
    (h : EffectiveCurveHeights p m x J x') :
    EffectiveCurveHeights p m x (fun l c => Sum.elim (fun _ => 0) (J l) c)
      (Pt.map ((renameElimInr_4 (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _) :
        (psIdl Ω fun _ : κ => m + 1) →+* psIdl Ω fun _ : ι ⊕ κ => m + 1) x') := by
  set φ := (renameElimInr_4 (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  have hφ : ∀ a : Ω, φ (C a) = C a := fun a => rename_C _ _
  have hMvPolyEqMkQ : ∀ w : inrE fun _ : κ => m + 1, φ (X w) = X (elimInr_48 w) := fun w => rename_X _ _
  intro v
  have e1 : WittVector.map (φ : (psIdl Ω fun _ : κ => m + 1) →+* psIdl Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1) - WittVector.map C (x v.1.1) =
      WittVector.map (φ : (psIdl Ω fun _ : κ => m + 1) →+* psIdl Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1 - WittVector.map C (x v.1.1)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (hφ _).symm
  have hq : p ^ v.1.2 ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have e2 : degNeEval p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v) =
      φ (degNeEval p m J (X v)) := by
    refine (sumEq_35 _ _).trans (Eq.trans ?_ (congrArg φ (sumEq_35 J v)).symm)
    simp only [Fintype.sum_sum_type, map_sum, Sum.elim_inl, Sum.elim_inr, zero_pow hq, map_zero]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun _ _ => zero_mul _) rfl).trans
      ((zero_add _).trans ?_)
    exact Finset.sum_congr rfl fun k _ =>
      ((map_mul φ (C _) (X (⟨(k, v.1.2), v.2⟩ : inrE fun _ : κ => m + 1))).trans
        (congrArg₂ (· * ·) (hφ _) (hMvPolyEqMkQ _))).symm
  change HermiteH p m _ ((WittVector.map (φ : (psIdl Ω fun _ : κ => m + 1) →+* psIdl Ω fun _ : ι ⊕ κ => m + 1)
    (x' v.1.1) - WittVector.map C (x v.1.1)).coeff v.1.2 -
    degNeEval p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v))
  rw [e1, e2, WittVector.map_coeff, RingHom.coe_coe, ← map_sub]
  exact renameElimInr_2 (elimInr_48 (σ := ι)) (fun _ => rfl) (h v)
/-- 证明 constantCoeff (ev K _ x' g) = ev K _ x g。 -/ private lemma constantCoeffEq_9 [Fact p.Prime] {K ι κ Ω : Type} [Fintype κ] [Field K] [Field Ω]
    [Algebra K Ω] {x : Pt p ι Ω} {J : ι → κ → Ω} {x' : Pt p ι (psIdl Ω fun _ : κ => m + 1)}
    (h : EffectiveCurveHeights p m x J x') (g : MatCoeffCarrier K (m + 1) ι) :
    constantCoeff (ev K _ x' g) = ev K _ x g := by
  let φ : (psIdl Ω fun _ : κ => m + 1) →ₐ[K] Ω :=
    { (constantCoeff : (psIdl Ω fun _ : κ => m + 1) →+* Ω) with
      commutes' := fun r => by simp [MvPolynomial.algebraMap_apply] }
  have hPolyEqEval : ∀ a : Ω, φ (C a) = a := fun a => constantCoeff_C _ _
  refine (sfE φ x' g).trans
    (congrArg (fun e : MatCoeffCarrier K (m + 1) ι →ₐ[K] Ω => e g) (evalId5L fun l => ?_))
  have hz : ∀ v : inrE fun _ : ι => m + 1,
      φ ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2) = 0 := by
    intro v
    have hE := constantCoeffEqZero (hermiteCond (h v) (by omega))
    rw [map_sub, sub_eq_zero] at hE
    refine hE.trans ?_
    rw [sumEq_35, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    exact (map_mul _ _ _).trans (mul_eq_zero_of_right _ (constantCoeff_X Ω _))
  have e : WittVector.map (φ : _ →+* Ω) (x' l) - x l =
      WittVector.map (φ : _ →+* Ω) (x' l - WittVector.map C (x l)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (hPolyEqEval _).symm
  rw [← sub_eq_zero, ← map_sub]
  ext ⟨j, hj⟩
  rw [WittVector.coeff_truncate]
  simp only [Pt.map]
  rw [e, WittVector.map_coeff]
  simpa using hz ⟨(l, j), hj⟩
/-- 给出代入值的等价表达式。 -/ private lemma evalEqRename {K Ω ι τ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (e : ι → τ) (P : MatCoeffCarrier K (m + 1) ι) :
    ev K _ (fun l => aevalId p (fun _ : τ => m + 1) Ω (e l)) P =
      rename (fun v : inrE fun _ : ι => m + 1 => (⟨(e v.1.1, v.1.2), v.2⟩ : inrE fun _ : τ => m + 1))
        (P.map (algebraMap K Ω)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine (AlgHom.commutes _ a).trans ?_
    rw [MvPolynomial.map_C, rename_C, MvPolynomial.algebraMap_apply]
    rfl
  | add P R hP hR =>
    simp only [map_add, hP, hR]
    rfl
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP, depEqCoeff]
    refine congrArg _ ((congrFun (WittVector.coeff_mk _ _) _).trans
      ((dite_eq_left_of_eq_true (eq_true v.2)).trans ?_))
    exact ((congrArg (rename fun v : inrE fun _ : ι => m + 1 =>
      (⟨(e v.1.1, v.1.2), v.2⟩ : inrE fun _ : τ => m + 1))
      (MvPolynomial.map_X (algebraMap K Ω) v)).trans
      (rename_X _ v)).symm
/-- 化简左端为 C (ev K _ x g)。 -/ private lemma depEq_5 [Fact p.Prime] {K Ω ι σ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : Pt p ι Ω) (g : MatCoeffCarrier K (m + 1) ι) :
    ev K _ (Pt.map (C : Ω →+* psIdl Ω fun _ : σ => m + 1) x) g = C (ev K _ x g) :=
  (sfE (IsScalarTower.toAlgHom K Ω (psIdl Ω fun _ : σ => m + 1)) x g).symm
/-- 给出 (shift p m x Q).coeff I 的等价表达式。 -/ private lemma mvPolyEqCoeff_2 [Fact p.Prime] {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : Pt p ι Ω) (Q : MatCoeffCarrier K (m + 1) ι) (I : ProjH fun _ : ι => m + 1) :
    (shift p m x Q).coeff I = ev K _ x (D p K I Q) := by
  classical
  have hu : ∀ I' : ProjH fun _ : ι => m + 1,
      ev K _ (aevalId p (fun _ : ι => m + 1) Ω) (monomial I' (1 : K)) = monomial I' 1 := by
    intro I'
    refine (evalEqRename (Ω := Ω) id (monomial I' (1 : K))).trans ?_
    rw [MvPolynomial.map_monomial, map_one]
    exact AlgHom.congr_fun rename_id _
  unfold shift
  rw [eval10 _ _ Q (Finset.Subset.refl _), coeff_sum]
  simp only [depEq_5, hu, C_mul_monomial, mul_one, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [pderiv2, MvPolynomial.notMem_support_iff.1 h, map_zero]
/-- 证明条件 HermiteH。 -/ private lemma finsuppGtDep {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (I : ProjH fun _ : ι => m + 1) :
    HermiteH p m (Finsupp.weight (fun v => depAux_2 p m v.1.2) I)
      (ev K _ (fun l => aevalId p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)) (monomial I (1 : K))) := by
  rw [evalEqRename, MvPolynomial.map_monomial, map_one]
  exact renameElimInr_2 (p := p) (S := Ω)
    (fun v : inrE fun _ : ι => m + 1 => (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : inrE fun _ : ι ⊕ κ => m + 1))
    (fun _ => rfl) (finsuppGtDep_2 (p := p) I (1 : Ω))
/-- 证明两侧 degNeEval 的值相同。 -/ private lemma shiftAux_2 [Fact p.Prime] (pAux : PrimeCharPCond_4) (subalgebraAux_50 : PrimeShiftCond) {K Ω ι κ : Type}
    [Field K] [CharP K p] [Field Ω] [Algebra K Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Q : MatCoeffCarrier K (m + 1) ι) (x : Pt p ι Ω) (J : ι → κ → Ω) (w : ℕ)
    (hA : HermiteH p m w (shift p m x Q)) (hS : HermiteCondCond p m K x J) :
    degNeEval p m (detNeZero2 J) (zRange p m w (shift p m x Q)) =
      degNeEval p m (detNeZero2 (0 : ι → κ → Ω)) (zRange p m w (shift p m x Q)) := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨x', hlinAux, hslAux⟩ := hS (w + 1)
  let η : Pt p ι (psIdl Ω fun _ : ι ⊕ κ => m + 1) :=
    fun l => aevalId p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)
  let φ := (renameElimInr_4 (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  let xs : Pt p ι (psIdl Ω fun _ : ι ⊕ κ => m + 1) :=
    Pt.map (φ : (psIdl Ω fun _ : κ => m + 1) →+* psIdl Ω fun _ : ι ⊕ κ => m + 1) x'
  have hη := elimGt_27 (p := p) (m := m) (κ := κ) (S := Ω) (ι := ι) pAux
  have h1 : EffectiveCurveHeights p m x (detNeZero2 J) (xs + η) := by
    have hJA : detNeZero2 J = fun l k =>
        Sum.elim (fun _ => 0) (J l) k +
          Sum.elim (fun l' => if l' = l then 1 else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [detNeZero2]
    rw [hJA]
    exact ofFiniteElim pAux (wittVectorGt_2 K hlinAux) hη
  have h0 : EffectiveCurveHeights p m x (detNeZero2 0) (Pt.map C x + η) := by
    have hJA : detNeZero2 (0 : ι → κ → Ω) = fun l k =>
        0 + Sum.elim (fun l' => if l' = l then (1 : Ω) else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [detNeZero2]
    rw [hJA]
    exact ofFiniteElim pAux (addGt_52 (κ := ι ⊕ κ) pAux x) hη
  rw [← (subalgebraAux_50 p m K Ω ι (ι ⊕ κ) Q x (detNeZero2 J) (xs + η) w hA h1).2,
    ← (subalgebraAux_50 p m K Ω ι (ι ⊕ κ) Q x (detNeZero2 0) (Pt.map C x + η) w hA h0).2, ← sub_eq_zero]
  have hsub : ∀ a b : psIdl Ω fun _ : ι ⊕ κ => m + 1,
      zRange p m w a - zRange p m w b = zRange p m w (a - b) :=
    fun a b => (map_sub (weightedHomogeneousComponent _ w) a b).symm
  rw [hsub]
  refine valueEqZero_350 ?_
  rw [eval10 xs η Q (Finset.Subset.refl _), eval10 (Pt.map C x) η Q (Finset.Subset.refl _),
    ← Finset.sum_sub_distrib]
  refine hermiteWeightOfSum _ _ fun I _ => ?_
  rw [← sub_mul]
  have hM := finsuppGtDep (p := p) (m := m) (K := K) (Ω := Ω) (κ := κ) I
  have hxs : ∀ g : MatCoeffCarrier K (m + 1) ι, ev K _ xs g = φ (ev K _ x' g) := fun g => (sfE φ x' g).symm
  rw [hxs, depEq_5]
  by_cases hI : Finsupp.weight (fun v => depAux_2 p m v.1.2) I < w
  · have hc : ev K _ x (D p K I Q) = 0 := by
      rw [← mvPolyEqCoeff_2]
      by_contra hNeA
      have := hA I (MvPolynomial.mem_support_iff.2 hNeA)
      omega
    rw [hc, map_zero, sub_zero]
    exact hermiteCond (memAddSupportMul (renameElimInr_2 (elimInr_48 (σ := ι)) (fun _ => rfl) (hslAux _ hc)) hM)
      (by omega)
  · have h1Impl : HermiteH p m 1 (φ (ev K _ x' (D p K I Q)) - C (ev K _ x (D p K I Q))) := by
      refine mvPolyMemSupportIff ?_
      rw [map_sub, constantCoeff_C]
      change constantCoeff (rename _ _) - _ = 0
      rw [constantCoeff_rename, constantCoeffEq_9 hlinAux, sub_self]
    exact hermiteCond (memAddSupportMul h1Impl hM) (by omega)
/-- 证明条件 ValCondFilterCond。 -/ theorem subalgebraCharP : ValCondFilterCond := by
  intro pAux subalgebraAux_50 p _ m K Ω ι κ μ _ _ _ _ _ _ _ Q x J w hA hS Ω' _ _ ν b
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap Ω Ω').injective p
  have hM := shiftAux_2 pAux subalgebraAux_50 Q x J w hA hS
  set P := zRange p m w (shift p m x Q)
  have key : ∀ A : ι → ι ⊕ κ → Ω,
      degNeEval p m (fun l a => ∑ c, algebraMap Ω Ω' (A l c) * Sum.elim ν b c a)
              (P.map (algebraMap Ω Ω')) =
        degNeEval p m (Sum.elim ν b) ((degNeEval p m A P).map (algebraMap Ω Ω')) := by
    intro A
    rw [mvPolyEq_63, sumEq_25]
  have e1 : (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) =
      fun l a => ∑ c, algebraMap Ω Ω' (detNeZero2 J l c) * Sum.elim ν b c a := by
    funext l a
    simp [detNeZero2, Fintype.sum_sum_type, apply_ite, ite_mul]
  have e0 : ν = fun l a => ∑ c, algebraMap Ω Ω' (detNeZero2 (0 : ι → κ → Ω) l c) * Sum.elim ν b c a := by
    funext l a
    simp [detNeZero2, Fintype.sum_sum_type, apply_ite, ite_mul]
  calc degNeEval p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) (P.map (algebraMap Ω Ω'))
      = degNeEval p m (Sum.elim ν b) ((degNeEval p m (detNeZero2 J) P).map (algebraMap Ω Ω')) := by rw [e1, key]
    _ = degNeEval p m (Sum.elim ν b) ((degNeEval p m (detNeZero2 0) P).map (algebraMap Ω Ω')) := by rw [hM]
    _ = degNeEval p m ν (P.map (algebraMap Ω Ω')) := by rw [← key, ← e0]
end Arithmetic.V.SubIffFam
end
end

end

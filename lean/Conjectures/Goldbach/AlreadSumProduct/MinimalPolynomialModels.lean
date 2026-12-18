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

/-! 利用极小多项式描述代数扩张。跟踪代数运算中的次数与系数界。 -/

/- P.M81379 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open MvPolynomial
variable {σ : Type}
/-- 证明给定的数量界。 -/ theorem sumBound_193 {f g : σ →₀ ℕ} (h : f ≤ g) : (f.sum fun _ e => e) ≤ g.sum fun _ e => e := by
  have hg : g = f + (g - f) := (add_tsub_cancel_of_le h).symm
  conv_rhs => rw [hg]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_right _ _
/-- 估计 m i 的上界。 -/ theorem sumBound_20 (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  have h := sumBound_193 (Finsupp.single_le_iff.mpr (le_refl (m i)))
  rwa [Finsupp.sum_single_index rfl] at h
/-- 估计 (monomial m c).totalDegree 的上界。 -/ theorem monomialLeSum (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [totalDegree_monomial _ hc]
/-- 给出 supportCoeff P 的等价表达式。 -/ theorem supportCoeffEqCoeff_2 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    supportCoeff P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]
/-- 估计 supportCoeff (P + Q) 的上界。 -/ theorem supportCoeffBound_3 (P Q : MvPolynomial σ ℤ) : supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := by
  classical
  rw [supportCoeffEqCoeff_2 (support_add (p := P) (q := Q)),
    supportCoeffEqCoeff_2 (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff_2 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact Int.natAbs_add_le _ _
/-- 证明 supportCoeff (-P) = supportCoeff P。 -/ theorem supportCoeffEq (P : MvPolynomial σ ℤ) : supportCoeff (-P) = supportCoeff P := by
  simp [supportCoeff, support_neg, MvPolynomial.coeff_neg, Int.natAbs_neg]
/-- 证明 supportCoeff (monomial m c) = c.natAbs。 -/ theorem supportCoeffLeNatAbs (m : σ →₀ ℕ) (c : ℤ) : supportCoeff (monomial m c) = c.natAbs := by
  classical
  unfold supportCoeff
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [MvPolynomial.coeff_monomial]
/-- 证明 supportCoeff (0 : MvPolynomial σ ℤ) = 0。 -/ theorem supportCoeffEqZero : supportCoeff (0 : MvPolynomial σ ℤ) = 0 := by simp [supportCoeff]
/-- 证明 supportCoeff (1 : MvPolynomial σ ℤ) = 1。 -/ theorem supportCoeffEqOne : supportCoeff (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, supportCoeffLeNatAbs]; rfl
/-- 估计 supportCoeff (∑ j ∈ s, f j) 的上界。 -/ theorem supportCoeffBound {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff (∑ j ∈ s, f j) ≤ ∑ j ∈ s, supportCoeff (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeffEqZero]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (supportCoeffBound_3 _ _).trans (Nat.add_le_add_left ih _)
/-- 估计 supportCoeff (P * Q) 的上界。 -/ theorem supportCoeffBound_2 (P Q : MvPolynomial σ ℤ) : supportCoeff (P * Q) ≤ supportCoeff P * supportCoeff Q := by
  calc supportCoeff (P * Q)
      = supportCoeff (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
    _ ≤ ∑ a ∈ P.support, supportCoeff (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        supportCoeffBound _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (supportCoeffBound _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => supportCoeffLeNatAbs _ _))
    _ = supportCoeff P * supportCoeff Q := by
        unfold supportCoeff
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]
/-- 归纳得 supportCoeff (P ^ k) ≤ supportCoeff P ^ k。 -/ theorem supportCoeffBound_7 (P : MvPolynomial σ ℤ) (k : ℕ) : supportCoeff (P ^ k) ≤ supportCoeff P ^ k := by
  induction k with
  | zero => simp [supportCoeffEqOne]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul_right _ ih)
/-- 估计 supportCoeff (∏ j ∈ s, f j) 的上界。 -/ theorem supportCoeffBound_5 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff (∏ j ∈ s, f j) ≤ ∏ j ∈ s, supportCoeff (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeffEqOne]) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul_left _ ih)
/-- 归纳得 b ≤ X ^ b。 -/ theorem bLePow_4 {X : ℕ} (hX : 2 ≤ X) (b : ℕ) : b ≤ X ^ b := by
  induction b with
  | zero => exact Nat.zero_le _
  | succ b ih =>
    rw [pow_succ]
    have h1 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
    nlinarith
/-- 证明所列各项多项式取值条件。 -/ theorem aevalLeSum {τ : Type} {X b : ℕ} (Q : σ → MvPolynomial τ ℤ) (hQ : ∀ i, MatDer X b (Q i))
    (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      supportCoeff (aeval Q (monomial m c)) ≤ c.natAbs * X ^ (b * m.sum fun _ e => e) := by
  rw [aeval_monomial, algebraMap_eq]
  have hprodA : m.prod (fun i k => Q i ^ k) = ∏ i ∈ m.support, Q i ^ m i := rfl
  have hdegAux : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [hprodA, hdegAux]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finset.mul_sum]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul_left _ (hQ i).1
  · refine (supportCoeffBound_2 _ _).trans ?_
    rw [C_apply, supportCoeffLeNatAbs]
    refine Nat.mul_le_mul_left _ ((supportCoeffBound_5 _ _).trans ?_)
    calc ∏ i ∈ m.support, supportCoeff (Q i ^ m i) ≤ ∏ i ∈ m.support, (X ^ b) ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (supportCoeffBound_7 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _))
      _ = X ^ (b * ∑ i ∈ m.support, m i) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
/-- 证明条件 MvPolyMaxCond。 -/ theorem powLePowRightTotalDegreeNeg : MvPolyMaxCond := by
  intro σ X a b P P' hX
  have hX1 : 0 < X := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hd, hn⟩ hab
    exact ⟨hd.trans hab, hn.trans (Nat.pow_le_pow_right hX1 hab)⟩
  · rintro ⟨hd, hn⟩
    exact ⟨by rw [totalDegree_neg]; exact hd, by rw [supportCoeffEq]; exact hn⟩
  · rintro ⟨hd, hn⟩ ⟨hd', hn'⟩
    refine ⟨(totalDegree_add _ _).trans ((max_le_max hd hd').trans (Nat.le_succ _)), ?_⟩
    refine (supportCoeffBound_3 _ _).trans ?_
    have h1 : X ^ a ≤ X ^ max a b := Nat.pow_le_pow_right hX1 (le_max_left _ _)
    have h2 : X ^ b ≤ X ^ max a b := Nat.pow_le_pow_right hX1 (le_max_right _ _)
    rw [pow_succ]
    nlinarith
  · rintro ⟨hd, hn⟩ ⟨hd', hn'⟩
    refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hd hd'), ?_⟩
    rw [pow_add]
    exact (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul hn hn')
  · rintro i ⟨hd, hn⟩
    have hsum : pderiv i P = ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      exact Finset.sum_congr rfl fun m _ => pderiv_monomial
    rw [hsum]
    constructor
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
      refine (monomialLeSum _ _).trans ((sumBound_193 tsub_le_self).trans ?_)
      exact (le_totalDegree hm).trans (hd.trans (by omega))
    · refine (supportCoeffBound _ _).trans ?_
      calc ∑ m ∈ P.support, supportCoeff (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * b := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [supportCoeffLeNatAbs, Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul_left _ ((sumBound_20 m i).trans ((le_totalDegree hm).trans hd))
        _ = supportCoeff P * b := by rw [supportCoeff, Finset.sum_mul]
        _ ≤ X ^ b * X ^ b := Nat.mul_le_mul hn (bLePow_4 hX b)
        _ = X ^ (2 * b) := by rw [two_mul, pow_add]
  · intro τ Q ⟨hd, hn⟩ hQ
    have hsum : aeval Q P = ∑ m ∈ P.support, aeval Q (monomial m (P.coeff m)) := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
    have hm : ∀ m ∈ P.support, b * (m.sum fun _ e => e) ≤ a * b := fun m hm => by
      rw [mul_comm a]; exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hd)
    rw [hsum]
    constructor
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hmem => ?_)
      exact ((aevalLeSum Q hQ m _).1.trans (hm m hmem)).trans (Nat.le_add_left _ _)
    · refine (supportCoeffBound _ _).trans ?_
      calc ∑ m ∈ P.support, supportCoeff (aeval Q (monomial m (P.coeff m)))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * X ^ (a * b) :=
            Finset.sum_le_sum fun m hmem => (aevalLeSum Q hQ m _).2.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (hm m hmem)))
        _ = supportCoeff P * X ^ (a * b) := by rw [supportCoeff, Finset.sum_mul]
        _ ≤ X ^ a * X ^ (a * b) := Nat.mul_le_mul_right _ hn
        _ = X ^ (a + a * b) := by rw [pow_add]
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

/- P.M28704 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open MvPolynomial
namespace SupportTsubTsubApplyTheory
variable {σ : Type}
/-- 给出 supportCoeff P 的等价表达式。 -/ theorem supportCoeffEqCoeff_2 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    supportCoeff P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold supportCoeff
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]
/-- 证明 supportCoeff (0 : MvPolynomial σ ℤ) = 0。 -/ theorem supportCoeffEqZero : supportCoeff (0 : MvPolynomial σ ℤ) = 0 := by
  simp [supportCoeff]
/-- 证明 supportCoeff (-P) = supportCoeff P。 -/ theorem supportCoeffEq (P : MvPolynomial σ ℤ) : supportCoeff (-P) = supportCoeff P := by
  simp [supportCoeff, support_neg, Int.natAbs_neg]
/-- 估计 supportCoeff (P + Q) 的上界。 -/ theorem supportCoeffBound_3 (P Q : MvPolynomial σ ℤ) : supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := by
  classical
  rw [supportCoeffEqCoeff_2 (P + Q) (P.support ∪ Q.support) support_add,
    supportCoeffEqCoeff_2 P (P.support ∪ Q.support) Finset.subset_union_left,
    supportCoeffEqCoeff_2 Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
/-- 估计 supportCoeff (∑ i ∈ s, f i) 的上界。 -/ theorem supportCoeffBound {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeffEqZero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_3 _ _).trans (Nat.add_le_add_left ih _)
/-- 分类得 supportCoeff (monomial m c) = c.natAbs。 -/ theorem supportCoeffLeNatAbs (m : σ →₀ ℕ) (c : ℤ) : supportCoeff (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, supportCoeffEqZero]
  · simp [supportCoeff, support_monomial, hc]
/-- 估计 supportCoeff (P * Q) 的上界。 -/ theorem supportCoeffBound_2 (P Q : MvPolynomial σ ℤ) : supportCoeff (P * Q) ≤ supportCoeff P * supportCoeff Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (supportCoeffBound _ _).trans ?_
  unfold supportCoeff
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (supportCoeffBound _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, supportCoeffLeNatAbs, Int.natAbs_mul]
/-- 证明 supportCoeff (1 : MvPolynomial σ ℤ) = 1。 -/ theorem supportCoeffEqOne : supportCoeff (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', supportCoeffLeNatAbs]
  rfl
/-- 估计 supportCoeff (∏ i ∈ s, f i) 的上界。 -/ theorem supportCoeffBound_5 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff (∏ i ∈ s, f i) ≤ ∏ i ∈ s, supportCoeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeffEqOne]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul_left _ ih)
/-- 证明 supportCoeff (P ^ n) ≤ supportCoeff P ^ n。 -/ theorem supportCoeffBound_7 (P : MvPolynomial σ ℤ) (n : ℕ) : supportCoeff (P ^ n) ≤ supportCoeff P ^ n := by
  simpa using supportCoeffBound_5 (Finset.range n) fun _ => P
/-- 证明 a i ≤ P.totalDegree。 -/ theorem totalDegreeBound (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]
/-- 证明 (pderiv i P).totalDegree ≤ P.totalDegree。 -/ theorem pderivEqZero (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub
/-- 估计 supportCoeff (pderiv i P) 的上界。 -/ theorem supportCoeffLeTotalDegree (P : MvPolynomial σ ℤ) (i : σ) :
    supportCoeff (pderiv i P) ≤ P.totalDegree * supportCoeff P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportCoeffBound _ _).trans ?_
  change _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, supportCoeffLeNatAbs, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (totalDegreeBound P ha i)
variable {τ : Type}
/-- 证明所列各项总次数条件。 -/ theorem idealEqCard {X a b : ℕ} (hX : 1 ≤ X) (P : MvPolynomial σ ℤ) (ha : P.totalDegree ≤ a)
    (Q : σ → MvPolynomial τ ℤ) (hQ : ∀ i, MatDer X b (Q i)) {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree ≤ a * b ∧
      supportCoeff (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i) ≤ (P.coeff d).natAbs * X ^ (a * b) := by
  have hsum : ∑ i ∈ d.support, d i ≤ a := (le_totalDegree hd).trans ha
  constructor
  · calc (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree
        ≤ (C (P.coeff d)).totalDegree + (∏ i ∈ d.support, Q i ^ d i).totalDegree := totalDegree_mul _ _
      _ ≤ 0 + ∑ i ∈ d.support, d i * b := by
        rw [totalDegree_C]
        refine Nat.add_le_add_left ((totalDegree_finsetProd _ _).trans
          (Finset.sum_le_sum fun i _ => ?_)) _
        exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hQ i).1)
      _ ≤ a * b := by
        rw [zero_add, ← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ hsum
  · calc supportCoeff (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ supportCoeff (C (P.coeff d)) * supportCoeff (∏ i ∈ d.support, Q i ^ d i) := supportCoeffBound_2 _ _
      _ ≤ (P.coeff d).natAbs * ∏ i ∈ d.support, X ^ (b * d i) := by
        rw [C_apply, supportCoeffLeNatAbs]
        refine Nat.mul_le_mul_left _ ((supportCoeffBound_5 _ _).trans (Finset.prod_le_prod fun i _ => ?_))
        rw [pow_mul]
        exact (supportCoeffBound_7 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)
      _ ≤ (P.coeff d).natAbs * X ^ (a * b) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, mul_comm a b]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (Nat.mul_le_mul_left _ hsum))
/-- 证明多项式的次数及系数界。 -/ theorem aevalAux_28 {X a b : ℕ} (hX : 1 ≤ X) (P : MvPolynomial σ ℤ) (Q : σ → MvPolynomial τ ℤ)
    (hP : MatDer X a P) (hQ : ∀ i, MatDer X b (Q i)) : MatDer X (a + a * b) (aeval Q P) := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (idealEqCard hX P hP.1 Q hQ hd).1.trans (Nat.le_add_left _ _)
  · calc supportCoeff (∑ d ∈ P.support, C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ ∑ d ∈ P.support, (P.coeff d).natAbs * X ^ (a * b) :=
          (supportCoeffBound _ _).trans (Finset.sum_le_sum fun d hd => (idealEqCard hX P hP.1 Q hQ hd).2)
      _ = supportCoeff P * X ^ (a * b) := by rw [← Finset.sum_mul]; rfl
      _ ≤ X ^ a * X ^ (a * b) := Nat.mul_le_mul_right _ hP.2
      _ = X ^ (a + a * b) := (pow_add _ _ _).symm
end SupportTsubTsubApplyTheory
open SupportTsubTsubApplyTheory in
/-- 证明条件 MvPolyMaxCond。 -/ theorem powLePowRightTotalDegreeNeg_2 : MvPolyMaxCond := by
  intro σ X a b P P' hX
  have hX1 : 1 ≤ X := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩ hab
    exact ⟨h1.trans hab, h2.trans (Nat.pow_le_pow_right hX1 hab)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(totalDegree_neg P).le.trans h1, (supportCoeffEq P).le.trans h2⟩
  · rintro ⟨h1, h2⟩ ⟨h1Impl, h2'⟩
    refine ⟨(totalDegree_add _ _).trans ((max_le_max h1 h1Impl).trans (Nat.le_succ _)), ?_⟩
    calc supportCoeff (P + P') ≤ supportCoeff P + supportCoeff P' := supportCoeffBound_3 _ _
      _ ≤ X ^ max a b + X ^ max a b :=
        Nat.add_le_add (h2.trans (Nat.pow_le_pow_right hX1 (le_max_left _ _)))
          (h2'.trans (Nat.pow_le_pow_right hX1 (le_max_right _ _)))
      _ = 2 * X ^ max a b := by ring
      _ ≤ X * X ^ max a b := Nat.mul_le_mul_right _ hX
      _ = X ^ (max a b + 1) := by ring
  · rintro ⟨h1, h2⟩ ⟨h1Impl, h2'⟩
    exact ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h1 h1Impl),
      (supportCoeffBound_2 _ _).trans ((Nat.mul_le_mul h2 h2').trans_eq (pow_add _ _ _).symm)⟩
  · rintro i ⟨h1, h2⟩
    refine ⟨(pderivEqZero P i).trans (h1.trans (by omega)), ?_⟩
    calc supportCoeff (pderiv i P) ≤ P.totalDegree * supportCoeff P := supportCoeffLeTotalDegree P i
      _ ≤ X ^ b * X ^ b := Nat.mul_le_mul (h1.trans (Nat.lt_pow_self hX).le) h2
      _ = X ^ (2 * b) := by ring
  · intro τ Q hP hQ
    exact aevalAux_28 hX1 P Q hP hQ
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

/- P.M05312 -/
section
noncomputable section
namespace Arithmetic.One.PderivXSubstitutionTheory
open MvPolynomial Arithmetic.submoduleMatrix.NumberFieldSide
section FilterAevalEqCond_2
variable {τ : Type} [Fintype τ]
/-- 取值为 ∑ l, aeval x (pderiv l P) * v l。 -/ def endMvPoly_2 (x v : τ → ℚ) (P : MvPolynomial τ ℤ) : ℚ := ∑ l, aeval x (pderiv l P) * v l
variable (x v : τ → ℚ)
/-- 给出 endMvPoly_2 x v (P + Q) 的等价表达式。 -/ theorem addEq_149 (P Q : MvPolynomial τ ℤ) :
    endMvPoly_2 x v (P + Q) = endMvPoly_2 x v P + endMvPoly_2 x v Q := by
  simp [endMvPoly_2, add_mul, Finset.sum_add_distrib]
/-- 给出 endMvPoly_2 x v (P - Q) 的等价表达式。 -/ theorem subEq_34 (P Q : MvPolynomial τ ℤ) :
    endMvPoly_2 x v (P - Q) = endMvPoly_2 x v P - endMvPoly_2 x v Q := by
  simp [endMvPoly_2, sub_mul, Finset.sum_sub_distrib]
/-- 证明 endMvPoly_2 x v (C z) = 0。 -/ theorem mvPolyEqZero_13 (z : ℤ) : endMvPoly_2 x v (C z) = 0 := by simp [endMvPoly_2]
/-- 证明 endMvPoly_2 x v (X u) = v u。 -/ theorem mvPolyEq_77 [DecidableEq τ] (u : τ) : endMvPoly_2 x v (X u) = v u := by
  simp [endMvPoly_2, pderiv_X, Pi.single_apply]
/-- 给出 endMvPoly_2 x v (P * Q) 的等价表达式。 -/ theorem mulEqAeval (P Q : MvPolynomial τ ℤ) :
    endMvPoly_2 x v (P * Q) = aeval x P * endMvPoly_2 x v Q + aeval x Q * endMvPoly_2 x v P := by
  simp only [endMvPoly_2, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]
/-- 给出 endMvPoly_2 x v (C z * P) 的等价表达式。 -/ theorem mulEq_291 (z : ℤ) (P : MvPolynomial τ ℤ) : endMvPoly_2 x v (C z * P) = z * endMvPoly_2 x v P := by
  rw [mulEqAeval, mvPolyEqZero_13]
  simp
/-- 给出 endMvPoly_2 x v (P ^ n) 的等价表达式。 -/ theorem powEqAeval (P : MvPolynomial τ ℤ) (n : ℕ) :
    endMvPoly_2 x v (P ^ n) = n * aeval x P ^ (n - 1) * endMvPoly_2 x v P := by
  simp only [endMvPoly_2, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_natCast, map_pow,
    Finset.mul_sum, mul_assoc]
/-- 给出 endMvPoly_2 x v (∑ i ∈ t, f i) 的等价表达式。 -/ theorem sumEq_144 {ι : Type} (t : Finset ι) (f : ι → MvPolynomial τ ℤ) :
    endMvPoly_2 x v (∑ i ∈ t, f i) = ∑ i ∈ t, endMvPoly_2 x v (f i) := by
  simp only [endMvPoly_2, map_sum, Finset.sum_mul]
  exact Finset.sum_comm
/-- 化简左端为 aeval x (pderiv j P)。 -/ theorem aevalEq_148 [DecidableEq τ] (j : τ) (P : MvPolynomial τ ℤ) :
    endMvPoly_2 x (fun l => if l = j then 1 else 0) P = aeval x (pderiv j P) := by
  simp [endMvPoly_2]
omit [Fintype τ] in
/-- 给出 pderiv j (aeval φ p) 的等价表达式。 -/ theorem pderivEqAeval_7 {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval φ p) = ∑ l, aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul, Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm, mul_left_comm]
omit [Fintype τ] in
/-- 给出 aeval x (aeval φ p) 的等价表达式。 -/ theorem aevalEq_15 {σ : Type} (φ : σ → MvPolynomial τ ℤ) (p : MvPolynomial σ ℤ) :
    aeval x (aeval φ p) = aeval (fun l => aeval x (φ l)) p := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]
/-- 给出 endMvPoly_2 x v (aeval φ p) 的等价表达式。 -/ theorem aevalEq_144 {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) :
    endMvPoly_2 x v (aeval φ p) = ∑ l, aeval (fun m => aeval x (φ m)) (pderiv l p) * endMvPoly_2 x v (φ l) := by
  simp only [endMvPoly_2, pderivEqAeval_7, map_sum, map_mul, aevalEq_15, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
end FilterAevalEqCond_2
/-- 用有限和定义 evalNe2。 -/ def evalNe2 {σ : Type} (q : ℤ) (c : ℕ) (P : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  ∑ m ∈ P.support, monomial m (P.coeff m * q ^ (c - m.sum fun _ e => e))
/-- 化简左端为 algebraMap ℤ R q ^ c * aeval z P。 -/ theorem aevalEqAlgebraMap_5 {σ R : Type} [CommRing R] [Algebra ℤ R] (q : ℤ) {c : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.totalDegree ≤ c) (z : σ → R) :
    aeval (fun l => algebraMap ℤ R q * z l) (evalNe2 q c P) = algebraMap ℤ R q ^ c * aeval z P := by
  conv_rhs => rw [P.as_sum]
  simp only [evalNe2, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := (le_totalDegree hm).trans hP
  have hprodA : (m.prod fun l e => (algebraMap ℤ R q * z l) ^ e) =
      algebraMap ℤ R q ^ (m.sum fun _ e => e) * m.prod fun l e => z l ^ e := by
    simp only [mul_pow, Finsupp.prod_mul]
    congr 1
    simp [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  have hc : algebraMap ℤ R q ^ c =
      algebraMap ℤ R q ^ (c - m.sum fun _ e => e) * algebraMap ℤ R q ^ (m.sum fun _ e => e) := by
    rw [← pow_add, Nat.sub_add_cancel hm']
  rw [hprodA, hc, map_mul, map_pow]
  ring
/-- 给出有限和的等价表达式。 -/ theorem aevalEq_120 {d : ℕ} (q : ℤ) {c : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : P.totalDegree ≤ c)
    (a t : Fin d → ℚ) :
    ∑ l, aeval (fun m => (q : ℚ) * a m) (pderiv l (evalNe2 q c P)) * ((q : ℚ) * t l) =
      (q : ℚ) ^ c * ∑ l, aeval a (pderiv l P) * t l := by
  have h := congrArg (endMvPoly_2 a t) (aevalEqAlgebraMap_5 q hP (X : Fin d → MvPolynomial (Fin d) ℤ))
  have e : ∀ m, endMvPoly_2 a t (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * t m := by
    intro m
    rw [MvPolynomial.algebraMap_eq, mulEq_291, mvPolyEq_77]
  have singleIdentity : ∀ m, aeval a (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * a m := by
    intro m
    simp [MvPolynomial.algebraMap_eq]
  rw [aevalEq_144] at h
  simp only [e, singleIdentity] at h
  rw [MvPolynomial.algebraMap_eq, ← map_pow, mulEq_291, aeval_X_left_apply] at h
  simpa [endMvPoly_2] using h
/-- 化简左端为 z.natAbs。 -/ theorem mvPolyEqNatAbs_2 {σ : Type} (z : ℤ) : supportCoeff (C z : MvPolynomial σ ℤ) = z.natAbs := by
  rw [C_apply, supportCoeffLeNatAbs]
/-- 化简左端为 1。 -/ theorem mvPolyEqOne_4 {σ : Type} (u : σ) : supportCoeff (X u : MvPolynomial σ ℤ) = 1 :=
  (supportCoeffLeNatAbs (Finsupp.single u 1) 1).trans Int.natAbs_one
/-- 化简左端为 z.natAbs。 -/ theorem mvPolyLeNatAbs {σ : Type} (z : ℤ) (u : σ) : supportCoeff (C z * X u : MvPolynomial σ ℤ) = z.natAbs := by
  rw [C_mul_X_eq_monomial, supportCoeffLeNatAbs]
/-- 以 1 作为左端的上界。 -/ theorem mvPolyLeOne_5 {σ : Type} (z : ℤ) (u : σ) :
    (C z * X u : MvPolynomial σ ℤ).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))
/-- 估计 supportCoeff (P - Q) 的上界。 -/ theorem subLeAdd_3 {σ : Type} (P Q : MvPolynomial σ ℤ) : supportCoeff (P - Q) ≤ supportCoeff P + supportCoeff Q := by
  rw [sub_eq_add_neg]
  exact (supportCoeffBound_3 _ _).trans (by rw [supportCoeffEq])
/-- 估计 supportCoeff (∑ i ∈ t, f i) 的上界。 -/ theorem sumLeCard_14 {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, supportCoeff (f i) ≤ B) : supportCoeff (∑ i ∈ t, f i) ≤ t.card * B :=
  (supportCoeffBound _ _).trans (by simpa using Finset.sum_le_card_nsmul t _ B h)
/-- 证明 (∑ i ∈ t, f i).totalDegree ≤ B。 -/ theorem totalDegreeLeB {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, (f i).totalDegree ≤ B) : (∑ i ∈ t, f i).totalDegree ≤ B :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)
/-- 证明 supportCoeff (rename f P) = supportCoeff P。 -/ theorem renameEq_3 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    supportCoeff (rename f P) = supportCoeff P := by
  classical
  unfold supportCoeff
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]
end Arithmetic.One.PderivXSubstitutionTheory
end
end

/- P.M24602 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveForm
open MvPolynomial
namespace CardAbs
namespace SmCol
open Arithmetic.submoduleMatrix.NumberFieldSide Arithmetic.submoduleMatrix.NumberFieldSide.SupportTsubTsubApplyTheory
variable {τ K : Type} [Field K] (y : τ → K)
/-- 用多项式取值定义 aevalEq_20。 -/ def aevalEq_20 (P : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ τ P).map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom
/-- 给出 (aevalEq_20 y P).eval x 的等价表达式。 -/ theorem aevalEqEqAeval (x : K) (P : MvPolynomial (Option τ) ℤ) :
    (aevalEq_20 y P).eval x = aeval (fun o : Option τ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aevalEq_20]
  | add p q hp hq => simp_all [aevalEq_20]
  | mul_X p n hp => cases n <;> simp_all [aevalEq_20]
/-- 给出 aevalEq_20 y (pderiv none P) 的等价表达式。 -/ theorem aevalEqEqPoly (P : MvPolynomial (Option τ) ℤ) :
    aevalEq_20 y (pderiv none P) = (aevalEq_20 y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aevalEq_20]
  | add p q hp hq => simp_all [aevalEq_20]
  | mul_X p n hp => cases n <;> simp_all [aevalEq_20, Derivation.leibniz] <;> ring
/-- 归纳得所列各项总次数条件。 -/ theorem pderivLeSupportCoeff {σ : Type} (i : σ) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (k : ℕ) :
    ((pderiv i)^[k] P).totalDegree ≤ g ∧ supportCoeff ((pderiv i)^[k] P) ≤ g ^ k * 2 ^ g := by
  induction k with
  | zero => exact ⟨hP.1, by simpa [supportCoeff] using hP.2⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(pderivEqZero _ i).trans ih.1, (supportCoeffLeTotalDegree _ i).trans ?_⟩
    calc _ ≤ g * (g ^ k * 2 ^ g) := Nat.mul_le_mul ih.1 ih.2
      _ = g ^ (k + 1) * 2 ^ g := by ring
/-- 证明 g ^ k * 2 ^ g ≤ 2 ^ (g * g + g)。 -/ theorem powBoundAux_1738 {g k : ℕ} (hk : k ≤ g) : g ^ k * 2 ^ g ≤ 2 ^ (g * g + g) := by
  rw [pow_add]
  refine Nat.mul_le_mul_right _ ?_
  calc g ^ k ≤ (2 ^ g) ^ k := Nat.pow_le_pow_left g.lt_two_pow_self.le k
    _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (by positivity) hk
    _ = 2 ^ (g * g) := by rw [← pow_mul]
/-- 证明 g * g + g ≤ G' g。 -/ theorem leAddRightLeSelfPowLe {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : g * g + g ≤ G' g := by
  have hidAux : id ≤ G := fun b =>
    ((Nat.le_self_pow (by omega) b).trans (Nat.pow_le_pow_left (by omega) _)).trans (hG.1.2 b)
  calc g * g + g ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le hidAux 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g
end SmCol
/-- 证明条件 LiftCountCond_5。 -/ theorem aevalEqInjective : LiftCountCond_5 := by
  intro G G' hG E g x ⟨H, hH0, boundedDegree_138, hAevalEq_5⟩
  set q := SmCol.aevalEq_20 E.y H with hq
  have hinj : Function.Injective (aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) :=
    algebraicIndependent_iff_injective_aeval.mp (E.indep.restrictScalars (K := ℚ) Int.cast_injective)
  have hq0Aux : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hH0)
  have oneLeExpExp : q.IsRoot x := by rw [Polynomial.IsRoot, hq, SmCol.aevalEqEqAeval]; exact hAevalEq_5
  set m := q.rootMultiplicity x with hMEqAdd
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hq0Aux).mpr oneLeExpExp
  have hNeA : (Polynomial.derivative^[m] q).eval x ≠ 0 := by
    rw [hMEqAdd, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hq0Aux)
  have hmgAux : m ≤ g := by
    have hdegAux : m ≤ q.natDegree := by
      by_contra h
      exact hNeA (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine hdegAux.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans boundedDegree_138.1
  have hiterImpl : ∀ k, SmCol.aevalEq_20 E.y ((pderiv none)^[k] H) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', SmCol.aevalEqEqPoly, ih]
  refine ⟨(pderiv none)^[m - 1] H, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := SmCol.pderivLeSupportCoeff none boundedDegree_138 (m - 1)
    have hG' := SmCol.leAddRightLeSelfPowLe hG g
    exact ⟨h1.trans (by omega),
      h2.trans ((SmCol.powBoundAux_1738 (by omega)).trans (Nat.pow_le_pow_right (by norm_num) hG'))⟩
  · rw [← SmCol.aevalEqEqAeval, hiterImpl]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← SmCol.aevalEqEqAeval, hiterImpl, Nat.succ_eq_add_one, hsucc]
    exact hNeA
end CardAbs
end Arithmetic.V.EffectiveForm
end
end

/- P.M34476 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide.PrimeCharPCond
open MvPolynomial
/-- 用多项式取值定义 mvPDvdEval。 -/ def mvPDvdEval {s : ℕ} (e : Fin s → ℕ) (P : mvPolyFractionRing_2 (s + 1)) : Polynomial (mvPolyFractionRing_2 s) :=
  finSuccEquiv ℤ s (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 : Fin (s + 1) → mvPolyFractionRing_2 (s + 1)) P)
/-- 用多项式取值定义 poly8。 -/ def poly8 {s : ℕ} (e : Fin s → ℕ) : mvPolyFractionRing_2 (s + 1) →+* Polynomial (mvPolyFractionRing_2 s) :=
  (finSuccEquiv ℤ s).toRingEquiv.toRingHom.comp
    (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 : Fin (s + 1) → mvPolyFractionRing_2 (s + 1))).toRingHom
/-- 由定义得 poly8 e P = mvPDvdEval e P。 -/ theorem polynomialEq_42 {s : ℕ} (e : Fin s → ℕ) (P : mvPolyFractionRing_2 (s + 1)) : poly8 e P = mvPDvdEval e P := rfl
/-- 给出 finSuccEquiv ℤ s (C c) 的等价表达式。 -/ theorem finSuccEquivEqPoly {s : ℕ} (c : ℤ) : finSuccEquiv ℤ s (C c) = Polynomial.C (C c) := by
  have h := (finSuccEquiv ℤ s).commutes c
  rw [MvPolynomial.algebraMap_eq] at h
  exact h.trans (congrArg (fun f : ℤ →+* Polynomial (mvPolyFractionRing_2 s) => f c)
    (RingHom.ext_int _ (Polynomial.C.comp (C : ℤ →+* mvPolyFractionRing_2 s))))
/-- 证明 mvPDvdEval e (C c) = Polynomial.C (C c)。 -/ theorem polynomialEq_15 {s : ℕ} (e : Fin s → ℕ) (c : ℤ) : mvPDvdEval e (C c) = Polynomial.C (C c) := by
  rw [mvPDvdEval, aeval_C, MvPolynomial.algebraMap_eq, finSuccEquivEqPoly]
/-- 证明 mvPDvdEval e (X 0) = Polynomial.X。 -/ theorem polynomialEq_22 {s : ℕ} (e : Fin s → ℕ) : mvPDvdEval e (X 0) = Polynomial.X := by
  rw [mvPDvdEval, aeval_X]
  simp only [Fin.cases_zero, finSuccEquiv_X_zero]
/-- 给出 mvPDvdEval e (X i.succ) 的等价表达式。 -/ theorem succEqPoly {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    mvPDvdEval e (X i.succ) = Polynomial.C (X i) + Polynomial.C (C (e i : ℤ)) * Polynomial.X := by
  rw [mvPDvdEval, aeval_X]
  simp only [Fin.cases_succ]
  rw [map_add, map_mul, finSuccEquiv_X_succ, finSuccEquiv_X_zero, finSuccEquivEqPoly]
/-- 证明 (mvPDvdEval e (X j)).natDegree ≤ 1。 -/ theorem natDegreeLeOne_4 {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) : (mvPDvdEval e (X j)).natDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [polynomialEq_22]
    exact Polynomial.natDegree_X_le
  · rw [succEqPoly, add_comm]
    exact Polynomial.natDegree_linear_le
/-- 证明 (mvPDvdEval e (X 0)).coeff 1 = 1。 -/ theorem coeffEqOne_11 {s : ℕ} (e : Fin s → ℕ) : (mvPDvdEval e (X 0)).coeff 1 = 1 := by
  rw [polynomialEq_22, Polynomial.coeff_X_one]
/-- 给出 (mvPDvdEval e (X i.succ)).coeff 1 的等价表达式。 -/ theorem succEq_11 {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    (mvPDvdEval e (X i.succ)).coeff 1 = C (e i : ℤ) := by
  rw [succEqPoly, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
  simp
/-- 给出 mvPDvdEval e H 的等价表达式。 -/ theorem rangeEq_40 {s : ℕ} (e : Fin s → ℕ) (H : mvPolyFractionRing_2 (s + 1)) :
    mvPDvdEval e H = ∑ a ∈ H.support, Polynomial.C (C (H.coeff a)) * ∏ j, mvPDvdEval e (X j) ^ a j := by
  rw [← polynomialEq_42]
  conv_lhs => rw [H.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul, map_prod]
  simp only [map_pow, polynomialEq_42, polynomialEq_15]
/-- 证明所列各项次数条件。 -/ theorem natDegreeEqCoeff_5 {R ι : Type} [CommRing R] (S : Finset ι) (g : ι → Polynomial R)
    (a : ι → ℕ) (hg : ∀ j, (g j).natDegree ≤ 1) :
    (∏ j ∈ S, g j ^ a j).natDegree ≤ ∑ j ∈ S, a j ∧
      (∏ j ∈ S, g j ^ a j).coeff (∑ j ∈ S, a j) = ∏ j ∈ S, (g j).coeff 1 ^ a j := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro j S hj ih
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have hp : (g j ^ a j).natDegree ≤ a j := by
      simpa using Polynomial.natDegree_pow_le_of_le (a j) (hg j)
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp ih.1, ih.2]
    congr 1
    simpa using Polynomial.coeff_pow_of_natDegree_le (m := a j) (hg j)
/-- 化简左端为 C (∏ i, (e i : ℤ) ^ a i.succ)。 -/ theorem coeffEqSucc {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) :
    ∏ j, (mvPDvdEval e (X j)).coeff 1 ^ a j = C (∏ i, (e i : ℤ) ^ a i.succ) := by
  rw [Fin.prod_univ_succ, coeffEqOne_11, one_pow, one_mul, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [succEq_11, map_pow]
/-- 证明含和的等式。 -/ theorem sumEqFinsupp_3 {s : ℕ} (a : Fin (s + 1) →₀ ℕ) :
    (a.sum fun _ k => k) = a 0 + (Finsupp.tail a).sum fun _ k => k := by
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_succ]
  simp only [Finsupp.tail_apply]
/-- 用有限和定义 supportFilter_6。 -/ def supportFilter_6 {s : ℕ} (H : mvPolyFractionRing_2 (s + 1)) : mvPolyFractionRing_2 s :=
  ∑ a ∈ H.support.filter (fun a => (a.sum fun _ k => k) = H.totalDegree), monomial (Finsupp.tail a) (H.coeff a)
/-- 化简左端为 c * ∏ i, (e i : ℤ) ^ a i.succ。 -/ theorem evalEqSucc {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) (c : ℤ) :
    eval (fun i => (e i : ℤ)) (monomial (Finsupp.tail a) c) = c * ∏ i, (e i : ℤ) ^ a i.succ := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp only [Finsupp.tail_apply]
/-- 证明所列各项次数条件。 -/ theorem natDegreeEqEval_2 {s : ℕ} (e : Fin s → ℕ) (H : mvPolyFractionRing_2 (s + 1)) :
    (mvPDvdEval e H).natDegree ≤ H.totalDegree ∧
      (mvPDvdEval e H).coeff H.totalDegree = C (eval (fun i => (e i : ℤ)) (supportFilter_6 H)) := by
  classical
  have key : ∀ a : Fin (s + 1) →₀ ℕ, (∏ j, mvPDvdEval e (X j) ^ a j).natDegree ≤ ∑ j, a j ∧
      (∏ j, mvPDvdEval e (X j) ^ a j).coeff (∑ j, a j) = C (∏ i, (e i : ℤ) ^ a i.succ) := fun a => by
    obtain ⟨h1, h2⟩ := natDegreeEqCoeff_5 Finset.univ (fun j => mvPDvdEval e (X j)) a
      (natDegreeLeOne_4 e)
    exact ⟨h1, h2.trans (coeffEqSucc e a)⟩
  have hsum : ∀ a : Fin (s + 1) →₀ ℕ, (a.sum fun _ k => k) = ∑ j, a j := fun a =>
    Finsupp.sum_fintype _ _ fun _ => rfl
  have hle : ∀ a ∈ H.support, ∑ j, a j ≤ H.totalDegree := fun a ha => (hsum a).symm.le.trans (le_totalDegree ha)
  rw [rangeEq_40]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((key a).1.trans (hle a ha)), ?_⟩
  rw [Polynomial.finsetSum_coeff, supportFilter_6]
  simp only [map_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Polynomial.coeff_C_mul]
  split_ifs with h
  · rw [← h, hsum a, (key a).2, evalEqSucc, map_mul]
  · have hlt : (∏ j, mvPDvdEval e (X j) ^ a j).natDegree < H.totalDegree :=
      (key a).1.trans_lt (lt_of_le_of_ne (hle a ha) (by rwa [hsum a] at h))
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
/-- 估计 (supportFilter_6 H).totalDegree 的上界。 -/ theorem supportFilterLeTotalDegree {s : ℕ} (H : mvPolyFractionRing_2 (s + 1)) :
    (supportFilter_6 H).totalDegree ≤ H.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (monomialLeSum _ _).trans ?_
  have h := (Finset.mem_filter.1 ha).2
  have h' := sumEqFinsupp_3 a
  omega
/-- 证明 supportFilter_6 H 非零。 -/ theorem supportFilterNeZero_2 {s : ℕ} (H : mvPolyFractionRing_2 (s + 1)) (hH : H ≠ 0) : supportFilter_6 H ≠ 0 := by
  classical
  have hNeA : H.support.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hH (support_eq_empty.1 h)
  obtain ⟨a₀, ha₀, hsup⟩ := Finset.exists_mem_eq_sup H.support hNeA fun a => a.sum fun _ k => k
  have hD : (a₀.sum fun _ k => k) = H.totalDegree := hsup.symm
  have hcoeff : (supportFilter_6 H).coeff (Finsupp.tail a₀) = H.coeff a₀ := by
    rw [supportFilter_6, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro b hb hba
      rw [if_neg]
      intro ht
      apply hba
      have hb' := (Finset.mem_filter.1 hb).2
      have h1 := sumEqFinsupp_3 b
      have h2 := sumEqFinsupp_3 a₀
      rw [ht] at h1
      have h0 : b 0 = a₀ 0 := by omega
      rw [← Finsupp.cons_tail b, ← Finsupp.cons_tail a₀, h0, ht]
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨ha₀, hD⟩) h
  intro h
  apply mem_support_iff.1 ha₀
  rw [← hcoeff, h]
  simp
/-- 选取 e 等，使所列约束同时成立。 -/ theorem totalDegreeNeLeadingCoeff {s : ℕ} (H : mvPolyFractionRing_2 (s + 1)) (hH : H ≠ 0) :
    ∃ (e : Fin s → ℕ) (h₀ : ℤ), (∀ i, e i ≤ H.totalDegree) ∧ h₀ ≠ 0 ∧ (mvPDvdEval e H).leadingCoeff = C h₀ := by
  classical
  have hE := supportFilterNeZero_2 H hH
  have hdegAux : ∀ i, (supportFilter_6 H).degreeOf i ≤ H.totalDegree := fun i =>
    (degreeOf_le_totalDegree _ i).trans (supportFilterLeTotalDegree H)
  have hx : ∃ x : Fin s → ℤ, (∀ i, x i ∈ (Finset.range (H.totalDegree + 1)).image fun k : ℕ => (k : ℤ)) ∧
      eval x (supportFilter_6 H) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hE (eq_zero_of_eval_zero_at_prod_finset _
      (fun _ => (Finset.range (H.totalDegree + 1)).image fun k : ℕ => (k : ℤ))
      (fun i => by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        exact Nat.lt_succ_of_le (hdegAux i)) hcon)
  obtain ⟨x, hxS, hNeA⟩ := hx
  choose k hk hkx using fun i => Finset.mem_image.1 (hxS i)
  have hxk : x = fun i => ((k i : ℕ) : ℤ) := funext fun i => (hkx i).symm
  rw [hxk] at hNeA
  refine ⟨k, eval (fun i => (k i : ℤ)) (supportFilter_6 H),
    fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hk i)), hNeA, ?_⟩
  obtain ⟨h1, h2⟩ := natDegreeEqEval_2 k H
  have hc : (mvPDvdEval k H).coeff H.totalDegree ≠ 0 := by
    rw [h2]
    intro h
    exact hNeA (MvPolynomial.C_injective (Fin s) ℤ (by rw [h, map_zero]))
  have hnd : (mvPDvdEval k H).natDegree = H.totalDegree := le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero hc)
  rw [Polynomial.leadingCoeff, hnd, h2]
/-- 化简左端为 aeval t P。 -/ theorem evalEqAeval_7 {s : ℕ} (e : Fin s → ℕ) (P : mvPolyFractionRing_2 (s + 1)) (t : Fin (s + 1) → ℚ) :
    (mvPDvdEval e P).eval₂ (aeval fun i => t i.succ - e i * t 0).toRingHom (t 0) = aeval t P := by
  have h : (Polynomial.eval₂RingHom (aeval fun i => t i.succ - e i * t 0).toRingHom (t 0)).comp (poly8 e) =
      (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => ?_
    · simp [polynomialEq_42, polynomialEq_15]
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp [polynomialEq_42, polynomialEq_22]
      · simp [polynomialEq_42, succEqPoly]
  exact RingHom.congr_fun h P
/-- 证明 (aeval Q P).totalDegree ≤ P.totalDegree。 -/ theorem aevalLeTotalDegree_6 {σ τ : Type} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, (Q i).totalDegree ≤ 1) (P : MvPolynomial σ ℤ) : (aeval Q P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree ha))
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul le_rfl (hQ i)).trans (mul_one _).le)
/-- 证明多项式的次数及系数界。 -/ theorem finSuccEquivCoeff_2 {X b s : ℕ} {f : mvPolyFractionRing_2 (s + 1)} (hf : MatDer X b f) (k : ℕ) :
    MatDer X b ((finSuccEquiv ℤ s f).coeff k) := by
  classical
  refine ⟨?_, le_trans ?_ hf.2⟩
  · by_cases h : (finSuccEquiv ℤ s f).coeff k = 0
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
    · exact (Nat.le_add_right _ _).trans ((totalDegree_coeff_finSuccEquiv_add_le f k h).trans hf.1)
  · have hinj : Function.Injective (Finsupp.cons k : (Fin s →₀ ℕ) → Fin (s + 1) →₀ ℕ) := fun m m' h => by
      simpa using congrArg Finsupp.tail h
    unfold supportCoeff
    calc ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support, (((finSuccEquiv ℤ s f).coeff k).coeff m).natAbs
        = ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support.map ⟨Finsupp.cons k, hinj⟩, (f.coeff m).natAbs := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun m _ => by rw [finSuccEquiv_coeff_coeff]; rfl
      _ ≤ ∑ m ∈ f.support, (f.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
          rw [mem_support_iff] at hm' ⊢
          rwa [finSuccEquiv_coeff_coeff] at hm'
/-- 化简左端为 1。 -/ theorem supportCoeffEqOne_2 {σ : Type} (i : σ) : supportCoeff (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, supportCoeffLeNatAbs]
  rfl
/-- 以 1 作为左端的上界。 -/ theorem succLeOne {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) :
    (Fin.cases (X 0) (fun i => X i.succ + C (e i : ℤ) * X 0) j : mvPolyFractionRing_2 (s + 1)).totalDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cases_zero]
    exact (totalDegree_X _).le
  · simp only [Fin.cases_succ]
    refine (totalDegree_add _ _).trans (max_le (totalDegree_X _).le ?_)
    rw [C_mul_X_eq_monomial]
    exact (monomialLeSum _ _).trans (by simp)
/-- 证明多项式的次数及系数界。 -/ theorem mvPolyGt_31 {X b s : ℕ} (e : Fin s → ℕ) (hX : 2 ≤ X) (he : ∀ i, e i ≤ b) (j : Fin (s + 1)) :
    MatDer X (b + 1) (Fin.cases (MvPolynomial.X 0) (fun i => MvPolynomial.X i.succ + C (e i : ℤ) * MvPolynomial.X 0) j :
      mvPolyFractionRing_2 (s + 1)) := by
  refine ⟨(succLeOne e j).trans (by omega), ?_⟩
  have hpowA := bLePow_4 hX (b + 1)
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cases_zero]
    rw [supportCoeffEqOne_2]
    omega
  · simp only [Fin.cases_succ]
    refine (supportCoeffBound_3 _ _).trans ?_
    rw [supportCoeffEqOne_2, C_mul_X_eq_monomial, supportCoeffLeNatAbs, Int.natAbs_natCast]
    have := he i
    omega
/-- 证明所列各项次数条件。 -/ theorem natDegreeLeB (hSC : MvPolyMaxCond) {X b s : ℕ} (e : Fin s → ℕ) (P : mvPolyFractionRing_2 (s + 1)) (hX : 2 ≤ X)
    (he : ∀ i, e i ≤ b) (hP : MatDer X b P) :
    NatDegreeCoeffCond X (b + b * (b + 1)) (mvPDvdEval e P) ∧ (mvPDvdEval e P).natDegree ≤ b := by
  have hsub := (hSC (Fin (s + 1)) X b (b + 1) P P hX).2.2.2.2.2 (Fin (s + 1)) _ hP (mvPolyGt_31 e hX he)
  have hdegAux : (mvPDvdEval e P).natDegree ≤ b := by
    rw [mvPDvdEval, natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ 0).trans
      ((aevalLeTotalDegree_6 _ (succLeOne e) P).trans hP.1)
  exact ⟨⟨hdegAux.trans (Nat.le_add_right _ _), fun k => finSuccEquivCoeff_2 hsub k⟩, hdegAux⟩
end Arithmetic.submoduleMatrix.NumberFieldSide.PrimeCharPCond
end
end

/- P.M37546 -/
section
namespace Arithmetic.submoduleMatrix.NumberFieldSide.PrimeCharPCond
open MvPolynomial IntermediateField
/-- 取值为 b + b * (b + 1)。 -/ def arithmeticSubmodMatrix_23 (b : ℕ) : ℕ := b + b * (b + 1)
/-- 用矩阵定义 arithmeticSubmodMatrix_20。 -/ def arithmeticSubmodMatrix_20 (b : ℕ) : ℕ := arithmeticSubmodMatrix_23 b + b * arithmeticSubmodMatrix_23 b + 1
/-- 用矩阵定义 arithmeticSubmodMatrix_21。 -/ def arithmeticSubmodMatrix_21 (b : ℕ) : ℕ := (b * b + 1) * arithmeticSubmodMatrix_20 b + (b * b + 1) + 1
/-- 用矩阵定义 arithmeticSubmodMatrix_19。 -/ def arithmeticSubmodMatrix_19 (b : ℕ) : ℕ := arithmeticSubmodMatrix_23 b * b + b + arithmeticSubmodMatrix_20 b
/-- 用矩阵定义 arithmeticSubmodMatrix_3。 -/ def arithmeticSubmodMatrix_3 (b : ℕ) : ℕ :=
  b * (b * b * (arithmeticSubmodMatrix_19 b + arithmeticSubmodMatrix_21 b) + b * b) + 3 * b + (arithmeticSubmodMatrix_23 b * b + b)
/-- 估计 arithmeticSubmodMatrix_23 b 的上界。 -/ theorem leAddRightLeSuccLe (b : ℕ) : arithmeticSubmodMatrix_23 b ≤ arithmeticSubmodMatrix_20 b :=
  (Nat.le_add_right (arithmeticSubmodMatrix_23 b) (b * arithmeticSubmodMatrix_23 b)).trans (Nat.le_succ _)
/-- 估计 b + 1 的上界。 -/ theorem addLePow_166 {X : ℕ} (hX : 2 ≤ X) : ∀ b : ℕ, b + 1 ≤ X ^ b
  | 0 => by simp
  | b + 1 => by
    have := addLePow_166 hX b
    rw [pow_succ]; nlinarith
/-- 证明 (x - e * y).natAbs ≤ X ^ (2 * b)。 -/ theorem natAbsLePow_11 {X b e : ℕ} {x y : ℤ} (hX : 2 ≤ X) (he : e ≤ b) (hx : x.natAbs ≤ X ^ b)
    (hy : y.natAbs ≤ X ^ b) : (x - e * y).natAbs ≤ X ^ (2 * b) := by
  have h1 : (x - e * y).natAbs ≤ x.natAbs + e * y.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_sub_le x (e * y)
  have h2 := Nat.mul_le_mul_right (X ^ b) (addLePow_166 hX b)
  have h3 := Nat.mul_le_mul he hy
  rw [two_mul, pow_add]
  nlinarith
/-- 估计 (x + ∑ i, (e i : ℤ) * y i).natAbs 的上界。 -/ theorem natAbsLePow_10 {X b s : ℕ} {x : ℤ} {e : Fin s → ℕ} {y : Fin s → ℤ} (hX : 2 ≤ X) (hs : s ≤ b)
    (he : ∀ i, e i ≤ b) (hx : x.natAbs ≤ X ^ b) (hy : ∀ i, (y i).natAbs ≤ X ^ b) :
    (x + ∑ i, (e i : ℤ) * y i).natAbs ≤ X ^ (3 * b) := by
  have hy' : ∀ i, |y i| ≤ (X : ℤ) ^ b := fun i => by have := hy i; zify at this; exact this
  have hx' : |x| ≤ (X : ℤ) ^ b := by zify at hx; exact hx
  have hP : (b : ℤ) + 1 ≤ (X : ℤ) ^ b := by exact_mod_cast addLePow_166 hX b
  have hs' : (s : ℤ) ≤ b := by exact_mod_cast hs
  have hP0 : (0 : ℤ) ≤ (X : ℤ) ^ b := by positivity
  have hsum : |∑ i, (e i : ℤ) * y i| ≤ s * (b * (X : ℤ) ^ b) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ Finset.univ, |(e i : ℤ) * y i| ≤ b * (X : ℤ) ^ b := fun i _ => by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul (by exact_mod_cast he i) (hy' i) (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp
  zify
  have h3 : (X : ℤ) ^ (3 * b) = (X : ℤ) ^ b * (X : ℤ) ^ b * (X : ℤ) ^ b := by
    rw [show 3 * b = b + b + b by ring, pow_add, pow_add]
  rw [h3]
  have hsq : 1 + (b : ℤ) * b ≤ (X : ℤ) ^ b * (X : ℤ) ^ b := by nlinarith
  have hsbAux : (s : ℤ) * (b * (X : ℤ) ^ b) ≤ b * (b * (X : ℤ) ^ b) :=
    mul_le_mul_of_nonneg_right hs' (by positivity)
  calc |x + ∑ i, (e i : ℤ) * y i| ≤ |x| + |∑ i, (e i : ℤ) * y i| := abs_add_le _ _
    _ ≤ (X : ℤ) ^ b + b * (b * (X : ℤ) ^ b) := add_le_add hx' (hsum.trans hsbAux)
    _ = (1 + (b : ℤ) * b) * (X : ℤ) ^ b := by ring
    _ ≤ (X : ℤ) ^ b * (X : ℤ) ^ b * (X : ℤ) ^ b := mul_le_mul_of_nonneg_right hsq hP0
/-- 证明 (h ^ m * c).natAbs ≤ X ^ (B * b' + b')。 -/ theorem natAbsLePow_2 {X B m b' : ℕ} {h c : ℤ} (hX : 2 ≤ X) (hh : h.natAbs ≤ X ^ B)
    (hc : c.natAbs ≤ X ^ b') (hm : m ≤ b') : (h ^ m * c).natAbs ≤ X ^ (B * b' + b') := by
  rw [Int.natAbs_mul, Int.natAbs_pow, pow_add]
  refine Nat.mul_le_mul ((Nat.pow_le_pow_left hh m).trans ?_) hc
  rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hm)
/-- 以 p.natDegree 作为多项式次数的上界。 -/ theorem polynomialLeNatDegree_3 {R : Type} [CommRing R] (p : Polynomial R) :
    (Polynomial.integralNormalization p).natDegree ≤ p.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
  rw [Polynomial.integralNormalization_coeff, ite_eq_right, Polynomial.coeff_eq_zero_of_natDegree_lt hN, zero_mul]
  intro h
  have := Polynomial.natDegree_eq_of_degree_eq_some h
  omega
/-- 证明关于系数的条件。 -/ theorem polynomialEq_17 {R : Type} [CommRing R] (n : ℕ) (z : ℕ → R) (j : ℕ) :
    (Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k).coeff j =
      if j = n then 1 else if j < n then z j else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases h1 : j = n <;> by_cases h2 : j < n <;> first | omega | simp [h1, h2, Finset.mem_range]
/-- 化简左端为 0。 -/ theorem minpolyEqZero_2 {s : ℕ} (χ : integralClosureIntermediateField s →+* ℂ) (t' : Fin s → ℚ)
    (hχ : χ.comp derivationAux_4 = (algebraMap ℚ ℂ).comp (aeval t').toRingHom) (y : integralClosureIntermediateField s) (v : ℚ)
    (hy : χ y = algebraMap ℚ ℂ v) : (minpoly (mvPolyFractionRing_2 s) y).eval₂ (aeval t').toRingHom v = 0 := by
  apply (algebraMap ℚ ℂ).injective
  rw [map_zero, Polynomial.hom_eval₂, ← hχ, ← hy, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
    minpoly.aeval, map_zero]
/-- 证明非空性。 -/ theorem leAddLeftLeAddRight (hSC : MvPolyMaxCond) (scaleAux_6 : MaxDerivationCond) (scaleAux_5 : DerivationMvPolyCond_3) (computableAux_142 : PolyMonicCond_3)
    (injectiveAlgebraMap_25 : PolyMonicCond_2) (housePhase : IntermediateFieldFiniteDimensional_5) {G : ℕ → ℕ} (hG : ∀ b, arithmeticSubmodMatrix_3 b ≤ G b) {X b s r d : ℕ}
    {a : Fin d → ℚ} (S : MvPIsLeft X b (s + 1) r a) (hd : s + 1 + r = d) (hX : 2 ≤ X) (hdb : d ≤ b)
    (hrel : MvPolyAevalCond_2 X b S.imEqLm) : Nonempty (MvPIsLeft X (G b) s (r + 1) a) := by
  obtain ⟨H, hH0, hHs, hHt⟩ := hrel
  have hb : 1 ≤ b := by omega
  have hsbAux : s + 1 ≤ b := by omega
  have hX1 : 1 ≤ X := by omega
  have hBaseMembership := hG b
  have h3bImpl : 3 * b ≤ G b := ((Nat.le_add_left (3 * b) _).trans (Nat.le_add_right _ _)).trans hBaseMembership
  have hAddEqLeAddLeft : arithmeticSubmodMatrix_23 b * b + b ≤ G b := (Nat.le_add_left _ _).trans hBaseMembership
  have hbound : ∀ β, β ≤ arithmeticSubmodMatrix_19 b + arithmeticSubmodMatrix_21 b → (s + 1) * (b * b * β + b * b) ≤ G b := fun β hβ =>
    (Nat.mul_le_mul hsbAux (Nat.add_le_add_right (Nat.mul_le_mul_left _ hβ) _)).trans
      (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans hBaseMembership)
  obtain ⟨e, h₀, he, hh₀, hlc⟩ := totalDegreeNeLeadingCoeff H hH0
  have heAux : ∀ i, e i ≤ b := fun i => (he i).trans hHs.1
  obtain ⟨hHe_6, hIndep⟩ := natDegreeLeB hSC e H hX heAux hHs
  have hScale_2 := evalEqAeval_7 e H S.imEqLm
  rw [hHt] at hScale_2
  set t' : Fin s → ℚ := fun i => S.imEqLm i.succ - e i * S.imEqLm 0 with ht'
  have hNatAbsEqBy_2 : h₀.natAbs ≤ X ^ arithmeticSubmodMatrix_23 b := by
    have h := hHe_6.2 (mvPDvdEval e H).natDegree
    rw [Polynomial.coeff_natDegree, hlc] at h
    exact natAbsLePow h
  have hD : 1 ≤ (mvPDvdEval e H).natDegree := by
    by_contra h0
    have h0Aux : (mvPDvdEval e H).natDegree = 0 := by omega
    have hc0 : (mvPDvdEval e H).coeff 0 = C h₀ := by rw [← h0Aux, Polynomial.coeff_natDegree, hlc]
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0Aux, hc0, Polynomial.eval₂_C] at hScale_2
    simp at hScale_2
    exact hh₀ hScale_2
  obtain ⟨χ, hAlgebraMap_5⟩ := scaleAux_5 s fun i => algebraMap ℚ ℂ (t' i)
  have hχ : χ.comp derivationAux_4 = (algebraMap ℚ ℂ).comp (aeval t').toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int ((χ.comp derivationAux_4).comp C)
        (((algebraMap ℚ ℂ).comp (aeval t').toRingHom).comp C)) c
    · simp [hAlgebraMap_5]
  have hDerivationEqAlgebraMap_2 : ∀ P : mvPolyFractionRing_2 s, χ (derivationAux_4 P) = algebraMap ℚ ℂ (aeval t' P) := fun P => RingHom.congr_fun hχ P
  have hDerivationEqAlgebraMap : ∀ c : ℤ, χ (derivationAux_4 (C c)) = (c : ℂ) := fun c => by rw [hDerivationEqAlgebraMap_2]; simp
  have hAddNonneg : mvPDvdEval e H ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hD; omega
  have hqm : ((Polynomial.integralNormalization (mvPDvdEval e H)).map derivationAux_4).Monic :=
    (Polynomial.monic_integralNormalization hAddNonneg).map _
  have hDerivationEqRingHom : (χ.comp derivationAux_4) (mvPDvdEval e H).leadingCoeff = (h₀ : ℂ) := by rw [hlc, RingHom.comp_apply, hDerivationEqAlgebraMap]
  have oneLeExpExp : (((Polynomial.integralNormalization (mvPDvdEval e H)).map derivationAux_4).map χ).IsRoot
      ((h₀ : ℂ) * algebraMap ℚ ℂ (S.imEqLm 0)) := by
    rw [Polynomial.IsRoot.def, Polynomial.map_map, Polynomial.eval_map, ← hDerivationEqRingHom,
      Polynomial.integralNormalization_eval₂_leadingCoeff_mul hD, hχ, ← Polynomial.hom_eval₂, hScale_2, map_zero,
      mul_zero]
  obtain ⟨τ, hEvalEq_24, hScale_6⟩ := injectiveAlgebraMap_25 s _ χ _ hqm oneLeExpExp
  have hArithActionIff : DerivationMvPolyCond X (arithmeticSubmodMatrix_20 b) τ := by
    refine computableAux_142 X (arithmeticSubmodMatrix_23 b + b * arithmeticSubmodMatrix_23 b) s _ τ hX hqm (fun j => ?_) hEvalEq_24
    rw [Polynomial.coeff_map, Polynomial.integralNormalization_coeff]
    split_ifs
    · rw [map_one]; exact lmulAux scaleAux_6 hX (numberFieldEqOne_2 scaleAux_6 hX) (Nat.zero_le _)
    · rw [hlc, map_mul, map_pow]
      refine lmulAux scaleAux_6 hX (lmulAux_2 scaleAux_6 hX (derivationAux_56 scaleAux_6 hX (hHe_6.2 j))
        (powSuccSuccMul scaleAux_6 hX (derivationAux_56 scaleAux_6 hX (mvPolyAux_284 (σ := Fin s) hNatAbsEqBy_2)) _)) ?_
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hPolyIntegral : (((Polynomial.integralNormalization (mvPDvdEval e H)).map derivationAux_4).map (integralClosureIntermediateField s).val.toRingHom).natDegree
      ≤ b := le_trans (by apply Polynomial.natDegree_map_le) (le_trans (by apply Polynomial.natDegree_map_le)
        ((polynomialLeNatDegree_3 _).trans hIndep))
  have hvalAux : ∀ y : integralClosureIntermediateField s, (integralClosureIntermediateField s).val.toRingHom y = (y : algebraicClosureIntegralClosure s) := fun _ => rfl
  obtain ⟨hIntermediateField_4, -, hCardLeG_2, hIntermediateField_5, hPeriodicEq⟩ := kLeFiniteDimensional (⊥ : IntermediateField (fractionRingAlgClosure s) (algebraicClosureIntegralClosure s)) b
    (τ : algebraicClosureIntegralClosure s) _ (hqm.map _) hPolyIntegral
    (fun j => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map, hvalAux, derivationEqAlgebraMap_3]
      exact IntermediateField.algebraMap_mem _ _)
    (Polynomial.IsRoot.map (integralClosureIntermediateField s).val.toRingHom hEvalEq_24)
  rw [IntermediateField.finrank_bot, one_mul] at hPeriodicEq
  have hDerivationEq_4 : DerivationMvPolyCond X (arithmeticSubmodMatrix_19 b) (derivationAux_4 (C (h₀ ^ (b - 1) * S.scale)) * τ) :=
    lmulAux_2 scaleAux_6 hX (derivationAux_56 scaleAux_6 hX (mvPolyAux_284 (natAbsLePow_2 hX hNatAbsEqBy_2 S.hScaleDistinct.2 (by omega)))) hArithActionIff
  have hDerivationEqBy_2 : ((derivationAux_4 (C (h₀ ^ (b - 1) * S.scale)) * τ : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) ∈ hIntermediateField_4 := by
    have hc : ((derivationAux_4 (C (h₀ ^ (b - 1) * S.scale)) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) ∈ hIntermediateField_4 := by
      rw [derivationEqAlgebraMap_3]; exact IntermediateField.algebraMap_mem _ _
    rw [MulMemClass.coe_mul]; exact mul_mem hc hCardLeG_2
  have hpowA : (h₀ : ℂ) ^ b = (h₀ : ℂ) ^ (b - 1) * h₀ := by rw [← pow_succ, Nat.sub_add_cancel hb]
  have hDerivationEq_9 : χ (derivationAux_4 (C (h₀ ^ (b - 1) * S.scale)) * τ) =
      algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * S.imEqLm 0) := by
    rw [map_mul, hDerivationEqAlgebraMap, hScale_6, map_mul, map_mul, map_pow, map_intCast, map_intCast, hpowA]
    push_cast; ring
  have hform : ∀ j : Fin r, ∃ y : integralClosureIntermediateField s, DerivationMvPolyCond X (arithmeticSubmodMatrix_21 b) y ∧
      (∃ E : IntermediateField (fractionRingAlgClosure s) (algebraicClosureIntegralClosure s), (y : algebraicClosureIntegralClosure s) ∈ E ∧ FiniteDimensional (fractionRingAlgClosure s) E ∧
        Module.finrank (fractionRingAlgClosure s) E ≤ b * b) ∧
      χ y = algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l) := by
    intro j
    obtain ⟨monicAux_38, hMs, hMatrixDistinct⟩ := S.eqnMonic j
    generalize S.eqn j = M at monicAux_38 hMs hMatrixDistinct
    generalize ∑ l, (S.left (Sum.inr j) l : ℚ) * a l = u at hMatrixDistinct ⊢
    have hEvalEq_33 : M.eval₂ (aeval S.imEqLm).toRingHom (S.scale * u) = 0 := hMatrixDistinct
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, monicAux_38.coeff_natDegree, map_one, one_mul] at hEvalEq_33
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hEvalEq_33
    have hz : ∀ k : ℕ, ∃ z : integralClosureIntermediateField s,
        DerivationMvPolyCond X ((b * (M.natDegree - k) + 1) * arithmeticSubmodMatrix_20 b + (b * (M.natDegree - k) + 1)) z ∧
        (z : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgClosure s)⟮(τ : algebraicClosureIntegralClosure s)⟯ ∧
        ∀ (χ' : integralClosureIntermediateField s →+* ℂ) (c : ℂ), χ' τ = h₀ * c →
          χ' z = h₀ ^ (b * (M.natDegree - k)) * (mvPDvdEval e (M.coeff k)).eval₂ (χ'.comp derivationAux_4) c := by
      intro k
      obtain ⟨hqS, coeffCond_101⟩ := natDegreeLeB hSC e (M.coeff k) hX heAux (hMs.2 k)
      refine evalEq_105 scaleAux_6 hX _ (hqS.mono hX1 le_rfl (leAddRightLeSuccLe b)) ?_ h₀
        (hNatAbsEqBy_2.trans (Nat.pow_le_pow_right hX1 (leAddRightLeSuccLe b))) τ hArithActionIff
      rcases lt_or_ge k M.natDegree with hk | hk
      · exact coeffCond_101.trans (Nat.le_mul_of_pos_right b (by omega))
      · rcases eq_or_lt_of_le hk with hk' | hk'
        · rw [← hk', monicAux_38.coeff_natDegree]; simp [mvPDvdEval]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk']; simp [mvPDvdEval]
    choose z hHsizeEq_2 hAdjoinMembership_2 scaleAux_7 using hz
    have hnb : M.natDegree ≤ b := hMs.1
    generalize M.natDegree = n at hEvalEq_33 hHsizeEq_2 scaleAux_7 hnb
    have hAlgebraMapEq_135 : ∀ k, χ (z k) = algebraMap ℚ ℂ ((h₀ : ℚ) ^ (b * (n - k)) * aeval S.imEqLm (M.coeff k)) := by
      intro k
      rw [scaleAux_7 k χ _ hScale_6, hχ, ← Polynomial.hom_eval₂, ht', evalEqAeval_7, map_mul, map_pow, map_intCast]
    have key : ((h₀ : ℚ) ^ b * S.scale * u) ^ n + ∑ k ∈ Finset.range n,
        (h₀ : ℚ) ^ (b * (n - k)) * aeval S.imEqLm (M.coeff k) * ((h₀ : ℚ) ^ b * S.scale * u) ^ k = 0 := by
      have e1 : ∀ k ∈ Finset.range n, (h₀ : ℚ) ^ (b * (n - k)) * aeval S.imEqLm (M.coeff k) *
          ((h₀ : ℚ) ^ b * S.scale * u) ^ k = (h₀ : ℚ) ^ (b * n) * (aeval S.imEqLm (M.coeff k) * (S.scale * u) ^ k) := by
        intro k hk
        have hk' : k ≤ n := (Finset.mem_range.mp hk).le
        have : (h₀ : ℚ) ^ (b * n) = (h₀ : ℚ) ^ (b * (n - k)) * (h₀ : ℚ) ^ (b * k) := by
          rw [← pow_add, ← mul_add, Nat.sub_add_cancel hk']
        rw [this]; ring
      have h2 : ((h₀ : ℚ) ^ b * S.scale * u) ^ n = (h₀ : ℚ) ^ (b * n) * (S.scale * u) ^ n := by ring
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, h2, ← mul_add, add_comm, hEvalEq_33, mul_zero]
    set Q : Polynomial (integralClosureIntermediateField s) := Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k
      with hQ
    have hQc : ∀ j, Q.coeff j = if j = n then 1 else if j < n then z j else 0 := polynomialEq_17 n z
    have hDegreeEqWithBot : Q.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
      rw [hQc, ite_eq_right (by omega), ite_eq_right (by omega)]
    have isMaxAux12 : Q.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hDegreeEqWithBot (by rw [hQc, ite_eq_left rfl])
    have hIsRootEqBy : (Q.map χ).IsRoot (algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * u)) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, hQ]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, hAlgebraMapEq_135]
      rw [← map_zero (algebraMap ℚ ℂ), ← key]
      simp only [map_add, map_sum, map_mul, map_pow]
    obtain ⟨y, hMinpolyEqBy_2, hScale_3⟩ := injectiveAlgebraMap_25 s Q χ _ isMaxAux12 hIsRootEqBy
    refine ⟨y, ?_, ?_, hScale_3⟩
    · refine computableAux_142 X ((b * b + 1) * arithmeticSubmodMatrix_20 b + (b * b + 1)) s Q y hX isMaxAux12 (fun k => ?_) hMinpolyEqBy_2
      rw [hQc]
      split_ifs with h1 h2
      · exact lmulAux scaleAux_6 hX (numberFieldEqOne_2 scaleAux_6 hX) (Nat.zero_le _)
      · have hm : b * (n - k) ≤ b * b := Nat.mul_le_mul_left b (by omega)
        exact lmulAux scaleAux_6 hX (hHsizeEq_2 k)
          (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ hm)) (Nat.succ_le_succ hm))
      · exact numberFieldEqZero_2 scaleAux_6 hX _
    · have hle : (fractionRingAlgClosure s)⟮(τ : algebraicClosureIntegralClosure s)⟯ ≤ hIntermediateField_4 := IntermediateField.adjoin_simple_le_iff.mpr hCardLeG_2
      obtain ⟨E, -, isAlgAux148, hToRingHom_2, hE⟩ := kLeFiniteDimensional hIntermediateField_4 n (y : algebraicClosureIntegralClosure s) (Q.map (integralClosureIntermediateField s).val.toRingHom)
        (isMaxAux12.map _) (le_trans (by apply Polynomial.natDegree_map_le) hDegreeEqWithBot)
        (fun k => by
          rw [Polynomial.coeff_map, hQc]
          split_ifs
          · rw [map_one]; exact one_mem _
          · rw [hvalAux]; exact hle (hAdjoinMembership_2 k)
          · rw [map_zero]; exact zero_mem _)
        (Polynomial.IsRoot.map (integralClosureIntermediateField s).val.toRingHom hMinpolyEqBy_2)
      exact ⟨E, isAlgAux148, hToRingHom_2, hE.trans (Nat.mul_le_mul hPeriodicEq hnb)⟩
  choose depGtSubring hform_5 hform_4 hform_3 using hform
  have hcoords : (fun j : Fin s => ∑ l, (((matrixAux_83 (r := r) e * S.left) (Sum.inl j) l : ℤ) : ℚ) * a l) = t' := by
    funext j
    simp only [matrixAux_373, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    rfl
  have hMatrixEq_20 : ∑ l, (((matrixAux_83 (r := r) e * S.left) (Sum.inr 0) l : ℤ) : ℚ) * a l = S.imEqLm 0 := by
    simp only [matrixAux_364, Fin.cons_zero]; rfl
  have hMatrixEq_98 : ∀ j : Fin r, ∑ l, (((matrixAux_83 (r := r) e * S.left) (Sum.inr j.succ) l : ℤ) : ℚ) * a l =
      ∑ l, (S.left (Sum.inr j) l : ℚ) * a l := fun j => by simp only [matrixAux_364, Fin.cons_succ]
  refine ⟨{
    left := matrixAux_83 (r := r) e * S.left
    right := S.right * matrixAux_414 (r := r) e
    inv := ⟨?_, ?_, ?_, ?_⟩
    scale := h₀ ^ b * S.scale
    hScaleDistinct := ⟨mul_ne_zero (pow_ne_zero _ hh₀) S.hScaleDistinct.1,
      (natAbsLePow_2 hX hNatAbsEqBy_2 S.hScaleDistinct.2 le_rfl).trans (Nat.pow_le_pow_right hX1 hAddEqLeAddLeft)⟩
    eqn := Fin.cons (minpoly (mvPolyFractionRing_2 s) (derivationAux_4 (C (h₀ ^ (b - 1) * S.scale)) * τ)) fun j => minpoly (mvPolyFractionRing_2 s) (depGtSubring j)
    eqnMonic := fun i => ?_ }⟩
  · show matrixAux_83 (r := r) e * S.left * (S.right * matrixAux_414 (r := r) e) = 1
    calc matrixAux_83 (r := r) e * S.left * (S.right * matrixAux_414 (r := r) e) = matrixAux_83 (r := r) e * (S.left * S.right) * matrixAux_414 (r := r) e := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [S.inv.1, Matrix.mul_one, matrixAux_356]
  · show S.right * matrixAux_414 (r := r) e * (matrixAux_83 (r := r) e * S.left) = 1
    calc S.right * matrixAux_414 (r := r) e * (matrixAux_83 (r := r) e * S.left) = S.right * (matrixAux_414 (r := r) e * matrixAux_83 (r := r) e) * S.left := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [matrixAux_357, Matrix.mul_one, S.inv.2.1]
  · intro x l
    rcases x with i | j
    · rw [matrixAux_373]
      exact (natAbsLePow_11 hX (heAux i) (S.inv.2.2.1 _ _) (S.inv.2.2.1 _ _)).trans
        (Nat.pow_le_pow_right hX1 (by omega))
    · rw [matrixAux_364]
      exact (S.inv.2.2.1 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · intro l x
    rcases x with i | j
    · rw [matrixAux_365]
      exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [matrixAux_366]
        exact (natAbsLePow_10 hX (by omega) heAux (S.inv.2.2.2 _ _) (fun _ => S.inv.2.2.2 _ _)).trans
          (Nat.pow_le_pow_right hX1 h3bImpl)
      · rw [matrixAux_378]
        exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩
      · exact (@housePhase X (arithmeticSubmodMatrix_19 b) (b * b) s hIntermediateField_4 hIntermediateField_5 _ hDerivationEqBy_2 hX (hPeriodicEq.trans (Nat.le_mul_of_pos_left b hb))
          hDerivationEq_4).1.mono hX1 le_rfl (hbound _ (Nat.le_add_right _ _))
      · simp only [Fin.cons_zero]
        rw [hcoords, hMatrixEq_20, show ((h₀ ^ b * S.scale : ℤ) : ℚ) * S.imEqLm 0 =
          (h₀ : ℚ) ^ b * S.scale * S.imEqLm 0 by push_cast; ring]
        exact minpolyEqZero_2 χ t' hχ _ _ hDerivationEq_9
    · refine ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩
      · obtain ⟨E, isAlgAux148, hToRingHom_2, hE⟩ := hform_4 j
        exact (@housePhase X (arithmeticSubmodMatrix_21 b) (b * b) s E hToRingHom_2 _ isAlgAux148 hX hE (hform_5 j)).1.mono hX1 le_rfl
          (hbound _ (Nat.le_add_left _ _))
      · simp only [Fin.cons_succ]
        rw [hcoords, hMatrixEq_98, show ((h₀ ^ b * S.scale : ℤ) : ℚ) * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l =
          (h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l by push_cast; ring]
        exact minpolyEqZero_2 χ t' hχ _ _ (hform_3 j)
end Arithmetic.submoduleMatrix.NumberFieldSide.PrimeCharPCond
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open PrimeCharPCond
/-- 证明条件 MonotoneCondCond_6。 -/ theorem arithmeticSubmodMatrix_48 : MonotoneCondCond_6 := by
  intro hSC scaleAux_6 scaleAux_5 computableAux_142 _ injectiveAlgebraMap_25 _ housePhase
  exact ⟨arithmeticSubmodMatrix_3, fun G _ hG X b s r d a S hd hX hdb hrel =>
    leAddLeftLeAddRight hSC scaleAux_6 scaleAux_5 computableAux_142 injectiveAlgebraMap_25 housePhase hG S hd hX hdb hrel⟩
end Arithmetic.submoduleMatrix.NumberFieldSide
end

/- P.M51417 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open Polynomial NumberField Height Module
/-- 估计 ‖z‖ 的上界。 -/ theorem normLeMax_8 {K : Type*} [NormedField K] {n : ℕ} (c : Fin n → K) {z : K}
    (h : z ^ n + ∑ k : Fin n, c k * z ^ (k : ℕ) = 0) : ‖z‖ ≤ max 1 (∑ k : Fin n, ‖c k‖) := by
  by_contra hlt
  push_neg at hlt
  have h1 : 1 < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hlt
  have hS : ∑ k : Fin n, ‖c k‖ < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hlt
  cases n with
  | zero => simp at h
  | succ m =>
    have heq : z ^ (m + 1) = -∑ k : Fin (m + 1), c k * z ^ (k : ℕ) := eq_neg_of_add_eq_zero_left h
    have hle : ‖z‖ ^ (m + 1) ≤ (∑ k : Fin (m + 1), ‖c k‖) * ‖z‖ ^ m := by
      calc ‖z‖ ^ (m + 1) = ‖∑ k : Fin (m + 1), c k * z ^ (k : ℕ)‖ := by rw [← norm_pow, heq, norm_neg]
        _ ≤ ∑ k : Fin (m + 1), ‖c k * z ^ (k : ℕ)‖ := norm_sum_le _ _
        _ = ∑ k : Fin (m + 1), ‖c k‖ * ‖z‖ ^ (k : ℕ) := by simp [norm_mul, norm_pow]
        _ ≤ ∑ k : Fin (m + 1), ‖c k‖ * ‖z‖ ^ m := by
            apply Finset.sum_le_sum
            intro k _
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp k.isLt))
              (norm_nonneg _)
        _ = (∑ k : Fin (m + 1), ‖c k‖) * ‖z‖ ^ m := by rw [Finset.sum_mul]
    have hpos : 0 < ‖z‖ ^ m := pow_pos (lt_trans zero_lt_one h1) _
    have hlt' : (∑ k : Fin (m + 1), ‖c k‖) * ‖z‖ ^ m < ‖z‖ ^ (m + 1) := by
      rw [pow_succ']
      exact mul_lt_mul_of_pos_right hS hpos
    linarith
/-- 给出 p.eval x 的等价表达式。 -/ theorem evalEqCoeff_11 {R : Type*} [CommRing R] {p : R[X]} (hp : p.Monic) {n : ℕ}
    (hn : p.natDegree = n) (x : R) : p.eval x = x ^ n + ∑ k : Fin n, p.coeff k * x ^ (k : ℕ) := by
  subst hn
  conv_lhs => rw [hp.as_sum]
  simp [eval_finsetSum, Finset.sum_range]
/-- 估计 (MvPolynomial.constantCoeff P).natAbs 的上界。 -/ theorem mvPolyLeSupportCoeff_2 {σ : Type} (P : MvPolynomial σ ℤ) :
    (MvPolynomial.constantCoeff P).natAbs ≤ supportCoeff P := by
  rw [MvPolynomial.constantCoeff_eq]
  unfold supportCoeff
  by_cases h : P.coeff 0 = 0
  · simp [h]
  · exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      (MvPolynomial.mem_support_iff.mpr h)
/-- 化简左端为 (MvPolynomial.aeval f).toRingHom。 -/ theorem algebraMapEqMvPoly_5 (f : Fin 0 → ℚ) :
    (algebraMap ℤ ℚ).comp MvPolynomial.constantCoeff = (MvPolynomial.aeval f).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => i.elim0)
  simp
/-- 证明 |(z : ℝ)| ≤ N。 -/ theorem nBound_30 {z : ℤ} {N : ℕ} (h : z.natAbs ≤ N) : |(z : ℝ)| ≤ N := by
  have h' : |z| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
  exact_mod_cast h'
/-- 证明 aeval x (Algebra.lmul ℚ F x).charpoly = 0。 -/ theorem aevalEqZero_80 {F : Type} [Field F] [NumberField F] (x : F) :
    aeval x (Algebra.lmul ℚ F x).charpoly = 0 := by
  have h := LinearMap.aeval_self_charpoly (Algebra.lmul ℚ F x)
  rw [aeval_algHom_apply] at h
  have h1 := LinearMap.congr_fun h 1
  simpa using h1
/-- 估计 logHeight₁ y 的上界。 -/ theorem logHeightLeFinrank_33 {F : Type} [Field F] [NumberField F] {y : F} (hy : IsIntegral ℤ y)
    {R : ℝ} (hR : 1 ≤ R) (h : ∀ v : InfinitePlace F, v y ≤ R) :
    logHeight₁ y ≤ finrank ℚ F * Real.log R := by
  have h2 : ∀ w : FinitePlace F, max (w y) 1 = 1 := fun w => by
    refine max_eq_right ?_
    rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
    exact FinitePlace.norm_le_one F w.maximalIdeal ⟨y, hy⟩
  have hm : mulHeight₁ y ≤ R ^ finrank ℚ F := by
    rw [NumberField.mulHeight₁_eq]
    simp only [h2, finprod_one, mul_one]
    calc ∏ v : InfinitePlace F, max (v y) 1 ^ v.mult ≤ ∏ v : InfinitePlace F, R ^ v.mult := by
          gcongr with v _
          exact max_le (h v) hR
      _ = R ^ finrank ℚ F := by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  calc logHeight₁ y = Real.log (mulHeight₁ y) := rfl
    _ ≤ Real.log (R ^ finrank ℚ F) := Real.log_le_log (zero_lt_one.trans_le (one_le_mulHeight₁ y)) hm
    _ = finrank ℚ F * Real.log R := Real.log_pow _ _
/-- 取值为 b * (b + 6) + 1。 -/ def arithmeticSubmodMatrix_4 (b : ℕ) : ℕ := b * (b + 6) + 1
/-- 估计 AbcStatement.ht x₀ 的上界。 -/ theorem abcStatementLtLog (X b d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
    (hd : finrank ℚ F = d) (hX : 2 ≤ X) (hb : d ≤ b) (S : MvPIsLeft X b 0 d (lmulCharpoly d x₀)) :
    AbcStatement.ht x₀ < (arithmeticSubmodMatrix_4 b : ℝ) * Real.log X := by
  classical
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  set E : ℝ := (X : ℝ) ^ b with hBall2
  have hE1 : 1 ≤ E := one_le_pow₀ hX1
  have hE0 : 0 ≤ E := zero_le_one.trans hE1
  have hXE : ∀ {z : ℤ}, z.natAbs ≤ X ^ b → |(z : ℝ)| ≤ E := fun h => by
    rw [hBall2]; exact_mod_cast nBound_30 h
  have hEMembership : (b : ℝ) ≤ E := by
    rw [hBall2]; exact_mod_cast (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b))
  have hSubmodEq_3 : (d : ℝ) ≤ E := (Nat.cast_le.mpr hb).trans hEMembership
  have hm : ∀ i : Fin d, ∃ m : ℤ,
      (S.scale : ℚ) * ∑ l, (S.left (.inr i) l : ℚ) * lmulCharpoly d x₀ l = m ∧ |(m : ℝ)| ≤ E * E := by
    intro i
    obtain ⟨hmonAux, ⟨hdegAux, finsuppSingle_53⟩, oneLeExpExp⟩ := S.eqnMonic i
    rw [← algebraMapEqMvPoly_5, ← eval₂_map, ← aeval_def] at oneLeExpExp
    have hpmon : ((S.eqn i).map MvPolynomial.constantCoeff).Monic := hmonAux.map _
    obtain ⟨m, hm⟩ := isInteger_of_is_root_of_monic hpmon oneLeExpExp
    refine ⟨m, by rw [← hm]; simp, ?_⟩
    have hPolyEq_9 := oneLeExpExp
    rw [← hm, aeval_def, ← eval_map,
      evalEqCoeff_11 (hpmon.map (algebraMap ℤ ℚ)) rfl] at hPolyEq_9
    set n := (((S.eqn i).map MvPolynomial.constantCoeff).map (algebraMap ℤ ℚ)).natDegree with hn
    have hnb : n ≤ b := by
      rw [hn, hpmon.natDegree_map, hmonAux.natDegree_map]; exact hdegAux
    have hR : (m : ℝ) ^ n + ∑ k : Fin n,
        ((MvPolynomial.constantCoeff ((S.eqn i).coeff k) : ℤ) : ℝ) * (m : ℝ) ^ (k : ℕ) = 0 := by
      have h := congrArg (fun r : ℚ => (r : ℝ)) hPolyEq_9
      simpa [coeff_map] using h
    have hc := normLeMax_8 _ hR
    simp only [Real.norm_eq_abs] at hc
    have hsum : ∑ k : Fin n, |((MvPolynomial.constantCoeff ((S.eqn i).coeff k) : ℤ) : ℝ)| ≤ E * E := by
      calc ∑ k : Fin n, |((MvPolynomial.constantCoeff ((S.eqn i).coeff k) : ℤ) : ℝ)|
          ≤ ∑ _k : Fin n, E :=
            Finset.sum_le_sum fun k _ => hXE ((mvPolyLeSupportCoeff_2 _).trans (finsuppSingle_53 k).2)
        _ = n * E := by simp
        _ ≤ E * E := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hnb).trans hEMembership) hE0
    exact hc.trans (max_le (one_le_mul_of_one_le_of_one_le hE1 hE1) hsum)
  choose m hmqAux hmb using hm
  have injectiveAlgebraMap_25 := S.inv.2.1
  set c : Fin d → ℤ := fun l => ∑ i, S.right l (.inr i) * m i with hCEqAdd
  have hc : ∀ l, (S.scale : ℚ) * lmulCharpoly d x₀ l = (c l : ℚ) := by
    intro l
    have e : ∀ l', ((S.right * S.left) l l' : ℚ) = if l = l' then 1 else 0 := by
      intro l'; rw [injectiveAlgebraMap_25, Matrix.one_apply]; split_ifs <;> simp
    have h1 : lmulCharpoly d x₀ l =
        ∑ j, (S.right l j : ℚ) * ∑ l', (S.left j l' : ℚ) * lmulCharpoly d x₀ l' := by
      calc lmulCharpoly d x₀ l = ∑ l', (if l = l' then (1 : ℚ) else 0) * lmulCharpoly d x₀ l' := by simp
        _ = ∑ l', ((S.right * S.left) l l' : ℚ) * lmulCharpoly d x₀ l' := by simp only [e]
        _ = _ := by
          simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum,
            mul_assoc]
          exact Finset.sum_comm
    rw [h1, Finset.mul_sum, Fintype.sum_sum_type]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, hCEqAdd, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hmqAux i]
    ring
  have hcb : ∀ l, |(c l : ℝ)| ≤ E * (E * (E * E)) := by
    intro l
    calc |(c l : ℝ)| = |∑ i, (S.right l (.inr i) : ℝ) * (m i : ℝ)| := by simp [hCEqAdd]
      _ ≤ ∑ i, |(S.right l (.inr i) : ℝ) * (m i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, E * (E * E) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hXE (S.inv.2.2.2 l (.inr i))) (hmb i) (abs_nonneg _) hE0
      _ = d * (E * (E * E)) := by simp
      _ ≤ E * (E * (E * E)) := mul_le_mul_of_nonneg_right hSubmodEq_3 (by positivity)
  have hLmulEqLinearMap : (Algebra.lmul ℚ F x₀).charpoly.Monic := LinearMap.charpoly_monic _
  have hAlgebraMapEq_29 : x₀ ^ d + ∑ k : Fin d, algebraMap ℚ F (lmulCharpoly d x₀ k) * x₀ ^ (k : ℕ) = 0 := by
    have h0 := aevalEqZero_80 x₀
    rw [aeval_def, ← eval_map, evalEqCoeff_11 (hLmulEqLinearMap.map (algebraMap ℚ F))
      (by rw [hLmulEqLinearMap.natDegree_map, LinearMap.charpoly_natDegree, hd])] at h0
    simpa [coeff_map, lmulCharpoly] using h0
  have hg0 : (S.scale : F) ≠ 0 := Int.cast_ne_zero.mpr S.hScaleDistinct.1
  set c' : Fin d → ℤ := fun i => S.scale ^ (d - 1 - (i : ℕ)) * c i with algebraMapAux_190
  have hcF : ∀ l, (c l : F) = (S.scale : F) * algebraMap ℚ F (lmulCharpoly d x₀ l) := by
    intro l
    rw [← map_intCast (algebraMap ℚ F), ← hc l, map_mul, map_intCast]
  have hz : ((S.scale : F) * x₀) ^ d + ∑ i : Fin d, (c' i : F) * ((S.scale : F) * x₀) ^ (i : ℕ) = 0 := by
    have key : ∀ i : Fin d, (c' i : F) * ((S.scale : F) * x₀) ^ (i : ℕ) =
        (S.scale : F) ^ d * (algebraMap ℚ F (lmulCharpoly d x₀ i) * x₀ ^ (i : ℕ)) := by
      intro i
      have hi : d - 1 - (i : ℕ) + 1 + (i : ℕ) = d := by have := i.isLt; omega
      calc (c' i : F) * ((S.scale : F) * x₀) ^ (i : ℕ)
          = (S.scale : F) ^ (d - 1 - (i : ℕ) + 1 + (i : ℕ)) *
              (algebraMap ℚ F (lmulCharpoly d x₀ i) * x₀ ^ (i : ℕ)) := by
            simp only [algebraMapAux_190, Int.cast_mul, Int.cast_pow, hcF]
            ring
        _ = _ := by rw [hi]
    rw [Finset.sum_congr rfl (fun i _ => key i), ← Finset.mul_sum, mul_pow, ← mul_add, hAlgebraMapEq_29, mul_zero]
  have hzint : IsIntegral ℤ ((S.scale : F) * x₀) := by
    refine ⟨Polynomial.X ^ d + ∑ i : Fin d, C (c' i) * Polynomial.X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
    simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C]
    simpa using hz
  set B : ℝ := E * (E ^ b * (E * (E * (E * E)))) with hBdefA
  have hB1 : 1 ≤ B := by
    rw [hBdefA]
    exact one_le_mul_of_one_le_of_one_le hE1 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE1)
      (one_le_mul_of_one_le_of_one_le hE1 (one_le_mul_of_one_le_of_one_le hE1
        (one_le_mul_of_one_le_of_one_le hE1 hE1))))
  have hNormEqBy_2 : ∀ i, ‖((c' i : ℤ) : ℂ)‖ ≤ E ^ b * (E * (E * (E * E))) := by
    intro i
    rw [Complex.norm_intCast]
    simp only [algebraMapAux_190, Int.cast_mul, Int.cast_pow, abs_mul, abs_pow]
    refine mul_le_mul ?_ (hcb i) (abs_nonneg _) (pow_nonneg hE0 _)
    calc |(S.scale : ℝ)| ^ (d - 1 - (i : ℕ)) ≤ E ^ (d - 1 - (i : ℕ)) :=
          pow_le_pow_left₀ (abs_nonneg _) (hXE S.hScaleDistinct.2) _
      _ ≤ E ^ b := pow_le_pow_right₀ hE1 (by omega)
  have hzvImpl : ∀ v : InfinitePlace F, v ((S.scale : F) * x₀) ≤ B := by
    intro v
    rw [← v.norm_embedding_eq]
    have oneLeExpExp : (v.embedding ((S.scale : F) * x₀)) ^ d +
        ∑ i : Fin d, ((c' i : ℤ) : ℂ) * (v.embedding ((S.scale : F) * x₀)) ^ (i : ℕ) = 0 := by
      have h := congrArg v.embedding hz
      simpa using h
    refine (normLeMax_8 _ oneLeExpExp).trans (max_le hB1 ?_)
    calc ∑ i : Fin d, ‖((c' i : ℤ) : ℂ)‖ ≤ ∑ _i : Fin d, E ^ b * (E * (E * (E * E))) :=
          Finset.sum_le_sum fun i _ => hNormEqBy_2 i
      _ = d * (E ^ b * (E * (E * (E * E)))) := by simp
      _ ≤ B := by rw [hBdefA]; exact mul_le_mul_of_nonneg_right hSubmodEq_3 (by positivity)
  have hgvImpl : ∀ v : InfinitePlace F, v (S.scale : F) ≤ E := by
    intro v
    rw [← v.norm_embedding_eq, map_intCast, Complex.norm_intCast]
    exact hXE S.hScaleDistinct.2
  have hgint : IsIntegral ℤ (S.scale : F) := by
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F S.scale))
  have botAux_2 := logHeightLeFinrank_33 hzint hB1 hzvImpl
  have hMulEqOne_3 := logHeightLeFinrank_33 hgint hE1 hgvImpl
  rw [hd] at botAux_2 hMulEqOne_3
  have hx : x₀ = ((S.scale : F) * x₀) * (S.scale : F)⁻¹ := by field_simp
  have hhx : logHeight₁ x₀ ≤ d * (Real.log B + Real.log E) := by
    calc logHeight₁ x₀ = logHeight₁ (((S.scale : F) * x₀) * (S.scale : F)⁻¹) := by rw [← hx]
      _ ≤ logHeight₁ ((S.scale : F) * x₀) + logHeight₁ (S.scale : F)⁻¹ := logHeight₁_mul_le _ _
      _ = logHeight₁ ((S.scale : F) * x₀) + logHeight₁ (S.scale : F) := by rw [logHeight₁_inv]
      _ ≤ d * Real.log B + d * Real.log E := add_le_add botAux_2 hMulEqOne_3
      _ = d * (Real.log B + Real.log E) := by ring
  have hDPos : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hLogEqLogLeLog : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hLog20 : Real.log E = b * Real.log X := by rw [hBall2, Real.log_pow]
  have hLogBound_43 : Real.log B = (b + 5) * Real.log E := by
    have hBEImpl : B = E ^ (b + 5) := by rw [hBdefA]; ring
    rw [hBEImpl, Real.log_pow]; push_cast; ring
  have hRkE : AbcStatement.ht x₀ ≤ Real.log B + Real.log E := by
    unfold AbcStatement.ht
    rw [hd, div_le_iff₀ hDPos]
    linarith
  have hfin : Real.log B + Real.log E = (b * (b + 6) : ℝ) * Real.log X := by
    rw [hLogBound_43, hLog20]; ring
  unfold arithmeticSubmodMatrix_4
  push_cast
  linarith
/-- 证明条件 MonotoneCond_2 NumFieldFinrankCond_28。 -/ theorem monotoneCond_2 : MonotoneCond_2 NumFieldFinrankCond_28 := by
  refine ⟨arithmeticSubmodMatrix_4, fun G _ hG X b d F _ _ x₀ hd hX hb S => ?_⟩
  refine (abcStatementLtLog X b d F x₀ hd hX hb S).trans_le ?_
  have diffExp : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG b) diffExp
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

/- P.M89428 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open Polynomial NumberField
namespace NumFieldLogHeightCond_5
/-- 归纳得所列各项系数条件。 -/ theorem isIntegralLeCard {ι : Type} {c : ι → ℂ} {N : ℕ} {H : ℝ} (hH : 1 ≤ H)
    (hN : ∀ i, IsIntegral ℤ ((N : ℂ) * c i)) (hc : ∀ i, ‖c i‖ ≤ H) (t : Finset ι) (k : ℕ) :
    IsIntegral ℤ ((N : ℂ) ^ t.card * (∏ i ∈ t, (X - C (c i))).coeff k) ∧
      ‖(∏ i ∈ t, (X - C (c i))).coeff k‖ ≤ (2 * H) ^ t.card := by
  classical
  induction t using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, pow_zero, one_mul, coeff_one]
    split_ifs
    · exact ⟨isIntegral_one, norm_one.le⟩
    · exact ⟨isIntegral_zero, norm_zero.le.trans zero_le_one⟩
  | insert a t ha ih =>
    have hpos : 0 ≤ (2 * H) ^ t.card := pow_nonneg (by linarith) _
    have shift : IsIntegral ℤ ((N : ℂ) ^ t.card * (X * ∏ i ∈ t, (X - C (c i))).coeff k) ∧
        ‖(X * ∏ i ∈ t, (X - C (c i))).coeff k‖ ≤ (2 * H) ^ t.card := by
      rcases k with _ | k
      · rw [coeff_X_mul_zero, mul_zero, norm_zero]
        exact ⟨isIntegral_zero, hpos⟩
      · rw [coeff_X_mul]
        exact ih k
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, sub_mul, coeff_sub, coeff_C_mul]
    constructor
    · have h := ((isIntegral_natCast N).mul shift.1).sub ((hN a).mul (ih k).1)
      convert h using 1
      ring
    · refine (norm_sub_le _ _).trans ?_
      have h := mul_le_mul (hc a) (ih k).2 (norm_nonneg _) (zero_le_one.trans hH)
      have h' := le_mul_of_one_le_left hpos hH
      rw [norm_mul, pow_succ]
      linarith [shift.2]
/-- 证明 ‖φ x‖ ≤ Height.mulHeight₁ x。 -/ theorem normLeHeight_3 {F : Type} [Field F] [NumberField F] (φ : F →+* ℂ) (x : F) :
    ‖φ x‖ ≤ Height.mulHeight₁ x := by
  classical
  have mul : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → 1 ≤ a * b := fun _ _ => one_le_mul_of_one_le_of_one_le
  have finite : 1 ≤ ∏ᶠ v : FinitePlace F, max (v x) 1 :=
    finprod_induction (fun y : ℝ => 1 ≤ y) le_rfl mul fun _ => le_max_right _ _
  have others : 1 ≤ ∏ v ∈ Finset.univ.erase (InfinitePlace.mk φ), max (v x) 1 ^ v.mult :=
    Finset.prod_induction _ (fun y : ℝ => 1 ≤ y) mul le_rfl fun _ _ => one_le_pow₀ (le_max_right _ _)
  have own : ‖φ x‖ ≤ max (InfinitePlace.mk φ x) 1 ^ (InfinitePlace.mk φ).mult :=
    (le_max_left (InfinitePlace.mk φ x) 1).trans (le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_ne_zero)
  rw [NumberField.mulHeight₁_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (InfinitePlace.mk φ)), mul_assoc]
  exact own.trans (le_mul_of_one_le_right ((norm_nonneg _).trans own) (mul _ _ others finite))
/-- 证明 Height.mulHeight₁ q ≤ A * n。 -/ theorem heightLeMul_3 {q : ℚ} {n : ℕ} {z : ℤ} {A : ℝ} (hn : n ≠ 0) (hz : (z : ℚ) = n * q) (hA : 1 ≤ A)
    (hq : |(q : ℝ)| ≤ A) : Height.mulHeight₁ q ≤ A * n := by
  have e : q = Rat.divInt z n := by
    rw [Rat.divInt_eq_div, hz, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]
  have dvd : (q.den : ℤ) ∣ n := by
    rw [e]
    exact Rat.den_dvd z n
  have den : (q.den : ℝ) ≤ n := Nat.cast_le.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Int.natCast_dvd_natCast.1 dvd))
  have num : (q.num : ℝ) = q * q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
  rw [Rat.mulHeight₁_eq_max, Nat.cast_max]
  refine max_le ?_ (den.trans (le_mul_of_one_le_left (Nat.cast_nonneg n) hA))
  rw [Nat.cast_natAbs, Int.cast_abs, num, abs_mul, Nat.abs_cast]
  exact mul_le_mul hq den (Nat.cast_nonneg _) (zero_le_one.trans hA)
/-- 取值为 2 * b ^ 2 + 3 * b。 -/ def mulHeightAux (b : ℕ) : ℕ := 2 * b ^ 2 + 3 * b
/-- 证明条件 NumFieldLmulCharpolyCond_2 G。 -/ theorem equivFinOfCardEqAlgHom (hC : NumFieldFinrankCond_61) {G : ℕ → ℕ} (hG : ∀ b, mulHeightAux b ≤ G b) :
    NumFieldLmulCharpolyCond_2 G := by
  intro X b s r d F _ _ x₀ S hd hX hdb diffExp i
  have σ : Fin d ≃ (F →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq ((AlgHom.card ℚ F ℂ).trans hd)).symm
  obtain ⟨N, inlInr, hNsubH, hN⟩ := exists_nat_le_mulHeight₁ x₀
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hXE : (X : ℝ) ≤ Real.exp (AbcStatement.ht x₀) := (Real.log_le_iff_le_exp (by linarith)).1 diffExp
  have hRkE : 0 ≤ AbcStatement.ht x₀ := (Real.log_natCast_nonneg X).trans diffExp
  have hH : Height.mulHeight₁ x₀ = Real.exp (AbcStatement.ht x₀) ^ d := by
    have hd0Aux : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hd ▸ Module.finrank_pos.ne')
    rw [← Real.exp_nat_mul, AbcStatement.ht, hd, mul_div_cancel₀ _ hd0Aux, Height.logHeight₁_eq_log_mulHeight₁,
      Real.exp_log (Height.mulHeight₁_pos x₀)]
  have coeff : ∀ l, (∃ z : ℤ, (z : ℚ) = (N ^ d : ℕ) * lmulCharpoly d x₀ l) ∧
      |(lmulCharpoly d x₀ l : ℝ)| ≤ (2 * Height.mulHeight₁ x₀) ^ d := fun l => by
    have h := isIntegralLeCard (c := fun j => σ j x₀) (N := N) (Height.one_le_mulHeight₁ x₀)
      (fun j => by simpa using map_isIntegral_int (σ j) hN) (fun j => normLeHeight_3 (σ j).toRingHom x₀)
      Finset.univ l
    rw [← hC F σ x₀ hd, coeff_map, Finset.card_univ, Fintype.card_fin] at h
    refine ⟨IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (B := ℂ)).1 ?_), ?_⟩
    · rw [map_mul, map_natCast, Nat.cast_pow]
      exact h.1
    · rw [← Complex.norm_ratCast]
      exact h.2
  choose z hz using fun l => (coeff l).1
  generalize hE : Real.exp (AbcStatement.ht x₀) = E at hXE hH
  have hE2Aux : 2 ≤ E := hX2.trans hXE
  have hE1 : 1 ≤ E := by linarith
  have size : |(S.imEqLm i : ℝ)| ≤ E ^ d * (E ^ b * (E * E ^ d) ^ d) := by
    have term : ∀ l, |((S.left (.inl i) l : ℤ) : ℝ) * (lmulCharpoly d x₀ l : ℝ)| ≤ E ^ b * (E * E ^ d) ^ d := fun l => by
      have left : |((S.left (.inl i) l : ℤ) : ℝ)| ≤ (X : ℝ) ^ b := by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact_mod_cast S.inv.2.2.1 (.inl i) l
      have right := (coeff l).2
      rw [hH] at right
      rw [abs_mul]
      refine mul_le_mul (left.trans ?_) (right.trans ?_) (abs_nonneg _) (by positivity) <;> gcongr
    have card : (d : ℝ) ≤ E ^ d := by
      have two : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast Nat.lt_two_pow_self.le
      exact two.trans (by gcongr)
    rw [MvPIsLeft.imEqLm]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => term l).trans ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    gcongr
  have den : ((∑ l, S.left (.inl i) l * z l : ℤ) : ℚ) = (N ^ d : ℕ) * S.imEqLm i := by
    rw [MvPIsLeft.imEqLm, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [Int.cast_mul, hz, mul_left_comm]
  have height : Height.mulHeight₁ (S.imEqLm i) ≤ E ^ G b := by
    have expand : E ^ d * (E ^ b * (E * E ^ d) ^ d) = E ^ (d + (b + (d + 1) * d)) := by ring
    rw [expand] at size
    rw [hH] at hNsubH
    calc Height.mulHeight₁ (S.imEqLm i) ≤ E ^ (d + (b + (d + 1) * d)) * (N ^ d : ℕ) :=
          heightLeMul_3 (pow_ne_zero d inlInr) den (one_le_pow₀ hE1) size
      _ ≤ E ^ (d + (b + (d + 1) * d)) * (E ^ d) ^ d := by
          rw [Nat.cast_pow]
          gcongr
      _ ≤ E ^ G b := by
          rw [← pow_mul, ← pow_add]
          exact pow_le_pow_right₀ hE1 (le_trans (by rw [mulHeightAux]; nlinarith [Nat.mul_le_mul hdb hdb]) (hG b))
  rw [Height.logHeight₁_eq_log_mulHeight₁, Real.log_le_iff_le_exp (Height.mulHeight₁_pos _), Real.exp_nat_mul, hE]
  exact height
end NumFieldLogHeightCond_5
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

/- P.M09593 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open MvPolynomial
namespace ArithSubmodMatrixCond_19
/-- 证明关于有限和的条件。 -/ theorem sumEq_252 {ω : ℂ} {n : ℕ} (hω : IsPrimitiveRoot ω n) {m a : ℕ} (hm : m < n)
    (ha : a < n) :
    ∑ j : Fin n, (ω ^ (m + (n - a))) ^ (j : ℕ) = if m = a then (n : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (ω ^ (m + (n - a))) ^ j)]
  split_ifs with h
  · subst h
    have h1 : ω ^ (m + (n - m)) = 1 := by rw [Nat.add_sub_cancel' hm.le]; exact hω.pow_eq_one
    simp [h1]
  · have hNeA : ω ^ (m + (n - a)) ≠ 1 := by
      rw [Ne, hω.pow_eq_one_iff_dvd]
      rintro ⟨c, hc⟩
      rcases c with _ | _ | c
      · omega
      · omega
      · have h2 : n * 2 ≤ n * (c + 1 + 1) := Nat.mul_le_mul_left n (by omega)
        omega
    rw [geom_sum_eq hNeA, div_eq_zero_iff]
    left
    rw [sub_eq_zero, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
/-- 给出有限和的等价表达式。 -/ theorem aevalEqCard {σ : Type} [Fintype σ] [DecidableEq σ] (P : MvPolynomial σ ℤ) {ω : ℂ} {n : ℕ}
    (hω : IsPrimitiveRoot ω n) (hn : P.totalDegree < n) (a : σ →₀ ℕ) (ha : ∀ i, a i < n) (r : ℂ) :
    ∑ j : σ → Fin n, aeval (fun i => r * ω ^ (j i : ℕ)) P * ∏ i, (ω ^ (n - a i)) ^ (j i : ℕ) =
      (n : ℂ) ^ Fintype.card σ * (∏ i, r ^ a i) * (P.coeff a : ℂ) := by
  classical
  have hd : ∀ d ∈ P.support, ∀ i, d i < n := fun d hdP i =>
    lt_of_le_of_lt ((Finsupp.le_degree i d).trans (le_totalDegree hdP)) hn
  have hexpAux : ∀ j : σ → Fin n, aeval (fun i => r * ω ^ (j i : ℕ)) P =
      ∑ d ∈ P.support, (P.coeff d : ℂ) * ∏ i, (r * ω ^ (j i : ℕ)) ^ d i := by
    intro j
    simp only [aeval_def, eval₂_eq', algebraMap_int_eq, eq_intCast]
  have key : ∀ d ∈ P.support, ∑ j : σ → Fin n,
      (∏ i, (r * ω ^ (j i : ℕ)) ^ d i) * ∏ i, (ω ^ (n - a i)) ^ (j i : ℕ) =
      ∏ i, (r ^ d i * if d i = a i then (n : ℂ) else 0) := by
    intro d hdP
    have h1 : ∀ i, r ^ d i * (if d i = a i then (n : ℂ) else 0) =
        ∑ k : Fin n, r ^ d i * (ω ^ (d i + (n - a i))) ^ (k : ℕ) := by
      intro i
      rw [← Finset.mul_sum, sumEq_252 hω (hd d hdP i) (ha i)]
    simp only [h1]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  calc ∑ j : σ → Fin n, aeval (fun i => r * ω ^ (j i : ℕ)) P * ∏ i, (ω ^ (n - a i)) ^ (j i : ℕ)
      = ∑ d ∈ P.support, (P.coeff d : ℂ) * ∑ j : σ → Fin n,
          (∏ i, (r * ω ^ (j i : ℕ)) ^ d i) * ∏ i, (ω ^ (n - a i)) ^ (j i : ℕ) := by
        simp only [hexpAux, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ d ∈ P.support, (P.coeff d : ℂ) * ∏ i, (r ^ d i * if d i = a i then (n : ℂ) else 0) :=
        Finset.sum_congr rfl fun d hdP => by rw [key d hdP]
    _ = (P.coeff a : ℂ) * ∏ i, (r ^ a i * (n : ℂ)) := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro d _ hda
          obtain ⟨i, hi⟩ : ∃ i, d i ≠ a i := by
            by_contra h
            exact hda (Finsupp.ext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
        · intro ha'
          rw [notMem_support_iff.1 ha', Int.cast_zero, zero_mul]
    _ = (n : ℂ) ^ Fintype.card σ * (∏ i, r ^ a i) * (P.coeff a : ℂ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        ring
/-- 估计 |(P.coeff a : ℝ)| * r ^ (∑ i, a i) 的上界。 -/ theorem coeffLeTrans {σ : Type} [Fintype σ] [DecidableEq σ] (P : MvPolynomial σ ℤ) (M r : ℝ) (hr : 0 ≤ r)
    (hP : ∀ t : σ → ℂ, (∀ i, ‖t i‖ ≤ r) → ‖aeval t P‖ ≤ M) (a : σ →₀ ℕ) :
    |(P.coeff a : ℝ)| * r ^ (∑ i, a i) ≤ M := by
  classical
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hP (fun _ => 0) (fun _ => by simp [hr]))
  by_cases hAsIdealIffVal : a ∈ P.support
  swap
  · rw [notMem_support_iff.1 hAsIdealIffVal, Int.cast_zero, abs_zero, zero_mul]
    exact hM
  have hn0Aux : P.totalDegree + 1 ≠ 0 := Nat.succ_ne_zero _
  have hω := Complex.isPrimitiveRoot_exp (P.totalDegree + 1) hn0Aux
  have hOneDistinct_2 := hω.norm'_eq_one hn0Aux
  have ha : ∀ i, a i < P.totalDegree + 1 := fun i =>
    Nat.lt_succ_of_le ((Finsupp.le_degree i a).trans (le_totalDegree hAsIdealIffVal))
  have h := aevalEqCard P hω (Nat.lt_succ_self _) a ha (r : ℂ)
  set n := P.totalDegree + 1 with hn
  set ω := Complex.exp (2 * Real.pi * Complex.I / n) with expAux_161
  have hnorm : ‖∑ j : σ → Fin n, aeval (fun i => (r : ℂ) * ω ^ (j i : ℕ)) P *
      ∏ i, (ω ^ (n - a i)) ^ (j i : ℕ)‖ ≤ (n : ℝ) ^ Fintype.card σ * M := by
    calc _ ≤ ∑ j : σ → Fin n, ‖aeval (fun i => (r : ℂ) * ω ^ (j i : ℕ)) P *
          ∏ i, (ω ^ (n - a i)) ^ (j i : ℕ)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : σ → Fin n, M := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, norm_prod]
          simp only [norm_pow, hOneDistinct_2, one_pow, Finset.prod_const_one, mul_one]
          apply hP
          intro i
          rw [norm_mul, norm_pow, hOneDistinct_2, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hr]
      _ = (n : ℝ) ^ Fintype.card σ * M := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
          push_cast
          ring
  rw [h, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_prod, Complex.norm_intCast] at hnorm
  simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at hnorm
  rw [Finset.prod_pow_eq_pow_sum] at hnorm
  have hnpos : (0 : ℝ) < (n : ℝ) ^ Fintype.card σ := by positivity
  have h2 : (n : ℝ) ^ Fintype.card σ * (|(P.coeff a : ℝ)| * r ^ (∑ i, a i)) ≤
      (n : ℝ) ^ Fintype.card σ * M := by
    calc _ = (n : ℝ) ^ Fintype.card σ * r ^ (∑ i, a i) * |(P.coeff a : ℝ)| := by ring
      _ ≤ _ := hnorm
  exact le_of_mul_le_mul_left h2 hnpos
/-- 估计 b + 1 的上界。 -/ theorem addLePow_204 {X : ℕ} (hX : 2 ≤ X) : ∀ b : ℕ, b + 1 ≤ X ^ b
  | 0 => by simp
  | b + 1 => by
      have ih := addLePow_204 hX b
      rw [pow_succ]
      nlinarith
/-- 证明 P.support.card ≤ (b + 1) ^ s。 -/ theorem supportLeTotalDegree {s b : ℕ} (P : mvPolyFractionRing_2 s) (hP : P.totalDegree ≤ b) :
    P.support.card ≤ (b + 1) ^ s := by
  classical
  have hle : ∀ a ∈ P.support, ∀ i, a i ≤ b := fun a ha i =>
    ((Finsupp.le_degree i a).trans (le_totalDegree ha)).trans hP
  have h := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin s → Fin (b + 1))))
    (fun (a : Fin s →₀ ℕ) (i : Fin s) => (⟨min (a i) b, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (b + 1)))
    (fun a _ => Finset.mem_coe.2 (Finset.mem_univ _)) (by
      intro a ha a' ha' e
      ext i
      have e' := congrArg Fin.val (congrFun e i)
      simp only at e'
      rwa [min_eq_left (hle a ha i), min_eq_left (hle a' ha' i)] at e')
  simpa [Fintype.card_fun, Fintype.card_fin] using h
end ArithSubmodMatrixCond_19
open ArithSubmodMatrixCond_19 in
set_option synthInstance.maxHeartbeats 200000 in
/-- 证明条件 ArithSubmodMatrixCond_19。 -/ theorem aevalDerivation : ArithSubmodMatrixCond_19 := by
  intro scaleAux_5 X b s P hX hH
  have hvalAux : ∀ (t : Fin s → ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖t i‖ ≤ r) →
      ‖aeval t P‖ ≤ ((X : ℝ) * r) ^ b := by
    intro t r hr ht
    obtain ⟨χ, hχ⟩ := scaleAux_5 s t
    have e : ∀ Q : mvPolyFractionRing_2 s, χ (derivationAux_4 Q) = aeval t Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c =>
        rw [aeval_C, algebraMap_int_eq, eq_intCast]
        exact eq_intCast ((χ.comp derivationAux_4).comp C) c
      | add p q hp hq =>
        rw [map_add, map_add, hp, hq, map_add]
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp, hχ i, map_mul, aeval_X]
    rw [← e P]
    exact hH χ r hr fun i => by rw [hχ i]; exact ht i
  have hcoefA : ∀ (a : Fin s →₀ ℕ) (r : ℝ), 1 ≤ r →
      |(P.coeff a : ℝ)| * r ^ (∑ i, a i) ≤ ((X : ℝ) * r) ^ b := fun a r hr =>
    coeffLeTrans P _ r (by linarith) (fun t ht => hvalAux t r hr ht) a
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hdegAux : P.totalDegree ≤ b := by
    unfold totalDegree
    apply Finset.sup_le
    intro a ha
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    by_contra hlt
    push Not at hlt
    have hc : (1 : ℝ) ≤ |(P.coeff a : ℝ)| := by
      have h0 : P.coeff a ≠ 0 := mem_support_iff.1 ha
      have h1 : (1 : ℤ) ≤ |P.coeff a| := Int.one_le_abs h0
      exact_mod_cast h1
    set r : ℝ := (X : ℝ) ^ b + 1 with hr
    have hr1 : 1 ≤ r := by have := pow_nonneg (by linarith : (0 : ℝ) ≤ X) b; linarith
    have h := hcoefA a r hr1
    have h1 : r ^ (b + 1) ≤ r ^ (∑ i, a i) := pow_le_pow_right₀ hr1 hlt
    have h2 : r ^ (∑ i, a i) ≤ |(P.coeff a : ℝ)| * r ^ (∑ i, a i) :=
      le_mul_of_one_le_left (by positivity) hc
    have h3 : ((X : ℝ) * r) ^ b < r ^ (b + 1) := by
      rw [mul_pow, pow_succ, mul_comm]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    linarith
  refine ⟨hdegAux, ?_, ?_⟩
  ·
    have hCoeffEq_25 : ∀ a, |P.coeff a| ≤ (X : ℤ) ^ b := by
      intro a
      have h := hcoefA a 1 le_rfl
      rw [one_pow, mul_one, mul_one] at h
      exact_mod_cast h
    intro a
    have h : ((P.coeff a).natAbs : ℤ) ≤ ((X ^ b : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      push_cast
      exact hCoeffEq_25 a
    exact_mod_cast h
  ·
    refine ⟨hdegAux.trans (Nat.le_add_right _ _), ?_⟩
    have hCoeffEqBy_7 : ∀ a, (P.coeff a).natAbs ≤ X ^ b := by
      intro a
      have h := hcoefA a 1 le_rfl
      rw [one_pow, mul_one, mul_one] at h
      have h' : |P.coeff a| ≤ (X : ℤ) ^ b := by exact_mod_cast h
      have h'' : ((P.coeff a).natAbs : ℤ) ≤ ((X ^ b : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]; push_cast; exact h'
      exact_mod_cast h''
    calc supportCoeff P = ∑ a ∈ P.support, (P.coeff a).natAbs := rfl
      _ ≤ ∑ _a ∈ P.support, X ^ b := Finset.sum_le_sum fun a _ => hCoeffEqBy_7 a
      _ = P.support.card * X ^ b := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (b + 1) ^ s * X ^ b := Nat.mul_le_mul_right _ (supportLeTotalDegree P hdegAux)
      _ ≤ (X ^ b) ^ s * X ^ b :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (addLePow_204 hX b) s)
      _ = X ^ (b + s * b) := by rw [← pow_mul, ← pow_add]; ring_nf
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

end

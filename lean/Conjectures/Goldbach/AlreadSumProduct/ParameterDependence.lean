import Conjectures.Goldbach.AlreadSumProduct.CharacteristicPElimination3
import Conjectures.Goldbach.AlreadSumProduct.CrossRatioHeights
import Conjectures.Goldbach.AlreadSumProduct.DegreeOneTransfer
import Conjectures.Goldbach.AlreadSumProduct.BlowupSubstitution2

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

/-! 控制参数化方程中各项常数的依赖。在正特征下利用权与次数逐步消元。把一次转移的条件化为整环上的关系。 -/

/- P.M49920 -/
section
noncomputable section
namespace Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized
open MvPolynomial
namespace MvPolySupportCoeffCond
/-- 给出 supportCoeff_2 P 的等价表达式。 -/ private lemma supportCoeffEqCoeff {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
    supportCoeff_2 P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold supportCoeff_2
  refine Finset.sum_subset hs ?_
  intro a _ ha
  simp [MvPolynomial.notMem_support_iff.mp ha]
/-- 估计 supportCoeff_2 (P + Q) 的上界。 -/ private lemma supportCoeffBound_6 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  have hP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [supportCoeffEqCoeff (P + Q) (MvPolynomial.support_add),
    supportCoeffEqCoeff P hP, supportCoeffEqCoeff Q hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  exact (congrArg Int.natAbs (by simp : (P + Q).coeff a = P.coeff a + Q.coeff a)).le.trans
    (Int.natAbs_add_le _ _)
/-- 估计 supportCoeff_2 (∑ i ∈ s, f i) 的上界。 -/ private lemma supportCoeffBound_4 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff_2]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_6 _ _).trans (Nat.add_le_add_left ih _)
/-- 证明 supportCoeff_2 (monomial m c) ≤ c.natAbs。 -/ private lemma supportCoeffLeNatAbs_3 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    supportCoeff_2 (monomial m c) ≤ c.natAbs := by
  classical
  unfold supportCoeff_2
  rw [MvPolynomial.support_monomial]
  split_ifs with h
  · simp
  · simp
end MvPolySupportCoeffCond
open MvPolySupportCoeffCond in
/-- 证明条件 MvPolySupportCoeffCond。 -/ theorem supportMonom_29 : MvPolySupportCoeffCond := by
  intro σ P Q
  classical
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  rw [hPQ]
  calc supportCoeff_2 (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, supportCoeff_2 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        supportCoeffBound_4 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
        refine Finset.sum_le_sum fun a _ => (supportCoeffBound_4 _ _).trans ?_
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← Int.natAbs_mul]
        exact supportCoeffLeNatAbs_3 _ _
    _ = supportCoeff_2 P * supportCoeff_2 Q := by
        rw [supportCoeff_2, supportCoeff_2, Finset.sum_mul_sum]
end Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized
end
end

/- P.M89499 -/
section
noncomputable section
namespace Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized
open MvPolynomial
namespace ArithExplicitInequalities_2
/-- 化简左端为 1。 -/ theorem supportCoeffEqOne_3 {σ : Type} : supportCoeff_2 (1 : MvPolynomial σ ℤ) = 1 := by
  unfold supportCoeff_2
  rw [support_one]
  simp
/-- 证明 (1 : MvPolynomial σ ℤ) 满足规模界 0。 -/ theorem boundedDegreeMvPoly_2 {σ : Type} : Arithmetic.V.EffectiveForm.BddDegA 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  have h := (supportCoeffEqOne_3 (σ := σ)).le
  simp only [supportCoeff_2] at h
  exact h
/-- 证明 (P * Q) 满足规模界 (g + h)。 -/ theorem boundedDegree_3 (hM : MvPolySupportCoeffCond) {σ : Type} {P Q : MvPolynomial σ ℤ} {g h : ℕ}
    (hP : Arithmetic.V.EffectiveForm.BddDegA g P) (hQ : Arithmetic.V.EffectiveForm.BddDegA h Q) :
    Arithmetic.V.EffectiveForm.BddDegA (g + h) (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  have hPQ : supportCoeff_2 (P * Q) ≤ supportCoeff_2 P * supportCoeff_2 Q := hM P Q
  have hP2 : supportCoeff_2 P ≤ 2 ^ g := hP.2
  have hQ2Aux : supportCoeff_2 Q ≤ 2 ^ h := hQ.2
  show supportCoeff_2 (P * Q) ≤ 2 ^ (g + h)
  rw [pow_add]
  exact hPQ.trans (Nat.mul_le_mul hP2 hQ2Aux)
end ArithExplicitInequalities_2
open ArithExplicitInequalities_2 in
/-- 证明条件 MvPolyArithCond。 -/ theorem inductionOnEmptyMap : MvPolySupportCoeffCond → MvPolyArithCond := by
  intro hM ι σ s f g hs
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (boundedDegreeMvPoly_2 (σ := σ))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact boundedDegree_3 hM (hs i (Finset.mem_insert_self i s))
      (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
end Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized
end
end

/- P.M73496 -/
section
namespace Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized
open MvPolynomial
/-- 给出 supportCoeff_2 P 的等价表达式。 -/ private lemma supportCoeffEqCoeff {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    supportCoeff_2 P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold supportCoeff_2
  refine Finset.sum_subset h ?_
  intro a _ ha
  rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]
/-- 证明条件 MvPolySupportCoeffCond_2。 -/ theorem supportSubsetUnionLeft : MvPolySupportCoeffCond_2 := by
  intro σ P Q
  classical
  have hP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [supportCoeffEqCoeff (P + Q) (MvPolynomial.support_add),
    supportCoeffEqCoeff P hP, supportCoeffEqCoeff Q hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hsum : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [hsum]
  exact Int.natAbs_add_le _ _
end Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized
end

/- P.M89556 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.SmulModByMonicModByMonicHomApplyTheory
open Polynomial Arithmetic.V.EffectiveForm
open Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized (supportCoeff_2 supportMonom_29 supportSubsetUnionLeft)
variable {σ : Type}
/-- 规定 F.natDegree ≤ d 等条件。 -/ def Sized (d b : ℕ) (F : (MvPolynomial σ ℤ)[X]) : Prop := F.natDegree ≤ d ∧ ∀ k, BddDegA b (F.coeff k)
/-- 证明 P 满足规模界 b'。 -/ theorem boundedDegree_15 {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : BddDegA b P) (hb : b ≤ b') : BddDegA b' P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right (by norm_num) hb)⟩
/-- 证明 (0 : MvPolynomial σ ℤ) 满足规模界 b。 -/ theorem boundedDegreeMvPoly_34 (b : ℕ) : BddDegA b (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩
/-- 证明 (P + Q) 满足规模界 (b + 1)。 -/ theorem boundedDegree_113 {b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA b P) (hQ : BddDegA b Q) :
    BddDegA (b + 1) (P + Q) := by
  refine ⟨(MvPolynomial.totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ _)) (hQ.1.trans (Nat.le_succ _))),
    ?_⟩
  have h := supportSubsetUnionLeft P Q
  have hP2 : supportCoeff_2 P ≤ 2 ^ b := hP.2
  have hQ2Aux : supportCoeff_2 Q ≤ 2 ^ b := hQ.2
  show supportCoeff_2 (P + Q) ≤ 2 ^ (b + 1)
  rw [pow_succ]
  omega
/-- 证明 (-P) 满足规模界 b。 -/ theorem boundedDegree_125 {b : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA b P) : BddDegA b (-P) := by
  refine ⟨by rw [MvPolynomial.totalDegree_neg]; exact hP.1, ?_⟩
  simpa [MvPolynomial.support_neg] using hP.2
/-- 证明 (P - Q) 满足规模界 (b + 1)。 -/ theorem boundedDegree_89 {b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA b P) (hQ : BddDegA b Q) :
    BddDegA (b + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact boundedDegree_113 hP (boundedDegree_125 hQ)
/-- 证明 (P * Q) 满足规模界 (b + b')。 -/ theorem boundedDegree_25 {b b' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA b P) (hQ : BddDegA b' Q) :
    BddDegA (b + b') (P * Q) :=
  Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized.ArithExplicitInequalities_2.boundedDegree_3 supportMonom_29 hP hQ
/-- 归纳得 (∑ i ∈ s, f i) 满足规模界 (b + s.card)。 -/ theorem boundedDegreeMembership_7 {ι : Type} (s : Finset ι) {b : ℕ} (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, BddDegA b (f i)) :
    BddDegA (b + s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boundedDegreeMvPoly_34 b
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ← add_assoc]
    have h1 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h2 := boundedDegree_15 (hf a (Finset.mem_insert_self a s)) (Nat.le_add_right b s.card)
    exact boundedDegree_113 h2 h1
/-- 证明所给表示的规模界。 -/ theorem sizedAux {d d' b b' : ℕ} {F : (MvPolynomial σ ℤ)[X]} (h : Sized d b F) (hd : d ≤ d') (hb : b ≤ b') :
    Sized d' b' F := ⟨h.1.trans hd, fun k => boundedDegree_15 (h.2 k) hb⟩
/-- 证明所给表示的规模界。 -/ theorem sizedPoly {b : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA b P) : Sized 0 b (C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact hP
  · exact boundedDegreeMvPoly_34 b
/-- 证明所给表示的规模界。 -/ theorem sizedMvPoly_2 (b : ℕ) : Sized 1 b (X : (MvPolynomial σ ℤ)[X]) := by
  refine ⟨natDegree_X_le, fun k => ?_⟩
  rw [coeff_X]
  split_ifs
  · exact ⟨by simp, by simpa using Nat.one_le_two_pow⟩
  · exact boundedDegreeMvPoly_34 b
/-- 证明所给表示的规模界。 -/ theorem sizedAux_13 {d b : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : Sized d b F) (hG : Sized d b G) :
    Sized d (b + 1) (F + G) :=
  ⟨(natDegree_add_le F G).trans (max_le hF.1 hG.1), fun k => by rw [coeff_add]; exact boundedDegree_113 (hF.2 k) (hG.2 k)⟩
/-- 证明所给表示的规模界。 -/ theorem sizedAux_17 {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : Sized d b F) : Sized d b (-F) :=
  ⟨by rw [natDegree_neg]; exact hF.1, fun k => by rw [coeff_neg]; exact boundedDegree_125 (hF.2 k)⟩
/-- 证明所给表示的规模界。 -/ theorem sizedAux_6 {d b : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : Sized d b F) (hG : Sized d b G) :
    Sized d (b + 1) (F - G) := by
  rw [sub_eq_add_neg]
  exact sizedAux_13 hF (sizedAux_17 hG)
/-- 证明所给表示的规模界。 -/ theorem sizedMembership {ι : Type} (s : Finset ι) {d b : ℕ} (f : ι → (MvPolynomial σ ℤ)[X])
    (hf : ∀ i ∈ s, Sized d b (f i)) : Sized d (b + s.card) (∑ i ∈ s, f i) := by
  refine ⟨natDegree_sum_le_of_forall_le s f fun i hi => (hf i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  exact boundedDegreeMembership_7 s _ fun i hi => (hf i hi).2 k
/-- 证明所给表示的规模界。 -/ theorem sizedAux_3 {d d' b b' : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : Sized d b F) (hG : Sized d' b' G) :
    Sized (d + d') (b + b' + (d + 1)) (F * G) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hF.1 hG.1), fun k => ?_⟩
  rw [coeff_mul]
  have h : BddDegA (b + b' + ((Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d)).card)
      (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d), F.coeff x.1 * G.coeff x.2) :=
    boundedDegreeMembership_7 _ _ fun x _ => boundedDegree_25 (hF.2 _) (hG.2 _)
  have hsum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, F.coeff x.1 * G.coeff x.2 =
      ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d), F.coeff x.1 * G.coeff x.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF.1 (not_le.mp hx)), zero_mul]
  rw [hsum]
  refine boundedDegree_15 h (Nat.add_le_add_left ?_ _)
  calc ((Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d)).card
      ≤ (Finset.range (d + 1)).card := by
        refine Finset.card_le_card_of_injOn Prod.fst (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
          simp [Nat.lt_succ_of_le hx.2]
        · simp only [Finset.coe_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_ofPred_eq] at hx hy
          ext
          · exact hxy
          · omega
    _ = d + 1 := Finset.card_range _
/-- 归纳得所给表示的规模界。 -/ theorem sizedAux_12 {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : Sized d b F) (k : ℕ) :
    Sized (k * d) (k * (b + (k + 1) * (d + 1))) (F ^ k) := by
  induction k with
  | zero =>
    simp only [zero_mul]
    refine ⟨by simp, fun j => ?_⟩
    rw [pow_zero, coeff_one]
    split_ifs
    · exact Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized.ArithExplicitInequalities_2.boundedDegreeMvPoly_2
    · exact boundedDegreeMvPoly_34 0
  | succ k ih =>
    rw [pow_succ]
    refine sizedAux (sizedAux_3 ih hF) (by ring_nf; omega) ?_
    nlinarith
/-- 证明所给表示的规模界。 -/ theorem sizedDerivative {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : Sized d b F) :
    Sized d (b + d) (derivative F) := by
  refine ⟨(natDegree_derivative_le F).trans ((Nat.sub_le _ _).trans hF.1), fun k => ?_⟩
  rw [coeff_derivative]
  by_cases hk : k + 1 ≤ d
  · have h := hF.2 (k + 1)
    refine ⟨?_, ?_⟩
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [show ((k : MvPolynomial σ ℤ) + 1) = MvPolynomial.C ((k : ℤ) + 1) by simp,
        MvPolynomial.totalDegree_C]
      have := h.1
      omega
    · rw [show F.coeff (k + 1) * ((k : MvPolynomial σ ℤ) + 1) = ((k : ℤ) + 1) • F.coeff (k + 1) by
        rw [zsmul_eq_mul]; push_cast; ring]
      have h2 : supportCoeff_2 (F.coeff (k + 1)) ≤ 2 ^ b := h.2
      show supportCoeff_2 (((k : ℤ) + 1) • F.coeff (k + 1)) ≤ 2 ^ (b + d)
      have hs : supportCoeff_2 (((k : ℤ) + 1) • F.coeff (k + 1)) ≤ (k + 1) * supportCoeff_2 (F.coeff (k + 1)) := by
        unfold supportCoeff_2
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (MvPolynomial.support_smul) (fun _ _ _ => Nat.zero_le _)).trans
          (Finset.sum_le_sum fun a _ => ?_)
        rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      have hk2Aux : k + 1 ≤ 2 ^ d := hk.trans (Nat.lt_two_pow_self).le
      calc _ ≤ (k + 1) * supportCoeff_2 (F.coeff (k + 1)) := hs
        _ ≤ 2 ^ d * 2 ^ b := Nat.mul_le_mul hk2Aux h2
        _ = 2 ^ (b + d) := by rw [pow_add, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF.1 (by omega)), zero_mul]
    exact boundedDegreeMvPoly_34 _
/-- 证明所给表示的规模界。 -/ theorem sizedAux_15 {g d D b : ℕ} {W F : (MvPolynomial σ ℤ)[X]} (hW : W.Monic) (hWs : Sized d g W)
    (hF : Sized D b F) : Sized d (b + (g + 1) * D + (D + 2)) (Polynomial.modByMonic F W) := by
  classical
  have hsplit : Polynomial.modByMonic F W = ∑ k ∈ Finset.range (D + 1), C (F.coeff k) * (Polynomial.modByMonic (X ^ k) W) := by
    conv_lhs => rw [F.as_sum_range' (D + 1) (Nat.lt_succ_of_le hF.1)]
    rw [← modByMonicHom_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [modByMonicHom_apply, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul]
  rw [hsplit]
  have htermA : ∀ k ∈ Finset.range (D + 1), Sized d (b + (g + 1) * D + 1) (C (F.coeff k) * (Polynomial.modByMonic (X ^ k) W)) := by
    intro k hk
    have hk' : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine ⟨?_, fun j => ?_⟩
    · refine natDegree_C_mul_le _ _ |>.trans ?_
      by_cases hW1Impl : W = 1
      · subst hW1Impl; simp
      · exact (natDegree_modByMonic_le _ hW).trans hWs.1
    · rw [coeff_C_mul]
      have h1 := Arithmetic.V.EffectiveForm.CardAbs.modByMonicOneNatDegree σ g k W hW (fun i => hWs.2 i) j
      refine boundedDegree_15 (boundedDegree_25 (hF.2 k) h1) ?_
      have : (g + 1) * k ≤ (g + 1) * D := Nat.mul_le_mul_left _ hk'
      omega
  have := sizedMembership _ _ htermA
  rw [Finset.card_range] at this
  exact sizedAux this le_rfl (by omega)
end Arithmetic.Variants.TowerComparisons.SubEqCases.SmulModByMonicModByMonicHomApplyTheory
end
end

/- P.M37357 -/
section
noncomputable section
namespace Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized
open MvPolynomial
namespace ArithExplicitInequalities_12
/-- 化简左端为 0。 -/ theorem supportCoeffEqZero_7 {σ : Type} : supportCoeff_2 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [supportCoeff_2]
/-- 化简左端为 c.natAbs。 -/ theorem supportCoeffEqNatAbs_2 {σ : Type} (c : ℤ) : supportCoeff_2 (C c : MvPolynomial σ ℤ) = c.natAbs := by
  by_cases hc : c = 0
  · subst hc
    simp [supportCoeff_2]
  · unfold supportCoeff_2
    classical
    rw [support_C, ite_eq_right hc, Finset.sum_singleton, coeff_C, ite_eq_left rfl]
/-- 估计 supportCoeff_2 (∑ i ∈ s, f i) 的上界。 -/ theorem supportCoeffBound_4 (hA : MvPolySupportCoeffCond_2) {ι σ : Type} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : supportCoeff_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeffEqZero_7]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hA _ _).trans (Nat.add_le_add_left ih _)
/-- 估计 supportCoeff_2 (P ^ n) 的上界。 -/ theorem supportCoeffBound_10 (hM : MvPolySupportCoeffCond) {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ) :
    supportCoeff_2 (P ^ n) ≤ supportCoeff_2 P ^ n := by
  induction n with
  | zero => simpa using (supportCoeffEqNatAbs_2 (σ := σ) 1).le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (hM _ _).trans (Nat.mul_le_mul_right _ ih)
/-- 估计 supportCoeff_2 (∏ i ∈ s, f i) 的上界。 -/ theorem supportCoeffLeCard (hM : MvPolySupportCoeffCond) {ι σ : Type} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : supportCoeff_2 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, supportCoeff_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (supportCoeffEqNatAbs_2 (σ := σ) 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hM _ _).trans (Nat.mul_le_mul_left _ ih)
/-- 以 c.natAbs * L ^ D 作为系数大小的上界。 -/ theorem supportCoeffLeNatAbs_11 (hM : MvPolySupportCoeffCond) {σ τ : Type}
    (f : σ → MvPolynomial τ ℤ) (L : ℕ) (hL : 1 ≤ L) (hf : ∀ v, supportCoeff_2 (f v) ≤ L)
    (m : σ →₀ ℕ) (c : ℤ) (D : ℕ) (hD : (∑ v ∈ m.support, m v) ≤ D) :
    supportCoeff_2 (bind₁ f (monomial m c)) ≤ c.natAbs * L ^ D := by
  rw [bind₁_monomial]
  refine (hM _ _).trans ?_
  rw [supportCoeffEqNatAbs_2]
  refine Nat.mul_le_mul_left _ ?_
  refine (supportCoeffLeCard hM _ _).trans ?_
  calc ∏ v ∈ m.support, supportCoeff_2 (f v ^ m v)
      ≤ ∏ v ∈ m.support, L ^ m v :=
        Finset.prod_le_prod fun v _ => (supportCoeffBound_10 hM _ _).trans (Nat.pow_le_pow_left (hf v) _)
    _ = L ^ (∑ v ∈ m.support, m v) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ L ^ D := Nat.pow_le_pow_right hL hD
end ArithExplicitInequalities_12
open ArithExplicitInequalities_12 in
/-- 证明条件 MvPolySupportCoeffCond_3。 -/ theorem convLhsAsSumMap : MvPolySupportCoeffCond_2 → MvPolySupportCoeffCond → MvPolySupportCoeffCond_3 := by
  intro hA hM σ τ G f L hL hf
  conv_lhs => rw [G.as_sum, map_sum]
  refine (supportCoeffBound_4 hA _ _).trans ?_
  unfold supportCoeff_2
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun m hm =>
    supportCoeffLeNatAbs_11 hM f L hL hf m _ _ (le_totalDegree hm)
end Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized
end
end

/- P.M58809 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.IsPoslyHomog
open Polynomial Arithmetic.V.EffectiveForm Arithmetic.Variants.TowerComparisons.SubEqCases.SmulModByMonicModByMonicHomApplyTheory
variable {τ ι : Type} [Fintype ι]
/-- 用有限和定义 evalNe2。 -/ def evalNe2 (ρ : MvPolynomial ι ℤ) (A : ι → (MvPolynomial τ ℤ)[X]) (B : (MvPolynomial τ ℤ)[X]) (D : ℕ) :
    (MvPolynomial τ ℤ)[X] :=
  ∑ m ∈ ρ.support, ρ.coeff m • ((∏ l, A l ^ m l) * B ^ (D - ∑ l, m l))
/-- 给出 (evalNe2 ρ A B D).eval₂ φ θ 的等价表达式。 -/ theorem evalDistinctEqEval {K : Type} [Field K] (φ : MvPolynomial τ ℤ →+* K) (θ : K) (ρ : MvPolynomial ι ℤ)
    (A : ι → (MvPolynomial τ ℤ)[X]) (B : (MvPolynomial τ ℤ)[X]) {D : ℕ} (hD : ρ.totalDegree ≤ D)
    (hB : B.eval₂ φ θ ≠ 0) :
    (evalNe2 ρ A B D).eval₂ φ θ = B.eval₂ φ θ ^ D * MvPolynomial.aeval (fun l => (A l).eval₂ φ θ / B.eval₂ φ θ) ρ := by
  classical
  rw [evalNe2, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', Finset.mul_sum]
  have hz : ∀ z : ℤ, (z : (MvPolynomial τ ℤ)[X]).eval₂ φ θ = z := fun z => map_intCast (Polynomial.eval₂RingHom φ θ) z
  simp only [zsmul_eq_mul, eval₂_finsetSum, eval₂_mul, eval₂_pow, hz, eval₂_finsetProd]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : ∑ l, m l ≤ D := by
    have h := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact h.trans hD
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, eq_intCast]
  rw [pow_sub₀ _ hB hm']
  field_simp
/-- 规定所给表示的规模界。 -/ def IsClosedIsOpenCond (d b k : ℕ) (F : (MvPolynomial τ ℤ)[X]) : Prop := Sized (k * d) (k * (b + k * d + 1)) F
/-- 证明条件 IsClosedIsOpenCond。 -/ theorem mvPolyAux_588 (d b : ℕ) : IsClosedIsOpenCond d b 0 (1 : (MvPolynomial τ ℤ)[X]) := by
  refine ⟨by simp, fun j => ?_⟩
  simp only [zero_mul]
  rw [coeff_one]
  split_ifs
  · exact Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized.ArithExplicitInequalities_2.boundedDegreeMvPoly_2
  · exact boundedDegreeMvPoly_34 0
/-- 证明条件 IsClosedIsOpenCond d b (k + 1) (X * F)。 -/ theorem sizedAux_23 {d b k : ℕ} {X F : (MvPolynomial τ ℤ)[X]} (hX : IsClosedIsOpenCond d b k X) (hF : Sized d b F) :
    IsClosedIsOpenCond d b (k + 1) (X * F) := by
  refine sizedAux (sizedAux_3 hX hF) (by ring_nf; omega) ?_
  nlinarith
/-- 归纳得条件 IsClosedIsOpenCond。 -/ theorem succPowSucc_17 {d b k : ℕ} {X F : (MvPolynomial τ ℤ)[X]} (hX : IsClosedIsOpenCond d b k X) (hF : Sized d b F) (j : ℕ) :
    IsClosedIsOpenCond d b (k + j) (X * F ^ j) := by
  induction j with
  | zero => simpa using hX
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ← add_assoc]
    exact sizedAux_23 ih hF
omit [Fintype ι] in
/-- 归纳得条件 IsClosedIsOpenCond。 -/ theorem sumMemProd_4 {d b : ℕ} (A : ι → (MvPolynomial τ ℤ)[X]) (hA : ∀ l, Sized d b (A l)) (m : ι → ℕ)
    (s : Finset ι) : IsClosedIsOpenCond d b (∑ l ∈ s, m l) (∏ l ∈ s, A l ^ m l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolyAux_588 d b
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_comm, add_comm]
    exact succPowSucc_17 ih (hA a) _
/-- 证明条件 IsClosedIsOpenCond d b k' F。 -/ theorem sizedMulLeMulRight {d b k k' : ℕ} {F : (MvPolynomial τ ℤ)[X]} (h : IsClosedIsOpenCond d b k F) (hk : k ≤ k') : IsClosedIsOpenCond d b k' F :=
  sizedAux h (Nat.mul_le_mul_right _ hk) (Nat.mul_le_mul hk (by nlinarith))
omit [Fintype ι] in
/-- 证明所给表示的规模界。 -/ theorem sizedMembership_3 {κ : Type} (s : Finset κ) (c : κ → ℤ) {e : ℕ} (hc : ∑ i ∈ s, (c i).natAbs ≤ 2 ^ e) {d b : ℕ}
    (T : κ → (MvPolynomial τ ℤ)[X]) (hT : ∀ i ∈ s, Sized d b (T i)) : Sized d (b + e) (∑ i ∈ s, c i • T i) := by
  classical
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_smul_le _ _).trans (hT i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_), ?_⟩
  · rw [Polynomial.coeff_smul]
    exact (MvPolynomial.totalDegree_smul_le _ _).trans ((hT i hi).2 k |>.1.trans (Nat.le_add_right _ _))
  · show Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized.supportCoeff_2 _ ≤ _
    refine (Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized.ArithExplicitInequalities_12.supportCoeffBound_4
      Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized.supportSubsetUnionLeft s _).trans ?_
    have htermA : ∀ i ∈ s, Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized.supportCoeff_2 ((c i • T i).coeff k) ≤ (c i).natAbs * 2 ^ b := by
      intro i hi
      rw [Polynomial.coeff_smul]
      have h2 : Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized.supportCoeff_2 ((T i).coeff k) ≤ 2 ^ b := ((hT i hi).2 k).2
      refine le_trans ?_ (Nat.mul_le_mul_left _ h2)
      unfold Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized.supportCoeff_2
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (MvPolynomial.support_smul) (fun _ _ _ => Nat.zero_le _)).trans
        (Finset.sum_le_sum fun a _ => ?_)
      rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]
    calc _ ≤ ∑ i ∈ s, (c i).natAbs * 2 ^ b := Finset.sum_le_sum htermA
      _ = (∑ i ∈ s, (c i).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ e * 2 ^ b := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (b + e) := by rw [← pow_add, add_comm]
/-- 证明所给表示的规模界。 -/ theorem sizedEvalDistinct {d b D : ℕ} (ρ : MvPolynomial ι ℤ) (hρ : BddDegA D ρ) (A : ι → (MvPolynomial τ ℤ)[X])
    (B : (MvPolynomial τ ℤ)[X]) (hA : ∀ l, Sized d b (A l)) (hB : Sized d b B) :
    Sized (D * d) (D * (b + D * d + 1) + D) (evalNe2 ρ A B D) := by
  classical
  have htermA : ∀ m ∈ ρ.support, IsClosedIsOpenCond d b D ((∏ l, A l ^ m l) * B ^ (D - ∑ l, m l)) := by
    intro m hm
    have hm' : ∑ l, m l ≤ D := by
      have h := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
      exact h.trans hρ.1
    have := succPowSucc_17 (sumMemProd_4 A hA (fun l => m l) Finset.univ) hB (D - ∑ l, m l)
    rwa [Nat.add_sub_cancel' hm'] at this
  have h := sizedMembership_3 ρ.support (fun m => ρ.coeff m) (e := D) hρ.2 _ htermA
  exact sizedAux h le_rfl (by omega)
end Arithmetic.Variants.TowerComparisons.SubEqCases.IsPoslyHomog
end
end

/- P.M52837 -/
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.NumFieldHeightOneSpectrum_3
open NumberField Module
open Arithmetic.modularCard (varLocalHeight logDiscr)
/-- 由 logDiscrZeroLeOne 推出 NumFieldFinrankCond_95。 -/ theorem arithmeticAux_88 : NumFieldFinrankCond_95 :=
  logDiscrZeroLeOne finrankEqSum isIntegralRingOfIntegers mvPolyDistinct_2 logDiscrMax
/-- 证明 intHt n 非负。 -/ theorem valNonneg15 (n : ℤ) : 0 ≤ intHt n := Real.log_nonneg (le_max_left _ _)
/-- 证明 |(n : ℝ)| ≤ Real.exp (intHt n)。 -/ theorem expBound_31 (n : ℤ) : |(n : ℝ)| ≤ Real.exp (intHt n) := by
  unfold intHt
  rw [Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _
/-- 证明 intHt m ≤ intHt n。 -/ theorem unfoldLogLeLogLe {m n : ℤ} (h : |(m : ℝ)| ≤ |(n : ℝ)|) : intHt m ≤ intHt n := by
  unfold intHt
  exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le_max le_rfl h)
/-- 证明 intHt n ≤ Real.log B。 -/ theorem logBound_84 {n : ℤ} {B : ℝ} (hB : 1 ≤ B) (h : |(n : ℝ)| ≤ B) : intHt n ≤ Real.log B := by
  unfold intHt
  exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)
/-- 证明 intHt (m * n) ≤ intHt m + intHt n。 -/ theorem arithmeticBound (m n : ℤ) : intHt (m * n) ≤ intHt m + intHt n := by
  unfold intHt
  rw [← Real.log_mul (lt_max_of_lt_left one_pos).ne' (lt_max_of_lt_left one_pos).ne']
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (zero_le_one.trans (le_max_left _ _)))
/-- 证明 intHt (w : ℤ) = Real.log w。 -/ theorem logEq_3 {w : ℕ} (hw : 1 ≤ w) : intHt (w : ℤ) = Real.log w := by
  unfold intHt
  have : (1 : ℝ) ≤ w := by exact_mod_cast hw
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right this]
section Laws
variable (bGt : NumFieldMaxCond) {F : Type} [Field F] [NumberField F]
include bGt
/-- 证明 1 ≤ logDiscr F。 -/ theorem oneBound_5 : 1 ≤ logDiscr F := (bGt F).1
/-- 估计 varLocalHeight (x * y) 的上界。 -/ theorem mulLeAdd_3 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := ((bGt F).2 x y).1
/-- 估计 varLocalHeight (x + y) 的上界。 -/ theorem addLeMax_5 (x y : 𝓞 F) : varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 := ((bGt F).2 x y).2.1
/-- 证明 varLocalHeight (-x) = varLocalHeight x。 -/ theorem houseCanonicalEmbeddingEq (x : 𝓞 F) : varLocalHeight (-x) = varLocalHeight x := ((bGt F).2 x x).2.2.1
/-- 证明 varLocalHeight x 非负。 -/ theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ varLocalHeight x := ((bGt F).2 x x).2.2.2.1
/-- 估计 varLocalHeight x 的上界。 -/ theorem finrankBound_26 (x : 𝓞 F) {y : 𝓞 F} (hy : y ≠ 0) :
    varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y :=
  ((bGt F).2 x y).2.2.2.2.1 hy
/-- 证明两组条件等价。 -/ theorem infinitePlaceIff (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) :
    varLocalHeight x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((bGt F).2 x x).2.2.2.2.2.2.2.2.1 L hL
/-- 证明 varLocalHeight (n : 𝓞 F) = intHt n。 -/ theorem arithmeticEqLog (n : ℤ) : varLocalHeight (n : 𝓞 F) = intHt n := ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 n
/-- 证明 varLocalHeight (0 : 𝓞 F) = 0。 -/ theorem valueEqZero_33 : varLocalHeight (0 : 𝓞 F) = 0 := by
  have h := arithmeticEqLog bGt (F := F) 0
  rw [Int.cast_zero] at h
  rw [h]
  simp [intHt]
/-- 证明 varLocalHeight (1 : 𝓞 F) = 0。 -/ theorem endAux_5 : varLocalHeight (1 : 𝓞 F) = 0 := by
  have h := arithmeticEqLog bGt (F := F) 1
  rw [Int.cast_one] at h
  rw [h]
  simp [intHt]
/-- 估计 varLocalHeight (x ^ n) 的上界。 -/ theorem powLeMul (x : 𝓞 F) (n : ℕ) : varLocalHeight (x ^ n) ≤ n * varLocalHeight x := by
  induction n with
  | zero => simp [endAux_5 bGt]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [mulLeAdd_3 bGt (x ^ n) x]
/-- 估计 varLocalHeight (n • x) 的上界。 -/ theorem addBound_42 (n : ℤ) (x : 𝓞 F) : varLocalHeight (n • x) ≤ intHt n + varLocalHeight x := by
  rw [zsmul_eq_mul, ← arithmeticEqLog bGt (F := F)]
  exact mulLeAdd_3 bGt _ _
/-- 估计 varLocalHeight (∑ i ∈ s, g i) 的上界。 -/ theorem sumLeLog {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, varLocalHeight (g i) ≤ B) : varLocalHeight (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_33 bGt (F := F), hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := addLeMax_5 bGt (g a) (∑ i ∈ s, g i)
    have h4 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have h5 : max (varLocalHeight (g a)) (varLocalHeight (∑ i ∈ s, g i)) ≤ B + s.card := max_le (by linarith) h2
    push_cast
    linarith
end Laws
/-- 证明条件 NumFieldFinrankCond_126。 -/ theorem primitiveElementConstantLogDiscr (bGt : NumFieldMaxCond) : NumFieldFinrankCond_126 := by
  intro d
  refine ⟨2 * (d : ℝ) * (primitiveElementConstant d : ℝ) + d, ?_⟩
  intro F _ _ hd x m hm
  obtain ⟨θ, f, Δ, co, hT⟩ := arithmeticAux_88 F d hd
  have hD : 1 ≤ logDiscr F := oneBound_5 bGt
  have hK : varLocalHeight θ ≤ (primitiveElementConstant d : ℝ) * logDiscr F := hT.hθ
  have hΔ : intHt Δ ≤ (primitiveElementConstant d : ℝ) * logDiscr F := hT.hPrimitiveElementConstantBound
  have hMulNeMulNeZero_2 : Δ * m ≠ 0 := mul_ne_zero hT.ne hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) - ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.coord x, e2, hy]
    ring
  have hValueNonneg_26 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have h1 := finrankBound_26 bGt y hValueNonneg_26
  rw [hd, arithmeticEqLog bGt] at h1
  have htermA : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      varLocalHeight ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ intHt Δ + intHt m + d * varLocalHeight θ := by
    intro a _
    have r1 := addBound_42 bGt (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : intHt (co x a % (Δ * m)) ≤ intHt (Δ * m) := by
      apply unfoldLogLeLogLe
      have hn := Int.emod_nonneg (co x a) hMulNeMulNeZero_2
      have hl := Int.emod_lt (co x a) hMulNeMulNeZero_2
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have addBound := arithmeticBound Δ m
    have zMod_4 := powLeMul bGt θ a
    have hbdaryEq : (a : ℝ) * varLocalHeight θ ≤ d * varLocalHeight θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (valueNonneg_7 bGt θ)
    linarith
  have hB : 0 ≤ intHt Δ + intHt m + d * varLocalHeight θ := by
    have := valNonneg15 Δ; have := valNonneg15 m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (valueNonneg_7 bGt θ)
    linarith
  have h2 := sumLeLog bGt Finset.univ _ hB htermA
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have hd1Aux : ((d : ℝ) - 1) * intHt Δ ≤ d * intHt Δ := by nlinarith [valNonneg15 Δ]
  have hFinrankLeFactorial : (d : ℝ) * intHt Δ ≤ d * ((primitiveElementConstant d : ℝ) * logDiscr F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have hFinrankEq_4 : (d : ℝ) * varLocalHeight θ ≤ d * ((primitiveElementConstant d : ℝ) * logDiscr F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have hDBound : (d : ℝ) ≤ d * logDiscr F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith
end Arithmetic.V.DegreeOneTransfer.NumFieldHeightOneSpectrum_3
end
end

/- P.M97636 -/
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.NumFieldHeightOneSpectrum_3
open NumberField Module Polynomial
variable {F : Type} [Field F] [NumberField F]
/-- 用有限和定义 polynomialMvPoly_36。 -/ def polynomialMvPoly_36 (f : ℤ[X]) (θ : 𝓞 F) (a : ℕ) : 𝓞 F :=
  ∑ i ∈ Finset.range (f.natDegree - a), f.coeff (a + 1 + i) • θ ^ i
/-- 给出 polynomialMvPoly_36 f θ a 的等价表达式。 -/ theorem coeffEq_129 (f : ℤ[X]) (θ : 𝓞 F) {a : ℕ} (ha : a < f.natDegree) :
    polynomialMvPoly_36 f θ a = polynomialMvPoly_36 f θ (a + 1) * θ + (f.coeff (a + 1) : 𝓞 F) := by
  unfold polynomialMvPoly_36
  have e : f.natDegree - a = (f.natDegree - (a + 1)) + 1 := by omega
  rw [e, Finset.sum_range_succ', Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show a + 1 + (i + 1) = a + 1 + 1 + i by ring, zsmul_eq_mul, zsmul_eq_mul, pow_succ]
    ring
  · simp [zsmul_eq_mul]
/-- 证明 polynomialMvPoly_36 f θ a = 0。 -/ theorem valueEqZero_807 (f : ℤ[X]) (θ : 𝓞 F) {a : ℕ} (ha : f.natDegree ≤ a) :
    polynomialMvPoly_36 f θ a = 0 := by
  simp [polynomialMvPoly_36, Nat.sub_eq_zero_of_le ha]
/-- 给出 (minpolyDiv ℚ (θ : F)).coeff a 的等价表达式。 -/ theorem minpolyDivEqRange {θ : 𝓞 F} {f : ℤ[X]} (hf : minpoly ℚ (θ : F) = f.map (algebraMap ℤ ℚ)) (a : ℕ) :
    (minpolyDiv ℚ (θ : F)).coeff a = algebraMap (𝓞 F) F (polynomialMvPoly_36 f θ a) := by
  have hint : IsIntegral ℚ (θ : F) := IsIntegral.of_finite ℚ _
  have hdegAux : (minpolyDiv ℚ (θ : F)).natDegree + 1 = f.natDegree := by
    rw [natDegree_minpolyDiv_succ hint, hf, natDegree_map_eq_of_injective (RingHom.injective_int _)]
  have top : ∀ a, f.natDegree ≤ a →
      (minpolyDiv ℚ (θ : F)).coeff a = algebraMap (𝓞 F) F (polynomialMvPoly_36 f θ a) := by
    intro a ha
    rw [valueEqZero_807 f θ ha, coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have step : ∀ k a, a + k = f.natDegree →
      (minpolyDiv ℚ (θ : F)).coeff a = algebraMap (𝓞 F) F (polynomialMvPoly_36 f θ a) := by
    intro k
    induction k with
    | zero => intro a ha; exact top a (by omega)
    | succ k ih =>
      intro a ha
      rw [coeff_minpolyDiv, ih (a + 1) (by omega), coeffEq_129 f θ (by omega : a < f.natDegree), hf,
        coeff_map]
      simp only [map_add, map_mul, map_intCast, eq_intCast, RingOfIntegers.coe_eq_algebraMap]
      ring
  rcases le_or_gt f.natDegree a with ha | ha
  · exact top a ha
  · exact step (f.natDegree - a) a (by omega)
/-- 证明所列各项有限和条件。 -/ theorem sumDistinct_3 {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : NumFieldPolyRankNullData F d θ f Δ co) {μ : Type} [Fintype μ] (y : μ → 𝓞 F) (l : μ × Fin d → ℤ)
    (h : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0) :
    ∑ i, (∑ a : Fin d, l (i, a) • polynomialMvPoly_36 f θ a) * y i = 0 ∧
      (l ≠ 0 → (fun i => ∑ a : Fin d, l (i, a) • polynomialMvPoly_36 f θ a) ≠ 0) := by
  classical
  have hdpImpl : 0 < d := hT.rank ▸ Module.finrank_pos
  have hind := NormMulLeNormSumLeTheory.linearIndependentGtPow_4 d θ hT.indep
  have oneLeExpExp : aeval (θ : F) f = 0 := by rw [← NormMulLeNormSumLeTheory.polynomialEq_6, hT.root]; rfl
  have hminAux : minpoly ℚ (θ : F) = f.map (algebraMap ℤ ℚ) :=
    NormMulLeNormSumLeTheory.minpolyEqAeval d (θ : F) hind f hT.monic hT.hNatDegreeEqD oneLeExpExp
  set pb := NormMulLeNormSumLeTheory.powerBasisAux_2 d (θ : F) hind hT.rank hdpImpl with hpb
  let b : Basis (Fin d) ℚ F := pb.basis
  have hb : ∀ a, b a = algebraMap (𝓞 F) F θ ^ (a : ℕ) :=
    NormMulLeNormSumLeTheory.powerBasisEqPow_2 d (θ : F) hind hT.rank hdpImpl
  set δ : F := aeval (θ : F) (derivative (minpoly ℚ (θ : F))) with hδ
  have hValueNonneg : δ ≠ 0 :=
    (Algebra.IsSeparable.isSeparable ℚ (θ : F)).aeval_derivative_ne_zero (minpoly.aeval ℚ _)
  have hτ : ∀ a, δ * b.traceDual a = algebraMap (𝓞 F) F (polynomialMvPoly_36 f θ a) := by
    intro a
    have e : b.traceDual a = (minpolyDiv ℚ (θ : F)).coeff a / δ := Module.Basis.traceDual_powerBasis_eq pb a
    rw [e, minpolyDivEqRange hminAux]
    field_simp
  have hrepr : ∀ x a, b.repr x a = Algebra.trace ℚ F (x * b.traceDual a) := by
    intro x a
    have e := Module.Basis.traceDual_repr_apply (b.traceDual) x a
    rw [Module.Basis.traceDual_traceDual] at e
    rw [e, Algebra.traceForm_apply]
  have hAlgebraMapEq_24 : (Δ : F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have hcoAux : ∀ (x : 𝓞 F) a, b.repr (algebraMap (𝓞 F) F x) a = (co x a : ℚ) / Δ := by
    intro x a
    have hc : (Δ : F) * algebraMap (𝓞 F) F x = ∑ a : Fin d, (co x a : F) * algebraMap (𝓞 F) F θ ^ (a : ℕ) := by
      have e := congrArg (algebraMap (𝓞 F) F) (hT.coord x)
      simpa [map_sum, zsmul_eq_mul] using e
    have e : algebraMap (𝓞 F) F x = ∑ a : Fin d, ((co x a : ℚ) / Δ) • b a := by
      simp only [hb, Rat.smul_def, Rat.cast_div, Rat.cast_intCast]
      rw [← mul_right_inj' hAlgebraMapEq_24, hc, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      field_simp
    rw [e, b.repr_sum_self]
  set c : μ → F := fun i => ∑ a : Fin d, (l (i, a) : ℚ) • b.traceDual a with hc
  have hz : ∑ i, c i * algebraMap (𝓞 F) F (y i) = 0 := by
    apply (traceForm_nondegenerate ℚ F).1 _
    intro x
    rw [Algebra.traceForm_apply, ← b.sum_repr x, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [mul_smul_comm, map_smul, hb]
    have key : Algebra.trace ℚ F ((∑ i, c i * algebraMap (𝓞 F) F (y i)) * algebraMap (𝓞 F) F θ ^ (j : ℕ)) =
        (∑ p : μ × Fin d, (l p : ℚ) * (co (θ ^ (j : ℕ) * y p.1) p.2 : ℚ)) / Δ := by
      rw [Finset.sum_mul, map_sum, Fintype.sum_prod_type, Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_div, hc]
      simp only [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have e : (l (i, a) : ℚ) • b.traceDual a * algebraMap (𝓞 F) F (y i) * algebraMap (𝓞 F) F θ ^ (j : ℕ) =
          (l (i, a) : ℚ) • (algebraMap (𝓞 F) F (θ ^ (j : ℕ) * y i) * b.traceDual a) := by
        rw [smul_mul_assoc, smul_mul_assoc, map_mul, map_pow]
        ring_nf
      rw [e, map_smul, ← hrepr, hcoAux, smul_eq_mul]
      ring
    have h0 : (∑ p : μ × Fin d, (l p : ℚ) * (co (θ ^ (j : ℕ) * y p.1) p.2 : ℚ)) = 0 := by
      exact_mod_cast h j
    rw [key, h0, zero_div, smul_zero]
  have hcast : ∀ i, algebraMap (𝓞 F) F (∑ a : Fin d, l (i, a) • polynomialMvPoly_36 f θ a) = δ * c i := by
    intro i
    rw [hc, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [map_zsmul, mul_smul_comm, hτ, Int.cast_smul_eq_zsmul]
  refine ⟨?_, ?_⟩
  · apply RingOfIntegers.coe_injective
    rw [map_sum, map_zero]
    simp only [map_mul, hcast]
    rw [← mul_zero δ, ← hz, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  · intro hl hc0
    apply hl
    funext p
    obtain ⟨i, a⟩ := p
    have hci : c i = 0 := by
      have e := congrArg (fun g => algebraMap (𝓞 F) F (g i)) hc0
      simp only [Pi.zero_apply, map_zero] at e
      rw [hcast] at e
      exact (mul_eq_zero.mp e).resolve_left hValueNonneg
    have hli := (Fintype.linearIndependent_iff.mp b.traceDual.linearIndependent) (fun a => (l (i, a) : ℚ)) hci a
    exact_mod_cast hli
end Arithmetic.V.DegreeOneTransfer.NumFieldHeightOneSpectrum_3
end
end

/- P.M90862 -/
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.NumFieldHeightOneSpectrum_3
open NumberField Module Polynomial
open Arithmetic.modularCard (varLocalHeight logDiscr)
variable {F : Type} [Field F] [NumberField F]
/-- 用有限和定义 ofCoords。 -/ def ofCoords {d : ℕ} {μ : Type} (θ : 𝓞 F) : (μ × Fin d → ℤ) →+ (μ → 𝓞 F) where
  toFun m i := ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ)
  map_zero' := by funext i; simp
  map_add' m m' := by funext i; simp [add_smul, Finset.sum_add_distrib]
omit [NumberField F] in
/-- 给出 ofCoords θ m i 的等价表达式。 -/ theorem ofCoordsEqSum {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) :
    ofCoords θ m i = ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ) := rfl
/-- 用积定义 addSubgroupAux_25。 -/ def addSubgroupAux_25 {μ : Type} (y : μ → 𝓞 F) (w : ℕ) : AddSubgroup (μ → 𝓞 F) :=
  (AddMonoidHom.mk' (fun p : 𝓞 F × (μ → 𝓞 F) => fun i => p.1 * y i + (w : 𝓞 F) * p.2 i)
    (fun p q => by funext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)).range
omit [NumberField F] in
/-- 证明两组条件等价。 -/ theorem addEq_168 {μ : Type} (y : μ → 𝓞 F) (w : ℕ) (z : μ → 𝓞 F) :
    z ∈ addSubgroupAux_25 y w ↔ ∃ t : 𝓞 F, ∃ v : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * v i = z i := by
  unfold addSubgroupAux_25
  rw [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨⟨t, v⟩, h⟩
    exact ⟨t, v, fun i => congrFun h i⟩
  · rintro ⟨t, v, h⟩
    exact ⟨⟨t, v⟩, funext h⟩
/-- 证明 intHt n ≤ E。 -/ theorem eBound_5 {n : ℤ} {E : ℝ} (hE : 0 ≤ E) (h : |(n : ℝ)| ≤ Real.exp E) : intHt n ≤ E := by
  have := logBound_84 (Real.one_le_exp hE) h
  rwa [Real.log_exp] at this
section Laws
variable (bGt : NumFieldMaxCond)
include bGt
/-- 估计 varLocalHeight x 的上界。 -/ theorem mulBoundAux_52 {w : ℕ} (hw : 1 ≤ w) (x : 𝓞 F) : varLocalHeight x ≤ varLocalHeight ((w : 𝓞 F) * x) := by
  have h0 := valueNonneg_7 bGt ((w : 𝓞 F) * x)
  rw [infinitePlaceIff bGt x h0]
  intro σ
  have h1 := (infinitePlaceIff bGt ((w : 𝓞 F) * x) h0).mp le_rfl σ
  have h2 : σ (((w : 𝓞 F) * x : 𝓞 F) : F) = w * σ (x : F) := by
    rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  have h3 : 0 ≤ σ (x : F) := by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _
  have h4 : σ (x : F) ≤ w * σ (x : F) := le_mul_of_one_le_left h3 (by exact_mod_cast hw)
  linarith
/-- 估计 varLocalHeight (ofCoords θ m i) 的上界。 -/ theorem ofCoordsLeAdd {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) {E : ℝ} (hE : 0 ≤ E)
    (hm : ∀ a, |(m (i, a) : ℝ)| ≤ Real.exp E) : varLocalHeight (ofCoords θ m i) ≤ E + d * varLocalHeight θ + d := by
  rw [ofCoordsEqSum]
  have hValuePos_26 := valueNonneg_7 bGt θ
  have htermA : ∀ a ∈ (Finset.univ : Finset (Fin d)), varLocalHeight (m (i, a) • θ ^ (a : ℕ)) ≤ E + d * varLocalHeight θ := by
    intro a _
    have h1 := addBound_42 bGt (m (i, a)) (θ ^ (a : ℕ))
    have h2 := eBound_5 hE (hm a)
    have h3 := powLeMul bGt θ a
    have h4 : (a : ℝ) * varLocalHeight θ ≤ d * varLocalHeight θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) hValuePos_26
    linarith
  have hnn : 0 ≤ E + d * varLocalHeight θ := by
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hValuePos_26
    linarith
  have h := sumLeLog bGt Finset.univ _ hnn htermA
  rwa [Finset.card_univ, Fintype.card_fin] at h
/-- 证明给定的高度界。 -/ theorem primitiveElementConstantBound {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : NumFieldPolyRankNullData F d θ f Δ co) (a : ℕ) : varLocalHeight (polynomialMvPoly_36 f θ a) ≤ (d + 1) * primitiveElementConstant d * logDiscr F + d := by
  unfold polynomialMvPoly_36
  have hD : 1 ≤ logDiscr F := oneBound_5 bGt
  have hθ : varLocalHeight θ ≤ primitiveElementConstant d * logDiscr F := hT.hθ
  have hValuePos_26 := valueNonneg_7 bGt θ
  have htermA : ∀ i ∈ Finset.range (f.natDegree - a),
      varLocalHeight (f.coeff (a + 1 + i) • θ ^ i) ≤ (d + 1) * primitiveElementConstant d * logDiscr F := by
    intro i hi
    rw [Finset.mem_range, hT.hNatDegreeEqD] at hi
    have h1 := addBound_42 bGt (f.coeff (a + 1 + i)) (θ ^ i)
    have h2 : intHt (f.coeff (a + 1 + i)) ≤ primitiveElementConstant d * logDiscr F := hT.hCoeffLePrimitiveElementConstant (a + 1 + i)
    have h3 := powLeMul bGt θ i
    have h4 : (i : ℝ) * varLocalHeight θ ≤ d * (primitiveElementConstant d * logDiscr F) :=
      mul_le_mul (by exact_mod_cast (by omega : i ≤ d)) hθ hValuePos_26 (Nat.cast_nonneg _)
    linarith
  have hnn : 0 ≤ (d + 1) * (primitiveElementConstant d : ℝ) * logDiscr F :=
    mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by linarith)
  have h := sumLeLog bGt _ _ hnn htermA
  rw [Finset.card_range] at h
  have : ((f.natDegree - a : ℕ) : ℝ) ≤ d := by rw [hT.hNatDegreeEqD]; exact_mod_cast Nat.sub_le d a
  linarith
/-- 证明条件 ArithSubmodMatrixCond_5。 -/ theorem submodMatrixCore {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : NumFieldPolyRankNullData F d θ f Δ co) {μ : Type} [Fintype μ] (y : μ → 𝓞 F) (w B : ℕ) {L Y : ℝ} (hB : 1 ≤ B)
    (hY : ∀ i, varLocalHeight (y i) ≤ Y)
    (hsize : (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F) < w)
    (finsuppSingle_53 : Real.log B + (d + 1) * primitiveElementConstant d * logDiscr F + 2 * d ≤ L)
    (hrel : ∀ c : μ → 𝓞 F, (∀ i, varLocalHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) :
    submoduleMatrix.Core.ArithSubmodMatrixCond_5 ((addSubgroupAux_25 y w).comap (ofCoords (d := d) θ)) w B := by
  classical
  intro l hl hdivAux
  have hD : 1 ≤ logDiscr F := oneBound_5 bGt
  have hθ : varLocalHeight θ ≤ primitiveElementConstant d * logDiscr F := hT.hθ
  have hValuePos_26 := valueNonneg_7 bGt θ
  have integerAux_17 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hvan : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0 := by
    intro j
    have hmem : (fun p : μ × Fin d => co (θ ^ (j : ℕ) * y p.1) p.2) ∈
        (addSubgroupAux_25 y w).comap (ofCoords (d := d) θ) := by
      rw [AddSubgroup.mem_comap, addEq_168]
      refine ⟨(Δ : 𝓞 F) * θ ^ (j : ℕ), 0, fun i => ?_⟩
      rw [ofCoordsEqSum, Pi.zero_apply, mul_zero, add_zero]
      show (Δ : 𝓞 F) * θ ^ (j : ℕ) * y i = ∑ a : Fin d, co (θ ^ (j : ℕ) * y i) a • θ ^ (a : ℕ)
      rw [← hT.coord]
      ring
    have hRangeNotMem := hdivAux _ hmem
    apply Int.eq_zero_of_abs_lt_dvd hRangeNotMem
    have hm : ∀ p : μ × Fin d,
        |(co (θ ^ (j : ℕ) * y p.1) p.2 : ℝ)| ≤ Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F) := by
      intro p
      refine (expBound_31 _).trans (Real.exp_le_exp.mpr ?_)
      have h1 : intHt (co (θ ^ (j : ℕ) * y p.1) p.2) ≤ varLocalHeight (θ ^ (j : ℕ) * y p.1) + primitiveElementConstant d * logDiscr F :=
        hT.hLogBound_22 (θ ^ (j : ℕ) * y p.1) p.2
      have h2 := mulLeAdd_3 bGt (θ ^ (j : ℕ)) (y p.1)
      have h3 := powLeMul bGt θ j
      have h4 : (j : ℝ) * varLocalHeight θ ≤ d * (primitiveElementConstant d * logDiscr F) :=
        mul_le_mul (by exact_mod_cast j.isLt.le) hθ hValuePos_26 (Nat.cast_nonneg _)
      have h5 := hY p.1
      linarith
    have hsum : |((∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 : ℤ) : ℝ)| < w := by
      push_cast
      refine lt_of_le_of_lt ?_ hsize
      calc |∑ p : μ × Fin d, (l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2|
          ≤ ∑ p : μ × Fin d, |(l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : μ × Fin d, (B : ℝ) * Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F) := by
            refine Finset.sum_le_sum (fun p _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (by exact_mod_cast hl p) (hm p) (abs_nonneg _) (Nat.cast_nonneg _)
        _ = (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    exact_mod_cast hsum
  obtain ⟨hRangeEqSumNonneg, hNeA⟩ := sumDistinct_3 hT y l hvan
  by_contra hAlgNeZero
  apply hNeA hAlgNeZero
  apply hrel _ _ hRangeEqSumNonneg
  intro i
  have htermA : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      varLocalHeight (l (i, a) • polynomialMvPoly_36 f θ a) ≤ Real.log B + ((d + 1) * primitiveElementConstant d * logDiscr F + d) := by
    intro a _
    have h1 := addBound_42 bGt (l (i, a)) (polynomialMvPoly_36 f θ a)
    have h2 : intHt (l (i, a)) ≤ Real.log B := logBound_84 integerAux_17 (by exact_mod_cast hl (i, a))
    have h3 := primitiveElementConstantBound bGt hT a
    linarith
  have hnn : 0 ≤ Real.log B + ((d + 1) * primitiveElementConstant d * logDiscr F + d) := by
    have h1 := Real.log_nonneg integerAux_17
    have h2 : 0 ≤ (d + 1) * (primitiveElementConstant d : ℝ) * logDiscr F :=
      mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by linarith)
    have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h := sumLeLog bGt Finset.univ _ hnn htermA
  rw [Finset.card_univ, Fintype.card_fin] at h
  linarith
end Laws
/-- 选取满足所列不等条件的 e。 -/ theorem injectiveNeZero {d : ℕ} {θ : 𝓞 F}
    (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ))) (hd : finrank ℚ F = d)
    {μ : Type} [Fintype μ] [DecidableEq μ] (v : μ × Fin d → μ × Fin d → ℤ) (hvAux : (Matrix.of v).det ≠ 0) :
    ∃ e : μ → μ × Fin d, (Matrix.of fun k i => ofCoords θ (v (e k)) i).det ≠ 0 := by
  classical
  let φQ : (μ × Fin d → ℚ) →ₗ[ℚ] (μ → F) := LinearMap.pi fun i =>
    ∑ a : Fin d, (LinearMap.proj (i, a) : (μ × Fin d → ℚ) →ₗ[ℚ] ℚ).smulRight ((θ : F) ^ (a : ℕ))
  have hMvPolyEq_23 : ∀ m i, φQ m i = ∑ a : Fin d, m (i, a) • (θ : F) ^ (a : ℕ) := by
    intro m i
    simp [φQ]
  have hinj : Function.Injective φQ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    funext p
    have h := congrFun hm p.1
    rw [hMvPolyEq_23, Pi.zero_apply] at h
    exact Fintype.linearIndependent_iff.mp hind (fun a => m (p.1, a)) h p.2
  let q : μ × Fin d → μ × Fin d → ℚ := fun b p => (v b p : ℚ)
  have hq : LinearIndependent ℚ q := by
    have h1 : ((Int.castRingHom ℚ).mapMatrix (Matrix.of v)).det ≠ 0 := by
      rw [← RingHom.map_det, eq_intCast]
      exact Int.cast_ne_zero.mpr hvAux
    exact Matrix.linearIndependent_rows_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit h1))
  let r : μ × Fin d → (μ → F) := fun b => φQ (q b)
  have hr : LinearIndependent ℚ r := hq.map' φQ (LinearMap.ker_eq_bot.mpr hinj)
  have hcard : Fintype.card (μ × Fin d) = finrank ℚ (μ → F) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, hd, Fintype.card_prod,
      Fintype.card_fin]
  have hspanQ : Submodule.span ℚ (Set.range r) = ⊤ := hr.span_eq_top_of_card_eq_finrank' hcard
  have hValueEqBy : ∀ z : μ → F, z ∈ Submodule.span F (Set.range r) := by
    intro z
    have hz : z ∈ Submodule.span ℚ (Set.range r) := by rw [hspanQ]; trivial
    exact Submodule.span_le_restrictScalars ℚ F (Set.range r) hz
  obtain ⟨s, hs, hspanA, hli⟩ := exists_linearIndependent F (Set.range r)
  let bs : Basis s F (μ → F) := Basis.mk hli (by
    rw [Subtype.range_coe, hspanA]
    intro z _
    exact hValueEqBy z)
  let e0 : s ≃ μ := bs.indexEquiv (Pi.basisFun F μ)
  have hmem : ∀ k : μ, ∃ b, r b = ((e0.symm k : s) : μ → F) := fun k => hs (e0.symm k).2
  choose e he using hmem
  refine ⟨e, ?_⟩
  have linearIndependentAux_54 : LinearIndependent F (fun k : μ => ((e0.symm k : s) : μ → F)) := hli.comp _ e0.symm.injective
  have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp linearIndependentAux_54
  have hMatrixEq_5 := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmat : (algebraMap (𝓞 F) F).mapMatrix (Matrix.of fun k i => ofCoords θ (v (e k)) i) =
      Matrix.of fun k => ((e0.symm k : s) : μ → F) := by
    ext k i
    rw [Matrix.of_apply, ← he k]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ofCoordsEqSum, map_sum,
      map_pow, r, hMvPolyEq_23, q, Rat.smul_def, Rat.cast_intCast, zsmul_eq_mul, RingOfIntegers.coe_eq_algebraMap,
      map_mul, map_intCast]
  intro h0
  apply hMatrixEq_5.ne_zero
  have h1 : (algebraMap (𝓞 F) F) (Matrix.of fun k i => ofCoords θ (v (e k)) i).det = 0 := by rw [h0, map_zero]
  rw [RingHom.map_det, hmat] at h1
  exact h1
/-- 证明条件 NumFieldFinrankCond_202。 -/ theorem addSubgroupResidue (bGt : NumFieldMaxCond) (indep : submoduleMatrix.Core.AddSubgroupMatrixCond_5)
    (residue : NumFieldFinrankCond_126) : NumFieldFinrankCond_202 := by
  intro d μ _ _
  classical
  obtain ⟨addSubgroupAux_2, hCr⟩ := residue d
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (primitiveElementConstant d : ℝ) with hK
  set C1 : ℝ := (d + 1) * K + 2 * d + M + 2 with hcomapA
  set maxAddSubgroup_2 : ℝ := max addSubgroupAux_2 0 with maxAddSubgroup
  refine ⟨C1 + d * K + 3 * M + 2 * d + maxAddSubgroup_2 + 3, ?_⟩
  intro F _ _ hd y w L Y hL hY hw hrel
  set C : ℝ := C1 + d * K + 3 * M + 2 * d + maxAddSubgroup_2 + 3 with hC
  set D : ℝ := logDiscr F with den12
  have hD : 1 ≤ D := oneBound_5 bGt
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hM0Aux : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hLeMaxRightEq_2 : 0 ≤ maxAddSubgroup_2 := le_max_right _ _
  have hAddSubgroupEqLeMaxLeft : addSubgroupAux_2 ≤ maxAddSubgroup_2 := le_max_left _ _
  have hAddEqBy_26 : (d + 1) * K * D + (2 * d + M + 2) ≤ C1 * D := by
    have := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 * d + M + 2 by positivity)
    rw [hcomapA]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0) (show (0 : ℝ) ≤ D - 1 by linarith)]
  have hMulEqBy_32 : 0 ≤ C1 * D := by
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0) (show (0 : ℝ) ≤ D by linarith)
    linarith
  have hMulEqAdd_4 : C * D = C1 * D + d * K * D + 3 * M * D + 2 * d * D + maxAddSubgroup_2 * D + 3 * D := by rw [hC]; ring
  have algebraMapAux_159 : (M : ℝ) ≤ M * D := le_mul_of_one_le_right hM0Aux hD
  have hDBound : (d : ℝ) ≤ d * D := le_mul_of_one_le_right hd0Aux hD
  have hMulEqMulNonneg_12 : 0 ≤ d * K * D := mul_nonneg (mul_nonneg hd0Aux hK0) (by linarith)
  have hAddSubgroupEqMulLeMulOfNonnegRight : addSubgroupAux_2 * D ≤ maxAddSubgroup_2 * D := mul_le_mul_of_nonneg_right hAddSubgroupEqLeMaxLeft (by linarith)
  have hMulEqMulNonneg_15 : 0 ≤ maxAddSubgroup_2 * D := mul_nonneg hLeMaxRightEq_2 (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i0⟩⟩
  · refine ⟨fun _ => 0, fun _ _ => 0, ?_, fun b => isEmptyElim b⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have hY0Aux : 0 ≤ Y := (valueNonneg_7 bGt (y i0)).trans (hY i0)
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exfalso
      rw [h, Nat.cast_zero, Real.log_zero] at hw
      linarith
    · exact h
  have hLogLeR : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have hExpEqExpLog_2 : Real.exp (Real.log w) = w := Real.exp_log (by linarith)
  have hw0 : (w : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have valuationAux_86 : varLocalHeight (w : 𝓞 F) = Real.log w := by
    have := arithmeticEqLog bGt (F := F) (w : ℤ)
    rwa [Int.cast_natCast, logEq_3 hw1] at this
  have hLogNonneg : 0 ≤ Real.log w := Real.log_nonneg hLogLeR
  set B : ℕ := ⌊Real.exp (L - C1 * D)⌋₊ with hBdefA
  rcases Nat.eq_zero_or_pos B with hB0 | hToRealEqENNReal_2
  ·
    have loc62 : L < C1 * D := by
      have h1 := Nat.floor_eq_zero.mp hB0
      have h2 : L - C1 * D < 0 := Real.exp_lt_exp.mp (by rw [Real.exp_zero]; exact h1)
      linarith
    refine ⟨fun _ => 0, fun b i => if b = i then 1 else 0, ?_, ?_⟩
    · have hdiag : (Matrix.of fun b i => (0 : 𝓞 F) * y i + (w : 𝓞 F) * (if b = i then 1 else 0)) =
          Matrix.diagonal (fun _ => (w : 𝓞 F)) := by
        ext b i
        by_cases hbiAux : b = i
        · simp [hbiAux]
        · simp [hbiAux, Matrix.diagonal_apply_ne _ hbiAux]
      simp only
      rw [hdiag, Matrix.det_diagonal, Finset.prod_const]
      exact pow_ne_zero _ hw0
    · intro b i
      simp only
      refine ⟨?_, ?_, ?_⟩
      · by_cases hbiAux : b = i
        · rw [if_pos hbiAux, zero_mul, zero_add, mul_one, valuationAux_86]
          linarith
        · rw [if_neg hbiAux, zero_mul, zero_add, mul_zero, valueEqZero_33 bGt]
          linarith
      · rw [valueEqZero_33 bGt]
        linarith
      · by_cases hbiAux : b = i
        · rw [if_pos hbiAux, endAux_5 bGt]
          linarith
        · rw [if_neg hbiAux, valueEqZero_33 bGt]
          linarith
  have hB1 : 1 ≤ B := hToRealEqENNReal_2
  have integerAux_17 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hBle : (B : ℝ) ≤ Real.exp (L - C1 * D) := Nat.floor_le (Real.exp_pos _).le
  have hExpEqLtFloorAddOne : Real.exp (L - C1 * D) < B + 1 := Nat.lt_floor_add_one _
  have hLogBound_43 : Real.log B ≤ L - C1 * D := (Real.log_le_iff_le_exp (by linarith)).mpr hBle
  obtain ⟨θ, f, Δ, co, hT⟩ := arithmeticAux_88 F d hd
  have hθ : varLocalHeight θ ≤ K * D := hT.hθ
  have hValuePos_26 := valueNonneg_7 bGt θ
  have hind := NormMulLeNormSumLeTheory.linearIndependentGtPow_4 d θ hT.indep
  have finsuppSingle_53 : Real.log B + (d + 1) * primitiveElementConstant d * logDiscr F + 2 * d ≤ L := by
    have : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by linarith
    exact this
  have hsize : (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F) < w := by
    have h1 : (M : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp (M : ℝ)]
    have h2 : (M : ℝ) * B ≤ Real.exp M * Real.exp (L - C1 * D) :=
      mul_le_mul h1 hBle (by linarith) (Real.exp_pos _).le
    have h3 : (M : ℝ) + (L - C1 * D) + (Y + (d + 1) * K * D) < Real.log w := by linarith
    calc (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F)
        = (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) := rfl
      _ ≤ Real.exp M * Real.exp (L - C1 * D) * Real.exp (Y + (d + 1) * K * D) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (M + (L - C1 * D) + (Y + (d + 1) * K * D)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ < Real.exp (Real.log w) := Real.exp_lt_exp.mpr h3
      _ = w := hExpEqExpLog_2
  have hBGtEq_4 := submodMatrixCore bGt hT y w B hB1 hY hsize finsuppSingle_53 hrel
  have hU : ∀ m : μ × Fin d → ℤ, (w : ℤ) • m ∈ (addSubgroupAux_25 y w).comap (ofCoords (d := d) θ) := by
    intro m
    rw [AddSubgroup.mem_comap, addEq_168]
    refine ⟨0, ofCoords θ m, fun i => ?_⟩
    rw [zero_mul, zero_add, ofCoordsEqSum, ofCoordsEqSum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  obtain ⟨v, hNAux_3, hdetAux, hAlgOfSizeEq_4⟩ := indep (μ × Fin d) ((addSubgroupAux_25 y w).comap (ofCoords (d := d) θ)) w B
    (by omega) (by omega) hU hBGtEq_4
  rw [← hM] at hAlgOfSizeEq_4
  obtain ⟨e, he⟩ := injectiveNeZero hind hd v hdetAux
  have hMvPoly_2 : ∀ k : μ, ∃ t : 𝓞 F, ∃ u : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * u i = ofCoords θ (v (e k)) i := by
    intro k
    have := hNAux_3 (e k)
    rwa [AddSubgroup.mem_comap, addEq_168] at this
  choose P U hP using hMvPoly_2
  have hres : ∀ k : μ, ∃ t : 𝓞 F, ((w : ℤ) : 𝓞 F) ∣ P k - t ∧ varLocalHeight t ≤ intHt (w : ℤ) + addSubgroupAux_2 * D :=
    fun k => hCr F hd (P k) (w : ℤ) (by exact_mod_cast (by omega : w ≠ 0))
  choose T hentryAux hentryAux_2 using hres
  choose Q hQ using hentryAux
  have hentry : ∀ k i, T k * y i + (w : 𝓞 F) * (U k i + Q k * y i) = ofCoords θ (v (e k)) i := by
    intro k i
    have h1 := hP k i
    have h2 := hQ k
    rw [Int.cast_natCast] at h2
    rw [← h1]
    linear_combination (-(y i)) * h2
  have hdescAux_2 : ∀ k p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
    intro k p
    refine (hAlgOfSizeEq_4 (e k) p).trans ?_
    set z : ℝ := M + (C1 * D - L) / 2 with hz
    have hsq : Real.sqrt ((M : ℝ) / B) ≤ Real.exp z := by
      rw [← Real.sqrt_sq (Real.exp_pos z).le]
      apply Real.sqrt_le_sqrt
      have e1 : Real.exp z ^ 2 = Real.exp (2 * M) * Real.exp (C1 * D - L) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hz]
        ring
      have e2 : Real.exp (L - C1 * D) * Real.exp (C1 * D - L) = 1 := by
        rw [← Real.exp_add]
        simp
      have e3A : 2 * (M : ℝ) + 1 ≤ Real.exp (2 * M) := by linarith [Real.add_one_le_exp (2 * (M : ℝ))]
      have hu := Real.exp_pos (C1 * D - L)
      have h5 : 1 ≤ 2 * B * Real.exp (C1 * D - L) := by
        have hPowBound_96 : Real.exp (L - C1 * D) ≤ 2 * B := by linarith
        have hMulLeMulOfNonnegRightEq_5 := mul_le_mul_of_nonneg_right hPowBound_96 hu.le
        linarith
      rw [e1, div_le_iff₀ (by linarith)]
      have h6Aux : (M : ℝ) ≤ M * (2 * B * Real.exp (C1 * D - L)) := le_mul_of_one_le_right hM0Aux h5
      have h8Aux : 0 ≤ Real.exp (C1 * D - L) * B := by positivity
      have h7 : (2 * M + 1) * (Real.exp (C1 * D - L) * B) ≤ Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) :=
        mul_le_mul_of_nonneg_right e3A h8Aux
      have e4 : (2 * (M : ℝ) + 1) * (Real.exp (C1 * D - L) * B) =
          M * (2 * B * Real.exp (C1 * D - L)) + Real.exp (C1 * D - L) * B := by ring
      have e5 : Real.exp (2 * M) * Real.exp (C1 * D - L) * B =
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) := by ring
      rw [e5]
      linarith
    have h1 : (M : ℝ) + 1 ≤ Real.exp M := Real.add_one_le_exp _
    have h2 : ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B) ≤ Real.exp M * Real.exp z :=
      mul_le_mul h1 hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
    calc (w : ℝ) * (((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B))
        ≤ Real.exp (Real.log w) * (Real.exp M * Real.exp z) := by
          rw [hExpEqExpLog_2]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hz]
          ring
  have hOfCoordsEqBy : ∀ k i, varLocalHeight (ofCoords θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) * D := by
    intro k i
    have hE0 : 0 ≤ Real.log w + 2 * M + (C1 * D - L) / 2 := by linarith
    have h1 := ofCoordsLeAdd bGt θ (v (e k)) i hE0 (fun a => hdescAux_2 k (i, a))
    have h2 : (d : ℝ) * varLocalHeight θ ≤ d * (K * D) := mul_le_mul_of_nonneg_left hθ hd0Aux
    have h3 : (C - 1) * D = C * D - D := by ring
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, ?_, ?_⟩
  · have hmat : (Matrix.of fun k i => T k * y i + (w : 𝓞 F) * (U k i + Q k * y i)) =
        Matrix.of fun k i => ofCoords θ (v (e k)) i := by
      exact Matrix.ext fun k i => hentry k i
    rw [hmat]
    exact he
  · intro k i
    have cofNorm : varLocalHeight (T k) ≤ Real.log w + addSubgroupAux_2 * D := by
      have := hentryAux_2 k
      rwa [logEq_3 hw1] at this
    have submodMatrix_214 : varLocalHeight (T k * y i) ≤ Real.log w + addSubgroupAux_2 * D + Y := by
      linarith [mulLeAdd_3 bGt (T k) (y i), hY i]
    refine ⟨?_, ?_, ?_⟩
    · rw [hentry]
      have := hOfCoordsEqBy k i
      have h3 : (C - 1) * D = C * D - D := by ring
      linarith
    · linarith
    · have hmul := mulBoundAux_52 bGt hw1 (U k i + Q k * y i)
      have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = ofCoords θ (v (e k)) i + -(T k * y i) := by
        rw [← hentry]
        ring
      have h1 := addLeMax_5 bGt (ofCoords θ (v (e k)) i) (-(T k * y i))
      rw [houseCanonicalEmbeddingEq bGt] at h1
      have h2 := hOfCoordsEqBy k i
      have h3 : (C - 1) * D = C * D - D := by ring
      have h4 : max (varLocalHeight (ofCoords θ (v (e k)) i)) (varLocalHeight (T k * y i)) ≤
          max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + addSubgroupAux_2 * D + Y) := max_le_max h2 submodMatrix_214
      rw [hsub] at hmul
      have h5 : max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + addSubgroupAux_2 * D + Y) + 1 ≤ 2 * Real.log w := by
        rcases max_cases (Real.log w - L / 2 + (C - 1) * D) (Real.log w + addSubgroupAux_2 * D + Y) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h] <;> linarith
      linarith
end Arithmetic.V.DegreeOneTransfer.NumFieldHeightOneSpectrum_3
namespace Arithmetic.V.DegreeOneTransfer
open NumFieldHeightOneSpectrum_3
/-- 证明条件 SubmodMatrixCoreCond_6。 -/ theorem bGtIndep : SubmodMatrixCoreCond_6 := fun bGt indep =>
  ⟨primitiveElementConstantLogDiscr bGt, addSubgroupResidue bGt indep (primitiveElementConstantLogDiscr bGt)⟩
end Arithmetic.V.DegreeOneTransfer
end
end

/- P.M53031 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam.AdjugateFilterNeTheory
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.ArithSubmodMatrixCond_3
open Arithmetic.submoduleMatrix.RationalPointAux (mvPolyWittVector)
section ExpSr
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}
/-- 用维特向量定义 valuationLtOne_15。 -/ def valuationLtOne_15 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) K) :=
  Matrix.of fun i l => (pderiv l (f i)).map (WittVector.constantCoeff (p := p) (R := K))
variable {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
  [IsScalarTower K (MvPolynomial (Fin s) K) F]
/-- 区分条件成立与否，分段定义 mvPolyAux_74。 -/ def mvPolyAux_74 (m k : ℕ) (l : Fin s) : mvPolyWittVector_2 F s m := if h : k < m then X (l, ⟨k, h⟩) else 0
/-- 用结构映射定义 wittVector_75。 -/ def wittVector_75 (m : ℕ) (e : ℕ → Fin s → mvPolyWittVector_2 F s m) (l : Fin s) : WittVector p (mvPolyWittVector_2 F s m) :=
  inlE p (C (algebraMap _ F (X l : MvPolynomial (Fin s) K))) fun k : Fin m => e k l
/-- 用赋值定义 algebraMapDet。 -/ def algebraMapDet (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (k : ℕ) (i l : Fin s) : F :=
  ((algebraMap _ F (valuationLtOne_15 p f).det)⁻¹ * algebraMap _ F ((valuationLtOne_15 p f).adjugate i l)) ^ p ^ (k + 1)
/-- 用有限和定义 mvPolyEval_17。 -/ def mvPolyEval_17 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ)
    (e : ℕ → Fin s → mvPolyWittVector_2 F s m) (k : ℕ) (i : Fin s) : mvPolyWittVector_2 F s m :=
  ∑ l, C (algebraMapDet p f k i l) * (mvPolyAux_74 m k l -
    (eval₂ (coeffEqSupp p K (mvPolyWittVector_2 F s m)) (fun l' => depSR.algIndepEqZero k (wittVector_75 (K := K) p m e l')) (f l)).coeff (k + 1))
/-- 取值为 stepTerminationBy (mvPolyEval_17 p f m)。 -/ def arithmeticAux_85 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ) : ℕ → Fin s → mvPolyWittVector_2 F s m :=
  stepTerminationBy (mvPolyEval_17 p f m)
omit [Fact p.Prime] [CharP K p] [Algebra K F] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
/-- 证明两侧 algIndepEqZero 的值相同。 -/ theorem subsemiringDepWittVector (m : ℕ) {e e' : ℕ → Fin s → mvPolyWittVector_2 F s m} {k : ℕ}
    (h : ∀ n < k, e n = e' n) (l : Fin s) :
    depSR.algIndepEqZero k (wittVector_75 (K := K) p m e l) = depSR.algIndepEqZero k (wittVector_75 (K := K) p m e' l) := by
  refine WittVector.ext fun n => ?_
  rw [subsemiringDepEqCoeff, subsemiringDepEqCoeff]
  split_ifs with hn
  · rcases n with _ | n
    · rfl
    · change (if h : n < m then e (⟨n, h⟩ : Fin m) l else 0) =
        (if h : n < m then e' (⟨n, h⟩ : Fin m) l else 0)
      split_ifs with hm
      · exact congrFun (h n (by omega)) l
      · rfl
  · rfl
omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
/-- 给出 arithmeticAux_85 的计算公式。 -/ theorem unfoldStepEq (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m k : ℕ) :
    arithmeticAux_85 (F := F) p f m k = mvPolyEval_17 p f m (arithmeticAux_85 p f m) k := by
  unfold arithmeticAux_85
  refine stepEq_26 _ (fun e e' k h => ?_) k
  unfold mvPolyEval_17
  have ht : (fun l' => depSR.algIndepEqZero k (wittVector_75 (K := K) p m e l')) =
      fun l' => depSR.algIndepEqZero k (wittVector_75 (K := K) p m e' l') :=
    funext (subsemiringDepWittVector p m h)
  rw [ht]
omit [CharP K p] in
/-- 证明左端属于 Ψ.F (μ * (p : ℤ) ^ (j + 1))。 -/ theorem evalMemPow_2 {S : Type} [CommRing S] [CharP S p] [Algebra K S] (Ψ : MulSubgroups S)
    (monotoneAux_93 : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K S r ∈ Ψ.F 0) (κ α β g : ℕ)
    (P : MvPolynomial (Fin s) (WittVector p K)) (hP : P.totalDegree ≤ g)
    (b : Fin s → WittVector p S)
    (j : ℕ) (hb0Aux : ∀ l, (b l).coeff 0 ∈ Ψ.F κ)
    (hb : ∀ l n, 1 ≤ n → n ≤ j → (b l).coeff n ∈ Ψ.F ((α * n - β : ℤ) * (p : ℤ) ^ n))
    (hbz : ∀ l n, j < n → (b l).coeff n = 0) (μ : ℤ) (h1 : (κ * g : ℤ) ≤ μ)
    (h2 : (κ * g - α + α * (j + 1) : ℤ) ≤ μ) (h3 : (κ * g - 2 * β + α * (j + 1) : ℤ) ≤ μ) :
    (eval₂ (coeffEqSupp p K S) b P).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
  classical
  obtain ⟨⟨Ψ₁, hWittVector_23, toAffineAux_6⟩, hI₁, redAux_15⟩ := primeArith p S Ψ α (j + 1) monotoneAux_93
  obtain ⟨⟨matrixMvPoly_41, hMonicEq_2, algebraMapAux_171⟩, hI₀, -⟩ := primeArith p S Ψ 0 (j + 1) monotoneAux_93
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hWittVector_7 : ∀ (γ : ℤ) w, AnalyticAtH Ψ γ (j + 1) w → w ∈ Ψ₁.F γ := fun γ w h => (toAffineAux_6 γ w).2 (hI₁ γ w h).1
  have hWittVector_6 : ∀ (γ : ℤ) w, AnalyticAtH Ψ γ (j + 1) w → w ∈ matrixMvPoly_41.F γ := fun γ w h => (algebraMapAux_171 γ w).2 (hI₀ γ w h).1
  have shift : ∀ (γ : ℤ) w, AnalyticAtH Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (toAffineAux_6 _ w).2 ((hI₁ γ w h).2 h0)
  have hAddEq_36 : ∀ (γ : ℤ) w, w ∈ matrixMvPoly_41.F γ → AnalyticAtH Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (algebraMapAux_171 γ w).1 h k hk
  have hWittVectorEqBy_3 : ∀ (γ : ℤ) (t : S), t ∈ Ψ.F γ → AnalyticAtH Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, AnalyticAtH Ψ 0 (j + 1) (coeffEqSupp p K S r) := by
    intro r k _
    rw [zero_mul, coeffEqSupp, WittVector.map_coeff]
    exact hc _
  set c := coeffEqSupp p K S with submodAux_696
  have hc₁ : ∀ r, c r ∈ Ψ₁.F 0 := fun r => hWittVector_7 0 _ (hcst r)
  have hc₀ : ∀ r, c r ∈ matrixMvPoly_41.F 0 := fun r => hWittVector_6 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Fin s → WittVector p S,
      ∀ o, a o = WittVector.teichmuller p ((b o).coeff 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin s → WittVector p S, ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (b o).coeff k := ⟨_, fun _ => rfl⟩
  have hSubsemiringDepEqAdd : ∀ o, b o = a o + h o := by
    intro o
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_add_of_disjoint k (a o) (h o) ?_]
    · rcases k with _ | k
      · simp [ha, hh]
      · simp [ha, hh]
    · intro n
      rcases n with _ | n
      · right; simp [hh]
      · left; simp [ha]
  have ha₁ : ∀ o, a o ∈ Ψ₁.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact hWittVector_7 _ _ (hWittVectorEqBy_3 _ _ (hb0Aux o))
  have ha₀ : ∀ o, a o ∈ matrixMvPoly_41.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact hWittVector_6 _ _ (hWittVectorEqBy_3 _ _ (hb0Aux o))
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((β : ℕ) : ℤ)) := by
    intro o
    refine (toAffineAux_6 _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with hk0Aux
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      by_cases hnj : n + 1 ≤ j
      · convert hb o (n + 1) (by omega) hnj using 2
        push_cast; ring
      · rw [hbz o (n + 1) (by omega)]
        exact zero_mem _
  obtain ⟨hPa, hrem⟩ := asSumSumInduction (WittVector p K) (WittVector p S) (Fin s) c Ψ₁ κ β g a h P
    hWittVector_23 hc₁ (fun o => ⟨ha₁ o, hh₁ o⟩) hP
  have hTotalDegreeLeSub : ∀ Q : MvPolynomial (Fin s) (WittVector p K), Q.totalDegree ≤ g →
      eval₂ c a Q ∈ matrixMvPoly_41.F ((κ * g : ℕ) : ℤ) := fun Q hQ =>
    (asSumSumInduction (WittVector p K) (WittVector p S) (Fin s) c matrixMvPoly_41 κ 0 g a 0 Q
      hMonicEq_2 hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
  obtain ⟨tt, httAux⟩ : ∃ tt : Fin s → WittVector p S, ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have hXDistinct : ∀ o, (pderiv o P).totalDegree ≤ g := fun o => (pderivEqZero o P).trans hP
  have hAddEq_45 : ∀ o, AnalyticAtH Ψ ((κ * g : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [httAux]; exact hWittVectorEqBy_3 _ _ (by simpa using hAddEq_36 _ _ (hTotalDegreeLeSub _ (hXDistinct o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o P) - tt o ∈ Ψ₁.F (((κ * g : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (hAddEq_36 _ _ (sub_mem (hTotalDegreeLeSub _ (hXDistinct o)) (hWittVector_6 _ _ (hAddEq_45 o)))) ?_
    change WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o P) - tt o) = 0
    rw [map_sub, httAux]
    exact sub_eq_zero.2 rfl
  obtain ⟨iteratedPreimage, hp1, hp2, hp3, hPowEqZeroLe⟩ : ∃ iteratedPreimage : Bool × Option (Fin s) → WittVector p S,
      iteratedPreimage (false, none) = eval₂ c a P ∧
      iteratedPreimage (true, none) = eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o ∧
      (∀ o, iteratedPreimage (false, some o) = tt o * h o) ∧
      (∀ o, iteratedPreimage (true, some o) = (eval₂ c a (pderiv o P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o)
        (eval₂ c a P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) P = ∑ x, iteratedPreimage x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun subringEqColEq => iteratedPreimage (true, subringEqColEq)),
      Fintype.sum_option (fun subringEqColEq => iteratedPreimage (false, subringEqColEq)), hp1, hp2]
    simp only [hp3, hPowEqZeroLe]
    have e1 : ∑ o, eval₂ c a (pderiv o P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have hGBound_3 : (((κ * g : ℕ) : ℤ)) = (κ * g : ℤ) := by push_cast; ring
  have filter54 : (0 : ℤ) ≤ β := Int.natCast_nonneg β
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Fin s))),
      CoeffCond_6 p Ψ α ((κ * g : ℕ) : ℤ) (j + 1) (iteratedPreimage x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (toAffineAux_6 _ _).1 hPa
    · rw [hp3]
      exact (toAffineAux_6 _ _).1 (hWittVector_23 (by linarith) (Ψ₁.mul (hWittVector_7 _ _ (hAddEq_45 o)) (hh₁ o)))
    · rw [hp2]; exact (toAffineAux_6 _ _).1 (hWittVector_23 (by linarith) hrem)
    · rw [hPowEqZeroLe]; exact (toAffineAux_6 _ _).1 (hWittVector_23 (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have hcar := redAux_15 ((κ * g : ℕ) : ℤ) _ Finset.univ iteratedPreimage hball (j + 1) (by omega) le_rfl
  have subMemL : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ + α * ((j + 1 : ℕ) : ℤ) ≤ μ →
      w.coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    exact monotoneAux_93 (mul_le_mul_of_nonneg_right hγ (pow_nonneg hp _)) ((toAffineAux_6 γ w).1 hw (j + 1) le_rfl)
  have hcoefA : ∀ x, (iteratedPreimage x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]
      have h0 := hAddEq_36 _ _ (hTotalDegreeLeSub P hP) (j + 1) le_rfl
      exact monotoneAux_93 (mul_le_mul_of_nonneg_right (by rw [hGBound_3]; exact h1) (pow_nonneg hp _)) h0
    · rw [hp3, httAux, WVD.wittEqCoeff, hh]
      simp [hbz o (j + 1) (by omega)]
    · rw [hp2]; exact subMemL _ _ hrem (by push_cast at h3 ⊢; linarith)
    · rw [hPowEqZeroLe]; exact subMemL _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by push_cast at h2 ⊢; linarith)
  have hle : (((κ * g : ℕ) : ℤ) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      μ * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast at h2 ⊢; linarith) (pow_nonneg hp _)
  have hIteratedPreimageMembership : (∑ x, iteratedPreimage x).coeff (j + 1) - ∑ x, (iteratedPreimage x).coeff (j + 1) +
      ∑ x, (iteratedPreimage x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) :=
    (add_mem) (monotoneAux_93 hle hcar) (sum_mem fun x _ => hcoefA x)
  rw [sub_add_cancel] at hIteratedPreimageMembership
  rw [show b = a + h from funext hSubsemiringDepEqAdd, hsum]
  exact hIteratedPreimageMembership
omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
/-- 证明 arithmeticAux_85 p f m k i 属于右端集合。 -/ theorem powMembership_6 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (g : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) [CharP (mvPolyWittVector_2 F s m) p] (Ψ : MulSubgroups (mvPolyWittVector_2 F s m))
    (monotoneAux_93 : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K (mvPolyWittVector_2 F s m) r ∈ Ψ.F 0) (κ α β τ : ℕ)
    (h0 : ∀ l, C (algebraMap _ F (X l : MvPolynomial (Fin s) K)) ∈ Ψ.F κ)
    (hM : ∀ k i l, C (algebraMapDet p f k i l) ∈ Ψ.F (τ * (p : ℤ) ^ (k + 1)))
    (hY : ∀ k l, k < m → mvPolyAux_74 m k l ∈ Ψ.F ((α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1)))
    (hα : κ * g + β + τ ≤ α) (hβ : κ * g + τ ≤ β) :
    ∀ k < m, ∀ i, arithmeticAux_85 p f m k i ∈ Ψ.F ((α * (k + 1) - β : ℤ) * (p : ℤ) ^ (k + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  have hIsIntegral : (κ * g + β + τ : ℤ) ≤ α := by exact_mod_cast hα
  have hIsIntegralEqBy : (κ * g + τ : ℤ) ≤ β := by exact_mod_cast hβ
  have hk0Aux : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  rw [unfoldStepEq, mvPolyEval_17]
  have hsplit : ((α * (k + 1) - β : ℤ)) * (p : ℤ) ^ (k + 1) =
      (τ : ℤ) * (p : ℤ) ^ (k + 1) + (α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1) := by ring
  rw [hsplit]
  refine sum_mem fun l _ => Ψ.mul (hM k i l) (sub_mem (hY k l hk) ?_)
  refine evalMemPow_2 p Ψ monotoneAux_93 hc κ α β g (f l) (hf l) _ k ?_ ?_ ?_ _ ?_ ?_ ?_
  · intro l'
    rw [subsemiringDepEqCoeff, ite_eq_left_of_eq_true _ _ (eq_true (Nat.zero_le k))]
    exact h0 l'
  · intro l' n hn1 hnk
    rw [subsemiringDepEqCoeff, ite_eq_left_of_eq_true _ _ (eq_true hnk)]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hDepthEq_2 : n' < m := by omega
    have e : (wittVector_75 (K := K) p m (arithmeticAux_85 (F := F) p f m) l').coeff (n' + 1) =
        arithmeticAux_85 (F := F) p f m n' l' := by
      change (if h : n' < m then arithmeticAux_85 p f m ((⟨n', h⟩ : Fin m) : ℕ) l' else 0) = _
      simp only [hDepthEq_2, dite_true]
    rw [e]
    convert ih n' (by omega) hDepthEq_2 l' using 2
    push_cast
    ring
  · intro l' n hn
    rw [subsemiringDepEqCoeff, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · nlinarith
  · linarith
  · linarith
end ExpSr
section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}
omit [CharP K p] in
/-- 给出 (mvPolyWittVector p K x P).coeff 0 的等价表达式。 -/ theorem coeffEqAeval_3 {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) :
    (mvPolyWittVector p K x P).coeff 0 =
      aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) := by
  change WittVector.constantCoeff (p := p) (eval₂ (WittVector.map (algebraMap K A)) x P) = _
  rw [eval₂_comp_left, aeval_def, eval₂_map]
  congr 1
omit [CharP K p] in
/-- 给出维特向量映射的等价表达式。 -/ theorem wittVectorEqSubfield {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (ψ : A →ₐ[K] B) (x : σ → WittVector p A) (P : MvPolynomial σ (WittVector p K)) :
    WittVector.map (ψ : A →+* B) (mvPolyWittVector p K x P) =
      mvPolyWittVector p K (fun l => WittVector.map (ψ : A →+* B) (x l)) P := by
  change WittVector.map _ (eval₂ _ x P) = eval₂ _ _ P
  rw [eval₂_comp_left]
  congr 1
  refine RingHom.ext fun r => WittVector.ext fun n => ?_
  simp [WittVector.map_coeff]
/-- 化简左端为 z i。 -/ theorem sumEq_205 {L : Type} [Field L] [CharP L p] (n : ℕ) (d : L) (hd : d ≠ 0)
    (A J : Matrix (Fin s) (Fin s) L) (dependsOnAux_17 : A * J = d • 1) (z : Fin s → L) (i : Fin s) :
    ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l' = z i := by
  classical
  have key : ∀ l', ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n = if i = l' then 1 else 0 := by
    intro l'
    have e1 : ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n =
        (∑ l, d⁻¹ * A i l * J l l') ^ p ^ n := by
      rw [sum_pow_char_pow]
      exact Finset.sum_congr rfl fun l _ => (mul_pow _ _ _).symm
    have e2 : ∑ l, d⁻¹ * A i l * J l l' = d⁻¹ * (A * J) i l' := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e1, e2, dependsOnAux_17, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one, inv_mul_cancel₀ hd, one_pow]
    · rw [mul_zero, mul_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  calc ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l'
      = ∑ l', (∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n) * z l' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = z i := by simp [key]
/-- 化简左端为 (x i).coeff (k + 1)。 -/ theorem evalGtCoeff (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
    [IsScalarTower K (MvPolynomial (Fin s) K) F]
    {L : Type} [Field L] [Algebra K L] (hMap_301 : F →+* L) (x : Fin s → WittVector p L)
    (mvPolyAux_1026 : ∀ a : MvPolynomial (Fin s) K, hMap_301 (algebraMap _ F a) = aeval (fun l => (x l).coeff 0) a)
    (hΔ : aeval (fun l => (x l).coeff 0) (valuationLtOne_15 p f).det ≠ 0) (m : ℕ) :
    ∀ k < m, ∀ i, eval₂ hMap_301 (fun v : Fin s × Fin m => (mvPolyWittVector p K x (f v.1)).coeff (v.2 + 1))
      (arithmeticAux_85 (F := F) p f m k i) = (x i).coeff (k + 1) := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  set y : Fin s × Fin m → L := fun v => (mvPolyWittVector p K x (f v.1)).coeff (v.2 + 1) with hy
  set φ : mvPolyWittVector_2 F s m →+* L := eval₂Hom hMap_301 y with hφ
  have hEqAux_44 : ∀ Q, eval₂ hMap_301 y Q = φ Q := fun Q => rfl
  have hPolyEqEval : ∀ r, φ (C r) = hMap_301 r := fun r => eval₂_C _ _ _
  have hMvPolyEqMkQ : ∀ v, φ (X v) = y v := fun v => eval₂_X _ _ _
  have hOneEq_17 : ∀ r : K, hMap_301 (algebraMap K F r) = algebraMap K L r := by
    intro r
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin s) K) F, mvPolyAux_1026,
      MvPolynomial.algebraMap_eq, aeval_C]
  have hmapAux : ∀ w : WittVector p K, WittVector.map φ (coeffEqSupp p K (mvPolyWittVector_2 F s m) w) = coeffEqSupp p K L w := by
    intro w
    refine WittVector.ext fun n => ?_
    rw [coeffEqSupp, coeffEqSupp, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, hPolyEqEval, hOneEq_17]
  set castAddEqEval : MvPolynomial (Fin s) K →+* L := (aeval fun l => (x l).coeff 0).toRingHom with finsuppSingle_54
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  rw [hEqAux_44]
  have hagreeA : ∀ l', depSR.algIndepEqZero k (x l') =
      WittVector.map φ (depSR.algIndepEqZero k (wittVector_75 (K := K) p m (arithmeticAux_85 (F := F) p f m) l')) := by
    intro l'
    refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, subsemiringDepEqCoeff, subsemiringDepEqCoeff]
    split_ifs with hn
    · rcases n with _ | n
      · change (x l').coeff 0 = φ (C (algebraMap _ F (X l' : MvPolynomial (Fin s) K)))
        rw [hPolyEqEval, mvPolyAux_1026, aeval_X]
      · have hnm : n < m := by omega
        change (x l').coeff (n + 1) = φ (if h : n < m then arithmeticAux_85 (F := F) p f m n l' else 0)
        simp only [hnm, ↓reduceDIte]
        rw [← hEqAux_44, ih n (by omega) hnm l']
    · rw [map_zero]
  have hL := primeArith_4 p asSumSumInduction (WittVector p K) L (Fin s) (coeffEqSupp p K L) x
  have hrestA : ∀ l, φ ((eval₂ (coeffEqSupp p K (mvPolyWittVector_2 F s m))
      (fun l' => depSR.algIndepEqZero k (wittVector_75 (K := K) p m (arithmeticAux_85 (F := F) p f m) l')) (f l)).coeff (k + 1)) =
      (eval₂ (coeffEqSupp p K L) (fun l' => depSR.algIndepEqZero k (x l')) (f l)).coeff (k + 1) := by
    intro l
    rw [← WittVector.map_coeff, eval₂_comp_left]
    congr 2
    · exact RingHom.ext hmapAux
    · funext l'
      exact (hagreeA l').symm
  have hJA : ∀ l l', (eval₂ (coeffEqSupp p K L) x (pderiv l' (f l))).coeff 0 = castAddEqEval (valuationLtOne_15 p f l l') :=
    fun l l' => coeffEqAeval_3 p x _
  have uniformPoints_2 : ∀ l, y (l, ⟨k, hk⟩) -
      (eval₂ (coeffEqSupp p K L) (fun l' => depSR.algIndepEqZero k (x l')) (f l)).coeff (k + 1) =
      ∑ l', castAddEqEval (valuationLtOne_15 p f l l') ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    have h := hL (f l) k
    simp only [hJA] at h
    change (eval₂ (coeffEqSupp p K L) x (f l)).coeff (k + 1) - _ = _
    rw [h]
    ring
  have dependsOnAux_17 : ((valuationLtOne_15 p f).adjugate.map castAddEqEval) * ((valuationLtOne_15 p f).map castAddEqEval) = castAddEqEval (valuationLtOne_15 p f).det • 1 := by
    have h := congrArg (RingHom.mapMatrix castAddEqEval) (Matrix.adjugate_mul (valuationLtOne_15 p f))
    rw [map_mul] at h
    refine h.trans ?_
    ext a b
    by_cases hab : a = b <;> simp [hab]
  rw [unfoldStepEq, mvPolyEval_17, map_sum]
  have htermA : ∀ l, φ (C (algebraMapDet p f k i l) * (mvPolyAux_74 m k l -
      (eval₂ (coeffEqSupp p K (mvPolyWittVector_2 F s m))
        (fun l' => depSR.algIndepEqZero k (wittVector_75 (K := K) p m (arithmeticAux_85 (F := F) p f m) l'))
        (f l)).coeff (k + 1))) =
      ((castAddEqEval (valuationLtOne_15 p f).det)⁻¹ * ((valuationLtOne_15 p f).adjugate.map castAddEqEval) i l) ^ p ^ (k + 1) *
        ∑ l', ((valuationLtOne_15 p f).map castAddEqEval) l l' ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    rw [map_mul, map_sub, hrestA, hPolyEqEval, mvPolyAux_74]
    simp only [hk, ↓reduceDIte]
    rw [hMvPolyEqMkQ, uniformPoints_2, algebraMapDet, map_pow, map_mul, map_inv₀, mvPolyAux_1026, mvPolyAux_1026]
    rfl
  simp only [htermA]
  exact sumEq_205 p (k + 1) _ hΔ _ _ dependsOnAux_17 _ i
/-- 用维特向量定义 specCommRingCat。 -/ def specCommRingCat (s : ℕ) : Fin s → WittVector p (MvPolynomial (Fin s × ℕ) K) :=
  fun l => WittVector.mk p fun n => X (l, n)
/-- 证明条件 letI U。 -/ theorem letIAux_6 (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hΔ : (valuationLtOne_15 p f).det ≠ 0) (m : ℕ) (k : ℕ) (hk : k < m) (i : Fin s) :
    letI U := MvPolynomial (Fin s × ℕ) K
    letI F := FractionRing (MvPolynomial (Fin s) K)
    letI L := FractionRing U
    letI ι₀ : MvPolynomial (Fin s) K →+* L :=
      (algebraMap U L).comp (rename fun l : Fin s => (l, 0)).toRingHom
    ∃ hι : Function.Injective ι₀,
      eval₂ (IsFractionRing.lift hι) (fun v : Fin s × Fin m =>
          algebraMap U L ((mvPolyWittVector p K (specCommRingCat p s) (f v.1)).coeff (v.2 + 1)))
        (arithmeticAux_85 (F := F) p f m k i) = algebraMap U L (X (i, k + 1)) := by
  classical
  have hEval4 : Function.Injective (rename fun l : Fin s => ((l, 0) : Fin s × ℕ) :
      MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s × ℕ) K) :=
    rename_injective _ fun a b h => by simpa using congrArg Prod.fst h
  have hι : Function.Injective ((algebraMap (MvPolynomial (Fin s × ℕ) K)
      (FractionRing (MvPolynomial (Fin s × ℕ) K))).comp
      (rename fun l : Fin s => ((l, 0) : Fin s × ℕ)).toRingHom) :=
    (IsFractionRing.injective _ _).comp hEval4
  refine ⟨hι, ?_⟩
  set U := MvPolynomial (Fin s × ℕ) K
  set L := FractionRing U
  let periodPairWeierstrassP_2 : Fin s → WittVector p L := fun l => WittVector.map (algebraMap U L) (specCommRingCat p s l)
  have hx0 : ∀ l, (periodPairWeierstrassP_2 l).coeff 0 = algebraMap U L (X (l, 0)) := fun l => by
    simp [periodPairWeierstrassP_2, specCommRingCat, WittVector.map_coeff]
  have htRank : ∀ a : MvPolynomial (Fin s) K, aeval (fun l => (periodPairWeierstrassP_2 l).coeff 0) a =
      algebraMap U L (rename (fun l : Fin s => ((l, 0) : Fin s × ℕ)) a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r => rw [aeval_C, rename_C, IsScalarTower.algebraMap_apply K U L]; rfl
    | add a b ha hb => simp [ha, hb]
    | mul_X a l ha =>
      simp only [map_mul, aeval_X, rename_X]
      rw [ha, hx0]
  have mvPolyAux_1026 : ∀ a : MvPolynomial (Fin s) K,
      IsFractionRing.lift hι (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)) a) =
      aeval (fun l => (periodPairWeierstrassP_2 l).coeff 0) a := by
    intro a
    rw [IsFractionRing.lift_algebraMap, htRank]
    rfl
  have hValueNeZero_15 : aeval (fun l => (periodPairWeierstrassP_2 l).coeff 0) (valuationLtOne_15 p f).det ≠ 0 := by
    rw [← mvPolyAux_1026]
    exact fun h => hΔ ((injective_iff_map_eq_zero
      (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)))).1
      (IsFractionRing.injective _ _) _ ((map_eq_zero _).1 h))
  have hy : (fun v : Fin s × Fin m =>
      algebraMap U L ((mvPolyWittVector p K (specCommRingCat p s) (f v.1)).coeff (v.2 + 1)))
      = fun v => (mvPolyWittVector p K periodPairWeierstrassP_2 (f v.1)).coeff (v.2 + 1) := by
    funext v
    change _ = (mvPolyWittVector p K (fun l => WittVector.map ((IsScalarTower.toAlgHom K U L : U →ₐ[K] L) :
      U →+* L) (specCommRingCat p s l)) (f v.1)).coeff _
    rw [← wittVectorEqSubfield, WittVector.map_coeff]
    rfl
  rw [hy, evalGtCoeff p f _ periodPairWeierstrassP_2 mvPolyAux_1026 hValueNeZero_15 m k hk i]
  change (WittVector.map (algebraMap U L) (specCommRingCat p s i)).coeff (k + 1) = _
  rw [WittVector.map_coeff]
  rfl
end Universal
end Arithmetic.V.SubIffFam.AdjugateFilterNeTheory
end
end

end

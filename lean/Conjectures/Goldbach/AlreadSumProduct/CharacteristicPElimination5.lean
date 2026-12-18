import Conjectures.Goldbach.AlreadSumProduct.BlowupSubstitution
import Conjectures.Goldbach.AlreadSumProduct.CharacteristicPElimination2
import Conjectures.Goldbach.AlreadSumProduct.CharacteristicPElimination3
import Conjectures.Goldbach.AlreadSumProduct.CharacteristicPElimination4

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

/-! 在正特征下利用权与次数逐步消元。将维特向量的运算写成多项式。控制局部赋值与消失阶。 -/

/- P.M84184 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.Loc
open Polynomial NumberField IsDedekindDomain Arithmetic.submoduleMatrix.Core
/-- 汇集 ρ、inj 等数据。 -/ structure ZSig (L : Type) [Field L] [NumberField L] (ι : Type) where
  ρ : ι → L
  inj : Function.Injective ρ
  adjLeSm : ∀ (γ : L ≃ₐ[ℚ] L) (i : ι), ∃ j, γ (ρ i) = ρ j
  i₀ : ι
section
variable {L : Type} [Field L] [NumberField L]
/-- 限制 w.valuation L y 的上界。 -/ def WithTopCond (w : PrA L) (q : ℕ) (N : ℤ) (y : L) : Prop := w.valuation L y ≤ w.valuation L ((q : L) ^ N)
/-- 规定 w.valuation L (γ y) = w.valuation L y。 -/ def stepCan (w : PrA L) (γ : L ≃ₐ[ℚ] L) : Prop := ∀ y : L, w.valuation L (γ y) = w.valuation L y
/-- 要求存在 γ 使 stepCan w γ。 -/ def ZSig.SuccH {ι : Type} (Φ : ZSig L ι) (w : PrA L) (i : ι) : Prop :=
  ∃ γ : L ≃ₐ[ℚ] L, stepCan w γ ∧ γ (Φ.ρ Φ.i₀) = Φ.ρ i
/-- 规定所列各项赋值条件。 -/ def BddDegA {ι : Type} (ρ : ι → L) (w : PrA L) (q B : ℕ) : Prop :=
  (∀ i, WithTopCond w q (-B) (ρ i)) ∧ ∀ i j, i ≠ j → w.valuation L ((q : L) ^ B) ≤ w.valuation L (ρ i - ρ j)
/-- 规定各坐标及其两两之差的赋值界。 -/ def ZSig.Bd {ι : Type} (Φ : ZSig L ι) (w : PrA L) (q B : ℕ) : Prop := BddDegA Φ.ρ w q B
end
/-- 要求存在 M 使 0 < M。 -/ def matrixAux_38 (a : ℚ[X]) (h : ℝ) : Prop :=
  ∃ M : ℕ, 0 < M ∧ Real.log M ≤ h ∧ ∀ k, ∃ z : ℤ, a.coeff k = z / M ∧ intHt z ≤ h
/-- 规定关于 NumFieldOverCond_4 的条件。 -/ def NumFieldOverCond_4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : PrA L) (q : ℕ) (N : ℤ) (r : ℚ), Over w q → r ≠ 0 →
    (WithTopCond w q N (r : L) ↔ N ≤ padicValRat q r)
/-- 要求存在 a 使 a.degree < Fintype.card ι。 -/ def NumFieldIsGaloisCond_3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ι : Type) [Fintype ι] (Φ : ZSig L ι) (y : ι → L),
    (∀ (γ : L ≃ₐ[ℚ] L) i j, γ (Φ.ρ i) = Φ.ρ j → γ (y i) = y j) →
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ ∀ i, aeval (Φ.ρ i) a = y i
/-- 限制 -(2 * Fintype.card ι * B : ℤ) 的上界。 -/ def NumFieldOverCond_5 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : ZSig L ι) (w : PrA L) (q B : ℕ) (a : ℚ[X]),
    Over w q → Φ.Bd w q B → a.degree < Fintype.card ι → (∀ i, WithTopCond w q 0 (aeval (Φ.ρ i) a)) →
    ∀ k, a.coeff k ≠ 0 → -(2 * Fintype.card ι * B : ℤ) ≤ padicValRat q (a.coeff k)
/-- 规定条件 WithTopCond w q N (aeval (Φ.ρ i) a)。 -/ def NumFieldOverCond_7 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : ZSig L ι) (w : PrA L) (q B : ℕ) (N : ℤ) (a : ℚ[X]),
    Over w q → Φ.Bd w q B → a.degree < Fintype.card ι →
    (∀ k, a.coeff k ≠ 0 → N + Fintype.card ι * B ≤ padicValRat q (a.coeff k)) →
    ∀ i, WithTopCond w q N (aeval (Φ.ρ i) a)
/-- 要求存在满足所列约束的 g。 -/ def MvPolyTotalDegreeCond_8 : Prop :=
  ∀ (G : Type) [AddCommGroup G] (q : ℕ) (H : Finset (AddSubgroup G)), q.Prime → H.card < q →
    (∀ h ∈ H, h ≠ ⊤ ∧ ∀ g : G, q • g ∈ h) → ∃ g : G, ∀ h ∈ H, g ∉ h
/-- 要求存在 y 使 IsIntegral ℤ y。 -/ def NumFieldIsGaloisCond_31 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : PrA L) (q : ℕ) (γ : L ≃ₐ[ℚ] L), Over w q → γ ≠ 1 →
    ∃ y : L, IsIntegral ℤ y ∧ ¬ WithTopCond w q (padicValNat q (Nat.card (L ≃ₐ[ℚ] L)) + 1) (γ y - y)
/-- 要求存在满足所列约束的 g。 -/ def DepLamCond : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (G : Type) [AddCommGroup G] (w : PrA L) (q C r : ℕ) (f : Fin r → G →+ L)
    (g₀ : G) (C₀ : ℕ), Over w q → (∀ j g, WithTopCond w q 0 (f j g)) → (∀ j, ∃ g, ¬ WithTopCond w q C (f j g)) →
    ∃ g, ∀ j, ¬ WithTopCond w q (C₀ + r * C) (f j (g₀ + (q ^ C₀) • g))
open Classical in
/-- 要求存在满足所列约束的 k。 -/ def CharZeroTrdegCond_2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : PrA L) (q C : ℕ) (S H : Subgroup (L ≃ₐ[ℚ] L)) (θ : L),
    Over w q → S ≤ H → (∀ g : L ≃ₐ[ℚ] L, w.valuation L (g θ) ≤ 1) → (∀ g ∉ S, ¬ WithTopCond w q C (g θ - θ)) →
    ∀ γ ∉ H, ∃ k, ¬ WithTopCond w q (Nat.card H * C)
      (γ ((∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k) -
        (∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k)
open Classical in
/-- 要求存在满足所列约束的 k。 -/ def NumFieldSubgroupCond : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : PrA L) (S H : Subgroup (L ≃ₐ[ℚ] L)) (θ : L),
    S ≤ H → (∀ g : L ≃ₐ[ℚ] L, w.valuation L (g θ) ≤ 1) → (∀ g ∉ S, w.valuation L (g θ - θ) = 1) →
    ∀ γ ∉ H, ∃ k, w.valuation L
      (γ ((∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k) -
        (∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k) = 1
/-- 要求存在 a 使 a.degree < Fintype.card ι。 -/ def NumFieldIsGaloisCond_19 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ι : Type) [Fintype ι] (Φ : ZSig L ι) (w : PrA L) (q C : ℕ),
    Over w q → (C = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨
      C = 0 ∧ Nat.card (L ≃ₐ[ℚ] L) < q ∧ ∀ h, ValCond_2 w h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀) →
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, WithTopCond w q 0 (aeval (Φ.ρ i) a)) ∧
      ∀ i ≠ Φ.i₀, w.valuation L ((q : L) ^ C) ≤ w.valuation L (aeval (Φ.ρ i) a - aeval (Φ.ρ Φ.i₀) a)
/-- 要求存在 a 使 a.degree < Fintype.card ι。 -/ def NumFieldIsGaloisCond_24 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ι : Type) [Fintype ι] (Φ : ZSig L ι) (w : PrA L) (q N : ℕ),
    Over w q → ∃ a : ℚ[X], a.degree < Fintype.card ι ∧
      ∀ i, (Φ.SuccH w i → WithTopCond w q N (aeval (Φ.ρ i) a - 1)) ∧ (¬ Φ.SuccH w i → WithTopCond w q N (aeval (Φ.ρ i) a))
/-- 要求存在 b 使 b.degree < Fintype.card ι。 -/ def NumFieldOverCond : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : ZSig L ι) (S : Finset ℕ) (w : ℕ → PrA L)
    (B N : ℕ → ℕ) (a : ℕ → ℚ[X]),
    (∀ q ∈ S, Over (w q) q ∧ Φ.Bd (w q) q (B q) ∧ (a q).degree < Fintype.card ι ∧
      ∀ i, WithTopCond (w q) q 0 (aeval (Φ.ρ i) (a q))) →
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      matrixAux_38 b (∑ q ∈ S, (N q + 4 * Fintype.card ι * B q) * Real.log q + 2 * Fintype.card ι + 2) ∧
      (∀ q ∈ S, ∀ i, WithTopCond (w q) q (N q) (aeval (Φ.ρ i) (b - a q))) ∧ (∀ i, aeval (Φ.ρ i) b ≠ 0) ∧
      Function.Injective fun i => aeval (Φ.ρ i) b
/-- 要求存在 b 使 b.degree < Fintype.card ι。 -/ def NumFieldStarRingEndCond : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : ZSig L ι) (τ : L →+* ℂ) (B N : ℝ) (y : ι → ℂ),
    0 ≤ B → 0 ≤ N →
    (∀ i, ∃ j, τ (Φ.ρ j) = starRingEnd ℂ (τ (Φ.ρ i)) ∧ y j = starRingEnd ℂ (y i)) →
    (∀ i, ‖τ (Φ.ρ i)‖ ≤ Real.exp B ∧ ‖y i‖ ≤ 2 * Fintype.card ι) →
    (∀ i j, i ≠ j → Real.exp (-B) ≤ ‖τ (Φ.ρ i - Φ.ρ j)‖) →
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧ matrixAux_38 b (N + 6 * Fintype.card ι * (B + 2)) ∧
      ∀ i, ‖τ (aeval (Φ.ρ i) b) - y i‖ ≤ Real.exp (-N)
end Arithmetic.submoduleMatrix.Loc
end
end

/- P.M47698 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation.HomMonomMapFinsuppProdTheory
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
section degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
/-- 证明 a = 0。 -/ theorem aEqZero_6 {σ R : Type} [CommSemiring R] {r : R} {a : σ →₀ ℕ}
    (h : a ∈ (C r : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at h
  split_ifs at h with h'
  · exact h'.symm
  · exact absurd rfl h
/-- 证明 idlEqP p ω (0 : ProjH dep) = 0。 -/ theorem depEqZero_4 (ω : ι → ℝ) : idlEqP p ω (0 : ProjH dep) = 0 := by
  rw [idlEqP, map_zero]
/-- 给出 idlEqP p ω (a + b) 的等价表达式。 -/ theorem addEq_99 (ω : ι → ℝ) (a b : ProjH dep) : idlEqP p ω (a + b) = idlEqP p ω a + idlEqP p ω b := by
  rw [idlEqP, idlEqP, idlEqP, map_add]
/-- 证明 idlEqP p 1 (Finsupp.single v 1) = natBd p v。 -/ theorem finsuppEqDep (v : inrE dep) : idlEqP p 1 (Finsupp.single v 1) = natBd p v := by
  rw [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp
variable [Fact p.Prime]
/-- 证明 (C r : psIdl K dep) ∈ smDep p dep K ω γ。 -/ theorem depMembership_5 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : 0 ≤ γ) : (C r : psIdl K dep) ∈ smDep p dep K ω γ :=
  depIffSupp.2 fun a ha => by rw [aEqZero_6 ha, depEqZero_4]; exact hγ
/-- 证明左端属于 smDep3 p dep K ω γ。 -/ theorem depMemSubmodDep_15 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : γ ≤ 0) : (C r : psIdl K dep) ∈ smDep3 p dep K ω γ :=
  depIffSupp3.2 fun a ha => by rw [aEqZero_6 ha, depEqZero_4]; exact hγ
/-- 证明 (1 : psIdl K dep) ∈ smDep p dep K ω γ。 -/ theorem depMembership_2 {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : psIdl K dep) ∈ smDep p dep K ω γ := by
  rw [← C_1]; exact depMembership_5 1 hγ
/-- 证明 (1 : psIdl K dep) ∈ smDep3 p dep K ω γ。 -/ theorem depMemSubmodDep_6 {ω : ι → ℝ} {γ : ℝ} (hγ : γ ≤ 0) : (1 : psIdl K dep) ∈ smDep3 p dep K ω γ := by
  rw [← C_1]; exact depMemSubmodDep_15 1 hγ
/-- 证明 (X v : psIdl K dep) ∈ smDep p dep K 1 γ。 -/ theorem depMembership_6 [Nontrivial K] {γ : ℝ} (v : inrE dep) (h : natBd p v ≤ γ) : (X v : psIdl K dep) ∈ smDep p dep K 1 γ :=
  depIffSupp.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, finsuppEqDep]; exact h
/-- 证明 (X v : psIdl K dep) ∈ smDep3 p dep K 1 γ。 -/ theorem depMemSubmodDep_14 [Nontrivial K] {γ : ℝ} (v : inrE dep) (h : γ ≤ natBd p v) : (X v : psIdl K dep) ∈ smDep3 p dep K 1 γ :=
  depIffSupp3.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, finsuppEqDep]; exact h
/-- 估计 smDep p dep K ω γ 的上界。 -/ theorem depBound {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : smDep p dep K ω γ ≤ smDep p dep K ω γ' :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 估计 smDep3 p dep K ω γ 的上界。 -/ theorem submodDepBound_3 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ' ≤ γ) : smDep3 p dep K ω γ ≤ smDep3 p dep K ω γ' :=
  fun _ hQ => depIffSupp3.2 fun a ha => h.trans (depIffSupp3.1 hQ a ha)
end degrees
section natCastNonneg_2
variable {S σ : Type} [CommRing S]
/-- 归纳得 x ^ e ∈ Φ.F (e * γ)。 -/ theorem powMemMul_7 (Φ : WVD.MulSubgroups S) {γ : ℤ} {x : S} (hx : x ∈ Φ.F γ) (e : ℕ) : x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    convert Φ.mul ih hx using 2
    push_cast; ring
/-- 归纳得左端属于 Φ.F (∑ v ∈ s, (e v : ℤ) * γ v)。 -/ theorem prodMemSum_2 (Φ : WVD.MulSubgroups S) (s : Finset σ) (x : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ s, x v ∈ Φ.F (γ v)) : ∏ v ∈ s, x v ^ e v ∈ Φ.F (∑ v ∈ s, (e v : ℤ) * γ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert v s hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact Φ.mul (powMemMul_7 Φ (h v (Finset.mem_insert_self _ _)) _)
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
variable {p : ℕ} [Fact p.Prime]
/-- 归纳得维特分量所需的滤过条件。 -/ theorem finsuppGtPow {Φ : WVD.MulSubgroups S} {m : ℕ} (s : Finset σ) (z : σ → WittVector p S) (e : σ → ℕ) {γ : ℤ}
    (h : ∀ v ∈ s, WVD.AnalyticAtH Φ γ m (z v)) :
    WVD.AnalyticAtH Φ (((∑ v ∈ s, e v : ℕ) : ℤ) * γ) m (∏ v ∈ s, z v ^ e v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (WVD.AnalyticAtH.ackMem : WVD.AnalyticAtH Φ 0 m (1 : WittVector p S))
  | insert v s hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact (((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).ofeqA (by push_cast; ring)
end natCastNonneg_2
section mvPolyAux_64
variable (p : ℕ) {ι : Type} {dep : ι → ℕ} {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
/-- 用系数定义 addSubgroupDep。 -/ def addSubgroupDep (M : ℝ → Submodule K A) : AddSubgroup (psIdl A dep) :=
  { carrier := {P | ∀ J, P.coeff J ∈ M (idlEqP p 1 J)}
  , add_mem' {a b} ha hb J := by simpa using add_mem (ha J) (hb J)
    zero_mem' J := by simp
    neg_mem' {a} ha J := by simpa using neg_mem (ha J) }
variable {p}
/-- 证明两组条件等价。 -/ theorem coeffIff_14 {M : ℝ → Submodule K A} {P : psIdl A dep} :
    P ∈ addSubgroupDep p M ↔ ∀ J, P.coeff J ∈ M (idlEqP p 1 J) := Iff.rfl
variable (p dep)
/-- 用系数定义 mvPolyAux_29。 -/ def mvPolyAux_29 (M : ℤ → ℝ → Submodule K A) (one : (1 : A) ∈ M 0 0)
    (mul : ∀ γ δ s t, M γ s * M δ t ≤ M (γ + δ) (s + t)) : WVD.MulSubgroups (psIdl A dep) where
  F γ := addSubgroupDep p (M γ)
  one := coeffIff_14.2 fun J => by
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, depEqZero_4]; exact one
    · exact zero_mem _
  mul {γ δ a b} ha hb := coeffIff_14.2 fun J => by
    classical
    rw [coeff_mul]
    refine sum_mem fun x hx => ?_
    have hJA : idlEqP p 1 x.1 + idlEqP p 1 x.2 = idlEqP p 1 J := by
      rw [← addEq_99, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    have := mul γ δ _ _ (Submodule.mul_mem_mul (coeffIff_14.1 ha x.1) (coeffIff_14.1 hb x.2))
    rwa [hJA] at this
end mvPolyAux_64
section outPr
variable {p : ℕ} {K : Type} [Field K] {n : ℕ} {ι κ : Type}
variable (p n) in
/-- 取值为 (p : ℝ) / (p : ℝ) ^ n。 -/ def arithmeticSubmodMatrix_31 : ℝ := (p : ℝ) / (p : ℝ) ^ n
/-- 证明 arithmeticSubmodMatrix_31 p n 非负。 -/ theorem valueNonneg_115 : 0 ≤ arithmeticSubmodMatrix_31 p n := by
  unfold arithmeticSubmodMatrix_31; positivity
/-- 给出 natBd p v 的等价表达式。 -/ theorem inrEq_5 (v : inrE fun _ : ι => n) : natBd p v = (p : ℝ) ^ v.1.2 * arithmeticSubmodMatrix_31 p n := by
  simp only [natBd, arithmeticSubmodMatrix_31]; ring
variable (p K n ι) in
/-- 区分条件成立与否，分段定义 submodAux_293。 -/ def submodAux_293 (γ : ℤ) (s : ℝ) : Submodule K (MatCoeffCarrier K n ι) := if (γ : ℝ) * arithmeticSubmodMatrix_31 p n ≤ s then ⊤ else ⊥
/-- 证明 x ∈ submodAux_293 p K n ι γ s。 -/ theorem xMemSubmod_3 {γ : ℤ} {s : ℝ} {x : MatCoeffCarrier K n ι} (h : (γ : ℝ) * arithmeticSubmodMatrix_31 p n ≤ s) :
    x ∈ submodAux_293 p K n ι γ s := by
  simp [submodAux_293, h]
/-- 证明 x = 0。 -/ theorem xEqZero_21 {γ : ℤ} {s : ℝ} {x : MatCoeffCarrier K n ι} (hx : x ∈ submodAux_293 p K n ι γ s)
    (h : ¬ (γ : ℝ) * arithmeticSubmodMatrix_31 p n ≤ s) : x = 0 := by
  simpa [submodAux_293, h] using hx
variable (p K n ι) in
/-- 用矩阵定义 mvPolySubmod_2。 -/ def mvPolySubmod_2 : WVD.MulSubgroups (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) :=
  mvPolyAux_29 p _ (submodAux_293 p K n ι) (xMemSubmod_3 (by simp)) fun γ δ s t => by
    by_cases h1 : (γ : ℝ) * arithmeticSubmodMatrix_31 p n ≤ s
    · by_cases h2 : (δ : ℝ) * arithmeticSubmodMatrix_31 p n ≤ t
      · have h3 : ((γ : ℝ) + δ) * arithmeticSubmodMatrix_31 p n ≤ s + t := by linarith
        simp [submodAux_293, h1, h2, h3]
      · simp [submodAux_293, h2]
    · simp [submodAux_293, h1]
/-- 证明两组条件等价。 -/ theorem coeffIff_7 {γ : ℤ} {P : psIdl (MatCoeffCarrier K n ι) fun _ : ι => n} :
    P ∈ (mvPolySubmod_2 p K n ι).F γ ↔ ∀ J, P.coeff J ∈ submodAux_293 p K n ι γ (idlEqP p 1 J) := Iff.rfl
variable [Fact p.Prime]
variable (p K n ι) in
/-- 用子模定义 mvPolySubmodDep。 -/ def mvPolySubmodDep : WVD.MulSubgroups (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) :=
  mvPolyAux_29 p _ (fun γ s => smDep p (fun _ : ι => n) K 1 (γ * arithmeticSubmodMatrix_31 p n - s)) (depMembership_2 (by simp)) fun γ δ s t =>
    Submodule.mul_le.2 fun x hx y hy => by
      have e : ((γ + δ : ℤ) : ℝ) * arithmeticSubmodMatrix_31 p n - (s + t) = (γ * arithmeticSubmodMatrix_31 p n - s) + (δ * arithmeticSubmodMatrix_31 p n - t) := by
        push_cast; ring
      show x * y ∈ smDep p (fun _ : ι => n) K 1 (((γ + δ : ℤ) : ℝ) * arithmeticSubmodMatrix_31 p n - (s + t))
      rw [e]; exact mulDep hx hy
/-- 证明两组条件等价。 -/ theorem coeffIff_8 {γ : ℤ} {P : psIdl (MatCoeffCarrier K n ι) fun _ : ι => n} :
    P ∈ (mvPolySubmodDep p K n ι).F γ ↔ ∀ J, P.coeff J ∈ smDep p (fun _ : ι => n) K 1 (γ * arithmeticSubmodMatrix_31 p n - idlEqP p 1 J) := Iff.rfl
/-- 证明单调性。 -/ theorem monotoneAux_25 : Monotone (mvPolySubmodDep p K n ι).F := fun γ δ h _ hP => coeffIff_8.2 fun J => by
  have h' : (γ : ℝ) ≤ δ := by exact_mod_cast h
  refine depBound ?_ (coeffIff_8.1 hP J)
  nlinarith [valueNonneg_115 (p := p) (n := n)]
variable (K) in
/-- 用下确界定义 submodAux_285。 -/ def submodAux_285 (r : Pt p κ (MatCoeffCarrier K n ι)) (lo hi e : ℝ) : Submodule K (MatCoeffCarrier K n ι) :=
  (smDep3 p (fun _ : κ => n) K 1 lo ⊓ smDep p (fun _ : κ => n) K 1 hi).map (ev K (fun _ : κ => n) r).toLinearMap *
    smDep p (fun _ : ι => n) K 1 e
variable {r : Pt p κ (MatCoeffCarrier K n ι)}
/-- 以 submodAux_285 K r lo hi e 作为左端的上界。 -/ theorem submodBound_35 {lo₁ hi₁ e₁ lo₂ hi₂ e₂ lo hi e : ℝ} (hl : lo₁ + lo₂ = lo) (hh : hi₁ + hi₂ = hi)
    (he : e₁ + e₂ = e) : submodAux_285 K r lo₁ hi₁ e₁ * submodAux_285 K r lo₂ hi₂ e₂ ≤ submodAux_285 K r lo hi e := by
  subst hl hh he
  unfold submodAux_285
  rw [mul_mul_mul_comm]
  have h1 : (smDep3 p (fun _ : κ => n) K 1 lo₁ ⊓ smDep p (fun _ : κ => n) K 1 hi₁).map (ev K (fun _ : κ => n) r).toLinearMap *
      (smDep3 p (fun _ : κ => n) K 1 lo₂ ⊓ smDep p (fun _ : κ => n) K 1 hi₂).map (ev K (fun _ : κ => n) r).toLinearMap ≤
      (smDep3 p (fun _ : κ => n) K 1 (lo₁ + lo₂) ⊓ smDep p (fun _ : κ => n) K 1 (hi₁ + hi₂)).map
        (ev K (fun _ : κ => n) r).toLinearMap := by
    refine Submodule.mul_le.2 fun a ha b hb => ?_
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 ha
    obtain ⟨Q', hQ', rfl⟩ := Submodule.mem_map.1 hb
    refine Submodule.mem_map.2 ⟨Q * Q', Submodule.mem_inf.2 ⟨mulDep4 (Submodule.mem_inf.1 hQ).1
      (Submodule.mem_inf.1 hQ').1, mulDep (Submodule.mem_inf.1 hQ).2 (Submodule.mem_inf.1 hQ').2⟩, ?_⟩
    simp
  have h2 : smDep p (fun _ : ι => n) K 1 e₁ * smDep p (fun _ : ι => n) K 1 e₂ ≤ smDep p (fun _ : ι => n) K 1 (e₁ + e₂) :=
    Submodule.mul_le.2 fun a ha b hb => mulDep ha hb
  exact Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul (h1 hx) (h2 hy)
/-- 估计 submodAux_285 K r lo hi e 的上界。 -/ theorem submodBound_29 {lo hi e lo' hi' e' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') (he : e ≤ e') :
    submodAux_285 K r lo hi e ≤ submodAux_285 K r lo' hi' e' :=
  Submodule.mul_le.2 fun _ hx _ hy => Submodule.mul_mem_mul
    (Submodule.map_mono (inf_le_inf (submodDepBound_3 hl) (depBound hh)) hx) (depBound he hy)
/-- 证明 x * y ∈ submodAux_285 K r lo hi (e + e')。 -/ theorem mulMemSubmod_5 {lo hi e e' : ℝ} {x y : MatCoeffCarrier K n ι} (hx : x ∈ submodAux_285 K r lo hi e)
    (hy : y ∈ smDep p (fun _ : ι => n) K 1 e') : x * y ∈ submodAux_285 K r lo hi (e + e') := by
  have h := Submodule.mul_mem_mul hx hy
  unfold submodAux_285 at h ⊢
  rw [mul_assoc] at h
  exact (Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu
    ((Submodule.mul_le.2 fun a ha b hb => mulDep ha hb :
      smDep p (fun _ : ι => n) K 1 e * smDep p (fun _ : ι => n) K 1 e' ≤ smDep p (fun _ : ι => n) K 1 (e + e')) hw)) h
/-- 证明 x ∈ submodAux_285 K r lo hi e。 -/ theorem xMemSubmod_7 {lo hi e : ℝ} {x : MatCoeffCarrier K n ι} (hl : lo ≤ 0) (hh : 0 ≤ hi)
    (hx : x ∈ smDep p (fun _ : ι => n) K 1 e) : x ∈ submodAux_285 K r lo hi e := by
  have h1 : (1 : MatCoeffCarrier K n ι) ∈ (smDep3 p (fun _ : κ => n) K 1 lo ⊓ smDep p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨1, Submodule.mem_inf.2 ⟨depMemSubmodDep_6 hl, depMembership_2 hh⟩, by simp⟩
  have h := Submodule.mul_mem_mul h1 hx
  rw [one_mul] at h
  exact h
variable (K r) in
/-- 用矩阵定义 mvPolySubmod_5。 -/ def mvPolySubmod_5 (c : ℝ) : WVD.MulSubgroups (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) :=
  mvPolyAux_29 p _ (fun γ s => submodAux_285 K r (γ * arithmeticSubmodMatrix_31 p n - s) (γ * arithmeticSubmodMatrix_31 p n) (c * (γ * arithmeticSubmodMatrix_31 p n) - s))
    (xMemSubmod_7 (by simp) (by simp) (depMembership_2 (by simp))) fun γ δ s t =>
      submodBound_35 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
/-- 证明两组条件等价。 -/ theorem coeffIff_9 {c : ℝ} {γ : ℤ} {P : psIdl (MatCoeffCarrier K n ι) fun _ : ι => n} :
    P ∈ (mvPolySubmod_5 K r c).F γ ↔ ∀ J, P.coeff J ∈
      submodAux_285 K r (γ * arithmeticSubmodMatrix_31 p n - idlEqP p 1 J) (γ * arithmeticSubmodMatrix_31 p n) (c * (γ * arithmeticSubmodMatrix_31 p n) - idlEqP p 1 J) := Iff.rfl
/-- 证明 P ∈ (mvPolySubmod_5 K r c).F γ。 -/ theorem pMembership_5 {c : ℝ} {γ δ : ℤ} {P : psIdl (MatCoeffCarrier K n ι) fun _ : ι => n} (hI : P ∈ (mvPolySubmod_2 p K n ι).F γ)
    (hT : P ∈ (mvPolySubmodDep p K n ι).F δ) (hδ : (δ : ℝ) = c * γ) (hγ : 0 ≤ γ) : P ∈ (mvPolySubmod_5 K r c).F γ :=
  coeffIff_9.2 fun J => by
    by_cases h : (γ : ℝ) * arithmeticSubmodMatrix_31 p n ≤ idlEqP p 1 J
    · refine xMemSubmod_7 (by linarith) (mul_nonneg (by exact_mod_cast hγ) valueNonneg_115) ?_
      have := coeffIff_8.1 hT J
      rwa [hδ, mul_assoc] at this
    · rw [xEqZero_21 (coeffIff_7.1 hI J) h]; exact zero_mem _
end outPr
section surjectiveEqCoeff
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}
/-- 给出维特向量映射的等价表达式。 -/ theorem wittVectorEqSubfield {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (φ : S →+* S')
    (hφ : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a) (x : α → WittVector p S)
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.map φ (mvPolyWittVector p K x P) = mvPolyWittVector p K (fun a => WittVector.map φ (x a)) P := by
  have e : (WittVector.map φ).comp (mvPolyWittVector p K x) = mvPolyWittVector p K (fun a => WittVector.map φ (x a)) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) fun i => ?_
    · ext j
      simp [mvPolyWittVector, WittVector.map_coeff, hφ]
    · simp [mvPolyWittVector]
  exact RingHom.congr_fun e P
/-- 给出 (mvPolyWittVector p K x P).coeff j 的等价表达式。 -/ theorem coeffEq_97 {α S : Type} [CommRing S] [Algebra K S] {x x' : α → WittVector p S} {N : ℕ}
    (h : ∀ a, WittVector.truncate N (x a) = WittVector.truncate N (x' a)) (P : MvPolynomial α (WittVector p K))
    {j : ℕ} (hj : j < N) : (mvPolyWittVector p K x P).coeff j = (mvPolyWittVector p K x' P).coeff j := by
  have e : (WittVector.truncate N).comp (mvPolyWittVector p K x) = (WittVector.truncate N).comp (mvPolyWittVector p K x') :=
    MvPolynomial.ringHom_ext (fun w => by simp [mvPolyWittVector]) fun i => by simpa [mvPolyWittVector] using h i
  exact DepVec.wittIffCoeff.1 (RingHom.congr_fun e P) j hj
variable (p K n ι) in
/-- 用多项式取值定义 aevalEq_180。 -/ def aevalEq_180 : Pt p ι (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) :=
  Pt.map (C : MatCoeffCarrier K n ι →+* psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) (aevalId p (fun _ : ι => n) K)
variable (p K n ι) in
/-- 用多项式取值定义 mvPolyElimInr_5。 -/ def mvPolyElimInr_5 : Pt p ι (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) := aevalEq_180 p K n ι + aevalId p (fun _ : ι => n) (MatCoeffCarrier K n ι)
/-- 给出 isRelBind 的计算公式。 -/ theorem aevalEqEqCoeff_4 (P : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < n) :
    isRelBind p (fun _ : ι => n) K ((mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) P).coeff j) =
      (mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) P).coeff j := by
  have h1 : isRelBind p (fun _ : ι => n) K ((mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) P).coeff j) =
      (WittVector.map (ev K (fun _ : ι => n) (mvPolyElimInr_5 p K n ι) : MatCoeffCarrier K n ι →+* psIdl (MatCoeffCarrier K n ι) fun _ : ι => n)
        (mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) P)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1, wittVectorEqSubfield _ (fun a => by simp)]
  exact coeffEq_97 (fun l => wittVecE2 (mvPolyElimInr_5 p K n ι) l) P hj
/-- 给出 mvPolyWittVector 的计算公式。 -/ theorem aevalEqEqWittVector_2 (P : MvPolynomial ι (WittVector p K)) :
    mvPolyWittVector p K (aevalEq_180 p K n ι) P =
      WittVector.map (C : MatCoeffCarrier K n ι →+* psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) (mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) P) :=
  (wittVectorEqSubfield _ (fun a => (MvPolynomial.algebraMap_apply a).symm) _ P).symm
/-- 证明维特分量所需的滤过条件。 -/ theorem coeffIffDegreeNonneg {m : ℕ} (a : WittVector p (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n)) :
    WVD.AnalyticAtH (mvPolySubmod_2 p K n ι) 0 m a := fun j _ => coeffIff_7.2 fun J => xMemSubmod_3 (by
  have := degNonneg (p := p) (ω := 1) (fun _ => zero_le_one) J
  simpa using this)
omit [Fact p.Prime] in
/-- 证明维特分量所需的滤过条件。 -/ theorem aevalEqGt_4 {m : ℕ} (hm : m < n) (l : ι) :
    WVD.AnalyticAtH (mvPolySubmod_2 p K n ι) 1 m (aevalId p (fun _ : ι => n) (MatCoeffCarrier K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine coeffIff_7.2 fun J => ?_
  classical
  rw [DepVec.aevalIdL (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · refine xMemSubmod_3 ?_
    rw [← h, finsuppEqDep, inrEq_5]
    simp [DepVec.elimInrDep4]
  · exact zero_mem _
/-- 证明左端属于 (mvPolySubmodDep p K n ι).F 0。 -/ theorem algebraMapMembership_17 (a : K) :
    algebraMap K (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) a ∈ (mvPolySubmodDep p K n ι).F 0 := coeffIff_8.2 fun J => by
  classical
  rw [MvPolynomial.algebraMap_apply, coeff_C]
  split_ifs with h
  · rw [← h, depEqZero_4, MvPolynomial.algebraMap_eq]; exact depMembership_5 a (by simp)
  · exact zero_mem _
/-- 证明维特分量所需的滤过条件。 -/ theorem aevalEq_247 {m : ℕ} (hm : m < n) (l : ι) : WVD.AnalyticAtH (mvPolySubmodDep p K n ι) 1 m (aevalEq_180 p K n ι l) :=
  fun j hj => by
    have hjn : j < n := lt_of_le_of_lt hj hm
    refine coeffIff_8.2 fun J => ?_
    classical
    simp only [aevalEq_180, Pt.map, WittVector.map_coeff, DepVec.aevalIdL (dep := fun _ : ι => n) hjn]
    rw [coeff_C]
    split_ifs with h
    · rw [← h, depEqZero_4, sub_zero]
      refine depMembership_6 _ (le_of_eq ?_)
      rw [inrEq_5]; simp [DepVec.elimInrDep4]
    · exact zero_mem _
/-- 证明维特分量所需的滤过条件。 -/ theorem aevalEqGt_3 {m : ℕ} (hm : m < n) (l : ι) :
    WVD.AnalyticAtH (mvPolySubmodDep p K n ι) 1 m (aevalId p (fun _ : ι => n) (MatCoeffCarrier K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine coeffIff_8.2 fun J => ?_
  classical
  rw [DepVec.aevalIdL (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · rw [← h, finsuppEqDep, inrEq_5]
    exact depMembership_2 (by simp [DepVec.elimInrDep4])
  · exact zero_mem _
/-- 证明维特分量所需的滤过条件。 -/ theorem aevalEq_427 {m : ℕ} (hm : m < n) (l : ι) : WVD.AnalyticAtH (mvPolySubmodDep p K n ι) 1 m (mvPolyElimInr_5 p K n ι l) :=
  (aevalEq_247 hm l).add (aevalEqGt_3 hm l)
/-- 证明维特分量所需的滤过条件。 -/ theorem asSumMapSum {m : ℕ} {z : ι → WittVector p (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n)}
    (hz : ∀ l, WVD.AnalyticAtH (mvPolySubmodDep p K n ι) 1 m (z l)) (c : ℕ) (P : MvPolynomial ι (WittVector p K))
    (hP : P.totalDegree ≤ c) : WVD.AnalyticAtH (mvPolySubmodDep p K n ι) c m (mvPolyWittVector p K z P) := by
  classical
  rw [P.as_sum, map_sum]
  refine WVD.AnalyticAtH.mprA fun a ha => ?_
  rw [mvPolyWittVector, eval₂Hom_monomial]
  have h1 : WVD.AnalyticAtH (mvPolySubmodDep p K n ι) 0 m (WittVector.map (algebraMap K _) (P.coeff a)) :=
    WVD.AnalyticAtH.coeffEqSupp (fun w => algebraMapMembership_17 w) (P.coeff a)
  have h2 := finsuppGtPow (m := m) a.support z (fun l => a l) (γ := 1) fun l _ => hz l
  refine (h1.mul h2).mono monotoneAux_25 ?_
  have h3 : (∑ l ∈ a.support, a l) ≤ c := (le_totalDegree ha).trans hP
  have h4 : ((∑ l ∈ a.support, a l : ℕ) : ℤ) ≤ c := by exact_mod_cast h3
  linarith
/-- 归纳得维特分量所需的滤过条件。 -/ theorem aevalEq_220 {m : ℕ} (hm : m < n) (P : MvPolynomial ι (WittVector p K)) :
    WVD.AnalyticAtH (mvPolySubmod_2 p K n ι) 1 m (mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) P - mvPolyWittVector p K (aevalEq_180 p K n ι) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [mvPolyWittVector, eval₂Hom_C, sub_self]; exact WVD.AnalyticAtH.aevalIff
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact hP.add hQ
  | mul_X P l hP =>
    have e : mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) (P * X l) - mvPolyWittVector p K (aevalEq_180 p K n ι) (P * X l) =
        mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) P * aevalId p (fun _ : ι => n) (MatCoeffCarrier K n ι) l +
          (mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) P - mvPolyWittVector p K (aevalEq_180 p K n ι) P) * aevalEq_180 p K n ι l := by
      simp only [map_mul, mvPolyWittVector, eval₂Hom_X', mvPolyElimInr_5, Pi.add_apply]
      ring
    rw [e]
    exact (((coeffIffDegreeNonneg _).mul (aevalEqGt_4 hm l)).ofeqA (zero_add 1)).add
      ((hP.mul (coeffIffDegreeNonneg _)).ofeqA (add_zero 1))
/-- 证明 (r i).coeff j ∈ submodAux_285 K r lo hi e。 -/ theorem coeffMemSubmod_2 {r : Pt p κ (MatCoeffCarrier K n ι)} (i : κ) {j : ℕ} (hj : j < n) {lo hi e : ℝ}
    (hl : lo ≤ (p : ℝ) ^ j * arithmeticSubmodMatrix_31 p n) (hh : (p : ℝ) ^ j * arithmeticSubmodMatrix_31 p n ≤ hi) (he : 0 ≤ e) :
    (r i).coeff j ∈ submodAux_285 K r lo hi e := by
  have h1 : (r i).coeff j ∈ (smDep3 p (fun _ : κ => n) K 1 lo ⊓ smDep p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨X (DepVec.elimInrDep4 i j hj), Submodule.mem_inf.2
      ⟨depMemSubmodDep_14 _ (by rw [inrEq_5]; exact hl), depMembership_6 _ (by rw [inrEq_5]; exact hh)⟩, by
        exact depEqCoeff r _⟩
  have h := Submodule.mul_mem_mul h1 (depMembership_2 (p := p) (dep := fun _ : ι => n) (K := K) (ω := 1) he)
  rw [mul_one] at h
  exact h
/-- 证明给定的归属条件。 -/ theorem coeffMemPow_4 {r : Pt p κ (MatCoeffCarrier K n ι)} {c : ℝ} (hc : 0 ≤ c) (i : κ) {j : ℕ} (hj : j < n) :
    (C ((r i).coeff j) : psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) ∈ (mvPolySubmod_5 K r c).F (1 * (p : ℤ) ^ j) :=
  coeffIff_9.2 fun J => by
    classical
    rw [coeff_C]
    split_ifs with h
    · rw [← h, depEqZero_4, sub_zero, sub_zero]
      exact coeffMemSubmod_2 i hj (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
        (mul_nonneg hc (mul_nonneg (by positivity) valueNonneg_115))
    · exact zero_mem _
/-- 证明给定的归属条件。 -/ theorem aevalEqMembership_10 (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ) (hF : ∀ i, (F i).totalDegree ≤ c)
    (i : κ) {j : ℕ} (hj : j < n) :
    isRelBind p (fun _ : ι => n) K ((mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i)).coeff j) ∈
      (mvPolySubmod_5 K (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i)) c).F ((p : ℤ) ^ j) := by
  have hm : n - 1 < n := by omega
  have hjm : j ≤ n - 1 := by omega
  rw [aevalEqEqCoeff_4 _ hj]
  have hT : WVD.AnalyticAtH (mvPolySubmodDep p K n ι) c (n - 1)
      (mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) (F i) - mvPolyWittVector p K (aevalEq_180 p K n ι) (F i)) := by
    rw [sub_eq_add_neg]
    exact (asSumMapSum (aevalEq_427 hm) c _ (hF i)).add
      (asSumMapSum (aevalEq_247 hm) c _ (hF i)).exAlgClos
  have hG : WVD.AnalyticAtH (mvPolySubmod_5 K (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) (F i) - mvPolyWittVector p K (aevalEq_180 p K n ι) (F i)) := fun j' hj' =>
    pMembership_5 (aevalEq_220 hm (F i) j' hj') (hT j' hj') (by push_cast; ring) (by positivity)
  have hY : WVD.AnalyticAtH (mvPolySubmod_5 K (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (mvPolyWittVector p K (aevalEq_180 p K n ι) (F i)) := fun j' hj' => by
    rw [aevalEqEqWittVector_2, WittVector.map_coeff]
    exact coeffMemPow_4 (r := fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i)) (Nat.cast_nonneg c) i
      (by omega)
  have h := (hY.add hG) j hjm
  have e : mvPolyWittVector p K (aevalEq_180 p K n ι) (F i) +
      (mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) (F i) - mvPolyWittVector p K (aevalEq_180 p K n ι) (F i)) =
      mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) (F i) := by abel
  rw [e, one_mul] at h
  exact h
/-- 证明给定的归属条件。 -/ theorem aevalEqMembership_9 (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ) (hF : ∀ i, (F i).totalDegree ≤ c)
    (a : ProjH fun _ : κ => n) :
    isRelBind p (fun _ : ι => n) K
            (ev K (fun _ : κ => n) (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i)) (monomial a 1)) ∈
      (mvPolySubmod_5 K (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i)) c).F
        (∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2) := by
  rw [ev, aeval_monomial, map_one, one_mul, map_finsuppProd]
  simp only [map_pow]
  exact prodMemSum_2 _ a.support _ (fun v => a v) _ fun v _ => aevalEqMembership_10 F c hF v.1.1 v.2
omit [Fact p.Prime] in
/-- 给出 idlEqP p 1 a 的等价表达式。 -/ theorem finsuppEq_12 (a : ProjH fun _ : κ => n) :
    idlEqP p 1 a = ((∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * arithmeticSubmodMatrix_31 p n := by
  rw [idlEqP, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [inrEq_5]
  simp only [Pi.one_apply, one_mul, nsmul_eq_mul]
  ring
/-- 证明给定的归属条件。 -/ theorem aevalEqMemSubmod [Fintype ι] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
    (hF : ∀ i, (F i).totalDegree ≤ c) (I : ProjH fun _ : ι => n) (a : ProjH fun _ : κ => n) (addBoundCls : t ≤ idlEqP p 1 a)
    (hak : idlEqP p 1 a ≤ k) {B : MatCoeffCarrier K n ι} (hB : B ∈ smDep p (fun _ : ι => n) K 1 b) :
    D p K I (ev K (fun _ : κ => n) (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i)) (monomial a 1) * B) ∈
      submodAux_285 K (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i)) (t - idlEqP p 1 I) k (b + c * k) := by
  classical
  rw [mulEqHasAntidiagonal]
  refine sum_mem fun x hx => ?_
  have hx' : idlEqP p 1 x.1 + idlEqP p 1 x.2 = idlEqP p 1 I := by
    rw [← addEq_99, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  have h1 := coeffIff_9.1 (aevalEqMembership_9 F c hF a) x.1
  rw [← finsuppEq_12] at h1
  have h3 := mulMemSubmod_5 h1 (depMem x.2 hB)
  have hx1 : 0 ≤ idlEqP p 1 x.1 := degNonneg (ω := 1) (fun _ => zero_le_one) _
  have hx2 : 0 ≤ idlEqP p 1 x.2 := degNonneg (ω := 1) (fun _ => zero_le_one) _
  have hTotalLePow : (c : ℝ) * idlEqP p 1 a ≤ c * k := mul_le_mul_of_nonneg_left hak (Nat.cast_nonneg c)
  exact submodBound_29 (by linarith) hak (by linarith) h3
end surjectiveEqCoeff
end Arithmetic.submoduleMatrix.ConstSaturation.HomMonomMapFinsuppProdTheory
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux HomMonomMapFinsuppProdTheory
/-- 证明条件 MvPolyWittVectorCond p K n。 -/ theorem primeCharP_9 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), MvPolyWittVectorCond p K n := by
  intro p _ K _ _ n ι κ _ _ F c k t b I A hF hA
  classical
  refine Submodule.mul_induction_on hA (fun x hx y hy => ?_) fun x y hx hy => ?_
  · obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hx
    rw [Q.as_sum, map_sum, Finset.sum_mul, map_sum]
    refine sum_mem fun a ha => ?_
    have e : monomial a (Q.coeff a) = Q.coeff a • monomial a 1 := by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ (aevalEqMemSubmod F c k t b hF I a
      (depIffSupp3.1 (Submodule.mem_inf.1 hQ).1 a ha) (depIffSupp.1 (Submodule.mem_inf.1 hQ).2 a ha) hy)
  · rw [map_add]; exact add_mem hx hy
end Arithmetic.submoduleMatrix.ConstSaturation
end
end

/- P.M14226 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation.SingletonMulSingletonHomMonomTheory
open APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
/-- 选取 m 使 J = p ^ k • m。 -/ theorem jEqPow {p : ℕ} [Fact p.Prime] {R σ : Type} [CommRing R] [CharP R p] (k : ℕ)
    (Y : MvPolynomial σ R) {J : σ →₀ ℕ} (h : (Y ^ p ^ k).coeff J ≠ 0) : ∃ m, J = p ^ k • m := by
  classical
  rw [Y.as_sum, sum_pow_char_pow] at h
  simp only [monomial_pow, coeff_sum, coeff_monomial] at h
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases e : p ^ k • m = J
  · exact ⟨m, e.symm⟩
  · exact absurd (if_neg e) hm
/-- 证明 M * N ≤ P * Q。 -/ theorem mulBoundAux_229 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {M N P Q : Submodule R A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul (h₁ hm) (h₂ hn)
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}
/-- 证明 idlEqP p 1 a 非负。 -/ theorem valNonneg32 (a : ProjH fun _ : ι => n) : 0 ≤ idlEqP p 1 a :=
  degNonneg (fun _ => zero_le_one) a
/-- 化简左端为 (p : ℝ) ^ j。 -/ theorem powEq_333 (hn : 0 < n) (j : ℕ) :
    (p : ℝ) ^ (n - 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) = (p : ℝ) ^ j := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [e, pow_succ, mul_div_assoc', div_eq_iff (mul_ne_zero (pow_ne_zero _ hp0) hp0)]
  ring
/-- 证明 1 ≤ (p : ℝ) ^ (n - 1) * idlEqP p 1 m。 -/ theorem oneLePow_15 (hn : 0 < n) {m : ProjH fun _ : ι => n} (hm : m ≠ 0) :
    1 ≤ (p : ℝ) ^ (n - 1) * idlEqP p 1 m := by
  obtain ⟨v, hvAux⟩ : ∃ v, m v ≠ 0 := by
    by_contra h
    push_neg at h
    exact hm (Finsupp.ext h)
  have hle : Finsupp.single v 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hvAux)
  have hs : idlEqP p 1 (Finsupp.single v 1 : ProjH fun _ : ι => n) = (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n := by
    simp [idlEqP, Finsupp.weight_single, natBd]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [← add_tsub_cancel_of_le hle, mLeAdd, hs, mul_add, powEq_333 hn]
  have h1 : (1 : ℝ) ≤ (p : ℝ) ^ v.1.2 := one_le_pow₀ hp1
  have h2 : 0 ≤ (p : ℝ) ^ (n - 1) * idlEqP p 1 (m - Finsupp.single v 1) :=
    mul_nonneg (pow_nonneg (by linarith) _) (valNonneg32 _)
  linarith
/-- 证明 1 ≤ idlEqP p 1 J。 -/ theorem oneBound_129 [CharP K p] (hn : 0 < n) (Z : psIdl K fun _ : ι => n) {J : ProjH fun _ : ι => n}
    (hJA : J ≠ 0) (h : D p K J (Z ^ p ^ (n - 1)) ≠ 0) : 1 ≤ idlEqP p 1 J := by
  rw [pderiv2, map_pow] at h
  obtain ⟨m, rfl⟩ := jEqPow (n - 1) _ h
  have hm : m ≠ 0 := by
    rintro rfl
    exact hJA (smul_zero _)
  have e : idlEqP p 1 (p ^ (n - 1) • m) = (p : ℝ) ^ (n - 1) * idlEqP p 1 m := by
    rw [idlEqP, map_nsmul, nsmul_eq_mul]
    push_cast
    rfl
  rw [e]
  exact oneLePow_15 hn hm
/-- 证明给定的数量界。 -/ theorem depBound_9 {γ γ' : ℝ} (h : γ ≤ γ') :
    smDep p (fun _ : ι => n) K 1 γ ≤ smDep p (fun _ : ι => n) K 1 γ' :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 证明 eval₂Hom φ x F 属于右端集合。 -/ theorem evalMemTotalDegree_2 {σ : Type} (φ : WittVector p K →+* psIdl K fun _ : ι => n)
    (hφ : ∀ a, φ a ∈ smDep p (fun _ : ι => n) K 1 0) (x : σ → psIdl K fun _ : ι => n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ l, x l ∈ smDep p (fun _ : ι => n) K 1 δ) (F : MvPolynomial σ (WittVector p K)) :
    eval₂Hom φ x F ∈ smDep p (fun _ : ι => n) K 1 (F.totalDegree * δ) := by
  classical
  have hsum : eval₂Hom φ x F = ∑ s ∈ F.support, eval₂Hom φ x (monomial s (F.coeff s)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [eval₂Hom_monomial]
  have hprodA : ∀ t : Finset σ, (∏ i ∈ t, x i ^ s i) ∈ smDep p (fun _ : ι => n) K 1 (((∑ i ∈ t, s i : ℕ) : ℝ) * δ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero, zero_mul]
      simpa using hφ 1
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add, add_mul]
      exact mulDep (powDep (hx i) (s i)) ih
  refine depBound_9 ?_ (mulDep (hφ (F.coeff s)) (hprodA s.support))
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_totalDegree hs)) hδ
/-- 证明给定元素属于指定的滤过层。 -/ theorem aevalEqMemTotalDegree [CharP K p] (hn : 0 < n) (F : MvPolynomial ι (WittVector p K)) {c : ℕ}
    (hF : F.totalDegree ≤ c) :
    (mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) ∈ smDep p (fun _ : ι => n) K 1 c := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx : ∀ l, WittVector.constantCoeff (aevalId p (fun _ : ι => n) K l) ∈
      smDep p (fun _ : ι => n) K 1 ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) := fun l => by
    refine depIffSupp.2 fun a ha => ?_
    rw [show WittVector.constantCoeff (aevalId p (fun _ : ι => n) K l) = (aevalId p (fun _ : ι => n) K l).coeff 0 from rfl,
      DepVec.aevalIdL (h := hn), support_X, Finset.mem_singleton] at ha
    subst ha
    rw [idlEqP, Finsupp.weight_single]
    simp [natBd, DepVec.elimInrDep4]
  have hφ : ∀ a, (WittVector.constantCoeff.comp (WittVector.map (algebraMap K (psIdl K fun _ : ι => n)))) a ∈
      smDep p (fun _ : ι => n) K 1 0 := fun a => by
    refine depIffSupp.2 fun m hm => ?_
    rw [RingHom.comp_apply, show ∀ y : WittVector p (psIdl K fun _ : ι => n), WittVector.constantCoeff y = y.coeff 0
      from fun _ => rfl, WittVector.map_coeff, MvPolynomial.algebraMap_eq, mem_support_iff, coeff_C] at hm
    split_ifs at hm with h0
    · subst h0
      simp [idlEqP]
    · exact absurd rfl hm
  have hF' := evalMemTotalDegree_2 _ hφ _ (by positivity) hx F
  rw [← comp_eval₂Hom] at hF'
  refine depBound_9 ?_ (powDep hF' (p ^ (n - 1)))
  rw [Nat.cast_pow, mul_left_comm, powEq_333 hn 0, pow_zero, mul_one]
  exact_mod_cast hF
variable [Fintype ι] [DecidableEq ι]
/-- 证明 x * y 属于右端集合。 -/ theorem mulMemDep_2 {N : Submodule K (psIdl K fun _ : ι => n)} {x y : psIdl K fun _ : ι => n} {γ δ : ℝ}
    (hx : x ∈ N * smDep p (fun _ : ι => n) K 1 γ) (hy : y ∈ smDep p (fun _ : ι => n) K 1 δ) :
    x * y ∈ N * smDep p (fun _ : ι => n) K 1 (γ + δ) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact mulBoundAux_229 le_rfl (Submodule.mul_le.2 fun a ha b hb => mulDep ha hb) h
/-- 证明 t * x ∈ Submodule.span K {t * s} * M。 -/ theorem mul_mem_span_singleton_mul {s t x : psIdl K fun _ : ι => n} {M : Submodule K (psIdl K fun _ : ι => n)}
    (hx : x ∈ Submodule.span K {s} * M) : t * x ∈ Submodule.span K {t * s} * M := by
  have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self t) hx
  rwa [← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton] at h
/-- 证明 y 属于右端集合。 -/ theorem yMemSubmod_7 {y : psIdl K fun _ : ι => n} {γ : ℝ} (hy : y ∈ smDep p (fun _ : ι => n) K 1 γ) :
    y ∈ Submodule.span K {(1 : psIdl K fun _ : ι => n)} * smDep p (fun _ : ι => n) K 1 γ := by
  have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (1 : psIdl K fun _ : ι => n)) hy
  rwa [one_mul] at h
/-- 证明给定的子模界。 -/ theorem submodBound_10 {s t : psIdl K fun _ : ι => n} {γ δ : ℝ} (ht : t ∈ smDep p (fun _ : ι => n) K 1 δ) :
    Submodule.span K {s * t} * smDep p (fun _ : ι => n) K 1 γ ≤
      Submodule.span K {s} * smDep p (fun _ : ι => n) K 1 (δ + γ) := by
  rw [← Set.singleton_mul_singleton, ← Submodule.span_mul_span, mul_assoc]
  exact mulBoundAux_229 le_rfl (Submodule.mul_le.2 fun a ha b hb =>
    mulDep ((Submodule.span_le.2 (Set.singleton_subset_iff.2 ht)) ha) hb)
variable {g : psIdl K fun _ : ι => n} {c : ℕ}
/-- 证明 D p K I (g ^ N) 属于右端集合。 -/ theorem powMemSubmod_3 (hg : g ∈ smDep p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : ProjH fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ idlEqP p 1 J) :
    ∀ (N k : ℕ) (I : ProjH fun _ : ι => n), k ≤ N → idlEqP p 1 I < k + 1 →
      D p K I (g ^ N) ∈ Submodule.span K {g ^ (N - k)} * smDep p (fun _ : ι => n) K 1 (c * k) := by
  intro N
  induction N with
  | zero =>
    intro k I hk _
    obtain rfl : k = 0 := by omega
    rw [pow_zero, Nat.cast_zero, mul_zero]
    have h1 : (1 : psIdl K fun _ : ι => n) ∈ smDep p (fun _ : ι => n) K 1 0 := by simpa using powDep hg 0
    exact yMemSubmod_7 (depBound_9 (sub_le_self _ (valNonneg32 I)) (depMem I h1))
  | succ N ih =>
    intro k I hk hI
    rw [pow_succ', mulEqHasAntidiagonal]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have hdegAux : idlEqP p 1 I = idlEqP p 1 q.1 + idlEqP p 1 q.2 := by rw [← hq, mLeAdd]
    by_cases h0 : q.1 = 0
    · have h2 : q.2 = I := by rw [← hq, h0, zero_add]
      rw [h0, h2, depEqOne, Module.End.one_apply]
      rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
      · have h3 := mul_mem_span_singleton_mul     (t := g) (ih k I (by omega) hI)
        rwa [← pow_succ', show N - k + 1 = N + 1 - k by omega] at h3
      · obtain rfl : k = N + 1 := by omega
        rw [Nat.sub_self, pow_zero]
        refine yMemSubmod_7         (depBound_9 ?_ (mulDep hg (depMem I (powDep hg N))))
        have := valNonneg32        (p := p) I
        push_cast
        nlinarith
    · by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul]
        exact Submodule.zero_mem _
      · have h1 := hD q.1 h0 hz
        have h2 := valNonneg32 (p := p) q.2
        have hk1Aux : 1 ≤ k := by
          have : (0 : ℝ) < k := by linarith
          have : 0 < k := by exact_mod_cast this
          omega
        have hI2 : idlEqP p 1 q.2 < ((k - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub hk1Aux, Nat.cast_one]
          linarith
        have h4 := ih (k - 1) q.2 (by omega) hI2
        rw [show N - (k - 1) = N + 1 - k by omega] at h4
        have h5 := mulMemDep_2 h4 (depMem q.1 hg)
        have hle : (c : ℝ) * ((k - 1 : ℕ) : ℝ) + ((c : ℝ) - idlEqP p 1 q.1) ≤ c * k := by
          rw [Nat.cast_sub hk1Aux, Nat.cast_one]
          linarith [show (c : ℝ) * ((k : ℝ) - 1) = c * k - c by ring]
        rw [mul_comm (D p K q.1 g)]
        exact mulBoundAux_229 le_rfl (depBound_9 hle) h5
/-- 证明 D p K I (g ^ (a + e) * A) 属于右端集合。 -/ theorem powMemSubmod_10 (hg : g ∈ smDep p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : ProjH fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ idlEqP p 1 J) (a e : ℕ) (b : ℝ)
    {A : psIdl K fun _ : ι => n} (hA : A ∈ smDep p (fun _ : ι => n) K 1 b) (I : ProjH fun _ : ι => n)
    (hI : idlEqP p 1 I < e) :
    D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * smDep p (fun _ : ι => n) K 1 (b + c * e) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := by
    have h0 : (0 : ℝ) < e := lt_of_le_of_lt (valNonneg32 I) hI
    have : 0 < e := by exact_mod_cast h0
    exact ⟨e - 1, by omega⟩
  rw [mulEqHasAntidiagonal]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have hdegAux : idlEqP p 1 I = idlEqP p 1 q.1 + idlEqP p 1 q.2 := by rw [← hq, mLeAdd]
  have h0 := valNonneg32 (p := p) q.2
  have hq1Aux : idlEqP p 1 q.1 < k + 1 := by push_cast at hI; linarith
  have h1 := powMemSubmod_3 hg hD (a + (k + 1)) k q.1 (by omega) hq1Aux
  rw [show a + (k + 1) - k = a + 1 by omega, pow_succ] at h1
  have h3 := mulMemDep_2 (submodBound_10 hg h1) (depMem q.2 hA)
  refine mulBoundAux_229 le_rfl (depBound_9 ?_) h3
  push_cast
  linarith [show (c : ℝ) * ((k : ℝ) + 1) = c * k + c by ring]
/-- 证明 g ^ e * D p K I A 属于右端集合。 -/ theorem submodStrictBound (hg : g ∈ smDep p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : ProjH fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ idlEqP p 1 J) (A : psIdl K fun _ : ι => n) :
    ∀ (e : ℕ) (I : ProjH fun _ : ι => n), idlEqP p 1 I < e →
      g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', idlEqP p 1 I' ≤ idlEqP p 1 I ∧ x = D p K I' (g * A)} *
        smDep p (fun _ : ι => n) K 1 (c * e) := by
  intro e
  induction e with
  | zero =>
    intro I hI
    exact absurd hI (not_lt.2 (by rw [Nat.cast_zero]; exact valNonneg32 (p := p) I))
  | succ e ih =>
    intro I hI
    have key := mulEqHasAntidiagonal (p := p) I g A
    have hmem : ((0 : ProjH fun _ : ι => n), I) ∈ Finset.HasAntidiagonal.antidiagonal I :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)
    rw [← Finset.add_sum_erase _ _ hmem] at key
    dsimp only at key
    rw [depEqOne, Module.End.one_apply] at key
    have hrestA := eq_sub_of_add_eq key.symm
    rw [pow_succ, mul_assoc, hrestA, mul_sub, Finset.mul_sum]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun q hq => ?_)
    · rw [mul_comm (g ^ e)]
      refine Submodule.mul_mem_mul (Submodule.subset_span (show D p K I (g * A) ∈
        {x | ∃ I', idlEqP p 1 I' ≤ idlEqP p 1 I ∧ x = D p K I' (g * A)} from ⟨I, le_rfl, rfl⟩)) (depBound_9 ?_ (powDep hg e))
      push_cast
      nlinarith
    · obtain ⟨hNeA, hq⟩ := Finset.mem_erase.1 hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have hdegAux : idlEqP p 1 I = idlEqP p 1 q.1 + idlEqP p 1 q.2 := by rw [← hq, mLeAdd]
      have h0 : q.1 ≠ 0 := by
        intro h
        apply hNeA
        have h2 : q.2 = I := by rw [← hq, h, zero_add]
        exact Prod.ext h h2
      by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul, mul_zero]
        exact Submodule.zero_mem _
      · have h1 := hD q.1 h0 hz
        have h4 := ih q.2 (by push_cast at hI; linarith)
        have h5 : Submodule.span K {x | ∃ I', idlEqP p 1 I' ≤ idlEqP p 1 q.2 ∧ x = D p K I' (g * A)} ≤
            Submodule.span K {x | ∃ I', idlEqP p 1 I' ≤ idlEqP p 1 I ∧ x = D p K I' (g * A)} :=
          Submodule.span_mono fun x ⟨I', hI', hx⟩ => ⟨I', by linarith, hx⟩
        rw [show g ^ e * (D p K q.1 g * D p K q.2 A) = (g ^ e * D p K q.2 A) * D p K q.1 g by ring]
        refine mulBoundAux_229 le_rfl (depBound_9 ?_)
          (mulMemDep_2 (mulBoundAux_229 h5 le_rfl h4) (depMem q.1 hg))
        push_cast
        linarith [show (c : ℝ) * ((e : ℝ) + 1) = c * e + c by ring]
end
end Arithmetic.submoduleMatrix.ConstSaturation.SingletonMulSingletonHomMonomTheory
open Arithmetic.submoduleMatrix.ConstSaturation.SingletonMulSingletonHomMonomTheory APF.PPM.WCP in
/-- 证明条件 MvPolyWittVectorCond_2。 -/ theorem Arithmetic.submoduleMatrix.ConstSaturation.primeCharP_8 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    Arithmetic.submoduleMatrix.RationalPointAux.MvPolyWittVectorCond_2 p K n := by
  intro p _ K _ _ n ι _ F c e A I hn hF hI g
  classical
  have hg : g ∈ smDep p (fun _ : ι => n) K 1 c := aevalEqMemTotalDegree hn F hF
  have hD : ∀ J : ProjH fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ idlEqP p 1 J :=
    fun J hJA h => oneBound_129 hn _ hJA h
  refine ⟨?_, fun a b hA => powMemSubmod_10 hg hD a e b hA I hI⟩
  have h := submodStrictBound hg hD A e I hI
  rwa [← Nat.cast_mul] at h
end
end

/- P.M68313 -/
section
open scoped BigOperators
namespace Arithmetic.submoduleMatrix.IntegerPointTransfer
/-- 取值为 ∏ l, (t l).den。 -/ def mvPolyAux_373 {ι : Type} [Fintype ι] (t : ι → ℚ) : ℕ := ∏ l, (t l).den
/-- 用有限积定义 numUniv。 -/ def numUniv {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) : ℤ :=
  (t l).num * ∏ l' ∈ Finset.univ.erase l, ((t l').den : ℤ)
/-- 取值为 max (t l).num.natAbs (t l).den。 -/ def maxNumAux_3 {ι : Type} (t : ι → ℚ) (l : ι) : ℕ := max (t l).num.natAbs (t l).den
/-- 给出 Real.log (maxNumAux_3 t l : ℝ) 的等价表达式。 -/ theorem logEqHeight {ι : Type} (t : ι → ℚ) (l : ι) :
    Real.log (maxNumAux_3 t l : ℝ) = Height.logHeight₁ (t l) :=
  (Rat.logHeight₁_eq_log_max (t l)).symm
/-- 证明 intHt a ≤ Real.log (P : ℝ)。 -/ theorem logBound_278 (a : ℤ) (P : ℕ) (hP : 1 ≤ P) (h : a.natAbs ≤ P) :
    intHt a ≤ Real.log (P : ℝ) := by
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have ha : |(a : ℝ)| ≤ P := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hP' ha)
/-- 以 Fintype.card ι * B 作为对数的上界。 -/ theorem logLeCard_9 {ι : Type} [Fintype ι] (t : ι → ℚ) (B : ℝ)
    (hB : ∀ l, Height.logHeight₁ (t l) ≤ B) :
    Real.log ((∏ l, maxNumAux_3 t l : ℕ) : ℝ) ≤ Fintype.card ι * B := by
  have hpos : ∀ l, (maxNumAux_3 t l : ℝ) ≠ 0 := fun l => by
    have : 1 ≤ maxNumAux_3 t l := le_trans (t l).den_pos (le_max_right _ _)
    positivity
  push_cast
  rw [Real.log_prod (fun l _ => hpos l)]
  calc ∑ l, Real.log (maxNumAux_3 t l : ℝ) ≤ ∑ _l : ι, B :=
        Finset.sum_le_sum fun l _ => (logEqHeight t l).le.trans (hB l)
    _ = Fintype.card ι * B := by simp
/-- 证明 1 ≤ ∏ l, maxNumAux_3 t l。 -/ theorem oneLeMaxNum {ι : Type} [Fintype ι] (t : ι → ℚ) : 1 ≤ ∏ l, maxNumAux_3 t l :=
  Finset.one_le_prod' fun l _ => le_trans (t l).den_pos (le_max_right _ _)
/-- 给出 (numUniv t l : ℚ) 的等价表达式。 -/ theorem numUnivEqMvPoly {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) :
    (numUniv t l : ℚ) = (mvPolyAux_373 t : ℤ) * t l := by
  rw [numUniv, mvPolyAux_373]
  push_cast
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  rw [← Rat.mul_den_eq_num (t l)]
  ring
/-- 证明 padicValRat q r < 0。 -/ theorem padicValRatNeg (q : ℕ) (hq : q.Prime) (r : ℚ) (h : q ∣ r.den) :
    padicValRat q r < 0 := by
  haveI := Fact.mk hq
  have hnum : ¬ (q : ℤ) ∣ r.num := by
    intro hn
    have h1 : q ∣ r.num.natAbs := Int.natCast_dvd.mp hn
    have h2 : q ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h1 h
    rw [r.reduced] at h2
    exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
  have h0 : padicValInt q r.num = 0 := padicValInt.eq_zero_of_not_dvd hnum
  have h3 : 1 ≤ multiplicity q r.den := one_le_padicValNat_of_dvd r.den_nz h
  rw [padicValRat, h0]
  omega
/-- 证明条件 HeightLogHeightCond_2。 -/ theorem mvPolyNumUniv : HeightLogHeightCond_2 := by
  intro ι _ t B hB _
  classical
  refine ⟨(mvPolyAux_373 t : ℤ), numUniv t, ?_, fun l => numUnivEqMvPoly t l, ?_, fun l => ?_, ?_⟩
  · have : 0 < mvPolyAux_373 t := Finset.prod_pos fun l _ => (t l).den_pos
    exact_mod_cast this
  · refine (logBound_278 _ _ (oneLeMaxNum t) ?_).trans (logLeCard_9 t B hB)
    rw [Int.natAbs_natCast, mvPolyAux_373]
    exact Finset.prod_le_prod' fun l _ => le_max_right _ _
  · refine (logBound_278 _ _ (oneLeMaxNum t) ?_).trans (logLeCard_9 t B hB)
    rw [numUniv, Int.natAbs_mul, ← Nat.cast_prod, Int.natAbs_natCast,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    exact Nat.mul_le_mul (le_max_left _ _) (Finset.prod_le_prod' fun l' _ => le_max_right _ _)
  · intro q hq hvAux hdivAux
    have blowupAux : q ∣ mvPolyAux_373 t := by exact_mod_cast hdivAux
    rw [mvPolyAux_373] at blowupAux
    obtain ⟨l, -, hl⟩ := hq.prime.exists_mem_finset_dvd blowupAux
    exact absurd (hvAux l) (not_le.mpr (padicValRatNeg q hq (t l) hl))
end Arithmetic.submoduleMatrix.IntegerPointTransfer
end

/- P.M96324 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.submoduleMatrix.Core
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 给出 idlEqP p 1 a 的等价表达式。 -/ private theorem depEq_67 {n : ℕ} {ι : Type} (a : ProjH fun _ : ι => n) :
    idlEqP p 1 a = (depAux_2 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [idlEqP, depAux_2, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [natBd, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring
/-- 证明 depAux_2 p a ≤ p ^ (n - 1) * b。 -/ private theorem depLePow_2 {n : ℕ} {ι : Type} (hn : 0 < n) {a : ProjH fun _ : ι => n} {b : ℕ}
    (h : idlEqP p 1 a ≤ b) : depAux_2 p a ≤ p ^ (n - 1) * b := by
  rw [depEq_67] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Nat.add_sub_cancel]
  have e : (depAux_2 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) = (depAux_2 p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]
    field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (depAux_2 p a : ℝ) ≤ (p : ℝ) ^ m * b)
/-- 给出代入值的等价表达式。 -/ private theorem depEq_60 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (c : S)
    (y : Pt p ι S) (a : ProjH dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ depAux_2 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WVD.wittEqCoeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [depAux_2, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]
/-- 给出 mvPolyWittVector 的计算公式。 -/ private theorem wittVectorEq_76 {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    mvPolyWittVector p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (mvPolyWittVector p K z P) := by
  have h : mvPolyWittVector p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (mvPolyWittVector p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, mvPolyWittVector, coe_eval₂Hom, eval₂_C]
      ext j
      simp [WittVector.map_coeff]
    · simp [mvPolyWittVector]
  exact RingHom.congr_fun h P
/-- 给出 WittVector.map f (wittVector_15 m D) 的等价表达式。 -/ private theorem wittMapCoefficients {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (m : ℕ)
    (D : WittVector p S) : WittVector.map f (wittVector_15 m D) = wittVector_15 m (WittVector.map f D) := by
  simp [wittVector_15, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]
/-- 证明 (η * Y).coeff j = (η * T).coeff j。 -/ private theorem coeffEq_212 {S : Type} [CommRing S] {m : ℕ} {Y T : WittVector p S} (h : rowAux m Y T)
    (η : WittVector p S) {j : ℕ} (hj : j < m) : (η * Y).coeff j = (η * T).coeff j := by
  have ht : WittVector.truncate m Y = WittVector.truncate m T :=
    TruncatedWittVector.ext fun i => by rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.2
  have h2 : WittVector.truncate m (η * Y) = WittVector.truncate m (η * T) := by rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun Z : TruncatedWittVector p m S => Z.coeff ⟨j, hj⟩) h2
  simpa only [WittVector.coeff_truncate] using h3
end
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
/-- 给出系数的等价表达式。 -/ private theorem denWittVector (hE : PrimeCharPCond_48) {S : Type} [CommRing S] [Algebra K S] [CharP S p]
    (φ : MatCoeffCarrier K n (α ⊕ β) →ₐ[K] S) (l : β) (y : WittVector p S)
    (hy : WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (wittVector_30 p K n (β := β) den) * y =
      WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) (num l)))
    {j : ℕ} (hj : j < n) :
    φ ((mvPolyAux_89 p K n den num (.inr l)).coeff j) =
      (φ ((wittVector_30 p K n (β := β) den).coeff 0) ^ n) ^ p ^ j *
        (y - WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (aevalId p _ K (.inr l))).coeff j := by
  have key : WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (mvPolyAux_89 p K n den num (.inr l)) =
      (y - WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (aevalId p _ K (.inr l))) *
        (WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (wittVector_30 p K n (β := β) den) *
          wittVector_15 n (WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (wittVector_30 p K n (β := β) den))) := by
    simp only [mvPolyAux_89, Sum.elim_inr, rel, map_mul, map_neg, map_sub, wittMapCoefficients]
    rw [← hy]
    simp only [wittVector_30]
    ring
  have hEImpl := hE p S n (WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (wittVector_30 p K n (β := β) den))
  have hc : φ ((mvPolyAux_89 p K n den num (.inr l)).coeff j) =
      (WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (mvPolyAux_89 p K n den num (.inr l))).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  rw [hc, key, coeffEq_212 hEImpl _ hj, ← map_pow, mul_comm, WVD.wittEqCoeff, WittVector.map_coeff]
  all_goals rfl
end
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type} [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
/-- 证明 (isRelBind p _ K A).support 包含于右端集合。 -/ private theorem supportSubsetDep {b : ℕ} {A : MatCoeffCarrier K n (α ⊕ β)} (hA : A ∈ smDep p _ K 1 b) :
    (isRelBind p _ K A).support ⊆ depAux_30 p (fun _ : α ⊕ β => n) b := by
  classical
  intro I hI
  unfold depAux_30
  rw [Set.Finite.mem_toFinset]
  show idlEqP p 1 I ≤ b
  by_contra hlt
  push_neg at hlt
  apply MvPolynomial.mem_support_iff.mp hI
  show D p K I A = 0
  by_contra hNeA
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp hNeA
  have h1 := (depIffSupp.1 (depMem I hA)) a (MvPolynomial.mem_support_iff.mpr ha)
  have h2 : 0 ≤ idlEqP p (1 : α ⊕ β → ℝ) a := degNonneg (fun _ => by simp) a
  linarith
/-- 化简左端为 0。 -/ private theorem denSubmodDep_3 (hE : PrimeCharPCond_48) {S : Type} [Field S] [Algebra K S] [CharP S p]
    (φ : MatCoeffCarrier K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ) {b : ℕ} {A : MatCoeffCarrier K n (α ⊕ β)} (hn : 0 < n)
    (hden : aevalEqInl p K n (β := β) den ≠ 0) (hA : A ∈ smDep p _ K 1 b) (hV : EvalCond p K n den num A) :
    ∑ I ∈ depAux_30 p (fun _ : α ⊕ β => n) b, D p K I A * ((wittVector_30 p K n (β := β) den).coeff 0 ^
      (n * (p ^ (n - 1) * b - depAux_2 p I)) * ev K _ (mvPolyAux_89 p K n den num) (monomial I 1)) = 0 := by
  have hc0 : (wittVector_30 p K n (β := β) den).coeff 0 ≠ 0 := by
    intro h
    apply hden
    show (wittVector_30 p K n (β := β) den).coeff 0 ^ p ^ (n - 1) = 0
    rw [h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  obtain ⟨d0, hd0Aux⟩ : ∃ d0, φ ((wittVector_30 p K n (β := β) den).coeff 0) = d0 := ⟨_, rfl⟩
  have hD0NeMapZero : d0 ≠ 0 := fun h => hc0 (hφ (by rw [hd0Aux, h, map_zero]))
  let X : Pt p (α ⊕ β) S := Pt.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (aevalId p _ K)
  let TrdegOverCondition : WittVector p S := WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (wittVector_30 p K n (β := β) den)
  have hCoeffEq_19 : TrdegOverCondition.coeff 0 = d0 := by
    rw [WittVector.map_coeff]
    exact hd0Aux
  have hU : IsUnit TrdegOverCondition := WittVector.isUnit_of_coeff_zero_ne_zero TrdegOverCondition (by rw [hCoeffEq_19]; exact hD0NeMapZero)
  let y : β → WittVector p S := fun l =>
    WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, TrdegOverCondition * y l =
      WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) (num l)) := fun l => by
    show TrdegOverCondition * (_ * ↑hU.unit⁻¹) = _
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : Pt p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a => WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (aevalId p _ K (.inl a)) := by
    funext a
    simp [η, X, Pt.map]
  have hProdEqDerivation : mvPolyWittVector p K ((X + η) ∘ Sum.inl) den = TrdegOverCondition := by
    rw [hxl, wittVectorEq_76]
    all_goals rfl
  have hDerivationEqAeval : ∀ l, mvPolyWittVector p K ((X + η) ∘ Sum.inl) (num l) =
      WittVector.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) (num l)) := fun l => by
    rw [hxl, wittVectorEq_76]
  have hvan : ev K _ (X + η) A = 0 := hV S (X + η) (by rw [hProdEqDerivation, hCoeffEq_19]; exact hD0NeMapZero) fun l => by
    rw [hProdEqDerivation, hDerivationEqAeval, ← hy l]
    congr 1
    simp [η]
  have hWittVector_11 : ∀ Q, φ Q = ev K _ X Q := fun Q => by
    have h := sfE (p := p) φ (aevalId p (fun _ : α ⊕ β => n) K) Q
    rwa [depEqQ] at h
  have hDenEq_5 : ∀ I : ProjH fun _ : α ⊕ β => n, φ (ev K _ (mvPolyAux_89 p K n den num) (monomial I 1)) =
      (d0 ^ n) ^ depAux_2 p I * ev K _ η (monomial I 1) := by
    intro I
    rw [sfE, ← depEq_60 (d0 ^ n) η I]
    congr 1
    refine evalId5L fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [mvPolyAux_89, Pt.map, η]
    · rw [show (Pt.map (φ : MatCoeffCarrier K n (α ⊕ β) →+* S) (mvPolyAux_89 p K n den num) (.inr l)).coeff (i : ℕ) =
          φ ((mvPolyAux_89 p K n den num (.inr l)).coeff (i : ℕ)) from WittVector.map_coeff _ _ _,
        denWittVector den num hE φ l (y l) (hy l) i.2, WVD.wittEqCoeff, hd0Aux]
      all_goals rfl
  have hP : ∀ I ∈ depAux_30 p (fun _ : α ⊕ β => n) b, depAux_2 p I ≤ p ^ (n - 1) * b := fun I hI => by
    unfold depAux_30 at hI
    rw [Set.Finite.mem_toFinset] at hI
    exact depLePow_2 hn hI
  apply hφ
  rw [map_zero, map_sum]
  calc ∑ I ∈ depAux_30 p (fun _ : α ⊕ β => n) b, φ (D p K I A * ((wittVector_30 p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - depAux_2 p I)) * ev K _ (mvPolyAux_89 p K n den num) (monomial I 1)))
      = ∑ I ∈ depAux_30 p (fun _ : α ⊕ β => n) b,
          d0 ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [map_mul, map_mul, map_pow, hDenEq_5 I, hWittVector_11 (D p K I A), hd0Aux]
        have e : n * (p ^ (n - 1) * b - depAux_2 p I) + n * depAux_2 p I = n * (p ^ (n - 1) * b) := by
          rw [← mul_add, Nat.sub_add_cancel (hP I hI)]
        rw [← e, pow_add, ← pow_mul d0 n (depAux_2 p I)]
        ring
    _ = d0 ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, eval10 X η A (supportSubsetDep hA)]
    _ = 0 := by rw [hvan, mul_zero]
end
end Arithmetic.submoduleMatrix.ConstSaturation
/-- 证明条件 ArithSubmodMatrixCond_10。 -/ theorem Arithmetic.submoduleMatrix.ConstSaturation.arithmeticSubmodMatrix_12 : Arithmetic.submoduleMatrix.ConstSaturation.ArithSubmodMatrixCond_10 := by
  intro hE p _ K _ _ n α β _ _ den num b A hn hden hA hV
  haveI : CharP (FractionRing (Arithmetic.submoduleMatrix.RationalPointAux.MatCoeffCarrier K n (α ⊕ β))) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (Arithmetic.submoduleMatrix.RationalPointAux.MatCoeffCarrier K n (α ⊕ β)))).injective p
  exact Arithmetic.submoduleMatrix.ConstSaturation.denSubmodDep_3 den num hE
    (IsScalarTower.toAlgHom K (Arithmetic.submoduleMatrix.RationalPointAux.MatCoeffCarrier K n (α ⊕ β)) (FractionRing (Arithmetic.submoduleMatrix.RationalPointAux.MatCoeffCarrier K n (α ⊕ β))))
    (IsFractionRing.injective _ _) hn hden hA hV
end
end

/- P.M76262 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
/-- 取值为 ⟨(e v.1.1, v.1.2), v.2⟩。 -/ def elimInr_11 {σ ι : Type} (n : ℕ) (e : σ → ι) (v : inrE fun _ : σ => n) : inrE fun _ : ι => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩
/-- 证明 (elimInr_11 n e) 单射。 -/ theorem injectiveElimInr_2 {σ ι : Type} {n : ℕ} {e : σ → ι} (he : Function.Injective e) :
    Function.Injective (elimInr_11 n e) := by
  intro v w h
  have h₁ := congrArg (fun u : inrE fun _ : ι => n => u.1.1) h
  have h₂ := congrArg (fun u : inrE fun _ : ι => n => u.1.2) h
  exact Subtype.ext (Prod.ext (he h₁) h₂)
/-- 化简左端为 idlEqP p (ω ∘ e) a。 -/ theorem finsuppEq_23 (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ) (a : ProjH fun _ : σ => n) :
    idlEqP p ω (Finsupp.mapDomain (elimInr_11 n e) a) = idlEqP p (ω ∘ e) a := by
  simp only [idlEqP, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun (i : inrE fun _ : ι => n) (c : ℕ) => c • (ω i.1.1 * natBd p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl
/-- 选取满足所列约束的 a。 -/ theorem bEqFinsupp {R : Type} [CommRing R] {σ ι : Type} {n : ℕ} {e : σ → ι}
    (he : Function.Injective e) {A : MvPolynomial (inrE fun _ : σ => n) R} {b : ProjH fun _ : ι => n}
    (hb : b ∈ (rename (elimInr_11 n e) A).support) : ∃ a ∈ A.support, b = Finsupp.mapDomain (elimInr_11 n e) a := by
  classical
  rw [support_rename_of_injective (injectiveElimInr_2 he)] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, rfl⟩
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {n : ℕ} {σ ι : Type}
/-- 证明左端属于 smDep p _ K ω γ。 -/ theorem renameMembership {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : MatCoeffCarrier K n σ}
    (hA : A ∈ smDep p _ K (ω ∘ e) γ) : rename (elimInr_11 n e) A ∈ smDep p _ K ω γ := by
  refine depIffSupp.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := bEqFinsupp he hb
  rw [finsuppEq_23]
  exact depIffSupp.1 hA a ha
/-- 证明左端属于 smDep3 p _ K ω γ。 -/ theorem renameMemDep {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : MatCoeffCarrier K n σ}
    (hA : A ∈ smDep3 p _ K (ω ∘ e) γ) : rename (elimInr_11 n e) A ∈ smDep3 p _ K ω γ := by
  refine depIffSupp3.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := bEqFinsupp he hb
  rw [finsuppEq_23]
  exact depIffSupp3.1 hA a ha
omit [Fact p.Prime] in
/-- 给出 rename 的计算公式。 -/ theorem renameEqAevalEq {R : Type} [CommRing R] (e : σ → ι) (s : σ) (j : ℕ) :
    rename (elimInr_11 n e) ((aevalId p (fun _ : σ => n) R s).coeff j) = (aevalId p (fun _ : ι => n) R (e s)).coeff j := by
  by_cases hj : j < n
  · simp only [aevalId, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact rename_X _ _
  · simp only [aevalId, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]
omit [Fact p.Prime] in
/-- 给出 map 的计算公式。 -/ theorem mvPolyEqAevalEq_2 {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (s : σ) (j : ℕ) :
    MvPolynomial.map g ((aevalId p (fun _ : σ => n) R s).coeff j) = (aevalId p (fun _ : σ => n) R' s).coeff j := by
  by_cases hj : j < n
  · simp only [aevalId, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact map_X _ _
  · simp only [aevalId, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]
omit [Fact p.Prime] in
/-- 证明 pull p K n e = rename (elimInr_11 n e)。 -/ theorem pullEqRename (e : σ → ι) : pull p K n e = rename (elimInr_11 n e) := by
  refine algHom_ext fun v => ?_
  have hvAux : v.1.2 < n := v.2
  simp only [pull, ev, aeval_X, rename_X]
  simp only [aevalId, WittVector.coeff_mk, hvAux, ↓reduceDIte]
  rfl
omit [Fact p.Prime] in
/-- 给出 ev K _ x (rename (elimInr_11 n e) A) 的等价表达式。 -/ theorem mvPolyEq_32 {S : Type} [CommRing S] [Algebra K S] (e : σ → ι) (x : Pt p ι S) (A : MatCoeffCarrier K n σ) :
    ev K _ x (rename (elimInr_11 n e) A) = ev K _ (x ∘ e) A := by
  simp only [ev, aeval_rename]
  rfl
/-- 给出 pull p K n e (ev K _ r F) 的等价表达式。 -/ theorem pullEqWittVector {κ : Type} (e : σ → ι) (r : Pt p κ (MatCoeffCarrier K n σ)) (F : MatCoeffCarrier K n κ) :
    pull p K n e (ev K _ r F) = ev K _ (fun i => WittVector.map (pull p K n e).toRingHom (r i)) F := by
  have key : (pull p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i => WittVector.map (pull p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F
/-- 用系数定义 renameElimInr_3。 -/ def renameElimInr_3 (e : σ → ι) : psIdl (MatCoeffCarrier K n σ) (fun _ : σ => n) →+* psIdl (MatCoeffCarrier K n ι) (fun _ : ι => n) :=
  (rename (R := MatCoeffCarrier K n ι) (elimInr_11 n e)).toRingHom.comp (MvPolynomial.map (rename (R := K) (elimInr_11 n e)).toRingHom)
/-- 给出 isRelBind 的计算公式。 -/ theorem renameEq_11 (e : σ → ι) (A : MatCoeffCarrier K n σ) :
    isRelBind p _ K (rename (elimInr_11 n e) A) = renameElimInr_3 K e (isRelBind p _ K A) := by
  have h₁ : ∀ s : σ, WittVector.map (renameElimInr_3 K e) (Pt.map (C : MatCoeffCarrier K n σ →+* psIdl (MatCoeffCarrier K n σ) (fun _ : σ => n))
      (aevalId p (fun _ : σ => n) K) s) = Pt.map (C : MatCoeffCarrier K n ι →+* psIdl (MatCoeffCarrier K n ι) (fun _ : ι => n))
      (aevalId p (fun _ : ι => n) K) (e s) := by
    intro s
    ext j
    simp only [Pt.map, WittVector.map_coeff, renameElimInr_3, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_C, rename_C, renameEqAevalEq]
  have h₂ : ∀ s : σ, WittVector.map (renameElimInr_3 K e) (aevalId p (fun _ : σ => n) (MatCoeffCarrier K n σ) s) =
      aevalId p (fun _ : ι => n) (MatCoeffCarrier K n ι) (e s) := by
    intro s
    ext j
    simp only [WittVector.map_coeff, renameElimInr_3, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [mvPolyEqAevalEq_2, renameEqAevalEq]
  have key : (isRelBind p (fun _ : ι => n) K).toRingHom.comp (rename (elimInr_11 n e)).toRingHom =
      (renameElimInr_3 K e).comp (isRelBind p (fun _ : σ => n) K).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [renameElimInr_3, isRelBind, ev, MvPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, isRelBind, ev, aeval_X]
      rw [← WittVector.map_coeff (renameElimInr_3 K e), Pi.add_apply, Pi.add_apply, map_add, h₁, h₂]
      rfl
  exact DFunLike.congr_fun key A
/-- 给出 pull p K n e (D p K I A) 的等价表达式。 -/ theorem pullEqFinsupp {e : σ → ι} (he : Function.Injective e) (I : ProjH fun _ : σ => n) (A : MatCoeffCarrier K n σ) :
    pull p K n e (D p K I A) = D p K (Finsupp.mapDomain (elimInr_11 n e) I) (pull p K n e A) := by
  rw [pullEqRename]
  show rename (elimInr_11 n e) ((isRelBind p _ K A).coeff I) = (isRelBind p _ K (rename (elimInr_11 n e) A)).coeff _
  rw [renameEq_11]
  simp only [renameElimInr_3, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_rename_mapDomain _ (injectiveElimInr_2 he), coeff_map]
  rfl
omit [Fact p.Prime] in
/-- 给出 pull p K n e (grpOver p _ K h) 的等价表达式。 -/ theorem pullEqGrpOver [Fintype σ] [Fintype ι] (e : σ → ι) (h : MvPolynomial σ K) :
    pull p K n e (grpOver p _ K h) = grpOver p _ K (rename e h) := by
  rw [pullEqRename]
  have key : (rename (elimInr_11 n e)).comp (grpOver p (fun _ : σ => n) K) = (grpOver p (fun _ : ι => n) K).comp (rename e) := by
    refine algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, grpOver, aeval_X, rename_X, map_pow, renameEqAevalEq]
  exact DFunLike.congr_fun key h
/-- 以 Arithmetic.sm15 p K n k r' 作为左端的上界。 -/ theorem arithmeticBound_7 {κ κ' : Type} (e : σ → ι) (e' : κ → κ') (r : Pt p κ (MatCoeffCarrier K n σ))
    (r' : Pt p κ' (MatCoeffCarrier K n ι)) (k : ℕ) (heAux : Function.Injective e')
    (hr : ∀ i, Arithmetic.submoduleMatrix.Core.rowAux n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) :
    (Arithmetic.sm15 p K n k r).map (pull p K n e).toLinearMap ≤ Arithmetic.sm15 p K n k r' := by
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  have hF' := Submodule.mem_inf.1 hF
  refine ⟨rename (elimInr_11 n e') F, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact renameMemDep p K heAux 1 1 (by rw [Pi.one_comp]; exact hF'.1)
  · exact renameMembership p K heAux 1 k (by rw [Pi.one_comp]; exact hF'.2)
  · simp only [AlgHom.toLinearMap_apply]
    rw [mvPolyEq_32, pullEqWittVector]
    simp only [ev]
    exact congrArg (fun f => aeval f F) (funext fun v => (hr v.1.1 v.1.2 v.2).symm)
end
end Arithmetic.submoduleMatrix.ConstSaturation
/-- 证明条件 InjectiveSubmodDepCond。 -/ theorem Arithmetic.submoduleMatrix.ConstSaturation.primeCharP_2 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    Arithmetic.submoduleMatrix.RationalPointAux.InjectiveSubmodDepCond p K n := by
  intro p _ K _ _ n σ ι _ _ e he
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (elimInr_11 n e) I, ?_, fun A => pullEqFinsupp p K he I A⟩,
    fun S _ _ x A => by rw [pullEqRename]; exact mvPolyEq_32 p K e x A, fun h => pullEqGrpOver p K e h,
    fun e' r r' k heAux hr => arithmeticBound_7 p K e e' r r' k heAux hr⟩
  · rw [pullEqRename]
    exact renameMembership p K he τ γ hA
  · rw [finsuppEq_23, Pi.one_comp]
end
end

/- P.M31799 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
section zifyAux
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}
/-- 证明 (1 : psIdl K dep) ∈ smDep p dep K ω 0。 -/ theorem depMembership_8 (ω : ι → ℝ) : (1 : psIdl K dep) ∈ smDep p dep K ω 0 :=
  depIffSupp.2 fun a ha => by
    rw [← MvPolynomial.C_1] at ha
    rw [WVD.WtEqZero.aEqZero4 ha]
    simp [idlEqP]
/-- 证明 (C x : psIdl K dep) ∈ smDep2 p dep K ω 0。 -/ theorem depMembership_19 (ω : ι → ℝ) (x : K) : (C x : psIdl K dep) ∈ smDep2 p dep K ω 0 :=
  depIffSupp2.2 fun a ha => by
    rw [WVD.WtEqZero.aEqZero4 ha]
    simp [idlEqP]
/-- 证明左端属于 smDep2 p dep K 1 (natBd p v)。 -/ theorem depMembership_12 [Nontrivial K] (v : inrE dep) : (X v : psIdl K dep) ∈ smDep2 p dep K 1 (natBd p v) :=
  depIffSupp2.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [idlEqP, Finsupp.weight_single]
/-- 证明左端属于 smDep p dep K ω 0。 -/ theorem mvPolyMemDep {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (psIdl K dep)).coeff a ∈ smDep p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact depMembership_8 ω
  · exact zero_mem _
variable (p K dep) in
/-- 用系数定义 addSubgroupMvPoly_5。 -/ def addSubgroupMvPoly_5 (σ : Type) (ω : ι → ℝ) (t : ℝ) : AddSubgroup (MvPolynomial σ (psIdl K dep)) :=
  { carrier := {P | ∀ a, P.coeff a ∈ smDep p dep K ω t}
  , add_mem' {P Q} hP hQ a := by
      have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
      rw [h]; exact add_mem (hP a) (hQ a)
    zero_mem' a := by
      have h : (0 : MvPolynomial σ (psIdl K dep)).coeff a = 0 := by simp
      rw [h]; exact zero_mem _
    neg_mem' {P} hP a := by
      have h : (-P).coeff a = -P.coeff a := by simp
      rw [h]; exact neg_mem (hP a) }
omit [Fact p.Prime] in
/-- 证明两组条件等价。 -/ theorem depIffCoeff {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (psIdl K dep)} :
    P ∈ addSubgroupMvPoly_5 p K dep σ ω t ↔ ∀ a, P.coeff a ∈ smDep p dep K ω t := Iff.rfl
variable (p K dep) in
/-- 用系数定义 mvPolyDep。 -/ def mvPolyDep (σ : Type) (ω : ι → ℝ) (c : ℝ) : WVD.MulSubgroups (MvPolynomial σ (psIdl K dep)) where
  F k := addSubgroupMvPoly_5 p K dep σ ω (c * k)
  one := depIffCoeff.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using depMembership_8 (p := p) (K := K) (dep := dep) ω
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine depIffCoeff.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := mulDep (depIffCoeff.1 hP b.1) (depIffCoeff.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h
variable (p) in
/-- 用子模定义 depAux_82。 -/ def depAux_82 (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) : WVD.MulSubgroups (psIdl R dep) where
  F k := (smDep2 p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact depMembership_19 1 1
  mul := by
    intro x y P Q hP hQ
    have h := mulDep3 ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rw [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]
    exact h
/-- 证明两组条件等价。 -/ theorem depIff_3 {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : psIdl R dep} :
    P ∈ (depAux_82 p R dep c).F k ↔ P ∈ smDep2 p dep R 1 (c * k) := Submodule.mem_toAddSubgroup _
end zifyAux
section Universal
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}
/-- 证明维特分量所需的滤过条件。 -/ theorem depGtAevalEq (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    WVD.AnalyticAtH (mvPolyDep p K dep (inrE fun _ : κ => N) ω c) 0 m (aevalId p (fun _ : κ => N) (psIdl K dep) i) := by
  intro k _
  refine depIffCoeff.2 fun a => ?_
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs
  · simpa using mvPolyMemDep (p := p) (K := K) (dep := dep) ω _ a
  · have h : (0 : MvPolynomial (inrE fun _ : κ => N) (psIdl K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _
/-- 证明维特分量所需的滤过条件。 -/ theorem depGtAevalEq_2 [Nontrivial K] (N m : ℕ) (i : κ) :
    WVD.AnalyticAtH (depAux_82 p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m (aevalId p (fun _ : κ => N) K i) := by
  intro k _
  rw [depIff_3]
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with h
  · have e : natBd (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [natBd]; push_cast; ring
    rw [← e]
    exact depMembership_12 _
  · exact zero_mem _
/-- 证明维特分量所需的滤过条件。 -/ theorem depWittVector {R : Type} [CommRing R] (m : ℕ) (c : ℝ) (Z : WittVector p R) :
    WVD.AnalyticAtH (depAux_82 p R dep c) 0 m (WittVector.map (C : R →+* psIdl R dep) Z) := by
  intro k _
  rw [depIff_3, WittVector.map_coeff]
  simpa using depMembership_19 (p := p) (dep := dep) 1 (Z.coeff k)
end Universal
section Evaluation
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}
/-- 证明维特分量所需的滤过条件。 -/ theorem wittVectorGt_5 (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ) (Z : WittVector p (MatCoeffCarrier K (m + 1) ι))
    (hZImpl : ∀ k < m + 1, Z.coeff k ∈ smDep p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    WVD.AnalyticAtH (mvPolyDep p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : MatCoeffCarrier K (m + 1) ι →+* MvPolynomial σ (MatCoeffCarrier K (m + 1) ι)) Z) := by
  intro k hk
  refine depIffCoeff.2 fun a => ?_
  classical
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · have e : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) =
        γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)) := by
      push_cast; ring
    rw [e]
    exact hZImpl k (by omega)
  · exact zero_mem _
/-- 证明给定元素属于指定的滤过层。 -/ theorem mvPolyMemSubmod_3 {n : ℕ} (r : Pt p κ (MatCoeffCarrier K n ι)) (ω : ι → ℝ) (w γ' : ℝ)
    (P : psIdl (MatCoeffCarrier K n ι) fun _ : κ => n) (h1 : ∀ a, P.coeff a ∈ smDep p (fun _ : ι => n) K ω γ')
    (h2 : P ∈ smDep2 p (fun _ : κ => n) (MatCoeffCarrier K n ι) 1 w) :
    MvPolynomial.eval (fun v : inrE (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      submodAux_57 p K n w r * smDep p _ K ω γ' := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, depIffSupp2.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact depIffSupp2.1 h2 a ha
  · show MvPolynomial.aeval (fun v : inrE (fun _ : κ => n) => (r v.1.1).coeff v.1.2) (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl
/-- 给出 (r i * Z).coeff j 的等价表达式。 -/ theorem coeffEqMvPoly_4 {m : ℕ} (r : Pt p κ (MatCoeffCarrier K (m + 1) ι)) (i : κ) (Z : WittVector p (MatCoeffCarrier K (m + 1) ι))
    {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j = MvPolynomial.eval (fun v : inrE (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((aevalId p (fun _ : κ => m + 1) (MatCoeffCarrier K (m + 1) ι) i *
        WittVector.map (C : MatCoeffCarrier K (m + 1) ι →+* psIdl (MatCoeffCarrier K (m + 1) ι) fun _ : κ => m + 1) Z).coeff j) := by
  rw [← WittVector.map_coeff, map_mul]
  have hZImpl : WittVector.map (MvPolynomial.eval fun v : inrE (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (WittVector.map (C : MatCoeffCarrier K (m + 1) ι →+* psIdl (MatCoeffCarrier K (m + 1) ι) fun _ : κ => m + 1) Z) = Z := by
    ext k
    simp [WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map
      (MvPolynomial.eval fun v : inrE (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (aevalId p (fun _ : κ => m + 1) (MatCoeffCarrier K (m + 1) ι) i)).coeff k := by
    intro k hk
    rw [WittVector.map_coeff]
    have hk' : k < m + 1 := by omega
    show (r i).coeff k = MvPolynomial.eval (fun v : inrE (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (if h : k < m + 1 then
        (X (⟨(i, k), h⟩ : inrE fun _ : κ => m + 1) : psIdl (MatCoeffCarrier K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : inrE (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : inrE fun _ : κ => m + 1)).symm
  rw [hZImpl]
  refine WVD.wittIffCoeff.1 ?_ j hj
  rw [map_mul, map_mul, WVD.wittIffCoeff.2 hY]
end Evaluation
/-- 证明条件 PrimeCharPCond_77。 -/ theorem hjDep : PrimeCharPCond_77 := by
  intro p _ K _ _ n ι κ r i Z ω γ hZImpl j hj
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (depGtAevalEq (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1) m ω
    (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (wittVectorGt_5 m (inrE fun _ : κ => m + 1) ω γ Z hZImpl) j hj'
  have h2 := (depGtAevalEq_2 (p := p) (K := MatCoeffCarrier K (m + 1) ι) (m + 1) m i).mul
    (depWittVector (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z) j hj'
  rw [coeffEqMvPoly_4 r i Z hj']
  have e1 : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [depIff_3, e2] at h2
  have h1Impl := depIffCoeff.1 h1
  rw [e1] at h1Impl
  exact mvPolyMemSubmod_3 r ω _ _ _ h1Impl h2
end Arithmetic.submoduleMatrix.ConstSaturation
end
end

/- P.M97778 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.submoduleMatrix.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)
/-- 证明给定的数量界。 -/ theorem depBound_5 {ι : Type} (ω : ι → ℝ) {γ γ' : ℝ} (h : γ ≤ γ') :
    smDep p (fun _ : ι => n) K ω γ ≤ smDep p (fun _ : ι => n) K ω γ' := by
  intro P hP
  exact depIffSupp.2 fun a ha => (depIffSupp.1 hP a ha).trans h
/-- 证明 (C r : psIdl K dep) ∈ smDep p dep K ω 0。 -/ theorem depMemSubmodDep_3 {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (r : K) : (C r : psIdl K dep) ∈ smDep p dep K ω 0 := by
  classical
  refine depIffSupp.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_C] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (if_neg (Ne.symm h))
  subst h0
  simp [idlEqP]
/-- 用系数定义 submodDepToAddSubgroup。 -/ def submodDepToAddSubgroup {ι : Type} (τ : ι → ℝ) (u : ℝ) : WVD.MulSubgroups (MatCoeffCarrier K n ι) where
  F x := (smDep p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : MatCoeffCarrier K n ι) ∈ smDep p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul, ← C_1]
    exact depMemSubmodDep_3 p K τ 1
  mul := fun {x y a b} ha hb => by
    show a * b ∈ smDep p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mulDep ha hb
/-- 证明单调性。 -/ theorem monotoneAux_22 {ι : Type} (τ : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Monotone (submodDepToAddSubgroup p K n τ u).F := by
  intro x y hxy P hP
  exact depBound_5 p K n τ (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hxy) hu) hP
/-- 证明给定的归属条件。 -/ theorem algebraMapMembership_13 {ι : Type} (τ : ι → ℝ) (u : ℝ) (r : K) :
    algebraMap K (MatCoeffCarrier K n ι) r ∈ (submodDepToAddSubgroup p K n τ u).F 0 := by
  show algebraMap K (MatCoeffCarrier K n ι) r ∈ smDep p _ K τ (((0 : ℤ) : ℝ) * u)
  rw [Int.cast_zero, zero_mul, MvPolynomial.algebraMap_eq]
  exact depMemSubmodDep_3 p K τ r
/-- 证明维特分量所需的滤过条件。 -/ theorem aevalEqGt_2 {ι : Type} {τ : ι → ℝ} {t₀ : ℝ} (hτ : ∀ l, τ l ≤ t₀) (l : ι)
    {m : ℕ} (hm : m < n) :
    WVD.AnalyticAtH (submodDepToAddSubgroup p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 m (aevalId p (fun _ : ι => n) K l) := by
  intro j hj
  have hjn : j < n := lt_of_le_of_lt hj hm
  show (aevalId p (fun _ : ι => n) K l).coeff j ∈
    smDep p _ K τ ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n))
  rw [show (aevalId p (fun _ : ι => n) K l).coeff j = MvPolynomial.X (⟨(l, j), hjn⟩ : inrE fun _ : ι => n) by simp [aevalId, hjn]; rfl]
  refine depIffSupp.2 fun a ha => ?_
  classical
  have hs : a ∈ ({Finsupp.single (⟨(l, j), hjn⟩ : inrE fun _ : ι => n) 1} : Finset _) := by
    rw [← MvPolynomial.support_X (R := K)]
    exact ha
  have h0 : a = Finsupp.single (⟨(l, j), hjn⟩ : inrE fun _ : ι => n) 1 := Finset.mem_singleton.1 hs
  subst h0
  show Finsupp.weight (fun v : inrE fun _ : ι => n => τ v.1.1 * natBd p v)
    (Finsupp.single (⟨(l, j), hjn⟩ : inrE fun _ : ι => n) 1) ≤ _
  refine (Finsupp.weight_single ..).trans_le ?_
  show (1 : ℕ) • (τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ≤ _
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by positivity
  rw [one_smul]
  calc τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ t₀ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (hτ l) hp
    _ = (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n) := by
        push_cast
        ring
/-- 证明维特分量所需的滤过条件。 -/ theorem evalWittVector_7 {σ S : Type} [CommRing S] [Algebra K S] {Φ : WVD.MulSubgroups S}
    (hm : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ} {x : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hx : ∀ i, WVD.AnalyticAtH Φ γ m (x i)) {P : MvPolynomial σ (WittVector p K)} {e : ℕ}
    (hP : P.totalDegree ≤ e) :
    WVD.AnalyticAtH Φ (e * γ) m (eval₂Hom (WittVector.map (algebraMap K S)) x P) := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine WVD.AnalyticAtH.mprA fun a ha => ?_
  have hprodA : ∀ s : Finset σ, WVD.AnalyticAtH Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, x i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WVD.AnalyticAtH.ackMem
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hx i).pow (a i)).mul ih).ofeqA (by push_cast; ring)
  refine ((WVD.AnalyticAtH.coeffEqSupp hK (P.coeff a)).mul (hprodA a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ
end
/-- 证明条件 PrimeCharPCond_16。 -/ theorem systemAux : PrimeCharPCond_16 := by
  intro p _ K _ _ n α β den num c τ t₀ hden hnum ht₀ hτ j hj
  have hu : 0 ≤ t₀ * p / (p : ℝ) ^ n := by positivity
  have hm := monotoneAux_22 p K n (ι := α ⊕ β) τ hu
  have hK := algebraMapMembership_13 p K n (ι := α ⊕ β) τ (t₀ * p / (p : ℝ) ^ n)
  have huni : ∀ l, WVD.AnalyticAtH (submodDepToAddSubgroup p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 j
      (aevalId p (fun _ : α ⊕ β => n) K l) :=
    fun l => aevalEqGt_2 p K n (fun l => (hτ l).2) l hj
  have hD : WVD.AnalyticAtH (submodDepToAddSubgroup p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (wittVector_30 p K n (β := β) den) :=
    evalWittVector_7 p K hm hK zero_le_one (fun a => huni (.inl a)) hden
  have hW : ∀ l, WVD.AnalyticAtH (submodDepToAddSubgroup p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (mvPolyWittVector p K (fun a => aevalId p (fun _ : α ⊕ β => n) K (.inl a)) (num l)) :=
    fun l => evalWittVector_7 p K hm hK zero_le_one (fun a => huni (.inl a)) (hnum l)
  refine ⟨?_, fun l => ?_⟩
  · have h : (wittVector_30 p K n (β := β) den).coeff j ∈
        smDep p _ K τ ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) := hD j le_rfl
    have e : ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h
  · have hrel : WVD.AnalyticAtH (submodDepToAddSubgroup p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) + 1) j
        (rel p K n den num l) := by
      show WVD.AnalyticAtH _ _ j (mvPolyWittVector p K (fun a => aevalId p (fun _ : α ⊕ β => n) K (.inl a)) den *
        aevalId p (fun _ : α ⊕ β => n) K (.inr l) -
        mvPolyWittVector p K (fun a => aevalId p (fun _ : α ⊕ β => n) K (.inl a)) (num l))
      rw [sub_eq_add_neg]
      exact WVD.AnalyticAtH.add ((hD.mul (huni (.inr l))).ofeqA (by ring)) ((hW l).exAlgClos.mono hm (by omega))
    have h : (rel p K n den num l).coeff j ∈
        smDep p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) := hrel j le_rfl
    have e : (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h
end Arithmetic.submoduleMatrix.ConstSaturation
end
end

/- P.M72893 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF.PPM.WCP Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.submoduleMatrix.Core
/-- 用系数定义 submodDepToAddSubgroup_2。 -/ def submodDepToAddSubgroup_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (ω : ι → ℝ) (u : ℝ) :
    WVD.MulSubgroups (MatCoeffCarrier K n ι) where
  F x := (smDep p _ K ω (x * u)).toAddSubgroup
  one := by
    show (1 : MatCoeffCarrier K n ι) ∈ smDep p _ K ω (((0 : ℤ) : ℝ) * u)
    simpa using powDep (Submodule.zero_mem (smDep p (fun _ : ι => n) K ω 0)) 0
  mul := fun {x y a b} ha hb => by
    show a * b ∈ smDep p _ K ω (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mulDep ha hb
/-- 证明维特分量所需的滤过条件。 -/ theorem wittVector_93 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ} (n : ℕ)
    {D : WittVector p S} (hD : WVD.AnalyticAtH Φ 1 m D) : WVD.AnalyticAtH Φ ((n : ℤ) - 1) m (wittVector_15 n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : WVD.AnalyticAtH Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := WVD.AnalyticAtH.lamVec h0
  have hs : WVD.AnalyticAtH Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hD.add ht.exAlgClos
  have hneg : WVD.AnalyticAtH Φ 0 m (-1 : WittVector p S) := (WVD.AnalyticAtH.ackMem (Φ := Φ) (m := m)).exAlgClos
  refine WVD.AnalyticAtH.mprA fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).ofeqA (by omega)
/-- 证明条件 PrimeCharPCond_51。 -/ theorem castPosOut_2 : PrimeCharPCond_51 := by
  intro p _ K _ _ n ι ω γ D hD j hj
  have hn : 1 ≤ n := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have key : ∀ (x : ℤ) (i : ℕ), ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
    intro x i
    have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpn, pow_succ, mul_div_mul_right _ _ hp.ne']
    push_cast
    ring
  have valuationSubringAux_116 : WVD.AnalyticAtH (submodDepToAddSubgroup_2 p K n ω (γ / (p : ℝ) ^ (n - 1))) 1 (n - 1) D := fun i hi => by
    show D.coeff i ∈ smDep p _ K ω (((1 * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)))
    rw [key 1 i, Int.cast_one, one_mul]
    exact hD i (by omega)
  have hI := wittVector_93 n valuationSubringAux_116
  have hc : ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      ((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    rw [key _ j, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  refine ⟨?_, ?_⟩
  · have h := hI j (by omega)
    change (wittVector_15 n D).coeff j ∈
      smDep p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h
  · have h := hI.exAlgClos j (by omega)
    change (-wittVector_15 n D).coeff j ∈
      smDep p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h
end Arithmetic.submoduleMatrix.ConstSaturation
end
end

/- P.M82675 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open WVD Arithmetic.submoduleMatrix.Core
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
/-- 证明 (a - x).coeff j = a.coeff j。 -/ theorem coeffEq_145 {n : ℕ} (a x : WittVector p S) (hx : ToSum.Z n x) {j : ℕ} (hj : j < n) :
    (a - x).coeff j = a.coeff j := by
  have ht : WittVector.truncate n (a - x) = WittVector.truncate n a := by
    have h0 : WittVector.truncate n x = 0 := by
      ext i
      rw [WittVector.coeff_truncate, hx i i.2, TruncatedWittVector.coeff_zero]
    rw [map_sub, h0, sub_zero]
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) ht
  simpa only [WittVector.coeff_truncate] using this
/-- 归纳得条件 ToSum.Z k (E ^ k)。 -/ theorem absurdNotLtZero_4 [CharP S p] {E : WittVector p S} (hE : E.coeff 0 = 0) (k : ℕ) : ToSum.Z k (E ^ k) := by
  induction k with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    rw [pow_succ]
    exact ToSum.Z.mul ih fun j hj => by rw [Nat.lt_one_iff.mp hj]; exact hE
/-- 给出 D * wittVector_15 n D 的等价表达式。 -/ private theorem wittSubtractConstant (n : ℕ) (D : WittVector p S) :
    D * wittVector_15 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have hinv : wittVector_15 n D = ∑ k ∈ Finset.range n, (-(D - WittVector.teichmuller p (D.coeff 0))) ^ k *
      WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) := by
    unfold wittVector_15
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
    ring
  have h := geom_sum₂_mul (-(D - WittVector.teichmuller p (D.coeff 0))) (WittVector.teichmuller p (D.coeff 0)) n
  rw [hinv]
  generalize WittVector.teichmuller p (D.coeff 0) = T at h ⊢
  generalize ∑ k ∈ Finset.range n, (-(D - T)) ^ k * T ^ (n - 1 - k) = s at h ⊢
  generalize hE : D - T = E at h ⊢
  linear_combination (-1 : WittVector p S) * h + s * hE
end Arithmetic.submoduleMatrix.ConstSaturation
open Arithmetic.submoduleMatrix.ConstSaturation in
/-- 证明条件 PrimeCharPCond_48。 -/ theorem Arithmetic.submoduleMatrix.ConstSaturation.arithmeticSubmodMatrix_11 : Arithmetic.submoduleMatrix.ConstSaturation.PrimeCharPCond_48 := by
  intro p _ S _ _ n D j hj
  rw [wittSubtractConstant, neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
  refine coeffEq_145 _ _ ?_ hj
  have hE : (D - WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0 := by
    change WittVector.constantCoeff (D - WittVector.teichmuller p (D.coeff 0)) = 0
    rw [map_sub]
    change D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self]
  simpa using WVD.ToSum.Z.mul (i := 0) (fun i hi => absurd hi (Nat.not_lt_zero i)) (absurdNotLtZero_4 hE n)
end
end

/- P.M16052 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.submoduleMatrix.Core
/-- 证明条件 ArithSubmodMatrixCond_20。 -/ theorem denNum_5 : ArithSubmodMatrixCond_20 := by
  intro hInv arithmeticAllDegreesForm hIso p _ K _ _ n α β den num c hden hnum l j hj
  have hD : ∀ j < n, (wittVector_30 p K n (β := β) den).coeff j ∈
      smDep p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
    intro j hj
    have h := (arithmeticAllDegreesForm p K n α β den num c 1 1 hden hnum zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) j hj).1
    rwa [one_mul] at h
  have hZImpl := fun j hj => (hInv p K n (α ⊕ β) 1 c (wittVector_30 p K n (β := β) den) hD j hj).2
  exact hIso p K n (α ⊕ β) β (rel p K n den num) l (-wittVector_15 n (wittVector_30 p K n (β := β) den)) 1
    (((n : ℝ) - 1) * c) hZImpl j hj
end Arithmetic.submoduleMatrix.ConstSaturation
end
end

/- P.M77097 -/
section
namespace Arithmetic.V
open Arithmetic.submoduleMatrix.ConstSaturation in
/-- 证明条件 BallEtaleSizedIteratesData。 -/ theorem arithmeticSubmodMatrix : Arithmetic.submoduleMatrix.RationalPointAux.BallEtaleSizedIteratesData :=
  denNum (primeCharP_10 arithmeticSubmodMatrix_11 castPosOut_2 systemAux hjDep denNum_5
    arithmeticSubmodMatrix_12 denNum_6 denNum_3 denNum_4 denNum_7) primeCharP_9 primeCharP_8
    primeCharP_2 clear
open Arithmetic.submoduleMatrix.ModelSubmodCond in
/-- 证明条件 AddSubgroupMatrixCond_5。 -/ theorem arithmeticSubmodMatrix_15 : Arithmetic.submoduleMatrix.Core.AddSubgroupMatrixCond_5 := cardKey arithmeticSubmodMatrix_8
open Arithmetic.submoduleMatrix.elim2 in
/-- 证明条件 ChartVanishingPolynomial p K。 -/ theorem primeCharP_7 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ChartVanishingPolynomial p K :=
  fun p _ K _ _ => cardCond_33 p K (primeArith p) asSumSumInduction (primeArith_4 p) (primeCharP_12 p K)
    (isLtLtSuccSelf p K) (primeCharP_13 p K) (primeCharP_16 p K) (coordBlowupSubst p K) (primeArith_2 p)
    (primeArith_3 p) (primeArith_5 p) (primeArith_6 p) (finrankBoundUniv K) (primeCharP_15 p K)
    (primeCharP_14 p K)
end Arithmetic.V
end

end

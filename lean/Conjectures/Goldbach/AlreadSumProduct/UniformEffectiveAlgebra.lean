import Conjectures.Goldbach.AlreadSumProduct.GrowthFunctionSizes5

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

/-! 统一估计方程解与生成元的高度。 -/

/- P.M78791 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond Arithmetic.V.SubIffFam Arithmetic.V.WittTaylorExpansion Arithmetic.V.MvPolyPolyRootClsData
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)
namespace DegreeDerivativeLtTotalDegreeLeOfTheory
/-- 给出 derivationAux_2 c x p 的等价表达式。 -/ theorem derivationEqAeval_3 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (p : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationAux_2 c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl
/-- 给出 evalDerivation 的计算公式。 -/ theorem evalDerivationEqAeval_2 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (R : MvPolynomial (Option (γ ⊕ ι)) ℤ) :
    evalDerivation c x Θ (optionEquivLeft ℤ _ R) = aeval (fun o => o.elim Θ (Sum.elim c x)) R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp only [evalDerivation, optionEquivLeft_C, Polynomial.eval₂_C, algHom_C, algebraMap_int_eq]
    simp [derivationAux_2]
  | add p q hp hq => simp [evalDerivation, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [evalDerivation, map_mul, Polynomial.eval₂_mul] at *
    rw [hp]
    cases i with
    | none => simp [optionEquivLeft_X_none]
    | some j => simp [optionEquivLeft_X_some, derivationEqAeval_3]
/-- 化简左端为 d ^ k * aeval y P。 -/ theorem aevalEqAlgebraMap_3 {σ S : Type} [CommRing S] {P : MvPolynomial σ ℤ} {k : ℕ}
    (hP : P.IsHomogeneous k) (d : S) (y : σ → S) : aeval (fun i => d * y i) P = d ^ k * aeval y P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hk : ∑ i ∈ m.support, m i = k := by
    have := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk]
  ring
/-- 用有限和定义 mvPolyAux_431。 -/ def mvPolyAux_431 {σ : Type} (Q : MvPolynomial σ ℤ) (n : ℕ) : MvPolynomial (Option σ) ℤ :=
  ∑ k ∈ Finset.range (n + 1), X none ^ (n - k) * rename some (homogeneousComponent k Q)
/-- 化简左端为 d ^ n * aeval y Q。 -/ theorem aevalEq_216 {σ S : Type} [CommRing S] {Q : MvPolynomial σ ℤ} {n : ℕ} (hQ : Q.totalDegree ≤ n)
    (d : S) (y : σ → S) :
    aeval (fun o => o.elim d fun i => d * y i) (mvPolyAux_431 Q n) = d ^ n * aeval y Q := by
  have hsum : ∑ k ∈ Finset.range (n + 1), homogeneousComponent k Q = Q := by
    conv_rhs => rw [← sum_homogeneousComponent Q]
    refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_).symm
    rw [Finset.mem_range, not_lt] at hk
    exact homogeneousComponent_eq_zero k Q (by omega)
  conv_rhs => rw [← hsum]
  rw [mvPolyAux_431, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename]
  have : ((fun o : Option σ => o.elim d fun i => d * y i) ∘ some) = fun i => d * y i := rfl
  rw [this, aevalEqAlgebraMap_3 (homogeneousComponent_isHomogeneous k Q), ← mul_assoc]
  change d ^ (n - k) * d ^ k * _ = _
  rw [pow_sub_mul_pow d (by rw [Finset.mem_range] at hk; omega)]
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeHomogComponent {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : BddDegA g Q) (k : ℕ) :
    BddDegA g (homogeneousComponent k Q) := by
  have hsub : (homogeneousComponent k Q).support ⊆ Q.support := fun m hm => by
    rw [mem_support_iff, coeff_homogeneousComponent] at hm
    split_ifs at hm with h
    · exact mem_support_iff.2 hm
    · exact absurd rfl hm
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hQ.1, le_trans ?_ hQ.2⟩
  calc ∑ a ∈ (homogeneousComponent k Q).support, ((homogeneousComponent k Q).coeff a).natAbs
      ≤ ∑ a ∈ (homogeneousComponent k Q).support, (Q.coeff a).natAbs := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [coeff_homogeneousComponent]
        split_ifs <;> simp
    _ ≤ ∑ a ∈ Q.support, (Q.coeff a).natAbs := Finset.sum_le_sum_of_subset hsub
/-- 证明 (mvPolyAux_431 Q g) 满足规模界 (3 * g + 1)。 -/ theorem boundedDegreeMvPoly_41 {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : BddDegA g Q) :
    BddDegA (3 * g + 1) (mvPolyAux_431 Q g) := by
  have h := boundedDegreeMembership_2 (Finset.range (g + 1))
    (fun k => (X none ^ (g - k) * rename some (homogeneousComponent k Q) : MvPolynomial (Option σ) ℤ))
    (g := g + g) fun k _ => boundedDegree (by omega)
      (boundedDegree_3 (boundedDegree_4 (boundedDegreeMvPoly none) (g - k)) (boundedDegreeRename (boundedDegreeHomogComponent hQ k) some))
  rw [Finset.card_range] at h
  exact boundedDegree (by omega) h
/-- 证明 derivationAux_2 c' T f = 0。 -/ theorem derivationEqZero {F K S γ ι : Type} [Field F] [Field K] [Algebra F K] [CommRing S]
    (c : γ → F) (t : ι → K) (ht : AlgebraicIndependent F t) (c' : γ → S) (T : ι → S)
    (hc : AevalCond_2 (evalEqZero_4 c) c') {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : derivationAux_2 (algebraMap F K ∘ c) t f = 0) : derivationAux_2 c' T f = 0 := by
  let ψ : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι (MvPolynomial γ ℤ) :=
    eval₂Hom (C.comp (Int.castRingHom _)) (Sum.elim (fun j => C (X j)) X)
  have key : ∀ (R : Type) [CommRing R] (a : γ → R) (z : ι → R) (p : MvPolynomial (γ ⊕ ι) ℤ),
      derivationAux_2 a z p = eval₂ (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z (ψ p) := by
    intro R _ a z p
    have : (derivationAux_2 a z : MvPolynomial (γ ⊕ ι) ℤ →+* R) =
        (eval₂Hom (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z).comp ψ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [derivationAux_2, ψ]
      · cases i <;> simp [derivationAux_2, ψ]
    exact congrArg (fun φ : MvPolynomial (γ ⊕ ι) ℤ →+* R => φ p) this
  have hmapAux : MvPolynomial.map (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] F).toRingHom (ψ f) = 0 := by
    refine (injective_iff_map_eq_zero _).1 ht _ ?_
    rw [key] at hf
    rw [aeval_def, eval₂_map]
    convert hf using 2
    ext p <;> simp
  have hMvPolyEq_32 : MvPolynomial.map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom (ψ f) = 0 := by
    ext m
    have h0 := congrArg (fun p => p.coeff m) hmapAux
    simp only [coeff_map, AddMonoidAlgebra.coeff_zero] at h0 ⊢
    exact hc _ (RingHom.mem_ker.2 h0)
  rw [key]
  have := congrArg (eval₂ (RingHom.id S) T) hMvPolyEq_32
  rw [eval₂_map, RingHom.id_comp, eval₂_zero] at this
  exact this
/-- 化简左端为 evalDerivation c x Θ p。 -/ theorem aevalEqEvalDerivation {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (fun o => o.elim Θ (Sum.elim c x)) ((optionEquivLeft ℤ _).symm p) = evalDerivation c x Θ p := by
  rw [← evalDerivationEqAeval_2, AlgEquiv.apply_symm_apply]
/-- 化简左端为 derivationAux_2 c x p。 -/ theorem aevalEqDerivation {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) : aeval (fun o => o.elim Θ (Sum.elim c x)) (rename some p) = derivationAux_2 c x p := by
  rw [aeval_rename, derivationEqAeval_3]
  rfl
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeOptionEquivLeft_3 {σ : Type} {N : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (hp : NatDegreeBddDegreeCond N p) :
    BddDegA (2 * N + 1) ((optionEquivLeft ℤ σ).symm p) :=
  boundedDegree_16 (by rwa [AlgEquiv.apply_symm_apply])
/-- 证明外层次数与各系数的规模界。 -/ theorem polynomialDerivative {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)} (hW : NatDegreeBddDegreeCond g W) :
    NatDegreeBddDegreeCond (2 * g) (Polynomial.derivative W) := by
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (by have := hW.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact boundedDegreeMvPoly_3 _
  have hk : k + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  rw [hC, two_mul]
  exact boundedDegree_3 (hW.2 (k + 1)) (boundedDegreeMvPoly_4 (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))
/-- 证明左端非零。 -/ theorem evalDerivationNeZero {K γ ι : Type} [Field K] [CharZero K] (c : γ → K) (x : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (maximalIdealVal_2 : W.Monic) (hW : evalDerivation c x ϑ W = 0)
    (hminAux : DegreeEvalDerivationCond c x ϑ W) : evalDerivation c x ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : W.natDegree ≠ 0 := fun h0 => by
    rw [maximalIdealVal_2.natDegree_eq_zero] at h0
    rw [h0] at hW
    simp [evalDerivation] at hW
  have := hminAux _ (Polynomial.degree_derivative_lt maximalIdealVal_2.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn), maximalIdealVal_2.coeff_natDegree] at this
  simp [derivationAux_2] at this
  exact_mod_cast this
/-- 证明 1000 * (b + 1) ^ 2 ≤ G b。 -/ theorem powBoundAux_50 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : 1000 * (b + 1) ^ 2 ≤ G b := by
  have h1 : (b + 2) ^ 12 ≤ arithmeticAux a b :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.zero_le a])).trans (Nat.pow_le_pow_left (by omega) _)
  have h2 : 2 ^ 10 ≤ (b + 2) ^ 10 := Nat.pow_le_pow_left (by omega) _
  have h3 : (b + 1) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have h4 : (b + 2) ^ 12 = (b + 2) ^ 2 * (b + 2) ^ 10 := by ring
  have := hG.2 b
  nlinarith
/-- 选取 D 等，使所列约束同时成立。 -/ theorem mvPolyDistinct_2 {G : ℕ → ℕ} (inverse : PolyMvPolyCond_3 G) {K γ : Type} {s N : ℕ} [Field K] (c : γ → K)
    (t : Fin s → K) (ϑ : K) {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (maximalIdealVal_2 : W.Monic) (hW : NatDegreeBddDegreeCond N W)
    (hEvalDerivationEqZero : evalDerivation c t ϑ W = 0) (hminAux : DegreeEvalDerivationCond c t ϑ W) {y : K} {b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ}
    (h₁ : BddDegA N b₁) (h₂ : BddDegA N b₂) (h0 : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ ≠ 0)
    (hy : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) b₁) :
    ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), BddDegA (G N) D ∧
      BddDegA (2 * G N + 1 + N) P ∧ derivationAux_2 c t D ≠ 0 ∧
      derivationAux_2 c t D * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) P := by
  obtain ⟨q, b', hq, hb', hq0Aux, hqe⟩ := inverse N K γ (Fin s) c t ϑ W (optionEquivLeft ℤ _ b₂) maximalIdealVal_2 hW
    (optionEquivLeftAux h₂) hEvalDerivationEqZero hminAux (by rwa [evalDerivationEqAeval_2])
  refine ⟨q, (optionEquivLeft ℤ _).symm b' * b₁, hq, boundedDegree_3 (boundedDegreeOptionEquivLeft_3 hb') h₁, hq0Aux, ?_⟩
  rw [map_mul, aevalEqEvalDerivation, hqe, evalDerivationEqAeval_2, mul_assoc, hy]
/-- 用积定义 mvPolyAux_80。 -/ def mvPolyAux_80 {γ ι : Type} {s : ℕ} (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Option (γ ⊕ ι) → MvPolynomial (Option (γ ⊕ Fin s)) ℤ :=
  fun o => o.elim ((optionEquivLeft ℤ _).symm B)
    (Sum.elim (fun j => (optionEquivLeft ℤ _).symm B * X (some (Sum.inl j))) fun l => (optionEquivLeft ℤ _).symm (A l))
/-- 证明所列各项多项式取值条件。 -/ theorem boundedDegreeEqEvalDerivation {K γ ι : Type} [CommRing K] {s g : ℕ} (c : γ → K) (x : ι → K) (t : Fin s → K) (ϑ : K)
    {B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} {A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hB : NatDegreeBddDegreeCond g B) (hA : ∀ l, NatDegreeBddDegreeCond g (A l))
    (hBA : ∀ l, evalDerivation c t ϑ B * x l = evalDerivation c t ϑ (A l)) {Q : MvPolynomial (γ ⊕ ι) ℤ} (hQ : BddDegA g Q) :
    BddDegA (10 * (g + 1) ^ 2) (aeval (mvPolyAux_80 B A) (mvPolyAux_431 Q g)) ∧
      aeval (fun o => o.elim ϑ (Sum.elim c t)) (aeval (mvPolyAux_80 B A) (mvPolyAux_431 Q g)) =
        evalDerivation c t ϑ B ^ g * derivationAux_2 c x Q := by
  constructor
  · refine boundedDegree ?_ (aevalLeSupportCoeff (boundedDegreeMvPoly_41 hQ) _ (g' := 2 * g + 2) fun o => ?_)
    · nlinarith
    rcases o with _ | j | l
    · exact boundedDegree (by omega) (boundedDegreeOptionEquivLeft_3 hB)
    · exact boundedDegree (by omega) (boundedDegree_3 (boundedDegreeOptionEquivLeft_3 hB) (boundedDegreeMvPoly _))
    · exact boundedDegree (by omega) (boundedDegreeOptionEquivLeft_3 (hA l))
  · rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun o => aeval (fun o => o.elim ϑ (Sum.elim c t)) (mvPolyAux_80 B A o)) =
        fun o : Option (γ ⊕ ι) => o.elim (evalDerivation c t ϑ B) fun i => evalDerivation c t ϑ B * Sum.elim c x i := by
      funext o
      rcases o with _ | j | l
      · exact aevalEqEvalDerivation c t ϑ B
      · simp only [mvPolyAux_80, Option.elim_some, Sum.elim_inl, map_mul, aevalEqEvalDerivation, aeval_X]
      · simp only [mvPolyAux_80, Option.elim_some, Sum.elim_inr, aevalEqEvalDerivation, hBA]
    rw [this, aevalEq_216 hQ.1, derivationEqAeval_3]
/-- 化简左端为 derivationAux_2 c x p。 -/ theorem derivationEq_30 {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (elimAux_21 c x Θ v) (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ) p) = derivationAux_2 c x p := by
  rw [aeval_rename, derivationEqAeval_3]
  rfl
/-- 化简左端为 evalDerivation c x Θ p。 -/ theorem toRingHomEqEvalDerivation {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (elimAux_21 c x Θ v) (p.eval₂ (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ)).toRingHom (X (Sum.inr none))) =
      evalDerivation c x Θ p := by
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, evalDerivation]
  congr 1
  · ext q
    · simp [derivationAux_2]
    · exact derivationEq_30 c x Θ v (X _)
  · simp [elimAux_21]
/-- 化简左端为 derivationAux_2 c (v ∘ co) p。 -/ theorem aevalEqDerivation_3 {γ ι ι' Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S)
    (co : ι' → Φ) (p : MvPolynomial (γ ⊕ ι') ℤ) :
    aeval (elimAux_21 c x Θ v) (rename (Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))) p) =
      derivationAux_2 c (v ∘ co) p := by
  rw [aeval_rename, derivationEqAeval_3]
  congr 2
  funext i
  rcases i with j | l <;> rfl
/-- 整理不等式得 6 * g + 11 ≤ 1000 * (g + 1) ^ 2。 -/ theorem addLePow_17 (g : ℕ) : 6 * g + 11 ≤ 1000 * (g + 1) ^ 2 := by nlinarith
/-- 估计 (8 * y + 17) * (3 * y + 1) 的上界。 -/ theorem addLePow_24 (y : ℕ) : (8 * y + 17) * (3 * y + 1) ≤ 1000 * (y + 1) ^ 2 := by nlinarith
end DegreeDerivativeLtTotalDegreeLeOfTheory
open DegreeDerivativeLtTotalDegreeLeOfTheory in
/-- 证明条件 MonotoneCondCond_2。 -/ theorem coverInverse : MonotoneCondCond_2 := by
  intro _ cover a G hG inverse g s F K γ ι Ψ _ _ _ _ _ _ _ c e x θ W B A num den hs hcard _ hW hB hA maximalIdealVal_2 hind hx0
    hnd hEvalDerivationEqZero hminAux hHrest hBA
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set c' : γ → K := algebraMap F K ∘ c with hc'
  set t : Fin s → K := x ∘ e with ht
  set ϑ : K := derivationAux_2 c' x θ with hValuePos_4
  let ev : MvPolynomial (Option (γ ⊕ Fin s)) ℤ →ₐ[ℤ] K := aeval fun o => o.elim ϑ (Sum.elim c' t)
  have hsg : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨k, hk0Aux, hNatAbs_2, hk2Aux⟩ : ∃ k : ℤ, (k : K) ≠ 0 ∧ ϑ + k ≠ 0 ∧ k.natAbs ≤ 2 := by
    by_cases h : ϑ + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => one_ne_zero (α := K) ?_, by norm_num⟩
      push_cast at h2
      linear_combination h2 - h
    · exact ⟨1, by norm_num, by simpa using h, by norm_num⟩
  have hW' := evalDerivationNeZero c' t ϑ maximalIdealVal_2 hEvalDerivationEqZero hminAux
  let N₁ := 10 * (g + 1) ^ 2
  let ArithSubmodMatrixCond : K → Prop := fun y => ∃ b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ, BddDegA N₁ b₁ ∧ BddDegA N₁ b₂ ∧
    ev b₂ ≠ 0 ∧ ev b₂ * y = ev b₁
  have honeA : ∀ N, BddDegA N (1 : MvPolynomial (Option (γ ⊕ Fin s)) ℤ) := fun N => by
    simpa using boundedDegreeMvPoly_4 (σ := Option (γ ⊕ Fin s)) (g := N) (m := 1) (by simpa using Nat.one_le_two_pow)
  have hconst : ∀ p, BddDegA N₁ p → ArithSubmodMatrixCond (ev p) := fun p hp => ⟨p, 1, hp, honeA N₁, by simp, by simp⟩
  have hβ : ev ((optionEquivLeft ℤ _).symm B ^ g) = evalDerivation c' t ϑ B ^ g := by
    rw [map_pow]
    exact congrArg (· ^ g) (aevalEqEvalDerivation c' t ϑ B)
  have hLogEqBy_3 : BddDegA N₁ ((optionEquivLeft ℤ _).symm B ^ g) :=
    boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (boundedDegree_4 (boundedDegreeOptionEquivLeft_3 hB) g)
  have aevalEqEvalEval : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, BddDegA g Q → ∃ b, BddDegA N₁ b ∧
      ev b = ev ((optionEquivLeft ℤ _).symm B ^ g) * derivationAux_2 c' x Q := fun Q hQ => by
    obtain ⟨h1, h2⟩ := boundedDegreeEqEvalDerivation c' x t ϑ hB hA hBA hQ
    exact ⟨_, h1, h2.trans (by rw [hβ])⟩
  have filter54 : ev ((optionEquivLeft ℤ _).symm B ^ g) ≠ 0 := by rw [hβ]; exact pow_ne_zero _ hHrest
  have hDerivationEq_2 : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, BddDegA g Q → ArithSubmodMatrixCond (derivationAux_2 c' x Q) := fun Q hQ => by
    obtain ⟨b, hb, hbe⟩ := aevalEqEvalEval Q hQ
    exact ⟨b, _, hb, hLogEqBy_3, filter54, hbe.symm⟩
  have hinv : ∀ y, ArithSubmodMatrixCond y → y ≠ 0 → ArithSubmodMatrixCond y⁻¹ := fun y ⟨b₁, b₂, h₁, h₂, h0, hy⟩ hy0 =>
    ⟨b₂, b₁, h₂, h₁, by rw [← hy]; exact mul_ne_zero h0 hy0, by rw [← hy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]⟩
  let intermediateFieldAux_8 : MvPolynomial (γ ⊕ ι) ℤ := ∏ i, X (Sum.inr (e i))
  have elimAux_170 : derivationAux_2 c' x intermediateFieldAux_8 = ∏ i, t i := by simp [intermediateFieldAux_8, derivationAux_2]; rfl
  let F₁ : Finset K := (Finset.univ.image x ∪ Finset.univ.image (fun f => derivationAux_2 c' x (num f) / derivationAux_2 c' x (den f)) ∪
    Finset.univ.image fun f => derivationAux_2 c' x (den f)) ∪ {∏ i, t i, ϑ + k, (k : K), evalDerivation c' t ϑ (Polynomial.derivative W)}
  have hF₁ : ∀ y ∈ F₁, y ≠ 0 ∧ ArithSubmodMatrixCond y := by
    intro y hy
    simp only [F₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with ((⟨l, rfl⟩ | ⟨f, rfl⟩) | ⟨f, rfl⟩) | rfl | rfl | rfl | rfl
    · refine ⟨hx0 l, (optionEquivLeft ℤ _).symm (A l), (optionEquivLeft ℤ _).symm B,
        boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (boundedDegreeOptionEquivLeft_3 (hA l)),
        boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (boundedDegreeOptionEquivLeft_3 hB), ?_, ?_⟩
      · exact (aevalEqEvalDerivation c' t ϑ B).trans_ne hHrest
      · exact (congrArg (· * x l) (aevalEqEvalDerivation c' t ϑ B)).trans
          ((hBA l).trans (aevalEqEvalDerivation c' t ϑ (A l)).symm)
    · obtain ⟨hn, hd, hn0Aux, hd0Aux⟩ := hnd f
      obtain ⟨b₁, hb₁, he₁⟩ := aevalEqEvalEval _ hn
      obtain ⟨b₂, hb₂, he₂⟩ := aevalEqEvalEval _ hd
      refine ⟨div_ne_zero hn0Aux hd0Aux, b₁, b₂, hb₁, hb₂, by rw [he₂]; exact mul_ne_zero filter54 hd0Aux, ?_⟩
      rw [he₁, he₂]
      field_simp
    · exact ⟨(hnd f).2.2.2, hDerivationEq_2 _ (hnd f).2.1⟩
    · refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => hx0 _, ?_⟩
      rw [← elimAux_170]
      exact hDerivationEq_2 intermediateFieldAux_8 (boundedDegree (by simp; omega) (boundedDegreeMembership_3 Finset.univ _ fun i _ => boundedDegreeMvPoly _))
    · refine ⟨hNatAbs_2, ?_⟩
      have := hconst (X none + C k) (boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (boundedDegree_6 (boundedDegreeMvPoly none) (boundedDegreeMvPoly_4 (by simpa using hk2Aux))))
      simpa [ev] using this
    · refine ⟨hk0Aux, ?_⟩
      have := hconst (C k) (boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (boundedDegreeMvPoly_4 (g := 1) (by simpa using hk2Aux)))
      simpa [ev] using this
    · refine ⟨hW', ?_⟩
      have := hconst _ (boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (boundedDegreeOptionEquivLeft_3 (polynomialDerivative hW)))
      rwa [aevalEqEvalDerivation] at this
  let F₀ : Finset K := F₁ ∪ F₁.image (·⁻¹)
  have hF₀ : ∀ y ∈ F₀, y ≠ 0 ∧ y⁻¹ ∈ F₀ ∧ ArithSubmodMatrixCond y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact ⟨(hF₁ y h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), (hF₁ y h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact ⟨inv_ne_zero (hF₁ z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz,
        hinv z (hF₁ z hz).2 (hF₁ z hz).1⟩
  have hMemUnionLeftEq_5 : ∀ y ∈ F₁, y ∈ F₀ := fun y hy => Finset.mem_union_left _ hy
  have cardAux_138 : F₀.card ≤ 4 * g + 8 := by
    have h₁ : F₁.card ≤ card ι + card Ψ + card Ψ + 4 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_four))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) ?_) <;> exact Finset.card_image_le.trans (by simp)
    have h₀ : F₀.card ≤ F₁.card + F₁.card := (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega
  let N₂ := 2 * G N₁ + 1 + N₁
  have hWDvdN : NatDegreeBddDegreeCond N₁ W := ⟨hW.1.trans (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith),
    fun j => boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (hW.2 j)⟩
  have hrep : ∀ y : {y // y ∈ F₀}, ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ),
      BddDegA N₂ D ∧ BddDegA N₂ P ∧ derivationAux_2 c' t D ≠ 0 ∧ derivationAux_2 c' t D * y.1 = ev P := by
    intro y
    obtain ⟨b₁, b₂, h₁, h₂, h0, hy⟩ := (hF₀ y.1 y.2).2.2
    obtain ⟨D, P, hD, hP, hD0, poly117⟩ := DegreeDerivativeLtTotalDegreeLeOfTheory.mvPolyDistinct_2
      inverse c' t ϑ maximalIdealVal_2 hWDvdN hEvalDerivationEqZero hminAux h₁ h₂ h0 hy
    exact ⟨D, P, boundedDegree (by omega) hD, hP, hD0, poly117⟩
  choose D P hD hP hD0 poly117 using hrep
  let dl : MvPolynomial (γ ⊕ Fin s) ℤ := ∏ f, D f
  have hValueNeZero_26 : derivationAux_2 c' t dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hD0 f
  let F : Finset K := F₀ ∪ {derivationAux_2 c' t dl, (derivationAux_2 c' t dl)⁻¹}
  have hcasesAux : ∀ y ∈ F, y ∈ F₀ ∨ y = derivationAux_2 c' t dl ∨ y = (derivationAux_2 c' t dl)⁻¹ := fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => by simpa using h
  have hMemUnionLeftEq_2 : ∀ y ∈ F₀, y ∈ F := fun y hy => Finset.mem_union_left _ hy
  have hF0 : ∀ y ∈ F, y ≠ 0 := fun y hy => by
    rcases hcasesAux y hy with h | rfl | rfl
    · exact (hF₀ y h).1
    · exact hValueNeZero_26
    · exact inv_ne_zero hValueNeZero_26
  have hContinuousOnEqBy : ∀ y ∈ F, y⁻¹ ∈ F := fun y hy => by
    rcases hcasesAux y hy with h | rfl | rfl
    · exact hMemUnionLeftEq_2 _ (hF₀ y h).2.1
    · simp [F]
    · simp [F]
  have hcard : F.card ≤ 4 * g + 10 :=
    (Finset.card_union_le _ _).trans (by have := Finset.card_le_two (a := derivationAux_2 c' t dl) (b := (derivationAux_2 c' t dl)⁻¹); omega)
  let N₃ := (2 * F₀.card + 1) * N₂
  have hOneEq_13 : ∀ f : {y // y ∈ F}, ∃ p, BddDegA N₃ p ∧ derivationAux_2 c' t dl * f.1 = ev p := by
    intro f
    rcases hcasesAux f.1 f.2 with h | h | h
    · refine ⟨P ⟨f.1, h⟩ * rename some (∏ f' ∈ Finset.univ.erase ⟨f.1, h⟩, D f'), boundedDegree ?_
        (boundedDegree_3 (hP _) (boundedDegreeRename (boundedDegreeMembership_3 _ _ fun f' _ => hD f') some)), ?_⟩
      · have : (Finset.univ.erase (⟨f.1, h⟩ : {y // y ∈ F₀})).card ≤ F₀.card :=
          (Finset.card_erase_le).trans (by simp)
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [map_mul, ← poly117, aevalEqDerivation, map_prod, map_prod, ← Finset.mul_prod_erase Finset.univ _
          (Finset.mem_univ (⟨f.1, h⟩ : {y // y ∈ F₀}))]
        ring
    · refine ⟨rename some (dl * dl), boundedDegree ?_ (boundedDegreeRename (boundedDegree_3
        (boundedDegreeMembership_3 Finset.univ _ fun f' _ => hD f') (boundedDegreeMembership_3 Finset.univ _ fun f' _ => hD f')) some), ?_⟩
      · simp only [Finset.card_univ, Fintype.card_coe]
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [aevalEqDerivation, h, map_mul]
    · refine ⟨1, honeA N₃, ?_⟩
      rw [h, mul_inv_cancel₀ hValueNeZero_26, map_one]
  choose cAux_6 cAux_7 hOneEq_13 using hOneEq_13
  have subalgebraCondGt_2 : ∀ y ∈ F₁, y ∈ F := fun y hy => hMemUnionLeftEq_2 _ (hMemUnionLeftEq_5 _ hy)
  have hCAux_6 : ∀ {y}, y ∈ F₁ → y⁻¹ ∈ F := fun hy => hContinuousOnEqBy _ (subalgebraCondGt_2 _ hy)
  let Φ := {y // y ∈ F}
  let co : ι → Φ := fun l => ⟨x l, subalgebraCondGt_2 _ (by simp [F₁])⟩
  let sym : Ψ → Φ := fun f => ⟨derivationAux_2 c' x (num f) / derivationAux_2 c' x (den f), subalgebraCondGt_2 _ (by simp [F₁])⟩
  let fderivEq_6 : Ψ → Φ := fun f => ⟨(derivationAux_2 c' x (den f))⁻¹, hCAux_6 (by simp [F₁])⟩
  let pt : Φ := ⟨∏ i, t i, subalgebraCondGt_2 _ (by simp [F₁])⟩
  let mulBd : Φ := ⟨ϑ + k, subalgebraCondGt_2 _ (by simp [F₁])⟩
  let sa' : Φ := ⟨k, subalgebraCondGt_2 _ (by simp [F₁])⟩
  let constantCoeffEqAdd : Φ := ⟨(derivationAux_2 c' t dl)⁻¹, by simp [F]⟩
  let starEq_2 : Φ := ⟨(evalDerivation c' t ϑ (Polynomial.derivative W))⁻¹, hCAux_6 (by simp [F₁])⟩
  let 𝓜 : BinGauss γ s Φ Unit :=
    { dl := dl
      W := W
      el := fun f => optionEquivLeft ℤ _ (cAux_6 f)
      mp := fun _ => 1
      inv := fun f => ⟨f.1⁻¹, hContinuousOnEqBy f.1 f.2⟩
      fr := fun _ i => co (e i)
      root := ()
      par := id
      rk := fun _ => 0
      pos := fun _ => ⟨0, hs⟩
      P := fun _ => 0
      u := fun _ => pt
      u' := fun _ => pt
      primrecGtUnpair2 := fun _ => pt
      monic := ⟨maximalIdealVal_2, fun _ => Polynomial.monic_one⟩
      finrankBound_2 := fun _ => Nat.zero_le _
      finiteDimensionalLePow := rfl
      step := fun β h => absurd (Subsingleton.elim β ()) h }
  have hgen : ∀ f, derivationAux_2 c' t 𝓜.dl * f.1 = evalDerivation c' t ϑ (𝓜.el f) := fun f =>
    (hOneEq_13 f).trans (evalDerivationEqAeval_2 c' t ϑ (cAux_6 f)).symm
  have spec : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      AevalCond_2 (evalEqZero_4 c) c'' → IsUnit (derivationAux_2 c'' T 𝓜.dl) → evalDerivation c'' T Θ 𝓜.W = 0 →
      (∀ f, derivationAux_2 c'' T 𝓜.dl * v' f = evalDerivation c'' T Θ (𝓜.el f)) →
      ∀ H : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ, aeval (elimAux_21 c' t ϑ Subtype.val) H = 0 →
        aeval (elimAux_21 c'' T Θ v') H = 0 := by
    intro S _ c'' T Θ v' hc hu hΘ hvAux H hH
    exact cover K S γ (Fin s) Φ 𝓜.dl W 𝓜.el c' t ϑ Subtype.val c'' T Θ v' maximalIdealVal_2 hminAux hEvalDerivationEqZero hgen
      (fun f hf => derivationEqZero c t hind c'' T hc hf) hu hΘ hvAux H (RingHom.mem_ker.2 hH)
  let ρ : γ ⊕ ι → (γ ⊕ Fin s) ⊕ Option Φ := Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))
  let sm6 : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ :=
    (Polynomial.derivative W).eval₂ (rename (Sum.inl : γ ⊕ Fin s → (γ ⊕ Fin s) ⊕ Option Φ)).toRingHom
      (X (Sum.inr none))
  have hcoord : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      AevalCond_2 (evalEqZero_4 c) c'' → IsUnit (derivationAux_2 c'' T 𝓜.dl) → evalDerivation c'' T Θ 𝓜.W = 0 →
      (∀ f, derivationAux_2 c'' T 𝓜.dl * v' f = evalDerivation c'' T Θ (𝓜.el f)) → ∀ i, v' (co (e i)) = T i := by
    intro S _ c'' T Θ v' hc hu hΘ hvAux i
    have h := spec S c'' T Θ v' hc hu hΘ hvAux (X (Sum.inr (some (co (e i)))) - X (Sum.inl (Sum.inr i)))
      (by simp [elimAux_21, co, t])
    simpa [elimAux_21, sub_eq_zero] using h
  have hdiff : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      AevalCond_2 (evalEqZero_4 c) c'' → IsUnit (derivationAux_2 c'' T 𝓜.dl) → evalDerivation c'' T Θ 𝓜.W = 0 →
      (∀ f, derivationAux_2 c'' T 𝓜.dl * v' f = evalDerivation c'' T Θ (𝓜.el f)) →
      v' starEq_2 * evalDerivation c'' T Θ (Polynomial.derivative W) = 1 := by
    intro S _ c'' T Θ v' hc hu hΘ hvAux
    have h := spec S c'' T Θ v' hc hu hΘ hvAux (X (Sum.inr (some starEq_2)) * sm6 - 1) (by
      rw [map_sub, map_mul, map_one, toRingHomEqEvalDerivation, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hW'))
    rwa [map_sub, map_mul, map_one, toRingHomEqEvalDerivation, aeval_X, sub_eq_zero] at h
  have theoremProved : AevalCondIsUnitCond 𝓜 (evalEqZero_4 c) := by
    intro S _ c'' T Θ v' hc hu hΘ hvAux
    refine ⟨IsUnit.of_mul_eq_one_right _ (hdiff S c'' T Θ v' hc hu hΘ hvAux), fun f => ?_,
      hcoord S c'' T Θ v' hc hu hΘ hvAux, ?_, fun β hβ => absurd (Subsingleton.elim β ()) hβ⟩
    · have h := spec S c'' T Θ v' hc hu hΘ hvAux (X (Sum.inr (some f)) * X (Sum.inr (some (𝓜.inv f))) - 1)
        (by simp [elimAux_21, 𝓜, mul_inv_cancel₀ (hF0 f.1 f.2)])
      simpa [elimAux_21, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ hvAux (X (Sum.inr (some pt)) - ∏ i, X (Sum.inl (Sum.inr i)))
        (by simp [elimAux_21, pt])
      simpa [elimAux_21, sub_eq_zero] using h
  have complete : AevalCondIsUnitCond_2 𝓜 (evalEqZero_4 c) := by
    refine ⟨mulBd, sa', constantCoeffEqAdd, starEq_2, fun S _ c'' T Θ v' hc hu hΘ hvAux => ⟨?_, ?_, hdiff S c'' T Θ v' hc hu hΘ hvAux⟩⟩
    · have h := spec S c'' T Θ v' hc hu hΘ hvAux (X (Sum.inr (some mulBd)) - X (Sum.inr (some sa')) - X (Sum.inr none))
        (by simp [elimAux_21, mulBd, sa'])
      simpa [elimAux_21, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ hvAux (X (Sum.inr (some constantCoeffEqAdd)) * rename Sum.inl dl - 1) (by
        rw [map_sub, map_mul, map_one, derivationEq_30, aeval_X]
        exact sub_eq_zero.2 (inv_mul_cancel₀ hValueNeZero_26))
      rwa [map_sub, map_mul, map_one, derivationEq_30, aeval_X, sub_eq_zero] at h
  have hPowEqMatrix := powBoundAux_50 hG
  have hmono : ∀ b, b ≤ G b := fun b => by have := hPowEqMatrix b; nlinarith
  have hN₁ : N₁ ≤ G g := le_trans (Nat.mul_le_mul_right _ (by norm_num)) (hPowEqMatrix g)
  have h2 : G N₁ ≤ G (G g) := hG.1 hN₁
  have h12 : G g ≤ G (G g) := hmono _
  have h23 : G (G g) ≤ G (G (G g)) := hmono _
  have ltTransPolyEqLt : G (G (G g)) ≤ G^[4] g := hmono _
  have hgy : g ≤ G (G g) := (hmono g).trans h12
  have hlinAux : 6 * g + 11 ≤ G^[4] g :=
    le_trans (addLePow_17 g) ((hPowEqMatrix g).trans (h12.trans (h23.trans ltTransPolyEqLt)))
  have hN₂ : N₂ ≤ 3 * G (G g) + 1 := by show 2 * G N₁ + 1 + N₁ ≤ _; omega
  have hN₃ : N₃ ≤ G^[4] g := by
    have e1 : N₃ ≤ (8 * G (G g) + 17) * (3 * G (G g) + 1) := Nat.mul_le_mul (by omega) hN₂
    have e2 : (8 * G (G g) + 17) * (3 * G (G g) + 1) ≤ 1000 * (G (G g) + 1) ^ 2 := addLePow_24 _
    exact e1.trans (e2.trans ((hPowEqMatrix _).trans ltTransPolyEqLt))
  have bounded : CardBddDegreeCond (G^[4] g) 𝓜 := by
    refine ⟨?_, boundedDegree ((?_ : _ ≤ N₃).trans hN₃) (boundedDegreeMembership_3 Finset.univ _ fun f _ => hD f),
      ⟨hW.1.trans (by omega), fun j => boundedDegree (by omega) (hW.2 j)⟩,
      fun f => optionEquivLeftAux (boundedDegree hN₃ (cAux_7 f)), fun _ => boundedDegreeMvPoly_3 _⟩
    · have hΦ : Fintype.card Φ = F.card := Fintype.card_coe F
      show s + card γ + Fintype.card Φ + card Unit ≤ _
      rw [hΦ, Fintype.card_unit]
      omega
    · simp only [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨Φ, inferInstance, 𝓜, Subtype.val, co, sym, ⟨theoremProved, complete, bounded⟩, rfl,
    ⟨isUnit_iff_ne_zero.2 hValueNeZero_26, hEvalDerivationEqZero, hgen⟩, rfl, ?_⟩
  intro S _ c'' T Θ v' hc ⟨hu, hΘ, hvAux⟩
  refine ⟨funext (hcoord S c'' T Θ v' hc hu hΘ hvAux), fun f => ⟨?_, ?_⟩, fun h hh => ?_⟩
  · have h := spec S c'' T Θ v' hc hu hΘ hvAux (X (Sum.inr (some (fderivEq_6 f))) * rename ρ (den f) - 1) (by
      rw [map_sub, map_mul, map_one, aevalEqDerivation_3, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ (hnd f).2.2.2))
    rw [map_sub, map_mul, map_one, aevalEqDerivation_3, aeval_X, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · have h := spec S c'' T Θ v' hc hu hΘ hvAux (X (Sum.inr (some (sym f))) * rename ρ (den f) - rename ρ (num f)) (by
      rw [map_sub, map_mul, aevalEqDerivation_3, aevalEqDerivation_3, aeval_X]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ (hnd f).2.2.2))
    rwa [map_sub, map_mul, aevalEqDerivation_3, aevalEqDerivation_3, aeval_X, sub_eq_zero] at h
  · have h' := spec S c'' T Θ v' hc hu hΘ hvAux (rename ρ h) (by rw [aevalEqDerivation_3]; exact hh)
    rwa [aevalEqDerivation_3] at h'
end Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
end
end

/- P.M48459 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.WittTaylorExpansion Arithmetic.V.MvPolyPolyRootClsData
  Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst CharZeroPointCond)
open Arithmetic.V.EffectiveLogDerivatives (SubmonoidEtaleCoordinatesIsOpenData)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)
namespace TrailingCoeffNonzeroIffNonzeroTheory
section Point
variable {K F : Type} [Field K] [Field F] (z : PtA K F)
/-- 证明 z.val y = z.φ y。 -/ theorem eval13 (y : z.A) : z.val y = z.φ y := by
  simp [PtA.val]
/-- 证明 z.val 0 = 0。 -/ theorem valEqZero2 : z.val 0 = 0 := by
  simpa using eval13 z 0
/-- 证明 z.val (y * y') = z.val y * z.val y'。 -/ theorem algMap2 {y y' : K} (hy : y ∈ z.A) (hy' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  have h := eval13 z (⟨y, hy⟩ * ⟨y', hy'⟩)
  rw [map_mul, ← eval13, ← eval13] at h
  exact h
variable [Algebra F K] (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
/-- 用结构映射定义 polynomialMvPoly_19。 -/ def polynomialMvPoly_19 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) : MvPolynomial (γ ⊕ σ) ℤ →+* z.A :=
  eval₂Hom (Int.castRingHom z.A) (Sum.elim (fun k => ⟨algebraMap F K (c k), (hF _).1⟩) fun i => ⟨u i, hu i⟩)
/-- 用结构映射定义 mvPolyAux_443。 -/ def mvPolyAux_443 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) : MvPolynomial σ F →+* z.A :=
  eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hF f).1) fun i => ⟨u i, hu i⟩
include hF
/-- 给出 comp 的计算公式。 -/ theorem subtypeEqDerivation {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (polynomialMvPoly_19 z hF c u hu) = derivationAux_2 (algebraMap F K ∘ c) u := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [polynomialMvPoly_19, derivationAux_2]
  · rintro (k | i) <;> simp [polynomialMvPoly_19, derivationAux_2]
/-- 化简左端为 derivationAux_2 c (z.val ∘ u)。 -/ theorem derivationEq_33 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (polynomialMvPoly_19 z hF c u hu) = derivationAux_2 c (z.val ∘ u) := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [polynomialMvPoly_19, derivationAux_2]
  · rintro (k | i)
    · simp only [polynomialMvPoly_19, RingHom.comp_apply, derivationAux_2, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [← eval13]
      exact (hF _).2
    · simp only [polynomialMvPoly_19, RingHom.comp_apply, derivationAux_2, coe_eval₂Hom, eval₂_X, Sum.elim_inr, Function.comp_apply]
      rw [← eval13]
/-- 化简左端为 (aeval u).toRingHom。 -/ theorem subtypeEqAeval_2 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (mvPolyAux_443 z hF u hu) = (aeval u).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f; simp [mvPolyAux_443]
  · intro i; simp [mvPolyAux_443]
/-- 给出 z.φ.comp (mvPolyAux_443 z hF u hu) 的等价表达式。 -/ theorem mvPolyEqAeval_16 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (mvPolyAux_443 z hF u hu) = (aeval (z.val ∘ u)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f
    simp only [mvPolyAux_443, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← eval13]
    exact (hF f).2
  · intro i
    simp only [mvPolyAux_443, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      aeval_X, Function.comp_apply]
    rw [← eval13]
/-- 证明所列各项结构映射条件。 -/ theorem derivationEq_31 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    derivationAux_2 (algebraMap F K ∘ c) u P ∈ z.A ∧ z.val (derivationAux_2 (algebraMap F K ∘ c) u P) = derivationAux_2 c (z.val ∘ u) P := by
  have e1 : derivationAux_2 (algebraMap F K ∘ c) u P = (polynomialMvPoly_19 z hF c u hu P : K) :=
    (RingHom.congr_fun (subtypeEqDerivation z hF c u hu) P).symm
  refine ⟨e1 ▸ (polynomialMvPoly_19 z hF c u hu P).2, ?_⟩
  rw [e1, eval13, ← RingHom.comp_apply, derivationEq_33 z hF c u hu]
/-- 证明所列各项结构映射条件。 -/ theorem algebraMapEq_111 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) {Θ : K} (hΘ : Θ ∈ z.A)
    (q : Polynomial (MvPolynomial (γ ⊕ σ) ℤ)) :
    evalDerivation (algebraMap F K ∘ c) u Θ q ∈ z.A ∧
      z.val (evalDerivation (algebraMap F K ∘ c) u Θ q) = evalDerivation c (z.val ∘ u) (z.val Θ) q := by
  let ψ := Polynomial.eval₂RingHom (polynomialMvPoly_19 z hF c u hu) ⟨Θ, hΘ⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (derivationAux_2 (algebraMap F K ∘ c) u) Θ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← subtypeEqDerivation z hF c u hu]
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (derivationAux_2 c (z.val ∘ u)) (z.val Θ) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← derivationEq_33 z hF c u hu]
    · simp [ψ, eval13 z ⟨Θ, hΘ⟩]
  have e1 : evalDerivation (algebraMap F K ∘ c) u Θ q = (ψ q : K) := (RingHom.congr_fun h1 q).symm
  refine ⟨e1 ▸ (ψ q).2, ?_⟩
  rw [e1, eval13, ← RingHom.comp_apply, h2]
  rfl
/-- 证明 R.eval₂ (aeval u).toRingHom y ∈ z.A 等条件。 -/ theorem evalEq_87 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) {y : K} (hy : y ∈ z.A)
    (R : Polynomial (MvPolynomial σ F)) :
    R.eval₂ (aeval u).toRingHom y ∈ z.A ∧
      z.val (R.eval₂ (aeval u).toRingHom y) = R.eval₂ (aeval (z.val ∘ u)).toRingHom (z.val y) := by
  let ψ := Polynomial.eval₂RingHom (mvPolyAux_443 z hF u hu) ⟨y, hy⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (aeval u).toRingHom y := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (subtypeEqAeval_2 z hF u hu) p
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (aeval (z.val ∘ u)).toRingHom (z.val y) := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (mvPolyEqAeval_16 z hF u hu) p
    · simp [ψ, eval13 z ⟨y, hy⟩]
  have e1 : R.eval₂ (aeval u).toRingHom y = (ψ R : K) := (RingHom.congr_fun h1 R).symm
  refine ⟨e1 ▸ (ψ R).2, ?_⟩
  rw [e1, eval13, ← RingHom.comp_apply, h2]
  rfl
end Point
section cardinalAux_3
variable {γ σ F : Type} [Field F]
/-- 给出 derivationAux_2 c x P 的等价表达式。 -/ theorem derivationEqAeval {S : Type} [CommRing S] (c : γ → S) (x : σ → S) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    derivationAux_2 c x P = aeval (Sum.elim c x) P := by
  rw [derivationAux_2, aeval_def, algebraMap_int_eq]
  rfl
/-- 化简左端为 derivationAux_2 (c ∘ j) x P。 -/ theorem derivationEq_22 {γ' S : Type} [CommRing S] (j : γ → γ') (c : γ' → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) : derivationAux_2 c x (rename (Sum.map j id) P) = derivationAux_2 (c ∘ j) x P := by
  rw [derivationEqAeval, derivationEqAeval, aeval_rename, Sum.elim_comp_map]
  rfl
/-- 给出 aeval u (subst c P) 的等价表达式。 -/ theorem aevalEq_15 {L : Type} [CommRing L] [Algebra F L] (c : γ → F) (u : σ → L) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = derivationAux_2 (algebraMap F L ∘ c) u P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [subst, derivationAux_2]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp [derivationAux_2]
/-- 证明 aeval u (subst c P) = derivationAux_2 c u P。 -/ theorem aevalEqDerivation_4 (c : γ → F) (u : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = derivationAux_2 c u P :=
  aevalEq_15 c u P
/-- 给出 subst (algebraMap F K ∘ c) P 的等价表达式。 -/ theorem algebraMapEqMvPoly {K : Type} [Field K] [Algebra F K] (c : γ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (algebraMap F K ∘ c) P = MvPolynomial.map (algebraMap F K) (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, eq_intCast, map_intCast]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp
/-- 证明条件 AevalPderivCond。 -/ theorem pderivMapMvPolyGt {ι K : Type} [Fintype ι] [Field K] [Algebra F K] (T : Finset ι) (c : γ → F)
    (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K)
    (h : AevalPderivCond T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x) : AevalPderivCond T (fun i => subst c (ρ i)) x := by
  simpa only [AevalPderivCond, algebraMapEqMvPoly, pderiv_map, MvPolynomial.aeval_map_algebraMap] using h
end cardinalAux_3
section relationAux_2
variable {γ ι F : Type} [Field F] {s : ℕ} (e : Fin s ↪ ι)
/-- 取值为 (Finset.mem_map.1 t.2).choose。 -/ def index (t : Finset.univ.map e) : Fin s := (Finset.mem_map.1 t.2).choose
/-- 证明 e (index e t) = t。 -/ theorem indexEqT (t : Finset.univ.map e) : e (index e t) = t := (Finset.mem_map.1 t.2).choose_spec.2
/-- 由 elim 构造 zMod8。 -/ def zMod8 : γ ⊕ Option (Finset.univ.map e) → Option (γ ⊕ Fin s) :=
  Sum.elim (fun k => some (.inl k)) fun o => o.elim none fun t => some (.inr (index e t))
/-- 用多项式取值定义 mvPolyToSumCoordinateRing。 -/ def mvPolyToSumCoordinateRing {σ : Type} (c : γ → F) : MvPolynomial (γ ⊕ σ) ℤ →+* MvPolynomial σ F :=
  (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom
/-- 用剩余类定义 polyMvP13。 -/ def polyMvP13 (c : γ → F) (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) :
    Polynomial (MvPolynomial (Fin s) F) :=
  (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (zMod8 e) P)).map (mvPolyToSumCoordinateRing c)
/-- 给出代入值的等价表达式。 -/ theorem aevalEqEval_24 {L : Type} [CommRing L] [Algebra F L] (c : γ → F)
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (y : L) (w : Fin s → L) :
    aeval (fun o => o.elim y fun t => w (index e t)) (subst c P) = (polyMvP13 e c P).eval₂ (aeval w).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, polyMvP13, eq_intCast]
    rw [← Polynomial.coe_eval₂RingHom]
    simp only [map_intCast, Polynomial.map_intCast]
  | add p q hp hq =>
    simp only [subst, map_add, Polynomial.map_add, Polynomial.eval₂_add, polyMvP13] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, polyMvP13] at hp ⊢
    rw [hp]
    congr 1
    rcases n with k | _ | t
    · simp [zMod8, mvPolyToSumCoordinateRing, optionEquivLeft_X_some]
    · simp [zMod8, mvPolyToSumCoordinateRing, optionEquivLeft_X_none]
    · simp [zMod8, mvPolyToSumCoordinateRing, optionEquivLeft_X_some]
end relationAux_2
section Relation
variable {γ ι K F : Type} [Field K] [Field F] [NumberField F] [Algebra F K] [Fintype γ] {s : ℕ}
/-- 证明条件 MvPolyAevalCond_2 d' r' t。 -/ theorem arithmeticOne {σ : Type} {d d' : ℕ} {r r' : ℝ} {t : σ → F} (h : MvPolyAevalCond_2 d r t) (hd : d ≤ d')
    (hr : r ≤ r') : MvPolyAevalCond_2 d' r' t :=
  let ⟨H, h0, hdegAux, hc, hvAux⟩ := h
  ⟨H, h0, hdegAux.trans hd, fun α => (hc α).trans hr, hvAux⟩
/-- 证明条件 MvPolyAevalCond_2。 -/ theorem filterUniv (relation : NumFieldMvPolyCond_13) (z : PtA K F)
    (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) (e : Fin s ↪ ι) (c : γ → F) {g : ℕ}
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (hP : BddDegA g P) (hP0 : subst c P ≠ 0) (x' : ι → K)
    (x : ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) {y : K} (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hyv : z.val y = 0) (hrel : aeval (fun o => o.elim y fun t => x' t) (subst c P) = 0) :
    MvPolyAevalCond_2 g ((g + 1) * (1 + ∑ k, ht (c k))) (x ∘ e) := by
  classical
  set WinWt := polyMvP13 e c P with hPf
  have hw : (fun o : Option (Finset.univ.map e) => o.elim y fun t => (x' ∘ e) (index e t)) =
      fun o => o.elim y fun t => x' t := by
    funext o
    cases o with
    | none => rfl
    | some t => simp [indexEqT]
  have hgen : WinWt.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hPf, ← aevalEqEval_24, hw]
    exact hrel
  have hNeA : WinWt ≠ 0 := by
    intro h0
    apply hP0
    have h1 := aevalEqEval_24 e c P (L := MvPolynomial (Option (Finset.univ.map e)) F) (X none)
      (fun i => X (some ⟨e i, Finset.mem_map_of_mem e (Finset.mem_univ i)⟩))
    have hX : (fun o : Option (Finset.univ.map e) => o.elim (X none) fun t =>
        (X (some ⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩) :
          MvPolynomial (Option (Finset.univ.map e)) F)) = X := by
      funext o
      cases o with
      | none => rfl
      | some t =>
        have ht : (⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩ : Finset.univ.map e) = t :=
          Subtype.ext (indexEqT e t)
        simp only [Option.elim_some, ht]
    rw [hX, aeval_X_left_apply] at h1
    rw [h1, ← hPf, h0, Polynomial.eval₂_zero]
  set k := WinWt.natTrailingDegree with hk
  obtain ⟨R, hR⟩ : Polynomial.X ^ k ∣ WinWt :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hk0Aux : WinWt.coeff k ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hNeA
  have hR0Aux : R.coeff 0 = WinWt.coeff k := by
    have h := Polynomial.coeff_X_pow_mul R k 0
    rw [zero_add] at h
    rw [hR, h]
  have hEvalEq_29 : R.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hR, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hgen
    exact (mul_eq_zero.mp hgen).resolve_left (pow_ne_zero _ hy0)
  obtain ⟨-, hvalAux⟩ := evalEq_87 z hF (x' ∘ e) (fun i => (hx _).1) hy R
  have hxe : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  rw [hEvalEq_29, valEqZero2, hxe, hyv, Polynomial.eval₂_at_zero, hR0Aux] at hvalAux
  set q := (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (zMod8 e) P)).coeff k
  have hq : WinWt.coeff k = subst c q := Polynomial.coeff_map _ _
  refine relation g s F γ c q (x ∘ e) ((optionEquivLeftAux (boundedDegreeRename hP _)).2 k) ?_ ?_
  · rw [← hq]
    exact hk0Aux
  · rw [← hq]
    simpa using hvalAux.symm
end Relation
section Bounds
variable {a : ℕ} {G : ℕ → ℕ}
/-- 证明 (a + b + 2) ^ 3 ≤ G b。 -/ theorem powBoundAux_279 (hG : MonotoneCond a G) (b : ℕ) : (a + b + 2) ^ 3 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticAux
  exact Nat.pow_le_pow_right (by omega)
    (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))
/-- 证明 a + b + 2 ≤ G b。 -/ theorem addBound_9 (hG : MonotoneCond a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by norm_num) _) (powBoundAux_279 hG b)
/-- 归纳得 b ≤ G^[n] b。 -/ theorem bLePow (hG : MonotoneCond a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((addBound_9 hG _).trans' (by omega))
/-- 证明 G^[i] b ≤ G^[j] b'。 -/ theorem powBoundAux_6 (hG : MonotoneCond a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  refine (Monotone.iterate hG.1 i hb).trans ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact Monotone.iterate hG.1 i (bLePow hG d b')
/-- 证明 A * (1 + B * B) ≤ G M。 -/ theorem addBound_178 (hG : MonotoneCond a G) {A B M : ℕ} (hA : A ≤ M + 1) (hB : B ≤ M) : A * (1 + B * B) ≤ G M := by
  refine le_trans ?_ (powBoundAux_279 hG M)
  have h1 : A * (1 + B * B) ≤ (M + 1) * (1 + M * M) := Nat.mul_le_mul hA (by nlinarith)
  refine h1.trans (le_trans ?_ (Nat.pow_le_pow_left (by omega : M + 2 ≤ a + M + 2) 3))
  ring_nf
  nlinarith
/-- 证明 A * (1 + C + Y) ≤ M * (1 + S + Y)。 -/ theorem addBd102 {A B M : ℕ} {S C Y : ℝ} (hS : 0 ≤ S) (hY : 0 ≤ Y) (hC : C ≤ B * (B * (1 + S)))
    (hM : A * (1 + B * B) ≤ M) : A * (1 + C + Y) ≤ M * (1 + S + Y) := by
  have hM' : (A : ℝ) * (1 + B * B) ≤ M := by exact_mod_cast hM
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have h0 : 0 ≤ (A : ℝ) * (S + B * B * Y) := by positivity
  calc (A : ℝ) * (1 + C + Y) ≤ A * (1 + B * (B * (1 + S)) + Y) := by gcongr
    _ ≤ A * (1 + B * B) * (1 + S + Y) := by nlinarith
    _ ≤ M * (1 + S + Y) := mul_le_mul_of_nonneg_right hM' (by positivity)
end Bounds
section Model
variable {F : Type} [Field F]
/-- 证明外层次数与各系数的规模界。 -/ theorem boundedDegree_7 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : NatDegreeBddDegreeCond g q) : NatDegreeBddDegreeCond g' q :=
  ⟨hq.1.trans h, fun k => boundedDegree h (hq.2 k)⟩
/-- 证明条件 IsAdmissible g' 𝓜 I。 -/ theorem isAdmissibleAux_4 {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : BinGauss γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : g ≤ g') (hvAux : IsAdmissible g 𝓜 I) : IsAdmissible g' 𝓜 I :=
  ⟨hvAux.1, hvAux.2.1, hvAux.2.2.1.trans h, boundedDegree h hvAux.2.2.2.1, boundedDegree_7 h hvAux.2.2.2.2.1,
    fun f => boundedDegree_7 h (hvAux.2.2.2.2.2.1 f), fun β => boundedDegree h (hvAux.2.2.2.2.2.2 β)⟩
/-- 证明 ht y 非负。 -/ theorem valueNonneg_54 [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSizeElim {γ ι : Type} {s N : ℕ} (c : γ → F) (x : ι → F) (e : Fin s ↪ ι)
    (θ : MvPolynomial (γ ⊕ ι) ℤ) (el : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (dl : MvPolynomial (γ ⊕ Fin s) ℤ)
    (hθ : BddDegA N θ) (hOneEq_13 : NatDegreeBddDegreeCond N el) (hdl : BddDegA N dl) {v : F} (hD : derivationAux_2 c (x ∘ e) dl ≠ 0)
    (hvAux : derivationAux_2 c (x ∘ e) dl * v = evalDerivation c (x ∘ e) (derivationAux_2 c x θ) el) :
    QuotOfSize ((N + 1) ^ 2) (Sum.elim c x) v := by
  have hEval4 : ∀ P : MvPolynomial (γ ⊕ Fin s) ℤ,
      aeval (Sum.elim c x) (rename (Sum.map id e) P) = derivationAux_2 c (x ∘ e) P := by
    intro P
    rw [aeval_rename, derivationEqAeval, Sum.elim_comp_map]
    rfl
  have hcomp : (aeval (Sum.elim c x)).toRingHom.comp (rename (Sum.map id e)).toRingHom = derivationAux_2 c (x ∘ e) :=
    RingHom.ext fun P => by simpa using hEval4 P
  have hdegAux := hOneEq_13.1
  refine ⟨el.eval₂ (rename (Sum.map id e)).toRingHom θ, rename (Sum.map id e) dl, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]
    refine boundedDegree ?_ (boundedDegreeMembership_2 _ _ fun i hi =>
      boundedDegree (?_ : N + i * N ≤ N + N * N) (boundedDegree_3 (boundedDegreeRename (hOneEq_13.2 i) _) (boundedDegree_4 hθ i)))
    · rw [Finset.card_range]
      nlinarith
    · have := Finset.mem_range.1 hi
      have : i ≤ N := by omega
      nlinarith
  · exact boundedDegree (by nlinarith) (boundedDegreeRename hdl _)
  · rw [hEval4]
    exact hD
  · rw [hEval4, hvAux]
    unfold evalDerivation
    change _ = (aeval (Sum.elim c x)).toRingHom (el.eval₂ _ θ)
    rw [Polynomial.hom_eval₂, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← derivationEqAeval]
end Model
end TrailingCoeffNonzeroIffNonzeroTheory
end Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.WittTaylorExpansion Arithmetic.V.MvPolyPolyRootClsData Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond
  Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst CharZeroPointCond)
open Fintype (card)
/-- 证明条件 ArithCond_21。 -/ theorem hliftHcover (specIdentity : NumFieldMvPolyCond_25) (relation : NumFieldMvPolyCond_13) (model : MonotoneCondCond_2) :
    ArithCond_21 := by
  intro hlift transcendentalAlgebraMap_9 hcover a G G' hstepA hquot hetale hgen hinv g s F γ ι Ψ _ _ _ _ _ c e ρ num den x hs hι hliftHcover_2 hρ
    het hx0 hnd
  obtain ⟨hcastAux, h9Aux⟩ := hstepA
  obtain ⟨K, _, _, x', z, hloc, hF, hx, hEmptyGtFinrank, hind⟩ := specIdentity hlift F γ ι s c e ρ x het
  have hRelation := pderivMapMvPolyGt _ c ρ x' hEmptyGtFinrank
  obtain ⟨γ', _, c', j, θ, W, B, A, hAddBound_21, hθ, hW, hB, hA, hmonAux, hrestA⟩ :=
    hgen g s F K γ ι c e ρ x' hι (by omega) hρ hRelation hind
  dsimp only at hrestA
  obtain ⟨hEvalDerivationEqZero, hminAux, hHrest, hBA⟩ := hrestA
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hx l).1
  have hvx : z.val ∘ x' = x := funext fun l => (hx l).2
  have hRelation_2 : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  have hspec : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, derivationAux_2 (algebraMap F K ∘ c) x' P ∈ z.A ∧
      z.val (derivationAux_2 (algebraMap F K ∘ c) x' P) = derivationAux_2 c x P := by
    intro P
    have h := derivationEq_31 z hF c x' hxA P
    rwa [hvx] at h
  have hEval4 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ,
      derivationAux_2 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) = derivationAux_2 (algebraMap F K ∘ c) x' P := by
    intro P
    rw [derivationEq_22, Function.comp_assoc, hAddBound_21.1]
  have hNeA : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, derivationAux_2 c x P ≠ 0 →
      derivationAux_2 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) ≠ 0 := by
    intro P hP h0
    rw [hEval4] at h0
    apply hP
    rw [← (hspec P).2, h0, valEqZero2]
  have hMulNeZeroDistinct : ∀ l, x' l ≠ 0 := fun l h0 => hx0 l (by rw [← (hx l).2, h0, valEqZero2])
  set g₁ := G g + a + g with hg₁
  have hFAux := addBound_9 hcastAux g
  have hHmonoEq : g₁ ≤ G^[2] g := by
    have h := powBoundAux_279 hcastAux (G g)
    have h2 : 2 ≤ a + G g + 2 := by omega
    have h3 : 2 * (a + G g + 2) ≤ (a + G g + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right _ (le_trans h2 (Nat.le_mul_of_pos_right _ (by omega)))
    rw [show G^[2] g = G (G g) from rfl]
    omega
  have hcard : card γ' + card ι + card Ψ ≤ g₁ := by
    have := hAddBound_21.2.1
    omega
  obtain ⟨Φ, _, 𝓜, matrixVandermondeEq, co, sym, hSymHuniv_2, -, hptAux, hSymHuniv, huniv⟩ := model transcendentalAlgebraMap_9 hcover a G hcastAux hinv g₁ s F K γ' ι Ψ
    c' e x' θ W B A (fun f => rename (Sum.map j id) (num f)) (fun f => rename (Sum.map j id) (den f)) hs hcard
    (boundedDegree (by omega) hθ) (boundedDegree_7 (by omega) hW) (boundedDegree_7 (by omega) hB)
    (fun l => boundedDegree_7 (by omega) (hA l)) hmonAux hind hMulNeZeroDistinct
    (fun f => ⟨boundedDegree (by omega) (boundedDegreeRename (hnd f).1 _),
      boundedDegree (by omega) (boundedDegreeRename (hnd f).2.1 _), hNeA _ (hnd f).2.2.1, hNeA _ (hnd f).2.2.2⟩)
    hEvalDerivationEqZero hminAux hHrest hBA
  set N := G^[4] g₁ with hN
  have hPowEqLeTrans_9 : N ≤ G^[6] g := by
    rw [hN, show G^[6] g = G^[4] (G^[2] g) from (Function.iterate_add_apply G 4 2 g)]
    exact powBoundAux_6 hcastAux le_rfl hHmonoEq
  have hitAux : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi => (powBoundAux_6 hcastAux hi le_rfl).trans (h9Aux g)
  have encodeAux_9 : G g ≤ N := by
    have h := powBoundAux_6 hcastAux (i := 1) (j := 4) (by norm_num) (show g ≤ g₁ by omega)
    rw [Function.iterate_one] at h
    exact h
  have coefficientNormAux_5 : G (G^[6] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G 6 g]
    exact hitAux 7 (by omega)
  have hS : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ => valueNonneg_54 (c k)
  have hC : ∑ k, ht (c' k) ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) := by
    calc ∑ k, ht (c' k) ≤ ∑ _k : γ', (G g : ℝ) * (1 + ∑ k, ht (c k)) :=
          Finset.sum_le_sum fun k _ => hAddBound_21.2.2 k
      _ = card γ' * ((G g : ℝ) * (1 + ∑ k, ht (c k))) := by simp [Finset.card_univ]
      _ ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hAddBound_21.2.1) (by positivity)
  by_cases hDl : derivationAux_2 c' (x ∘ e) 𝓜.dl = 0
  · left
    have hsub : subst c' 𝓜.dl ≠ 0 := by
      intro h0
      apply hptAux.1.ne_zero
      rw [← aevalEq_15, h0, map_zero]
    have hvan : aeval (x ∘ e) (subst c' 𝓜.dl) = 0 := by
      rw [aevalEqDerivation_4]
      exact hDl
    have hrel := relation N s F γ' c' 𝓜.dl (x ∘ e) hSymHuniv_2.2.2.2.1 hsub hvan
    have hM : (N + 1) * (1 + G g * G g) ≤ G' g :=
      (addBound_178 hcastAux (by omega) (encodeAux_9.trans hPowEqLeTrans_9)).trans coefficientNormAux_5
    refine arithmeticOne hrel (hPowEqLeTrans_9.trans (hitAux 6 (by omega))) ?_
    have := addBd102 (Y := 0) hS le_rfl hC hM
    simpa using this
  have hPowEqHmono : G g ≤ G' g := by
    have h := hitAux 1 (by omega)
    rwa [Function.iterate_one] at h
  by_cases hBddDegreeEq_9 : ∃ h : MvPolynomial (γ ⊕ ι) ℤ, BddDegA g h ∧ derivationAux_2 c x h = 0 ∧
      derivationAux_2 (algebraMap F K ∘ c) x' h ≠ 0
  · left
    obtain ⟨h, hh, listHeightLog, hh'⟩ := hBddDegreeEq_9
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨P, hP, hP0, hMvPolyEq_21⟩ := hetale g F K γ ι c (Finset.univ.map e) ρ h x' (by omega) hρ hh hRelation
    rw [aevalEq_15 c x' h] at hMvPolyEq_21
    have hrel := filterUniv relation z hF e c P hP hP0 x' x hx (hspec h).1 hh'
      (by rw [(hspec h).2, listHeightLog]) hMvPolyEq_21
    have h2 : G g + 1 ≤ G' g := le_trans (show G g + 1 ≤ G (G g) by have := addBound_9 hcastAux (G g); omega)
      (hitAux 2 (by omega))
    refine arithmeticOne hrel hPowEqHmono (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (by positivity))
  · right
    push Not at hBddDegreeEq_9
    obtain ⟨hDmem, hAevalEq_31⟩ := derivationEq_31 z hF c' (x' ∘ e) (fun i => hxA _) 𝓜.dl
    rw [hRelation_2] at hAevalEq_31
    obtain ⟨hRingKrullDim, hDerivationEq_21⟩ := derivationEq_31 z hF c' x' hxA θ
    rw [hvx] at hDerivationEq_21
    have hValEq_4 : ∀ f, matrixVandermondeEq f ∈ z.A ∧
        derivationAux_2 c' (x ∘ e) 𝓜.dl * z.val (matrixVandermondeEq f) = evalDerivation c' (x ∘ e) (derivationAux_2 c' x θ) (𝓜.el f) := by
      intro f
      obtain ⟨hEmem, hEval⟩ := algebraMapEq_111 z hF c' (x' ∘ e) (fun i => hxA _) hRingKrullDim (𝓜.el f)
      rw [hRelation_2, hDerivationEq_21] at hEval
      have hinv : (derivationAux_2 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ ∈ z.A :=
        hloc _ hDmem (by rw [hAevalEq_31]; exact hDl)
      have hmem : matrixVandermondeEq f ∈ z.A := by
        have h := hptAux.2.2 f
        have hq : matrixVandermondeEq f = (derivationAux_2 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ *
            evalDerivation (algebraMap F K ∘ c') (x' ∘ e) (derivationAux_2 (algebraMap F K ∘ c') x' θ) (𝓜.el f) := by
          rw [← h, inv_mul_cancel_left₀ hptAux.1.ne_zero]
        rw [hq]
        exact z.A.mul_mem hinv hEmem
      refine ⟨hmem, ?_⟩
      rw [← hAevalEq_31, ← algMap2 z hDmem hmem, hptAux.2.2 f, hEval]
    have hWx : evalDerivation c' (x ∘ e) (derivationAux_2 c' x θ) 𝓜.W = 0 := by
      obtain ⟨-, hOrder⟩ := algebraMapEq_111 z hF c' (x' ∘ e) (fun i => hxA _) hRingKrullDim 𝓜.W
      rw [hRelation_2, hDerivationEq_21, hptAux.2.1, valEqZero2] at hOrder
      exact hOrder.symm
    refine ⟨γ', Φ, inferInstance, inferInstance, 𝓜, c', j, derivationAux_2 c' x θ, fun f => z.val (matrixVandermondeEq f), co, sym,
      ⟨hAddBound_21.1, hAddBound_21.2.1.trans hPowEqHmono, fun k => (hAddBound_21.2.2 k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hPowEqHmono) (by positivity))⟩,
      isAdmissibleAux_4 (hPowEqLeTrans_9.trans (hitAux 6 (by omega))) hSymHuniv_2, ⟨isUnit_iff_ne_zero.mpr hDl, hWx, fun f => (hValEq_4 f).2⟩,
      ?_, ?_, ?_⟩
    · funext l
      simp only [Function.comp_apply]
      rw [show matrixVandermondeEq (co l) = x' l from congrFun hSymHuniv l, (hx l).2]
    · intro f
      have hq := quotOfSizeElim c' x e θ (𝓜.el f) 𝓜.dl (boundedDegree encodeAux_9 hθ) (hSymHuniv_2.2.2.2.2.2.1 f)
        hSymHuniv_2.2.2.2.1 hDl (hValEq_4 f).2
      have hRkE := hquot ((N + 1) ^ 2) F (γ' ⊕ ι) (Sum.elim c' x) _ hq
      rw [Fintype.sum_sum_type] at hRkE
      simp only [Sum.elim_inl, Sum.elim_inr] at hRkE
      have hsq : (N + 1) ^ 2 ≤ G N := by
        refine le_trans ?_ (powBoundAux_279 hcastAux N)
        calc (N + 1) ^ 2 ≤ (a + N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (a + N + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hY : G ((N + 1) ^ 2) ≤ G^[8] g := by
        have h := powBoundAux_6 hcastAux (i := 2) (j := 2) le_rfl hPowEqLeTrans_9
        rw [← Function.iterate_add_apply] at h
        exact le_trans (hcastAux.1 hsq) h
      have hMap_15 : G g ≤ G^[8] g := by
        have h := powBoundAux_6 hcastAux (i := 1) (j := 8) (by norm_num) (le_refl g)
        rwa [Function.iterate_one] at h
      have frameAux_17 : G (G^[8] g) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G 8 g]
        exact h9Aux g
      have hM : G ((N + 1) ^ 2) * (1 + G g * G g) ≤ G' g :=
        (addBound_178 hcastAux (by omega) hMap_15).trans frameAux_17
      have hX : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg fun l _ => valueNonneg_54 _
      rw [← add_assoc] at hRkE
      exact hRkE.trans (addBd102 hS hX hC hM)
    · intro S _ c'' T Θ v' hsatAux hpt'
      obtain ⟨h1, h2, h3⟩ := huniv S c'' T Θ v' hsatAux hpt'
      refine ⟨h1, fun f => ?_, fun h hh listHeightLog => ?_⟩
      · simpa only [derivationEq_22] using h2 f
      · have h4 := h3 (rename (Sum.map j id) h) (by rw [hEval4]; exact hBddDegreeEq_9 h hh listHeightLog)
        rwa [derivationEq_22] at h4
end Arithmetic.V.SubIffFam
end
end

/- P.M73769 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm Module Height
/-- 给出 logHeight₁ (algebraMap F L x) 的等价表达式。 -/ private lemma logHeightEqFinrank (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (x : F) :
    logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
  have periodPair : (fun k => algebraMap F L (![x, 1] k)) = ![algebraMap F L x, 1] := by
    funext k
    fin_cases k <;> simp
  have hmul : mulHeight₁ (algebraMap F L x) = mulHeight₁ x ^ finrank F L := by
    rw [mulHeight₁_eq_mulHeight, mulHeight₁_eq_mulHeight, ← periodPair,
      Arithmetic.Roth.Subspace.heightEq]
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, hmul, Real.log_pow]
/-- 证明 ht (algebraMap F L x) = ht x。 -/ private lemma algebraMapEq_142 (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (x : F) : ht (algebraMap F L x) = ht x := by
  have _ : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hSubmodLeM : (0 : ℝ) < finrank F L := by exact_mod_cast finrank_pos
  have hdegAux : (finrank ℚ L : ℝ) = finrank ℚ F * finrank F L := by
    exact_mod_cast (finrank_mul_finrank ℚ F L).symm
  unfold ht
  rw [logHeightEqFinrank, hdegAux]
  field_simp
/-- 证明 ht x 非负。 -/ private lemma valueNonneg_54 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 证明 ht (0 : F) = 0。 -/ private lemma valueEqZero_381 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, logHeight₁_zero]
/-- 证明 d 所需的性质。 -/ private lemma dEq_6 {B : ℕ} : ∀ {n : ℕ} (d d' : Fin n → ℕ), (∀ j, d j < B) → (∀ j, d' j < B) →
    ∑ j, d j * B ^ (j : ℕ) = ∑ j, d' j * B ^ (j : ℕ) → d = d'
  | 0, _, _, _, _, _ => funext fun j => j.elim0
  | n + 1, d, d', hd, hd', hs => by
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hd 0)
    have split : ∀ e : Fin (n + 1) → ℕ, ∑ j, e j * B ^ (j : ℕ) = e 0 + B * ∑ j : Fin n, e j.succ * B ^ (j : ℕ) := by
      intro e
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [split, split] at hs
    have h0 : d 0 = d' 0 := by
      have := congrArg (· % B) hs
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0), Nat.mod_eq_of_lt (hd' 0)] at this
      exact this
    have hS := Nat.eq_of_mul_eq_mul_left hB (by omega : B * ∑ j : Fin n, d j.succ * B ^ (j : ℕ) =
      B * ∑ j : Fin n, d' j.succ * B ^ (j : ℕ))
    have ih := dEq_6 (fun j => d j.succ) (fun j => d' j.succ) (fun j => hd _) (fun j => hd' _) hS
    funext j
    exact Fin.cases h0 (fun j => congrFun ih j) j
/-- 证明关于有限和的条件。 -/ private lemma sumLtPow {B : ℕ} : ∀ {n : ℕ} (d : Fin n → ℕ), (∀ j, d j < B) → ∑ j, d j * B ^ (j : ℕ) < B ^ n
  | 0, _, _ => by simp
  | n + 1, d, hd => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    have e1 : ∑ j : Fin n, d j.succ * (B * B ^ (j : ℕ)) = B * ∑ j : Fin n, d j.succ * B ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    have ih := Nat.mul_le_mul_left B (Nat.succ_le_of_lt (sumLtPow (fun j => d j.succ) (fun j => hd _)))
    have := hd 0
    rw [Nat.mul_succ] at ih
    omega
section Substitution
variable {F ι : Type} [Field F] [Fintype ι]
/-- 用有限和定义 equivFinAux_4。 -/ private def equivFinAux_4 (g : ℕ) (m : ι →₀ ℕ) : ℕ := ∑ i, m i * (g + 1) ^ (Fintype.equivFin ι i : ℕ)
/-- 用代入值定义 suppLeCard。 -/ private def suppLeCard (g : ℕ) : MvPolynomial ι F →ₐ[F] Polynomial F :=
  aeval fun i => Polynomial.X ^ ((g + 1) ^ (Fintype.equivFin ι i : ℕ))
/-- 给出 suppLeCard g (monomial m c) 的等价表达式。 -/ private lemma mvPolyEqPoly_7 (g : ℕ) (m : ι →₀ ℕ) (c : F) :
    suppLeCard g (monomial m c) = Polynomial.C c * Polynomial.X ^ equivFinAux_4 g m := by
  rw [suppLeCard, aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, equivFinAux_4]
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
/-- 证明关于系数的条件。 -/ private lemma coeffEqSupport_5 (g : ℕ) (Q : MvPolynomial ι F) (k : ℕ) :
    (suppLeCard g Q).coeff k = ∑ m ∈ Q.support, if k = equivFinAux_4 g m then Q.coeff m else 0 := by
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun m _ => by rw [mvPolyEqPoly_7, Polynomial.coeff_C_mul_X_pow]
/-- 给出 equivFinAux_4 g m 的等价表达式。 -/ private lemma equivFinEq_4 (g : ℕ) (m : ι →₀ ℕ) :
    equivFinAux_4 g m = ∑ j, m ((Fintype.equivFin ι).symm j) * (g + 1) ^ (j : ℕ) := by
  have := Equiv.sum_comp (Fintype.equivFin ι) fun j => m ((Fintype.equivFin ι).symm j) * (g + 1) ^ (j : ℕ)
  simp only [Equiv.symm_apply_apply] at this
  exact this
/-- 证明 m = m'。 -/ private lemma mEq_6 (g : ℕ) {m m' : ι →₀ ℕ} (hm : ∀ i, m i ≤ g) (hm' : ∀ i, m' i ≤ g)
    (h : equivFinAux_4 g m = equivFinAux_4 g m') : m = m' := by
  rw [equivFinEq_4, equivFinEq_4] at h
  have hd := dEq_6 _ _ (fun j => Nat.lt_succ_of_le (hm _)) (fun j => Nat.lt_succ_of_le (hm' _)) h
  ext i
  simpa using congrFun hd (Fintype.equivFin ι i)
/-- 估计 equivFinAux_4 g m 的上界。 -/ private lemma equivFinLtCard (g : ℕ) {m : ι →₀ ℕ} (hm : ∀ i, m i ≤ g) :
    equivFinAux_4 g m < (g + 1) ^ Fintype.card ι := by
  rw [equivFinEq_4]
  exact sumLtPow _ fun j => Nat.lt_succ_of_le (hm _)
omit [Fintype ι] in
/-- 证明 m i ≤ g。 -/ private lemma logBound_6 {Q : MvPolynomial ι F} {g : ℕ} (hQ : Q.totalDegree ≤ g) :
    ∀ m ∈ Q.support, ∀ i, m i ≤ g :=
  fun _ hm i => (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree Q i).trans hQ)
/-- 化简左端为 Q.coeff m。 -/ private lemma coeffEq_98 (g : ℕ) {Q : MvPolynomial ι F} (hQ : ∀ m ∈ Q.support, ∀ i, m i ≤ g)
    {m : ι →₀ ℕ} (hm : m ∈ Q.support) : (suppLeCard g Q).coeff (equivFinAux_4 g m) = Q.coeff m := by
  rw [coeffEqSupport_5, Finset.sum_eq_single m]
  · simp
  · intro m' hm' hNeA
    rw [ite_eq_right_iff]
    intro h
    exact absurd (mEq_6 g (hQ m' hm') (hQ m hm) h.symm) hNeA
  · intro h
    exact absurd hm h
/-- 分类得所列各项系数条件。 -/ private lemma coeffEqSupport_6 (g : ℕ) {Q : MvPolynomial ι F} (hQ : ∀ m ∈ Q.support, ∀ i, m i ≤ g) (k : ℕ) :
    (suppLeCard g Q).coeff k = 0 ∨ ∃ m ∈ Q.support, k = equivFinAux_4 g m ∧ (suppLeCard g Q).coeff k = Q.coeff m := by
  by_cases h : ∃ m ∈ Q.support, k = equivFinAux_4 g m
  · obtain ⟨m, hm, rfl⟩ := h
    exact Or.inr ⟨m, hm, rfl, coeffEq_98 g hQ hm⟩
  · left
    rw [coeffEqSupport_5]
    exact Finset.sum_eq_zero fun m hm => ite_eq_right_iff.mpr fun hk => absurd ⟨m, hm, hk⟩ h
end Substitution
/-- 用有限和定义 polynomialMvPoly_28。 -/ private def polynomialMvPoly_28 (D : ℕ) : Polynomial (MvPolynomial (Fin (D + 1)) ℤ) :=
  ∑ k : Fin (D + 1), Polynomial.monomial (k : ℕ) (X k)
/-- 证明关于系数的条件。 -/ private lemma coeffEqAdd_2 (D j : ℕ) :
    (polynomialMvPoly_28 D).coeff j = if h : j < D + 1 then X ⟨j, h⟩ else 0 := by
  rw [polynomialMvPoly_28, Polynomial.finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro k _ hk
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
      intro hkj
      exact absurd (Fin.ext hkj) hk
    · simp
  · exact Finset.sum_eq_zero fun k _ => by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
      intro hkj
      have := k.isLt
      omega
/-- 证明总次数与系数绝对值之和的界。 -/ private lemma boundedDegreeMvPoly {σ : Type} {D : ℕ} (hD : 1 ≤ D) (k : σ) : BddDegA D (X k : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hD, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow
/-- 证明外层次数与各系数的规模界。 -/ private lemma polynomialNatDegreeLeIffCoeffEq {D : ℕ} (hD : 1 ≤ D) : NatDegreeBddDegreeCond D (polynomialMvPoly_28 D) := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_, fun j => ?_⟩
  · rw [coeffEqAdd_2]
    split_ifs
    · omega
    · rfl
  · rw [coeffEqAdd_2]
    split_ifs
    · exact boundedDegreeMvPoly hD _
    · exact ⟨by simp, by simp⟩
/-- 估计 ht x 的上界。 -/ private lemma logBound_39 {G : ℕ → ℕ} (hR : Lang.NumFieldPolyCond G) {D : ℕ} (hD : 1 ≤ D) {L : Type} [Field L]
    [NumberField L] (q : Polynomial L) (hq : q ≠ 0) (hdegAux : q.natDegree ≤ D) {x : L} (hx : q.IsRoot x) :
    ht x ≤ G D * (1 + ∑ k : Fin (D + 1), ht (q.coeff k)) := by
  refine hR D L (Fin (D + 1)) (fun k => q.coeff k) x (polynomialMvPoly_28 D) (polynomialNatDegreeLeIffCoeffEq hD) ?_ ?_
  · refine ⟨q.natDegree, ?_⟩
    rw [coeffEqAdd_2]
    split_ifs
    · rw [aeval_X]
      exact Polynomial.leadingCoeff_ne_zero.mpr hq
    · omega
  · rw [polynomialMvPoly_28, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rw [Fin.sum_univ_eq_sum_range (fun k => q.coeff k * x ^ k), ← Polynomial.eval_eq_sum_range' (by omega)]
    exact hx
/-- 估计有限和的上界。 -/ private lemma supportBound {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      simp only [MvPolynomial.mem_support_iff, not_not] at ha
      simp [ha]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      simp only [MvPolynomial.mem_support_iff, not_not] at ha
      simp [ha]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs := Finset.sum_le_sum_of_subset support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact Int.natAbs_add_le _ _
/-- 估计有限和的上界。 -/ private lemma supportBound_2 {σ α : Type} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ t ∈ s, f t).support, ((∑ t ∈ s, f t).coeff a).natAbs ≤
      ∑ t ∈ s, ∑ a ∈ (f t).support, ((f t).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (supportBound _ _).trans (Nat.add_le_add_left ih _)
/-- 证明条件 (esymm σ ℤ j).IsHomogeneous j。 -/ private lemma esymmIsHomog (σ : Type) [Fintype σ] (j : ℕ) : (esymm σ ℤ j).IsHomogeneous j := by
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  simpa [(Finset.mem_powersetCard.mp hs).2] using
    IsHomogeneous.prod s (fun i => (X i : MvPolynomial σ ℤ)) (fun _ => 1) fun i _ => isHomogeneous_X ℤ i
/-- 证明 (esymm σ ℤ j) 满足规模界 D。 -/ private lemma boundedDegreeMvPoly_16 {σ : Type} [Fintype σ] {D j : ℕ} (hσ : Fintype.card σ ≤ D) (hj : j ≤ D) :
    BddDegA D (esymm σ ℤ j) := by
  classical
  refine ⟨(esymmIsHomog σ j).totalDegree_le.trans hj, ?_⟩
  rw [esymm_eq_sum_monomial]
  refine (supportBound_2 _ _).trans ?_
  calc _ ≤ ∑ _t ∈ Finset.powersetCard j (Finset.univ : Finset σ), 1 :=
        Finset.sum_le_sum fun t _ => by simp [support_monomial]
    _ = (Fintype.card σ).choose j := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, mul_one]
    _ ≤ 2 ^ Fintype.card σ := Nat.choose_le_two_pow _ _
    _ ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hσ
/-- 证明总次数与系数绝对值之和的界。 -/ private lemma boundedDegreeEsymm {σ : Type} [Fintype σ] {D j : ℕ} (hσ : Fintype.card σ ≤ D) (hj : j ≤ D) :
    BddDegA D ((-1) ^ j * esymm σ ℤ j) := by
  obtain ⟨h1, h2⟩ := boundedDegreeMvPoly_16 (j := j) hσ hj
  rcases neg_one_pow_eq_or (MvPolynomial σ ℤ) j with h | h <;> rw [h]
  · rw [one_mul]
    exact ⟨h1, h2⟩
  · rw [neg_one_mul]
    exact ⟨by rwa [totalDegree_neg], by simpa [support_neg, coeff_neg] using h2⟩
/-- 证明 b ≠ 0 ∧ b * x = a。 -/ private lemma bNeMul {L : Type} [Field L] {c b a x : L} (h1 : 1 = c * b) (hx : x = c * a) :
    b ≠ 0 ∧ b * x = a := by
  refine ⟨fun hb => ?_, ?_⟩
  · rw [hb, mul_zero] at h1
    exact one_ne_zero h1
  · rw [hx, ← mul_assoc, mul_comm b c, ← h1, one_mul]
/-- 估计 ht (w.coeff k) 的上界。 -/ private lemma coeffLeAdd_2 {G : ℕ → ℕ} (hR : Lang.NumFieldPolyCond G) (hQ : NumFieldQuotOfSizeCond G) {D : ℕ} (hD : 1 ≤ D)
    {F : Type} [Field F] [NumberField F] (p w : Polynomial F) {h : ℝ} (hp : p ≠ 0) (hdegAux : p.natDegree ≤ D)
    (hh : ∀ k, ht (p.coeff k) ≤ h) (hwp : w ∣ p) {k₀ : ℕ} (hk₀ : w.coeff k₀ = 1) (k : ℕ) :
    ht (w.coeff k) ≤ G D * (1 + D * (G D * (1 + (D + 1) * h))) := by
  classical
  have : CharZero p.SplittingField :=
    charZero_of_injective_algebraMap (algebraMap F p.SplittingField).injective
  have : FiniteDimensional ℚ p.SplittingField := Module.Finite.trans F p.SplittingField
  have : NumberField p.SplittingField := ⟨⟩
  have h0 : 0 ≤ h := (valueNonneg_54 _).trans (hh 0)
  have mDifferentiableAt : (0 : ℝ) ≤ G D := Nat.cast_nonneg _
  have hAlgebraMapMvPoly : (0 : ℝ) ≤ G D * (1 + (D + 1) * h) := by positivity
  have hpL : p.map (algebraMap F p.SplittingField) ≠ 0 := Polynomial.map_ne_zero hp
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hk₀
  have hAlgebraMapEq_73 : w.map (algebraMap F p.SplittingField) ∣ p.map (algebraMap F p.SplittingField) :=
    Polynomial.map_dvd _ hwp
  have hsplit : (w.map (algebraMap F p.SplittingField)).Splits :=
    (Polynomial.SplittingField.splits p).of_dvd hpL hAlgebraMapEq_73
  have oneLeExpExp : ∀ x ∈ (p.map (algebraMap F p.SplittingField)).roots, ht x ≤ G D * (1 + (D + 1) * h) := by
    intro x hx
    have hAlgebraMapEqBy_2 : (p.map (algebraMap F p.SplittingField)).natDegree ≤ D := by
      rw [Polynomial.natDegree_map]
      exact hdegAux
    refine (logBound_39 hR hD _ hpL hAlgebraMapEqBy_2 ((Polynomial.mem_roots hpL).mp hx)).trans ?_
    gcongr
    calc ∑ k : Fin (D + 1), ht ((p.map (algebraMap F p.SplittingField)).coeff k) ≤ ∑ _k : Fin (D + 1), h :=
          Finset.sum_le_sum fun k _ => by
            rw [Polynomial.coeff_map, algebraMapEq_142]
            exact hh k
      _ = (D + 1) * h := by simp
  have algebraMapAux_159 : w.natDegree ≤ D := (Polynomial.natDegree_le_of_dvd hwp hp).trans hdegAux
  by_cases hk : k ≤ w.natDegree
  swap
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), valueEqZero_381]
    positivity
  have hNatDegreeEqBy_4 : k₀ ≤ w.natDegree := by
    by_contra hc
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at hk₀
    exact zero_ne_one hk₀
  have hnatImpl : (w.map (algebraMap F p.SplittingField)).natDegree = w.natDegree := Polynomial.natDegree_map _
  have hcard : (w.map (algebraMap F p.SplittingField)).roots.card =
      (w.map (algebraMap F p.SplittingField)).natDegree := hsplit.natDegree_eq_card_roots.symm
  set l := (w.map (algebraMap F p.SplittingField)).roots.toList with hl
  have hvAux : Finset.univ.val.map l.get = (w.map (algebraMap F p.SplittingField)).roots := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hlen : l.length = w.natDegree := by
    rw [hl, Multiset.length_toList, hcard, hnatImpl]
  have hcoeff : ∀ j ≤ w.natDegree, algebraMap F p.SplittingField (w.coeff j) =
      (w.map (algebraMap F p.SplittingField)).leadingCoeff *
        aeval l.get ((-1) ^ (w.natDegree - j) * esymm (Fin l.length) ℤ (w.natDegree - j)) := by
    intro j hj
    rw [← Polynomial.coeff_map, Polynomial.coeff_eq_esymm_roots_of_card hcard (by rwa [hnatImpl]), hnatImpl, map_mul,
      map_pow, map_neg, map_one, aeval_esymm_eq_multiset_esymm, hvAux, mul_assoc]
  have hσ : Fintype.card (Fin l.length) ≤ D := by
    rw [Fintype.card_fin, hlen]
    exact algebraMapAux_159
  have hquot : QuotOfSize D l.get (algebraMap F p.SplittingField (w.coeff k)) := by
    have h1 := hcoeff k₀ hNatDegreeEqBy_4
    rw [hk₀, map_one] at h1
    refine ⟨(-1) ^ (w.natDegree - k) * esymm (Fin l.length) ℤ (w.natDegree - k),
      (-1) ^ (w.natDegree - k₀) * esymm (Fin l.length) ℤ (w.natDegree - k₀),
      boundedDegreeEsymm hσ (by omega), boundedDegreeEsymm hσ (by omega), ?_, ?_⟩
    · exact (bNeMul h1 (hcoeff k hk)).1
    · exact (bNeMul h1 (hcoeff k hk)).2
  have hsum : ∑ i, ht (l.get i) ≤ D * (G D * (1 + (D + 1) * h)) := by
    calc ∑ i, ht (l.get i) ≤ ∑ _i : Fin l.length, (G D * (1 + (D + 1) * h) : ℝ) :=
          Finset.sum_le_sum fun i _ => oneLeExpExp _ (Multiset.mem_of_le (Polynomial.roots.le_of_dvd hpL hAlgebraMapEq_73)
            (Multiset.mem_toList.mp (List.get_mem _ _)))
      _ = l.length * (G D * (1 + (D + 1) * h)) := by simp
      _ ≤ D * (G D * (1 + (D + 1) * h)) := by
          gcongr
          rw [hlen]
          exact_mod_cast algebraMapAux_159
  rw [← algebraMapEq_142 F p.SplittingField]
  refine (hQ D p.SplittingField (Fin l.length) l.get _ hquot).trans ?_
  gcongr
/-- 证明 G D * (1 + D * (D + 1) * G D) ≤ G' g。 -/ private lemma addBound_249 {a : ℕ} {G G' : ℕ → ℕ} (hs : MatIsSymmCases a G G') {g D : ℕ} (hD : D ≤ arithmeticAux a g) :
    G D * (1 + D * (D + 1) * G D) ≤ G' g := by
  obtain ⟨⟨hmono, hcastAux⟩, h9Aux⟩ := hs
  have hidAux : ∀ b, b ≤ G b := fun b =>
    ((show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (hcastAux b)
  have hiterImpl : ∀ k b, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => exact fun b => le_rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans (hidAux _)
  have hDy : D ≤ G (G g) := hD.trans ((hcastAux g).trans (hidAux _))
  have mDifferentiableAt : G D ≤ G (G g) := hmono (hD.trans (hcastAux g))
  have aevalEqEvalEval : G (G g) * (1 + G (G g) * (G (G g) + 1) * G (G g)) ≤ (G (G g) + 2) ^ 4 := by
    have : (G (G g) + 2) ^ 4 = G (G g) * (1 + G (G g) * (G (G g) + 1) * G (G g)) +
        (7 * G (G g) ^ 3 + 24 * G (G g) ^ 2 + 31 * G (G g) + 16) := by ring
    rw [this]
    exact Nat.le_add_right _ _
  have hfy : (G (G g) + 2) ^ 4 ≤ arithmeticAux a (G (G g)) := by
    unfold arithmeticAux
    calc (G (G g) + 2) ^ 4 ≤ (a + G (G g) + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (a + G (G g) + 2) ^ (a + 10) ^ 2 :=
        Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ a + 10 by omega) 2))
  calc G D * (1 + D * (D + 1) * G D) ≤ G (G g) * (1 + G (G g) * (G (G g) + 1) * G (G g)) := by gcongr
    _ ≤ G (G (G g)) := aevalEqEvalEval.trans (hfy.trans (hcastAux _))
    _ = G^[3] g := rfl
    _ ≤ G^[9] g := by
        rw [show 9 = 6 + 3 from rfl, Function.iterate_add_apply]
        exact hiterImpl 6 _
    _ ≤ G' g := h9Aux g
/-- 以 G' g * (1 + h) 作为左端的上界。 -/ private lemma addBound_233 {a : ℕ} {G G' : ℕ → ℕ} (hs : MatIsSymmCases a G G') {g D : ℕ} (hD : D ≤ arithmeticAux a g) {h : ℝ}
    (hh : 0 ≤ h) : (G D : ℝ) * (1 + D * (G D * (1 + (D + 1) * h))) ≤ G' g * (1 + h) := by
  have hn : ((G D * (1 + D * (D + 1) * G D) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast addBound_249 hs hD
  push_cast at hn
  have hG : (0 : ℝ) ≤ G D := Nat.cast_nonneg _
  have hDr : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  calc (G D : ℝ) * (1 + D * (G D * (1 + (D + 1) * h))) ≤ (G D : ℝ) * (1 + D * (D + 1) * G D) * (1 + h) := by
        nlinarith [mul_nonneg hG hh, sq_nonneg ((D : ℝ) * G D)]
    _ ≤ G' g * (1 + h) := mul_le_mul_of_nonneg_right hn (by linarith)
/-- 证明 (g + 1) ^ (2 * a + 1) ≤ arithmeticAux a g。 -/ private lemma powBoundAux_428 (a g : ℕ) : (g + 1) ^ (2 * a + 1) ≤ arithmeticAux a g := by
  unfold arithmeticAux
  calc (g + 1) ^ (2 * a + 1) ≤ (a + g + 2) ^ (2 * a + 1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)
/-- 证明条件 LangCond_5。 -/ theorem langCond_2 : LangCond_5 := by
  intro a G G' hstepA hR hQ g F ι _ _ _ P W h hι hP hdegAux hcoefA hWP honeA α
  classical
  obtain ⟨α₀, hα₀⟩ := honeA
  have hD : 1 ≤ (g + 1) ^ (2 * a + 1) := Nat.one_le_pow _ _ (Nat.succ_pos g)
  have hPolyGtMap : W ≠ 0 := by
    rintro rfl
    simp at hα₀
  have hNatDegreeEq : W.totalDegree ≤ g := by
    obtain ⟨V, hV⟩ := hWP
    have hV0 : V ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hV
      exact hP hV
    rw [hV, totalDegree_mul_of_isDomain hPolyGtMap hV0] at hdegAux
    omega
  have hPb := logBound_6 hdegAux
  have hsizeAux_2 := logBound_6 hNatDegreeEq
  have hexpAux : ∀ m : ι →₀ ℕ, (∀ i, m i ≤ g) → equivFinAux_4 g m < (g + 1) ^ (2 * a + 1) := fun m hm =>
    (equivFinLtCard g hm).trans_le (Nat.pow_le_pow_right (Nat.succ_pos g) hι)
  have hp : suppLeCard (F := F) g P ≠ 0 := by
    obtain ⟨m, hm⟩ : ∃ m, m ∈ P.support := by
      by_contra hc
      push Not at hc
      exact hP (MvPolynomial.ext _ _ fun m => by simpa using hc m)
    intro h0
    have := coeffEq_98 g hPb hm
    rw [h0, Polynomial.coeff_zero] at this
    exact (MvPolynomial.mem_support_iff.mp hm) this.symm
  have hpdeg : (suppLeCard (F := F) g P).natDegree ≤ (g + 1) ^ (2 * a + 1) := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rcases coeffEqSupport_6 g hPb N with h0 | ⟨m, hm, rfl, _⟩
    · exact h0
    · exact absurd hN (not_lt.mpr (hexpAux m (hPb m hm)).le)
  have listHeightLog : 0 ≤ h := (valueNonneg_54 _).trans (hcoefA 0)
  have hph : ∀ k, ht ((suppLeCard (F := F) g P).coeff k) ≤ h := fun k => by
    rcases coeffEqSupport_6 g hPb k with h0 | ⟨m, _, _, he⟩
    · rw [h0, valueEqZero_381]
      exact listHeightLog
    · rw [he]
      exact hcoefA m
  have hSupportEqMvPoly : α₀ ∈ W.support := MvPolynomial.mem_support_iff.mpr (by rw [hα₀]; exact one_ne_zero)
  have hk₀ : (suppLeCard (F := F) g W).coeff (equivFinAux_4 g α₀) = 1 := by rw [coeffEq_98 g hsizeAux_2 hSupportEqMvPoly, hα₀]
  have key := coeffLeAdd_2 hR hQ hD _ _ hp hpdeg hph (map_dvd (suppLeCard g) hWP) hk₀
  have hnum := addBound_233 hstepA (powBoundAux_428 a g) listHeightLog
  by_cases hα : α ∈ W.support
  · rw [← coeffEq_98 g hsizeAux_2 hα]
    exact (key _).trans (by exact_mod_cast hnum)
  · rw [MvPolynomial.notMem_support_iff.mp hα, valueEqZero_381]
    positivity
end Arithmetic.V.SubIffFam
end
end

/- P.M48716 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond.LiftCond_6 (mvPolyAux_202 coeffEqAeval_2 mvPolyEqZero_11
  boundedDegreeMvPoly_12 sumEq_39 mvPolyAux_203 aevalEqSum_2 mvPolyNeZero_9 actEqY)
open Fintype (card)
namespace CharZeroMvPolyCond_4
/-- 用矩阵定义 matrixMvPoly_11。 -/ def matrixMvPoly_11 {ι κ : Type} [CommRing κ] (T : Finset ι) (q : ι → MvPolynomial ι κ) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι κ) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)
/-- 选取满足所列约束的 D。 -/ theorem derivationEqDet {ι κ : Type} [Fintype ι] [DecidableEq ι] [Field κ] (T : Finset ι)
    (q : ι → MvPolynomial ι κ) :
    ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι κ) (MvPolynomial ι κ),
      ∀ k j : {i // i ∉ T}, D k (q j) = if k = j then (matrixMvPoly_11 T q).det else 0 :=
  Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond.LiftCond_6.derivationEqDet T q
/-- 证明 aeval x (matrixMvPoly_11 T q).det 非零。 -/ theorem aevalNeZero_10 {ι κ K : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K] [Algebra κ K]
    (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (hx : AevalPderivCond T q x) :
    aeval x (matrixMvPoly_11 T q).det ≠ 0 := by
  intro hdetAux
  set M := (matrixMvPoly_11 T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← hdetAux, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, hv0Aux, hvAux⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → K := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [sumEq_39 T _ fun l hl => by simp [w, hl]]
    have hviImpl := congrFun hvAux ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, matrixMvPoly_11, Matrix.of_apply,
      Pi.zero_apply] at hviImpl
    rw [← hviImpl]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine hv0Aux (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this
/-- 按构造子分别给出 iteratedPreimage 的值。 -/ def iteratedPreimage {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr none => h
  | .inr (some t) => X (.inr t)
/-- 用有限积定义 mvPolyAux_417。 -/ def mvPolyAux_417 {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ)
    (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, iteratedPreimage T ρ h j ^ (β j : ℕ)
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeNotMemMvPoly {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {g D : ℕ} (hg : 1 ≤ g)
    (hρ : ∀ i, BddDegA g (ρ i)) (hh : BddDegA g h) (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    BddDegA (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (mvPolyAux_417 T ρ h β) := by
  have hgen : ∀ j, BddDegA g (iteratedPreimage T ρ h j) := by
    rintro (i | _ | t)
    · exact hρ i
    · exact hh
    · exact MvPolyBddDegreeCond.boundedDegree hg (MvPolyBddDegreeCond.boundedDegreeMvPoly _)
  have := MvPolyBddDegreeCond.boundedDegreeMembership_3 Finset.univ (fun j => iteratedPreimage T ρ h j ^ (β j : ℕ)) fun j _ =>
    MvPolyBddDegreeCond.boundedDegree (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (MvPolyBddDegreeCond.boundedDegree_4 (hgen j) (β j : ℕ))
  simpa [mvPolyAux_417] using this
/-- 给出 subst p (mvPolyAux_417 T ρ h β) 的等价表达式。 -/ theorem mvPolyEqElim {π ι κ : Type} [Fintype ι] [DecidableEq ι] [CommRing κ] (p : π → κ) (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    subst p (mvPolyAux_417 T ρ h β) = ∏ j, Sum.elim (fun i : {i // i ∉ T} => subst p (ρ i))
      (fun o : Option T => o.elim (subst p h) fun t => X (t : ι)) j ^ (β j : ℕ) := by
  simp only [subst, mvPolyAux_417, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | _ | t <;> simp [iteratedPreimage]
/-- 用有限和定义 factorizationRelation。 -/ def factorizationRelation {π J : Type} [Fintype J] [DecidableEq J] {D : ℕ} (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    MvPolynomial (π ⊕ J) ℤ :=
  ∑ β, rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ)
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeCard_7 {π J : Type} [Fintype J] [DecidableEq J] {D b : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) (hy : ∀ β, BddDegA b (y β)) :
    BddDegA (b + card J * D + card (J → Fin (D + 1))) (factorizationRelation y) := by
  have hmonAux : ∀ β : J → Fin (D + 1), BddDegA (card J * D) (∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      MvPolynomial (π ⊕ J) ℤ) := by
    intro β
    have := MvPolyBddDegreeCond.boundedDegreeMembership_3 (σ := π ⊕ J) Finset.univ (fun j => X (Sum.inr j) ^ (β j : ℕ)) fun j _ =>
      MvPolyBddDegreeCond.boundedDegree (by simpa using Nat.lt_succ_iff.1 (β j).2)
        (MvPolyBddDegreeCond.boundedDegree_4 (MvPolyBddDegreeCond.boundedDegreeMvPoly (Sum.inr j : π ⊕ J)) (β j : ℕ))
    simpa using this
  have := MvPolyBddDegreeCond.boundedDegreeMembership_2 Finset.univ
    (fun β => rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      (J → Fin (D + 1)) → MvPolynomial (π ⊕ J) ℤ)
    fun β _ => MvPolyBddDegreeCond.boundedDegree_3 (MvPolyBddDegreeCond.boundedDegreeRename (hy β) _) (hmonAux β)
  simpa [factorizationRelation] using this
/-- 给出 subst p (factorizationRelation y) 的等价表达式。 -/ theorem mvPolyEq_153 {π J κ : Type} [Fintype J] [DecidableEq J] [CommRing κ] (p : π → κ) {D : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    subst p (factorizationRelation y) = mvPolyAux_203 fun β => aeval p (y β) := by
  rw [← aeval_X_left_apply (mvPolyAux_203 _), aevalEqSum_2]
  simp only [factorizationRelation, map_sum, map_mul, map_prod, map_pow, subst, aeval_rename, aeval_X, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Algebra.smul_def]
  congr 1
  exact aeval_algebraMap_apply (MvPolynomial J κ) p (y β)
/-- 由 elim 构造 zMod8。 -/ def zMod8 {π N O : Type} : π ⊕ (N ⊕ O) → N ⊕ (π ⊕ O) :=
  Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun o => .inr (.inr o))
/-- 用系数定义 mvPolyAux_372。 -/ def mvPolyAux_372 {π N O : Type} (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) (β : N →₀ ℕ) :
    MvPolynomial (π ⊕ O) ℤ :=
  (sumAlgEquiv ℤ N (π ⊕ O) (rename zMod8 V)).coeff β
/-- 化简左端为 sumAlgEquiv κ N O (subst p V)。 -/ theorem aevalEqSumAlgEquiv {π N O κ : Type} [CommRing κ] (p : π → κ)
    (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) :
    map (aeval (Sum.elim (fun k => C (p k)) X) : MvPolynomial (π ⊕ O) ℤ →ₐ[ℤ] MvPolynomial O κ).toRingHom
      (sumAlgEquiv ℤ N (π ⊕ O) (rename zMod8 V)) = sumAlgEquiv κ N O (subst p V) := by
  induction V using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add P Q hP hQ =>
    simp only [subst, map_add] at hP hQ ⊢
    rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul] at hP ⊢
    rw [hP]
    congr 1
    rcases v with k | j | o <;> simp [zMod8]
/-- 给出 subst p (mvPolyAux_372 V β) 的等价表达式。 -/ theorem mvPolyEqSumAlgEquiv {π N O κ : Type} [CommRing κ] (p : π → κ) (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ)
    (β : N →₀ ℕ) : subst p (mvPolyAux_372 V β) = (sumAlgEquiv κ N O (subst p V)).coeff β := by
  rw [← aevalEqSumAlgEquiv, coeff_map]
  rfl
/-- 化简左端为 aeval (Sum.elim z s) W。 -/ theorem evalEqAeval_2 {N R ι κ : Type} [CommRing κ] (z : N → MvPolynomial ι κ)
    (s : R → MvPolynomial ι κ) (W : MvPolynomial (N ⊕ R) κ) :
    eval z (map (aeval s).toRingHom (sumAlgEquiv κ N R W)) = aeval (Sum.elim z s) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp
/-- 选取满足所列不等条件的 β。 -/ theorem sumAlgEquivNeAeval {ι κ K O : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K] [CharZero K]
    [Algebra κ K] (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (s : O → MvPolynomial ι κ)
    (hx : AevalPderivCond T q x) (W : MvPolynomial ({i // i ∉ T} ⊕ O) κ) (hPolyGtMap : W ≠ 0)
    (hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) s) W = 0) :
    ∃ β, (sumAlgEquiv κ _ O W).coeff β ≠ 0 ∧
      aeval (fun o => aeval x (s o)) ((sumAlgEquiv κ _ O W).coeff β) = 0 := by
  set W' := sumAlgEquiv κ {i // i ∉ T} O W with hW'
  have hNeA : W' ≠ 0 := fun h => hPolyGtMap ((sumAlgEquiv κ _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, hminAux⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 hNeA)
  obtain ⟨KillKillData, hDr⟩ := derivationEqDet T q
  have key := Arithmetic.Variants.TupleHeightInequality.CardAbs.absurdMemSupportIff (MvPolynomial ι κ) K {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (matrixMvPoly_11 T q).det KillKillData (map (aeval s).toRingHom W') β
    (fun j => hx.1 j j.2) (aevalNeZero_10 T q x hx) hDr
    (by rw [hW', evalEqAeval_2]; exact hW) (fun β' hβ' => hminAux β' (support_map_subset _ _ hβ'))
  refine ⟨β, mem_support_iff.1 hβ, ?_⟩
  rw [coeff_map] at key
  change aeval x (aeval s (W'.coeff β)) = 0 at key
  rw [← AlgHom.comp_apply, comp_aeval] at key
  exact key
/-- 以 G' g 作为左端的上界。 -/ theorem cardLePow {a g m D : ℕ} {G G' : ℕ → ℕ} (hS : MatIsSymmCases a G G') (hm : m ≤ 2 * a)
    (hD : D = ((m + 1) * (g + 1) + 1) ^ m) :
    G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤ G' g := by
  obtain ⟨⟨hmono, hcastAux⟩, hitAux⟩ := hS
  have hpowA : ∀ b x e, x ≤ a + b + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G b := fun b x e hx he =>
    ((Nat.pow_le_pow_left hx e).trans (Nat.pow_le_pow_right (by omega) he)).trans (hcastAux b)
  have hself : ∀ b, 2 * b + 2 ≤ G b := fun b => by
    have := hpowA b (a + b + 2) 2 le_rfl (by nlinarith)
    nlinarith
  have hL2 : (m + 1) * (g + 1) + 1 ≤ (a + g + 2) ^ 2 := by
    have : (m + 1) * (g + 1) ≤ (2 * a + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hclosedAux_2 : D ≤ G g := by
    rw [hD]
    calc ((m + 1) * (g + 1) + 1) ^ m ≤ ((a + g + 2) ^ 2) ^ m := Nat.pow_le_pow_left hL2 m
      _ = (a + g + 2) ^ (2 * m) := by rw [← pow_mul]
      _ ≤ G g := hpowA g _ _ le_rfl (by nlinarith)
  have hM1 : a + g + 2 ≤ G g := by simpa using hpowA g (a + g + 2) 1 le_rfl (by nlinarith)
  set M := G g with hM
  set L := a + M + 2 with hL
  have hD1 : D + 1 ≤ L := by omega
  have hm1 : m + 1 ≤ L := by omega
  have hg1 : g + 1 ≤ L := by omega
  have h1 : (D + 1) ^ (m + 1) ≤ L ^ (2 * a + 1) :=
    (Nat.pow_le_pow_left hD1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (m + 1) * (D * (g + 1)) ≤ L ^ 3 := by
    calc (m + 1) * (D * (g + 1)) ≤ L * (L * L) := Nat.mul_le_mul hm1 (Nat.mul_le_mul (by omega) hg1)
      _ = L ^ 3 := by ring
  have h3 : L ^ (2 * a + 1) + L ^ 3 ≤ L ^ (2 * a + 4) := by
    have hA : L ^ (2 * a + 1) ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hB : L ^ 3 ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    calc L ^ (2 * a + 1) + L ^ 3 ≤ 2 * L ^ (2 * a + 3) := by omega
      _ ≤ L * L ^ (2 * a + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = L ^ (2 * a + 4) := by ring
  have hg₁ : (D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1)) ≤ G M :=
    ((Nat.add_le_add h1 h2).trans h3).trans (hpowA M L _ le_rfl (by nlinarith))
  have hGLeMul : G M ≤ G (G M) := by have := hself (G M); omega
  have finsuppSingle_53 : (m + 1) * D ≤ (m + 1) * (D * (g + 1)) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have h4 : G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤
      G^[4] g := by
    have hG2Aux := hmono hg₁
    have := hself (G (G M))
    change _ ≤ G (G (G M))
    omega
  have hidAux : id ≤ G := fun b => by have := hself b; simp only [id]; omega
  exact h4.trans ((Function.monotone_iterate_of_id_le hidAux (show 4 ≤ 9 by norm_num) g).trans (hitAux g))
end CharZeroMvPolyCond_4
open CharZeroMvPolyCond_4 in
/-- 证明条件 LangCond_4。 -/ theorem hcardBddDegree : LangCond_4 := by
  classical
  intro a G G' hS hK g κ K π ι _ _ _ _ _ p T ρ h x hcard hρ hh hx
  have hOneBound_25 : ∀ i, BddDegA (g + 1) (ρ i) := fun i => MvPolyBddDegreeCond.boundedDegree (Nat.le_succ g) (hρ i)
  have hh₀ : BddDegA (g + 1) h := MvPolyBddDegreeCond.boundedDegree (Nat.le_succ g) hh
  have hJA : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set D := ((card ι + 1) * (g + 1) + 1) ^ card ι with hD
  set n := (card ι + 1) * (D * (g + 1)) with hn
  have hbdAux : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), BddDegA n (mvPolyAux_417 T ρ h β) := fun β => by
    simpa [hJA] using boundedDegreeNotMemMvPoly T ρ h (Nat.le_add_left 1 g) hOneBound_25 hh₀ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (mvPolyAux_202 (mvPolyAux_417 T ρ h β)).coeff m with hA
  have hAevalEqMvPoly_3 : ∀ m β, aeval p (A m β) = (subst p (mvPolyAux_417 T ρ h β)).coeff m :=
    fun m β => (coeffEqAeval_2 _ _ _).symm
  have hcountA : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, hJA]
    have hle : n + 1 ≤ ((card ι + 1) * (g + 1) + 1) * (D + 1) := by
      calc n + 1 ≤ (card ι + 1) * (D * (g + 1)) + ((card ι + 1) * (g + 1) + D + 1) := by omega
        _ = ((card ι + 1) * (g + 1) + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ (((card ι + 1) * (g + 1) + 1) * (D + 1)) ^ card ι := Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D) (by positivity)
      _ = (D + 1) ^ (card ι + 1) := by rw [pow_succ']
  obtain ⟨a₀, ha₀, hInfinitePlaceEqLog⟩ := actEqY (fun β => subst p (mvPolyAux_417 T ρ h β)) n
    (fun β m i hi => by rw [coeffEqAeval_2, mvPolyEqZero_11 _ m i ((hbdAux β).1.trans_lt hi), map_zero])
    hcountA
  have hex : ∃ y : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → κ, y ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * y β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι κ => P.coeff m) hInfinitePlaceEqLog
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι κ).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, hAevalEqMvPoly_3, mul_comm]
  obtain ⟨y, hyb, ⟨β₀, hβ₀⟩, hEval6⟩ :=
    hK (card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) + n) κ π (ι →₀ ℕ) _ p A (Nat.le_add_right _ _)
      (fun m β => MvPolyBddDegreeCond.boundedDegree (Nat.le_add_left _ _) (boundedDegreeMvPoly_12 (hbdAux β) m)) hex
  have hsum : ∑ β, aeval p (y β) • subst p (mvPolyAux_417 T ρ h β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : κ)).trans (by simp)
    rw [← hEval6 m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, hAevalEqMvPoly_3, mul_comm]
  have hPolyGtMap : subst p (factorizationRelation y) ≠ 0 := by
    rw [mvPolyEq_153]
    exact mvPolyNeZero_9 fun h0 => hβ₀ (congrFun h0 β₀)
  have hAevalGt_5 : aeval (Sum.elim (fun j : {i // i ∉ T} => subst p (ρ j))
      fun o : Option T => o.elim (subst p h) fun t => X (t : ι)) (subst p (factorizationRelation y)) = 0 := by
    rw [mvPolyEq_153, aevalEqSum_2, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mvPolyEqElim]
  obtain ⟨β, hH0, hSumElim⟩ := sumAlgEquivNeAeval T (fun i => subst p (ρ i)) x _ hx _ hPolyGtMap hAevalGt_5
  refine ⟨mvPolyAux_372 (factorizationRelation y) β, ?_, ?_, ?_⟩
  · have htLeRk := cardLePow hS hcard hD
    have hb := MvPolyBddDegreeCond.boundedDegreeSumAlgEquiv
      (MvPolyBddDegreeCond.boundedDegreeRename (boundedDegreeCard_7 y hyb) zMod8) β
    refine MvPolyBddDegreeCond.boundedDegree ?_ hb
    simp only [Fintype.card_fun, Fintype.card_fin, hJA] at htLeRk ⊢
    exact htLeRk
  · rw [mvPolyEqSumAlgEquiv]
    exact hH0
  · have hptAux : (fun o : Option T => o.elim (aeval x (subst p h)) fun t => x t) =
        fun o => aeval x (o.elim (subst p h) fun t => X (t : ι)) := by
      funext o
      cases o <;> simp
    rw [mvPolyEqSumAlgEquiv, hptAux]
    exact hSumElim
end Arithmetic.V.SubIffFam
end
end

end

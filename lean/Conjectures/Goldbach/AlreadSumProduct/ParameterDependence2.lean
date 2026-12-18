import Conjectures.Goldbach.AlreadSumProduct.GrowthSteps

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

/-! 控制参数化方程中各项常数的依赖。 -/

/- P.M40799 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.LocLocalTensorTensorData
open Polynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.Variants.TowerComparisons.SubEqCases.SmulModByMonicModByMonicHomApplyTheory
open Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized (supportCoeff_2 supportSubsetUnionLeft)
section Linear
variable {γ σ S : Type} [Fintype γ] [Field S] {s r : ℕ}
  (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
/-- 用有限和定义 sumPolyAux_3。 -/ def sumPolyAux_3 (z : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  ∑ k, z k * evalDerivation c t ϑ (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))
/-- 给出 𝒮.val5 c t ϑ z f 的等价表达式。 -/ theorem valuationEqEqEqn (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.val5 c t ϑ z f = sumPolyAux_3 c t ϑ z f -
      evalDerivation c t ϑ (derivative f) * sumPolyAux_3 c t ϑ z 𝒮.W / evalDerivation c t ϑ (derivative 𝒮.W) := rfl
/-- 给出 sumPolyAux_3 c t ϑ (z + z') h 的等价表达式。 -/ theorem sumPolyEq (z z' : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    sumPolyAux_3 c t ϑ (z + z') h = sumPolyAux_3 c t ϑ z h + sumPolyAux_3 c t ϑ z' h := by
  simp only [sumPolyAux_3, Pi.add_apply, add_mul, Finset.sum_add_distrib]
/-- 给出 sumPolyAux_3 c t ϑ (a • z) h 的等价表达式。 -/ theorem sumPolyEq_4 (a : S) (z : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    sumPolyAux_3 c t ϑ (a • z) h = a * sumPolyAux_3 c t ϑ z h := by
  simp only [sumPolyAux_3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
/-- 证明 sumPolyAux_3 c t ϑ 0 h = 0。 -/ theorem sumPolyEqZero_2 (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : sumPolyAux_3 c t ϑ 0 h = 0 := by
  simp [sumPolyAux_3]
/-- 给出 𝒮.valuationEq_9 c t ϑ (z + z') l 的等价表达式。 -/ theorem valuationEqEq_77 (z z' : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 c t ϑ (z + z') l = 𝒮.valuationEq_9 c t ϑ z l + 𝒮.valuationEq_9 c t ϑ z' l := by
  simp only [FldZeroZero.valuationEq_9, valuationEqEqEqn, sumPolyEq]
  ring
/-- 给出 𝒮.valuationEq_9 c t ϑ (a • z) l 的等价表达式。 -/ theorem valuationEqEq_22 (a : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 c t ϑ (a • z) l = a * 𝒮.valuationEq_9 c t ϑ z l := by
  simp only [FldZeroZero.valuationEq_9, valuationEqEqEqn, sumPolyEq_4]
  ring
/-- 证明 𝒮.valuationEq_9 c t ϑ 0 l = 0。 -/ theorem valuationEqEqZero_11 (l : σ ⊕ Fin r) : 𝒮.valuationEq_9 c t ϑ 0 l = 0 := by
  simp [FldZeroZero.valuationEq_9, valuationEqEqEqn, sumPolyEqZero_2]
/-- 给出 valuationEq_9 的计算公式。 -/ theorem valuationEqEq_14 {β : Type} (u : Finset β) (a : β → S) (z : β → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 c t ϑ (∑ b ∈ u, a b • z b) l = ∑ b ∈ u, a b * 𝒮.valuationEq_9 c t ϑ (z b) l := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using valuationEqEqZero_11 𝒮 c t ϑ l
  | insert b u hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, valuationEqEq_77, valuationEqEq_22, ih]
/-- 证明两侧 valuationEq_9 的值相同。 -/ theorem valuationEqEq_13 (z : γ → S) (y : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 c t ϑ (Sum.elim z y) l = 𝒮.valuationEq_9 c t ϑ (Sum.elim z 0) l +
      ∑ j, y j * 𝒮.valuationEq_9 c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  have h : Sum.elim z y = Sum.elim z 0 + ∑ j ∈ Finset.univ, y j • Sum.elim (0 : γ → S) (Pi.single j 1) := by
    funext k
    cases k with
    | inl k => simp [Finset.sum_apply]
    | inr k => simp [Finset.sum_apply, Pi.single_apply]
  rw [h, valuationEqEq_77, valuationEqEq_14]
/-- 给出 valuationEq_9 的计算公式。 -/ theorem valuationEqEq_31 {β : Type} [Fintype β] (y' : β → S) (z : β → γ → S) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 c t ϑ (Sum.elim (∑ b, y' b • z b) 0) l = ∑ b, y' b * 𝒮.valuationEq_9 c t ϑ (Sum.elim (z b) 0) l := by
  have h : Sum.elim (∑ b, y' b • z b) (0 : Fin s → S) = ∑ b ∈ Finset.univ, y' b • Sum.elim (z b) 0 := by
    funext k
    cases k with
    | inl k => simp [Finset.sum_apply]
    | inr k => simp [Finset.sum_apply]
  rw [h, valuationEqEq_14]
end Linear
section FilterH
variable {γ σ π : Type} [Fintype γ] {s r : ℕ} (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (emb : γ → π)
/-- 用多元多项式定义 lift。 -/ def lift (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  h.map (MvPolynomial.rename (Sum.map emb id)).toRingHom
/-- 用有限和定义 polynomialMvPoly_89。 -/ def polynomialMvPoly_89 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  ∑ k, C (Z k) * lift emb (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))
/-- 用导数定义 polynomialMvPoly_48。 -/ def polynomialMvPoly_48 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  polynomialMvPoly_89 emb Z h * lift emb (derivative 𝒮.W) - lift emb (derivative h) * polynomialMvPoly_89 emb Z 𝒮.W
/-- 用积定义 polynomialMvPoly_24。 -/ def polynomialMvPoly_24 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (l : σ ⊕ Fin r) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  polynomialMvPoly_48 𝒮 emb Z (𝒮.A l) * lift emb 𝒮.B - polynomialMvPoly_48 𝒮 emb Z 𝒮.B * lift emb (𝒮.A l)
variable {K : Type} [Field K] (p : π → K) (t : Fin s → K) (θ : K)
omit [Fintype γ] in
/-- 给出 evalDerivation p t θ (lift emb h) 的等价表达式。 -/ theorem elimEq_17 (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalDerivation p t θ (lift emb h) = evalDerivation (p ∘ emb) t θ h := by
  unfold evalDerivation lift
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [derivationAux_2]
  · cases i <;> simp [derivationAux_2]
/-- 给出 evalDerivation 的计算公式。 -/ theorem embEqSumPoly (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalDerivation p t θ (polynomialMvPoly_89 emb Z h) = sumPolyAux_3 (p ∘ emb) t θ (fun k => derivationAux_2 p t (Z k)) h := by
  unfold polynomialMvPoly_89 sumPolyAux_3
  rw [show evalDerivation p t θ = fun a => a.eval₂ (derivationAux_2 p t) θ from rfl]
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← elimEq_17 emb p t θ]
  rfl
/-- 给出 evalDerivation 的计算公式。 -/ theorem embEqValEq_2 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (hW : evalDerivation (p ∘ emb) t θ (derivative 𝒮.W) ≠ 0) :
    evalDerivation p t θ (polynomialMvPoly_48 𝒮 emb Z h) =
      𝒮.val5 (p ∘ emb) t θ (fun k => derivationAux_2 p t (Z k)) h * evalDerivation (p ∘ emb) t θ (derivative 𝒮.W) := by
  have e : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), evalDerivation p t θ (a * b) = evalDerivation p t θ a * evalDerivation p t θ b :=
    fun a b => eval₂_mul _ _
  have e' : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), evalDerivation p t θ (a - b) = evalDerivation p t θ a - evalDerivation p t θ b :=
    fun a b => eval₂_sub _
  rw [polynomialMvPoly_48, e', e, e, embEqSumPoly, embEqSumPoly, elimEq_17, elimEq_17, valuationEqEqEqn]
  field_simp
/-- 给出 evalDerivation 的计算公式。 -/ theorem embEqValEq (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (l : σ ⊕ Fin r)
    (hW : evalDerivation (p ∘ emb) t θ (derivative 𝒮.W) ≠ 0) (hA : evalDerivation (p ∘ emb) t θ (𝒮.A l) ≠ 0)
    (hB : evalDerivation (p ∘ emb) t θ 𝒮.B ≠ 0) :
    evalDerivation p t θ (polynomialMvPoly_24 𝒮 emb Z l) = 𝒮.valuationEq_9 (p ∘ emb) t θ (fun k => derivationAux_2 p t (Z k)) l *
      (evalDerivation (p ∘ emb) t θ (derivative 𝒮.W) * evalDerivation (p ∘ emb) t θ (𝒮.A l) * evalDerivation (p ∘ emb) t θ 𝒮.B) := by
  have e : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), evalDerivation p t θ (a * b) = evalDerivation p t θ a * evalDerivation p t θ b :=
    fun a b => eval₂_mul _ _
  have e' : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), evalDerivation p t θ (a - b) = evalDerivation p t θ a - evalDerivation p t θ b :=
    fun a b => eval₂_sub _
  rw [polynomialMvPoly_24, e', e, e, embEqValEq_2 𝒮 emb p t θ Z _ hW, embEqValEq_2 𝒮 emb p t θ Z _ hW,
    elimEq_17, elimEq_17, FldZeroZero.valuationEq_9]
  field_simp
end FilterH
section PairComm
/-- 证明 (MvPolynomial.rename f P) 满足规模界 b。 -/ theorem boundedDegreeMvPoly_13 {α β : Type} {f : α → β} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial α ℤ} (hP : BddDegA b P) : BddDegA b (MvPolynomial.rename f P) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [MvPolynomial.support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [MvPolynomial.coeff_rename_mapDomain f hf]
  exact hP.2
/-- 估计 supportCoeff_2 (∑ i ∈ u, f i) 的上界。 -/ private theorem supportCoeffBound_4 {α ι : Type} (u : Finset ι) (f : ι → MvPolynomial α ℤ) :
    supportCoeff_2 (∑ i ∈ u, f i) ≤ ∑ i ∈ u, supportCoeff_2 (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [supportCoeff_2]
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (supportSubsetUnionLeft _ _).trans (Nat.add_le_add_left ih _)
/-- 以 x.natAbs 作为系数大小的上界。 -/ private theorem supportCoeffLeNatAbs_3 {α : Type} (m : α →₀ ℕ) (x : ℤ) :
    supportCoeff_2 (MvPolynomial.monomial m x) ≤ x.natAbs := by
  classical
  unfold supportCoeff_2
  rw [MvPolynomial.support_monomial]
  split_ifs with hx
  · simp
  · simp
/-- 估计 m k 的上界。 -/ private theorem sumBound_19 {α : Type} (m : α →₀ ℕ) (k : α) : m k ≤ m.sum fun _ e => e := by
  by_cases hk : k ∈ m.support
  · exact Finset.single_le_sum (f := fun i => m i) (fun i _ => Nat.zero_le _) hk
  · rw [Finsupp.notMem_support_iff.mp hk]
    exact Nat.zero_le _
/-- 证明 (MvPolynomial.pderiv k P) 满足规模界 (2 * b)。 -/ theorem boundedDegreeMvPoly_5 {α : Type} {b : ℕ} {P : MvPolynomial α ℤ} (hP : BddDegA b P) (k : α) :
    BddDegA (2 * b) (MvPolynomial.pderiv k P) := by
  classical
  have hsplit : MvPolynomial.pderiv k P = ∑ m ∈ P.support,
      MvPolynomial.monomial (m - Finsupp.single k 1) (P.coeff m * (m k : ℤ)) := by
    conv_lhs => rw [← P.support_sum_monomial_coeff]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.pderiv_monomial]
  rw [hsplit]
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have h1 : (m - Finsupp.single k 1).degree ≤ m.degree := Finsupp.degree_mono tsub_le_self
    have h2 := MvPolynomial.le_totalDegree hm
    have h3 : (m.sum fun _ e => e) = m.degree := rfl
    have h4 : ((m - Finsupp.single k 1).sum fun _ => id) = (m - Finsupp.single k 1).degree := rfl
    have := hP.1
    omega
  · show supportCoeff_2 _ ≤ _
    have hP2 : supportCoeff_2 P ≤ 2 ^ b := hP.2
    have hb : b ≤ 2 ^ b := (Nat.lt_two_pow_self).le
    calc supportCoeff_2 (∑ m ∈ P.support, MvPolynomial.monomial (m - Finsupp.single k 1) (P.coeff m * (m k : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * b := by
          refine (supportCoeffBound_4 _ _).trans (Finset.sum_le_sum fun m hm => ?_)
          refine (supportCoeffLeNatAbs_3 _ _).trans ?_
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          refine Nat.mul_le_mul_left _ ?_
          exact (sumBound_19 m k).trans ((MvPolynomial.le_totalDegree hm).trans hP.1)
      _ = supportCoeff_2 P * b := by rw [supportCoeff_2, Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul hP2 hb
      _ = 2 ^ (2 * b) := by rw [← pow_add, two_mul]
/-- 化简左端为 MvPolynomial.pderiv k (h.coeff j)。 -/ theorem sumEqMvPoly {α : Type} (h : Polynomial (MvPolynomial α ℤ)) (k : α) (j : ℕ) :
    (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b)).coeff j =
      MvPolynomial.pderiv k (h.coeff j) := by
  classical
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with hj <;> simp_all
/-- 证明所给表示的规模界。 -/ theorem sizedGtPoly {α : Type} {d b : ℕ} {h : Polynomial (MvPolynomial α ℤ)} (hh : Sized d b h) (k : α) :
    Sized d (2 * b) (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b)) := by
  refine ⟨?_, fun j => by rw [sumEqMvPoly]; exact boundedDegreeMvPoly_5 (hh.2 j) k⟩
  refine (natDegree_le_iff_coeff_eq_zero).2 fun j hj => ?_
  rw [sumEqMvPoly, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hh.1 hj), map_zero]
variable {γ σ π : Type} [Fintype γ] {s r : ℕ} (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) {emb : γ → π}
omit [Fintype γ] in
/-- 证明所给表示的规模界。 -/ theorem sizedLift (hembAux : Function.Injective emb) {d b : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : Sized d b h) : Sized d b (lift (s := s) emb h) :=
  ⟨(natDegree_map_le).trans hh.1, fun j => by
    rw [lift, coeff_map]
    exact boundedDegreeMvPoly_13 (hembAux.sumMap Function.injective_id) (hh.2 j)⟩
/-- 证明所给表示的规模界。 -/ theorem sizedCard_3 (hembAux : Function.Injective emb) {g d : ℕ} {Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ}
    (hZImpl : ∀ k, BddDegA g (Z k)) {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : Sized d g h) :
    Sized d (3 * g + 1 + (Fintype.card γ + s)) (polynomialMvPoly_89 emb Z h) := by
  have htermA : ∀ k ∈ (Finset.univ : Finset (γ ⊕ Fin s)), Sized d (3 * g + 1)
      (C (Z k) * lift emb (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))) := by
    intro k _
    exact sizedAux (sizedAux_3 (sizedPoly (hZImpl k)) (sizedLift hembAux (sizedGtPoly hh k))) (by omega) (by omega)
  have := sizedMembership _ _ htermA
  rwa [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
/-- 证明所给表示的规模界。 -/ theorem sizedCard (hembAux : Function.Injective emb) {g : ℕ} {Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ}
    (hZImpl : ∀ k, BddDegA g (Z k)) (hW : Sized g g 𝒮.W) (hB : Sized g g 𝒮.B) (l : σ ⊕ Fin r)
    (hA : Sized g g (𝒮.A l)) : Sized (3 * g) (9 * g + 5 + (Fintype.card γ + s)) (polynomialMvPoly_24 𝒮 emb Z l) := by
  have hS : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), Sized g g h →
      Sized (2 * g) (6 * g + 3 + (Fintype.card γ + s)) (polynomialMvPoly_48 𝒮 emb Z h) := by
    intro h hh
    have h1 := sizedAux_3 (sizedCard_3 hembAux hZImpl hh) (sizedLift hembAux (sizedDerivative hW))
    have h2 := sizedAux_3 (sizedLift hembAux (sizedDerivative hh)) (sizedCard_3 hembAux hZImpl hW)
    have h1Impl : Sized (2 * g) (6 * g + 2 + (Fintype.card γ + s)) _ := sizedAux h1 (by omega) (by omega)
    have h2' : Sized (2 * g) (6 * g + 2 + (Fintype.card γ + s)) _ := sizedAux h2 (by omega) (by omega)
    exact sizedAux (sizedAux_6 h1Impl h2') le_rfl (by omega)
  have h1 := sizedAux_3 (hS _ hA) (sizedLift hembAux hB)
  have h2 := sizedAux_3 (hS _ hB) (sizedLift hembAux hA)
  have h1Impl : Sized (3 * g) (9 * g + 4 + (Fintype.card γ + s)) _ := sizedAux h1 (by omega) (by omega)
  have h2' : Sized (3 * g) (9 * g + 4 + (Fintype.card γ + s)) _ := sizedAux h2 (by omega) (by omega)
  exact sizedAux (sizedAux_6 h1Impl h2') le_rfl (by omega)
end PairComm
end Arithmetic.Variants.TowerComparisons.SubEqCases.LocLocalTensorTensorData
end
end

/- P.M34247 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open Fintype (card)
/-- 要求存在 α 等，使所列约束同时成立。 -/ def MvPolyCardCond_14 {γ ι : Type} (P : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ) : Prop :=
  ∃ (α κ : Type) (_ : Fintype α) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι ⊕ α) ℤ), card α ≤ b ∧
    (∀ i, BddDegA b (Y i)) ∧ ∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (u : ι → S),
      P S c u ↔ ∃ w : α → S, ∀ i, aeval (Sum.elim c (Sum.elim u w)) (Y i) = 0
/-- 用基数定义 CardCarrier_3。 -/ abbrev CardCarrier_3 (γ σ : Type) [Fintype σ] (s r n : ℕ) : Type :=
  (Fin (card σ) × γ) ⊕ (Fin (card σ) × (Fin s → σ ⊕ Fin r) × (σ ⊕ Fin r) × Fin n × ((Fin s → σ ⊕ Fin r) → Fin (n + 1)))
    ⊕ Fin s ⊕ Unit
section Decode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ} (u : CardCarrier_3 γ σ s r n → S)
/-- 用基数定义 cardAux_32。 -/ def cardAux_32 : Fin (card σ) → γ → S := fun b k => u (.inl (b, k))
/-- 用有限和定义 cardMvPoly。 -/ def cardMvPoly : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S :=
  fun b I l k => ∑ m ∈ Finset.univ.filter (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    monomial (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) (u (.inr (.inl (b, I, l, k, m))))
/-- 由 u 构造 algHomLiftEquiv。 -/ def algHomLiftEquiv : Fin s → S := fun j => u (.inr (.inr (.inl j)))
/-- 取值为 u (.inr (.inr (.inr ())))。 -/ def inrDecode : S := u (.inr (.inr (.inr ())))
end Decode
section Clause
variable {γ σ S S' : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] [Field S'] [Algebra S S'] {s r r' : ℕ}
  (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
/-- 规定所列各项赋值条件。 -/ def AlgebraMapValEqCond_2 (c : γ → S) (n : ℕ) (z : Fin r' → γ → S)
    (q : Fin r' → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S) (t : Fin s → S')
    (ϑ : S') : Prop :=
  let c' := algebraMap S S' ∘ c
  ∀ b, 𝒮.AevalCoordCond ρ c' t ϑ (algebraMap S S' ∘ z b) ∧ ∀ I y, 𝒮.adjugateEqPerm c' t ϑ I ≠ 0 →
    let v := 𝒮.valuationEq_9 c' t ϑ (Sum.elim (algebraMap S S' ∘ z b) y)
    (∀ j, v (I j) = 0) → ∀ l, v l ^ n +
      ∑ k, aeval (fun I' => 𝒮.adjugateEqPerm c' t ϑ I' / 𝒮.adjugateEqPerm c' t ϑ I) (q b I l k) * v l ^ (k : ℕ) = 0
end Clause
/-- 规定 AlgebraMapValEqCond_2 的适用条件。 -/ def RegularAlgebraMapCond {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ} (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
    (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S) (n : ℕ) (z : Fin r' → γ → S)
    (q : Fin r' → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S) : Prop :=
  ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), 𝒮.Regular (algebraMap S S' ∘ c) t ϑ →
    AlgebraMapValEqCond_2 𝒮 ρ c n z q t ϑ
end Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
end
end

/- P.M28601 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open Fintype (card)
/-- 规定所列各项基数条件。 -/ def CharZeroCond_9 : Prop :=
  (∀ (γ ι : Type) (P : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b b' : ℕ), b ≤ b' →
    MvPolyCardCond_14 P b → MvPolyCardCond_14 P b') ∧
  (∀ (γ ι : Type) (P Q : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ),
    (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (u : ι → S), P S c u ↔ Q S c u) → MvPolyCardCond_14 P b → MvPolyCardCond_14 Q b) ∧
  ∀ (γ ι J : Type) [Fintype J] (P : J → ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ),
    (∀ j, MvPolyCardCond_14 (P j) b) → MvPolyCardCond_14 (fun S _ _ c u => ∀ j, P j S c u) ((card J + 1) * b)
/-- 逐一检验参数所需的条件。 -/ def IsDomainPolyCond : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (W f : Polynomial R), W.Monic →
  ((∀ (K : Type) [Field K] [Algebra R K] (ϑ : K), Polynomial.aeval ϑ W = 0 → Polynomial.aeval ϑ f = 0) ↔
    Polynomial.modByMonic (f ^ W.natDegree) W = 0)
/-- 要求存在 κ 等，使所列约束同时成立。 -/ def PolyMvPolyCond_29 : Prop := ∀ (γ ι : Type) (s b : ℕ) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (D P : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)), W.Monic → NatDegreeBddDegreeCond b W → NatDegreeBddDegreeCond b D →
  NatDegreeBddDegreeCond b P → ∃ (κ : Type) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), (∀ i, BddDegA ((b + 2) ^ 4) (Y i)) ∧
    ∀ (S : Type) [Field S] (c : γ → S) (u : ι → S),
      ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        evalDerivation (algebraMap S S' ∘ c) t ϑ W = 0 → evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ D ≠ 0 →
          evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ P = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y i) = 0)
/-- 规定条件 PolyMvPolyCond_29。 -/ def ArithVariantsCond_35 : Prop := IsDomainPolyCond → PolyMvPolyCond_29
/-- 要求存在 D 等，使所列约束同时成立。 -/ def MvPolyCardCond_31 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), MonotoneCond a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r n g : ℕ) (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.CardAbs ρ g → ∀ (b : Fin (card σ)) (i : Fin r),
    ∃ D P : Polynomial (MvPolynomial ((γ ⊕ CardCarrier_3 γ σ s r n) ⊕ Fin s) ℤ), NatDegreeBddDegreeCond (G g) D ∧
      NatDegreeBddDegreeCond (G g) P ∧ ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
        (u : CardCarrier_3 γ σ s r n → S) (t : Fin s → S') (ϑ : S'),
        let c' := algebraMap S S' ∘ c
        let isUnitComap := algebraMap S S' ∘ Sum.elim c u
        ((𝒮.Regular c' t ϑ → ∑ l, aeval (𝒮.coordVar c' t ϑ) (pderiv l (ρ i)) *
            (𝒮.coordVar c' t ϑ l * 𝒮.valuationEq_9 c' t ϑ (Sum.elim (algebraMap S S' ∘ cardAux_32 u b) 0) l) = 0) ↔
          (evalDerivation c' t ϑ 𝒮.W = 0 → evalDerivation isUnitComap t ϑ D ≠ 0 → evalDerivation isUnitComap t ϑ P = 0))
/-- 要求存在 D 等，使所列约束同时成立。 -/ def MvPolyCardCond_28 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), MonotoneCond a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r n g : ℕ) (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.CardAbs ρ g →
  ∀ (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r),
    ∃ D P : Polynomial (MvPolynomial ((γ ⊕ CardCarrier_3 γ σ s r n) ⊕ Fin s) ℤ), NatDegreeBddDegreeCond (G g) D ∧
      NatDegreeBddDegreeCond (G g) P ∧ ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
        (u : CardCarrier_3 γ σ s r n → S) (t : Fin s → S') (ϑ : S'),
        let c' := algebraMap S S' ∘ c
        let isUnitComap := algebraMap S S' ∘ Sum.elim c u
        ((𝒮.Regular c' t ϑ → ∀ y, 𝒮.adjugateEqPerm c' t ϑ I ≠ 0 →
            let v := 𝒮.valuationEq_9 c' t ϑ (Sum.elim (algebraMap S S' ∘ cardAux_32 u b) y)
            (∀ j, v (I j) = 0) → v l ^ n +
              ∑ k, aeval (fun I' => 𝒮.adjugateEqPerm c' t ϑ I' / 𝒮.adjugateEqPerm c' t ϑ I) (cardMvPoly u b I l k) * v l ^ (k : ℕ) = 0) ↔
          (evalDerivation c' t ϑ 𝒮.W = 0 → evalDerivation isUnitComap t ϑ D ≠ 0 → evalDerivation isUnitComap t ϑ P = 0))
/-- 规定 MvPolyCardCond_14 的适用条件。 -/ def MvPolyCardCond_60 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), MonotoneCond a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r n g : ℕ) (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.CardAbs ρ g →
    MvPolyCardCond_14 (fun S _ _ c (u : CardCarrier_3 γ σ s r n → S) => RegularAlgebraMapCond 𝒮 ρ c n (cardAux_32 u) (cardMvPoly u)) (G^[3] g)
/-- 规定条件 MvPolyCardCond_60。 -/ def ArithVariantsCond_52 : Prop := CharZeroCond_9 → PolyMvPolyCond_29 → MvPolyCardCond_31 → MvPolyCardCond_28 → MvPolyCardCond_60
/-- 规定 MvPolyCardCond_14 的适用条件。 -/ def MvPolyCardCond_38 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), MonotoneCond a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r n g : ℕ) (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.CardAbs ρ g →
    MvPolyCardCond_14 (fun S _ _ c (u : CardCarrier_3 γ σ s r n → S) =>
      𝒮.Regular c (algHomLiftEquiv u) (inrDecode u) ∧ 𝒮.ValEqElimCond c (algHomLiftEquiv u) (inrDecode u) (cardAux_32 u)) (G g)
/-- 规定所列各项函数芽条件。 -/ def TotalDegreeCoeffCond_5 : Prop := ∀ (γ σ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S] (s r n : ℕ),
  (∀ (u : CardCarrier_3 γ σ s r n → S) b I l k, (cardMvPoly u b I l k).totalDegree ≤ n ∧
    ∀ α, (cardMvPoly u b I l k).coeff α ∈ insert 0 (Set.range u)) ∧
  ∀ (z : Fin (card σ) → γ → S) (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n →
    MvPolynomial (Fin s → σ ⊕ Fin r) S) (t₀ : Fin s → S) (germAux_16 : S), (∀ b I l k, (q b I l k).totalDegree ≤ n) →
    ∃ u : CardCarrier_3 γ σ s r n → S, cardAux_32 u = z ∧ cardMvPoly u = q ∧ algHomLiftEquiv u = t₀ ∧ inrDecode u = germAux_16
/-- 规定条件 CardMvPolyCond_11 a G'。 -/ def ArithVariantsCond_38 : Prop := CharZeroCond_9 → TotalDegreeCoeffCond_5 → MvPolyCardCond_38 → MvPolyCardCond_60 →
  ∀ a G G', MatIsSymmCases a G G' → CardMvPolyCond_11 a G'
/-- 要求存在 J 等，使所列约束同时成立。 -/ def MvPolyCardCond_36 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), MonotoneCond a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r g : ℕ) (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ),
  card σ + r ≤ a → 𝒮.CardAbs ρ g → ∃ (J : Type) (_ : Fintype J) (D P : J → Polynomial (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)),
    (∀ j, NatDegreeBddDegreeCond (G g) (D j) ∧ NatDegreeBddDegreeCond (G g) (P j)) ∧ ∀ (S : Type) [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S),
      ((𝒮.Regular c t ϑ → (∀ i, aeval (𝒮.coordVar c t ϑ) (ρ i) = 0) ∧ ∀ j, 𝒮.coordVar c t ϑ (.inl (e j)) = t j) ↔
        ∀ j, evalDerivation c t ϑ 𝒮.W = 0 → evalDerivation (Sum.elim c Empty.elim) t ϑ (D j) ≠ 0 →
          evalDerivation (Sum.elim c Empty.elim) t ϑ (P j) = 0)
/-- 规定条件 CardMvPolyCond_9 a G'。 -/ def ArithVariantsCond_36 : Prop := PolyMvPolyCond_29 → MvPolyCardCond_36 → ∀ a G G', MatIsSymmCases a G G' → CardMvPolyCond_9 a G'
end Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
end
end

/- P.M29393 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
namespace IsUnitIffNatAbsEqCardUniqueTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.Variants.TowerComparisons.SubEqCases.SmulModByMonicModByMonicHomApplyTheory Arithmetic.Variants.TowerComparisons.SubEqCases.IsPoslyHomog
open Fintype (card)
section PairComm
variable {τ : Type} {w : ℕ}
/-- 规定所给表示的规模界。 -/ def SizedCond_2 (w e : ℕ) (F : Polynomial (MvPolynomial τ ℤ)) : Prop := Sized (w ^ e) (w ^ e) F
/-- 证明 4 * w ^ e ≤ w ^ (e + 1)。 -/ private theorem powBoundAux_943 (hw : 4 ≤ w) (e : ℕ) : 4 * w ^ e ≤ w ^ (e + 1) := by
  rw [pow_succ, mul_comm 4]
  exact Nat.mul_le_mul_left _ hw
/-- 证明 1 ≤ w ^ e。 -/ private theorem oneLePow_33 (hw : 4 ≤ w) (e : ℕ) : 1 ≤ w ^ e := Nat.one_le_pow _ _ (by omega)
/-- 证明条件 SizedCond_2 w e' F。 -/ theorem sizedCond_3 (hw : 4 ≤ w) {e e' : ℕ} (h : e ≤ e') {F : Polynomial (MvPolynomial τ ℤ)}
    (hF : SizedCond_2 w e F) : SizedCond_2 w e' F :=
  sizedAux hF (Nat.pow_le_pow_right (by omega) h) (Nat.pow_le_pow_right (by omega) h)
/-- 证明条件 SizedCond_2 w e F。 -/ theorem sizedCond_5 {e d b : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (hF : Sized d b F)
    (hd : d ≤ w ^ e) (hb : b ≤ w ^ e) : SizedCond_2 w e F :=
  sizedAux hF hd hb
/-- 证明条件 SizedCond_2 w (e + 1) (F + G)。 -/ theorem sizedCond_6 (hw : 4 ≤ w) {e : ℕ} {F G : Polynomial (MvPolynomial τ ℤ)} (hF : SizedCond_2 w e F)
    (hG : SizedCond_2 w e G) : SizedCond_2 w (e + 1) (F + G) := by
  have h4 := powBoundAux_943 hw e
  have h1 := oneLePow_33 hw e
  exact sizedAux (sizedAux_13 hF hG) (by omega) (by omega)
/-- 证明条件 SizedCond_2 w (e + 1) (F * G)。 -/ theorem sizedCond_4 (hw : 4 ≤ w) {e : ℕ} {F G : Polynomial (MvPolynomial τ ℤ)} (hF : SizedCond_2 w e F)
    (hG : SizedCond_2 w e G) : SizedCond_2 w (e + 1) (F * G) := by
  have h4 := powBoundAux_943 hw e
  have h1 := oneLePow_33 hw e
  exact sizedAux (sizedAux_3 hF hG) (by omega) (by omega)
/-- 证明条件 SizedCond_2 w (e + 3) F。 -/ theorem sizedCond_7 (hw : 4 ≤ w) {e k : ℕ} {F : Polynomial (MvPolynomial τ ℤ)}
    (hF : IsClosedIsOpenCond (w ^ e) (w ^ e) k F) (hk : k ≤ w) : SizedCond_2 w (e + 3) F := by
  have h1 := oneLePow_33 hw e
  have e3A : w ^ (e + 3) = w * (w * (w * w ^ e)) := by ring
  have hkA := Nat.mul_le_mul_right (w ^ e) hk
  have hwA := Nat.mul_le_mul_right (w * w ^ e) hw
  have hA : w ^ e ≤ w * w ^ e := Nat.le_mul_of_pos_left _ (by omega)
  have hB : w * w ^ e ≤ w * (w * w ^ e) := Nat.le_mul_of_pos_left _ (by omega)
  refine sizedAux hF ?_ ?_
  · rw [e3A]
    exact hkA.trans (hB.trans (Nat.le_mul_of_pos_left _ (by omega)))
  · rw [e3A]
    refine Nat.mul_le_mul hk ?_
    nlinarith
/-- 证明条件 SizedCond_2 w (e + 3) (F ^ k)。 -/ theorem sizedCond (hw : 4 ≤ w) {e k : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (hF : SizedCond_2 w e F)
    (hk : k ≤ w) : SizedCond_2 w (e + 3) (F ^ k) := by
  have h := succPowSucc_17 (mvPolyAux_588 (τ := τ) (w ^ e) (w ^ e)) hF k
  rw [zero_add, one_mul] at h
  exact sizedCond_7 hw h hk
/-- 证明条件 SizedCond_2。 -/ theorem sizedCondMembership {ι : Type} (hw : 4 ≤ w) {e : ℕ} (he : 2 ≤ e) (u : Finset ι)
    (f : ι → Polynomial (MvPolynomial τ ℤ)) (hu : u.card ≤ 2 ^ (w ^ 2)) (hf : ∀ i ∈ u, SizedCond_2 w e (f i)) :
    SizedCond_2 w (e + 1) (∑ i ∈ u, f i) := by
  have h := sizedMembership_3 u (fun _ => (1 : ℤ)) (e := w ^ 2) (by simpa using hu) f hf
  simp only [one_smul] at h
  have h2 : w ^ 2 ≤ w ^ e := Nat.pow_le_pow_right (by omega) he
  have h4 := powBoundAux_943 hw e
  exact sizedAux h (by omega) (by omega)
/-- 证明 k.factorial ≤ 2 ^ (w ^ 2)。 -/ private theorem factorialLePow_14 (hw : 4 ≤ w) {k : ℕ} (hk : k ≤ w) : k.factorial ≤ 2 ^ (w ^ 2) :=
  calc k.factorial ≤ k ^ k := Nat.factorial_le_pow k
    _ ≤ w ^ w := (Nat.pow_le_pow_left hk k).trans (Nat.pow_le_pow_right (by omega) hk)
    _ ≤ (2 ^ w) ^ w := Nat.pow_le_pow_left Nat.lt_two_pow_self.le w
    _ = 2 ^ (w ^ 2) := by rw [← pow_mul, sq]
/-- 证明条件 SizedCond_2 w (e + 4) M.det。 -/ theorem sizedCondDet {κ : Type} [Fintype κ] [DecidableEq κ] (hw : 4 ≤ w) {e : ℕ} (he : 2 ≤ e) (hκ : card κ ≤ w)
    (M : Matrix κ κ (Polynomial (MvPolynomial τ ℤ))) (hM : ∀ i j, SizedCond_2 w e (M i j)) :
    SizedCond_2 w (e + 4) M.det := by
  rw [Matrix.det_apply]
  have htermA : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm κ)), Sized (w ^ (e + 3)) (w ^ (e + 3)) (∏ i, M (p i) i) := by
    intro p _
    have h := sumMemProd_4 (fun i => M (p i) i) (fun i => hM (p i) i) (fun _ => 1) Finset.univ
    simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
    exact sizedCond_7 hw h hκ
  have hc : ∑ p ∈ (Finset.univ : Finset (Equiv.Perm κ)), ((Equiv.Perm.sign p : ℤˣ) : ℤ).natAbs ≤ 2 ^ (w ^ 2) := by
    simp only [Int.isUnit_iff_natAbs_eq.mp (Units.isUnit _), Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_perm]
    exact factorialLePow_14 hw hκ
  have h := sizedMembership_3 Finset.univ (fun p => ((Equiv.Perm.sign p : ℤˣ) : ℤ)) hc _ htermA
  simp only [Units.smul_def]
  have h2 : w ^ 2 ≤ w ^ (e + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 := powBoundAux_943 hw (e + 3)
  rw [show e + 3 + 1 = e + 4 by ring] at h3
  exact sizedAux h (Nat.pow_le_pow_right (by omega) (by omega)) (by omega)
end PairComm
section DepStdCond_2
variable {γ σ ι : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
/-- 用有限积定义 polynomialMvPoly_7。 -/ def polynomialMvPoly_7 (l : σ ⊕ Fin r) : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  ∏ l' ∈ Finset.univ.erase l, LocLocalTensorTensorData.lift Sum.inl (𝒮.A l')
/-- 用导数定义 valuationEqSubring。 -/ def valuationEqSubring : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  LocLocalTensorTensorData.lift Sum.inl (Polynomial.derivative 𝒮.W) * LocLocalTensorTensorData.lift Sum.inl 𝒮.B * ∏ l, LocLocalTensorTensorData.lift Sum.inl (𝒮.A l)
/-- 用积定义 polynomialMvPoly_78。 -/ def polynomialMvPoly_78 (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  LocLocalTensorTensorData.polynomialMvPoly_24 𝒮 Sum.inl Z l * polynomialMvPoly_7 𝒮 l
/-- 取值为 Sum.elim 0 (Pi.single j 1)。 -/ def mvPolyAux_962 (j : Fin s) : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ := Sum.elim 0 (Pi.single j 1)
/-- 用矩阵定义 matrixPoly_3。 -/ def matrixPoly_3 (I : Fin s → σ ⊕ Fin r) : Matrix (Fin s) (Fin s) (Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) :=
  Matrix.of fun j i => polynomialMvPoly_78 𝒮 (mvPolyAux_962 j) (I i)
/-- 用行列式定义 polynomialMvPoly_82。 -/ def polynomialMvPoly_82 (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  (DetFromBlocksInvOfEqNonsingInvTheory.matrixAux_663 (matrixPoly_3 𝒮 I) (fun i => polynomialMvPoly_78 𝒮 Z (I i)) (fun j => polynomialMvPoly_78 𝒮 (mvPolyAux_962 j) l)
    (polynomialMvPoly_78 𝒮 Z l)).det
variable {K : Type} [Field K] (p : γ ⊕ ι → K) (t : Fin s → K) (θ : K)
omit [Fintype γ] in
/-- 给出 evalDerivation p t θ F 的等价表达式。 -/ private theorem polynomialEq_199 (F : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) :
    evalDerivation p t θ F = Polynomial.eval₂RingHom (derivationAux_2 p t) θ F := rfl
omit [Fintype γ] [DecidableEq σ] in
/-- 证明两侧 evalDerivation 的值相同。 -/ theorem inlPoly : evalDerivation p t θ (valuationEqSubring (ι := ι) 𝒮) = evalDerivation (p ∘ Sum.inl) t θ (Polynomial.derivative 𝒮.W) *
    evalDerivation (p ∘ Sum.inl) t θ 𝒮.B * ∏ l, evalDerivation (p ∘ Sum.inl) t θ (𝒮.A l) := by
  simp only [valuationEqSubring, polynomialEq_199, map_mul, map_prod]
  simp only [← polynomialEq_199, LocLocalTensorTensorData.elimEq_17]
/-- 给出 evalDerivation 的计算公式。 -/ theorem valuationEqInl_2 (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (l : σ ⊕ Fin r)
    (h : evalDerivation p t θ (valuationEqSubring (ι := ι) 𝒮) ≠ 0) :
    evalDerivation p t θ (polynomialMvPoly_78 𝒮 Z l) =
      𝒮.valuationEq_9 (p ∘ Sum.inl) t θ (fun k => derivationAux_2 p t (Z k)) l * evalDerivation p t θ (valuationEqSubring (ι := ι) 𝒮) := by
  rw [inlPoly] at h ⊢
  have hW := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hB := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hA : ∀ l, evalDerivation (p ∘ Sum.inl) t θ (𝒮.A l) ≠ 0 := fun l =>
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) l (Finset.mem_univ l)
  have hc : evalDerivation p t θ (polynomialMvPoly_7 (ι := ι) 𝒮 l) =
      ∏ l' ∈ Finset.univ.erase l, evalDerivation (p ∘ Sum.inl) t θ (𝒮.A l') := by
    simp only [polynomialMvPoly_7, polynomialEq_199, map_prod]
    simp only [← polynomialEq_199, LocLocalTensorTensorData.elimEq_17]
  rw [polynomialMvPoly_78, polynomialEq_199, map_mul, ← polynomialEq_199, ← polynomialEq_199, hc,
    LocLocalTensorTensorData.embEqValEq 𝒮 Sum.inl p t θ Z l hW (hA l) hB,
    ← Finset.mul_prod_erase Finset.univ (fun l => evalDerivation (p ∘ Sum.inl) t θ (𝒮.A l)) (Finset.mem_univ l)]
  ring
omit [Fintype γ] in
/-- 逐点证明含导子的等式。 -/ theorem derivationGt_4 (j : Fin s) : (fun k => derivationAux_2 p t (mvPolyAux_962 (ι := ι) j k)) = Sum.elim (0 : γ → K) (Pi.single j 1) := by
  funext k
  rcases k with k | k
  · simp [mvPolyAux_962]
  · by_cases h : k = j
    · subst h; simp [mvPolyAux_962]
    · simp [mvPolyAux_962, h]
/-- 给出 matrixAux_663 的计算公式。 -/ theorem matrixEq_1159 {R : Type} [CommRing R] {m : ℕ} (x : R) (M : Matrix (Fin m) (Fin m) R) (a c : Fin m → R) (α : R) :
    DetFromBlocksInvOfEqNonsingInvTheory.matrixAux_663 (x • M) (x • a) (x • c) (x * α) = x • DetFromBlocksInvOfEqNonsingInvTheory.matrixAux_663 M a c α := by
  ext (i | i) (j | j) <;> simp [DetFromBlocksInvOfEqNonsingInvTheory.matrixAux_663]
/-- 证明两侧 evalDerivation 的值相同。 -/ theorem matrixPolyDet (I : Fin s → σ ⊕ Fin r) (h : evalDerivation p t θ (valuationEqSubring (ι := ι) 𝒮) ≠ 0) :
    evalDerivation p t θ (matrixPoly_3 (ι := ι) 𝒮 I).det = evalDerivation p t θ (valuationEqSubring (ι := ι) 𝒮) ^ s * 𝒮.adjugateEqPerm (p ∘ Sum.inl) t θ I := by
  rw [polynomialEq_199, RingHom.map_det]
  have hM : (Polynomial.eval₂RingHom (derivationAux_2 p t) θ).mapMatrix (matrixPoly_3 (ι := ι) 𝒮 I) =
      evalDerivation p t θ (valuationEqSubring (ι := ι) 𝒮) •
        Matrix.of fun j i => 𝒮.valuationEq_9 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i) := by
    ext j i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, matrixPoly_3, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      ← polynomialEq_199, valuationEqInl_2 𝒮 p t θ _ _ h, derivationGt_4]
    ring
  rw [hM, Matrix.det_smul, Fintype.card_fin]
  rfl
/-- 证明两侧 evalDerivation 的值相同。 -/ theorem matrixValEq_2 (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (I : Fin s → σ ⊕ Fin r)
    (l : σ ⊕ Fin r) (h : evalDerivation p t θ (valuationEqSubring (ι := ι) 𝒮) ≠ 0) :
    evalDerivation p t θ (polynomialMvPoly_82 𝒮 Z I l) = evalDerivation p t θ (valuationEqSubring (ι := ι) 𝒮) ^ (s + 1) *
      (DetFromBlocksInvOfEqNonsingInvTheory.matrixAux_663 (Matrix.of fun j i => 𝒮.valuationEq_9 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i))
        (fun i => 𝒮.valuationEq_9 (p ∘ Sum.inl) t θ (fun k => derivationAux_2 p t (Z k)) (I i))
        (fun j => 𝒮.valuationEq_9 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) l)
        (𝒮.valuationEq_9 (p ∘ Sum.inl) t θ (fun k => derivationAux_2 p t (Z k)) l)).det := by
  rw [polynomialMvPoly_82, polynomialEq_199, DetFromBlocksInvOfEqNonsingInvTheory.matrixEq_585]
  set x := evalDerivation p t θ (valuationEqSubring (ι := ι) 𝒮)
  have e : DetFromBlocksInvOfEqNonsingInvTheory.matrixAux_663 ((matrixPoly_3 (ι := ι) 𝒮 I).map (Polynomial.eval₂RingHom (derivationAux_2 p t) θ))
      ((Polynomial.eval₂RingHom (derivationAux_2 p t) θ) ∘ fun i => polynomialMvPoly_78 𝒮 Z (I i))
      ((Polynomial.eval₂RingHom (derivationAux_2 p t) θ) ∘ fun j => polynomialMvPoly_78 𝒮 (mvPolyAux_962 j) l)
      ((Polynomial.eval₂RingHom (derivationAux_2 p t) θ) (polynomialMvPoly_78 𝒮 Z l)) =
      DetFromBlocksInvOfEqNonsingInvTheory.matrixAux_663 (x • Matrix.of fun j i => 𝒮.valuationEq_9 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i))
        (x • fun i => 𝒮.valuationEq_9 (p ∘ Sum.inl) t θ (fun k => derivationAux_2 p t (Z k)) (I i))
        (x • fun j => 𝒮.valuationEq_9 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) l)
        (x * 𝒮.valuationEq_9 (p ∘ Sum.inl) t θ (fun k => derivationAux_2 p t (Z k)) l) := by
    congr 1
    · ext j i
      simp only [Matrix.map_apply, matrixPoly_3, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← polynomialEq_199,
        valuationEqInl_2 𝒮 p t θ _ _ h, derivationGt_4, x]
      ring
    · funext i
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← polynomialEq_199,
        valuationEqInl_2 𝒮 p t θ _ _ h, x]
      ring
    · funext j
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← polynomialEq_199,
        valuationEqInl_2 𝒮 p t θ _ _ h, derivationGt_4, x]
      ring
    · rw [← polynomialEq_199, valuationEqInl_2 𝒮 p t θ _ _ h]
      ring
  rw [e, matrixEq_1159, Matrix.det_smul]
  simp
omit [Fintype γ] [DecidableEq σ] in
/-- 证明两组条件等价。 -/ theorem regularIffCoeff (c : γ → K) (l : σ ⊕ Fin r) (hW : evalDerivation c t θ 𝒮.W = 0) :
    𝒮.Regular c t θ ↔ evalDerivation c t θ (Polynomial.derivative 𝒮.W) * evalDerivation c t θ 𝒮.B *
      ∏ l, evalDerivation c t θ (𝒮.A l) ≠ 0 := by
  simp only [FldZeroZero.Regular, FldZeroZero.coordVar, hW, true_and, ne_eq, div_eq_zero_iff, not_or, mul_eq_zero,
    Finset.prod_eq_zero_iff, Finset.mem_univ, not_exists]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, (h2 l).2⟩, fun l => (h2 l).1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun l => ⟨h3 l, h2⟩⟩
end DepStdCond_2
section Values
variable {S S' V : Type} [Field S] [Field S'] [Algebra S S'] [Fintype V] [DecidableEq V]
/-- 给出 m 的计算公式。 -/ theorem addGtAlgebraMap {n : ℕ} (Y : (V → Fin (n + 1)) → S) (x : V → S') (m : S') (hm : m ≠ 0) :
    m ^ n * aeval (fun v => x v / m) (∑ μ ∈ Finset.univ.filter (fun μ : V → Fin (n + 1) => ∑ i, (μ i : ℕ) ≤ n),
      monomial (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)) (Y μ)) =
    ∑ μ ∈ Finset.univ.filter (fun μ : V → Fin (n + 1) => ∑ i, (μ i : ℕ) ≤ n),
      algebraMap S S' (Y μ) * ((∏ v, x v ^ (μ v : ℕ)) * m ^ (n - ∑ v, (μ v : ℕ))) := by
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hμ' : ∑ v, (μ v : ℕ) ≤ n := (Finset.mem_filter.mp hμ).2
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Finsupp.coe_equivFunOnFinite_symm, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ hm hμ']
  field_simp
end Values
/-- 给出 N 的计算公式。 -/ theorem sumEq_669 {K : Type} [Field K] {n : ℕ} (N d m : K) (hd : d ≠ 0) (q : Fin n → K) :
    N ^ n * m ^ n + ∑ k : Fin n, m ^ n * q k * N ^ (k : ℕ) * d ^ (n - k) =
      d ^ n * m ^ n * ((N / d) ^ n + ∑ k : Fin n, q k * (N / d) ^ (k : ℕ)) := by
  rw [mul_add, Finset.mul_sum]
  congr 1
  · rw [div_pow]
    field_simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    have e : d ^ n = d ^ (k : ℕ) * d ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' k.2.le]
    rw [e, div_pow]
    field_simp
section Main
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
/-- 用多元多项式定义 mvPolyAux_786。 -/ def mvPolyAux_786 (n : ℕ) (b : Fin (card σ)) : γ ⊕ Fin s → MvPolynomial ((γ ⊕ CardCarrier_3 γ σ s r n) ⊕ Fin s) ℤ :=
  Sum.elim (fun k => X (Sum.inl (Sum.inr (Sum.inl (b, k))))) 0
/-- 用有限和定义 polynomialMvPoly_84。 -/ def polynomialMvPoly_84 {n : ℕ} (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n) :
    Polynomial (MvPolynomial ((γ ⊕ CardCarrier_3 γ σ s r n) ⊕ Fin s) ℤ) :=
  ∑ m ∈ Finset.univ.filter (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    Polynomial.C (X (Sum.inl (Sum.inr (Sum.inr (Sum.inl (b, I, l, k, m)))))) *
      ((∏ I', (matrixPoly_3 𝒮 I').det ^ (m I' : ℕ)) * (matrixPoly_3 𝒮 I).det ^ (n - ∑ I', (m I' : ℕ)))
/-- 用行列式定义 polynomialMvPoly_75。 -/ def polynomialMvPoly_75 (n : ℕ) (I : Fin s → σ ⊕ Fin r) : Polynomial (MvPolynomial ((γ ⊕ CardCarrier_3 γ σ s r n) ⊕ Fin s) ℤ) :=
  valuationEqSubring 𝒮 * (matrixPoly_3 𝒮 I).det
/-- 用矩阵定义 polynomialMvPoly_67。 -/ def polynomialMvPoly_67 (n : ℕ) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ CardCarrier_3 γ σ s r n) ⊕ Fin s) ℤ) :=
  polynomialMvPoly_82 𝒮 (mvPolyAux_786 n b) I l ^ n * (matrixPoly_3 𝒮 I).det ^ n +
    ∑ k : Fin n, polynomialMvPoly_84 𝒮 b I l k * polynomialMvPoly_82 𝒮 (mvPolyAux_786 n b) I l ^ (k : ℕ) * polynomialMvPoly_75 𝒮 n I ^ (n - k)
variable {n : ℕ} {S S' : Type} [Field S] [Field S'] [Algebra S S'] (c : γ → S) (u : CardCarrier_3 γ σ s r n → S)
  (t : Fin s → S') (ϑ : S')
/-- 证明两侧 evalDerivation 的值相同。 -/ theorem algebraMapValEq (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r)
    (hΔ : evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (valuationEqSubring (ι := CardCarrier_3 γ σ s r n) 𝒮) ≠ 0)
    (hminAux : 𝒮.adjugateEqPerm (algebraMap S S' ∘ c) t ϑ I ≠ 0) (y : Fin s → S')
    (hy : ∀ j, 𝒮.valuationEq_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ cardAux_32 u b) y) (I j) = 0) :
    evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (polynomialMvPoly_67 𝒮 n b I l) =
      evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (polynomialMvPoly_75 𝒮 n I) ^ n *
        evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (matrixPoly_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I).det ^ n *
      (𝒮.valuationEq_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ cardAux_32 u b) y) l ^ n +
        ∑ k, aeval (fun I' => 𝒮.adjugateEqPerm (algebraMap S S' ∘ c) t ϑ I' / 𝒮.adjugateEqPerm (algebraMap S S' ∘ c) t ϑ I)
          (cardMvPoly u b I l k) * 𝒮.valuationEq_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ cardAux_32 u b) y) l ^ (k : ℕ)) := by
  set p := algebraMap S S' ∘ Sum.elim c u with hp
  have hpc : p ∘ Sum.inl = algebraMap S S' ∘ c := rfl
  set Δ := evalDerivation p t ϑ (valuationEqSubring (ι := CardCarrier_3 γ σ s r n) 𝒮) with hPeriodPairEq_2
  have hmm : ∀ I', evalDerivation p t ϑ (matrixPoly_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I').det =
      Δ ^ s * 𝒮.adjugateEqPerm (algebraMap S S' ∘ c) t ϑ I' := fun I' => matrixPolyDet 𝒮 p t ϑ I' hΔ
  set iffIdealMemSpanSingleton := evalDerivation p t ϑ (matrixPoly_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I).det with evalDerivationMatrixPoly
  have hmI : iffIdealMemSpanSingleton ≠ 0 := by rw [evalDerivationMatrixPoly, hmm]; exact mul_ne_zero (pow_ne_zero _ hΔ) hminAux
  have hdir : (fun k => derivationAux_2 p t (mvPolyAux_786 (s := s) (r := r) n b k)) = Sum.elim (algebraMap S S' ∘ cardAux_32 u b) 0 := by
    funext k
    rcases k with k | k <;> simp [mvPolyAux_786, derivationAux_2, p, cardAux_32]
  have hN := matrixValEq_2 𝒮 p t ϑ (mvPolyAux_786 n b) I l hΔ
  rw [hdir, hpc] at hN
  have hy' : ∀ j, 𝒮.valuationEq_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ cardAux_32 u b) 0) (I j) +
      ∑ j', y j' * 𝒮.valuationEq_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j' 1)) (I j) = 0 := fun j => by
    rw [← LocLocalTensorTensorData.valuationEqEq_13]
    exact hy j
  have hbdAux := DetFromBlocksInvOfEqNonsingInvTheory.detEqMatrix_6 (Matrix.of fun j i =>
    𝒮.valuationEq_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)) hminAux
    (fun i => 𝒮.valuationEq_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ cardAux_32 u b) 0) (I i))
    (fun j => 𝒮.valuationEq_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) l)
    (𝒮.valuationEq_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ cardAux_32 u b) 0) l) y hy'
  have hx : evalDerivation p t ϑ (polynomialMvPoly_82 𝒮 (mvPolyAux_786 n b) I l) / (Δ * iffIdealMemSpanSingleton) =
      𝒮.valuationEq_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ cardAux_32 u b) y) l := by
    rw [hN, ← hbdAux, evalDerivationMatrixPoly, hmm, LocLocalTensorTensorData.valuationEqEq_13 𝒮 (algebraMap S S' ∘ c) t ϑ (algebraMap S S' ∘ cardAux_32 u b) y l]
    have hm' : (Matrix.of fun j i =>
        𝒮.valuationEq_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det ≠ 0 := hminAux
    field_simp
    simp only [FldZeroZero.adjugateEqPerm, ← hPeriodPairEq_2]
    ring
  have hD : evalDerivation p t ϑ (polynomialMvPoly_75 𝒮 n I) = Δ * iffIdealMemSpanSingleton := Polynomial.eval₂_mul _ _
  have hH : ∀ k : Fin n, evalDerivation p t ϑ (polynomialMvPoly_84 𝒮 b I l k) =
      iffIdealMemSpanSingleton ^ n * aeval (fun I' => 𝒮.adjugateEqPerm (algebraMap S S' ∘ c) t ϑ I' / 𝒮.adjugateEqPerm (algebraMap S S' ∘ c) t ϑ I)
        (cardMvPoly u b I l k) := by
    intro k
    have infPlace41 : (fun I' => 𝒮.adjugateEqPerm (algebraMap S S' ∘ c) t ϑ I' / 𝒮.adjugateEqPerm (algebraMap S S' ∘ c) t ϑ I) =
        fun I' => evalDerivation p t ϑ (matrixPoly_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I').det / iffIdealMemSpanSingleton := by
      funext I'
      rw [evalDerivationMatrixPoly, hmm, hmm, mul_div_mul_left _ _ (pow_ne_zero _ hΔ)]
    rw [infPlace41, show cardMvPoly u b I l k = ∑ m ∈ Finset.univ.filter
      (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
        monomial (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) (u (.inr (.inl (b, I, l, k, m)))) from rfl,
      addGtAlgebraMap (fun m => u (.inr (.inl (b, I, l, k, m))))
        (fun I' => evalDerivation p t ϑ (matrixPoly_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I').det) iffIdealMemSpanSingleton hmI]
    simp only [polynomialMvPoly_84, polynomialEq_199, map_sum, map_mul, map_prod, map_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    simp [derivationAux_2, p]
  rw [polynomialEq_199, polynomialMvPoly_67]
  simp only [map_add, map_mul, map_pow, map_sum, ← polynomialEq_199, hH, hD]
  rw [sumEq_669 _ _ _ (mul_ne_zero hΔ hmI), hx]
end Main
section Bounds
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) {w g : ℕ}
omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
/-- 证明条件 SizedCond_2。 -/ theorem sizedCondLift {ι : Type} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : Sized g (g + g) h)
    (hg : g + g ≤ w ^ 2) : SizedCond_2 w 2 (LocLocalTensorTensorData.lift (π := γ ⊕ ι) (s := s) Sum.inl h) :=
  sizedCond_5 (LocLocalTensorTensorData.sizedLift Sum.inl_injective hh) (by omega) hg
omit [Fintype γ] in
/-- 证明条件 SizedCond_2。 -/ theorem sizedCond_10 {ι : Type} (hw : 4 ≤ w) (hA : ∀ l, Sized g g (𝒮.A l)) (hg : g + g ≤ w ^ 2)
    (hι : card (σ ⊕ Fin r) ≤ w) (l : σ ⊕ Fin r) : SizedCond_2 w 5 (polynomialMvPoly_7 (ι := ι) 𝒮 l) := by
  have h := sumMemProd_4 (fun l' => LocLocalTensorTensorData.lift (π := γ ⊕ ι) (s := s) Sum.inl (𝒮.A l'))
    (fun l' => sizedCondLift (sizedAux (hA l') le_rfl (by omega)) hg) (fun _ => 1) (Finset.univ.erase l)
  simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one] at h
  exact sizedCond_7 hw h ((Finset.card_erase_le).trans (by rw [Finset.card_univ]; exact hι))
omit [Fintype γ] [DecidableEq σ] in
/-- 证明条件 SizedCond_2。 -/ theorem sizedCond_9 {ι : Type} (hw : 4 ≤ w) (hW : Sized g g 𝒮.W) (hB : Sized g g 𝒮.B)
    (hA : ∀ l, Sized g g (𝒮.A l)) (hg : g + g ≤ w ^ 2) (hι : card (σ ⊕ Fin r) ≤ w) :
    SizedCond_2 w 6 (valuationEqSubring (ι := ι) 𝒮) := by
  have hW' := sizedCondLift (ι := ι) (sizedDerivative hW) hg
  have hB' := sizedCondLift (ι := ι) (sizedAux hB le_rfl (by omega)) hg
  have h := sumMemProd_4 (fun l => LocLocalTensorTensorData.lift (π := γ ⊕ ι) (s := s) Sum.inl (𝒮.A l))
    (fun l => sizedCondLift (sizedAux (hA l) le_rfl (by omega)) hg) (fun _ => 1) Finset.univ
  simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
  exact sizedCond_4 hw (sizedCond_3 hw (by norm_num) (sizedCond_4 hw hW' hB')) (sizedCond_7 hw h hι)
/-- 证明条件 SizedCond_2。 -/ theorem sizedCond_8 {ι : Type} (hw : 4 ≤ w) (hW : Sized g g 𝒮.W) (hB : Sized g g 𝒮.B)
    (hA : ∀ l, Sized g g (𝒮.A l)) (hg : 9 * (g + 1) + 5 + (card γ + s) ≤ w ^ 2) (hι : card (σ ⊕ Fin r) ≤ w)
    (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (hZImpl : ∀ k, BddDegA (g + 1) (Z k)) (l : σ ⊕ Fin r) :
    SizedCond_2 w 6 (polynomialMvPoly_78 𝒮 Z l) := by
  have h := LocLocalTensorTensorData.sizedCard 𝒮 Sum.inl_injective hZImpl (sizedAux hW (by omega) (by omega))
    (sizedAux hB (by omega) (by omega)) l (sizedAux (hA l) (by omega) (by omega))
  have h2 : SizedCond_2 w 2 (LocLocalTensorTensorData.polynomialMvPoly_24 𝒮 Sum.inl Z l) := sizedCond_5 h (by omega) hg
  exact sizedCond_4 hw (sizedCond_3 hw (by norm_num) h2) (sizedCond_10 𝒮 hw hA (by omega) hι l)
omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
/-- 证明条件 SizedCond_2。 -/ theorem sizedCond_2 {τ : Type} {m e : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial (MvPolynomial τ ℤ)))
    (a c : Fin m → Polynomial (MvPolynomial τ ℤ)) (α : Polynomial (MvPolynomial τ ℤ))
    (hM : ∀ i j, SizedCond_2 w e (M i j)) (ha : ∀ i, SizedCond_2 w e (a i)) (hc : ∀ j, SizedCond_2 w e (c j))
    (hα : SizedCond_2 w e α) : ∀ i j, SizedCond_2 w e (DetFromBlocksInvOfEqNonsingInvTheory.matrixAux_663 M a c α i j) := by
  rintro (i | i) (j | j)
  · exact hM i j
  · exact hc i
  · exact ha j
  · exact hα
omit [Fintype γ] in
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeMvPoly_87 {ι : Type} (j : Fin s) (k : γ ⊕ Fin s) :
    BddDegA (g + 1) (mvPolyAux_962 (γ := γ) (ι := ι) j k) := by
  rcases k with k | k
  · exact boundedDegree_15 (MvPolyBddDegreeCond.boundedDegreeMvPoly_3 0) (Nat.zero_le _)
  · by_cases h : k = j
    · subst h
      simpa [mvPolyAux_962] using boundedDegree_15 (Arithmetic.MvPolyIsHomogCond_7.ExplicitInequalities.Sized.ArithExplicitInequalities_2.boundedDegreeMvPoly_2) (Nat.zero_le (g + 1))
    · simpa [mvPolyAux_962, h] using MvPolyBddDegreeCond.boundedDegreeMvPoly_3 (σ := (γ ⊕ ι) ⊕ Fin s) (g + 1)
omit [Fintype γ] [DecidableEq σ] in
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeMvPoly_111 {n : ℕ} (b : Fin (card σ)) (k : γ ⊕ Fin s) :
    BddDegA (g + 1) (mvPolyAux_786 (s := s) (r := r) n b k) := by
  rcases k with k | k
  · exact boundedDegree_15 (MvPolyBddDegreeCond.boundedDegreeMvPoly _) (by omega)
  · exact MvPolyBddDegreeCond.boundedDegreeMvPoly_3 _
/-- 证明条件 SizedCond_2。 -/ theorem detHcard {n : ℕ} (hw : 4 ≤ w)
    (hdetAux : ∀ I', SizedCond_2 w 10 (matrixPoly_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I').det) (hn : n ≤ w)
    (hcard : card ((Fin s → σ ⊕ Fin r) → Fin (n + 1)) ≤ 2 ^ (w ^ 2)) (b : Fin (card σ))
    (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n) : SizedCond_2 w 15 (polynomialMvPoly_84 𝒮 b I l k) := by
  refine sizedCondMembership hw (by norm_num) _ _
    ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]; exact hcard)) fun m hm => ?_
  have hm' := (Finset.mem_filter.mp hm).2
  have h := succPowSucc_17 (sumMemProd_4 (fun I' => (matrixPoly_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I').det) hdetAux
    (fun I' => (m I' : ℕ)) Finset.univ) (hdetAux I) (n - ∑ I', (m I' : ℕ))
  rw [Nat.add_sub_cancel' hm'] at h
  have hC : SizedCond_2 w 13 (Polynomial.C (X (Sum.inl (Sum.inr (Sum.inr (Sum.inl (b, I, l, k, m))))) :
      MvPolynomial ((γ ⊕ CardCarrier_3 γ σ s r n) ⊕ Fin s) ℤ)) :=
    sizedCond_5 (sizedPoly (MvPolyBddDegreeCond.boundedDegreeMvPoly _)) (Nat.zero_le _) (oneLePow_33 hw 13)
  exact sizedCond_4 hw hC (sizedCond_7 hw h hn)
/-- 证明条件 SizedCond_2。 -/ theorem sizedCondMatrixPoly {n : ℕ} (hw : 4 ≤ w) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r)
    (hN : SizedCond_2 w 10 (polynomialMvPoly_82 𝒮 (mvPolyAux_786 (s := s) (r := r) n b) I l))
    (hm : SizedCond_2 w 10 (matrixPoly_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I).det)
    (hH : ∀ k : Fin n, SizedCond_2 w 15 (polynomialMvPoly_84 𝒮 b I l k)) (hD : SizedCond_2 w 11 (polynomialMvPoly_75 𝒮 n I)) (hn : n ≤ w) :
    SizedCond_2 w 19 (polynomialMvPoly_67 𝒮 n b I l) := by
  unfold polynomialMvPoly_67
  have h1 := sizedCond_4 hw (sizedCond hw hN hn) (sizedCond hw hm hn)
  have h2 : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      SizedCond_2 w 17 (polynomialMvPoly_84 𝒮 b I l k * polynomialMvPoly_82 𝒮 (mvPolyAux_786 n b) I l ^ (k : ℕ) * polynomialMvPoly_75 𝒮 n I ^ (n - k)) := by
    intro k _
    exact sizedCond_4 hw (sizedCond_4 hw (hH k)
      (sizedCond_3 hw (by norm_num) (sizedCond hw hN (k.2.le.trans hn))))
      (sizedCond_3 hw (by norm_num) (sizedCond hw hD ((Nat.sub_le _ _).trans hn)))
  have hcard : (Finset.univ : Finset (Fin n)).card ≤ 2 ^ (w ^ 2) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hn.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) w)))
  exact sizedCond_6 hw (sizedCond_3 hw (by norm_num) h1) (sizedCondMembership hw (by norm_num) _ _ hcard h2)
end Bounds
end IsUnitIffNatAbsEqCardUniqueTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.Variants.TowerComparisons.SubEqCases.SmulModByMonicModByMonicHomApplyTheory IsUnitIffNatAbsEqCardUniqueTheory
open Fintype (card)
/-- 证明条件 MvPolyCardCond_28。 -/ theorem cardPos_7 : MvPolyCardCond_28 := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS b I l
  set w := a + g + 4 with starAux_8
  have hw : 4 ≤ w := by omega
  have hσ : 0 < card σ := Fin.pos b
  have hN : card σ + r + 1 ≤ a := (Nat.le_self_pow (by omega) _).trans ha
  have hι : card (σ ⊕ Fin r) ≤ w := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hMulMemAdjoin : s ≤ w := by omega
  have hLe_49 : n ≤ w := by omega
  have hγ : card γ ≤ g := hS.1
  have hg2 : 9 * (g + 1) + 5 + (card γ + s) ≤ w ^ 2 := by nlinarith
  have hV : card (Fin s → σ ⊕ Fin r) ≤ w := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    calc (card σ + r) ^ s ≤ (card σ + r + 1) ^ (card σ + 1) :=
          (Nat.pow_le_pow_left (Nat.le_succ _) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ w := by omega
  have hcard : card ((Fin s → σ ⊕ Fin r) → Fin (n + 1)) ≤ 2 ^ (w ^ 2) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    calc (n + 1) ^ card (Fin s → σ ⊕ Fin r) ≤ (2 ^ w) ^ w :=
          (Nat.pow_le_pow_left ((by omega : n + 1 ≤ w).trans Nat.lt_two_pow_self.le) _).trans
            (Nat.pow_le_pow_right (Nat.one_le_two_pow) hV)
      _ = 2 ^ (w ^ 2) := by rw [← pow_mul, sq]
  have hfin : w ^ 19 ≤ G g := by
    have hf := hG.2 g
    unfold arithmeticAux at hf
    calc w ^ 19 ≤ ((a + g + 2) ^ 2) ^ 19 := Nat.pow_le_pow_left (by nlinarith) 19
      _ = (a + g + 2) ^ 38 := by rw [← pow_mul]
      _ ≤ (a + g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ ≤ G g := hf
  have hW : Sized g g 𝒮.W := hS.2.1
  have hB : Sized g g 𝒮.B := hS.2.2.1
  have hA : ∀ l, Sized g g (𝒮.A l) := hS.2.2.2.1
  have hSupportedEqSubalgebra := sizedCond_9 (ι := CardCarrier_3 γ σ s r n) 𝒮 hw hW hB hA (by omega) hι
  have hT : ∀ j l', SizedCond_2 w 6 (polynomialMvPoly_78 𝒮 (mvPolyAux_962 (ι := CardCarrier_3 γ σ s r n) j) l') := fun j l' =>
    sizedCond_8 𝒮 hw hW hB hA hg2 hι _ (fun k => boundedDegreeMvPoly_87 j k) l'
  have hL : ∀ l', SizedCond_2 w 6 (polynomialMvPoly_78 𝒮 (mvPolyAux_786 (s := s) (r := r) n b) l') := fun l' =>
    sizedCond_8 𝒮 hw hW hB hA hg2 hι _ (fun k => boundedDegreeMvPoly_111 (r := r) b k) l'
  have hdetAux : ∀ I', SizedCond_2 w 10 (matrixPoly_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I').det := fun I' =>
    sizedCondDet hw (by norm_num) (by rw [Fintype.card_fin]; exact hMulMemAdjoin) _ fun j i => hT j (I' i)
  have hMulEqEqSqrt : SizedCond_2 w 10 (polynomialMvPoly_82 𝒮 (mvPolyAux_786 (s := s) (r := r) n b) I l) :=
    sizedCondDet hw (by norm_num) (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]; omega) _
      (sizedCond_2 _ _ _ _ (fun j i => hT j (I i)) (fun i => hL (I i)) (fun j => hT j l) (hL l))
  have hDs : SizedCond_2 w 11 (polynomialMvPoly_75 𝒮 n I) :=
    sizedCond_4 hw (sizedCond_3 hw (by norm_num) hSupportedEqSubalgebra) (hdetAux I)
  have hPs := sizedCondMatrixPoly 𝒮 hw b I l hMulEqEqSqrt (hdetAux I) (detHcard 𝒮 hw hdetAux hLe_49 hcard b I l) hDs hLe_49
  refine ⟨polynomialMvPoly_75 𝒮 n I, polynomialMvPoly_67 𝒮 n b I l, ?_, ?_, ?_⟩
  · have h11Aux : w ^ 11 ≤ w ^ 19 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact sizedAux hDs (h11Aux.trans hfin) (h11Aux.trans hfin)
  · exact sizedAux hPs hfin hfin
  intro S _ S' _ _ c u t ϑ
  dsimp only
  have hpc : (algebraMap S S' ∘ Sum.elim c u) ∘ Sum.inl = algebraMap S S' ∘ c := rfl
  have hRegularIff : evalDerivation (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → (𝒮.Regular (algebraMap S S' ∘ c) t ϑ ↔
      evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (valuationEqSubring (ι := CardCarrier_3 γ σ s r n) 𝒮) ≠ 0) := fun hPolyGtMap => by
    rw [inlPoly, hpc]
    exact regularIffCoeff 𝒮 t ϑ _ l hPolyGtMap
  have hDv : evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (polynomialMvPoly_75 𝒮 n I) =
      evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (valuationEqSubring (ι := CardCarrier_3 γ σ s r n) 𝒮) *
        evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (matrixPoly_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I).det :=
    Polynomial.eval₂_mul _ _
  constructor
  · intro mainAux_2 hPolyGtMap hD
    rw [hDv] at hD
    have hΔ := left_ne_zero_of_mul hD
    have hmI := right_ne_zero_of_mul hD
    rw [matrixPolyDet 𝒮 _ t ϑ I hΔ] at hmI
    have hminAux : 𝒮.adjugateEqPerm (algebraMap S S' ∘ c) t ϑ I ≠ 0 := right_ne_zero_of_mul hmI
    have hreg := (hRegularIff hPolyGtMap).mpr hΔ
    obtain ⟨y, hy⟩ := DetFromBlocksInvOfEqNonsingInvTheory.evalE30 (Matrix.of fun j i =>
      𝒮.valuationEq_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)) hminAux
      (fun i => 𝒮.valuationEq_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ cardAux_32 u b) 0) (I i))
    have hvAux : ∀ j, 𝒮.valuationEq_9 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ cardAux_32 u b) y) (I j) = 0 :=
      fun j => by rw [LocLocalTensorTensorData.valuationEqEq_13]; exact hy j
    rw [algebraMapValEq 𝒮 c u t ϑ b I l hΔ hminAux y hvAux, mainAux_2 hreg y hminAux hvAux, mul_zero]
  · intro mainAux hreg y hminAux hvAux
    have hΔ := (hRegularIff hreg.1).mp hreg
    have hm0 : evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (matrixPoly_3 (ι := CardCarrier_3 γ σ s r n) 𝒮 I).det ≠ 0 := by
      rw [matrixPolyDet 𝒮 _ t ϑ I hΔ]
      exact mul_ne_zero (pow_ne_zero _ hΔ) hminAux
    have hP := mainAux hreg.1 (by rw [hDv]; exact mul_ne_zero hΔ hm0)
    rw [algebraMapValEq 𝒮 c u t ϑ b I l hΔ hminAux y hvAux] at hP
    refine (mul_eq_zero.mp hP).resolve_left ?_
    rw [hDv]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hΔ hm0)) (pow_ne_zero _ hm0)
end Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
end
end

/- P.M31936 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond
open Arithmetic.Variants.TowerComparisons.SubEqCases.LocLocalTensorTensorData (valuationEqEq_13 valuationEqEq_31 polynomialMvPoly_24 embEqValEq sizedCard
  elimEq_17 sizedLift)
open Arithmetic.Variants.TowerComparisons.SubEqCases.SmulModByMonicModByMonicHomApplyTheory (Sized sizedDerivative)
open Fintype (card)
open scoped Matrix
namespace SubstEquivalenceTheory
section Subst
variable {π : Type} {s : ℕ}
/-- 用多元多项式定义 subst。 -/ def subst (pt : Fin s → π) (θ : π) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) →+* MvPolynomial π ℤ :=
  Polynomial.eval₂RingHom (rename (Sum.elim id pt)).toRingHom (X θ)
/-- 给出 aeval q (subst pt θ f) 的等价表达式。 -/ theorem aevalEq_15 {S : Type} [CommRing S] (pt : Fin s → π) (θ : π) (q : π → S)
    (f : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ)) :
    aeval q (subst pt θ f) = evalDerivation q (q ∘ pt) (q θ) f := by
  rw [subst, Polynomial.coe_eval₂RingHom, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, evalDerivation]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun m => by simp [derivationAux_2]) fun i => ?_
    rcases i with k | j <;> simp [derivationAux_2]
  · simp
/-- 证明 (subst pt θ f) 满足规模界 (b + 2 * d + 1)。 -/ theorem boundedDegree_107 (pt : Fin s → π) (θ : π) {d b : ℕ} {f : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ)}
    (hf : Sized d b f) : BddDegA (b + 2 * d + 1) (subst pt θ f) := by
  rw [subst, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hf.1)]
  have := boundedDegreeMembership_2 (Finset.range (d + 1))
    (fun k => (rename (Sum.elim id pt)).toRingHom (f.coeff k) * X θ ^ k) fun k hk =>
      boundedDegree (g' := b + d) (by have := Finset.mem_range.mp hk; omega)
        (boundedDegree_3 (boundedDegreeRename (hf.2 k) _) (boundedDegree_4 (boundedDegreeMvPoly θ) k))
  rw [Finset.card_range] at this
  exact boundedDegree (by omega) this
end Subst
section Field
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [Field S] {s r : ℕ}
  (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
omit [Fintype γ] in
/-- 证明两组条件等价。 -/ theorem regularIffCoeff : 𝒮.Regular c t ϑ ↔ evalDerivation c t ϑ 𝒮.W = 0 ∧
    evalDerivation c t ϑ (Polynomial.derivative 𝒮.W) * ∏ l, (evalDerivation c t ϑ (𝒮.A l) * evalDerivation c t ϑ 𝒮.B) ≠ 0 := by
  simp only [FldZeroZero.Regular, FldZeroZero.coordVar, ne_eq, div_eq_zero_iff, not_or, mul_eq_zero, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, not_exists]
/-- 用赋值定义 elimValEq_2。 -/ def elimValEq_2 (z : Fin (card σ) → γ → S) (p : Fin (card σ) ⊕ Fin s) (l : σ ⊕ Fin r) : S :=
  p.elim (fun b => 𝒮.valuationEq_9 c t ϑ (Sum.elim (z b) 0) l) fun j => 𝒮.valuationEq_9 c t ϑ (Sum.elim 0 (Pi.single j 1)) l
/-- 给出 valuationEq_9 的计算公式。 -/ theorem valuationEqEqElim (z : Fin (card σ) → γ → S) (y : Fin s → S) (y' : Fin (card σ) → S) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 c t ϑ (Sum.elim (∑ b, y' b • z b) y) l = ∑ p, elimValEq_2 𝒮 c t ϑ z p l * Sum.elim y' y p := by
  rw [valuationEqEq_13, valuationEqEq_31, Fintype.sum_sum_type]
  simp only [elimValEq_2, Sum.elim_inl, Sum.elim_inr, mul_comm]
/-- 证明两组条件等价。 -/ theorem submodMembership_25 (z : Fin (card σ) → γ → S) : 𝒮.ValEqElimCond c t ϑ z ↔
    ∀ v : σ → S, ∃ x, (Matrix.of fun i p => elimValEq_2 𝒮 c t ϑ z p (.inl i)) *ᵥ x = v := by
  constructor
  · intro h v
    obtain ⟨y, y', hy⟩ := h v
    refine ⟨Sum.elim y' y, funext fun i => ?_⟩
    rw [hy i, valuationEqEqElim]
    simp [Matrix.mulVec, dotProduct]
  · intro h v
    obtain ⟨x, hx⟩ := h v
    refine ⟨x ∘ Sum.inr, x ∘ Sum.inl, fun i => ?_⟩
    rw [valuationEqEqElim, ← hx, Sum.elim_comp_inl_inr]
    simp [Matrix.mulVec, dotProduct]
omit [Fintype γ] [Fintype σ] in
/-- 证明两组条件等价。 -/ theorem matrixEqV_5 {κ : Type} [Fintype κ] (M : Matrix σ κ S) (δ : σ → S) (hδ : ∀ i, δ i ≠ 0) :
    (∀ v : σ → S, ∃ x, M *ᵥ x = v) ↔ ∀ v : σ → S, ∃ x, (Matrix.of fun i p => δ i * M i p) *ᵥ x = v := by
  have key : ∀ x, (Matrix.of fun i p => δ i * M i p) *ᵥ x = fun i => δ i * (M *ᵥ x) i := by
    intro x; funext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  constructor
  · intro h v
    obtain ⟨x, hx⟩ := h fun i => v i / δ i
    refine ⟨x, ?_⟩
    rw [key, hx]
    funext i
    field_simp [hδ i]
  · intro h v
    obtain ⟨x, hx⟩ := h fun i => δ i * v i
    refine ⟨x, funext fun i => ?_⟩
    have := congrFun hx i
    rw [key] at this
    exact mul_left_cancel₀ (hδ i) this
end Field
section Poly
variable {γ σ : Type} [Fintype σ] {s r n : ℕ}
/-- 取值为 Unit ⊕ ((Fin (card σ) ⊕ Fin s) × σ)。 -/ abbrev CardCarrier_5 (σ : Type) [Fintype σ] (s : ℕ) : Type := Unit ⊕ ((Fin (card σ) ⊕ Fin s) × σ)
/-- 用基数定义 CardCarrierCarrier。 -/ abbrev CardCarrierCarrier (γ σ : Type) [Fintype σ] (s r n : ℕ) : Type := γ ⊕ (CardCarrier_3 γ σ s r n ⊕ CardCarrier_5 σ s)
/-- 用基数定义 inrInl_49。 -/ def inrInl_49 : Fin s → CardCarrierCarrier γ σ s r n := fun j => .inr (.inl (.inr (.inr (.inl j))))
/-- 取值为 .inr (.inl (.inr (.inr (.inr ()))))。 -/ def mvPolyAux_235 : CardCarrierCarrier γ σ s r n := .inr (.inl (.inr (.inr (.inr ()))))
/-- 用多元多项式定义 cardMvPoly_5。 -/ def cardMvPoly_5 : Fin (card σ) ⊕ Fin s → γ ⊕ Fin s → MvPolynomial (CardCarrierCarrier γ σ s r n ⊕ Fin s) ℤ :=
  Sum.elim (fun b => Sum.elim (fun k => X (.inl (.inr (.inl (.inl (b, k)))))) 0) fun j => Sum.elim 0 (Pi.single j 1)
/-- 用基数定义 evalE2。 -/ def evalE2 [Fintype γ] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (i : σ) (p : Fin (card σ) ⊕ Fin s) :
    MvPolynomial (CardCarrierCarrier γ σ s r n) ℤ :=
  subst inrInl_49 mvPolyAux_235 (polynomialMvPoly_24 𝒮 Sum.inl (cardMvPoly_5 p) (.inl i))
/-- 用导数定义 valuationEqSubring。 -/ def valuationEqSubring (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) : MvPolynomial (CardCarrierCarrier γ σ s r n) ℤ :=
  subst inrInl_49 mvPolyAux_235 (LocLocalTensorTensorData.lift Sum.inl (Polynomial.derivative 𝒮.W) *
    ∏ l, (LocLocalTensorTensorData.lift Sum.inl (𝒮.A l) * LocLocalTensorTensorData.lift Sum.inl 𝒮.B))
/-- 按构造子分别给出 eqns 的值。 -/ def eqns [Fintype γ] [DecidableEq σ] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) :
    Unit ⊕ Unit ⊕ (σ × σ) → MvPolynomial (CardCarrierCarrier γ σ s r n) ℤ
  | .inl _ => subst inrInl_49 mvPolyAux_235 (LocLocalTensorTensorData.lift Sum.inl 𝒮.W)
  | .inr (.inl _) => X (.inr (.inr (.inl ()))) * valuationEqSubring 𝒮 - 1
  | .inr (.inr (i, i')) => (∑ p, evalE2 𝒮 i p * X (.inr (.inr (.inr (p, i'))))) - if i = i' then 1 else 0
variable {S : Type} [Field S] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → S) (u : CardCarrier_3 γ σ s r n → S)
  (w : CardCarrier_5 σ s → S)
omit [Field S] in
/-- 化简左端为 algHomLiftEquiv u。 -/ theorem elimEq_82 : Sum.elim c (Sum.elim u w) ∘ inrInl_49 = algHomLiftEquiv u := rfl
omit [Field S] in
/-- 化简左端为 inrDecode u。 -/ theorem elimEq_89 : Sum.elim c (Sum.elim u w) mvPolyAux_235 = inrDecode u := rfl
/-- 给出代入值的等价表达式。 -/ theorem aevalEq_572 (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    aeval (Sum.elim c (Sum.elim u w)) (subst inrInl_49 mvPolyAux_235 (LocLocalTensorTensorData.lift Sum.inl f)) =
      evalDerivation c (algHomLiftEquiv u) (inrDecode u) f := by
  rw [aevalEq_15, elimEq_17]
  rfl
/-- 给出代入值的等价表达式。 -/ theorem aevalEqPoly_8 : aeval (Sum.elim c (Sum.elim u w)) (valuationEqSubring 𝒮) =
    evalDerivation c (algHomLiftEquiv u) (inrDecode u) (Polynomial.derivative 𝒮.W) *
      ∏ l, (evalDerivation c (algHomLiftEquiv u) (inrDecode u) (𝒮.A l) * evalDerivation c (algHomLiftEquiv u) (inrDecode u) 𝒮.B) := by
  simp only [valuationEqSubring, map_mul, map_prod, aevalEq_572]
/-- 给出代入值的等价表达式。 -/ theorem aevalEqPoly_18 [Fintype γ] (i : σ) (p : Fin (card σ) ⊕ Fin s)
    (hW : evalDerivation c (algHomLiftEquiv u) (inrDecode u) (Polynomial.derivative 𝒮.W) ≠ 0)
    (hA : evalDerivation c (algHomLiftEquiv u) (inrDecode u) (𝒮.A (.inl i)) ≠ 0) (hB : evalDerivation c (algHomLiftEquiv u) (inrDecode u) 𝒮.B ≠ 0) :
    aeval (Sum.elim c (Sum.elim u w)) (evalE2 𝒮 i p) =
      evalDerivation c (algHomLiftEquiv u) (inrDecode u) (Polynomial.derivative 𝒮.W) *
        evalDerivation c (algHomLiftEquiv u) (inrDecode u) (𝒮.A (.inl i)) * evalDerivation c (algHomLiftEquiv u) (inrDecode u) 𝒮.B *
          elimValEq_2 𝒮 c (algHomLiftEquiv u) (inrDecode u) (cardAux_32 u) p (.inl i) := by
  have h := embEqValEq 𝒮 Sum.inl (Sum.elim c (Sum.elim u w)) (algHomLiftEquiv u) (inrDecode u) (cardMvPoly_5 p) (.inl i) hW hA hB
  rw [evalE2, aevalEq_15, elimEq_82, elimEq_89, h, mul_comm]
  congr 1
  rcases p with b | j
  · simp only [elimValEq_2, Sum.elim_inl]
    congr 1
    funext k
    rcases k with k | j <;> simp [cardMvPoly_5, derivationAux_2, cardAux_32]
  · simp only [elimValEq_2, Sum.elim_inr]
    congr 1
    funext k
    rcases k with k | j' <;> simp [cardMvPoly_5, derivationAux_2, Pi.single_apply, apply_ite]
end Poly
section Equivalence
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r n : ℕ} {S : Type} [Field S]
  (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → S) (u : CardCarrier_3 γ σ s r n → S)
omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
/-- 证明所列各项导数条件。 -/ theorem polynomialDistinct_9 {t : Fin s → S} {ϑ : S} (h : 𝒮.Regular c t ϑ) :
    evalDerivation c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 ∧ ∀ l, evalDerivation c t ϑ (𝒮.A l) ≠ 0 ∧ evalDerivation c t ϑ 𝒮.B ≠ 0 :=
  ⟨h.2.1, fun l => div_ne_zero_iff.mp (h.2.2 l)⟩
/-- 证明两组条件等价。 -/ theorem aevalEqZero_89 : (𝒮.Regular c (algHomLiftEquiv u) (inrDecode u) ∧ 𝒮.ValEqElimCond c (algHomLiftEquiv u) (inrDecode u) (cardAux_32 u)) ↔
    ∃ w : CardCarrier_5 σ s → S, ∀ j, aeval (Sum.elim c (Sum.elim u w)) (eqns 𝒮 j) = 0 := by
  constructor
  · rintro ⟨hreg, hspanA⟩
    have hIdealEqBy_3 := (regularIffCoeff 𝒮 c _ _).mp hreg
    obtain ⟨hW, hAB⟩ := polynomialDistinct_9 𝒮 c hreg
    rw [submodMembership_25, matrixEqV_5 _ _ fun i => mul_ne_zero (mul_ne_zero hW (hAB (.inl i)).1)
      (hAB (.inl i)).2, DetFromBlocksInvOfEqNonsingInvTheory.matrixIff_34] at hspanA
    obtain ⟨R, hR⟩ := hspanA
    refine ⟨Sum.elim (fun _ => (evalDerivation c (algHomLiftEquiv u) (inrDecode u) (Polynomial.derivative 𝒮.W) *
      ∏ l, (evalDerivation c (algHomLiftEquiv u) (inrDecode u) (𝒮.A l) * evalDerivation c (algHomLiftEquiv u) (inrDecode u) 𝒮.B))⁻¹)
        fun q => R q.1 q.2, ?_⟩
    rintro (_ | _ | ⟨i, i'⟩)
    · simp only [eqns, aevalEq_572]
      exact hIdealEqBy_3.1
    · simp only [eqns, map_sub, map_mul, aeval_X, map_one, aevalEqPoly_8, Sum.elim_inr, Sum.elim_inl]
      rw [inv_mul_cancel₀ hIdealEqBy_3.2, sub_self]
    · have e := fun p => aevalEqPoly_18 𝒮 c u (Sum.elim (fun _ => (evalDerivation c (algHomLiftEquiv u) (inrDecode u)
        (Polynomial.derivative 𝒮.W) * ∏ l, (evalDerivation c (algHomLiftEquiv u) (inrDecode u) (𝒮.A l) *
          evalDerivation c (algHomLiftEquiv u) (inrDecode u) 𝒮.B))⁻¹) fun q => R q.1 q.2) i p hW (hAB (.inl i)).1 (hAB (.inl i)).2
      have hCastSuccEq_2 := congrFun (congrFun hR i) i'
      rw [Matrix.mul_apply, Matrix.one_apply] at hCastSuccEq_2
      simp only [Matrix.of_apply] at hCastSuccEq_2
      simp only [eqns, map_sub, map_sum, map_mul, aeval_X, e, Sum.elim_inr, hCastSuccEq_2]
      split_ifs <;> simp
  · rintro ⟨w, hw⟩
    have h1 := hw (.inl ())
    have h2 := hw (.inr (.inl ()))
    simp only [eqns, aevalEq_572] at h1
    simp only [eqns, map_sub, map_mul, aeval_X, map_one, aevalEqPoly_8, Sum.elim_inr, sub_eq_zero] at h2
    have hreg := (regularIffCoeff 𝒮 c _ _).mpr ⟨h1, right_ne_zero_of_mul_eq_one h2⟩
    refine ⟨hreg, ?_⟩
    obtain ⟨hW, hAB⟩ := polynomialDistinct_9 𝒮 c hreg
    rw [submodMembership_25, matrixEqV_5 _ _ fun i => mul_ne_zero (mul_ne_zero hW (hAB (.inl i)).1)
      (hAB (.inl i)).2, DetFromBlocksInvOfEqNonsingInvTheory.matrixIff_34]
    refine ⟨Matrix.of fun p i' => w (.inr (p, i')), ?_⟩
    ext i i'
    have h3 := hw (.inr (.inr (i, i')))
    have e := fun p => aevalEqPoly_18 𝒮 c u w i p hW (hAB (.inl i)).1 (hAB (.inl i)).2
    simp only [eqns, map_sub, map_sum, map_mul, aeval_X, e, Sum.elim_inr, sub_eq_zero] at h3
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [h3]
    split_ifs <;> simp
end Equivalence
section PairComm
variable {γ σ : Type} [Fintype γ] [Fintype σ] {s r n g : ℕ} (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
omit [Fintype γ] [Fintype σ] in
/-- 证明 (P - Q) 满足规模界 (b + 1)。 -/ theorem boundedDegree_21 {τ : Type} {b : ℕ} {P Q : MvPolynomial τ ℤ} (hP : BddDegA b P) (hQ : BddDegA b Q) :
    BddDegA (b + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact boundedDegree_6 hP (boundedDegree_5 hQ)
omit [Fintype γ] [Fintype σ] in
/-- 证明 (1 : MvPolynomial τ ℤ) 满足规模界 b。 -/ theorem boundedDegreeMvPoly_2 {τ : Type} (b : ℕ) : BddDegA b (1 : MvPolynomial τ ℤ) := by
  simpa using boundedDegreeMvPoly_4 (σ := τ) (g := b) (m := 1) (by simpa using Nat.one_le_two_pow)
omit [Fintype γ] in
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegree_133 (p : Fin (card σ) ⊕ Fin s) (k : γ ⊕ Fin s) :
    BddDegA (g + 1) (cardMvPoly_5 (r := r) (n := n) p k) := by
  rcases p with b | j <;> rcases k with k | j'
  · exact boundedDegree (by omega) (boundedDegreeMvPoly _)
  · exact boundedDegreeMvPoly_3 _
  · exact boundedDegreeMvPoly_3 _
  · simp only [cardMvPoly_5, Sum.elim_inr, Pi.single_apply]
    split_ifs
    · exact boundedDegreeMvPoly_2 _
    · exact boundedDegreeMvPoly_3 _
omit [Fintype γ] in
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeInrInl_2 {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : Sized g g f) :
    BddDegA (4 * g + 1) (subst (inrInl_49 (σ := σ) (r := r) (n := n)) mvPolyAux_235 (LocLocalTensorTensorData.lift Sum.inl f)) :=
  boundedDegree (by omega) (boundedDegree_107 _ _ (sizedLift Sum.inl_injective hf))
omit [Fintype γ] in
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeInrInl {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : Sized g g f) :
    BddDegA (4 * g + 1)
      (subst (inrInl_49 (σ := σ) (r := r) (n := n)) mvPolyAux_235 (LocLocalTensorTensorData.lift Sum.inl (Polynomial.derivative f))) :=
  boundedDegree (by omega) (boundedDegree_107 _ _ (sizedLift Sum.inl_injective (sizedDerivative hf)))
omit [Fintype γ] in
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeCard_19 (hW : Sized g g 𝒮.W) (hB : Sized g g 𝒮.B) (hA : ∀ l, Sized g g (𝒮.A l)) :
    BddDegA ((4 * g + 1) + (card σ + r) * ((4 * g + 1) + (4 * g + 1))) (valuationEqSubring (n := n) 𝒮) := by
  rw [valuationEqSubring, map_mul, map_prod]
  simp_rw [map_mul]
  have := boundedDegreeMembership_3 Finset.univ _ fun l _ =>
    boundedDegree_3 (boundedDegreeInrInl_2 (σ := σ) (r := r) (n := n) (hA l)) (boundedDegreeInrInl_2 hB)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
  exact boundedDegree_3 (boundedDegreeInrInl hW) this
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeCard_12 (hγ : card γ ≤ g) (hW : Sized g g 𝒮.W) (hB : Sized g g 𝒮.B) (hA : ∀ l, Sized g g (𝒮.A l))
    (i : σ) (p : Fin (card σ) ⊕ Fin s) : BddDegA (16 * g + s + 21) (evalE2 (n := n) 𝒮 i p) := by
  have mono : ∀ {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}, Sized g g f → Sized (g + 1) (g + 1) f :=
    fun hf => ⟨hf.1.trans (by omega), fun k => boundedDegree (by omega) (hf.2 k)⟩
  have h := boundedDegree_107 (inrInl_49 (σ := σ) (r := r) (n := n)) mvPolyAux_235
    (sizedCard 𝒮 Sum.inl_injective (boundedDegree_133 p) (mono hW) (mono hB) (.inl i) (mono (hA _)))
  exact boundedDegree (by omega) h
variable [DecidableEq σ]
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeCard_11 (hγ : card γ ≤ g) (hW : Sized g g 𝒮.W) (hB : Sized g g 𝒮.B) (hA : ∀ l, Sized g g (𝒮.A l))
    (j : Unit ⊕ Unit ⊕ (σ × σ)) : BddDegA (16 * (card σ + r + s + g + 2) ^ 2) (eqns (n := n) 𝒮 j) := by
  have hN : 2 ≤ card σ + r + s + g + 2 := by omega
  have hsq : 2 * (card σ + r + s + g + 2) ≤ (card σ + r + s + g + 2) ^ 2 := by nlinarith
  rcases j with _ | _ | ⟨i, i'⟩
  · refine boundedDegree ?_ (boundedDegreeInrInl_2 (σ := σ) (r := r) (n := n) hW)
    nlinarith
  · have h := boundedDegree_21
      (boundedDegree_3 (boundedDegreeMvPoly (.inr (.inr (.inl ())) : CardCarrierCarrier γ σ s r n)) (boundedDegreeCard_19 𝒮 hW hB hA))
      (boundedDegreeMvPoly_2 _)
    refine boundedDegree ?_ h
    have hm := Nat.mul_le_mul (show card σ + r ≤ card σ + r + s + g + 2 by omega)
      (show 4 * g + 1 + (4 * g + 1) ≤ 8 * (card σ + r + s + g + 2) by omega)
    nlinarith
  · have hs := boundedDegreeMembership_2 Finset.univ _ fun p _ =>
      boundedDegree_3 (boundedDegreeCard_12 𝒮 hγ hW hB hA i p) (boundedDegreeMvPoly (.inr (.inr (.inr (p, i'))) : CardCarrierCarrier γ σ s r n))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hs
    have hc : BddDegA (16 * g + s + 21 + 1 + (card σ + s))
        (if i = i' then 1 else 0 : MvPolynomial (CardCarrierCarrier γ σ s r n) ℤ) := by
      split_ifs
      · exact boundedDegreeMvPoly_2 _
      · exact boundedDegreeMvPoly_3 _
    refine boundedDegree ?_ (boundedDegree_21 hs hc)
    nlinarith
end PairComm
end SubstEquivalenceTheory
open SubstEquivalenceTheory in
/-- 证明条件 MvPolyCardCond_38。 -/ theorem haCard : MvPolyCardCond_38 := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS
  obtain ⟨hγ, hW, hB, hA, -⟩ := hS
  have ha' : card σ + r + 1 ≤ a := (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans ha
  have hX : 64 * (a + g + 2) ^ 2 ≤ G g := by
    have h1 : 2 ^ 6 * (a + g + 2) ^ 2 ≤ (a + g + 2) ^ 6 * (a + g + 2) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 6)
    have h2 : (a + g + 2) ^ 6 * (a + g + 2) ^ 2 ≤ (a + g + 2) ^ (a + 10) ^ 2 := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    exact (h1.trans h2).trans (hG.2 g)
  have hN : 16 * (card σ + r + s + g + 2) ^ 2 ≤ 64 * (a + g + 2) ^ 2 := by
    have : card σ + r + s + g + 2 ≤ 2 * (a + g + 2) := by omega
    calc 16 * (card σ + r + s + g + 2) ^ 2 ≤ 16 * (2 * (a + g + 2)) ^ 2 := by gcongr
      _ = 64 * (a + g + 2) ^ 2 := by ring
  refine ⟨CardCarrier_5 σ s, Unit ⊕ Unit ⊕ (σ × σ), inferInstance, inferInstance, eqns 𝒮, ?_,
    fun j => boundedDegree (hN.trans hX) (boundedDegreeCard_11 𝒮 hγ hW hB hA j), fun S _ _ c u => aevalEqZero_89 𝒮 c u⟩
  simp only [CardCarrier_5, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  nlinarith
end Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
end
end

/- P.M07084 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.Variants.TowerComparisons.SubEqCases.SmulModByMonicModByMonicHomApplyTheory Arithmetic.Variants.TowerComparisons.SubEqCases.IsPoslyHomog
  Arithmetic.Variants.TowerComparisons.SubEqCases.LocLocalTensorTensorData
open Fintype (card)
namespace DerivationPointCond
section Eval
variable {κ K : Type} {s : ℕ} [CommRing K] (c : κ → K) (t : Fin s → K) (ϑ : K)
/-- 给出 evalDerivation c t ϑ (p * q) 的等价表达式。 -/ theorem mulEq_228 (p q : Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    evalDerivation c t ϑ (p * q) = evalDerivation c t ϑ p * evalDerivation c t ϑ q := Polynomial.eval₂_mul _ _
/-- 给出 evalDerivation 的计算公式。 -/ theorem sumEq_524 {ι : Type} (u : Finset ι) (p : ι → Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    evalDerivation c t ϑ (∑ j ∈ u, p j) = ∑ j ∈ u, evalDerivation c t ϑ (p j) := Polynomial.eval₂_finsetSum _ _ _ _
/-- 给出 evalDerivation 的计算公式。 -/ theorem prodEq_180 {ι : Type} (u : Finset ι) (p : ι → Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    evalDerivation c t ϑ (∏ j ∈ u, p j) = ∏ j ∈ u, evalDerivation c t ϑ (p j) := Polynomial.eval₂_finsetProd _ _ _ _
end Eval
variable {γ σ π : Type} [Fintype γ] [Fintype σ] {s r : ℕ} (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (emb : γ → π)
/-- 用导数定义 polynomialMvPoly_5。 -/ def polynomialMvPoly_5 : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  LocLocalTensorTensorData.lift emb (Polynomial.derivative 𝒮.W * 𝒮.B * ∏ l, 𝒮.A l)
/-- 用有限和定义 aevalDistinct_3。 -/ def aevalDistinct_3 (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) (D : ℕ) (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  ∑ l, LocLocalTensorTensorData.lift emb (IsPoslyHomog.evalNe2 (pderiv l ρ) 𝒮.A 𝒮.B D) * polynomialMvPoly_24 𝒮 emb Z l
variable {K : Type} [Field K] (p : π → K) (t : Fin s → K) (ϑ : K)
omit [Fintype γ] in
/-- 证明两侧 evalDerivation 的值相同。 -/ theorem embEq : evalDerivation p t ϑ (polynomialMvPoly_5 𝒮 emb) = evalDerivation (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) *
    evalDerivation (p ∘ emb) t ϑ 𝒮.B * ∏ l, evalDerivation (p ∘ emb) t ϑ (𝒮.A l) := by
  rw [polynomialMvPoly_5, LocLocalTensorTensorData.elimEq_17, mulEq_228, mulEq_228, prodEq_180]
/-- 证明两侧 evalDerivation 的值相同。 -/ theorem aevalDistinctEqEmb (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) {D : ℕ} (hD : ∀ l, (pderiv l ρ).totalDegree ≤ D)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (hB : evalDerivation (p ∘ emb) t ϑ 𝒮.B ≠ 0)
    (hW : evalDerivation (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) ≠ 0) (hA : ∀ l, evalDerivation (p ∘ emb) t ϑ (𝒮.A l) ≠ 0) :
    evalDerivation p t ϑ (aevalDistinct_3 𝒮 emb ρ D Z) = evalDerivation (p ∘ emb) t ϑ 𝒮.B ^ (D + 2) *
      evalDerivation (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) * ∑ l, aeval (𝒮.coordVar (p ∘ emb) t ϑ) (pderiv l ρ) *
        (𝒮.coordVar (p ∘ emb) t ϑ l * 𝒮.valuationEq_9 (p ∘ emb) t ϑ (fun k => derivationAux_2 p t (Z k)) l) := by
  rw [aevalDistinct_3, sumEq_524, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hH : evalDerivation (p ∘ emb) t ϑ (IsPoslyHomog.evalNe2 (pderiv l ρ) 𝒮.A 𝒮.B D) =
      evalDerivation (p ∘ emb) t ϑ 𝒮.B ^ D * aeval (𝒮.coordVar (p ∘ emb) t ϑ) (pderiv l ρ) :=
    evalDistinctEqEval (derivationAux_2 (p ∘ emb) t) ϑ _ _ _ (hD l) hB
  rw [mulEq_228, LocLocalTensorTensorData.elimEq_17, hH, embEqValEq 𝒮 emb p t ϑ Z l hW (hA l) hB, FldZeroZero.coordVar]
  field_simp
  ring
/-- 证明两个条件等价。 -/ theorem embNeAevalDistinct (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) {D : ℕ} (hD : ∀ l, (pderiv l ρ).totalDegree ≤ D)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) :
    (𝒮.Regular (p ∘ emb) t ϑ → ∑ l, aeval (𝒮.coordVar (p ∘ emb) t ϑ) (pderiv l ρ) *
      (𝒮.coordVar (p ∘ emb) t ϑ l * 𝒮.valuationEq_9 (p ∘ emb) t ϑ (fun k => derivationAux_2 p t (Z k)) l) = 0) ↔
    (evalDerivation (p ∘ emb) t ϑ 𝒮.W = 0 → evalDerivation p t ϑ (polynomialMvPoly_5 𝒮 emb) ≠ 0 →
      evalDerivation p t ϑ (aevalDistinct_3 𝒮 emb ρ D Z) = 0) := by
  constructor
  · intro h hPolyGtMap hden
    rw [embEq] at hden
    obtain ⟨supportCoeff_38, hA⟩ := mul_ne_zero_iff.mp hden
    obtain ⟨hW, hB⟩ := mul_ne_zero_iff.mp supportCoeff_38
    rw [Finset.prod_ne_zero_iff] at hA
    rw [aevalDistinctEqEmb 𝒮 emb p t ϑ ρ hD Z hB hW fun l => hA l (Finset.mem_univ l),
      h ⟨hPolyGtMap, hW, fun l => div_ne_zero (hA l (Finset.mem_univ l)) hB⟩, mul_zero]
  · rintro h ⟨hPolyGtMap, hW, hc⟩
    by_cases hB : evalDerivation (p ∘ emb) t ϑ 𝒮.B = 0
    · exact Finset.sum_eq_zero fun l _ => absurd (by rw [FldZeroZero.coordVar, hB, div_zero]) (hc l)
    have hA : ∀ l, evalDerivation (p ∘ emb) t ϑ (𝒮.A l) ≠ 0 := fun l => (div_ne_zero_iff.mp (hc l)).1
    have hnum := h hPolyGtMap (by
      rw [embEq]
      exact mul_ne_zero (mul_ne_zero hW hB) (Finset.prod_ne_zero_iff.mpr fun l _ => hA l))
    rw [aevalDistinctEqEmb 𝒮 emb p t ϑ ρ hD Z hB hW hA] at hnum
    exact (mul_eq_zero.mp hnum).resolve_left (mul_ne_zero (pow_ne_zero _ hB) hW)
/-- 证明 1 ≤ x ^ 3 等条件。 -/ theorem powEq_501 {x k : ℕ} (hx : 1 ≤ x) (hk : k ≤ x) :
    1 ≤ x ^ 3 ∧ x ≤ x ^ 3 ∧ x * x ≤ x ^ 3 ∧ k * x ≤ x ^ 3 ∧ k * (k * x) ≤ x ^ 3 ∧ x * (x * x) = x ^ 3 := by
  have h2 : x * x ≤ x ^ 3 :=
    calc x * x = x * x * 1 := by ring
      _ ≤ x * x * x := Nat.mul_le_mul_left _ hx
      _ = x ^ 3 := by ring
  have h1 : x ≤ x * x := Nat.le_mul_of_pos_right _ hx
  have hkx : k * x ≤ x * x := Nat.mul_le_mul_right _ hk
  refine ⟨hx.trans (h1.trans h2), h1.trans h2, h2, hkx.trans h2, ?_, by ring⟩
  calc k * (k * x) ≤ x * (x * x) := Nat.mul_le_mul hk hkx
    _ = x ^ 3 := by ring
omit [Fintype γ] in
/-- 证明所给表示的规模界。 -/ theorem sizedEmb (hembAux : Function.Injective emb) {x : ℕ} (hx : 2 ≤ x)
    (hl : card (σ ⊕ Fin r) ≤ x) (hW : Sized x x 𝒮.W) (hB : Sized x x 𝒮.B) (hA : ∀ l, Sized x x (𝒮.A l)) :
    Sized (128 * x ^ 3) (128 * x ^ 3) (polynomialMvPoly_5 𝒮 emb) := by
  have hprodA : Sized (card (σ ⊕ Fin r) * x) (card (σ ⊕ Fin r) * (x + card (σ ⊕ Fin r) * x + 1))
      (∏ l, 𝒮.A l) := by
    have h := sumMemProd_4 𝒮.A hA (fun _ => 1) Finset.univ
    simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
    exact h
  have h := LocLocalTensorTensorData.sizedLift hembAux (sizedAux_3 (sizedAux_3 (sizedDerivative hW) hB) hprodA)
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := powEq_501 (by omega) hl
  refine sizedAux h ?_ ?_
  · linarith
  · nlinarith
/-- 证明所给表示的规模界。 -/ theorem sizedAevalDistinct (hembAux : Function.Injective emb) {x : ℕ} (hx : 2 ≤ x) (hγ : card γ ≤ x) (hs : s ≤ x)
    (hl : card (σ ⊕ Fin r) ≤ x) (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) (hρ : BddDegA x ρ)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (hZImpl : ∀ k, BddDegA x (Z k)) (hW : Sized x x 𝒮.W)
    (hB : Sized x x 𝒮.B) (hA : ∀ l, Sized x x (𝒮.A l)) :
    Sized (128 * x ^ 3) (128 * x ^ 3) (aevalDistinct_3 𝒮 emb ρ (2 * x) Z) := by
  have htermA : ∀ l ∈ (Finset.univ : Finset (σ ⊕ Fin r)), Sized (2 * x * x + 3 * x)
      (2 * x * (x + 2 * x * x + 1) + 2 * x + (9 * x + 5 + (card γ + s)) + (2 * x * x + 1))
      (LocLocalTensorTensorData.lift emb (IsPoslyHomog.evalNe2 (pderiv l ρ) 𝒮.A 𝒮.B (2 * x)) * polynomialMvPoly_24 𝒮 emb Z l) := fun l _ =>
    sizedAux_3 (LocLocalTensorTensorData.sizedLift hembAux (sizedEvalDistinct (pderiv l ρ) (MvPolyBddDegreeCond.boundedDegreeMvPoly_5 hρ l) 𝒮.A 𝒮.B hA hB))
      (sizedCard 𝒮 hembAux hZImpl hW hB l (hA l))
  obtain ⟨h1, h2, h3, h4, h5, h6Aux⟩ := powEq_501 (by omega) hl
  refine sizedAux (sizedMembership _ _ htermA) ?_ ?_
  · nlinarith
  · rw [Finset.card_univ]
    nlinarith
/-- 证明 128 * (a + g + 2) ^ 3 ≤ G g。 -/ theorem powBoundAux_50 {a g : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) : 128 * (a + g + 2) ^ 3 ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  have hx : 2 ≤ a + g + 2 := by omega
  calc 128 * (a + g + 2) ^ 3 ≤ (a + g + 2) ^ 7 * (a + g + 2) ^ 3 :=
        Nat.mul_le_mul_right _ ((show 128 = 2 ^ 7 by norm_num).trans_le (Nat.pow_le_pow_left hx 7))
    _ = (a + g + 2) ^ 10 := by ring
    _ ≤ (a + g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
end DerivationPointCond
open DerivationPointCond in
/-- 证明条件 MvPolyCardCond_31。 -/ theorem cardCardSum_2 : MvPolyCardCond_31 := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS b i
  obtain ⟨hγ, hW, hB, hA, hρ⟩ := hS
  have hl : card (σ ⊕ Fin r) ≤ a := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact (Nat.le_succ _).trans ((Nat.le_self_pow (Nat.succ_ne_zero _) _).trans ha)
  have hσ : card σ ≤ a := by
    rw [Fintype.card_sum] at hl
    omega
  have hembAux : Function.Injective (Sum.inl : γ → γ ⊕ CardCarrier_3 γ σ s r n) := Sum.inl_injective
  let Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ CardCarrier_3 γ σ s r n) ⊕ Fin s) ℤ :=
    Sum.elim (fun k => X (Sum.inl (Sum.inr (Sum.inl (b, k))))) 0
  have hZImpl : ∀ k, BddDegA (a + g + 2) (Z k) := by
    rintro (k | k)
    · exact MvPolyBddDegreeCond.boundedDegree (by omega) (MvPolyBddDegreeCond.boundedDegreeMvPoly _)
    · exact MvPolyBddDegreeCond.boundedDegreeMvPoly_3 _
  have hx : 2 ≤ a + g + 2 := by omega
  have hW' : Sized (a + g + 2) (a + g + 2) 𝒮.W := sizedAux hW (by omega) (by omega)
  have hB' : Sized (a + g + 2) (a + g + 2) 𝒮.B := sizedAux hB (by omega) (by omega)
  have hA' : ∀ l, Sized (a + g + 2) (a + g + 2) (𝒮.A l) := fun l => sizedAux (hA l) (by omega) (by omega)
  have hG' := powBoundAux_50 (g := g) hG
  refine ⟨polynomialMvPoly_5 𝒮 Sum.inl, aevalDistinct_3 𝒮 Sum.inl (ρ i) (2 * (a + g + 2)) Z,
    sizedAux (sizedEmb 𝒮 Sum.inl hembAux hx (by omega) hW' hB' hA') hG' hG',
    sizedAux (sizedAevalDistinct 𝒮 Sum.inl hembAux hx (by omega) (by omega) (by omega) (ρ i)
      (MvPolyBddDegreeCond.boundedDegree (by omega) (hρ i)) Z hZImpl hW' hB' hA') hG' hG', ?_⟩
  intro S _ S' _ _ c u t ϑ
  have hD : ∀ l, (pderiv l (ρ i)).totalDegree ≤ 2 * (a + g + 2) := fun l =>
    (MvPolyBddDegreeCond.pderivEqZero _ _).trans ((hρ i).1.trans (by omega))
  have hz : (fun k => derivationAux_2 (algebraMap S S' ∘ Sum.elim c u) t (Z k)) = Sum.elim (algebraMap S S' ∘ cardAux_32 u b) 0 := by
    funext k
    rcases k with k | k <;> simp [Z, derivationAux_2, cardAux_32]
  have h := embNeAevalDistinct 𝒮 Sum.inl (algebraMap S S' ∘ Sum.elim c u) t ϑ (ρ i) hD Z
  rw [hz] at h
  exact h
end Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
end
end

/- P.M58634 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond
open Fintype (card)
section Eval
variable {γ σ : Type} {s : ℕ}
/-- 由 elim 构造 elimInr_77。 -/ private def elimInr_77 (e : Fin s ↪ σ) : γ ⊕ Fin s → σ ⊕ γ ⊕ Bool :=
  Sum.elim (fun k => .inr (.inl k)) fun j => .inl (e j)
/-- 用多元多项式定义 mvPolyAux_948。 -/ private def mvPolyAux_948 (e : Fin s ↪ σ) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ :=
  q.eval₂ (rename (elimInr_77 e)).toRingHom (X (.inr (.inr true)))
/-- 化简左端为 evalDerivation c (x ∘ e) ϑ q。 -/ private theorem aevalEqEvalDerivation_3 {S : Type} [CommRing S] (e : Fin s ↪ σ) (x : σ → S) (c : γ → S) (ϑ y : S)
    (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (mvPolyAux_948 e q) = evalDerivation c (x ∘ e) ϑ q := by
  unfold mvPolyAux_948 evalDerivation
  refine (Polynomial.hom_eval₂ q (rename (elimInr_77 e)).toRingHom
    (aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y))).toRingHom (X (.inr (.inr true)))).trans ?_
  congr 1
  · apply MvPolynomial.ringHom_ext
    · intro n
      simp [derivationAux_2]
    · intro i
      cases i <;> simp [derivationAux_2, elimInr_77]
  · simp
/-- 证明 (mvPolyAux_948 e q) 满足规模界 (3 * b + 1)。 -/ private theorem boundedDegreeMvPoly_108 (e : Fin s ↪ σ) {b : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hq : NatDegreeBddDegreeCond b q) : BddDegA (3 * b + 1) (mvPolyAux_948 e q) := by
  unfold mvPolyAux_948
  rw [Polynomial.eval₂_eq_sum_range]
  have h := boundedDegreeMembership_2 (g := 2 * b) (Finset.range (q.natDegree + 1))
    (fun i => (rename (elimInr_77 e)).toRingHom (q.coeff i) * X (.inr (.inr true)) ^ i) fun i hi => by
      have hi' : i ≤ b := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hq.1
      exact boundedDegree (by omega) (boundedDegree_3 (boundedDegreeRename (hq.2 i) (elimInr_77 e))
        (boundedDegree_4 (boundedDegreeMvPoly (σ := σ ⊕ γ ⊕ Bool) (.inr (.inr true))) i))
  rw [Finset.card_range] at h
  exact boundedDegree (by have := hq.1; omega) h
end Eval
/-- 证明外层次数与各系数的规模界。 -/ private theorem boundedDegree_7 {τ : Type} {b b' : ℕ} {q : Polynomial (MvPolynomial τ ℤ)} (h : b ≤ b')
    (hq : NatDegreeBddDegreeCond b q) : NatDegreeBddDegreeCond b' q :=
  ⟨hq.1.trans h, fun k => boundedDegree h (hq.2 k)⟩
/-- 证明外层次数与各系数的规模界。 -/ private theorem polynomialDerivative {τ : Type} {b : ℕ} {q : Polynomial (MvPolynomial τ ℤ)}
    (hq : NatDegreeBddDegreeCond b q) : NatDegreeBddDegreeCond (2 * b) (Polynomial.derivative q) := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ b
  · have hn : ((k : ℤ) + 1).natAbs ≤ 2 ^ b := by
      have : ((k : ℤ) + 1).natAbs = k + 1 := by omega
      rw [this]
      exact hk.trans Nat.lt_two_pow_self.le
    have hC : ((k : MvPolynomial τ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
    rw [hC, two_mul]
    exact boundedDegree_3 (hq.2 (k + 1)) (boundedDegreeMvPoly_4 hn)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hq.1; omega), zero_mul]
    exact boundedDegreeMvPoly_3 _
/-- 证明 b ≤ G b。 -/ private theorem powBoundAux_50 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticAux
  exact (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)
/-- 证明 n ≤ G b。 -/ private theorem nBound_47 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b n : ℕ) (hn : n ≤ 8 * (a + b + 2) ^ 2) :
    n ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticAux
  have h8Aux : 8 ≤ (a + b + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  calc n ≤ 8 * (a + b + 2) ^ 2 := hn
    _ ≤ (a + b + 2) ^ 3 * (a + b + 2) ^ 2 := Nat.mul_le_mul_right _ h8Aux
    _ = (a + b + 2) ^ 5 := by ring
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by omega : 5 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _))
/-- 证明 G (G b) ≤ G^[9] b。 -/ private theorem powBoundAux_1486 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : G (G b) ≤ G^[9] b := by
  have hidAux : id ≤ G := fun x => powBoundAux_50 hG x
  have h7 : b ≤ G^[7] b := Function.id_le_iterate_of_id_le hidAux 7 b
  have h := (hG.1.iterate 2) h7
  rw [← Function.iterate_add_apply] at h
  simpa using h
section FldZeroZero
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r : ℕ}
  (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
omit [Fintype γ] [DecidableEq σ] in
/-- 证明两组条件等价。 -/ private theorem regularIffCoeff (c : γ → S) (t : Fin s → S) (ϑ : S) :
    𝒮.Regular c t ϑ ↔ evalDerivation c t ϑ 𝒮.W = 0 ∧ evalDerivation c t ϑ (Polynomial.derivative 𝒮.W) *
      ∏ l, (evalDerivation c t ϑ (𝒮.A l) * evalDerivation c t ϑ 𝒮.B) ≠ 0 := by
  simp only [FldZeroZero.Regular, FldZeroZero.coordVar, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
    true_implies, div_ne_zero_iff]
/-- 由 elim 构造 emptyAux_8。 -/ private def emptyAux_8 : γ ⊕ Empty → σ ⊕ γ ⊕ Bool := Sum.elim (fun k => .inr (.inl k)) Empty.elim
/-- 按构造子分别给出 mvPolyAux_735 的值。 -/ private def mvPolyAux_735 (e : Fin s ↪ σ) {J : Type} {κ : J → Type} (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) :
    (Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ → MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ
  | .inl ⟨j, i⟩ => rename emptyAux_8 (Y j i)
  | .inr (.inl _) => mvPolyAux_948 e 𝒮.W
  | .inr (.inr (.inl _)) => X (.inr (.inr false)) *
      (mvPolyAux_948 e (Polynomial.derivative 𝒮.W) * ∏ l, (mvPolyAux_948 e (𝒮.A l) * mvPolyAux_948 e 𝒮.B)) - 1
  | .inr (.inr (.inr l)) => mvPolyAux_948 e 𝒮.B * X (.inl l) - mvPolyAux_948 e (𝒮.A (.inl l))
omit [Fintype γ] [DecidableEq σ] in
/-- 证明两组条件等价。 -/ private theorem evalDerivationEq_4 (e : Fin s ↪ σ) {J : Type} {κ : J → Type}
    (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) (x : σ → S) (c : γ → S) (ϑ y : S) :
    (∀ i, aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (mvPolyAux_735 𝒮 e Y i) = 0) ↔
      (∀ j i, aeval (Sum.elim c (Empty.elim : Empty → S)) (Y j i) = 0) ∧ evalDerivation c (x ∘ e) ϑ 𝒮.W = 0 ∧
        y * (evalDerivation c (x ∘ e) ϑ (Polynomial.derivative 𝒮.W) *
          ∏ l, (evalDerivation c (x ∘ e) ϑ (𝒮.A l) * evalDerivation c (x ∘ e) ϑ 𝒮.B)) = 1 ∧
        ∀ l, evalDerivation c (x ∘ e) ϑ 𝒮.B * x l = evalDerivation c (x ∘ e) ϑ (𝒮.A (.inl l)) := by
  have hparA : Sum.elim x (Sum.elim c fun b => cond b ϑ y) ∘ emptyAux_8 = Sum.elim c (Empty.elim : Empty → S) := by
    funext k
    rcases k with k | k
    · rfl
    · exact k.elim
  simp only [Sum.forall, Sigma.forall, mvPolyAux_735, aeval_rename, hparA, aevalEqEvalDerivation_3, map_sub, map_mul, map_prod,
    aeval_X, map_one, sub_eq_zero, Sum.elim_inl, Sum.elim_inr, Bool.cond_false, forall_const]
omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
/-- 证明两组条件等价。 -/ private theorem valueEqZero_1053 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ) {J : Type}
    {D P : J → Polynomial (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)}
    (hN : ∀ (S : Type) [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S),
      ((𝒮.Regular c t ϑ → (∀ i, aeval (𝒮.coordVar c t ϑ) (ρ i) = 0) ∧ ∀ j, 𝒮.coordVar c t ϑ (.inl (e j)) = t j) ↔
        ∀ j, evalDerivation c t ϑ 𝒮.W = 0 → evalDerivation (Sum.elim c Empty.elim) t ϑ (D j) ≠ 0 →
          evalDerivation (Sum.elim c Empty.elim) t ϑ (P j) = 0))
    {κ : J → Type} (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ)
    (hY : ∀ j (S : Type) [Field S] (c : γ → S) (u : Empty → S),
      ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        evalDerivation (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (D j) ≠ 0 →
          evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (P j) = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y j i) = 0))
    (c : γ → S) :
    𝒮.IsAdmissible ρ c e ↔ ∀ j i, aeval (Sum.elim c (Empty.elim : Empty → S)) (Y j i) = 0 := by
  have hc : ∀ (S' : Type) [Field S'] [Algebra S S'],
      algebraMap S S' ∘ Sum.elim c (Empty.elim : Empty → S) = Sum.elim (algebraMap S S' ∘ c) Empty.elim := by
    intro S' _ _
    funext k
    rcases k with k | k
    · rfl
    · exact k.elim
  constructor
  · intro hV j
    refine (hY j S c Empty.elim).mp fun S' _ _ t ϑ hW hD => ?_
    rw [hc] at hD ⊢
    exact (hN S' _ t ϑ).mp (hV S' t ϑ) j hW hD
  · intro h S' _ _ t ϑ
    refine (hN S' _ t ϑ).mpr fun j hW hD => ?_
    have := (hY j S c Empty.elim).mpr (h j) S' t ϑ hW
    rw [hc] at this
    exact this hD
/-- 证明 (F - 1) 满足规模界 (n + 1)。 -/ private theorem boundedDegree_136 {τ : Type} {n : ℕ} {F : MvPolynomial τ ℤ} (h : BddDegA n F) :
    BddDegA (n + 1) (F - 1) := by
  rw [sub_eq_add_neg, ← map_one C]
  exact boundedDegree_6 h (boundedDegree_5 (boundedDegreeMvPoly_4 (by simp [Nat.one_le_two_pow])))
omit [DecidableEq σ] in
/-- 证明总次数与系数绝对值之和的界。 -/ private theorem boundedDegreeMvPoly_86 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {a g : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G)
    (hσ : card σ + r ≤ a) (hsize : 𝒮.CardAbs ρ g) (e : Fin s ↪ σ) {J : Type} {κ : J → Type}
    (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) (hY : ∀ j i, BddDegA ((G g + 2) ^ 4) (Y j i))
    (i : (Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ) : BddDegA (G (G g)) (mvPolyAux_735 𝒮 e Y i) := by
  have hW := boundedDegreeMvPoly_108 e hsize.2.1
  have hB := boundedDegreeMvPoly_108 e hsize.2.2.1
  have hA := fun l => boundedDegreeMvPoly_108 e (hsize.2.2.2.1 l)
  have liftAux_38 := powBoundAux_50 hG (G g)
  have hm : (card σ + r) * (6 * g + 2) ≤ a * (6 * g + 2) := Nat.mul_le_mul_right _ hσ
  rcases i with ⟨j, i⟩ | _ | _ | l
  · refine boundedDegree ?_ (boundedDegreeRename (hY j i) emptyAux_8)
    refine le_trans ?_ (hG.2 (G g))
    unfold arithmeticAux
    exact (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega)
      ((by omega : 4 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _)))
  · exact boundedDegree ((nBound_47 hG g _ (by nlinarith)).trans liftAux_38) hW
  · have hprodA := boundedDegreeMembership_3 Finset.univ _ fun l _ => boundedDegree_3 (hA l) hB
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hprodA
    have h := boundedDegree_136 (boundedDegree_3 (boundedDegreeMvPoly (.inr (.inr false)))
      (boundedDegree_3 (boundedDegreeMvPoly_108 e (polynomialDerivative hsize.2.1)) hprodA))
    exact boundedDegree ((nBound_47 hG g _ (by nlinarith)).trans liftAux_38) h
  · have h := boundedDegree_3 hB (boundedDegreeMvPoly (σ := σ ⊕ γ ⊕ Bool) (.inl l))
    rw [mvPolyAux_735, sub_eq_add_neg]
    have h' := boundedDegree_6 h (boundedDegree_5 (boundedDegree (Nat.le_succ _) (hA (.inl l))))
    exact boundedDegree ((nBound_47 hG g _ (by nlinarith)).trans liftAux_38) h'
end FldZeroZero
/-- 证明条件 ArithVariantsCond_36。 -/ theorem hRootHsize : ArithVariantsCond_36 := by
  intro hRoot hquotAux_2 a G G' stepsA γ σ _ _ _ s r g 𝒮 ρ e hσ hsize
  obtain ⟨hG, hG'⟩ := stepsA
  obtain ⟨J, _, D, P, poly117, hN⟩ := hquotAux_2 a G hG γ σ s r g 𝒮 ρ e hσ hsize
  have hR : ∀ j, ∃ (κ : Type) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ Empty) ℤ),
      (∀ i, BddDegA ((G g + 2) ^ 4) (Y i)) ∧ ∀ (S : Type) [Field S] (c : γ → S) (u : Empty → S),
        ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
          evalDerivation (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (D j) ≠ 0 →
            evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (P j) = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y i) = 0) :=
    fun j => hRoot γ Empty s (G g) 𝒮.W (D j) (P j) 𝒮.monic
      (boundedDegree_7 (powBoundAux_50 hG g) hsize.2.1) (poly117 j).1 (poly117 j).2
  choose κ hκ Y hYbEqLam hY using hR
  refine ⟨(Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ, inferInstance, mvPolyAux_735 𝒮 e Y,
    fun i => boundedDegree ((powBoundAux_1486 hG g).trans (hG' g)) (boundedDegreeMvPoly_86 𝒮 ρ hG hσ hsize e Y hYbEqLam i),
    fun S _ _ x c ϑ => ?_⟩
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨h1, h2, h3, h4⟩ := (evalDerivationEq_4 𝒮 e Y x c ϑ y).mp h
    have hreg : 𝒮.Regular c (x ∘ e) ϑ := (regularIffCoeff 𝒮 c (x ∘ e) ϑ).mpr ⟨h2, right_ne_zero_of_mul_eq_one h3⟩
    refine ⟨(valueEqZero_1053 𝒮 ρ e hN Y hY c).mpr h1, hreg, funext fun l => ?_⟩
    have hB : evalDerivation c (x ∘ e) ϑ 𝒮.B ≠ 0 := (div_ne_zero_iff.mp (hreg.2.2 (.inl l))).2
    simp only [Function.comp_apply, FldZeroZero.coordVar]
    rw [div_eq_iff hB, ← h4 l, mul_comm]
  · rintro ⟨hV, hreg, hx⟩
    obtain ⟨h2, hD⟩ := (regularIffCoeff 𝒮 c (x ∘ e) ϑ).mp hreg
    refine ⟨_, (evalDerivationEq_4 𝒮 e Y x c ϑ _).mpr
      ⟨(valueEqZero_1053 𝒮 ρ e hN Y hY c).mp hV, h2, inv_mul_cancel₀ hD, fun l => ?_⟩⟩
    have hB : evalDerivation c (x ∘ e) ϑ 𝒮.B ≠ 0 := (div_ne_zero_iff.mp (hreg.2.2 (.inl l))).2
    rw [← congrFun hx l]
    simp only [Function.comp_apply, FldZeroZero.coordVar]
    field_simp
end Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
end
end

end

import Conjectures.Goldbach.AlreadSumProduct.GermDepthBounds
import Conjectures.Goldbach.AlreadSumProduct.TangentSpaceHeights
import Conjectures.Goldbach.AlreadSumProduct.GrowthSteps2
import Conjectures.Goldbach.AlreadSumProduct.TangentSpaceHeights2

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

/-! 由切空间的基或低高度关系得到高度界。合并消元与增长估计，得到显式高度界。 -/

/- P.M15638 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm Module
open Arithmetic.V.RationalAbc (elimPadicNorm)
open Fintype (card)
open scoped Pointwise
variable {γ σ : Type} {s r : ℕ}
/-- 给出 φ (evalDerivation c x Θ W) 的等价表达式。 -/ private theorem polynomialHomEvalEq {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (c : γ → S)
    (x : Fin s → S) (Θ : S) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    φ (evalDerivation c x Θ W) = evalDerivation (φ ∘ c) (φ ∘ x) (φ Θ) W := by
  rw [evalDerivation, evalDerivation, Polynomial.hom_eval₂]
  congr 1
  ext i
  · simp [derivationAux_2]
  · cases i <;> simp [derivationAux_2]
/-- 给出 𝒮.val5 c t ϑ z f 的等价表达式。 -/ private theorem valuationEqEq_30 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.val5 c t ϑ z f = ∑ k, z k * 𝒮.val5 c t ϑ (Pi.single k 1) f := by
  classical
  simp only [FldZeroZero.val5, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring
/-- 给出 𝒮.valuationEq_9 c t ϑ z l 的等价表达式。 -/ private theorem valuationEqEqElim [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 c t ϑ z l = ∑ k, z k * 𝒮.valuationEq_9 c t ϑ (Pi.single k 1) l := by
  simp only [FldZeroZero.valuationEq_9, valuationEqEq_30 𝒮 c t ϑ z, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]
/-- 给出 φ (𝒮.valuationEq_9 c t ϑ z l) 的等价表达式。 -/ private theorem valuationEqEq_23 [Fintype γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    φ (𝒮.valuationEq_9 c t ϑ z l) = 𝒮.valuationEq_9 (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ z) l := by
  simp [FldZeroZero.valuationEq_9, FldZeroZero.val5, map_div₀, map_sub, map_mul, map_sum, polynomialHomEvalEq]
/-- 给出 φ (𝒮.coordVar c t ϑ l) 的等价表达式。 -/ private theorem coordEq_17 {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) :
    φ (𝒮.coordVar c t ϑ l) = 𝒮.coordVar (φ ∘ c) (φ ∘ t) (φ ϑ) l := by
  simp [FldZeroZero.coordVar, map_div₀, polynomialHomEvalEq]
/-- 证明条件 Regular。 -/ private theorem kaehlerDifferentialMembership_2 {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (h : 𝒮.Regular c t ϑ) : 𝒮.Regular (φ ∘ c) (φ ∘ t) (φ ϑ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun l => ?_⟩
  · rw [← polynomialHomEvalEq, h1, map_zero]
  · rw [← polynomialHomEvalEq]; exact (map_ne_zero φ).2 h2
  · rw [← coordEq_17]; exact (map_ne_zero φ).2 (h3 l)
/-- 化简左端为 Pi.single k 1。 -/ private theorem singleEq_79 [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (k : γ ⊕ Fin s) :
    φ ∘ (Pi.single k 1 : γ ⊕ Fin s → S) = Pi.single k 1 := by
  funext x
  by_cases hx : x = k
  · subst hx; simp
  · simp [hx]
/-- 给出 valuationEq_9 的计算公式。 -/ private theorem valuationEqEq_13 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (u : γ → S) (v : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 c t ϑ (Sum.elim u v) l = ∑ k, u k * 𝒮.valuationEq_9 c t ϑ (Pi.single (.inl k) 1) l +
      ∑ j, v j * 𝒮.valuationEq_9 c t ϑ (Pi.single (.inr j) 1) l := by
  rw [valuationEqEqElim, Fintype.sum_sum_type]
  rfl
/-- 给出 𝒮.adjugateEqPerm c t ϑ I 的等价表达式。 -/ private theorem evalEq_15 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (I : Fin s → σ ⊕ Fin r) :
    𝒮.adjugateEqPerm c t ϑ I = (Matrix.of fun j i => 𝒮.valuationEq_9 c t ϑ (Pi.single (.inr j) 1) (I i)).det := by
  unfold FldZeroZero.adjugateEqPerm
  congr 1
  ext j i
  rw [Matrix.of_apply, Matrix.of_apply, valuationEqEq_13]
  simp [Pi.single_apply]
/-- 给出 valuationEq_9 的计算公式。 -/ private theorem valuationEqEq_68 [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (k : γ ⊕ Fin s) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 (φ ∘ c) (φ ∘ t) (φ ϑ) (Pi.single k 1) l = φ (𝒮.valuationEq_9 c t ϑ (Pi.single k 1) l) := by
  rw [valuationEqEq_23, singleEq_79]
/-- 证明 φ (aeval f P) = aeval (φ ∘ f) P。 -/ private theorem mvP7 {ι S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (f : ι → S)
    (P : MvPolynomial ι ℤ) : φ (aeval f P) = aeval (φ ∘ f) P := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _
/-- 给出 valuationEq_9 的计算公式。 -/ private theorem valuationEqEqTrace [Fintype γ] [DecidableEq γ] {E : Type} [Field E] [NumberField E] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → ℚ)
    (t : Fin s → ℚ) (ϑ : ℚ) (K : ℕ) (ω : E) (x : γ ⊕ Fin s → E) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 c t ϑ (fun k => K * Algebra.trace ℚ E (ω * x k)) l = K * Algebra.trace ℚ E
      (ω * 𝒮.valuationEq_9 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) x l) := by
  rw [valuationEqEqElim, valuationEqEqElim (z := x)]
  simp_rw [valuationEqEq_68]
  rw [NumFieldIsIntegralCond.traceEq_45, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring
/-- 证明条件 AevalCoordCond。 -/ private theorem traceGt_3 [Fintype γ] [DecidableEq γ] [Fintype σ] [DecidableEq σ] {E : Type} [Field E] [NumberField E] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
    (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ) (K : ℕ) (ω : E) (u : γ → E)
    (h : 𝒮.AevalCoordCond ρ (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) u) :
    𝒮.AevalCoordCond ρ c t ϑ (fun k => K * Algebra.trace ℚ E (ω * u k)) := by
  intro i
  have e1 : ∀ l, 𝒮.valuationEq_9 c t ϑ (Sum.elim (fun k => K * Algebra.trace ℚ E (ω * u k)) 0) l = K *
      Algebra.trace ℚ E (ω * 𝒮.valuationEq_9 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ)
        (Sum.elim u 0) l) := by
    intro l
    rw [← valuationEqEqTrace]
    congr 1
    funext k
    cases k <;> simp
  simp_rw [e1]
  rw [← mul_zero (K : ℚ), ← map_zero (Algebra.trace ℚ E), ← mul_zero ω, ← h i, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : 𝒮.coordVar (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) = algebraMap ℚ E ∘ 𝒮.coordVar c t ϑ :=
    funext fun l => (coordEq_17 _ _ _ _ _ l).symm
  rw [hc, ← mvP7, Function.comp_apply,
    show ω * (algebraMap ℚ E (aeval (𝒮.coordVar c t ϑ) (pderiv l (ρ i))) * (algebraMap ℚ E (𝒮.coordVar c t ϑ l) *
      𝒮.valuationEq_9 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) (Sum.elim u 0) l)) =
      (aeval (𝒮.coordVar c t ϑ) (pderiv l (ρ i)) * 𝒮.coordVar c t ϑ l) • (ω *
      𝒮.valuationEq_9 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) (Sum.elim u 0) l) by
      rw [Algebra.smul_def, map_mul]; ring, map_smul, smul_eq_mul]
  ring
/-- 化简左端为 φ (𝒮.adjugateEqPerm c t ϑ I)。 -/ private theorem submatrixEq_13 [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) :
    𝒮.adjugateEqPerm (φ ∘ c) (φ ∘ t) (φ ϑ) I = φ (𝒮.adjugateEqPerm c t ϑ I) := by
  rw [evalEq_15, evalEq_15, RingHom.map_det]
  congr 1
  ext j i
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, valuationEqEq_68]
/-- 证明 (m : E) 在整数环上整。 -/ private theorem isIntegralAux_159 {E : Type} [Field E] (m : ℕ) : IsIntegral ℤ (m : E) := by
  have : IsIntegral ℤ (algebraMap ℤ E (m : ℤ)) := isIntegral_algebraMap
  simpa using this
/-- 证明 ht (m : ℚ) ≤ Real.log B。 -/ private theorem logBound_220 (m : ℤ) {B : ℝ} (hB1 : 1 ≤ B) (hm : |(m : ℝ)| ≤ B) : ht (m : ℚ) ≤ Real.log B := by
  rw [ht, Module.finrank_self, Nat.cast_one, div_one, Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max]
  apply Real.log_le_log (by simp)
  rw [Rat.num_intCast, Rat.den_intCast]
  rcases le_total m.natAbs 1 with h | h
  · rw [max_eq_right h]; simpa using hB1
  · rw [max_eq_left h, Nat.cast_natAbs, Int.cast_abs]; exact hm
/-- 证明条件 NumFieldCardCond_21。 -/ theorem finrankFinrankPos_30 : NumFieldCardCond_21 := by
  intro γ σ E _ _ _ _ _ s r n N 𝒮 ρ c h y z q t₀ germAux_16 hW hd hy hN h1 hyh hz hq
  classical
  have hd1Aux : 1 ≤ finrank ℚ E := Module.finrank_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hd1Aux.trans hd
  set R : ℝ := Real.exp (N * h) with hSmEqMaxSm
  have hHDvdAlgebraMap : (N : ℝ) ≤ N * h := by nlinarith
  have hR2Impl : 2 ≤ R := by have := Real.add_one_le_exp (N * h); linarith
  have hR1 : 1 ≤ R := by linarith
  have real33 : (N : ℝ) ≤ R := by have := Real.add_one_le_exp (N * h); linarith
  have hmul : ∀ x ∈ y, Height.mulHeight₁ x ≤ R := by
    intro x hx
    rw [← Real.exp_log (Height.mulHeight₁_pos x), ← Height.logHeight₁_eq_log_mulHeight₁]
    apply Real.exp_le_exp.2
    have hx' := hyh x hx
    rw [ht, div_le_iff₀ (by exact_mod_cast Module.finrank_pos)] at hx'
    have : (finrank ℚ E : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by linarith)
    linarith
  have hconj : ∀ x ∈ y, ∀ τ : E →+* ℂ, ‖τ x‖ ≤ R := fun x hx τ =>
    (NumFieldIsIntegralCond.normLeHeight_4 x τ).trans (hmul x hx)
  choose casesZero hCasesZeroNonneg casesZeroNumField casesZeroNumField_2 using fun x : E => NumberField.exists_nat_le_mulHeight₁ x
  set D₀ : ℕ := ∏ x ∈ y, casesZero x with detAux_24
  have hIsIntegralEqBy_28 : ∀ x ∈ y, IsIntegral ℤ ((D₀ : E) * x) := by
    intro x hx
    rw [detAux_24, ← Finset.mul_prod_erase y casesZero hx, Nat.cast_mul, mul_comm (casesZero x : E), mul_assoc]
    exact (isIntegralAux_159 _).mul (casesZeroNumField_2 x)
  have hPowEqBy_166 : (D₀ : ℝ) ≤ R ^ N := by
    rw [detAux_24, Nat.cast_prod]
    calc ∏ x ∈ y, (casesZero x : ℝ) ≤ ∏ _x ∈ y, R :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun x hx => (casesZeroNumField x).trans (hmul x hx)
      _ = R ^ y.card := Finset.prod_const R
      _ ≤ R ^ N := pow_le_pow_right₀ hR1 hy
  set Y : Set E := (y : Set E)
  set M : Submodule ℚ E := Submodule.span ℚ (insert 1 Y)
  obtain ⟨j, hjd, hj⟩ := NumFieldIsIntegralCond.powEq_192 M (Submodule.subset_span (Set.mem_insert _ _))
  have hAddLeN : j ≤ N := hjd.trans hd
  set F := M ^ j with hArgEq
  have hFLeM_2 : F * M ≤ F := by rw [hArgEq, ← pow_succ, hj]
  have logHeightAux_9 : ∀ a ∈ F, ∀ b ∈ F, a * b ∈ F := fun a ha b hb =>
    NumFieldIsIntegralCond.powLeF hFLeM_2 j (Submodule.mul_mem_mul ha hb)
  have hHouseEqHouseIntCast : (1 : E) ∈ F := by
    simpa using Submodule.pow_mem_pow M (Submodule.subset_span (Set.mem_insert 1 Y)) j
  have nonnegGt : ∀ x ∈ y, x ∈ F := fun x hx => by
    simpa using hFLeM_2 (Submodule.mul_mem_mul hHouseEqHouseIntCast (Submodule.subset_span (Set.mem_insert_of_mem _ hx)))
  have hinv : ∀ x ∈ F, x⁻¹ ∈ F := fun x hx => by
    let A : Subalgebra ℚ E :=
      { carrier := F
        mul_mem' := fun ha hb => logHeightAux_9 _ ha _ hb
        one_mem' := hHouseEqHouseIntCast
      , add_mem' := F.add_mem
        zero_mem' := F.zero_mem
        algebraMap_mem' := fun a => by rw [Algebra.algebraMap_eq_smul_one]; exact F.smul_mem a hHouseEqHouseIntCast }
    exact A.inv_mem_of_algebraic (x := ⟨x, hx⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨ι, _, ω, β, hLogHeightAeval, hrec⟩ := NumFieldIsIntegralCond.algebraMapEq_154 F _ (Submodule.span_pow _ j).symm hinv
  have hIsIntegralEqBy_9 : ∀ i, (∀ τ : E →+* ℂ, ‖τ (ω i)‖ ≤ R ^ N) ∧ IsIntegral ℤ ((D₀ : E) ^ N * ω i) := by
    intro i
    obtain ⟨h1Impl, h2'⟩ := NumFieldIsIntegralCond.normLeIsIntegral Y D₀ hR1 (fun x hx => ⟨hconj x hx, hIsIntegralEqBy_28 x hx⟩) j (ω i) (hLogHeightAeval i)
    refine ⟨fun τ => (h1Impl τ).trans (pow_le_pow_right₀ hR1 hAddLeN), ?_⟩
    rw [show (D₀ : E) ^ N * ω i = (D₀ : E) ^ (N - j) * ((D₀ : E) ^ j * ω i) by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hAddLeN]]
    exact ((isIntegralAux_159 D₀).pow _).mul h2'
  set φ : ℚ →+* E := algebraMap ℚ E with hφ
  let U : ι × Fin (card σ) → γ → E := fun p k => φ (Algebra.trace ℚ E (ω p.1 * z p.2 k))
  have hzspan : ∀ b, z b ∈ Submodule.span E (Set.range U) := by
    intro b
    have e : z b = ∑ i, β i • U (i, b) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U]
      conv_lhs => rw [hrec _ (nonnegGt _ (hz b k))]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, b), rfl⟩)
  let A : Matrix γ σ E := Matrix.of fun k i => 𝒮.valuationEq_9 (φ ∘ c) t₀ germAux_16 (Pi.single (.inl k) 1) (.inl i)
  let T : Matrix (Fin s) σ E := Matrix.of fun j i => 𝒮.valuationEq_9 (φ ∘ c) t₀ germAux_16 (Pi.single (.inr j) 1) (.inl i)
  have hspImpl : ∀ (u : γ → E) (v : Fin s → E) (i : σ),
      𝒮.valuationEq_9 (φ ∘ c) t₀ germAux_16 (Sum.elim u v) (.inl i) = Matrix.vecMul u A i + Matrix.vecMul v T i := by
    intro u v i
    rw [valuationEqEq_13]
    rfl
  obtain ⟨e, he⟩ := NumFieldIsIntegralCond.matE54 A T U z hzspan fun v => by
    obtain ⟨eisensteinSeriesUpperHalfPlane, y', hvAux⟩ := hW.2.2.1 v
    exact ⟨eisensteinSeriesUpperHalfPlane, y', funext fun i => by rw [hvAux i, hspImpl, Pi.add_apply]⟩
  let ω' : Fin (card σ) → E := fun b => (e b).elim 0 fun p => ω p.1
  let b' : Fin (card σ) → Fin (card σ) := fun b => (e b).elim b fun p => p.2
  have hUe : ∀ b, (e b).elim 0 U = fun k => φ (Algebra.trace ℚ E (ω' b * z (b' b) k)) := by
    intro b
    simp only [U, ω', b']
    cases e b <;> funext k <;> simp
  have hIsIntegralEqBy_23 : ∀ b, (∀ τ : E →+* ℂ, ‖τ (ω' b)‖ ≤ R ^ N) ∧ IsIntegral ℤ ((D₀ : E) ^ N * ω' b) := by
    intro b
    cases hb : e b with
    | none => simp [ω', hb, isIntegral_zero, pow_nonneg (zero_le_one.trans hR1)]
    | some p => simpa [ω', hb] using hIsIntegralEqBy_9 p.1
  set K : ℕ := D₀ ^ (N + 1) with hK
  have hMulDistinct_2 : (K : ℝ) ≤ R ^ (N * (N + 1)) := by
    rw [hK, Nat.cast_pow, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hPowEqBy_166 _
  have hint : ∀ b k, ∃ m : ℤ, (m : ℚ) = K * Algebra.trace ℚ E (ω' b * z (b' b) k) := by
    intro b k
    obtain ⟨m, hm⟩ := NumFieldIsIntegralCond.traceEq_28 ((hIsIntegralEqBy_23 b).2.mul (hIsIntegralEqBy_28 _ (hz _ k)))
    refine ⟨m, ?_⟩
    rw [hm, show (D₀ : E) ^ N * ω' b * ((D₀ : E) * z (b' b) k) = ((K : ℕ) : E) * (ω' b * z (b' b) k) by
      rw [hK]; push_cast; ring, NumFieldIsIntegralCond.traceEq_49]
  choose z' hz' using hint
  have hTranscendentalEq_3 : ∀ (a x : E) {A' B' : ℝ}, 0 ≤ A' → 0 ≤ B' → (∀ τ : E →+* ℂ, ‖τ a‖ ≤ A') →
      (∀ τ : E →+* ℂ, ‖τ x‖ ≤ B') → |((Algebra.trace ℚ E (a * x) : ℚ) : ℝ)| ≤ N * (A' * B') := by
    intro a x A' B' hA hB ha hx
    refine (NumFieldIsIntegralCond.traceLeFinrank _).trans ?_
    calc ∑ τ : E →ₐ[ℚ] ℂ, ‖τ (a * x)‖ ≤ ∑ sumLeSum : E →ₐ[ℚ] ℂ, A' * B' := Finset.sum_le_sum fun τ _ => by
          rw [map_mul, norm_mul]
          exact mul_le_mul (ha (τ : E →+* ℂ)) (hx (τ : E →+* ℂ)) (norm_nonneg _) hA
      _ = finrank ℚ E * (A' * B') := by rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ E ℂ, nsmul_eq_mul]
      _ ≤ N * (A' * B') := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (mul_nonneg hA hB)
  have hIdealEqPosOfNeZero : 0 ≤ R := by linarith
  have hWithZeroEq : N * (N + 1) + N + 5 ≤ (N + 2) ^ 5 := by
    have hLogEqDivLeSelf : 1 ≤ N := by exact_mod_cast hN1
    calc N * (N + 1) + N + 5 ≤ (N + 2) ^ 2 := by nlinarith
      _ ≤ (N + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hexpAux : ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) ≤ (N + 2) ^ 6 * h := by
    have : (N * (N + 1) + N + 5) * N ≤ (N + 2) ^ 6 := by
      calc (N * (N + 1) + N + 5) * N ≤ (N + 2) ^ 5 * (N + 2) := Nat.mul_le_mul hWithZeroEq (by omega)
        _ = (N + 2) ^ 6 := by ring
    have h' : ((N * (N + 1) + N + 5 : ℕ) : ℝ) * N ≤ (N + 2) ^ 6 := by exact_mod_cast this
    calc ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) = ((N * (N + 1) + N + 5 : ℕ) : ℝ) * N * h := by ring
      _ ≤ (N + 2) ^ 6 * h := mul_le_mul_of_nonneg_right h' (by linarith)
  have hLogLePow_15 : ∀ a : ℕ, Real.log (R ^ a) = a * (N * h) := fun a => by rw [Real.log_pow, hSmEqMaxSm, Real.log_exp]
  set m₁ : ℕ := ⌈R ^ (N * (N + 1) + N + 4)⌉₊ with hm₁
  have hCeilPosEq_4 : 0 < m₁ := Nat.ceil_pos.2 (pow_pos (by linarith) _)
  have hPowEqBy_727 : (m₁ : ℝ) ≤ R ^ (N * (N + 1) + N + 5) := by
    have h1Impl : 1 ≤ R ^ (N * (N + 1) + N + 4) := one_le_pow₀ hR1
    calc (m₁ : ℝ) ≤ R ^ (N * (N + 1) + N + 4) + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      _ ≤ R ^ (N * (N + 1) + N + 4) * R := by nlinarith
      _ = R ^ (N * (N + 1) + N + 5) := by rw [← pow_succ]
  refine ⟨z', 1, m₁, one_pos, hCeilPosEq_4, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.cast_one, one_mul]
    calc Real.log m₁ ≤ Real.log (R ^ (N * (N + 1) + N + 5)) := Real.log_le_log (by exact_mod_cast hCeilPosEq_4) hPowEqBy_727
      _ = ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) := hLogLePow_15 _
      _ ≤ _ := hexpAux
  · intro b k
    have hb : |((z' b k : ℤ) : ℝ)| ≤ R ^ (N * (N + 1) + N + 2) := by
      have e1 : ((z' b k : ℤ) : ℝ) = (K : ℝ) * ((Algebra.trace ℚ E (ω' b * z (b' b) k) : ℚ) : ℝ) := by
        have := congrArg (fun x : ℚ => (x : ℝ)) (hz' b k)
        push_cast at this ⊢
        exact this
      rw [e1, abs_mul, Nat.abs_cast]
      have htrAux := hTranscendentalEq_3 (ω' b) (z (b' b) k) (pow_nonneg hIdealEqPosOfNeZero N) hIdealEqPosOfNeZero (hIsIntegralEqBy_23 b).1 (hconj _ (hz _ k))
      calc (K : ℝ) * |((Algebra.trace ℚ E (ω' b * z (b' b) k) : ℚ) : ℝ)| ≤ R ^ (N * (N + 1)) * (N * (R ^ N * R)) :=
            mul_le_mul hMulDistinct_2 htrAux (abs_nonneg _) (pow_nonneg hIdealEqPosOfNeZero _)
        _ ≤ R ^ (N * (N + 1)) * (R * (R ^ N * R)) := by gcongr
        _ = R ^ (N * (N + 1) + N + 2) := by ring
    calc ht ((z' b k : ℤ) : ℚ) ≤ Real.log (R ^ (N * (N + 1) + N + 2)) := logBound_220 _ (one_le_pow₀ hR1) hb
      _ = ((N * (N + 1) + N + 2 : ℕ) : ℝ) * (N * h) := hLogLePow_15 _
      _ ≤ ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) := by
          apply mul_le_mul_of_nonneg_right _ (by nlinarith)
          exact_mod_cast (by omega : N * (N + 1) + N + 2 ≤ N * (N + 1) + N + 5)
      _ ≤ _ := hexpAux
  · intro v
    obtain ⟨eisensteinSeriesUpperHalfPlane, y', hvAux⟩ := he v
    have hProdPosEq_4 : 0 < D₀ := Finset.prod_pos fun x _ => Nat.pos_of_ne_zero (hCasesZeroNonneg x)
    have hK0 : (K : E) ≠ 0 := by rw [hK]; exact_mod_cast (pow_pos hProdPosEq_4 _).ne'
    refine ⟨eisensteinSeriesUpperHalfPlane, fun b => y' b / K, fun i => ?_⟩
    rw [hspImpl, congrFun hvAux i, Pi.add_apply]
    congr 2
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hUe]
    funext k
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← map_intCast φ, hz' b k, φ.map_mul, map_natCast]
    field_simp
  · intro t ϑ hreg b
    have hAlgebraMapEq_94 := kaehlerDifferentialMembership_2 φ 𝒮 c t ϑ hreg
    obtain ⟨hSubmodCompletionWitt, hEqAux⟩ := hW.2.2.2 E (φ ∘ t) (φ ϑ) hAlgebraMapEq_94 (b' b)
    refine ⟨?_, ?_⟩
    · have e : (fun k => ((z' b k : ℤ) : ℚ)) = fun k => (K : ℚ) * Algebra.trace ℚ E (ω' b * z (b' b) k) :=
        funext (hz' b)
      rw [e]
      exact traceGt_3 𝒮 ρ c t ϑ K (ω' b) (z (b' b)) hSubmodCompletionWitt
    intro w I v hminAux hmax hvAux l
    set aQ : γ ⊕ Fin s → σ ⊕ Fin r → ℚ := fun k l => 𝒮.valuationEq_9 c t ϑ (Pi.single k 1) l with fixAux_2
    let MatrixTopCond : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun j i => aQ (.inr j) (I i)
    have hOnePointNeOneNeZero : MatrixTopCond.det ≠ 0 := by rw [← evalEq_15]; exact hminAux
    let HeckeFrobenius : Matrix (Fin s) (Fin s) E := Matrix.of fun j i => φ (aQ (.inr j) (I i))
    have hMatrixEq_45 : HeckeFrobenius.det ≠ 0 := by
      have : HeckeFrobenius = φ.mapMatrix MatrixTopCond := by ext; rfl
      rw [this, ← RingHom.map_det]
      exact (map_ne_zero φ).2 hOnePointNeOneNeZero
    have hLE : ∀ (u : γ → E) (v : Fin s → E) l, 𝒮.valuationEq_9 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim u v) l =
        ∑ k, u k * φ (aQ (.inl k) l) + ∑ j, v j * φ (aQ (.inr j) l) := by
      intro u v l
      rw [valuationEqEq_13]
      simp only [valuationEqEq_68, fixAux_2]
    let matrixZModEqEval : Fin s → E := fun i => ∑ k, z (b' b) k * φ (aQ (.inl k) (I i))
    let normBoundAux : Fin s → E := Matrix.vecMul (-matrixZModEqEval) HeckeFrobenius⁻¹
    have isAlgAux148 : Matrix.vecMul normBoundAux HeckeFrobenius = -matrixZModEqEval := by
      simp only [normBoundAux, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hMatrixEq_45), Matrix.vecMul_one]
    have hzeroA : ∀ i, 𝒮.valuationEq_9 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) normBoundAux) (I i) = 0 := by
      intro i
      rw [hLE]
      have := congrFun isAlgAux148 i
      simp only [Matrix.vecMul, dotProduct, HeckeFrobenius, Matrix.of_apply, Pi.neg_apply] at this
      rw [this]
      simp [matrixZModEqEval]
    have hPadicNorm_3 : ∀ I', 𝒮.adjugateEqPerm (φ ∘ c) (φ ∘ t) (φ ϑ) I' = φ (𝒮.adjugateEqPerm c t ϑ I') := fun I' =>
      submatrixEq_13 φ 𝒮 c t ϑ I'
    have hMapNeZeroDistinct_18 : 𝒮.adjugateEqPerm (φ ∘ c) (φ ∘ t) (φ ϑ) I ≠ 0 := by rw [hPadicNorm_3]; exact (map_ne_zero φ).2 hminAux
    have hIsAlgEqBy_5 := hEqAux I normBoundAux hMapNeZeroDistinct_18 hzeroA l
    set padicNormAux_6 : (Fin s → σ ⊕ Fin r) → ℚ := fun I' => 𝒮.adjugateEqPerm c t ϑ I' / 𝒮.adjugateEqPerm c t ϑ I with hPadicIntEqMul
    have infPlace41 : (fun I' => 𝒮.adjugateEqPerm (φ ∘ c) (φ ∘ t) (φ ϑ) I' / 𝒮.adjugateEqPerm (φ ∘ c) (φ ∘ t) (φ ϑ) I) =
        fun I' => φ (padicNormAux_6 I') := by
      funext I'
      rw [hPadicIntEqMul, map_div₀, hPadicNorm_3, hPadicNorm_3]
    simp only [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp] at hIsAlgEqBy_5
    simp only [infPlace41] at hIsAlgEqBy_5
    set VojtaEffective := 𝒮.valuationEq_9 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) normBoundAux) l with vojtaEffectiveValEq
    let v' : Fin s → ℚ := fun j => K * Algebra.trace ℚ E (ω' b * normBoundAux j)
    have hdir : Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v' =
        fun k => (K : ℚ) * Algebra.trace ℚ E (ω' b * (Sum.elim (z (b' b)) normBoundAux) k) := by
      funext k
      cases k with
      | inl k => exact hz' b k
      | inr j => rfl
    have hvalAux : ∀ l', 𝒮.valuationEq_9 c t ϑ (Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v') l' =
        K * Algebra.trace ℚ E (ω' b * 𝒮.valuationEq_9 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) normBoundAux) l') := by
      intro l'
      rw [hdir, valuationEqEqTrace]
    have hv' : ∀ i, 𝒮.valuationEq_9 c t ϑ (Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v') (I i) = 0 := by
      intro i
      rw [hvalAux, hzeroA, mul_zero, map_zero, mul_zero]
    have hvv : v = v' := by
      have hdiff : Matrix.vecMul (v - v') MatrixTopCond = 0 := by
        funext i
        have h1 := hvAux i
        have h2 := hv' i
        rw [valuationEqEq_13] at h1 h2
        simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, MatrixTopCond,
          Matrix.of_apply, fixAux_2]
        linarith
      have := congrArg (fun x => Matrix.vecMul x MatrixTopCond⁻¹) hdiff
      simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hOnePointNeOneNeZero), Matrix.vecMul_one,
        Matrix.zero_vecMul] at this
      exact sub_eq_zero.1 this
    rw [hvv, hvalAux]
    have hcard : (n : ℝ) * ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) ≤ N := by
      have : n * (n + 1) ^ card (Fin s → σ ⊕ Fin r) ≤ N := by
        rw [show card (Fin s → σ ⊕ Fin r) = (card σ + r) ^ s by simp [Fintype.card_sum]]
        calc n * (n + 1) ^ ((card σ + r) ^ s) ≤ (n + 1) * (n + 1) ^ ((card σ + r) ^ s) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (n + 1) ^ ((card σ + r) ^ s + 1) := by ring
          _ ≤ N := hN
      exact_mod_cast this
    cases w with
    | none =>
      simp only [elimPadicNorm, Option.elim, Nat.cast_one, one_mul]
      have hρ : ∀ I', |(padicNormAux_6 I' : ℝ)| ≤ 1 := by
        intro I'
        have := hmax I'
        simp only [elimPadicNorm, Option.elim] at this
        rw [hPadicIntEqMul, Rat.cast_div, abs_div, div_le_one (abs_pos.2 (by exact_mod_cast hminAux))]
        exact this
      have hzAux : ∀ τ : E →+* ℂ, ‖τ VojtaEffective‖ ≤ R ^ 3 := by
        intro τ
        have heq := congrArg τ hIsAlgEqBy_5
        simp only [map_add, map_sum, map_mul, map_pow, map_zero] at heq
        have hb1 := NumFieldIsIntegralCond.normLeSum_4 (τ VojtaEffective) _ heq
        have hb2 : ∑ k : Fin n, ‖τ (aeval (fun I' => φ (padicNormAux_6 I')) (q (b' b) I l k))‖ ≤ N * R := by
          calc ∑ k : Fin n, ‖τ (aeval (fun I' => φ (padicNormAux_6 I')) (q (b' b) I l k))‖
              ≤ ∑ _k : Fin n, ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) * R := Finset.sum_le_sum fun k _ => by
                have := NumFieldIsIntegralCond.aevalLeSupport (q (b' b) I l k) (hW.1 _ _ _ _) Y (hq _ _ _ _) τ hIdealEqPosOfNeZero
                  (fun x hx => hconj x hx τ) padicNormAux_6 hρ
                exact_mod_cast this
            _ = n * ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) * R := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            _ ≤ N * R := mul_le_mul_of_nonneg_right hcard hIdealEqPosOfNeZero
        have h3 : (N : ℝ) * R ≤ R * R := mul_le_mul_of_nonneg_right real33 hIdealEqPosOfNeZero
        have h4 : 1 + R * R ≤ R ^ 3 := by nlinarith
        linarith
      calc |(((K : ℚ) * Algebra.trace ℚ E (ω' b * VojtaEffective) : ℚ) : ℝ)|
          = K * |((Algebra.trace ℚ E (ω' b * VojtaEffective) : ℚ) : ℝ)| := by push_cast; rw [abs_mul, Nat.abs_cast]
        _ ≤ R ^ (N * (N + 1)) * (N * (R ^ N * R ^ 3)) :=
            mul_le_mul hMulDistinct_2 (hTranscendentalEq_3 _ _ (pow_nonneg hIdealEqPosOfNeZero _) (pow_nonneg hIdealEqPosOfNeZero _) (hIsIntegralEqBy_23 b).1 hzAux) (abs_nonneg _)
              (pow_nonneg hIdealEqPosOfNeZero _)
        _ ≤ R ^ (N * (N + 1)) * (R * (R ^ N * R ^ 3)) := by gcongr
        _ = R ^ (N * (N + 1) + N + 4) := by ring
        _ ≤ m₁ := Nat.le_ceil _
    | some p =>
      have : Fact (p : ℕ).Prime := ⟨p.2⟩
      simp only [elimPadicNorm, Option.elim, Nat.cast_one, one_mul]
      have hUnivMembership : ∀ I', padicNorm p (padicNormAux_6 I') ≤ 1 := by
        intro I'
        have h' := hmax I'
        simp only [elimPadicNorm, Option.elim] at h'
        have h'' : padicNorm p (𝒮.adjugateEqPerm c t ϑ I') ≤ padicNorm p (𝒮.adjugateEqPerm c t ϑ I) := by exact_mod_cast h'
        rw [hPadicIntEqMul, padicNorm.div, div_le_one (lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero hminAux).symm)]
        exact h''
      set β : ℕ := ∏ I', (padicNormAux_6 I').den with hAddEq_9
      have hβ : padicNorm p ((β ^ n : ℕ) : ℚ) = 1 := by
        have := (padicNorm.int_eq_one_iff (p := p) ((β ^ n : ℕ) : ℤ)).2 (by
          intro hdvd
          have h1Impl : (p : ℕ) ∣ β ^ n := Int.natCast_dvd_natCast.1 hdvd
          have valuationEval_2 := (Nat.Prime.prime p.2).dvd_of_dvd_pow h1Impl
          obtain ⟨I', -, hI'⟩ := ((Nat.Prime.prime p.2).dvd_finsetProd_iff _).1 valuationEval_2
          have h2' := NumFieldIsIntegralCond.padicNormEqOne (hUnivMembership I')
          rw [padicNorm.int_eq_one_iff] at h2'
          exact h2' (Int.natCast_dvd_natCast.2 hI'))
        simpa using this
      set μ : E := ((β : ℕ) : E) ^ n * D₀ with hμ
      have hMulLeJ : ∀ k, IsIntegral ℤ (μ * aeval (fun I' => φ (padicNormAux_6 I')) (q (b' b) I l k)) := fun k =>
        NumFieldIsIntegralCond.isIntegralGtAlgebraMap _ (hW.1 _ _ _ _) Y (hq _ _ _ _) D₀ hIsIntegralEqBy_28 padicNormAux_6
      have hValuePos_29 : IsIntegral ℤ μ := ((isIntegralAux_159 _).pow _).mul (isIntegralAux_159 _)
      have hSubmodSpan : IsIntegral ℤ (μ * VojtaEffective) := by
        refine NumFieldIsIntegralCond.isIntegralAux_4 (μ * VojtaEffective)
          (fun k => μ ^ (n - 1 - k) * (μ * aeval (fun I' => φ (padicNormAux_6 I')) (q (b' b) I l k)))
          (fun k => (hValuePos_29.pow _).mul (hMulLeJ k)) ?_
        have e : (μ * VojtaEffective) ^ n + ∑ k : Fin n, μ ^ (n - 1 - k) * (μ * aeval (fun I' => φ (padicNormAux_6 I')) (q (b' b) I l k)) *
            (μ * VojtaEffective) ^ (k : ℕ) = μ ^ n * (VojtaEffective ^ n + ∑ k : Fin n, aeval (fun I' => φ (padicNormAux_6 I')) (q (b' b) I l k) *
              VojtaEffective ^ (k : ℕ)) := by
          rw [mul_add, Finset.mul_sum, mul_pow]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk := k.2
          rw [show μ ^ n = μ ^ (n - 1 - k) * μ * μ ^ (k : ℕ) by
            rw [← pow_succ, ← pow_add]; congr 1; omega]
          ring
        rw [e, hIsAlgEqBy_5, mul_zero]
      obtain ⟨m, hm⟩ := NumFieldIsIntegralCond.traceEq_28 ((hIsIntegralEqBy_23 b).2.mul hSubmodSpan)
      have hX : ((β ^ n : ℕ) : ℚ) * (K * Algebra.trace ℚ E (ω' b * VojtaEffective)) = m := by
        rw [hm, show (D₀ : E) ^ N * ω' b * (μ * VojtaEffective) = ((β ^ n * K : ℕ) : E) * (ω' b * VojtaEffective) by
          rw [hμ, hK]; push_cast; ring, NumFieldIsIntegralCond.traceEq_49]
        push_cast
        ring
      have hpn : padicNorm p (K * Algebra.trace ℚ E (ω' b * VojtaEffective)) ≤ 1 := by
        have := padicNorm.of_int (p := p) m
        rw [← hX, padicNorm.mul, hβ, one_mul] at this
        exact this
      exact_mod_cast hpn
end Arithmetic.V.SubIffFam
end
end

/- P.M56498 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.NumFieldCardCond_30
open MvPolynomial NumberField Module Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm
open Fintype (card)
variable {γ σ : Type} {s r : ℕ}
/-- 给出 φ (evalDerivation c x Θ W) 的等价表达式。 -/ theorem unfoldDerivationEq {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (c : γ → S)
    (x : Fin s → S) (Θ : S) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    φ (evalDerivation c x Θ W) = evalDerivation (φ ∘ c) (φ ∘ x) (φ Θ) W := by
  rw [evalDerivation, evalDerivation, Polynomial.hom_eval₂]
  congr 1
  ext i
  · simp [derivationAux_2]
  · cases i <;> simp [derivationAux_2]
/-- 给出 𝒮.val5 c t ϑ z f 的等价表达式。 -/ theorem valuationEqEq_30 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.val5 c t ϑ z f = ∑ k, z k * 𝒮.val5 c t ϑ (Pi.single k 1) f := by
  simp only [FldZeroZero.val5, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring
/-- 给出 𝒮.valuationEq_9 c t ϑ z l 的等价表达式。 -/ theorem valuationEqEqElim [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 c t ϑ z l = ∑ k, z k * 𝒮.valuationEq_9 c t ϑ (Pi.single k 1) l := by
  simp only [FldZeroZero.valuationEq_9, valuationEqEq_30 𝒮 c t ϑ z, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]
/-- 给出 valuationEq_9 的计算公式。 -/ theorem valuationEqEq_14 [Fintype γ] [DecidableEq γ] {S κ : Type} [Field S] [Fintype κ] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (a : κ → S) (Z : κ → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 c t ϑ (∑ τ, a τ • Z τ) l = ∑ τ, a τ * 𝒮.valuationEq_9 c t ϑ (Z τ) l := by
  have e : ∀ τ, 𝒮.valuationEq_9 c t ϑ (Z τ) l = ∑ k, Z τ k * 𝒮.valuationEq_9 c t ϑ (Pi.single k 1) l := fun τ =>
    valuationEqEqElim 𝒮 c t ϑ (Z τ) l
  rw [valuationEqEqElim]
  simp only [e, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
/-- 给出 φ (𝒮.valuationEq_9 c t ϑ z l) 的等价表达式。 -/ theorem valuationEqEq_23 [Fintype γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    φ (𝒮.valuationEq_9 c t ϑ z l) = 𝒮.valuationEq_9 (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ z) l := by
  simp [FldZeroZero.valuationEq_9, FldZeroZero.val5, map_div₀, map_sub, map_mul, map_sum, unfoldDerivationEq]
/-- 给出 φ (𝒮.coordVar c t ϑ l) 的等价表达式。 -/ theorem coordEq_17 {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) :
    φ (𝒮.coordVar c t ϑ l) = 𝒮.coordVar (φ ∘ c) (φ ∘ t) (φ ϑ) l := by
  simp [FldZeroZero.coordVar, map_div₀, unfoldDerivationEq]
/-- 证明条件 Regular。 -/ theorem kaehlerDifferentialMembership_2 {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (h : 𝒮.Regular c t ϑ) : 𝒮.Regular (φ ∘ c) (φ ∘ t) (φ ϑ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun l => ?_⟩
  · rw [← unfoldDerivationEq, h1, map_zero]
  · rw [← unfoldDerivationEq]; exact (map_ne_zero φ).2 h2
  · rw [← coordEq_17]; exact (map_ne_zero φ).2 (h3 l)
/-- 化简左端为 Pi.single k 1。 -/ theorem singleEq_79 [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (k : γ ⊕ Fin s) :
    φ ∘ (Pi.single k 1 : γ ⊕ Fin s → S) = Pi.single k 1 := by
  funext x
  by_cases hx : x = k
  · subst hx; simp
  · simp [hx]
/-- 给出 valuationEq_9 的计算公式。 -/ theorem valuationEqEq_13 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) (u : γ → S) (v : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 c t ϑ (Sum.elim u v) l = ∑ k, u k * 𝒮.valuationEq_9 c t ϑ (Pi.single (.inl k) 1) l +
      ∑ j, v j * 𝒮.valuationEq_9 c t ϑ (Pi.single (.inr j) 1) l := by
  rw [valuationEqEqElim, Fintype.sum_sum_type]
  rfl
/-- 给出 𝒮.adjugateEqPerm c t ϑ I 的等价表达式。 -/ theorem evalEq_15 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) :
    𝒮.adjugateEqPerm c t ϑ I = (Matrix.of fun j i => 𝒮.valuationEq_9 c t ϑ (Pi.single (.inr j) 1) (I i)).det := by
  unfold FldZeroZero.adjugateEqPerm
  congr 1
  ext j i
  rw [Matrix.of_apply, Matrix.of_apply, valuationEqEq_13]
  simp [Pi.single_apply]
/-- 给出 valuationEq_9 的计算公式。 -/ theorem valuationEqEq_68 [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S')
    (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S) (k : γ ⊕ Fin s) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 (φ ∘ c) (φ ∘ t) (φ ϑ) (Pi.single k 1) l = φ (𝒮.valuationEq_9 c t ϑ (Pi.single k 1) l) := by
  rw [valuationEqEq_23, singleEq_79]
/-- 证明 φ (aeval f P) = aeval (φ ∘ f) P。 -/ theorem mvP7 {ι S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (f : ι → S)
    (P : MvPolynomial ι ℤ) : φ (aeval f P) = aeval (φ ∘ f) P := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _
/-- 化简左端为 φ (𝒮.adjugateEqPerm c t ϑ I)。 -/ theorem submatrixEq_13 [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S')
    (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) :
    𝒮.adjugateEqPerm (φ ∘ c) (φ ∘ t) (φ ϑ) I = φ (𝒮.adjugateEqPerm c t ϑ I) := by
  rw [evalEq_15, evalEq_15, RingHom.map_det]
  congr 1
  ext j i
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, valuationEqEq_68]
/-- 选取满足所列约束的 y。 -/ theorem evalE30 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) {I : Fin s → σ ⊕ Fin r} (hI : 𝒮.adjugateEqPerm c t ϑ I ≠ 0) (u : γ → S) :
    ∃ y : Fin s → S, ∀ j, 𝒮.valuationEq_9 c t ϑ (Sum.elim u y) (I j) = 0 := by
  set M : Matrix (Fin s) (Fin s) S := Matrix.of fun j i => 𝒮.valuationEq_9 c t ϑ (Pi.single (.inr j) 1) (I i) with hM
  have hdetAux : M.det ≠ 0 := by rw [hM, ← evalEq_15]; exact hI
  set g : Fin s → S := fun i => ∑ k, u k * 𝒮.valuationEq_9 c t ϑ (Pi.single (.inl k) 1) (I i) with hg
  refine ⟨Matrix.vecMul (-g) M⁻¹, fun j => ?_⟩
  have hy : Matrix.vecMul (Matrix.vecMul (-g) M⁻¹) M = -g := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdetAux), Matrix.vecMul_one]
  have h2 : ∑ j', Matrix.vecMul (-g) M⁻¹ j' * 𝒮.valuationEq_9 c t ϑ (Pi.single (.inr j') 1) (I j) = -g j := by
    exact congrFun hy j
  rw [valuationEqEq_13, h2, hg]
  exact add_neg_cancel _
/-- 证明 y = y'。 -/ theorem matrixValEqEq [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) {I : Fin s → σ ⊕ Fin r} (hI : 𝒮.adjugateEqPerm c t ϑ I ≠ 0) {u : γ → S} {y y' : Fin s → S}
    (h : ∀ j, 𝒮.valuationEq_9 c t ϑ (Sum.elim u y) (I j) = 𝒮.valuationEq_9 c t ϑ (Sum.elim u y') (I j)) : y = y' := by
  set M : Matrix (Fin s) (Fin s) S := Matrix.of fun j i => 𝒮.valuationEq_9 c t ϑ (Pi.single (.inr j) 1) (I i) with hM
  have hdetAux : M.det ≠ 0 := by rw [hM, ← evalEq_15]; exact hI
  have hdiff : Matrix.vecMul (y - y') M = 0 := by
    funext i
    have h1 := h i
    rw [valuationEqEq_13, valuationEqEq_13] at h1
    simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, hM,
      Matrix.of_apply]
    linear_combination h1
  have h2 := congrArg (fun x => Matrix.vecMul x M⁻¹) hdiff
  simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetAux), Matrix.vecMul_one,
    Matrix.zero_vecMul] at h2
  exact sub_eq_zero.1 h2
/-- 证明条件 AevalCoordCond。 -/ theorem elimSumApply [Fintype γ] [DecidableEq γ] [Fintype σ] [DecidableEq σ] {S κ : Type} [Field S] [Fintype κ]
    (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (a : κ → S) (u : κ → γ → S) (h : ∀ τ, 𝒮.AevalCoordCond ρ c t ϑ (u τ)) :
    𝒮.AevalCoordCond ρ c t ϑ (∑ τ, a τ • u τ) := by
  intro i
  have e : Sum.elim (∑ τ, a τ • u τ) (0 : Fin s → S) = ∑ τ, a τ • Sum.elim (u τ) 0 := by
    funext k
    cases k <;> simp [Finset.sum_apply]
  simp only [e, valuationEqEq_14, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun τ _ => ?_
  have h' := h τ i
  calc ∑ l, aeval (𝒮.coordVar c t ϑ) (pderiv l (ρ i)) * (𝒮.coordVar c t ϑ l * (a τ * 𝒮.valuationEq_9 c t ϑ (Sum.elim (u τ) 0) l))
      = a τ * ∑ l, aeval (𝒮.coordVar c t ϑ) (pderiv l (ρ i)) * (𝒮.coordVar c t ϑ l *
          𝒮.valuationEq_9 c t ϑ (Sum.elim (u τ) 0) l) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [h', mul_zero]
/-- 证明条件 𝒮.AevalCoordCond ρ c t ϑ u。 -/ theorem injectiveMapZero [Fintype γ] [Fintype σ] [DecidableEq σ] {S S' : Type} [Field S] [Field S']
    (φ : S →+* S') (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)
    (t : Fin s → S) (ϑ : S) (u : γ → S) (h : 𝒮.AevalCoordCond ρ (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ u)) :
    𝒮.AevalCoordCond ρ c t ϑ u := by
  intro i
  apply φ.injective
  rw [map_zero, ← h i, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : 𝒮.coordVar (φ ∘ c) (φ ∘ t) (φ ϑ) = φ ∘ 𝒮.coordVar c t ϑ := funext fun l => (coordEq_17 φ 𝒮 c t ϑ l).symm
  have hz : Sum.elim (φ ∘ u) (0 : Fin s → S') = φ ∘ Sum.elim u 0 := by
    funext k
    cases k <;> simp
  rw [hc, hz, ← valuationEqEq_23, map_mul, map_mul, mvP7]
  rfl
section NormEmbeddingLeHousePowerBasisTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
omit [NumberField F] in
/-- 给出 φ (m : F) 的等价表达式。 -/ theorem sumEq_542 (φ : F →+* ℂ) {x : E} {m : ℤ} (hm : (m : ℚ) = Algebra.trace ℚ E x) :
    φ (m : F) = ∑ τ : E →ₐ[ℚ] ℂ, τ x := by
  rw [map_intCast, ← trace_eq_sum_embeddings ℂ (K := ℚ) (L := E) (x := x), ← hm, map_intCast]
/-- 证明所列各项赋值条件。 -/ theorem valuationEqEqEval [Fintype γ] [DecidableEq γ] [Fintype σ] [DecidableEq σ]
    (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) {n : ℕ}
    {z : Fin (card σ) → γ → E}
    {q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) E}
    {t₀ : Fin s → E} {germAux_16 : E} (hW : 𝒮.TotalDegreeRegularCond ρ (algebraMap ℚ E ∘ c) n z q t₀ germAux_16) (i : Fin (card σ)) (a : E)
    {z' : γ → ℤ} (hz' : ∀ k, (z' k : ℚ) = Algebra.trace ℚ E (a * z i k)) {t : Fin s → F} {ϑ : F}
    (hreg : 𝒮.Regular (algebraMap ℚ F ∘ c) t ϑ) (φ : F →+* ℂ) :
    𝒮.AevalCoordCond ρ (algebraMap ℚ F ∘ c) t ϑ (fun k => (z' k : F)) ∧ ∀ (I : Fin s → σ ⊕ Fin r) (v : Fin s → F),
      𝒮.adjugateEqPerm (algebraMap ℚ F ∘ c) t ϑ I ≠ 0 →
      (∀ j, 𝒮.valuationEq_9 (algebraMap ℚ F ∘ c) t ϑ (Sum.elim (fun k => (z' k : F)) v) (I j) = 0) → ∀ l,
      ∃ u : (E →ₐ[ℚ] ℂ) → ℂ, φ (𝒮.valuationEq_9 (algebraMap ℚ F ∘ c) t ϑ (Sum.elim (fun k => (z' k : F)) v) l) =
        ∑ τ, τ a * u τ ∧ ∀ τ : E →ₐ[ℚ] ℂ, u τ ^ n + ∑ k, eval₂ (τ : E →+* ℂ) (fun I' => φ
          (𝒮.adjugateEqPerm (algebraMap ℚ F ∘ c) t ϑ I' / 𝒮.adjugateEqPerm (algebraMap ℚ F ∘ c) t ϑ I)) (q i I l k) *
            u τ ^ (k : ℕ) = 0 := by
  set cF := algebraMap ℚ F ∘ c with hcF
  have hHelim := kaehlerDifferentialMembership_2 φ 𝒮 cF t ϑ hreg
  have key : ∀ τ : E →+* ℂ, 𝒮.AevalCoordCond ρ (φ ∘ cF) (φ ∘ t) (φ ϑ) (τ ∘ z i) ∧
      ∀ (I : Fin s → σ ⊕ Fin r) (y : Fin s → ℂ), 𝒮.adjugateEqPerm (φ ∘ cF) (φ ∘ t) (φ ϑ) I ≠ 0 →
      (∀ j, 𝒮.valuationEq_9 (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim (τ ∘ z i) y) (I j) = 0) → ∀ l,
      𝒮.valuationEq_9 (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim (τ ∘ z i) y) l ^ n + ∑ k, eval₂ τ
        (fun I' => 𝒮.adjugateEqPerm (φ ∘ cF) (φ ∘ t) (φ ϑ) I' / 𝒮.adjugateEqPerm (φ ∘ cF) (φ ∘ t) (φ ϑ) I) (q i I l k) *
        𝒮.valuationEq_9 (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim (τ ∘ z i) y) l ^ (k : ℕ) = 0 := by
    intro τ
    let _ : Algebra E ℂ := τ.toAlgebra
    have hc : ⇑τ ∘ (algebraMap ℚ E ∘ c) = φ ∘ cF := by
      funext k
      simp only [Function.comp_apply, hcF, eq_ratCast, map_ratCast]
    have hc' : algebraMap E ℂ ∘ (algebraMap ℚ E ∘ c) = φ ∘ cF := hc
    have h := hW.2.2.2 ℂ (φ ∘ t) (φ ϑ) (by rw [hc']; exact hHelim) i
    simp only [aeval_def, RingHom.algebraMap_toAlgebra, hc] at h
    exact h
  have hSumEq_37 : φ ∘ (fun k => (z' k : F)) = ∑ τ : E →ₐ[ℚ] ℂ, τ a • ((τ : E →+* ℂ) ∘ z i) := by
    funext k
    rw [Function.comp_apply, sumEq_542 φ (hz' k), Finset.sum_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, map_mul]
    rfl
  refine ⟨injectiveMapZero φ 𝒮 ρ cF t ϑ _ ?_, fun I v hminAux hvAux l => ?_⟩
  · rw [hSumEq_37]
    exact elimSumApply 𝒮 ρ (φ ∘ cF) (φ ∘ t) (φ ϑ) (fun τ : E →ₐ[ℚ] ℂ => τ a) _ fun τ => (key τ).1
  have hSubmatrixEqDistinct : 𝒮.adjugateEqPerm (φ ∘ cF) (φ ∘ t) (φ ϑ) I ≠ 0 := by rw [submatrixEq_13]; exact (map_ne_zero φ).2 hminAux
  choose y hy using fun τ : E →ₐ[ℚ] ℂ => evalE30 𝒮 (φ ∘ cF) (φ ∘ t) (φ ϑ) hSubmatrixEqDistinct ((τ : E →+* ℂ) ∘ z i)
  have helim : Sum.elim (φ ∘ fun k => (z' k : F)) (∑ τ, τ a • y τ) =
      ∑ τ : E →ₐ[ℚ] ℂ, τ a • Sum.elim ((τ : E →+* ℂ) ∘ z i) (y τ) := by
    rw [hSumEq_37]
    funext k
    cases k <;> simp [Finset.sum_apply]
  have hCombE : ∀ l', 𝒮.valuationEq_9 (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim (φ ∘ fun k => (z' k : F)) (∑ τ, τ a • y τ)) l' =
      ∑ τ : E →ₐ[ℚ] ℂ, τ a * 𝒮.valuationEq_9 (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim ((τ : E →+* ℂ) ∘ z i) (y τ)) l' := by
    intro l'
    rw [helim, valuationEqEq_14]
  have hmapAux : φ ∘ Sum.elim (fun k => (z' k : F)) v = Sum.elim (φ ∘ fun k => (z' k : F)) (φ ∘ v) := by
    funext k
    cases k <;> rfl
  have incA : φ ∘ v = ∑ τ, τ a • y τ := by
    refine matrixValEqEq 𝒮 (φ ∘ cF) (φ ∘ t) (φ ϑ) hSubmatrixEqDistinct (u := φ ∘ fun k => (z' k : F)) fun j => ?_
    rw [hCombE, Finset.sum_eq_zero fun τ _ => by rw [hy τ j, mul_zero], ← hmapAux, ← valuationEqEq_23, hvAux j, map_zero]
  refine ⟨fun τ => 𝒮.valuationEq_9 (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim ((τ : E →+* ℂ) ∘ z i) (y τ)) l, ?_, fun τ => ?_⟩
  · rw [valuationEqEq_23, hmapAux, incA, hCombE]
  · have h := (key τ).2 I (y τ) hSubmatrixEqDistinct (hy τ) l
    simp only [submatrixEq_13] at h
    simpa only [map_div₀] using h
end NormEmbeddingLeHousePowerBasisTheory
/-- 证明整性。 -/ theorem isIntegralAux_4 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ} (x : A) (e : Fin n → A)
    (he : ∀ k, IsIntegral R (e k)) (h : x ^ n + ∑ k, e k * x ^ (k : ℕ) = 0) : IsIntegral R x := by
  let B := integralClosure R A
  let f : Fin n → B := fun k => ⟨e k, he k⟩
  have hm : (Polynomial.X ^ n + ∑ k, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).Monic :=
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt f)
  refine isIntegral_trans (R := R) (A := B) x ⟨_, hm, ?_⟩
  simpa [Polynomial.eval₂_finsetSum, f] using h
/-- 证明整性。 -/ theorem isIntegralAux_178 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ} {m x : A}
    (e : Fin n → A) (hm : IsIntegral R m) (he : ∀ k, IsIntegral R (m * e k))
    (h : x ^ n + ∑ k, e k * x ^ (k : ℕ) = 0) : IsIntegral R (m * x) := by
  refine isIntegralAux_4 (m * x) (fun k => m ^ (n - 1 - k) * (m * e k)) (fun k => (hm.pow _).mul (he k)) ?_
  have e' : (m * x) ^ n + ∑ k : Fin n, m ^ (n - 1 - k) * (m * e k) * (m * x) ^ (k : ℕ) =
      m ^ n * (x ^ n + ∑ k : Fin n, e k * x ^ (k : ℕ)) := by
    rw [mul_add, Finset.mul_sum, mul_pow]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := k.2
    rw [show m ^ n = m ^ (n - 1 - k) * m * m ^ (k : ℕ) by rw [← pow_succ, ← pow_add]; congr 1; omega]
    ring
  rw [e', h, mul_zero]
section NormEmbeddingLeHousePowerBasisTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
/-- 证明 w (m : F) ≤ 1。 -/ theorem algebraMapLeOne_3 (w : FinitePlace F) (m : ℤ) : w (m : F) ≤ 1 := by
  refine Int.induction_on m (by simp) (fun k ih => ?_) (fun k ih => ?_)
  · push_cast at ih ⊢
    exact (FinitePlace.add_le w _ _).trans (max_le ih (by simp))
  · push_cast at ih ⊢
    rw [sub_eq_add_neg]
    exact (FinitePlace.add_le w _ _).trans (max_le ih (by simp))
/-- 用结构映射定义 subalgebraAux_58。 -/ def subalgebraAux_58 (w : FinitePlace F) : Subalgebra ℤ F :=
  { carrier := {x | w x ≤ 1}
    mul_mem' {a b} ha hb := by
      change w a ≤ 1 at ha
      change w b ≤ 1 at hb
      change w (a * b) ≤ 1
      rw [map_mul]
      calc w a * w b ≤ 1 * 1 := mul_le_mul ha hb (apply_nonneg w b) zero_le_one
        _ = 1 := one_mul 1
    one_mem' := by simp
  , add_mem' {a b} ha hb := (FinitePlace.add_le w a b).trans (max_le ha hb)
    zero_mem' := by simp
    algebraMap_mem' m := by simpa using algebraMapLeOne_3 w m }
/-- 证明 w x ≤ 1。 -/ theorem oneBound_12 (w : FinitePlace F) {x : F} (hx : IsIntegral (subalgebraAux_58 w) x) : w x ≤ 1 := by
  obtain ⟨p, hp, hpx⟩ := hx
  by_contra h
  push Not at h
  rw [hp.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at hpx
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at hpx
  set n := p.natDegree
  have hsum : w (∑ i ∈ Finset.range n, algebraMap (subalgebraAux_58 w) F (p.coeff i) * x ^ i) ≤ w x ^ (n - 1) := by
    refine Finset.sum_induction _ (fun y => w y ≤ w x ^ (n - 1))
      (fun a b ha hb => (FinitePlace.add_le w a b).trans (max_le ha hb))
      (by rw [map_zero]; exact pow_nonneg (apply_nonneg w x) _) fun i hi => ?_
    rw [map_mul, map_pow]
    have hc : w (algebraMap (subalgebraAux_58 w) F (p.coeff i)) ≤ 1 := (p.coeff i).2
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.1 hi; omega
    calc w (algebraMap (subalgebraAux_58 w) F (p.coeff i)) * w x ^ i ≤ 1 * w x ^ (n - 1) :=
          mul_le_mul hc (pow_le_pow_right₀ h.le hi') (pow_nonneg (apply_nonneg w x) _) zero_le_one
      _ = w x ^ (n - 1) := one_mul _
  have hn : n ≠ 0 := by
    intro h0
    rw [h0] at hpx
    simp at hpx
  have e := eq_neg_of_add_eq_zero_left hpx
  have h1 : w x ^ n ≤ w x ^ (n - 1) := by rw [← map_pow, e, map_neg_eq_map]; exact hsum
  have h2 : w x ^ (n - 1) < w x ^ n := pow_lt_pow_right₀ h (by omega)
  linarith
/-- 证明 w X ≤ 1。 -/ theorem oneBound_9 (w : FinitePlace F) (φ : F →+* ℂ) {ι : Type} [Fintype ι] (g : ι → F)
    (hg : ∀ j, w (g j) ≤ 1) {n D : ℕ} (P : Fin n → MvPolynomial ι E)
    (hP : ∀ k α, IsIntegral ℤ ((D : E) * (P k).coeff α)) {ω : E} (hω : IsIntegral ℤ ω) (X : F)
    (u : (E →ₐ[ℚ] ℂ) → ℂ) (hX : φ X = ∑ τ, τ (ω * D) * u τ)
    (hu : ∀ τ : E →ₐ[ℚ] ℂ, u τ ^ n + ∑ k, eval₂ (τ : E →+* ℂ) (φ ∘ g) (P k) * u τ ^ (k : ℕ) = 0) : w X ≤ 1 := by
  classical
  let _ : Algebra F ℂ := φ.toAlgebra
  have hZImpl : ∀ {x : ℂ}, IsIntegral ℤ x → IsIntegral (subalgebraAux_58 w) x := fun hx => hx.tower_top
  have hValBound_2 : ∀ j, IsIntegral (subalgebraAux_58 w) (φ (g j)) := fun j => by
    have := isIntegral_algebraMap (R := subalgebraAux_58 w) (A := ℂ) (x := ⟨g j, hg j⟩)
    exact this
  have hcoefA : ∀ (τ : E →ₐ[ℚ] ℂ) k, IsIntegral (subalgebraAux_58 w) ((D : ℂ) * eval₂ (τ : E →+* ℂ) (φ ∘ g) (P k)) := by
    intro τ k
    rw [eval₂_eq', Finset.mul_sum]
    refine IsIntegral.sum _ fun α _ => ?_
    rw [← mul_assoc, ← map_natCast (τ : E →+* ℂ) D, ← map_mul]
    exact (hZImpl ((hP k α).map (τ : E →+* ℂ).toIntAlgHom)).mul (IsIntegral.prod _ fun j _ => (hValBound_2 j).pow _)
  have hDi : IsIntegral (subalgebraAux_58 w) (D : ℂ) := by
    have : IsIntegral ℤ (algebraMap ℤ ℂ (D : ℤ)) := isIntegral_algebraMap
    exact hZImpl (by simpa using this)
  have hIsIntegralEqBy_5 : IsIntegral (subalgebraAux_58 w) (φ X) := by
    rw [hX]
    refine IsIntegral.sum _ fun τ _ => ?_
    rw [map_mul, map_natCast, mul_assoc]
    exact (hZImpl (hω.map (τ : E →+* ℂ).toIntAlgHom)).mul (isIntegralAux_178 _ hDi (hcoefA τ) (hu τ))
  exact oneBound_12 w
    ((isIntegral_algHom_iff (IsScalarTower.toAlgHom (subalgebraAux_58 w) F ℂ) φ.injective).1 hIsIntegralEqBy_5)
end NormEmbeddingLeHousePowerBasisTheory
section NormEmbeddingLeHousePowerBasisTheory
variable {E : Type} [Field E] [NumberField E]
omit [NumberField E] in
/-- 估计 ‖eval₂ τ g P‖ 的上界。 -/ theorem evalLeNatDegree {ι : Type} [Fintype ι] {n : ℕ} (τ : E →+* ℂ) (P : MvPolynomial ι E)
    (hP : P.totalDegree ≤ n) {R : ℝ} (hR0Aux : 0 ≤ R) (hR : ∀ α, ‖τ (P.coeff α)‖ ≤ R) (g : ι → ℂ)
    (hg : ∀ j, ‖g j‖ ≤ 1) : ‖eval₂ τ g P‖ ≤ (n + 1) ^ card ι * R := by
  rw [eval₂_eq']
  calc ‖∑ α ∈ P.support, τ (P.coeff α) * ∏ j, g j ^ α j‖ ≤ ∑ _α ∈ P.support, R := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        rw [norm_mul, norm_prod]
        calc ‖τ (P.coeff α)‖ * ∏ j, ‖g j ^ α j‖ ≤ R * 1 :=
              mul_le_mul (hR α) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
                rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hg j))
                (Finset.prod_nonneg fun _ _ => norm_nonneg _) hR0Aux
          _ = R := mul_one R
    _ = P.support.card * R := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n + 1) ^ card ι * R :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast NumFieldIsIntegralCond.supportLeTotalDegree P hP) hR0Aux
omit [NumberField E] in
/-- 证明 ‖x‖ ≤ 1 + N * Real.exp b。 -/ theorem normLeB {ι : Type} [Fintype ι] {n N D : ℕ} {b : ℝ} (τ : E →+* ℂ) (P : Fin n → MvPolynomial ι E)
    (hP : ∀ k, (P k).totalDegree ≤ n) (hPc : ∀ k α, ‖τ ((D : E) * (P k).coeff α)‖ ≤ Real.exp b) (hD : 0 < D)
    (hN : n * (n + 1) ^ card ι ≤ N) (g : ι → ℂ) (hg : ∀ j, ‖g j‖ ≤ 1) (x : ℂ)
    (hx : x ^ n + ∑ k, eval₂ τ g (P k) * x ^ (k : ℕ) = 0) : ‖x‖ ≤ 1 + N * Real.exp b := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hc : ∀ k α, ‖τ ((P k).coeff α)‖ ≤ Real.exp b := by
    intro k α
    have h1 := hPc k α
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h1
    nlinarith [norm_nonneg (τ ((P k).coeff α))]
  refine (NumFieldIsIntegralCond.normLeSum_4 x _ hx).trans ?_
  have hb0Aux : 0 ≤ Real.exp b := (Real.exp_pos b).le
  have hs : ∑ k, ‖eval₂ τ g (P k)‖ ≤ n * (n + 1) ^ card ι * Real.exp b := by
    calc ∑ k, ‖eval₂ τ g (P k)‖ ≤ ∑ _k : Fin n, ((n + 1 : ℝ) ^ card ι * Real.exp b) :=
          Finset.sum_le_sum fun k _ => evalLeNatDegree τ (P k) (hP k) hb0Aux (hc k) g hg
      _ = n * (n + 1) ^ card ι * Real.exp b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hN' : (n : ℝ) * (n + 1) ^ card ι ≤ N := by exact_mod_cast hN
  nlinarith
/-- 以 Real.exp ((3 * N + 3) * b) 作为左端的上界。 -/ theorem sumLeExp_5 {N D : ℕ} {b : ℝ} (hb : 1 ≤ b) (hd : finrank ℚ E ≤ N) (hD : 0 < D) (hDb : Real.log D ≤ b)
    {ω : E} (hω : ∀ τ : E →+* ℂ, ‖τ ω‖ ≤ Real.exp (N * b)) (u : (E →ₐ[ℚ] ℂ) → ℂ)
    (hu : ∀ τ, ‖u τ‖ ≤ 1 + N * Real.exp b) :
    ‖∑ τ : E →ₐ[ℚ] ℂ, τ (ω * D) * u τ‖ ≤ Real.exp ((3 * N + 3) * b) := by
  have hD' : (D : ℝ) ≤ Real.exp b := by
    rw [← Real.exp_log (by exact_mod_cast hD : (0 : ℝ) < D)]
    exact Real.exp_le_exp.2 hDb
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hMulEqEqSqrt : (N : ℝ) + 1 ≤ Real.exp (N * b) := by
    have h1 := Real.add_one_le_exp (N * b)
    nlinarith
  have hA0Aux : 0 ≤ Real.exp (N * b) := (Real.exp_pos _).le
  have hB0 : 0 ≤ Real.exp b := (Real.exp_pos _).le
  have hB1 : 1 ≤ Real.exp b := Real.one_le_exp (by linarith)
  have htermA : ∀ τ : E →ₐ[ℚ] ℂ, ‖τ (ω * D) * u τ‖ ≤
      Real.exp (N * b) * Real.exp b * (Real.exp (N * b) * Real.exp b) := by
    intro τ
    rw [norm_mul, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    have h1 : ‖u τ‖ ≤ Real.exp (N * b) * Real.exp b :=
      calc ‖u τ‖ ≤ 1 + N * Real.exp b := hu τ
        _ ≤ (N + 1) * Real.exp b := by nlinarith
        _ ≤ Real.exp (N * b) * Real.exp b := mul_le_mul_of_nonneg_right hMulEqEqSqrt hB0
    exact mul_le_mul (mul_le_mul (hω (τ : E →+* ℂ)) hD' (Nat.cast_nonneg _) hA0Aux) h1 (norm_nonneg _)
      (mul_nonneg hA0Aux hB0)
  have hDLeN : (finrank ℚ E : ℝ) ≤ Real.exp (N * b) := by
    have : (finrank ℚ E : ℝ) ≤ N := by exact_mod_cast hd
    linarith
  calc ‖∑ τ : E →ₐ[ℚ] ℂ, τ (ω * D) * u τ‖
      ≤ ∑ sumLeSum : E →ₐ[ℚ] ℂ, Real.exp (N * b) * Real.exp b * (Real.exp (N * b) * Real.exp b) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => htermA τ)
    _ = finrank ℚ E * (Real.exp (N * b) * Real.exp b * (Real.exp (N * b) * Real.exp b)) := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ E ℂ, nsmul_eq_mul]
    _ ≤ Real.exp (N * b) * (Real.exp (N * b) * Real.exp b * (Real.exp (N * b) * Real.exp b)) :=
        mul_le_mul_of_nonneg_right hDLeN (by positivity)
    _ = Real.exp (N * b + (N * b + b + (N * b + b))) := by simp only [Real.exp_add]
    _ ≤ Real.exp ((3 * N + 3) * b) := Real.exp_le_exp.2 (by nlinarith)
end NormEmbeddingLeHousePowerBasisTheory
end Arithmetic.V.SharpForm.NumFieldCardCond_30
namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Arithmetic.V.SubIffFam NumFieldCardCond_30
open Fintype (card)
/-- 证明条件 NumFieldCardCond_30。 -/ theorem phaseAux_7 : NumFieldCardCond_30 := by
  intro F γ σ E _ _ _ _ _ _ _ s r n N D 𝒮 ρ c z q t₀ germAux_16 b ω i z' t ϑ hW hd hN hb hD hDb hq hω hz' hreg
  classical
  have complexAux_12 : ∀ k, (z' k : ℚ) = Algebra.trace ℚ E (ω * D * z i k) := fun k => by rw [hz' k, mul_assoc]
  have hdec := fun φ : F →+* ℂ => valuationEqEqEval 𝒮 ρ c hW i (ω * D) complexAux_12 hreg φ
  obtain ⟨φ₀⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have hcard : n * (n + 1) ^ card (Fin s → σ ⊕ Fin r) ≤ N := by
    rw [show card (Fin s → σ ⊕ Fin r) = (card σ + r) ^ s by simp [Fintype.card_sum]]
    calc n * (n + 1) ^ ((card σ + r) ^ s) ≤ (n + 1) * (n + 1) ^ ((card σ + r) ^ s) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (n + 1) ^ ((card σ + r) ^ s + 1) := by ring
      _ ≤ N := hN
  refine ⟨(hdec φ₀).1, fun I v hminAux hvAux l => ⟨fun w hw => ?_, fun w hw => ?_⟩⟩
  · obtain ⟨u, hu, hIsAlgEqBy_5⟩ := (hdec φ₀).2 I v hminAux hvAux l
    have hg : ∀ I', w (𝒮.adjugateEqPerm (algebraMap ℚ F ∘ c) t ϑ I' / 𝒮.adjugateEqPerm (algebraMap ℚ F ∘ c) t ϑ I) ≤ 1 :=
      fun I' => by rw [map_div₀]; exact div_le_one_of_le₀ (hw I') (apply_nonneg w _)
    exact oneBound_9 w φ₀ _ hg (q i I l) (fun k α => (hq I l k α).1) hω.1 _ u hu hIsAlgEqBy_5
  · obtain ⟨u, hu, hIsAlgEqBy_5⟩ := (hdec w.embedding).2 I v hminAux hvAux l
    have hg : ∀ I', ‖w.embedding (𝒮.adjugateEqPerm (algebraMap ℚ F ∘ c) t ϑ I' /
        𝒮.adjugateEqPerm (algebraMap ℚ F ∘ c) t ϑ I)‖ ≤ 1 := fun I' => by
      rw [InfinitePlace.norm_embedding_eq, map_div₀]; exact div_le_one_of_le₀ (hw I') (apply_nonneg w _)
    rw [← InfinitePlace.norm_embedding_eq, hu]
    exact sumLeExp_5 hb hd hD hDb hω.2 u fun τ => normLeB (τ : E →+* ℂ) (q i I l) (fun k => hW.1 i I l k)
      (fun k α => (hq I l k α).2 τ) hD hcard _ hg _ (hIsAlgEqBy_5 τ)
end Arithmetic.V.SharpForm
end
end

/- P.M72028 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond
open AbcStatement (ht)
open Fintype (card)
namespace VariantsHeightTransferCond_2
/-- 给出 φ (evalDerivation c x Θ f) 的等价表达式。 -/ theorem elimEq {R R' γ ι : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (c : γ → R) (x : ι → R) (Θ : R)
    (f : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : φ (evalDerivation c x Θ f) = evalDerivation (φ ∘ c) (φ ∘ x) (φ Θ) f := by
  unfold evalDerivation
  rw [Polynomial.hom_eval₂]
  congr 1
  refine MvPolynomial.ringHom_ext (fun m => by simp [derivationAux_2]) fun i => ?_
  cases i <;> simp [derivationAux_2]
section Point
variable {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F)
/-- 证明 y⁻¹ ∈ z.A 等条件。 -/ theorem algebraMapMulInvCancelMem_3 (hz : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) {y : K} (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    y⁻¹ ∈ z.A ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have hi := hz y hy h
  have hy0 : y ≠ 0 := fun h0 => h (by rw [h0]; exact valEqZero2 z)
  have e := algMap2 z hy hi
  rw [mul_inv_cancel₀ hy0, valEqOne] at e
  exact ⟨hi, (inv_eq_of_mul_eq_one_right e.symm).symm⟩
/-- 证明 x / y ∈ z.A 等条件。 -/ theorem mvPolyEq_17 (hz : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    x / y ∈ z.A ∧ z.val (x / y) = z.val x / z.val y := by
  obtain ⟨hi, hvAux⟩ := algebraMapMulInvCancelMem_3 z hz hy h
  rw [div_eq_mul_inv, div_eq_mul_inv, algMap2 z hx hi, hvAux]
  exact ⟨z.A.mul_mem hx hi, rfl⟩
/-- 证明 algebraMap ℚ K q ∈ z.A 等条件。 -/ theorem algebraMapEq_79 [CharZero K] [CharZero F] (hz : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) (q : ℚ) :
    algebraMap ℚ K q ∈ z.A ∧ z.val (algebraMap ℚ K q) = algebraMap ℚ F q := by
  have hd : ((q.den : ℕ) : K) ∈ z.A := natCast_mem z.A _
  have hRangeNotMem : z.val ((q.den : ℕ) : K) ≠ 0 := by rw [padicValNatEq]; exact Nat.cast_ne_zero.2 q.den_nz
  have hn : ((q.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have e : algebraMap ℚ K q = (q.num : K) / (q.den : K) := by rw [← Rat.cast_def]; exact eq_ratCast _ q
  obtain ⟨h1, h2⟩ := mvPolyEq_17 z hz hn hd hRangeNotMem
  rw [e, h2, padicValIntEq, padicValNatEq, eq_ratCast (algebraMap ℚ F) q, Rat.cast_def]
  exact ⟨h1, rfl⟩
end Point
/-- 证明 evalDerivation c x Θ f ∈ z.A 等条件。 -/ theorem elimEqSubtypeMem {K F γ ι : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F) (c : γ → K) (x : ι → K) (Θ : K)
    (hc : ∀ k, c k ∈ z.A) (hx : ∀ i, x i ∈ z.A) (hΘ : Θ ∈ z.A) (f : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalDerivation c x Θ f ∈ z.A ∧ z.val (evalDerivation c x Θ f) = evalDerivation (z.val ∘ c) (z.val ∘ x) (z.val Θ) f := by
  have e : ((evalDerivation (fun k => (⟨c k, hc k⟩ : z.A)) (fun i => ⟨x i, hx i⟩) ⟨Θ, hΘ⟩ f : z.A) : K) =
      evalDerivation c x Θ f := elimEq z.A.subtype _ _ _ f
  refine ⟨by rw [← e]; exact Subtype.coe_prop _, ?_⟩
  rw [← e, eval13, elimEq]
  congr 1
  · funext k; exact (eval13 z ⟨c k, hc k⟩).symm
  · funext i; exact (eval13 z ⟨x i, hx i⟩).symm
  · exact (eval13 z ⟨Θ, hΘ⟩).symm
/-- 由 elim 构造 elimInr_69。 -/ def elimInr_69 {γ : Type} {s : ℕ} : Option (γ ⊕ Fin s) → γ ⊕ Option (Fin s) :=
  fun o => o.elim (.inr none) (Sum.map id some)
/-- 给出 evalDerivation c t Θ f 的等价表达式。 -/ theorem evalDerivationEqDerivation_5 {γ S : Type} {s : ℕ} [CommRing S] (c : γ → S) (t : Fin s → S) (Θ : S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : evalDerivation c t Θ f =
      derivationAux_2 c (fun o : Option (Fin s) => o.elim Θ t) (rename elimInr_69 ((optionEquivLeft ℤ (γ ⊕ Fin s)).symm f)) := by
  have hvAux : Sum.elim c (fun o : Option (Fin s) => o.elim Θ t) ∘ elimInr_69 = fun o => o.elim Θ (Sum.elim c t) := by
    funext o
    rcases o with _ | k | i <;> rfl
  rw [Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.derivationEqAeval_3, aeval_rename, hvAux,
    Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.aevalEqEvalDerivation]
/-- 证明 size (L + 3) = size L ^ 8。 -/ theorem sizeEq_15 (L : ℕ) : size (L + 3) = size L ^ 8 := by
  unfold size
  rw [pow_add, pow_mul]
  norm_num
/-- 证明 m ≤ size (L + 3)。 -/ theorem mLeSize {L m : ℕ} (h : m ≤ 64 * size L ^ 2) : m ≤ size (L + 3) := by
  rw [sizeEq_15]
  have h6Aux : 64 ≤ size L ^ 6 := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ size L ^ 6 := Nat.pow_le_pow_left (sizeBound_4P2377 L) 6
  calc m ≤ 64 * size L ^ 2 := h
    _ ≤ size L ^ 6 * size L ^ 2 := Nat.mul_le_mul_right _ h6Aux
    _ = size L ^ 8 := by ring
/-- 证明条件 𝒢.MidMask a X L' k'。 -/ theorem sizeBoundPowLePowRight {F : Type} [Field F] (𝒢 : Germ F) {a X L L' k k' : ℕ} (h : 𝒢.MidMask a X L k) (ha : a ≤ L')
    (hL : L' + dimA a k' ≤ L + dimA a k) : 𝒢.MidMask a X L' k' :=
  ⟨h.1, ha, h.2.2.1, fun H hH hs => h.2.2.2 H hH (sizeAux_2 (by have := h.2.2.1; omega) le_rfl (sizeBound_2 hL) hs)⟩
/-- 证明左端非零。 -/ theorem evalDerivationNeZero_2 {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) (injectiveAlgebraMap_25 : CharZeroGermCond) (hRP : CharZeroGermCond_10)
    {γ : Type} [Fintype γ] {a X L s N : ℕ} (j : Fin s ≃ Fin 𝒢.s) (c : γ → ℚ) (ϑ : 𝒢.K) (hr : 𝒢.MidMask a X L 3)
    (hγ : card γ ≤ size (L + 3)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X) (hValuePos_4 : 𝒢.CoeffEvalH X L ϑ)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (hf : NatDegreeBddDegreeCond N f) (hN : 2 * N + 1 ≤ size (L + 3))
    (h0 : evalDerivation (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f ≠ 0) :
    𝒢.z.val (evalDerivation (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f) ≠ 0 := by
  have hX : 2 ≤ X := hr.2.2.1
  have hX1 : 1 ≤ X := by omega
  have hALeL : a ≤ L := hr.2.1
  have diffExp : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
  have hsj : s = 𝒢.s := by simpa using Fintype.card_congr j
  have hT := ((injectiveAlgebraMap_25 F 𝒢 a X L).2.1 hX).2
  have hP := hRP F γ (Option (Fin s)) 𝒢 a X (L + 3) c (fun o => o.elim ϑ (𝒢.T ∘ j))
    (rename elimInr_69 ((optionEquivLeft ℤ (γ ⊕ Fin s)).symm f)) hr.1 (by omega) hX
    (by rw [Fintype.card_option, Fintype.card_fin]; have := hr.1; omega) hγ
    (fun k => (hc k).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast sizeBound_2 (by omega)) diffExp))
    (fun o => by
      rcases o with _ | i
      · exact 𝒢.sizedAux_2 hX1 le_rfl (by omega) hValuePos_4
      · exact 𝒢.sizedAux_2 hX1 le_rfl (by omega) (hT (j i)))
    (boundedDegree hN (boundedDegreeRename
      (Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.boundedDegreeOptionEquivLeft_3 hf) _))
  rw [← evalDerivationEqDerivation_5] at hP
  have pNat_3 : 𝒢.MidMask a X (L + 3 + dimA a 2) 0 := by
    refine sizeBoundPowLePowRight 𝒢 hr (by omega) ?_
    have h3 : dimA a 3 = 1000 * (a + 1) * dimA a 2 := dimEq_5 a 2
    have h1 := dimPos a 2
    have h2 : dimA a 2 ≤ (a + 1) * dimA a 2 := Nat.le_mul_of_pos_left _ (by omega)
    rw [dimEqOne, h3, mul_assoc]
    generalize (a + 1) * dimA a 2 = Q at h2 ⊢
    omega
  exact ((injectiveAlgebraMap_25 F 𝒢 a X (L + 3 + dimA a 2)).2.2.2.2.1 _ pNat_3 hP).1 h0
/-- 给出 D 的计算公式。 -/ theorem coordEqValEq (hDS : Arithmetic.Variants.TowerComparisons.SubEqCases.DerivationPolyCond) {γ σ S : Type} [Fintype γ] [Fintype σ]
    [DecidableEq σ] [Field S] {s r : ℕ} (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S)
    (ϑ : S) (h : 𝒮.Regular c t ϑ) (l : σ ⊕ Fin r) :
    D (𝒮.coordVar c t ϑ l) / 𝒮.coordVar c t ϑ l = 𝒮.valuationEq_9 c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) l := by
  obtain ⟨hW, hW', hx⟩ := h
  have hB : evalDerivation c t ϑ 𝒮.B ≠ 0 := fun h0 => hx l (by simp [FldZeroZero.coordVar, h0])
  have hA : evalDerivation c t ϑ (𝒮.A l) ≠ 0 := fun h0 => hx l (by simp [FldZeroZero.coordVar, h0])
  have hxl := hx l
  have key : 𝒮.coordVar c t ϑ l * evalDerivation c t ϑ 𝒮.B = evalDerivation c t ϑ (𝒮.A l) := by
    simp [FldZeroZero.coordVar, div_mul_cancel₀ _ hB]
  have hD := congrArg D key
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hD
  simp only [FldZeroZero.valuationEq_9, ← hDS γ σ S s r 𝒮 D c t ϑ _ hW hW']
  field_simp
  rw [← hD, ← key]
  ring
/-- 给出 z.val (𝒮.valuationEq_9 c t ϑ w l) 的等价表达式。 -/ theorem valuationEqEq_114 {K F γ σ : Type} [Field K] [Field F] [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}
    (z : Arithmetic.V.PtA K F) (hz : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K)
    (ϑ : K) (hc : ∀ k, c k ∈ z.A) (ht : ∀ i, t i ∈ z.A) (hValuePos_4 : ϑ ∈ z.A) (hK : 𝒮.Regular c t ϑ)
    (hF : 𝒮.Regular (z.val ∘ c) (z.val ∘ t) (z.val ϑ)) (w : γ ⊕ Fin s → K) (hw : ∀ k, w k ∈ z.A) (l : σ ⊕ Fin r) :
    z.val (𝒮.valuationEq_9 c t ϑ w l) = 𝒮.valuationEq_9 (z.val ∘ c) (z.val ∘ t) (z.val ϑ) (z.val ∘ w) l := by
  have hvAux := elimEqSubtypeMem z c t ϑ hc ht hValuePos_4
  rw [Arithmetic.Variants.TowerComparisons.SubEqCases.MvPolyCharZeroCond_2.valuationEqEqSum_2 𝒮 hK,
    Arithmetic.Variants.TowerComparisons.SubEqCases.MvPolyCharZeroCond_2.valuationEqEqSum_2 𝒮 hF]
  have hN := algebraMapEqSum z Finset.univ
    (fun k => w k * evalDerivation c t ϑ (Arithmetic.Variants.TowerComparisons.SubEqCases.MvPolyCharZeroCond_2.polynomialMvPoly_4 𝒮 k l))
    fun k _ => z.A.mul_mem (hw k) (hvAux _).1
  have hm := z.A.mul_mem (hvAux (𝒮.A l)).1 (hvAux 𝒮.B).1
  have hMaxBound_2 : Arithmetic.Variants.TowerComparisons.SubEqCases.MvPolyCharZeroCond_2.valuationEqSubring 𝒮 c t ϑ l ∈ z.A ∧
      z.val (Arithmetic.Variants.TowerComparisons.SubEqCases.MvPolyCharZeroCond_2.valuationEqSubring 𝒮 c t ϑ l) =
        Arithmetic.Variants.TowerComparisons.SubEqCases.MvPolyCharZeroCond_2.valuationEqSubring 𝒮 (z.val ∘ c) (z.val ∘ t) (z.val ϑ) l := by
    unfold Arithmetic.Variants.TowerComparisons.SubEqCases.MvPolyCharZeroCond_2.valuationEqSubring
    refine ⟨z.A.mul_mem hm (hvAux _).1, ?_⟩
    rw [algMap2 z hm (hvAux _).1, algMap2 z (hvAux _).1 (hvAux _).1, (hvAux _).2, (hvAux _).2, (hvAux _).2]
  have hD0 : z.val (Arithmetic.Variants.TowerComparisons.SubEqCases.MvPolyCharZeroCond_2.valuationEqSubring 𝒮 c t ϑ l) ≠ 0 := by
    rw [hMaxBound_2.2]
    exact Arithmetic.Variants.TowerComparisons.SubEqCases.MvPolyCharZeroCond_2.conjNeZero 𝒮 hF l
  rw [(mvPolyEq_17 z hz hN.1 hMaxBound_2.1 hD0).2, hN.2, hMaxBound_2.2]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [algMap2 z (hw k) (hvAux _).1, (hvAux _).2]; rfl
section Values
variable {F γ σ : Type} [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) {a X L s r : ℕ}
  (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K)
/-- 证明所列各项结构映射条件。 -/ theorem evalDerivationEq_3 (hValuePos_4 : ϑ ∈ 𝒢.z.A) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalDerivation (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f ∈ 𝒢.z.A ∧
      𝒢.z.val (evalDerivation (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f) =
      evalDerivation (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) f := by
  have hq := fun q : ℚ => algebraMapEq_79 (K := 𝒢.K) 𝒢.z 𝒢.isLocal q
  have h := elimEqSubtypeMem 𝒢.z (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (fun k => (hq (c k)).1) (fun i => 𝒢.mem (j i)) hValuePos_4 f
  have hcvImpl : 𝒢.z.val ∘ (algebraMap ℚ 𝒢.K ∘ c) = algebraMap ℚ F ∘ c := funext fun k => (hq (c k)).2
  rwa [hcvImpl] at h
/-- 证明所列各项结构映射条件。 -/ theorem regularEq (injectiveAlgebraMap_25 : CharZeroGermCond) (hRP : CharZeroGermCond_10) (hr : 𝒢.MidMask a X L 3) (hu : 𝒢.NormalizedUnitProximity a X L ξ)
    (hS : 𝒮.CardAbs 0 (size L)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X) (hValuePos_4 : 𝒢.CoeffEvalH X L ϑ)
    (hgen : AlgIndependentAlgebraMap_2 𝒮 c (𝒢.T ∘ j) ϑ ξ) :
    𝒮.Regular (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) ∧
      𝒮.coordVar (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) = 𝒢.z.val ∘ ξ := by
  obtain ⟨-, -, hreg, hcoord⟩ := hgen
  have hvAux := evalDerivationEq_3 𝒢 j c ϑ hValuePos_4.1
  have hγ : card γ ≤ size (L + 3) := hS.1.trans (sizeBound_2 (by omega))
  have hg := sizeBound_4P2377 L
  have hIntermediateFieldEq_18 : ∀ l, 𝒮.coordVar (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) l = 𝒢.z.val (ξ l) := by
    intro l
    have hx := hreg.2.2 l
    have hB : evalDerivation (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ 𝒮.B ≠ 0 := fun h0 => hx (by simp [FldZeroZero.coordVar, h0])
    have hOneBound_30 := evalDerivationNeZero_2 𝒢 injectiveAlgebraMap_25 hRP j c ϑ hr hγ hc hValuePos_4 _ hS.2.2.1
      (mLeSize (by nlinarith)) hB
    rw [← hcoord]
    simp only [FldZeroZero.coordVar]
    rw [(mvPolyEq_17 𝒢.z 𝒢.isLocal (hvAux (𝒮.A l)).1 (hvAux 𝒮.B).1 hOneBound_30).2, (hvAux (𝒮.A l)).2, (hvAux 𝒮.B).2]
  refine ⟨⟨?_, ?_, fun l => ?_⟩, funext hIntermediateFieldEq_18⟩
  · rw [← (hvAux 𝒮.W).2, hreg.1, valEqZero2]
  · rw [← (hvAux _).2]
    exact evalDerivationNeZero_2 𝒢 injectiveAlgebraMap_25 hRP j c ϑ hr hγ hc hValuePos_4 _
      (Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.polynomialDerivative hS.2.1) (mLeSize (by nlinarith))
      hreg.2.1
  · rw [hIntermediateFieldEq_18]
    exact (hu.2 l).2
end Values
section LocLocalTensorTensorData
variable {F γ σ : Type} [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) {a X L s r : ℕ}
  (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K)
/-- 化简左端为 𝒢.D (j i) (ξ l) / ξ l。 -/ theorem valuationEqEq_136 (hDS : Arithmetic.Variants.TowerComparisons.SubEqCases.DerivationPolyCond) (hgen : AlgIndependentAlgebraMap_2 𝒮 c (𝒢.T ∘ j) ϑ ξ)
    (i : Fin s) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (Sum.elim 0 (Pi.single i 1)) l = 𝒢.D (j i) (ξ l) / ξ l := by
  obtain ⟨-, -, hreg, hcoord⟩ := hgen
  have h := coordEqValEq hDS 𝒮 ((𝒢.D (j i)).restrictScalars ℤ) _ _ _ hreg l
  have hw : Sum.elim (((𝒢.D (j i)).restrictScalars ℤ) ∘ (algebraMap ℚ 𝒢.K ∘ c))
      (((𝒢.D (j i)).restrictScalars ℤ) ∘ (𝒢.T ∘ j)) = (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) := by
    funext k
    rcases k with k | i'
    · exact (𝒢.D (j i)).map_algebraMap (c k)
    · change 𝒢.D (j i) (𝒢.T (j i')) = (Pi.single i 1 : Fin s → 𝒢.K) i'
      rw [𝒢.dual, Pi.single_apply]
      by_cases h' : i' = i
      · subst h'
        simp
      · have hNeA : j i ≠ j i' := fun e => h' (j.injective e).symm
        simp [h', hNeA]
  rw [hw, hcoord] at h
  exact h.symm
/-- 给出 valuationEq_9 的计算公式。 -/ theorem valuationEqEq_87 (hDS : Arithmetic.Variants.TowerComparisons.SubEqCases.DerivationPolyCond) (injectiveAlgebraMap_25 : CharZeroGermCond) (hRP : CharZeroGermCond_10)
    (hr : 𝒢.MidMask a X L 3) (hu : 𝒢.NormalizedUnitProximity a X L ξ) (hS : 𝒮.CardAbs 0 (size L)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X)
    (hValuePos_4 : 𝒢.CoeffEvalH X L ϑ) (hgen : AlgIndependentAlgebraMap_2 𝒮 c (𝒢.T ∘ j) ϑ ξ) (i : Fin s) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) (Sum.elim 0 (Pi.single i 1)) l =
      𝒢.mvPIffEval 𝒢.D ξ (j i) l / 𝒢.z.val (ξ l) := by
  have hX : 2 ≤ X := hr.2.2.1
  have hq := fun q : ℚ => algebraMapEq_79 (K := 𝒢.K) 𝒢.z 𝒢.isLocal q
  have hcvImpl : 𝒢.z.val ∘ (algebraMap ℚ 𝒢.K ∘ c) = algebraMap ℚ F ∘ c := funext fun k => (hq (c k)).2
  have hRegularEqEq := (regularEq 𝒢 j ξ 𝒮 c ϑ injectiveAlgebraMap_25 hRP hr hu hS hc hValuePos_4 hgen).1
  have hwA : ∀ k, (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) k ∈ 𝒢.z.A ∧
      𝒢.z.val ((Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) k) =
        (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → F) k := by
    intro k
    rcases k with k | i'
    · exact ⟨𝒢.z.A.zero_mem, valEqZero2 𝒢.z⟩
    · by_cases h : i' = i
      · subst h
        simp [valEqOne 𝒢.z]
      · simp [Pi.single_apply, h, valEqZero2 𝒢.z]
  have hwv : 𝒢.z.val ∘ (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) =
      (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → F) := funext fun k => (hwA k).2
  have transcendentalAlgebraMap_9 := (injectiveAlgebraMap_25 F 𝒢 a X L).2.1 hX
  have hD := (injectiveAlgebraMap_25 F 𝒢 a X L).2.2.2.2.2.1 (ξ l) (𝒢.D (j i)) (𝒢.sizeDim (by norm_num) hr) (hu.2 l).1
    fun i' => transcendentalAlgebraMap_9.1.2 (j i) i'
  rw [← hwv, ← hcvImpl, ← valuationEqEq_114 𝒢.z 𝒢.isLocal 𝒮 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (fun k => (hq (c k)).1)
    (fun i' => 𝒢.mem (j i')) hValuePos_4.1 hgen.2.2.1 (by rw [hcvImpl]; exact hRegularEqEq) (Sum.elim 0 (Pi.single i 1))
    (fun k => (hwA k).1) l, valuationEqEq_136 𝒢 j ξ 𝒮 c ϑ hDS hgen,
    (mvPolyEq_17 𝒢.z 𝒢.isLocal hD.1 (hu.2 l).1.1 (hu.2 l).2).2]
  rfl
end LocLocalTensorTensorData
open Arithmetic.Variants.TowerComparisons.SubEqCases.MvPolyCharZeroCond_2 in
/-- 证明条件 ValEqElimCond。 -/ theorem sizeGt_4 (hR : CharZeroGermCond) (hP : CharZeroGermCond_10) {F γ σ : Type} [Field F] [CharZero F]
    [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) (a X L s r : ℕ) (j : Fin s ≃ Fin 𝒢.s)
    (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K) :
    𝒢.MidMask a X L 3 → 𝒢.NormalizedUnitProximity a X L ξ → 𝒮.CardAbs 0 (size L) → (∀ k, ht (c k) ≤ size L * Real.log X) →
      𝒢.CoeffEvalH X L ϑ → AlgIndependentAlgebraMap_2 𝒮 c (𝒢.T ∘ j) ϑ ξ →
        ∀ z : Fin (card σ) → γ → ℤ, (∀ b k, ht (z b k : ℚ) ≤ size L * Real.log X) →
          (𝒮.ValEqElimCond (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ fun b k => (z b k : 𝒢.K)) →
            𝒮.ValEqElimCond (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) fun b k => (z b k : F) := by
  intro hr hu hS hc hValuePos_4 hgen z hz hspanA
  have hRegularEqEq := (regularEq 𝒢 j ξ 𝒮 c ϑ hR hP hr hu hS hc hValuePos_4 hgen).1
  set ctbleAlgNums : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with hBddDeg3
  have hmapAux : ∀ (E : Type) [Field E] [CharZero E], algebraMap ℚ E ∘ ctbleAlgNums =
      Sum.elim (algebraMap ℚ E ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : E) := by
    intro E _ _
    rw [hBddDeg3, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, hJA⟩ := (submodMembership_25 𝒮 hgen.2.2.1 _).1 hspanA
  have hK : evalDerivation (algebraMap ℚ 𝒢.K ∘ ctbleAlgNums) (𝒢.T ∘ j) ϑ (polynomialMvPoly_23 𝒮 J) ≠ 0 := by
    rw [hmapAux 𝒢.K]
    exact (elimEqSubmatrix 𝒮 _ (fun b k => (z b k : 𝒢.K)) _ ϑ J).trans_ne hJA
  have hg := sizeBound_4P2377 L
  have hσ : card σ ≤ size L := by
    have h1 := hu.1
    have h2 := hr.2.1
    have h3 := szBd3 L
    rw [Fintype.card_sum] at h1
    omega
  have hγ : card γ ≤ size L := hS.1
  have hMulLeMulEq_4 := Nat.mul_le_mul hσ hγ
  have hσ2 := Nat.mul_le_mul_left (card σ) hσ
  have hCardEqBy_21 : card (γ ⊕ (Fin (card σ) × γ)) ≤ size (L + 3) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact mLeSize (by nlinarith)
  have hN : 2 * (card σ * (13 * size L + 6 + card σ)) + 1 ≤ size (L + 3) :=
    mLeSize (by nlinarith)
  have hSizeEqBy_10 : ∀ k, ht (ctbleAlgNums k) ≤ size L * Real.log X := by
    rintro (k | p)
    · exact hc k
    · exact hz p.1 p.2
  have hvAux := evalDerivationNeZero_2 𝒢 hR hP j ctbleAlgNums ϑ hr hCardEqBy_21 hSizeEqBy_10 hValuePos_4 _
    (cardAux_64 𝒮 hS J) hN hK
  rw [(evalDerivationEq_3 𝒢 j ctbleAlgNums ϑ hValuePos_4.1 _).2, hmapAux F] at hvAux
  exact (submodMembership_25 𝒮 hRegularEqEq _).2 ⟨J, (elimEqSubmatrix 𝒮 _ (fun b k => (z b k : F)) _ _ J).symm.trans_ne hvAux⟩
end VariantsHeightTransferCond_2
/-- 证明条件 VariantsHeightTransferCond_2。 -/ theorem hcoordRegularEq : VariantsHeightTransferCond_2 := by
  intro hDS injectiveAlgebraMap_25 _ hRP F γ σ _ _ _ _ _ 𝒢 a X L s r j ξ 𝒮 c ϑ hr hu hS hc hValuePos_4 hgen c' t
  obtain ⟨hreg, hcoord⟩ := VariantsHeightTransferCond_2.regularEq 𝒢 j ξ 𝒮 c ϑ injectiveAlgebraMap_25 hRP hr hu hS hc hValuePos_4 hgen
  exact ⟨hreg, hcoord, fun i l => VariantsHeightTransferCond_2.valuationEqEq_87 𝒢 j ξ 𝒮 c ϑ hDS injectiveAlgebraMap_25 hRP hr hu hS hc hValuePos_4 hgen i l,
    VariantsHeightTransferCond_2.sizeGt_4 injectiveAlgebraMap_25 hRP 𝒢 a X L s r j ξ 𝒮 c ϑ hr hu hS hc hValuePos_4 hgen⟩
end Arithmetic.V.SharpForm
end
end

/- P.M76166 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Module Matrix Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.modularCard
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
open AbcStatement (ht)
open Fintype (card)
namespace ArithCond_71
/-- 证明多项式的次数及系数界。 -/ theorem totalDegreeEqDerivation {σ : Type} {g X : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : BddDegA g P) :
    MatDer X g P :=
  ⟨h.1, h.2.trans (Nat.pow_le_pow_left hX g)⟩
/-- 证明 P 满足规模界 g'。 -/ theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : BddDegA g P) (hg : g ≤ g') :
    BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
/-- 证明外层次数与各系数的规模界。 -/ theorem boundedDegree_7 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : NatDegreeBddDegreeCond g q)
    (hg : g ≤ g') : NatDegreeBddDegreeCond g' q :=
  ⟨h.1.trans hg, fun k => boundedDegree (h.2 k) hg⟩
/-- 证明有界非零多项式关系的存在性。 -/ theorem exceptionalAux {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional e t) (he : e ≤ e') :
    Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, boundedDegree hb he, hz⟩
/-- 证明条件 𝒮.CardAbs ρ g'。 -/ theorem polynomialMvPoly_44 {γ σ : Type} [Fintype γ] {s r : ℕ} {𝒮 : FldZeroZero γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g g' : ℕ} (h : 𝒮.CardAbs ρ g) (hg : g ≤ g') : 𝒮.CardAbs ρ g' :=
  ⟨h.1.trans hg, boundedDegree_7 h.2.1 hg, boundedDegree_7 h.2.2.1 hg,
    fun l => boundedDegree_7 (h.2.2.2.1 l) hg, fun i => boundedDegree (h.2.2.2.2 i) hg⟩
/-- 证明条件 𝒮.CardAbs ρ g。 -/ theorem arithmeticCond_162 {γ σ : Type} [Fintype γ] {s r : ℕ} {𝒮 : FldZeroZero γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g : ℕ} (h : 𝒮.CardAbs 0 g) (hρ : ∀ i, BddDegA g (ρ i)) : 𝒮.CardAbs ρ g :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hρ⟩
/-- 证明 supportCoeff (rename E P) = supportCoeff P。 -/ theorem supportCoeffEq_6 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    supportCoeff (rename E P) = supportCoeff P := by
  classical
  unfold supportCoeff
  rw [support_rename_of_injective E.injective, Finset.sum_image]
  · exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ E.injective]
  · intro a _ b _ h
    exact Finsupp.mapDomain_injective E.injective h
/-- 证明多项式的次数及系数界。 -/ theorem renameAux_6 {σ τ : Type} (E : σ ≃ τ) {X b : ℕ} {P : MvPolynomial σ ℤ} (h : MatDer X b P) :
    MatDer X b (rename E P) := by
  refine ⟨?_, (supportCoeffEq_6 E P).le.trans h.2⟩
  rw [← renameEquiv_apply ℤ E, totalDegree_renameEquiv]
  exact h.1
/-- 证明条件 MatrixIsSymmHermiteHermiteData。 -/ theorem mulLeMulOfNonnegRightAbsNonneg {F ι : Type} [Field F] {s r : ℕ} {x : ι → F} {A : Matrix (Fin s) ι F}
    {ν : Matrix (Fin r) ι F} {q q' : F → Prop} (h : MatrixIsSymmHermiteHermiteData x A ν q) (hq : ∀ t, q t → q' t) : MatrixIsSymmHermiteHermiteData x A ν q' := by
  obtain ⟨B, hB, hvAux⟩ := h
  exact ⟨B, hB, fun b y hy l => hq _ (hvAux b y hy l)⟩
/-- 证明条件 MatrixSubmatrixCond_2 x V A Λ'。 -/ theorem expLeExp_3 {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] {s : ℕ} {x : σ ⊕ ι → F}
    {V : Matrix σ (σ ⊕ ι) F} {A : Matrix (Fin s) (σ ⊕ ι) F} {Λ Λ' : ℝ} (h : MatrixSubmatrixCond_2 x V A Λ) (hΛ : Λ ≤ Λ') :
    MatrixSubmatrixCond_2 x V A Λ' := by
  obtain ⟨r, Γ, m, h1, h2, h3, h4, h5⟩ := h
  exact ⟨r, Γ, m, h1, h2, h3.trans hΛ, h4,
    fun w => mulLeMulOfNonnegRightAbsNonneg (h5 w) fun t ht => ht.trans (Real.exp_le_exp.2 hΛ)⟩
/-- 证明 ht x 非负。 -/ theorem valNonneg2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 证明 2 ^ n + 2 ≤ 2 ^ (n + 2)。 -/ theorem powBoundAux_1795 (n : ℕ) : 2 ^ n + 2 ≤ 2 ^ (n + 2) := by
  rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
  have := Nat.one_le_two_pow (n := n)
  omega
/-- 证明 2 + g ^ 2 ≤ 2 ^ (2 * g + 2)。 -/ theorem powBoundAux_1253 (g : ℕ) : 2 + g ^ 2 ≤ 2 ^ (2 * g + 2) := by
  have h1 : g ^ 2 ≤ 2 ^ (2 * g) := by
    calc g ^ 2 ≤ (2 ^ g) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
      _ = 2 ^ (2 * g) := by rw [← pow_mul, mul_comm]
  have h2 := Nat.one_le_two_pow (n := 2 * g)
  rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
  omega
/-- 以 2 ^ S 作为左端的上界。 -/ theorem powBoundAux_992 {n g Q S : ℕ} (hn : n ≤ Q) (hg : g ≤ Q) (hAddLeS : 8 * Q + 14 ≤ S) :
    3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) ≤ 2 ^ S := by
  calc 3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2))
      ≤ 2 ^ 2 * (2 ^ (n + 2)) ^ 5 * (2 ^ n * 2 ^ (2 * g + 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (powBoundAux_1795 n) 5))
          (Nat.mul_le_mul le_rfl (powBoundAux_1253 g))
    _ = 2 ^ (2 + (n + 2) * 5 + (n + (2 * g + 2))) := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)
/-- 以 2 ^ S * Real.log X 作为左端的上界。 -/ theorem sumLeLog_20 {n g Q S X : ℕ} (hX : 2 ≤ X) (hn : n ≤ Q) (hg : g ≤ Q) (hAddLeS : 8 * Q + 14 ≤ S) {γ : Type}
    [Fintype γ] (hγ : card γ ≤ g) (h : γ → ℝ) (hh : ∀ k, h k ≤ g * Real.log X) :
    3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (1 + ∑ k, h k)) ≤ 2 ^ S * Real.log X := by
  have diffExp : (1 : ℝ) / 2 ≤ Real.log X :=
    (show (1 : ℝ) / 2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
  have hsum : ∑ k, h k ≤ g * (g * Real.log X) := by
    calc ∑ k, h k ≤ ∑ _k : γ, (g * Real.log X) := Finset.sum_le_sum fun k _ => hh k
      _ = card γ * (g * Real.log X) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * Real.log X) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by positivity)
  have h1 : 1 + ∑ k, h k ≤ ((2 + g ^ 2 : ℕ) : ℝ) * Real.log X := by push_cast; nlinarith
  have hnatImpl : ((3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) : ℕ) : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by
    exact_mod_cast powBoundAux_992 hn hg hAddLeS
  calc 3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (1 + ∑ k, h k))
      ≤ 3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (((2 + g ^ 2 : ℕ) : ℝ) * Real.log X)) := by gcongr
    _ = ((3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) : ℕ) : ℝ) * Real.log X := by push_cast; ring
    _ ≤ ((2 ^ S : ℕ) : ℝ) * Real.log X := by gcongr
    _ = 2 ^ S * Real.log X := by push_cast; ring
/-- 以 size (L + dimA a 1 + 3 * dimA a 2) 作为左端的上界。 -/ theorem sizeBound_13 (hF : MonotoneCondCond) (a L : ℕ) :
    (arithmeticAux ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L + dimA a 1 + 2 * dimA a 2)) ≤
      size (L + dimA a 1 + 3 * dimA a 2) := by
  have h0 := (hF ((a + 1) ^ (a + 1))).2.1 (9 ^ 5) (size (L + dimA a 1 + 2 * dimA a 2))
  refine h0.trans ?_
  clear h0
  generalize hi : 9 ^ 5 = i
  have hi' : i = 59049 := by rw [← hi]; norm_num
  subst hi'
  generalize hM : L + dimA a 1 + 2 * dimA a 2 = M
  have hc2Aux : dimA a 2 = 1000000 * ((a + 1) * (a + 1)) := by simp only [dimA]; ring
  have hL2 : L + dimA a 1 + 3 * dimA a 2 = M + dimA a 2 := by omega
  rw [hL2]
  generalize hb : a + 1 = b at hc2Aux ⊢
  generalize hB : b * b = B at hc2Aux
  have hb1 : 1 ≤ b := by omega
  have hB1 : 1 ≤ B := by rw [← hB]; exact Nat.mul_pos hb1 hb1
  have hbbImpl : b ^ b ≤ 2 ^ B := by
    calc b ^ b ≤ (2 ^ b) ^ b := Nat.pow_le_pow_left Nat.lt_two_pow_self.le b
      _ = 2 ^ B := by rw [← pow_mul, hB]
  have hMBound_8 : B + 1 ≤ 2 ^ M := by
    have h4 : B + 1 ≤ M := by omega
    exact h4.trans (Nat.lt_two_pow_self (n := M)).le
  have hsize : b ^ b + 2 ≤ size M := by
    have h2 : 2 ^ B + 2 ≤ 2 ^ (B + 1) := by
      have h5 : 2 ^ 1 ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB1
      rw [pow_succ]; rw [pow_one] at h5; omega
    exact (Nat.add_le_add_right hbbImpl 2).trans (h2.trans (Nat.pow_le_pow_right (by norm_num) hMBound_8))
  have hsum : b ^ b + size M + 2 ≤ 2 ^ 2 ^ (M + 1) := by
    have h3 : 2 ^ 2 ^ (M + 1) = size M * size M := by
      unfold size; rw [pow_succ, pow_mul, sq]
    rw [h3]
    have := sizeBound_4P2377 M
    nlinarith
  have hE : (b ^ b + 11) ^ (2 * 59049) ≤ 2 ^ ((B + 4) * (2 * 59049)) := by
    have h6Aux : b ^ b + 11 ≤ 2 ^ (B + 4) := by
      rw [pow_add, show (2 : ℕ) ^ 4 = 16 by norm_num]
      have := Nat.one_le_two_pow (n := B)
      omega
    exact (Nat.pow_le_pow_left h6Aux _).trans (by rw [← pow_mul])
  unfold size
  calc (b ^ b + 2 ^ 2 ^ M + 2) ^ (b ^ b + 11) ^ (2 * 59049)
      ≤ (2 ^ 2 ^ (M + 1)) ^ 2 ^ ((B + 4) * (2 * 59049)) :=
        (Nat.pow_le_pow_left hsum _).trans (Nat.pow_le_pow_right (by positivity) hE)
    _ = 2 ^ 2 ^ (M + 1 + (B + 4) * (2 * 59049)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ 2 ^ (M + dimA a 2) := by
        refine Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) ?_)
        rw [hc2Aux]
        omega
/-- 证明所列各项积条件。 -/ theorem unifLeCard (a : ℕ) : dimA a 1 + 3 * dimA a 2 + dimA a 3 + 2 ≤ dimA a 4 ∧ 1 ≤ dimA a 1 := by
  have h1 : 1000 ≤ dimA a 1 := by simp only [dimA, pow_one]; omega
  have hk : ∀ k, 1000 * dimA a k ≤ dimA a (k + 1) := fun k => by
    rw [dimEq_5]; exact Nat.mul_le_mul_right _ (by omega)
  have h2 : 1000 * dimA a 1 ≤ dimA a 2 := hk 1
  have h3 : 1000 * dimA a 2 ≤ dimA a 3 := hk 2
  have h4 : 1000 * dimA a 3 ≤ dimA a 4 := hk 3
  omega
/-- 证明条件 𝒢.MidMask a Y L' k。 -/ theorem sizeBoundDim {F σ : Type} [Field F] {r s : ℕ} (𝒢 : Germ F) (j : Fin s ≃ Fin 𝒢.s) (e : Fin s ↪ σ)
    (x : σ ⊕ Fin r → F) (ξ : σ ⊕ Fin r → 𝒢.K) (hXEq_8 : 𝒢.z.val ∘ ξ = x) (hInlEq_6 : ξ ∘ .inl ∘ e = 𝒢.T ∘ j) {X' B : ℕ}
    (hno : ¬ ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ MatDer X' (size B) H ∧ aeval (x ∘ .inl ∘ e) H = 0)
    {a Y L' k : ℕ} (hs : 𝒢.s ≤ a) (hALeL : a ≤ L') (hY : 2 ≤ Y) (hYX : Y ≤ X') (hk : L' + dimA a k ≤ B) :
    𝒢.MidMask a Y L' k := by
  refine ⟨hs, hALeL, hY, fun H hH hsmImpl htRank => hno ⟨rename j.symm H, ?_, ?_, ?_⟩⟩
  · exact fun h0 => hH (rename_injective _ j.symm.injective (by simpa using h0))
  · exact renameAux_6 j.symm (sizeAux_2 (by omega) hYX (sizeBound_2 hk) hsmImpl)
  · have hfunAux : (x ∘ .inl ∘ e) ∘ j.symm = 𝒢.z.val ∘ 𝒢.T := by
      funext i
      have h1 := congrFun hInlEq_6 (j.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
      simp only [Function.comp_apply, ← hXEq_8, h1]
    rw [aeval_rename, hfunAux]
    exact htRank
end ArithCond_71
open ArithCond_71 in
/-- 证明条件 ArithCond_71。 -/ theorem hcardCard_2 : ArithCond_71 := by
  intro optionEquivLeftAux_8 _ readyAux_2 dvdTrans_5 hRootAux_7 leMaxRight sizeDim_6 spacesAux readyAux_3
  intro F σ _ _ _ _ a X L r s e ρ P x V A hcard hALeL hX hx hρ hT hA hMatrixNonneg hP S
  obtain ⟨hc4Impl, hc1⟩ := unifLeCard a
  have hAdjoinRootEq : card σ + r ≤ a := by omega
  obtain ⟨𝒢, j, ξ, hU, hXEq_8, hInlEq_6, aevalAux_92, hrows⟩ :=
    readyAux_2 F σ a X L r s e ρ P x V A hAdjoinRootEq hALeL hX hx (fun i => totalDegreeEqDerivation hX (hρ i)) hT hA hMatrixNonneg hP
  by_cases hrel : ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ MatDer (X ^ 2 ^ S) S H ∧ aeval (x ∘ .inl ∘ e) H = 0
  · exact Or.inr (Or.inl hrel)
  have constantZeroNumberField : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  have hss : 𝒢.s = s := by simpa using (Fintype.card_congr j).symm
  have hsa : 𝒢.s ≤ a := by omega
  have ec2 : X ≤ X ^ 2 ^ S := Nat.le_self_pow (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos S)) X
  have hX' : 2 ≤ X ^ 2 ^ S := hX.trans ec2
  have ready : ∀ {Y L' k : ℕ}, a ≤ L' → 2 ≤ Y → Y ≤ X ^ 2 ^ S → L' + dimA a k ≤ L + dimA a 4 →
      𝒢.MidMask a Y L' k :=
    fun hFinInfEqLeMulOfPosLeft hY hYX hk => sizeBoundDim 𝒢 j e x ξ hXEq_8 hInlEq_6 hrel hsa hFinInfEqLeMulOfPosLeft hY hYX hk
  obtain ⟨L1, hL1Aux⟩ : ∃ L1, L1 = L + dimA a 1 := ⟨_, rfl⟩
  have hReadyEq_2 : 𝒢.MidMask a X L 3 := ready hALeL hX ec2 (by omega)
  have hReadyEq : 𝒢.MidMask a X L1 2 := ready (by omega) hX ec2 (by omega)
  have hDimEqReady : 𝒢.MidMask a (X ^ 2 ^ S) (L1 + 3 * dimA a 2) 3 := ready (by omega) hX' le_rfl (by omega)
  have extAux : 𝒢.NormalizedUnitProximity a X L1 ξ := by rw [hL1Aux]; exact hU
  obtain ⟨γ, _, 𝒮, c, ϑ, hLogLeZ, hc, hValuePos_4, hgen, hvalid⟩ := dvdTrans_5 F σ 𝒢 a X L1 s r e j ξ hReadyEq extAux hInlEq_6
  have hg2 : size (L1 + 2 * dimA a 2) ≤ size (L1 + 3 * dimA a 2) := sizeBound_2 (by omega)
  have hClBallMem : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hLogNonneg : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hLogEqBy_165 : Real.log ((X ^ 2 ^ S : ℕ) : ℝ) = 2 ^ S * Real.log X := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have hLogEqLogLeLog : Real.log X ≤ Real.log ((X ^ 2 ^ S : ℕ) : ℝ) :=
    Real.log_le_log hClBallMem (by exact_mod_cast ec2)
  obtain ⟨hreg, hcoord, equationA, hspanA⟩ := hRootAux_7 F γ σ 𝒢 a (X ^ 2 ^ S) (L1 + 3 * dimA a 2) s r j ξ 𝒮 c ϑ hDimEqReady
    (𝒢.lenAux_2 le_rfl (by omega) ec2 (by omega) extAux) (polynomialMvPoly_44 hLogLeZ hg2)
    (fun k => (hc k).trans (mul_le_mul (by exact_mod_cast hg2) hLogEqLogLeLog hLogNonneg (Nat.cast_nonneg _)))
    (𝒢.sizedAux_2 (by omega) ec2 le_rfl hValuePos_4) hgen
  have ht' : (x ∘ .inl) ∘ e = 𝒢.z.val ∘ 𝒢.T ∘ j := by
    funext i
    rw [← hXEq_8]
    exact congrArg 𝒢.z.val (congrFun hInlEq_6 i)
  have hcx : 𝒮.coordVar (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) = x := hcoord.trans hXEq_8
  have hGLeSize : L ≤ L1 + 2 * dimA a 2 := by omega
  have hfin : finrank ℚ F ≤ size (L1 + 2 * dimA a 2) :=
    (by omega : finrank ℚ F ≤ L).trans ((szBd3 L).trans (sizeBound_2 hGLeSize))
  have hpowA : (card σ + r + 1) ^ (card σ + 1) ≤ (a + 1) ^ (a + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hSizeEq_22 : 𝒮.CardAbs ρ (size (L1 + 2 * dimA a 2)) :=
    arithmeticCond_162 hLogLeZ fun i => boundedDegree (hρ i) (sizeBound_2 hGLeSize)
  have hIdealEqBy_3 : 𝒮.Regular (algebraMap ℚ F ∘ c) ((x ∘ .inl) ∘ e) (𝒢.z.val ϑ) := by rw [ht']; exact hreg
  have hCoordEqInl : 𝒮.coordVar (algebraMap ℚ F ∘ c) ((x ∘ .inl) ∘ e) (𝒢.z.val ϑ) ∘ .inl = x ∘ .inl := by
    rw [ht', hcx]
  have hNLeQ : (arithmeticAux ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L1 + 2 * dimA a 2)) ≤ size (L1 + 3 * dimA a 2) := by
    rw [hL1Aux]; exact sizeBound_13 optionEquivLeftAux_8 a L
  have hAddLeS : size (L1 + 3 * dimA a 2) ≤ S := sizeBound_2 (by omega)
  rcases sizeDim_6 ((a + 1) ^ (a + 1)) F γ σ s r (size (L1 + 2 * dimA a 2)) e 𝒮 ρ c (x ∘ .inl) (𝒢.z.val ϑ) hfin hpowA
    hSizeEq_22 (hvalid ρ aevalAux_92) hIdealEqBy_3 hCoordEqInl with hex | hw
  · exact Or.inl (exceptionalAux hex (Nat.pow_le_pow_right (by norm_num) (hNLeQ.trans hAddLeS)))
  refine Or.inr (Or.inr ?_)
  generalize (arithmeticAux ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L1 + 2 * dimA a 2)) = n at hw hNLeQ
  have hRangeEqSumNonneg : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ => valNonneg2 (c k)
  have h1 : (1 : ℝ) ≤ 2 ^ n * (1 + ∑ k, ht (c k)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)
  obtain ⟨z, houseAux_9, hsome, hfieldImpl⟩ := spacesAux γ σ s r _ 𝒮 ρ c _ h1 hw
  have hQ : 4 ≤ size (L1 + 3 * dimA a 2) := by
    have := sizeBound_2 (show 1 ≤ L1 + 3 * dimA a 2 by omega)
    simpa [size] using this
  have hMapSubLeEq : size (L1 + 3 * dimA a 2) ^ 4 ≤ S := by
    have h4 : size (L1 + 3 * dimA a 2) ^ 4 = size (L1 + 3 * dimA a 2 + 2) := by
      generalize L1 + 3 * dimA a 2 = M
      unfold size; rw [pow_add, ← pow_mul]; norm_num
    rw [h4]; exact sizeBound_2 (by omega)
  have hMDivisibility : 64 * size (L1 + 3 * dimA a 2) ≤ size (L1 + 3 * dimA a 2) ^ 4 := by
    calc 64 * size (L1 + 3 * dimA a 2) = 4 ^ 3 * size (L1 + 3 * dimA a 2) := by norm_num
      _ ≤ size (L1 + 3 * dimA a 2) ^ 3 * size (L1 + 3 * dimA a 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hQ 3)
      _ = size (L1 + 3 * dimA a 2) ^ 4 := by ring
  have hWithTopEq_2 : 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) ≤ 2 ^ S * Real.log X := by
    have hSizeEq_9 : 8 * size (L1 + 3 * dimA a 2) + 14 ≤ S := by omega
    have hb := sumLeLog_20 hX hNLeQ hg2 hSizeEq_9 hLogLeZ.1 (fun k => ht (c k)) hc
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hb
  have hValueNonneg_23 : 0 ≤ 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) :=
    mul_nonneg (by positivity) (by linarith)
  have hValueNonneg_27 : 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) ≤
      size (L1 + 3 * dimA a 2) * Real.log ((X ^ 2 ^ S : ℕ) : ℝ) := by
    rw [hLogEqBy_165]
    have hQ1Aux : (1 : ℝ) ≤ size (L1 + 3 * dimA a 2) := by exact_mod_cast (by omega : 1 ≤ size (L1 + 3 * dimA a 2))
    have hS0 : 0 ≤ (2 : ℝ) ^ S * Real.log X := mul_nonneg (pow_nonneg (by norm_num) _) hLogNonneg
    calc _ ≤ (2 : ℝ) ^ S * Real.log X := hWithTopEq_2
      _ = 1 * ((2 : ℝ) ^ S * Real.log X) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hQ1Aux hS0
  have hColEqBy := leMaxRight 𝒢.K γ σ s r 𝒮 c (𝒢.T ∘ j) ϑ ξ z hgen hsome
  have hValueEqBy := hspanA z (fun b k => (houseAux_9 b k).trans hValueNonneg_27) hColEqBy
  have hC := readyAux_3 F γ σ s r e 𝒮 ρ (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ)
    (fun b k => (z b k : F)) V A _ hValueNonneg_23 (by rw [hcx]; exact hx) (by rw [hcx]; exact hT) hMatrixNonneg
    (fun i l => by rw [equationA i l, hrows hReadyEq_2 i, hcx, ← hXEq_8]; rfl) hValueEqBy (fun b => hfieldImpl F _ _ hreg b)
  rw [hcx] at hC
  exact expLeExp_3 hC hWithTopEq_2
end Arithmetic.V.SharpForm
end
end

/- P.M19368 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
open AbcStatement (ht)
open Fintype (card)
namespace VariantsHeightTransferCond_3
/-- 证明 size (L + 2) = size L ^ 4。 -/ theorem sizeEq_8 (L : ℕ) : size (L + 2) = size L ^ 4 := by
  unfold size
  rw [pow_add, pow_mul]
  norm_num
/-- 证明 N + N * (N + N * N) ≤ N ^ 4。 -/ theorem addLePow_245 {N : ℕ} (hN : 2 ≤ N) : N + N * (N + N * N) ≤ N ^ 4 := by
  have h1 : N * N ≥ 2 * N := by nlinarith
  have h2 : N * N * N ≥ 2 * (N * N) := by nlinarith
  have h3 : N * N * N * N ≥ 2 * (N * N * N) := by nlinarith
  have h4 : N ^ 4 = N * N * N * N := by ring
  nlinarith
/-- 选取 m 使 x * n = m。 -/ theorem mulEqM_4 {x : ℚ} {n : ℕ} (h : x.den ∣ n) : ∃ m : ℤ, x * n = m := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨x.num * k, by push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]⟩
/-- 证明 m.natAbs ≤ x.num.natAbs * n。 -/ theorem natAbsLeNum {x : ℚ} {n : ℕ} {m : ℤ} (h : x * n = m) : m.natAbs ≤ x.num.natAbs * n := by
  have hden : (1 : ℚ) ≤ x.den := by exact_mod_cast x.den_pos
  have hnum : |x| * x.den = |(x.num : ℚ)| := by
    rw [← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
  have hx : |x| ≤ |(x.num : ℚ)| := by
    rw [← hnum]; exact le_mul_of_one_le_right (abs_nonneg x) hden
  have hq : (m.natAbs : ℚ) ≤ (x.num.natAbs : ℚ) * n := by
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, ← h, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg n)
  exact_mod_cast hq
/-- 证明多项式的次数及系数界。 -/ theorem mvPolyAux_787 {σ : Type} {X b : ℕ} (hb : 1 ≤ b) (m : ℤ) (hm : m.natAbs ≤ X ^ b) (i : σ) :
    MatDer X b (C m * MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
    omega
  · refine (Arithmetic.submoduleMatrix.NumberFieldSide.supportCoeffBound_2 _ _).trans ?_
    rw [show (C m : MvPolynomial σ ℤ) = monomial 0 m from rfl,
      show (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl,
      Arithmetic.submoduleMatrix.NumberFieldSide.supportCoeffLeNatAbs, Arithmetic.submoduleMatrix.NumberFieldSide.supportCoeffLeNatAbs]
    simpa using hm
/-- 证明函数属于指定子环且规模受控。 -/ theorem castNeZeroNe_10 {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) {X L D : ℕ} (hD : 0 < D)
    (hDX : D + 1 ≤ X ^ size L) : 𝒢.CoeffEvalH X L (D : 𝒢.K)⁻¹ := by
  have algMap152 : (D : 𝒢.K) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  refine ⟨𝒢.isLocal _ (natCast_mem _ D) ?_, ?_⟩
  · rw [padicValNatEq]; exact Nat.cast_ne_zero.mpr hD.ne'
  refine ⟨C (D : ℤ) * MvPolynomial.X none - 1, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h
    have := congrArg (aeval fun _ : Option (Fin 𝒢.s) => (0 : ℚ)) h
    simp at this
  · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
    · rw [totalDegree_C, totalDegree_X]; have := sizeBound_4P2377 L; omega
    · rw [totalDegree_one]; exact Nat.zero_le _
  · rw [sub_eq_add_neg]
    refine (Arithmetic.submoduleMatrix.NumberFieldSide.supportCoeffBound_3 _ _).trans ?_
    rw [Arithmetic.submoduleMatrix.NumberFieldSide.supportCoeffEq, Arithmetic.submoduleMatrix.NumberFieldSide.supportCoeffEqOne]
    refine le_trans (Nat.add_le_add_right ((mvPolyAux_787 (X := D) le_rfl (D : ℤ) (by simp)
      (none : Option (Fin 𝒢.s))).2) 1) ?_
    simpa using hDX
  · simp [mul_inv_cancel₀ algMap152]
/-- 给出 derivationAux_2 的计算公式。 -/ theorem derivationEqAeval {K γ ι : Type} [Field K] [CharZero K] (c : γ → ℚ) (y : ι → K) {D : ℕ} (hD : D ≠ 0)
    (m : γ → ℤ) (hm : ∀ k, c k * D = m k) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationAux_2 (algebraMap ℚ K ∘ c) y P = aeval (fun o : Option ι => o.elim (D : K)⁻¹ y)
      (aeval (Sum.elim (fun k => C (m k) * MvPolynomial.X none) fun i => MvPolynomial.X (some i)) P) := by
  have algMap152 : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have e : derivationAux_2 (algebraMap ℚ K ∘ c) y P = aeval (Sum.elim (algebraMap ℚ K ∘ c) y) P := by
    simp only [derivationAux_2, coe_eval₂Hom, aeval_def, algebraMap_int_eq]
  rw [e]
  change _ = aeval _ (bind₁ _ P)
  rw [aeval_bind₁]
  refine congrArg (fun f => aeval f P) (funext fun v => ?_)
  rcases v with k | i
  · have h1 : algebraMap ℚ K (c k) = (m k : K) * (D : K)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ algMap152]
      have h2 := congrArg (algebraMap ℚ K) (hm k)
      rwa [map_mul, map_natCast, map_intCast] at h2
    simp only [Sum.elim_inl, Function.comp_apply]
    rw [h1, map_mul, aeval_C, aeval_X]
    rfl
  · simp only [Sum.elim_inr]
    rw [aeval_X]
    rfl
/-- 证明 x.num.natAbs ≤ X ^ N ∧ x.den ≤ X ^ N。 -/ theorem numLeDen_3 {x : ℚ} {X N : ℕ} (hX : 1 ≤ X) (h : ht x ≤ N * Real.log X) :
    x.num.natAbs ≤ X ^ N ∧ x.den ≤ X ^ N := by
  have he : Real.exp (N * Real.log X) = (X : ℝ) ^ N := by
    rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (show 0 < X by omega))]
  have hb := NumIntCastDenIntCastTheory.numLeExp_3 x h
  rw [he] at hb
  exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
/-- 证明 L + 2 + (t + 1000) ≤ L + v。 -/ theorem addBound_586 {L t v : ℕ} (ht : 1000 ≤ t) (hvAux : 1000 * t ≤ v) : L + 2 + (t + 1000) ≤ L + v := by
  have h1 : t + 1002 ≤ 1000 * t := by
    have : 2 * t ≤ 1000 * t := Nat.mul_le_mul_right t (by norm_num)
    linarith
  linarith
/-- 证明 L + 2 + dimA (a + 1) 1 ≤ L + dimA a 2。 -/ theorem dimBound_46 (L a : ℕ) : L + 2 + dimA (a + 1) 1 ≤ L + dimA a 2 := by
  have h1 : dimA (a + 1) 1 = 1000 * (a + 2) := by simp [dimA]
  have h2 : dimA a 2 = 1000 * (a + 1) * (1000 * (a + 1)) := by simp [dimA, sq]
  rw [h1, h2, show 1000 * (a + 2) = 1000 * (a + 1) + 1000 by ring]
  have ht1Aux : 1000 ≤ 1000 * (a + 1) := Nat.le_mul_of_pos_right 1000 (Nat.succ_pos a)
  exact addBound_586 ht1Aux (Nat.mul_le_mul_right _ ht1Aux)
end VariantsHeightTransferCond_3
open VariantsHeightTransferCond_3 in
/-- 证明条件 VariantsHeightTransferCond_3。 -/ theorem sizeSizeBound : VariantsHeightTransferCond_3 := by
  intro hframesAux F γ ι _ _ _ _ 𝒢 a X L c y P hs hALeL hX hι hγ hc hy hP
  classical
  have hX1 : 1 ≤ X := by omega
  have hN2 : 2 ≤ size L := sizeBound_4P2377 L
  set N := size L with hN
  set D : ℕ := ∏ k, (c k).den
  have hNNRealEq : 0 < D := Finset.prod_pos fun k _ => (c k).den_pos
  have hnd : ∀ k, (c k).num.natAbs ≤ X ^ N ∧ (c k).den ≤ X ^ N := fun k => numLeDen_3 hX1 (hc k)
  have hDle : D ≤ X ^ (N * N) := by
    calc D ≤ ∏ _k : γ, X ^ N := Finset.prod_le_prod fun k _ => (hnd k).2
      _ = (X ^ N) ^ card γ := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ (X ^ N) ^ N := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hγ
      _ = X ^ (N * N) := by rw [← pow_mul]
  choose m hm using fun k => mulEqM_4
    (Finset.dvd_prod_of_mem (fun k => (c k).den) (Finset.mem_univ k) : (c k).den ∣ D)
  have hmle : ∀ k, (m k).natAbs ≤ X ^ (N + N * N) := fun k => by
    calc (m k).natAbs ≤ (c k).num.natAbs * D := natAbsLeNum (hm k)
      _ ≤ X ^ N * X ^ (N * N) := Nat.mul_le_mul (hnd k).1 hDle
      _ = X ^ (N + N * N) := by rw [pow_add]
  set Q : γ ⊕ ι → MvPolynomial (Option ι) ℤ :=
    Sum.elim (fun k => C (m k) * MvPolynomial.X none) fun i => MvPolynomial.X (some i)
  have hb : 1 ≤ N + N * N := by omega
  have hQs : ∀ v, MatDer X (N + N * N) (Q v) := by
    rintro (k | i)
    · exact mvPolyAux_787 hb (m k) (hmle k) none
    · exact sizeAux_2 hX1 le_rfl hb (mvPolyAux_245 hX1 (some i))
  have hPs : MatDer X N P := ⟨hP.1, hP.2.trans (Nat.pow_le_pow_left hX N)⟩
  have hR : MatDer X (N + N * (N + N * N)) (aeval Q P) :=
    (Arithmetic.submoduleMatrix.NumberFieldSide.powLePowRightTotalDegreeNeg (γ ⊕ ι) X N (N + N * N) P 0 hX).2.2.2.2.2 (Option ι) Q hPs hQs
  have hR' : MatDer X (size (L + 2)) (aeval Q P) :=
    sizeAux_2 hX1 le_rfl (by rw [sizeEq_8, ← hN]; exact addLePow_245 hN2) hR
  have hDX : D + 1 ≤ X ^ size (L + 2) := by
    have h1 : X ^ (N * N) + 1 ≤ X ^ (N * N + 1) := by
      rw [pow_succ]
      have : 1 ≤ X ^ (N * N) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h2 : N * N + 1 ≤ size (L + 2) := by
      rw [sizeEq_8, ← hN]
      have := addLePow_245 hN2
      nlinarith
    calc D + 1 ≤ X ^ (N * N) + 1 := Nat.add_le_add_right hDle 1
      _ ≤ X ^ (N * N + 1) := h1
      _ ≤ X ^ size (L + 2) := Nat.pow_le_pow_right (by omega) h2
  have hw : ∀ o : Option ι, 𝒢.CoeffEvalH X (L + 2) (o.elim (D : 𝒢.K)⁻¹ y) := by
    rintro (_ | i)
    · exact castNeZeroNe_10 𝒢 hNNRealEq hDX
    · exact 𝒢.sizedAux_2 hX1 le_rfl (by omega) (hy i)
  have hcard : card (Option ι) ≤ 2 ^ (a + 1) := by
    rw [Fintype.card_option]
    have := @Nat.lt_two_pow_self (a + 1)
    omega
  have aevalEqEvalEval := (hframesAux F 𝒢 (a + 1) X (L + 2)).2.2.2.1 (Option ι) (fun o => o.elim (D : 𝒢.K)⁻¹ y) (aeval Q P)
    (by omega) (by omega) hX hcard hw hR'
  rw [derivationEqAeval c y hNNRealEq.ne' m hm P]
  refine 𝒢.sizedAux_2 hX1 le_rfl ?_ aevalEqEvalEval
  exact dimBound_46 L a
end Arithmetic.V.SharpForm
end
end

end

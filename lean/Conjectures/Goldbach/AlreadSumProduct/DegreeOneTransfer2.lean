import Conjectures.Goldbach.AlreadSumProduct.PlacesAndVarieties
import Conjectures.Goldbach.AlreadSumProduct.DegreeOneTransfer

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

/-! 把一次转移的条件化为整环上的关系。以局部方程比较模型上的邻近度。组合标架估计与降阶步骤，得到高度不等式。 -/

/- P.M50162 -/
section
noncomputable section
namespace Arithmetic.IsComplete.LiftCond_21
open Arithmetic.IsComplete
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
/-- 证明 (∑ j, c j • e j) x = ∑ j, c j * e j x。 -/ private theorem derivation_sum_apply (c : Fin n → K) (e : Fin n → Derivation ℚ K K) (x : K) :
    (∑ j, c j • e j) x = ∑ j, c j * e j x := by
  change ((∑ j, c j • e j : Derivation ℚ K K) : K →ₗ[ℚ] K) x = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl
/-- 证明 D = ∑ j, D (τ j) • evalEqPoly j。 -/ theorem algebraMapEq_63 {τ : Fin n → K} {evalEqPoly : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (hderAux : ∀ a b, evalEqPoly b (τ a) = if a = b then 1 else 0) (D : Derivation ℚ K K) :
    D = ∑ j, D (τ j) • evalEqPoly j := by
  have key : ∀ a, evalEqPoly.repr D a = D (τ a) := by
    intro a
    conv_rhs => rw [← evalEqPoly.sum_repr D]
    rw [derivation_sum_apply]
    simp [hderAux]
  conv_lhs => rw [← evalEqPoly.sum_repr D]
  simp_rw [key]
/-- 给出 arithmeticEqMvPoly d u 的等价表达式。 -/ theorem matrixEq_494 {τ : Fin n → K} {evalEqPoly : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (hderAux : ∀ a b, evalEqPoly b (τ a) = if a = b then 1 else 0) (d : Fin n → Derivation ℚ K K)
    (u : Fin n → K) :
    arithmeticEqMvPoly d u = arithmeticEqMvPoly (fun j => evalEqPoly j) u * (Matrix.of fun j l => d l (τ j)).det := by
  unfold arithmeticEqMvPoly
  rw [← Matrix.det_mul]
  congr 1
  ext i l
  rw [Matrix.mul_apply, Matrix.of_apply, algebraMapEq_63 hderAux (d l), derivation_sum_apply]
  simp only [Matrix.of_apply, mul_comm]
/-- 化简左端为 1。 -/ theorem matrixEqOne_49 {τ : Fin n → K} {evalEqPoly : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (hderAux : ∀ a b, evalEqPoly b (τ a) = if a = b then 1 else 0) (d : Fin n → Derivation ℚ K K)
    {y : Fin n → K}
    (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) :
    arithmeticEqMvPoly (fun j => evalEqPoly j) y * (Matrix.of fun j l => d l (τ j)).det = 1 := by
  rw [← matrixEq_494 hderAux d y]
  unfold arithmeticEqMvPoly
  have h1 : (Matrix.of fun i l => d l (y i)) = (1 : Matrix (Fin n) (Fin n) K) := by
    ext i l
    rw [Matrix.of_apply, hd, Matrix.one_apply]
  rw [h1, Matrix.det_one]
/-- 化简左端为 arithmeticEqMvPoly δ u / ∏ i, u i。 -/ theorem matrixEqProd (δ : Fin n → Derivation ℚ K K) (u : Fin n → K) :
    (Matrix.of fun i j => δ j (u i) / u i).det = arithmeticEqMvPoly δ u / ∏ i, u i := by
  have h1 : (Matrix.of fun i j => δ j (u i) / u i) =
      Matrix.diagonal (fun i => (u i)⁻¹) * Matrix.of fun i j => δ j (u i) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, div_eq_inv_mul]
  rw [h1, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib, div_eq_inv_mul]
  rfl
end Arithmetic.IsComplete.LiftCond_21
end
end

/- P.M09782 -/
section
noncomputable section
namespace Arithmetic.IsComplete.LiftCond_21
open Arithmetic.IsComplete Arithmetic.V.SchemeSetting
/-- 给出 a * φ 的等价表达式。 -/ theorem mulEq_316 (hFE : NumFieldCharZeroCond) {k K : Type} [Field k]
    [NumberField k] [Field K] [Algebra k K] [CharZero K] {n : ℕ} (hrank : Module.rank K Ω[K⁄k] = n)
    (evalEqPoly : Module.Basis (Fin n) K (Derivation ℚ K K)) {τ y : Fin n → K}
    (hderAux : ∀ a b, evalEqPoly b (τ a) = if a = b then 1 else 0) {a φ c : K}
    (h : a • φ • exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (τ i)) =
      c • exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (y i))) :
    a * φ = c * arithmeticEqMvPoly (fun j => evalEqPoly j) y := by
  obtain ⟨E, hE, -⟩ := hFE k K n hrank evalEqPoly
  have hτ : (Matrix.of fun i j => evalEqPoly j (τ i)).det = 1 := by
    have honeA : (Matrix.of fun i j => evalEqPoly j (τ i)) = 1 := by
      ext i j
      simp [hderAux, Matrix.one_apply]
    rw [honeA, Matrix.det_one]
  have hEImpl := congrArg E h
  simp only [map_smul, smul_eq_mul] at hEImpl
  rw [hE τ, hE y, hτ, mul_one] at hEImpl
  simpa [arithmeticEqMvPoly, mul_assoc] using hEImpl
end Arithmetic.IsComplete.LiftCond_21
end
end

/- P.M99448 -/
section
noncomputable section
namespace Arithmetic.PolynomialElimination
open MvPolynomial Finset
open Fintype (card)
namespace PrimeCharPCond_16
/-- 用和定义 idealAux_16。 -/ def idealAux_16 (σ : Type) [Fintype σ] [DecidableEq σ] (m : ℕ) : Finset (σ →₀ ℕ) :=
  (range (m + 1)).biUnion fun d => univ.finsuppAntidiag d
/-- 证明两组条件等价。 -/ theorem idealIffSum {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} {α : σ →₀ ℕ} :
    α ∈ idealAux_16 σ m ↔ ∑ i, α i ≤ m := by
  simp [idealAux_16]
/-- 证明 ∑ i ∈ α.support, α i = ∑ i, α i。 -/ theorem supportEqSum_2 {σ : Type} [Fintype σ] (α : σ →₀ ℕ) : ∑ i ∈ α.support, α i = ∑ i, α i :=
  sum_subset (subset_univ _) fun _ _ hi => Finsupp.notMem_support_iff.mp hi
/-- 给出 (idealAux_16 σ m).card 的等价表达式。 -/ theorem idealEqCard_2 (σ : Type) [Fintype σ] [DecidableEq σ] (m : ℕ) :
    (idealAux_16 σ m).card = (m + card σ).choose (card σ) := by
  rw [idealAux_16, card_biUnion]
  · simp only [card_finsuppAntidiag_nat_eq_choose, card_univ]
    generalize card σ = k
    cases k with
    | zero =>
      rw [sum_range_succ']
      simp
    | succ k =>
      have : ∀ d, (k + 1 + d - 1).choose d = (d + k).choose k := fun d => by
        rw [show k + 1 + d - 1 = d + k by omega, Nat.choose_symm_add]
      rw [sum_congr rfl fun d _ => this d, Nat.sum_range_add_choose, ← add_assoc]
  · intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro α hx hy
    simp only [mem_finsuppAntidiag] at hx hy
    exact hxy (hx.1.symm.trans hy.1)
/-- 估计 (g * D + k).choose k 的上界。 -/ theorem addLePow_40 {g : ℕ} (hg : 0 < g) (D : ℕ) :
    ∀ k, (g * D + k).choose k ≤ g ^ k * (D + k).choose k
  | 0 => by simp
  | k + 1 => by
    have ih := addLePow_40 hg D k
    have h1 := Nat.add_one_mul_choose_eq (g * D + k) k
    have h2 := Nat.add_one_mul_choose_eq (D + k) k
    have h3 : g * D + k + 1 ≤ g * (D + k + 1) := by nlinarith
    refine Nat.le_of_mul_le_mul_right (c := k + 1) ?_ (Nat.succ_pos k)
    rw [← add_assoc, ← add_assoc, ← h1, mul_assoc, ← h2, pow_succ]
    calc (g * D + k + 1) * (g * D + k).choose k ≤ (g * (D + k + 1)) * (g ^ k * (D + k).choose k) :=
          Nat.mul_le_mul h3 ih
      _ = g ^ k * g * ((D + k + 1) * (D + k).choose k) := by ring
/-- 估计 (g * ((n + 1) * g ^ n) + n).choose n 的上界。 -/ theorem powStrictBound_35 {g : ℕ} (hg : 0 < g) (n : ℕ) :
    (g * ((n + 1) * g ^ n) + n).choose n < ((n + 1) * g ^ n + (n + 1)).choose (n + 1) := by
  set D := (n + 1) * g ^ n
  have hc := Nat.choose_pos (Nat.le_add_left n D)
  have h1 := addLePow_40 hg D n
  have h2 := Nat.add_one_mul_choose_eq (D + n) n
  refine Nat.lt_of_mul_lt_mul_right (a := n + 1) ?_
  rw [← add_assoc, ← h2]
  calc (g * D + n).choose n * (n + 1) ≤ g ^ n * (D + n).choose n * (n + 1) := Nat.mul_le_mul_right _ h1
    _ = D * (D + n).choose n := by simp only [D]; ring
    _ < (D + n + 1) * (D + n).choose n := Nat.mul_lt_mul_of_pos_right (by omega) hc
variable {K ι : Type} [Field K] [Fintype ι]
/-- 估计 (aeval f (monomial α c)).totalDegree 的上界。 -/ theorem aevalLeSum_3 {g : ℕ} {f : Option ι → MvPolynomial ι K} (hf : ∀ o, (f o).totalDegree ≤ g)
    (α : Option ι →₀ ℕ) (c : K) : (aeval f (monomial α c)).totalDegree ≤ g * ∑ o, α o := by
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod, ← supportEqSum_2, mul_sum]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun o _ => ?_)
  refine (totalDegree_pow _ _).trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (hf o)
/-- 取值为 ∑ α : S, monomial α.1 (c α)。 -/ def starRingEndEqPadicAlgCl {σ : Type} {S : Finset (σ →₀ ℕ)} (c : S → K) : MvPolynomial σ K := ∑ α : S, monomial α.1 (c α)
/-- 给出 (starRingEndEqPadicAlgCl c).coeff β.1 的等价表达式。 -/ theorem minpolyEqAeval_2 {σ : Type} {S : Finset (σ →₀ ℕ)} (c : S → K) (β : S) : (starRingEndEqPadicAlgCl c).coeff β.1 = c β := by
  classical
  simp [starRingEndEqPadicAlgCl, coeff_monomial]
variable [DecidableEq ι]
/-- 用多项式取值定义 mvPolyAux_50。 -/ def mvPolyAux_50 (f : Option ι → MvPolynomial ι K) (D E : ℕ) :
    (idealAux_16 (Option ι) D → K) →ₗ[K] (idealAux_16 ι E → K) where
  toFun c β := (aeval f (starRingEndEqPadicAlgCl c)).coeff β.1
  map_add' c c' := by
    funext β
    simp [starRingEndEqPadicAlgCl, sum_add_distrib]
  map_smul' r c := by
    have hp : starRingEndEqPadicAlgCl (r • c) = r • starRingEndEqPadicAlgCl c := by
      simp only [starRingEndEqPadicAlgCl, Pi.smul_apply, smul_sum, smul_monomial]
    funext β
    simp only [RingHom.id_apply, Pi.smul_apply]
    rw [hp, map_smul, coeff_smul]
end PrimeCharPCond_16
open PrimeCharPCond_16 in
/-- 证明条件 PrimeCharPCond_16。 -/ theorem systemAux : PrimeCharPCond_16 := by
  intro K ι _ _ g f hg hf
  classical
  set n := card ι
  set D := (n + 1) * g ^ n
  set Φ := mvPolyAux_50 f D (g * D)
  have hlt : Module.finrank K (idealAux_16 ι (g * D) → K) < Module.finrank K (idealAux_16 (Option ι) D → K) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, idealEqCard_2, Fintype.card_option]
    exact powStrictBound_35 hg n
  obtain ⟨c, hc, hc0⟩ := Submodule.ne_bot_iff _ |>.mp (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hlt)
  obtain ⟨α₀, hα₀⟩ := Function.ne_iff.mp hc0
  refine ⟨starRingEndEqPadicAlgCl c, fun h => hα₀ ?_, ?_, ?_⟩
  · have := minpolyEqAeval_2 c α₀
    rw [h] at this
    simpa using this.symm
  · refine totalDegree_finsetSum_le fun α _ => (totalDegree_monomial_le _ _).trans ?_
    have := idealIffSum.mp α.2
    simpa [Finsupp.sum, supportEqSum_2] using this
  · have hdegAux : (aeval f (starRingEndEqPadicAlgCl c)).totalDegree ≤ g * D := by
      rw [starRingEndEqPadicAlgCl, map_sum]
      refine totalDegree_finsetSum_le fun α _ => (aevalLeSum_3 hf _ _).trans ?_
      exact Nat.mul_le_mul_left _ (idealIffSum.mp α.2)
    ext β
    suffices (aeval f (starRingEndEqPadicAlgCl c)).coeff β = 0 by simpa using this
    by_cases hβ : ∑ i, β i ≤ g * D
    · exact congrFun (LinearMap.mem_ker.mp hc) ⟨β, idealIffSum.mpr hβ⟩
    · exact coeff_eq_zero_of_totalDegree_lt (by rw [supportEqSum_2]; omega)
end Arithmetic.PolynomialElimination
end
end

/- P.M51912 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveForm
open AbcStatement NumberField Height MvPolynomial Module
open Arithmetic.submoduleMatrix.Core (BinGauss)
/-- 规定 NumFieldFinrankCond_11 的适用条件。 -/ def CardCond_16 (G : ℕ → ℕ) : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k →
  Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k → NumFieldFinrankCond_11 d ι κ n s k (G k) (G k)
/-- 规定所列各项次数条件。 -/ def CardBddDegreeCond (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} (𝓜 : BinGauss γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ BddDegA g 𝓜.dl ∧ NatDegreeBddDegreeCond g 𝓜.W ∧
    (∀ f, NatDegreeBddDegreeCond g (𝓜.el f)) ∧ ∀ β, BddDegA g (𝓜.P β)
/-- 要求存在满足所列约束的 e。 -/ def ModelIdealCond_2 (G : ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (g : ℕ) (δ C : ℝ), 0 < s → AevalCondIsUnitCond 𝓜 I → AevalCondIsUnitCond_2 𝓜 I → CardBddDegreeCond g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (d g' : ℕ) (r : ℝ), g + d ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          AevalCond_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          derivationAux_2 c t 𝓜.dl ≠ 0 → evalDerivation c t ϑ 𝓜.W = 0 → (∀ f, derivationAux_2 c t 𝓜.dl * v f = evalDerivation c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤ infinitePlaceMult (fun β => (v (𝓜.primrecGtUnpair2 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            MvPolyAevalCond_2 e (r * J) t
/-- 汇集 γ、U 等数据。 -/ structure MvPIsLeft (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ
/-- 取结构投影的类型，供下列实例使用。 -/ private abbrev projectionType51912 {T : Sort*} (_ : T) := T
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection51912Aux1Part0 : projectionType51912 @MvPIsLeft.fintype := @MvPIsLeft.fintype
/-- 规定 Fintype.card S.γ ≤ g 等条件。 -/ def MvPIsLeft.CardAbs {σ : Type} (S : MvPIsLeft σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, BddDegA g (S.H j)) ∧ ∀ i, BddDegA g (S.R i)
/-- 规定 AevalPderivCond 的适用条件。 -/ def MvPIsLeft.RelativeAt {σ F : Type} [Fintype σ] [Field F] (S : MvPIsLeft σ) (c : S.γ → F) (t : σ → F) : Prop :=
  AevalPderivCond S.U S.H c ∧ AevalPderivCond S.T (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (S.R i) : MvPolynomial σ F)) t
/-- 由 elim 构造 vEqAlgIndependent。 -/ def MvPIsLeft.vEqAlgIndependent {σ F : Type} (S : MvPIsLeft σ) (c : S.γ → F) (t : σ → F) : S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i
/-- 要求存在 a 等，使所列约束同时成立。 -/ def LogDiscrCond (g : ℕ) {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F] [NumberField F] (x : ι → F)
    (v : σ → ι → F) : Prop := ∃ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
  (∀ w, matrixDet_3 x v (a w) ≠ 0) ∧ (∀ w, matrixDet_3 x v (b w) ≠ 0) ∧
    (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) < infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b
/-- 规定所列情形至少成立一种。 -/ def MvPolyCardCond_22 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : MvPIsLeft σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, BddDegA g (ρ i)) → S.CardAbs g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), Tangent ρ x v → S.RelativeAt c (x ∘ .inl) → LogDiscrCond g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Exceptional (G g) (x ∘ .inl) ∨ Exceptional (G g) (S.vEqAlgIndependent c (x ∘ .inl)) ∨
          MvPolyAevalCond_2 (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)
/-- 规定所列各项多项式取值条件。 -/ def NumFieldCardCond_2 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : MvPIsLeft σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.CardAbs g → S.RelativeAt c t →
  (Exceptional g (S.vEqAlgIndependent c t) → ∃ (S' : MvPIsLeft σ) (c' : S'.γ → F), S'.CardAbs (G g) ∧ S'.RelativeAt c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
    (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
  ∀ r : ℝ, (MvPolyAevalCond_2 g r fun i : S.T => t i) → ∃ (S' : MvPIsLeft σ) (c' : S'.γ → F), S'.CardAbs (G g) ∧ S'.RelativeAt c' t ∧
    (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card
/-- 规定有界非零多项式关系的存在性。 -/ def MvPolyCardCond_25 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, BddDegA g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F)
      (v : σ → σ ⊕ ν → F), Tangent ρ x v → LogDiscrCond g x v →
      G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → Exceptional (G g) (x ∘ .inl)
/-- 规定 ht x ≤ G g * (1 + ∑ l, ht (w l))。 -/ def NumFieldQuotOfSizeCond (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (w : ι → F) (x : F),
  QuotOfSize g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))
/-- 规定所列各项矩阵条件。 -/ def MvPolyCardCond_9 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, BddDegA g (ρ i)) → Tangent ρ x v → (∀ v', Tangent ρ x v' → v' = v) ∧ (∀ s l, QuotOfSize (G g) x (v s l)) ∧
      ∀ I, QuotOfSize (G g) x (matrixDet_3 x v I)
/-- 取值为 G (g + d)。 -/ def atSum (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)
/-- 规定 MvPolyCardCond_4 G (atSum G) 等条件。 -/ def ArithAllDegreesFormCond_8 (G : ℕ → ℕ) : Prop := MvPolyCardCond_4 G (atSum G) ∧ IsWeightedHomogLogHeightTheory.MvPolyCardCond_3 G (atSum G) ∧ NumFieldExceptionalCond G (atSum G) ∧
  UnivGcdCond_2 G G ∧ MvPolyIsHomogCond_11 G (atSum G) ∧ AbcStatementPairCond G (atSum G)
/-- 用有限和定义 baseBound。 -/ def baseBound (B blockSize : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (blockSize j) + 1) * (blockSize j + 1)
/-- 取值为 jump^[7] (baseBound B blockSize)。 -/ def vojtaBound (B blockSize : ℕ → ℕ) : ℕ → ℕ := jump^[7] (baseBound B blockSize)
/-- 规定 ValH 的适用条件。 -/ def ValCondBaseBoundCond : Prop := ∀ B blockSize : ℕ → ℕ, CardCond_5 B → BlockSizeCardCond blockSize →
  ValH (baseBound B blockSize) ∧ CardCond_16 (baseBound B blockSize)
/-- 规定条件 NumFieldQuotOfSizeCond G'。 -/ def LiftCardCondCond_2 : Prop := ∀ G G', Lift G G' → NumFieldQuotOfSizeCond G'
/-- 规定条件 MvPolyCardCond_9 G'。 -/ def LiftCardCondCond_3 : Prop := ∀ G G', Lift G G' → MvPolyCardCond_9 G'
/-- 规定条件 NumFieldCardCond_2 G'。 -/ def LiftCardCondCond : Prop := ∀ G G', Lift G G' → NumFieldCardCond_2 G'
/-- 规定条件 CardAbs.ColumnAxioms G'。 -/ def CardCondCond_4 : Prop := ∀ G G', ClosedCondDimCond 3 G G' → CardAbs.ColumnAxioms G'
/-- 规定条件 ModelIdealCond_2 G'。 -/ def CardCondCond_3 : Prop := ∀ G G', ClosedCondDimCond 3 G G' → CardCond_16 G → ModelIdealCond_2 G'
/-- 规定条件 MvPolyCardCond_22 G'。 -/ def ModelCondCond_6 : Prop := ∀ G G', ClosedCondDimCond 1 G G' → ChainValid G CardAbs.ColumnAxioms → ChainValid G ModelIdealCond_2 → MvPolyCardCond_22 G'
/-- 规定条件 MvPolyCardCond_25 G'。 -/ def ModelCondCond_8 : Prop := ∀ G G', ClosedCondDimCond 2 G G' → NumFieldCardCond_2 G → MvPolyCardCond_22 G → MvPolyCardCond_25 G'
/-- 规定条件 ArithAllDegreesFormCond_8 G'。 -/ def ModelCondCond_4 : Prop := ∀ G G', ClosedCondDimCond 1 G G' → ChainValid G CardAbs.ColumnAxioms → ChainValid G MvPolyCardCond_25 → ArithAllDegreesFormCond_8 G'
/-- 证明条件 ArithAllDegreesFormCond_8。 -/ theorem vojtaBoundBlockSize (bGt : ValCondJumpCond) (base : ValCondBaseBoundCond) (next : LiftCardCondCond) (size : CardCondCond_4) (gate : CardCondCond_3)
    (step : ModelCondCond_6) (algebraicIndependentGtIdeal : ModelCondCond_8) (sumProductAndManyTerms : ModelCondCond_4) {B blockSize : ℕ → ℕ}
    (maxAux_9 : CardCond_5 B) (pass : BlockSizeCardCond blockSize) : ArithAllDegreesFormCond_8 (vojtaBound B blockSize) := by
  obtain ⟨h₀, hc⟩ := base B blockSize maxAux_9 pass
  unfold vojtaBound
  generalize baseBound B blockSize = G at h₀ hc
  have up : ∀ i j, ClosedCondDimCond i G (jump^[i + j] G) := (bGt _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, ValH (jump^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (bGt _ ih).2.2.1
  have mid : ∀ i j, ClosedCondDimCond j (jump^[i] G) (jump^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : MvPolyCardCond_22 (jump^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : NumFieldCardCond_2 (jump^[4] G) := next _ _ ((bGt _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  exact sumProductAndManyTerms _ _ (mid 6 1) (fun _ h => size _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => algebraicIndependentGtIdeal _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs
/-- 规定 Computable 的适用条件。 -/ def BlockSizeComputableCond_3 : Prop := ComputableJumpCond → ∀ B blockSize : ℕ → ℕ, Computable B → Computable blockSize →
  ArithAllDegreesFormCond_8 (vojtaBound B blockSize) → Computable (vojtaBound B blockSize) ∧ IsWeightedHomogLogHeightTheory.ComputableCond
/-- 规定条件 PairCond_4。 -/ def PairCondCond_6 : Prop := ∀ e C, AbcStatementPairCond e C → PairCond_4
/-- 规定条件 MvPolyIsHomogCond_15。 -/ def ArithEffectiveFormCond_24 : Prop := ∀ e K, UnivGcdCond_2 e K → MvPolyIsHomogCond_15
end Arithmetic.V.EffectiveForm
end
end

/- P.M70309 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.PrimeCharPCond
open AbcStatement NumberField MvPolynomial Module
/-- 要求存在 ℓ 等，使所列约束同时成立。 -/ def CutWt : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F] [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), AevalPderivCond T ρ x →
  map (algebraMap R F) μ ≠ 0 → aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), ℓ.length ≤ μ.totalDegree ∧
    AevalPderivCond (T.erase j) (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x
/-- 规定所列各项基数条件。 -/ def GenElim (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : MvPIsLeft σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, BddDegA g (ρ i)) → S.CardAbs g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), Tangent ρ x v → S.RelativeAt c (x ∘ .inl) → LogDiscrCond g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Exceptional (G g) (x ∘ .inl) ∨ ∃ (S' : MvPIsLeft σ) (c' : S'.γ → F), S'.CardAbs (G g) ∧ S'.RelativeAt c' (x ∘ .inl) ∧
          (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card
/-- 规定条件 LiftCardCondCond。 -/ def CutOutInWeightCond_3 : Prop := CutWt → LiftCardCondCond
/-- 规定条件 GenElim G'。 -/ def AbcStatementRelativeInequalityAt_2 : Prop := ∀ G G', ClosedCondDimCond 1 G G' → NumFieldCardCond_2 G → MvPolyCardCond_22 G → GenElim G'
/-- 规定条件 MvPolyCardCond_25 G'。 -/ def LiftCondLiftCond : Prop := ∀ G G', ClosedCondDimCond 1 G G' → GenElim G → MvPolyCardCond_25 G'
/-- 证明条件 ModelCondCond_8。 -/ theorem stepFinal (bGt : ValCondJumpCond) (level : AbcStatementRelativeInequalityAt_2) (final : LiftCondLiftCond) : ModelCondCond_8 :=
  fun G _ h next step => final _ _ ((bGt G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2
    (level G _ ⟨h.1, fun _ => le_rfl⟩ next step)
end Arithmetic.V.EffectiveForm.PrimeCharPCond
end
end

/- P.M48614 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.MatFld
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.V.DegreeOneTransfer
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Fintype (card)
variable (G : ℕ → ℕ)
/-- 规定 BddDegA g 𝒜.D 等条件。 -/ def BddDegreeCond_2 (g : ℕ) {γ ι ζ φ : Type} (𝒜 : UniformlyEncardCond γ ι ζ φ) : Prop :=
  BddDegA g 𝒜.D ∧ NatDegreeBddDegreeCond g 𝒜.W ∧ (∀ f i, NatDegreeBddDegreeCond g (𝒜.z f i)) ∧ ∀ f, NatDegreeBddDegreeCond g (𝒜.β f)
/-- 规定 MvPolyAevalCond_2 的适用条件。 -/ def NumFieldInfinitePlaceCond_3 {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C r ρ : ℝ) :
    Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → AevalCond_2 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → derivationAux_2 c t 𝒜.D ≠ 0 → evalDerivation c t ϑ 𝒜.W = 0 → (∀ f, evalDerivation c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (evalDerivation c t ϑ (𝒜.z (b w) i) / derivationAux_2 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (evalDerivation c t ϑ (𝒜.z (a v) i) / derivationAux_2 c t 𝒜.D) ≤ 1) →
      δ * J ≤ infinitePlaceMult_2 (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D) a b →
      MvPolyAevalCond_2 e (r * J) fun l => t (.inl l)
/-- 要求存在 ρ 使 1 ≤ G g * ρ。 -/ def IdealMvPolyCond_22 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.CharZeroMvPolyCond_2 I →
    𝒜.AlgebraMapRedCond I n k e → n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g → BddDegreeCond_2 g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ NumFieldInfinitePlaceCond_3 𝒜 I d e δ C r ρ
/-- 要求存在满足所列约束的 t。 -/ def PrimeCharPCond_23 : Prop := ∀ n N : ℕ, 0 < n → ∃ t ≤ G (n + N), ∀ k κ a : ℕ, ∃ E k' : ℕ,
  E + k' ≤ G (n + N + k + κ + a) ∧ ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → aevalEqInl p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  MvPDen p K n den num e u τ γ κ k → SubmodDenCond p K n den num e u τ (a * γ + t₀ * t) a a κ E k'
/-- 要求存在 ρ 使 1 ≤ G g * ρ。 -/ def DenMvPolyCond_5 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E g : ℕ) (r : ℝ),
  0 < n → n + k + d + a + a' + κ + E + card γ + card α + card β + card σ ≤ g → BddDegA g den →
  (∀ l, BddDegA g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumFieldDenMvPolyCofData den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ a * intHt (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResGeo.PFC p),
      aevalEqInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      SubmodDenCond p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    MvPolyIsHomogCond_5 κ (r * J) fun i => z (.inl (e i))
/-- 要求存在 ρ 使 1 ≤ G g * ρ。 -/ def DenMvPolyCond_7 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g → BddDegA g den →
  (∀ l, BddDegA g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumFieldDenMvPolyCofData den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤ intHt (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResGeo.PFC p),
      MvPDen p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    MvPolyIsHomogCond_5 κ (r * J) fun i => z (.inl (e i))
/-- 要求存在满足条件的实数 ρ。 -/ def CardNumFieldCond_10 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ G (d + card ι + card κ + n + s + k) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    logDiscr F ≤ ρ * J → (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, varLocalHeight ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (intHt (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → intHt M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))) ∧
      ∀ Q ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResGeo.PFC p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, grpOver p _ _ (X (u j, i))) ^ g j) s,
        ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0
/-- 要求存在满足所列约束的 k。 -/ def PrimeSubmodCond_7 : Prop := ∀ (d a c : ℕ) (Γ : Fin d → ℕ), ∃ k ≤ G (d + a + c + ∑ i, Γ i),
  ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (n : ℕ)
  (I : Submodule K (MatCoeffCarrier K n ι)) (g : MatCoeffCarrier K n ι) (h ℓ t w v : Fin d → MatCoeffCarrier K n ι), g ∈ smDep p _ K 1 c →
  (∀ i, h i ∈ smDep p _ K 1 c ∧ ℓ i ∈ smDep p _ K 1 c ∧ t i ∈ smDep p _ K 1 c ∧ w i ∈ smDep p _ K 1 c ∧ v i ∈ smDep p _ K 1 c ∧
    ℓ i - (t i * h i + w i * v i) ∈ I) →
  let F : ℕ → MatCoeffCarrier K n ι := fun j => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ i ^ (a + Γ i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ Γ i else h i ^ a
  ∀ j : Fin d, F (j + 1) ∈ smDep p _ K 1 k ∧
    F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ Γ j} ⊔ I ⊔ Submodule.span K {F j}) * smDep p _ K 1 k
/-- 要求存在 C 使 C ≤ G (d + card μ)。 -/ def CardNumFieldCond_4 : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ, C ≤ G (d + card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, varLocalHeight (y i) ≤ Y) → L + Y + C * logDiscr F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, varLocalHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      varLocalHeight (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * logDiscr F ∧
      varLocalHeight (t b) ≤ 2 * Real.log w ∧ varLocalHeight (v b i) ≤ 2 * Real.log w
/-- 规定所列各项高度条件。 -/ def MvPolyBddDegreeCond_2 : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) (g : ℕ), BddDegA g f →
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ g) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ j, varLocalHeight (c j) ≤ L) →
    (∀ a, varLocalHeight ((specialize c f).coeff a) ≤ G g * L) ∧ ∀ x : α → 𝓞 F, (∀ l, varLocalHeight (x l) ≤ L) → varLocalHeight (derivationAux_2 c x f) ≤ G g * L
/-- 要求存在 y 使 (m : 𝓞 F) ∣ x - y。 -/ def NumFieldFinrankCond_36 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (m : ℤ), m ≠ 0 →
  ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ varLocalHeight y ≤ intHt m + G (finrank ℚ F) * logDiscr F
/-- 要求存在满足所列约束的 c₀。 -/ def PrimeDenCond : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ ≤ G (d + N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ → ℕ, ∀ k' ≥ G (d + N + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j),
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : ArithCarrier_2 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, SubmodDenCond p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + Γ i) * s + Γ i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : Pt p (ArithCarrier_2 α β μ × Fin d) K,
      (∀ Q ∈ null (ι := ArithCarrier_2 α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C) (fun l => aevalId p (fun _ : ArithCarrier_2 α β μ × Fin d => n) K (l, q.2))
          (mvPolyAux_28 (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, grpOver p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else Γ (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0
/-- 要求存在满足所列约束的 N。 -/ def CardNumFieldCond : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A g : ℕ) (C : ℝ), card ζ + card φ + d + A ≤ g →
  C ≤ g → ∃ N ≤ G g,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), logDiscr F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ varLocalHeight (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ varLocalHeight (w f s i) ≤ ν) ∧
      (∀ f, varLocalHeight (y f) ≤ ν' ∧ varLocalHeight (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ varLocalHeight U ≤ N * J ∧ M ≠ 0 ∧
      varLocalHeight M ≤ N * logDiscr F ∧ varLocalHeight μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + infinitePlaceMult_2 β a b ≤ intHt (Algebra.norm ℤ U) + N * logDiscr F
/-- 要求存在 den 等，使所列约束同时成立。 -/ def NatDegreeCardCond : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCond γ ι ζ φ) (A e g : ℕ),
  𝒜.W.natDegree = 1 → A + e + card ζ + card φ ≤ g → BddDegreeCond_2 g 𝒜 →
  ∃ den cof num, BddDegA (G g) den ∧ BddDegA (G g) cof ∧ (∀ l, BddDegA (G g) (num l)) ∧ XEqGetCond 𝒜 A e den cof num
/-- 规定 MvPDen 的适用条件。 -/ def DenCofCond_3 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 → XEqGetCond 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → BddDegreeCond_2 g 𝒜 → BddDegA g den → BddDegA g cof →
  (∀ l, BddDegA g (num l)) → ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (ResGeo.PFC p))
    (c : γ → WittVector p (ResGeo.PFC p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → MatCoeffCarrier (ResGeo.PFC p) n σ) (R : Fin m → φ → MatCoeffCarrier (ResGeo.PFC p) n ζ)
      (h : MvPolynomial σ (ResGeo.PFC p)), h ≠ 0 → h.totalDegree ≤ e → grpOver p _ _ h = ∑ i, A i * Q i →
    (∀ i, A i ∈ smDep p _ _ 1 k ∧ ∀ f, R i f ∈ smDep p _ _ 1 k ∧ 𝒜.FpDual p n c f (Q i) (R i f)) →
    ∀ (τ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (LeadInlCarrier.polynomialMvPoly_5 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g, MvPDen p _ n (specialize c' den) (fun l => specialize c' (num l)) LeadInlCarrier.isOfFinOrderEqValEq (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''
/-- 规定条件 CardNumFieldCond_10 G'。 -/ def LiftSubmodMatrixCond_2 : Prop := ∀ G G', Lift G G' → CardCond_16 G → CardNumFieldCond_10 G'
/-- 规定条件 PrimeSubmodCond_7 G'。 -/ def LiftSubmodMatrixCond_3 : Prop := ∀ G G', Lift G G' → PrimeSubmodCond_7 G'
/-- 规定条件 PrimeDenCond G'。 -/ def EffectiveFormLiftCond_6 : Prop := BallEtaleSizedIteratesData → ∀ G G', Lift G G' → PrimeSubmodCond_7 G → PrimeDenCond G'
/-- 规定条件 MvPolyBddDegreeCond_2 G'。 -/ def LiftSubmodMatrixCond : Prop := ∀ G G', Lift G G' → MvPolyBddDegreeCond_2 G'
/-- 规定 NumFieldFinrankCond_36 的适用条件。 -/ def SubmodMatrixCoreCond_4 : Prop := submoduleMatrix.Core.AddSubgroupMatrixCond_5 → ∀ G G', Lift G G' →
  NumFieldFinrankCond_36 G' ∧ CardNumFieldCond_4 G'
/-- 规定条件 DenMvPolyCond_5 G'。 -/ def EffectiveFormLiftCond_7 : Prop := NumFieldIdealCond → ∀ G G', ClosedCondDimCond 1 G G' → CardNumFieldCond_10 G → PrimeDenCond G →
  CardNumFieldCond_4 G → MvPolyBddDegreeCond_2 G → DenMvPolyCond_5 G'
/-- 规定条件 PrimeCharPCond_23 G'。 -/ def LiftCond_84 : Prop := BallEtaleSizedIteratesData → ∀ G G', Lift G G' → PrimeCharPCond_23 G'
/-- 规定条件 DenMvPolyCond_7 G'。 -/ def LiftCond_15 : Prop := ∀ G G', Lift G G' → PrimeCharPCond_23 G → MvPolyBddDegreeCond_2 G → DenMvPolyCond_5 G →
  DenMvPolyCond_7 G'
/-- 规定条件 CardNumFieldCond G'。 -/ def EffectiveFormLiftCond_2 : Prop := NumFieldIdealCond → NumFieldLogCond_2 → ∀ G G', Lift G G' → NumFieldFinrankCond_36 G → CardNumFieldCond G'
/-- 规定条件 NatDegreeCardCond G'。 -/ def LiftCond_125 : Prop := ∀ G G', Lift G G' → NatDegreeCardCond G'
/-- 规定条件 DenCofCond_3 G'。 -/ def LiftCond_72 : Prop := BallEtaleSizedIteratesData → ∀ G G', Lift G G' → MvPolyBddDegreeCond_2 G → DenCofCond_3 G'
/-- 规定条件 IdealMvPolyCond_22 G' (· = 1)。 -/ def EffectiveFormLiftCond : Prop := NumFieldLogCond_2 → ∀ G G', Lift G G' → DenMvPolyCond_7 G → CardNumFieldCond G →
  NatDegreeCardCond G → DenCofCond_3 G → MvPolyBddDegreeCond_2 G → NumFieldQuotOfSizeCond G → IdealMvPolyCond_22 G' (· = 1)
end Arithmetic.V.EffectiveForm.MatFld
end
end

/- P.M10496 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.MatFld
open NumberField Module AbcStatement Height Arithmetic.V.DegreeOneTransfer
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Fintype (card)
open Arithmetic.V.DegreeOneTransfer.SpanMulSpanPosLogApplyTheory Arithmetic.V.DegreeOneTransfer.BotMulMemSpanSingletonMulTheory Arithmetic.V.DegreeOneTransfer.HnGeCiSupConstTheory
  Arithmetic.V.DegreeOneTransfer.LogInvLogDivTheory
/-- 证明 hCardEqBy_16 ≤ N 等条件。 -/ private theorem mulLeMulMulNonnegLe {d k p c A twoAux_12 H N hCardEqBy_16 twoAux_11 twoAux_10 cUA cg twoAux countableMvPolynomial cF : ℝ}
    (hd0Aux : 0 ≤ d) (hk0Aux : 0 ≤ k) (hp0 : 0 ≤ p) (hc0 : 0 ≤ c) (hA0Aux : 0 ≤ A) (exp149 : 1 ≤ H)
    (isIntegralAux_187 : d ≤ H) (hkH : k ≤ H) (hPLeSqrt : p ≤ H) (hCLeH : c ≤ H) (hComputableGt_2 : A ≤ H) (hHBound_4 : |twoAux_12| ≤ H)
    (hN : 1000 * H ^ 5 ≤ N) (hAddEq_25 : hCardEqBy_16 = d * c + d * k * c + 2 * d)
    (hAddEq_166 : twoAux_11 = 6 * d + 4 * A * d + 2 * d * c + 2 * p)
    (hAddEq_135 : twoAux_10 = d * p * c + p + twoAux_11 + A * hCardEqBy_16 + d * c) (hcU : cUA = twoAux_10 + 2 * d)
    (hcg : cg = d * twoAux_10 + |twoAux_12|) (hPowEq_49 : twoAux = 2 * d ^ 2 + 2 * d + cg + (1 + p))
    (hcM : countableMvPolynomial = 2 * d ^ 2) (hcF : cF = 2 * d ^ 2 * (3 + 2 * A + A * p) + d) :
    hCardEqBy_16 ≤ N ∧ twoAux_11 ≤ N ∧ cUA ≤ N ∧ cg ≤ N ∧ twoAux ≤ N ∧ countableMvPolynomial ≤ N ∧ cF ≤ N := by
  have H0 : 0 ≤ H := by linarith
  have hdc := mul_le_mul isIntegralAux_187 hCLeH hc0 H0
  have hdk := mul_le_mul isIntegralAux_187 hkH hk0Aux H0
  have hMulLeMulEq_12 := mul_le_mul hdk hCLeH hc0 (mul_nonneg H0 H0)
  have hdpImpl := mul_le_mul isIntegralAux_187 hPLeSqrt hp0 H0
  have hMulLeMulEq_7 := mul_le_mul hdpImpl hCLeH hc0 (mul_nonneg H0 H0)
  have gam_3 := mul_le_mul hComputableGt_2 isIntegralAux_187 hd0Aux H0
  have hLamMembership := mul_le_mul hComputableGt_2 hPLeSqrt hp0 H0
  have hdd := mul_le_mul isIntegralAux_187 isIntegralAux_187 hd0Aux H0
  have hMulNonnegEq_16 := mul_nonneg hd0Aux hc0
  have hMulNonnegEq_29 := mul_nonneg (mul_nonneg hd0Aux hk0Aux) hc0
  have hMulNonnegEq_25 := mul_nonneg (mul_nonneg hd0Aux hp0) hc0
  have hMulNonnegEq_23 := mul_nonneg hA0Aux hd0Aux
  have hAddEq_317 : hCardEqBy_16 ≤ H * H + H * H * H + 2 * H := by rw [hAddEq_25]; linarith
  have hAbsNorm_5 : 0 ≤ hCardEqBy_16 := by rw [hAddEq_25]; linarith
  have hAbsNorm_7 : 0 ≤ twoAux_11 := by rw [hAddEq_166]; linarith
  have hMulLeMulEq_14 := mul_le_mul hComputableGt_2 hAddEq_317 hAbsNorm_5 H0
  have hAddBound_49 : twoAux_10 ≤ H * H * H + H + (8 * H + 6 * (H * H)) + H * (H * H + H * H * H + 2 * H) +
      H * H := by rw [hAddEq_135, hAddEq_166] at *; linarith
  have hAbsNorm_6 : 0 ≤ twoAux_10 := by rw [hAddEq_135]; nlinarith
  have hMulLeMulEq_17 := mul_le_mul isIntegralAux_187 hAddBound_49 hAbsNorm_6 H0
  have hF : 3 + 2 * A + A * p ≤ 3 + 2 * H + H * H := by linarith
  have hdd' : d ^ 2 ≤ H * H := by rw [sq]; exact hdd
  have hHcoordEachEq := mul_le_mul hdd' hF (by positivity) (mul_nonneg H0 H0)
  have h1 : 1 ≤ H ^ 5 := one_le_pow₀ exp149
  have h2 : H ≤ H ^ 5 := by simpa using pow_le_pow_right₀ exp149 (show 1 ≤ 5 by norm_num)
  have h3 : H ^ 2 ≤ H ^ 5 := pow_le_pow_right₀ exp149 (by norm_num)
  have h4 : H ^ 3 ≤ H ^ 5 := pow_le_pow_right₀ exp149 (by norm_num)
  have h5 : H ^ 4 ≤ H ^ 5 := pow_le_pow_right₀ exp149 (by norm_num)
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcU]; linarith
  · rw [hcg]; linarith
  · rw [hPowEq_49, hcg, sq]; linarith
  · rw [hcM, sq]; linarith
  · rw [hcF]; linarith
/-- 选取 n 等，使所列约束同时成立。 -/ theorem mulDistinct_2 (hH : NumFieldMaxCond) (hP : NumFieldIdealCond) (hCD : NumFieldLogCond_2)
    {ζ φ : Type} [Fintype ζ] [Fintype φ] (d A N : ℕ) (C twoAux_12 H : ℝ)
    (carrierAux_35 : ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : 𝓞 F) (m : ℤ),
      m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ varLocalHeight y ≤ intHt m + twoAux_12 * logDiscr F)
    (exp149 : 1 ≤ H) (isIntegralAux_187 : (d : ℝ) ≤ H) (cardAux_140 : (card ζ : ℝ) ≤ H) (cardAux_141 : (card φ : ℝ) ≤ H)
    (hComputableGt_2 : (A : ℝ) ≤ H) (hCLeH_2 : C ≤ H) (hHBound_4 : |twoAux_12| ≤ H) (hN : 1000 * H ^ 5 ≤ N) :
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    logDiscr F ≤ J → (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) →
    (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) → (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ varLocalHeight (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f i ∧ varLocalHeight (w f s i) ≤ ν) ∧
      (∀ f, varLocalHeight (y f) ≤ ν' ∧ varLocalHeight (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧
      varLocalHeight U ≤ N * J ∧ M ≠ 0 ∧ varLocalHeight M ≤ N * logDiscr F ∧ varLocalHeight μ ≤ N * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + infinitePlaceMult_2 β a b ≤ intHt (Algebra.norm ℤ U) + N * logDiscr F := by
  classical
  obtain ⟨k, hk⟩ : ∃ x : ℝ, x = Fintype.card ζ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ x : ℝ, x = Fintype.card φ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  obtain ⟨hCardEqBy_16, hAddEq_25⟩ : ∃ x : ℝ, x = d * c + d * k * c + 2 * d := ⟨_, rfl⟩
  obtain ⟨twoAux_11, hAddEq_166⟩ : ∃ x : ℝ, x = 6 * d + 4 * A * d + 2 * d * c + 2 * p := ⟨_, rfl⟩
  obtain ⟨twoAux_10, hAddEq_135⟩ : ∃ x : ℝ, x = d * p * c + p + twoAux_11 + A * hCardEqBy_16 + d * c := ⟨_, rfl⟩
  obtain ⟨cUA, hcU⟩ : ∃ x : ℝ, x = twoAux_10 + 2 * d := ⟨_, rfl⟩
  obtain ⟨cg, hcg⟩ : ∃ x : ℝ, x = d * twoAux_10 + |twoAux_12| := ⟨_, rfl⟩
  obtain ⟨twoAux, hPowEq_49⟩ : ∃ x : ℝ, x = 2 * d ^ 2 + 2 * d + cg + (1 + p) := ⟨_, rfl⟩
  obtain ⟨countableMvPolynomial, hcM⟩ : ∃ x : ℝ, x = 2 * d ^ 2 := ⟨_, rfl⟩
  obtain ⟨cF, hcF⟩ : ∃ x : ℝ, x = 2 * d ^ 2 * (3 + 2 * A + A * p) + d := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := by linarith
  obtain ⟨hByEq_111, hCastNonneg, hNUImpl, hUnivGtGood_2, hMulEqLeMulOfOneLeLeft_9, hNM, hNF⟩ := mulLeMulMulNonnegLe (Nat.cast_nonneg d)
    (by rw [hk]; positivity) (by rw [hp]; positivity) (by rw [hc]; exact le_max_right _ _)
    (Nat.cast_nonneg A) exp149 isIntegralAux_187 (hk ▸ cardAux_140) (hp ▸ cardAux_141) (by rw [hc]; exact max_le hCLeH_2 hH0) hComputableGt_2 hHBound_4
    hN hAddEq_25 hAddEq_166 hAddEq_135 hcU hcg hPowEq_49 hcM hcF
  clear exp149 cardAux_140 cardAux_141 hComputableGt_2 hCLeH_2 hHBound_4 hN hH0
  intro F _ _ hd J z β a b hJA hz hβ hzb hza
  subst hd
  have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hDPos : (0 : ℝ) < finrank ℚ F := by linarith
  have hl1Aux : 1 ≤ logDiscr F := (hH F).1
  have hJ1 : 1 ≤ J := hl1Aux.trans hJA
  have hJ0Aux : 0 ≤ J := by linarith
  have hc0 : 0 ≤ c := by rw [hc]; exact le_max_right _ _
  have hCc : C ≤ c := by rw [hc]; exact le_max_left _ _
  have hk0Aux : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have : Nonempty φ := ⟨a v₀⟩
  have hp1 : 1 ≤ p := by rw [hp]; exact_mod_cast Fintype.card_pos
  have hA0Aux : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = 2 * finrank ℚ F * logDiscr F := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ x : ℝ, x = finrank ℚ F * c * J := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = B + finrank ℚ F * k * c * J := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = 2 * δ + 2 * A * δ + 2 * B + Real.log (2 * Fintype.card φ) :=
    ⟨_, rfl⟩
  have hValueNonneg : 0 ≤ δ := by rw [hδ]; exact mul_nonneg (by positivity) (by linarith)
  have hFinrankEqBy_9 : δ ≤ 2 * finrank ℚ F * J := by
    rw [hδ]; exact mul_le_mul_of_nonneg_left hJA (by positivity)
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (mul_nonneg (by positivity) hc0) hJ0Aux
  have hTB : 0 ≤ T - B := by rw [hT]; ring_nf; positivity
  have hLogEqLogNonneg_76 : 0 ≤ Real.log (2 * Fintype.card φ) := Real.log_nonneg (by rw [← hp]; linarith)
  have hLogEqBy_145 : Real.log (2 * Fintype.card φ) ≤ 2 * p * J := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * Fintype.card φ by rw [← hp]; linarith)
    rw [← hp] at h ⊢
    have := mul_le_mul_of_nonneg_left hJ1 (by linarith : (0 : ℝ) ≤ 2 * p)
    linarith
  have hY0Aux : 0 ≤ Y := by rw [hY]; positivity
  have hRkE : ∀ x : F, ht x ≤ c * J → ∀ v : InfinitePlace F, v x ≤ Real.exp B ∧ v x⁻¹ ≤ Real.exp B :=
    fun x hx v => by
      have h1 : (finrank ℚ F : ℝ) * ht x ≤ B := by
        rw [hB, mul_assoc]; exact mul_le_mul_of_nonneg_left hx (by positivity)
      exact ⟨(expBound_73 v x).trans (Real.exp_le_exp.mpr h1),
        (expBound_47 v x).trans (Real.exp_le_exp.mpr h1)⟩
  have hCStrictBound : ∀ f, ht (β f) ≤ c * J := fun f => (hβ f).2.trans (mul_le_mul_of_nonneg_right hCc hJ0Aux)
  have hzcImpl : ∀ f i, ht (z f i) ≤ c * J := fun f i =>
    (hz f i).trans (mul_le_mul_of_nonneg_right hCc hJ0Aux)
  have hValDistinct_3 : ∀ (v : InfinitePlace F) f, v (β f) ≤ Real.exp B := fun v f => (hRkE _ (hCStrictBound f) v).1
  have hExpEq_67 : ∀ (v : InfinitePlace F) f, v (β f)⁻¹ ≤ Real.exp B := fun v f => (hRkE _ (hCStrictBound f) v).2
  have hValEqOne_3 : ∀ (v : InfinitePlace F) f i, v (z f i) ≤ Real.exp B := fun v f i =>
    (hRkE _ (hzcImpl f i) v).1
  have hSumEqFinrank : ∀ f, ∑ i, ht (z f i) ≤ k * (c * J) := fun f => by
    calc ∑ i, ht (z f i) ≤ ∑ _i : ζ, c * J := Finset.sum_le_sum fun i _ => hzcImpl f i
      _ = k * (c * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
  obtain ⟨E, houseAux_13, hE0, hLogEqBy_93, hInrEq_7⟩ := hCD F φ (fun f => (β f)⁻¹)
  have hEF : (E : F) ≠ 0 := by exact_mod_cast hE0.ne'
  have hUnfoldEq_17 : ∀ x : F, ht x⁻¹ = ht x := fun x => by unfold ht; rw [logHeight₁_inv]
  have hLog20 : Real.log E ≤ finrank ℚ F * (p * (c * J)) := by
    refine hLogEqBy_93.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∑ f, ht (β f)⁻¹ ≤ ∑ _f : φ, c * J :=
          Finset.sum_le_sum fun f _ => by rw [hUnfoldEq_17]; exact hCStrictBound f
      _ = p * (c * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
  have hLogEqLogNatCastNonneg_9 : 0 ≤ Real.log E := Real.log_nonneg (by exact_mod_cast hE0)
  choose I hI0 idealEq_148 hIm using fun f => idealEq_18 hH hCD (z f)
  have hLogEqBy_131 : ∀ f, (1 : ℝ) ≤ Ideal.absNorm (I f) := fun f => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI0 f)
  have hLogEq_203 : ∀ f, Real.log (Ideal.absNorm (I f)) ≤ finrank ℚ F * (finrank ℚ F * k * c * J) :=
    fun f => by
      calc _ ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z f i) := idealEq_148 f
        _ ≤ (finrank ℚ F : ℝ) ^ 2 * (k * (c * J)) :=
            mul_le_mul_of_nonneg_left (hSumEqFinrank f) (by positivity)
        _ = _ := by ring
  have hIT : ∀ f, Real.log (Ideal.absNorm (I f)) / finrank ℚ F ≤ T - B := fun f => by
    rw [div_le_iff₀ hDPos, hT]; linarith [hLogEq_203 f]
  choose n' absNormAux_8 hByEq_141 absNormAux_4 using fun f => uNeInfinitePlace_2 hP (I f) (hI0 f)
    (fun _ => Real.log (Ideal.absNorm (I f)) / finrank ℚ F)
    (le_of_eq (by rw [infinitePlaceEqFinrank_2]; field_simp))
  choose m hm0 hm hmN using fun f => hIm f (n' f) (absNormAux_8 f)
  choose n hnI hn0Aux hnb using fun f => uNeInfinitePlace_2 hP (I f) (hI0 f)
    (fun v => if a v = f then T else T - B) (by
      calc Real.log (Ideal.absNorm (I f)) ≤ finrank ℚ F * (finrank ℚ F * k * c * J) := hLogEq_203 f
        _ = ∑ v : InfinitePlace F, (v.mult : ℝ) * (T - B) := by rw [infinitePlaceEqFinrank_2, hT]; ring
        _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (if a v = f then T else T - B) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by split_ifs <;> linarith)
            (Nat.cast_nonneg _))
  choose mt hSubNeNormPosIff hmt absNormAux_6 using fun f => hIm f (n f) (hnI f)
  choose y hyI hy0 hyb using fun f => uNeInfinitePlace_2 hP (⊤ : Ideal (𝓞 F)) top_ne_bot
    (fun v => if a v = f then Y else 0) (by
      rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
      exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> linarith))
  have hExpEq_28 : ∀ v : InfinitePlace F, Real.exp (T - δ) ≤ v (n (a v) : F) := fun v => by
    have h := (hnb (a v) v).1; rw [← hδ] at h; simpa using h
  have hExpEq_40 : ∀ (v : InfinitePlace F) f, v (n f : F) ≤ Real.exp (T + δ) := fun v f => by
    have h := (hnb f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    split_ifs <;> linarith
  have hExpEq_24 : ∀ (v : InfinitePlace F) f, a v ≠ f → v (n f : F) ≤ Real.exp (T - B + δ) :=
      fun v f hf => by
    have h := (hnb f v).2; rw [← hδ] at h; simpa [hf] using h
  have hSumBound_4 : ∀ v : InfinitePlace F, Real.exp (Y - δ) ≤ v (y (a v) : F) := fun v => by
    have h := (hyb (a v) v).1; rw [← hδ] at h; simpa using h
  have hExpEq_63 : ∀ (v : InfinitePlace F) f, v (y f : F) ≤ Real.exp (Y + δ) := fun v f => by
    have h := (hyb f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    split_ifs <;> linarith
  have hFinSuccEquivEqBy : ∀ (v : InfinitePlace F) f, f ≠ a v → v (y f : F) ≤ Real.exp δ := fun v f hf => by
    have h := (hyb f v).2; rw [← hδ] at h; simpa [Ne.symm hf] using h
  have hExpEq_52 : ∀ (v : InfinitePlace F) f, v (n' f : F) ≤ Real.exp (T - B + δ) := fun v f => by
    have h := (absNormAux_4 f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    linarith [hIT f]
  obtain ⟨Θ, hΘ⟩ : ∃ x : F, x = ∑ f, (y f : F) * (n f : F) ^ A / β f := ⟨_, rfl⟩
  have hValuePos_47 : ∀ v : InfinitePlace F, 0 < v Θ ∧
      Y - δ + A * (T - δ) - Real.log 2 ≤ Real.log (v Θ) + Real.log (v (β (a v))) := fun v => by
    rw [hΘ]
    exact logPos_17 A (fun f => (y f : F)) (fun f => (n f : F)) β v (a v) Y T δ B
      (fun f => (hβ f).1)
      (hSumBound_4 v) (hExpEq_28 v) (fun f hf => hFinSuccEquivEqBy v f hf) (hExpEq_40 v) (fun f => hValDistinct_3 v f)
      (fun f => hExpEq_67 v f) hY
  have hFrame4 : Θ ≠ 0 := fun h => by
    have h1 := (hValuePos_47 v₀).1; rw [h, map_zero] at h1; exact lt_irrefl _ h1
  have hp0 : (0 : ℝ) < p := by linarith
  have hInfinitePlace_13 : ∀ v : InfinitePlace F,
      v Θ ≤ Real.exp (Real.log p + (Y + δ) + A * (T + δ) + B) := fun v => by
    rw [hΘ]
    calc v (∑ f, (y f : F) * (n f : F) ^ A / β f) ≤ ∑ f, v ((y f : F) * (n f : F) ^ A / β f) :=
          v.1.sum_le _ _
      _ ≤ ∑ _f : φ, Real.exp (Y + δ) * Real.exp (T + δ) ^ A * Real.exp B :=
          Finset.sum_le_sum fun f _ => by
          rw [map_div₀, map_mul, map_pow, div_eq_mul_inv, ← map_inv₀]
          exact mul_le_mul (mul_le_mul (hExpEq_63 v f) (pow_le_pow_left₀ (apply_nonneg _ _) (hExpEq_40 v f) A)
            (pow_nonneg (apply_nonneg _ _) _) (Real.exp_pos _).le) (hExpEq_67 v f) (apply_nonneg _ _)
            (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hp]
          simp only [Real.exp_add, Real.exp_log hp0, Real.exp_nat_mul]
          ring
  have hInfinitePlace_9 : ∀ v : InfinitePlace F,
      Real.exp (Y - δ + A * (T - δ) - Real.log 2 - B) ≤ v Θ := fun v => by
    have h := (hValuePos_47 v).2
    have h2 : Real.log (v (β (a v))) ≤ B := by
      rw [Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr (hβ (a v)).1)]; exact hValDistinct_3 v (a v)
    rw [← Real.exp_log (hValuePos_47 v).1]
    exact Real.exp_le_exp.mpr (by linarith)
  have hMulEq_203 : ∀ f, (houseAux_13 f : F) = E * (β f)⁻¹ := fun f => (hInrEq_7 f).1
  obtain ⟨L₀, hnGe⟩ : ∃ x : 𝓞 F, x = ∑ f, y f * n f ^ A * houseAux_13 f := ⟨_, rfl⟩
  have hMulEq_121 : (L₀ : F) = E * Θ := by
    rw [hnGe, hΘ, Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    linear_combination (y f : F) * (n f : F) ^ A * hMulEq_203 f
  obtain ⟨KAux, frAux_2⟩ : ∃ x : φ → 𝓞 F, x = fun f => n' f ^ A * houseAux_13 f := ⟨_, rfl⟩
  have hPowEq_370 : ∀ f, (KAux f : F) = E * (n' f : F) ^ A / β f := fun f => by
    rw [frAux_2]; push_cast
    linear_combination (n' f : F) ^ A * hMulEq_203 f
  have hMulNeZeroDistinct_7 : (L₀ : F) ≠ 0 := by rw [hMulEq_121]; exact mul_ne_zero hEF hFrame4
  have hValueNonneg_87 : L₀ ≠ 0 := fun h => hMulNeZeroDistinct_7 (by rw [h]; simp)
  obtain ⟨mvPEqDet, hLogEqLogNonneg_43, hIdealEq_99, hIdealEq_98⟩ := idealEq_21 L₀ KAux hValueNonneg_87
  have hIdealEqBy_16 : (1 : ℝ) ≤ Ideal.absNorm mvPEqDet := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hLogEqLogNonneg_43)
  obtain ⟨nAux_4, htU⟩ : ∃ x : ℝ, x = Real.log (Ideal.absNorm mvPEqDet) / finrank ℚ F := ⟨_, rfl⟩
  have hFinrankEqLog : (finrank ℚ F : ℝ) * nAux_4 = Real.log (Ideal.absNorm mvPEqDet) := by rw [htU]; field_simp
  have hDivNonnegEq_3 : 0 ≤ nAux_4 := by rw [htU]; exact div_nonneg (Real.log_nonneg hIdealEqBy_16) hDPos.le
  obtain ⟨U, hAbsNorm_8, hU0Aux, hUbImpl⟩ := uNeInfinitePlace_2 hP mvPEqDet hLogEqLogNonneg_43 (fun _ => nAux_4)
    (le_of_eq (by rw [infinitePlaceEqFinrank_2, hFinrankEqLog]))
  obtain ⟨M, g, μ, hM0Aux, hMN, hrel⟩ := hIdealEq_98 U hAbsNorm_8 hU0Aux
  have hNormEqBy_11 : ∀ v : InfinitePlace F, v (U : F) ≤ Real.exp (nAux_4 + δ) := fun v => by
    have h := (hUbImpl v).2; rw [← hδ] at h; exact h
  have hExpEq_12 : ∀ v : InfinitePlace F, Real.exp (nAux_4 - δ) ≤ v (U : F) := fun v => by
    have h := (hUbImpl v).1; rw [← hδ] at h; exact h
  have independentAux_3 : (U : F) ≠ 0 := by exact_mod_cast hU0Aux
  have hInfinitePlaceEq_2 : ∀ v : InfinitePlace F, 0 < v (U : F) := fun v => InfinitePlace.pos_iff.mpr independentAux_3
  have hAbsNorm_2 := normEqInfinitePlace_2 hH hU0Aux
  have hLogEqBy_180 : Real.log (Ideal.absNorm mvPEqDet) - finrank ℚ F * δ ≤ intHt (Algebra.norm ℤ U) := by
    rw [hAbsNorm_2]
    calc Real.log (Ideal.absNorm mvPEqDet) - finrank ℚ F * δ =
          ∑ v : InfinitePlace F, (v.mult : ℝ) * (nAux_4 - δ) := by
          rw [infinitePlaceEqFinrank_2, mul_sub, hFinrankEqLog]
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          ((Real.le_log_iff_exp_le (hInfinitePlaceEq_2 v)).mpr (hExpEq_12 v)) (Nat.cast_nonneg _)
  have hNormEqBy_16 : intHt (Algebra.norm ℤ U) ≤ Real.log (Ideal.absNorm mvPEqDet) + finrank ℚ F * δ := by
    rw [hAbsNorm_2]
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (nAux_4 + δ) := Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (hInfinitePlaceEq_2 v)).mpr (hNormEqBy_11 v))
            (Nat.cast_nonneg _)
      _ = _ := by rw [infinitePlaceEqFinrank_2, mul_add, hFinrankEqLog]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0Aux
  have hLogEq_195 : ∀ q : ℕ, 0 < q → intHt (q : ℤ) = Real.log q := fun q hq => by
    unfold intHt
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hq)]
  have hMeasureLeAdd : Real.log M ≤ finrank ℚ F * δ := by
    have h1 : Real.log M + Real.log (Ideal.absNorm mvPEqDet) = intHt (Algebra.norm ℤ U) := by
      rw [← Real.log_mul (by linarith) (by linarith), ← logEqNorm hU0Aux]
      congr 1; exact_mod_cast hMN
    linarith
  have hLogEq_56 : varLocalHeight (M : 𝓞 F) = Real.log M := by
    rw [← Int.cast_natCast, arithmeticEqLog hH, hLogEq_195 M hM0Aux]
  obtain ⟨m', hm'⟩ : ∃ x : ℤ, x = (Ideal.absNorm (Ideal.span {L₀}) : ℤ) := ⟨_, rfl⟩
  have hIdealDistinct_7 : Ideal.absNorm (Ideal.span {L₀}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hValueNonneg_87
  have hPderivEq : m' ≠ 0 := by rw [hm']; exact_mod_cast hIdealDistinct_7
  choose g' absNormAux_5 absNormAux_7 using fun f => carrierAux_35 F rfl (g f) m' hPderivEq
  choose kkA hkkImpl using absNormAux_5
  obtain ⟨algMapA, hAlgebraMapLeT⟩ : L₀ ∣ (m' : 𝓞 F) := by
    rw [hm', Int.cast_natCast]; exact Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _)
  obtain ⟨μ', hμ'⟩ : ∃ x : 𝓞 F, x = μ + algMapA * ∑ f, kkA f * KAux f := ⟨_, rfl⟩
  have hEvalEq_2 : (M : 𝓞 F) * L₀ = U * (∑ f, g' f * KAux f + μ' * L₀) := by
    have hsum : ∑ f, g f * KAux f = ∑ f, g' f * KAux f + (m' : 𝓞 F) * ∑ f, kkA f * KAux f := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      linear_combination KAux f * hkkImpl f
    rw [hμ']
    linear_combination hrel + U * hsum + U * (∑ f, kkA f * KAux f) * hAlgebraMapLeT
  have hAevalEq_32 : (M : F) * L₀ = U * (∑ f, (g' f : F) * KAux f + μ' * L₀) := by exact_mod_cast hEvalEq_2
  have hLogEqLogNonneg_2 : Real.log p ≤ p * J := by
    have h := Real.log_le_sub_one_of_pos hp0
    have := mul_le_mul_of_nonneg_left hJ1 hp0.le
    linarith
  have real32 : 0 ≤ T + δ := by linarith
  have hPairEqEq : 0 ≤ Y + δ := by linarith
  have hFinrankEqMulLeMulOfNonnegLeft : (A : ℝ) * δ ≤ A * (2 * finrank ℚ F * J) := mul_le_mul_of_nonneg_left hFinrankEqBy_9 hA0Aux
  have hAddEq_86 : T + δ ≤ hCardEqBy_16 * J := by rw [hAddEq_25, hT, hB]; linarith [hFinrankEqBy_9]
  have hAddEq_112 : Y + δ ≤ twoAux_11 * J := by rw [hAddEq_166, hY, hB]; linarith [hFinrankEqBy_9, hFinrankEqMulLeMulOfNonnegLeft, hLogEqBy_145]
  obtain ⟨valueNeZero_21, hLamNonneg_2⟩ :
      ∃ x : ℝ, x = Real.log E + (Real.log p + (Y + δ) + A * (T + δ) + B) := ⟨_, rfl⟩
  have hMulEqBy_70 : valueNeZero_21 ≤ twoAux_10 * J := by
    have h1 : (A : ℝ) * (T + δ) ≤ A * (hCardEqBy_16 * J) := mul_le_mul_of_nonneg_left hAddEq_86 hA0Aux
    rw [hLamNonneg_2, hAddEq_135]; linarith [hLog20, hLogEqLogNonneg_2, hAddEq_112, h1, hB]
  have hByEq_317 : 0 ≤ valueNeZero_21 := by
    have := mul_nonneg hA0Aux real32; rw [hLamNonneg_2]; linarith [Real.log_nonneg hp1]
  have hVolumeBound : ∀ v : InfinitePlace F, v (E : F) ≤ Real.exp (Real.log E) := fun v => by
    have h := expBound_36 hH v ((E : ℤ) : 𝓞 F)
    rw [arithmeticEqLog hH, hLogEq_195 E hE0] at h
    simpa using h
  have hAbsNorm_3 : varLocalHeight L₀ ≤ valueNeZero_21 := lBound_7 hH L₀ hByEq_317 fun v => by
    rw [hMulEq_121, map_mul, hLamNonneg_2, Real.exp_add]
    exact mul_le_mul (hVolumeBound v) (hInfinitePlace_13 v) (apply_nonneg _ _) (Real.exp_pos _).le
  have hLogEqBy_174 : Real.log (Ideal.absNorm (Ideal.span {L₀})) ≤ finrank ℚ F * valueNeZero_21 := by
    rw [logEqNorm hValueNonneg_87]
    exact (normLeFinrank hH L₀).trans (mul_le_mul_of_nonneg_left hAbsNorm_3 hDPos.le)
  have hByEq_155 : nAux_4 ≤ valueNeZero_21 := by
    have h1 : Ideal.absNorm mvPEqDet ≤ Ideal.absNorm (Ideal.span {L₀}) :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hIdealDistinct_7)
        ⟨Ideal.absNorm (Ideal.span (Set.range fun o : Option φ => Option.elim o L₀ KAux)),
          by rw [← hIdealEq_99, mul_comm]⟩
    have h2 : Real.log (Ideal.absNorm mvPEqDet) ≤ Real.log (Ideal.absNorm (Ideal.span {L₀})) :=
      Real.log_le_log (by linarith) (by exact_mod_cast h1)
    rw [htU, div_le_iff₀ hDPos]; linarith
  have hLogEq_25 : varLocalHeight U ≤ cUA * J := by
    have h := lBound_7 hH U (by linarith : 0 ≤ valueNeZero_21 + δ) fun v =>
      (hNormEqBy_11 v).trans (Real.exp_le_exp.mpr (by linarith))
    rw [hcU]; linarith [hMulEqBy_70, hFinrankEqBy_9]
  have hLogEq_192 : intHt m' = Real.log (Ideal.absNorm (Ideal.span {L₀})) := by
    rw [hm']; exact hLogEq_195 _ (Nat.pos_of_ne_zero hIdealDistinct_7)
  have hMulEq_109 : ∀ f, varLocalHeight (g' f) ≤ cg * J := fun f => by
    have h1 := absNormAux_7 f
    have h2 : twoAux_12 * logDiscr F ≤ |twoAux_12| * J :=
      (mul_le_mul_of_nonneg_right (le_abs_self twoAux_12) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hJA (abs_nonneg _))
    have h3 : (finrank ℚ F : ℝ) * valueNeZero_21 ≤ finrank ℚ F * (twoAux_10 * J) :=
      mul_le_mul_of_nonneg_left hMulEqBy_70 hDPos.le
    rw [hLogEq_192] at h1; rw [hcg]; linarith [hLogEqBy_174]
  have hCgNeMapZero : 0 ≤ cg * J := (valueNonneg_133 hH (g' (a v₀))).trans (hMulEq_109 (a v₀))
  have infPlace41 : ∀ (v : InfinitePlace F) f, v ((KAux f : F) / L₀) ≤ 1 := fun v f => by
    have hAevalEqMultiset := (hβ f).1
    rw [hPowEq_370, hMulEq_121]
    have e : E * (n' f : F) ^ A / β f / (E * Θ) = (n' f : F) ^ A * (β f)⁻¹ * Θ⁻¹ := by field_simp
    rw [e, map_mul, map_mul, map_pow, map_inv₀, map_inv₀]
    have h1 : v (n' f : F) ^ A ≤ Real.exp (A * (T - B + δ)) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (apply_nonneg _ _) (hExpEq_52 v f) A
    have h2 : (v (β f))⁻¹ ≤ Real.exp B := by rw [← map_inv₀]; exact hExpEq_67 v f
    have h3 : (v Θ)⁻¹ ≤ Real.exp (-(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
      rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) (hInfinitePlace_9 v)
    have h4 : A * (T - B + δ) + B + -(Y - δ + A * (T - δ) - Real.log 2 - B) ≤ 0 := by
      have hl2Aux : Real.log 2 ≤ Real.log (2 * Fintype.card φ) :=
        Real.log_le_log two_pos (by rw [← hp]; linarith)
      have hAB : 0 ≤ (A : ℝ) * B := mul_nonneg hA0Aux hB0
      rw [hY]; linarith
    calc v (n' f : F) ^ A * (v (β f))⁻¹ * (v Θ)⁻¹ ≤
          Real.exp (A * (T - B + δ)) * Real.exp B *
            Real.exp (-(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
          gcongr
      _ = Real.exp (A * (T - B + δ) + B + -(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr h4
  have hPolyEq_18 : (μ' : F) = (M : F) / U - ∑ f, (g' f : F) * ((KAux f : F) / L₀) := by
    have e : ∑ f, (g' f : F) * ((KAux f : F) / L₀) = (∑ f, (g' f : F) * KAux f) / L₀ := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun f _ => (mul_div_assoc _ _ _).symm
    rw [e]; field_simp; linear_combination -hAevalEq_32
  have hExpEq_5 : ∀ v : InfinitePlace F, v (M : F) ≤ Real.exp (finrank ℚ F * δ) := fun v => by
    have h := expBound_36 hH v (M : 𝓞 F)
    rw [hLogEq_56] at h
    have h' : v (M : F) ≤ Real.exp (Real.log M) := by simpa using h
    exact h'.trans (Real.exp_le_exp.mpr hMeasureLeAdd)
  have hFinrankEq_37 : (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J + (1 + p) * J =
      twoAux * J := by
    rw [hPowEq_49]; ring
  have hExpEq_74 : ∀ v : InfinitePlace F, v (μ' : F) ≤ Real.exp (twoAux * J) := fun v => by
    rw [hPolyEq_18]
    have hsub : v ((M : F) / U - ∑ f, (g' f : F) * ((KAux f : F) / L₀)) ≤
        v ((M : F) / U) + v (∑ f, (g' f : F) * ((KAux f : F) / L₀)) := by
      calc v ((M : F) / U - ∑ f, (g' f : F) * ((KAux f : F) / L₀)) =
            v.1 ((M : F) / U + -∑ f, (g' f : F) * ((KAux f : F) / L₀)) := by
            rw [InfinitePlace.coe_apply, sub_eq_add_neg]
        _ ≤ v.1 ((M : F) / U) + v.1 (-∑ f, (g' f : F) * ((KAux f : F) / L₀)) := v.1.add_le _ _
        _ = _ := by rw [AbsoluteValue.map_neg]; rfl
    have hMU : v ((M : F) / U) ≤ Real.exp (finrank ℚ F * δ + δ) := by
      rw [map_div₀, div_eq_mul_inv, Real.exp_add]
      have h1 : (v (U : F))⁻¹ ≤ Real.exp δ := by
        calc (v (U : F))⁻¹ ≤ (Real.exp (nAux_4 - δ))⁻¹ := inv_anti₀ (Real.exp_pos _) (hExpEq_12 v)
          _ = Real.exp (δ - nAux_4) := by rw [← Real.exp_neg]; congr 1; ring
          _ ≤ Real.exp δ := Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul (hExpEq_5 v) h1 (inv_nonneg.mpr (apply_nonneg _ _)) (Real.exp_pos _).le
    have hS : v (∑ f, (g' f : F) * ((KAux f : F) / L₀)) ≤ p * Real.exp (cg * J) := by
      calc v (∑ f, (g' f : F) * ((KAux f : F) / L₀)) ≤ ∑ f, v ((g' f : F) * ((KAux f : F) / L₀)) :=
            v.1.sum_le _ _
        _ ≤ ∑ _f : φ, Real.exp (cg * J) := Finset.sum_le_sum fun f _ => by
            rw [map_mul]
            calc v (g' f : F) * v ((KAux f : F) / L₀) ≤ Real.exp (cg * J) * 1 :=
                  mul_le_mul ((expBound_36 hH v (g' f)).trans (Real.exp_le_exp.mpr (hMulEq_109 f)))
                    (infPlace41 v f) (apply_nonneg _ _) (Real.exp_pos _).le
              _ = _ := mul_one _
        _ = p * Real.exp (cg * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
    have hq0Aux : 0 ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by positivity
    have ha : (finrank ℚ F : ℝ) * δ + δ ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by
      have := mul_le_mul_of_nonneg_left hFinrankEqBy_9 hDPos.le; linarith
    have e1 : Real.exp (finrank ℚ F * δ + δ) ≤
        Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) :=
      Real.exp_le_exp.mpr (by linarith)
    have e2 : Real.exp (cg * J) ≤
        Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) :=
      Real.exp_le_exp.mpr (by linarith)
    have e3A := mul_le_mul_of_nonneg_left e2 hp0.le
    have hp' : 1 + p ≤ Real.exp ((1 + p) * J) :=
      (by linarith [Real.add_one_le_exp p] : 1 + p ≤ Real.exp p).trans (Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left hJ1 (by linarith : (0 : ℝ) ≤ 1 + p); linarith))
    calc _ ≤ v ((M : F) / U) + v (∑ f, (g' f : F) * ((KAux f : F) / L₀)) := hsub
      _ ≤ Real.exp (finrank ℚ F * δ + δ) + p * Real.exp (cg * J) := add_le_add hMU hS
      _ ≤ (1 + p) * Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) := by
          linarith
      _ ≤ Real.exp ((1 + p) * J) *
            Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) :=
          mul_le_mul_of_nonneg_right hp' (Real.exp_pos _).le
      _ = Real.exp (twoAux * J) := by rw [← Real.exp_add, ← hFinrankEq_37]; congr 1; ring
  have hMulEqBy_87 : 0 ≤ twoAux * J := by
    rw [← hFinrankEq_37]
    have : 0 ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by positivity
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + p) hJ0Aux
    linarith
  have hLogBound_54 : ∀ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      finrank ℚ F * δ := fun f => by
    have hAbsNorm_4 : (n' f : F) ≠ 0 := by exact_mod_cast hByEq_141 f
    have hNsImpl : Ideal.absNorm (Ideal.span {n' f}) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hByEq_141 f
    have hMatrixBound_9 : Ideal.absNorm (Ideal.span (Set.range (m f))) ≠ 0 := fun h =>
      hNsImpl (by rw [← hmN f, h, zero_mul])
    have hIdealEqPosOfNeZero_2 : Ideal.absNorm (I f) ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI0 f
    have h1 : Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) +
        Real.log (Ideal.absNorm (I f)) =
        intHt (Algebra.norm ℤ (n' f)) := by
      rw [← Real.log_mul (by exact_mod_cast hMatrixBound_9) (by exact_mod_cast hIdealEqPosOfNeZero_2),
        ← logEqNorm (hByEq_141 f)]
      congr 1; exact_mod_cast hmN f
    have h2 : intHt (Algebra.norm ℤ (n' f)) ≤ Real.log (Ideal.absNorm (I f)) + finrank ℚ F * δ := by
      rw [normEqInfinitePlace_2 hH (hByEq_141 f)]
      calc _ ≤ ∑ v : InfinitePlace F,
            (v.mult : ℝ) * (Real.log (Ideal.absNorm (I f)) / finrank ℚ F + δ) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
              ((Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr hAbsNorm_4)).mpr
                (by have h := (absNormAux_4 f v).2; rw [← hδ] at h; exact h)) (Nat.cast_nonneg _)
        _ = _ := by rw [infinitePlaceEqFinrank_2, mul_add]; congr 1; field_simp
    linarith
  have hfin := infinitePlaceLeLog_2 A z β a b hzb (fun f => (hβ f).1) Θ E hFrame4 hEF n' hByEq_141 m hm0 hm
    L₀ KAux hMulEq_121 hPowEq_370 mvPEqDet hIdealEq_99
  have hinf : (finrank ℚ F : ℝ) * (Y - δ + A * (T - δ) - Real.log 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v Θ) + Real.log (v (β (a v)))) := by
    rw [← infinitePlaceEqFinrank_2]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hValuePos_47 v).2 (Nat.cast_nonneg _)
  have hLogBound_61 : (A : ℝ) * ∑ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      A * (p * (finrank ℚ F * δ)) := by
    apply mul_le_mul_of_nonneg_left _ hA0Aux
    calc _ ≤ ∑ _f : φ, (finrank ℚ F : ℝ) * δ := Finset.sum_le_sum fun f _ => hLogBound_54 f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
  have hkeyAux : 3 * (finrank ℚ F : ℝ) * δ + 2 * A * finrank ℚ F * δ + A * (p * (finrank ℚ F * δ)) +
      finrank ℚ F * Real.log 2 ≤ N * logDiscr F := by
    have h1 : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F * logDiscr F :=
      mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos two_pos).trans (by linarith))
        hDPos.le
    have h2 : cF * logDiscr F ≤ N * logDiscr F := mul_le_mul_of_nonneg_right hNF (by linarith)
    rw [hcF] at h2; rw [hδ]; linarith [h1, h2]
  refine ⟨fun f s => cond s (n f) (n' f), fun f s i => cond s (mt f (some i)) (m f (some i)),
    y, g', U,
    (M : 𝓞 F), μ', T + δ, Y + δ, ?_, ?_, hAddEq_86.trans (mul_le_mul_of_nonneg_right hByEq_111 hJ0Aux),
    hAddEq_112.trans (mul_le_mul_of_nonneg_right hCastNonneg hJ0Aux), hU0Aux,
    hLogEq_25.trans (mul_le_mul_of_nonneg_right hNUImpl hJ0Aux),
    ?_, ?_, (lBound_7 hH μ' hMulEqBy_87 hExpEq_74).trans (mul_le_mul_of_nonneg_right hMulEqLeMulOfOneLeLeft_9 hJ0Aux),
    ?_, ?_, ?_⟩
  · intro f s
    cases s <;> simp only [Bool.cond_false, Bool.cond_true]
    · refine ⟨hByEq_141 f, ?_, fun i => ⟨hm f i, ?_⟩⟩
      · exact lBound_7 hH _ real32 fun v =>
          (hExpEq_52 v f).trans (Real.exp_le_exp.mpr (by linarith))
      · exact lBound_7 hH _ real32 fun v => by
          rw [hm f i, map_mul]
          calc v (n' f : F) * v (z f i) ≤ Real.exp (T - B + δ) * Real.exp B :=
                mul_le_mul (hExpEq_52 v f) (hValEqOne_3 v f i) (apply_nonneg _ _) (Real.exp_pos _).le
            _ = Real.exp (T + δ) := by rw [← Real.exp_add]; congr 1; ring
    · refine ⟨hn0Aux f, ?_, fun i => ⟨hmt f i, ?_⟩⟩
      · exact lBound_7 hH _ real32 fun v => hExpEq_40 v f
      · exact lBound_7 hH _ real32 fun v => by
          rw [hmt f i, map_mul]
          by_cases hav : a v = f
          · calc v (n f : F) * v (z f i) ≤ Real.exp (T + δ) * 1 :=
                  mul_le_mul (hExpEq_40 v f) (by rw [← hav]; exact hza v i) (apply_nonneg _ _)
                    (Real.exp_pos _).le
              _ = _ := mul_one _
          · calc v (n f : F) * v (z f i) ≤ Real.exp (T - B + δ) * Real.exp B :=
                  mul_le_mul (hExpEq_24 v f hav) (hValEqOne_3 v f i) (apply_nonneg _ _) (Real.exp_pos _).le
              _ = Real.exp (T + δ) := by rw [← Real.exp_add]; congr 1; ring
  · intro f
    exact ⟨lBound_7 hH _ hPairEqEq fun v => hExpEq_63 v f,
      (hMulEq_109 f).trans (mul_le_mul_of_nonneg_right hUnivGtGood_2 hJ0Aux)⟩
  · intro h
    have h' : ((M : 𝓞 F) : F) = 0 := by rw [h]; simp
    have : (M : F) = 0 := by simpa using h'
    exact absurd this (by exact_mod_cast hM0Aux.ne')
  · rw [hLogEq_56]
    calc Real.log M ≤ finrank ℚ F * δ := hMeasureLeAdd
      _ = countableMvPolynomial * logDiscr F := by rw [hcM, hδ]; ring
      _ ≤ N * logDiscr F := mul_le_mul_of_nonneg_right hNM (by linarith)
  · simp only [Bool.cond_true]; rw [← hΘ]; exact hFrame4
  · simp only [Bool.cond_true, Bool.cond_false]
    rw [← hΘ]
    have h := hAevalEq_32
    rw [hMulEq_121] at h
    simp only [hPowEq_370] at h
    have hs : ∑ f, (g' f : F) * (E * (n' f : F) ^ A / β f) =
        E * ∑ f, (g' f : F) * (n' f : F) ^ A / β f := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
    rw [hs] at h
    push_cast
    apply mul_left_cancel₀ hEF
    linear_combination h
  · linarith [hfin, hinf, hLogBound_61, hLogEqBy_180, hkeyAux]
end Arithmetic.V.EffectiveForm.MatFld
end
end

/- P.M46901 -/
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.PrimeCharPCond
open APF.PPM.WCP MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}
omit [Fact p.Prime] in
/-- 证明 Q ∈ smDep p dep K ω γ'。 -/ theorem qMemDep_3 {Q : psIdl K dep} {γ γ' : ℝ} (hQ : Q ∈ smDep p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ smDep p dep K ω γ' := by
  rw [smDep, MvPolynomial.mem_restrictSupport_iff] at hQ ⊢
  exact fun m hm => (show idlEqP p ω m ≤ γ from hQ hm).trans h
omit [Fact p.Prime] in
/-- 证明 Q 属于右端集合。 -/ theorem qMemSubmodDep_8 {c m m' : ℕ} {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω ((m * c : ℕ) : ℝ)) (h : m ≤ m') :
    Q ∈ smDep p dep K ω ((m' * c : ℕ) : ℝ) :=
  qMemDep_3 hQ (by exact_mod_cast Nat.mul_le_mul_right c h)
/-- 证明 Q * R 属于右端集合。 -/ theorem mulMemSubmodDep_3 {c m m' : ℕ} {Q R : psIdl K dep} (hQ : Q ∈ smDep p dep K ω ((m * c : ℕ) : ℝ))
    (hR : R ∈ smDep p dep K ω ((m' * c : ℕ) : ℝ)) : Q * R ∈ smDep p dep K ω (((m + m') * c : ℕ) : ℝ) :=
  qMemDep_3 (mulDep hQ hR) (le_of_eq (by push_cast; ring))
/-- 证明 Q ^ N 属于右端集合。 -/ theorem powMemSubmodDep_3 {c m : ℕ} {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω ((m * c : ℕ) : ℝ)) (N : ℕ) :
    Q ^ N ∈ smDep p dep K ω ((N * m * c : ℕ) : ℝ) :=
  qMemDep_3 (powDep hQ N) (le_of_eq (by push_cast; ring))
/-- 归纳得 ∏ i ∈ s, f i 属于右端集合。 -/ theorem prodMemSubmodDep_4 {κ : Type} {c : ℕ} (s : Finset κ) (f : κ → psIdl K dep) (m : κ → ℕ)
    (hf : ∀ i ∈ s, f i ∈ smDep p dep K ω ((m i * c : ℕ) : ℝ)) :
    ∏ i ∈ s, f i ∈ smDep p dep K ω (((∑ i ∈ s, m i) * c : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
      simpa using powDep (Submodule.zero_mem (smDep p dep K ω 0)) 0
    simpa using h1
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact mulMemSubmodDep_3 (hf i (mem_insert_self i s)) (ih fun i' hi' => hf i' (mem_insert_of_mem hi'))
end Arithmetic.V.DegreeOneTransfer.PrimeCharPCond
namespace Arithmetic.V.DegreeOneTransfer
open APF.PPM.WCP MvPolynomial Finset Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.V.DegreeOneTransfer.PrimeCharPCond
/-- 证明条件 PrimeSubmodCond_4。 -/ theorem descendedBlowupData : PrimeSubmodCond_4 := by
  intro d a c G
  refine ⟨(1 + 4 * ∑ i : Fin d, (a + G i + d * G i)) * c, ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg hallAux F j
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i : Fin d, (a + G i + d * G i) := ⟨_, rfl⟩
  rw [← hS]
  show F ((j : ℕ) + 1) ∈ _ ∧ F ((j : ℕ) + 1) ∈ _
  have u : ∀ y : MatCoeffCarrier K n ι, y ∈ smDep p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ smDep p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Fin d → MatCoeffCarrier K n ι, B = fun (j' : ℕ) (i : Fin d) =>
      if (i : ℕ) < j' then ℓ i ^ (a + G i) * ∏ i' ∈ univ.erase i, w i' ^ G i else h i ^ a := ⟨_, rfl⟩
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun j' => by subst hB; rfl
  have hUnivEq_5 : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, G i * 1 ≤ d * G i := fun i => by
    calc ∑ _i' ∈ univ.erase i, G i * 1 ≤ ∑ _i' : Fin d, G i * 1 := sum_le_sum_of_subset (erase_subset _ _)
      _ = d * G i := by simp
  have hWmem : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ G i ∈
      smDep p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, G i * 1) * c : ℕ) : ℝ) := fun i =>
    prodMemSubmodDep_4 _ (fun i' => w i' ^ G i) (fun _ => G i * 1)
      fun i' _ => powMemSubmodDep_3 (u _ (hallAux i').2.2.2.1) (G i)
  have hfac : ∀ (j' : ℕ) (i : Fin d), B j' i ∈ smDep p (fun _ : ι => n) K 1 (((a + G i + d * G i) * c : ℕ) : ℝ) := by
    intro j' i
    rw [hB]
    dsimp only
    split_ifs
    · exact qMemSubmodDep_8 (mulMemSubmodDep_3 (powMemSubmodDep_3 (u _ (hallAux i).2.1) (a + G i)) (hWmem i))
        (Nat.add_le_add (Nat.mul_one _).le (hUnivEq_5 i))
    · exact qMemSubmodDep_8 (powMemSubmodDep_3 (u _ (hallAux i).1) a)
        (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.mul_one a).le))
  have he : ∀ i : Fin d, a + G i + d * G i ≤ S := fun i => by
    rw [hS]; exact single_le_sum (f := fun i => a + G i + d * G i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have triMapIntCastEq : ∑ i ∈ univ.erase j, (a + G i + d * G i) ≤ S := by
    rw [hS]; exact sum_le_sum_of_subset (erase_subset _ _)
  have hSubmodDepEq : ∀ j' : ℕ, F j' ∈ smDep p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := fun j' => by
    rw [hF, hS]
    exact mulMemSubmodDep_3 (u _ hg) (prodMemSubmodDep_4 univ _ _ fun i _ => hfac j' i)
  refine ⟨qMemSubmodDep_8 (hSubmodDepEq _) (by omega), ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = a + G j := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∏ i' ∈ univ.erase j, w i' ^ G j := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = g * ∏ i ∈ univ.erase j, B j i := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = t j * h j + w j * v j := ⟨_, rfl⟩
  have hBj : B j j = h j ^ a := by rw [hB]; simp
  have hAddEqPow_4 : B (j + 1) j = ℓ j ^ N * W := by rw [hB, hN, hW]; simp
  have hBDistinct : ∀ i ∈ univ.erase j, B (j + 1) i = B j i := by
    intro i hi
    have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne (ne_of_mem_erase hi)
    rw [hB]
    dsimp only
    split_ifs <;> first | rfl | (exfalso; omega)
  have subfieldAux_128 : F j = R * h j ^ a := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hBj, hR]; ring
  have hAddEqPow_3 : F ((j : ℕ) + 1) = R * (ℓ j ^ N * W) := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hAddEqPow_4, hR, prod_congr rfl hBDistinct]; ring
  have hProdEqPow : (∏ i, w i) ^ G j = w j ^ G j * W := by
    rw [hW, ← prod_pow, mul_prod_erase univ (fun i => w i ^ G j) (mem_univ j)]
  have hNsmulMem : R ∈ smDep p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := by
    rw [hR]
    exact qMemSubmodDep_8 (mulMemSubmodDep_3 (u _ hg) (prodMemSubmodDep_4 _ _ _ fun i _ => hfac j i)) (by omega)
  have maximalIdealVal_2 : W ∈ smDep p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) := by
    rw [hW]; exact qMemSubmodDep_8 (hWmem j) ((hUnivEq_5 j).trans (le_trans (Nat.le_add_left _ _) (he j)))
  have hxm : x ∈ smDep p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := by
    rw [hx]
    exact Submodule.add_mem _ (mulMemSubmodDep_3 (u _ (hallAux j).2.2.1) (u _ (hallAux j).1))
      (mulMemSubmodDep_3 (u _ (hallAux j).2.2.2.1) (u _ (hallAux j).2.2.2.2.1))
  have hNS : N ≤ S := by rw [hN]; exact le_trans (Nat.le_add_right _ _) (he j)
  set T := Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have hPtSmBd : (∏ i, w i) ^ G j ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have adicAbvAux : ℓ j - x ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_right (hx ▸ (hallAux j).2.2.2.2.2))
  have eReal_10 : R * h j ^ a ∈ T := by rw [← subfieldAux_128]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hgeom := geom_sum₂_mul (ℓ j) x N
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [hAddEqPow_3]; linear_combination (-(R * W)) * hgeom
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul adicAbvAux ?_) ?_
  ·
    have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        smDep p (fun _ : ι => n) K 1 (((2 * N) * c : ℕ) : ℝ) := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have hiN := mem_range.1 hi
      exact qMemSubmodDep_8 (mulMemSubmodDep_3 (powMemSubmodDep_3 (u _ (hallAux j).2.1) i) (powMemSubmodDep_3 hxm _))
        (by omega)
    exact qMemSubmodDep_8 (mulMemSubmodDep_3 (mulMemSubmodDep_3 hNsmulMem maximalIdealVal_2) hsum) (by omega)
  ·
    rw [hx, add_pow, mul_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [show R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m) * ((N.choose m : ℕ) : MatCoeffCarrier K n ι)) =
      N.choose m • (R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m))) by rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    have hwv : w j * v j ∈ smDep p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
      mulMemSubmodDep_3 (u _ (hallAux j).2.2.2.1) (u _ (hallAux j).2.2.2.2.1)
    by_cases ham : a ≤ m
    · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
      rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
        (R * h j ^ a) * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
      refine Submodule.mul_mem_mul eReal_10 ?_
      exact qMemSubmodDep_8 (mulMemSubmodDep_3 (mulMemSubmodDep_3 (mulMemSubmodDep_3 maximalIdealVal_2
        (powMemSubmodDep_3 (u _ (hallAux j).2.2.1) _)) (powMemSubmodDep_3 (u _ (hallAux j).1) r)) (powMemSubmodDep_3 hwv _))
        (by omega)
    · obtain ⟨s, hs⟩ : ∃ s, N - m = G j + s := ⟨a - m, by omega⟩
      rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (G j + s)) =
        (w j ^ G j * W) * (R * (t j * h j) ^ m * w j ^ s * v j ^ (G j + s)) by ring, ← hProdEqPow]
      refine Submodule.mul_mem_mul hPtSmBd ?_
      have intermediateFieldAdjoin_53 : t j * h j ∈ smDep p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
        mulMemSubmodDep_3 (u _ (hallAux j).2.2.1) (u _ (hallAux j).1)
      exact qMemSubmodDep_8 (mulMemSubmodDep_3 (mulMemSubmodDep_3 (mulMemSubmodDep_3 hNsmulMem (powMemSubmodDep_3 intermediateFieldAdjoin_53 m))
        (powMemSubmodDep_3 (u _ (hallAux j).2.2.2.1) s)) (powMemSubmodDep_3 (u _ (hallAux j).2.2.2.2.1) _))
        (by omega)
end Arithmetic.V.DegreeOneTransfer
end
end

/- P.M18985 -/
section
noncomputable section
namespace Arithmetic.V.FinitePlaceCoreTheory
open APF APF.PPM.WCP NumberField Module AbcStatement Height
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition (GenFrRootJacData)
/-- 汇集 frame、top 等数据。 -/ structure FrameTopSideSideData (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ
/-- 取值为 Option Φ ⊕ Option (Fin s) ⊕ Fin s。 -/ abbrev TowerConstsAux (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s
namespace FrameTopSideSideData
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (κ : FrameTopSideSideData Φ B s)
/-- 用幂定义 tower。 -/ def tower {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : TowerConstsAux Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i => v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))
/-- 用幂定义 mvP4。 -/ def mvP4 (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.primrecGtUnpair2 κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)
/-- 逐一检验参数所需的条件。 -/ def NatAbsMin (l c W A : ℕ) : Prop := (∀ i, (κ.e i).natAbs ≤ A) ∧
  ((κ.e = 0 ∧ κ.ε = 0 ∧ κ.N = 0) ∨ (κ.e ≠ 0 ∧ κ.ε = 0 ∧ κ.N = min (l + c + ∑ i, (κ.e i).natAbs) W) ∨
    (κ.ε = 1 ∧ κ.N = W))
/-- 给出 ev (ResGeo.PFC p) _ T Q 的等价表达式。 -/ def FpDual (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResGeo.PFC p))
    (Q : psIdl (ResGeo.PFC p) fun _ : Fin s => n) (R : psIdl (ResGeo.PFC p) fun _ : TowerConstsAux Φ s => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ResGeo.PFC p) S] (T : Pt p (Fin s) S) (Θ : WittVector p S) (v : Pt p Φ S)
    (u : Bool → (WittVector p S)ˣ), let c' := fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)
    IsUnit (derivationAux_2 c' T 𝓜.dl) → evalDerivation c' T Θ 𝓜.W = 0 →
    (∀ f, derivationAux_2 c' T 𝓜.dl * v f = evalDerivation c' T Θ (𝓜.el f)) →
    ev (ResGeo.PFC p) _ T Q =
      (κ.mvP4 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ (κ.tower 𝓜 v u) R
end FrameTopSideSideData
/-- 规定 M.fr = 𝓜.fr 等条件。 -/ def RootGenCond {γ Φ B Λ 𝒜 : Type} {s g ρ : ℕ} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] (𝓜 : BinGauss γ s Φ B) (c : γ → Λ)
    (M : GenFrRootJacData Λ 𝒜 s g ρ Φ B) : Prop :=
  M.fr = 𝓜.fr ∧ M.root = 𝓜.root ∧ (∀ β, M.exMatTr β = M.gen (𝓜.primrecGtUnpair2 β)) ∧
    ∀ (S : Type) [CommRing S] (τ : Λ →+* S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      IsUnit (derivationAux_2 (τ ∘ c) T 𝓜.dl) → evalDerivation (τ ∘ c) T Θ 𝓜.W = 0 →
      (∀ f, derivationAux_2 (τ ∘ c) T 𝓜.dl * v f = evalDerivation (τ ∘ c) T Θ (𝓜.el f)) →
      ∃ χ : 𝒜 →+* S, (∀ a, χ (algebraMap Λ 𝒜 a) = τ a) ∧ ∀ f, χ (M.gen f) = v f
/-- 要求存在 g 等，使所列约束同时成立。 -/ def ModelIdealCond_11 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B),
  ∃ g ρ : ℕ, ∀ I : Ideal (MvPolynomial γ ℤ), AevalCondIsUnitCond 𝓜 I → ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), AevalCond_2 I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : GenFrRootJacData Λ 𝒜 s g ρ Φ B), RootGenCond 𝓜 c M
/-- 要求存在满足所列归属条件的 R。 -/ def ModelIdealCond_5 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  AevalCondIsUnitCond 𝓜 I → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (ResGeo.PFC p)), AevalCond_2 I c →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra (WittVector p (ResGeo.PFC p)) 𝒜] (g ρ : ℕ)
    (M : GenFrRootJacData (WittVector p (ResGeo.PFC p)) 𝒜 s g ρ Φ B), RootGenCond 𝓜 c M →
  ∀ (l m D k : ℕ) (Q : psIdl (ResGeo.PFC p) fun _ : Fin s => m + 1) (κ : FrameTopSideSideData Φ B s),
    M.MvPolyElimCond p (ResGeo.PFC p) (RingHom.id _) l m (D * p ^ m) (k * p ^ m) Q κ.frame κ.e κ.ε (κ.N * p ^ m) →
    ∃ R, R ∈ smDep p _ _ 1 (D + k : ℕ) ∧ κ.FpDual 𝓜 l D p (m + 1) c Q R
/-- 要求存在满足所列约束的 𝒜。 -/ def ModelTowerConstantsCond : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : BinGauss γ s Φ B) (φ : Type) [Fintype φ] (κ : φ → FrameTopSideSideData Φ B s)
  (l D : ℕ), ∃ 𝒜 : UniformlyEncardCond γ (Fin s ⊕ Bool) (TowerConstsAux Φ s) φ,
    (∀ I, AevalCondIsUnitCond 𝓜 I → 𝒜.CharZeroMvPolyCond_2 I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResGeo.PFC p)) (f : φ) Q R,
      (κ f).FpDual 𝓜 l D p n c Q R → 𝒜.FpDual p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
      derivationAux_2 c t 𝓜.dl ≠ 0 → evalDerivation c t ϑ 𝓜.W = 0 → (∀ f, derivationAux_2 c t 𝓜.dl * v f = evalDerivation c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      derivationAux_2 c x 𝒜.D ≠ 0 ∧ evalDerivation c x ϑ 𝒜.W = 0 ∧
        (∀ f i, evalDerivation c x ϑ (𝒜.z f i) / derivationAux_2 c x 𝒜.D = (κ f).tower 𝓜 v u i) ∧
        ∀ f, evalDerivation c x ϑ (𝒜.β f) / derivationAux_2 c x 𝒜.D = (κ f).mvP4 𝓜 l D v u
/-- 规定集合的有限性。 -/ def SideCond_3 : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s l c W A : ℕ),
  {κ : FrameTopSideSideData Φ B s | κ.NatAbsMin l c W A}.Finite
/-- 规定所列各项对数高度条件。 -/ def NumFieldInfinitePlaceCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (v : Φ → F)
  (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ),
  (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))).Finite ∧
    ∑ w : InfinitePlace F, w.mult * Real.posLog (w (v (a w))) + ∑ᶠ w : FinitePlace F, Real.posLog (w (v (b w))) ≤
      ∑ f, logHeight₁ (v f)
/-- 规定所列各项绝对范数条件。 -/ def NumFieldFinitePlaceCond_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧
    ∀ x : F, x ≠ 0 → ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-e)
/-- 要求存在满足所列约束的 q。 -/ def NumFieldFinitePlaceCond_29 : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ q : FinitePlace F → ℕ,
  (∀ w, (q w).Prime ∧ q w ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ w (q w : F) ≤ (q w : ℝ)⁻¹ ∧
    (∀ q' : ℕ, q'.Prime → q' ≠ q w → w (q' : F) = 1) ∧
    (¬ (q w : ℤ) ∣ discr F → w (q w : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹)) ∧
  ∀ (m : ℕ) (S : Finset (FinitePlace F)), m ≠ 0 → ∑ w ∈ S, -Real.log (w (m : F)) ≤ finrank ℚ F * Real.log m
/-- 要求存在 u 等，使所列约束同时成立。 -/ def NumFieldFinitePlaceCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : ℕ) (S : Finset (FinitePlace F)), u ≠ 0 ∧ Real.log u ≤ 2 * ∑ᶠ w, n w ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ finrank ℚ F * (2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)|)
/-- 规定所列各项幂塔条件。 -/ def ModelAbsValCond : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : BinGauss γ s Φ B) (l D c W A : ℕ) (F : Type) [Field F]
  (w : AbsoluteValue F ℝ) (v : Φ → F) (u : Bool → Fˣ) (β : B) (f : Φ) (j : Bool), (∀ g, v g * v (𝓜.inv g) = 1) →
  (∀ g, w (v g) ≤ w (v f)) → w (u j : F) ≤ 1 →
  (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) → ∃ κ : FrameTopSideSideData Φ B s, κ.NatAbsMin l c W A ∧
    (∀ i, w (κ.tower 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.mvP4 𝓜 l D v u)) ≤
      l * Real.log (w (v (𝓜.primrecGtUnpair2 β))) + D * Real.log (w (v f)) + W * -Real.log (w (u j : F))) ∧
  ((∀ i, w (v (𝓜.fr β i)) = 1) → ∃ κ : FrameTopSideSideData Φ B s, κ.NatAbsMin l c W A ∧ (∀ i, w (κ.tower 𝓜 v u i) ≤ 1) ∧
    Real.log (w (κ.mvP4 𝓜 l D v u)) = l * Real.log (w (v (𝓜.primrecGtUnpair2 β))) + D * Real.log (w (v f))) ∧
  (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) →
    (∀ i, ∃ e : ℤ, w (v (𝓜.fr β i)) = w (u j : F) ^ e) → ∃ κ : FrameTopSideSideData Φ B s, κ.NatAbsMin l c W A ∧
    (∀ i, w (κ.tower 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.mvP4 𝓜 l D v u)) ≤
      l * (Real.log (w (v (𝓜.primrecGtUnpair2 β))) + -Real.log (w (u j : F))) + (D + c + s) * Real.log (w (v f)))
/-- 规定 ht (m : F) ≤ Real.log m 等条件。 -/ def NumFieldLogCond_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), m ≠ 0 →
  ht (m : F) ≤ Real.log m ∧ ht (m : F)⁻¹ ≤ Real.log m
/-- 要求存在满足所列约束的 u。 -/ def ModelNumFieldCond : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (l D c W A : ℕ), 0 < A →
  ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → FrameTopSideSideData Φ B s) (b' : FinitePlace F → FrameTopSideSideData Φ B s),
      (∀ j, ht (u j : F) ≤ 2 * ∑ f, logHeight₁ (v f) + 1) ∧
      (∀ w, (a' w).NatAbsMin l c W A ∧ ∀ i, w ((a' w).tower 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).NatAbsMin l c W A ∧ ∀ i, w ((b' w).tower 𝓜 v u i) ≤ 1) ∧
      l * infinitePlaceMult (fun β => (v (𝓜.primrecGtUnpair2 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + (1 + Real.log |(discr F : ℝ)|)) ≤
        infinitePlaceMult_2 (fun κ : FrameTopSideSideData Φ B s => κ.mvP4 𝓜 l D v u) a' b'
/-- 规定条件 NumFieldFinitePlaceCond_2。 -/ def SideCond : Prop := NumFieldFinitePlaceCond_29 → NumFieldFinitePlaceCond_2
/-- 规定条件 ModelNumFieldCond。 -/ def SideCond_2 : Prop :=
  NumFieldInfinitePlaceCond_4 → NumFieldFinitePlaceCond_10 → NumFieldFinitePlaceCond_2 → ModelAbsValCond → NumFieldLogCond_9 → ModelNumFieldCond
end Arithmetic.V.FinitePlaceCoreTheory
end
end

/- P.M97056 -/
section
noncomputable section
namespace Arithmetic.V.FinitePlaceCoreTheory
open NumberField Module
/-- 估计 Height.logHeight₁ (m : F) 的上界。 -/ theorem heightLeFinrank_2 (F : Type) [Field F] [NumberField F] (m : ℕ) (hm : m ≠ 0) :
    Height.logHeight₁ (m : F) ≤ finrank ℚ F * Real.log m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  rw [NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ w : FinitePlace F, Real.posLog (w (m : F)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    exact IsNonarchimedean.apply_natCast_le_one (f := ⇑w) (by simp) (map_one w)
      (fun x y => map_add_le_max w x y)
  have hinf : ∀ w : InfinitePlace F, Real.posLog (w (m : F)) = Real.log m := fun w => by
    rw [InfinitePlace.map_natCast, Real.posLog_eq_log (by rwa [abs_of_nonneg (Nat.cast_nonneg m)])]
  simp only [hinf, hfin, add_zero, ← Finset.sum_mul]
  rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
/-- 证明条件 NumFieldLogCond_9。 -/ theorem finrankFinrankPos_6 : NumFieldLogCond_9 := by
  intro F _ _ m hm
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := heightLeFinrank_2 F m hm
  refine ⟨?_, ?_⟩ <;> simp only [AbcStatement.ht, Height.logHeight₁_inv] <;> rw [div_le_iff₀ hd] <;> linarith
end Arithmetic.V.FinitePlaceCoreTheory
end
end

/- P.M64975 -/
section
noncomputable section
namespace Arithmetic.V.FinitePlaceCoreTheory
open NumberField Module
namespace RamificationIdxEqMultiplicityLiesTheory
variable {F : Type} [Field F] [NumberField F]
/-- 用理想定义 addCharZMod。 -/ def addCharZMod (w : FinitePlace F) : ℕ := ringChar (𝓞 F ⧸ w.maximalIdeal.asIdeal)
/-- 证明两组条件等价。 -/ theorem maximalIdealIff_11 (w : FinitePlace F) (n : ℕ) :
    (n : 𝓞 F) ∈ w.maximalIdeal.asIdeal ↔ addCharZMod w ∣ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.spec _ n
/-- 证明左端整除 Ideal.absNorm w.maximalIdeal.asIdeal。 -/ theorem idealDivisibility (w : FinitePlace F) :
    addCharZMod w ∣ Ideal.absNorm w.maximalIdeal.asIdeal :=
  (maximalIdealIff_11 w _).1 (Ideal.absNorm_mem _)
/-- 证明 1 < Ideal.absNorm w.maximalIdeal.asIdeal。 -/ theorem idealStrictBound (w : FinitePlace F) : 1 < Ideal.absNorm w.maximalIdeal.asIdeal :=
  NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
/-- 证明条件 (addCharZMod w).Prime。 -/ theorem primeAux_9 (w : FinitePlace F) : (addCharZMod w).Prime := by
  have := w.maximalIdeal.isPrime
  refine (CharP.char_is_prime_or_zero (𝓞 F ⧸ w.maximalIdeal.asIdeal) (addCharZMod w)).resolve_right ?_
  intro h
  have := idealDivisibility w
  rw [h, zero_dvd_iff] at this
  exact absurd this (idealStrictBound w).ne_bot
/-- 估计 addCharZMod w 的上界。 -/ theorem idealBound_24 (w : FinitePlace F) : addCharZMod w ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
  Nat.le_of_dvd (by have := idealStrictBound w; omega) (idealDivisibility w)
/-- 化简左端为 1。 -/ theorem idealEqOne_2 (w : FinitePlace F) {n : ℕ} (hn : n ≠ 0) :
    w (n : F) * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
      multiplicity w.maximalIdeal.asIdeal (Ideal.span {(n : 𝓞 F)}) = 1 := by
  have h := FinitePlace.apply_mul_absNorm_pow_eq_one w (x := (n : 𝓞 F)) (Nat.cast_ne_zero.mpr hn)
  simpa using h
/-- 给出 multiplicity 的计算公式。 -/ theorem multiplicityEqMaximalIdeal (w : FinitePlace F) :
    multiplicity w.maximalIdeal.asIdeal (Ideal.span {((addCharZMod w : ℕ) : 𝓞 F)}) =
      w.maximalIdeal.asIdeal.ramificationIdx ℤ := by
  have := w.maximalIdeal.isPrime
  have hq : Prime (addCharZMod w : ℤ) := Nat.prime_iff_prime_int.mp (primeAux_9 w)
  have : w.maximalIdeal.asIdeal.LiesOver (Ideal.span {(addCharZMod w : ℤ)}) :=
    (Ideal.liesOver_span_iff w.maximalIdeal.isPrime.ne_top hq).mpr
      (by simpa using (maximalIdealIff_11 w (addCharZMod w)).2 dvd_rfl)
  have hmapAux : (Ideal.span {(addCharZMod w : ℤ)}).map (algebraMap ℤ (𝓞 F)) =
      Ideal.span {((addCharZMod w : ℕ) : 𝓞 F)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have hNeA : (Ideal.span {(addCharZMod w : ℤ)}).map (algebraMap ℤ (𝓞 F)) ≠ ⊥ := by
    rw [hmapAux, ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (primeAux_9 w).ne_zero
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hNeA, hmapAux]
/-- 给出 w (addCharZMod w : F) 的等价表达式。 -/ theorem idealEq_17 (w : FinitePlace F) :
    w (addCharZMod w : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
      w.maximalIdeal.asIdeal.ramificationIdx ℤ)⁻¹ := by
  have h := idealEqOne_2 w (primeAux_9 w).ne_zero
  rw [multiplicityEqMaximalIdeal] at h
  exact eq_inv_of_mul_eq_one_left h
end RamificationIdxEqMultiplicityLiesTheory
open RamificationIdxEqMultiplicityLiesTheory in
/-- 证明条件 NumFieldFinitePlaceCond_29。 -/ theorem heightOneSpectrum_10 : NumFieldFinitePlaceCond_29 := by
  intro F _ _
  refine ⟨addCharZMod, fun w => ⟨primeAux_9 w, idealBound_24 w, ?_, ?_, ?_⟩, ?_⟩
  ·
    have := w.maximalIdeal.isPrime
    rw [idealEq_17]
    have he : 1 ≤ w.maximalIdeal.asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos ℤ _
    have hN : (1 : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (idealStrictBound w).le
    have hq : (0 : ℝ) < (addCharZMod w : ℝ) := by exact_mod_cast (primeAux_9 w).pos
    apply inv_anti₀ hq
    calc (addCharZMod w : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
          exact_mod_cast idealBound_24 w
      _ = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hN he
  ·
    intro q' hq' hNeA
    have hnot : (q' : 𝓞 F) ∉ w.maximalIdeal.asIdeal := by
      rw [maximalIdealIff_11]
      intro hd
      exact hNeA ((Nat.prime_dvd_prime_iff_eq (primeAux_9 w) hq').mp hd).symm
    have h := (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := w.maximalIdeal) (q' : 𝓞 F)).mpr hnot
    rw [FinitePlace.norm_embedding_eq] at h
    simpa using h
  ·
    intro hd
    have := w.maximalIdeal.isPrime
    have hq : Prime (addCharZMod w : ℤ) := Nat.prime_iff_prime_int.mp (primeAux_9 w)
    have : Algebra.IsUnramifiedAt ℤ w.maximalIdeal.asIdeal :=
      (NumberField.not_dvd_discr_iff_forall_mem F (𝓞 F) hq).mp hd _ inferInstance
        (by simpa using (maximalIdealIff_11 w (addCharZMod w)).2 dvd_rfl)
    rw [idealEq_17, Ideal.ramificationIdx_eq_one w.maximalIdeal.asIdeal ℤ, pow_one]
  ·
    intro m S hm
    classical
    have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hle : ∀ w : FinitePlace F, w (m : F) ≤ 1 := fun w => by
      have h := FinitePlace.norm_le_one (K := F) w.maximalIdeal (m : 𝓞 F)
      rw [map_natCast, FinitePlace.norm_embedding_eq] at h
      exact h
    have hpos : ∀ w : FinitePlace F, 0 < w (m : F) := fun w => FinitePlace.pos_iff.mpr hm0
    set U := S ∪ (FinitePlace.hasFiniteMulSupport hm0).toFinset with hU
    have hsub : Function.mulSupport (fun w : FinitePlace F => w (m : F)) ⊆ U := fun w hw =>
      Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hw))
    have hp := finprod_eq_prod_of_mulSupport_subset (fun w : FinitePlace F => w (m : F)) hsub
    rw [FinitePlace.prod_eq_inv_abs_norm hm0] at hp
    have hn : Algebra.norm ℚ (m : F) = (m : ℚ) ^ finrank ℚ F := by
      rw [← map_natCast (algebraMap ℚ F) m, Algebra.norm_algebraMap]
    rw [hn, abs_of_nonneg (by positivity)] at hp
    have hsum : ∑ w ∈ U, -Real.log (w (m : F)) = finrank ℚ F * Real.log m := by
      rw [Finset.sum_neg_distrib, ← Real.log_prod (fun w _ => (hpos w).ne'), ← hp]
      push_cast
      rw [Real.log_inv, Real.log_pow]
      ring
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun w _ _ => neg_nonneg.mpr (Real.log_nonpos (hpos w).le (hle w))
end Arithmetic.V.FinitePlaceCoreTheory
end
end

/- P.M28399 -/
section
noncomputable section
namespace Arithmetic.V.FinitePlaceCoreTheory
open NumberField Height
/-- 分类得集合的有限性。 -/ theorem supportGtPosLog_2 {F : Type} [Field F] [NumberField F] (x : F) :
    (Function.support fun w : FinitePlace F => Real.posLog (w x)).Finite := by
  by_cases hx : x = 0
  · simp [hx]
  · refine Set.Finite.subset (s := Function.mulSupport fun w : FinitePlace F => w x)
      (FinitePlace.hasFiniteMulSupport hx) fun w hw => ?_
    rw [Function.mem_support] at hw
    rw [Function.mem_mulSupport]
    intro h1
    exact hw (by rw [h1, Real.posLog_one])
/-- 估计 Real.posLog (r f) 的上界。 -/ theorem posLogBound {Φ : Type} [Fintype Φ] (r : Φ → ℝ) (f : Φ) :
    Real.posLog (r f) ≤ ∑ g, Real.posLog (r g) :=
  Finset.single_le_sum (fun _ _ => Real.posLog_nonneg) (Finset.mem_univ f)
/-- 证明条件 NumFieldInfinitePlaceCond_4。 -/ theorem supportFinitePlace : NumFieldInfinitePlaceCond_4 := by
  intro F _ _ Φ _ v a b
  classical
  have hfin : ∀ f, (Function.support fun w : FinitePlace F => Real.posLog (w (v f))).Finite :=
    fun f => supportGtPosLog_2 (v f)
  have hTfin : (⋃ f, Function.support fun w : FinitePlace F => Real.posLog (w (v f))).Finite :=
    Set.finite_iUnion hfin
  have hsub : (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))) ⊆
      ⋃ f, Function.support fun w : FinitePlace F => Real.posLog (w (v f)) :=
    fun w hw => Set.mem_iUnion.2 ⟨b w, hw⟩
  have hs : (⋃ f, Function.support fun w : FinitePlace F => Real.posLog (w (v f))) ⊆
      (hTfin.toFinset : Set (FinitePlace F)) := by
    rw [Set.Finite.coe_toFinset]
  refine ⟨hTfin.subset hsub, ?_⟩
  have hh : ∀ f, logHeight₁ (v f) = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v f)) +
      ∑ w ∈ hTfin.toFinset, Real.posLog (w (v f)) := by
    intro f
    rw [NumberField.logHeight₁_eq, finsum_eq_finsetSum_of_support_subset _
      ((Set.subset_iUnion (fun f => Function.support fun w : FinitePlace F => Real.posLog (w (v f))) f).trans hs)]
  rw [finsum_eq_finsetSum_of_support_subset _ (hsub.trans hs), Finset.sum_congr rfl fun f _ => hh f,
    Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (posLogBound (fun g => w (v g)) (a w)) (Nat.cast_nonneg _)
  · rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => posLogBound (fun g => w (v g)) (b w)
end Arithmetic.V.FinitePlaceCoreTheory
end
end

/- P.M78025 -/
section
noncomputable section
namespace Arithmetic.V.FinitePlaceCoreTheory
open NumberField IsDedekindDomain
/-- 证明条件 NumFieldFinitePlaceCond_10。 -/ theorem numberFieldHeightOneSpectrum_2 : NumFieldFinitePlaceCond_10 := by
  intro F _ _ w
  refine ⟨NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal, fun x hx => ?_⟩
  have hvAux : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨-(WithZero.unzero hvAux).toAdd, ?_⟩
  rw [neg_neg, ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ hvAux, NNReal.coe_zpow, NNReal.coe_natCast, WithZero.toAdd_unzero_eq_log hvAux]
end Arithmetic.V.FinitePlaceCoreTheory
end
end

end

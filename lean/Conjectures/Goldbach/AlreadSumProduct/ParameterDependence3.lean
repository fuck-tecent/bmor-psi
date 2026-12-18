import Conjectures.Goldbach.AlreadSumProduct.GermDepthBounds
import Conjectures.Goldbach.AlreadSumProduct.TangentSpaceHeights
import Conjectures.Goldbach.AlreadSumProduct.ParameterDependence2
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

/-! 控制参数化方程中各项常数的依赖。由切空间的基或低高度关系得到高度界。 -/

/- P.M09470 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
open Polynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.Variants.TowerComparisons.SubEqCases.SmulModByMonicModByMonicHomApplyTheory
open Fintype (card)
namespace GuardFinsetProdTheory
section PairComm
variable {ν : Type}
/-- 归纳得所给表示的规模界。 -/ theorem sizedMembership_2 {ι : Type} (s : Finset ι) {d b : ℕ} (f : ι → (MvPolynomial ν ℤ)[X])
    (hf : ∀ i ∈ s, Sized d b (f i)) : Sized (s.card * d) (s.card * (b + d + 1)) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : BddDegA 0 (1 : MvPolynomial ν ℤ) := by
      simpa using MvPolyBddDegreeCond.boundedDegreeMvPoly_4 (σ := ν) (g := 0) (m := 1) (by simp)
    simpa using sizedPoly h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h := sizedAux_3 (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact sizedAux h (by ring_nf; omega) (by ring_nf; omega)
/-- 证明所给表示的规模界。 -/ theorem sizedAux_30 {d b : ℕ} {F : (MvPolynomial ν ℤ)[X]} (hF : Sized d b F) (k : ℕ) :
    Sized (k * d) (k * (b + d + 1)) (F ^ k) := by
  have h := sizedMembership_2 (Finset.range k) (fun _ => F) fun _ _ => hF
  simpa using h
/-- 证明所给表示的规模界。 -/ theorem sizedMemMvPoly {ι : Type} (s : Finset ι) (w : ι → ℤ) (M : ι → (MvPolynomial ν ℤ)[X]) {g d b : ℕ}
    (hw : ∑ i ∈ s, (w i).natAbs ≤ 2 ^ g) (hM : ∀ i ∈ s, Sized d b (M i)) :
    Sized d (g + b) (∑ i ∈ s, C (MvPolynomial.C (w i)) * M i) := by
  refine ⟨natDegree_sum_le_of_forall_le s _ fun i hi => (natDegree_C_mul_le _ _).trans (hM i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_C_mul]
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_), ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact ((hM i hi).2 k).1.trans (Nat.le_add_left _ _)
  · show MvPolyBddDegreeCond.supportCoeff _ ≤ _
    refine (MvPolyBddDegreeCond.supportCoeffBound _ _).trans ?_
    calc ∑ i ∈ s, MvPolyBddDegreeCond.supportCoeff (MvPolynomial.C (w i) * (M i).coeff k)
        ≤ ∑ i ∈ s, (w i).natAbs * 2 ^ b := Finset.sum_le_sum fun i hi => by
          refine (MvPolyBddDegreeCond.supportCoeffBound_2 _ _).trans (Nat.mul_le_mul ?_ ((hM i hi).2 k).2)
          rw [← MvPolynomial.monomial_zero', MvPolyBddDegreeCond.supportCoeffLeNatAbs]
      _ = (∑ i ∈ s, (w i).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ b := Nat.mul_le_mul_right _ hw
      _ = 2 ^ (g + b) := by rw [pow_add]
/-- 证明所给表示的规模界。 -/ theorem sizedMvPoly_5 {ν' : Type} {d b : ℕ} {F : (MvPolynomial ν ℤ)[X]} (hF : Sized d b F) (f : ν → ν') :
    Sized d b (F.map (MvPolynomial.rename f).toRingHom) :=
  ⟨(natDegree_map_le).trans hF.1, fun k => by
    rw [coeff_map]; exact MvPolyBddDegreeCond.boundedDegreeRename (hF.2 k) f⟩
end PairComm
section FldZeroZero
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
/-- 用导数定义 guard。 -/ def guard : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] := derivative 𝒮.W * ∏ l, (𝒮.A l * 𝒮.B)
omit [Fintype γ] [DecidableEq σ] in
/-- 证明两组条件等价。 -/ theorem regularIffCoeff {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) :
    𝒮.Regular c t ϑ ↔ evalDerivation c t ϑ 𝒮.W = 0 ∧ evalDerivation c t ϑ (guard 𝒮) ≠ 0 := by
  simp only [FldZeroZero.Regular, FldZeroZero.coordVar, guard, evalDerivation, eval₂_mul, eval₂_finsetProd, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies, div_ne_zero_iff]
omit [Fintype γ] [DecidableEq σ] in
/-- 证明 evalDerivation c t ϑ 𝒮.B 非零。 -/ theorem valueNeZero_418 {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (l : σ ⊕ Fin r)
    (h : evalDerivation c t ϑ (guard 𝒮) ≠ 0) : evalDerivation c t ϑ 𝒮.B ≠ 0 := by
  simp only [guard, evalDerivation, eval₂_mul, eval₂_finsetProd, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies] at h ⊢
  exact (h.2 l).2
/-- 用有限和定义 domainGtForm。 -/ def domainGtForm (P : MvPolynomial (σ ⊕ Fin r) ℤ) (g : ℕ) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] :=
  ∑ α ∈ P.support, C (MvPolynomial.C (P.coeff α)) * ((∏ l, 𝒮.A l ^ α l) * 𝒮.B ^ (g - α.sum fun _ e => e))
omit [Fintype γ] [DecidableEq σ] in
/-- 给出 evalDerivation 的计算公式。 -/ theorem mvPolyEq_73 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (P : MvPolynomial (σ ⊕ Fin r) ℤ)
    {g : ℕ} (hP : P.totalDegree ≤ g) (hB : evalDerivation c t ϑ 𝒮.B ≠ 0) :
    evalDerivation c t ϑ (domainGtForm 𝒮 P g) = MvPolynomial.aeval (𝒮.coordVar c t ϑ) P * evalDerivation c t ϑ 𝒮.B ^ g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
  simp only [domainGtForm, evalDerivation, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_finsetProd, eval₂_pow]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdegAux : (α.sum fun _ e => e) ≤ g := (MvPolynomial.le_totalDegree hα).trans hP
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdegAux ⊢
  simp only [evalDerivation] at hB
  simp only [FldZeroZero.coordVar, evalDerivation, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    pow_sub₀ _ hB hdegAux]
  simp [derivationAux_2]
  field_simp
/-- 用多元多项式定义 mvPolyAux_715。 -/ def mvPolyAux_715 (e : Fin s ↪ σ) (j : Fin s) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] :=
  𝒮.A (.inl (e j)) - C (MvPolynomial.X (.inr j)) * 𝒮.B
omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
/-- 证明两侧 evalDerivation 的值相同。 -/ theorem mvPolyEqInl_5 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (e : Fin s ↪ σ) (j : Fin s) :
    evalDerivation c t ϑ (mvPolyAux_715 𝒮 e j) = evalDerivation c t ϑ (𝒮.A (.inl (e j))) - t j * evalDerivation c t ϑ 𝒮.B := by
  simp [mvPolyAux_715, evalDerivation, derivationAux_2]
/-- 用多元多项式定义 mvPolyEmpty_3。 -/ def mvPolyEmpty_3 (F : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) : (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)[X] :=
  F.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom
omit [Fintype γ] in
/-- 化简左端为 evalDerivation c t ϑ F。 -/ theorem elimEq_94 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (F : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) :
    evalDerivation (Sum.elim c Empty.elim) t ϑ (mvPolyEmpty_3 F) = evalDerivation c t ϑ F := by
  unfold evalDerivation mvPolyEmpty_3
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [derivationAux_2]
  · rcases i with i | i <;> simp [derivationAux_2]
end FldZeroZero
section Bounds
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
omit [Fintype γ] [DecidableEq σ] in
/-- 证明所给表示的规模界。 -/ theorem sizedCard_5 {g : ℕ} (hW : Sized g g 𝒮.W) (hB : Sized g g 𝒮.B) (hA : ∀ l, Sized g g (𝒮.A l)) :
    Sized (g + (card σ + r) * (g + g)) (g + g + (card σ + r) * (g + g + (g + 1) + (g + g) + 1) + (g + 1))
      (guard 𝒮) := by
  have h := sizedAux_3 (sizedDerivative hW)
    (sizedMembership_2 Finset.univ (fun l => 𝒮.A l * 𝒮.B) fun l _ => sizedAux_3 (hA l) hB)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h
  exact h
omit [Fintype γ] [DecidableEq σ] in
/-- 证明所给表示的规模界。 -/ theorem sizedCard_4 {g : ℕ} (hB : Sized g g 𝒮.B) (hA : ∀ l, Sized g g (𝒮.A l)) {P : MvPolynomial (σ ⊕ Fin r) ℤ}
    (hP : BddDegA g P) :
    Sized ((card σ + r) * (g * g) + g * g)
      (g + ((card σ + r) * (g * (g + g + 1) + g * g + 1) + g * (g + g + 1) + ((card σ + r) * (g * g) + 1)))
      (domainGtForm 𝒮 P g) := by
  refine sizedMemMvPoly _ _ _ hP.2 fun α hα => ?_
  have hle : ∀ l, α l ≤ g := fun l => (MvPolyBddDegreeCond.totalDegreeBound P hα l).trans hP.1
  have hprodA := sizedMembership_2 Finset.univ (fun l => 𝒮.A l ^ α l) fun l _ =>
    sizedAux (sizedAux_30 (hA l) (α l)) (Nat.mul_le_mul_right _ (hle l)) (Nat.mul_le_mul_right _ (hle l))
  have hpowA := sizedAux (sizedAux_30 hB (g - α.sum fun _ e => e)) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have h := sizedAux_3 hprodA hpowA
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h
  exact h
omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
/-- 证明所给表示的规模界。 -/ theorem sizedMvPoly_4 {g : ℕ} (hB : Sized g g 𝒮.B) (hA : ∀ l, Sized g g (𝒮.A l)) (e : Fin s ↪ σ) (j : Fin s) :
    Sized g (g + 3) (mvPolyAux_715 𝒮 e j) := by
  have hX : Sized 0 1 (C (MvPolynomial.X (.inr j)) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) :=
    sizedPoly (MvPolyBddDegreeCond.boundedDegreeMvPoly _)
  have h := sizedAux_3 hX hB
  exact sizedAux_6 (sizedAux (hA _) le_rfl (by omega)) (sizedAux h (by omega) (by omega))
/-- 证明 y ≤ G g。 -/ theorem powBoundAux_50 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (g : ℕ) {y : ℕ} (hy : y ≤ 16 * (a + g + 2) ^ 3) :
    y ≤ G g := by
  have hx : 2 ≤ a + g + 2 := by omega
  have exp148 : 16 ≤ (a + g + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (a + g + 2) ^ 4 := Nat.pow_le_pow_left hx 4
  have h7 : (a + g + 2) ^ 7 ≤ (a + g + 2) ^ ((a + 10) ^ 2) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  calc y ≤ 16 * (a + g + 2) ^ 3 := hy
    _ ≤ (a + g + 2) ^ 4 * (a + g + 2) ^ 3 := Nat.mul_le_mul_right _ exp148
    _ = (a + g + 2) ^ 7 := by ring
    _ ≤ arithmeticAux a g := h7
    _ ≤ G g := hG.2 g
end Bounds
end GuardFinsetProdTheory
open GuardFinsetProdTheory in
/-- 证明条件 MvPolyCardCond_36。 -/ theorem hWSized : MvPolyCardCond_36 := by
  intro a G hG γ σ _ _ _ s r g 𝒮 ρ e ha hS
  obtain ⟨-, hW, hB, hA, hρ⟩ := hS
  have hW' : Sized g g 𝒮.W := hW
  have hB' : Sized g g 𝒮.B := hB
  have hA' : ∀ l, Sized g g (𝒮.A l) := hA
  set x := a + g + 2 with hxdef
  have hL : card σ + r ≤ x := by omega
  have hg : g ≤ x := by omega
  have h1 : 1 ≤ x := by omega
  have hx2 : x * x ≤ x * x * x := Nat.le_mul_of_pos_right _ h1
  have hx1 : x ≤ x * x * x := by nlinarith
  have hx0 : 1 ≤ x * x * x := by nlinarith
  have toIntegerAux : x ^ 3 = x * x * x := by ring
  refine ⟨Fin r ⊕ Fin s, inferInstance, fun _ => mvPolyEmpty_3 (guard 𝒮),
    Sum.elim (fun i => mvPolyEmpty_3 (domainGtForm 𝒮 (ρ i) g)) (fun j => mvPolyEmpty_3 (mvPolyAux_715 𝒮 e j)), fun j => ⟨?_, ?_⟩, ?_⟩
  · refine sizedAux (sizedMvPoly_5 (sizedCard_5 𝒮 hW' hB' hA') _) (powBoundAux_50 hG g ?_) (powBoundAux_50 hG g ?_)
    · rw [← hxdef, toIntegerAux]
      calc g + (card σ + r) * (g + g) ≤ x + x * (x + x) := by gcongr
        _ ≤ 16 * (x * x * x) := by nlinarith
    · rw [← hxdef, toIntegerAux]
      calc g + g + (card σ + r) * (g + g + (g + 1) + (g + g) + 1) + (g + 1)
          ≤ x + x + x * (x + x + (x + 1) + (x + x) + 1) + (x + 1) := by gcongr
        _ ≤ 16 * (x * x * x) := by nlinarith
  · rcases j with i | j
    · refine sizedAux (sizedMvPoly_5 (sizedCard_4 𝒮 hB' hA' (hρ i)) _) (powBoundAux_50 hG g ?_)
        (powBoundAux_50 hG g ?_)
      · rw [← hxdef, toIntegerAux]
        calc (card σ + r) * (g * g) + g * g ≤ x * (x * x) + x * x := by gcongr
          _ ≤ 16 * (x * x * x) := by nlinarith
      · rw [← hxdef, toIntegerAux]
        calc g + ((card σ + r) * (g * (g + g + 1) + g * g + 1) + g * (g + g + 1) + ((card σ + r) * (g * g) + 1))
            ≤ x + (x * (x * (x + x + 1) + x * x + 1) + x * (x + x + 1) + (x * (x * x) + 1)) := by gcongr
          _ ≤ 16 * (x * x * x) := by nlinarith
    · refine sizedAux (sizedMvPoly_5 (sizedMvPoly_4 𝒮 hB' hA' e j) _) (powBoundAux_50 hG g ?_)
        (powBoundAux_50 hG g ?_)
      · rw [← hxdef, toIntegerAux]; nlinarith
      · rw [← hxdef, toIntegerAux]; nlinarith
  · intro S _ c t ϑ
    constructor
    · intro h j hPolyGtMap hD
      rw [elimEq_94] at hD
      obtain ⟨kAux, ht⟩ := h ((regularIffCoeff 𝒮 c t ϑ).2 ⟨hPolyGtMap, hD⟩)
      rcases j with i | j
      · simp only [Sum.elim_inl]
        rw [elimEq_94, mvPolyEq_73 𝒮 c t ϑ _ (hρ i).1 (valueNeZero_418 𝒮 (.inr i) hD), kAux i, zero_mul]
      · simp only [Sum.elim_inr]
        rw [elimEq_94, mvPolyEqInl_5]
        have hB0 := valueNeZero_418 𝒮 (.inl (e j)) hD
        have h2 := ht j
        simp only [FldZeroZero.coordVar] at h2
        rw [div_eq_iff hB0] at h2
        rw [h2, sub_self]
    · intro h hreg
      obtain ⟨hPolyGtMap, hD⟩ := (regularIffCoeff 𝒮 c t ϑ).1 hreg
      have hD' : evalDerivation (Sum.elim c Empty.elim) t ϑ (mvPolyEmpty_3 (guard 𝒮)) ≠ 0 := by rwa [elimEq_94]
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have hB0 := valueNeZero_418 𝒮 (.inr i) hD
        have h2 := h (.inl i) hPolyGtMap hD'
        simp only [Sum.elim_inl] at h2
        rw [elimEq_94, mvPolyEq_73 𝒮 c t ϑ _ (hρ i).1 hB0] at h2
        exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ hB0)
      · have hB0 := valueNeZero_418 𝒮 (.inl (e j)) hD
        have h2 := h (.inr j) hPolyGtMap hD'
        simp only [Sum.elim_inr] at h2
        rw [elimEq_94, mvPolyEqInl_5, sub_eq_zero] at h2
        simp only [FldZeroZero.coordVar]
        rw [div_eq_iff hB0, h2]
end Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
end
end

/- P.M02554 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open Fintype (card)
namespace HconjHKTheory
/-- 证明外层次数与各系数的规模界。 -/ theorem boundedDegree_7 {ν : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial ν ℤ)} (h : g ≤ g')
    (hq : NatDegreeBddDegreeCond g q) : NatDegreeBddDegreeCond g' q :=
  ⟨hq.1.trans h, fun k => MvPolyBddDegreeCond.boundedDegree h (hq.2 k)⟩
/-- 证明 (x + 2) ^ 4 ≤ G x。 -/ theorem powLeExp_8 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  unfold arithmeticAux
  calc (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) ((by norm_num : 4 ≤ 100).trans
      (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))
/-- 证明 K * y ≤ G y。 -/ theorem mulLeMax {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) {K : ℕ} (hK : K ≤ 2 * a * a + 1) (y : ℕ) : K * y ≤ G y := by
  refine le_trans ?_ (hG.2 y)
  unfold arithmeticAux
  have hX : a + 2 ≤ a + y + 2 := by omega
  have hK' : K ≤ (a + y + 2) * (a + y + 2) * (a + y + 2) := by nlinarith
  calc K * y ≤ ((a + y + 2) * (a + y + 2) * (a + y + 2)) * (a + y + 2) := Nat.mul_le_mul hK' (by omega)
    _ = (a + y + 2) ^ 4 := by ring
    _ ≤ (a + y + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) ((by norm_num : 4 ≤ 100).trans
      (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))
/-- 以 2 * a * a + 1 作为左端的上界。 -/ theorem powLeAdd_44 {a m r s : ℕ} (hs : s ≤ m) (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    m * r + m * ((m + r) ^ s * (m + r)) + 1 ≤ 2 * a * a + 1 := by
  have h1 : m + r + 1 ≤ a := (Nat.le_self_pow (by omega) _).trans ha
  have h2 : (m + r) ^ s * (m + r) ≤ a :=
    calc (m + r) ^ s * (m + r) = (m + r) ^ (s + 1) := (pow_succ _ _).symm
      _ ≤ (m + r + 1) ^ (s + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (m + r + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ a := ha
  have h3 : m * r ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
  have h4 : m * ((m + r) ^ s * (m + r)) ≤ a * a := Nat.mul_le_mul (by omega) h2
  nlinarith
/-- 证明条件 MvPolyCardCond_14。 -/ theorem emptyElimGt (oneLeExpExp : PolyMvPolyCond_29) {γ ι : Type} {s b B : ℕ} (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (D P : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) (hW : W.Monic) (hsizeAux_2 : NatDegreeBddDegreeCond b W)
    (hD : NatDegreeBddDegreeCond b D) (hP : NatDegreeBddDegreeCond b P) (hB : (b + 2) ^ 4 ≤ B)
    (Q : ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'], (γ → S) → (ι → S) → (Fin s → S') → S' → Prop)
    (hQ : ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S) (u : ι → S) (t : Fin s → S')
      (ϑ : S'), Q S S' c u t ϑ ↔ (evalDerivation (algebraMap S S' ∘ c) t ϑ W = 0 →
        evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ D ≠ 0 → evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ P = 0)) :
    MvPolyCardCond_14 (fun S _ _ c u => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), Q S S' c u t ϑ) B := by
  obtain ⟨κ, hκ, Y, hY, hiff⟩ := oneLeExpExp γ ι s b W D P hW hsizeAux_2 hD hP
  let f : γ ⊕ ι → γ ⊕ ι ⊕ Empty := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  refine ⟨Empty, κ, inferInstance, hκ, fun i => rename f (Y i), by simp,
    fun i => MvPolyBddDegreeCond.boundedDegree hB (MvPolyBddDegreeCond.boundedDegreeRename (hY i) f), ?_⟩
  intro S _ _ c u
  have hcomp : ∀ w : Empty → S, Sum.elim c (Sum.elim u w) ∘ f = Sum.elim c u := by
    intro w
    funext x
    rcases x with x | x <;> rfl
  constructor
  · intro h
    refine ⟨Empty.elim, fun i => ?_⟩
    rw [aeval_rename, hcomp]
    exact (hiff S c u).1 (fun S' _ _ t ϑ => (hQ S S' c u t ϑ).1 (h S' t ϑ)) i
  · rintro ⟨w, hw⟩ S' _ _ t ϑ
    refine (hQ S S' c u t ϑ).2 ?_
    refine (hiff S c u).2 (fun i => ?_) S' t ϑ
    have := hw i
    rwa [aeval_rename, hcomp] at this
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (n : ℕ)
/-- 规定左端为 0。 -/ def AlgebraMapRegularCond (b : Fin (card σ)) (i : Fin r) (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
    (u : CardCarrier_3 γ σ s r n → S) (t : Fin s → S') (ϑ : S') : Prop :=
  let c' := algebraMap S S' ∘ c
  𝒮.Regular c' t ϑ → ∑ l, aeval (𝒮.coordVar c' t ϑ) (pderiv l (ρ i)) *
    (𝒮.coordVar c' t ϑ l * 𝒮.valuationEq_9 c' t ϑ (Sum.elim (algebraMap S S' ∘ cardAux_32 u b) 0) l) = 0
/-- 规定左端为 0。 -/ def IntegralAt (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (S : Type) [Field S] (S' : Type) [Field S']
    [Algebra S S'] (c : γ → S) (u : CardCarrier_3 γ σ s r n → S) (t : Fin s → S') (ϑ : S') : Prop :=
  let c' := algebraMap S S' ∘ c
  𝒮.Regular c' t ϑ → ∀ y, 𝒮.adjugateEqPerm c' t ϑ I ≠ 0 →
    let v := 𝒮.valuationEq_9 c' t ϑ (Sum.elim (algebraMap S S' ∘ cardAux_32 u b) y)
    (∀ j, v (I j) = 0) → v l ^ n +
      ∑ k, aeval (fun I' => 𝒮.adjugateEqPerm c' t ϑ I' / 𝒮.adjugateEqPerm c' t ϑ I) (cardMvPoly u b I l k) * v l ^ (k : ℕ) = 0
/-- 逐一检验参数所需的条件。 -/ def cardCharZero : (Fin (card σ) × Fin r) ⊕ (Fin (card σ) × (Fin s → σ ⊕ Fin r) × (σ ⊕ Fin r)) →
    ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (CardCarrier_3 γ σ s r n → S) → Prop :=
  fun j S _ _ c u => match j with
    | .inl (b, i) => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), AlgebraMapRegularCond 𝒮 ρ n b i S S' c u t ϑ
    | .inr (b, I, l) => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        IntegralAt 𝒮 n b I l S S' c u t ϑ
/-- 证明两个条件等价。 -/ theorem iffInlInr (S : Type) [Field S] [CharZero S] (c : γ → S) (u : CardCarrier_3 γ σ s r n → S) :
    (∀ j, cardCharZero 𝒮 ρ n j S c u) ↔ RegularAlgebraMapCond 𝒮 ρ c n (cardAux_32 u) (cardMvPoly u) := by
  constructor
  · intro h S' _ _ t ϑ hreg b
    exact ⟨fun i => h (.inl (b, i)) S' t ϑ hreg, fun I y hm hvAux l => h (.inr (b, I, l)) S' t ϑ hreg y hm hvAux⟩
  · rintro h (⟨b, i⟩ | ⟨b, I, l⟩)
    · intro S' _ _ t ϑ hreg
      exact (h S' t ϑ hreg b).1 i
    · intro S' _ _ t ϑ hreg y hm _ hvAux
      exact (h S' t ϑ hreg b).2 I y hm hvAux l
end HconjHKTheory
open HconjHKTheory in
/-- 证明条件 ArithVariantsCond_52。 -/ theorem hsizeHmono : ArithVariantsCond_52 := by
  intro hframesAux oneLeExpExp htan hint a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hsize
  obtain ⟨hmono, hcongrA, hconj⟩ := hframesAux
  have hW : NatDegreeBddDegreeCond (G g) 𝒮.W :=
    boundedDegree_7 ((Nat.le_add_right g 2).trans ((Nat.le_self_pow (by norm_num : (4 : ℕ) ≠ 0) _).trans (powLeExp_8 hG g)))
      hsize.2.1
  have hB : (G g + 2) ^ 4 ≤ G^[2] g := powLeExp_8 hG (G g)
  have hpiece : ∀ j, MvPolyCardCond_14 (cardCharZero 𝒮 ρ n j) (G^[2] g) := by
    rintro (⟨b, i⟩ | ⟨b, I, l⟩)
    · obtain ⟨D, P, hD, hP, hiff⟩ := htan a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize b i
      exact emptyElimGt oneLeExpExp 𝒮.W D P 𝒮.monic hW hD hP hB (AlgebraMapRegularCond 𝒮 ρ n b i)
        (fun S _ S' _ _ c u t ϑ => hiff S S' c u t ϑ)
    · obtain ⟨D, P, hD, hP, hiff⟩ := hint a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize b I l
      exact emptyElimGt oneLeExpExp 𝒮.W D P 𝒮.monic hW hD hP hB (IntegralAt 𝒮 n b I l)
        (fun S _ S' _ _ c u t ϑ => hiff S S' c u t ϑ)
  have hK : card ((Fin (card σ) × Fin r) ⊕ (Fin (card σ) × (Fin s → σ ⊕ Fin r) × (σ ⊕ Fin r))) + 1 ≤
      2 * a * a + 1 := by
    simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using powLeAdd_44 hs ha
  exact hcongrA _ _ _ _ _ (iffInlInr 𝒮 ρ n) (hmono _ _ _ _ _ (mulLeMax hG hK (G^[2] g)) (hconj _ _ _ _ _ hpiece))
end Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
end
end

/- P.M26051 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open Fintype (card)
namespace ClauseEncodingTheory
/-- 证明 P 满足规模界 b'。 -/ theorem boundedDegree_8 {ι : Type} {b b' : ℕ} {P : MvPolynomial ι ℤ} (h : b ≤ b') (hP : BddDegA b P) : BddDegA b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩
/-- 证明 x ≤ G x。 -/ theorem addBound_9 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (x : ℕ) : x ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  calc x ≤ a + x + 2 := by omega
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
/-- 证明 G^[i] x ≤ G^[j] y。 -/ theorem powBoundAux_6 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) :
    G^[i] x ≤ G^[j] y := by
  have hk : ∀ k z, z ≤ G^[k] z := by
    intro k z
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans ((addBound_9 hG _).trans_eq (Function.iterate_succ_apply' G k z).symm)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (hxy.trans (hk k y))
/-- 证明 4 * x ≤ G x。 -/ theorem mulBoundAux_26 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (x : ℕ) : 4 * x ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  calc 4 * x ≤ (a + x + 2) * (a + x + 2) := by nlinarith
    _ = (a + x + 2) ^ 2 := (sq _).symm
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by omega : 2 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _))
/-- 证明 card (CardCarrier_3 γ σ s r n) ≤ G g。 -/ theorem cardBound_268 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
    (s r n g : ℕ)
    (hs : s ≤ card σ) (ha : (card σ + r + 1) ^ (card σ + 1) ≤ a) (hn : n ≤ g) (hγ : card γ ≤ g) :
    card (CardCarrier_3 γ σ s r n) ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  unfold arithmeticAux
  simp only [CardCarrier_3, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_unit]
  have hCardEqLeAddRight : card σ ≤ card σ + r := Nat.le_add_right _ _
  generalize card σ + r = p at *
  have hp : p + 1 ≤ a := (Nat.le_self_pow (by omega) _).trans ha
  have hps : p ^ s ≤ a :=
    (Nat.pow_le_pow_left (Nat.le_succ p) s).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans ha)
  have hng : (n + 1) ^ p ^ s ≤ (g + 1) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hps)
  have hMLtA : a + 1 ≤ a + g + 2 := by omega
  have hMg : g + 1 ≤ a + g + 2 := by omega
  have hM : 3 ≤ a + g + 2 := by omega
  generalize a + g + 2 = M at *
  have hNLeAdd : (n + 1) ^ p ^ s ≤ M ^ a := hng.trans (Nat.pow_le_pow_left hMg a)
  calc card σ * card γ + (card σ * (p ^ s * (p * (n * (n + 1) ^ p ^ s))) + (s + 1))
      ≤ M * M + (M * (M * (M * (M * M ^ a))) + M) := by
        gcongr <;> omega
    _ ≤ M ^ (a + 4) + (M ^ (a + 4) + M ^ (a + 4)) := by
        gcongr
        · rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
        · exact le_of_eq (by ring)
        · exact Nat.le_self_pow (by omega) _
    _ ≤ M * M ^ (a + 4) := by linarith [Nat.mul_le_mul_right (M ^ (a + 4)) hM]
    _ = M ^ (a + 5) := by ring
    _ ≤ M ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by omega : a + 5 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _))
end ClauseEncodingTheory
open ClauseEncodingTheory in
/-- 证明条件 ArithVariantsCond_38。 -/ theorem bGtEncoding : ArithVariantsCond_38 := by
  intro bGt encoding spanning clause a G G' step γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hsize
  obtain ⟨hG, hG'⟩ := step
  have h13 : G g ≤ G^[3] g := powBoundAux_6 hG (i := 1) (by norm_num) le_rfl
  have eReal_13 := bGt.2.2 γ (CardCarrier_3 γ σ s r n) Bool
    (fun j S _ _ c u => cond j (𝒮.Regular c (algHomLiftEquiv u) (inrDecode u) ∧ 𝒮.ValEqElimCond c (algHomLiftEquiv u) (inrDecode u) (cardAux_32 u))
      (RegularAlgebraMapCond 𝒮 ρ c n (cardAux_32 u) (cardMvPoly u))) (G^[3] g) (by
        rintro (_ | _)
        · exact clause a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize
        · exact bGt.1 _ _ _ _ _ h13 (spanning a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize))
  have hW := bGt.2.1 γ (CardCarrier_3 γ σ s r n) _
    (fun S _ _ c u => 𝒮.TotalDegreeRegularCond ρ c n (cardAux_32 u) (cardMvPoly u) (algHomLiftEquiv u) (inrDecode u)) _ (by
      intro S _ _ c u
      simp only [Bool.forall_bool, Bool.cond_true, Bool.cond_false]
      exact ⟨fun h => ⟨fun b I l k => ((encoding γ σ S s r n).1 u b I l k).1, h.2.1, h.2.2, h.1⟩,
        fun h => ⟨h.2.2.2, h.2.1, h.2.2.1⟩⟩)
    eReal_13
  obtain ⟨α, κ, _, _, Y, hα, hY, hiff⟩ := hW
  simp only [Fintype.card_bool] at hα hY
  have h3 : 3 * G^[3] g ≤ G' g := by
    have h4 : 4 * G^[3] g ≤ G^[4] g := by
      rw [Function.iterate_succ_apply']; exact mulBoundAux_26 hG _
    have hPowEqPowBound_2 : G^[4] g ≤ G^[9] g := powBoundAux_6 hG (by norm_num) le_rfl
    have := hG' g
    omega
  have hcard : card (CardCarrier_3 γ σ s r n) + card α ≤ G' g := by
    have h1 := cardBound_268 hG γ σ s r n g hs ha hn hsize.1
    have h4 : 4 * G^[3] g ≤ G^[4] g := by
      rw [Function.iterate_succ_apply']; exact mulBoundAux_26 hG _
    have hPowEqPowBound_2 : G^[4] g ≤ G^[9] g := powBoundAux_6 hG (by norm_num) le_rfl
    have := hG' g
    omega
  refine ⟨CardCarrier_3 γ σ s r n ⊕ α, κ, inferInstance, inferInstance, Y, by rwa [Fintype.card_sum],
    fun i => boundedDegree_8 (by omega) (hY i), fun S _ _ c => ⟨?_, ?_⟩⟩
  · rintro z q t₀ germAux_16 hw
    obtain ⟨u, rfl, rfl, rfl, rfl⟩ := (encoding γ σ S s r n).2 z q t₀ germAux_16 hw.1
    obtain ⟨w, hw⟩ := (hiff S c u).1 hw
    exact ⟨Sum.elim u w, hw⟩
  · intro y hy
    have hw := (hiff S c (y ∘ Sum.inl)).2 ⟨y ∘ Sum.inr, by rwa [Sum.elim_comp_inl_inr]⟩
    refine ⟨_, _, _, _, hw, fun b k => ⟨_, rfl⟩, fun b I l k e => ?_⟩
    exact Set.insert_subset_insert (Set.range_comp_subset_range _ _)
      (((encoding γ σ S s r n).1 (y ∘ Sum.inl) b I l k).2 e)
end Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
end
end

/- P.M77777 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
open MvPolynomial
open Fintype (card)
namespace EncodeExponentTheory
section Exponent
variable {ν : Type} [Fintype ν] {n : ℕ}
/-- 由 symm 构造 stageMultiplicity。 -/ def stageMultiplicity (m : ν → Fin (n + 1)) : ν →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)
/-- 由定义得 stageMultiplicity m i = m i。 -/ theorem natAbsEq_13 (m : ν → Fin (n + 1)) (i : ν) : stageMultiplicity m i = m i := rfl
/-- 证明单射性。 -/ theorem injectiveAux_65 : Function.Injective (stageMultiplicity (ν := ν) (n := n)) := by
  intro m m' h
  funext i
  exact Fin.ext (by simpa [natAbsEq_13] using DFunLike.congr_fun h i)
/-- 化简左端为 ∑ i, (m i : ℕ)。 -/ theorem sumEq_734 (m : ν → Fin (n + 1)) : ((stageMultiplicity m).sum fun _ e => e) = ∑ i, (m i : ℕ) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl
/-- 选取 m 使 ∑ i, (m i : ℕ) ≤ n。 -/ theorem sumEq_812 (α : ν →₀ ℕ) (h : (α.sum fun _ e => e) ≤ n) :
    ∃ m : ν → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ stageMultiplicity m = α := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  refine ⟨fun i => ⟨α i, Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)).trans h)⟩, h, ?_⟩
  ext i
  rfl
end Exponent
section Decode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ}
  (u : CardCarrier_3 γ σ s r n → S) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n)
/-- 给出 cardMvPoly u b I l k 的等价表达式。 -/ theorem addGtMonom_2 : cardMvPoly u b I l k = ∑ m ∈ Finset.univ.filter
    (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    monomial (stageMultiplicity m) (u (.inr (.inl (b, I, l, k, m)))) := rfl
/-- 化简左端为 u (.inr (.inl (b, I, l, k, m)))。 -/ theorem coeffEqInr (m : (Fin s → σ ⊕ Fin r) → Fin (n + 1)) (hm : ∑ i, (m i : ℕ) ≤ n) :
    (cardMvPoly u b I l k).coeff (stageMultiplicity m) = u (.inr (.inl (b, I, l, k, m))) := by
  rw [addGtMonom_2, coeff_sum, Finset.sum_eq_single m]
  · rw [coeff_monomial]
    exact ite_eq_left_iff.2 fun h => (h rfl).elim
  · intro m' _ hNeA
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => (hNeA (injectiveAux_65 h)).elim
  · intro hm'
    simp [hm] at hm'
/-- 证明 (cardMvPoly u b I l k).coeff α = 0。 -/ theorem coeffEqZero_98 (α : (Fin s → σ ⊕ Fin r) →₀ ℕ)
    (h : ∀ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n → stageMultiplicity m ≠ α) :
    (cardMvPoly u b I l k).coeff α = 0 := by
  rw [addGtMonom_2, coeff_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [coeff_monomial]
  exact ite_eq_right_iff.2 fun h' => (h m (Finset.mem_filter.1 hm).2 h').elim
/-- 证明 (cardMvPoly u b I l k).totalDegree ≤ n。 -/ theorem totalDegreeLeN_6 : (cardMvPoly u b I l k).totalDegree ≤ n := by
  rw [addGtMonom_2]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((sumEq_734 m).le.trans (Finset.mem_filter.1 hm).2)
/-- 分类得左端属于 insert 0 (Set.range u)。 -/ theorem coeffMemInsert (α : (Fin s → σ ⊕ Fin r) →₀ ℕ) :
    (cardMvPoly u b I l k).coeff α ∈ insert 0 (Set.range u) := by
  by_cases h : ∃ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ stageMultiplicity m = α
  · obtain ⟨m, hm, rfl⟩ := h
    rw [coeffEqInr u b I l k m hm]
    exact Set.mem_insert_of_mem _ ⟨_, rfl⟩
  · push Not at h
    rw [coeffEqZero_98 u b I l k α h]
    exact Set.mem_insert _ _
end Decode
section Encode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ}
/-- 按构造子分别给出 computableGtEncodable 的值。 -/ def computableGtEncodable (z : Fin (card σ) → γ → S)
    (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S)
    (t₀ : Fin s → S) (germAux_16 : S) : CardCarrier_3 γ σ s r n → S
  | .inl (b, k) => z b k
  | .inr (.inl (b, I, l, k, m)) => (q b I l k).coeff (stageMultiplicity m)
  | .inr (.inr (.inl j)) => t₀ j
  | .inr (.inr (.inr _)) => germAux_16
/-- 化简左端为 q。 -/ theorem pushNotAux_35 (z : Fin (card σ) → γ → S)
    (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S)
    (t₀ : Fin s → S) (germAux_16 : S) (hq : ∀ b I l k, (q b I l k).totalDegree ≤ n) :
    cardMvPoly (computableGtEncodable (γ := γ) z q t₀ germAux_16) = q := by
  funext b I l k
  ext α
  by_cases h : ∃ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ stageMultiplicity m = α
  · obtain ⟨m, hm, rfl⟩ := h
    rw [coeffEqInr _ b I l k m hm]
    rfl
  · push Not at h
    rw [coeffEqZero_98 _ b I l k α h]
    by_contra hNeA
    obtain ⟨m, hm, he⟩ := sumEq_812 α
      ((le_totalDegree (mem_support_iff.2 (Ne.symm hNeA))).trans (hq b I l k))
    exact h m hm he
end Encode
end EncodeExponentTheory
/-- 证明条件 TotalDegreeCoeffCond_5。 -/ theorem pushNotAux_19 : TotalDegreeCoeffCond_5 := by
  intro γ σ S _ _ _ s r n
  exact ⟨fun u b I l k => ⟨EncodeExponentTheory.totalDegreeLeN_6 u b I l k, EncodeExponentTheory.coeffMemInsert u b I l k⟩,
    fun z q t₀ germAux_16 hq => ⟨EncodeExponentTheory.computableGtEncodable z q t₀ germAux_16, rfl, EncodeExponentTheory.pushNotAux_35 z q t₀ germAux_16 hq, rfl, rfl⟩⟩
end Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
end
end

/- P.M54662 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
open Polynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.Variants.TowerComparisons.SubEqCases.SmulModByMonicModByMonicHomApplyTheory
namespace InjectiveIdHWTheory
/-- 化简左端为 evalDerivation c t θ W。 -/ theorem elimEq_17 {γ ι S : Type} [CommRing S] {s : ℕ} (c : γ → S) (u : ι → S) (t : Fin s → S) (θ : S)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalDerivation (Sum.elim c u) t θ (W.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom) =
      evalDerivation c t θ W := by
  unfold evalDerivation
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => by simp [derivationAux_2]) (fun i => ?_)
  cases i <;> simp [derivationAux_2]
/-- 证明所给表示的规模界。 -/ theorem sizedAux_10 {τ : Type} {b : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (h : NatDegreeBddDegreeCond b F) :
    Sized b b F := h
end InjectiveIdHWTheory
open InjectiveIdHWTheory in
/-- 证明条件 ArithVariantsCond_35。 -/ theorem polynomialMvPoly_53 : ArithVariantsCond_35 := by
  intro _ γ ι s b W D P hW hsizeAux_2 hDb hPb
  classical
  set W' : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
    W.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom with mvPolyRename_18
  have hW' : W'.Monic := hW.map _
  have hdegAux : W'.natDegree = W.natDegree := hW.natDegree_map _
  set F := Polynomial.modByMonic ((D * P) ^ W'.natDegree) W' with hF
  have hFinitePlaceEq_11 : Sized b b W' := by
    refine ⟨natDegree_map_le.trans hsizeAux_2.1, fun k => ?_⟩
    rw [coeff_map]
    have hinj : Function.Injective (Sum.map (Sum.inl : γ → γ ⊕ ι) (id : Fin s → Fin s)) :=
      Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩
    exact Arithmetic.SuperellipticCurves.ExplicitInequalities.MvPDen.MvPolyBddDegreeCond_12.boundedDegreeRename hinj (hsizeAux_2.2 k)
  have hsF : Sized b ((b + 2) ^ 4) F := by
    have h1 := sizedAux_3 (sizedAux_10 hDb) (sizedAux_10 hPb)
    have h2 := sizedAux_12 h1 W'.natDegree
    have hd : W'.natDegree ≤ b := hdegAux ▸ hsizeAux_2.1
    have h3 := sizedAux_15 hW' hFinitePlaceEq_11 h2
    refine sizedAux h3 le_rfl ?_
    have e1 : W'.natDegree * (b + b) ≤ b * (2 * b) := by nlinarith
    have e2 : W'.natDegree * (b + b + (b + 1) + (W'.natDegree + 1) * (b + b + 1)) ≤
        b * (3 * b + 1 + (b + 1) * (2 * b + 1)) := by
      apply Nat.mul_le_mul hd
      have : (W'.natDegree + 1) * (b + b + 1) ≤ (b + 1) * (2 * b + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have e3A : (b + 1) * (W'.natDegree * (b + b)) ≤ (b + 1) * (b * (2 * b)) := Nat.mul_le_mul_left _ e1
    calc _ ≤ b * (3 * b + 1 + (b + 1) * (2 * b + 1)) + (b + 1) * (b * (2 * b)) + (b * (2 * b) + 2) := by
          linarith
      _ ≤ (b + 2) ^ 4 := by
          ring_nf
          nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 4), Nat.zero_le (b ^ 2)]
  obtain ⟨κ, _, E, hE, hiff⟩ := EvalMvPolyCond.specIffMvPoly F _ hsF.2
  refine ⟨κ, inferInstance, E, hE, fun S _ c u => ?_⟩
  rw [← hiff S (Sum.elim c u), hF, ← MapModByMonicPowEqZeroIffTheory.evalDerivationIffNatDegree (Sum.elim c u) hW']
  refine forall_congr' fun S' => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun t =>
    forall_congr' fun θ => ?_
  have hcomp : algebraMap S S' ∘ Sum.elim c u = Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u) := by
    funext x; cases x <;> rfl
  rw [hcomp, elimEq_17]
  have hmul : evalDerivation (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ (D * P) =
      evalDerivation (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ D *
        evalDerivation (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ P := by
    simp [evalDerivation, eval₂_mul]
  rw [hmul]
  constructor
  · intro h hPolyGtMap
    by_cases hD : evalDerivation (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ D = 0
    · rw [hD, zero_mul]
    · rw [h hPolyGtMap hD, mul_zero]
  · intro h hPolyGtMap hD
    exact (mul_eq_zero.mp (h hPolyGtMap)).resolve_left hD
end Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
end
end

/- P.M60775 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm
open Fintype (card)
namespace ColumnAxioms
/-- 逐点证明两侧 elim 的值相同。 -/ private theorem elimEq_43 {γ ι J S : Type} {α : J → Type} (c : γ → S) (u : ι → S) (w : (Σ j, α j) → S) (j : J) :
    Sum.elim c (Sum.elim u w) ∘ Sum.map id (Sum.map id (Sigma.mk j)) = Sum.elim c (Sum.elim u (w ∘ Sigma.mk j)) := by
  funext x
  rcases x with x | x | x <;> rfl
end ColumnAxioms
/-- 证明条件 CharZeroCond_9。 -/ theorem hcardBddDegree_2 : CharZeroCond_9 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro γ ι P b b' hb ⟨α, κ, hα, hκ, Y, hcard, hY, hP⟩
    exact ⟨α, κ, hα, hκ, Y, hcard.trans hb, fun i => MvPolyBddDegreeCond.boundedDegree hb (hY i), hP⟩
  · rintro γ ι P Q b hPQ ⟨α, κ, hα, hκ, Y, hcard, hY, hP⟩
    exact ⟨α, κ, hα, hκ, Y, hcard, hY, fun S _ _ c u => (hPQ S c u).symm.trans (hP S c u)⟩
  · intro γ ι J _ P b h
    choose α κ hα hκ Y hcard hY hP using h
    refine ⟨Σ j, α j, Σ j, κ j, inferInstance, inferInstance,
      fun i => rename (Sum.map id (Sum.map id (Sigma.mk i.1))) (Y i.1 i.2), ?_, ?_, ?_⟩
    · rw [Fintype.card_sigma]
      calc ∑ j, card (α j) ≤ ∑ _j : J, b := Finset.sum_le_sum fun j _ => hcard j
        _ = card J * b := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ (card J + 1) * b := Nat.mul_le_mul_right _ (Nat.le_succ _)
    · intro i
      exact MvPolyBddDegreeCond.boundedDegree (Nat.le_mul_of_pos_left b (Nat.succ_pos _))
        (MvPolyBddDegreeCond.boundedDegreeRename (hY i.1 i.2) _)
    · intro S _ _ c u
      refine (forall_congr' fun j => hP j S c u).trans ⟨fun h => ?_, fun ⟨w, hw⟩ j => ?_⟩
      · choose w hw using h
        refine ⟨fun x => w x.1 x.2, fun i => ?_⟩
        rw [aeval_rename, ColumnAxioms.elimEq_43]
        exact hw i.1 i.2
      · refine ⟨w ∘ Sigma.mk j, fun i => ?_⟩
        have hi := hw ⟨j, i⟩
        rwa [aeval_rename, ColumnAxioms.elimEq_43] at hi
end Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
end
end

/- P.M93123 -/
section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
/-- 证明条件 HeightTransferCond_50。 -/ theorem arithmeticAux_192 (bGt : CharZeroCond_9) (remainder : IsDomainPolyCond) (roots : ArithVariantsCond_35) (encoding : TotalDegreeCoeffCond_5)
    (spanning : MvPolyCardCond_38) (remainderAux : MvPolyCardCond_31) (integral : MvPolyCardCond_28)
    (clause : ArithVariantsCond_52) (witness : ArithVariantsCond_38) (hWSized : MvPolyCardCond_36) (valid : ArithVariantsCond_36) :
    Arithmetic.V.SubIffFam.HeightTransferCond_50 := fun a G G' h =>
  ⟨witness bGt encoding spanning (clause bGt (roots remainder) remainderAux integral) a G G' h,
    valid (roots remainder) hWSized a G G' h⟩
end Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
end

/- P.M45911 -/
section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
open Polynomial
/-- 证明条件 IsDomainPolyCond。 -/ theorem modByMonicEqZeroIffDvdAeval : IsDomainPolyCond := by
  intro R _ _ W f hW
  refine ⟨NilpotentIffMemPrimePowerBasisAuxTheory.natDegreeEqZero hW, fun h K _ _ ϑ hValuePos_4 => ?_⟩
  rw [modByMonic_eq_zero_iff_dvd hW] at h
  obtain ⟨q, hq⟩ := h
  have h2 : aeval ϑ f ^ W.natDegree = 0 := by
    rw [← map_pow, hq, map_mul, hValuePos_4, zero_mul]
  exact pow_eq_zero_iff'.mp h2 |>.1
end Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond
end

/- P.M34494 -/
section
namespace Arithmetic.V.SubIffFam
/-- 由 arithmeticAux_192 推出 HeightTransferCond_50。 -/ theorem arithmeticVariants_11 : HeightTransferCond_50 :=
  Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond.arithmeticAux_192 Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond.hcardBddDegree_2
    Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond.modByMonicEqZeroIffDvdAeval Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond.polynomialMvPoly_53
    Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond.pushNotAux_19 Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond.haCard
    Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond.cardCardSum_2 Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond.cardPos_7
    Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond.hsizeHmono Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond.bGtEncoding
    Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond.hWSized Arithmetic.Variants.TowerComparisons.SubEqCases.SystemValCond.hRootHsize
end Arithmetic.V.SubIffFam
end

/- P.M44482 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Arithmetic.submoduleMatrix.NumberFieldSide (supportCoeff)
open Fintype (card)
namespace VariantsHeightTransferCond
/-- 归纳得 pderiv l (rename f P) = 0。 -/ theorem pderivEqZero_3 {α β : Type} (f : α → β) (P : MvPolynomial α ℤ) {l : β} (hl : ∀ k, f k ≠ l) :
    pderiv l (rename f P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp => simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply, hl k]
/-- 证明 supportCoeff (rename f P) = supportCoeff P。 -/ theorem supportCoeffEq_5 {α β : Type} {f : α → β} (hf : Function.Injective f) (P : MvPolynomial α ℤ) :
    supportCoeff (rename f P) = supportCoeff P := by
  classical
  unfold supportCoeff
  rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]
/-- 证明 P 满足规模界 g'。 -/ theorem boundedDegree {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : BddDegA g P) (hg : g ≤ g') : BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩
/-- 证明外层次数与各系数的规模界。 -/ theorem boundedDegree_7 {τ : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial τ ℤ)} (h : NatDegreeBddDegreeCond g P)
    (hg : g ≤ g') : NatDegreeBddDegreeCond g' P :=
  ⟨h.1.trans hg, fun k => boundedDegree (h.2 k) hg⟩
/-- 证明左端非零。 -/ theorem derivativeNeZero {γ ι K : Type} [Field K] [CharZero K] (c : γ → K) (T : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hmonAux : W.Monic) (hPolyGtMap : evalDerivation c T ϑ W = 0)
    (hminAux : Arithmetic.V.MvPolyPolyRootClsData.DegreeEvalDerivationCond c T ϑ W) : evalDerivation c T ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : 1 ≤ W.natDegree := by
    by_contra h0
    have hW1Impl : W = 1 := hmonAux.natDegree_eq_zero.1 (by omega)
    subst hW1Impl
    simp [evalDerivation] at hPolyGtMap
  have := hminAux _ (Polynomial.degree_derivative_lt hmonAux.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, hmonAux.coeff_natDegree, one_mul] at this
  simp only [derivationAux_2, map_add, map_natCast, map_one] at this
  norm_cast at this
/-- 估计 card (DualCondCond_4.supportAux_2 φ) 的上界。 -/ theorem cardLePow_36 {ι : Type} [Fintype ι] (φ : ι → MvPolynomial ι ℤ) {a D : ℕ} (hι : card ι ≤ a) (hPowBd85 : a ≤ D)
    (hD : ∀ o, (φ o).totalDegree ≤ D) : card (DualCondCond_4.supportAux_2 φ) ≤ (D + 1) ^ (a + 1) := by
  classical
  rw [Fintype.card_sigma]
  calc ∑ o, card (φ o).support ≤ ∑ _o : ι, (D + 1) ^ a := Finset.sum_le_sum fun o _ => by
        rw [Fintype.card_coe]
        exact (DualCondCond_4.supportLeTotalDegree _ (hD o)).trans (Nat.pow_le_pow_right (Nat.succ_pos D) hι)
    _ = card ι * (D + 1) ^ a := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ (D + 1) * (D + 1) ^ a := Nat.mul_le_mul_right _ (by omega)
    _ = (D + 1) ^ (a + 1) := by ring
/-- 以 D * Real.log X 作为系数的上界。 -/ theorem coeffLeNatDegree {τ : Type} {X D : ℕ} (hX : 1 ≤ X) {P : MvPolynomial τ ℤ} (hP : supportCoeff P ≤ X ^ D) (m : τ →₀ ℕ) :
    AbcStatement.ht ((P.coeff m : ℤ) : ℚ) ≤ D * Real.log X := by
  have h1 : (P.coeff m).natAbs ≤ X ^ D := by
    by_cases hm : m ∈ P.support
    · exact (Finset.single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hP
    · simp [notMem_support_iff.mp hm]
  have := NumIntCastDenIntCastTheory.abcStatementLeLog _ (X ^ D) (Nat.one_le_pow _ _ (by omega)) h1
  rwa [Nat.cast_pow, Real.log_pow] at this
/-- 以 size (L + 2 * dimA a 2) 作为左端的上界。 -/ theorem powLeSize_5 (hcastAux : MonotoneCondCond) (a L D g : ℕ) (hD : D = size (L + dimA a 2))
    (hg : g = (D + 1) ^ (a + 1) * 2 ^ (a + 2)) : (arithmeticAux a)^[729] g * (g * D + 2) ≤ size (L + 2 * dimA a 2) := by
  have hD0 : D ≤ 2 ^ 2 ^ (L + dimA a 2) := le_of_eq hD
  have hD1 : D + 1 ≤ 2 ^ 2 ^ (L + dimA a 2 + 1) := DualCondCond_4.towerEq hD0 Nat.one_le_two_pow
  have hDa : (D + 1) ^ (a + 1) ≤ 2 ^ 2 ^ (L + dimA a 2 + 1 + (a + 1)) :=
    DualCondCond_4.powBoundAux_198 hD1 Nat.lt_two_pow_self.le
  have h2aImpl : 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + dimA a 2 + a + 2) :=
    (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le).trans (DualCondCond_4.monotoneTower (by omega))
  have hg1 : g ≤ 2 ^ 2 ^ (L + dimA a 2 + a + 2 + 1) := by
    rw [hg]; exact DualCondCond_4.mulLePow_14 (hDa.trans (DualCondCond_4.monotoneTower (by omega))) h2aImpl
  have hCastSuccEq : D ≤ 2 ^ 2 ^ (L + dimA a 2 + a + 2 + 1) := hD0.trans (DualCondCond_4.monotoneTower (by omega))
  have hDiscrEqOne : g * D ≤ 2 ^ 2 ^ (L + dimA a 2 + a + 2 + 1 + 1) := DualCondCond_4.mulLePow_14 hg1 hCastSuccEq
  have h2 : 2 ≤ 2 ^ 2 ^ (L + dimA a 2 + a + 2 + 1 + 1) :=
    (DualCondCond_4.yLeTower 2).trans (DualCondCond_4.monotoneTower (by omega))
  have hDimEq_25 : g * D + 2 ≤ 2 ^ 2 ^ (L + dimA a 2 + a + 2 + 1 + 1 + 1) := DualCondCond_4.towerEq hDiscrEqOne h2
  have ha : a ≤ 2 ^ 2 ^ (L + dimA a 2 + a + 2 + 1) :=
    (DualCondCond_4.yLeTower a).trans (DualCondCond_4.monotoneTower (by omega))
  have hagImpl : a + g ≤ 2 ^ 2 ^ (L + dimA a 2 + a + 2 + 1 + 1) := DualCondCond_4.towerEq ha hg1
  have hag2 : a + g + 2 ≤ 2 ^ 2 ^ (L + dimA a 2 + a + 2 + 1 + 1 + 1) := DualCondCond_4.towerEq hagImpl h2
  have hexpAux : (a + 11) ^ (2 * 729) ≤ 2 ^ ((a + 4) * 1458) := by
    rw [show 2 * 729 = 1458 by norm_num, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have : a < 2 ^ a := Nat.lt_two_pow_self
    have h : 2 ^ (a + 4) = 16 * 2 ^ a := by rw [pow_add]; ring
    omega
  have hitAux : (arithmeticAux a)^[729] g ≤ 2 ^ 2 ^ (L + dimA a 2 + a + 2 + 1 + 1 + 1 + (a + 4) * 1458) :=
    ((hcastAux a).2.1 729 g).trans (DualCondCond_4.powBoundAux_198 hag2 hexpAux)
  have hfin := DualCondCond_4.mulLePow_14 hitAux (hDimEq_25.trans (DualCondCond_4.monotoneTower (by omega)))
  refine hfin.trans (DualCondCond_4.monotoneTower ?_)
  have hc : dimA a 2 = (1000 * (a + 1)) ^ 2 := rfl
  have key : 1459 * a + 5838 ≤ dimA a 2 := by rw [hc]; nlinarith
  omega
end VariantsHeightTransferCond
open VariantsHeightTransferCond in
/-- 证明条件 VariantsHeightTransferCond。 -/ theorem hbasicAlgIndependent : VariantsHeightTransferCond := by
  classical
  intro hcastAux hgen hreg hDepPos_3 hparA F σ _ _ _ _ 𝒢 a X L s r e j ξ hR hU hξ
  have hX : 2 ≤ X := hR.2.2.1
  have hsa : 𝒢.s ≤ a := hR.1
  have hALeL : a ≤ L := hR.2.1
  obtain ⟨-, hbasic, hsum, -⟩ := hreg F 𝒢 a X L
  let y : Fin s → 𝒢.K := 𝒢.T ∘ j
  have hind : AlgebraicIndependent ℚ y := 𝒢.basis.1.comp j j.injective
  have hHbasicEq : ∀ b, 𝒢.CoeffEvalH X L (y b) := fun b => (hbasic hX).2 _
  have hderAux : ∀ f : 𝒢.K, ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (y b) = 0) → d f = 0 := by
    intro f d hd
    have h0 : ∀ i, d (𝒢.T i) = 0 := fun i => by simpa [y] using hd (j.symm i)
    rw [hsum d]
    simp [h0]
  choose P hPs hP0 hNatDegreeLeN using fun l : σ ⊕ Fin r =>
    (hDepPos_3 F 𝒢 (Fin s) y).2 a X L (ξ l) hR hind hHbasicEq (hU.2 l).1 (hderAux (ξ l))
  let v : σ ⊕ Fin r → Option (Fin s) → σ ⊕ Fin r := fun l o => o.elim l fun b => Sum.inl (e b)
  have hToPairEq : ∀ l, ξ ∘ v l = fun o : Option (Fin s) => o.elim (ξ l) y := by
    intro l; funext o
    rcases o with _ | b
    · rfl
    · exact congrFun hξ b
  let e' : Fin s ↪ σ ⊕ Fin r := ⟨fun b => Sum.inl (e b), fun b b' h => e.injective (Sum.inl_injective h)⟩
  have hxe : ξ ∘ e' = 𝒢.T ∘ j := funext fun b => congrFun hξ b
  let T : Finset (σ ⊕ Fin r) := Finset.univ.map e'
  have hInjectiveEq_5 : ∀ l, l ∉ T → Function.Injective (v l) := by
    intro l hl o o' h
    have hl' : ∀ b, Sum.inl (e b) ≠ l := fun b hb => hl (Finset.mem_map.2 ⟨b, Finset.mem_univ _, hb⟩)
    rcases o with _ | b <;> rcases o' with _ | b'
    · rfl
    · exact (hl' b' h.symm).elim
    · exact (hl' b h).elim
    · exact congrArg some (e.injective (Sum.inl_injective h))
  let φ : σ ⊕ Fin r → MvPolynomial (σ ⊕ Fin r) ℤ := fun l => if l ∈ T then 0 else rename (v l) (P l)
  have hφ : ∀ l, l ∉ T → φ l = rename (v l) (P l) := fun l hl => if_neg hl
  have hcast : ∀ (Q : MvPolynomial (σ ⊕ Fin r) ℤ), aeval ξ (map (Int.castRingHom ℚ) Q) = aeval ξ Q := by
    intro Q; rw [← algebraMap_int_eq, aeval_map_algebraMap]
  have hDetDistinct : ∀ l, l ∉ T → aeval ξ (φ l) = 0 := fun l hl => by
    rw [hφ l hl, aeval_rename, hToPairEq l]; exact hP0 l
  have hAevalDistinct_43 : ∀ l, l ∉ T → aeval ξ (pderiv l (φ l)) ≠ 0 := by
    intro l hl h0
    have key : pderiv l (rename (v l) (P l)) = rename (v l) (pderiv none (P l)) := pderiv_rename (hInjectiveEq_5 l hl) none (P l)
    rw [hφ l hl, key, aeval_rename, hToPairEq l] at h0
    apply hNatDegreeLeN l
    have hmem : ∀ o : Option (Fin s), o.elim (ξ l) y ∈ 𝒢.z.A := by
      rintro (_ | b)
      · exact (hU.2 l).1.1
      · exact 𝒢.mem _
    have := (mvPolyEq_3 𝒢.z (fun o : Option (Fin s) => o.elim (ξ l) y) hmem (pderiv none (P l))).2
    rw [h0, valEqZero2] at this
    exact this.symm
  have hAevalEq_16 : ∀ i, i ∉ T → ∀ l, l ≠ i → l ∉ T → pderiv l (φ i) = 0 := by
    intro i hi l hli hl
    rw [hφ i hi]
    refine pderivEqZero_3 _ _ fun o => ?_
    rcases o with _ | b
    · exact Ne.symm hli
    · exact fun h => hl (Finset.mem_map.2 ⟨b, Finset.mem_univ _, h⟩)
  have hEt : AevalPderivCond T (fun i => map (Int.castRingHom ℚ) (φ i)) ξ := by
    refine ⟨fun i hi => ?_, fun w hw hrel => ?_⟩
    · dsimp only
      rw [hcast]; exact hDetDistinct i hi
    · funext l
      by_cases hl : l ∈ T
      · exact hw l hl
      · have h := hrel l hl
        dsimp only at h
        rw [Finset.sum_eq_single l] at h
        · rw [pderiv_map, hcast] at h
          exact (mul_eq_zero.1 h).resolve_right (hAevalDistinct_43 l hl)
        · intro l' _ hl'
          by_cases hTMembership_4 : l' ∈ T
          · rw [hw l' hTMembership_4, zero_mul]
          · rw [pderiv_map, hcast, hAevalEq_16 l hl l' hl' hTMembership_4, map_zero, mul_zero]
        · intro h'; exact absurd (Finset.mem_univ l) h'
  obtain ⟨D, hD⟩ : ∃ D, D = size (L + dimA a 2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (D + 1) ^ (a + 1) * 2 ^ (a + 2) := ⟨_, rfl⟩
  have hι : card (σ ⊕ Fin r) ≤ a := hU.1
  have hPowBd85 : a ≤ D := hALeL.trans ((szBd3 L).trans (by rw [hD]; exact sizeBound_2 (by omega)))
  have hdegAux : ∀ o, (φ o).totalDegree ≤ D := by
    intro o
    by_cases ho : o ∈ T
    · simp [φ, ho]
    · rw [hφ o ho]; exact (totalDegree_rename_le _ _).trans ((hPs o).1.trans hD.symm.le)
  have hnorm : ∀ o, supportCoeff (φ o) ≤ X ^ D := by
    intro o
    by_cases ho : o ∈ T
    · simp [φ, ho, supportCoeff]
    · rw [hφ o ho, supportCoeffEq_5 (hInjectiveEq_5 o ho), hD]; exact (hPs o).2
  have hcard : card (DualCondCond_4.supportAux_2 φ) ≤ g :=
    (cardLePow_36 φ hι hPowBd85 hdegAux).trans (by rw [hg]; exact Nat.le_mul_of_pos_right _ (by positivity))
  have hAlgebraMapEq_32 : card (σ ⊕ Fin r) ≤ 2 ^ (a + 2) :=
    hι.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega)))
  have hbdAux : ∀ o, BddDegA g (DualCondCond_4.specIdentity φ o) := fun o =>
    boundedDegree (DualCondCond_4.specEqBound φ a D hAlgebraMapEq_32 o (hdegAux o))
      (by rw [hg]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _))
  have hUniv : AevalPderivCond (Finset.univ.map e')
      (fun i => subst (fun k => (DualCondCond_4.mat74 φ k : ℚ)) (DualCondCond_4.specIdentity φ i)) ξ := by
    simp only [DualCondCond_4.matrixEqCastRingHom]; exact hEt
  have hAlgIndependentEq_19 : AlgebraicIndependent ℚ (ξ ∘ e') := by rw [hxe]; exact hind
  obtain ⟨γ', hγ', c', jjImpl, θ, W, B, A, hHspec_3, hθ, hsizeAux_2, hBBound_6, hAb, hmonAux, hlast⟩ :=
    hgen a g s ℚ 𝒢.K (DualCondCond_4.supportAux_2 φ) (σ ⊕ Fin r) (fun k => (DualCondCond_4.mat74 φ k : ℚ)) e'
      (fun l => DualCondCond_4.specIdentity φ l) ξ hι hcard hbdAux hUniv hAlgIndependentEq_19
  obtain ⟨hPolyGtMap, hminAux, hB0, hAx⟩ := hlast
  generalize hG : (arithmeticAux a)^[729] g = G at hHspec_3 hθ hsizeAux_2 hBBound_6 hAb
  have hValueNonneg_35 := powLeSize_5 hcastAux a L D g hD hg
  rw [hG] at hValueNonneg_35
  have hN : G ≤ size (L + 2 * dimA a 2) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hValueNonneg_35
  have hAlgebraMapEq_40 : evalDerivation (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (derivationAux_2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) W = 0 := by
    rw [← hxe]; exact hPolyGtMap
  have hminImpl_2 : Arithmetic.V.MvPolyPolyRootClsData.DegreeEvalDerivationCond (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j)
      (derivationAux_2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) W := by
    rw [← hxe]; exact hminAux
  have hB0' : evalDerivation (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (derivationAux_2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) B ≠ 0 := by
    rw [← hxe]; exact hB0
  have hAlgebraMapEq_74 : ∀ l, evalDerivation (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (derivationAux_2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) B * ξ l =
      evalDerivation (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (derivationAux_2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) (A l) := by
    rw [← hxe]; exact hAx
  have hLogEqLogLeLog : 1 ≤ 2 * Real.log X := by
    have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
    have := Real.log_two_gt_d9
    linarith
  have hLogNonneg : 0 ≤ Real.log X := by linarith
  have hIteratedPreimageMembership : ∑ k, AbcStatement.ht ((DualCondCond_4.mat74 φ k : ℤ) : ℚ) ≤ g * D * Real.log X := by
    calc ∑ k, AbcStatement.ht ((DualCondCond_4.mat74 φ k : ℤ) : ℚ) ≤ ∑ _k : DualCondCond_4.supportAux_2 φ, (D : ℝ) * Real.log X :=
          Finset.sum_le_sum fun k _ => coeffLeNatDegree (by omega) (hnorm k.1) k.2
      _ = card (DualCondCond_4.supportAux_2 φ) * ((D : ℝ) * Real.log X) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * ((D : ℝ) * Real.log X) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (Nat.cast_nonneg _) hLogNonneg)
      _ = g * D * Real.log X := by ring
  have h1 : 1 + ∑ k, AbcStatement.ht ((DualCondCond_4.mat74 φ k : ℤ) : ℚ) ≤ ((g * D + 2 : ℕ) : ℝ) * Real.log X := by
    have e1 : ((g * D + 2 : ℕ) : ℝ) * Real.log X = g * D * Real.log X + 2 * Real.log X := by push_cast; ring
    rw [e1]; linarith
  have h2 : (G : ℝ) * (((g * D + 2 : ℕ) : ℝ) * Real.log X) ≤ (size (L + 2 * dimA a 2) : ℝ) * Real.log X := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hValueNonneg_35) hLogNonneg
  have hRkE : ∀ k, AbcStatement.ht (c' k) ≤ (size (L + 2 * dimA a 2) : ℝ) * Real.log X := fun k =>
    (hHspec_3.2.2 k).trans (le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2)
  have hDimEqBy_9 : 𝒢.CoeffEvalH X (L + 3 * dimA a 2) (derivationAux_2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) := by
    have h := hparA F γ' (σ ⊕ Fin r) 𝒢 a X (L + 2 * dimA a 2) c' ξ θ hsa (by omega) hX (by omega)
      (hHspec_3.2.1.trans hN) hRkE (fun l => 𝒢.sizedAux_2 (by omega) le_rfl (by omega) (hU.2 l).1) (boundedDegree hθ hN)
    rwa [show L + 2 * dimA a 2 + dimA a 2 = L + 3 * dimA a 2 by ring] at h
  have hValueNeZero_17 : ∀ l, ξ l ≠ 0 := fun l h => (hU.2 l).2 (by rw [h]; exact valEqZero2 𝒢.z)
  have hcoord : ∀ l, FldZeroZero.coordVar (⟨W, B, A, hmonAux⟩ : FldZeroZero γ' s (σ ⊕ Fin r)) (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j)
      (derivationAux_2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) l = ξ l := fun l => by
    show evalDerivation _ _ _ (A l) / evalDerivation _ _ _ B = ξ l
    rw [← hAlgebraMapEq_74 l, mul_div_cancel_left₀ _ hB0']
  refine ⟨γ', hγ', ⟨W, B, A, hmonAux⟩, c', derivationAux_2 (algebraMap ℚ 𝒢.K ∘ c') ξ θ,
    ⟨hHspec_3.2.1.trans hN, boundedDegree_7 hsizeAux_2 hN, boundedDegree_7 hBBound_6 hN, fun l => boundedDegree_7 (hAb l) hN,
      fun _ => ⟨by simp, by simp⟩⟩, hRkE, hDimEqBy_9,
    ⟨hind, hminImpl_2, ⟨hAlgebraMapEq_40, derivativeNeZero _ _ _ hmonAux hAlgebraMapEq_40 hminImpl_2, fun l => by rw [hcoord l]; exact hValueNeZero_17 l⟩,
      funext hcoord⟩, fun ρ hρ => FinsetProdPowSubTheory.isAdmissibleAux_9 _ ρ c' e ξ _ hAlgIndependentEq_19 hminAux hPolyGtMap hB0 hAx hρ⟩
end Arithmetic.V.SharpForm
end
end

/- P.M58227 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
open Arithmetic.V.EffectiveForm (Tangent AevalPderivCond)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
namespace ArithCond_391
section cardinalAux_3
/-- 证明多项式的次数及系数界。 -/ theorem matrixGt_11 {α : Type} {X b : ℕ} : MatDer X b (0 : MvPolynomial α ℤ) :=
  ⟨by simp, by simp [supportCoeff]⟩
/-- 证明多项式的次数及系数界。 -/ theorem submodMatrixRename {α β : Type} {f : α → β} (hf : Function.Injective f) {X b : ℕ} {P : MvPolynomial α ℤ}
    (h : MatDer X b P) : MatDer X b (rename f P) := by
  classical
  have hn : supportCoeff (rename f P) = supportCoeff P := by
    unfold supportCoeff
    rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
    simp [coeff_rename_mapDomain f hf]
  exact ⟨(totalDegree_rename_le f P).trans h.1, hn.trans_le h.2⟩
/-- 给出 subst p (rename Sum.inr Q) 的等价表达式。 -/ theorem renameEqAlgebraMap {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial ι ℤ) :
    subst p (rename Sum.inr Q) = map (algebraMap ℤ F) Q := by
  unfold subst
  rw [aeval_rename, Sum.elim_comp_inr]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X q k hq => simp only [map_mul, hq, aeval_X, map_X]
/-- 给出有限和的等价表达式。 -/ theorem aevalEq_53 {α β F : Type} [Fintype α] [Fintype β] [DecidableEq β] [CommRing F] {f : α → β}
    (hf : Function.Injective f) (u x : β → F) (P : MvPolynomial α ℤ) :
    ∑ l, u l * aeval x (pderiv l (rename f P)) = ∑ o, u (f o) * aeval (x ∘ f) (pderiv o P) := by
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) (fun o => ?_)
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro hl'
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 (vars_rename f P hl')
    exact hl ⟨o, rfl⟩
  · rw [pderiv_rename hf, aeval_rename]
/-- 给出 d (aeval y Q) 的等价表达式。 -/ theorem mvPolyEq_9 {ι K : Type} [Fintype ι] [Field K] [CharZero K] (d : Derivation ℚ K K) (y : ι → K)
    (Q : MvPolynomial ι ℤ) : d (aeval y Q) = ∑ l, aeval y (pderiv l Q) * d (y l) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hx : ∀ l, aeval y (pderiv l (p * X i)) = (if i = l then aeval y p else 0) + y i * aeval y (pderiv l p) := by
      intro l
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs with h <;> simp [smul_eq_mul]
    simp only [hx, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
end cardinalAux_3
section EquationSystem
variable {σ : Type} {s r : ℕ} (e : Fin s ↪ σ)
/-- 取值为 .inl (o.elim i e)。 -/ def chartA (i : σ) (o : Option (Fin s)) : σ ⊕ Fin r := .inl (o.elim i e)
/-- 化简左端为 .inl i。 -/ theorem chartAux_7 (i : σ) : chartA (r := r) e i none = .inl i := rfl
/-- 化简左端为 .inl (e j)。 -/ theorem chartAux_6 (i : σ) (j : Fin s) : chartA (r := r) e i (some j) = .inl (e j) := rfl
/-- 证明单射性。 -/ theorem injectiveChart {i : σ} (hi : i ∉ Set.range e) : Function.Injective (chartA (r := r) e i) := by
  rintro (_ | j) (_ | j') h <;> simp only [chartA, Option.elim, Sum.inl.injEq] at h
  · rfl
  · exact absurd ⟨j', h.symm⟩ hi
  · exact absurd ⟨j, h⟩ hi
  · rw [e.injective h]
/-- 由 map 构造 vEqAlgIndependent。 -/ def vEqAlgIndependent : Finset (σ ⊕ Fin r) := Finset.univ.map (e.trans (Function.Embedding.inl))
/-- 证明两组条件等价。 -/ theorem inlIffRange {i : σ} : (.inl i : σ ⊕ Fin r) ∈ vEqAlgIndependent e ↔ i ∈ Set.range e := by
  simp [vEqAlgIndependent]
/-- 证明左端不属于 vEqAlgIndependent e。 -/ theorem inrNotMem_2 (k : Fin r) : (.inr k : σ ⊕ Fin r) ∉ vEqAlgIndependent e := by
  simp [vEqAlgIndependent]
/-- 由 ofBijective 构造 cardLead。 -/ def cardLead : Fin s ≃ vEqAlgIndependent (r := r) e :=
  Equiv.ofBijective (fun i => ⟨.inl (e i), (inlIffRange e).2 ⟨i, rfl⟩⟩)
    ⟨fun i i' h => e.injective (Sum.inl_injective (congrArg Subtype.val h)), fun ⟨l, hl⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hl
      exact ⟨i, rfl⟩⟩
open Classical in
/-- 用多元多项式定义 matrixCard。 -/ def matrixCard (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) :
    σ ⊕ Fin r → MvPolynomial (σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => if i ∈ Set.range e then 0 else rename (chartA e i) (P i)) ρ
/-- 给出 matrixCard e ρ P (.inl i) 的等价表达式。 -/ theorem matrixCardEqRename (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) {i : σ}
    (hi : i ∉ Set.range e) : matrixCard e ρ P (.inl i) = rename (chartA e i) (P i) := by
  simp [matrixCard, hi]
/-- 由定义得 matrixCard e ρ P (.inr k) = ρ k。 -/ theorem matrixCardEq_4 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (k : Fin r) :
    matrixCard e ρ P (.inr k) = ρ k := rfl
/-- 证明多项式的次数及系数界。 -/ theorem factorialCard {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {P : σ → MvPolynomial (Option (Fin s)) ℤ} {X b : ℕ}
    (hρ : ∀ k, MatDer X b (ρ k)) (hP : ∀ i ∉ Set.range e, MatDer X b (P i)) (l : σ ⊕ Fin r) :
    MatDer X b (matrixCard e ρ P l) := by
  classical
  rcases l with i | k
  · by_cases hi : i ∈ Set.range e
    · simp only [matrixCard, Sum.elim_inl, hi, if_true]
      exact matrixGt_11
    · rw [matrixCardEqRename e ρ P hi]
      exact submodMatrixRename (injectiveChart e hi) (hP i hi)
  · exact hρ k
end EquationSystem
section Tangent
variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {s r : ℕ} {e : Fin s ↪ σ}
  {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {P : σ → MvPolynomial (Option (Fin s)) ℤ} {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F}
/-- 证明 u = 0。 -/ theorem uEqZero_2 (hT : Tangent ρ x V)
    (hP : ∀ i ∉ Set.range e, aeval (x ∘ chartA e i) (pderiv none (P i)) ≠ 0) (u : σ ⊕ Fin r → F)
    (he : ∀ j, u (.inl (e j)) = 0)
    (hu : ∀ i ∉ Set.range e, ∑ o, u (chartA e i o) * aeval (x ∘ chartA e i) (pderiv o (P i)) = 0)
    (hρ : ∀ k, ∑ l, u l * aeval x (pderiv l (ρ k)) = 0) : u = 0 := by
  have hl : ∀ i, u (.inl i) = 0 := by
    intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      exact he j
    · have h := hu i hi
      rw [Fintype.sum_option] at h
      simp only [chartAux_7, chartAux_6, he, zero_mul, Finset.sum_const_zero, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_right (hP i hi)
  have hr : (fun k => u (.inr k)) = 0 := by
    have hM : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 := hT.2.1
    refine Matrix.eq_zero_of_mulVec_eq_zero hM (funext fun k => ?_)
    have h := hρ k
    rw [Fintype.sum_sum_type] at h
    simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  funext l
  rcases l with l | l
  · exact hl l
  · exact congrFun hr l
/-- 证明条件 AevalPderivCond。 -/ theorem algebraMapGt_7 (hT : Tangent ρ x V)
    (hP : ∀ i ∉ Set.range e, aeval (x ∘ chartA e i) (P i) = 0 ∧ aeval (x ∘ chartA e i) (pderiv none (P i)) ≠ 0) :
    AevalPderivCond (vEqAlgIndependent e) (fun l => map (algebraMap ℤ F) (matrixCard e ρ P l)) x := by
  refine ⟨?_, fun v hv0Aux hvAux => uEqZero_2 hT (fun i hi => (hP i hi).2) v
    (fun j => hv0Aux _ ((inlIffRange e).2 ⟨j, rfl⟩)) (fun i hi => ?_) (fun k => ?_)⟩
  · rintro (i | k) hl
    · have hi : i ∉ Set.range e := fun h => hl ((inlIffRange e).2 h)
      rw [aeval_map_algebraMap, matrixCardEqRename e ρ P hi, aeval_rename]
      exact (hP i hi).1
    · rw [aeval_map_algebraMap, matrixCardEq_4]
      exact hT.1 k
  · have h := hvAux (.inl i) fun h => hi ((inlIffRange e).1 h)
    simp only [pderiv_map, aeval_map_algebraMap, matrixCardEqRename e ρ P hi] at h
    rwa [aevalEq_53 (injectiveChart e hi)] at h
  · have h := hvAux (.inr k) (inrNotMem_2 e k)
    simpa only [pderiv_map, aeval_map_algebraMap, matrixCardEq_4] using h
/-- 化简左端为 0。 -/ theorem aevalEqZero_46 (hT : Tangent ρ x V) (b : σ → F) (k : Fin r) :
    ∑ l, (∑ t, b t * V t l) * aeval x (pderiv l (ρ k)) = 0 := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hT.2.2.2, mul_zero, Finset.sum_const_zero]
end Tangent
/-- 证明条件 𝒢.MidMask a X (L + dimA a 1) 2。 -/ theorem dimAux_17 {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ} (h : 𝒢.MidMask a X L 3) :
    𝒢.MidMask a X (L + dimA a 1) 2 := by
  have h1 : dimA a 1 ≤ dimA a 2 := dimBound_2 a (by norm_num)
  have h2 : 2 * dimA a 2 ≤ dimA a 3 := dimBound_6 a 2
  refine ⟨h.1, h.2.1.trans (Nat.le_add_right _ _), h.2.2.1, fun H hH hs => h.2.2.2 H hH ?_⟩
  exact sizeAux_2 (by have := h.2.2.1; omega) le_rfl (sizeBound_2 (by omega)) hs
end ArithCond_391
open ArithCond_391 in
/-- 证明条件 ArithCond_391。 -/ theorem fEqHstrict : ArithCond_391 := by
  intro hreg fIdentity isAbovePlace_4 F σ _ _ _ _ a X L r s e ρ P x V A hσ hALeL hX hx hρ hT hstrictImpl hA1 hP
  have hP' : ∀ i ∉ Set.range e, MatDer X (size L) (P i) ∧ aeval (x ∘ chartA e i) (P i) = 0 ∧
      aeval (x ∘ chartA e i) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ chartA e i) (pderiv o (P i)) * A k (chartA e i o) = 0 := hP
  obtain ⟨germ17, hs₀, -⟩ := fIdentity.2
  haveI : IsEmpty (Fin germ17.s) := by rw [hs₀]; infer_instance
  have hcard : card (σ ⊕ Fin r) ≤ a := by simpa [Fintype.card_sum] using hσ
  obtain ⟨𝒢, ε, ξ, e', hξ, -, hT', hzeroA⟩ := isAbovePlace_4 ℚ F germ17 a X L Empty (σ ⊕ Fin r) Empty.elim (vEqAlgIndependent e)
    (fun l => rename Sum.inr (matrixCard e ρ P l)) x (by omega) hALeL hX
    (by simpa using nLePow_2 hcard) (fun k => k.elim)
    (fun l => submodMatrixRename Sum.inr_injective (factorialCard e hρ (fun i hi => (hP' i hi).1) l))
    (by
      simp only [renameEqAlgebraMap]
      exact algebraMapGt_7 hT fun i hi => ⟨(hP' i hi).2.1, (hP' i hi).2.2.1⟩)
  have hzPAux : ∀ i ∉ Set.range e, aeval (ξ ∘ chartA e i) (P i) = 0 := fun i hi => by
    have h := hzeroA (.inl i) fun h => hi ((inlIffRange e).1 h)
    rwa [aeval_rename, Sum.elim_comp_inr, matrixCardEqRename e ρ P hi, aeval_rename] at h
  have hzρ : ∀ k, aeval ξ (ρ k) = 0 := fun k => by
    have h := hzeroA (.inr k) (inrNotMem_2 e k)
    rwa [aeval_rename, Sum.elim_comp_inr, matrixCardEq_4] at h
  let j : Fin s ≃ Fin 𝒢.s := (cardLead e).trans ((Equiv.emptySum (Fin germ17.s) _).symm.trans e')
  have hj : ∀ i, 𝒢.T (j i) = ξ (.inl (e i)) := fun i => hT' (cardLead e i)
  refine ⟨𝒢, j, ξ, ⟨hcard, fun l => ⟨(hξ l).1, by rw [(hξ l).2]; exact hx l⟩⟩, funext fun l => (hξ l).2,
    funext fun i => (hj i).symm, hzρ, fun pNat_3 i => ?_⟩
  have hR := hreg F 𝒢 a X (L + dimA a 1)
  have hdefAux : ∀ l, 𝒢.D (j i) (ξ l) ∈ 𝒢.z.A := fun l =>
    (hR.2.2.2.2.2.1 (ξ l) (𝒢.D (j i)) (dimAux_17 𝒢 pNat_3) (hξ l).1 fun i' => (hR.2.1 hX).1.2 (j i) i').1
  have hmem : ∀ l, ξ l ∈ 𝒢.z.A := fun l => (hξ l).1.1
  have hdiff : ∀ {ι : Type} [Fintype ι] (f : ι → σ ⊕ Fin r) (Q : MvPolynomial ι ℤ), aeval (ξ ∘ f) Q = 0 →
      ∑ o, 𝒢.z.val (𝒢.D (j i) (ξ (f o))) * aeval (x ∘ f) (pderiv o Q) = 0 := by
    intro ι _ f Q hQ
    have hy : ∀ o, (ξ ∘ f) o ∈ 𝒢.z.A := fun o => hmem (f o)
    have hxf : 𝒢.z.val ∘ (ξ ∘ f) = x ∘ f := funext fun o => (hξ (f o)).2
    have htermA : ∀ o, aeval (ξ ∘ f) (pderiv o Q) * 𝒢.D (j i) ((ξ ∘ f) o) ∈ 𝒢.z.A := fun o =>
      𝒢.z.A.mul_mem (mvPolyEq_3 𝒢.z _ hy _).1 (hdefAux (f o))
    have h0 : 𝒢.z.val (𝒢.D (j i) (aeval (ξ ∘ f) Q)) = 0 := by rw [hQ, map_zero, valEqZero2]
    rw [mvPolyEq_9, (algebraMapEqSum 𝒢.z Finset.univ _ fun o _ => htermA o).2] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [algMap2 𝒢.z (mvPolyEq_3 𝒢.z _ hy _).1 (show 𝒢.D (j i) ((ξ ∘ f) o) ∈ 𝒢.z.A from hdefAux (f o)),
      (mvPolyEq_3 𝒢.z _ hy _).2, hxf, mul_comm]
    rfl
  have mulLeAdd : ∀ l, A i l = ∑ t, A i (.inl t) * V t l := fun l => by
    simpa [Matrix.mul_apply] using congrFun (congrFun hstrictImpl i) l
  have hu := uEqZero_2 hT (fun i' hi => (hP' i' hi).2.2.1)
    (fun l => 𝒢.z.val (𝒢.D (j i) (ξ l)) - A i l) (fun j' => ?_) (fun i' hi => ?_) (fun k => ?_)
  · funext l
    exact sub_eq_zero.1 (congrFun hu l)
  · rw [← hj, 𝒢.dual, show A i (.inl (e j')) = (1 : Matrix (Fin s) (Fin s) F) i j' from congrFun (congrFun hA1 i) j']
    by_cases h : i = j'
    · subst h
      simp [valEqOne]
    · simp [h, valEqZero2]
  · simp only [sub_mul, Finset.sum_sub_distrib, hdiff (chartA e i') (P i') (hzPAux i' hi), zero_sub, neg_eq_zero]
    exact (Finset.sum_congr rfl fun o _ => mul_comm _ _).trans ((hP' i' hi).2.2.2 i)
  · have hA : ∑ l, A i l * aeval x (pderiv l (ρ k)) = 0 :=
      (Finset.sum_congr rfl fun l _ => by rw [mulLeAdd l]).trans (aevalEqZero_46 hT _ k)
    simp only [sub_mul, Finset.sum_sub_distrib, hA, sub_zero]
    exact hdiff id (ρ k) (hzρ k)
end Arithmetic.V.SharpForm
end
end

/- P.M10326 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Module Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open AbcStatement (ht)
open Arithmetic.Variants.TowerComparisons.SubEqCases.NumFieldCardCond_3 (addBound_4 bLePow powBoundAux_342 powBoundAux_506 exceptionalAux
  polynomialMvPoly_44 valNonneg2)
open Fintype (card)
namespace HeightTransferCond_57
/-- 证明 ht (algebraMap ℚ F q) = ht q。 -/ theorem algebraMapEq_509 (F : Type) [Field F] [NumberField F] (q : ℚ) : ht (algebraMap ℚ F q) = ht q := by
  rw [Corollaries.algebraMapEq_10]
/-- 证明条件 IsAdmissible。 -/ theorem isAdmissibleAlgebraMap {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}
    (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (e : Fin s ↪ σ)
    (K : Type) [Field K] [Algebra ℚ K] (h : 𝒮.IsAdmissible ρ c e) : 𝒮.IsAdmissible ρ (algebraMap ℚ K ∘ c) e := by
  intro S' _ _ t ϑ hreg
  letI : Algebra ℚ S' := ((algebraMap K S').comp (algebraMap ℚ K)).toAlgebra
  exact h S' t ϑ hreg
/-- 证明所列各项幂条件。 -/ theorem powBoundAux_140 {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (g m r s : ℕ) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    g * PolynomialElimination.arithmeticAux_13 (G (G (G g))) (G (G (G g))) ^ G (G (G g)) ≤ 2 ^ G' g ∧
      G (G (G g)) ≤ 2 ^ G' g ∧ (G g + 1) ^ ((m + r) ^ s + 1) ≤ 2 ^ G' g ∧
      PolynomialElimination.arithmeticAux_13 (G (G (G g))) (G (G (G g))) ^ 3 ≤ 2 ^ G' g := by
  have hK := powBoundAux_342 h g m r s hs ha
  have hFAux : G g ≤ G (G g) := bLePow h.1 1 (G g)
  have hDerivativeEq_2 : g ≤ G g := bLePow h.1 1 g
  have hG1Aux : 1 ≤ G g := by have := addBound_4 h.1 g; omega
  set M := G (G (G g))
  set eSA := PolynomialElimination.arithmeticAux_13 M M
  set N := eSA ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1)
  set K := (N + 2) ^ 6 * eSA ^ 3 * (1 + G g ^ 2)
  have he1 : 1 ≤ eSA := Nat.one_le_pow _ _ (by omega)
  have hPowEqLeTrans_9 : N ≤ (N + 2) ^ 6 := le_trans (Nat.le_add_right N 2) (Nat.le_self_pow (by norm_num) _)
  have hp1 : 1 ≤ eSA ^ 3 * (1 + G g ^ 2) := Nat.mul_pos (Nat.pow_pos he1) (by omega)
  have ext15 : N ≤ K := by
    have : (N + 2) ^ 6 ≤ (N + 2) ^ 6 * (eSA ^ 3 * (1 + G g ^ 2)) := Nat.le_mul_of_pos_right _ hp1
    have e : K = (N + 2) ^ 6 * (eSA ^ 3 * (1 + G g ^ 2)) := by simp only [K]; ring
    omega
  have hELeK : eSA ^ 3 ≤ K := by
    have h6Aux : 1 ≤ (N + 2) ^ 6 := Nat.one_le_pow _ _ (by omega)
    calc eSA ^ 3 ≤ (N + 2) ^ 6 * eSA ^ 3 := Nat.le_mul_of_pos_left _ h6Aux
      _ ≤ (N + 2) ^ 6 * eSA ^ 3 * (1 + G g ^ 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hKG : G g * K ≤ 2 ^ G' g := le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left K 1)) hK
  have hK2 : K ≤ 2 ^ G' g := le_trans (Nat.le_mul_of_pos_left K hG1Aux) hKG
  have hMN : M ≤ N := by simp only [N]; omega
  have hpowA : (G g + 1) ^ ((m + r) ^ s + 1) ≤ N := by
    have := Nat.pow_le_pow_left (show G g + 1 ≤ G (G g) + 1 by omega) ((m + r) ^ s + 1)
    simp only [N]; omega
  refine ⟨?_, by omega, by omega, by omega⟩
  calc g * eSA ^ M ≤ G g * K := Nat.mul_le_mul hDerivativeEq_2 (by simp only [N] at ext15; omega)
    _ ≤ 2 ^ G' g := hKG
end HeightTransferCond_57
open HeightTransferCond_57
/-- 证明条件 HeightTransferCond_57。 -/ theorem hstepHadmissible : HeightTransferCond_57 := by
  intro _ hT hS a G G' hstepA hAevalNeZero_5 hBallMembership_2 hadmissible F γ σ _ _ _ _ _ s r g e 𝒮 ρ c x ϑ hF ha hLogLeZ hvalAux hreg hcoAux
  have hG : ∀ b, b + 2 ≤ G b := addBound_4 hstepA.1
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have hs : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  set m := G (G (G g)) with hm
  have h1 : g ≤ G g := (Nat.le_add_right _ 2).trans (hG _)
  have h2 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (hG _)
  have h3 : G (G g) ≤ m := (Nat.le_add_right _ 2).trans (hG _)
  have hEvalDistinct_2 : 𝒮.CardAbs ρ (G g) := polynomialMvPoly_44 𝒮 ρ h1 hLogLeZ
  obtain ⟨κ, _, V', hHVHadmissible, hV'⟩ := hadmissible γ σ s r g 𝒮 ρ e ha' hLogLeZ
  obtain ⟨ι, κ₂, _, _, Y, hι, hYbEqLam, hY⟩ := hBallMembership_2 γ σ s r (G g) (G g) 𝒮 ρ hs ha le_rfl hEvalDistinct_2
  let Y' : κ₂ → MvPolynomial ((γ ⊕ Bool) ⊕ ι) ℤ := fun i => rename (Sum.map Sum.inl id) (Y i)
  have measurableAux_42 : card (γ ⊕ Bool) ≤ m := by
    have := hLogLeZ.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG g
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ₂ κ m m V' Y' measurableAux_42 (hι.trans h3)
    (fun i => MvPolyBddDegreeCond.boundedDegree (h2.trans h3) (hHVHadmissible i))
    (fun i => MvPolyBddDegreeCond.boundedDegreeRename (MvPolyBddDegreeCond.boundedDegree h3 (hYbEqLam i)) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, hIdealEqBy_3, hIdealEqTop_4⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, germAux_16, hw⟩ := hAevalNeZero_5 γ σ Ω s r g 𝒮 ρ e (c' ∘ Sum.inl) (t' ∘ e) (c' (.inr true))
        ha' hLogLeZ hvalid hIdealEqBy_3 (by rw [hIdealEqTop_4]; exact hind)
      obtain ⟨y, hy⟩ := (hY Ω (c' ∘ Sum.inl)).1 z q t₀ germAux_16 hw
      refine ⟨y, fun i => ?_⟩
      simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id]
      exact hy i)
  set c' : γ → F := algebraMap ℚ F ∘ c with algebraMapAux_190
  obtain ⟨y₀, hy₀⟩ := (hV' F x c' ϑ).2 ⟨isAdmissibleAlgebraMap 𝒮 ρ c e F hvalAux, hreg, hcoAux⟩
  set Ω := AlgebraicClosure F
  rcases hT' Ω (algebraMap F Ω ∘ x) (algebraMap F Ω ∘ Sum.elim c' fun b => cond b ϑ y₀) (by
      intro i
      rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]) with hexc | ⟨compElimAevalAlgebraMapApply, hIntermediateFieldEqBy⟩
  · left
    refine exceptionalAux (powBoundAux_506 hstepA g) ?_
    obtain ⟨H, hH, hb, hz⟩ := hexc
    refine ⟨H, hH, hb, (algebraMap F Ω).injective ?_⟩
    rw [map_zero, ← aeval_algebraMap_apply]
    exact hz
  have aevalElim_16 : PolynomialElimination.AevalElimCond Y (algebraMap F (AlgebraicClosure F) ∘ c') := by
    refine ⟨compElimAevalAlgebraMapApply, fun i => ?_⟩
    have := hIntermediateFieldEqBy i
    simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id] at this
    exact this
  obtain ⟨E, _, _, _, normBoundAux, hdegAux, hNormBound_7, isAlgAux148⟩ := hS γ ι κ₂ F m m Y c' (hι.trans h3)
    (fun i => MvPolyBddDegreeCond.boundedDegree h3 (hYbEqLam i)) aevalElim_16
  have hMulLeJ : algebraMap F E ∘ c' = algebraMap ℚ E ∘ c := by
    funext k
    simp [c']
  obtain ⟨z, q, t₀, germAux_16, hw, hzy, hqyImpl⟩ := (hY E (algebraMap ℚ E ∘ c)).2 normBoundAux (by rw [← hMulLeJ]; exact isAlgAux148)
  obtain ⟨hb1, hb2, coeffAux_53, realAux_35⟩ := powBoundAux_140 hstepA g (card σ) r s hs ha
  classical
  right
  refine ⟨E, inferInstance, inferInstance, G g, Finset.univ.image normBoundAux, z, q, t₀, germAux_16, hw, ?_, ?_, coeffAux_53, ?_,
    fun b k => by simpa using hzy b k, fun b I l k α => by simpa using hqyImpl b I l k α⟩
  · rw [← Module.finrank_mul_finrank ℚ F E]
    exact le_trans (Nat.mul_le_mul hF hdegAux) hb1
  · exact (Finset.card_image_le).trans (by simpa using (hι.trans h3).trans hb2)
  · intro w hw'
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hw'
    have hsum : ∑ j, ht (c' j) = ∑ j, ht (c j) := by
      simp only [c', Function.comp_apply, algebraMapEq_509]
    have h0 : 0 ≤ 1 + ∑ j, ht (c j) := by
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => valNonneg2 (c j)
      linarith
    have hTransLtEq_2 : ((PolynomialElimination.arithmeticAux_13 m m : ℕ) : ℝ) ^ 3 ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast realAux_35
    calc ht (normBoundAux l) ≤ (PolynomialElimination.arithmeticAux_13 m m : ℝ) ^ 3 * (1 + ∑ j, ht (c' j)) := by exact_mod_cast hNormBound_7 l
      _ ≤ ((2 ^ G' g : ℕ) : ℝ) * (1 + ∑ j, ht (c j)) := by rw [hsum]; exact mul_le_mul_of_nonneg_right hTransLtEq_2 h0
      _ = 2 ^ G' g * (1 + ∑ k, ht (c k)) := by push_cast; rfl
end Arithmetic.V.SharpForm
end
end

/- P.M69181 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.Variants.TowerComparisons.SubEqCases.MvPolyCharZeroCond_2
open Fintype (card)
/-- 证明条件 CharZeroCardCond_6。 -/ theorem cardElim_3 : CharZeroCardCond_6 := by
  intro K γ σ _ _ _ _ _ s r 𝒮 c t ϑ ξ z ⟨hT, hminAux, hreg, _⟩ ⟨E, _, _, t₀, germAux_16, hspecAux_2, hSubmodEqTop⟩
  set ctbleAlgNums : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with hBddDeg3
  have hmapAux : ∀ (F : Type) [Field F] [CharZero F], algebraMap ℚ F ∘ ctbleAlgNums =
      Sum.elim (algebraMap ℚ F ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : F) := by
    intro F _ _
    rw [hBddDeg3, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, hJA⟩ := (submodMembership_25 𝒮 hspecAux_2 _).1 hSubmodEqTop
  have hE : evalDerivation (algebraMap ℚ E ∘ ctbleAlgNums) t₀ germAux_16 (polynomialMvPoly_23 𝒮 J) ≠ 0 := by
    rw [hmapAux E]
    exact (elimEqSubmatrix 𝒮 _ (fun b k => (z b k : E)) t₀ germAux_16 J).trans_ne hJA
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have hAlgebraMapNeNeEq : evalDerivation (algebraMap ℚ K ∘ ctbleAlgNums) t ϑ W' = 0 := by
    rw [hmapAux K, elimEq_42]
    exact hreg.1
  have hMinpolyEq_12 : MvPolyPolyRootClsData.DegreeEvalDerivationCond (algebraMap ℚ K ∘ ctbleAlgNums) t ϑ W' := by
    rw [hmapAux K]
    exact elimGtRename z 𝒮.monic hminAux
  have withTopAux_5 : evalDerivation (algebraMap ℚ E ∘ ctbleAlgNums) t₀ germAux_16 W' = 0 := by
    rw [hmapAux E, elimEq_42]
    exact hspecAux_2.1
  have hK := algebraMapNeZero_14 ctbleAlgNums (polynomialMvPoly_23 𝒮 J) (𝒮.monic.map _) hT hAlgebraMapNeNeEq hMinpolyEq_12 withTopAux_5 hE
  rw [hmapAux K] at hK
  exact (submodMembership_25 𝒮 hreg _).2 ⟨J, (elimEqSubmatrix 𝒮 _ (fun b k => (z b k : K)) t ϑ J).symm.trans_ne hK⟩
end Arithmetic.V.SharpForm
end
end

end

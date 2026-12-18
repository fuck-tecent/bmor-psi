import Conjectures.Goldbach.AlreadSumProduct.GermDepthBounds2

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

/-! 比较函数芽的深度与表示所需的规模。 -/

/- P.M91223 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open MvPolynomial NumberField Module Matrix Height Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm
open Fintype (card)
/-- 规定 𝒢.s ≤ a ^ 2 ∧ card σ * d ≤ a ^ 2。 -/ def GermCardCond : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (σ : Type) [Fintype σ] (d a : ℕ)
  (c : σ × Fin d → 𝒢.K), card σ + d ≤ a → (∀ k, 𝒢.T k ∈ Set.range c) → 𝒢.s ≤ a ^ 2 ∧ card σ * d ≤ a ^ 2
/-- 规定向量族的线性无关性。 -/ def GermInjectiveCond : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (κ γ : Type) (e : κ → Fin 𝒢.s) (y : γ → 𝒢.K),
  Function.Injective e → (∀ k, 𝒢.T (e k) ∈ Set.range y) → LinearIndependent F (𝒢.mvPIffEval (𝒢.D ∘ e) y).row
/-- 规定 Eval2 的适用条件。 -/ def CharZeroGermCond_9 : Prop := CharZeroGermCond → ∀ (F₀ F : Type) [Field F₀] [Field F] [CharZero F] [Algebra F₀ F] (𝒢 : Germ F₀) (𝒢' : Germ F)
  (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (X L : ℕ), Function.Surjective ε.e → 2 ≤ X →
    𝒢'.Eval2 X L (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢'.K 𝒢'.K) (𝒢'.D ∘ ε.e)
/-- 规定所列各项结构映射条件。 -/ def CharZeroGermCond_8 : Prop := CharZeroGermCond → ∀ (F₀ F : Type) [Field F₀] [Field F] [CharZero F₀] [Algebra F₀ F]
  (𝒢 : Germ F₀) (𝒢' : Germ F) (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (a X L : ℕ) (ι : Type) (g : ι → 𝒢.K), 𝒢.MidMask a X L 2 →
  (∀ l, 𝒢.CoeffEvalH X L (g l)) → (∀ l, 𝒢'.z.val (ε.j (g l)) = algebraMap F₀ F (𝒢.z.val (g l))) ∧
    𝒢'.mvPIffEval (𝒢'.D ∘ ε.e) (ε.j ∘ g) = (𝒢.mvPIffEval 𝒢.D g).map (algebraMap F₀ F)
/-- 规定 aeval c P ∈ 𝒢.z.A 等条件。 -/ def GermMvPolyCond_2 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (γ : Type) (c : γ → 𝒢.K) (P : MvPolynomial γ ℤ),
  (∀ k, c k ∈ 𝒢.z.A) → aeval c P ∈ 𝒢.z.A ∧ 𝒢.z.val (aeval c P) = aeval (𝒢.z.val ∘ c) P ∧
    ∀ (K' : Type) [Field K'] (j : 𝒢.K →+* K'), j (aeval c P) = aeval (j ∘ c) P
/-- 限制 ∑ l, logHeight₁ (aeval y (τ l)) 的上界。 -/ def MvPolyBddDegreeCond_6 : Prop := MvPolyBddDegreeCond_11 → ∀ (γ : Type) [Fintype γ] (N g A : ℕ) (τ : Fin N → MvPolynomial γ ℤ)
  (y : γ → ℚ) (J : ℝ), (∀ l, BddDegA g (τ l)) → (∀ k, logHeight₁ (y k) ≤ 2 * J) → 1 ≤ J → N ≤ 2 * g →
    2 * g * g * (1 + 2 * card γ) ≤ A → ∑ l, logHeight₁ (aeval y (τ l)) ≤ A * J
/-- 规定 MidMask 的适用条件。 -/ def GermDepthCond_2 : Prop := CharZeroGermCond → LogFinInfCond → ∀ (𝒢 : Germ ℚ) (a β X L : ℕ) (J : ℝ), 𝒢.s ≤ a ^ 2 →
  𝒢.DisjointSubgroupEquivCond (arithmeticExplicitInequalities_2 a β) X L (depth a β * L) J →
    𝒢.MidMask (arithmeticExplicitInequalities_2 a β) X (L + dimA (arithmeticExplicitInequalities_2 a β) 1) 6 ∧ 𝒢.MidMask (arithmeticExplicitInequalities_2 a β) X (L + dimA (arithmeticExplicitInequalities_2 a β) 1) 2
/-- 要求存在 N 等，使所列约束同时成立。 -/ def NumFieldGermCond_8 : Prop := CharZeroGermCond_3 → CharZeroGermCond_6 → CharZeroGermCond → GermSizeCond → GermInjectiveCond → CharZeroGermCond_9 →
  ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L r : ℕ) (𝒢 : Germ ℚ) (𝒢' : Germ F)
  (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (ξ : σ ⊕ Fin r → 𝒢'.K), 2 ≤ X →
  𝒢.s ≤ a ^ 2 → card σ * finrank ℚ F ≤ a ^ 2 → 𝒢.MidMask (arithmeticExplicitInequalities_2 a β) X (L + dimA (arithmeticExplicitInequalities_2 a β) 1) 6 →
  (∀ k, 𝒢.T k ∈ Set.range c) → (∀ k, 𝒢.CoeffEvalH X L (c k)) → Function.Surjective ε.e →
  𝒢'.NormalizedUnitProximity (arithmeticAux_35 a β) X (L + dimA (arithmeticExplicitInequalities_2 a β) 1) ξ →
  MvPolyBddDegreeCond_4 (arithmeticAux_35 a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ →
    ∃ (N : ℕ) (τ : Fin N → MvPolynomial (σ × Fin (finrank ℚ F)) ℤ), let f := fun l => aeval (ε.j ∘ c) (τ l)
      (∀ l, BddDegA (logAux_15 0 (arithmeticAux_35 a β)) (τ l)) ∧
      𝒢'.NormalizedUnitProximity (2 * logAux_15 0 (arithmeticAux_35 a β)) X (L + dimA (arithmeticExplicitInequalities_2 a β) 1 + dimA (arithmeticExplicitInequalities_2 a β) 1) f ∧
      LinearIndependent F (𝒢'.mvPIffEval (𝒢'.D ∘ ε.e) f).row ∧
      𝒢'.AbsCast (arithmeticExplicitInequalities_2 a β) (X ^ size (L + dimA (arithmeticExplicitInequalities_2 a β) 1 + dimA (arithmeticExplicitInequalities_2 a β) 6)) ξ f
        (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢'.K 𝒢'.K) (𝒢'.D ∘ ε.e)
/-- 规定所列各项多项式取值条件。 -/ def NumFieldGermCond_6 : Prop := CharZeroGermCond → MvPolyBddDegreeCond_6 → CharZeroGermCond_8 → GermMvPolyCond_2 →
  ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L N : ℕ) (J : ℝ) (𝒢 : Germ ℚ) (𝒢' : Germ F)
  (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (τ : Fin N → MvPolynomial (σ × Fin (finrank ℚ F)) ℤ),
  MvPolyBddDegreeCond_11 → 1 ≤ J → 𝒢.s ≤ a ^ 2 → card σ * finrank ℚ F ≤ a ^ 2 → arithmeticExplicitInequalities_2 a β ≤ L →
  𝒢.MidMask (arithmeticExplicitInequalities_2 a β) X (L + dimA (arithmeticExplicitInequalities_2 a β) 1) 2 →
  (∀ k, 𝒢.CoeffEvalH X L (c k) ∧ logHeight₁ (𝒢.z.val (c k)) ≤ 2 * J) →
  (∀ l, BddDegA (logAux_15 0 (arithmeticAux_35 a β)) (τ l)) →
  𝒢'.NormalizedUnitProximity (2 * logAux_15 0 (arithmeticAux_35 a β)) X (L + dimA (arithmeticExplicitInequalities_2 a β) 1 + dimA (arithmeticExplicitInequalities_2 a β) 1)
    (fun l => aeval (ε.j ∘ c) (τ l)) →
  LinearIndependent F (𝒢'.mvPIffEval (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l))).row →
    let f₀ := fun l => aeval c (τ l)
    𝒢.GenElim (arithmeticExplicitInequalities_2 a β) X (L + dimA (arithmeticExplicitInequalities_2 a β) 1 + dimA (arithmeticExplicitInequalities_2 a β) 1) J f₀ ∧
    LinearIndependent ℚ (𝒢.mvPIffEval 𝒢.D f₀).row ∧
    (∀ l, 𝒢'.z.val (aeval (ε.j ∘ c) (τ l)) = ((𝒢.z.val (f₀ l) : ℚ) : F)) ∧
    𝒢'.mvPIffEval (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l)) = (𝒢.mvPIffEval 𝒢.D f₀).map Rat.cast
/-- 规定 MatrixDetCond_3 的适用条件。 -/ def GermDepthCond : Prop := CharZeroGermCond → GermFinInfCond → ∀ (𝒢 : Germ ℚ) (a β X L N : ℕ) (J : ℝ)
  (f₀ : Fin N → 𝒢.K), 1 ≤ a → 𝒢.s ≤ a ^ 2 → 𝒢.DisjointSubgroupEquivCond (arithmeticExplicitInequalities_2 a β) X L (depth a β * L) J →
  𝒢.GenElim (arithmeticExplicitInequalities_2 a β) X (L + dimA (arithmeticExplicitInequalities_2 a β) 1 + dimA (arithmeticExplicitInequalities_2 a β) 1) J f₀ →
  LinearIndependent ℚ (𝒢.mvPIffEval 𝒢.D f₀).row →
    MatrixDetCond_3 (𝒢.z.val ∘ f₀) (𝒢.mvPIffEval 𝒢.D f₀) (Real.exp (J / (2 ^ (β + 2) * a ^ 2)))
/-- 要求存在 N' 使 0 < N'。 -/ def NumFieldGermCond_9 : Prop := NumFieldGermCond_10 → ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (ι : Type) (m N n M : ℕ)
  (Λ : ℝ) (ξ : ι → 𝒢.K) (f : Fin N → 𝒢.K) (u : Fin m → Derivation ℚ 𝒢.K 𝒢.K) (y : Fin N → ℚ)
  (U : Matrix (Fin m) (Fin N) ℚ) (e₀ : Matrix (Fin m) (Fin m) ℚ), 2 ≤ M →
  𝒢.AbsCast n M ξ f (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢.K 𝒢.K) u → (∀ l, y l ≠ 0 ∧ 𝒢.z.val (f l) = y l) →
  𝒢.mvPIffEval u f = U.map Rat.cast → (∀ w i, CoeffCond_6 w (Real.exp Λ) y ((e₀ * U) i)) →
    ∀ (s : ℕ) (I : Fin s → Fin m), ∃ N' : ℕ, 0 < N' ∧ Real.log N' ≤ 4 * n ^ 2 * (finrank ℚ F + 2) * Real.log M ∧
      InfinitePlaceExpCond N' (Λ + Real.log M + 1) (𝒢.z.val ∘ ξ) ((e₀.submatrix I id).map Rat.cast * 𝒢.mvPIffEval u ξ)
/-- 要求存在 e 使 e.det ≠ 0。 -/ def CharZeroMatrixCond_4 : Prop := ∀ (F : Type) [Field F] [CharZero F] (m n : ℕ) (ι : Type) (g : Fin m → Fin n)
  (Z : Matrix (Fin n) ι F) (e₀ : Matrix (Fin m) (Fin m) ℚ), Function.Bijective g → e₀.det ≠ 0 →
    ∃ e : Matrix (Fin n) (Fin n) F, e.det ≠ 0 ∧ ∀ (s : ℕ) (I : Fin s → Fin n), ∃ I₀ : Fin s → Fin m,
      e.submatrix I id * Z = (e₀.submatrix I₀ id).map Rat.cast * Z.submatrix g id
/-- 规定条件 InfinitePlaceExpCond N Λ' x Z。 -/ def NumFieldMatrixCond_38 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (ι : Type) (N : ℕ) (Λ Λ' : ℝ) (x : ι → F)
  (Z : Matrix (Fin s) ι F), Λ ≤ Λ' → InfinitePlaceExpCond N Λ x Z → InfinitePlaceExpCond N Λ' x Z
/-- 规定所列各项对数条件。 -/ def SizeDepthCond_4 : Prop := LogFinInfCond → ∀ (a β X L m d : ℕ) (J : ℝ), 1 ≤ a → d ≤ a → 2 ≤ X → arithmeticExplicitInequalities_2 a β ≤ L →
  ((m + 2) ^ size (depth a β * L) : ℕ) * Real.log X ≤ J →
    let M : ℕ := X ^ size (L + dimA (arithmeticExplicitInequalities_2 a β) 1 + dimA (arithmeticExplicitInequalities_2 a β) 6)
    1 ≤ J ∧ 4 * (arithmeticExplicitInequalities_2 a β : ℝ) ^ 2 * (d + 2) * Real.log M ≤ J / (2 ^ (β + 3) * a ^ 2) ∧
      J / (2 ^ (β + 2) * a ^ 2) + Real.log M + 1 ≤ J / (2 ^ (β + 1) * a ^ 2)
end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
end
end

/- P.M17073 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open Arithmetic.V.SharpForm
/-- 证明所列各项幂条件。 -/ private lemma aLePow_18 (h : LogFinInfCond) (a β : ℕ) :
    a ≤ arithmeticExplicitInequalities_2 a β ∧ 2 ^ (β + 1) ≤ arithmeticExplicitInequalities_2 a β ∧ 1 ≤ arithmeticExplicitInequalities_2 a β := by
  have hR : arithmeticAux_35 a β ≤ arithmeticExplicitInequalities_2 a β := by
    have h1 : arithmeticAux_35 a β ≤ logAux_15 0 (arithmeticAux_35 a β) :=
      (h.1 0 0 (arithmeticAux_35 a β) (arithmeticAux_35 a β) le_rfl le_rfl).2.2.1
    exact h1.trans (Nat.le_self_pow (by norm_num) _)
  have hk : ∀ k, k ≤ (a + 11) ^ 163 * (β + 1) → 2 ^ k ≤ arithmeticExplicitInequalities_2 a β := by
    intro k hk
    refine le_trans (b := arithmeticAux_35 a β) ?_ hR
    rw [arithmeticAux_35]
    exact Nat.pow_le_pow_right (by norm_num) hk
  have hpos : 0 < (a + 11) ^ 163 := pow_pos (by omega) 163
  refine ⟨?_, ?_, ?_⟩
  · refine (Nat.lt_two_pow_self).le.trans (hk a ?_)
    calc a ≤ a + 11 := by omega
      _ ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
      _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
  · exact hk _ (Nat.le_mul_of_pos_left _ hpos)
  · exact (Nat.one_le_two_pow).trans (hk 0 (Nat.zero_le _))
/-- 证明给定的幂界。 -/ private lemma powLeSize_7 (h : LogFinInfCond) (a β L d : ℕ) (hd : d ≤ a) :
    4 * arithmeticExplicitInequalities_2 a β ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 ≤
      size (L + dimA (arithmeticExplicitInequalities_2 a β) 1 + dimA (arithmeticExplicitInequalities_2 a β) 6) := by
  obtain ⟨ha, hb, h1⟩ := aLePow_18 h a β
  set A := arithmeticExplicitInequalities_2 a β
  set L' := L + dimA A 1 + dimA A 6
  have hb' : 2 ^ (β + 3) ≤ 4 * A := by
    rw [show β + 3 = β + 1 + 2 by omega, pow_add]; omega
  calc 4 * A ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 ≤ 4 * A ^ 2 * (3 * A) * (4 * A) * A ^ 2 := by
        gcongr; omega
    _ ≤ (1000 * (A + 1)) ^ 6 := by
        have : A ≤ 1000 * (A + 1) := by omega
        calc 4 * A ^ 2 * (3 * A) * (4 * A) * A ^ 2 = 48 * A ^ 6 := by ring
          _ ≤ 1000 * (A + 1) ^ 6 := by gcongr <;> omega
          _ ≤ (1000 * (A + 1)) ^ 6 := by rw [mul_pow]; gcongr; norm_num
    _ ≤ L' := by simp only [L', dimA]; omega
    _ ≤ 2 ^ L' := (Nat.lt_two_pow_self).le
    _ ≤ size L' := Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le
/-- 以 depth a β * L 作为左端的上界。 -/ private lemma dimLeDepth_3 (h : LogFinInfCond) (a β L : ℕ) (hL : arithmeticExplicitInequalities_2 a β ≤ L) :
    L + dimA (arithmeticExplicitInequalities_2 a β) 1 + dimA (arithmeticExplicitInequalities_2 a β) 6 + 1 ≤ depth a β * L := by
  obtain ⟨-, -, h1⟩ := aLePow_18 h a β
  set A := arithmeticExplicitInequalities_2 a β
  have hm : 1 ≤ finInf (a ^ 2 + 1) A := (h.1 (a ^ 2 + 1) (a ^ 2 + 1) A A le_rfl le_rfl).2.2.2.2.1
  have hc : 2 ≤ 1000 * (A + 1) := by omega
  have hL1Aux : 1 ≤ L := h1.trans hL
  set c := 1000 * (A + 1)
  have hDepPos_3 : c ^ 9 ≤ depth a β := by
    simp only [depth, dimA]; exact Nat.le_mul_of_pos_right _ hm
  have h6Aux : c + c ^ 6 + 1 ≤ c ^ 9 - 1 := by
    have e1 : c ≤ c ^ 6 := Nat.le_self_pow (by norm_num) c
    have e2 : 4 * c ^ 6 ≤ c ^ 9 := by
      calc 4 * c ^ 6 ≤ c ^ 3 * c ^ 6 := by
            gcongr; calc 4 ≤ 2 ^ 3 := by norm_num
              _ ≤ c ^ 3 := Nat.pow_le_pow_left hc 3
        _ = c ^ 9 := by ring
    have e3A : 1 ≤ c ^ 6 := Nat.one_le_pow _ _ (by omega)
    omega
  calc L + dimA A 1 + dimA A 6 + 1 = L + (c + c ^ 6 + 1) := by simp only [dimA, c, pow_one]; ring
    _ ≤ L + (c ^ 9 - 1) * L := by
        have := Nat.le_mul_of_pos_right (c ^ 9 - 1) hL1Aux; omega
    _ = c ^ 9 * L := by
        have : 1 ≤ c ^ 9 := Nat.one_le_pow _ _ (by omega)
        zify [this]; ring
    _ ≤ depth a β * L := Nat.mul_le_mul_right _ hDepPos_3
/-- 以 (m + 2) ^ size (depth a β * L) 作为左端的上界。 -/ private lemma sizeBound_10 (h : LogFinInfCond) (a β L m d : ℕ) (hd : d ≤ a) (hL : arithmeticExplicitInequalities_2 a β ≤ L) :
    4 * arithmeticExplicitInequalities_2 a β ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 *
        size (L + dimA (arithmeticExplicitInequalities_2 a β) 1 + dimA (arithmeticExplicitInequalities_2 a β) 6) ≤
      (m + 2) ^ size (depth a β * L) := by
  set L' := L + dimA (arithmeticExplicitInequalities_2 a β) 1 + dimA (arithmeticExplicitInequalities_2 a β) 6
  set D := depth a β * L
  have hD : L' + 1 ≤ D := dimLeDepth_3 h a β L hL
  calc _ ≤ size L' * size L' := Nat.mul_le_mul_right _ (powLeSize_7 h a β L d hd)
    _ = size (L' + 1) := by simp only [size, pow_succ, pow_mul]; ring
    _ ≤ size D := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hD)
    _ ≤ 2 ^ size D := (Nat.lt_two_pow_self).le
    _ ≤ (m + 2) ^ size D := Nat.pow_le_pow_left (by omega) _
/-- 证明条件 SizeDepthCond_4。 -/ theorem dsimpSizeBound : SizeDepthCond_4 := by
  intro h a β X L m d J ha hd hX hL hJA
  dsimp only
  have hnatImpl := sizeBound_10 h a β L m d hd hL
  obtain ⟨-, -, hA⟩ := aLePow_18 h a β
  generalize depth a β * L = D at hJA hnatImpl
  generalize arithmeticExplicitInequalities_2 a β = A at hA hnatImpl ⊢
  generalize L + dimA A 1 + dimA A 6 = K at hnatImpl ⊢
  have hLogLeLx : 0.6931471803 < Real.log X :=
    Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
  have hM : Real.log ((X ^ size K : ℕ) : ℝ) = (size K : ℝ) * Real.log X := by
    push_cast; exact Real.log_pow _ _
  generalize Real.log ((X ^ size K : ℕ) : ℝ) = valueEqZero_22 at hM ⊢
  have hsize : (2 : ℝ) ≤ size K := by
    have : 2 ≤ size K := by
      simp only [size]; exact Nat.le_self_pow (by positivity) 2
    exact_mod_cast this
  have hMeasureLeAdd : 1 ≤ valueEqZero_22 := by rw [hM]; nlinarith
  have hmainA : ((4 * A ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 * size K : ℕ) : ℝ) * Real.log X ≤ J :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hnatImpl) (by linarith)).trans hJA
  push_cast at hmainA
  clear hnatImpl
  have hc : (0 : ℝ) < 2 ^ (β + 3) * a ^ 2 := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    positivity
  have h2 : 4 * (A : ℝ) ^ 2 * (d + 2) * valueEqZero_22 ≤ J / (2 ^ (β + 3) * a ^ 2) := by
    rw [le_div_iff₀ hc, hM]; linarith
  refine ⟨?_, h2, ?_⟩
  · have hpowA : (2 : ℕ) ≤ (m + 2) ^ size D :=
      (show 2 ≤ m + 2 by omega).trans (Nat.le_self_pow (by simp [size]) _)
    have : (2 : ℝ) ≤ ((m + 2) ^ size D : ℕ) := by exact_mod_cast hpowA
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log X by linarith)
    linarith
  · have e2 : J / (2 ^ (β + 2) * a ^ 2) = 2 * (J / (2 ^ (β + 3) * a ^ 2)) := by
      rw [show β + 3 = β + 2 + 1 by omega, pow_succ]; field_simp; ring
    have e1 : J / (2 ^ (β + 1) * a ^ 2) = 4 * (J / (2 ^ (β + 3) * a ^ 2)) := by
      rw [show β + 3 = β + 1 + 2 by omega, pow_add]; field_simp; ring
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
    have hbig : 8 * valueEqZero_22 ≤ 4 * (A : ℝ) ^ 2 * (d + 2) * valueEqZero_22 := by
      have h8Aux : (8 : ℝ) ≤ 4 * (A : ℝ) ^ 2 * (d + 2) := by
        have h1 : (1 : ℝ) ≤ (A : ℝ) ^ 2 := one_le_pow₀ hA1
        have h0 : (0 : ℝ) ≤ d := by positivity
        calc (8 : ℝ) = 4 * 1 * (0 + 2) := by norm_num
          _ ≤ 4 * (A : ℝ) ^ 2 * (d + 2) := by gcongr
      exact mul_le_mul_of_nonneg_right h8Aux (by linarith)
    rw [e1, e2]; linarith
end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
end
end

/- P.M95667 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open MvPolynomial NumberField Module Matrix Height Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer)
open Fintype (card)
/-- 估计 4 * (a ^ 2 + 1) 的上界。 -/ private theorem powLeLog_37 (a β : ℕ) : 4 * (a ^ 2 + 1) ≤ logAux_15 0 (arithmeticAux_35 a β) := by
  have diffExp : Nat.log 2 (arithmeticAux_35 a β) = (a + 11) ^ 163 * (β + 1) := by
    unfold arithmeticAux_35
    exact Nat.log_pow (by norm_num) _
  have ha : a ≤ (a + 11) ^ 163 * (β + 1) :=
    calc a ≤ a + 11 := by omega
      _ ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
      _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold logAux_15
  rw [diffExp]
  generalize (a + 11) ^ 163 * (β + 1) = n at ha ⊢
  have h1 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have h2 : 4 * (a ^ 2 + 1) ≤ 2 ^ (a + a + 2) := by
    rw [pow_add, pow_add]
    nlinarith [Nat.mul_le_mul h1 h1]
  exact h2.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num; omega))
/-- 证明向量族的线性无关性。 -/ private theorem linearIndependentRow_5 {F κ ι : Type} [Field F] [CharZero F] (M : Matrix κ ι ℚ)
    (h : LinearIndependent F (M.map (Rat.cast : ℚ → F)).row) : LinearIndependent ℚ M.row := by
  have hQ : LinearIndependent ℚ (M.map (Rat.cast : ℚ → F)).row :=
    h.restrict_scalars (by
      intro x y hxy
      simp only [Rat.smul_one_eq_cast] at hxy
      exact_mod_cast hxy)
  refine LinearIndependent.of_comp (AlgHom.compLeft (Algebra.ofId ℚ F) ι).toLinearMap ?_
  convert hQ using 1
  ext i l
  change Algebra.ofId ℚ F (M i l) = _
  simp
/-- 证明条件 NumFieldGermCond_6。 -/ theorem fEqLog : NumFieldGermCond_6 := by
  intro hreg hsum fIdentity hvalAux F σ _ _ _ a β X L N J 𝒢 𝒢' ε c τ hph hJA hs hγ hCoeffMemL pNat_3 hc hτ hU hli f₀
  have mvPolyAux_11 := powLeLog_37 a β
  set S := logAux_15 0 (arithmeticAux_35 a β)
  have hASImpl : arithmeticExplicitInequalities_2 a β = S ^ 4 := rfl
  set A := arithmeticExplicitInequalities_2 a β
  have hSA : S ≤ A := by rw [hASImpl]; exact Nat.le_self_pow (by norm_num) S
  have hMulEqBy_243 : 2 * S ≤ A := by
    have h3 : 2 ≤ S ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) S)
    calc 2 * S = S * 2 := mul_comm _ _
      _ ≤ S * S ^ 3 := Nat.mul_le_mul_left _ h3
      _ = A := by rw [hASImpl]; ring
  have hCardEqBy_29 : card (σ × Fin (finrank ℚ F)) ≤ a ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact hγ
  have hsA : 𝒢.s ≤ A := pNat_3.1
  have hX : 2 ≤ X := pNat_3.2.2.1
  have hCardEq_25 : card (σ × Fin (finrank ℚ F)) ≤ 2 ^ A :=
    hCardEqBy_29.trans ((by linarith : a ^ 2 ≤ S).trans (hSA.trans Nat.lt_two_pow_self.le))
  have hSLImpl : S ≤ size L :=
    hSA.trans (hCoeffMemL.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
  have finsuppSingle_53 : ∀ l, MatDer X (size L) (τ l) := by
    intro l
    obtain ⟨hdegAux, hnorm⟩ := hτ l
    exact ⟨hdegAux.trans hSLImpl, hnorm.trans ((Nat.pow_le_pow_left (by omega) S).trans
      (Nat.pow_le_pow_right (by omega) hSLImpl))⟩
  have hmem : ∀ k, c k ∈ 𝒢.z.A := fun k => (hc k).1.1
  have hDimEq_3 : ∀ l, 𝒢.CoeffEvalH X (L + dimA A 1) (f₀ l) := fun l =>
    (hreg ℚ 𝒢 A X L).2.2.2.1 _ c (τ l) hsA hCoeffMemL hX hCardEq_25 (fun k => (hc k).1) (finsuppSingle_53 l)
  have hDimEq_5 : ∀ l, 𝒢.CoeffEvalH X (L + dimA A 1 + dimA A 1) (f₀ l) := fun l =>
    (hreg ℚ 𝒢 A X (L + dimA A 1)).1 X _ (f₀ l) (by omega) le_rfl (by omega) (hDimEq_3 l)
  obtain ⟨hAevalEqAlgebraMap_3, hrows⟩ := fIdentity hreg ℚ F 𝒢 𝒢' ε A X (L + dimA A 1) (Fin N) f₀ pNat_3 hDimEq_3
  have hj : ∀ l, ε.j (f₀ l) = aeval (ε.j ∘ c) (τ l) := fun l =>
    (hvalAux ℚ 𝒢 _ c (τ l) hmem).2.2 𝒢'.K ε.j
  have hv0Aux : ∀ l, 𝒢.z.val (f₀ l) = aeval (𝒢.z.val ∘ c) (τ l) := fun l =>
    (hvalAux ℚ 𝒢 _ c (τ l) hmem).2.1
  have hValEq_33 : ∀ l, 𝒢'.z.val (aeval (ε.j ∘ c) (τ l)) = ((𝒢.z.val (f₀ l) : ℚ) : F) := by
    intro l
    rw [← hj l, hAevalEqAlgebraMap_3 l, eq_ratCast]
  have hLinearIndependentEq_9 : 𝒢'.mvPIffEval (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l)) = (𝒢.mvPIffEval 𝒢.D f₀).map Rat.cast := by
    have hfunAux : (fun l => aeval (ε.j ∘ c) (τ l)) = ε.j ∘ f₀ := funext fun l => (hj l).symm
    rw [hfunAux, hrows]
    ext i l
    simp [eq_ratCast]
  have hNeA : ∀ l, 𝒢.z.val (f₀ l) ≠ 0 := fun l h => (hU.2 l).2 (by rw [hValEq_33 l, h, Rat.cast_zero])
  have hMulEq_481 : N ≤ 2 * S := by simpa using hU.1
  have hnum : 2 * S * S * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ A := by
    have h1 : 2 * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ S * S :=
      (by linarith : 2 * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ S).trans (Nat.le_mul_self S)
    calc 2 * S * S * (1 + 2 * card (σ × Fin (finrank ℚ F)))
        = S * S * (2 * (1 + 2 * card (σ × Fin (finrank ℚ F)))) := by ring
      _ ≤ S * S * (S * S) := Nat.mul_le_mul_left _ h1
      _ = A := by rw [hASImpl]; ring
  have hH := hsum hph _ N S A τ (𝒢.z.val ∘ c) J hτ (fun k => (hc k).2) hJA hMulEq_481 hnum
  have carrier15 : ∑ l, logHeight₁ (𝒢.z.val (f₀ l)) ≤ A * J :=
    calc ∑ l, logHeight₁ (𝒢.z.val (f₀ l)) = ∑ l, logHeight₁ (aeval (𝒢.z.val ∘ c) (τ l)) :=
          Finset.sum_congr rfl fun l _ => by rw [hv0Aux l]
      _ ≤ A * J := hH
  rw [hLinearIndependentEq_9] at hli
  exact ⟨⟨⟨by rw [Fintype.card_fin]; exact hMulEq_481.trans hMulEqBy_243, fun l => ⟨hDimEq_5 l, hNeA l⟩⟩, carrier15⟩,
    linearIndependentRow_5 _ hli, hValEq_33, hLinearIndependentEq_9⟩
end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
end
end

/- P.M02398 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open MvPolynomial NumberField Module Matrix Height Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm
open Fintype (card)
/-- 给出 arithmeticExplicitInequalities_2 a β 的等价表达式。 -/ private theorem powEq_251 (a β : ℕ) :
    arithmeticExplicitInequalities_2 a β = 2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)) := by
  rw [arithmeticExplicitInequalities_2, logAux_15, arithmeticAux_35, Nat.log_pow (by norm_num), ← pow_mul]
  generalize (a + 11) ^ 163 * (β + 1) = E
  exact congrArg (2 ^ ·) (by ring)
/-- 估计 2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 的上界。 -/ private theorem powBoundAux_1195 (a β : ℕ) :
    2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 ≤ 2 ^ (β + 6 * a + 6) := by
  have ht : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have h1 : a ^ 2 ≤ (2 ^ a) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : a ^ 2 + 4 ≤ 4 * (2 ^ a) ^ 2 := by nlinarith
  have h3 : (a ^ 2 + 4) ^ 2 ≤ (4 * (2 ^ a) ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
  have he : 2 ^ (β + 6 * a + 6) = 2 ^ (β + 2) * (2 ^ a) ^ 2 * (4 * (2 ^ a) ^ 2) ^ 2 := by
    rw [show β + 6 * a + 6 = (β + 2) + 2 * a + (4 + 4 * a) by ring, pow_add, pow_add]
    ring
  rw [he]
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h3
/-- 估计 2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 的上界。 -/ private theorem powBoundAux_1467 (a β : ℕ) :
    2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 ≤ arithmeticExplicitInequalities_2 a β := by
  refine (powBoundAux_1195 a β).trans ?_
  rw [powEq_251]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  set E := (a + 11) ^ 163 * (β + 1)
  have h1 : a + 11 ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
  have h2 : a + β + 11 ≤ E := by
    have : (a + 11) * (β + 1) ≤ E := Nat.mul_le_mul h1 le_rfl
    nlinarith
  omega
/-- 证明 L + dimA A 1 + dimA A 1 ≤ dimA A 9 * L。 -/ private theorem dimBound_25 (A L : ℕ) (hL : 0 < L) : L + dimA A 1 + dimA A 1 ≤ dimA A 9 * L := by
  unfold dimA
  set c := 1000 * (A + 1)
  have hc : 1000 ≤ c := by omega
  have h8Aux : 3 ≤ c ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) c |>.trans' hc)
  have h9Aux : c ^ 9 = c * c ^ 8 := by ring
  rw [pow_one, h9Aux]
  have : c * 3 ≤ c * c ^ 8 := Nat.mul_le_mul le_rfl h8Aux
  nlinarith
/-- 证明条件 DisjointSubgroupEquivCond。 -/ private theorem dimFinInf (hR : CharZeroGermCond) (𝒢 : Germ ℚ) (a β X L : ℕ) (J : ℝ)
    (hD : 𝒢.DisjointSubgroupEquivCond (arithmeticExplicitInequalities_2 a β) X L (depth a β * L) J) :
    𝒢.DisjointSubgroupEquivCond (arithmeticExplicitInequalities_2 a β) X (L + dimA (arithmeticExplicitInequalities_2 a β) 1 + dimA (arithmeticExplicitInequalities_2 a β) 1)
      (finInf (a ^ 2 + 1) (arithmeticExplicitInequalities_2 a β) * (L + dimA (arithmeticExplicitInequalities_2 a β) 1 + dimA (arithmeticExplicitInequalities_2 a β) 1)) J := by
  have ⟨hs, hCoeffMemL, hL, _⟩ := hD
  refine ((hR ℚ 𝒢 (arithmeticExplicitInequalities_2 a β) X L).2.2.2.2.2.2 _ J hD).2 _ _ _ hs (by omega) (by omega) |>.1 ?_
  unfold depth
  calc finInf (a ^ 2 + 1) (arithmeticExplicitInequalities_2 a β) * (L + dimA (arithmeticExplicitInequalities_2 a β) 1 + dimA (arithmeticExplicitInequalities_2 a β) 1)
      ≤ finInf (a ^ 2 + 1) (arithmeticExplicitInequalities_2 a β) * (dimA (arithmeticExplicitInequalities_2 a β) 9 * L) :=
        Nat.mul_le_mul le_rfl (dimBound_25 _ L hL)
    _ = dimA (arithmeticExplicitInequalities_2 a β) 9 * finInf (a ^ 2 + 1) (arithmeticExplicitInequalities_2 a β) * L := by ring
/-- 证明条件 GermDepthCond。 -/ theorem powBoundDim : GermDepthCond := by
  intro hR hF 𝒢 a β X L N J f₀ ha hs hD frobFiber hgateAux
  have hk := powBoundAux_1467 a β
  have hk0Aux : 0 < 2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 := by positivity
  have h := hF 𝒢 (a ^ 2) (arithmeticExplicitInequalities_2 a β) (2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2) X
    (L + dimA (arithmeticExplicitInequalities_2 a β) 1 + dimA (arithmeticExplicitInequalities_2 a β) 1) J (Fin N) f₀ hs hk0Aux hk (dimFinInf hR 𝒢 a β X L J hD)
    frobFiber hgateAux
  convert h using 2
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  push_cast
  field_simp
end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
end
end

/- P.M30087 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open MvPolynomial NumberField Module Matrix Height Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm
open Fintype (card)
/-- 证明 a ^ 2 ≤ arithmeticAux_35 a β。 -/ private theorem powBoundAux_646 (a β : ℕ) : a ^ 2 ≤ arithmeticAux_35 a β := by
  unfold arithmeticAux_35
  have h₁ : a ^ 2 ≤ (a + 11) ^ 163 * (β + 1) :=
    calc a ^ 2 ≤ (a + 11) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (a + 11) ^ 163 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) h₁)
/-- 以 arithmeticExplicitInequalities_2 a β 作为左端的上界。 -/ private theorem logBound_672 (a β : ℕ) : logAux_15 0 (arithmeticAux_35 a β) ^ 2 ≤ arithmeticExplicitInequalities_2 a β := by
  unfold arithmeticExplicitInequalities_2
  have h : 1 ≤ logAux_15 0 (arithmeticAux_35 a β) := Nat.one_le_two_pow
  exact Nat.pow_le_pow_right h (by norm_num)
/-- 证明左端非零。 -/ private theorem derivationNeZero_5 (K : Type) [Field K] [CharZero K] (x : Fin 0 → K) :
    matrixDet_2 (Fin.elim0 : Fin 0 → Derivation ℚ K K) x ≠ 0 := by
  unfold matrixDet_2
  simp [Matrix.det_isEmpty]
/-- 证明条件 NumFieldGermCond_8。 -/ theorem hliftFEq : NumFieldGermCond_8 := by
  intro hlift pNat_3 hreg fIdentity hrows hbasis F σ _ _ _ a β X L r 𝒢 𝒢' ε c ξ hX hs hσ hR hT hc he hU halg
  have hcard : 𝒢'.s ≤ 𝒢.s := by
    simpa using Fintype.card_le_of_surjective _ he
  have hy : ∀ k, 𝒢'.CoeffEvalH X (L + dimA (arithmeticExplicitInequalities_2 a β) 1) ((ε.j ∘ c) k) ∧
      ∃ q : ℚ, 𝒢'.z.val ((ε.j ∘ c) k) = q := by
    intro k
    refine ⟨(hreg F 𝒢' 0 X L).1 _ _ _ (by omega) le_rfl (Nat.le_add_right _ _)
      (fIdentity.1 ℚ F 𝒢 𝒢' ε X L _ (hc k)), 𝒢.z.val (c k), ?_⟩
    rw [Function.comp_apply, (ε.val _ (hc k).1).2, eq_ratCast]
  have mulLeAdd : LinearIndependent F (𝒢'.mvPIffEval (𝒢'.D ∘ ε.e) (ε.j ∘ c)).row := by
    refine hrows F 𝒢' (Fin 𝒢.s) _ ε.e (ε.j ∘ c) ε.e.injective fun k => ?_
    obtain ⟨m, hm⟩ := hT k
    exact ⟨m, by simp [hm, ε.coord]⟩
  have algebraMapSubscheme : MvPolyBddDegreeCond_4 (arithmeticAux_35 a β) (ε.j ∘ c) (ξ ∘ (Fin.elim0 : Fin 0 → σ ⊕ Fin r)) ξ := by
    have h : ξ ∘ (Fin.elim0 : Fin 0 → σ ⊕ Fin r) = Fin.elim0 := funext fun i => i.elim0
    rw [h]
    exact halg
  exact hlift F 𝒢' (arithmeticAux_35 a β) (arithmeticExplicitInequalities_2 a β) X (L + dimA (arithmeticExplicitInequalities_2 a β) 1) 0 (σ ⊕ Fin r)
    (σ × Fin (finrank ℚ F)) (Fin 𝒢.s) ξ (ε.j ∘ c) Fin.elim0 Fin.elim0 (𝒢'.D ∘ ε.e)
    (logBound_672 a β) (hcard.trans (hs.trans (powBoundAux_646 a β)))
    (pNat_3 F 𝒢 𝒢' ε _ X _ 6 he hR) hU (hbasis hreg ℚ F 𝒢 𝒢' ε X _ he hX)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact hσ.trans (powBoundAux_646 a β)) hy
    (fun k => k.elim0) (fun i => i.elim0) (derivationNeZero_5 _ _) mulLeAdd algebraMapSubscheme
end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
end
end

/- P.M47975 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open MvPolynomial NumberField Module Matrix Arithmetic.V.SharpForm
/-- 证明条件 LangCondCond。 -/ theorem fEqHmult (dim : GermCardCond) (coord : GermInjectiveCond) (basis : CharZeroGermCond_9) (ext : CharZeroGermCond_8)
    (val : GermMvPolyCond_2) (rootA : MvPolyBddDegreeCond_6) (ready : GermDepthCond_2) (lift : NumFieldGermCond_8) (level : NumFieldGermCond_6)
    (short : GermDepthCond) (rangeNonunits : NumFieldGermCond_9) (reindex : CharZeroMatrixCond_4) (mono : NumFieldMatrixCond_38) (topEqLam : SizeDepthCond_4) :
    LangCondCond := by
  intro hreg fIdentity hmult hph hra hll hfb hpr F σ _ _ _ a β X L r J 𝒢 𝒢' ε c ξ hcard algebraMapAux_156 hT hc hsurj hunits halg
  obtain ⟨hs, hγ⟩ := dim ℚ 𝒢 σ (finrank ℚ F) a c hcard hT
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have ha : 1 ≤ a := by omega
  have hX : 2 ≤ X := algebraMapAux_156.2.2.2.1
  have hCoeffMemL : arithmeticExplicitInequalities_2 a β ≤ L := algebraMapAux_156.2.1
  obtain ⟨m, hm, -⟩ := algebraMapAux_156.2.2.2.2
  obtain ⟨hJA, hLogBound_38, hΛ⟩ := topEqLam hmult a β X L m (finrank ℚ F) J ha (by omega) hX hCoeffMemL hm
  obtain ⟨hReadyHmult, hLeRflEq_16⟩ := ready hreg hmult 𝒢 a β X L J hs algebraMapAux_156
  obtain ⟨N, τ, hτ, hU, hli, hlifts⟩ := lift hll hra hreg fIdentity coord basis F σ a β X L r 𝒢 𝒢' ε c ξ hX hs hγ
    hReadyHmult hT (fun k => (hc k).1) hsurj hunits halg
  obtain ⟨hlevel, hHlevelHrows, hvalAux, hrows⟩ := level hreg rootA ext val F σ a β X L N J 𝒢 𝒢' ε c τ hph hJA hs hγ hCoeffMemL
    hLeRflEq_16 hc hτ hU hli
  obtain ⟨e₀, hdetAux, hball⟩ := short hreg hfb 𝒢 a β X L N J _ ha hs algebraMapAux_156 hlevel hHlevelHrows
  obtain ⟨e, hSeminorm_2, he⟩ := reindex F 𝒢.s 𝒢'.s (σ ⊕ Fin r) ε.e (𝒢'.mvPIffEval 𝒢'.D ξ) e₀ ⟨ε.e.injective, hsurj⟩ hdetAux
  refine ⟨e, hSeminorm_2, fun s I => ?_⟩
  obtain ⟨I₀, hI⟩ := he s I
  have hM : 2 ≤ X ^ size (L + dimA (arithmeticExplicitInequalities_2 a β) 1 + dimA (arithmeticExplicitInequalities_2 a β) 6) :=
    hX.trans (Nat.le_self_pow (by unfold size; positivity) X)
  obtain ⟨N', hN', diffExp, valuationWithZero_4⟩ := rangeNonunits hpr F 𝒢' (σ ⊕ Fin r) 𝒢.s N (arithmeticExplicitInequalities_2 a β) _ _ ξ _ (𝒢'.D ∘ ε.e) _ _ e₀ hM
    hlifts (fun l => ⟨(hlevel.1.2 l).2, hvalAux l⟩) hrows hball s I₀
  refine ⟨N', hN', diffExp.trans hLogBound_38, ?_⟩
  rw [hI]
  exact mono F s (σ ⊕ Fin r) N' _ _ _ _ hΛ valuationWithZero_4
end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
end
end

/- P.M89162 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open Arithmetic.V.SharpForm
namespace GermDepthCond_2
/-- 证明 1 + dimA A 1 + dimA A k ≤ dimA A 9。 -/ theorem dimBound_30 (A k : ℕ) (hk : k ≤ 6) : 1 + dimA A 1 + dimA A k ≤ dimA A 9 := by
  unfold dimA
  have hB : 2 ≤ 1000 * (A + 1) := by omega
  generalize 1000 * (A + 1) = B at hB ⊢
  have h1 : B ^ 1 ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hk' : B ^ k ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) hk
  have h3 : 2 ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
  have h6Aux : 1 ≤ B ^ 6 := Nat.one_le_pow _ _ (by omega)
  have h9Aux : B ^ 9 = B ^ 6 * B ^ 3 := by ring
  have hLogEq_84 : B ^ 6 * 2 ^ 3 ≤ B ^ 6 * B ^ 3 := Nat.mul_le_mul_left _ h3
  omega
/-- 估计 L + dimA A 1 + dimA A k 的上界。 -/ theorem dimBound_22 (A k L m : ℕ) (hk : k ≤ 6) (hL : 0 < L) (hm : 0 < m) :
    L + dimA A 1 + dimA A k ≤ dimA A 9 * m * L := by
  have hc := dimBound_30 A k hk
  calc L + dimA A 1 + dimA A k ≤ (1 + dimA A 1 + dimA A k) * L := by nlinarith
    _ ≤ dimA A 9 * L := Nat.mul_le_mul_right _ hc
    _ ≤ dimA A 9 * m * L := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right    _ hm)
end GermDepthCond_2
open GermDepthCond_2 in
/-- 证明条件 GermDepthCond_2。 -/ theorem depthFinInf : GermDepthCond_2 := by
  intro hR hM 𝒢 a β X L J _ hD
  have hTypeAux_9 := (hR ℚ 𝒢 (arithmeticExplicitInequalities_2 a β) X L).2.2.2.2.2.2 (depth a β * L) J hD
  obtain ⟨hs, hCoeffMemL, hL, -⟩ := hD
  have hm : 0 < finInf (a ^ 2 + 1) (arithmeticExplicitInequalities_2 a β) :=
    ((hM.1 (a ^ 2 + 1) (a ^ 2 + 1) (arithmeticExplicitInequalities_2 a β) (arithmeticExplicitInequalities_2 a β) le_rfl le_rfl).2.2.2.2).1
  obtain ⟨-, pNat_3, -⟩ := hTypeAux_9.2 (arithmeticExplicitInequalities_2 a β) (L + dimA (arithmeticExplicitInequalities_2 a β) 1) 0 hs (by omega) (by omega)
  have hk (k : ℕ) (hk : k ≤ 6) : L + dimA (arithmeticExplicitInequalities_2 a β) 1 + dimA (arithmeticExplicitInequalities_2 a β) k ≤ depth a β * L := by
    unfold depth
    exact dimBound_22 _ k L _ hk hL hm
  exact ⟨pNat_3 6 (hk 6 le_rfl), pNat_3 2 (hk 2 (by norm_num))⟩
end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
end
end

/- P.M44647 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open MvPolynomial Height Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm
open Fintype (card)
namespace MvPolyBddDegreeCond_6
/-- 估计 1 + ∑ k, logHeight₁ (y k) 的上界。 -/ private lemma logHeightLeCard_7 (γ : Type) [Fintype γ] (y : γ → ℚ) (J : ℝ)
    (hy : ∀ k, logHeight₁ (y k) ≤ 2 * J) (hJA : 1 ≤ J) :
    1 + ∑ k, logHeight₁ (y k) ≤ (1 + 2 * card γ) * J := by
  have hs : ∑ k, logHeight₁ (y k) ≤ ∑ _k : γ, 2 * J := Finset.sum_le_sum fun k _ => hy k
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  nlinarith
end MvPolyBddDegreeCond_6
open MvPolyBddDegreeCond_6 in
/-- 证明条件 MvPolyBddDegreeCond_6。 -/ theorem leTransZeroLeOne_2 : MvPolyBddDegreeCond_6 := by
  intro hP γ _ N g A τ y J hτ hy hJA hN hA
  have hJ0Aux : (0 : ℝ) ≤ J := le_trans zero_le_one hJA
  have htermA : ∀ l, logHeight₁ (aeval y (τ l)) ≤ (g * (1 + 2 * card γ) : ℝ) * J := fun l => by
    have h1 := hP γ g (τ l) y (hτ l)
    have h2 := logHeightLeCard_7 γ y J hy hJA
    calc logHeight₁ (aeval y (τ l)) ≤ g * (1 + ∑ k, logHeight₁ (y k)) := h1
      _ ≤ g * ((1 + 2 * card γ) * J) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg g)
      _ = (g * (1 + 2 * card γ) : ℝ) * J := by ring
  have hsum : ∑ l, logHeight₁ (aeval y (τ l)) ≤ N * ((g * (1 + 2 * card γ) : ℝ) * J) := by
    calc ∑ l, logHeight₁ (aeval y (τ l)) ≤ ∑ _l : Fin N, (g * (1 + 2 * card γ) : ℝ) * J :=
          Finset.sum_le_sum fun l _ => htermA l
      _ = N * ((g * (1 + 2 * card γ) : ℝ) * J) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNoetherian : (N * (g * (1 + 2 * card γ)) : ℝ) ≤ A := by
    have : N * (g * (1 + 2 * card γ)) ≤ A :=
      le_trans (Nat.mul_le_mul_right _ hN) (by rw [← mul_assoc]; exact hA)
    exact_mod_cast this
  calc ∑ l, logHeight₁ (aeval y (τ l)) ≤ N * ((g * (1 + 2 * card γ) : ℝ) * J) := hsum
    _ = (N * (g * (1 + 2 * card γ)) : ℝ) * J := by ring
    _ ≤ A * J := mul_le_mul_of_nonneg_right hNoetherian hJ0Aux
end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
end
end

/- P.M47900 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open Matrix
/-- 证明左端非零。 -/ private theorem detNeZero_49 {F : Type} [Field F] [CharZero F] {m n : ℕ} (g : Fin m ≃ Fin n)
    (e₀ : Matrix (Fin m) (Fin m) ℚ) (h : e₀.det ≠ 0) :
    (Matrix.reindex g g (e₀.map (Rat.cast : ℚ → F))).det ≠ 0 := by
  rw [det_reindex_self]
  change ((Rat.castHom F).mapMatrix e₀).det ≠ 0
  rw [← RingHom.map_det]
  exact (map_ne_zero (Rat.castHom F)).mpr h
/-- 由外延性得含矩阵的等式。 -/ private theorem submatrixEq_39 {F : Type} [Field F] {m n : ℕ} {ι : Type} (g : Fin m ≃ Fin n)
    (Z : Matrix (Fin n) ι F) (e₀ : Matrix (Fin m) (Fin m) ℚ) {s : ℕ} (I : Fin s → Fin n) :
    (Matrix.reindex g g (e₀.map (Rat.cast : ℚ → F))).submatrix I id * Z =
      (e₀.submatrix (g.symm ∘ I) id).map Rat.cast * Z.submatrix g id := by
  ext a l
  simp only [Matrix.mul_apply, submatrix_apply, reindex_apply, map_apply, id_eq]
  calc _ = ∑ k, (e₀ (g.symm (I a)) k : F) * Z (g k) l :=
        (Equiv.sum_comp g (fun j => (e₀ (g.symm (I a)) (g.symm j) : F) * Z j l)).symm.trans (by simp)
    _ = _ := rfl
/-- 证明条件 CharZeroMatrixCond_4。 -/ theorem reindexA : CharZeroMatrixCond_4 := by
  intro F _ _ m n ι g Z e₀ hg he₀
  let g' : Fin m ≃ Fin n := Equiv.ofBijective g hg
  refine ⟨Matrix.reindex g' g' (e₀.map Rat.cast), detNeZero_49 g' e₀ he₀, fun s I => ?_⟩
  exact ⟨g'.symm ∘ I, submatrixEq_39 g' Z e₀ I⟩
end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
end
end

/- P.M56448 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open MvPolynomial
/-- 归纳得 f (aeval x P) = aeval (f ∘ x) P。 -/ private lemma mvPolyEq_26 {R S γ : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : γ → R)
    (P : MvPolynomial γ ℤ) : f (aeval x P) = aeval (f ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
/-- 证明条件 GermMvPolyCond_2。 -/ theorem aevalSubtype : GermMvPolyCond_2 := by
  intro F _ 𝒢 γ c P hc
  let c' : γ → 𝒢.z.A := fun k => ⟨c k, hc k⟩
  have hsub : (aeval c' P : 𝒢.K) = aeval c P := by
    exact mvPolyEq_26 𝒢.z.A.subtype c' P
  have hmem : aeval c P ∈ 𝒢.z.A := hsub ▸ (aeval c' P).2
  refine ⟨hmem, ?_, fun K' _ j => mvPolyEq_26 j c P⟩
  have hvalAux : ∀ y (h : y ∈ 𝒢.z.A), 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := fun y h => by
    simp [Arithmetic.V.PtA.val, h]
  have hcomp : 𝒢.z.val ∘ c = 𝒢.z.φ ∘ c' := funext fun k => hvalAux (c k) (hc k)
  rw [hcomp, hvalAux _ hmem, ← mvPolyEq_26 𝒢.z.φ c' P]
  congr 1
  exact Subtype.ext hsub.symm
end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
end
end

/- P.M36639 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open Arithmetic.V.SharpForm
namespace CharZeroGermCond_8
/-- 证明 𝒢.D i f ∈ 𝒢.z.A。 -/ theorem hcoordHderivMem (injectiveAlgebraMap_25 : CharZeroGermCond) {F₀ : Type} [Field F₀] [CharZero F₀] (𝒢 : Germ F₀) {a X L : ℕ}
    (hR : 𝒢.MidMask a X L 2) {f : 𝒢.K} (hf : 𝒢.CoeffEvalH X L f) (i : Fin 𝒢.s) : 𝒢.D i f ∈ 𝒢.z.A := by
  obtain ⟨-, hcoord, -, -, -, hderiv, -⟩ := injectiveAlgebraMap_25 F₀ 𝒢 a X L
  have hX : 2 ≤ X := hR.2.2.1
  exact (hderiv f (𝒢.D i) hR hf fun k => (hcoord hX).1.2 i k).1
end CharZeroGermCond_8
open CharZeroGermCond_8 in
/-- 证明条件 CharZeroGermCond_8。 -/ theorem germMatrix : CharZeroGermCond_8 := by
  intro injectiveAlgebraMap_25 F₀ F _ _ _ _ 𝒢 𝒢' ε a X L ι g hR hg
  refine ⟨fun l => (ε.val (g l) (hg l).1).2, ?_⟩
  ext i l
  simp only [Germ.mvPIffEval, Matrix.of_apply, Matrix.map_apply, Function.comp_apply]
  rw [(ε.deriv (g l)).1 i]
  exact (ε.val _ (hcoordHderivMem injectiveAlgebraMap_25 𝒢 hR (hg l) i)).2
end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
end
end

/- P.M18397 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
/-- 证明条件 CharZeroGermCond_9。 -/ theorem hsurjInjective : CharZeroGermCond_9 := by
  intro updateAux_19 F₀ F _ _ _ _ 𝒢 𝒢' ε X L hsurj hX
  have htargetAux_2 : 𝒢'.LeadInlCarrier X L 𝒢'.D := ((updateAux_19 F 𝒢' 0 X L).2.1 hX).1
  have hinj : Function.Injective (Sum.elim (Fin.elim0 : Fin 0 → Fin 𝒢'.s) ε.e) := by
    rintro (a | a) (b | b) h
    · exact a.elim0
    · exact a.elim0
    · exact b.elim0
    · exact congrArg Sum.inr (ε.e.injective h)
  have hfunAux : (Sum.elim (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢'.K 𝒢'.K) (𝒢'.D ∘ ε.e)) =
      𝒢'.D ∘ Sum.elim (Fin.elim0 : Fin 0 → Fin 𝒢'.s) ε.e := by
    funext a
    rcases a with a | a
    · exact a.elim0
    · rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hfunAux]
    exact htargetAux_2.1.comp _ hinj
  · rintro (a | a) i
    · exact a.elim0
    · exact htargetAux_2.2 (ε.e a) i
  · have h := Fintype.card_of_bijective (⟨ε.e.injective, hsurj⟩ : Function.Bijective ε.e)
    simpa using h
end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
end
end

/- P.M75801 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
namespace GermInjectiveCond
/-- 给出 val 的计算公式。 -/ theorem arithmeticPointEq {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F) (p : Prop) [Decidable p] :
    z.val (if p then (1 : K) else 0) = if p then 1 else 0 := by
  split_ifs
  · simp only [Arithmetic.V.PtA.val, z.A.one_mem, ↓reduceDIte]
    exact z.φ.map_one
  · simp only [Arithmetic.V.PtA.val, z.A.zero_mem, ↓reduceDIte]
    exact z.φ.map_zero
end GermInjectiveCond
/-- 证明条件 GermInjectiveCond。 -/ theorem linearIndependentIffSumApply : GermInjectiveCond := by
  intro F _ 𝒢 κ γ e y he hy
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨l, hl⟩ := hy i
  have h := congrFun hg l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row, Germ.mvPIffEval,
    Matrix.of_apply, Function.comp_apply, hl, 𝒢.dual, he.eq_iff, GermInjectiveCond.arithmeticPointEq] at h
  simpa [he.eq_iff, hi] using h
end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
end
end

/- P.M63671 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open Matrix
/-- 给出 (e₀.submatrix I id * U) i 的等价表达式。 -/ private theorem submatrixEqMul_2 {m N s : ℕ} (e₀ : Matrix (Fin m) (Fin m) ℚ) (U : Matrix (Fin m) (Fin N) ℚ)
    (I : Fin s → Fin m) (i : Fin s) : (e₀.submatrix I id * U) i = (e₀ * U) (I i) :=
  rfl
/-- 证明条件 NumFieldGermCond_9。 -/ theorem submatrixAux_6 : NumFieldGermCond_9 := by
  intro argumentAux_10 F _ _ 𝒢 ι m N n M Λ ξ f u y U e₀ hM submatrixAux_9 hy truncCarrier padicNormA s I
  exact argumentAux_10 F 𝒢 ι (Fin N) (Fin m) n M s Λ ξ f u y U (e₀.submatrix I id) hM submatrixAux_9 hy truncCarrier
    (fun w i => by rw [submatrixEqMul_2]; exact padicNormA w (I i))
end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
end
end

/- P.M15657 -/
section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open Fintype (card)
/-- 证明条件 GermCardCond。 -/ theorem injectiveBasis : GermCardCond := by
  intro F _ 𝒢 σ _ d a c hle hT
  have hinj : Function.Injective 𝒢.T := 𝒢.basis.1.injective
  choose g hg using hT
  have hginj : Function.Injective g := fun i j h => hinj (by rw [← hg i, ← hg j, h])
  have hs : 𝒢.s ≤ card σ * d := by simpa using Fintype.card_le_of_injective g hginj
  have hsq : card σ * d ≤ a ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact ⟨hs.trans hsq, hsq⟩
end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
end

/- P.M10040 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open NumberField Arithmetic.V.SharpForm
/-- 证明条件 NumFieldMatrixCond_38。 -/ theorem expLeExp : NumFieldMatrixCond_38 := by
  intro F _ _ s ι N Λ Λ' x Z hΛ hZImpl
  exact ⟨fun w a l => (hZImpl.1 w a l).trans (Real.exp_le_exp.mpr hΛ), hZImpl.2⟩
end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
end
end

/- P.M38641 -/
section
namespace Arithmetic.V.SharpForm
open GermDepthTheory_2.GermDepthTheory
/-- 由 fEqHmult 推出 LangCondCond。 -/ theorem injectiveBasisHsurjInjective : LangCondCond :=
  fEqHmult injectiveBasis linearIndependentIffSumApply hsurjInjective germMatrix aevalSubtype leTransZeroLeOne_2 depthFinInf
    hliftFEq fEqLog powBoundDim submatrixAux_6 reindexA expLeExp dsimpSizeBound
end Arithmetic.V.SharpForm
end

/- P.M28134 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.OneCond
open MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
/-- 给出 aeval w (subst p F) 的等价表达式。 -/ private lemma aevalEq_15 {π ι K : Type} [Field K] (p : π → K) (w : ι → K) (F : MvPolynomial (π ⊕ ι) ℤ) :
    aeval w (subst p F) = aeval (Sum.elim p w) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add F F' hF hF' => simp only [subst, map_add] at hF hF' ⊢; rw [hF, hF']
  | mul_X F i hF =>
    simp only [subst, map_mul] at hF ⊢
    rw [hF]
    rcases i with k | j <;> simp
/-- 给出 pderiv j (subst p F) 的等价表达式。 -/ private lemma pderivEqAeval_2 {π ι K : Type} [Field K] (p : π → K) (F : MvPolynomial (π ⊕ ι) ℤ) (j : ι) :
    pderiv j (subst p F) = subst p (pderiv (.inr j) F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add F F' hF hF' => simp only [subst, map_add] at hF hF' ⊢; rw [hF, hF']
  | mul_X F i hF =>
    simp only [subst] at hF ⊢
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, hF]
    rcases i with k | l <;> simp [Pi.single_apply]
/-- 证明 (rename e P) 满足规模界 g。 -/ private lemma boundedDegreeRename {α β : Type} {g : ℕ} {e : α → β} (he : Function.Injective e) {P : MvPolynomial α ℤ}
    (hP : BddDegA g P) : BddDegA g (rename e P) := by
  classical
  refine ⟨(totalDegree_rename_le e P).trans hP.1, ?_⟩
  rw [support_rename_of_injective he, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective he h]
  simpa [coeff_rename_mapDomain e he] using hP.2
/-- 证明总次数与系数绝对值之和的界。 -/ private lemma boundedDegreeMvPoly {α : Type} {g : ℕ} (h : 1 ≤ g) (i : α) : BddDegA g (X i : MvPolynomial α ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact h, ?_⟩
  simpa [support_X, coeff_X] using Nat.one_le_two_pow
variable {σ ν : Type} [Fintype σ] [Fintype ν] (d r : ℕ) (R : Fin r → MvPolynomial (Option σ) ℤ) (n : σ → ℕ)
  (f : ν → Fin r)
/-- 按构造子分别给出 matrixCard 的值。 -/ def matrixCard : σ ⊕ ν → MvPolynomial ((σ × Fin d) ⊕ (σ ⊕ ν)) ℤ
  | .inl s => mvPolyAux_424 d (n s) s (.inl s)
  | .inr u => rename .inr (rename (fun o : Option σ => o.elim (.inr u) .inl) (R (f u)))
omit [Fintype σ] [Fintype ν] in
/-- 证明 (matrixCard d r R n f i) 满足规模界 g。 -/ theorem boundedDegreeMatrixCard_2 (hB : MvPolyBddDegreeCond) {g : ℕ} (hn : ∀ s, n s ≤ d) (hR : ∀ l, BddDegA g (R l))
    (hg : 2 * d + 1 ≤ g) (i : σ ⊕ ν) : BddDegA g (matrixCard d r R n f i) := by
  have hEval4 := fun (α β : Type) (P : MvPolynomial α ℤ) => (hB α β g g P 0).2.2.2.2.2.2.2.2.2.1
  rcases i with s | u
  · exact (hB _ Unit (2 * d + 1) g (mvPolyAux_424 d (n s) s (Sum.inl s) : MvPolynomial ((σ × Fin d) ⊕ (σ ⊕ ν)) ℤ) 0).1 hg
      (boundedDegreeMvPoly_46 d hB (hn s) s _)
  · exact hEval4 _ _ _ (hEval4 _ _ _ (hR _) _) _
/-- 证明条件 AevalPderivCond。 -/ theorem algebraMapGt_7 {K : Type} [Field K] (p : σ × Fin d → K) (w : σ ⊕ ν → K)
    (hminAux : ∀ s, aeval (Sum.elim p w) (mvPolyAux_424 d (n s) s (.inl s)) = 0)
    (hminImpl_2 : ∀ s, aeval (Sum.elim p w) (pderiv (.inr (.inl s)) (mvPolyAux_424 d (n s) s (.inl s))) ≠ 0)
    (hR : ∀ u, aeval (fun o : Option σ => o.elim (w (.inr u)) (w ∘ .inl)) (R (f u)) = 0)
    (hR' : ∀ u, aeval (fun o : Option σ => o.elim (w (.inr u)) (w ∘ .inl)) (pderiv none (R (f u))) ≠ 0) :
    AevalPderivCond ∅ (fun i => subst p (matrixCard d r R n f i)) w := by
  classical
  have key : ∀ (F : MvPolynomial ((σ × Fin d) ⊕ (σ ⊕ ν)) ℤ) (l : σ ⊕ ν),
      aeval w (pderiv l (subst p F)) = aeval (Sum.elim p w) (pderiv (.inr l) F) := fun F l => by
    rw [pderivEqAeval_2, aevalEq_15]
  have hinj : ∀ u : ν, Function.Injective (fun o : Option σ => o.elim (Sum.inr u) Sum.inl : Option σ → σ ⊕ ν) := by
    intro u o o' h
    rcases o with _ | s <;> rcases o' with _ | s' <;> simp_all
  have hptAux : ∀ u : ν, (Sum.elim p w ∘ Sum.inr) ∘ (fun o : Option σ => o.elim (Sum.inr u) Sum.inl : Option σ → σ ⊕ ν) =
      fun o : Option σ => o.elim (w (.inr u)) (w ∘ .inl) := by
    intro u; funext o; rcases o with _ | s <;> rfl
  refine ⟨fun i _ => ?_, fun v _ hvAux => ?_⟩
  · rw [aevalEq_15]
    rcases i with s | u
    · exact hminAux s
    · simp only [matrixCard, aeval_rename, Function.comp_assoc]
      rw [← Function.comp_assoc, hptAux]
      exact hR u
  · have hs : ∀ s, v (.inl s) = 0 := by
      intro s
      have h := hvAux (.inl s) (by simp)
      rw [Fintype.sum_eq_single (Sum.inl s)] at h
      · rw [key] at h
        exact (mul_eq_zero.mp h).resolve_right (hminImpl_2 s)
      · intro l hl
        rw [key]
        simp only [matrixCard]
        rw [pderivEqZero_17 d (n s) s hl]
        simp
    funext i
    rcases i with s | u
    · exact hs s
    · have h := hvAux (.inr u) (by simp)
      have hd : ∀ l : σ ⊕ ν, pderiv (Sum.inr l) (matrixCard d r R n f (.inr u)) =
          rename Sum.inr (pderiv l (rename (fun o : Option σ => o.elim (Sum.inr u) Sum.inl) (R (f u)))) :=
        fun l => pderiv_rename Sum.inr_injective l _
      rw [Fintype.sum_eq_single (Sum.inr u)] at h
      · rw [key, hd] at h
        have h2 : pderiv (Sum.inr u) (rename (fun o : Option σ => o.elim (Sum.inr u) Sum.inl) (R (f u))) =
            rename (fun o : Option σ => o.elim (Sum.inr u) Sum.inl) (pderiv none (R (f u))) :=
          pderiv_rename (hinj u) none _
        rw [h2, aeval_rename, aeval_rename, hptAux] at h
        exact (mul_eq_zero.mp h).resolve_right (hR' u)
      · intro l hl
        rcases l with s | u'
        · rw [hs s, zero_mul]
        · rw [key, hd, pderiv_eq_zero_of_notMem_vars, map_zero, map_zero, mul_zero]
          intro hmem
          obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
          rcases o with _ | s
          · exact hl (congrArg Sum.inr (Sum.inr_injective ho).symm)
          · exact Sum.inl_ne_inr ho
/-- 选取 P 使 BddDegA (G g) P。 -/ theorem boundedDegreeNeAeval {K : Type} [Field K] [CharZero K] {a g : ℕ} {G : ℕ → ℕ}
    (hE : SubIffFam.CharZeroMvPolyCond_4 a G) (p : σ × Fin d → K) (w : σ ⊕ ν → K) (hcard : card σ + card ν ≤ 2 * a)
    (hg : ∀ i, BddDegA g (matrixCard d r R n f i)) (h1 : 1 ≤ g) (he : AevalPderivCond ∅ (fun i => subst p (matrixCard d r R n f i)) w)
    (t : σ ⊕ ν) : ∃ P : MvPolynomial ((σ × Fin d) ⊕ Option (Fin 0)) ℤ, BddDegA (G g) P ∧ subst p P ≠ 0 ∧
      aeval (Sum.elim p fun o : Option (Fin 0) => o.elim (w t) Fin.elim0) P = 0 := by
  classical
  obtain ⟨P, hPb, hP0, hPe⟩ := hE g K K (σ × Fin d) (σ ⊕ ν) p ∅ (matrixCard d r R n f) (X (.inr t)) w
    (by rw [Fintype.card_sum]; exact hcard) hg (boundedDegreeMvPoly h1 _) he
  let e : (∅ : Finset (σ ⊕ ν)) → Fin 0 := fun x => (Finset.notMem_empty _ x.2).elim
  have heAux : Function.Injective e := fun x => (Finset.notMem_empty _ x.2).elim
  have hoe : Function.Injective (Option.map e) := Option.map_injective heAux
  have hm : Function.Injective (Sum.map (id : σ × Fin d → σ × Fin d) (Option.map e)) := Sum.map_injective.2 ⟨Function.injective_id, hoe⟩
  refine ⟨rename (Sum.map (id : σ × Fin d → σ × Fin d) (Option.map e)) P, boundedDegreeRename hm hPb, ?_, ?_⟩
  · have hs : ∀ Q : MvPolynomial ((σ × Fin d) ⊕ Option (∅ : Finset (σ ⊕ ν))) ℤ,
        subst p (rename (Sum.map (id : σ × Fin d → σ × Fin d) (Option.map e)) Q) = rename (Option.map e) (subst p Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp [subst]
      | add F F' hF hF' => simp only [subst, map_add] at hF hF' ⊢; rw [hF, hF']
      | mul_X F i hF =>
        simp only [subst, map_mul] at hF ⊢
        rw [hF]
        rcases i with k | o <;> simp
    rw [hs]
    intro h0
    exact hP0 (rename_injective _ hoe (by rw [h0, map_zero]))
  · rw [aevalEq_15] at hPe
    rw [aeval_rename]
    convert hPe using 3
    funext x
    rcases x with k | _ | ⟨t', ht'⟩
    · rfl
    · simp [subst]
    · simp at ht'
end Arithmetic.V.SharpForm.OneCond
end
end

/- P.M61392 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Module Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer)
open Fintype (card)
namespace OneCond
/-- 估计 2 * a + β + 2 的上界。 -/ theorem logBound_6 (a β : ℕ) : 2 * a + β + 2 ≤ (a + 11) ^ 163 * (β + 1) := by
  have h1 : (a + 11) ^ 2 ≤ (a + 11) ^ 163 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e1 : 2 * a + 2 ≤ (a + 11) ^ 2 := by nlinarith
  have e2 : β ≤ (a + 11) ^ 2 * β := Nat.le_mul_of_pos_left β (pow_pos (by omega) 2)
  have e3A : (a + 11) ^ 2 * (β + 1) = (a + 11) ^ 2 * β + (a + 11) ^ 2 := by ring
  have h2 : 2 * a + β + 2 ≤ (a + 11) ^ 2 * (β + 1) := by linarith
  exact h2.trans (Nat.mul_le_mul_right _ h1)
/-- 证明 2 ^ (a + β + 1) ≤ arithmeticAux_35 a β。 -/ theorem powBoundAux_1041 (a β : ℕ) : 2 ^ (a + β + 1) ≤ arithmeticAux_35 a β := by
  unfold arithmeticAux_35
  have := logBound_6 a β
  exact Nat.pow_le_pow_right (by norm_num) (by linarith)
/-- 证明 m * a + m + r ≤ arithmeticAux_35 a β。 -/ theorem addBound_460 {m r a β : ℕ} (hm : m ≤ a) (hr : r ≤ 2 ^ β) : m * a + m + r ≤ arithmeticAux_35 a β := by
  have h1 : a < 2 ^ a := Nat.lt_two_pow_self
  have h2 : 2 ^ a * 2 ^ a ≤ 2 ^ (2 * a + β) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ β ≤ 2 ^ (2 * a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ a ≤ 2 ^ (2 * a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : m * a ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul (by omega) (by omega)
  have h6Aux : 2 ^ (2 * a + β + 2) = 2 ^ (2 * a + β) * 4 := by rw [pow_add]; norm_num
  have h7 : 2 ^ (2 * a + β + 2) ≤ arithmeticAux_35 a β := by
    unfold arithmeticAux_35; exact Nat.pow_le_pow_right (by norm_num) (logBound_6 a β)
  linarith
/-- 以 arithmeticAux_35 a β 作为左端的上界。 -/ theorem powBoundAux_1039 (hF : SubIffFam.MonotoneCondCond) (a β : ℕ) : (SubIffFam.arithmeticAux a)^[81] (2 ^ (a + β + 1)) ≤ arithmeticAux_35 a β := by
  have h1 := (hF a).2.1 81 (2 ^ (a + β + 1))
  have ha : a + 2 ≤ 2 ^ (a + β + 1) := by
    have h0 : a < 2 ^ a := Nat.lt_two_pow_self
    have h2 : 2 ^ (a + 1) ≤ 2 ^ (a + β + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (a + 1) = 2 ^ a * 2 := pow_succ 2 a
    linarith
  have h2 : a + 2 ^ (a + β + 1) + 2 ≤ 2 ^ (a + β + 2) := by rw [pow_succ 2 (a + β + 1)]; linarith
  have h3 : (a + β + 2) * (a + 11) ^ (2 * 81) ≤ (a + 11) ^ 163 * (β + 1) :=
    calc (a + β + 2) * (a + 11) ^ (2 * 81) ≤ (a + 11) * (β + 1) * (a + 11) ^ (2 * 81) :=
          Nat.mul_le_mul_right _ (by nlinarith)
      _ = (a + 11) ^ 163 * (β + 1) := by ring
  calc (SubIffFam.arithmeticAux a)^[81] (2 ^ (a + β + 1)) ≤ (a + 2 ^ (a + β + 1) + 2) ^ (a + 11) ^ (2 * 81) := h1
    _ ≤ (2 ^ (a + β + 2)) ^ (a + 11) ^ (2 * 81) := Nat.pow_le_pow_left h2 _
    _ = 2 ^ ((a + β + 2) * (a + 11) ^ (2 * 81)) := (pow_mul _ _ _).symm
    _ ≤ arithmeticAux_35 a β := by unfold arithmeticAux_35; exact Nat.pow_le_pow_right (by norm_num) h3
/-- 证明多项式的次数及系数界。 -/ theorem totalDegreeEqDerivation {σ : Type} {X g N : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (hg : g ≤ N)
    (h : BddDegA g P) : MatDer X N P :=
  ⟨h.1.trans hg, h.2.trans ((Nat.pow_le_pow_left hX g).trans (Nat.pow_le_pow_right (by omega) hg))⟩
/-- 证明 aeval y Q 非零。 -/ theorem aevalNeZero_68 {K F ι : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F) (y : ι → K)
    (hy : ∀ i, y i ∈ z.A) (Q : MvPolynomial ι ℤ) (h : aeval (z.val ∘ y) Q ≠ 0) : aeval y Q ≠ 0 := by
  intro h0
  apply h
  rw [← (mvPolyEq_3 z y hy Q).2, h0, valEqZero2]
/-- 证明两侧 aeval 的值相同。 -/ theorem aevalEq_536 {K σ τ τ' : Type} [CommRing K] (d n : ℕ) (s : σ) (p : σ × Fin d → K) {v : τ} {v' : τ'}
    (w : τ → K) (w' : τ' → K) (h : w v = w' v') :
    aeval (Sum.elim p w) (mvPolyAux_424 d n s v) = aeval (Sum.elim p w') (mvPolyAux_424 d n s v') := by
  simp [mvPolyAux_424, h]
/-- 证明所列各项多项式取值条件。 -/ theorem aevalEq_577 {σ F : Type} [Fintype σ] [DecidableEq σ] [Field F] {r : ℕ} {R : Fin r → MvPolynomial (Option σ) ℤ}
    {x : σ ⊕ Fin r → F} {V : σ → σ ⊕ Fin r → F} (hT : Tangent (dualNum3 R) x V) (l : Fin r) :
    aeval (fun o : Option σ => o.elim (x (.inr l)) (x ∘ .inl)) (R l) = 0 ∧
      aeval (fun o : Option σ => o.elim (x (.inr l)) (x ∘ .inl)) (pderiv none (R l)) ≠ 0 := by
  have hg : ∀ i : Fin r, Function.Injective (fun o : Option σ => o.elim (Sum.inr i) Sum.inl : Option σ → σ ⊕ Fin r) := by
    intro i o o' h
    cases o <;> cases o' <;> simp_all
  have hcomp : ∀ i : Fin r, x ∘ (fun o : Option σ => o.elim (Sum.inr i) Sum.inl) = fun o => o.elim (x (.inr i)) (x ∘ .inl) := by
    intro i; funext o; cases o <;> rfl
  have hM : (Matrix.of fun i j : Fin r => aeval x (pderiv (.inr j) (dualNum3 R i))) =
      Matrix.diagonal fun i => aeval (fun o : Option σ => o.elim (x (.inr i)) (x ∘ .inl)) (pderiv none (R i)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have key : pderiv (Sum.inr i) (rename (fun o : Option σ => o.elim (Sum.inr i) Sum.inl) (R i)) =
          rename (fun o : Option σ => o.elim (Sum.inr i) Sum.inl) (pderiv none (R i)) := pderiv_rename (hg i) none (R i)
      rw [Matrix.of_apply, Matrix.diagonal_apply_eq, dualNum3, key, aeval_rename, hcomp]
    · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ hij, dualNum3, pderiv_eq_zero_of_notMem_vars, map_zero]
      intro hvAux
      obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ hvAux)
      cases o <;> simp_all
  refine ⟨?_, ?_⟩
  · have h := hT.1 l
    rwa [dualNum3, aeval_rename, hcomp] at h
  · have h := hT.2.1
    rw [hM, Matrix.det_diagonal] at h
    exact Finset.prod_ne_zero_iff.1 h l (Finset.mem_univ l)
end OneCond
open OneCond in
/-- 证明条件 OneCond。 -/ theorem oneCond : OneCond := by
  intro hF hB hE _ hG F σ _ _ _ _ a β a' X L r R x V 𝒢 c hT hsize hs hALeL hX hc
  obtain ⟨hcard, hr, hRb, hx0, hSubmodCompletionWitt⟩ := hT
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  let n : σ → ℕ := fun s => (minpoly ℚ ((x ∘ Sum.inl) s)).natDegree
  have hn : ∀ s, n s ≤ finrank ℚ F := fun s => minpoly.natDegree_le (A := ℚ) _
  have hBddDegreeEq_23 : ∀ l, BddDegA (2 ^ (a + β + 1)) (R l) := fun l =>
    (hB _ Unit _ _ _ 0).1 (Nat.pow_le_pow_right (by norm_num) (by omega)) (hRb l)
  have hFinrankEqBy_11 : 2 * finrank ℚ F + 1 ≤ 2 ^ (a + β + 1) := by
    have h0 : a < 2 ^ a := Nat.lt_two_pow_self
    have h2 : 2 ^ (a + 1) ≤ 2 ^ (a + β + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (a + 1) = 2 ^ a * 2 := pow_succ 2 a
    have h4 : finrank ℚ F ≤ a := by omega
    linarith
  have hNotMemEmpty : ∀ {ν : Type} [Fintype ν] (f : ν → Fin r) (i : σ ⊕ ν),
      BddDegA (2 ^ (a + β + 1)) (matrixCard (finrank ℚ F) r R n f i) := fun f i =>
    boundedDegreeMatrixCard_2 _ _ R n f hB hn hBddDegreeEq_23 hFinrankEqBy_11 i
  have hSizeEqPowBound : 2 ^ (a + β + 1) ≤ size L := ((powBoundAux_1041 a β).trans (hsize.trans hALeL)).trans (szBd3 L)
  let p0 : σ × Fin (finrank ℚ F) → F := fun k => algebraMap ℚ F ((minpoly ℚ ((x ∘ Sum.inl) k.1)).coeff k.2)
  have hR0Aux := aevalEq_577 hSubmodCompletionWitt
  have hpvImpl : (fun k => algebraMap ℚ F (𝒢.z.val (c k))) = p0 := funext fun k => by rw [(hc k).2]; rfl
  have het : AevalPderivCond ∅ (fun i => subst (fun k => algebraMap ℚ F (𝒢.z.val (c k))) (matrixCard (finrank ℚ F) r R n id i)) x := by
    rw [hpvImpl]
    have hm0 : ∀ s, aeval (Sum.elim p0 x) (mvPolyAux_424 (finrank ℚ F) (n s) s (.inl s)) = 0 := fun s =>
      aevalEqZero_56 (x ∘ Sum.inl) s (Sum.inl s) x rfl
    have hm1 : ∀ s, aeval (Sum.elim p0 x) (pderiv (.inr (.inl s)) (mvPolyAux_424 (finrank ℚ F) (n s) s (.inl s))) ≠ 0 :=
      fun s => aevalNeZero_37 (x ∘ Sum.inl) s (Sum.inl s) x rfl
    exact algebraMapGt_7 _ _ R n id p0 x hm0 hm1 (fun u => (hR0Aux u).1) (fun u => (hR0Aux u).2)
  have hOrderOfEqCard : card (σ × Fin (finrank ℚ F)) + card (σ ⊕ Fin r) ≤ 2 ^ a' := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    have h1 := addBound_460 (m := card σ) (a := a) (β := β) (by omega) hr
    have h2 : card σ * finrank ℚ F ≤ card σ * a := Nat.mul_le_mul_left _ (by omega)
    have h3 : a' < 2 ^ a' := Nat.lt_two_pow_self
    linarith
  obtain ⟨𝒢', ε, ξ, e, hξ, he, -, heq⟩ := hG ℚ F 𝒢 a' X L (σ × Fin (finrank ℚ F)) (σ ⊕ Fin r) c ∅
    (matrixCard (finrank ℚ F) r R n id) x hs hALeL hX hOrderOfEqCard (fun k => (hc k).1)
    (fun i => totalDegreeEqDerivation hX hSizeEqPowBound (hNotMemEmpty id i)) het
  have hA : ∀ k, ε.j (c k) ∈ 𝒢'.z.A ∧ 𝒢'.z.val (ε.j (c k)) = p0 k := fun k => by
    obtain ⟨h1, h2⟩ := ε.val (c k) (hc k).1.1
    exact ⟨h1, by rw [h2, (hc k).2]; rfl⟩
  have key : ∀ {ν : Type} [Fintype ν] (f : ν → Fin r) (t : σ ⊕ ν), card ν ≤ 1 →
      ∃ P : MvPolynomial ((σ × Fin (finrank ℚ F)) ⊕ Option (Fin 0)) ℤ, BddDegA (arithmeticAux_35 a β) P ∧
        subst (ε.j ∘ c) P ≠ 0 ∧
        aeval (Sum.elim (ε.j ∘ c) fun o : Option (Fin 0) => o.elim (Sum.elim (ξ ∘ .inl) (ξ ∘ .inr ∘ f) t) Fin.elim0) P = 0 := by
    intro ν _ f t hν
    have hwA : ∀ i, Sum.elim (ξ ∘ .inl) (ξ ∘ .inr ∘ f) i ∈ 𝒢'.z.A := by
      rintro (s | u) <;> exact (hξ _).1.1
    have hwv : 𝒢'.z.val ∘ Sum.elim (ε.j ∘ c) (Sum.elim (ξ ∘ .inl) (ξ ∘ .inr ∘ f)) =
        Sum.elim p0 (Sum.elim (x ∘ .inl) (x ∘ .inr ∘ f)) := by
      funext i
      rcases i with k | s | u
      exacts [(hA k).2, (hξ _).2, (hξ _).2]
    have hEmptyGtFinrank : AevalPderivCond ∅ (fun i => subst (ε.j ∘ c) (matrixCard (finrank ℚ F) r R n f i))
        (Sum.elim (ξ ∘ .inl) (ξ ∘ .inr ∘ f)) := by
      refine algebraMapGt_7 _ _ R n f (ε.j ∘ c) _ (fun s => ?_) (fun s => ?_) (fun u => ?_) (fun u => ?_)
      · rw [aevalEq_536 (finrank ℚ F) (n s) s (ε.j ∘ c) (v := Sum.inl s) (v' := Sum.inl s)
          (Sum.elim (ξ ∘ Sum.inl) (ξ ∘ Sum.inr ∘ f)) ξ rfl]
        exact heq (.inl s) (Finset.notMem_empty _)
      · refine aevalNeZero_68 𝒢'.z _ ?_ _ ?_
        · rintro (k | i)
          exacts [(hA k).1, hwA i]
        · rw [hwv]
          exact aevalNeZero_37 (x ∘ Sum.inl) s (Sum.inl s) (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ f)) rfl
      · have h := heq (.inr (f u)) (Finset.notMem_empty _)
        have e : (Sum.elim (ε.j ∘ c) ξ ∘ Sum.inr) ∘ (fun o : Option σ => o.elim (Sum.inr (f u)) Sum.inl) =
            fun o : Option σ => o.elim (ξ (Sum.inr (f u))) (ξ ∘ Sum.inl) := by
          funext o; cases o <;> rfl
        rw [show matrixCard (finrank ℚ F) r R n id (Sum.inr (f u)) = rename Sum.inr
          (rename (fun o : Option σ => o.elim (Sum.inr (f u)) Sum.inl) (R (f u))) from rfl, aeval_rename,
          aeval_rename, e] at h
        exact h
      · refine aevalNeZero_68 𝒢'.z _ ?_ _ ?_
        · rintro (_ | s) <;> exact (hξ _).1.1
        · have e : 𝒢'.z.val ∘ (fun o : Option σ => o.elim (ξ (Sum.inr (f u))) (ξ ∘ Sum.inl)) =
              fun o : Option σ => o.elim (x (Sum.inr (f u))) (x ∘ Sum.inl) := by
            funext o; cases o <;> exact (hξ _).2
          show aeval (𝒢'.z.val ∘ fun o : Option σ => o.elim (ξ (Sum.inr (f u))) (ξ ∘ Sum.inl)) (pderiv none (R (f u))) ≠ 0
          rw [e]
          exact (hR0Aux (f u)).2
    obtain ⟨P, hPb, hP0, hPe⟩ := boundedDegreeNeAeval _ _ R n f (hE a) (ε.j ∘ c) _ (by omega) (hNotMemEmpty f)
      Nat.one_le_two_pow hEmptyGtFinrank t
    exact ⟨P, (hB _ Unit _ _ _ 0).1 (powBoundAux_1039 hF a β) hPb, hP0, hPe⟩
  refine ⟨𝒢', ε, ξ, ?_, ⟨?_, fun l => ⟨(hξ l).1, by rw [(hξ l).2]; exact hx0 l⟩⟩, funext fun l => (hξ l).2,
    fun l => ?_, ?_⟩
  · intro k
    obtain ⟨i | ⟨t, ht⟩, hk⟩ := e.surjective k
    · exact ⟨i, by rw [← he i]; exact hk⟩
    · exact absurd ht (Finset.notMem_empty t)
  · rw [Fintype.card_sum, Fintype.card_fin]
    have h1 := addBound_460 (m := card σ) (a := a) (β := β) (by omega) hr
    have h2 := Nat.zero_le (card σ * a)
    linarith
  · have h := heq (.inr l) (Finset.notMem_empty _)
    simp only [matrixCard, aeval_rename] at h
    rw [dualNum3, aeval_rename]
    exact h
  · rintro (s | j)
    · exact key (ν := Empty) Empty.elim (.inl s) (by simp)
    · exact key (ν := Unit) (fun _ => j) (.inr ()) (by simp)
end Arithmetic.V.SharpForm
end
end

/- P.M55096 -/
section
namespace Arithmetic.V.SharpForm
open Matrix hiding zpow_neg zpow_mul inv_zpow'
open NumberField
namespace OneCond_2
/-- 证明 padicNorm q t ≤ 1。 -/ theorem padicNormLeOne {q : ℕ} [Fact q.Prime] {t : ℚ} (h : 0 ≤ padicValRat q t) :
    padicNorm q t ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [padicNorm.eq_zpow_of_ne_zero ht]
  exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt.le) (by linarith)
/-- 证明 c ᵥ* A = 0。 -/ theorem valueEqZero_951 {R ι : Type} [NonUnitalNonAssocSemiring R] (c : Fin 0 → R) (A : Matrix (Fin 0) ι R) :
    c ᵥ* A = 0 := by
  ext; simp [vecMul, dotProduct]
section
variable {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} {n M : ℕ} {ι μ β : Type} [Fintype β] {ξ : ι → 𝒢.K}
  {f : μ → 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} {y : μ → ℚ} {U : Matrix β μ ℚ}
/-- 证明所列各项幂条件。 -/ theorem castEqW (h : 𝒢.AbsCast n M ξ f (Fin.elim0 : Fin 0 → _) u) (hy : ∀ l, 𝒢.z.val (f l) = y l)
    (hU : 𝒢.mvPIffEval u f = U.map Rat.cast) (w : AbsoluteValue F ℝ) (c : β → ℚ) :
    (∀ d : ℕ, (∀ j : ℕ, j ≠ 0 → 1 ≤ w j * j ^ d) → (∀ l, w (((c ᵥ* U) l / y l : ℚ) : F) ≤ 1) →
      ∀ l, w (((Rat.cast ∘ c) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l)) ≤ M ^ (d + 1)) ∧
    ∀ q : ℕ, q.Prime → n < q → IsNonarchimedean w → w q < 1 →
      ((∀ l, w (((c ᵥ* U) l / y l : ℚ) : F) ≤ 1) →
        ∀ l, w (((Rat.cast ∘ c) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l)) ≤ 1) ∧
      ∀ ρ : ℚ, w (q * ρ) ≤ 1 → (∀ l, ∃ e : ℤ, w (y l) = w q ^ e ∧ w ((((c ᵥ* U) l / y l : ℚ) : F) - ρ * e) ≤ 1) →
        ∀ l, w (q * (((Rat.cast ∘ c) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l))) ≤ 1 ∧ ∀ e : ℤ,
          w (𝒢.z.val (ξ l)) = w q ^ e → w (q * (((Rat.cast ∘ c) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l) - ρ * e)) < 1 := by
  have ha : ∀ l, ((Rat.cast ∘ c) ᵥ* 𝒢.mvPIffEval u f) l / 𝒢.z.val (f l) = (((c ᵥ* U) l / y l : ℚ) : F) := by
    intro l
    rw [hU, hy, Rat.cast_div]
    exact congrArg (· / ((y l : ℚ) : F)) (RingHom.map_vecMul (Rat.castHom F) U c l).symm
  have hb : ∀ (C' : Fin 0 → F) l, (C' ᵥ* 𝒢.mvPIffEval (Fin.elim0 : Fin 0 → _) ξ + (Rat.cast ∘ c) ᵥ* 𝒢.mvPIffEval u ξ) l /
      𝒢.z.val (ξ l) = ((Rat.cast ∘ c) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l) := by
    intro C' l; rw [valueEqZero_951, zero_add]
  have h' := h w c
  dsimp only at h'
  obtain ⟨h1, h2⟩ := h'
  refine ⟨fun d hd ha' l => ?_, fun q hq hnq hw hwq => ⟨fun ha' l => ?_, fun ρ hρ he l => ?_⟩⟩
  · obtain ⟨C', hC'⟩ := h1 d hd (fun l => (ha l).symm ▸ ha' l)
    simpa [hb] using hC' l
  · obtain ⟨C', hC'⟩ := (h2 q hq hnq hw hwq).1 (fun l => (ha l).symm ▸ ha' l)
    simpa [hb] using hC' l
  · obtain ⟨C', hC'⟩ := (h2 q hq hnq hw hwq).2 ρ hρ (fun l => by
      obtain ⟨e, he1, he2Impl⟩ := he l
      exact ⟨e, by rw [hy]; exact he1, by rw [ha]; exact he2Impl⟩)
    simpa [hb] using hC' l
end
/-- 证明 M ^ 2 ≤ 2 ^ (2 * Nat.log 2 M + 2)。 -/ theorem powLeLog_31 (M : ℕ) : M ^ 2 ≤ 2 ^ (2 * Nat.log 2 M + 2) := by
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) M
  calc M ^ 2 ≤ (2 ^ (Nat.log 2 M + 1)) ^ 2 := Nat.pow_le_pow_left this.le 2
    _ = 2 ^ (2 * Nat.log 2 M + 2) := by rw [← pow_mul]; ring_nf
/-- 估计 ((2 * Nat.log 2 M + 3 : ℕ) : ℝ) 的上界。 -/ theorem logBound_6 {M : ℕ} (hM : 2 ≤ M) : ((2 * Nat.log 2 M + 3 : ℕ) : ℝ) ≤ 8 * Real.log M := by
  have h2 : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) (by exact_mod_cast hM)
  have ht : (Nat.log 2 M : ℝ) * Real.log 2 ≤ Real.log M := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
  have hl := Real.log_two_gt_d9
  have h5 : (2 * (Nat.log 2 M : ℝ) + 3) * Real.log 2 ≤ 5 * Real.log M := by nlinarith
  push_cast
  by_contra hc
  have hc' := not_le.mp hc
  nlinarith
/-- 证明 Real.log (n.factorial : ℝ) ≤ n ^ 2。 -/ theorem logBd38 (n : ℕ) : Real.log (n.factorial : ℝ) ≤ n ^ 2 := by
  calc Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
    _ = n * Real.log n := Real.log_pow n n
    _ ≤ n * n := mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg n)) (Nat.cast_nonneg n)
    _ = n ^ 2 := by ring
/-- 证明 W ^ k * M ^ (m + 1) ≤ 1。 -/ theorem powLeOne_26 {W : ℝ} {M m k : ℕ} (hPolyGtMap : 0 ≤ W) (hW : W * 2 ^ m ≤ 1) (hm : 0 < m) (hM : 1 ≤ M)
    (hk : M ^ 2 ≤ 2 ^ k) : W ^ k * M ^ (m + 1) ≤ 1 := by
  have h1 : (M : ℝ) ^ (m + 1) ≤ ((2 : ℝ) ^ k) ^ m :=
    calc (M : ℝ) ^ (m + 1) ≤ (M : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by exact_mod_cast hM) (by omega)
      _ = ((M : ℝ) ^ 2) ^ m := by rw [pow_mul]
      _ ≤ ((2 : ℝ) ^ k) ^ m := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) m
  calc W ^ k * (M : ℝ) ^ (m + 1) ≤ W ^ k * ((2 : ℝ) ^ k) ^ m := mul_le_mul_of_nonneg_left h1 (pow_nonneg hPolyGtMap k)
    _ = (W * 2 ^ m) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k m]
    _ ≤ 1 := pow_le_one₀ (by positivity) hW
/-- 证明 1 ≤ padicNorm q j * j。 -/ theorem oneLePadicNorm (q : ℕ) [Fact q.Prime] {j : ℕ} (hj : j ≠ 0) : 1 ≤ padicNorm q j * j := by
  rw [padicNorm.eq_zpow_of_ne_zero (by exact_mod_cast hj), padicValRat.of_nat, zpow_neg, zpow_natCast]
  have hle : (q : ℚ) ^ multiplicity (q : ℕ) j ≤ j := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hj) (pow_multiplicity_dvd _ _)
  rw [le_inv_mul_iff₀ (by have := (Fact.out : q.Prime).pos; positivity), mul_one]
  exact hle
end OneCond_2
open OneCond_2 in
/-- 证明条件 OneCond_2。 -/ theorem oneCond_2 : OneCond_2 := by
  intro hP hL hB F _ _ 𝒢 ι μ β _ _ n M s Λ ξ f u y U C hM liftAux_39 hy hrows hball
  classical
  obtain ⟨hPowEqMapPow, minAnalyticAt, hqnAux, -⟩ := hP F
  have hy' : ∀ l, 𝒢.z.val (f l) = y l := fun l => (hy l).2
  have hB' := (hB μ y fun l => (hy l).1).2
  have hM1 : 1 ≤ M := by omega
  have hLogEq_129 : M ^ 2 ≤ 2 ^ (2 * Nat.log 2 M + 3 - 1) := powLeLog_31 M
  have hKBound_2 := logBound_6 hM
  have hk1Aux : 1 ≤ 2 * Nat.log 2 M + 3 := by omega
  generalize 2 * Nat.log 2 M + 3 = k at hLogEq_129 hKBound_2 hk1Aux ⊢
  refine ⟨n.factorial ^ k, by positivity, ?_, ?_, ?_⟩
  ·
    have hMeasureLeAdd : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM1)
    have hf := logBd38 n
    have rEqZero : 0 ≤ Real.log (n.factorial : ℝ) := Real.log_nonneg (by exact_mod_cast n.factorial_pos)
    have hd : 0 ≤ 4 * (n : ℝ) ^ 2 * (Module.finrank ℚ F) * Real.log M := by positivity
    push_cast
    rw [Real.log_pow]
    calc (k : ℝ) * Real.log n.factorial ≤ (8 * Real.log M) * n ^ 2 := mul_le_mul hKBound_2 hf rEqZero (by positivity)
      _ ≤ 4 * n ^ 2 * (Module.finrank ℚ F + 2) * Real.log M := by nlinarith
  ·
    intro w a l
    obtain ⟨r, hr1, hr2Aux⟩ := exists_rat_btwn (Real.exp_lt_exp.2 (by linarith : -Λ - 1 < -Λ))
    have hr0 : (0 : ℝ) < r := (Real.exp_pos _).trans hr1
    have hwr : ∀ t : ℚ, w (t : F) = |(t : ℝ)| := fun t => by
      rw [InfinitePlace.map_ratCast, ← Rat.norm_cast_real, Real.norm_eq_abs]
    obtain ⟨h1, -⟩ := castEqW liftAux_39 hy' hrows w.1 (r • C a)
    have key := h1 0 (fun j hj => by
        change 1 ≤ w (j : F) * (j : ℝ) ^ 0
        rw [InfinitePlace.map_natCast, pow_zero, mul_one]
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj) (fun l' => by
        change w _ ≤ 1
        have hb : |((((C * U) a l' / y l') : ℚ) : ℝ)| ≤ Real.exp Λ := hball none a l'
        rw [hwr, smul_vecMul, ← mul_apply_eq_vecMul, Pi.smul_apply, smul_eq_mul, mul_div_assoc, Rat.cast_mul,
          abs_mul, abs_of_pos hr0]
        calc (r : ℝ) * |((((C * U) a l' / y l') : ℚ) : ℝ)| ≤ Real.exp (-Λ) * Real.exp Λ :=
              mul_le_mul hr2Aux.le hb (abs_nonneg _) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp) l
    have e1 : ((Rat.cast ∘ (r • C a)) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l) =
        (r : F) * (((Rat.cast ∘ C a) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l)) := by
      have : (Rat.cast ∘ (r • C a) : β → F) = (r : F) • (Rat.cast ∘ C a) := by funext b; simp
      rw [this, smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    change w _ ≤ _ at key
    rw [e1, map_mul, hwr, abs_of_pos hr0, pow_one] at key
    change w (((Rat.cast ∘ C a) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l)) ≤ _
    have hE : 1 ≤ (r : ℝ) * Real.exp (Λ + 1) := by
      calc (1 : ℝ) = Real.exp (-Λ - 1) * Real.exp (Λ + 1) := by rw [← Real.exp_add]; simp
        _ ≤ r * Real.exp (Λ + 1) := mul_le_mul_of_nonneg_right hr1.le (Real.exp_pos _).le
    rw [show Λ + Real.log M + 1 = (Λ + 1) + Real.log M by ring, Real.exp_add,
      Real.exp_log (by exact_mod_cast (by omega : 0 < M))]
    have h0 := apply_nonneg w (((Rat.cast ∘ C a) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l))
    nlinarith [Real.exp_pos (Λ + 1)]
  ·
    intro w
    obtain ⟨hm, hw, -⟩ := hqnAux w
    generalize hPowEqMapPow w = Q at hw
    generalize minAnalyticAt w = m at hm hw
    have : Fact (Q : ℕ).Prime := ⟨Q.2⟩
    have hq2Aux : (2 : ℝ) ≤ (Q : ℕ) := by exact_mod_cast Q.2.two_le
    have hnatImpl : ∀ j : ℕ, w (j : F) = ((padicNorm Q j : ℚ) : ℝ) ^ m := fun j => by
      have := hw j; rwa [Rat.cast_natCast] at this
    have hwq : w ((Q : ℕ) : F) = (((Q : ℕ) : ℝ)⁻¹) ^ m := by
      rw [hnatImpl, padicNorm.padicNorm_p_of_prime]; push_cast; rfl
    have hByEq_464 : w ((Q : ℕ) : F) < 1 := by
      rw [hwq]; exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) (by omega)
    have hW : w ((Q : ℕ) : F) * 2 ^ m ≤ 1 := by
      rw [hwq, ← mul_pow]
      exact pow_le_one₀ (by positivity) (by rw [inv_mul_le_iff₀ (by positivity)]; linarith)
    have hle1 : ∀ t : ℚ, 0 ≤ padicValRat Q t → w (t : F) ≤ 1 := fun t ht => by
      rw [hw]; exact pow_le_one₀ (Rat.cast_nonneg.2 (padicNorm.nonneg _)) (by exact_mod_cast padicNormLeOne ht)
    have hNle : (Q : ℕ) ≤ n → w ((n.factorial ^ k : ℕ) : F) ≤ w ((Q : ℕ) : F) ^ k := by
      intro hNatDegreeEqLeAntisymm
      obtain ⟨t, ht⟩ := (Nat.Prime.dvd_factorial Q.2).2 hNatDegreeEqLeAntisymm
      rw [ht, mul_pow, Nat.cast_mul, map_mul, Nat.cast_pow, Nat.cast_pow, map_pow, map_pow]
      refine mul_le_of_le_one_right (pow_nonneg (apply_nonneg _ _) _) (pow_le_one₀ (apply_nonneg _ _) ?_)
      rw [hnatImpl]; exact pow_le_one₀ (Rat.cast_nonneg.2 (padicNorm.nonneg _)) (by exact_mod_cast padicNorm.of_nat t)
    have hIsNonarchimedeanEqFinitePlace_2 : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
    refine ⟨fun hN a l => ?_, fun hN p hp hwp => ?_⟩
    ·
      have hNatDegreeEqLeAntisymm : (Q : ℕ) ≤ n := by
        by_contra hc
        apply hN
        have h1 : padicNorm Q (n.factorial : ℚ) = 1 :=
          (padicNorm.nat_eq_one_iff _).2 fun hd => hc ((Nat.Prime.dvd_factorial Q.2).1 hd)
        rw [Nat.cast_pow, map_pow, hnatImpl, h1]; simp
      have hPadicNormEq_3 : ∀ l', padicNorm Q ((C * U) a l' / y l') ≤ (Q : ℕ) := fun l' => by
        have := ((hB' (some Q) (Real.exp Λ) ((C * U) a)).1 (hball (some Q) a) l').2
        change (((padicNorm Q ((C * U) a l' / y l') : ℚ)) : ℝ) ≤ ((Q : ℕ) : ℝ) at this
        exact_mod_cast this
      obtain ⟨h1, -⟩ := castEqW liftAux_39 hy' hrows w.1 (((Q : ℕ) : ℚ) • C a)
      have key := h1 m (fun j hj => by
          change 1 ≤ w (j : F) * (j : ℝ) ^ m
          rw [hnatImpl, ← mul_pow]
          exact one_le_pow₀ (by exact_mod_cast oneLePadicNorm Q hj)) (fun l' => by
          change w _ ≤ 1
          rw [hw]
          refine pow_le_one₀ (Rat.cast_nonneg.2 (padicNorm.nonneg _)) ?_
          rw [smul_vecMul, ← mul_apply_eq_vecMul, Pi.smul_apply, smul_eq_mul, mul_div_assoc, padicNorm.mul,
            padicNorm.padicNorm_p_of_prime]
          have := hPadicNormEq_3 l'
          have hAevalGtElim : (0 : ℚ) < (Q : ℕ) := by exact_mod_cast Q.2.pos
          exact_mod_cast (inv_mul_le_iff₀ hAevalGtElim).2 (by linarith)) l
      have e1 : ((Rat.cast ∘ (((Q : ℕ) : ℚ) • C a)) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l) =
          ((Q : ℕ) : F) * (((Rat.cast ∘ C a) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l)) := by
        have : (Rat.cast ∘ (((Q : ℕ) : ℚ) • C a) : β → F) = ((Q : ℕ) : F) • (Rat.cast ∘ C a) := by funext b; simp
        rw [this, smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
      change w _ ≤ _ at key
      rw [e1, map_mul] at key
      change w ((n.factorial ^ k : ℕ) * (((Rat.cast ∘ C a) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l))) ≤ 1
      have hB0 := apply_nonneg w (((Rat.cast ∘ C a) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l))
      have hk : k = (k - 1) + 1 := by omega
      calc w ((n.factorial ^ k : ℕ) * (((Rat.cast ∘ C a) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l)))
          ≤ w ((Q : ℕ) : F) ^ k * w (((Rat.cast ∘ C a) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l)) := by
            rw [map_mul]; exact mul_le_mul_of_nonneg_right (hNle hNatDegreeEqLeAntisymm) hB0
        _ = w ((Q : ℕ) : F) ^ (k - 1) *
            (w ((Q : ℕ) : F) * w (((Rat.cast ∘ C a) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l))) := by
            conv_lhs => rw [hk]
            ring
        _ ≤ w ((Q : ℕ) : F) ^ (k - 1) * M ^ (m + 1) :=
            mul_le_mul_of_nonneg_left key (pow_nonneg (apply_nonneg _ _) _)
        _ ≤ 1 := powLeOne_26 (apply_nonneg _ _) hW hm hM1 hLogEq_129
    ·
      have hpQ : p = (Q : ℕ) := by
        by_contra hNeA
        have := Fact.mk hp
        have h1 : padicNorm Q p = 1 := padicNorm.padicNorm_of_prime_of_ne (fun h => hNeA h.symm)
        rw [hnatImpl, h1] at hwp
        simp at hwp
      subst hpQ
      have hNLeQ : n < (Q : ℕ) := by
        by_contra hc
        have h1 := hNle (not_lt.mp hc)
        rw [hN] at h1
        exact absurd h1 (not_le.mpr (pow_lt_one₀ (apply_nonneg _ _) hByEq_464 (by omega)))
      cases s with
      | zero => exact ⟨1, none, by simp, fun a => a.elim0⟩
      | succ s =>
        obtain ⟨C', a₀, hdetAux, smSpan52, hint⟩ :=
          hL μ s Q y (C * U) 1 Q.2 (fun a => by rw [Matrix.one_mul]; exact hball (some Q) a)
        rw [Matrix.det_one] at hdetAux
        have hcU : ∀ a, (C' * C) a ᵥ* U = (C' * (C * U)) a := fun a => by
          rw [← mul_apply_eq_vecMul, Matrix.mul_assoc]
        have mulLeAdd : ∀ a, ((Rat.cast ∘ C' a) ᵥ* (Matrix.of fun j l => ((Rat.cast ∘ C j) ᵥ* 𝒢.mvPIffEval u ξ) l) : ι → F) =
            (Rat.cast ∘ (C' * C) a) ᵥ* 𝒢.mvPIffEval u ξ := by
          intro a; ext l
          simp only [vecMul, dotProduct, Matrix.of_apply, Function.comp_apply, Matrix.mul_apply, Rat.cast_sum,
            Rat.cast_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        have main : ∀ a l, (some a ≠ some a₀ → w (((Rat.cast ∘ (C' * C) a) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l)) ≤ 1) ∧
            w ((Q : ℕ) * (((Rat.cast ∘ (C' * C) a) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l))) ≤ 1 ∧
            (w (𝒢.z.val (ξ l)) = 1 →
              w ((Q : ℕ) * (((Rat.cast ∘ (C' * C) a) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l))) < 1) := by
          intro a l
          obtain ⟨h2aImpl, h2b⟩ := (castEqW liftAux_39 hy' hrows w.1 ((C' * C) a)).2 Q Q.2 hNLeQ hIsNonarchimedeanEqFinitePlace_2 hByEq_464
          by_cases ha : a = a₀
          · subst ha
            obtain ⟨ρ, hρ, hPowEqPowLePowOfLeOne⟩ := smSpan52
            have h3 := h2b ρ (by
                change w _ ≤ 1
                rw [show ((Q : ℕ) : F) * (ρ : F) = ((((Q : ℕ) : ℚ) * ρ : ℚ) : F) by push_cast; ring]
                exact hle1 _ hρ) (fun l' => ⟨padicValRat Q (y l'), by
                  change w _ = w _ ^ _
                  rw [hw, hwq, padicNorm.eq_zpow_of_ne_zero (hy l').1]
                  push_cast
                  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, inv_zpow']
                  congr 1; ring, by
                  change w _ ≤ 1
                  rw [hcU, show (((((C' * (C * U)) a l' / y l') : ℚ)) : F) - (ρ : F) * ((padicValRat Q (y l') : ℤ) : F) =
                    ((((C' * (C * U)) a l' / y l') - ρ * (padicValRat Q (y l') : ℚ) : ℚ) : F) by push_cast; ring]
                  exact hle1 _ (hPowEqPowLePowOfLeOne l')⟩) l
            refine ⟨fun h => absurd rfl h, h3.1, fun h1 => ?_⟩
            have h4 := h3.2 0 (by rw [zpow_zero]; exact h1)
            rw [Int.cast_zero, mul_zero, sub_zero] at h4
            exact h4
          · have hb1 := h2aImpl (fun l' => by rw [hcU]; exact hle1 _ (hint a ha l')) l
            have hb2 : w ((Q : ℕ) * (((Rat.cast ∘ (C' * C) a) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l))) < 1 := by
              rw [map_mul]
              calc _ ≤ w ((Q : ℕ) : F) * 1 := mul_le_mul_of_nonneg_left hb1 (apply_nonneg _ _)
                _ < 1 := by rw [mul_one]; exact hByEq_464
            exact ⟨fun _ => hb1, hb2.le, fun _ => hb2⟩
        refine ⟨C'.map (Rat.cast : ℚ → F), some a₀, ?_, fun a l => ?_⟩
        · rw [show C'.map (Rat.cast : ℚ → F) = (Rat.castHom F).mapMatrix C' from rfl, ← RingHom.map_det, hdetAux,
            map_one, map_one]
        · change (some a ≠ some a₀ →
              w (((Rat.cast ∘ C' a) ᵥ* (Matrix.of fun j l => ((Rat.cast ∘ C j) ᵥ* 𝒢.mvPIffEval u ξ) l) : ι → F) l / 𝒢.z.val (ξ l)) ≤ 1) ∧
            w ((Q : ℕ) * (((Rat.cast ∘ C' a) ᵥ* (Matrix.of fun j l => ((Rat.cast ∘ C j) ᵥ* 𝒢.mvPIffEval u ξ) l) : ι → F) l / 𝒢.z.val (ξ l))) ≤ 1 ∧
            (w (𝒢.z.val (ξ l)) = 1 →
              w ((Q : ℕ) * (((Rat.cast ∘ C' a) ᵥ* (Matrix.of fun j l => ((Rat.cast ∘ C j) ᵥ* 𝒢.mvPIffEval u ξ) l) : ι → F) l / 𝒢.z.val (ξ l))) < 1)
          rw [mulLeAdd a]
          exact main a l
end Arithmetic.V.SharpForm
end

/- P.M20316 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Module Height Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm AbcStatement
open Fintype (card)
namespace LangCond_10
/-- 归纳得含多项式取值的等式。 -/ theorem optionEquivLeftEqAeval_4 {σ F : Type} [CommRing F] (w : σ → F) (t : F) (Q : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ Q).eval₂ (aeval w).toRingHom t = aeval (fun o => o.elim t w) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | k <;> simp
/-- 给出 optionEquivLeft ℤ σ (pderiv none Q) 的等价表达式。 -/ theorem optionEquivLeftEqPoly_2 {σ : Type} (Q : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none Q) = Polynomial.derivative (optionEquivLeft ℤ σ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C n => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    rcases o with _ | s
    · simp [Derivation.leibniz, hp, optionEquivLeft_X_none, Polynomial.derivative_mul] <;> ring
    · simp [Derivation.leibniz, hp, optionEquivLeft_X_some, Polynomial.derivative_mul, pderiv_X] <;> ring
/-- 化简左端为 0。 -/ theorem mvPolyEqPoly_8 {σ F : Type} [CommRing F] {w : σ → F} {t : F} {Q : MvPolynomial (Option σ) ℤ}
    (h : ∀ k, aeval w ((optionEquivLeft ℤ σ Q).coeff k) = 0) : aeval (fun o => o.elim t w) (pderiv none Q) = 0 := by
  rw [← optionEquivLeftEqAeval_4, optionEquivLeftEqPoly_2, ← Polynomial.eval_map, ← Polynomial.derivative_map]
  have h0 : (optionEquivLeft ℤ σ Q).map (aeval w).toRingHom = 0 := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    exact h k
  rw [h0, Polynomial.derivative_zero, Polynomial.eval_zero]
/-- 证明单射性。 -/ theorem injectiveElim_3 {σ ν : Type} (l : ν) :
    Function.Injective (fun o : Option σ => o.elim (Sum.inr l) Sum.inl : Option σ → σ ⊕ ν) := by
  intro o o' h
  rcases o with _ | s <;> rcases o' with _ | s' <;> simp_all
/-- 证明 pderiv (Sum.inr j) (dualNum3 R i) = 0。 -/ theorem pderivEqZero_15 {σ ν : Type} (R : ν → MvPolynomial (Option σ) ℤ) {i j : ν} (h : i ≠ j) :
    pderiv (Sum.inr j) (dualNum3 R i) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars ?_
  intro hj
  unfold dualNum3 at hj
  obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ (R i) hj)
  rcases o with _ | s
  · simp at ho; exact h ho
  · simp at ho
/-- 给出 x 的计算公式。 -/ theorem elimEq_115 {σ F : Type} {r : ℕ} (x : σ ⊕ Fin r → F) (l : Fin r) :
    x ∘ (fun o : Option σ => o.elim (Sum.inr l) Sum.inl) = fun o => o.elim (x (.inr l)) (x ∘ Sum.inl) := by
  funext o
  rcases o with _ | s <;> rfl
section Point
variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {r : ℕ} {R : Fin r → MvPolynomial (Option σ) ℤ}
  {x : σ ⊕ Fin r → F} {V : σ → σ ⊕ Fin r → F}
/-- 化简左端为 0。 -/ theorem optionEquivLeftEqZero_2 (htan : Tangent (dualNum3 R) x V) (l : Fin r) :
    (optionEquivLeft ℤ σ (R l)).eval₂ (aeval (x ∘ Sum.inl)).toRingHom (x (.inr l)) = 0 := by
  rw [optionEquivLeftEqAeval_4, ← elimEq_115, ← aeval_rename]
  exact htan.1 l
/-- 选取满足所列不等条件的 k。 -/ theorem aevalNeZero_5 (htan : Tangent (dualNum3 R) x V) (l : Fin r) :
    ∃ k, aeval (x ∘ Sum.inl) ((optionEquivLeft ℤ σ (R l)).coeff k) ≠ 0 := by
  by_contra hallAux
  push Not at hallAux
  apply htan.2.1
  refine Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_
  rw [Matrix.of_apply]
  by_cases hj : l = j
  · subst hj
    rw [show pderiv (Sum.inr l) (dualNum3 R l) =
        rename (fun o : Option σ => o.elim (Sum.inr l) Sum.inl) (pderiv none (R l)) from
        pderiv_rename (injectiveElim_3 l) none (R l), aeval_rename, elimEq_115]
    exact mvPolyEqPoly_8 hallAux
  · rw [pderivEqZero_15 R hj, map_zero]
end Point
/-- 证明 (dualNum3 R l) 满足规模界 g'。 -/ theorem boundedDegree_109 (hAlgMap8 : MvPolyBddDegreeCond) {σ : Type} {r g g' : ℕ} {R : Fin r → MvPolynomial (Option σ) ℤ}
    (hg : g ≤ g') (h : ∀ l, BddDegA g (R l)) (l : Fin r) : BddDegA g' (dualNum3 R l) := by
  obtain ⟨hmono, -⟩ := hAlgMap8 (Option σ) (σ ⊕ Fin r) g g' (R l) 0
  obtain ⟨-, -, -, -, -, -, -, -, -, hEval4, -⟩ := hAlgMap8 (Option σ) (σ ⊕ Fin r) g' g' (R l) 0
  exact hEval4 (hmono hg (h l)) _
/-- 证明外层次数与各系数的规模界。 -/ theorem optionEquivLeftAux_4 (hAlgMap8 : MvPolyBddDegreeCond) {σ : Type} {g : ℕ} {P : MvPolynomial (Option σ) ℤ} (h : BddDegA g P) :
    NatDegreeBddDegreeCond g (optionEquivLeft ℤ σ P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, exp148, -⟩ := hAlgMap8 σ σ g g 0 0
  exact exp148 P h
/-- 估计 N * K1 * (1 + r * K2) * d 的上界。 -/ theorem logBd5 {a β E N K1 K2 d r : ℕ} (hE : 1 ≤ E) (hEImpl : E ^ 2 + 2 * E + 3 ≤ 11 ^ 161)
    (hN : N ≤ 2 ^ ((a + β + 2) * a)) (hK1 : K1 ≤ 2 ^ (((a + β + 2) * E + 1) * E))
    (hK2 : 1 + r * K2 ≤ 2 ^ (β + (a + β + 2) * E + 1)) (hd : d ≤ 2 ^ a) :
    N * K1 * (1 + r * K2) * d ≤ arithmeticAux_35 a β := by
  have h1 : (a + β + 2) * a + ((a + β + 2) * E + 1) * E + (β + (a + β + 2) * E + 1) + a ≤
      (β + 1) * ((a + 2) * (a + E ^ 2 + E) + E + 1 + a) := by
    calc _ ≤ (a + β + 2) * a + ((a + β + 2) * E + 1) * E + (β + (a + β + 2) * E + 1) + a +
          ((a * β + β) * (a + E ^ 2 + E) + β * (E + a)) := Nat.le_add_right _ _
      _ = _ := by ring
  have h2aImpl : a + E ^ 2 + E ≤ (a + 11) * (E ^ 2 + E + 1) := by
    calc _ ≤ (a + E ^ 2 + E) + (a * E ^ 2 + a * E + 10 * E ^ 2 + 10 * E + 11) := Nat.le_add_right _ _
      _ = _ := by ring
  have h2b : E + 1 + a ≤ (a + 11) ^ 2 * (E + 2) := by
    calc _ ≤ (E + 1 + a) + (a ^ 2 * E + 2 * a ^ 2 + 22 * a * E + 43 * a + 120 * E + 241) := Nat.le_add_right _ _
      _ = _ := by ring
  have h2 : (a + 2) * (a + E ^ 2 + E) + E + 1 + a ≤ (a + 11) ^ 2 * (E ^ 2 + 2 * E + 3) := by
    have h2Aux_4 : (a + 2) * (a + E ^ 2 + E) ≤ (a + 11) * ((a + 11) * (E ^ 2 + E + 1)) :=
      Nat.mul_le_mul (by omega) h2aImpl
    calc _ ≤ (a + 11) * ((a + 11) * (E ^ 2 + E + 1)) + (a + 11) ^ 2 * (E + 2) := by
          linarith [h2Aux_4, h2b]
      _ = _ := by ring
  have h3 : (a + 11) ^ 2 * (E ^ 2 + 2 * E + 3) ≤ (a + 11) ^ 163 := by
    calc (a + 11) ^ 2 * (E ^ 2 + 2 * E + 3) ≤ (a + 11) ^ 2 * 11 ^ 161 := Nat.mul_le_mul_left _ hEImpl
      _ ≤ (a + 11) ^ 2 * (a + 11) ^ 161 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (a + 11) ^ 163 := by rw [← pow_add]
  have hexpAux : (a + β + 2) * a + ((a + β + 2) * E + 1) * E + (β + (a + β + 2) * E + 1) + a ≤
      (a + 11) ^ 163 * (β + 1) :=
    h1.trans ((Nat.mul_le_mul_left _ (h2.trans h3)).trans (mul_comm _ _).le)
  unfold arithmeticAux_35
  calc N * K1 * (1 + r * K2) * d ≤ 2 ^ ((a + β + 2) * a) * 2 ^ (((a + β + 2) * E + 1) * E) *
        2 ^ (β + (a + β + 2) * E + 1) * 2 ^ a := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hN hK1) hK2) hd
    _ = 2 ^ ((a + β + 2) * a + ((a + β + 2) * E + 1) * E + (β + (a + β + 2) * E + 1) + a) := by
        rw [← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ ((a + 11) ^ 163 * (β + 1)) := Nat.pow_le_pow_right two_pos hexpAux
end LangCond_10
open LangCond_10 in
/-- 证明条件 LangCond_10。 -/ theorem subringLogMax : LangCond_10 := by
  intro hSubmodLeM hAlgMap8 flatAlgebraMap hQ hSubmodCompletionWitt hR F σ _ _ _ _ a β r R x V hP subringAux_25 logMax_2 _ _
  obtain ⟨hda, hr, hRb, -, htan⟩ := hP
  have hstepA : MatIsSymmCases 0 (arithmeticAux 0) (arithmeticAux 0)^[9] := ⟨(hSubmodLeM 0).1, fun _ => le_rfl⟩
  have hCastNonnegEq_15 : ∀ b, (arithmeticAux 0)^[9] b ≤ (b + 2) ^ (11 ^ 18) := fun b => by
    have := (hSubmodLeM 0).2.1 9 b
    rwa [zero_add, zero_add, show 2 * 9 = 18 from rfl] at this
  have diteEqLeftOfEqTrue := hQ _ _ _ hstepA
  have hLogLePow_16 := hSubmodCompletionWitt _ _ _ hstepA
  have nhdsAux := hR _ _ _ hstepA
  obtain ⟨E, hE1, hEImpl, hBaseMembership⟩ : ∃ E, 1 ≤ E ∧ E ^ 2 + 2 * E + 3 ≤ 11 ^ 161 ∧ ∀ b, (arithmeticAux 0)^[9] b ≤ (b + 2) ^ E :=
    ⟨11 ^ 18, Nat.one_le_pow _ _ (by norm_num), by norm_num, hCastNonnegEq_15⟩
  generalize (arithmeticAux 0)^[9] = G at diteEqLeftOfEqTrue hLogLePow_16 nhdsAux hBaseMembership
  obtain ⟨d, hd⟩ : ∃ d, finrank ℚ F = d := ⟨_, rfl⟩
  have hd1Aux : 1 ≤ d := hd ▸ Module.finrank_pos
  rw [hd] at hda
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1Aux
  have hDPos : (0 : ℝ) < d := by linarith
  have hFderivDistinct : (d : ℝ) ≠ 0 := hDPos.ne'
  have hRkE : ∀ y : F, ht y = logHeight₁ y / d := fun y => by rw [← hd]; unfold ht; rfl
  obtain ⟨S, hS⟩ : ∃ S, ∑ s, logHeight₁ (x (Sum.inl s)) = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  obtain ⟨T, hT⟩ : ∃ T, ∑ l, logHeight₁ (x l) = T := ⟨_, rfl⟩
  have e : ∀ (K U : ℝ), K * (1 + U / d) * d = K * (d + U) := fun K U => by
    rw [mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hFderivDistinct]
  have oneLeExpExp : ∀ j, logHeight₁ (x (.inr j)) ≤ (G (2 ^ β) : ℝ) * d * (1 + S) := by
    intro j
    have h := nhdsAux (2 ^ β) F σ (x ∘ Sum.inl) (x (.inr j)) (optionEquivLeft ℤ σ (R j))
      (optionEquivLeftAux_4 hAlgMap8 (hRb j)) (aevalNeZero_5 htan j) (optionEquivLeftEqZero_2 htan j)
    simp only [hRkE, Function.comp_apply] at h
    rw [← Finset.sum_div, hS, div_le_iff₀ hDPos, e] at h
    have hG0Aux : (0 : ℝ) ≤ G (2 ^ β) := Nat.cast_nonneg _
    nlinarith [mul_nonneg (mul_nonneg hG0Aux hS0) (sub_nonneg.2 hdR)]
  have hTleImpl : T ≤ S + r * ((G (2 ^ β) : ℝ) * d * (1 + S)) := by
    have h2 : ∑ j : Fin r, logHeight₁ (x (.inr j)) ≤ r * ((G (2 ^ β) : ℝ) * d * (1 + S)) := by
      calc _ ≤ ∑ _j : Fin r, ((G (2 ^ β) : ℝ) * d * (1 + S)) := Finset.sum_le_sum fun j _ => oneLeExpExp j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hT, Fintype.sum_sum_type, hS]
    linarith
  have hg : card σ + r ≤ a + 2 ^ β := by omega
  have hDualNumberEq_2 := hLogLePow_16 (a + 2 ^ β) σ (Fin r) F (dualNum3 R) x V
    (by rw [Fintype.card_sum, Fintype.card_fin]; exact hg) (boundedDegree_109 hAlgMap8 (Nat.le_add_left _ _) hRb) htan
  have hjacImpl : ∀ I : σ → σ ⊕ Fin r, logHeight₁ (matrixDet_3 x V I) ≤
      (G (G (a + 2 ^ β)) : ℝ) * (d * (1 + r * G (2 ^ β)) * (1 + S)) := by
    intro I
    have h := diteEqLeftOfEqTrue (G (a + 2 ^ β)) F (σ ⊕ Fin r) x (matrixDet_3 x V I) (hDualNumberEq_2.2.2 I)
    simp only [hRkE] at h
    rw [← Finset.sum_div, hT, div_le_iff₀ hDPos, e] at h
    have hK : (0 : ℝ) ≤ G (G (a + 2 ^ β)) := Nat.cast_nonneg _
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
    have hG0Aux : (0 : ℝ) ≤ G (2 ^ β) := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hdR hS0, mul_nonneg (mul_nonneg hr0 hG0Aux) (mul_nonneg hDPos.le (by linarith : (0:ℝ) ≤ 1 + S))]
  have hsum : infinitePlaceMult (matrixDet_3 x V) (fun I s => x (I s)) subringAux_25 logMax_2 ≤
      (((card σ + r) ^ card σ : ℕ) : ℝ) * ((G (G (a + 2 ^ β)) : ℝ) * (d * (1 + r * G (2 ^ β)) * (1 + S))) := by
    calc _ ≤ ∑ I : σ → σ ⊕ Fin r, logHeight₁ (matrixDet_3 x V I) := flatAlgebraMap F (σ → σ ⊕ Fin r) σ _ _ subringAux_25 logMax_2
      _ ≤ ∑ _I : σ → σ ⊕ Fin r, (G (G (a + 2 ^ β)) : ℝ) * (d * (1 + r * G (2 ^ β)) * (1 + S)) :=
          Finset.sum_le_sum fun I _ => hjacImpl I
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]
  have hpa : a < 2 ^ a := Nat.lt_two_pow_self
  have hq : 1 ≤ 2 ^ β := Nat.one_le_two_pow
  have hm : 2 ^ (a + β + 2) = 2 ^ a * 2 ^ β * 4 := by rw [pow_add, pow_add]; norm_num
  have hg2 : a + 2 ^ β + 2 ≤ 2 ^ (a + β + 2) := by rw [hm]; nlinarith
  have hAlgebraMapBound_7 : 1 ≤ (a + β + 2) * E := by nlinarith
  have hFAux : G (a + 2 ^ β) ≤ 2 ^ ((a + β + 2) * E) :=
    (hBaseMembership _).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left hg2 E)
  have hEquivEqBy : 2 ≤ 2 ^ ((a + β + 2) * E) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hAlgebraMapBound_7
  have hK1 : G (G (a + 2 ^ β)) ≤ 2 ^ (((a + β + 2) * E + 1) * E) := by
    refine (hBaseMembership _).trans ?_
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ E
    rw [pow_succ]
    omega
  have hK2 : 1 + r * G (2 ^ β) ≤ 2 ^ (β + (a + β + 2) * E + 1) := by
    have h1 : G (2 ^ β) ≤ 2 ^ ((a + β + 2) * E) :=
      (hBaseMembership _).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left (by omega) E)
    have h2 : r * G (2 ^ β) ≤ 2 ^ β * 2 ^ ((a + β + 2) * E) := Nat.mul_le_mul hr h1
    have h3 : 1 ≤ 2 ^ β * 2 ^ ((a + β + 2) * E) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [pow_succ, pow_add]
    generalize r * G (2 ^ β) = u at h2 ⊢
    generalize 2 ^ β * 2 ^ ((a + β + 2) * E) = v at h2 h3 ⊢
    omega
  have hN : (card σ + r) ^ card σ ≤ 2 ^ ((a + β + 2) * a) := by
    rw [pow_mul]
    calc (card σ + r) ^ card σ ≤ (2 ^ (a + β + 2)) ^ card σ := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 ^ (a + β + 2)) ^ a := Nat.pow_le_pow_right (by positivity) (by omega)
  have hdle : d ≤ 2 ^ a := by omega
  have hC := logBd5 hE1 hEImpl hN hK1 hK2 hdle
  have subfieldInvFun : (((card σ + r) ^ card σ * G (G (a + 2 ^ β)) * (1 + r * G (2 ^ β)) * d : ℕ) : ℝ) ≤
      (arithmeticAux_35 a β : ℝ) := by exact_mod_cast hC
  have diffExp : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by
    have h1 : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := Int.cast_le.mpr h1
    simpa using h2)
  rw [hS]
  calc infinitePlaceMult (matrixDet_3 x V) (fun I s => x (I s)) subringAux_25 logMax_2 ≤ _ := hsum
    _ = (((card σ + r) ^ card σ * G (G (a + 2 ^ β)) * (1 + r * G (2 ^ β)) * d : ℕ) : ℝ) * (1 + S) := by
        push_cast; ring
    _ ≤ (arithmeticAux_35 a β : ℝ) * (1 + S) := mul_le_mul_of_nonneg_right subfieldInvFun (by linarith)
    _ ≤ Real.log |(discr F : ℝ)| + (arithmeticAux_35 a β : ℝ) * (1 + S) := by linarith
end Arithmetic.V.SharpForm
end
end

end

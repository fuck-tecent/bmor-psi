import Conjectures.Goldbach.AlreadSumProduct.SharpInequalityAssembly2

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

/-! 按导子个数下降，估计导数矩阵的行空间。 -/

/- P.M28011 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc
open Fintype (card)
/-- 证明 b 非负。 -/ private lemma bNonneg {ν : Type} [Fintype ν] {W : Submodule ℚ (ν → ℚ)} {b : ℝ}
    (hW : MatrixLinearIndependentCond_6 W b) : 0 ≤ b := by
  obtain ⟨m, B, -, -, hB⟩ := hW
  exact le_trans (by unfold logHeightSubmatrix; exact logHeight_nonneg _) hB
/-- 证明条件 MatrixLinearIndependentCond_6 W b'。 -/ private lemma arithmeticAux_361 {ν : Type} [Fintype ν] {W : Submodule ℚ (ν → ℚ)} {b b' : ℝ}
    (hW : MatrixLinearIndependentCond_6 W b) (hb : b ≤ b') : MatrixLinearIndependentCond_6 W b' := by
  obtain ⟨m, B, h1, h2, h3⟩ := hW
  exact ⟨m, B, h1, h2, h3.trans hb⟩
/-- 证明条件 MatrixLinearIndependentCond_6。 -/ private lemma submodAux_670 {ν : Type} [Fintype ν] {b : ℝ} (hb : 0 ≤ b) :
    MatrixLinearIndependentCond_6 (⊥ : Submodule ℚ (ν → ℚ)) b := by
  refine ⟨0, 0, linearIndependent_empty_type, ?_, ?_⟩
  · simp [Set.range_eq_empty]
  · unfold logHeightSubmatrix
    rw [logHeight_eq_zero_of_subsingleton]
    exact hb
/-- 证明 𝒢.submodAux_206 v Ψ 0 = ⊥。 -/ private lemma botEq_54 (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) :
    𝒢.submodAux_206 v Ψ 0 = ⊥ := by
  unfold Germ.submodAux_206
  simp
/-- 估计 𝒢.submodAux_206 v Ψ i 的上界。 -/ private lemma unfoldGermLe (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K)
    {i j : ℕ} (hij : i ≤ j) : 𝒢.submodAux_206 v Ψ i ≤ 𝒢.submodAux_206 v Ψ j := by
  unfold Germ.submodAux_206
  apply Submodule.span_mono
  rintro x ⟨ℓ, hℓ, rfl⟩
  exact ⟨ℓ, lt_of_lt_of_le hℓ hij, rfl⟩
/-- 证明左端属于 𝒢.submodAux_206 v Ψ 1。 -/ private lemma submodSubsetSpanMem_13 (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (Ψ : ν → 𝒢.K) : 𝒢.z.val ∘ Ψ ∈ 𝒢.submodAux_206 v Ψ 1 :=
  Submodule.subset_span ⟨[], by simp, rfl⟩
/-- 证明条件 𝒢.MatrixCardCond_3 F v Ψ j。 -/ private lemma arithmeticAux_359 (𝒢 : Germ ℚ) {ι ι' κ ν : Type} [Fintype ν] (g : ι → 𝒢.K)
    (F : ι' → 𝒢.K) (e : ι → ι') (he : ∀ k, F (e k) = g k) (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (Ψ : ν → 𝒢.K) (j : ℕ) (hg : 𝒢.MatrixCardCond_3 g v Ψ j) : 𝒢.MatrixCardCond_3 F v Ψ j := by
  intro w
  obtain ⟨m, b, Q, h1, h2, h3, h4, h5⟩ := hg w
  refine ⟨m, b, Q, h1, h2, h3, fun i l => ?_, h5⟩
  obtain ⟨k, c, hk, hw⟩ := h4 i l
  exact ⟨e k, c, by rw [he]; exact hk, by rw [he]; exact hw⟩
/-- 选取 j 使 1 ≤ j。 -/ private lemma powNonneg_2 {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (O : ℕ → Submodule ℚ V) (hmono : ∀ i j, i ≤ j → O i ≤ O j) (h1 : O 1 ≠ ⊥) :
    ∃ j, 1 ≤ j ∧ j ≤ Module.finrank ℚ V ∧ O j = O (j + 1) := by
  by_contra hno
  push Not at hno
  have key : ∀ t, t ≤ Module.finrank ℚ V → t + 1 ≤ Module.finrank ℚ (O (t + 1)) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact Nat.pos_of_ne_zero fun h => h1 (Submodule.finrank_eq_zero.mp h)
    | succ t ih =>
      intro ht
      have hlt : O (t + 1) < O (t + 1 + 1) :=
        lt_of_le_of_ne (hmono _ _ (by omega)) (hno (t + 1) (by omega) ht)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := ih (by omega)
      omega
  have := key _ le_rfl
  have := Submodule.finrank_le (O (Module.finrank ℚ V + 1))
  omega
/-- 归纳得 4 * A + 8 ≤ 2 ^ (A + 1)。 -/ private lemma addLePow_116 (A : ℕ) (hA : 4 ≤ A) : 4 * A + 8 ≤ 2 ^ (A + 1) := by
  induction A, hA using Nat.le_induction with
  | base => norm_num
  | succ A hA ih =>
    rw [pow_succ]
    linarith
/-- 证明 100 * (A : ℝ) ^ 4 < J。 -/ private lemma powLtJ (A L' X : ℕ) (J : ℝ) (hA : 4 ≤ A) (hCoeffMemL : A ≤ L') (hX : 2 ≤ X)
    (hJA : ((2 ^ size L' : ℕ) : ℝ) * Real.log X ≤ J) : 100 * (A : ℝ) ^ 4 < J := by
  have h1 : A < 2 ^ A := Nat.lt_two_pow_self
  have h2 : 4 * A + 8 ≤ 2 ^ (A + 1) := addLePow_116 A hA
  have h3 : 2 ^ (A + 1) ≤ 2 ^ 2 ^ A := Nat.pow_le_pow_right (by norm_num) h1
  have h4 : 2 ^ 2 ^ A ≤ size L' := by
    unfold size
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hCoeffMemL)
  have h5 : 200 * A ^ 4 ≤ 2 ^ size L' := by
    calc 200 * A ^ 4 ≤ 2 ^ 8 * (2 ^ A) ^ 4 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h1.le 4)
      _ = 2 ^ (4 * A + 8) := by ring
      _ ≤ 2 ^ size L' := Nat.pow_le_pow_right (by norm_num) (le_trans h2 (h3.trans h4))
  have hLog3 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hLogEqLogLeLog : Real.log 2 ≤ Real.log X :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have h6Aux : 200 * (A : ℝ) ^ 4 ≤ ((2 ^ size L' : ℕ) : ℝ) := by exact_mod_cast h5
  have hToRealEqENNReal : (0 : ℝ) < A := by
    have : (4 : ℝ) ≤ A := by exact_mod_cast hA
    linarith
  have h7 : 200 * (A : ℝ) ^ 4 * Real.log X ≤ J :=
    le_trans (mul_le_mul_of_nonneg_right h6Aux (by linarith)) hJA
  have h8Aux : 100 * (A : ℝ) ^ 4 < 200 * A ^ 4 * Real.log X := by nlinarith [pow_pos hToRealEqENNReal 4]
  linarith
/-- 证明 0 ≤ Real.log n + r * Real.log 12 等条件。 -/ private lemma logNonneg_22 (A n h k r : ℕ) (J : ℝ) (hA : 16 ≤ A) (hn : 2 ≤ n) (hnA : n ≤ A) (hh : h ≤ A)
    (hk0Aux : 0 < k) (hk : k ≤ A) (hr : r ≤ A) (hJA : 100 * (A : ℝ) ^ 4 < J) :
    0 ≤ Real.log n + r * Real.log 12 ∧
      (k : ℝ) * ((2 * h * k + 1) * (Real.log n + r * Real.log 12) + 2 * n) < J ∧
      3 * (n : ℝ) ^ 2 ≤ J ∧ Real.log n + r * Real.log 12 < J / k := by
  have supportCoeff_37 : (16 : ℝ) ≤ A := by exact_mod_cast hA
  have hnR : (n : ℝ) ≤ A := by exact_mod_cast hnA
  have hReady_3 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hHMemR : (h : ℝ) ≤ A := by exact_mod_cast hh
  have hValueEqZero_15 : (k : ℝ) ≤ A := by exact_mod_cast hk
  have hrR : (r : ℝ) ≤ A := by exact_mod_cast hr
  have hkAux : (0 : ℝ) < k := by exact_mod_cast hk0Aux
  have hA0Aux : (0 : ℝ) ≤ A := by linarith
  have hLogLeAdd_2 : Real.log n ≤ n := Real.log_le_self (Nat.cast_nonneg _)
  have hLogEqLogNonneg_41 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hLogEqLogLeSelf : Real.log 12 ≤ 12 := Real.log_le_self (by norm_num)
  have hLogEqLogNonneg_118 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  generalize hS : Real.log n + r * Real.log 12 = S
  have hS0 : 0 ≤ S := hS ▸ add_nonneg hLogEqLogNonneg_41 (mul_nonneg (Nat.cast_nonneg _) hLogEqLogNonneg_118)
  have hSA : S ≤ 13 * A := by
    have := mul_le_mul hrR hLogEqLogLeSelf hLogEqLogNonneg_118 hA0Aux
    linarith
  have hA2 : (A : ℝ) ^ 2 ≤ A ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have frameAux_4 : (0 : ℝ) ≤ A ^ 4 := by positivity
  have hkeyAux : (k : ℝ) * ((2 * h * k + 1) * S + 2 * n) < J := by
    have e0 : (h : ℝ) * k ≤ A * A := mul_le_mul hHMemR hValueEqZero_15 (Nat.cast_nonneg _) hA0Aux
    have e1 : (2 * h * k + 1 : ℝ) ≤ 2 * A * A + 1 := by linarith only [e0]
    have e2 : (2 * h * k + 1 : ℝ) * S ≤ (2 * A * A + 1) * (13 * A) :=
      mul_le_mul e1 hSA hS0 (by positivity)
    have e3A : (k : ℝ) * ((2 * h * k + 1) * S + 2 * n) ≤ A * ((2 * A * A + 1) * (13 * A) + 2 * A) :=
      mul_le_mul hValueEqZero_15 (by linarith only [e2, hnR]) (by positivity) hA0Aux
    have e4 : (A : ℝ) * ((2 * A * A + 1) * (13 * A) + 2 * A) = 26 * A ^ 4 + 15 * A ^ 2 := by ring
    linarith only [e3A, e4, hA2, frameAux_4, hJA]
  refine ⟨hS0, hkeyAux, ?_, ?_⟩
  · have : (n : ℝ) ^ 2 ≤ (A : ℝ) ^ 2 := by gcongr
    linarith only [this, hA2, frameAux_4, hJA]
  · rw [lt_div_iff₀ hkAux]
    have e5 : (k : ℝ) * S ≤ k * ((2 * h * k + 1) * S + 2 * n) := by
      apply mul_le_mul_of_nonneg_left _ hkAux.le
      have : 0 ≤ (2 * h * k : ℝ) * S := by positivity
      linarith only [this, hReady_3]
    linarith only [e5, hkeyAux]
/-- 证明条件 SubmodCondCond_39。 -/ theorem haHcomm : SubmodCondCond_39 := by
  intro hD injectiveAlgebraMap_25 hIB extAux_5 haAux_3 hSR 𝒢 a a' k h j₀ X L r J ι ν _ _ f v Ψ hk hka ha' hMulLeAdd hhk hTypeAux_9 frobFiber
    htargetAux_2 hli hcomm hcommAux_4 hcommAux
  classical
  obtain ⟨hsA, hCoeffMemL, hL0Aux, hX2, -⟩ := id hTypeAux_9
  obtain ⟨hLogEqTendsto, hDL⟩ := (injectiveAlgebraMap_25 ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ hTypeAux_9
  have hReady_5 : 1 ≤ j₀ := by omega
  have hpowA : 1 ≤ j₀ ^ r := Nat.one_le_pow _ _ hReady_5
  have hn2 : 2 ≤ card ν := by omega
  have hPowEqLeSelfPow_6 : 1 ≤ card ν ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hnA : card ν ≤ a' := hcommAux_4.1
  have exp148 : 16 * (h + 1) ≤ 16 * card ν ^ 6 * (h + 1) := by
    calc 16 * (h + 1) = 16 * 1 * (h + 1) := by ring
      _ ≤ 16 * card ν ^ 6 * (h + 1) := by gcongr
  have submodSubfield_5 : h ≤ a' := by omega
  have hkA : k ≤ a' := by omega
  have hReady : 16 ≤ a' := by omega
  have hnn : card ν ≤ card ν ^ 6 := by
    calc card ν = card ν ^ 1 := (pow_one _).symm
      _ ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h6Aux : 16 * card ν ^ 6 ≤ 16 * card ν ^ 6 * (h + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hnlt : card ν < a' := by omega
  have degreeOfAux_2 : 4 * card ν ^ 4 ≤ a' := by
    have : card ν ^ 4 ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hABound_2 : r ≤ a' := by
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    have := frobFiber.1.1
    omega
  have hLogNonneg_2 : ∀ i ≤ 6, dimA a' i ≤ dimA a' 6 := fun i hi => by
    unfold dimA
    exact Nat.pow_le_pow_right (by omega) hi
  have hDimEqBy_10 : dimA a' 5 + dimA a' 2 ≤ dimA a' 6 := by
    unfold dimA
    generalize hB' : 1000 * (a' + 1) = B
    have hB : 2 ≤ B := by omega
    have memComplSingletonIff_5 : B ^ 2 ≤ B ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc B ^ 5 + B ^ 2 ≤ B ^ 5 * 2 := by omega
      _ ≤ B ^ 5 * B := Nat.mul_le_mul_left _ hB
      _ = B ^ 6 := (pow_succ B 5).symm
  have ready : ∀ c k₁, c + dimA a' k₁ ≤ dimA a' 6 → 𝒢.MidMask a' X (L + c) k₁ := fun c k₁ hc =>
    (hDL a' (L + c) (L + c) hsA (by omega) (by omega)).2.1 k₁ (by omega)
  have hbig : 100 * (a' : ℝ) ^ 4 < J :=
    powLtJ a' (L + dimA a' 6) X J (by omega) (by omega) hX2 hLogEqTendsto
  clear hLogEqTendsto
  have ofComplexAux_7 : 𝒢.MidMask a' X L 5 := by simpa using ready 0 5 (by simpa using hLogNonneg_2 5 (by norm_num))
  have matroidAux_2 : 𝒢.MidMask a' X L 4 := by simpa using ready 0 4 (by simpa using hLogNonneg_2 4 (by norm_num))
  have hDimEqReady_2 : 𝒢.MidMask a' X (L + dimA a' 5) 2 := ready _ 2 hDimEqBy_10
  have hDimEq_12 : dimA a' 5 ≤ dimA a' 6 := hLogNonneg_2 5 (by norm_num)
  clear hDL hLogNonneg_2 hDimEqBy_10 ready
  have hReady_4 : ∀ L₀ L₁ g, L₀ ≤ L₁ → 𝒢.CoeffEvalH X L₀ g → 𝒢.CoeffEvalH X L₁ g := fun L₀ L₁ g hL hg =>
    (injectiveAlgebraMap_25 ℚ 𝒢 a' X L₀).1 X L₁ g (by omega) le_rfl hL hg
  have hReady_2 : ∀ l, 𝒢.CoeffEvalH X L (Ψ l) := fun l => (hcommAux_4.2 l).1
  have hCardBd14 := (hIB 𝒢 a' X L (card ν + 1) (Fin r) ν v Ψ matroidAux_2 hnA (by omega) htargetAux_2 hReady_2).1
  have : Nonempty ν := Fintype.card_pos_iff.mp (by omega)
  have hXEq_4 : 𝒢.z.val ∘ Ψ ≠ 0 := fun h0 =>
    (hcommAux_4.2 (Classical.arbitrary ν)).2 (congrFun h0 (Classical.arbitrary ν))
  obtain ⟨hS0, hkeyAux, hLogNonnegCard, disjointAux_22⟩ := logNonneg_22 a' (card ν) h k r J hReady hn2 hnA submodSubfield_5 hk hkA hABound_2 hbig
  have hH0 : 0 ≤ (card ν : ℝ) * h * J + card ν ^ 2 := by
    have : 0 < J := by linarith only [hLogNonnegCard, show (0:ℝ) < card ν ^ 2 by positivity]
    positivity
  have hkAux : (0 : ℝ) < k := by exact_mod_cast hk
  have step : ∀ j ≤ card ν,
      (∀ i ≤ j, MatrixLinearIndependentCond_6 (𝒢.submodAux_206 v Ψ i) ((card ν : ℝ) * h * J + card ν ^ 2)) →
      ¬ 𝒢.ElimExpCond_2 a' X (L + dimA a' 6) J f v (J / k) →
      MatrixLinearIndependentCond_6 (𝒢.submodAux_206 v Ψ (j + 1)) ((card ν : ℝ) * h * J + card ν ^ 2) ∧
        𝒢.submodAux_206 v Ψ (j + 1) ≠ ⊤ := by
    intro j hj hS hno
    have hch := fun i : Fin (j + 1) => extAux_5 𝒢 a' X L i ((card ν : ℝ) * h * J + card ν ^ 2)
      (Fin r) ν v Ψ ofComplexAux_7 degreeOfAux_2 (by have := i.isLt; omega) htargetAux_2 hReady_2 (hS i (by have := i.isLt; omega))
    choose N g hgU hMulEqMulNonneg hMaxEqAdd using hch
    let e := Fintype.equivFin (Σ i : Fin (j + 1), Fin (N i))
    let f' : Fin (card (Σ i : Fin (j + 1), Fin (N i))) → 𝒢.K := fun m => g (e.symm m).1 (e.symm m).2
    have hcard : card (Σ i : Fin (j + 1), Fin (N i)) ≤ (j + 1) * (4 * card ν ^ 4) := by
      rw [Fintype.card_sigma]
      calc ∑ i, card (Fin (N i)) ≤ ∑ _i : Fin (j + 1), 4 * card ν ^ 4 :=
            Finset.sum_le_sum fun i _ => (hgU i).1
        _ = (j + 1) * (4 * card ν ^ 4) := by simp
    have hcardA : card (Σ i : Fin (j + 1), Fin (N i)) ≤ 8 * card ν ^ 5 := by
      have e4 : (j + 1) * (4 * card ν ^ 4) ≤ (2 * card ν) * (4 * card ν ^ 4) :=
        Nat.mul_le_mul_right _ (by omega)
      have e5 : 2 * card ν * (4 * card ν ^ 4) = 8 * card ν ^ 5 := by ring
      omega
    have hDimEqBy : ∀ x, 𝒢.CoeffEvalH X (L + dimA a' 5) (Sum.elim f f' x) := by
      rintro (l | m)
      · exact hReady_4 _ _ _ (by omega) (frobFiber.1.2 l).1
      · exact ((hgU (e.symm m).1).2 (e.symm m).2).1
    have hElimDistinct : ∀ x, 𝒢.z.val (Sum.elim f f' x) ≠ 0 := by
      rintro (l | m)
      · exact (frobFiber.1.2 l).2
      · exact ((hgU (e.symm m).1).2 (e.symm m).2).2
    have hJ0Aux : 0 ≤ J := by linarith only [hLogNonnegCard, show (0 : ℝ) ≤ card ν ^ 2 by positivity]
    have hDimEqBy_2 : 𝒢.GenElim a' X (L + dimA a' 6) J (Sum.elim f f') := by
      refine ⟨⟨?_, fun x => ⟨hReady_4 _ _ _ (by omega) (hDimEqBy x), hElimDistinct x⟩⟩, ?_⟩
      · rw [Fintype.card_sum, Fintype.card_fin]
        have := frobFiber.1.1
        have : card ν ^ 5 ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
        omega
      · rw [Fintype.sum_sum_type]
        have h1 := frobFiber.2
        have h2 : ∑ m, logHeight₁ (𝒢.z.val (f' m)) ≤ (card (Σ i : Fin (j + 1), Fin (N i)) : ℝ) *
            ((card ν : ℝ) * h * J + card ν ^ 2 + 5 * card ν ^ 3) := by
          calc ∑ m, logHeight₁ (𝒢.z.val (f' m)) ≤ ∑ _m : Fin (card (Σ i : Fin (j + 1), Fin (N i))),
                ((card ν : ℝ) * h * J + card ν ^ 2 + 5 * card ν ^ 3) :=
                Finset.sum_le_sum fun m _ => hMulEqMulNonneg (e.symm m).1 (e.symm m).2
            _ = _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hc : (card (Σ i : Fin (j + 1), Fin (N i)) : ℝ) ≤ 8 * card ν ^ 5 := by
          exact_mod_cast hcardA
        have hT0Aux : (0 : ℝ) ≤ card ν * h * J + card ν ^ 2 + 5 * card ν ^ 3 := by positivity
        have p1 := mul_le_mul_of_nonneg_right hc hT0Aux
        have p3A : (16 : ℝ) * card ν ^ 6 * (3 * card ν ^ 2) ≤ 16 * card ν ^ 6 * J :=
          mul_le_mul_of_nonneg_left hLogNonnegCard (by positivity)
        have primrecGtPair : (card ν : ℝ) ^ 7 ≤ card ν ^ 8 :=
          pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ card ν by omega)) (by norm_num)
        have primrecGt : (0 : ℝ) ≤ card ν ^ 6 * h * J := by positivity
        have hCardEqHa : (a : ℝ) + 16 * card ν ^ 6 * (h + 1) ≤ a' := by exact_mod_cast ha'
        have hMulLeMulOfNonnegRightEq_28 := mul_le_mul_of_nonneg_right hCardEqHa hJ0Aux
        simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2 ⊢
        linarith only [h1, h2, p1, p3A, primrecGtPair, primrecGt, hMulLeMulOfNonnegRightEq_28]
    have hElimEqBy_3 : ∀ i ≤ j, 𝒢.MatrixCardCond_3 (Sum.elim f f') v Ψ i := by
      intro i hi
      refine arithmeticAux_359 𝒢 (g ⟨i, by omega⟩) (Sum.elim f f')
        (fun p => Sum.inr (e ⟨⟨i, by omega⟩, p⟩)) (fun p => ?_) v Ψ i (hMaxEqAdd ⟨i, by omega⟩)
      simp only [f', Sum.elim_inr]
      rw [Equiv.symm_apply_apply]
    have hLinearIndependentEqBy_10 : LinearIndependent ℚ (𝒢.mvPIffEval v (Sum.elim f f')).row := by
      apply LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ (Sum.inl : ι → ι ⊕ _))
      exact hli
    rcases hD (ι ⊕ Fin (card (Σ i : Fin (j + 1), Fin (N i)))) (Fin r) (𝒢.z.val ∘ Sum.elim f f')
      (𝒢.mvPIffEval v (Sum.elim f f')) (Real.exp (J / k)) (fun x => hElimDistinct x) hLinearIndependentEqBy_10 (Real.exp_pos _)
      with modMonomAux | hSB
    · exact (hno ⟨_, f', hDimEqBy_2, modMonomAux⟩).elim
    have analyticAtAux_74 : ∀ x, Sum.elim f f' x ∈ 𝒢.z.A ∧ 𝒢.z.val (Sum.elim f f' x) ≠ 0 ∧
        ∀ i, v i (Sum.elim f f' x) ∈ 𝒢.z.A := fun x =>
      ⟨(hDimEqBy x).1, hElimDistinct x, fun i => ((injectiveAlgebraMap_25 ℚ 𝒢 a' X (L + dimA a' 5)).2.2.2.2.2.1 _ (v i) hDimEqReady_2
        (hDimEqBy x) fun t => hReady_4 _ _ _ (by omega) (htargetAux_2.2 i t)).1⟩
    have hFoldrEq : ∀ ℓ : List (Fin r), ℓ.length ≤ j → ∀ l, foldrAux_4 v ℓ (Ψ l) ∈ 𝒢.z.A :=
      fun ℓ hℓ l => (hCardBd14 ℓ (by omega) l).1
    obtain ⟨p, hp, hCoeffAux_8⟩ := haAux_3 𝒢 j _ (Fin r) ν (Sum.elim f f') v Ψ
      (12 ^ card (Fin r) / Real.exp (J / k)) analyticAtAux_74 hFoldrEq hElimEqBy_3 (by positivity) hcomm hXEq_4 hSB
    have hn0Aux : (card ν : ℝ) ≠ 0 := by exact_mod_cast (show card ν ≠ 0 by omega)
    have diffExp : Real.log (card ν * (12 ^ card (Fin r) / Real.exp (J / k))) =
        (Real.log (card ν) + r * Real.log 12) - J / k := by
      rw [Fintype.card_fin, Real.log_mul hn0Aux (by positivity), Real.log_div (by positivity)
        (by positivity), Real.log_pow, Real.log_exp]
      ring
    rw [diffExp] at hCoeffAux_8
    have hm : Module.finrank ℚ (𝒢.submodAux_206 v Ψ (j + 1)) ≤ card ν :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℚ)
    have hlh : (Module.finrank ℚ (𝒢.submodAux_206 v Ψ (j + 1)) : ℝ) * logHeight (𝒢.z.val ∘ Ψ) ≤
        card ν * (h * J) := by
      calc _ ≤ (Module.finrank ℚ (𝒢.submodAux_206 v Ψ (j + 1)) : ℝ) * (h * J) :=
            mul_le_mul_of_nonneg_left hcommAux (Nat.cast_nonneg _)
        _ ≤ card ν * (h * J) := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
    have hpS : (p : ℝ) * (Real.log (card ν) + r * Real.log 12 - J / k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith only [disjointAux_22])
    refine ⟨arithmeticAux_361 hCoeffAux_8 (by linarith only [hlh, hpS]), fun htop => ?_⟩
    have hmn : Module.finrank ℚ (𝒢.submodAux_206 v Ψ (j + 1)) = card ν := by
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card]
    have hp' := hp j₀
    rw [hmn, Fintype.card_fin] at hp'
    have h2p : card ν * (2 * h * k + 1) ≤ 2 * p := by
      have e6 : card ν ≤ 2 * (card ν - j₀ ^ r) := by
        generalize j₀ ^ r = t at hMulLeAdd ⊢
        omega
      calc card ν * (2 * h * k + 1) ≤ card ν * j₀ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hhk)
        _ ≤ 2 * (card ν - j₀ ^ r) * j₀ := Nat.mul_le_mul_right _ e6
        _ = 2 * ((card ν - j₀ ^ r) * j₀) := by ring
        _ ≤ 2 * p := Nat.mul_le_mul_left _ hp'
    have hnn := bNonneg hCoeffAux_8
    rw [hmn] at hnn
    have hnpos : (0 : ℝ) < card ν := by exact_mod_cast (show 0 < card ν by omega)
    have hCardEq_151 : (card ν : ℝ) * (2 * h * k + 1) ≤ 2 * p := by exact_mod_cast h2p
    generalize hSdef : Real.log (card ν) + r * Real.log 12 = S at hnn disjointAux_22 hkeyAux
    have hc : 0 < J / k - S := by linarith only [disjointAux_22]
    have h1 : (p : ℝ) * (J / k - S) ≤ card ν * h * J + card ν ^ 2 := by
      have := mul_le_mul_of_nonneg_left hcommAux (Nat.cast_nonneg (card ν))
      linarith only [hnn, this]
    have h3 : (card ν : ℝ) * (2 * h * k + 1) * (J / k - S) ≤ 2 * (card ν * h * J + card ν ^ 2) := by
      have := mul_le_mul_of_nonneg_right hCardEq_151 hc.le
      linarith only [this, h1]
    have h4 : (2 * h * k + 1) * (J / k - S) ≤ 2 * h * J + 2 * card ν := by
      have e7A : (card ν : ℝ) * ((2 * h * k + 1) * (J / k - S)) ≤
          card ν * (2 * h * J + 2 * card ν) := by
        linarith only [h3]
      exact le_of_mul_le_mul_left e7A hnpos
    have h6Aux := mul_le_mul_of_nonneg_left h4 hkAux.le
    have hKLeJ : (k : ℝ) * (J / k) = J := by field_simp
    have h5 : (k : ℝ) * ((2 * h * k + 1) * (J / k - S)) =
        (2 * h * k + 1) * (k * (J / k)) - k * (2 * h * k + 1) * S := by
      ring
    rw [hKLeJ] at h5
    linarith only [h6Aux, h5, hkeyAux]
  by_cases hSA : 𝒢.ElimExpCond_2 a' X (L + dimA a' 6) J f v (J / k)
  · exact Or.inl hSA
  right
  have binLam : ∀ j ≤ card ν, ∀ i ≤ j,
      MatrixLinearIndependentCond_6 (𝒢.submodAux_206 v Ψ i) ((card ν : ℝ) * h * J + card ν ^ 2) ∧ 𝒢.submodAux_206 v Ψ i ≠ ⊤ := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      obtain rfl : i = 0 := by omega
      rw [botEq_54]
      exact ⟨submodAux_670 hH0, bot_ne_top⟩
    | succ j ih =>
      intro hj i hi
      have IH := ih (by omega)
      rcases Nat.lt_or_ge i (j + 1) with hi' | hi'
      · exact IH i (by omega)
      · obtain rfl : i = j + 1 := by omega
        exact step j (by omega) (fun i hi => (IH i hi).1) hSA
  have h1 : 𝒢.submodAux_206 v Ψ 1 ≠ ⊥ := fun h0 => by
    have := submodSubsetSpanMem_13 𝒢 v Ψ
    rw [h0, Submodule.mem_bot] at this
    exact hXEq_4 this
  obtain ⟨j, hj1, hjn, hjeqImpl⟩ := powNonneg_2 (fun j => 𝒢.submodAux_206 v Ψ j)
    (fun i j hij => unfoldGermLe 𝒢 v Ψ hij) h1
  rw [Module.finrank_fintype_fun_eq_card] at hjn
  obtain ⟨hLeRfl_11, hTop⟩ := binLam j hjn j le_rfl
  obtain ⟨y, hy0, hsum, hy⟩ := hSR 𝒢 a' X L j _ (Fin r) ν v Ψ ofComplexAux_7 hnA (by omega) (by omega) htargetAux_2
    hReady_2 hLeRfl_11 hjeqImpl hTop
  refine ⟨y, hy0, hsum, fun l =>
    ⟨hReady_4 _ _ _ (by omega) (hy l).1, (hy l).2.1.trans ?_, (hy l).2.2⟩⟩
  push_cast
  linarith only [hLogNonnegCard, show (0 : ℝ) ≤ card ν ^ 2 by positivity]
end Arithmetic.V.SharpForm
end
end

/- P.M22843 -/
section
namespace Arithmetic.V.SharpForm
open Arithmetic.V.EffectiveForm
/-- 取值为 ∑ a ∈ P.support, (P.coeff a).natAbs。 -/ private def supportCoeff_2 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 给出 supportCoeff_2 P 的等价表达式。 -/ private lemma supportCoeffEqCoeff_5 {σ : Type} (P : MvPolynomial σ ℤ) {T : Finset (σ →₀ ℕ)}
    (hT : P.support ⊆ T) : supportCoeff_2 P = ∑ a ∈ T, (P.coeff a).natAbs := by
  unfold supportCoeff_2
  refine Finset.sum_subset hT fun a _ ha => ?_
  rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]
/-- 估计 supportCoeff_2 (P + Q) 的上界。 -/ private lemma supportCoeffBound_13 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  rw [supportCoeffEqCoeff_5 (P + Q) MvPolynomial.support_add,
    supportCoeffEqCoeff_5 P Finset.subset_union_left, supportCoeffEqCoeff_5 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
/-- 估计 supportCoeff_2 (∑ i ∈ T, f i) 的上界。 -/ private lemma supportCoeffBound_27 {σ ι : Type} (T : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ i ∈ T, f i) ≤ ∑ i ∈ T, supportCoeff_2 (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [supportCoeff_2]
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_13 _ _).trans (Nat.add_le_add_left ih _)
/-- 以 c.natAbs 作为系数大小的上界。 -/ private lemma supportCoeffLeNatAbs_2 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    supportCoeff_2 (MvPolynomial.monomial m c) ≤ c.natAbs := by
  classical
  rw [supportCoeffEqCoeff_5 _ MvPolynomial.support_monomial_subset]
  simp
/-- 估计 supportCoeff_2 (P * Q) 的上界。 -/ private lemma supportCoeffBound_14 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P * Q) ≤ supportCoeff_2 P * supportCoeff_2 Q := by
  classical
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  rw [h]
  refine (supportCoeffBound_27 _ _).trans ?_
  rw [supportCoeff_2, supportCoeff_2, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (supportCoeffBound_27 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  exact (supportCoeffLeNatAbs_2 _ _).trans (Int.natAbs_mul _ _).le
/-- 证明 (P * Q) 满足规模界 (2 * b)。 -/ private lemma boundedDegree_3 {σ : Type} {b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA b P)
    (hQ : BddDegA b Q) : BddDegA (2 * b) (P * Q) := by
  obtain ⟨hP1, hP2⟩ := hP
  obtain ⟨hQ1Aux, hQ2Aux⟩ := hQ
  refine ⟨(MvPolynomial.totalDegree_mul P Q).trans (by omega), ?_⟩
  have h := supportCoeffBound_14 P Q
  unfold supportCoeff_2 at h
  calc _ ≤ _ := h
    _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul hP2 hQ2Aux
    _ = 2 ^ (2 * b) := by rw [← pow_add, two_mul]
/-- 证明外层次数与各系数的规模界。 -/ private lemma mvPolyOptionEquivLeft_3 {γ : Type} {g : ℕ} {s : MvPolynomial (Option γ) ℤ}
    (hs : BddDegA g s) : NatDegreeBddDegreeCond g (MvPolynomial.optionEquivLeft ℤ γ s) := by
  classical
  obtain ⟨hdegAux, hnorm⟩ := hs
  refine ⟨?_, fun k => ⟨?_, ?_⟩⟩
  · rw [MvPolynomial.natDegree_optionEquivLeft]
    exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans hdegAux
  · exact (MvPolynomial.totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans hdegAux
  · refine le_trans ?_ hnorm
    set G := (MvPolynomial.optionEquivLeft ℤ γ s).coeff k with hG
    calc ∑ d ∈ G.support, (G.coeff d).natAbs
        = ∑ d ∈ G.support, (s.coeff (d.optionElim k)).natAbs := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [hG, MvPolynomial.optionEquivLeft_coeff_coeff]
      _ = ∑ a ∈ G.support.image fun d => d.optionElim k, (s.coeff a).natAbs := by
          rw [Finset.sum_image]
          intro d _ d' _ h
          ext i
          simpa using congrArg (fun e => e (some i)) h
      _ ≤ _ := Finset.sum_le_sum_of_subset (by
          intro a ha
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
          rw [hG, MvPolynomial.mem_support_iff, MvPolynomial.optionEquivLeft_coeff_coeff] at hd
          exact MvPolynomial.mem_support_iff.mpr hd)
/-- 证明外层次数与各系数的规模界。 -/ private lemma mvPolyOptionEquivLeft {γ : Type} {b : ℕ} {s s' : MvPolynomial (Option γ) ℤ}
    (hs : BddDegA b s) (hs' : BddDegA b s') :
    NatDegreeBddDegreeCond (2 * b)
      (MvPolynomial.optionEquivLeft ℤ γ s * MvPolynomial.optionEquivLeft ℤ γ s') := by
  rw [← map_mul]
  exact mvPolyOptionEquivLeft_3 (boundedDegree_3 hs hs')
/-- 给出系数的等价表达式。 -/ private lemma mvPolyEqCoeff_2 {γ : Type} (s : MvPolynomial (Option γ) ℤ) (j : ℕ)
    (α : Option γ →₀ ℕ) :
    ((MvPolynomial.optionEquivLeft ℤ γ).symm
        (Polynomial.hasseDeriv j (MvPolynomial.optionEquivLeft ℤ γ s))).coeff α =
      ((α none + j).choose j : ℤ) * s.coeff (α + Finsupp.single none j) := by
  rw [← MvPolynomial.optionEquivLeft_coeff_some_coeff_none, AlgEquiv.apply_symm_apply,
    Polynomial.hasseDeriv_coeff]
  have h : α.some.optionElim (α none + j) = α + Finsupp.single none j := by
    ext o
    cases o <;> simp
  rw [← h, ← MvPolynomial.optionEquivLeft_coeff_coeff, ← map_natCast (MvPolynomial.C (σ := γ)),
    MvPolynomial.coeff_C_mul]
/-- 证明总次数与系数绝对值之和的界。 -/ private lemma boundedDegreeMvPoly_44 {γ : Type} {b : ℕ} {s : MvPolynomial (Option γ) ℤ} (hs : BddDegA b s)
    (j : ℕ) : BddDegA (2 * b) ((MvPolynomial.optionEquivLeft ℤ γ).symm
      (Polynomial.hasseDeriv j (MvPolynomial.optionEquivLeft ℤ γ s))) := by
  classical
  set P := (MvPolynomial.optionEquivLeft ℤ γ).symm
    (Polynomial.hasseDeriv j (MvPolynomial.optionEquivLeft ℤ γ s)) with hP
  obtain ⟨hdegAux, hnorm⟩ := hs
  have hmem : ∀ α ∈ P.support, α + Finsupp.single none j ∈ s.support := by
    intro α hα
    rw [MvPolynomial.mem_support_iff, hP, mvPolyEqCoeff_2] at hα
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hα)
  have hsum : ∀ α : Option γ →₀ ℕ,
      (α + Finsupp.single none j).sum (fun _ e => e) = (α.sum fun _ e => e) + j := by
    intro α
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  refine ⟨?_, ?_⟩
  · refine Finset.sup_le fun α hα => ?_
    have h := MvPolynomial.le_totalDegree (hmem α hα)
    rw [hsum] at h
    omega
  · have hch : ∀ α ∈ P.support, (α none + j).choose j ≤ 2 ^ b := by
      intro α hα
      have h1 := MvPolynomial.monomial_le_degreeOf none (hmem α hα)
      have h2 := MvPolynomial.degreeOf_le_totalDegree s none
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h1
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos (by omega))
    calc ∑ α ∈ P.support, (P.coeff α).natAbs
        = ∑ α ∈ P.support,
            (α none + j).choose j * (s.coeff (α + Finsupp.single none j)).natAbs := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [hP, mvPolyEqCoeff_2, Int.natAbs_mul]
          simp
      _ ≤ ∑ α ∈ P.support, 2 ^ b * (s.coeff (α + Finsupp.single none j)).natAbs :=
          Finset.sum_le_sum fun α hα => Nat.mul_le_mul_right _ (hch α hα)
      _ = 2 ^ b * ∑ a ∈ P.support.image (· + Finsupp.single none j), (s.coeff a).natAbs := by
          rw [← Finset.mul_sum, Finset.sum_image fun _ _ _ _ h => add_right_cancel h]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_left _ ((Finset.sum_le_sum_of_subset (by
          intro a ha
          obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp ha
          exact hmem α hα)).trans hnorm)
      _ = 2 ^ (2 * b) := by rw [← pow_add, two_mul]
/-- 给出 MvPolynomial.aeval y P 的等价表达式。 -/ private lemma mvPolyEq_119 {Ω γ : Type} [Field Ω] (y : Option γ → Ω)
    (P : MvPolynomial (Option γ) ℤ) :
    MvPolynomial.aeval y P = ((MvPolynomial.optionEquivLeft ℤ γ P).map
      (MvPolynomial.aeval (y ∘ some)).toRingHom).eval (y none) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]
/-- 归纳得 v (MvPolynomial.aeval z r) = 0。 -/ private lemma mvPolyEqZero_39 {Ω γ : Type} [Field Ω] [CharZero Ω]
    (v : Derivation ℚ Ω Ω) (z : γ → Ω) (hz : ∀ k, v (z k) = 0) (r : MvPolynomial γ ℤ) :
    v (MvPolynomial.aeval z r) = 0 := by
  induction r using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, hz, smul_zero, smul_zero, add_zero]
/-- 证明 v a = 0。 -/ private lemma valueEqZero_1490 {Ω : Type} [Field Ω] [CharZero Ω] (v : Derivation ℚ Ω Ω) :
    ∀ (n : ℕ) (p : Polynomial Ω), p.natDegree ≤ n → p ≠ 0 → (∀ k, v (p.coeff k) = 0) →
      ∀ a, p.eval a = 0 → v a = 0 := by
  intro n
  induction n with
  | zero =>
    intro p hp hp0 _ a ha
    rw [Polynomial.eq_C_of_natDegree_le_zero hp, Polynomial.eval_C] at ha
    rw [Polynomial.eq_C_of_natDegree_le_zero hp, ha, map_zero] at hp0
    exact absurd rfl hp0
  | succ n ih =>
    intro p hp hp0 hvAux a ha
    have key : v (p.eval a) = (Polynomial.derivative p).eval a * v a := by
      rw [Polynomial.eval_eq_sum, Polynomial.derivative_eval, Polynomial.sum_def,
        Polynomial.sum_def, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Derivation.leibniz, Derivation.leibniz_pow, hvAux k, smul_zero, add_zero]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    rw [ha, map_zero] at key
    by_cases hd : (Polynomial.derivative p).eval a = 0
    · have hd0Aux : Polynomial.derivative p ≠ 0 := by
        intro h
        have h0 := Polynomial.derivative_eq_zero.mp h
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval_C] at ha
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, ha, map_zero] at hp0
        exact hp0 rfl
      refine ih _ ?_ hd0Aux (fun k => ?_) a hd
      · exact (Polynomial.natDegree_derivative_le p).trans (by omega)
      · rw [Polynomial.coeff_derivative, Derivation.leibniz, hvAux, smul_zero, add_zero]
        simp
    · exact (mul_eq_zero.mp key.symm).resolve_left hd
/-- 给出 𝒲.SuccH (D + c • v) z 的充要条件。 -/ private lemma addIff_56 {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω}
    {n : ℕ} (𝒲 : ValSubringNeZeroUnitGermData O n) (D v : Derivation ℚ Ω Ω) (c z : Ω) (hz : v z = 0) :
    𝒲.SuccH (D + c • v) z ↔ 𝒲.SuccH D z := by
  simp only [ValSubringNeZeroUnitGermData.SuccH, Derivation.add_apply, Derivation.smul_apply, hz, smul_zero, add_zero]
/-- 归纳得条件 PrA (x * (m.map f).prod)。 -/ private lemma prodAux_5 {Ω : Type} [CommMonoid Ω] (PrA : Ω → Prop)
    (hmul : ∀ y y', PrA y → PrA y' → PrA (y * y')) (x : Ω) (f : Ω → Ω) (m : Multiset Ω)
    (hx : PrA x) (hm : ∀ a ∈ m, PrA (f a)) : PrA (x * (m.map f).prod) := by
  induction m using Multiset.induction_on with
  | empty => simpa using hx
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm]
    exact hmul _ _ (hm a (by simp)) (ih fun b hb => hm b (by simp [hb]))
/-- 证明 y none - a ∈ 𝒲.H。 -/ private lemma subMembership_37 {Ω γ : Type} [Field Ω] {O : ValuationSubring Ω} {N : ℕ}
    (𝒲 : ValSubringNeZeroUnitGermData O N) (y : Option γ → Ω) {b : ℕ} (s : MvPolynomial (Option γ) ℤ)
    (hs : BddDegA b s) (isIntAdj72 : b ≤ N)
    (aevalEqEvalEval : ∀ (g : Polynomial Ω) (x : Ω), g ≠ 0 → g.natDegree ≤ N →
      (∀ k, g.coeff k = 0 ∨ g.coeff k ∈ 𝒲.H) → g.eval x = 0 → x = 0 ∨ x ∈ 𝒲.H)
    (hH : ∀ P, BddDegA (2 * b) P → MvPolynomial.aeval y P = 0 ∨ MvPolynomial.aeval y P ∈ 𝒲.H)
    (hs0 : MvPolynomial.aeval y s ≠ 0) (a : Ω)
    (ha : ((MvPolynomial.optionEquivLeft ℤ γ s).map
      (MvPolynomial.aeval (y ∘ some)).toRingHom).eval a = 0) :
    y none - a ∈ 𝒲.H := by
  have hvalAux := mvPolyEq_119 y s
  have hNeA : (MvPolynomial.optionEquivLeft ℤ γ s).map
      (MvPolynomial.aeval (y ∘ some)).toRingHom ≠ 0 := by
    intro h
    rw [h, Polynomial.eval_zero] at hvalAux
    exact hs0 hvalAux
  have hcoeff : ∀ k, (Polynomial.taylor (y none) ((MvPolynomial.optionEquivLeft ℤ γ s).map
      (MvPolynomial.aeval (y ∘ some)).toRingHom)).coeff k = MvPolynomial.aeval y
        ((MvPolynomial.optionEquivLeft ℤ γ).symm
          (Polynomial.hasseDeriv k (MvPolynomial.optionEquivLeft ℤ γ s))) := by
    intro k
    rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_map, mvPolyEq_119 y,
      AlgEquiv.apply_symm_apply]
  rcases aevalEqEvalEval (Polynomial.taylor (y none) ((MvPolynomial.optionEquivLeft ℤ γ s).map
      (MvPolynomial.aeval (y ∘ some)).toRingHom)) (a - y none)
      (by rwa [Ne, Polynomial.taylor_eq_zero])
      (by
        rw [Polynomial.natDegree_taylor]
        exact Polynomial.natDegree_map_le.trans ((mvPolyOptionEquivLeft_3 hs).1.trans isIntAdj72))
      (fun k => by
        rw [hcoeff]
        exact hH _ (boundedDegreeMvPoly_44 hs k))
      (by rw [Polynomial.taylor_eval, sub_add_cancel, ha]) with h | h
  · rw [sub_eq_zero] at h
    rw [h] at ha
    exact absurd (hvalAux.trans ha) hs0
  · have hm1 : (-1 : Ω) ∈ 𝒲.H := (𝒲.unit (-1) (by simp)).1
    have h' := (𝒲.mul _ hm1 _ h).1
    rwa [neg_one_mul, neg_sub] at h'
/-- 证明条件 ArithCond_314。 -/ theorem mvPolyOptionEquivLeft_2 : ArithCond_314 := by
  intro hNlt hRS Ω γ _ _ _ y v b S hb hvt hvy hS
  classical
  have pair27 := fun p (hp : p ∈ S ×ˢ S) => hRS Ω γ (y ∘ some) (2 * b)
    (MvPolynomial.optionEquivLeft ℤ γ p.1 * MvPolynomial.optionEquivLeft ℤ γ p.2) (by omega)
    (mvPolyOptionEquivLeft (hS _ (Finset.mem_product.mp hp).1) (hS _ (Finset.mem_product.mp hp).2))
  choose! T hTcard hTcardAux_2 hTcardAux_3 using pair27
  refine ⟨(S ×ˢ S).biUnion T, ?_, ?_, ?_⟩
  · calc ((S ×ˢ S).biUnion T).card ≤ ∑ p ∈ S ×ˢ S, (T p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ S ×ˢ S, (2 * b + 1) ^ 19 :=
          Finset.sum_le_sum fun p hp => hTcard p hp
      _ = S.card ^ 2 * (2 * b + 1) ^ 19 := by
          rw [Finset.sum_const, Finset.card_product, smul_eq_mul, sq]
  · intro s hs
    obtain ⟨p, hp, hspImpl⟩ := Finset.mem_biUnion.mp hs
    exact hTcardAux_2 p hp s hspImpl
  · intro O N 𝒲 D hN hH hS'
    have valuationAlgebraMap_5 := fun p (hp : p ∈ S ×ˢ S) => hTcardAux_3 p hp O N 𝒲 D hN
      fun s hs => hS' s (Finset.mem_biUnion.mpr ⟨p, hp, hs⟩)
    obtain ⟨-, hOptionEquivLeft_10, -, aevalEqEvalEval⟩ := hNlt Ω O N 𝒲 D
    have hkill : ∀ r : MvPolynomial γ ℤ, v ((MvPolynomial.aeval (y ∘ some)).toRingHom r) = 0 :=
      fun r => mvPolyEqZero_39 v (y ∘ some) (fun k => hvy k) r
    have hNeA : ∀ s, MvPolynomial.aeval y s ≠ 0 → (MvPolynomial.optionEquivLeft ℤ γ s).map
        (MvPolynomial.aeval (y ∘ some)).toRingHom ≠ 0 := fun s hs0 h =>
      hs0 (by rw [mvPolyEq_119 y, h, Polynomial.eval_zero])
    have hMvPolyAeval_4 : ∀ s, MvPolynomial.aeval y s ≠ 0 → ∀ a, ((MvPolynomial.optionEquivLeft ℤ γ s).map
        (MvPolynomial.aeval (y ∘ some)).toRingHom).eval a = 0 → v a = 0 := fun s hs0 a ha =>
      valueEqZero_1490 v _ _ le_rfl (hNeA s hs0)
        (fun k => by rw [Polynomial.coeff_map]; exact hkill _) a ha
    have hdiff : ∀ s ∈ S, ∀ s' ∈ S, MvPolynomial.aeval y s ≠ 0 → MvPolynomial.aeval y s' ≠ 0 →
        ∀ a a', ((MvPolynomial.optionEquivLeft ℤ γ s).map
          (MvPolynomial.aeval (y ∘ some)).toRingHom).eval a = 0 →
        ((MvPolynomial.optionEquivLeft ℤ γ s').map
          (MvPolynomial.aeval (y ∘ some)).toRingHom).eval a' = 0 → 𝒲.SuccH D (a - a') := by
      intro s hs s' hs' h0 h0Aux a a' ha ha'
      have h := valuationAlgebraMap_5 (s, s') (Finset.mem_product.mpr ⟨hs, hs'⟩)
      dsimp only at h
      rw [Polynomial.map_mul] at h
      have hmul := mul_ne_zero (hNeA s h0) (hNeA s' h0Aux)
      exact h.2 a ((Polynomial.mem_roots hmul).mpr
          (by rw [Polynomial.IsRoot.def, Polynomial.eval_mul, ha, zero_mul]))
        a' ((Polynomial.mem_roots hmul).mpr
          (by rw [Polynomial.IsRoot.def, Polynomial.eval_mul, ha', mul_zero]))
    have hlc : ∀ s ∈ S, 𝒲.SuccH D ((MvPolynomial.optionEquivLeft ℤ γ s).map
        (MvPolynomial.aeval (y ∘ some)).toRingHom).leadingCoeff := by
      intro s hs
      have h := valuationAlgebraMap_5 (s, s) (Finset.mem_product.mpr ⟨hs, hs⟩)
      dsimp only at h
      rw [Polynomial.map_mul, Polynomial.leadingCoeff_mul, ← sq] at h
      exact hOptionEquivLeft_10 _ 2 two_pos (by omega) h.1
    let R : Finset Ω := (S.filter fun s => MvPolynomial.aeval y s ≠ 0).biUnion fun s =>
      ((MvPolynomial.optionEquivLeft ℤ γ s).map
        (MvPolynomial.aeval (y ∘ some)).toRingHom).roots.toFinset
    have hR : ∀ a ∈ R, ∃ s ∈ S, MvPolynomial.aeval y s ≠ 0 ∧
        ((MvPolynomial.optionEquivLeft ℤ γ s).map
          (MvPolynomial.aeval (y ∘ some)).toRingHom).eval a = 0 := by
      intro a ha
      obtain ⟨s, hs, hasAux⟩ := Finset.mem_biUnion.mp ha
      rw [Finset.mem_filter] at hs
      rw [Multiset.mem_toFinset, Polynomial.mem_roots'] at hasAux
      exact ⟨s, hs.1, hs.2, hasAux.2⟩
    obtain ⟨c, hc⟩ : ∃ c : Ω, ∀ a ∈ R, 𝒲.SuccH (D + c • v) (y none - a) := by
      rcases R.eq_empty_or_nonempty with hEvalGt | idealAbsNorm_16
      · exact ⟨0, fun a ha => by simp [hEvalGt] at ha⟩
      obtain ⟨a₁, ha₁, hminAux⟩ := R.exists_min_image (fun a => O.valuation (y none - a)) idealAbsNorm_16
      obtain ⟨s₁, hs₁, hMulEqMulNonneg_16, hr₁⟩ := hR a₁ ha₁
      have hOptionEquivLeft_2 := hMvPolyAeval_4 s₁ hMulEqMulNonneg_16 a₁ hr₁
      have hH₁ := subMembership_37 𝒲 y s₁ (hS s₁ hs₁) (by omega) aevalEqEvalEval hH hMulEqMulNonneg_16 a₁ hr₁
      set c := (D a₁ + 𝒲.ch (y none - a₁) * (y none - a₁) - D (y none)) / v (y none) with hCEqAdd
      refine ⟨c, fun a ha => ?_⟩
      obtain ⟨s, hs, h0, hr⟩ := hR a ha
      have hva := hMvPolyAeval_4 s h0 a hr
      obtain ⟨hPowEqMatrix, -⟩ := hNlt Ω O N 𝒲 (D + c • v)
      have hPowBd73 : (D + c • v) (y none - a₁) = 𝒲.ch (y none - a₁) * (y none - a₁) := by
        rw [Derivation.add_apply, Derivation.smul_apply, map_sub, map_sub, hOptionEquivLeft_2,
          smul_eq_mul, sub_zero, hCEqAdd, div_mul_cancel₀ _ hvt]
        ring
      have hn₁ : 𝒲.SuccH (D + c • v) (y none - a₁) := by
        refine Or.inr ⟨hH₁, ?_⟩
        rw [hPowBd73, mul_div_cancel_right₀ _ (fun h => 𝒲.ne_zero (h ▸ hH₁)), sub_self, map_zero]
        exact zero_lt_one
      have hn₂ : 𝒲.SuccH (D + c • v) (a₁ - a) :=
        (addIff_56 𝒲 D v c _ (by rw [map_sub, hOptionEquivLeft_2, hva, sub_zero])).mpr
          (hdiff s₁ hs₁ s hs hMulEqMulNonneg_16 h0 a₁ a hr₁ hr)
      have h := (hPowEqMatrix _ _ hn₁ hn₂).2.2
      rw [sub_add_sub_cancel] at h
      exact h (subMembership_37 𝒲 y s (hS s hs) (by omega) aevalEqEvalEval hH h0 a hr) (hminAux a ha)
    refine ⟨c, fun s hs => ?_⟩
    by_cases h0 : MvPolynomial.aeval y s = 0
    · exact Or.inl h0
    obtain ⟨hPowEqMatrix, -⟩ := hNlt Ω O N 𝒲 (D + c • v)
    have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := (MvPolynomial.optionEquivLeft ℤ γ s).map (MvPolynomial.aeval (y ∘ some)).toRingHom)
      IsAlgClosed.card_roots_eq_natDegree
    rw [mvPolyEq_119 y, ← hfac, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_multiset_prod, Multiset.map_map]
    refine prodAux_5 _ (fun z z' hz hz' => (hPowEqMatrix z z' hz hz').1) _ _ _ ?_ ?_
    · exact (addIff_56 𝒲 D v c _ (by
        rw [Polynomial.leadingCoeff, Polynomial.coeff_map]
        exact hkill _)).mpr (hlc s hs)
    · intro a ha
      have haR : a ∈ R := Finset.mem_biUnion.mpr
        ⟨s, Finset.mem_filter.mpr ⟨hs, h0⟩, Multiset.mem_toFinset.mpr ha⟩
      simpa using hc a haR
end Arithmetic.V.SharpForm
end

/- P.M96507 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
open Fintype (card)
/-- 证明多项式的次数及系数界。 -/ private lemma sizeAux_2 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X)
    (hb : b ≤ b') (hP : MatDer X b P) : MatDer X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩
/-- 证明 size L ≤ size L'。 -/ private lemma sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
/-- 证明 dimA a k ≤ dimA a k'。 -/ private lemma dimBound_8 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : dimA a k ≤ dimA a k' :=
  Nat.pow_le_pow_right (by omega) h
/-- 证明 dimA a 3 + dimA a 2 ≤ dimA a 5。 -/ private lemma dimBound_42 (a : ℕ) : dimA a 3 + dimA a 2 ≤ dimA a 5 := by
  unfold dimA
  have h2 : 2 ≤ 1000 * (a + 1) := by omega
  generalize 1000 * (a + 1) = c at h2 ⊢
  have h1 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : c ^ 3 + c ^ 3 ≤ c ^ 4 := by
    have e : c ^ 4 = c * c ^ 3 := by ring
    rw [e]; nlinarith
  have h4 : c ^ 4 ≤ c ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega
/-- 证明条件 𝒢.MidMask a X L' k'。 -/ private lemma sizeDim {F : Type} [Field F] {𝒢 : Germ F} {a X L k L' k' : ℕ}
    (h : 𝒢.MidMask a X L k) (ha : a ≤ L') (hle : L' + dimA a k' ≤ L + dimA a k) : 𝒢.MidMask a X L' k' :=
  ⟨h.1, ha, h.2.2.1, fun H hH hS => h.2.2.2 H hH
    (sizeAux_2 (by have := h.2.2.1; omega) (sizeBound_2 hle) hS)⟩
/-- 证明 𝒢.z.val 0 = 0。 -/ private lemma valEqZero2 {F : Type} [Field F] (𝒢 : Germ F) : 𝒢.z.val 0 = 0 := by
  rw [Arithmetic.V.PtA.val, dite_eq_left_of_eq_true (eq_true 𝒢.z.A.zero_mem)]
  exact map_zero 𝒢.z.φ
/-- 证明 𝒢.z.val 1 = 1。 -/ private lemma valEqOne {F : Type} [Field F] (𝒢 : Germ F) : 𝒢.z.val 1 = 1 := by
  rw [Arithmetic.V.PtA.val, dite_eq_left_of_eq_true (eq_true 𝒢.z.A.one_mem)]
  exact map_one 𝒢.z.φ
/-- 归纳得 w ⬝ᵥ x = 0。 -/ private lemma valueEqZero_845 {R ι ν : Type} [CommRing R] [Fintype ν]
    {u : ι → ν → R} {x : ν → R} (hx : ∀ i, u i ⬝ᵥ x = 0) {w : ν → R}
    (hw : w ∈ Submodule.span R (Set.range u)) : w ⬝ᵥ x = 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨i, rfl⟩ := hw; exact hx i
  | zero => simp
  | add w w' _ _ h1 h2 => rw [add_dotProduct, h1, h2, add_zero]
  | smul c w _ h1 => rw [smul_dotProduct, h1, smul_zero]
/-- 用有限和定义 colAux_4。 -/ private def colAux_4 {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] (col : τ → ν)
    (x : τ → R) : ν → R :=
  fun l => ∑ t, if col t = l then x t else 0
/-- 给出 w ⬝ᵥ colAux_4 col x 的等价表达式。 -/ private lemma colEq_20 {R τ ν : Type} [CommSemiring R] [Fintype τ] [Fintype ν]
    [DecidableEq ν] (col : τ → ν) (x : τ → R) (w : ν → R) :
    w ⬝ᵥ colAux_4 col x = ∑ t, w (col t) * x t := by
  simp only [dotProduct, colAux_4, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [mul_ite]
/-- 证明 colAux_4 col x (col t) = x t。 -/ private lemma colEq_15 {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] {col : τ → ν}
    (hcol : Function.Injective col) (x : τ → R) (t : τ) : colAux_4 col x (col t) = x t := by
  unfold colAux_4
  rw [Finset.sum_eq_single t (fun t' _ h => by simp [show col t' ≠ col t from fun e => h (hcol e)])
    (by simp)]
  simp
/-- 证明 colAux_4 col x l = 0。 -/ private lemma colEqZero {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν]
    (col : τ → ν) (x : τ → R) {l : ν} (hl : l ∉ Set.range col) : colAux_4 col x l = 0 :=
  Finset.sum_eq_zero fun t _ => by
    simp only [ite_eq_right_iff]
    exact fun h => absurd ⟨t, h⟩ hl
/-- 逐点证明 colAux_4 col (z ∘ col) = z。 -/ private lemma colEqZ {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] {col : τ → ν}
    (hcol : Function.Injective col) (z : ν → R) (hz : ∀ l ∉ Set.range col, z l = 0) :
    colAux_4 col (z ∘ col) = z := by
  funext l
  by_cases hl : l ∈ Set.range col
  · obtain ⟨t, rfl⟩ := hl
    exact colEq_15 hcol _ t
  · rw [colEqZero col _ hl, hz l hl]
/-- 选取 I 使 Function.Injective I。 -/ private lemma exetaleChart {k ν : Type} [Field k] [Finite ν] {m : ℕ} (B : Matrix (Fin m) ν k)
    (hB : LinearIndependent k B.row) :
    ∃ I : Fin m → ν, Function.Injective I ∧ (B.submatrix id I).det ≠ 0 := by
  classical
  have := Fintype.ofFinite ν
  have hrank : B.rank = m := by
    rw [rank_eq_finrank_span_row, finrank_span_eq_card hB, Fintype.card_fin]
  have htop : Submodule.span k (Set.range B.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_cols, hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨κ, f, hf, hspanA, hli⟩ := exists_linearIndependent' (K := k) B.col
  have : Finite κ := Finite.of_injective f hf
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : card κ = m := by
    rw [← finrank_span_eq_card hli, hspanA, htop, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨f ∘ e, hf.comp e.injective, ?_⟩
  have linearIndependentAux_54 : LinearIndependent k (B.submatrix id (f ∘ e)).col := hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp linearIndependentAux_54)).ne_zero
/-- 给出 spanBoundSubmod i 的等价表达式。 -/ private lemma submatrixEq_38 {k ν : Type} [Field k] {m : ℕ} (B : Matrix (Fin m) ν k)
    (I : Fin m → ν) (l₀ : ν) (spanBoundSubmod : Fin m → k)
    (hc : B.submatrix id I *ᵥ spanBoundSubmod = -fun r => B r l₀) (hdetAux : (B.submatrix id I).det ≠ 0)
    (i : Fin m) :
    spanBoundSubmod i = -(B.submatrix id (Function.update I i l₀)).det / (B.submatrix id I).det := by
  have h1 : cramer (B.submatrix id I) (B.submatrix id I *ᵥ spanBoundSubmod) = (B.submatrix id I).det • spanBoundSubmod := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have h2 : (B.submatrix id I).updateCol i (fun r => B r l₀) =
      B.submatrix id (Function.update I i l₀) := by
    ext r t
    by_cases ht : t = i
    · subst ht; simp
    · simp [ht]
  have h3 := congr_fun h1 i
  rw [hc, map_neg, Pi.neg_apply, cramer_apply, h2, Pi.smul_apply, smul_eq_mul] at h3
  field_simp
  linear_combination -h3
/-- 以 logHeightSubmatrix B 作为对数高度的上界。 -/ private lemma logHeightBound_98 {ν : Type} [Fintype ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ)
    (J J' : Fin m → ν) :
    logHeight₁ (-(B.submatrix id J').det / (B.submatrix id J).det) ≤ logHeightSubmatrix B := by
  rw [neg_div, logHeight₁_neg, logHeight₁_div_eq_logHeight]
  have e : ![(B.submatrix id J').det, (B.submatrix id J).det] =
      (fun I : Fin m → ν => (B.submatrix id I).det) ∘ ![J', J] := by
    ext t; fin_cases t <;> rfl
  rw [e]
  exact logHeight_comp_le _ _
/-- 证明条件 SubmodCondCond_40。 -/ theorem dimDimBound : SubmodCondCond_40 := by
  intro updateAux_19 hgateAux hIB 𝒢 a X L j h κ ν _ _ v Ψ hR hν hj0 hjaImpl hF hΨ hH heq hNeA
  classical
  have hX : 2 ≤ X := hR.2.2.1
  have hALeL : a ≤ L := hR.2.1
  have hc : L + dimA a 3 + dimA a 2 ≤ L + dimA a 5 := by have := dimBound_42 a; omega
  have matroidAux_2 : 𝒢.MidMask a X L 4 :=
    sizeDim hR hALeL (by have := dimBound_8 a (show 4 ≤ 5 by norm_num); omega)
  have hR₁ : 𝒢.MidMask a X (L + dimA a 3) 2 := sizeDim hR (by omega) hc
  obtain ⟨hCardBd14, m, ℓ, hlen, hColEqBy, hind, hspanQ⟩ := hIB 𝒢 a X L j κ ν v Ψ matroidAux_2 hν hjaImpl.le hF hΨ
  obtain ⟨hDim_19, hPowEqBy_147, -⟩ := hgateAux ℚ 𝒢 a X (L + dimA a 3) hR₁
  have hmono : ∀ {L' L''} f, L' ≤ L'' → 𝒢.CoeffEvalH X L' f → 𝒢.CoeffEvalH X L'' f :=
    fun {L' L''} f h1 h2 => (updateAux_19 ℚ 𝒢 a X L').1 X L'' f (by omega) le_rfl h1 h2
  have aevalEqEvalEval := (updateAux_19 ℚ 𝒢 a X L).2.2.2.1 (Fin 0) (Fin.elim0 : Fin 0 → 𝒢.K)
  have hzeroA : 𝒢.CoeffEvalH X (L + dimA a 1) 0 := by
    simpa using aevalEqEvalEval 0 hR.1 hALeL hX (by simp) (fun l => l.elim0) ⟨by simp, by simp [supportCoeff]⟩
  have honeA : 𝒢.CoeffEvalH X (L + dimA a 1) 1 := by
    simpa using aevalEqEvalEval 1 hR.1 hALeL hX (by simp) (fun l => l.elim0)
      ⟨by simp, by simpa [supportCoeff] using Nat.one_le_pow _ _ (show 0 < X by omega)⟩
  have h13 : L + dimA a 1 ≤ L + dimA a 3 := by have := dimBound_8 a (show 1 ≤ 3 by norm_num); omega
  have dep131 : L + dimA a 1 ≤ L + dimA a 5 := by have := dimBound_8 a (show 1 ≤ 5 by norm_num); omega
  let R : Matrix (Fin m) ν 𝒢.K := Matrix.of fun i l => foldrAux_4 v (ℓ i) (Ψ l)
  have hDimEq_8 : ∀ i l, 𝒢.CoeffEvalH X (L + dimA a 3) (R i l) := fun i l => hCardBd14 (ℓ i) (hlen i).le l
  let ConstAlgebraMapMemCond : Matrix (Fin m) ν ℚ := R.map 𝒢.z.val
  have hSubmodEq_106 : Submodule.span ℚ (Set.range ConstAlgebraMapMemCond.row) = 𝒢.submodAux_206 v Ψ j := hspanQ
  have hLinearIndependentEqHind : LinearIndependent ℚ ConstAlgebraMapMemCond.row := hind
  have hFinrankEq_20 : Module.finrank ℚ (𝒢.submodAux_206 v Ψ j) = m := by
    rw [← hSubmodEq_106, finrank_span_eq_card hLinearIndependentEqHind, Fintype.card_fin]
  have hSubmodEq_37 : Submodule.span 𝒢.K (Set.range R.row) = normStrictBound v Ψ j := hColEqBy
  obtain ⟨m', B, hAlgIndependentMatroidIsBasis, hExistsLinearIndependentGen, coeffAux_57⟩ := hH
  obtain rfl : m = m' := by rw [← hFinrankEq_20, ← hExistsLinearIndependentGen, finrank_span_eq_card hAlgIndependentMatroidIsBasis, Fintype.card_fin]
  obtain ⟨I, hInjectiveEqBy_18, primesAux_29⟩ := exetaleChart B hAlgIndependentMatroidIsBasis
  have hmlt : m < card ν := by
    have := Submodule.finrank_lt hNeA
    rwa [hFinrankEq_20, Module.finrank_fintype_fun_eq_card] at this
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, l₀ ∉ Set.range I := by
    by_contra hcon
    push Not at hcon
    have := Fintype.card_le_of_surjective I hcon
    simp at this
    omega
  let col : Option (Fin m) → ν := fun t => t.elim l₀ I
  have hcol : Function.Injective col := by
    rintro (_ | i) (_ | i') e
    · rfl
    · exact absurd ⟨i', e.symm⟩ hl₀
    · exact absurd ⟨i, e⟩ hl₀
    · exact congrArg some (hInjectiveEqBy_18 e)
  have hrange : ∀ l ∉ Set.range col, l ∉ Set.range I ∧ l ≠ l₀ := fun l hl =>
    ⟨fun ⟨i, e⟩ => hl ⟨some i, e⟩, fun e => hl ⟨none, e.symm⟩⟩
  let M : Matrix (Option (Fin m)) (Option (Fin m)) 𝒢.K :=
    Matrix.of fun r t => r.elim (if t = none then 1 else 0) fun k => R k (col t)
  have hColEq_3 : ∀ k t, M (some k) t = R k (col t) := fun _ _ => rfl
  have hCol_4 : ∀ t, M none t = if t = none then 1 else 0 := fun _ => rfl
  have hDimEq_2 : ∀ r t, 𝒢.CoeffEvalH X (L + dimA a 3) (M r t) := by
    rintro (_ | k) t
    · rw [hCol_4]
      split_ifs
      · exact hmono _ h13 honeA
      · exact hmono _ h13 hzeroA
    · exact hDimEq_8 k (col t)
  have hCardEqBy_19 : card (Option (Fin m)) ≤ a := by simp; omega
  obtain ⟨-, hCol_9, hCol_11⟩ := hPowEqBy_147 (Option (Fin m)) M hCardEqBy_19 hDimEq_2
  let N : Matrix (Option (Fin m)) (Option (Fin m)) ℚ := M.map 𝒢.z.val
  have hNsome : ∀ k t, N (some k) t = ConstAlgebraMapMemCond k (col t) := fun _ _ => rfl
  have hCol_2 : ∀ t, N none t = if t = none then 1 else 0 := by
    intro t
    change 𝒢.z.val (M none t) = _
    rw [hCol_4]
    split_ifs
    · exact valEqOne 𝒢
    · exact valEqZero2 𝒢
  have hSpanEq_2 : ∀ x : ν → ℚ, (∀ k, ConstAlgebraMapMemCond k ⬝ᵥ x = 0) → ∀ r, B r ⬝ᵥ x = 0 := by
    intro x hx r
    refine valueEqZero_845 (u := ConstAlgebraMapMemCond.row) hx ?_
    rw [hSubmodEq_106, ← hExistsLinearIndependentGen]
    exact Submodule.subset_span ⟨r, rfl⟩
  have hBI : Function.Injective (B.submatrix id I).mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr primesAux_29))
  have hN : IsUnit N := by
    rw [← mulVec_injective_iff_isUnit]
    have key : ∀ x, N *ᵥ x = 0 → x = 0 := by
      intro x hx
      have hnone : x none = 0 := by
        have := congr_fun hx none
        simpa [mulVec, dotProduct, hCol_2] using this
      have hsome : ∀ k, ∑ i, ConstAlgebraMapMemCond k (I i) * x (some i) = 0 := by
        intro k
        have := congr_fun hx (some k)
        simpa [mulVec, dotProduct, hNsome, Fintype.sum_option, hnone, col] using this
      have hz : ∀ r, B r ⬝ᵥ colAux_4 I (fun i => x (some i)) = 0 :=
        hSpanEq_2 _ fun k => by rw [colEq_20]; exact hsome k
      have hx' : (fun i => x (some i)) = 0 := hBI (by
        rw [mulVec_zero]
        funext r
        have := hz r
        rw [colEq_20] at this
        simpa [mulVec, dotProduct] using this)
      funext t
      rcases t with _ | i
      · exact hnone
      · exact congr_fun hx' i
    intro x x' e
    exact sub_eq_zero.mp (key (x - x') (by rw [mulVec_sub, e, sub_self]))
  have hNN : N * N⁻¹ = 1 := mul_nonsing_inv N ((isUnit_iff_isUnit_det N).mp hN)
  have hIsUnitEqIsUnitIffNeZero : IsUnit M.det := by
    by_contra hdetAux
    have h0 : M⁻¹ = 0 := nonsing_inv_apply_not_isUnit M hdetAux
    have h1 : N⁻¹ = 0 := by
      rw [← hCol_11, h0]
      ext r t
      simp [valEqZero2]
    have h2 := congr_fun (congr_fun hNN none) none
    rw [h1, mul_zero] at h2
    simp at h2
  have hMulEqOne_2 : M * M⁻¹ = 1 := mul_nonsing_inv M hIsUnitEqIsUnitIffNeZero
  let y : ν → 𝒢.K := colAux_4 col fun t => M⁻¹ t none
  let c : ν → ℚ := colAux_4 col fun t => N⁻¹ t none
  have hyc : ∀ l, 𝒢.z.val (y l) = c l := by
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      simp only [y, c, colEq_15 hcol]
      rw [← hCol_11]
      rfl
    · simp only [y, c, colEqZero col _ hl, valEqZero2]
  have natAddAux_5 : ∀ k, R k ⬝ᵥ y = 0 := by
    intro k
    rw [colEq_20]
    have := congr_fun (congr_fun hMulEqOne_2 (some k)) none
    rw [Matrix.mul_apply, one_apply_ne (by simp)] at this
    exact this
  have hy₀ : y l₀ = 1 := by
    have := congr_fun (congr_fun hMulEqOne_2 none) none
    rw [Matrix.mul_apply, one_apply_eq] at this
    simp only [hCol_4, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact (colEq_15 hcol _ none).trans this
  have hCol : ∀ k, ConstAlgebraMapMemCond k ⬝ᵥ c = 0 := by
    intro k
    rw [colEq_20]
    have := congr_fun (congr_fun hNN (some k)) none
    rw [Matrix.mul_apply, one_apply_ne (by simp)] at this
    exact this
  have hc₀ : c l₀ = 1 := by
    have := congr_fun (congr_fun hNN none) none
    rw [Matrix.mul_apply, one_apply_eq] at this
    simp only [hCol_2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact (colEq_15 hcol _ none).trans this
  have hIdealEqBy_18 : Ψ ∈ Submodule.span 𝒢.K (Set.range R.row) := by
    rw [hSubmodEq_37]
    exact Submodule.subset_span ⟨[], hj0, rfl⟩
  have hrel : ∑ l, y l * Ψ l = 0 := by
    have := valueEqZero_845 (u := R.row) natAddAux_5 hIdealEqBy_18
    rw [dotProduct_comm] at this
    exact this
  have hstab : ∀ (i : κ) k, (fun l => v i (R k l)) ∈ Submodule.span 𝒢.K (Set.range R.row) := by
    intro i k
    let S : Matrix (Option (Fin m)) ν 𝒢.K :=
      Matrix.of fun r l => r.elim (v i (R k l)) fun k' => R k' l
    have hDimEqBy_13 : ∀ r l, 𝒢.CoeffEvalH X (L + dimA a 3) (S r l) := by
      rintro (_ | k') l
      · exact hCardBd14 (i :: ℓ k) (by simp only [List.length_cons]; have := hlen k; omega) l
      · exact hDimEq_8 k' l
    have hCNeAdd : Submodule.span ℚ (Set.range (S.map 𝒢.z.val).row) = 𝒢.submodAux_206 v Ψ j := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨(_ | k'), rfl⟩
        · rw [heq]
          exact Submodule.subset_span
            ⟨i :: ℓ k, by simp only [List.length_cons]; have := hlen k; omega, rfl⟩
        · rw [← hSubmodEq_106]
          exact Submodule.subset_span ⟨k', rfl⟩
      · rw [← hSubmodEq_106]
        exact Submodule.span_mono (by rintro _ ⟨k', rfl⟩; exact ⟨some k', rfl⟩)
    have hrS : Module.finrank 𝒢.K (Submodule.span 𝒢.K (Set.range S.row)) = m := by
      rw [← rank_eq_finrank_span_row, ← hDim_19 _ _ S hν hDimEqBy_13, rank_eq_finrank_span_row, hCNeAdd, hFinrankEq_20]
    have hrR : Module.finrank 𝒢.K (Submodule.span 𝒢.K (Set.range R.row)) = m := by
      rw [← rank_eq_finrank_span_row, ← hDim_19 _ _ R hν hDimEq_8, rank_eq_finrank_span_row]
      exact (finrank_span_eq_card hLinearIndependentEqHind).trans (Fintype.card_fin m)
    have hle : Submodule.span 𝒢.K (Set.range R.row) ≤ Submodule.span 𝒢.K (Set.range S.row) :=
      Submodule.span_mono (by rintro _ ⟨k', rfl⟩; exact ⟨some k', rfl⟩)
    rw [Submodule.eq_of_le_of_finrank_eq hle (hrR.trans hrS.symm)]
    exact Submodule.subset_span ⟨none, rfl⟩
  have hderAux : ∀ (i : κ) l, v i (y l) = 0 := by
    intro i
    let z : ν → 𝒢.K := fun l => v i (y l)
    have hz0Aux : ∀ l ∉ Set.range col, z l = 0 := by
      intro l hl
      simp only [z, y, colEqZero col _ hl, map_zero]
    have hCol_5 : z l₀ = 0 := by
      simp only [z]
      rw [hy₀]
      exact (v i).map_one_eq_zero
    have toExt20 : ∀ k, R k ⬝ᵥ z = 0 := by
      intro k
      have h1 : (fun l => v i (R k l)) ⬝ᵥ y = 0 := valueEqZero_845 natAddAux_5 (hstab i k)
      have h2 : v i (R k ⬝ᵥ y) = 0 := by rw [natAddAux_5 k, map_zero]
      have h1Impl : ∑ l, y l * v i (R k l) = 0 := by
        rw [← h1]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at h2
      simp only [dotProduct, z]
      linear_combination h2 - h1Impl
    have hColEq_7 : z ∘ col = 0 := by
      apply mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr hIsUnitEqIsUnitIffNeZero)
      rw [mulVec_zero]
      funext r
      rcases r with _ | k
      · simp only [mulVec, dotProduct, hCol_4, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Function.comp_apply, Pi.zero_apply]
        exact hCol_5
      · have := toExt20 k
        rw [← colEqZ hcol z hz0Aux, colEq_20] at this
        exact this
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      exact congr_fun hColEq_7 t
    · exact hz0Aux l hl
  have hHbasicEq : ∀ l, 𝒢.CoeffEvalH X (L + dimA a 5) (y l) := by
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      rw [show y (col t) = M⁻¹ t none from colEq_15 hcol _ t]
      exact hmono _ hc (hCol_9 t none)
    · rw [show y l = 0 from colEqZero col _ hl]
      exact hmono _ dep131 hzeroA
  have listHeightLog : 0 ≤ h := (logHeight_nonneg _).trans coeffAux_57
  have hCEq_3 : B.submatrix id I *ᵥ (fun i => c (I i)) = -fun r => B r l₀ := by
    funext r
    have := hSpanEq_2 c hCol r
    rw [← colEqZ hcol c (fun l hl => colEqZero col _ hl), colEq_20,
      Fintype.sum_option] at this
    change B r l₀ * c l₀ + ∑ i, B r (I i) * c (I i) = 0 at this
    rw [hc₀, mul_one] at this
    simp only [mulVec, dotProduct, submatrix_apply, id, Pi.neg_apply]
    linear_combination this
  have hRkE : ∀ l, logHeight₁ (𝒢.z.val (y l)) ≤ h := by
    intro l
    rw [hyc]
    by_cases hl : l ∈ Set.range col
    · obtain ⟨(_ | i), rfl⟩ := hl
      · change logHeight₁ (c l₀) ≤ h
        rw [hc₀, logHeight₁_one]
        exact listHeightLog
      · change logHeight₁ (c (I i)) ≤ h
        rw [submatrixEq_38 B I l₀ _ hCEq_3 primesAux_29 i]
        exact (logHeightBound_98 B I _).trans coeffAux_57
    · rw [show c l = 0 from colEqZero col _ hl, logHeight₁_zero]
      exact listHeightLog
  refine ⟨y, fun h0 => ?_, hrel, fun l => ⟨hHbasicEq l, hRkE l, fun i => hderAux i l⟩⟩
  have := congr_fun h0 l₀
  rw [hy₀] at this
  exact one_ne_zero this
end Arithmetic.V.SharpForm
end
end

/- P.M60511 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Arithmetic.V.RationalAbc
open Fintype (card)
section MatrixSpanCond
variable {K F : Type} [Field K] [Field F] (z : PtA K F)
/-- 证明 z.val y = z.φ y。 -/ private theorem eval13 (y : z.A) : z.val y = z.φ y := by simp [PtA.val, y.2]
/-- 证明 z.val (a + b) = z.val a + z.val b。 -/ private theorem addNeRat {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  have h := eval13 z (⟨a, ha⟩ + ⟨b, hb⟩)
  rw [map_add] at h
  exact h.trans (congrArg₂ _ (eval13 z ⟨a, ha⟩).symm (eval13 z ⟨b, hb⟩).symm)
/-- 证明 z.val (a * b) = z.val a * z.val b。 -/ private theorem algMap2 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  have h := eval13 z (⟨a, ha⟩ * ⟨b, hb⟩)
  rw [map_mul] at h
  exact h.trans (congrArg₂ _ (eval13 z ⟨a, ha⟩).symm (eval13 z ⟨b, hb⟩).symm)
/-- 证明 z.val (n : K) = n。 -/ private theorem padicValIntEq (n : ℤ) : z.val (n : K) = n := by
  have h := eval13 z (n : z.A)
  rw [map_intCast] at h
  simpa using h
/-- 证明 z.val (0 : K) = 0。 -/ private theorem pointValueZeroOfIntCast : z.val (0 : K) = 0 := by
  simpa using padicValIntEq z 0
/-- 给出 z.val (∑ x ∈ s, a x) 的等价表达式。 -/ private theorem algebraMapEqSum {α : Type} (s : Finset α) (a : α → K) (h : ∀ x, a x ∈ z.A) :
    z.val (∑ x ∈ s, a x) = ∑ x ∈ s, z.val (a x) := by
  classical
  refine Finset.induction_on s (by simpa using pointValueZeroOfIntCast z) ?_
  intro x s hx ih
  rw [Finset.sum_insert hx, Finset.sum_insert hx, addNeRat z (h x) (sum_mem fun y _ => h y), ih]
end MatrixSpanCond
/-- 证明所列各项条件。 -/ private theorem oMembership_7 (𝒢 : Germ ℚ) (r : ℚ) : (r : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (r : 𝒢.K) = r := by
  have hden : ((r.den : ℤ) : 𝒢.K) ∈ 𝒢.z.A := intCast_mem _ _
  have hValPoly : 𝒢.z.val ((r.den : ℤ) : 𝒢.K) = r.den := by simpa using padicValIntEq 𝒢.z r.den
  have hd0Aux : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hinv := 𝒢.isLocal _ hden (by rw [hValPoly]; exact hd0Aux)
  have hnum : ((r.num : ℤ) : 𝒢.K) ∈ 𝒢.z.A := intCast_mem _ _
  have hr : (r : 𝒢.K) = (r.num : 𝒢.K) * ((r.den : ℤ) : 𝒢.K)⁻¹ := by
    rw [Rat.cast_def]; push_cast; ring
  have hv1 : 𝒢.z.val ((r.den : ℤ) : 𝒢.K) * 𝒢.z.val (((r.den : ℤ) : 𝒢.K)⁻¹) = 1 := by
    rw [← algMap2 𝒢.z hden hinv, mul_inv_cancel₀ (by exact_mod_cast r.den_nz)]
    simpa using padicValIntEq 𝒢.z (K := 𝒢.K) 1
  rw [hValPoly] at hv1
  refine ⟨hr ▸ mul_mem hnum hinv, ?_⟩
  rw [hr, algMap2 𝒢.z hnum hinv, padicValIntEq, eq_inv_of_mul_eq_one_right hv1]
  rw [← div_eq_mul_inv]
  exact Rat.num_div_den r
section IdxMat
variable {K κ ν : Type} [Field K] [CharZero K] (v : κ → Derivation ℚ K K) (Ψ : ν → K)
/-- 用子模定义 submodAux_591。 -/ private def submodAux_591 (n : ℕ) : Submodule ℚ (ν → K) :=
  Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length ≤ n ∧ x = foldrAux_4 v ℓ ∘ Ψ}
/-- 给出 foldrAux_4 v (i :: ℓ) g 的等价表达式。 -/ private theorem foldrEq_6 (i : κ) (ℓ : List κ) (g : K) :
    foldrAux_4 v (i :: ℓ) g = v i (foldrAux_4 v ℓ g) := rfl
/-- 给出 (∑ a, (c a : K) • v a) y 的等价表达式。 -/ private theorem sumEq_9 [Fintype κ] (c : κ → ℚ) (y : K) :
    (∑ a, (c a : K) • v a) y = ∑ a, (c a : K) * v a y := by
  simp [Derivation.smul_apply]
/-- 证明 ⇑d ∘ g ∈ submodAux_591 v Ψ (n + 1)。 -/ private theorem submodMembership_187 [Fintype κ] {n : ℕ} (d : Derivation ℚ K K) (c : κ → ℚ)
    (hd : ∀ y, d y = ∑ a, (c a : K) * v a y) {g : ν → K} (hg : g ∈ submodAux_591 v Ψ n) :
    ⇑d ∘ g ∈ submodAux_591 v Ψ (n + 1) := by
  have key : submodAux_591 v Ψ n ≤ (submodAux_591 v Ψ (n + 1)).comap (d.toLinearMap.compLeft ν) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ℓ, hℓ, rfl⟩
    have h : d.toLinearMap.compLeft ν (foldrAux_4 v ℓ ∘ Ψ) =
        ∑ a, c a • (foldrAux_4 v (a :: ℓ) ∘ Ψ) := by
      funext l
      change d (foldrAux_4 v ℓ (Ψ l)) = _
      rw [hd]
      simp [Finset.sum_apply, Rat.smul_def, foldrEq_6]
    simp only [SetLike.mem_coe, Submodule.mem_comap, h]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a :: ℓ, by simp; omega, rfl⟩)
  exact key hg
/-- 证明 g ∈ normStrictBound v Ψ N。 -/ private theorem gMembership_42 {n N : ℕ} (h : n < N) {g : ν → K} (hg : g ∈ submodAux_591 v Ψ n) :
    g ∈ normStrictBound v Ψ N := by
  have key : submodAux_591 v Ψ n ≤ (normStrictBound v Ψ N).restrictScalars ℚ := Submodule.span_le.mpr (by
    rintro _ ⟨ℓ, hℓ, rfl⟩
    exact Submodule.subset_span ⟨ℓ, by omega, rfl⟩)
  exact key hg
/-- 归纳得左端属于 submodAux_591 v Ψ ℓ.length。 -/ private theorem foldrMemSubmod [Fintype κ] (E : Matrix κ κ ℚ) (ℓ : List κ) :
    foldrAux_4 (fun i => ∑ b, (E i b : K) • v b) ℓ ∘ Ψ ∈ submodAux_591 v Ψ ℓ.length := by
  induction ℓ with
  | nil => exact Submodule.subset_span ⟨[], le_rfl, rfl⟩
  | cons i ℓ ih => exact submodMembership_187 v Ψ _ (E i) (sumEq_9 v (E i)) ih
end IdxMat
section RestrictIsOpenBaseSecData
variable (𝒢 : Germ ℚ) {κ ν : Type} [Fintype ν] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K)
omit [Fintype ν] in
/-- 归纳得所列各项条件。 -/ private theorem submodMembership_159 {j n : ℕ}
    (hA : ∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, foldrAux_4 v ℓ (Ψ l) ∈ 𝒢.z.A) (hn : n ≤ j)
    {g : ν → 𝒢.K} (hg : g ∈ submodAux_591 v Ψ n) :
    (∀ l, g l ∈ 𝒢.z.A) ∧ ∀ N, n < N → 𝒢.z.val ∘ g ∈ 𝒢.submodAux_206 v Ψ N := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ℓ, hℓ, rfl⟩ := hx
    exact ⟨fun l => hA ℓ (hℓ.trans hn) l, fun N hN => Submodule.subset_span ⟨ℓ, by omega, rfl⟩⟩
  | zero =>
    refine ⟨fun _ => zero_mem _, fun N _ => ?_⟩
    have h0 : 𝒢.z.val ∘ (0 : ν → 𝒢.K) = 0 := funext fun _ => pointValueZeroOfIntCast 𝒢.z
    rw [h0]
    exact zero_mem _
  | add x y _ _ hx hy =>
    refine ⟨fun l => add_mem (hx.1 l) (hy.1 l), fun N hN => ?_⟩
    have h : 𝒢.z.val ∘ (x + y) = 𝒢.z.val ∘ x + 𝒢.z.val ∘ y :=
      funext fun l => addNeRat 𝒢.z (hx.1 l) (hy.1 l)
    rw [h]
    exact add_mem (hx.2 N hN) (hy.2 N hN)
  | smul r x _ hx =>
    have hr := oMembership_7 𝒢 r
    have hm : ∀ l, (r • x) l = (r : 𝒢.K) * x l := fun l => by simp [Rat.smul_def]
    refine ⟨fun l => by rw [hm]; exact mul_mem hr.1 (hx.1 l), fun N hN => ?_⟩
    have h : 𝒢.z.val ∘ (r • x) = r • (𝒢.z.val ∘ x) := funext fun l => by
      rw [Function.comp_apply, hm, algMap2 𝒢.z hr.1 (hx.1 l), hr.2]
      simp
    rw [h]
    exact Submodule.smul_mem _ r (hx.2 N hN)
/-- 证明左端属于 𝒢.submodAux_206 v Ψ N。 -/ private theorem matrixGtSubmod {N m : ℕ} (b : Matrix (Fin m) ν 𝒢.K) (Q : Matrix ν (Fin m) ℤ)
    (d : Derivation ℚ 𝒢.K 𝒢.K)
    (hQ : ∀ x ∈ normStrictBound v Ψ N, x = (x ᵥ* Q.map ((↑) : ℤ → 𝒢.K)) ᵥ* b)
    (hb : ∀ i, 𝒢.z.val ∘ b i ∈ 𝒢.submodAux_206 v Ψ N)
    (hMem_21 : ∀ i l, b i l ∈ 𝒢.z.A) (padicNormAux_5 : ∀ i l, d (b i l) ∈ 𝒢.z.A)
    {g : ν → 𝒢.K} (hg : g ∈ normStrictBound v Ψ N) (hgA : ∀ l, g l ∈ 𝒢.z.A) (padicNormAux_4 : ∀ l, d (g l) ∈ 𝒢.z.A) :
    𝒢.z.val ∘ (⇑d ∘ g) - (𝒢.z.val ∘ g) ᵥ*
      (Q.map ((↑) : ℤ → ℚ) * Matrix.of fun i l => 𝒢.z.val (d (b i l))) ∈ 𝒢.submodAux_206 v Ψ N := by
  obtain ⟨y, hy⟩ : ∃ y : Fin m → 𝒢.K, y = fun i => ∑ l, g l * (Q l i : 𝒢.K) := ⟨_, rfl⟩
  have hOneLeMul_3 : ∀ l i, ((Q l i : ℤ) : 𝒢.K) ∈ 𝒢.z.A := fun _ _ => intCast_mem _ _
  have hyA : ∀ i, y i ∈ 𝒢.z.A := fun i => by
    rw [hy]
    exact sum_mem fun l _ => mul_mem (hgA l) (hOneLeMul_3 l i)
  have hdy : ∀ i, d (y i) = ∑ l, (Q l i : 𝒢.K) * d (g l) := fun i => by
    rw [hy, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.leibniz, Derivation.map_intCast, smul_zero, zero_add, smul_eq_mul]
  have hPadicNorm_5 : ∀ i, d (y i) ∈ 𝒢.z.A := fun i => by
    rw [hdy]
    exact sum_mem fun l _ => mul_mem (hOneLeMul_3 l i) (padicNormAux_4 l)
  have hvy : ∀ i, 𝒢.z.val (y i) = ((𝒢.z.val ∘ g) ᵥ* Q.map ((↑) : ℤ → ℚ)) i := fun i => by
    rw [hy, algebraMapEqSum 𝒢.z _ _ fun l => mul_mem (hgA l) (hOneLeMul_3 l i)]
    simp only [vecMul, dotProduct, Function.comp_apply, Matrix.map_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [algMap2 𝒢.z (hgA l) (hOneLeMul_3 l i), padicValIntEq]
  have hgl : ∀ l, g l = ∑ i, y i * b i l := fun l => by
    have h := congrFun (hQ g hg) l
    rw [hy]
    simpa [vecMul, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h
  have htermA : ∀ i l, y i * b i l ∈ 𝒢.z.A := fun i l => mul_mem (hyA i) (hMem_21 i l)
  have hAddEq_294 : ∀ i l, y i * d (b i l) + b i l * d (y i) ∈ 𝒢.z.A := fun i l =>
    (add_mem) (mul_mem (hyA i) (padicNormAux_5 i l)) (mul_mem (hMem_21 i l) (hPadicNorm_5 i))
  have hPadicNorm_4 : ∀ l, 𝒢.z.val (d (g l)) =
      ∑ i, (𝒢.z.val (y i) * 𝒢.z.val (d (b i l)) + 𝒢.z.val (b i l) * 𝒢.z.val (d (y i))) :=
        fun l => by
    have h : d (g l) = ∑ i, (y i * d (b i l) + b i l * d (y i)) := by
      conv_lhs => rw [hgl l]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h, algebraMapEqSum 𝒢.z _ _ fun i => hAddEq_294 i l]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [addNeRat 𝒢.z (mul_mem (hyA i) (padicNormAux_5 i l)) (mul_mem (hMem_21 i l) (hPadicNorm_5 i)),
      algMap2 𝒢.z (hyA i) (padicNormAux_5 i l), algMap2 𝒢.z (hMem_21 i l) (hPadicNorm_5 i)]
  have heq : 𝒢.z.val ∘ (⇑d ∘ g) - (𝒢.z.val ∘ g) ᵥ*
      (Q.map ((↑) : ℤ → ℚ) * Matrix.of fun i l => 𝒢.z.val (d (b i l))) =
      ∑ i, 𝒢.z.val (d (y i)) • (𝒢.z.val ∘ b i) := by
    have hv' : (𝒢.z.val ∘ g) ᵥ* Q.map ((↑) : ℤ → ℚ) = fun i => 𝒢.z.val (y i) :=
      funext fun i => (hvy i).symm
    funext l
    rw [← vecMul_vecMul, hv']
    simp only [Pi.sub_apply, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hPadicNorm_4 l]
    simp only [vecMul, dotProduct, Matrix.of_apply]
    rw [Finset.sum_add_distrib, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb i)
end RestrictIsOpenBaseSecData
/-- 估计 (padicNorm q (∑ a ∈ s, F a) : ℝ) 的上界。 -/ private theorem padicNormLeOne_6 {q : ℕ} [Fact q.Prime] {α : Type} (s : Finset α) (F : α → ℚ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ a ∈ s, (padicNorm q (F a) : ℝ) ≤ B) :
    (padicNorm q (∑ a ∈ s, F a) : ℝ) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc (padicNorm q (F a + ∑ x ∈ s, F x) : ℝ)
        ≤ max (padicNorm q (F a) : ℝ) (padicNorm q (∑ x ∈ s, F x) : ℝ) := by
          exact_mod_cast padicNorm.nonarchimedean
      _ ≤ B := max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
/-- 选取满足所列约束的 x。 -/ private theorem foldrLeElim (padicNormA : PrimesMatrixCond_2) (𝒢 : Germ ℚ) (j : ℕ) {ι κ ν : Type}
    [Finite ι] [Fintype κ] [Fintype ν] (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K)
    (E : Matrix κ κ ℚ) (w : Option Nat.Primes) (ε M : ℝ)
    (hf : ∀ k, f k ∈ 𝒢.z.A ∧ 𝒢.z.val (f k) ≠ 0 ∧ ∀ i, v i (f k) ∈ 𝒢.z.A)
    (hΨ : ∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, foldrAux_4 v ℓ (Ψ l) ∈ 𝒢.z.A)
    (hch : ∀ i ≤ j, 𝒢.MatrixCardCond_3 f v Ψ i) (hε : 0 ≤ ε)
    (hE : ∀ i, CoeffCond_6 w ε (𝒢.z.val ∘ f) ((E * 𝒢.mvPIffEval v f) i))
    (hM : ∀ l, elimPadicNorm w (𝒢.z.val (Ψ l)) ≤ M) (ℓ : List κ) (hℓ : ℓ.length ≤ j) :
    ∃ x : ν → ℚ,
      x - 𝒢.z.val ∘ foldrAux_4 (fun i => ∑ b, (E i b : 𝒢.K) • v b) ℓ ∘ Ψ ∈ 𝒢.submodAux_206 v Ψ ℓ.length ∧
        ∀ l, elimPadicNorm w (x l) ≤ M * (w.elim (card ν * ε) fun _ => 1) ^ ℓ.length := by
  classical
  have := Fintype.ofFinite ι
  set e : κ → Derivation ℚ 𝒢.K 𝒢.K := fun i => ∑ b, (E i b : 𝒢.K) • v b with he
  induction ℓ with
  | nil =>
    refine ⟨𝒢.z.val ∘ Ψ, ?_, fun l => by simpa using hM l⟩
    have h0 : 𝒢.z.val ∘ Ψ - 𝒢.z.val ∘ foldrAux_4 e [] ∘ Ψ = 0 := sub_self _
    rw [h0]
    exact zero_mem _
  | cons i hMap_8 ih =>
    have hn : hMap_8.length + 1 ≤ j := by simpa using hℓ
    obtain ⟨x', hHsucc, hSpanEqSpanMono⟩ := ih (by omega)
    obtain ⟨m, b, Q, hm, hQ, hb, hbf, hQ1Aux⟩ := hch (hMap_8.length + 1) hn w
    choose k c realAux_40 using hbf
    have hd : ∀ y, e i y = ∑ a, (E i a : 𝒢.K) * v a y := sumEq_9 v (E i)
    have hbeqImpl : ∀ i' l, b i' l = f (k i' l) - c i' l := fun i' l => by
      rw [← (realAux_40 i' l).1]; ring
    have hMem_21 : ∀ i' l, b i' l ∈ 𝒢.z.A := fun i' l => by
      rw [hbeqImpl]; exact sub_mem (hf _).1 (intCast_mem _ _)
    have hHbasis_3 : ∀ k', e i (f k') ∈ 𝒢.z.A := fun k' => by
      rw [hd]; exact sum_mem fun a _ => mul_mem (oMembership_7 𝒢 _).1 ((hf k').2.2 a)
    have hdb : ∀ i' l, e i (b i' l) = e i (f (k i' l)) := fun i' l => by
      rw [hbeqImpl, map_sub, Derivation.map_intCast, sub_zero]
    have padicNormAux_5 : ∀ i' l, e i (b i' l) ∈ 𝒢.z.A := fun i' l => by rw [hdb]; exact hHbasis_3 _
    have hMulEq_480 : ∀ k', 𝒢.z.val (e i (f k')) = (E * 𝒢.mvPIffEval v f) i k' := fun k' => by
      rw [hd, algebraMapEqSum 𝒢.z _ _ fun a => mul_mem (oMembership_7 𝒢 _).1 ((hf k').2.2 a),
        Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [algMap2 𝒢.z (oMembership_7 𝒢 _).1 ((hf k').2.2 a), (oMembership_7 𝒢 _).2]
      rfl
    have evalAux82 : ∀ i' l, 𝒢.z.val (e i (b i' l)) = (E * 𝒢.mvPIffEval v f) i (k i' l) := fun i' l => by
      rw [hdb, hMulEq_480]
    set P : Matrix ν ν ℚ := Q.map ((↑) : ℤ → ℚ) * Matrix.of fun i' l => 𝒢.z.val (e i (b i' l))
      with hP
    have key : ∀ n, n ≤ hMap_8.length → ∀ g ∈ submodAux_591 v Ψ n,
        𝒢.z.val ∘ (⇑(e i) ∘ g) - (𝒢.z.val ∘ g) ᵥ* P ∈ 𝒢.submodAux_206 v Ψ (hMap_8.length + 1) ∧
          𝒢.z.val ∘ (⇑(e i) ∘ g) ∈ 𝒢.submodAux_206 v Ψ (n + 2) := by
      intro n hnl g hg
      have torsionPoints := submodMembership_187 v Ψ (e i) (E i) hd hg
      have hgvImpl := submodMembership_159 𝒢 v Ψ hΨ (by omega) hg
      have hSubmodMembershipEq_2 := submodMembership_159 𝒢 v Ψ hΨ (by omega) torsionPoints
      exact ⟨matrixGtSubmod 𝒢 v Ψ (N := hMap_8.length + 1) b Q (e i) hQ hb hMem_21 padicNormAux_5
        (gMembership_42 v Ψ (by omega) hg) hgvImpl.1 hSubmodMembershipEq_2.1, hSubmodMembershipEq_2.2 (n + 2) (by omega)⟩
    have hmapAux : 𝒢.submodAux_206 v Ψ hMap_8.length ≤
        (𝒢.submodAux_206 v Ψ (hMap_8.length + 1)).comap (Matrix.vecMulLinear P) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨padicNormAux_8, padicNormAux_7, rfl⟩
      have hk := key padicNormAux_8.length (by omega) _ (Submodule.subset_span ⟨padicNormAux_8, le_rfl, rfl⟩)
      simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.vecMulLinear_apply]
      rw [← sub_sub_cancel (𝒢.z.val ∘ (⇑(e i) ∘ (foldrAux_4 v padicNormAux_8 ∘ Ψ)))
        ((𝒢.z.val ∘ (foldrAux_4 v padicNormAux_8 ∘ Ψ)) ᵥ* P)]
      exact sub_mem (Submodule.span_mono (by
        rintro _ ⟨primesAux_25, hPow40, rfl⟩; exact ⟨primesAux_25, by omega, rfl⟩) hk.2) hk.1
    have hY := foldrMemSubmod v Ψ E hMap_8
    have hKeyEq := (key hMap_8.length le_rfl _ hY).1
    refine ⟨x' ᵥ* P, ?_, ?_⟩
    · have hsplit : x' ᵥ* P - 𝒢.z.val ∘ foldrAux_4 e (i :: hMap_8) ∘ Ψ =
          (x' - 𝒢.z.val ∘ foldrAux_4 e hMap_8 ∘ Ψ) ᵥ* P -
            (𝒢.z.val ∘ (⇑(e i) ∘ (foldrAux_4 e hMap_8 ∘ Ψ)) - (𝒢.z.val ∘ foldrAux_4 e hMap_8 ∘ Ψ) ᵥ* P) := by
        rw [Matrix.sub_vecMul]
        have : 𝒢.z.val ∘ foldrAux_4 e (i :: hMap_8) ∘ Ψ = 𝒢.z.val ∘ (⇑(e i) ∘ (foldrAux_4 e hMap_8 ∘ Ψ)) := rfl
        rw [this]
        abel
      rw [hsplit, List.length_cons]
      exact sub_mem (hmapAux hHsucc) hKeyEq
    · intro l
      have hxl : (x' ᵥ* P) l =
          ∑ i', (∑ l', x' l' * (Q l' i' : ℚ)) * (E * 𝒢.mvPIffEval v f) i (k i' l) := by
        rw [hP, ← vecMul_vecMul]
        simp only [vecMul, dotProduct, Matrix.map_apply, Matrix.of_apply, evalAux82]
      have hball := fun i' => ((padicNormA ι (𝒢.z.val ∘ f) (fun k' => (hf k').2.1)).2 w ε _).1 (hE i)
        (k i' l) |>.1 (realAux_40 i' l).2
      rw [hxl, List.length_cons]
      rcases w with _ | q
      ·
        simp only [elimPadicNorm, Option.elim] at hSpanEqSpanMono hball ⊢
        set B := M * ((card ν : ℝ) * ε) ^ hMap_8.length with hB
        have hB0 : 0 ≤ B := (abs_nonneg _).trans (hSpanEqSpanMono l)
        have hcoord : ∀ i', |((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ)| ≤ B := fun i' => by
          have hQi : ∑ l', |((Q l' i' : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hQ1Aux rfl i'
          push_cast
          calc |∑ l', (x' l' : ℝ) * ((Q l' i' : ℤ) : ℝ)|
              ≤ ∑ l', |(x' l' : ℝ)| * |((Q l' i' : ℤ) : ℝ)| := by
                simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun l' => (x' l' : ℝ) *
                  ((Q l' i' : ℤ) : ℝ)) Finset.univ
            _ ≤ ∑ l', B * |((Q l' i' : ℤ) : ℝ)| :=
                Finset.sum_le_sum fun l' _ => mul_le_mul_of_nonneg_right (hSpanEqSpanMono l') (abs_nonneg _)
            _ = B * ∑ l', |((Q l' i' : ℤ) : ℝ)| := (Finset.mul_sum _ _ _).symm
            _ ≤ B * 1 := mul_le_mul_of_nonneg_left hQi hB0
            _ = B := mul_one B
        rw [Rat.cast_sum]
        simp only [Rat.cast_mul]
        calc |∑ i', ((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ) * ((E * 𝒢.mvPIffEval v f) i (k i' l) : ℝ)|
            ≤ ∑ i', |((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ)| *
                |((E * 𝒢.mvPIffEval v f) i (k i' l) : ℝ)| := by
              simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun i' =>
                ((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ) * ((E * 𝒢.mvPIffEval v f) i (k i' l) : ℝ))
                Finset.univ
          _ ≤ ∑ _i' : Fin m, B * ε :=
              Finset.sum_le_sum fun i' _ => mul_le_mul (hcoord i') (hball i') (abs_nonneg _) hB0
          _ = m * (B * ε) := by simp
          _ ≤ card ν * (B * ε) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (mul_nonneg hB0 hε)
          _ = M * ((card ν : ℝ) * ε) ^ (hMap_8.length + 1) := by rw [hB]; ring
      ·
        have : Fact (q : ℕ).Prime := ⟨q.2⟩
        simp only [elimPadicNorm, Option.elim, one_pow, mul_one] at hSpanEqSpanMono hball ⊢
        have hM0Aux : 0 ≤ M := le_trans (by exact_mod_cast padicNorm.nonneg _) (hSpanEqSpanMono l)
        refine padicNormLeOne_6 _ _ hM0Aux fun i' _ => ?_
        rw [padicNorm.mul, Rat.cast_mul]
        refine le_trans (mul_le_mul ?_ (hball i') (by exact_mod_cast padicNorm.nonneg _) hM0Aux)
          (mul_one M).le
        refine padicNormLeOne_6 _ _ hM0Aux fun l' _ => ?_
        rw [padicNorm.mul, Rat.cast_mul]
        calc ((padicNorm q (x' l') : ℚ) : ℝ) * ((padicNorm q (Q l' i' : ℚ) : ℚ) : ℝ) ≤ M * 1 :=
              mul_le_mul (hSpanEqSpanMono l') (by exact_mod_cast padicNorm.of_int _)
                (by exact_mod_cast padicNorm.nonneg _) hM0Aux
          _ = M := mul_one M
/-- 证明条件 SubmodCondCond_32。 -/ theorem arithmeticAux_200 : SubmodCondCond_32 := by
  intro _ padicNormA 𝒢 j ι κ ν _ _ _ _ f v Ψ E w ε M hf hΨ hch hε hE hM ℓ hℓ
  exact foldrLeElim padicNormA 𝒢 j f v Ψ E w ε M hf hΨ hch hε hE hM ℓ hℓ
end Arithmetic.V.SharpForm
end
end

/- P.M82425 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc
open Fintype (card)
section Calculus
variable {K κ ν : Type} [Field K] [CharZero K]
/-- 归纳得 (∑ i ∈ s, D i) y = ∑ i ∈ s, D i y。 -/ private theorem derivation_sum_apply_2 {ι : Type} (s : Finset ι) (D : ι → Derivation ℚ K K) (y : K) :
    (∑ i ∈ s, D i) y = ∑ i ∈ s, D i y := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [Finset.sum_cons, Finset.sum_cons, Derivation.add_apply, ih]
/-- 给出 foldrAux_4 v (a :: ℓ) g 的等价表达式。 -/ private theorem foldDerivationsCons (v : κ → Derivation ℚ K K) (a : κ) (ℓ : List κ) (g : K) :
    foldrAux_4 v (a :: ℓ) g = v a (foldrAux_4 v ℓ g) := rfl
/-- 归纳得 foldrAux_4 v ℓ g = foldrAux_4 v hMap_8 g。 -/ private theorem foldrEq_31 (v : κ → Derivation ℚ K K) (hvAux : ∀ a b g, v a (v b g) = v b (v a g))
    {ℓ hMap_8 : List κ} (h : ℓ.Perm hMap_8) (g : K) : foldrAux_4 v ℓ g = foldrAux_4 v hMap_8 g := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [foldDerivationsCons, foldDerivationsCons, ih]
  | swap a b ℓ => exact hvAux b a _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
/-- 证明 u a (u b g) = u b (u a g)。 -/ private theorem derivationCommutatorApplyEq_4 [Fintype κ] (u w : κ → Derivation ℚ K K) (F : Matrix κ κ ℚ)
    (hu : ∀ i, u i = ∑ b, F i b • w b) (hw : ∀ i k, ⁅w i, w k⁆ = 0) (a b : κ) (g : K) :
    u a (u b g) = u b (u a g) := by
  have hc : ∀ i k y, w i (w k y) = w k (w i y) := fun i k y => by
    have h := congrArg (fun D : Derivation ℚ K K => D y) (hw i k)
    simp only [Derivation.commutator_apply] at h
    exact sub_eq_zero.mp h
  simp only [hu, derivation_sum_apply_2, Derivation.smul_apply, map_sum, Derivation.map_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [hc, mul_comm]
/-- 归纳得 foldrAux_4 u ℓ ∘ Ψ 属于右端集合。 -/ private theorem foldrMemSubmod_2 [Fintype κ] (u w : κ → Derivation ℚ K K) (F : Matrix κ κ ℚ)
    (hu : ∀ i, u i = ∑ b, F i b • w b) (Ψ : ν → K) (ℓ : List κ) :
    foldrAux_4 u ℓ ∘ Ψ ∈
      Submodule.span ℚ {y | ∃ hMap_8 : List κ, hMap_8.length = ℓ.length ∧ y = foldrAux_4 w hMap_8 ∘ Ψ} := by
  induction ℓ with
  | nil => exact Submodule.subset_span ⟨[], rfl, rfl⟩
  | cons a ℓ ih =>
    let L : (ν → K) →ₗ[ℚ] (ν → K) := LinearMap.compLeft (u a).toLinearMap ν
    have hL : ∀ (y : ν → K) (l : ν), L y l = u a (y l) := fun y l => rfl
    have key : Submodule.span ℚ {y | ∃ hMap_8 : List κ, hMap_8.length = ℓ.length ∧ y = foldrAux_4 w hMap_8 ∘ Ψ} ≤
        (Submodule.span ℚ {y | ∃ hMap_8 : List κ, hMap_8.length = (a :: ℓ).length ∧
          y = foldrAux_4 w hMap_8 ∘ Ψ}).comap L := by
      rw [Submodule.span_le]
      rintro _ ⟨hMap_8, hDecEq, rfl⟩
      have hsum : L (foldrAux_4 w hMap_8 ∘ Ψ) = ∑ b, F a b • (foldrAux_4 w (b :: hMap_8) ∘ Ψ) := by
        funext l
        simp only [hL, hu, derivation_sum_apply_2, Derivation.smul_apply, Finset.sum_apply, Pi.smul_apply,
          Function.comp_apply, foldDerivationsCons]
      rw [SetLike.mem_coe, Submodule.mem_comap, hsum]
      exact Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b :: hMap_8, by simp [hDecEq], rfl⟩)
    exact key ih
end Calculus
section Values
variable {K ν : Type} [Field K] (z : PtA K ℚ)
/-- 证明 z.val y = z.φ ⟨y, h⟩。 -/ private theorem pointEq {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [PtA.val, h]
/-- 证明 z.val (x + y) = z.val x + z.val y。 -/ private theorem pointValueAdd {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [pointEq z (add_mem hx hy), pointEq z hx, pointEq z hy, ← map_add]
  rfl
/-- 证明 z.val (x * y) = z.val x * z.val y。 -/ private theorem pointValueMul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [pointEq z (mul_mem hx hy), pointEq z hx, pointEq z hy, ← map_mul]
  rfl
/-- 证明 (q : K) ∈ z.A ∧ z.val (q : K) = q。 -/ private theorem rEq_5 [CharZero K] (hz : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) (q : ℚ) :
    (q : K) ∈ z.A ∧ z.val (q : K) = q := by
  have hd : ((q.den : ℕ) : K) ∈ z.A := natCast_mem _ _
  have hHasDerivAtEqDifferentiableAt : z.val ((q.den : ℕ) : K) = q.den := by
    rw [pointEq z hd]
    have : (⟨((q.den : ℕ) : K), hd⟩ : z.A) = ((q.den : ℕ) : z.A) := rfl
    rw [this, map_natCast]
  have hinv : ((q.den : ℕ) : K)⁻¹ ∈ z.A := hz _ hd (by rw [hHasDerivAtEqDifferentiableAt]; exact_mod_cast q.den_ne_zero)
  have hn : ((q.num : ℤ) : K) ∈ z.A := intCast_mem _ _
  have hq : (q : K) = (q.num : K) * ((q.den : ℕ) : K)⁻¹ := by rw [Rat.cast_def, div_eq_mul_inv]
  have hmem : (q : K) ∈ z.A := hq ▸ mul_mem hn hinv
  refine ⟨hmem, ?_⟩
  have hnum : z.val ((q.num : ℤ) : K) = q.num := by
    rw [pointEq z hn]
    have : (⟨((q.num : ℤ) : K), hn⟩ : z.A) = ((q.num : ℤ) : z.A) := rfl
    rw [this, map_intCast]
  have hprodA : (q : K) * ((q.den : ℕ) : K) = ((q.num : ℤ) : K) := by
    exact_mod_cast Rat.mul_den_eq_num q
  have h := pointValueMul z hmem hd
  rw [hprodA, hnum, hHasDerivAtEqDifferentiableAt] at h
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [eq_div_iff hden |>.mpr h.symm, Rat.num_div_den]
/-- 归纳得所列各项子模条件。 -/ private theorem submodMembership_66 [CharZero K] (hz : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) (S : Set (ν → K))
    (hS : ∀ y ∈ S, ∀ l, y l ∈ z.A)
    {y : ν → K} (hy : y ∈ Submodule.span ℚ S) :
    (∀ l, y l ∈ z.A) ∧ z.val ∘ y ∈ Submodule.span ℚ ((fun x => z.val ∘ x) '' S) := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact ⟨hS x hx, Submodule.subset_span ⟨x, hx, rfl⟩⟩
  | zero =>
    refine ⟨fun _ => zero_mem _, ?_⟩
    convert Submodule.zero_mem _ using 1
    funext l
    simp only [Function.comp_apply, Pi.zero_apply]
    rw [pointEq z (zero_mem _)]
    exact map_zero z.φ
  | add x y _ _ hx hy =>
    refine ⟨fun l => add_mem (hx.1 l) (hy.1 l), ?_⟩
    convert Submodule.add_mem _ hx.2 hy.2 using 1
    funext l
    simp only [Function.comp_apply, Pi.add_apply]
    exact pointValueAdd z (hx.1 l) (hy.1 l)
  | smul q x _ hx =>
    obtain ⟨hq, polynomialAeval_26⟩ := rEq_5 z hz q
    refine ⟨fun l => ?_, ?_⟩
    · rw [Pi.smul_apply, Rat.smul_def]
      exact mul_mem hq (hx.1 l)
    · convert Submodule.smul_mem _ q hx.2 using 1
      funext l
      simp only [Function.comp_apply, Pi.smul_apply, Rat.smul_def, smul_eq_mul]
      rw [pointValueMul z hq (hx.1 l), polynomialAeval_26]
/-- 证明所列各项子模条件。 -/ private theorem foldrLeSubmod {κ : Type} [CharZero K] [Fintype κ] (hz : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z)
    (u w : κ → Derivation ℚ K K) (F : Matrix κ κ ℚ) (hu : ∀ i, u i = ∑ b, F i b • w b) (Ψ : ν → K)
    (k : ℕ)
    (hA : ∀ ℓ : List κ, ℓ.length < k → ∀ l, foldrAux_4 w ℓ (Ψ l) ∈ z.A) :
    (∀ ℓ : List κ, ℓ.length < k → ∀ l, foldrAux_4 u ℓ (Ψ l) ∈ z.A) ∧
      Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length < k ∧ x = z.val ∘ foldrAux_4 u ℓ ∘ Ψ} ≤
        Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length < k ∧ x = z.val ∘ foldrAux_4 w ℓ ∘ Ψ} := by
  have hS : ∀ y ∈ {y | ∃ hMap_8 : List κ, hMap_8.length < k ∧ y = foldrAux_4 w hMap_8 ∘ Ψ}, ∀ l, y l ∈ z.A := by
    rintro _ ⟨hMap_8, hDecEq, rfl⟩ l
    exact hA hMap_8 hDecEq l
  have hmem : ∀ ℓ : List κ, ℓ.length < k →
      foldrAux_4 u ℓ ∘ Ψ ∈
        Submodule.span ℚ {y | ∃ hMap_8 : List κ, hMap_8.length < k ∧ y = foldrAux_4 w hMap_8 ∘ Ψ} :=
    fun ℓ hℓ => Submodule.span_mono (fun y hy => by
      obtain ⟨hMap_8, h, hy⟩ := hy
      exact ⟨hMap_8, h ▸ hℓ, hy⟩) (foldrMemSubmod_2 u w F hu Ψ ℓ)
  refine ⟨fun ℓ hℓ l => (submodMembership_66 z hz _ hS (hmem ℓ hℓ)).1 l, ?_⟩
  rw [Submodule.span_le]
  rintro _ ⟨ℓ, hℓ, rfl⟩
  refine Submodule.span_mono ?_ (submodMembership_66 z hz _ hS (hmem ℓ hℓ)).2
  rintro _ ⟨y, ⟨hMap_8, hDecEq, rfl⟩, rfl⟩
  exact ⟨hMap_8, hDecEq, rfl⟩
end Values
/-- 估计 (m - j₀ ^ card κ) * j₀ 的上界。 -/ private theorem cardLeSum_4 {κ : Type} [Fintype κ] {m : ℕ} (t : Fin m → List κ)
    (ht : ∀ i k, (t i).Perm (t k) → i = k) (j₀ : ℕ) :
    (m - j₀ ^ card κ) * j₀ ≤ ∑ i, (t i).length := by
  classical
  have hS : (Finset.univ.filter fun i => (t i).length < j₀).card ≤ j₀ ^ card κ := by
    have hcard : (Fintype.piFinset fun _ : κ => Finset.range j₀).card = j₀ ^ card κ := by simp
    rw [← hcard]
    refine Finset.card_le_card_of_injOn (fun i c => (t i).count c) ?_ ?_
    · intro i hi
      have hi' := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      exact fun c => Finset.mem_range.2 (List.count_le_length.trans_lt hi')
    · intro i _ k _ hik
      exact ht i k (List.perm_iff_count.2 fun c => congrFun hik c)
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun i => (t i).length < j₀)
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  have h1 : (Finset.univ.filter fun i => ¬ (t i).length < j₀).card • j₀ ≤
      ∑ i ∈ Finset.univ.filter (fun i => ¬ (t i).length < j₀), (t i).length :=
    Finset.card_nsmul_le_sum _ _ _ fun i hi => by simpa using (Finset.mem_filter.1 hi).2
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ (t i).length < j₀), (t i).length ≤
      ∑ i, (t i).length :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
  rw [smul_eq_mul] at h1
  calc (m - j₀ ^ card κ) * j₀ ≤ (Finset.univ.filter fun i => ¬ (t i).length < j₀).card * j₀ :=
        Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := h1.trans h2
/-- 证明条件 SubmodCondCond_42。 -/ theorem hcommHball : SubmodCondCond_42 := by
  intro logHeightAux_9 hFLeM_2 𝒢 j ι κ ν _ _ _ _ f v Ψ ε hf hΨ hC hε hcomm hψ hSB
  obtain ⟨E, hE, hball⟩ := hSB
  obtain ⟨eQImpl, hAddEquivEq⟩ : ∃ eQImpl : κ → Derivation ℚ 𝒢.K 𝒢.K, ∀ i, eQImpl i = ∑ b, E i b • v b :=
    ⟨_, fun _ => rfl⟩
  have hcast : (fun i => ∑ b, (E i b : 𝒢.K) • v b) = eQImpl := by
    funext i
    rw [hAddEquivEq]
    refine Finset.sum_congr rfl fun b _ => ?_
    ext y
    simp [Derivation.smul_apply, Rat.smul_def]
  have hinv : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul E (isUnit_iff_ne_zero.2 hE)
  have hdescAux_2 : ∀ b, v b = ∑ i, E⁻¹ b i • eQImpl i := by
    intro b
    simp only [hAddEquivEq, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, hinv, Matrix.one_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hS : ∀ k ≤ j + 1, 𝒢.submodAux_206 v Ψ k =
      Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length < k ∧ x = 𝒢.z.val ∘ foldrAux_4 eQImpl ℓ ∘ Ψ} := by
    intro k hk
    have hCoefEqSumNonneg : ∀ ℓ : List κ, ℓ.length < k → ∀ l, foldrAux_4 v ℓ (Ψ l) ∈ 𝒢.z.A :=
      fun ℓ h l => hΨ ℓ (by omega) l
    have h1 := foldrLeSubmod 𝒢.z 𝒢.isLocal eQImpl v E hAddEquivEq Ψ k hCoefEqSumNonneg
    have h2 := (foldrLeSubmod 𝒢.z 𝒢.isLocal v eQImpl E⁻¹ hdescAux_2 Ψ k h1.1).2
    exact le_antisymm h2 h1.2
  have himgAux : ∀ k, (fun ℓ : List κ => 𝒢.z.val ∘ foldrAux_4 eQImpl ℓ ∘ Ψ) '' {t' | t'.length < k} =
      {y | ∃ ℓ : List κ, ℓ.length < k ∧ y = 𝒢.z.val ∘ foldrAux_4 eQImpl ℓ ∘ Ψ} := by
    intro k
    ext y
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨ℓ, hℓ, rfl⟩
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨ℓ, hℓ, rfl⟩
  have hν : 0 < card ν := by
    rcases isEmpty_or_nonempty ν with h | h
    · exact absurd (funext fun l => isEmptyElim l) hψ
    · exact Fintype.card_pos
  have hδ : (0 : ℝ) < card ν * ε := mul_pos (by exact_mod_cast hν) hε
  obtain ⟨m, t, -, hli, hspanA, hminAux⟩ := hFLeM_2 ν (List κ) (fun ℓ => 𝒢.z.val ∘ foldrAux_4 eQImpl ℓ ∘ Ψ)
    List.length (j + 1) (𝒢.z.val ∘ Ψ) (card ν * ε) hψ hδ (fun w M hM ℓ hℓ => by
      obtain ⟨y, hy, hyb⟩ := logHeightAux_9 𝒢 j ι κ ν f v Ψ E w ε M hf hΨ hC hε.le (hball w) hM ℓ (by omega)
      rw [hcast, hS _ (by omega), ← himgAux] at hy
      exact ⟨y, hy, hyb⟩)
  have hspan' : Submodule.span ℚ (Set.range ((fun ℓ => 𝒢.z.val ∘ foldrAux_4 eQImpl ℓ ∘ Ψ) ∘ t)) =
      𝒢.submodAux_206 v Ψ (j + 1) := by
    rw [hspanA, himgAux, hS _ le_rfl]
  have hm : Module.finrank ℚ (𝒢.submodAux_206 v Ψ (j + 1)) = m := by
    rw [← hspan', finrank_span_eq_card hli, Fintype.card_fin]
  have hHcommEq : ∀ a b g, eQImpl a (eQImpl b g) = eQImpl b (eQImpl a g) := derivationCommutatorApplyEq_4 eQImpl v E hAddEquivEq hcomm
  have ht : ∀ i k, (t i).Perm (t k) → i = k := by
    intro i k hik
    refine hli.injective ?_
    funext l
    simp only [Function.comp_apply]
    rw [foldrEq_31 eQImpl hHcommEq hik]
  dsimp only
  rw [hm]
  exact ⟨∑ i, (t i).length, cardLeSum_4 t ht, m,
    Matrix.of ((fun ℓ => 𝒢.z.val ∘ foldrAux_4 eQImpl ℓ ∘ Ψ) ∘ t), hli, hspan', hminAux⟩
end Arithmetic.V.SharpForm
end
end

end

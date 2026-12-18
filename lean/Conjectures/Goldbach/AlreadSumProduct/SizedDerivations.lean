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

/-! 追踪导子及其李括号的规模。 -/

/- P.M67838 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc
open Fintype (card)
/-- 汇集 rank、submodSpanAux_26 等数据。 -/ structure CharZeroDerivationRankGermData {K κ : Type} [Field K] [CharZero K] [Fintype κ] {r c : ℕ} (f g : κ → K)
    (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ K K) : Prop where
  rank : r < card κ ∧ c + 2 ≤ 2 * card κ
  submodSpanAux_26 : ArithCond_18 (Submodule.span K (Set.range b))
  hSubmodGtInl : ArithCond_18 (Submodule.span K (Set.range fun a => b (.inl (.inl a))))
  kernel : ∀ x, aevalAux_2 f g (b (.inl x)) = 0
  ne_zero : aevalAux_2 f g (b (.inr ())) ≠ 0
  radical : ∀ a x, aevalAux_2 f g ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0
  matNeZero3 : (Matrix.of fun a a' => aevalAux_2 f g ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0
/-- 规定所列情形至少成立一种。 -/ def RangeCond_8 (R : ℕ) {K ι κ : Type} [Field K] [Fintype κ] (f : ι → K) (γ : κ → K) : Prop :=
  ∀ (l : κ) (e : κ → ℤ), (∀ i, |e i| ≤ R) → ∑ i, e i * (γ i / γ l) = 0 ∨ ∑ i, e i * (γ i / γ l) ∈ Set.range f
/-- 要求存在满足所列约束的 n。 -/ def EtaleCoordinatesDerivationCond_4 : Prop := ∀ (𝒢 𝒢' : Germ ℚ) (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (X L : ℕ) (κ β : Type) [Fintype κ] [Fintype β]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 2 ≤ X → 𝒢.Eval2 X L v u →
    ∃ (n : ℕ) (v' : κ ⊕ Fin n → Derivation ℚ 𝒢'.K 𝒢'.K) (u' : β → Derivation ℚ 𝒢'.K 𝒢'.K), 𝒢'.Eval2 X L v' u' ∧
      (∀ x, (∀ i, v' (.inl i) (ε.j x) = ε.j (v i x)) ∧ (∀ i, v' (.inr i) (ε.j x) = 0) ∧ ∀ i, u' i (ε.j x) = ε.j (u i x)) ∧
      (ArithCond_18 (Submodule.span 𝒢.K (Set.range v)) → ArithCond_18 (Submodule.span 𝒢'.K (Set.range v')))
/-- 要求存在 r 等，使所列约束同时成立。 -/ def GermDerivationCond_11 : Prop := ∀ (𝒢 : Germ ℚ) (a X L : ℕ) (κ μ : Type) [Fintype κ] [Fintype μ] (f g : κ → 𝒢.K)
  (v : μ → Derivation ℚ 𝒢.K 𝒢.K), let W := Submodule.span 𝒢.K (Set.range v)
  𝒢.MidMask a X L 4 → 𝒢.NormalizedUnitProximity a X L f → (∀ i, 𝒢.CoeffEvalH X L (g i)) → 𝒢.LeadInlCarrier X L v → ArithCond_18 W → (∃ i, g i = 1) →
  (∀ y : κ → 𝒢.K, ∃ d ∈ W, ∀ i, d (f i) / f i = y i) → (∀ d ∈ W, (∀ i, d (f i) / f i = 0 ∧ d (g i) = 0) → d = 0) →
    ∃ (r c : ℕ) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.LeadInlCarrier X (L + dimA a 4) b ∧
      Submodule.span 𝒢.K (Set.range b) = W ∧ CharZeroDerivationRankGermData f g b
/-- 规定 elimPadicNorm 的适用条件。 -/ def PrimesCoeffCondCond : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (w : Option Nat.Primes) (R : ℕ) (x u u' : ι → ℚ)
  (I : κ → ι) (g y y' : κ → ℚ), 0 < R → (∀ l, x l ≠ 0) → CoeffCond_6 w 1 x u → CoeffCond_6 w 1 x u' → (∀ i, elimPadicNorm w (g i) ≤ 1) →
  ∑ i, g i * (u (I i) / x (I i)) = 0 → ∑ i, g i * (u' (I i) / x (I i)) = 0 →
  (∀ e : κ → ℤ, (∀ i, |e i| ≤ R) → (∑ i, e i * y i = 0 ∧ ∑ i, e i * y' i = 0) ∨
    ∃ l, x l = ∑ i, e i * g i ∧ u l = ∑ i, e i * y i ∧ u' l = ∑ i, e i * y' i) →
    elimPadicNorm w (∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i)))) ≤
      w.elim (2 * card κ : ℝ) fun q => if ∀ i, |padicValRat q (x (I i))| ≤ R then 1 else ((q : ℕ) : ℝ)
/-- 规定 ComputableFactorialCond 的适用条件。 -/ def EtaleCoordinatesPrimesCond_5 : Prop := ∀ (𝒢 : Germ ℚ) (a X L R r c : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : ι → 𝒢.K)
  (f₀ g₀ : κ → 𝒢.K) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K) (ϑ : ℚ) (Λ : ℝ) (S : Finset Nat.Primes),
  𝒢.MidMask a X L 4 → 𝒢.NormalizedUnitProximity a X L f → 𝒢.NormalizedUnitProximity a X L f₀ → (∀ i, 𝒢.CoeffEvalH X L (g₀ i)) → 𝒢.LeadInlCarrier X L b →
  LinearIndependent ℚ (𝒢.mvPIffEval b f).row → CharZeroDerivationRankGermData f₀ g₀ b → ϑ ≠ 0 → 0 < R →
  PolyNatDegreeCond_2 (𝒢.z.val ∘ f) (𝒢.mvPIffEval b f) (Real.exp (-Λ)) (fun x => ϑ * 𝒢.z.val (aevalAux_2 f₀ g₀ (b x))) →
  (∀ w, ∃ (I : κ → ι) (γ : κ → 𝒢.K), (∀ x, aevalAux_2 (f ∘ I) γ (b x) = aevalAux_2 f₀ g₀ (b x)) ∧ RangeCond_8 R f γ ∧
    ∀ i, 𝒢.CoeffEvalH X L (γ i) ∧ (elimPadicNorm w (ϑ * 𝒢.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
      ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢.z.val (f (I i)))| ≤ R) →
    ComputableFactorialCond (𝒢.z.val ∘ f) (𝒢.mvPIffEval (b ∘ .inl ∘ .inl) f) (𝒢.mvPIffEval (Sum.elim (b ∘ .inl ∘ .inr) (b ∘ .inr)) f)
      ((c / 2 + 1) * Λ - c / 2 * ∑ q ∈ S, Real.log (q : ℕ) - 9 * (a + 1) ^ 2)
/-- 要求存在满足所列约束的 n。 -/ def GermDerivationCond_7 : Prop := ∀ (𝒢 : Germ ℚ) (a X L R : ℕ) (h : ℝ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (g : κ → 𝒢.K), let x := 𝒢.z.val ∘ f; let V := 𝒢.mvPIffEval v f
  𝒢.MidMask a X L 4 → R ≤ a → 𝒢.NormalizedUnitProximity a X L f → 𝒢.LeadInlCarrier X L v → (∀ i, 𝒢.CoeffEvalH X L (g i)) →
  (∀ I, (matrixAux_80 x V I).det ≠ 0 → logHeight ((matrixAux_80 x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g)) ≤ h) →
    ∃ (n : ℕ) (f' : Fin n → 𝒢.K), 𝒢.NormalizedUnitProximity (card κ * (card ι * (2 * R + 1)) ^ card κ) X (L + dimA a 4) f' ∧
      (∀ k, logHeight₁ (𝒢.z.val (f' k)) ≤ h + card κ * R) ∧ ∀ I, (matrixAux_80 x V I).det ≠ 0 → ∃ γ : κ → 𝒢.K,
        (∀ i, 𝒢.CoeffEvalH X (L + dimA a 4) (γ i)) ∧ 𝒢.z.val ∘ γ = (matrixAux_80 x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
          (∀ i, aevalAux_2 (f ∘ I) γ (v i) = g i) ∧ RangeCond_8 R f' γ
/-- 规定条件 EtaleCoordinatesDerivationCond_4。 -/ def LiftCond_16 : Prop := CharZeroGermCond → GermSizeCond → EtaleCoordinatesDerivationCond_4
/-- 规定条件 GermDerivationCond_11。 -/ def ArithCond_122 : Prop := CharZeroDerivationCond_3 → CharZeroSubmodCond_3 → CharZeroGermCond → PrimeCharPCond_4 → GermDerivationCond_11
/-- 规定条件 PrimesCoeffCondCond。 -/ def MatrixCondCond_14 : Prop := ModularFormHeights.NumFieldPlaceCond → PrimesMatrixCond_2 → PrimesCoeffCondCond
/-- 规定条件 EtaleCoordinatesPrimesCond_5。 -/ def LiftBoundCondCond_2 : Prop := CharZeroDerivationCond_3 → ModularFormHeights.NumFieldPlaceCond → MatrixLinearIndependentCond_4 → MatrixPrimesCond_2 → CharZeroGermCond → PrimeCharPCond_4 →
  PrimesCoeffCondCond → EtaleCoordinatesPrimesCond_5
/-- 规定条件 GermDerivationCond_7。 -/ def MatrixCondCond_13 : Prop := CharZeroGermCond → CharZeroGermCond_2 → GermDerivationCond_7
/-- 规定条件 GermDerivationCond_3。 -/ def MatrixCondCond_5 : Prop := ModularFormHeights.NumFieldPlaceCond → PrimesMatrixCond_2 → CharZeroValSubringCond_7 → MatrixCond_19 → MatrixLinearIndependentCond_4 → MatrixExpCond_3 → PrimesPadicValRatCond →
  CharZeroGermCond → PrimeCharPCond_4 → GermSizeCond → EtaleCoordinatesCardCond → MatFld → CharZeroGermCond_2 → EtaleCoordinatesDerivationCond_4 → GermDerivationCond_11 →
  EtaleCoordinatesPrimesCond_5 → GermDerivationCond_7 → GermDerivationCond_3
end Arithmetic.V.SharpForm
end
end

/- P.M20204 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.SizedCommutatorApplyTheory
/-- 证明 dimA a 0 = 1。 -/ theorem dimEqOne (a : ℕ) : dimA a 0 = 1 := by simp [dimA]
/-- 证明 dimA a (k + 1) = 1000 * (a + 1) * dimA a k。 -/ theorem dimEq_5 (a k : ℕ) : dimA a (k + 1) = 1000 * (a + 1) * dimA a k := by
  simp only [dimA, pow_succ']
/-- 证明 1 ≤ dimA a k。 -/ theorem oneLeLog_3 (a k : ℕ) : 1 ≤ dimA a k := Nat.one_le_pow _ _ (by omega)
/-- 证明 dimA a k 为正。 -/ theorem dimPos (a k : ℕ) : 0 < dimA a k := oneLeLog_3 a k
/-- 证明 dimA a k ≤ dimA a k'。 -/ theorem dimBound_2 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : dimA a k ≤ dimA a k' :=
  Nat.pow_le_pow_right (by omega) h
/-- 证明 dimA a k ≤ dimA a' k。 -/ theorem dimBound_10 {a a' : ℕ} (k : ℕ) (h : a ≤ a') : dimA a k ≤ dimA a' k :=
  Nat.pow_le_pow_left (by omega) k
/-- 证明 dimA a k ≤ dimA a' k'。 -/ theorem dimBound_8 {a a' k k' : ℕ} (ha : a ≤ a') (hk : k ≤ k') : dimA a k ≤ dimA a' k' :=
  (dimBound_10 k ha).trans (dimBound_2 a' hk)
/-- 证明 dimA a (j + k) = dimA a j * dimA a k。 -/ theorem dimEq_6 (a j k : ℕ) : dimA a (j + k) = dimA a j * dimA a k := pow_add _ _ _
/-- 证明 k ≤ dimA a k。 -/ theorem kLeDim (a k : ℕ) : k ≤ dimA a k :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) k)
/-- 证明 a ≤ dimA a k。 -/ theorem aLeDim {a k : ℕ} (hk : 1 ≤ k) : a ≤ dimA a k := by
  have h1 : a ≤ dimA a 1 := by simp only [dimA, pow_one]; omega
  exact h1.trans (dimBound_2 a hk)
/-- 估计 dimA a j + dimA a k 的上界。 -/ theorem dimBound_12 (a j k : ℕ) : dimA a j + dimA a k ≤ dimA a (max j k + 1) := by
  have hj := dimBound_2 a (le_max_left j k)
  have hk := dimBound_2 a (le_max_right j k)
  rw [dimEq_5]
  have : 2 * dimA a (max j k) ≤ 1000 * (a + 1) * dimA a (max j k) := Nat.mul_le_mul_right _ (by omega)
  omega
/-- 证明 size L ≤ size L'。 -/ theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
/-- 证明 2 ≤ size L。 -/ theorem sizeBound_4P2377 (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)
open MvPolynomial
section Sized
variable {X X' L L' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {f : K}
/-- 证明所给表示的规模界。 -/ theorem sizedAux (hX : 1 ≤ X) (ec2 : X ≤ X') (hL : L ≤ L') (h : Sized X L y f) : Sized X' L' y f := by
  obtain ⟨P, hP, hS, he⟩ := h
  obtain ⟨hd, hn⟩ := hS
  refine ⟨P, hP, ⟨hd.trans (sizeBound_2 hL), hn.trans ?_⟩, he⟩
  exact (Nat.pow_le_pow_left ec2 _).trans (Nat.pow_le_pow_right (hX.trans ec2) (sizeBound_2 hL))
/-- 证明所给表示的规模界。 -/ theorem sizedMvPoly (hX : 1 ≤ X) : Sized X L y (0 : K) := by
  refine ⟨MvPolynomial.X none, X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [totalDegree_X]
    exact (by norm_num : 1 ≤ 2).trans (sizeBound_4P2377 L)
  · classical
    simp [Arithmetic.submoduleMatrix.NumberFieldSide.supportCoeff, support_X, coeff_X]
    exact Nat.one_le_pow _ _ hX
/-- 证明所给表示的规模界。 -/ theorem sizedAux_26 (hX : 2 ≤ X) : Sized X L y (1 : K) := by
  classical
  have hNeA : (Finsupp.single none 1 : Option σ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  refine ⟨MvPolynomial.X none - 1, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp at this
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    exact (by norm_num : max 1 0 ≤ 2).trans (sizeBound_4P2377 L)
  · have hs : (MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
      intro m hm
      rw [mem_support_iff, coeff_sub, coeff_X, coeff_one] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hc
      push Not at hc
      simp [Ne.symm hc.1, Ne.symm hc.2] at hm
    calc Arithmetic.submoduleMatrix.NumberFieldSide.supportCoeff (MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ)
        ≤ ∑ m ∈ {Finsupp.single none 1, 0}, ((MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ).coeff m).natAbs :=
          Finset.sum_le_sum_of_subset hs
      _ = 2 := by
          rw [Finset.sum_pair hNeA]
          simp [coeff_X, coeff_one, hNeA, hNeA.symm]
      _ ≤ X := hX
      _ ≤ X ^ size L := Nat.le_self_pow (by have := sizeBound_4P2377 L; omega) X
end Sized
variable {F : Type} [Field F] {𝒢 : Germ F} {X X' L L' a a' : ℕ}
/-- 证明函数属于指定子环且规模受控。 -/ theorem coeffCondEq (hX : 1 ≤ X) : 𝒢.CoeffEvalH X L 0 := ⟨𝒢.z.A.zero_mem, sizedMvPoly hX⟩
/-- 证明函数属于指定子环且规模受控。 -/ theorem matrixEqOne_12 (hX : 2 ≤ X) : 𝒢.CoeffEvalH X L 1 := ⟨𝒢.z.A.one_mem, sizedAux_26 hX⟩
/-- 证明函数属于指定子环且规模受控。 -/ theorem sizedAux_2 (hX : 1 ≤ X) (ec2 : X ≤ X') (hL : L ≤ L') {f : 𝒢.K} (h : 𝒢.CoeffEvalH X L f) : 𝒢.CoeffEvalH X' L' f :=
  ⟨h.1, sizedAux hX ec2 hL h.2⟩
/-- 证明条件 𝒢.LeadInlCarrier X' L' v。 -/ theorem sizedAux_5 (hX : 1 ≤ X) (ec2 : X ≤ X') (hL : L ≤ L') {κ : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K}
    (h : 𝒢.LeadInlCarrier X L v) : 𝒢.LeadInlCarrier X' L' v :=
  ⟨h.1, fun b i => sizedAux_2 hX ec2 hL (h.2 b i)⟩
/-- 证明条件 𝒢.LeadInlCarrier X L (v ∘ e)。 -/ theorem arithmeticAux_89 {κ κ' : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (h : 𝒢.LeadInlCarrier X L v) (e : κ' → κ)
    (he : Function.Injective e) : 𝒢.LeadInlCarrier X L (v ∘ e) :=
  ⟨h.1.comp e he, fun b i => h.2 (e b) i⟩
/-- 证明条件 𝒢.NormalizedUnitProximity a' X' L' f。 -/ theorem lenAux_2 (hX : 1 ≤ X) (ha : a ≤ a') (ec2 : X ≤ X') (hL : L ≤ L') {ι : Type} [Fintype ι] {f : ι → 𝒢.K}
    (h : 𝒢.NormalizedUnitProximity a X L f) : 𝒢.NormalizedUnitProximity a' X' L' f :=
  ⟨h.1.trans ha, fun l => ⟨sizedAux_2 hX ec2 hL (h.2 l).1, (h.2 l).2⟩⟩
/-- 证明条件 𝒢.GenElim a X' L' J f。 -/ theorem monotoneGtPow_3 {𝒢 : Germ ℚ} (hX : 1 ≤ X) (ec2 : X ≤ X') (hL : L ≤ L') {J : ℝ} {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (h : 𝒢.GenElim a X L J f) : 𝒢.GenElim a X' L' J f :=
  ⟨lenAux_2 hX le_rfl ec2 hL h.1, h.2⟩
/-- 证明条件 𝒢.GenElim a' X L J f。 -/ theorem mulLeMulOfNonnegRight_9 {𝒢 : Germ ℚ} (ha : a ≤ a') {J : ℝ} (hJA : 0 ≤ J) {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (h : 𝒢.GenElim a X L J f) : 𝒢.GenElim a' X L J f :=
  ⟨⟨h.1.1.trans ha, h.1.2⟩, h.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hJA)⟩
section Laws
variable [CharZero F]
/-- 证明 d = 0。 -/ theorem dEqZero (hR : CharZeroGermCond) (𝒢 : Germ F) (d : Derivation ℚ 𝒢.K 𝒢.K) (h : ∀ i, d (𝒢.T i) = 0) :
    d = 0 := by
  rw [(hR F 𝒢 0 0 0).2.2.1 d]
  simp [h]
/-- 证明 d = d'。 -/ theorem dEq_14 (hR : CharZeroGermCond) (𝒢 : Germ F) {d d' : Derivation ℚ 𝒢.K 𝒢.K} (h : ∀ i, d (𝒢.T i) = d' (𝒢.T i)) :
    d = d' :=
  sub_eq_zero.1 (dEqZero hR 𝒢 _ fun i => by simp [h i])
/-- 证明 ⁅𝒢.D i, 𝒢.D j⁆ = 0。 -/ theorem valueEqZero_960 (hR : CharZeroGermCond) (𝒢 : Germ F) (i j : Fin 𝒢.s) : ⁅𝒢.D i, 𝒢.D j⁆ = 0 :=
  dEqZero hR 𝒢 _ fun k => by
    rw [Derivation.commutator_apply, 𝒢.dual, 𝒢.dual]
    split_ifs <;> simp
/-- 证明函数属于指定子环且规模受控。 -/ theorem arithmeticAux_352 (hR : CharZeroGermCond) (𝒢 : Germ F) (hX : 2 ≤ X) (i : Fin 𝒢.s) : 𝒢.CoeffEvalH X L (𝒢.T i) :=
  ((hR F 𝒢 0 X L).2.1 hX).2 i
/-- 证明条件 𝒢.LeadInlCarrier X L 𝒢.D。 -/ theorem lawsAux (hR : CharZeroGermCond) (𝒢 : Germ F) (hX : 2 ≤ X) : 𝒢.LeadInlCarrier X L 𝒢.D :=
  ((hR F 𝒢 0 X L).2.1 hX).1
end Laws
end Arithmetic.V.SharpForm.SizedCommutatorApplyTheory
end
end

/- P.M87022 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.MatrixCondCond_5
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc
open Fintype (card)
section Values
variable {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F)
/-- 证明 z.val x = z.φ ⟨x, hx⟩。 -/ private theorem evalEqC {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [Arithmetic.V.PtA.val, hx]
/-- 证明 z.val (x + y) = z.val x + z.val y。 -/ theorem addNeRat {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [evalEqC z hx, evalEqC z hy, evalEqC z (add_mem hx hy), ← map_add]
  rfl
/-- 证明 z.val (x * y) = z.val x * z.val y。 -/ theorem algMap2 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [evalEqC z hx, evalEqC z hy, evalEqC z (mul_mem hx hy), ← map_mul]
  rfl
/-- 证明 z.val 0 = 0。 -/ private theorem valEqZero2 : z.val 0 = 0 := by
  rw [evalEqC z z.A.zero_mem]
  exact map_zero z.φ
/-- 证明 z.val 1 = 1。 -/ private theorem valEqOne : z.val 1 = 1 := by
  rw [evalEqC z z.A.one_mem]
  exact map_one z.φ
/-- 给出 z.val (∑ i ∈ s, x i) 的等价表达式。 -/ theorem algebraMapEqSum {σ : Type} (s : Finset σ) (x : σ → K) (hx : ∀ i ∈ s, x i ∈ z.A) :
    z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valEqZero2 z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      addNeRat z (hx i (Finset.mem_insert_self i s)) (z.A.sum_mem fun j hj => hx j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hx j (Finset.mem_insert_of_mem hj)]
/-- 证明 z.val x⁻¹ = (z.val x)⁻¹。 -/ theorem eqOrNeInvZeroEq {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h : z.val x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h (valEqZero2 z)
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← algMap2 z hx hx', mul_inv_cancel₀ hx0, valEqOne z]
end Values
/-- 证明 x / y ∈ 𝒢.z.A 等条件。 -/ private theorem mvPolyEq_17 (𝒢 : Germ ℚ) {x y : 𝒢.K} (hx : x ∈ 𝒢.z.A) (hy : y ∈ 𝒢.z.A) (h : 𝒢.z.val y ≠ 0) :
    x / y ∈ 𝒢.z.A ∧ 𝒢.z.val (x / y) = 𝒢.z.val x / 𝒢.z.val y := by
  have hy' := 𝒢.isLocal y hy h
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨mul_mem hx hy', by rw [algMap2 _ hx hy', eqOrNeInvZeroEq _ hy hy' h]⟩
/-- 给出 (∑ k ∈ s, c k • w k) x 的等价表达式。 -/ private theorem finset_sum_derivation_apply {K σ : Type} [Field K] [CharZero K] (s : Finset σ) (c : σ → K)
    (w : σ → Derivation ℚ K K) (x : K) : (∑ k ∈ s, c k • w k) x = ∑ k ∈ s, c k * w k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]
variable {𝒢 𝒢' : Germ ℚ} (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢')
/-- 证明 ε.j y ∈ 𝒢'.z.A 等条件。 -/ theorem arithmeticMem_4 {y : 𝒢.K} (hy : y ∈ 𝒢.z.A) : ε.j y ∈ 𝒢'.z.A ∧ 𝒢'.z.val (ε.j y) = 𝒢.z.val y := by
  obtain ⟨h₁, h₂⟩ := ε.val y hy
  exact ⟨h₁, by simpa using h₂⟩
variable {a X L r : ℕ} {ι : Type} [Fintype ι] {n : ℕ} (f : ι → 𝒢.K) (I : Fin r → ι) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K)
  (v' : Fin r ⊕ Fin n → Derivation ℚ 𝒢'.K 𝒢'.K)
/-- 证明 v k (f l) / f l ∈ 𝒢.z.A 等条件。 -/ private theorem arithmeticMem_2 (injectiveAlgebraMap_25 : CharZeroGermCond) (hR : 𝒢.MidMask a X L 2) (hvAux : 𝒢.LeadInlCarrier X L v) (hf : 𝒢.NormalizedUnitProximity a X L f)
    (k : Fin r) (l : ι) :
    v k (f l) / f l ∈ 𝒢.z.A ∧ 𝒢.z.val (v k (f l) / f l) = 𝒢.z.val (v k (f l)) / 𝒢.z.val (f l) :=
  mvPolyEq_17 𝒢 ((injectiveAlgebraMap_25 ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (v k) hR (hf.2 l).1 (hvAux.2 k)).1 (hf.2 l).1.1 (hf.2 l).2
omit [Fintype ι] in
/-- 由外延性得含矩阵的等式。 -/ private theorem matrixEqMapMatrix_2 (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) :
    (Matrix.of fun k b => v' (.inl k) (ε.j (f (I b))) / ε.j (f (I b))) =
      ε.j.mapMatrix (Matrix.of fun k b => v k (f (I b)) / f (I b)) := by
  ext k b
  simp [hlift, map_div₀]
/-- 证明左端非零。 -/ private theorem matrixNeZero_87 (injectiveAlgebraMap_25 : CharZeroGermCond) (hR : 𝒢.MidMask a X L 2) (hvAux : 𝒢.LeadInlCarrier X L v)
    (hf : 𝒢.NormalizedUnitProximity a X L f) (hdetAux : (matrixAux_80 (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) I).det ≠ 0) :
    (Matrix.of fun k b => v k (f (I b)) / f (I b)).det ≠ 0 := by
  have hm := fun k b => arithmeticMem_2 f v injectiveAlgebraMap_25 hR hvAux hf k (I b)
  let N : Matrix (Fin r) (Fin r) 𝒢.z.A := Matrix.of fun k b => ⟨_, (hm k b).1⟩
  have h₁ : (Matrix.of fun k b => v k (f (I b)) / f (I b)) = 𝒢.z.A.subtype.mapMatrix N := by
    ext k b
    rfl
  have h₂ : matrixAux_80 (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) I = 𝒢.z.φ.mapMatrix N := by
    ext k b
    simp only [matrixAux_80, Germ.mvPIffEval, Matrix.of_apply, Function.comp_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, N]
    rw [← evalEqC _ (hm k b).1]
    exact (hm k b).2.symm
  intro h₀
  rw [h₁, ← RingHom.map_det] at h₀
  have hN : N.det = 0 := by simpa using h₀
  apply hdetAux
  rw [h₂, ← RingHom.map_det, hN, map_zero]
/-- 证明左端非零。 -/ theorem matrixNeZero_85 (injectiveAlgebraMap_25 : CharZeroGermCond) (hR : 𝒢.MidMask a X L 2) (hvAux : 𝒢.LeadInlCarrier X L v) (hf : 𝒢.NormalizedUnitProximity a X L f)
    (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) (hdetAux : (matrixAux_80 (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) I).det ≠ 0) :
    (Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b))).det ≠ 0 := by
  rw [matrixEqMapMatrix_2 ε f I v v' hlift, ← RingHom.map_det]
  exact (map_ne_zero ε.j).2 (matrixNeZero_87 f I v injectiveAlgebraMap_25 hR hvAux hf hdetAux)
omit [Fintype ι] in
/-- 给出 aevalAux_2 的计算公式。 -/ private theorem aevalEqMatrix_7 (g : Fin r → 𝒢'.K) (k : Fin r) :
    aevalAux_2 (ε.j ∘ f ∘ I) g (v' (.inl k)) =
      ((Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b))) *ᵥ g) k := by
  simp only [aevalAux_2, Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _
/-- 证明所列各项多项式取值条件。 -/ theorem aevalEqMatrix_4 (injectiveAlgebraMap_25 : CharZeroGermCond) (hR : 𝒢.MidMask a X L 2) (hvAux : 𝒢.LeadInlCarrier X L v) (hf : 𝒢.NormalizedUnitProximity a X L f)
    (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) (g : Fin r → 𝒢'.K) (hg : ∀ b, g b ∈ 𝒢'.z.A) (a : Fin r) :
    aevalAux_2 (ε.j ∘ f ∘ I) g (v' (.inl a)) ∈ 𝒢'.z.A ∧
      𝒢'.z.val (aevalAux_2 (ε.j ∘ f ∘ I) g (v' (.inl a))) =
        (matrixAux_80 (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) I *ᵥ (𝒢'.z.val ∘ g)) a := by
  have hm := fun b => arithmeticMem_2 f v injectiveAlgebraMap_25 hR hvAux hf a (I b)
  have heq : aevalAux_2 (ε.j ∘ f ∘ I) g (v' (.inl a)) = ∑ b, g b * ε.j (v a (f (I b)) / f (I b)) := by
    simp only [aevalAux_2, Function.comp_apply, hlift, map_div₀]
  have hmem : ∀ b ∈ Finset.univ, g b * ε.j (v a (f (I b)) / f (I b)) ∈ 𝒢'.z.A :=
    fun b _ => mul_mem (hg b) (arithmeticMem_4 ε (hm b).1).1
  rw [heq]
  refine ⟨𝒢'.z.A.sum_mem hmem, ?_⟩
  rw [algebraMapEqSum _ _ _ hmem]
  simp only [Matrix.mulVec, dotProduct, matrixAux_80, Germ.mvPIffEval, Matrix.of_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [algMap2 _ (hg b) (arithmeticMem_4 ε (hm b).1).1, (arithmeticMem_4 ε (hm b).1).2, (hm b).2, mul_comm]
/-- 选取满足所列约束的 d。 -/ theorem existsSubmodSpan_4 (injectiveAlgebraMap_25 : CharZeroGermCond) (hR : 𝒢.MidMask a X L 2) (hvAux : 𝒢.LeadInlCarrier X L v)
    (hf : 𝒢.NormalizedUnitProximity a X L f) (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y))
    (hdetAux : (matrixAux_80 (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) I).det ≠ 0) (y : Fin r → 𝒢'.K) :
    ∃ d ∈ Submodule.span 𝒢'.K (Set.range v'), ∀ i, d (ε.j (f (I i))) / ε.j (f (I i)) = y i := by
  set M := Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b)) with hM
  have hDiagonalEqDet : IsUnit M.det := isUnit_iff_ne_zero.2 (matrixNeZero_85 ε f I v v' injectiveAlgebraMap_25 hR hvAux hf hlift hdetAux)
  set c := y ᵥ* M⁻¹
  refine ⟨∑ k, c k • v' (.inl k),
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), fun i => ?_⟩
  have hc : c ᵥ* M = y := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul M hDiagonalEqDet, Matrix.vecMul_one]
  rw [← hc, finset_sum_derivation_apply, Finset.sum_div]
  simp only [Matrix.vecMul, dotProduct, hM, Matrix.of_apply, mul_div_assoc]
/-- 证明 γ = g。 -/ theorem gEq_26 (injectiveAlgebraMap_25 : CharZeroGermCond) (hR : 𝒢.MidMask a X L 2) (hvAux : 𝒢.LeadInlCarrier X L v)
    (hf : 𝒢.NormalizedUnitProximity a X L f) (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y))
    (hdetAux : (matrixAux_80 (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) I).det ≠ 0) (γ g : Fin r → 𝒢'.K)
    (h : ∀ a, aevalAux_2 (ε.j ∘ f ∘ I) γ (v' (.inl a)) = aevalAux_2 (ε.j ∘ f ∘ I) g (v' (.inl a))) : γ = g := by
  set M := Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b)) with hM
  have hDiagonalEqDet : IsUnit M.det := isUnit_iff_ne_zero.2 (matrixNeZero_85 ε f I v v' injectiveAlgebraMap_25 hR hvAux hf hlift hdetAux)
  have hZAux : M *ᵥ γ = M *ᵥ g := funext fun k => by
    rw [hM, ← aevalEqMatrix_7 ε f I v', ← aevalEqMatrix_7 ε f I v', h k]
  calc γ = M⁻¹ *ᵥ (M *ᵥ γ) := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hDiagonalEqDet, Matrix.one_mulVec]
    _ = g := by rw [hZAux, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hDiagonalEqDet, Matrix.one_mulVec]
/-- 证明 d = 0。 -/ theorem dEqZero_14 (injectiveAlgebraMap_25 : CharZeroGermCond) (hR : 𝒢.MidMask a X L 2) (hvAux : 𝒢.LeadInlCarrier X L v)
    (hf : 𝒢.NormalizedUnitProximity a X L f) (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) (hnew : ∀ y i, v' (.inr i) (ε.j y) = 0)
    (hdetAux : (matrixAux_80 (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) I).det ≠ 0) {τ : Type} (c : τ → 𝒢'.K)
    (hc : ∀ k ∉ Set.range ε.e, 𝒢'.T k ∈ Set.range c) (d : Derivation ℚ 𝒢'.K 𝒢'.K)
    (hd : d ∈ Submodule.span 𝒢'.K (Set.range v')) (hdfImpl : ∀ i, d (ε.j (f (I i))) = 0) (hdc : ∀ i, d (c i) = 0) :
    d = 0 := by
  set M := Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b)) with hM
  have hDiagonalEqDet : IsUnit M.det := isUnit_iff_ne_zero.2 (matrixNeZero_85 ε f I v v' injectiveAlgebraMap_25 hR hvAux hf hlift hdetAux)
  obtain ⟨coef, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hd
  have happ : ∀ x : 𝒢.K, (∑ k, coef k • v' k) (ε.j x) = ∑ k, coef (.inl k) * v' (.inl k) (ε.j x) := by
    intro x
    rw [finset_sum_derivation_apply, Fintype.sum_sum_type]
    simp [hnew]
  have hzeroA : (coef ∘ Sum.inl) ᵥ* M = 0 := funext fun i => by
    simp only [Matrix.vecMul, dotProduct, hM, Matrix.of_apply, Function.comp_apply, Pi.zero_apply, ← mul_div_assoc,
      ← Finset.sum_div]
    rw [← happ, hdfImpl i, zero_div]
  have hinl : coef ∘ Sum.inl = 0 := by
    rw [← Matrix.vecMul_one (coef ∘ Sum.inl), ← Matrix.mul_nonsing_inv M hDiagonalEqDet, ← Matrix.vecMul_vecMul, hzeroA,
      Matrix.zero_vecMul]
  have hkill : ∀ x : 𝒢.K, (∑ k, coef k • v' k) (ε.j x) = 0 := by
    intro x
    rw [happ]
    exact Finset.sum_eq_zero fun k _ => by simp [show coef (.inl k) = 0 from congrFun hinl k]
  refine SizedCommutatorApplyTheory.dEqZero injectiveAlgebraMap_25 𝒢' _ fun k => ?_
  by_cases hk : k ∈ Set.range ε.e
  · obtain ⟨i, rfl⟩ := hk
    rw [ε.coord]
    exact hkill _
  · obtain ⟨t, ht⟩ := hc k hk
    rw [← ht]
    exact hdc t
section SubgroupCoreConditionCondition
variable {K κ : Type} [Field K] [CharZero K] [Fintype κ] (t g : κ → K)
/-- 给出 aevalAux_2 t g (x + y) 的等价表达式。 -/ private theorem aevalEq_415 (x y : Derivation ℚ K K) : aevalAux_2 t g (x + y) = aevalAux_2 t g x + aevalAux_2 t g y := by
  simp only [aevalAux_2, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]
/-- 给出 aevalAux_2 t g (c • x) 的等价表达式。 -/ private theorem aevalEq_287 (c : K) (x : Derivation ℚ K K) : aevalAux_2 t g (c • x) = c * aevalAux_2 t g x := by
  simp only [aevalAux_2, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
/-- 证明 aevalAux_2 t g 0 = 0。 -/ private theorem aevalEqZero_159 : aevalAux_2 t g 0 = 0 := by
  simp [aevalAux_2]
end SubgroupCoreConditionCondition
/-- 归纳得 aevalAux_2 t g d = aevalAux_2 t' g' d。 -/ theorem aevalEq_146 {K κ κ' μ : Type} [Field K] [CharZero K] [Fintype κ] [Fintype κ'] (t g : κ → K)
    (t' g' : κ' → K) (e : μ → Derivation ℚ K K) (h : ∀ m, aevalAux_2 t g (e m) = aevalAux_2 t' g' (e m))
    {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K (Set.range e)) : aevalAux_2 t g d = aevalAux_2 t' g' d := by
  induction hd using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact h m
  | zero => rw [aevalEqZero_159, aevalEqZero_159]
  | add x y _ _ hx hy => rw [aevalEq_415, aevalEq_415, hx, hy]
  | smul c x _ hx => rw [aevalEq_287, aevalEq_287, hx]
/-- 证明所列情形至少成立一种。 -/ theorem rangeMembership_18 {K ι κ : Type} [Field K] [Fintype κ] [DecidableEq κ] {R : ℕ} (hR : 0 < R)
    (f : ι → K) (γ : κ → K) (l : κ) (hl : γ l = 1) (h : RangeCond_8 R f γ) (i : κ) (hi : i ≠ l) :
    γ i ∈ Set.range f ∨ γ i + 1 ∈ Set.range f := by
  have h₁ := h l (fun j => if j = i then 1 else 0) fun j => by split_ifs <;> (simp; try omega)
  have h₂ := h l (fun j => (if j = i then 1 else 0) + if j = l then 1 else 0) fun j => by
    by_cases hji : j = i
    · subst hji
      simp [hi]
      omega
    · by_cases hjl : j = l <;> (simp [hji, hjl, Ne.symm hi]; try omega)
  simp only [hl, div_one, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Int.cast_add, add_mul, Finset.sum_add_distrib] at h₁ h₂
  rcases h₁ with h₁ | h₁
  · right
    rcases h₂ with h₂ | h₂
    · rw [h₁, zero_add] at h₂
      exact absurd h₂ one_ne_zero
    · exact h₂
  · exact Or.inl h₁
end Arithmetic.V.SharpForm.MatrixCondCond_5
end
end

/- P.M23312 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.MatrixCondCond_5
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc
open Fintype (card)
variable {ι : Type} [Fintype ι]
omit [Fintype ι] in
/-- 证明条件 ComputableFactorialCond x V U G'。 -/ theorem germAux_3 {κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ} {V : Matrix κ ι ℚ}
    {U : Matrix β ι ℚ} {G G' : ℝ} (h : ComputableFactorialCond x V U G) (hG : G' ≤ G) : ComputableFactorialCond x V U G' := by
  obtain ⟨o, ho, hG₀, hw⟩ := h
  exact ⟨o, ho, hG.trans hG₀, hw⟩
namespace VecMulInjectiveIffLinearTheory
/-- 给出 z.val (∑ i, p i * q i) 的等价表达式。 -/ theorem sumEq_42 {K F : Type} [Field K] [Field F] (z : PtA K F) {σ : Type} [Fintype σ] (p q : σ → K)
    (hp : ∀ i, p i ∈ z.A) (hq : ∀ i, q i ∈ z.A) :
    z.val (∑ i, p i * q i) = ∑ i, z.val (p i) * z.val (q i) := by
  have hmem : ∑ i, p i * q i ∈ z.A := z.A.sum_mem fun i _ => z.A.mul_mem (hp i) (hq i)
  have e : (⟨∑ i, p i * q i, hmem⟩ : z.A) = ∑ i, ⟨p i, hp i⟩ * ⟨q i, hq i⟩ := by
    ext
    simp
  have key : ∀ (y : K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => by simp [PtA.val, h]
  rw [key _ hmem, e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, key _ (hp i), key _ (hq i)]
/-- 证明 (∑ i ∈ t, d i) y = ∑ i ∈ t, d i y。 -/ theorem finset_sum_derivation_apply {K : Type} [Field K] [CharZero K] {σ : Type} (t : Finset σ) (d : σ → Derivation ℚ K K) (y : K) :
    (∑ i ∈ t, d i) y = ∑ i ∈ t, d i y := by
  have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K)) d t) y
  simp only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] at this
  exact this
/-- 证明向量族的线性无关性。 -/ theorem linearIndependentGtRow_4 (injectiveAlgebraMap_25 : CharZeroGermCond) {𝒢 : Germ ℚ} {κ : Type} [Fintype κ]
    {w : κ → Derivation ℚ 𝒢.K 𝒢.K} (hw : LinearIndependent 𝒢.K w) :
    LinearIndependent 𝒢.K (Matrix.of fun c i => w c (𝒢.T i)).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine Fintype.linearIndependent_iff.1 hw g (SizedCommutatorApplyTheory.dEqZero injectiveAlgebraMap_25 𝒢 _ fun j => ?_)
  have := congrFun hg j
  simpa [finset_sum_derivation_apply, Derivation.smul_apply, Finset.sum_apply] using this
omit [Fintype ι] in
/-- 给出 𝒢.mvPIffEval w f 的等价表达式。 -/ theorem matrixCons_3 (injectiveAlgebraMap_25 : CharZeroGermCond) {𝒢 : Germ ℚ} {a X L : ℕ} (hX : 2 ≤ X) (hR : 𝒢.MidMask a X L 2) {κ : Type}
    [Fintype κ] {f : ι → 𝒢.K} (hf : ∀ l, 𝒢.CoeffEvalH X L (f l)) {w : κ → Derivation ℚ 𝒢.K 𝒢.K}
    (hw : ∀ c i, 𝒢.CoeffEvalH X L (w c (𝒢.T i))) :
    𝒢.mvPIffEval w f = (Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val * 𝒢.mvPIffEval 𝒢.D f := by
  ext c l
  have hDf : ∀ i, 𝒢.D i (f l) ∈ 𝒢.z.A := fun i =>
    ((injectiveAlgebraMap_25 ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (𝒢.D i) hR (hf l) fun j => (SizedCommutatorApplyTheory.lawsAux injectiveAlgebraMap_25 𝒢 hX).2 i j).1
  have h1 : w c (f l) = ∑ i, w c (𝒢.T i) * 𝒢.D i (f l) := by
    conv_lhs => rw [(injectiveAlgebraMap_25 ℚ 𝒢 a X L).2.2.1 (w c)]
    rw [finset_sum_derivation_apply]
    simp [Derivation.smul_apply]
  simp only [Germ.mvPIffEval, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, h1]
  exact sumEq_42 _ _ _ (fun i => (hw c i).1) hDf
/-- 证明可逆性。 -/ theorem isUnitGtDet_4 (injectiveAlgebraMap_25 : CharZeroGermCond) (hlength : PrimeCharPCond_4) {𝒢 : Germ ℚ} {a X L : ℕ} (hR : 𝒢.MidMask a X L 2)
    {w : Fin 𝒢.s → Derivation ℚ 𝒢.K 𝒢.K} (hw : 𝒢.LeadInlCarrier X L w) :
    IsUnit ((Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val).det := by
  have hN := linearIndependentGtRow_4 injectiveAlgebraMap_25 hw.1
  have hrank := (hlength ℚ 𝒢 a X L hR).1 (Fin 𝒢.s) (Fin 𝒢.s) (Matrix.of fun c i => w c (𝒢.T i))
    (by simpa using hR.1) fun c i => hw.2 c i
  have hind : LinearIndependent ℚ ((Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← Matrix.rank_eq_finrank_span_row, hrank,
      hN.rank_matrix]
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hind)
/-- 证明 8 * (n + 1) ^ 2 ≤ 2 ^ size n。 -/ theorem powLeSize_8 {n : ℕ} (hn : 2 ≤ n) : 8 * (n + 1) ^ 2 ≤ 2 ^ size n := by
  unfold size
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : n - 1 < 2 ^ (n - 1) := Nat.lt_two_pow_self
  have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have h3 : n + 2 ≤ 2 ^ n := by omega
  have h4 : 2 ^ (n + 2) ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h3
  have h5 : 2 * n + 3 ≤ 2 ^ (n + 2) := by rw [pow_add]; norm_num; omega
  calc 8 * (n + 1) ^ 2 ≤ 8 * (2 ^ n) ^ 2 := by gcongr
    _ = 2 ^ (2 * n + 3) := by ring
    _ ≤ 2 ^ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (h5.trans h4)
/-- 证明 L + dimA a 2 ≤ dimA a 9 * L。 -/ theorem dimBound_33 {a L : ℕ} (hL : 0 < L) : L + dimA a 2 ≤ dimA a 9 * L := by
  have memComplSingletonIff_3 : dimA a 9 = dimA a 2 * dimA a 7 := SizedCommutatorApplyTheory.dimEq_6 a 2 7
  have h7 : 7 ≤ dimA a 7 := SizedCommutatorApplyTheory.kLeDim a 7
  have h2 : 1 ≤ dimA a 2 := SizedCommutatorApplyTheory.oneLeLog_3 a 2
  rw [memComplSingletonIff_3]
  generalize dimA a 2 = c2 at h2 ⊢
  generalize dimA a 7 = dvdRflMk at h7 ⊢
  nlinarith [Nat.mul_le_mul_right L (Nat.mul_le_mul_left c2 h7), Nat.mul_le_mul_left c2 hL,
    Nat.mul_le_mul_right L h2]
omit [Fintype ι] in
/-- 证明条件 ComputableFactorialCond。 -/ theorem matrixFromRows (logMax_19 : MatrixCond_19) {κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {W : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G : ℝ} (h : ComputableFactorialCond x W U G) :
    ComputableFactorialCond x (Matrix.fromRows (matrixEmpty ι) W) U G := by
  classical
  exact logMax_19.1 ι ι κ (Empty ⊕ κ) β β x id W U (Matrix.fromRows (matrixEmpty ι) W) U (Matrix.fromRows 0 1) 0 1
    (Equiv.refl β) G G le_rfl (by simp [Matrix.fromRows_mul, matrixEmpty]) (by simp) (by simp) h
end VecMulInjectiveIffLinearTheory
open VecMulInjectiveIffLinearTheory in
/-- 排除指定的阶乘条件。 -/ theorem notCardDim (germAux_20 : MatFld) (encodeAux_10 : MatrixLinearIndependentCond_4) (logMax_19 : MatrixCond_19) (injectiveAlgebraMap_25 : CharZeroGermCond) (hlength : PrimeCharPCond_4)
    {𝒢 : Germ ℚ} {a X L : ℕ} {J G : ℝ} {β : Type} [Fintype β] [DecidableEq β] {r : ℕ} {f : ι → 𝒢.K}
    {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} (ha : 0 < a)
    (hD : 𝒢.DisjointSubgroupEquivCond a X L (dimA a 9 * L) J) (hF : 𝒢.LinearIndependentRowCond a X L J f v u) (hG : 0 ≤ G)
    (hQ : 𝒢.GermCond_3 f v u G) : ¬ ComputableFactorialCond (𝒢.z.val ∘ f) (matrixEmpty ι) (𝒢.mvPIffEval v f) (2 * J) := by
  classical
  intro hSphereMem
  obtain ⟨frobFiber, hGerm_5, hx'UAux, -⟩ := hF
  obtain ⟨hs, hALeL, hL0Aux, hX, -⟩ := id hD
  have hsr : r + card β = 𝒢.s := by simpa using hx'UAux.2
  have hDimEq_6 := (injectiveAlgebraMap_25 ℚ 𝒢 a X L).2.2.2.2.2.2 (dimA a 9 * L) J hD
  have hL' : L ≤ dimA a 9 * L := Nat.le_mul_of_pos_left L (SizedCommutatorApplyTheory.dimPos a 9)
  have h9Aux : 9 ≤ dimA a 9 := SizedCommutatorApplyTheory.kLeDim a 9
  have hL2 : 2 ≤ dimA a 9 * L := by nlinarith
  have hbig : (4 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ J := by
    have hN : 8 * (𝒢.s + 1) ^ 2 ≤ 2 ^ size (dimA a 9 * L) :=
      (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2)).trans (powLeSize_8 hL2)
    have real33 : (8 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ ((2 ^ size (dimA a 9 * L) : ℕ) : ℝ) := by exact_mod_cast hN
    have diffExp : (1 / 2 : ℝ) < Real.log X := by
      have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
      have := Real.log_two_gt_d9
      linarith
    have hpos : (0 : ℝ) ≤ ((2 ^ size (dimA a 9 * L) : ℕ) : ℝ) := by positivity
    calc (4 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ ((2 ^ size (dimA a 9 * L) : ℕ) : ℝ) * (1 / 2) := by linarith
      _ ≤ ((2 ^ size (dimA a 9 * L) : ℕ) : ℝ) * Real.log X := mul_le_mul_of_nonneg_left diffExp.le hpos
      _ ≤ J := hDimEq_6.1
  have hJA : 0 ≤ J := le_trans (by positivity) hbig
  have hk : L + dimA a 2 ≤ dimA a 9 * L := dimBound_33 hL0Aux
  have hR2Impl : 𝒢.MidMask a X L 2 := (hDimEq_6.2 a L 0 hs hALeL hL0Aux).2.1 2 hk
  have hcard : card (Fin 𝒢.s) = card (Fin r ⊕ β) := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hsr]
  let e : Fin 𝒢.s ≃ Fin r ⊕ β := Fintype.equivOfCardEq hcard
  have hw : 𝒢.LeadInlCarrier X L fun c => Sum.elim v u (e c) := SizedCommutatorApplyTheory.arithmeticAux_89 hx'UAux.1 e e.injective
  have hrows := matrixCons_3 injectiveAlgebraMap_25 (by omega) hR2Impl (fun l => (frobFiber.1.2 l).1) hw.2
  have hunit := isUnitGtDet_4 injectiveAlgebraMap_25 hlength hR2Impl hw
  set ValuationSubringRelativeInequality := (Matrix.of fun c i => Sum.elim v u (e c) (𝒢.T i)).map 𝒢.z.val with aevalAux_81
  have hLinearIndependentEqBy_2 : LinearIndependent ℚ (𝒢.mvPIffEval (fun c => Sum.elim v u (e c)) f).row := by
    rw [hrows, ← Matrix.vecMul_injective_iff]
    rw [← Matrix.vecMul_injective_iff] at hGerm_5
    have hInjectiveEq_13 : Function.Injective ValuationSubringRelativeInequality.vecMul :=
      Matrix.vecMul_injective_iff.2 (Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hunit))
    intro y y' h
    simp only [← Matrix.vecMul_vecMul] at h
    exact hInjectiveEq_13 (hGerm_5 h)
  have hsub : (Matrix.fromRows (𝒢.mvPIffEval v f) (𝒢.mvPIffEval u f)).submatrix e id =
      𝒢.mvPIffEval (fun c => Sum.elim v u (e c)) f := by
    ext c l
    rcases h : e c with b | b <;> simp [Germ.mvPIffEval, h]
  have hx : ∀ l, (𝒢.z.val ∘ f) l ≠ 0 := fun l => (frobFiber.1.2 l).2
  let σ : (Empty ⊕ Fin r) ⊕ β ≃ Fin 𝒢.s :=
    (Equiv.sumCongr (Equiv.emptySum Empty (Fin r)) (Equiv.refl β)).trans e.symm
  have hLinearIndependentEqBy_25 : LinearIndependent ℚ (Matrix.fromRows (Matrix.fromRows (matrixEmpty ι) (𝒢.mvPIffEval v f)) (𝒢.mvPIffEval u f)).row := by
    convert hLinearIndependentEqBy_2.comp σ σ.injective using 1
    funext k l
    rcases k with (k | k) | k
    · exact k.elim
    · simp [σ, Germ.mvPIffEval]
    · simp [σ, Germ.mvPIffEval]
  have haddAux := encodeAux_10 ι Empty (Fin r) β (𝒢.z.val ∘ f) (matrixEmpty ι) (𝒢.mvPIffEval v f) (𝒢.mvPIffEval u f) G (2 * J) hx hLinearIndependentEqBy_25
    (matrixFromRows logMax_19 hQ) hSphereMem
  have algebraMapAux_157 : 𝒢.Eval2 X L (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 𝒢.D := by
    refine ⟨?_, by simp⟩
    have heq : (Sum.elim (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 𝒢.D) = 𝒢.D ∘ Equiv.emptySum Empty (Fin 𝒢.s) := by
      funext k
      rcases k with k | k
      · exact k.elim
      · rfl
    rw [heq]
    exact SizedCommutatorApplyTheory.arithmeticAux_89 (SizedCommutatorApplyTheory.lawsAux injectiveAlgebraMap_25 𝒢 (by omega)) _ (Equiv.injective _)
  refine germAux_20 𝒢 a X L J ι Empty (Fin 𝒢.s) f Empty.elim 𝒢.D ha hD frobFiber algebraMapAux_157 (fun i => i.elim) hGerm_5 ?_
  refine logMax_19.1 ι ι Empty Empty (Fin r ⊕ β) (Fin 𝒢.s) (𝒢.z.val ∘ f) id (matrixEmpty ι)
    (Matrix.fromRows (𝒢.mvPIffEval v f) (𝒢.mvPIffEval u f)) (matrixEmpty ι) (𝒢.mvPIffEval 𝒢.D f) 0 0 ValuationSubringRelativeInequality⁻¹ e _ _ ?_
    (Subsingleton.elim _ _) ?_ (Matrix.isUnit_nonsing_inv_det ValuationSubringRelativeInequality hunit).ne_zero haddAux
  · have hc : (card Empty + card (Fin r) + card β + 1 : ℕ) = 𝒢.s + 1 := by simp; omega
    have hdivAux : J / a ≤ J := div_le_self hJA (by exact_mod_cast ha)
    rw [hc]
    push_cast
    linarith
  · rw [hsub, Matrix.submatrix_id_id, Matrix.zero_mul, zero_add, hrows, Matrix.nonsing_inv_mul_cancel_left _ _ hunit]
/-- 选取 I 使 (matrixAux_80 x V I).det ≠ 0。 -/ theorem matrixDistinct_6 (hPL : ModularFormHeights.NumFieldPlaceCond) (hAlgMap8 : PrimesMatrixCond_2) (uniformPoints_4 : CharZeroValSubringCond_7) {κ : Type} [Fintype κ]
    [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (θ : κ → ℚ) (ε : ℝ) (hx : ∀ l, x l ≠ 0)
    (hV : LinearIndependent ℚ V.row) (hS : PolyNatDegreeCond_2 x V ε θ) (w : Option Nat.Primes) :
    ∃ I, (matrixAux_80 x V I).det ≠ 0 ∧ ∀ i, elimPadicNorm w (((matrixAux_80 x V I)⁻¹ *ᵥ θ) i) ≤ w.elim ε fun _ => 1 := by
  classical
  obtain ⟨I, hI, hb⟩ := uniformPoints_4 ℚ ι κ (ModularFormHeights.surjIffVal w) x V hx hV
  refine ⟨I, hI, fun i => ?_⟩
  have hball : CoeffCond_6 w 1 x ((matrixAux_80 x V I)⁻¹ i ᵥ* V) := by
    refine ((hAlgMap8 ι x hx).2 w 1 _).2 fun l => ?_
    rw [← hPL.1 w]
    exact hb i l
  exact hS w _ hball
/-- 以 (2 * a + 4) * J 作为对数高度的上界。 -/ theorem logHeightLeAdd (hFH : MatrixExpCond_3) {r a : ℕ} {J Λ : ℝ} (x : ι → ℚ) (V : Matrix (Fin r) ι ℚ)
    (θ : Fin r → ℚ) (hx : ∀ l, x l ≠ 0) (hlev : ∑ l, logHeight₁ (x l) ≤ a * J) (hr : ((r ^ 2 : ℕ) : ℝ) ≤ J)
    (hΛ : -J ≤ Λ) (hS : PolyNatDegreeCond_2 x V (Real.exp (-Λ)) θ) (hng : ¬ ComputableFactorialCond x (matrixEmpty ι) V (2 * J)) (I : Fin r → ι)
    (hI : (matrixAux_80 x V I).det ≠ 0) : logHeight ((matrixAux_80 x V I)⁻¹ *ᵥ θ) ≤ (2 * a + 4) * J := by
  have hJA : 0 ≤ J := le_trans (by positivity) hr
  have polyBoundMono : ∀ {e f : ℝ}, e ≤ f → PolyNatDegreeCond_2 x V e θ → PolyNatDegreeCond_2 x V f θ := by
    intro e f hef h w c hc
    refine le_trans (h w c hc) ?_
    cases w
    · exact hef
    · exact le_rfl
  have he : Real.exp (-Λ) ≤ Real.exp (max 0 (-Λ)) := Real.exp_le_exp.mpr (le_max_right 0 (-Λ))
  have hS' := polyBoundMono he hS
  have h := hFH ι (Fin r) x V θ (2 * J) (max 0 (-Λ)) hx (le_max_left _ _) hS' hng I hI
  have hm : max 0 (-Λ) ≤ J := max_le hJA (by linarith)
  simp only [Fintype.card_fin] at h
  push_cast at hr
  linarith
end Arithmetic.V.SharpForm.MatrixCondCond_5
end
end

/- P.M87490 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.MatrixCondCond_5
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc
open Fintype (card)
/-- 以 up r a 作为左端的上界。 -/ theorem powBoundAux_797 {r a k : ℕ} (hr : r ≤ a) (hk : k ≤ a) :
    4 ^ r + 2 * a + (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) ≤ up r a := by
  set b := a + 3 with hb
  have coeffAux_53 : 3 ≤ b := by omega
  have hb1 : 0 < b := by omega
  have depGt_2 : r ≤ b := by omega
  have hab : a ≤ b := by omega
  have hX : a * (2 * (2 * r * a * k) + 1) ≤ b ^ 5 := by
    have h1 : r * a * k ≤ a * a * a := Nat.mul_le_mul (Nat.mul_le_mul hr le_rfl) hk
    calc a * (2 * (2 * r * a * k) + 1) ≤ a * (4 * (a * a * a) + 1) := by
          apply Nat.mul_le_mul le_rfl; nlinarith
      _ ≤ b ^ 5 := by rw [hb]; ring_nf; nlinarith [Nat.zero_le (a ^ 5), Nat.zero_le (a ^ 3), Nat.zero_le (a ^ 2)]
  have hAlgebraMapEq_10 : r * (a * (2 * (2 * r * a * k) + 1)) ^ r ≤ b ^ (5 * r + 1) := by
    calc r * (a * (2 * (2 * r * a * k) + 1)) ^ r ≤ b * (b ^ 5) ^ r :=
          Nat.mul_le_mul depGt_2 (Nat.pow_le_pow_left hX r)
      _ = b ^ (5 * r + 1) := by rw [← pow_mul, pow_succ]; ring
  have hpos : 1 ≤ b ^ (5 * r + 1) := Nat.one_le_pow _ _ hb1
  have hsum : a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r ≤ b ^ (5 * r + 2) := by
    have : a ≤ b ^ (5 * r + 1) := le_trans hab (by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ (5 * r + 1) := Nat.pow_le_pow_right hb1 (by omega))
    calc a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r ≤ 2 * b ^ (5 * r + 1) := by omega
      _ ≤ b * b ^ (5 * r + 1) := Nat.mul_le_mul (by omega) le_rfl
      _ = b ^ (5 * r + 2) := by ring
  have memComplSingletonIff_5 : 2 * a + 5 ≤ b ^ 2 := by rw [hb]; nlinarith
  set M := b ^ (5 * r + 4) with hM
  have hprodA : (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) ≤ M := by
    calc (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) ≤ b ^ 2 * b ^ (5 * r + 2) :=
          Nat.mul_le_mul memComplSingletonIff_5 hsum
      _ = M := by rw [hM, ← pow_add]; ring_nf
  have h4 : 4 ^ r ≤ M := by
    calc 4 ^ r ≤ (b ^ 2) ^ r := Nat.pow_le_pow_left (by nlinarith) r
      _ = b ^ (2 * r) := by rw [← pow_mul, mul_comm]
      _ ≤ M := Nat.pow_le_pow_right hb1 (by omega)
  have h2aImpl : 2 * a ≤ M := le_trans (by nlinarith : 2 * a ≤ b ^ 2) (Nat.pow_le_pow_right hb1 (by omega))
  calc 4 ^ r + 2 * a + (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) ≤ 3 * M := by omega
    _ ≤ b * M := Nat.mul_le_mul coeffAux_53 le_rfl
    _ = b ^ (5 * r + 5) := by rw [hM]; ring
    _ ≤ up r a := by
      unfold up
      exact Nat.pow_le_pow_right hb1 (by nlinarith)
/-- 以 A ^ (2 * r + 3) * L 作为左端的上界。 -/ theorem dimLePow {r a' A L : ℕ} (hr : 1 ≤ r) (h4 : 4 ^ r ≤ a') (hA : dimA a' 10 ≤ A) :
    (2 * A) ^ (2 * (r - 1) + 2) * (dimA a' 6 * L) ≤ A ^ (2 * r + 3) * L := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  set c := 1000 * (a' + 1) with hc
  have hc1 : 1 ≤ c := by omega
  have hA1 : 1 ≤ A := le_trans (Nat.one_le_pow _ _ (by omega)) hA
  have hkeyAux : 4 ^ (s + 1) * dimA a' 6 ≤ A ^ 3 := by
    calc 4 ^ (s + 1) * dimA a' 6 ≤ c * c ^ 6 := Nat.mul_le_mul (by omega) le_rfl
      _ = c ^ 7 := by ring
      _ ≤ c ^ 10 := Nat.pow_le_pow_right hc1 (by norm_num)
      _ ≤ A := hA
      _ = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ 3 := Nat.pow_le_pow_right hA1 (by norm_num)
  calc (2 * A) ^ (2 * (s + 1 - 1) + 2) * (dimA a' 6 * L)
        = A ^ (2 * s + 2) * (4 ^ (s + 1) * dimA a' 6) * L := by
          rw [show 2 * (s + 1 - 1) + 2 = 2 * (s + 1) by omega, mul_pow, pow_mul,
            show 2 ^ 2 = 4 by norm_num]; ring
    _ ≤ A ^ (2 * s + 2) * A ^ 3 * L := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hkeyAux) le_rfl
    _ = A ^ (2 * (s + 1) + 3) * L := by ring
/-- 证明 (N : ℝ) ≤ J。 -/ theorem jBound {𝒢 : Germ ℚ} {a X L L' : ℕ} {J : ℝ} (h : 𝒢.DisjointSubgroupEquivCond a X L L' J) {N : ℕ} (hN : N ≤ L') :
    (N : ℝ) ≤ J := by
  obtain ⟨-, -, -, hX, m, hm, -⟩ := h
  have h0 : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self (n := N)
  have h0Aux : L' + 1 ≤ 2 ^ L' := Nat.lt_two_pow_self (n := L')
  have h1 : 2 ^ L' + 1 ≤ 2 ^ 2 ^ L' := Nat.lt_two_pow_self (n := 2 ^ L')
  have hP : 2 * (L' + 1) ≤ (m + 2) ^ size L' := by
    calc 2 * (L' + 1) ≤ 2 * 2 ^ L' := by omega
      _ = 2 ^ (L' + 1) := by ring
      _ ≤ 2 ^ size L' := Nat.pow_le_pow_right (by norm_num) (by unfold size; omega)
      _ ≤ (m + 2) ^ size L' := Nat.pow_le_pow_left (by omega) _
  have hP' : (2 * ((L' : ℝ) + 1)) ≤ ((m + 2) ^ size L' : ℕ) := by exact_mod_cast hP
  have hLog3 := Real.log_two_gt_d9
  have hLogEqLogLeLog : Real.log 2 ≤ Real.log X :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hNlt : (N : ℝ) ≤ L' := by exact_mod_cast hN
  have hPosOfMulPosRightEq : (0 : ℝ) ≤ ((m + 2) ^ size L' : ℕ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hLogEqLogLeLog hPosOfMulPosRightEq]
/-- 估计 G + min Λ (r * Λ) - 2 * J / k 的上界。 -/ theorem minLeAdd_2 {r c a k : ℕ} {J Λ G S C₁ C₂ : ℝ} (hr : 1 ≤ r) (hc : c + 2 ≤ 2 * r) (ha : 0 < a)
    (hk : 0 < k) (hS : ((2 * r * a * k : ℕ) : ℝ) * S ≤ 2 * (a * J)) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC : k * (C₁ + C₂) ≤ J) :
    G + min Λ (r * Λ) - 2 * J / k ≤ G + ((c / 2 + 1) * Λ - c / 2 * S - C₁) - C₂ := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hc' : (c : ℝ) + 2 ≤ 2 * r := by exact_mod_cast hc
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  push_cast at hS
  have hJA : 0 ≤ J := le_trans (by positivity) hC
  have hrS : r * k * S ≤ J := by
    have : 2 * a * (r * k * S) ≤ 2 * a * J := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have hcSImpl : c / 2 * S ≤ J / k := by
    rw [le_div_iff₀ hk']
    rcases le_or_gt S 0 with hS0 | hS0
    · nlinarith [mul_nonneg hc0 hk'.le, mul_nonpos_iff.2 (Or.inr ⟨hS0, mul_nonneg hc0 hk'.le⟩)]
    · have hd : (0 : ℝ) ≤ r - c / 2 := by linarith
      nlinarith [mul_nonneg hd (mul_pos hS0 hk').le]
  have hFinrankEqBy_2 : C₁ + C₂ ≤ J / k := by
    rw [le_div_iff₀ hk']; linarith
  have hminAux : min Λ (r * Λ) ≤ (c / 2 + 1) * Λ := by
    rcases le_total 0 Λ with hL | hL
    · exact le_trans (min_le_left _ _) (by nlinarith)
    · exact le_trans (min_le_right _ _) (by nlinarith)
  have h2 : 2 * J / k = J / k + J / k := by ring
  linarith
/-- 证明 S₁ + S₂ ≤ a' * J。 -/ theorem addLeMul_27 {a a' n r R : ℕ} {J S₁ S₂ : ℝ} (hJA : 0 ≤ J) (h₁ : S₁ ≤ a * J)
    (h₂ : S₂ ≤ n * ((2 * a + 4) * J + r * R)) (hrR : ((r * R : ℕ) : ℝ) ≤ J) (hn : a + (2 * a + 5) * n ≤ a') :
    S₁ + S₂ ≤ a' * J := by
  push_cast at hrR
  have hn' : (a : ℝ) + (2 * a + 5) * n ≤ a' := by exact_mod_cast hn
  have hn0Aux : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 : (n : ℝ) * ((2 * a + 4) * J + r * R) ≤ n * ((2 * a + 5) * J) := by
    apply mul_le_mul_of_nonneg_left _ hn0Aux; linarith
  nlinarith [mul_le_mul_of_nonneg_right hn' hJA]
end Arithmetic.V.SharpForm.MatrixCondCond_5
end
end

/- P.M62780 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc Arithmetic.V.SharpForm.SizedCommutatorApplyTheory
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
open Fintype (card)
section Values
variable {K F : Type} [Field K] [Field F] (z : PtA K F)
/-- 证明 z.val x = z.φ ⟨x, hx⟩。 -/ private theorem pointEq {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by simp [PtA.val, hx]
/-- 证明 z.val 0 = 0。 -/ private theorem valEqZero2 : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem]; exact z.φ.map_zero
/-- 证明 z.val 1 = 1。 -/ private theorem valEqOne : z.val 1 = 1 := by
  rw [pointEq z z.A.one_mem]; exact z.φ.map_one
/-- 证明 z.val (x + y) = z.val x + z.val y。 -/ private theorem addNeRat {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [pointEq z hx, pointEq z hy, pointEq z (z.A.add_mem hx hy)]
  exact z.φ.map_add ⟨x, hx⟩ ⟨y, hy⟩
/-- 证明 z.val (x * y) = z.val x * z.val y。 -/ private theorem algMap2 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [pointEq z hx, pointEq z hy, pointEq z (z.A.mul_mem hx hy)]
  exact z.φ.map_mul ⟨x, hx⟩ ⟨y, hy⟩
/-- 证明 z.val (n : K) = n。 -/ private theorem padicValIntEq (n : ℤ) : z.val (n : K) = n := by
  rw [pointEq z (intCast_mem z.A n), show (⟨(n : K), intCast_mem z.A n⟩ : z.A) = (n : z.A) from
    Subtype.ext (by simp)]
  exact map_intCast z.φ n
/-- 给出 z.val (∑ i ∈ s, x i) 的等价表达式。 -/ private theorem algebraMapEqSum {ι : Type} (s : Finset ι) (x : ι → K) (hx : ∀ i, x i ∈ z.A) :
    z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valEqZero2 z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      addNeRat z (hx i) (z.A.sum_mem fun j _ => hx j), ih]
/-- 证明 z.val x⁻¹ = (z.val x)⁻¹。 -/ private theorem eqOrNeInvZeroEq {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [valEqZero2]
  have h := algMap2 z hx hx'
  rw [mul_inv_cancel₀ h0, valEqOne] at h
  exact eq_inv_of_mul_eq_one_right h.symm
/-- 证明 M.det ∈ z.A 等条件。 -/ private theorem detEqMatrix {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ K)
    (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  let M' : Matrix κ κ z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = z.A.subtype M'.det := by rw [RingHom.map_det]; rfl
  have h2 : z.φ.mapMatrix M' = M.map z.val := by
    ext i j; exact (pointEq z (hM i j)).symm
  refine ⟨h1 ▸ (M'.det).2, ?_⟩
  rw [pointEq z (h1 ▸ (M'.det).2), ← h2, ← RingHom.map_det]
  congr 1; exact Subtype.ext h1
/-- 证明 (∑ b ∈ s, D b) x = ∑ b ∈ s, D b x。 -/ private theorem finset_sum_derivation_apply {ι : Type} [CharZero K] (s : Finset ι)
    (D : ι → Derivation ℚ K K) (x : K) : (∑ b ∈ s, D b) x = ∑ b ∈ s, D b x := by
  rw [show ⇑(∑ b ∈ s, D b) = ∑ b ∈ s, ⇑(D b) from map_sum Derivation.coeFnAddMonoidHom D s,
    Finset.sum_apply]
end Values
section PairComm
variable {σ : Type}
/-- 给出 supportCoeff P 的等价表达式。 -/ private theorem supportCoeffEqCoeff_17 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) :
    supportCoeff P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm]
/-- 估计 supportCoeff (P + Q) 的上界。 -/ private theorem supportCoeffBound_3 (P Q : MvPolynomial σ ℤ) : supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := by
  classical
  rw [supportCoeffEqCoeff_17 (MvPolynomial.support_add (p := P) (q := Q)),
    supportCoeffEqCoeff_17 (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff_17 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le _ _
/-- 估计 supportCoeff (∑ i ∈ s, P i) 的上界。 -/ private theorem supportCoeffBound {ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    supportCoeff (∑ i ∈ s, P i) ≤ ∑ i ∈ s, supportCoeff (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_3 _ _).trans (Nat.add_le_add_left ih _)
/-- 证明 supportCoeff (monomial m c) ≤ c.natAbs。 -/ private theorem supportCoeffLeNatAbs_12 (m : σ →₀ ℕ) (c : ℤ) : supportCoeff (monomial m c) ≤ c.natAbs := by
  classical
  rw [supportCoeffEqCoeff_17 (MvPolynomial.support_monomial_subset (s := m) (a := c))]
  simp
/-- 证明多项式的次数及系数界。 -/ private theorem monomialFinsupp_3 {ι : Type} [Fintype ι] (p q : ι → σ) (c : ι → ℤ) {X N : ℕ}
    (hN : 2 ≤ N) (hc : ∑ i, (c i).natAbs ≤ X ^ N) :
    MatDer X N (∑ i, monomial (Finsupp.single (p i) 1 + Finsupp.single (q i) 1) (c i)) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i _ => (totalDegree_monomial_le _ _).trans ?_), ?_⟩
  · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simpa using hN
  · exact (supportCoeffBound _ _).trans ((Finset.sum_le_sum fun i _ => supportCoeffLeNatAbs_12 _ _).trans hc)
/-- 化简左端为 ∑ i, (c i : K) * (y (p i) * y (q i))。 -/ private theorem aevalEqSum_14 {K ι : Type} [CommRing K] [Fintype ι] (p q : ι → σ) (c : ι → ℤ)
    (y : σ → K) :
    aeval y (∑ i, monomial (Finsupp.single (p i) 1 + Finsupp.single (q i) 1) (c i)) =
      ∑ i, (c i : K) * (y (p i) * y (q i)) := by
  simp [aeval_monomial, Finsupp.prod_add_index', pow_add]
/-- 归纳得 n + n ≤ 2 ^ n。 -/ private theorem mulLePow_11 (n : ℕ) : n + n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega
/-- 证明 n + n ≤ size n。 -/ private theorem addLeSize_2 (n : ℕ) : n + n ≤ size n := by
  exact (mulLePow_11 n).trans (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)
/-- 证明 a * a ≤ X ^ size L。 -/ private theorem mulLeSize {a L X : ℕ} (ha : a ≤ L) (hX : 2 ≤ X) : a * a ≤ X ^ size L := by
  calc a * a ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    _ = 2 ^ (a + a) := (pow_add _ _ _).symm
    _ ≤ 2 ^ size L :=
      Nat.pow_le_pow_right (by norm_num) ((Nat.add_le_add ha ha).trans (addLeSize_2 L))
    _ ≤ X ^ size L := Nat.pow_le_pow_left hX _
/-- 证明 dimA a 3 + 3 * dimA a 1 + 1 ≤ dimA a 4。 -/ private theorem dimBound_36 (a : ℕ) : dimA a 3 + 3 * dimA a 1 + 1 ≤ dimA a 4 := by
  simp only [dimA]
  have hc : 1000 ≤ 1000 * (a + 1) := by omega
  have h3 : 1000 * (a + 1) ≤ (1000 * (a + 1)) ^ 3 :=
    (pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h5 : (1000 * (a + 1)) ^ 3 * 1000 ≤ (1000 * (a + 1)) ^ 3 * (1000 * (a + 1)) :=
    Nat.mul_le_mul_left _ hc
  rw [pow_one, pow_succ _ 3]
  linarith
end PairComm
section Laws
variable {𝒢 : Germ ℚ}
/-- 证明条件 𝒢.MidMask a X L' k'。 -/ private theorem sizeDim {a X L k L' k' : ℕ} (h : 𝒢.MidMask a X L k) (ha : a ≤ L')
    (hle : L' + dimA a k' ≤ L + dimA a k) : 𝒢.MidMask a X L' k' := by
  obtain ⟨hs, -, hX, hH⟩ := h
  refine ⟨hs, ha, hX, fun H hH0 hS => hH H hH0 ⟨hS.1.trans (sizeBound_2 hle), hS.2.trans ?_⟩⟩
  exact Nat.pow_le_pow_right (by omega) (sizeBound_2 hle)
/-- 证明函数属于指定子环且规模受控。 -/ private theorem polynomialEqAeval (injectiveAlgebraMap_25 : CharZeroGermCond) {a X L : ℕ} {ι : Type} [Fintype ι] {y : ι → 𝒢.K}
    {P : MvPolynomial ι ℤ} (hr : 𝒢.MidMask a X L 0) (hι : card ι ≤ 2 ^ a) (hy : ∀ l, 𝒢.CoeffEvalH X L (y l))
    (hP : MatDer X (size L) P) : 𝒢.CoeffEvalH X (L + dimA a 1) (aeval y P) :=
  (injectiveAlgebraMap_25 ℚ 𝒢 a X L).2.2.2.1 ι y P hr.1 hr.2.1 hr.2.2.1 hι hy hP
/-- 证明函数属于指定子环且规模受控。 -/ private theorem addDistinct (injectiveAlgebraMap_25 : CharZeroGermCond) {a X L : ℕ} {f : 𝒢.K} (hr : 𝒢.MidMask a X L 0)
    (hf : 𝒢.CoeffEvalH X L f) :
    𝒢.CoeffEvalH X (L + dimA a 1) f⁻¹ :=
  sizedAux_2 (by have := hr.2.2.1; omega) le_rfl (by have := oneLeLog_3 a 1; omega)
    ((injectiveAlgebraMap_25 ℚ 𝒢 a X L).2.2.2.2.1 f hr hf).2
/-- 证明 𝒢.z.val f 非零。 -/ private theorem valuationNeZero (injectiveAlgebraMap_25 : CharZeroGermCond) {a X L : ℕ} {f : 𝒢.K} (hr : 𝒢.MidMask a X L 0)
    (hf : 𝒢.CoeffEvalH X L f) (h0 : f ≠ 0) : 𝒢.z.val f ≠ 0 :=
  ((injectiveAlgebraMap_25 ℚ 𝒢 a X L).2.2.2.2.1 f hr hf).1 h0
end Laws
/-- 以 logHeight y + card κ * R 作为对数高度的上界。 -/ private theorem logHeightBound_73 {κ : Type} [Fintype κ] (y : κ → ℚ) (R : ℕ) (l : κ) (e : κ → ℤ)
    (he : ∀ i, |e i| ≤ R) (hNeA : ∑ i, (e i : ℚ) * (y i / y l) ≠ 0) :
    logHeight₁ (∑ i, (e i : ℚ) * (y i / y l)) ≤ logHeight y + card κ * R := by
  classical
  have hR : 1 ≤ R := by
    by_contra h
    refine hNeA (Finset.sum_eq_zero fun i _ => ?_)
    have := he i
    have : e i = 0 := abs_nonpos_iff.mp (by omega)
    simp [this]
  have hsum : ∑ i, (e i : ℚ) * (y i / y l) = (∑ i, (e i : ℚ) * y i) / y l := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
  let A : Fin 2 × κ → ℤ := fun p => if p.1 = 0 then e p.2 else if p.2 = l then 1 else 0
  have periodPair : ![∑ i, (e i : ℚ) * y i, y l] = fun j => ∑ i, ((Int.cast ∘ A) (j, i) : ℚ) * y i := by
    funext j; fin_cases j <;> simp [A]
  have hA1 : A (1, l) = 1 := by simp [A]
  have hgcd : Finset.univ.gcd A = 1 :=
    Int.eq_one_of_dvd_one (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd)
      (hA1 ▸ Finset.gcd_dvd (Finset.mem_univ _))
  have : Nonempty κ := ⟨l⟩
  have hsup : (⨆ p, |A p|) ≤ R := ciSup_le fun p => by
    simp only [A]; split_ifs
    · exact he _
    · rw [abs_one]; exact_mod_cast hR
    · simp
  have hFinitePlaceEq_3 : 1 ≤ ⨆ p, |A p| := by
    have := le_ciSup (Set.finite_range fun p => |A p|).bddAbove (1, l)
    simpa [hA1] using this
  have hκ : 1 ≤ card κ := Fintype.card_pos
  have hLogLeAdd_3 : logHeight (Int.cast ∘ A : Fin 2 × κ → ℚ) ≤ Real.log R := by
    rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd]
    exact Real.log_le_log (by exact_mod_cast (by omega : (0 : ℤ) < ⨆ p, |A p|))
      (by exact_mod_cast hsup)
  rw [hsum, logHeight₁_div_eq_logHeight, periodPair]
  refine (logHeight_linearMap_apply_le _ _).trans ?_
  rw [NumberField.totalWeight_eq_finrank, Module.finrank_self, Nat.card_eq_fintype_card]
  have hpos : (0 : ℝ) < card κ * R := by positivity
  have diffExp := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_mul (by positivity) (by positivity)] at diffExp
  push_cast
  linarith
section Frame
variable {𝒢 : Germ ℚ} {a X L : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {f : ι → 𝒢.K}
  {v : κ → Derivation ℚ 𝒢.K 𝒢.K} {g : κ → 𝒢.K}
/-- 证明 card κ ≤ card ι。 -/ private theorem cardBound_253 {I : κ → ι}
    (hI : (matrixAux_80 (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) I).det ≠ 0) :
    card κ ≤ card ι := by
  refine Fintype.card_le_of_injective I fun i j hij => ?_
  by_contra hNeA
  exact hI (det_zero_of_column_eq hNeA fun k => by simp [matrixAux_80, hij])
/-- 选取满足所列约束的 γ。 -/ private theorem factorialBound_3 (injectiveAlgebraMap_25 : CharZeroGermCond) (hDF : CharZeroGermCond_2) (hr : 𝒢.MidMask a X L 4)
    (hf : 𝒢.NormalizedUnitProximity a X L f) (hvAux : 𝒢.LeadInlCarrier X L v) (hg : ∀ i, 𝒢.CoeffEvalH X L (g i)) (I : κ → ι)
    (hI : (matrixAux_80 (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) I).det ≠ 0) :
    ∃ γ : κ → 𝒢.K, (∀ i, 𝒢.CoeffEvalH X (L + dimA a 3 + dimA a 1) (γ i)) ∧
      𝒢.z.val ∘ γ = (matrixAux_80 (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
      ∀ i, aevalAux_2 (f ∘ I) γ (v i) = g i := by
  have hX : 2 ≤ X := hr.2.2.1
  have hκ : card κ ≤ a := (cardBound_253 hI).trans hf.1
  have hmem : ∀ l, f l ∈ 𝒢.z.A := fun l => (hf.2 l).1.1
  have hmemImpl : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A := fun l => 𝒢.isLocal _ (hmem l) (hf.2 l).2
  have hNeA : ∀ l, f l ≠ 0 := fun l h0 => (hf.2 l).2 (by rw [h0]; exact valEqZero2 _)
  have hr2Aux : 𝒢.MidMask a X L 2 :=
    sizeDim hr hr.2.1 (by have := dimBound_2 a (by norm_num : 2 ≤ 4); omega)
  have hvf : ∀ b l, v b (f l) ∈ 𝒢.z.A := fun b l =>
    ((injectiveAlgebraMap_25 ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (v b) hr2Aux (hf.2 l).1 fun i => hvAux.2 b i).1
  let M : Matrix κ κ 𝒢.K := Matrix.of fun b k => v b (f (I k)) / f (I k)
  have hIdeal11 : ∀ b k, M b k ∈ 𝒢.z.A := fun b k => by
    simp only [M, Matrix.of_apply, div_eq_mul_inv]; exact 𝒢.z.A.mul_mem (hvf b _) (hmemImpl _)
  have hDetEq_12 : M.map 𝒢.z.val = matrixAux_80 (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) I := by
    ext b k
    simp only [M, Matrix.map_apply, Matrix.of_apply, matrixAux_80, Germ.mvPIffEval, Function.comp_apply,
      div_eq_mul_inv]
    rw [algMap2 _ (hvf b _) (hmemImpl _), eqOrNeInvZeroEq _ (hmem _) (hmemImpl _)]
  have hJA : matrixDet_2 v (f ∘ I) ≠ 0 := by
    intro h0
    have h := (detEqMatrix 𝒢.z M hIdeal11).2
    rw [show M.det = matrixDet_2 v (f ∘ I) from rfl, h0, valEqZero2, hDetEq_12] at h
    exact hI h.symm
  obtain ⟨P, hP⟩ := hDF ℚ 𝒢 a X L κ (f ∘ I) v
    (sizeDim hr hr.2.1 (by have := dimBound_2 a (by norm_num : 3 ≤ 4); omega))
    ⟨hκ, fun i => hf.2 (I i)⟩ hvAux hJA
  obtain ⟨hHcomm_5, hPinfEqMax, -, -, hSpanGtWithLp, -⟩ := hP
  have hPowBound_76 : P * M = 1 := by
    ext i k
    have h := hSpanGtWithLp i k
    simp only [Function.comp_apply, finset_sum_derivation_apply, Derivation.smul_apply, smul_eq_mul] at h
    simp only [M, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ← mul_div_assoc,
      ← Finset.sum_div, h]
    split_ifs <;> simp [hNeA]
  have hMLeP : M * P = 1 := mul_eq_one_comm.mp hPowBound_76
  refine ⟨P *ᵥ g, fun i => ?_, ?_, fun j => ?_⟩
  · have hc : card (κ ⊕ κ) ≤ 2 ^ a := by
      rw [Fintype.card_sum]; exact (Nat.add_le_add hκ hκ).trans (mulLePow_11 a)
    have hL : L ≤ L + dimA a 3 := Nat.le_add_right _ _
    have h := polynomialEqAeval injectiveAlgebraMap_25 (ι := κ ⊕ κ) (y := Sum.elim (P i) g)
      (P := ∑ b, monomial (Finsupp.single (Sum.inl b) 1 + Finsupp.single (Sum.inr b) 1) (1 : ℤ))
      (sizeDim hr (hr.2.1.trans hL) (by have := dimBound_36 a; rw [dimEqOne]; omega)) hc
      (fun o => by
        cases o with
        | inl b => exact hHcomm_5 i b
        | inr b => exact sizedAux_2 (by omega) le_rfl hL (hg b))
      (monomialFinsupp_3 _ _ _ (sizeBound_4P2377 _) ?_)
    · rw [aevalEqSum_14] at h
      simpa [Matrix.mulVec, dotProduct] using h
    · simpa using hκ.trans ((Nat.le_mul_self a).trans (mulLeSize (hr.2.1.trans hL) hX))
  · funext i
    have hMatrixEq_162 : P.map 𝒢.z.val = (matrixAux_80 (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) I)⁻¹ := hPinfEqMax
    rw [← hMatrixEq_162]
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [algebraMapEqSum _ _ _ fun b => 𝒢.z.A.mul_mem (hHcomm_5 i b).1 (hg b).1]
    exact Finset.sum_congr rfl fun b _ => algMap2 _ (hHcomm_5 i b).1 (hg b).1
  · have h := congrFun (show M *ᵥ (P *ᵥ g) = g by rw [mulVec_mulVec, hMLeP, one_mulVec]) j
    simpa [aevalAux_2, M, Matrix.mulVec, dotProduct, mul_comm] using h
omit [DecidableEq κ] in
/-- 证明所列各项系数条件。 -/ private theorem dimNeSum (injectiveAlgebraMap_25 : CharZeroGermCond) {R : ℕ} (hr : 𝒢.MidMask a X L 4) (hκ : card κ ≤ a)
    (hR : R ≤ a) {γ : κ → 𝒢.K} (hγ : ∀ i, 𝒢.CoeffEvalH X (L + dimA a 3 + dimA a 1) (γ i)) (l : κ)
    (e : κ → ℤ) (he : ∀ i, |e i| ≤ R)
    (hNeA : ∑ i, (e i : 𝒢.K) * (γ i / γ l) ≠ 0) :
    𝒢.CoeffEvalH X (L + dimA a 4) (∑ i, (e i : 𝒢.K) * (γ i / γ l)) ∧
      𝒢.z.val (∑ i, (e i : 𝒢.K) * (γ i / γ l)) ≠ 0 ∧
      𝒢.z.val (∑ i, (e i : 𝒢.K) * (γ i / γ l)) =
        ∑ i, (e i : ℚ) * (𝒢.z.val (γ i) / 𝒢.z.val (γ l)) := by
  have hX : 2 ≤ X := hr.2.2.1
  have hc := dimBound_36 a
  have h1 := oneLeLog_3 a 1
  set L₂ := L + dimA a 3 + dimA a 1
  have ha : a ≤ L₂ := hr.2.1.trans (by omega)
  have hinv := addDistinct injectiveAlgebraMap_25 (sizeDim hr ha (by rw [dimEqOne]; omega)) (hγ l)
  have hy : ∀ o : Option κ, 𝒢.CoeffEvalH X (L₂ + dimA a 1) (o.elim (γ l)⁻¹ γ) := fun o => by
    cases o with
    | none => exact hinv
    | some i => exact sizedAux_2 (by omega) le_rfl (Nat.le_add_right _ _) (hγ i)
  have hs : MatDer X (size (L₂ + dimA a 1))
      (∑ i, monomial (Finsupp.single (some i) 1 + Finsupp.single none 1) (e i)) := by
    refine monomialFinsupp_3 _ _ _ (sizeBound_4P2377 _) ?_
    refine le_trans ?_ (mulLeSize (ha.trans (Nat.le_add_right _ _)) hX)
    calc ∑ i, (e i).natAbs ≤ ∑ _i : κ, R := Finset.sum_le_sum fun i _ => by
            have := he i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
      _ = card κ * R := by simp
      _ ≤ a * a := Nat.mul_le_mul hκ hR
  have hreg := polynomialEqAeval injectiveAlgebraMap_25
    (sizeDim hr (ha.trans (Nat.le_add_right _ _)) (by rw [dimEqOne]; omega))
    (by rw [Fintype.card_option]; exact Nat.lt_two_pow_self.trans_le' (by omega)) hy hs
  rw [aevalEqSum_14] at hreg
  simp only [Option.elim] at hreg
  have heq : ∑ i, (e i : 𝒢.K) * (γ i * (γ l)⁻¹) = ∑ i, (e i : 𝒢.K) * (γ i / γ l) := by
    simp [div_eq_mul_inv]
  rw [heq] at hreg
  refine ⟨sizedAux_2 (by omega) le_rfl (by omega) hreg,
    valuationNeZero injectiveAlgebraMap_25 (sizeDim hr (ha.trans (by omega)) (by rw [dimEqOne]; omega)) hreg hNeA, ?_⟩
  have hm : ∀ i, γ i ∈ 𝒢.z.A := fun i => (hγ i).1
  simp only [div_eq_mul_inv]
  rw [algebraMapEqSum _ _ _ fun i => 𝒢.z.A.mul_mem (intCast_mem 𝒢.z.A _) (𝒢.z.A.mul_mem (hm i) hinv.1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [algMap2 _ (intCast_mem 𝒢.z.A _) (𝒢.z.A.mul_mem (hm i) hinv.1), padicValIntEq,
    algMap2 _ (hm i) hinv.1, eqOrNeInvZeroEq _ (hm l) hinv.1]
end Frame
/-- 证明条件 MatrixCondCond_13。 -/ theorem keyMatrix_4 : MatrixCondCond_13 := by
  intro injectiveAlgebraMap_25 hDF 𝒢 a X L R h ι κ _ _ _ f v g x V hr hR hf hvAux hg hH
  classical
  have key : ∀ I : κ → ι, (matrixAux_80 x V I).det ≠ 0 → ∃ γ : κ → 𝒢.K,
      (∀ i, 𝒢.CoeffEvalH X (L + dimA a 3 + dimA a 1) (γ i)) ∧
        𝒢.z.val ∘ γ = (matrixAux_80 x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
        ∀ i, aevalAux_2 (f ∘ I) γ (v i) = g i :=
    fun I hI => factorialBound_3 injectiveAlgebraMap_25 hDF hr hf hvAux hg I hI
  let Γ : (κ → ι) → κ → 𝒢.K := fun I =>
    if hI : (matrixAux_80 x V I).det ≠ 0 then (key I hI).choose else 0
  have hΓ : ∀ I (hI : (matrixAux_80 x V I).det ≠ 0), Γ I = (key I hI).choose := fun I hI => by
    simp [Γ, hI]
  let E := Finset.Icc (-(R : ℤ)) R
  let elimEqMonom : (κ → ι) × κ × (κ → E) → 𝒢.K := fun t =>
    ∑ i, (((t.2.2 i : ℤ)) : 𝒢.K) * (Γ t.1 i / Γ t.1 t.2.1)
  let T := {t : (κ → ι) × κ × (κ → E) // (matrixAux_80 x V t.1).det ≠ 0 ∧ elimEqMonom t ≠ 0}
  have hX : 2 ≤ X := hr.2.2.1
  have hE : ∀ (t : (κ → ι) × κ × (κ → E)) i, |((t.2.2 i : ℤ))| ≤ R := fun t i =>
    abs_le.mpr (Finset.mem_Icc.mp (t.2.2 i).2)
  have hnew : ∀ t : T, 𝒢.CoeffEvalH X (L + dimA a 4) (elimEqMonom t.1) ∧ 𝒢.z.val (elimEqMonom t.1) ≠ 0 ∧
      logHeight₁ (𝒢.z.val (elimEqMonom t.1)) ≤ h + card κ * R := by
    intro ⟨⟨I, l, e⟩, hI, hNeA⟩
    have hs := (key I hI).choose_spec
    have hκ : card κ ≤ a := (cardBound_253 hI).trans hf.1
    simp only [elimEqMonom, hΓ I hI] at hNeA ⊢
    obtain ⟨hreg, hvalAux, hform⟩ :=
      dimNeSum injectiveAlgebraMap_25 hr hκ hR hs.1 l (fun i => e i) (fun i => hE (I, l, e) i) hNeA
    refine ⟨hreg, hvalAux, ?_⟩
    rw [hform] at hvalAux ⊢
    have hy : 𝒢.z.val ∘ (key I hI).choose = _ := hs.2.1
    refine (logHeightBound_73 (𝒢.z.val ∘ (key I hI).choose) R l (fun i => e i)
      (fun i => hE (I, l, e) i) hvalAux).trans ?_
    rw [hy]
    linarith [hH I hI]
  refine ⟨card T, fun k => elimEqMonom ((Fintype.equivFin T).symm k).1, ⟨?_, fun k => ?_⟩, fun k => ?_,
    fun I hI => ?_⟩
  · rw [Fintype.card_fin]
    refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, E, Int.card_Icc]
    rw [show (R + 1 - -R : ℤ).toNat = 2 * R + 1 by omega, mul_pow]
    ring
  · exact ⟨(hnew _).1, (hnew _).2.1⟩
  · exact (hnew _).2.2
  · have hs := (key I hI).choose_spec
    refine ⟨(key I hI).choose, fun i => sizedAux_2 (by omega) le_rfl ?_ (hs.1 i), hs.2.1, hs.2.2, ?_⟩
    · have := dimBound_36 a; omega
    intro l e he
    by_cases hz : ∑ i, (e i : 𝒢.K) * ((key I hI).choose i / (key I hI).choose l) = 0
    · exact Or.inl hz
    right
    let e' : κ → E := fun i => ⟨e i, Finset.mem_Icc.mpr (abs_le.mp (he i))⟩
    have hc : elimEqMonom (I, l, e') = ∑ i, (e i : 𝒢.K) * ((key I hI).choose i / (key I hI).choose l) := by
      simp [elimEqMonom, e', hΓ I hI]
    refine ⟨Fintype.equivFin T ⟨(I, l, e'), hI, hc ▸ hz⟩, ?_⟩
    simp [hc]
end Arithmetic.V.SharpForm
end
end

/- P.M69647 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Arithmetic.V.RationalAbc
open Fintype (card)
namespace LiftCond_16
section Bracket
variable {K : Type} [Field K] [CharZero K]
/-- 归纳得 (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x。 -/ theorem mulEq_82 {ι : Type} (s : Finset ι) (f : ι → Derivation ℚ K K) (x : K) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]
/-- 给出 ⁅f • a, b⁆ 的等价表达式。 -/ theorem subEq_269 (f : K) (a b : Derivation ℚ K K) : ⁅f • a, b⁆ = f • ⁅a, b⁆ - b f • a := by
  ext x
  simp [Derivation.commutator_apply]
  ring
/-- 给出 ⁅a, f • b⁆ 的等价表达式。 -/ theorem addEq_649 (f : K) (a b : Derivation ℚ K K) : ⁅a, f • b⁆ = f • ⁅a, b⁆ + a f • b := by
  ext x
  simp [Derivation.commutator_apply]
/-- 证明条件 ArithCond_18。 -/ theorem submodSpanAux_48 {ι : Type} (g : ι → Derivation ℚ K K)
    (h : ∀ a b, ⁅g a, g b⁆ ∈ Submodule.span K (Set.range g)) :
    ArithCond_18 (Submodule.span K (Set.range g)) := by
  set W := Submodule.span K (Set.range g)
  have gen : ∀ a, ∀ y ∈ W, ⁅g a, y⁆ ∈ W := by
    intro a y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨b, rfl⟩ := hy; exact h a b
    | zero => simp
    | add y z _ _ hy hz => rw [lie_add]; exact W.add_mem hy hz
    | smul c y hy ih => rw [addEq_649]; exact W.add_mem (W.smul_mem _ ih) (W.smul_mem _ hy)
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact gen a y hy
  | zero => simp
  | add x z _ _ hx hz => rw [add_lie]; exact W.add_mem hx hz
  | smul c x hx ih => rw [subEq_269]; exact W.sub_mem (W.smul_mem _ ih) (W.smul_mem _ hx)
end Bracket
/-- 选取 c 使 Function.Injective c。 -/ theorem singleEq_43 {s s' : ℕ} (e : Fin s ↪ Fin s') : ∃ c : Fin (s' - s) → Fin s', Function.Injective c ∧
    (∀ m, c m ∉ Set.range e) ∧ ∀ l ∉ Set.range e, ∃ m, c m = l := by
  classical
  let S : Finset (Fin s') := (Finset.univ.map e)ᶜ
  have hS : S.card = s' - s := by simp [S, Finset.card_compl]
  let σ := S.equivFinOfCardEq hS
  refine ⟨fun m => (σ.symm m).1, fun m m' hm => σ.symm.injective (Subtype.ext hm), fun m => ?_, fun l hl => ?_⟩
  · have := (σ.symm m).2
    simp only [S, Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and, not_exists] at this
    rintro ⟨k, hk⟩
    exact this k hk
  · refine ⟨σ ⟨l, ?_⟩, by simp⟩
    simp only [S, Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    exact fun k hk => hl ⟨k, hk⟩
variable (pderivGt : CharZeroGermCond)
include pderivGt
/-- 证明 d = d'。 -/ theorem dEq_29 (𝒢 : Germ ℚ) {d d' : Derivation ℚ 𝒢.K 𝒢.K} (h : ∀ i, d (𝒢.T i) = d' (𝒢.T i)) : d = d' := by
  rw [(pderivGt ℚ 𝒢 0 0 0).2.2.1 d, (pderivGt ℚ 𝒢 0 0 0).2.2.1 d']
  simp only [h]
/-- 估计 ⊤ 的上界。 -/ theorem topLeSubmod_5 (𝒢 : Germ ℚ) : ⊤ ≤ Submodule.span 𝒢.K (Set.range 𝒢.D) := fun d _ => by
  rw [(pderivGt ℚ 𝒢 0 0 0).2.2.1 d]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
/-- 用导子定义 basisDerivation_4。 -/ def basisDerivation_4 (𝒢 : Germ ℚ) : Module.Basis (Fin 𝒢.s) 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) :=
  Module.Basis.mk ((pderivGt ℚ 𝒢 0 2 0).2.1 le_rfl).1.1 (topLeSubmod_5 pderivGt 𝒢)
/-- 化简左端为 𝒢.s。 -/ theorem finrankEq_140 (𝒢 : Germ ℚ) : Module.finrank 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) = 𝒢.s := by
  rw [Module.finrank_eq_card_basis (basisDerivation_4 pderivGt 𝒢), Fintype.card_fin]
omit pderivGt in
/-- 用有限和定义 lift。 -/ def lift {𝒢 𝒢' : Germ ℚ} (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (d : Derivation ℚ 𝒢.K 𝒢.K) : Derivation ℚ 𝒢'.K 𝒢'.K :=
  ∑ k, ε.j (d (𝒢.T k)) • 𝒢'.D (ε.e k)
variable {𝒢 𝒢' : Germ ℚ} (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢')
omit pderivGt in
/-- 给出 lift ε d (𝒢'.T (ε.e k)) 的等价表达式。 -/ theorem liftEqAlgebraMap (d : Derivation ℚ 𝒢.K 𝒢.K) (k : Fin 𝒢.s) : lift ε d (𝒢'.T (ε.e k)) = ε.j (d (𝒢.T k)) := by
  simp [lift, 𝒢'.dual, ε.e.injective.eq_iff]
omit pderivGt in
/-- 证明 lift ε d (𝒢'.T l) = 0。 -/ theorem liftEqZero (d : Derivation ℚ 𝒢.K 𝒢.K) {l : Fin 𝒢'.s} (hl : l ∉ Set.range ε.e) :
    lift ε d (𝒢'.T l) = 0 := by
  rw [lift, mulEq_82]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp [𝒢'.dual, show ε.e k ≠ l from fun h => hl ⟨k, h⟩]
omit pderivGt in
/-- 分类得函数属于指定子环且规模受控。 -/ theorem liftAux_36 (el : GermSizeCond) {X L : ℕ} (hX : 1 ≤ X) {d : Derivation ℚ 𝒢.K 𝒢.K}
    (h : ∀ k, 𝒢.CoeffEvalH X L (d (𝒢.T k))) (l : Fin 𝒢'.s) : 𝒢'.CoeffEvalH X L (lift ε d (𝒢'.T l)) := by
  by_cases hl : l ∈ Set.range ε.e
  · obtain ⟨k, rfl⟩ := hl
    rw [liftEqAlgebraMap]
    exact el.1 ℚ ℚ 𝒢 𝒢' ε X L _ (h k)
  · rw [liftEqZero ε d hl]
    exact SizedCommutatorApplyTheory.coeffCondEq hX
/-- 证明 lift ε d (ε.j x) = ε.j (d x)。 -/ theorem liftEq_39 (d : Derivation ℚ 𝒢.K 𝒢.K) (x : 𝒢.K) : lift ε d (ε.j x) = ε.j (d x) := by
  conv_rhs => rw [(pderivGt ℚ 𝒢 0 0 0).2.2.1 d]
  simp [lift, (ε.deriv x).1, map_sum]
/-- 证明 d' = lift ε d。 -/ theorem liftEq_31 (d : Derivation ℚ 𝒢.K 𝒢.K) (d' : Derivation ℚ 𝒢'.K 𝒢'.K)
    (h₁ : ∀ k, d' (𝒢'.T (ε.e k)) = ε.j (d (𝒢.T k))) (h₂ : ∀ l ∉ Set.range ε.e, d' (𝒢'.T l) = 0) : d' = lift ε d := by
  refine dEq_29 pderivGt 𝒢' fun l => ?_
  by_cases hl : l ∈ Set.range ε.e
  · obtain ⟨k, rfl⟩ := hl
    rw [h₁, liftEqAlgebraMap]
  · rw [h₂ l hl, liftEqZero ε d hl]
/-- 给出 lift ε (∑ a, p a • w a) 的等价表达式。 -/ theorem liftEq_37 {α : Type} [Fintype α] (p : α → 𝒢.K) (w : α → Derivation ℚ 𝒢.K 𝒢.K) :
    lift ε (∑ a, p a • w a) = ∑ a, ε.j (p a) • lift ε (w a) := by
  refine (liftEq_31 pderivGt ε _ _ (fun k => ?_) fun l hl => ?_).symm
  · simp [liftEqAlgebraMap, map_sum]
  · simp [liftEqZero ε _ hl]
/-- 给出 ⁅lift ε d₁, lift ε d₂⁆ 的等价表达式。 -/ theorem liftEq_35 (d₁ d₂ : Derivation ℚ 𝒢.K 𝒢.K) : ⁅lift ε d₁, lift ε d₂⁆ = lift ε ⁅d₁, d₂⁆ := by
  refine liftEq_31 pderivGt ε _ _ (fun k => ?_) fun l hl => ?_
  · rw [Derivation.commutator_apply, Derivation.commutator_apply, liftEqAlgebraMap, liftEqAlgebraMap, liftEq_39 pderivGt,
      liftEq_39 pderivGt, map_sub]
  · rw [Derivation.commutator_apply, liftEqZero ε _ hl, liftEqZero ε _ hl, map_zero, map_zero,
      sub_zero]
omit pderivGt in
/-- 证明 d (𝒢'.D k (𝒢'.T l)) = 0。 -/ theorem valueEqZero_1229 (d : Derivation ℚ 𝒢'.K 𝒢'.K) (k l : Fin 𝒢'.s) : d (𝒢'.D k (𝒢'.T l)) = 0 := by
  rw [𝒢'.dual]
  split_ifs
  · exact d.map_one_eq_zero
  · exact map_zero d
/-- 证明 ⁅lift ε d, 𝒢'.D m⁆ = 0。 -/ theorem liftEqZero_10 (d : Derivation ℚ 𝒢.K 𝒢.K) {m : Fin 𝒢'.s} (hm : m ∉ Set.range ε.e) :
    ⁅lift ε d, 𝒢'.D m⁆ = 0 := by
  refine dEq_29 pderivGt 𝒢' fun l => ?_
  rw [Derivation.commutator_apply, valueEqZero_1229, Derivation.zero_apply]
  by_cases hl : l ∈ Set.range ε.e
  · obtain ⟨k, rfl⟩ := hl
    rw [liftEqAlgebraMap, (ε.deriv _).2 m hm, sub_zero]
  · rw [liftEqZero ε d hl, map_zero, sub_zero]
/-- 证明 ⁅𝒢'.D k, 𝒢'.D m⁆ = 0。 -/ theorem valueEqZero_915 (k m : Fin 𝒢'.s) : ⁅𝒢'.D k, 𝒢'.D m⁆ = 0 :=
  dEq_29 pderivGt 𝒢' fun l => by
    rw [Derivation.commutator_apply, valueEqZero_1229, valueEqZero_1229, sub_zero, Derivation.zero_apply]
/-- 证明 𝒢'.D (ε.e i) = lift ε (𝒢.D i)。 -/ theorem liftEq_44 (i : Fin 𝒢.s) : 𝒢'.D (ε.e i) = lift ε (𝒢.D i) := by
  refine liftEq_31 pderivGt ε _ _ (fun k => ?_) fun l hl => ?_
  · rw [𝒢'.dual, 𝒢.dual]
    by_cases h : i = k
    · subst h
      simp
    · simp [h, ε.e.injective.ne h]
  · simp [𝒢'.dual, show ε.e i ≠ l from fun h => hl ⟨i, h⟩]
end LiftCond_16
open LiftCond_16 in
/-- 证明条件 LiftCond_16。 -/ theorem liftCond_23 : LiftCond_16 := by
  intro pderivGt el 𝒢 𝒢' ε X L κ β _ _ v u hX hb
  obtain ⟨c, mapZeroMapPow, hSingleEq_30, hSingleEq_29⟩ := singleEq_43 ε.e
  have hle : 𝒢.s ≤ 𝒢'.s := by simpa using Fintype.card_le_of_embedding ε.e
  let v' : κ ⊕ Fin (𝒢'.s - 𝒢.s) → Derivation ℚ 𝒢'.K 𝒢'.K := Sum.elim (fun i => lift ε (v i)) fun m => 𝒢'.D (c m)
  let u' : β → Derivation ℚ 𝒢'.K 𝒢'.K := fun b => lift ε (u b)
  refine ⟨𝒢'.s - 𝒢.s, v', u', ⟨⟨?_, ?_⟩, ?_⟩, fun x => ⟨fun i => liftEq_39 pderivGt ε _ x,
    fun m => (ε.deriv x).2 _ (hSingleEq_30 m), fun i => liftEq_39 pderivGt ε _ x⟩, fun hinv => ?_⟩
  · have : FiniteDimensional 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Finite.of_basis (basisDerivation_4 pderivGt 𝒢)
    have htop : Submodule.span 𝒢.K (Set.range (Sum.elim v u)) = ⊤ :=
      hb.1.1.span_eq_top_of_card_eq_finrank' (by rw [finrankEq_140 pderivGt, Fintype.card_sum, hb.2])
    refine linearIndependent_of_top_le_span_of_card_eq_finrank
      ((topLeSubmod_5 pderivGt 𝒢').trans (Submodule.span_le.2 ?_)) ?_
    · rintro _ ⟨l, rfl⟩
      by_cases hl : l ∈ Set.range ε.e
      · obtain ⟨i, rfl⟩ := hl
        have hi : 𝒢.D i ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) := htop ▸ Submodule.mem_top
        obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hi
        rw [liftEq_44 pderivGt ε, ← hp, liftEq_37 pderivGt ε]
        refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        rcases a with i' | b'
        · exact ⟨.inl (.inl i'), rfl⟩
        · exact ⟨.inr b', rfl⟩
      · obtain ⟨m, rfl⟩ := hSingleEq_29 l hl
        exact Submodule.subset_span ⟨.inl (.inr m), rfl⟩
    · rw [finrankEq_140 pderivGt]
      simp only [Fintype.card_sum, Fintype.card_fin]
      have := hb.2
      omega
  · rintro ((i | m) | b) l
    · exact liftAux_36 ε el (by omega) (fun k => hb.1.2 (.inl i) k) l
    · exact ((pderivGt ℚ 𝒢' 0 X L).2.1 hX).1.2 (c m) l
    · exact liftAux_36 ε el (by omega) (fun k => hb.1.2 (.inr b) k) l
  · simp only [Fintype.card_sum, Fintype.card_fin]
    have := hb.2
    omega
  · refine submodSpanAux_48 v' fun a b => ?_
    rcases a with i | m <;> rcases b with i' | m'
    · obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
        (hinv _ (Submodule.subset_span ⟨i, rfl⟩) _ (Submodule.subset_span ⟨i', rfl⟩))
      change ⁅lift ε (v i), lift ε (v i')⁆ ∈ _
      rw [liftEq_35 pderivGt ε, ← hp, liftEq_37 pderivGt ε]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl a, rfl⟩)
    · change ⁅lift ε (v i), 𝒢'.D (c m')⁆ ∈ _
      rw [liftEqZero_10 pderivGt ε _ (hSingleEq_30 m')]
      exact zero_mem _
    · change ⁅𝒢'.D (c m), lift ε (v i')⁆ ∈ _
      rw [← lie_skew, liftEqZero_10 pderivGt ε _ (hSingleEq_30 m), neg_zero]
      exact zero_mem _
    · change ⁅𝒢'.D (c m), 𝒢'.D (c m')⁆ ∈ _
      rw [valueEqZero_915 pderivGt]
      exact zero_mem _
end Arithmetic.V.SharpForm
end
end

/- P.M20902 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.MatrixCondCond_5
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc
open Fintype (card)
/-- 证明 z.val x = z.φ ⟨x, hx⟩。 -/ private theorem pointEq {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by
  simp [Arithmetic.V.PtA.val, hx]
/-- 证明 z.val 0 = 0。 -/ private theorem valueEqZero_112 {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F) : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem]
  exact map_zero z.φ
/-- 证明 z.val (x + y) = z.val x + z.val y。 -/ private theorem addEq_992 {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [pointEq z (z.A.add_mem hx hy), pointEq z hx, pointEq z hy, ← map_add]
  rfl
/-- 证明 z.val (x * y) = z.val x * z.val y。 -/ private theorem mulEq_138 {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [pointEq z (z.A.mul_mem hx hy), pointEq z hx, pointEq z hy, ← map_mul]
  rfl
/-- 给出 z.val (∑ i ∈ s, x i) 的等价表达式。 -/ private theorem sumEq_777 {K F σ : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F) (s : Finset σ) (x : σ → K)
    (hx : ∀ i ∈ s, x i ∈ z.A) : z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valueEqZero_112 z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      addEq_992 z (hx i (Finset.mem_insert_self i s)) (z.A.sum_mem fun k hk => hx k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => hx k (Finset.mem_insert_of_mem hk)]
/-- 给出 (∑ m ∈ s, N m • e m) x 的等价表达式。 -/ private theorem weightedDerivationSumApply {K σ : Type} [Field K] [CharZero K] (s : Finset σ) (N : σ → K)
    (e : σ → Derivation ℚ K K) (x : K) : (∑ m ∈ s, N m • e m) x = ∑ m ∈ s, N m * e m x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]
/-- 证明条件 𝒢.MidMask a X L' k'。 -/ private theorem sizeDim {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ} (h : 𝒢.MidMask a X L k)
    (hL : a ≤ L') (hle : L' + dimA a k' ≤ L + dimA a k) : 𝒢.MidMask a X L' k' := by
  obtain ⟨h1, -, h3, h4⟩ := h
  refine ⟨h1, hL, h3, fun H hH hS => h4 H hH ?_⟩
  obtain ⟨hd, hn⟩ := hS
  have htLeRk : size (L' + dimA a k') ≤ size (L + dimA a k) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hle)
  exact ⟨hd.trans htLeRk, hn.trans (Nat.pow_le_pow_right (by omega) htLeRk)⟩
/-- 证明 dimA a 2 + dimA a 2 ≤ dimA a 4。 -/ private theorem dimBound_50 (a : ℕ) : dimA a 2 + dimA a 2 ≤ dimA a 4 := by
  unfold dimA
  have hB : 2 ≤ (1000 * (a + 1)) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  have : (1000 * (a + 1)) ^ 4 = (1000 * (a + 1)) ^ 2 * (1000 * (a + 1)) ^ 2 := by ring
  rw [this]
  nlinarith
/-- 证明条件 MidMask。 -/ private theorem dimAux_28 {F : Type} [Field F] {𝒢 : Germ F} {a X L : ℕ} (h : 𝒢.MidMask a X L 4) :
    𝒢.MidMask a X L 2 ∧ 𝒢.MidMask a X (L + dimA a 2) 2 := by
  have := dimBound_50 a
  have ha := h.2.1
  exact ⟨sizeDim h ha (by omega), sizeDim h (by omega) (by omega)⟩
/-- 证明向量族的线性无关性。 -/ private theorem linearIndependentRow_2 {R m n p : Type} [Field R] [Fintype m] [Fintype n] {A : Matrix m n R}
    {B : Matrix n p R} (hA : LinearIndependent R A.row) (hB : LinearIndependent R B.row) :
    LinearIndependent R (A * B).row := by
  rw [Fintype.linearIndependent_iff] at hA hB ⊢
  intro g hg
  apply hA g
  have hvAux : g ᵥ* (A * B) = 0 := by
    ext l
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row] using congrFun hg l
  rw [← Matrix.vecMul_vecMul] at hvAux
  have h2 := hB (g ᵥ* A) (by
    ext l
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row] using congrFun hvAux l)
  ext k
  simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row] using h2 k
/-- 证明向量族的线性无关性。 -/ private theorem linearIndependentRow_7 {R m n : Type} [Field R] [Fintype m] [Fintype n] {A : Matrix m n R}
    (h : A.rank = card m) : LinearIndependent R A.row := by
  rw [linearIndependent_iff_card_eq_finrank_span, ← h, Matrix.rank_eq_finrank_span_row]
  rfl
/-- 证明条件 CoeffCond_6 w r (x ∘ j) (u ∘ j)。 -/ private theorem coeffCond_36 {ι ι' : Type} {w : Option Nat.Primes} {r : ℝ} {x u : ι' → ℚ} (j : ι → ι')
    (h : CoeffCond_6 w r x u) : CoeffCond_6 w r (x ∘ j) (u ∘ j) := by
  cases w with
  | none => exact fun l => h (j l)
  | some q =>
    obtain ⟨c, hc, hl⟩ := h
    exact ⟨c, hc, fun l => hl (j l)⟩
section ProjVarsCond3
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
/-- 证明向量族的线性无关性。 -/ theorem linearIndependentElim {κ κ' β : Type} {b : κ → V} {v : κ' → V} {u : β → V}
    (hb : LinearIndependent K b) (hspanA : Submodule.span K (Set.range b) = Submodule.span K (Set.range v))
    (hvu : LinearIndependent K (Sum.elim v u)) : LinearIndependent K (Sum.elim b u) := by
  have h := linearIndependent_sum.1 hvu
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at h
  exact hb.sum_type h.2.1 (hspanA ▸ h.2.2)
/-- 证明 card κ = card κ'。 -/ theorem cardEq_122 {κ κ' : Type} [Fintype κ] [Fintype κ'] {b : κ → V} {v : κ' → V}
    (hb : LinearIndependent K b) (hvAux : LinearIndependent K v)
    (hspanA : Submodule.span K (Set.range b) = Submodule.span K (Set.range v)) : card κ = card κ' := by
  rw [← finrank_span_eq_card hb, ← finrank_span_eq_card hvAux, hspanA]
end ProjVarsCond3
variable {F : Type} [Field F] [CharZero F]
omit [CharZero F] in
/-- 给出 𝒢.mvPIffEval (Sum.elim d e) f 的等价表达式。 -/ theorem elimEqMatrix_3 (𝒢 : Germ F) {κ κ' ι : Type} (d : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (e : κ' → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) :
    𝒢.mvPIffEval (Sum.elim d e) f = Matrix.fromRows (𝒢.mvPIffEval d f) (𝒢.mvPIffEval e f) := by
  ext (i | i) l <;> rfl
omit [CharZero F] in
/-- 给出 𝒢.mvPIffEval b f 的等价表达式。 -/ theorem mulEq_466 (𝒢 : Germ F) {μ ν ι : Type} [Fintype ν] (b : μ → Derivation ℚ 𝒢.K 𝒢.K)
    (e : ν → Derivation ℚ 𝒢.K 𝒢.K) (N : Matrix μ ν 𝒢.K) (f : ι → 𝒢.K) (hb : ∀ y, b y = ∑ m, N y m • e m)
    (hN : ∀ y m, N y m ∈ 𝒢.z.A) (he : ∀ m l, e m (f l) ∈ 𝒢.z.A) :
    𝒢.mvPIffEval b f = N.map 𝒢.z.val * 𝒢.mvPIffEval e f := by
  ext y l
  simp only [Germ.mvPIffEval, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, hb y, weightedDerivationSumApply]
  rw [sumEq_777 _ _ _ fun m _ => 𝒢.z.A.mul_mem (hN y m) (he m l)]
  exact Finset.sum_congr rfl fun m _ => mulEq_138 _ (hN y m) (he m l)
/-- 证明 d 属于右端集合。 -/ theorem dMemSubmod_2 (injectiveAlgebraMap_25 : CharZeroGermCond) {𝒢 : Germ F} {X L : ℕ} {κ β : Type} [Fintype κ] [Fintype β]
    {v : κ → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} (h : 𝒢.Eval2 X L v u)
    (d : Derivation ℚ 𝒢.K 𝒢.K) : d ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) := by
  have hD := (injectiveAlgebraMap_25 F 𝒢 0 0 0).2.2.1
  have htop : Submodule.span 𝒢.K (Set.range 𝒢.D) = ⊤ := by
    refine eq_top_iff.2 fun d' _ => ?_
    rw [hD d']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Finite.of_fg_top ⟨(Set.finite_range 𝒢.D).toFinset, by simpa using htop⟩
  have h1 := finrank_span_eq_card h.1.1
  have h2 := finrank_range_le_card (R := 𝒢.K) 𝒢.D
  have hW : Submodule.span 𝒢.K (Set.range (Sum.elim v u)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [h1, Fintype.card_sum, h.2]
    rw [Set.finrank, htop, finrank_top] at h2
    simpa using h2
  rw [hW]
  exact Submodule.mem_top
/-- 选取满足条件的矩阵 N。 -/ theorem mvPolyNeRange (hlength : PrimeCharPCond_4) {𝒢 : Germ F} {a X L : ℕ} {μ ν : Type} [Fintype μ] [Fintype ν]
    {d : μ → Derivation ℚ 𝒢.K 𝒢.K} {e : ν → Derivation ℚ 𝒢.K 𝒢.K} (hR : 𝒢.MidMask a X L 2) (he : 𝒢.LeadInlCarrier X L e)
    (hd : ∀ y i, 𝒢.CoeffEvalH X L (d y (𝒢.T i))) (hspanA : ∀ y, d y ∈ Submodule.span 𝒢.K (Set.range e)) :
    ∃ N : Matrix μ ν 𝒢.K, (∀ y m, 𝒢.CoeffEvalH X (L + dimA a 2) (N y m)) ∧ ∀ y, d y = ∑ m, N y m • e m := by
  have hc := ((hlength F 𝒢 a X L hR).2.2 ν e he).2.1
  choose N hN using fun y => (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 (hspanA y)
  refine ⟨Matrix.of N, fun y m => hc (N y) (fun i => ?_) m, fun y => (hN y).symm⟩
  rw [hN y]
  exact hd y i
/-- 证明向量族的线性无关性。 -/ theorem linearIndependentGtRow (injectiveAlgebraMap_25 : CharZeroGermCond) (hlength : PrimeCharPCond_4) {𝒢 : Germ F} {a X L : ℕ} {κ μ ι : Type}
    [Fintype κ] [Fintype μ] [Fintype ι] {d : κ → Derivation ℚ 𝒢.K 𝒢.K} {e : μ → Derivation ℚ 𝒢.K 𝒢.K}
    {f : ι → 𝒢.K} (hR : 𝒢.MidMask a X L 4) (hμ : card μ ≤ a) (hd : 𝒢.LeadInlCarrier X L d) (he : 𝒢.LeadInlCarrier X L e)
    (hf : ∀ l, 𝒢.CoeffEvalH X L (f l)) (hspanA : ∀ i, d i ∈ Submodule.span 𝒢.K (Set.range e))
    (hind : LinearIndependent F (𝒢.mvPIffEval e f).row) : LinearIndependent F (𝒢.mvPIffEval d f).row := by
  obtain ⟨hR2Impl, hDepthEqBy_2⟩ := dimAux_28 hR
  obtain ⟨N, hDimEq_10, hN⟩ := mvPolyNeRange hlength hR2Impl he hd.2 hspanA
  have germAux_15 : ∀ m l, e m (f l) ∈ 𝒢.z.A := fun m l =>
    ((injectiveAlgebraMap_25 F 𝒢 a X L).2.2.2.2.2.1 (f l) (e m) hR2Impl (hf l) (he.2 m)).1
  have hLinearIndependentEqBy_13 : LinearIndependent 𝒢.K N.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hm : ∀ m, ∑ y, g y * N y m = 0 := fun m => by
      simpa [Finset.sum_apply, Matrix.row] using congrFun hg m
    apply Fintype.linearIndependent_iff.1 hd.1 g
    calc ∑ y, g y • d y = ∑ y, ∑ m, (g y * N y m) • e m := by
          simp_rw [hN, Finset.smul_sum, smul_smul]
      _ = ∑ m, (∑ y, g y * N y m) • e m := by
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_smul]
      _ = 0 := by simp [hm]
  have hrank : (N.map 𝒢.z.val).rank = card κ := by
    rw [(hlength F 𝒢 a X (L + dimA a 2) hDepthEqBy_2).1 κ μ N hμ hDimEq_10]
    exact hLinearIndependentEqBy_13.rank_matrix
  rw [mulEq_466 𝒢 d e N f hN (fun y m => (hDimEq_10 y m).1) germAux_15]
  exact linearIndependentRow_2 (linearIndependentRow_7 hrank) hind
/-- 证明向量族的线性无关性。 -/ theorem linearIndependentElim_2 (injectiveAlgebraMap_25 : CharZeroGermCond) (hlength : PrimeCharPCond_4) {𝒢 𝒢' : Germ ℚ}
    (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') {a X L X₀ L₀ n : ℕ} {ι ι' κ β τ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype β]
    [Fintype τ] (f : ι → 𝒢.K) (F' : ι' → 𝒢'.K) (j : ι → ι') (hF : ∀ l, F' (j l) = ε.j (f l))
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (v' : κ ⊕ Fin n → Derivation ℚ 𝒢'.K 𝒢'.K)
    (u' : β → Derivation ℚ 𝒢'.K 𝒢'.K)
    (hlift : ∀ y, (∀ i, v' (.inl i) (ε.j y) = ε.j (v i y)) ∧ (∀ i, v' (.inr i) (ε.j y) = 0) ∧
      ∀ i, u' i (ε.j y) = ε.j (u i y))
    (c : τ → 𝒢'.K) (hT : ∀ k ∉ Set.range ε.e, 𝒢'.T k ∈ Set.range c)
    (hc : ∀ i, c i ∈ Set.range F' ∨ c i + 1 ∈ Set.range F') (hR : 𝒢.MidMask a X₀ L₀ 2) (hR' : 𝒢'.MidMask a X L 4)
    (hτ : card τ ≤ a) (hf : ∀ l, 𝒢.CoeffEvalH X₀ L₀ (f l)) (hB : 𝒢.Eval2 X₀ L₀ v u) (hB' : 𝒢'.Eval2 X L v' u')
    (hcR : ∀ i, 𝒢'.CoeffEvalH X L (c i)) (hind : LinearIndependent ℚ (𝒢.mvPIffEval (Sum.elim v u) f).row) :
    LinearIndependent ℚ (𝒢'.mvPIffEval (Sum.elim v' u') F').row := by
  obtain ⟨hDepthEqBy_2, hDimHR⟩ := dimAux_28 hR'
  have hFinrankEq_32 := injectiveAlgebraMap_25 ℚ 𝒢 a X₀ L₀
  have hMulEqMulAssoc := injectiveAlgebraMap_25 ℚ 𝒢' a X L
  let M : Matrix (Fin n) τ 𝒢'.K := Matrix.of fun i t => v' (.inr i) (c t)
  have hDimEq_2 : ∀ i t, 𝒢'.CoeffEvalH X (L + dimA a 2) (M i t) := fun i t =>
    hMulEqMulAssoc.2.2.2.2.2.1 (c t) _ hDepthEqBy_2 (hcR t) (hB'.1.2 (.inl (.inr i)))
  have hLinearIndependentEqBy_7 : LinearIndependent 𝒢'.K M.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    obtain ⟨d, hd⟩ : ∃ d : Derivation ℚ 𝒢'.K 𝒢'.K, d = ∑ i, g i • v' (.inr i) := ⟨_, rfl⟩
    have hdc : ∀ t, d (c t) = 0 := fun t => by
      have := congrFun hg t
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row, M, Matrix.of_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [hd, weightedDerivationSumApply]
      exact this
    have hdj : ∀ y, d (ε.j y) = 0 := fun y => by
      rw [hd, weightedDerivationSumApply]
      simp [(hlift y).2.1]
    have hdT : ∀ k, d (𝒢'.T k) = 0 := fun k => by
      by_cases hk : k ∈ Set.range ε.e
      · obtain ⟨i, rfl⟩ := hk
        rw [ε.coord]
        exact hdj _
      · obtain ⟨t, ht⟩ := hT k hk
        rw [← ht]
        exact hdc t
    have hd0Aux : d = 0 := by
      rw [hMulEqMulAssoc.2.2.1 d]
      simp [hdT]
    have hvAux := hB'.1.1.comp (Sum.inl ∘ Sum.inr) (Sum.inl_injective.comp Sum.inr_injective)
    exact Fintype.linearIndependent_iff.1 hvAux g (by rw [← hd0Aux, hd]; rfl)
  have hRankEqCard : (M.map 𝒢'.z.val).rank = card (Fin n) := by
    rw [(hlength ℚ 𝒢' a X (L + dimA a 2) hDimHR).1 (Fin n) τ M hτ hDimEq_2]
    exact hLinearIndependentEqBy_7.rank_matrix
  have hAlgebraMapEq_113 := linearIndependentRow_7 hRankEqCard
  have hmem : ∀ r l, Sum.elim v u r (f l) ∈ 𝒢.z.A := fun r l =>
    (hFinrankEq_32.2.2.2.2.2.1 (f l) (Sum.elim v u r) hR (hf l) (hB.1.2 r)).1
  have hvo : ∀ i l, 𝒢'.z.val (v' (.inl i) (F' (j l))) = 𝒢.z.val (v i (f l)) := fun i l => by
    rw [hF, (hlift _).1 i]
    exact (arithmeticMem_4 ε (hmem (.inl i) l)).2
  have huo : ∀ b l, 𝒢'.z.val (u' b (F' (j l))) = 𝒢.z.val (u b (f l)) := fun b l => by
    rw [hF, (hlift _).2.2 b]
    exact (arithmeticMem_4 ε (hmem (.inr b) l)).2
  have hno : ∀ i l, 𝒢'.z.val (v' (.inr i) (F' (j l))) = 0 := fun i l => by
    rw [hF, (hlift _).2.1 i]
    exact valueEqZero_112 _
  rw [Fintype.linearIndependent_iff]
  intro α hα
  have hcol : ∀ l', (∑ i, α (.inl (.inl i)) * 𝒢'.z.val (v' (.inl i) (F' l')) +
      ∑ i, α (.inl (.inr i)) * 𝒢'.z.val (v' (.inr i) (F' l'))) +
      ∑ b, α (.inr b) * 𝒢'.z.val (u' b (F' l')) = 0 := fun l' => by
    have := congrFun hα l'
    simpa only [Finset.sum_apply, Pi.smul_apply, Matrix.row, Germ.mvPIffEval, Matrix.of_apply, smul_eq_mul,
      Pi.zero_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using this
  have elimPos := Fintype.linearIndependent_iff.1 hind
    (Sum.elim (fun i => α (.inl (.inl i))) fun b => α (.inr b)) (by
      ext l
      have := hcol (j l)
      simp only [hvo, huo, hno, mul_zero, Finset.sum_const_zero, add_zero] at this
      simpa only [Finset.sum_apply, Pi.smul_apply, Matrix.row, Germ.mvPIffEval, Matrix.of_apply, smul_eq_mul,
        Pi.zero_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using this)
  have h1 : ∀ i, α (.inl (.inl i)) = 0 := fun i => elimPos (.inl i)
  have h3 : ∀ b, α (.inr b) = 0 := fun b => elimPos (.inr b)
  have hnew := Fintype.linearIndependent_iff.1 hAlgebraMapEq_113 (fun i => α (.inl (.inr i))) (by
    ext t
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row, Matrix.map_apply, M, Matrix.of_apply, smul_eq_mul,
      Pi.zero_apply]
    have hValIff : ∃ l', ∀ i, v' (.inr i) (F' l') = v' (.inr i) (c t) := by
      rcases hc t with ⟨l', hl'⟩ | ⟨l', hl'⟩
      · exact ⟨l', fun i => by rw [hl']⟩
      · exact ⟨l', fun i => by rw [hl', map_add, Derivation.map_one_eq_zero, add_zero]⟩
    obtain ⟨l', hl'⟩ := hValIff
    have := hcol l'
    simp only [h1, h3, zero_mul, Finset.sum_const_zero, zero_add, add_zero, hl'] at this
    exact this)
  rintro ((i | i) | b)
  · exact h1 i
  · exact hnew i
  · exact h3 b
/-- 证明条件 PolyNatDegreeCond_2。 -/ theorem mulGt_35 {𝒢 : Germ ℚ} {ι ι' κ κ' ν μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    [Fintype ν] [Fintype μ] (F' : ι' → 𝒢.K) (j : ι → ι') (x : ι → ℚ) (V : Matrix κ ι ℚ) (θ : κ → ℚ) (ε : ℝ)
    (hS : PolyNatDegreeCond_2 x V ε θ) (hx : ∀ l, x l = 𝒢.z.val (F' (j l))) (e : ν → Derivation ℚ 𝒢.K 𝒢.K)
    (P : Matrix ν κ ℚ) (hP : (𝒢.mvPIffEval e F').submatrix id j = P * V) (germAux_15 : ∀ m l, e m (F' l) ∈ 𝒢.z.A)
    (t g : κ' → 𝒢.K) (ϑ : ℚ)
    (hω : ∀ m, aevalAux_2 t g (e m) ∈ 𝒢.z.A ∧ ϑ * 𝒢.z.val (aevalAux_2 t g (e m)) = (P *ᵥ θ) m)
    (b : μ → Derivation ℚ 𝒢.K 𝒢.K) (N : Matrix μ ν 𝒢.K) (hN : ∀ y m, N y m ∈ 𝒢.z.A)
    (hb : ∀ y, b y = ∑ m, N y m • e m) :
    PolyNatDegreeCond_2 (𝒢.z.val ∘ F') (𝒢.mvPIffEval b F') ε (fun y => ϑ * 𝒢.z.val (aevalAux_2 t g (b y))) := by
  intro w c' hc'
  have hψ : (fun y => ϑ * 𝒢.z.val (aevalAux_2 t g (b y))) = N.map 𝒢.z.val *ᵥ (P *ᵥ θ) := by
    ext y
    have canonicalHeights_8 : aevalAux_2 t g (b y) = ∑ m, N y m * aevalAux_2 t g (e m) := by
      simp only [aevalAux_2, hb y, weightedDerivationSumApply, Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring
    rw [canonicalHeights_8, sumEq_777 _ _ _ fun m _ => 𝒢.z.A.mul_mem (hN y m) (hω m).1, Finset.mul_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h := (hω m).2
    simp only [Matrix.mulVec, dotProduct] at h
    rw [mulEq_138 _ (hN y m) (hω m).1, ← h]
    ring
  rw [hψ, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
  apply hS
  have hxj : x = (𝒢.z.val ∘ F') ∘ j := funext hx
  have hvAux : (c' ᵥ* N.map 𝒢.z.val ᵥ* P) ᵥ* V = (c' ᵥ* 𝒢.mvPIffEval b F') ∘ j := by
    rw [Matrix.vecMul_vecMul, ← hP, mulEq_466 𝒢 b e N F' hb hN germAux_15, ← Matrix.vecMul_vecMul]
    rfl
  rw [hvAux, hxj]
  exact coeffCond_36 j hc'
end Arithmetic.V.SharpForm.MatrixCondCond_5
end
end

/- P.M37300 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.LiftCond_10
open Matrix Arithmetic.V.RationalAbc
open Fintype (card)
/-- 给出 elimPadicNorm w (x * y) 的等价表达式。 -/ private theorem mulEq_181 (w : Option Nat.Primes) (x y : ℚ) : elimPadicNorm w (x * y) = elimPadicNorm w x * elimPadicNorm w y := by
  cases w with
  | none => simp [elimPadicNorm, abs_mul]
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    simp [elimPadicNorm, padicNorm.mul]
/-- 证明 elimPadicNorm w 1 = 1。 -/ private theorem oneEq_62 (w : Option Nat.Primes) : elimPadicNorm w 1 = 1 := by
  cases w with
  | none => simp [elimPadicNorm]
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    simp [elimPadicNorm]
/-- 给出 elimPadicNorm w (x ^ n) 的等价表达式。 -/ private theorem powEq_524 (w : Option Nat.Primes) (x : ℚ) (n : ℕ) : elimPadicNorm w (x ^ n) = elimPadicNorm w x ^ n := by
  induction n with
  | zero => simp [oneEq_62]
  | succ n ih => rw [pow_succ, mulEq_181, ih, pow_succ]
/-- 证明 elimPadicNorm w x 为正。 -/ private theorem valuePos_44 (w : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) : 0 < elimPadicNorm w x := by
  cases w with
  | none => simpa [elimPadicNorm] using hx
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h := lt_of_le_of_ne (padicNorm.nonneg (p := (q : ℕ)) x) (fun h => hx (padicNorm.zero_of_padicNorm_eq_zero h.symm))
    simpa [elimPadicNorm] using h
/-- 证明条件 ComputableFactorialCond x V U G'。 -/ theorem germAux_3 {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (hG : G' ≤ G) (h : ComputableFactorialCond x V U G) : ComputableFactorialCond x V U G' := by
  obtain ⟨o, ho, hs, hb⟩ := h
  exact ⟨o, ho, hG.trans hs, hb⟩
/-- 证明条件 ComputableFactorialCond。 -/ theorem cardLog_3 {ι ι' κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] (x : ι → ℚ)
    (x' : ι' → ℚ) (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (U' : Matrix β ι' ℚ) (G : ℝ) (c : Option Nat.Primes → ℚ)
    (hc : ∀ w, c w ≠ 0) (hfin : (Function.support fun w => c w - 1).Finite)
    (hlift : ∀ w (y : β → ℚ), CoeffCond_6 w 1 x' (y ᵥ* U') → ∃ y' : κ → ℚ, CoeffCond_6 w 1 x (y' ᵥ* V + (c w • y) ᵥ* U))
    (h : ComputableFactorialCond x V U G) : ComputableFactorialCond x' (matrixEmpty ι') U' (G + card β * ∑ᶠ w, Real.log (elimPadicNorm w (c w))) := by
  obtain ⟨o, ho, hs, hb⟩ := h
  set l : Option Nat.Primes → ℝ := fun w => Real.log (elimPadicNorm w (c w)) with hl
  have hSupportEqBy_15 : (Function.support l).Finite := by
    refine hfin.subset fun w hw => ?_
    intro h1
    apply hw
    simp only [hl]
    rw [sub_eq_zero.1 h1, oneEq_62, Real.log_one]
  have hSupportEq_13 : (Function.support fun w => (card β : ℝ) * l w).Finite :=
    hSupportEqBy_15.subset (Function.support_mul_subset_right _ _)
  refine ⟨fun w => o w + card β * l w, (ho.union hSupportEq_13).subset (Function.support_add _ _), ?_, ?_⟩
  · rw [finsum_add_distrib ho hSupportEq_13, ← mul_finsum]
    linarith
  · intro w C' C hC
    have mulLeAdd : ∀ a, CoeffCond_6 w 1 x' (C a ᵥ* U') := by
      intro a
      have := hC a
      have e : (C' * matrixEmpty ι' + C * U') a = C a ᵥ* U' := by
        simp [matrixEmpty]
        rfl
      rwa [e] at this
    choose y' hy' using fun a => hlift w (C a) (mulLeAdd a)
    have key := hb w (Matrix.of y') (c w • C) (by
      intro a
      have e : (Matrix.of y' * V + (c w • C) * U) a = y' a ᵥ* V + (c w • C a) ᵥ* U := by
        rfl
      rw [e]
      exact hy' a)
    rw [Matrix.det_smul, mulEq_181, powEq_524] at key
    have hpos : 0 < elimPadicNorm w (c w) ^ card β := pow_pos (valuePos_44 w (hc w)) _
    have hexpAux : elimPadicNorm w (c w) ^ card β = Real.exp (card β * l w) := by
      simp only [hl]
      rw [← Real.log_pow, Real.exp_log hpos]
    rw [hexpAux] at key
    show elimPadicNorm w C.det ≤ Real.exp (-(o w + card β * l w))
    rw [show -(o w + card β * l w) = -o w - card β * l w by ring, Real.exp_sub]
    rw [le_div_iff₀ (Real.exp_pos _)]
    linarith [mul_comm (Real.exp (card β * l w)) (elimPadicNorm w C.det)]
end Arithmetic.V.SharpForm.LiftCond_10
end
end

end

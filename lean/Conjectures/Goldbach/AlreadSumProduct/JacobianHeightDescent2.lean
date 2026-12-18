import Conjectures.Goldbach.AlreadSumProduct.SizeArithmetic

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

/-! 按导子个数下降，估计导数矩阵的行空间。比较函数芽的深度与表示所需的规模。 -/

/- P.M67560 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
namespace DualCondLiftCondCond
/-- 归纳得 w n ≤ n。 -/ theorem nBound_5 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (n : ℕ) : w n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc w ((n : F) + 1) ≤ w n + w 1 := w.add_le _ _
      _ ≤ n + 1 := by rw [w.map_one]; linarith
/-- 证明 w k ≤ k.natAbs。 -/ theorem natAbsIsNonarchimedean_2 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (k : ℤ) : w k ≤ k.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using nBound_5 w n
  · simpa [w.map_neg] using nBound_5 w n
/-- 估计 w (aeval v q) 的上界。 -/ theorem mvPolyLeSupport_2 {F μ : Type} [Field F] (w : AbsoluteValue F ℝ) (v : μ → F) (hvAux : ∀ m, w (v m) ≤ 1)
    (q : MvPolynomial μ ℤ) : w (aeval v q) ≤ submoduleMatrix.NumberFieldSide.supportCoeff q := by
  rw [aeval_def, eval₂_eq, submoduleMatrix.NumberFieldSide.supportCoeff, Nat.cast_sum]
  refine (w.sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [w.map_mul, w.map_prod]
  have h1 : ∏ i ∈ s.support, w (v i ^ s i) ≤ 1 := by
    apply Finset.prod_le_one₀
    all_goals intro i _
    all_goals first
      | exact w.nonneg _
      | (rw [w.map_pow]; exact pow_le_one₀ (w.nonneg _) (hvAux i))
  have h2 : w (algebraMap ℤ F (q.coeff s)) ≤ (q.coeff s).natAbs := by
    rw [algebraMap_int_eq, eq_intCast]; exact natAbsIsNonarchimedean_2 w _
  calc _ ≤ ((q.coeff s).natAbs : ℝ) * 1 :=
        mul_le_mul h2 h1 (Finset.prod_nonneg fun _ _ => w.nonneg _) (Nat.cast_nonneg _)
    _ = _ := mul_one _
/-- 估计 w β 的上界。 -/ theorem maxBound_11 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (p : Polynomial F) (hp : p ≠ 0) {β : F}
    (hβ : p.eval β = 0) :
    w β ≤ max 1 ((∑ i ∈ Finset.range p.natDegree, w (p.coeff i)) / w p.leadingCoeff) := by
  rcases le_or_gt (w β) 1 with h | h
  · exact le_max_of_le_left h
  refine le_max_of_le_right ?_
  have hlc : 0 < w p.leadingCoeff := w.pos (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hsum : p.leadingCoeff * β ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i * β ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at hβ
    rw [Polynomial.leadingCoeff]
    linear_combination hβ
  have key : w p.leadingCoeff * w β ^ p.natDegree ≤
      (∑ i ∈ Finset.range p.natDegree, w (p.coeff i)) * w β ^ (p.natDegree - 1) := by
    calc w p.leadingCoeff * w β ^ p.natDegree = w (∑ i ∈ Finset.range p.natDegree, p.coeff i * β ^ i) := by
          rw [← w.map_pow, ← w.map_mul, hsum, w.map_neg]
      _ ≤ ∑ i ∈ Finset.range p.natDegree, w (p.coeff i) * w β ^ (p.natDegree - 1) := by
        refine (w.sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [w.map_mul, w.map_pow]
        have := Finset.mem_range.mp hi
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.le (by omega)) (w.nonneg _)
      _ = _ := (Finset.sum_mul ..).symm
  rw [le_div_iff₀ hlc]
  cases hn : p.natDegree with
  | zero =>
    rw [hn] at key
    simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, zero_mul] at key
    linarith
  | succ k =>
    rw [hn, Nat.add_sub_cancel, pow_succ] at key
    have ht : 0 < w β ^ k := pow_pos (by linarith) _
    refine le_of_mul_le_mul_right ?_ ht
    nlinarith [key]
/-- 化简左端为 0。 -/ theorem evalEq_87 {K F μ : Type} [Field K] [Field F] (z : PtA K F) (y : μ → K) (hy : ∀ m, y m ∈ z.A) {b : K}
    (hb : b ∈ z.A) (P : Polynomial (MvPolynomial μ ℤ)) (h : P.eval₂ (aeval y).toRingHom b = 0) :
    P.eval₂ (aeval (z.val ∘ y)).toRingHom (z.val b) = 0 := by
  let ψ : MvPolynomial μ ℤ →+* z.A := (aeval fun m => (⟨y m, hy m⟩ : z.A)).toRingHom
  have h1 : z.A.subtype.comp ψ = (aeval y).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · exact RingHom.congr_fun (RingHom.ext_int ((z.A.subtype.comp ψ).comp C) (((aeval y).toRingHom).comp C)) r
    · simp [ψ]
  have h2 : z.φ.comp ψ = (aeval (z.val ∘ y)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · exact RingHom.congr_fun (RingHom.ext_int ((z.φ.comp ψ).comp C) (((aeval (z.val ∘ y)).toRingHom).comp C)) r
    · simp [ψ, PtA.val, hy i]
  have h3 : P.eval₂ ψ ⟨b, hb⟩ = 0 := by
    apply Subtype.ext
    have := Polynomial.hom_eval₂ P ψ z.A.subtype ⟨b, hb⟩
    rw [h1] at this
    show z.A.subtype _ = z.A.subtype 0
    rw [map_zero]
    exact this.trans h
  have h4 := Polynomial.hom_eval₂ P ψ z.φ ⟨b, hb⟩
  rw [h3, map_zero, h2] at h4
  have h5 : z.φ ⟨b, hb⟩ = z.val b := by simp [PtA.val, hb]
  rw [← h5]
  exact h4.symm
/-- 证明 2 ≤ size k。 -/ theorem sizeBound_4P2377 (k : ℕ) : 2 ≤ size k :=
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
/-- 以 size (L + dimA a 4) 作为左端的上界。 -/ theorem sizeBound_29 (a L : ℕ) : size (L + dimA a 3) * size (L + dimA a 3) ≤ size (L + dimA a 4) := by
  have hc : dimA a 3 + 1 ≤ dimA a 4 := by
    unfold dimA
    have h1 : 1 ≤ (1000 * (a + 1)) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h2 : (1000 * (a + 1)) ^ 4 = (1000 * (a + 1)) ^ 3 * (1000 * (a + 1)) := pow_succ _ _
    nlinarith
  calc size (L + dimA a 3) * size (L + dimA a 3) = size (L + dimA a 3 + 1) := by
        unfold size; rw [pow_succ, pow_mul, sq]
    _ ≤ size (L + dimA a 4) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
/-- 以 (X : ℝ) ^ ((d + 1) * B') 作为左端的上界。 -/ theorem sqrtBound_3 (X B B' d : ℕ) (hX : 2 ≤ X) (hB : 2 ≤ B) (hB' : B * B ≤ B') :
    max 1 ((B : ℝ) * (X : ℝ) ^ B * ((X : ℝ) ^ B) ^ d) ≤ (X : ℝ) ^ ((d + 1) * B') := by
  have h1 : B ≤ X ^ B := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX B)
  have h2 : B * (d + 2) ≤ (d + 1) * B' :=
    calc B * (d + 2) ≤ (d + 1) * (2 * B) := by nlinarith
      _ ≤ (d + 1) * (B * B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right B hB)
      _ ≤ (d + 1) * B' := Nat.mul_le_mul_left _ hB'
  have h3 : B * X ^ B * (X ^ B) ^ d ≤ X ^ ((d + 1) * B') :=
    calc B * X ^ B * (X ^ B) ^ d ≤ X ^ B * X ^ B * (X ^ B) ^ d := by gcongr
      _ = X ^ (B * (d + 2)) := by ring
      _ ≤ X ^ ((d + 1) * B') := Nat.pow_le_pow_right (by omega) h2
  have h4 : 1 ≤ X ^ ((d + 1) * B') := Nat.one_le_pow _ _ (by omega)
  refine max_le ?_ ?_
  · exact_mod_cast h4
  · exact_mod_cast h3
/-- 化简左端为 N。 -/ theorem supportCoeffLeNatAbs_4 {μ : Type} (N : ℕ) : submoduleMatrix.NumberFieldSide.supportCoeff (C (N : ℤ) : MvPolynomial μ ℤ) = N := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [submoduleMatrix.NumberFieldSide.supportCoeff]
  · have : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [submoduleMatrix.NumberFieldSide.supportCoeff, support_C]
    simp only [this, ↓reduceIte, Finset.sum_singleton, coeff_C]
    simp
end DualCondLiftCondCond
open DualCondLiftCondCond in
/-- 证明条件 DualCondLiftCondCond。 -/ theorem basisHBdef : DualCondLiftCondCond := by
  intro hIE F _ _ 𝒢 a X L d μ _ y b w hs ha hX hμ hy hb hint hw hyw
  obtain ⟨P, N, hN, hlc, finsuppSingle_53, htRank⟩ :=
    hIE a X L 𝒢.s 𝒢.K μ 𝒢.T y b 𝒢.basis hs ha hX hμ (fun m => (hy m).2) hb.2 hint
  generalize hBdefA : size (L + dimA a 3) = B at finsuppSingle_53
  set φ : MvPolynomial μ ℤ →+* F := (aeval (𝒢.z.val ∘ y)).toRingHom with hφ
  have hPolyEqEval : φ P.leadingCoeff = (N : F) := by simp [hφ, hlc]
  have hNF : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hLeadingCoeffEqAlgebraMap : φ P.leadingCoeff ≠ 0 := hPolyEqEval ▸ hNF
  set p := P.map φ with hp
  have hpne : p ≠ 0 := by
    intro h0
    have := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero φ hLeadingCoeffEqAlgebraMap
    rw [← hp, h0, Polynomial.leadingCoeff_zero] at this
    exact hLeadingCoeffEqAlgebraMap this.symm
  have oneLeExpExp : p.eval (𝒢.z.val b) = 0 := by
    rw [hp, Polynomial.eval_map]
    exact evalEq_87 𝒢.z y (fun m => (hy m).1) hb.1 P htRank
  have hdegAux : p.natDegree = P.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ hLeadingCoeffEqAlgebraMap
  have hLeadingCoeffEq : p.leadingCoeff = (N : F) := by
    rw [hp, Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero φ hLeadingCoeffEqAlgebraMap, hPolyEqEval]
  have hcoeff : ∀ i, w (p.coeff i) ≤ (X : ℝ) ^ B := by
    intro i
    rw [hp, Polynomial.coeff_map]
    refine (mvPolyLeSupport_2 w _ hyw _).trans ?_
    exact_mod_cast (finsuppSingle_53.2 i).2
  have hS : ∑ i ∈ Finset.range p.natDegree, w (p.coeff i) ≤ (B : ℝ) * (X : ℝ) ^ B := by
    calc ∑ i ∈ Finset.range p.natDegree, w (p.coeff i) ≤ ∑ _i ∈ Finset.range p.natDegree, (X : ℝ) ^ B :=
          Finset.sum_le_sum fun i _ => hcoeff i
      _ = p.natDegree * (X : ℝ) ^ B := by simp
      _ ≤ (B : ℝ) * (X : ℝ) ^ B := by
          gcongr
          rw [hdegAux]
          exact_mod_cast finsuppSingle_53.1
  have hNle : (N : ℝ) ≤ (X : ℝ) ^ B := by
    have h := (finsuppSingle_53.2 P.natDegree).2
    rw [← Polynomial.leadingCoeff, hlc, supportCoeffLeNatAbs_4] at h
    exact_mod_cast h
  have hNBound_6 : 0 < w (N : F) := w.pos hNF
  have hNdImpl := hw N hN.ne'
  have hdivAux : (∑ i ∈ Finset.range p.natDegree, w (p.coeff i)) / w p.leadingCoeff ≤
      (B : ℝ) * (X : ℝ) ^ B * ((X : ℝ) ^ B) ^ d := by
    rw [hLeadingCoeffEq, div_le_iff₀ hNBound_6]
    have hS0 : 0 ≤ ∑ i ∈ Finset.range p.natDegree, w (p.coeff i) := Finset.sum_nonneg fun _ _ => w.nonneg _
    have hPowEqPowLePowLeft_3 : (N : ℝ) ^ d ≤ ((X : ℝ) ^ B) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hNle d
    have hBX : 0 ≤ (B : ℝ) * (X : ℝ) ^ B := by positivity
    calc ∑ i ∈ Finset.range p.natDegree, w (p.coeff i)
        ≤ (∑ i ∈ Finset.range p.natDegree, w (p.coeff i)) * (w (N : F) * (N : ℝ) ^ d) := le_mul_of_one_le_right hS0 hNdImpl
      _ ≤ ((B : ℝ) * (X : ℝ) ^ B) * (w (N : F) * ((X : ℝ) ^ B) ^ d) := by
          gcongr
      _ = _ := by ring
  calc w (𝒢.z.val b) ≤ max 1 ((∑ i ∈ Finset.range p.natDegree, w (p.coeff i)) / w p.leadingCoeff) :=
        maxBound_11 w p hpne oneLeExpExp
    _ ≤ max 1 ((B : ℝ) * (X : ℝ) ^ B * ((X : ℝ) ^ B) ^ d) := max_le_max le_rfl hdivAux
    _ ≤ (X : ℝ) ^ ((d + 1) * size (L + dimA a 4)) :=
        sqrtBound_3 X B _ d hX (hBdefA ▸ sizeBound_4P2377 _) (hBdefA ▸ sizeBound_29 a L)
end Arithmetic.V.SharpForm
end
end

/- P.M39842 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer)
open Fintype (card)
/-- 规定所列各项多项式取值条件。 -/ def CharZeroGermCond_18 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ),
  (∀ X' L' f, 1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.CoeffEvalH X L f → 𝒢.CoeffEvalH X' L' f) ∧
  (2 ≤ X → 𝒢.LeadInlCarrier X L 𝒢.D ∧ ∀ i, 𝒢.CoeffEvalH X L (𝒢.T i)) ∧
  (∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L →
    2 ≤ X → card ι ≤ 2 ^ a → (∀ l, 𝒢.CoeffEvalH X L (y l)) → MatDer X (size L) P →
      𝒢.CoeffEvalH X (L + dimA a 1) (aeval y P)) ∧
  (∀ f, 𝒢.MidMask a X L 0 → 𝒢.CoeffEvalH X L f →
    (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.CoeffEvalH X (L + dimA a 1) f⁻¹) ∧
  (∀ f (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.MidMask a X L 2 → 𝒢.CoeffEvalH X L f →
    (∀ i, 𝒢.CoeffEvalH X L (v (𝒢.T i))) → 𝒢.CoeffEvalH X (L + dimA a 2) (v f)) ∧
  ∀ L' J, 𝒢.DisjointSubgroupEquivCond a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧
    ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ → (L₁' ≤ L' → 𝒢.DisjointSubgroupEquivCond a₁ X L₁ L₁' J) ∧
      (∀ k, L₁ + dimA a₁ k ≤ L' → 𝒢.MidMask a₁ X L₁ k) ∧
      ∀ k, L₁ + dimA a₁ k < L' → 𝒢.MidMask a₁ (X ^ 2 ^ size L₁) L₁ k
/-- 规定函数属于指定子环且规模受控。 -/ def GermCond_10 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L X' L' : ℕ) (f : 𝒢.K),
  1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.CoeffEvalH X L f → 𝒢.CoeffEvalH X' L' f
/-- 规定 LeadInlCarrier 的适用条件。 -/ def GermCond_8 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ), 2 ≤ X →
  𝒢.LeadInlCarrier X L 𝒢.D ∧ ∀ i, 𝒢.CoeffEvalH X L (𝒢.T i)
/-- 规定 d = ∑ i, d (𝒢.T i) • 𝒢.D i。 -/ def GermDerivationCond_6 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F)
  (d : Derivation ℚ 𝒢.K 𝒢.K), d = ∑ i, d (𝒢.T i) • 𝒢.D i
/-- 规定函数属于指定子环且规模受控。 -/ def GermMvPolyCond_3 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (ι : Type)
  [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X →
    card ι ≤ 2 ^ a → (∀ l, 𝒢.CoeffEvalH X L (y l)) → MatDer X (size L) P →
      𝒢.CoeffEvalH X (L + dimA a 1) (aeval y P)
/-- 规定 𝒢.z.val f 非零。 -/ def GermCond_5 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (f : 𝒢.K),
  𝒢.MidMask a X L 0 → 𝒢.CoeffEvalH X L f → f ≠ 0 → 𝒢.z.val f ≠ 0
/-- 规定函数属于指定子环且规模受控。 -/ def GermCond_12 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ) (f : 𝒢.K), 1 ≤ X →
  𝒢.CoeffEvalH X L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) → 𝒢.CoeffEvalH X (L + 1) f⁻¹
/-- 要求存在 Q 使 MatDer X (size (L + 1)) Q。 -/ def CharZeroAlgIndependent_12 : Prop := ∀ (X L s : ℕ) (K : Type) [Field K] [CharZero K] (T : Fin s → K)
  (f : K), AlgebraicIndependent ℚ T → 2 ≤ X → Sized X L T f →
    ∃ Q : MvPolynomial (Option (Fin s)) ℤ, MatDer X (size (L + 1)) Q ∧
      (∀ o, MatDer X (size (L + 1)) (pderiv o Q)) ∧
      aeval (fun o : Option (Fin s) ↦ o.elim f T) Q = 0 ∧
      aeval (fun o : Option (Fin s) ↦ o.elim f T) (pderiv none Q) ≠ 0
/-- 给出 d 的计算公式。 -/ def CharZeroMvPolyCond_60 : Prop := ∀ (K : Type) [Field K] [CharZero K] (σ : Type) [Fintype σ]
  (y : σ → K) (f : K) (Q : MvPolynomial (Option σ) ℤ) (d : Derivation ℚ K K),
  aeval (fun o : Option σ ↦ o.elim f y) Q = 0 →
    d f * aeval (fun o : Option σ ↦ o.elim f y) (pderiv none Q) =
      -∑ i, d (y i) * aeval (fun o : Option σ ↦ o.elim f y) (pderiv (some i) Q)
/-- 规定函数属于指定子环且规模受控。 -/ def GermDerivationCond_10 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (f : 𝒢.K)
  (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.MidMask a X L 2 → 𝒢.CoeffEvalH X L f →
    (∀ i, 𝒢.CoeffEvalH X L (v (𝒢.T i))) → 𝒢.CoeffEvalH X (L + dimA a 2) (v f)
/-- 规定所列各项对数条件。 -/ def GermSizeCond_2 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L L' : ℕ) (J : ℝ),
  𝒢.DisjointSubgroupEquivCond a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧
    ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ → L₁' ≤ L' → 𝒢.DisjointSubgroupEquivCond a₁ X L₁ L₁' J
/-- 规定关于幂的条件。 -/ def GermDimCond : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L L' : ℕ) (J : ℝ),
  𝒢.DisjointSubgroupEquivCond a X L L' J → ∀ a₁ L₁ k, 𝒢.s ≤ a₁ → a₁ ≤ L₁ →
    (L₁ + dimA a₁ k ≤ L' → 𝒢.MidMask a₁ X L₁ k) ∧
    (L₁ + dimA a₁ k < L' → 𝒢.MidMask a₁ (X ^ 2 ^ size L₁) L₁ k)
/-- 规定条件 GermMvPolyCond_3。 -/ def GermCondCond_3 : Prop := CharZeroIsTranscendenceBasis → GermMvPolyCond_3
/-- 规定条件 GermDerivationCond_6。 -/ def GermCondCond_2 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → GermDerivationCond_6
/-- 规定条件 GermDerivationCond_10。 -/ def GermCondCond : Prop := GermCond_10 → GermCond_8 → GermDerivationCond_6 →
  GermMvPolyCond_3 → GermCond_5 → GermCond_12 → CharZeroAlgIndependent_12 → CharZeroMvPolyCond_60 → GermDerivationCond_10
/-- 规定条件 CharZeroGermCond_18。 -/ def ArithCond_604 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → CharZeroIsTranscendenceBasis → CharZeroGermCond_18
end Arithmetic.V.SharpForm
end
end

/- P.M93488 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
open Arithmetic.submoduleMatrix.NumberFieldSide.SupportTsubTsubApplyTheory
namespace CharZeroAlgIndependent_12
variable {σ K : Type} [Field K] (y : σ → K)
/-- 用多项式取值定义 polynomialAux_102。 -/ def polynomialAux_102 (P : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ P).map (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom
/-- 给出 (polynomialAux_102 y P).eval x 的等价表达式。 -/ theorem polynomialEqAeval_22 (x : K) (P : MvPolynomial (Option σ) ℤ) :
    (polynomialAux_102 y P).eval x = aeval (fun o : Option σ ↦ o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [polynomialAux_102]
  | add p q hp hq => simp_all [polynomialAux_102]
  | mul_X p n hp => cases n <;> simp_all [polynomialAux_102]
/-- 给出 polynomialAux_102 y (pderiv none P) 的等价表达式。 -/ theorem polynomialEq_156 (P : MvPolynomial (Option σ) ℤ) :
    polynomialAux_102 y (pderiv none P) = (polynomialAux_102 y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [polynomialAux_102]
  | add p q hp hq => simp_all [polynomialAux_102]
  | mul_X p n hp => cases n <;> simp_all [polynomialAux_102, Derivation.leibniz] <;> ring
/-- 给出 polynomialAux_102 的计算公式。 -/ theorem polynomialEq_162 (P : MvPolynomial (Option σ) ℤ) (k : ℕ) :
    polynomialAux_102 y ((pderiv none)^[k] P) = Polynomial.derivative^[k] (polynomialAux_102 y P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', polynomialEq_156, ih]
/-- 归纳得所列各项总次数条件。 -/ theorem pderivLeTotalDegree_3 {τ : Type} (i : τ) (P : MvPolynomial τ ℤ) (k : ℕ) :
    ((pderiv i)^[k] P).totalDegree ≤ P.totalDegree ∧
      supportCoeff ((pderiv i)^[k] P) ≤ P.totalDegree ^ k * supportCoeff P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(pderivEqZero _ i).trans ih.1, (supportCoeffLeTotalDegree _ i).trans ?_⟩
    calc _ ≤ P.totalDegree * (P.totalDegree ^ k * supportCoeff P) := Nat.mul_le_mul ih.1 ih.2
      _ = P.totalDegree ^ (k + 1) * supportCoeff P := by ring
/-- 证明 c ^ k * X ^ c ≤ X ^ (c * c)。 -/ theorem sizeBound_6 {X c k : ℕ} (hX : 2 ≤ X) (hc : 1 ≤ c) (hk : k ≤ c) :
    c ^ k * X ^ c ≤ X ^ (c * c) := by
  have h1 : c ≤ X ^ (c - 1) :=
    calc c ≤ 2 ^ (c - 1) := by
          have := Nat.lt_two_pow_self (n := c - 1)
          omega
      _ ≤ X ^ (c - 1) := Nat.pow_le_pow_left hX _
  have h2 : c * c = (c - 1) * c + c := by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  calc c ^ k * X ^ c ≤ (X ^ (c - 1)) ^ c * X ^ c := by
        refine Nat.mul_le_mul_right _ ?_
        calc c ^ k ≤ c ^ c := Nat.pow_le_pow_right hc hk
          _ ≤ (X ^ (c - 1)) ^ c := Nat.pow_le_pow_left h1 c
    _ = X ^ (c * c) := by rw [← pow_mul, ← pow_add, h2]
/-- 证明 size (L + 1) = size L * size L。 -/ theorem sizeEq_6 (L : ℕ) : size (L + 1) = size L * size L := by
  unfold size
  rw [pow_succ, pow_mul, sq]
end CharZeroAlgIndependent_12
open CharZeroAlgIndependent_12 in
/-- 证明条件 CharZeroAlgIndependent_12。 -/ theorem sizeOneLeTwoPow : CharZeroAlgIndependent_12 := by
  intro X L s K _ _ T f hT hX ⟨P, hP0, ⟨hdegAux, hl1Aux⟩, hPf⟩
  set c := size L with hc
  have hc1 : 1 ≤ c := Nat.one_le_two_pow
  set q := polynomialAux_102 T P with hq
  have hinj : Function.Injective (aeval T : MvPolynomial (Fin s) ℤ →ₐ[ℤ] K) :=
    algebraicIndependent_iff_injective_aeval.mp (hT.restrictScalars (K := ℚ) Int.cast_injective)
  have hq0Aux : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hP0)
  have oneLeExpExp : q.IsRoot f := by rw [Polynomial.IsRoot, hq, polynomialEqAeval_22]; exact hPf
  set m := q.rootMultiplicity f with hMEqAdd
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hq0Aux).mpr oneLeExpExp
  have hNeA : (Polynomial.derivative^[m] q).eval f ≠ 0 := by
    rw [hMEqAdd, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _)
      (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero f hq0Aux)
  have hmcImpl : m ≤ c := by
    have hMinpolyEqNatDegree : m ≤ q.natDegree := by
      by_contra h
      exact hNeA (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine hMinpolyEqNatDegree.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree P none).trans hdegAux
  have htLeRk : size (L + 1) = c * c := sizeEq_6 L
  have hcc : c ≤ c * c := Nat.le_mul_of_pos_left c hc1
  have hbound : ∀ k ≤ c, MatDer X (size (L + 1)) ((pderiv none)^[k] P) := by
    intro k hk
    obtain ⟨h1, h2⟩ := pderivLeTotalDegree_3 none P k
    refine ⟨by omega, h2.trans ?_⟩
    rw [htLeRk]
    calc P.totalDegree ^ k * supportCoeff P ≤ c ^ k * X ^ c :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hdegAux k) hl1Aux
      _ ≤ X ^ (c * c) := sizeBound_6 hX hc1 hk
  refine ⟨(pderiv none)^[m - 1] P, hbound (m - 1) (by omega), fun o ↦ ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := pderivLeTotalDegree_3 none P (m - 1)
    refine ⟨(pderivEqZero _ o).trans (by omega), (supportCoeffLeTotalDegree _ o).trans ?_⟩
    rw [htLeRk]
    calc _ ≤ c * (P.totalDegree ^ (m - 1) * supportCoeff P) := Nat.mul_le_mul (h1.trans hdegAux) h2
      _ ≤ c * (c ^ (m - 1) * X ^ c) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hdegAux _) hl1Aux)
      _ = c ^ m * X ^ c := by
          obtain ⟨d, hd⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
          rw [hd, Nat.add_sub_cancel]
          ring
      _ ≤ X ^ (c * c) := sizeBound_6 hX hc1 hmcImpl
  · rw [← polynomialEqAeval_22, polynomialEq_162]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by rw [← hq, ← hMEqAdd]; omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← polynomialEqAeval_22,
      polynomialEq_162, Nat.succ_eq_add_one,   hsucc]
    exact hNeA
end Arithmetic.V.SharpForm
end
end

/- P.M14345 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
namespace GermDimCond
/-- 证明 size L ≤ size L'。 -/ theorem sizeBound_23 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
/-- 证明 2 ≤ size L。 -/ theorem sizeBound_4P2377 (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
/-- 证明 size (L + 1) = size L * size L。 -/ theorem sizeEq_6 (L : ℕ) : size (L + 1) = size L * size L := by
  unfold size
  rw [pow_succ, pow_mul, sq]
/-- 归纳得 m * b ≤ (m + 2) ^ b。 -/ theorem mulLePow_31 (m b : ℕ) : m * b ≤ (m + 2) ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 : 1 ≤ (m + 2) ^ b := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
/-- 证明 m * (T * 2 ^ T) ≤ (m + 2) ^ (T * T)。 -/ theorem powBoundAux_1587 (m T : ℕ) (hT : 2 ≤ T) : m * (T * 2 ^ T) ≤ (m + 2) ^ (T * T) := by
  calc m * (T * 2 ^ T) = (m * T) * 2 ^ T := by ring
    _ ≤ (m + 2) ^ T * (m + 2) ^ T :=
        Nat.mul_le_mul (mulLePow_31 m T) (Nat.pow_le_pow_left (by omega) T)
    _ = (m + 2) ^ (T + T) := (pow_add _ _ _).symm
    _ ≤ (m + 2) ^ (T * T) := Nat.pow_le_pow_right (by omega) (by nlinarith)
/-- 证明 (P.coeff d).natAbs ≤ supportCoeff P。 -/ theorem coeffLeSupport {σ : Type} (P : MvPolynomial σ ℤ) (d : σ →₀ ℕ) :
    (P.coeff d).natAbs ≤ supportCoeff P := by
  unfold supportCoeff
  by_cases h : d ∈ P.support
  · exact Finset.single_le_sum (f := fun c => (P.coeff c).natAbs) (fun _ _ => Nat.zero_le _) h
  · rw [MvPolynomial.notMem_support_iff.mp h]
    simp
/-- 估计 Arithmetic.intHt (P.coeff d) 的上界。 -/ theorem coeffLeLog {σ : Type} {N b : ℕ} (hN : 1 ≤ N) {P : MvPolynomial σ ℤ}
    (hP : supportCoeff P ≤ N ^ b) (d : σ →₀ ℕ) : Arithmetic.intHt (P.coeff d) ≤ b * Real.log N := by
  unfold Arithmetic.intHt
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (((P.coeff d).natAbs : ℕ) : ℝ) ≤ (N : ℝ) ^ b := by
    exact_mod_cast (coeffLeSupport P d).trans hP
  have h2 : max 1 |((P.coeff d : ℤ) : ℝ)| ≤ (N : ℝ) ^ b := by
    refine max_le (one_le_pow₀ hN') ?_
    rwa [Nat.cast_natAbs, Int.cast_abs] at h1
  calc Real.log (max 1 |((P.coeff d : ℤ) : ℝ)|) ≤ Real.log ((N : ℝ) ^ b) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) h2
    _ = b * Real.log N := Real.log_pow N b
/-- 证明条件 Arithmetic.CharZeroH S m J H。 -/ theorem arithmeticAux_324 {σ : Type} {X e b S m : ℕ} {J : ℝ} (hX : 1 ≤ X)
    (hJA : (((m + 2) ^ S : ℕ) : ℝ) * Real.log X ≤ J) (hb : b ≤ S) (hm : m * (b * e) ≤ (m + 2) ^ S)
    {H : MvPolynomial σ ℤ} (hH : MatDer (X ^ e) b H) : Arithmetic.CharZeroH S m J H := by
  refine ⟨hH.1.trans hb, fun d => ?_⟩
  have diffExp : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  have h1 := coeffLeLog (Nat.one_le_pow _ _ hX) hH.2 d
  have h2 : ((m * (b * e) : ℕ) : ℝ) ≤ (((m + 2) ^ S : ℕ) : ℝ) := by exact_mod_cast hm
  calc (m : ℝ) * Arithmetic.intHt (H.coeff d) ≤ m * (b * Real.log ((X ^ e : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = ((m * (b * e) : ℕ) : ℝ) * Real.log X := by
        push_cast
        rw [Real.log_pow]
        ring
    _ ≤ (((m + 2) ^ S : ℕ) : ℝ) * Real.log X := mul_le_mul_of_nonneg_right h2 diffExp
    _ ≤ J := hJA
end GermDimCond
open GermDimCond in
/-- 证明条件 GermDimCond。 -/ theorem sizeBoundArith : GermDimCond := by
  intro F _ 𝒢 a X L L' J hD a₁ L₁ k hs ha
  obtain ⟨-, -, -, hX, m, hJA, hH⟩ := hD
  have hX1 : 1 ≤ X := by omega
  refine ⟨fun hle => ⟨hs, ha, hX, fun H h0 hS => hH H h0 ?_⟩,
    fun hlt => ⟨hs, ha, ?_, fun H h0 hS => hH H h0 ?_⟩⟩
  · have hb := sizeBound_23 hle
    refine arithmeticAux_324 (e := 1) hX1 hJA hb ?_ (by rwa [pow_one])
    calc m * (size (L₁ + dimA a₁ k) * 1) ≤ m * size L' := by
          rw [mul_one]
          exact Nat.mul_le_mul_left m hb
      _ ≤ (m + 2) ^ size L' := mulLePow_31 m _
  · exact hX.trans (Nat.le_self_pow (by positivity) X)
  · obtain ⟨n, rfl⟩ : ∃ n, L' = n + 1 := ⟨L' - 1, by omega⟩
    have hb : size (L₁ + dimA a₁ k) ≤ size n := sizeBound_23 (by omega)
    have he : 2 ^ size L₁ ≤ 2 ^ size n := Nat.pow_le_pow_right (by norm_num) (sizeBound_23 (by omega))
    refine arithmeticAux_324 hX1 hJA (hb.trans ?_) ?_ hS
    · rw [sizeEq_6]
      exact Nat.le_mul_of_pos_right _ (by have := sizeBound_4P2377 n; omega)
    · rw [sizeEq_6]
      calc m * (size (L₁ + dimA a₁ k) * 2 ^ size L₁) ≤ m * (size n * 2 ^ size n) :=
            Nat.mul_le_mul_left m (Nat.mul_le_mul hb he)
        _ ≤ (m + 2) ^ (size n * size n) := powBoundAux_1587 m _ (sizeBound_4P2377 n)
end Arithmetic.V.SharpForm
end
end

/- P.M17076 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Arithmetic.submoduleMatrix.NumberFieldSide
namespace GermCond_8
/-- 证明多项式的次数及系数界。 -/ theorem sizeMvPoly_3 {σ : Type} {N L : ℕ} (hN : 2 ≤ N) (i : σ) (Q : MvPolynomial σ ℤ)
    (hd : Q.totalDegree ≤ 1) (hn : supportCoeff Q ≤ 1) : MatDer N (size L) (MvPolynomial.X i - Q) := by
  have h1 : 1 ≤ size L := Nat.one_le_two_pow
  have hvar : supportCoeff (MvPolynomial.X i : MvPolynomial σ ℤ) = 1 := by
    rw [show (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl,
      SupportTsubTsubApplyTheory.supportCoeffLeNatAbs]
    rfl
  refine ⟨?_, ?_⟩
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X]
    exact (max_le le_rfl hd).trans h1
  · rw [sub_eq_add_neg]
    refine (SupportTsubTsubApplyTheory.supportCoeffBound_3 _ _).trans ?_
    rw [SupportTsubTsubApplyTheory.supportCoeffEq, hvar]
    calc 1 + supportCoeff Q ≤ N := by omega
      _ = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ size L := Nat.pow_le_pow_right (by omega) h1
/-- 证明所给表示的规模界。 -/ theorem sizedAux_28 {s : ℕ} {K : Type} [Field K] {N L : ℕ} (hN : 2 ≤ N) (T : Fin s → K)
    (n : ℤ) (hn : n.natAbs ≤ 1) : Sized N L T (n : K) := by
  refine ⟨MvPolynomial.X none - C n, fun h => ?_, sizeMvPoly_3 hN none (C n) ?_ ?_, ?_⟩
  · have := congrArg (eval fun _ => (n + 1 : ℤ)) h
    simp at this
  · rw [totalDegree_C]; exact Nat.zero_le 1
  · rw [show (C n : MvPolynomial (Option (Fin s)) ℤ) = monomial 0 n from rfl,
      SupportTsubTsubApplyTheory.supportCoeffLeNatAbs]
    exact hn
  · simp
/-- 证明所给表示的规模界。 -/ theorem sizedAux_14 {s : ℕ} {K : Type} [Field K] {N L : ℕ} (hN : 2 ≤ N) (T : Fin s → K)
    (i : Fin s) : Sized N L T (T i) := by
  classical
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some i), fun h => ?_, sizeMvPoly_3 hN none _ ?_ ?_, ?_⟩
  · have := congrArg (eval fun o : Option (Fin s) => if o = none then (1 : ℤ) else 0) h
    simp at this
  · rw [totalDegree_X]
  · rw [show (MvPolynomial.X (some i) : MvPolynomial (Option (Fin s)) ℤ) = monomial (Finsupp.single (some i) 1) 1
      from rfl, SupportTsubTsubApplyTheory.supportCoeffLeNatAbs]
    rfl
  · simp
end GermCond_8
open GermCond_8 in
/-- 证明条件 GermCond_8。 -/ theorem memSized : GermCond_8 := by
  intro F _ 𝒢 X L hX
  refine ⟨⟨?_, fun a i => ?_⟩, fun i => ⟨𝒢.mem i, sizedAux_14 hX 𝒢.T i⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg j
    have := congrArg (fun d : Derivation ℚ 𝒢.K 𝒢.K => Derivation.coeFnAddMonoidHom d (𝒢.T j)) hg
    simpa [map_sum, Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, 𝒢.dual] using this
  · rw [𝒢.dual]
    split_ifs
    · exact ⟨𝒢.z.A.one_mem, by exact_mod_cast sizedAux_28 hX 𝒢.T 1 le_rfl⟩
    · exact ⟨𝒢.z.A.zero_mem, by exact_mod_cast sizedAux_28 hX 𝒢.T 0 (Nat.zero_le 1)⟩
end Arithmetic.V.SharpForm
end
end

/- P.M16168 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
namespace GermSizeCond_2
/-- 证明 size L ≤ size L'。 -/ private theorem sizeBound_23 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' := by
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
/-- 证明 Real.log X 非负。 -/ private theorem logNonneg_104 {X : ℕ} (hX : 2 ≤ X) : 0 ≤ Real.log X :=
  Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
/-- 证明 (n : ℝ) * t ≤ (N : ℝ) * t。 -/ private theorem mulBoundAux_405 {n N : ℕ} {t : ℝ} (h : n ≤ N) (ht : 0 ≤ t) :
    (n : ℝ) * t ≤ (N : ℝ) * t :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) ht
/-- 证明条件 Arithmetic.CharZeroH k' Q J H。 -/ private theorem arithmeticAux_80 {ι : Type} {k k' Q : ℕ} {J : ℝ} {H : MvPolynomial ι ℤ} (hk : k ≤ k')
    (h : Arithmetic.CharZeroH k Q J H) : Arithmetic.CharZeroH k' Q J H :=
  ⟨h.1.trans hk, h.2⟩
end GermSizeCond_2
open GermSizeCond_2 in
/-- 证明条件 GermSizeCond_2。 -/ theorem logNonnegHL : GermSizeCond_2 := by
  intro F _ 𝒢 a X L L' J hD
  obtain ⟨_, _, _, hX, m, hm, hH⟩ := hD
  have diffExp := logNonneg_104 hX
  refine ⟨?_, fun a₁ L₁ L₁' hs ha hL hL' ↦ ⟨hs, ha, hL, hX, m, ?_, ?_⟩⟩
  · exact (mulBoundAux_405 (Nat.pow_le_pow_left (by omega) _) diffExp).trans hm
  · exact (mulBoundAux_405 (Nat.pow_le_pow_right (by omega) (sizeBound_23 hL')) diffExp).trans hm
  · exact fun H hNeA toNatAux_17 ↦ hH H hNeA (arithmeticAux_80 (sizeBound_23 hL') toNatAux_17)
end Arithmetic.V.SharpForm
end
end

/- P.M20786 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
namespace CharZeroMvPolyCond_60
/-- 给出 d (aeval x p) 的等价表达式。 -/ theorem mvPolyEq_9 {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    (x : ι → K) (d : Derivation ℚ K K) (p : MvPolynomial ι ℤ) :
    d (aeval x p) = ∑ i, aeval x (pderiv i p) * d (x i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C n =>
    simp only [aeval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    exact d.map_intCast n
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X, Pi.single_apply,
      mul_one, mul_zero, map_add, apply_ite, map_zero, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
end CharZeroMvPolyCond_60
/-- 证明条件 CharZeroMvPolyCond_60。 -/ theorem elimMapZero : CharZeroMvPolyCond_60 := by
  intro K _ _ σ _ y f Q d hQ
  have h := CharZeroMvPolyCond_60.mvPolyEq_9 (fun o : Option σ ↦ o.elim f y) d Q
  rw [hQ, map_zero, Fintype.sum_option] at h
  simp only [Option.elim_none, Option.elim_some] at h
  have hc : ∑ i, d (y i) * aeval (fun o : Option σ ↦ o.elim f y) (pderiv (some i) Q) =
      ∑ i, aeval (fun o : Option σ ↦ o.elim f y) (pderiv (some i) Q) * d (y i) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  linear_combination -h + hc
end Arithmetic.V.SharpForm
end
end

/- P.M25826 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
namespace GermCondCond_2
variable {K : Type} [Field K] [CharZero K]
/-- 证明 d x = 0。 -/ theorem valueEqZero_1071 (d : Derivation ℚ K K) {x : K}
    (hx : x ∈ (⊥ : IntermediateField ℚ K)) : d x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact d.map_algebraMap q
/-- 给出 (∑ i ∈ s, g i • D i) x 的等价表达式。 -/ theorem sumEq_9 {ι : Type} (s : Finset ι) (g : ι → K) (D : ι → Derivation ℚ K K)
    (x : K) : (∑ i ∈ s, g i • D i) x = ∑ i ∈ s, g i * D i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]
end GermCondCond_2
open GermCondCond_2 in
/-- 证明条件 GermCondCond_2。 -/ theorem isTranscendenceBasisIntermediate_5 : GermCondCond_2 := by
  intro sumElimAux_5 F _ 𝒢 d
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ 𝒢.K) 𝒢.T :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ 𝒢.K)).mp 𝒢.basis
  refine sub_eq_zero.1 (sumElimAux_5 𝒢.K ⊥ 𝒢.K (Fin 𝒢.s) 𝒢.T hbot _ (fun x hx => ?_) (fun j => ?_))
  · rw [Derivation.sub_apply, sumEq_9, valueEqZero_1071 d hx]
    simp [valueEqZero_1071 _ hx]
  · rw [Derivation.sub_apply, sumEq_9]
    simp [𝒢.dual]
end Arithmetic.V.SharpForm
end
end

/- P.M13269 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Matrix Height Arithmetic.V.RationalAbc
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer)
open Fintype (card)
/-- 要求存在 I 等，使所列约束同时成立。 -/ def GermDerivationCond_2 : Prop := CharZeroGermCond → PrimeCharPCond_4 → InrInlCarrier → ∀ (𝒢 : Germ ℚ) (a X L : ℕ)
  (ι κ β : Type) [Fintype ι] [Fintype κ] [Fintype β] [DecidableEq β] (f : ι → 𝒢.K)
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.MidMask a X L 2 →
  𝒢.NormalizedUnitProximity a X L f → 𝒢.Eval2 X L v u → (∀ i l, v i (f l) = 0) →
  LinearIndependent ℚ (𝒢.mvPIffEval u f).row →
    ∃ (I : β → ι) (P : ι → MvPolynomial (Option β) ℤ), Function.Injective I ∧
      (Matrix.of fun b c => 𝒢.mvPIffEval u f b (I c)).det ≠ 0 ∧ AlgebraicIndependent ℚ (f ∘ I) ∧
      ∀ l, MatDer X (size (L + dimA a 2)) (P l) ∧
        aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I)) (P l) = 0 ∧
        aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I))
          (pderiv none (P l)) ≠ 0 ∧
        ∀ b, aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I))
            (pderiv none (P l)) * 𝒢.mvPIffEval u f b l +
          ∑ c, aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I))
            (pderiv (some c) (P l)) * 𝒢.mvPIffEval u f b (I c) = 0
/-- 规定给定约束下非零消失多项式的存在性。 -/ def OneMvPolyCond : Prop := ∀ K k g κ m T : ℕ, One.MvPolyMatrixCond_11 K k g κ m T →
  ∀ (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (X : ℕ)
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → ℚ) (V : Matrix σ (σ ⊕ ν) ℚ) (J : ℝ),
  0 < card σ → 0 < card ν → card σ + card ν ≤ K → 2 ≤ X →
  (∀ i, MatDer X g (ρ i) ∧ aeval x (ρ i) = 0) → aeval x (Arithmetic.V.SubIffFam.matrixDependent ρ) ≠ 0 →
  (∀ l, x l ≠ 0) → (∀ a b, V a (.inl b) = if a = b then 1 else 0) →
  (∀ a i, ∑ l, aeval x (pderiv l (ρ i)) * V a l = 0) → (T : ℝ) * Real.log X ≤ J →
  ∑ l, logHeight₁ (x l) ≤ K * J → One.FinitePlaceInfinitePlaceCond x V (J / k) →
    Arithmetic.submoduleMatrix.Core.ValSMon κ m J (x ∘ Sum.inl)
/-- 规定给定约束下非零消失多项式的存在性。 -/ def OneMatrixCond : Prop := One.NumFieldRelativeInequalityAt → MatrixCond_19 → OneMvPolyCond → ∀ (a X L m : ℕ) (J : ℝ)
  (ι β : Type) [Fintype ι] [Fintype β] [DecidableEq β] (x : ι → ℚ) (U : Matrix β ι ℚ) (I : β → ι)
  (P : ι → MvPolynomial (Option β) ℤ), 0 < a → a ≤ 2 ^ L → card ι ≤ a → 2 ≤ X → 0 ≤ J →
  (∀ l, x l ≠ 0) → ∑ l, logHeight₁ (x l) ≤ a * J → Function.Injective I →
  (Matrix.of fun b c => U b (I c)).det ≠ 0 →
  (∀ l, MatDer X (size L) (P l) ∧ aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (P l) = 0 ∧
    aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv none (P l)) ≠ 0 ∧
    ∀ b, aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv none (P l)) * U b l +
      ∑ c, aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv (some c) (P l)) * U b (I c) =
        0) →
  (((m + 2) ^ 2 ^ 2 ^ One.arithmeticOne_2 (2 * a + 1) a L : ℕ) : ℝ) * Real.log X ≤ J →
  ComputableFactorialCond x (matrixEmpty ι) U (J / a) → Arithmetic.submoduleMatrix.Core.ValSMon (size (One.arithmeticOne_2 (2 * a + 1) a L)) m J (x ∘ I)
/-- 要求存在 p 使 p ≠ 0。 -/ def MvPolyPolyCond_5 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ) (g : 𝒢.K),
  g ∈ 𝒢.z.A → g ≠ 0 → 𝒢.z.val g = 0 → Sized X L 𝒢.T g →
    ∃ p : MvPolynomial (Fin 𝒢.s) ℤ, p ≠ 0 ∧ p.totalDegree ≤ size L ∧
      (∀ e, (p.coeff e).natAbs ≤ X ^ size L) ∧ aeval (𝒢.z.val ∘ 𝒢.T) p = 0
/-- 要求存在 p 使 p ≠ 0。 -/ def GermMvPolyCond : Prop := CharZeroGermCond → MvPolyPolyCond_5 → ∀ (𝒢 : Germ ℚ) (a X L n L' m : ℕ)
  (J : ℝ) (β : Type) [Fintype β] (y : β → 𝒢.K) (H : MvPolynomial β ℤ), 𝒢.s ≤ a → card β ≤ a →
  a ≤ L → L ≤ n → n + dimA a 1 ≤ L' → 2 ≤ X → (∀ b, 𝒢.CoeffEvalH X L (y b)) →
  AlgebraicIndependent ℚ y → H ≠ 0 → Arithmetic.CharZeroH (size n) (2 * (m + 1) * size (n + dimA a 1)) J H →
  aeval (𝒢.z.val ∘ y) H = 0 →
  ((m * size (n + dimA a 1) : ℕ) : ℝ) * (Real.log X + a * 2 ^ (n + 1)) ≤ J / 2 →
    ∃ p : MvPolynomial (Fin 𝒢.s) ℤ, p ≠ 0 ∧ Arithmetic.CharZeroH (size L') m J p ∧
      aeval (𝒢.z.val ∘ 𝒢.T) p = 0
/-- 规定所列各项对数条件。 -/ def SizeDimCond : Prop := ∀ (a L m X : ℕ) (J : ℝ), 0 < a → a ≤ L → 2 ≤ X →
  (((m + 2) ^ size (dimA a 9 * L) : ℕ) : ℝ) * Real.log X ≤ J →
  One.arithmeticOne_2 (2 * a + 1) a (L + dimA a 2) + dimA a 1 ≤ dimA a 9 * L ∧
  L + dimA a 2 ≤ One.arithmeticOne_2 (2 * a + 1) a (L + dimA a 2) ∧ a ≤ 2 ^ (L + dimA a 2) ∧
  (((2 * (m + 1) * size (One.arithmeticOne_2 (2 * a + 1) a (L + dimA a 2) + dimA a 1) + 2) ^
    2 ^ 2 ^ One.arithmeticOne_2 (2 * a + 1) a (L + dimA a 2) : ℕ) : ℝ) * Real.log X ≤ J ∧
  ((m * size (One.arithmeticOne_2 (2 * a + 1) a (L + dimA a 2) + dimA a 1) : ℕ) : ℝ) *
    (Real.log X + a * 2 ^ (One.arithmeticOne_2 (2 * a + 1) a (L + dimA a 2) + 1)) ≤ J / 2
end Arithmetic.V.SharpForm
end
end

/- P.M32782 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Matrix Height
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
open Fintype (card)
namespace OneMatrixCond
/-- 证明多项式的次数及系数界。 -/ lemma submodMatrixRename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {X b : ℕ}
    {p : MvPolynomial σ ℤ} (h : MatDer X b p) : MatDer X b (rename f p) := by
  classical
  refine ⟨(totalDegree_rename_le f p).trans h.1, le_of_eq_of_le ?_ h.2⟩
  unfold supportCoeff
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simp [coeff_rename_mapDomain f hf]
/-- 证明多项式的次数及系数界。 -/ lemma mvPolyAux_762 {τ : Type} (k : τ) {X b : ℕ} (hX : 2 ≤ X) (hb : 1 ≤ b) :
    MatDer X b (MvPolynomial.X k - 1 : MvPolynomial τ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans ?_, ?_⟩
  · simp [totalDegree_X, hb]
  · have hsub : (MvPolynomial.X k - 1 : MvPolynomial τ ℤ).support ⊆ {Finsupp.single k 1, 0} := by
      intro e he
      rw [mem_support_iff] at he
      by_contra hNeA
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hNeA
      simp [coeff_X, coeff_one, Ne.symm hNeA.1, Ne.symm hNeA.2] at he
    have hcoeff : ∀ e, ((MvPolynomial.X k - 1 : MvPolynomial τ ℤ).coeff e).natAbs ≤ 1 := by
      intro e
      simp only [coeff_sub, coeff_X, coeff_one]
      split_ifs <;> simp_all
    calc supportCoeff (MvPolynomial.X k - 1 : MvPolynomial τ ℤ)
        ≤ ∑ e ∈ ({Finsupp.single k 1, 0} : Finset (τ →₀ ℕ)),
            ((MvPolynomial.X k - 1 : MvPolynomial τ ℤ).coeff e).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ _e ∈ ({Finsupp.single k 1, 0} : Finset (τ →₀ ℕ)), 1 := Finset.sum_le_sum fun e _ => hcoeff e
      _ ≤ 2 := by simp
      _ ≤ X := hX
      _ ≤ X ^ b := Nat.le_self_pow (by omega) X
/-- 证明 pderiv t (rename f p) = 0。 -/ lemma pderivEqZero_3 {σ τ : Type} {f : σ → τ} {t : τ} (h : ∀ s, f s ≠ t)
    (p : MvPolynomial σ ℤ) : pderiv t (rename f p) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun ht => by
    obtain ⟨s, -, hs⟩ := mem_vars_rename f p ht
    exact h s hs
/-- 给出有限和的等价表达式。 -/ lemma aevalEq_53 {σ τ : Type} [Fintype σ] [Fintype τ] {f : σ → τ}
    (hf : Function.Injective f) (x v : τ → ℚ) (p : MvPolynomial σ ℤ) :
    ∑ t, aeval x (pderiv t (rename f p)) * v t = ∑ s, aeval (x ∘ f) (pderiv s p) * v (f s) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun t ht => ?_) fun s => ?_).symm
  · rw [pderivEqZero_3 (fun s hs => ht ⟨s, hs⟩), map_zero, zero_mul]
  · rw [pderiv_rename hf, aeval_rename]
section EquationSystem
variable {ι β : Type}
/-- 由 elim 构造 val4。 -/ def val4 (x : ι → ℚ) (I : β → ι) : β ⊕ (ι ⊕ Unit) → ℚ :=
  Sum.elim (x ∘ I) (Sum.elim x fun _ => 1)
/-- 由 elim 构造 algebraMapEq_9。 -/ def algebraMapEq_9 (l : ι) : Option β → β ⊕ (ι ⊕ Unit) := fun o => o.elim (.inr (.inl l)) .inl
/-- 用结构映射定义 matrixCard。 -/ def matrixCard (P : ι → MvPolynomial (Option β) ℤ) : ι ⊕ Unit → MvPolynomial (β ⊕ (ι ⊕ Unit)) ℤ :=
  Sum.elim (fun l => rename (algebraMapEq_9 l) (P l)) fun _ => MvPolynomial.X (.inr (.inr ())) - 1
/-- 用矩阵定义 tangent。 -/ def tangent [DecidableEq β] (N : Matrix β ι ℚ) : Matrix β (β ⊕ (ι ⊕ Unit)) ℚ :=
  of fun b => Sum.elim (fun c => if b = c then 1 else 0) (Sum.elim (N b) fun _ => 0)
/-- 证明单射性。 -/ lemma injectiveLead (l : ι) : Function.Injective (algebraMapEq_9 (β := β) l) := by
  rintro (_ | c) (_ | c') h <;> simp_all [algebraMapEq_9]
/-- 给出 val4 x I ∘ algebraMapEq_9 l 的等价表达式。 -/ lemma valuationEqEqElim_3 (x : ι → ℚ) (I : β → ι) (l : ι) :
    val4 x I ∘ algebraMapEq_9 l = fun o : Option β => o.elim (x l) (x ∘ I) := by
  funext o
  cases o <;> rfl
/-- 证明左端非零。 -/ lemma aevalNeZero_13 [Fintype ι] [DecidableEq ι] (x : ι → ℚ) (I : β → ι)
    (P : ι → MvPolynomial (Option β) ℤ)
    (h : ∀ l, aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv none (P l)) ≠ 0) :
    aeval (val4 x I) (Arithmetic.V.SubIffFam.matrixDependent (matrixCard P)) ≠ 0 := by
  have hdiag : (aeval (val4 x I)).mapMatrix (of fun i j => pderiv (.inr j) (matrixCard P i)) =
      diagonal (Sum.elim (fun l => aeval (fun o : Option β => o.elim (x l) (x ∘ I))
        (pderiv none (P l))) fun _ => 1) := by
    ext i j
    rcases i with l | ⟨⟩ <;> rcases j with l' | ⟨⟩
    · by_cases hl : l = l'
      · subst hl
        simp only [AlgHom.mapMatrix_apply, map_apply, of_apply, matrixCard, Sum.elim_inl,
          diagonal_apply_eq]
        rw [show (Sum.inr (Sum.inl l) : β ⊕ (ι ⊕ Unit)) = algebraMapEq_9 l none from rfl,
          pderiv_rename (injectiveLead l), aeval_rename, valuationEqEqElim_3]
      · have hNeA : ∀ o, algebraMapEq_9 (β := β) l o ≠ .inr (.inl l') := by
          rintro (_ | c) ho <;> simp_all [algebraMapEq_9]
        simp [matrixCard, pderivEqZero_3 hNeA, hl]
    · have hNeA : ∀ o, algebraMapEq_9 (β := β) l o ≠ .inr (.inr ()) := by
        rintro (_ | c) ho <;> simp [algebraMapEq_9] at ho
      simp [matrixCard, pderivEqZero_3 hNeA]
    · simp [matrixCard]
    · simp [matrixCard]
  rw [Arithmetic.V.SubIffFam.matrixDependent, AlgHom.map_det, hdiag, det_diagonal, Fintype.prod_sum_type]
  simpa using Finset.prod_ne_zero_iff.mpr fun l _ => h l
/-- 化简左端为 0。 -/ lemma addEqZero_22 [Fintype β] [DecidableEq β] (U : Matrix β ι ℚ) (I : β → ι)
    (hdetAux : (of fun b c => U b (I c)).det ≠ 0) (l : ι) (D0Aux : ℚ) (D : β → ℚ)
    (h : ∀ b, D0Aux * U b l + ∑ c, D c * U b (I c) = 0) (a : β) :
    D0Aux * ((of fun b c => U b (I c))⁻¹ * U) a l + D a = 0 := by
  set M := (of fun b c => U b (I c))⁻¹
  have hCoeffEqMulPos : M * of (fun b c => U b (I c)) = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetAux)
  have key : ∀ c, ∑ b, M a b * U b (I c) = if a = c then 1 else 0 := fun c => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hCoeffEqMulPos a) c
  have e2 : ∑ b, ∑ c, M a b * (D c * U b (I c)) = D a := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ b c, M a b * (D c * U b (I c)) = D c * (M a b * U b (I c)) from
      fun _ _ => by ring, ← Finset.mul_sum, key]
    simp
  calc D0Aux * (M * U) a l + D a = ∑ b, M a b * (D0Aux * U b l + ∑ c, D c * U b (I c)) := by
        rw [Matrix.mul_apply, Finset.mul_sum, ← e2]
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [h]
end EquationSystem
end OneMatrixCond
open OneMatrixCond in
/-- 证明条件 OneMatrixCond。 -/ theorem hTypesLog : OneMatrixCond := by
  classical
  intro hTypesAux matrixCond_92 hTypes a X L m J ι β _ _ _ x U I P ha hALeL hι hX hJA hx hhx hI hdetAux hP hT hG
  obtain ⟨hG1Aux, hG2Aux⟩ := matrixCond_92
  have diffExp : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hIdealEqBy : 0 < J := lt_of_lt_of_le (mul_pos (by positivity) diffExp) hT
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exfalso
    have h0 : ComputableFactorialCond x (matrixEmpty ι) (matrixEmpty ι) (J / a) :=
      hG1Aux ι ι Empty Empty β Empty x id (matrixEmpty ι) U (matrixEmpty ι) (matrixEmpty ι) 0 0 1
        (Equiv.equivOfIsEmpty Empty β) (J / a) (J / a) le_rfl (by ext i; exact i.elim)
        (by ext i; exact i.elim) (by simp) hG
    have h1 := (hG2Aux ι Empty x (matrixEmpty ι) (J / a)).1.1 h0
    have h2 : 0 < J / a := div_pos hIdealEqBy (by exact_mod_cast ha)
    linarith
  set M := (of fun b c => U b (I c))⁻¹ with hMdefA
  have hM : M.det ≠ 0 := by
    rw [hMdefA, det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hdetAux
  have hOneEqBy : One.FinitePlaceInfinitePlaceCond (val4 x I) (tangent (M * U)) (J / a) := by
    refine (hG2Aux (β ⊕ (ι ⊕ Unit)) β (val4 x I) (tangent (M * U)) (J / a)).2 ?_
    exact hG1Aux ι (β ⊕ (ι ⊕ Unit)) Empty Empty β β (val4 x I) (Sum.inr ∘ Sum.inl) (matrixEmpty ι) U
      (matrixEmpty _) (tangent (M * U)) 0 0 M (Equiv.refl β) _ _ le_rfl (by ext i; exact i.elim)
      (by ext b l; simp [tangent]) hM hG
  have hcard : card β + card (ι ⊕ Unit) ≤ 2 * a + 1 := by
    have := Fintype.card_le_of_injective I hI
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  refine hTypes (2 * a + 1) a (2 ^ 2 ^ L) (2 ^ 2 ^ One.arithmeticOne_2 (2 * a + 1) a L) m _
    (hTypesAux (2 * a + 1) a L m ha hALeL) β (ι ⊕ Unit) X (matrixCard P) (val4 x I) (tangent (M * U)) J
    Fintype.card_pos (by simp) hcard hX ?_ (aevalNeZero_13 x I P fun l => (hP l).2.2.1) ?_
    (fun b c => by simp [tangent]) ?_ hT ?_ hOneEqBy
  · rintro (l | ⟨⟩)
    · refine ⟨submodMatrixRename (injectiveLead l) (hP l).1, ?_⟩
      simp only [matrixCard, Sum.elim_inl]
      rw [aeval_rename, valuationEqEqElim_3]
      exact (hP l).2.1
    · exact ⟨mvPolyAux_762 _ hX Nat.one_le_two_pow, by simp [matrixCard, val4]⟩
  · rintro (b | l | ⟨⟩) <;> simp [val4, hx]
  · rintro b (l | ⟨⟩)
    · simp only [matrixCard, Sum.elim_inl]
      rw [aevalEq_53 (injectiveLead l), valuationEqEqElim_3, Fintype.sum_option]
      simp only [algebraMapEq_9, Option.elim_none, Option.elim_some, tangent, of_apply, Sum.elim_inr,
        Sum.elim_inl, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact addEqZero_22 U I hdetAux l _ _ (hP l).2.2.2 b
    · simp [matrixCard, pderiv_X, tangent, Pi.single_apply]
  · have hsub : ∑ b, logHeight₁ (x (I b)) ≤ ∑ l, logHeight₁ (x l) := by
      rw [← Finset.sum_image (f := fun l => logHeight₁ (x l)) fun b _ c _ h => hI h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun l _ _ => zero_le_logHeight₁ _
    simp only [Fintype.sum_sum_type, val4, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      logHeight₁_one, Finset.sum_const_zero, add_zero]
    push_cast
    nlinarith
end Arithmetic.V.SharpForm
end
end

/- P.M44116 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Matrix
open Fintype (card)
namespace GermDerivationCond_2
section Values
variable {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F)
/-- 证明 z.val y = z.φ ⟨y, h⟩。 -/ theorem pointEq {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [Arithmetic.V.PtA.val, h]
/-- 证明 z.val 0 = 0。 -/ theorem valEqZero2 : z.val 0 = 0 := by
  rw [pointEq z (zero_mem z.A)]
  exact map_zero z.φ
/-- 证明 z.val (x + y) = z.val x + z.val y。 -/ theorem addNeRat {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [pointEq z (add_mem hx hy), pointEq z hx, pointEq z hy]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩
/-- 证明 z.val (x * y) = z.val x * z.val y。 -/ theorem algMap2 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [pointEq z (mul_mem hx hy), pointEq z hx, pointEq z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩
/-- 给出 z.val (∑ i ∈ s, g i) 的等价表达式。 -/ theorem algebraMapEqSum {σ : Type} (s : Finset σ) (g : σ → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  induction s using Finset.cons_induction with
  | empty => simp [valEqZero2]
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, addNeRat z (h i) (sum_mem fun j _ => h j), ih]
/-- 归纳得 aeval Y P ∈ z.A 等条件。 -/ theorem mvPolyEq_16 {σ : Type} (Y : σ → K) (hY : ∀ o, Y o ∈ z.A) (P : MvPolynomial σ ℤ) :
    aeval Y P ∈ z.A ∧ z.val (aeval Y P) = aeval (z.val ∘ Y) P := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    have hn : (n : K) ∈ z.A := intCast_mem z.A n
    refine ⟨by simp [hn], ?_⟩
    have : (⟨(n : K), hn⟩ : z.A) = (n : z.A) := Subtype.ext (by simp)
    simp [pointEq z hn, this]
  | add p q hp hq =>
    rw [map_add, map_add, addNeRat z hp.1 hq.1, hp.2, hq.2]
    exact ⟨add_mem hp.1 hq.1, rfl⟩
  | mul_X p o hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, algMap2 z hp.1 (hY o), hp.2]
    exact ⟨mul_mem hp.1 (hY o), rfl⟩
end Values
/-- 给出 d (aeval Y P) 的等价表达式。 -/ theorem aevalEq_42 {K σ : Type} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ] (d : Derivation ℚ K K)
    (Y : σ → K) (P : MvPolynomial σ ℤ) : d (aeval Y P) = ∑ o, aeval Y (pderiv o P) * d (Y o) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p o hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, aeval_X, apply_ite (aeval Y),
      map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [add_comm]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => by ring) rfl
/-- 证明 d y = ∑ i, d (𝒢.T i) * 𝒢.D i y。 -/ theorem rangeEq_23 (𝒢 : Germ ℚ) (hexpAux : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i)
    (d : Derivation ℚ 𝒢.K 𝒢.K) (y : 𝒢.K) : d y = ∑ i, d (𝒢.T i) * 𝒢.D i y := by
  conv_lhs => rw [hexpAux d]
  simp
/-- 证明 Submodule.span 𝒢.K (Set.range w) = ⊤。 -/ theorem mvPolyEqTop (𝒢 : Germ ℚ) (hexpAux : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i)
    (hD : LinearIndependent 𝒢.K 𝒢.D) {μ : Type} [Fintype μ] (w : μ → Derivation ℚ 𝒢.K 𝒢.K)
    (hw : LinearIndependent 𝒢.K w) (hcard : card μ = 𝒢.s) : Submodule.span 𝒢.K (Set.range w) = ⊤ := by
  let derivOfComplex : Module.Basis (Fin 𝒢.s) 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Basis.mk hD fun d _ => by
    rw [hexpAux d]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Finite.of_basis derivOfComplex
  exact Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hw, Module.finrank_eq_card_basis derivOfComplex, Fintype.card_fin, hcard])
end GermDerivationCond_2
open GermDerivationCond_2 in
/-- 证明条件 GermDerivationCond_2。 -/ theorem linearIndependentAux_11 : GermDerivationCond_2 := by
  intro updateAux_19 _ integralNormalizationAux 𝒢 a X L ι κ β _ _ _ _ f v u hR hU hB hvAux mulLeAdd
  have injectiveAlgebraMap_25 := updateAux_19 ℚ 𝒢 a X L
  have hexpAux := injectiveAlgebraMap_25.2.2.1
  have hLinearIndependentEq_26 : LinearIndependent 𝒢.K 𝒢.D := (injectiveAlgebraMap_25.2.1 hR.2.2.1).1.1
  have hmem : ∀ b l, u b (f l) ∈ 𝒢.z.A := fun b l =>
    (injectiveAlgebraMap_25.2.2.2.2.2.1 (f l) (u b) hR (hU.2 l).1 fun i => hB.1.2 (Sum.inr b) i).1
  have hrank : (𝒢.mvPIffEval u f)ᵀ.rank = card β := by
    rw [rank_transpose, rank_eq_finrank_span_row, finrank_span_eq_card mulLeAdd]
  obtain ⟨I, hI⟩ := CutWt.MatrixLinearIndependentCond_4.AbsValMatrixCond_9.submatrixNeZero _ hrank
  have hInj := CutWt.MatrixLinearIndependentCond_4.AbsValMatrixCond_9.injectiveAux_16 _ I hI
  have hdetAux : (Matrix.of fun b c => 𝒢.mvPIffEval u f b (I c)).det ≠ 0 := by
    have : (Matrix.of fun b c => 𝒢.mvPIffEval u f b (I c)) = ((𝒢.mvPIffEval u f)ᵀ.submatrix I id)ᵀ := rfl
    rwa [this, det_transpose]
  let MA : Matrix β β 𝒢.z.A := Matrix.of fun b c => ⟨u b (f (I c)), hmem b (I c)⟩
  let IntegralAffineCharts : Matrix β β 𝒢.K := Matrix.of fun b c => u b (f (I c))
  have lieAux_141 : IntegralAffineCharts.det ≠ 0 := by
    intro h0
    have h1 : 𝒢.z.A.subtype MA.det = IntegralAffineCharts.det := by rw [RingHom.map_det]; rfl
    have h2 : MA.det = 0 := Subtype.ext (by simpa using h1.trans h0)
    apply hdetAux
    have h3 : 𝒢.z.φ MA.det = (Matrix.of fun b c => 𝒢.mvPIffEval u f b (I c)).det := by
      rw [RingHom.map_det]
      congr 1
      ext b c
      simp [MA, Germ.mvPIffEval, pointEq _ (hmem b (I c))]
    rw [← h3, h2, map_zero]
  have hAI : AlgebraicIndependent ℚ (f ∘ I) := by
    refine (integralNormalizationAux ℚ 𝒢 β (f ∘ I)).1.mpr (Fintype.linearIndependent_iff.mpr fun g hg => ?_)
    have hgi : ∀ i, ∑ c, g c * 𝒢.D i (f (I c)) = 0 := fun i => by
      simpa using congrFun hg i
    have hMg : IntegralAffineCharts *ᵥ g = 0 := by
      funext b
      calc (IntegralAffineCharts *ᵥ g) b = ∑ c, (∑ i, u b (𝒢.T i) * 𝒢.D i (f (I c))) * g c :=
            Finset.sum_congr rfl fun c _ => by rw [← rangeEq_23 𝒢 hexpAux (u b) (f (I c))]; rfl
        _ = ∑ i, u b (𝒢.T i) * ∑ c, g c * 𝒢.D i (f (I c)) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
        _ = 0 := by simp [hgi]
    exact congrFun (eq_zero_of_mulVec_eq_zero lieAux_141 hMg)
  have hkill : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ c, d (f (I c)) = 0) → ∀ l, d (f l) = 0 := by
    intro d hd l
    have htop := mvPolyEqTop 𝒢 hexpAux hLinearIndependentEq_26 (Sum.elim v u) hB.1.1 (by rw [Fintype.card_sum, hB.2])
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (htop ▸ Submodule.mem_top : d ∈ _)
    rw [Fintype.sum_sum_type] at hw
    have happ : ∀ y, (∀ k, v k y = 0) → d y = ∑ b, w (Sum.inr b) * u b y := fun y hy => by
      rw [← hw]
      simp [hy]
    have hw0 : (fun b => w (Sum.inr b)) = 0 := eq_zero_of_vecMul_eq_zero lieAux_141 (by
      funext c
      rw [Pi.zero_apply, ← hd c, happ _ fun k => hvAux k (I c)]
      rfl)
    rw [happ _ fun k => hvAux k l]
    simp [congrFun hw0]
  choose P hP using fun l => (integralNormalizationAux ℚ 𝒢 β (f ∘ I)).2 a X L (f l) hR hAI (fun c => (hU.2 (I c)).1) (hU.2 l).1
    fun d hd => hkill d hd l
  refine ⟨I, P, hInj, hdetAux, hAI, fun l => ?_⟩
  obtain ⟨Y, hAlgebraMapEqAeval⟩ : ∃ Y : Option β → 𝒢.K, Y = fun o => o.elim (f l) (f ∘ I) := ⟨_, rfl⟩
  have hSqrtBound_2 : Y none = f l := by rw [hAlgebraMapEqAeval]; rfl
  have hYLeS : ∀ c, Y (some c) = f (I c) := fun c => by rw [hAlgebraMapEqAeval]; rfl
  have hY : ∀ o, Y o ∈ 𝒢.z.A := fun o => by
    cases o with
    | none => rw [hSqrtBound_2]; exact (hU.2 l).1.1
    | some c => rw [hYLeS]; exact (hU.2 (I c)).1.1
  have topAux_64 : (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I)) = 𝒢.z.val ∘ Y := by
    rw [hAlgebraMapEqAeval]
    funext o
    cases o <;> rfl
  obtain ⟨hS, h0, hd⟩ := hP l
  rw [← hAlgebraMapEqAeval] at h0
  rw [topAux_64]
  refine ⟨hS, ?_, by rw [hAlgebraMapEqAeval]; exact hd, fun b => ?_⟩
  · rw [← (mvPolyEq_16 𝒢.z Y hY (P l)).2, h0, valEqZero2]
  · have hc := aevalEq_42 (u b) Y (P l)
    rw [h0, map_zero, Fintype.sum_option, hSqrtBound_2] at hc
    simp only [hYLeS] at hc
    have hm : ∀ o, aeval Y (pderiv o (P l)) ∈ 𝒢.z.A := fun o => (mvPolyEq_16 𝒢.z Y hY _).1
    have hv' := congrArg 𝒢.z.val hc
    rw [valEqZero2, addNeRat _ (mul_mem (hm _) (hmem b l)) (sum_mem fun c _ => mul_mem (hm _) (hmem b (I c))),
      algMap2 _ (hm _) (hmem b l), algebraMapEqSum _ _ _ fun c => mul_mem (hm _) (hmem b (I c))] at hv'
    simp only [algMap2 _ (hm _) (hmem _ _), (mvPolyEq_16 𝒢.z Y hY _).2] at hv'
    exact hv'.symm
end Arithmetic.V.SharpForm
end
end

/- P.M45092 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
/-- 归纳得 3 * n ≤ 2 ^ n。 -/ private theorem mulLePow_32 {n : ℕ} (h : 4 ≤ n) : 3 * n ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega
/-- 给出 arithmeticOne_2 的计算公式。 -/ private theorem oneEqPow (a L : ℕ) : One.arithmeticOne_2 (2 * a + 1) a (L + dimA a 2) =
    8000 * (1000 * (a + 1)) ^ 3 * a * (L + (1000 * (a + 1)) ^ 2 + 1) := by
  unfold One.arithmeticOne_2 dimA; ring
/-- 以 dimA a 9 * L 作为左端的上界。 -/ private theorem oneLeDim (a L : ℕ) (ha : 0 < a) (hL : a ≤ L) :
    One.arithmeticOne_2 (2 * a + 1) a (L + dimA a 2) + dimA a 1 + 1 ≤ dimA a 9 * L := by
  rw [oneEqPow]
  simp only [dimA, pow_one]
  generalize hc : 1000 * (a + 1) = c
  have hc2Aux : 2000 ≤ c := by omega
  have hac : a ≤ c := by omega
  have hL1Aux : 1 ≤ L := by omega
  have hd : 4000000 ≤ c ^ 2 := by nlinarith
  have h1 : L + c ^ 2 + 1 ≤ 2 * c ^ 2 * L := by nlinarith [Nat.mul_le_mul hd hL1Aux]
  have h2 : c + 1 ≤ c ^ 6 * L := by
    have h5 : 2 ≤ c ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) c)
    have h6Aux : 2 * c ≤ c ^ 6 := by rw [pow_succ]; exact Nat.mul_le_mul_right c h5
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ hL1Aux)
  have h3 : 16001 ≤ c ^ 3 := by nlinarith
  calc 8000 * c ^ 3 * a * (L + c ^ 2 + 1) + c + 1
      ≤ 8000 * c ^ 3 * c * (2 * c ^ 2 * L) + c ^ 6 * L := by rw [add_assoc]; gcongr
    _ = 16000 * (c ^ 6 * L) + c ^ 6 * L := by ring
    _ ≤ c ^ 3 * (c ^ 6 * L) := by nlinarith
    _ = c ^ 9 * L := by ring
/-- 以 (m + 2) ^ size M 作为左端的上界。 -/ private theorem sizeBound_37 {N c M : ℕ} (m : ℕ) (hc : 1 ≤ c) (hNM : N + 1 ≤ M)
    (hN : N + c + 1 ≤ 2 ^ N) :
    (2 * (m + 1) * size (N + c) + 2) ^ 2 ^ 2 ^ N ≤ (m + 2) ^ size M := by
  unfold size
  generalize hT : 2 ^ (N + c) = T
  have hT2Impl : 2 ≤ T := hT ▸ Nat.one_lt_two_pow (by omega)
  have hbase : 2 * (m + 1) * 2 ^ T + 2 ≤ (m + 2) ^ (T + 2) := by
    have h1 : 2 ^ T ≤ (m + 2) ^ T := Nat.pow_le_pow_left (by omega) T
    have h2 : 1 ≤ 2 ^ T := Nat.one_le_two_pow
    have h3 : 2 * (m + 1) * 2 ^ T + 2 ≤ 2 ^ T * (m + 2) ^ 2 := by
      have e : 2 ^ T * (m + 2) ^ 2 = 2 * (m + 1) * 2 ^ T + 2 ^ T * (m * m + 2 * m + 2) := by ring
      rw [e]
      exact Nat.add_le_add_left (Nat.mul_le_mul h2 (Nat.le_add_left 2 _)) _
    rw [pow_add]
    exact h3.trans (Nat.mul_le_mul_right _ h1)
  have hT' : T + 2 ≤ 2 ^ 2 ^ N :=
    calc T + 2 ≤ 2 * T := by omega
      _ = 2 ^ (N + c + 1) := by rw [← hT, pow_succ, mul_comm]
      _ ≤ 2 ^ 2 ^ N := Nat.pow_le_pow_right two_pos hN
  have hexpAux : (T + 2) * 2 ^ 2 ^ N ≤ 2 ^ 2 ^ M :=
    calc (T + 2) * 2 ^ 2 ^ N ≤ 2 ^ 2 ^ N * 2 ^ 2 ^ N := Nat.mul_le_mul_right _ hT'
      _ = 2 ^ 2 ^ (N + 1) := by rw [← pow_add, pow_succ, mul_two]
      _ ≤ 2 ^ 2 ^ M := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hNM)
  calc (2 * (m + 1) * 2 ^ T + 2) ^ 2 ^ 2 ^ N ≤ ((m + 2) ^ (T + 2)) ^ 2 ^ 2 ^ N :=
        Nat.pow_le_pow_left hbase _
    _ = (m + 2) ^ ((T + 2) * 2 ^ 2 ^ N) := by rw [← pow_mul]
    _ ≤ (m + 2) ^ 2 ^ 2 ^ M := Nat.pow_le_pow_right (by omega) hexpAux
/-- 以 (m + 2) ^ size M 作为左端的上界。 -/ private theorem sizeBound_47 {N c M : ℕ} (m a : ℕ) (hNM : N ≤ M) (ha : a + N + 4 ≤ 2 ^ N)
    (hN : N + c + 1 ≤ 2 ^ N) :
    2 * m * size (N + c) * (1 + a * 2 ^ (N + 2)) ≤ (m + 2) ^ size M := by
  unfold size
  have cardAux_125 : 2 ^ N ≤ 2 ^ (N + c) := Nat.pow_le_pow_right two_pos (by omega)
  generalize hT : 2 ^ (N + c) = T at cardAux_125
  have h1 : 1 + a * 2 ^ (N + 2) ≤ 2 ^ (a + N + 2) := by
    have ha2Aux : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
    have hp : 1 ≤ 2 ^ (N + 2) := Nat.one_le_two_pow
    calc 1 + a * 2 ^ (N + 2) ≤ (a + 1) * 2 ^ (N + 2) := by rw [add_mul, one_mul]; omega
      _ ≤ 2 ^ a * 2 ^ (N + 2) := Nat.mul_le_mul_right _ ha2Aux
      _ = 2 ^ (a + N + 2) := by rw [← pow_add, add_assoc]
  have hexpAux : T + a + N + 4 ≤ 2 ^ 2 ^ M :=
    calc T + a + N + 4 ≤ 2 * T := by omega
      _ = 2 ^ (N + c + 1) := by rw [← hT, pow_succ, mul_comm]
      _ ≤ 2 ^ 2 ^ N := Nat.pow_le_pow_right two_pos hN
      _ ≤ 2 ^ 2 ^ M := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hNM)
  calc 2 * m * 2 ^ T * (1 + a * 2 ^ (N + 2)) ≤ 2 * m * 2 ^ T * 2 ^ (a + N + 2) := by gcongr
    _ = m * 2 ^ (T + a + N + 3) := by ring
    _ ≤ (m + 2) * (m + 2) ^ (T + a + N + 3) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    _ = (m + 2) ^ (T + a + N + 4) := by ring
    _ ≤ (m + 2) ^ 2 ^ 2 ^ M := Nat.pow_le_pow_right (by omega) hexpAux
/-- 证明条件 SizeDimCond。 -/ theorem oneDim : SizeDimCond := by
  intro a L m X J ha hL hX hJA
  have hN1 := oneLeDim a L ha hL
  generalize hN : One.arithmeticOne_2 (2 * a + 1) a (L + dimA a 2) = N at hN1 ⊢
  have hc1 : 1 ≤ dimA a 1 := Nat.one_le_pow _ _ (by omega)
  have hcc : dimA a 1 + a + 6 ≤ dimA a 2 := by
    simp only [dimA, pow_one]
    generalize hc : 1000 * (a + 1) = c
    have h6Aux : a + 6 ≤ c := by omega
    have h2Aux_4 : 2 * c ≤ c ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right c (by omega)
    omega
  have h2 : L + dimA a 2 ≤ N := by
    rw [← hN]; unfold One.arithmeticOne_2
    have hK : 1 ≤ 10 ^ 12 * (2 * a + 1 + 1) ^ 3 * a := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hbig : 3 * N ≤ 2 ^ N := mulLePow_32 (by omega)
  have diffExp : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  refine ⟨by omega, h2, (hL.trans Nat.lt_two_pow_self.le).trans
    (Nat.pow_le_pow_right two_pos (by omega)), ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ diffExp) hJA
    exact_mod_cast sizeBound_37 m hc1 (by omega) (by omega)
  · have hExpBd9 : 1 / 2 < Real.log X := by
      have hZModEqLinearCombination : Real.log 2 ≤ Real.log X :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hX)
      linarith [Real.log_two_gt_d9]
    have hB : ((2 * m * size (N + dimA a 1) * (1 + a * 2 ^ (N + 2)) : ℕ) : ℝ) ≤
        (((m + 2) ^ size (dimA a 9 * L) : ℕ) : ℝ) := by
      exact_mod_cast sizeBound_47 m a (by omega) (by omega) (by omega)
    have hBLeSubmodSystem := le_trans (mul_le_mul_of_nonneg_right hB diffExp) hJA
    push_cast at hBLeSubmodSystem ⊢
    have hs : (0 : ℝ) ≤ (size (N + dimA a 1) : ℝ) := Nat.cast_nonneg _
    generalize (size (N + dimA a 1) : ℝ) = s at hBLeSubmodSystem hs ⊢
    rw [pow_succ (2 : ℝ) (N + 1)] at hBLeSubmodSystem
    have hP : (0 : ℝ) ≤ m * s * (a * 2 ^ (N + 1)) := by positivity
    nlinarith
end Arithmetic.V.SharpForm
end
end

/- P.M18275 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Matrix Height
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
open Fintype (card)
namespace OneMvPolyCond
/-- 证明 supportCoeff (rename E P) = supportCoeff P。 -/ theorem supportCoeffEq_6 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    supportCoeff (rename E P) = supportCoeff P := by
  classical
  unfold supportCoeff
  rw [support_rename_of_injective E.injective, Finset.sum_image]
  · exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ E.injective]
  · intro a _ b _ h
    exact Finsupp.mapDomain_injective E.injective h
/-- 证明 (rename E P).totalDegree = P.totalDegree。 -/ theorem renameEqTotalDegree_3 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    (rename E P).totalDegree = P.totalDegree := by
  rw [← renameEquiv_apply ℤ E, totalDegree_renameEquiv]
/-- 证明多项式的次数及系数界。 -/ theorem renameAux_6 {σ τ : Type} (E : σ ≃ τ) {X b : ℕ} {P : MvPolynomial σ ℤ}
    (h : MatDer X b P) : MatDer X b (rename E P) :=
  ⟨(renameEqTotalDegree_3 E P).le.trans h.1, (supportCoeffEq_6 E P).le.trans h.2⟩
/-- 给出 (rename E P).coeff d 的等价表达式。 -/ theorem renameEqCoeff_2 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) (d : τ →₀ ℕ) :
    (rename E P).coeff d = P.coeff (Finsupp.mapDomain E.symm d) := by
  conv_lhs => rw [show d = Finsupp.mapDomain E (Finsupp.mapDomain E.symm d) by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]]
  exact coeff_rename_mapDomain _ E.injective _ _
/-- 证明给定约束下非零消失多项式的存在性。 -/ theorem arithmeticSubmodMatrix_75 {σ τ : Type} (E : σ ≃ τ) {κ m : ℕ} {J : ℝ} {t : τ → ℚ}
    (h : Arithmetic.submoduleMatrix.Core.ValSMon κ m J t) : Arithmetic.submoduleMatrix.Core.ValSMon κ m J (t ∘ E) := by
  obtain ⟨H, hH, ⟨hd, hc⟩, ht⟩ := h
  refine ⟨rename E.symm H, fun h0 => hH (rename_injective _ E.symm.injective (by simpa using h0)),
    ⟨(renameEqTotalDegree_3 E.symm H).le.trans hd, fun a => ?_⟩, ?_⟩
  · rw [renameEqCoeff_2]
    exact hc _
  · have hc : (t ∘ E) ∘ E.symm = t := by
      funext i
      simp
    rw [aeval_rename, hc, ht]
/-- 化简左端为 aeval x (pderiv l P)。 -/ theorem aevalEq_115 {ι ι' : Type} (E : ι ≃ ι') (x : ι → ℚ) (P : MvPolynomial ι ℤ) (l : ι) :
    aeval (x ∘ E.symm) (pderiv (E l) (rename E P)) = aeval x (pderiv l P) := by
  have hc : (x ∘ E.symm) ∘ E = x := by
    funext i
    simp
  rw [pderiv_rename E.injective, aeval_rename, hc]
/-- 证明条件 One.IdealAbsNormCond q x v。 -/ theorem oneAux_7 {ι ι' : Type} (E : ι ≃ ι') {q : ℕ} {x v : ι → ℚ}
    (h : One.IdealAbsNormCond q (x ∘ E.symm) (v ∘ E.symm)) : One.IdealAbsNormCond q x v := by
  obtain ⟨c, hc, hl⟩ := h
  exact ⟨c, hc, fun l => by simpa using hl (E l)⟩
/-- 证明条件 FinitePlaceInfinitePlaceCond。 -/ theorem oneSubmatrix {σ σ' ι ι' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] (e : σ ≃ σ') (E : ι ≃ ι') {x : ι → ℚ} {V : Matrix σ ι ℚ} {G : ℝ}
    (h : One.FinitePlaceInfinitePlaceCond x V G) : One.FinitePlaceInfinitePlaceCond (x ∘ E.symm) (V.submatrix e.symm E.symm) G := by
  obtain ⟨S, o, o', hS, hG, hC⟩ := h
  refine ⟨S, o, o', hS, hG, fun C hC0Aux => ?_⟩
  have hdetAux : (C.submatrix e e).det = C.det := det_submatrix_equiv_self e C
  have hmul : C * V.submatrix e.symm E.symm = (C.submatrix e e * V).submatrix e.symm E.symm := by
    rw [← submatrix_mul_equiv _ _ _ e.symm]
    congr 1
    ext a b
    simp
  obtain ⟨h1, h2⟩ := hC (C.submatrix e e) (by rwa [hdetAux])
  refine ⟨fun q hq => hdetAux ▸ h1 q fun a => oneAux_7 E ?_, fun hb => hdetAux ▸ h2 fun a l => ?_⟩
  · have := hq (e a)
    rw [hmul] at this
    convert this using 1
    funext l
    simp
  · have := hb (e a) (E l)
    rw [hmul] at this
    simpa using this
end OneMvPolyCond
open OneMvPolyCond in
/-- 证明条件 OneMvPolyCond。 -/ theorem cardEquivFin_4 : OneMvPolyCond := by
  intro K k g κ m T hT σ ν _ _ _ _ X ρ x V J hs hr hK hX hρ hjacImpl hx hV hTendstoEq hJA hh hL
  obtain ⟨e⟩ : Nonempty (σ ≃ Fin (card σ)) := ⟨Fintype.equivFin σ⟩
  obtain ⟨e'⟩ : Nonempty (ν ≃ Fin (card ν)) := ⟨Fintype.equivFin ν⟩
  let E : σ ⊕ ν ≃ Fin (card σ) ⊕ Fin (card ν) := Equiv.sumCongr e e'
  have hxE : (x ∘ E.symm) ∘ E = x := by
    funext l
    simp
  have key := hT (card σ) (card ν) X (fun i => rename E (ρ (e'.symm i))) (x ∘ E.symm)
    (V.submatrix e.symm E.symm) J hs hr hK hX
    (fun i => ⟨renameAux_6 E (hρ _).1, by rw [aeval_rename, hxE]; exact (hρ _).2⟩) ?_
    (fun l => hx _) ⟨fun a b => ?_, fun a i => ?_⟩ hJA ?_ (oneSubmatrix e E hL)
  · convert arithmeticSubmodMatrix_75 e key using 2
    funext a
    simp [E]
  · unfold Arithmetic.V.SubIffFam.matrixDependent at hjacImpl ⊢
    rw [AlgHom.map_det] at hjacImpl ⊢
    rw [← det_reindex_self e'] at hjacImpl
    convert hjacImpl using 2
    ext i j
    have hj : (Sum.inr j : Fin (card σ) ⊕ Fin (card ν)) = E (.inr (e'.symm j)) := by simp [E]
    simp only [AlgHom.mapMatrix_apply, map_apply, of_apply, reindex_apply, submatrix_apply]
    rw [hj, aevalEq_115]
  · simp [E, hV, e.symm.injective.eq_iff]
  · rw [← hTendstoEq (e.symm a) (e'.symm i)]
    refine Fintype.sum_equiv E.symm _ _ fun l => ?_
    rw [submatrix_apply, ← aevalEq_115 E x _ (E.symm l), Equiv.apply_symm_apply]
  · exact (Fintype.sum_equiv E.symm _ _ fun l => rfl).trans_le hh
end Arithmetic.V.SharpForm
end
end

/- P.M40535 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
namespace MvPolyPolyCond_5
/-- 给出代入值的等价表达式。 -/ lemma aevalEqOptionEquivLeft_2 {σ K : Type} [CommRing K] (y : K) (x : σ → K)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim y x) P =
      (optionEquivLeft ℤ σ P).eval₂ (aeval x).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]
/-- 分类得 (P.coeff m).natAbs ≤ supportCoeff P。 -/ lemma coeffLeSupportCoeff {σ : Type} (P : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    (P.coeff m).natAbs ≤ supportCoeff P := by
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm]
    simp
/-- 化简左端为 0。 -/ lemma aevalEqZero_185 {F : Type} [Field F] (𝒢 : Germ F) {σ : Type} (x : σ → 𝒢.K)
    (hx : ∀ i, x i ∈ 𝒢.z.A) (g : 𝒢.K) (hg : g ∈ 𝒢.z.A) (hg0 : g ≠ 0) (hvalAux : 𝒢.z.val g = 0)
    (Q : Polynomial (MvPolynomial σ ℤ)) (hQ : Q.eval₂ (aeval x).toRingHom g = 0) :
    aeval (𝒢.z.val ∘ x) (Q.coeff Q.natTrailingDegree) = 0 := by
  set θ : MvPolynomial σ ℤ →+* 𝒢.z.A := (aeval fun i => (⟨x i, hx i⟩ : 𝒢.z.A)).toRingHom
  have hθ : 𝒢.z.A.subtype.comp θ = (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [θ]
    · intro i; simp [θ]
  have hAevalEq_50 : 𝒢.z.φ.comp θ = (aeval (𝒢.z.val ∘ x)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [θ]
    · intro i; simp [θ, PtA.val, hx i]
  set gAA : 𝒢.z.A := ⟨g, hg⟩
  have hgA : gAA ≠ 0 := fun h => hg0 (congrArg Subtype.val h)
  have hφg : 𝒢.z.φ gAA = 0 := by simpa [PtA.val, hg, gAA] using hvalAux
  obtain ⟨R, hR⟩ : Polynomial.X ^ Q.natTrailingDegree ∣ Q :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have h1 : Q.eval₂ θ gAA = 0 := by
    apply Subtype.val_injective
    have := Polynomial.hom_eval₂ Q θ 𝒢.z.A.subtype gAA
    simp only [Subring.coe_subtype] at this
    rw [this, hθ]
    simpa [gAA] using hQ
  have h2 : R.eval₂ θ gAA = 0 := by
    rw [hR, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hgA)
  have h3 : Q.coeff Q.natTrailingDegree = R.coeff 0 := by
    have := Polynomial.coeff_X_pow_mul R Q.natTrailingDegree 0
    rw [← hR, zero_add] at this
    exact this
  have h4 := Polynomial.hom_eval₂ R θ 𝒢.z.φ gAA
  rw [h2, hφg, Polynomial.eval₂_at_zero, map_zero, hAevalEq_50] at h4
  rw [h3]
  exact h4.symm
end MvPolyPolyCond_5
open MvPolyPolyCond_5 in
/-- 证明条件 MvPolyPolyCond_5。 -/ theorem hnormOptionEquivLeft : MvPolyPolyCond_5 := by
  intro F _ 𝒢 X L g hg hg0 hvalAux ⟨P, hP0, ⟨hdegAux, hnorm⟩, boundedDegree_141⟩
  set Q := optionEquivLeft ℤ (Fin 𝒢.s) P
  refine ⟨Q.coeff Q.natTrailingDegree, ?_, ?_, ?_, ?_⟩
  · have hQ : Q ≠ 0 := by simpa [Q] using hP0
    exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hQ
  · exact (totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans hdegAux
  · intro e
    rw [optionEquivLeft_coeff_coeff]
    exact (coeffLeSupportCoeff _ _).trans hnorm
  · refine aevalEqZero_185 𝒢 𝒢.T 𝒢.mem g hg hg0 hvalAux Q ?_
    rw [← aevalEqOptionEquivLeft_2]
    exact boundedDegree_141
end Arithmetic.V.SharpForm
end
end

/- P.M84765 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Fintype (card)
/-- 证明条件 UnivDualCondCond。 -/ theorem dependentHlevel (frame : GermDerivationCond_2) (types : OneMvPolyCond) (smLeSum : OneMatrixCond)
    (readyAux : MvPolyPolyCond_5) (push : GermMvPolyCond) (addLtCard : SizeDimCond) : UnivDualCondCond := by
  intro integerSimpleLeRfl aevalXDependent aevalXDependent_2 aevalX_2 dependent 𝒢 a X L J ι κ β _ _ _ _ f v u ha algebraMapAux_156
    hlevel hbasis hkill hind hSphereMem
  obtain ⟨hs, hALeL, hL0Aux, hX, m, hFieldTermLeMul, hMulBound_53⟩ := algebraMapAux_156
  obtain ⟨h1, h2, h3, h4, h5⟩ := addLtCard a L m X J ha hALeL hX hFieldTermLeMul
  have hJA : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X)))) hFieldTermLeMul
  have ready : 𝒢.MidMask a X L 2 :=
    ((((aevalXDependent_2 ℚ 𝒢 a X L).2.2.2.2.2.2 (dimA a 9 * L) J ⟨hs, hALeL, hL0Aux, hX, m, hFieldTermLeMul, hMulBound_53⟩).2
      a L (dimA a 9 * L) hs hALeL hL0Aux).2.1 2) (by omega)
  obtain ⟨I, P, hI, hdetAux, transcendentalAlgebraMap_9, hP⟩ :=
    frame aevalXDependent_2 aevalX_2 dependent 𝒢 a X L ι κ β f v u ready hlevel.1 hbasis hkill hind
  have hβ : card β ≤ a := le_trans (Fintype.card_le_of_injective I hI) hlevel.1.1
  obtain ⟨H, hH0, hHAux_2, hTypesDim⟩ := smLeSum integerSimpleLeRfl aevalXDependent types a X (L + dimA a 2)
    (2 * (m + 1) * size (One.arithmeticOne_2 (2 * a + 1) a (L + dimA a 2) + dimA a 1)) J ι β
    (𝒢.z.val ∘ f) (𝒢.mvPIffEval u f) I P ha h3 hlevel.1.1 hX hJA (fun l => (hlevel.1.2 l).2)
    hlevel.2 hI hdetAux hP h4 hSphereMem
  obtain ⟨p, hp0, hPush_2, hAevalEqEval_2⟩ := push aevalXDependent_2 readyAux 𝒢 a X L
    (One.arithmeticOne_2 (2 * a + 1) a (L + dimA a 2)) (dimA a 9 * L) m J β (f ∘ I) H hs hβ hALeL
    (by omega) h1 hX (fun b => (hlevel.1.2 (I b)).1) transcendentalAlgebraMap_9 hH0 hHAux_2 hTypesDim h5
  exact hMulBound_53 p hp0 hPush_2 hAevalEqEval_2
end Arithmetic.V.SharpForm
end
end

/- P.M87273 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
open MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst CharZeroMvPolyCond_8)
open Fintype (card)
/-- 按构造子分别给出 exLogCard 的值。 -/ def exLogCard (a A L : ℕ) : ℕ → ℕ
  | 0 => L
  | i + 1 => A * (exLogCard a A L i + dimA a 1) + 2
/-- 按构造子分别给出 sizeDim_4 的值。 -/ def sizeDim_4 (a A L m n : ℕ) : ℕ → ℕ
  | 0 => m + 1
  | k + 1 => 2 * (sizeDim_4 a A L m n k + 2) ^ size (A * (exLogCard a A L (n - k) + dimA a 1))
/-- 取值为 sizeDim_4 a A L m n (n - i)。 -/ def mat3 (a A L m n i : ℕ) : ℕ := sizeDim_4 a A L m n (n - i)
/-- 规定 aeval y H 非零。 -/ def MvPolyArithCond_2 (N m : ℕ) (J : ℝ) {ι : Type} (y : ι → ℚ) : Prop :=
  ∀ H : MvPolynomial ι ℤ, H ≠ 0 → Arithmetic.CharZeroH N m J H → aeval y H ≠ 0
/-- 要求存在满足所列约束的 ρ。 -/ def EquationSystem (X L : ℕ) {σ τ : Type} [Fintype τ] (p : σ → ℚ) (ω : τ → ℚ) (U : Finset τ) : Prop :=
  ∃ ρ : τ → MvPolynomial (σ ⊕ τ) ℤ, (∀ i, MatDer X (size L) (ρ i)) ∧ AevalPderivCond U (fun i => subst p (ρ i)) ω
/-- 要求存在 H' 使 H' ≠ 0。 -/ def MvPolyTotalDegreeCond_39 : Prop := ∀ (σ υ : Type) (p : σ → ℚ) (H : MvPolynomial (σ ⊕ υ) ℤ), H ≠ 0 → subst p H = 0 →
  ∃ H' : MvPolynomial σ ℤ, H' ≠ 0 ∧ H'.totalDegree ≤ H.totalDegree ∧ (∀ b, ∃ e, H'.coeff b = H.coeff e) ∧
    aeval p H' = 0
/-- 要求存在满足所列约束的 j。 -/ def MvPolyAevalCond_45 : Prop := ∀ (σ τ : Type) [Fintype τ] [DecidableEq τ] (p : σ → ℚ) (U : Finset τ)
  (ρ : τ → MvPolynomial (σ ⊕ τ) ℤ) (ω : τ → ℚ) (H : MvPolynomial (σ ⊕ U) ℤ),
  AevalPderivCond U (fun i => subst p (ρ i)) ω → subst p H ≠ 0 → aeval (Sum.elim p (ω ∘ Subtype.val)) H = 0 →
    ∃ j ∈ U, ∃ H' : MvPolynomial (σ ⊕ τ) ℤ, H'.totalDegree ≤ H.totalDegree ∧
      supportCoeff H' ≤ H.totalDegree ^ H.totalDegree * supportCoeff H ∧
      AevalPderivCond (U.erase j) (fun i => subst p (Function.update ρ j H' i)) ω
/-- 限制 size ℓ ^ size ℓ * supportCoeff H 的上界。 -/ def MvPolyCardCond_40 : Prop := ∀ (ι : Type) [Fintype ι] (a ℓ m X : ℕ) (J : ℝ) (H : MvPolynomial ι ℤ), card ι ≤ a → a ≤ ℓ →
  0 < m → 2 ≤ X → Arithmetic.CharZeroH (size ℓ) m J H →
    size ℓ ^ size ℓ * supportCoeff H ≤ max X ⌈Real.exp (J / m)⌉₊ ^ size (ℓ + 2)
/-- 排除指定的指数函数条件。 -/ def MatIsSymmCases : Prop := ∀ (s : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] (a X L ℓ m : ℕ) (J : ℝ) (p : Fin s → ℚ)
  (ω : τ → ℚ) (U : Finset τ), s + card τ ≤ a → a ≤ ℓ → L ≤ ℓ + 2 → 0 < m → 2 ≤ X → EquationSystem X L p ω U →
  ¬ MvPolyArithCond_2 (size ℓ) m J (Sum.elim p (ω ∘ Subtype.val : U → ℚ)) →
    ¬ MvPolyArithCond_2 (size ℓ) m J p ∨ ∃ j ∈ U, EquationSystem (max X ⌈Real.exp (J / m)⌉₊) (ℓ + 2) p ω (U.erase j)
/-- 规定 L ≤ exLogCard a A L i 等条件。 -/ def DimCond_4 : Prop := ∀ a A L i : ℕ, dimA a 3 ≤ A → 0 < L →
  L ≤ exLogCard a A L i ∧ exLogCard a A L i ≤ exLogCard a A L (i + 1) ∧ exLogCard a A L i + dimA a 1 ≤ A ^ (2 * i + 1) * L
/-- 以 A ^ (2 * n + 2) * L 作为左端的上界。 -/ def DimCond_7 : Prop := ∀ a A L n : ℕ, dimA a 3 ≤ A → 0 < L → n ≤ a →
  A * (exLogCard a A L n + dimA a 1) + n + 1 ≤ A ^ (2 * n + 2) * L
/-- 规定 0 < mat3 a A L m n i 等条件。 -/ def DimSizeCond : Prop := ∀ (a A L m n X : ℕ) (J : ℝ), dimA a 3 ≤ A → 0 < L → 2 ≤ X → n ≤ a →
  ((m + 2) ^ size (A ^ (2 * n + 2) * L) : ℕ) * Real.log X ≤ J → ∀ i ≤ n,
    0 < mat3 a A L m n i ∧ m ≤ mat3 a A L m n i ∧
    4 * ((mat3 a A L m n i + 2) ^ size (A * (exLogCard a A L i + dimA a 1)) : ℕ) * Real.log X ≤ J ∧
    (i < n → mat3 a A L m n i = 2 * (mat3 a A L m n (i + 1) + 2) ^ size (A * (exLogCard a A L (i + 1) + dimA a 1)))
/-- 要求存在满足所列不等式的 U。 -/ def SubmodGenCond : Prop := ∀ (s : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] (a X L A m : ℕ) (J : ℝ) (p : Fin s → ℚ)
  (ω : τ → ℚ), s + card τ ≤ a → dimA a 3 ≤ A → a ≤ L → 0 < L → 2 ≤ X →
  ((m + 2) ^ size (A ^ (2 * card τ + 2) * L) : ℕ) * Real.log X ≤ J →
  MvPolyArithCond_2 (size (A ^ (2 * card τ + 2) * L)) m J p →
    ∃ (U : Finset τ) (X' L' m' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' + dimA a 1 ≤ A ^ (2 * card τ + 1) * L ∧
      EquationSystem X' L' p ω U ∧ ((m' + 2) ^ size (A * (L' + dimA a 1)) : ℕ) * Real.log X' ≤ J ∧
      MvPolyArithCond_2 (size (A * (L' + dimA a 1))) m' J (Sum.elim p (ω ∘ Subtype.val : U → ℚ))
/-- 规定条件 EtaleCoordinatesCardCond。 -/ def ArithCond_6 : Prop := CharZeroGermCond → CharZeroGermCond_4 → SubmodGenCond → EtaleCoordinatesCardCond
/-- 规定条件 MvPolyAevalCond_45。 -/ def LiftCondDimCondCond : Prop := CharZeroMvPolyCond_8 → MvPolyAevalCond_45
/-- 规定条件 MatIsSymmCases。 -/ def LiftCond : Prop := MvPolyTotalDegreeCond_39 → MvPolyAevalCond_45 → MvPolyCardCond_40 → MatIsSymmCases
/-- 规定条件 DimSizeCond。 -/ def DimCondCond_3 : Prop := DimCond_4 → DimCond_7 → DimSizeCond
/-- 规定条件 SubmodGenCond。 -/ def DimCondCond_4 : Prop := MatIsSymmCases → DimCond_4 → DimSizeCond → SubmodGenCond
end Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
end
end

/- P.M82207 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
open MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
open Fintype (card)
namespace DimCondCond_4
/-- 证明 size L ≤ size L'。 -/ theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
/-- 证明条件 MvPolyArithCond_2 N m' J y。 -/ theorem arithmeticCoeff {ι : Type} {N N' m m' : ℕ} {J : ℝ} {y : ι → ℚ} (hN : N ≤ N') (hm : m ≤ m')
    (h : MvPolyArithCond_2 N' m J y) : MvPolyArithCond_2 N m' J y := by
  intro H hH hs
  refine h H hH ⟨hs.1.trans hN, fun b => ?_⟩
  have h0 : 0 ≤ Arithmetic.intHt (H.coeff b) := Real.log_nonneg (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) h0).trans (hs.2 b)
/-- 证明 (P : ℝ) * Real.log Y ≤ J。 -/ theorem logLeJ_2 {P X Y : ℕ} {J : ℝ} (hP : 0 < P) (hX : 2 ≤ X)
    (hJA : 4 * (P : ℝ) * Real.log X ≤ J) (hY : Y ≤ max X ⌈Real.exp (J / ((2 * P : ℕ) : ℝ))⌉₊) :
    (P : ℝ) * Real.log Y ≤ J := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hX2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hl2Aux : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdimLe_2 : 0 ≤ (P : ℝ) * Real.log X := mul_nonneg hP'.le (hl2Aux.le.trans hX2)
  have hJ0Aux : 0 ≤ J := by linarith
  rcases Nat.eq_zero_or_pos Y with rfl | hY0Aux
  · simpa using hJ0Aux
  have hElimEqBy : (0 : ℝ) < Y := by exact_mod_cast hY0Aux
  rcases le_max_iff.1 hY with h | h
  · have h1 : Real.log Y ≤ Real.log X := Real.log_le_log hElimEqBy (by exact_mod_cast h)
    nlinarith [mul_le_mul_of_nonneg_left h1 hP'.le]
  · set t := J / ((2 * P : ℕ) : ℝ) with ht
    have ht0Aux : 0 ≤ t := div_nonneg hJ0Aux (by positivity)
    have hE : (Y : ℝ) ≤ 2 * Real.exp t := by
      have h1 : (Y : ℝ) ≤ ⌈Real.exp t⌉₊ := by exact_mod_cast h
      have h2 := Nat.ceil_lt_add_one (Real.exp_pos t).le
      have h3 : 1 ≤ Real.exp t := Real.one_le_exp ht0Aux
      linarith
    have diffExp : Real.log Y ≤ Real.log 2 + t := by
      calc Real.log Y ≤ Real.log (2 * Real.exp t) := Real.log_le_log hElimEqBy hE
        _ = Real.log 2 + t := by rw [Real.log_mul (by norm_num) (Real.exp_pos t).ne', Real.log_exp]
    have hEvalGtElim : (P : ℝ) * t = J / 2 := by
      rw [ht]; push_cast; field_simp
    nlinarith [mul_le_mul_of_nonneg_left diffExp hP'.le, mul_le_mul_of_nonneg_left hX2 hP'.le]
/-- 证明条件 EquationSystem X L p ω Finset.univ。 -/ theorem systemUniv {σ τ : Type} [Fintype τ] (X L : ℕ) (p : σ → ℚ) (ω : τ → ℚ) :
    EquationSystem X L p ω Finset.univ :=
  ⟨0, fun _ => ⟨by simp, by simp [supportCoeff]⟩,
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun v hvAux _ => funext fun l => hvAux l (Finset.mem_univ l)⟩⟩
/-- 证明所列各项对数条件。 -/ theorem polyE2 (stepsA : MatIsSymmCases) (frobFiber : DimCond_4) (toSAux : DimSizeCond) {s : ℕ} {τ : Type} [Fintype τ]
    [DecidableEq τ] {a X L A m : ℕ} {J : ℝ} {p : Fin s → ℚ} {ω : τ → ℚ} (hs : s + card τ ≤ a)
    (hA : dimA a 3 ≤ A) (hALeL : a ≤ L) (hL : 0 < L) (hX : 2 ≤ X)
    (hJA : ((m + 2) ^ size (A ^ (2 * card τ + 2) * L) : ℕ) * Real.log X ≤ J)
    (hp : MvPolyArithCond_2 (size (A ^ (2 * card τ + 2) * L)) m J p) {i Y : ℕ} {U : Finset τ}
    (hU : U.card + i ≤ card τ) (hXY : X ≤ Y)
    (hY : Y ≤ max X ⌈Real.exp (J / ((2 * (mat3 a A L m (card τ) i + 2) ^
      size (A * (exLogCard a A L i + dimA a 1)) : ℕ) : ℝ))⌉₊)
    (hEval6 : EquationSystem Y (exLogCard a A L i) p ω U) :
    (∃ (U : Finset τ) (X' L' m' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' + dimA a 1 ≤ A ^ (2 * card τ + 1) * L ∧
      EquationSystem X' L' p ω U ∧ ((m' + 2) ^ size (A * (L' + dimA a 1)) : ℕ) * Real.log X' ≤ J ∧
      MvPolyArithCond_2 (size (A * (L' + dimA a 1))) m' J (Sum.elim p (ω ∘ Subtype.val : U → ℚ))) ∨
    ∃ (U' : Finset τ) (Y' : ℕ), U'.card + (i + 1) ≤ card τ ∧ X ≤ Y' ∧
      Y' ≤ max X ⌈Real.exp (J / ((2 * (mat3 a A L m (card τ) (i + 1) + 2) ^
        size (A * (exLogCard a A L (i + 1) + dimA a 1)) : ℕ) : ℝ))⌉₊ ∧
      EquationSystem Y' (exLogCard a A L (i + 1)) p ω U' := by
  have hi : i ≤ card τ := by omega
  have hLogNonneg_2 : 0 < dimA a 3 := by unfold dimA; positivity
  have hA1 : 0 < A := by omega
  obtain ⟨hr0, hMLeR_2, hr4, hrec⟩ := toSAux a A L m (card τ) X J hA hL hX (by omega) hJA i hi
  obtain ⟨isInt182, -, hli⟩ := frobFiber a A L i hA hL
  have hSumNeZero : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hJ0Aux : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) hSumNeZero) hJA
  have hpowA : A ^ (2 * i + 1) * L ≤ A ^ (2 * card τ + 1) * L :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA1 (by omega))
  have hℓ : A * (exLogCard a A L i + dimA a 1) ≤ A ^ (2 * card τ + 2) * L :=
    calc A * (exLogCard a A L i + dimA a 1) ≤ A * (A ^ (2 * card τ + 1) * L) :=
          Nat.mul_le_mul_left _ (hli.trans hpowA)
      _ = A ^ (2 * card τ + 2) * L := by ring
  have hDimEqLeMulOfPosLeft_2 : exLogCard a A L i + dimA a 1 ≤ A * (exLogCard a A L i + dimA a 1) := Nat.le_mul_of_pos_left _ hA1
  by_cases hno : MvPolyArithCond_2 (size (A * (exLogCard a A L i + dimA a 1))) (mat3 a A L m (card τ) i) J
      (Sum.elim p (ω ∘ Subtype.val : U → ℚ))
  · refine Or.inl ⟨U, Y, exLogCard a A L i, mat3 a A L m (card τ) i, hXY, isInt182, hli.trans hpowA, hEval6, ?_, hno⟩
    have hP : 0 < (mat3 a A L m (card τ) i + 2) ^ size (A * (exLogCard a A L i + dimA a 1)) := by positivity
    exact DimCondCond_4.logLeJ_2 hP hX hr4 hY
  rcases stepsA s τ a Y (exLogCard a A L i) (A * (exLogCard a A L i + dimA a 1)) (mat3 a A L m (card τ) i) J p ω U hs
      (by omega) (by omega) hr0 (hX.trans hXY) hEval6 hno with hd | ⟨j, hj, hSysEq⟩
  · exact absurd (DimCondCond_4.arithmeticCoeff (DimCondCond_4.sizeBound_2 hℓ) hMLeR_2 hp) hd
  have hcard := Finset.card_erase_of_mem hj
  have hpos := Finset.card_pos.2 ⟨j, hj⟩
  have hr := hrec (by omega)
  set P := (mat3 a A L m (card τ) i + 2) ^ size (A * (exLogCard a A L i + dimA a 1)) with hPdef
  set Q := (mat3 a A L m (card τ) (i + 1) + 2) ^ size (A * (exLogCard a A L (i + 1) + dimA a 1)) with hQEqAdd
  have hQP : 2 * Q ≤ 2 * P := by
    have : mat3 a A L m (card τ) i + 2 ≤ P :=
      Nat.le_self_pow (by unfold size; positivity) _
    omega
  have hQ : 0 < 2 * Q := by positivity
  have hmono : ⌈Real.exp (J / ((2 * P : ℕ) : ℝ))⌉₊ ≤ ⌈Real.exp (J / ((2 * Q : ℕ) : ℝ))⌉₊ :=
    Nat.ceil_mono (Real.exp_le_exp.2 (div_le_div_of_nonneg_left hJ0Aux (by exact_mod_cast hQ)
      (by exact_mod_cast hQP)))
  refine Or.inr ⟨U.erase j, max Y ⌈Real.exp (J / (mat3 a A L m (card τ) i : ℝ))⌉₊, by omega,
    le_max_of_le_left hXY, ?_, hSysEq⟩
  rw [hr]
  exact max_le (hY.trans (max_le_max le_rfl hmono)) (le_max_right _ _)
end DimCondCond_4
/-- 证明条件 DimCondCond_4。 -/ theorem keyCard : DimCondCond_4 := by
  intro stepsA frobFiber toSAux s τ _ _ a X L A m J p ω hs hA hALeL hL hX hJA hp
  by_contra hNeA
  have key : ∀ i, ∃ (U : Finset τ) (Y : ℕ), U.card + i ≤ card τ ∧ X ≤ Y ∧
      Y ≤ max X ⌈Real.exp (J / ((2 * (mat3 a A L m (card τ) i + 2) ^
        size (A * (exLogCard a A L i + dimA a 1)) : ℕ) : ℝ))⌉₊ ∧ EquationSystem Y (exLogCard a A L i) p ω U := by
    intro i
    induction i with
    | zero => exact ⟨Finset.univ, X, by simp, le_rfl, le_max_left _ _, DimCondCond_4.systemUniv X L p ω⟩
    | succ i ih =>
      obtain ⟨U, Y, hU, hXY, hY, hEval6⟩ := ih
      exact (DimCondCond_4.polyE2 stepsA frobFiber toSAux hs hA hALeL hL hX hJA hp hU hXY hY hEval6).resolve_left hNeA
  obtain ⟨U, Y, hU, -⟩ := key (card τ + 1)
  omega
end Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
end
end

/- P.M25541 -/
section
namespace Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
namespace DimCondCond_3
/-- 证明 4 * z ^ D ≤ M ^ 2 ^ (e + 2 ^ t + 1)。 -/ theorem powBoundAux_943 {M z D e t : ℕ} (hM : 2 ≤ M) (hz : z ≤ M ^ 2 ^ e) (hD : D ≤ 2 ^ 2 ^ t) :
    4 * z ^ D ≤ M ^ 2 ^ (e + 2 ^ t + 1) := by
  have hM1 : 1 ≤ M := by omega
  have h4 : 4 ≤ M ^ 2 := by nlinarith
  have hzDImpl : z ^ D ≤ M ^ 2 ^ (e + 2 ^ t) :=
    calc z ^ D ≤ (M ^ 2 ^ e) ^ D := Nat.pow_le_pow_left hz D
      _ = M ^ (2 ^ e * D) := (pow_mul M _ _).symm
      _ ≤ M ^ (2 ^ e * 2 ^ 2 ^ t) := Nat.pow_le_pow_right hM1 (Nat.mul_le_mul_left _ hD)
      _ = M ^ 2 ^ (e + 2 ^ t) := by rw [pow_add]
  have htwo : 2 ≤ 2 ^ (e + 2 ^ t) :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (e + 2 ^ t) := Nat.pow_le_pow_right two_pos (by have := Nat.two_pow_pos t; omega)
  have hexpAux : 2 + 2 ^ (e + 2 ^ t) ≤ 2 ^ (e + 2 ^ t + 1) := by rw [pow_succ]; omega
  calc 4 * z ^ D ≤ M ^ 2 * M ^ 2 ^ (e + 2 ^ t) := Nat.mul_le_mul h4 hzDImpl
    _ = M ^ (2 + 2 ^ (e + 2 ^ t)) := (pow_add M _ _).symm
    _ ≤ M ^ 2 ^ (e + 2 ^ t + 1) := Nat.pow_le_pow_right hM1 hexpAux
/-- 证明 exLogCard a A L i ≤ exLogCard a A L j。 -/ theorem monotoneGtPow_3 (frobFiber : DimCond_4) {a A L : ℕ} (hA : dimA a 3 ≤ A) (hL : 0 < L) {i j : ℕ} (hij : i ≤ j) :
    exLogCard a A L i ≤ exLogCard a A L j :=
  monotone_nat_of_le_succ (fun k => (frobFiber a A L k hA hL).2.1) hij
/-- 估计 m + 1 的上界。 -/ theorem addBound_593 (a A L m n : ℕ) : ∀ k, m + 1 ≤ sizeDim_4 a A L m n k
  | 0 => le_rfl
  | k + 1 => by
    have ih := addBound_593 a A L m n k
    have hs : size (A * (exLogCard a A L (n - k) + dimA a 1)) ≠ 0 := by unfold size; positivity
    rw [sizeDim_4]
    calc m + 1 ≤ sizeDim_4 a A L m n k + 2 := by omega
      _ ≤ (sizeDim_4 a A L m n k + 2) ^ size (A * (exLogCard a A L (n - k) + dimA a 1)) := Nat.le_self_pow hs _
      _ ≤ 2 * (sizeDim_4 a A L m n k + 2) ^ size (A * (exLogCard a A L (n - k) + dimA a 1)) :=
        Nat.le_mul_of_pos_left _ two_pos
/-- 估计 sizeDim_4 a A L m n k + 2 的上界。 -/ theorem addLePow_135 {a A L m n t : ℕ}
    (hD : ∀ k ≤ n, size (A * (exLogCard a A L k + dimA a 1)) ≤ 2 ^ 2 ^ t) :
    ∀ k ≤ n, sizeDim_4 a A L m n k + 2 ≤ (m + 2) ^ 2 ^ (1 + k * (2 ^ t + 1))
  | 0, _ => by
    simp only [sizeDim_4, zero_mul, add_zero, pow_one]
    nlinarith
  | k + 1, hk => by
    have ih := addLePow_135 (m := m) hD k (by omega)
    have key := powBoundAux_943 (M := m + 2) (by omega) ih (hD (n - k) (by omega))
    have hpos : 1 ≤ (sizeDim_4 a A L m n k + 2) ^ size (A * (exLogCard a A L (n - k) + dimA a 1)) :=
      Nat.one_le_pow _ _ (by omega)
    have hsum : 1 + k * (2 ^ t + 1) + 2 ^ t + 1 = 1 + (k + 1) * (2 ^ t + 1) := by ring
    rw [sizeDim_4, ← hsum]
    calc 2 * (sizeDim_4 a A L m n k + 2) ^ size (A * (exLogCard a A L (n - k) + dimA a 1)) + 2
        ≤ 4 * (sizeDim_4 a A L m n k + 2) ^ size (A * (exLogCard a A L (n - k) + dimA a 1)) := by linarith
      _ ≤ _ := key
end DimCondCond_3
open DimCondCond_3 in
/-- 证明条件 DimCondCond_3。 -/ theorem hsizeSize : DimCondCond_3 := by
  intro frobFiber argumentAux_4 a A L m n X J hA hL hX hn hJA i hi
  have hMatBd := argumentAux_4 a A L n hA hL hn
  have hsize : ∀ k ≤ n, size (A * (exLogCard a A L k + dimA a 1)) ≤ 2 ^ 2 ^ (A * (exLogCard a A L n + dimA a 1)) :=
    fun k hk => by
      unfold size
      exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (monotoneGtPow_3 frobFiber hA hL hk) _)))
  have hc : 0 < dimA a 1 := by unfold dimA; positivity
  have hLogNonneg_2 : a + 2 ≤ dimA a 3 := by
    have : 1000 * (a + 1) ≤ dimA a 3 := Nat.le_self_pow (by norm_num) _
    omega
  have hLogLeAdd_5 : A ≤ A * (exLogCard a A L n + dimA a 1) := Nat.le_mul_of_pos_right A (by omega)
  have hℓ : n + 2 ≤ 2 ^ (A * (exLogCard a A L n + dimA a 1)) := by
    have := Nat.lt_two_pow_self (n := A * (exLogCard a A L n + dimA a 1))
    omega
  have hexpAux : 1 + (n - i + 1) * (2 ^ (A * (exLogCard a A L n + dimA a 1)) + 1) ≤ 2 ^ (A ^ (2 * n + 2) * L) := by
    have h1 : n + 2 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self (n := n + 1)
    have h2 : n - i + 1 ≤ n + 1 := by omega
    calc 1 + (n - i + 1) * (2 ^ (A * (exLogCard a A L n + dimA a 1)) + 1)
        ≤ 1 + (n + 1) * (2 ^ (A * (exLogCard a A L n + dimA a 1)) + 1) := by gcongr
      _ ≤ (n + 2) * 2 ^ (A * (exLogCard a A L n + dimA a 1)) := by nlinarith
      _ ≤ 2 ^ (n + 1) * 2 ^ (A * (exLogCard a A L n + dimA a 1)) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (A * (exLogCard a A L n + dimA a 1) + n + 1) := by ring
      _ ≤ 2 ^ (A ^ (2 * n + 2) * L) := Nat.pow_le_pow_right two_pos hMatBd
  have hlowAux := addBound_593 a A L m n (n - i)
  refine ⟨by unfold mat3; omega, by unfold mat3; omega, ?_, ?_⟩
  · have hr := addLePow_135 (m := m) hsize (n - i) (by omega)
    have key := powBoundAux_943 (M := m + 2) (by omega) hr (hsize i hi)
    have hN : 4 * (mat3 a A L m n i + 2) ^ size (A * (exLogCard a A L i + dimA a 1)) ≤
        (m + 2) ^ size (A ^ (2 * n + 2) * L) := by
      refine key.trans (Nat.pow_le_pow_right (by omega) ?_)
      unfold size
      refine Nat.pow_le_pow_right two_pos (le_trans (le_of_eq ?_) hexpAux)
      ring
    have diffExp : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    calc _ ≤ ((m + 2) ^ size (A ^ (2 * n + 2) * L) : ℕ) * Real.log X :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hN) diffExp
      _ ≤ J := hJA
  · intro hinAux
    have hk : n - i = n - (i + 1) + 1 := by omega
    have hk2Aux : n - (n - (i + 1)) = i + 1 := by omega
    unfold mat3
    rw [hk, sizeDim_4, hk2Aux]
end Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
end

/- P.M80243 -/
section
namespace Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
/-- 证明条件 LiftCond_9。 -/ theorem liftCond_169 (algebraicIndependentGtIdeal : MvPolyTotalDegreeCond_39) (cut : LiftCondDimCondCond) (small : MvPolyCardCond_40) (step : LiftCond)
    (levels : DimCond_4) (completionE : DimCond_7) (insertDistinct_2 : DimCondCond_3) (relationGt : DimCondCond_4) (final : ArithCond_6) : LiftCond_9 :=
  fun hCutEqMin reg above => final reg above (relationGt (step algebraicIndependentGtIdeal (cut hCutEqMin) small) levels (insertDistinct_2 levels completionE))
end Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
end

end

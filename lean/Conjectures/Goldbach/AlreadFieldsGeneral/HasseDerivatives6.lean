import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbc
import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc3
import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc3Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives
import Conjectures.Goldbach.AlreadFieldsGeneral.NullSpaceVanishing
import Conjectures.Goldbach.AlreadFieldsGeneral.UltralimitSequences3
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials7

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M77259 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open Arithmetic.E
/-- 由w'推出MaxCond_10。 -/
theorem maxCond_3 : MaxCond_10 := by
  intro Q x w w' hQ hx hww
  exact ⟨hx.le.trans (zpow_le_zpow_right₀ hQ hww)⟩
/-- 由线性关系推出MaxCond_15。 -/
theorem maxCond_6 : MaxCond_15 := by
  intro Q x y w w' hQ hx hy
  have hQ1Aux : (1:ℝ) ≤ Q := hQ.out
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ1Aux).ne'
  refine ⟨?_⟩
  rw [abs_mul, zpow_add₀ hAevalGtElim]
  exact mul_le_mul hx.le hy.le (abs_nonneg _) (zpow_nonneg (by linarith) _)
/-- 由线性关系推出MaxCond_14。 -/
theorem maxCond : MaxCond_14 := by
  intro Q x y w w' hQ hx hy
  have hQ2Aux : (2:ℝ) ≤ Q := hQ.out
  have hQ1Aux : (1:ℝ) ≤ Q := by linarith
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ1Aux).ne'
  refine ⟨?_⟩
  have h1 : Q ^ w ≤ Q ^ (max w w') := zpow_le_zpow_right₀ hQ1Aux (le_max_left _ _)
  have h2 : Q ^ w' ≤ Q ^ (max w w') := zpow_le_zpow_right₀ hQ1Aux (le_max_right _ _)
  have h3 : Q ^ (max w w' + 1) = Q ^ (max w w') * Q := by rw [zpow_add₀ hAevalGtElim, zpow_one]
  have h4 : 0 ≤ Q ^ (max w w') := zpow_nonneg (by linarith) _
  have h5 : Q ^ (max w w') * 2 ≤ Q ^ (max w w') * Q := mul_le_mul_of_nonneg_left hQ2Aux h4
  have hx' := abs_le.mp (hx.le.trans h1)
  have hy' := abs_le.mp (hy.le.trans h2)
  rw [h3, abs_le]
  constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]
/-- 借助单调性证明CardCondCond_17。 -/
theorem absPowMulComm : CardCondCond_17 := by
  intro Q x w k hQ hx
  refine ⟨?_⟩
  rw [abs_pow, mul_comm, zpow_mul, zpow_natCast]
  gcongr
  exact hx.le
/-- 由线性关系推出CardCond_41。 -/
theorem cardCond_27 : CardCond_41 := by
  intro Q x w hQ hx
  have hQ1Aux : (1:ℝ) ≤ Q := hQ.out
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ1Aux).ne'
  refine ⟨?_⟩
  set m : ℤ := (w + 1) / 2 with hm
  have hwmAux : w ≤ m + m := by omega
  have isMaxAux12 : 0 ≤ Q ^ m := zpow_nonneg (by linarith) _
  rw [abs_of_nonneg (Real.sqrt_nonneg x)]
  have h1 : x ≤ Q ^ m * Q ^ m := by
    calc x ≤ |x| := le_abs_self x
      _ ≤ Q ^ w := hx.le
      _ ≤ Q ^ (m + m) := zpow_le_zpow_right₀ hQ1Aux hwmAux
      _ = Q ^ m * Q ^ m := zpow_add₀ hAevalGtElim m m
  calc √x ≤ √(Q ^ m * Q ^ m) := Real.sqrt_le_sqrt h1
    _ = Q ^ m := Real.sqrt_mul_self isMaxAux12
/-- 用归纳法证明和式的上界。 -/
theorem addLePow_253 (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    push_cast
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
/-- 由线性关系推出CardCond_34。 -/
theorem cardCond_32 : CardCond_34 := by
  intro Q k hQ
  have hQ2Aux : (2:ℝ) ≤ Q := hQ.out
  refine ⟨?_⟩
  rw [zpow_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
  calc (k:ℝ) ≤ 2 ^ k := by linarith [addLePow_253 k]
    _ ≤ Q ^ k := by gcongr
/-- 由线性关系推出CardCond_32。 -/
theorem cardCond_30 : CardCond_32 := by
  intro ι Q s f w k hQ hcard hf
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ).ne'
  have hAevalEqZero_2 : 0 ≤ Q ^ w := zpow_nonneg (by linarith) _
  refine ⟨?_⟩
  calc |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ i ∈ s, Q ^ w := Finset.sum_le_sum fun i hi => (hf i hi).le
    _ = (s.card : ℝ) * Q ^ w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Q ^ k * Q ^ w := mul_le_mul_of_nonneg_right hcard hAevalEqZero_2
    _ = Q ^ ((k : ℤ) + w) := by rw [zpow_add₀ hAevalGtElim, zpow_natCast]
end Arithmetic.E.PairUpper
end
end

/- P.M03349 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
noncomputable section
namespace Arithmetic.E
open APF
/-- 由maxCond_3推出MaxCondCardCondCond。 -/
theorem arithAux_83 : MaxCondCardCondCond :=
  ⟨PairUpper.maxCond_3, PairUpper.maxCond_6, PairUpper.maxCond, PairUpper.absPowMulComm, PairUpper.cardCond_27, PairUpper.cardCond_32, PairUpper.cardCond_30,
      PairUpper.primesCond_2,
    PairUpper.hBHq, PairUpper.primesCard, PairUpper.cardTransLt, PairUpper.arithAux_110, PairUpper.filterLeDivIff,
        PairUpper.filterPrimes_3,
    PairUpper.powBoundCastNonneg⟩
end Arithmetic.E
end
end

/- P.M15014 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.BirationalData
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux
  Arithmetic.V.AlgOfSizeQuotOfSizeCond
open Arithmetic.modularCard (localHeight logDiscr)
/-- 要求MvPolyHomogCond_5。 -/
def MonInjectiveCond : Prop := ∀ (σ μ : Type) [Fintype μ] (κ : ℕ) (mon : μ → σ →₀ ℕ),
    Function.Injective mon →
  (∀ b, Finsupp.degree (mon b) = κ) → ∀ (F : Type) [Field F] [NumberField F] (y : σ → 𝓞 F) (L : ℝ)
      (c : μ → 𝓞 F),
    0 ≤ L → (∀ b, localHeight (c b) ≤ L) → c ≠ 0 → ∑ b, c b * (mon b).prod (fun j m => y j ^ m) = 0 →
        MvPolyHomogCond_5 κ L y
end Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.BirationalData
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.BirationalData
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux
  Arithmetic.V.AlgOfSizeQuotOfSizeCond
open Arithmetic.modularCard (localHeight logDiscr)
open Arithmetic.V (evalAt)
/-- 要求求值恒等式。 -/
def MvPolyEvalCond_22 : Prop := ∀ (γ α R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (x : α → R)
  (g : MvPolynomial (γ ⊕ α) ℤ), eval (f ∘ x) (specialize (f ∘ c) g) = f (evalAt c x g)
/-- 要求aevalEqInl非零。 -/
def PrimeDenCond_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (x : α → WittVector p K), 0 < n →
      (eval x den).coeff 0 ≠ 0 →
    aevalEqInl p K n (β := β) den ≠ 0
end Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.BirationalData
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.BirationalData
open MvPolynomial NumberField Module Arithmetic.V.AlgOfSizeQuotOfSizeCond
open Arithmetic.modularCard (localHeight logDiscr)
open Arithmetic.V (evalAt)
namespace DegreeApplyMon
variable {F : Type} [Field F] [NumberField F]
/-- 化简后证明localHeight为零。 -/
theorem valueEqZero_189 : localHeight (0 : 𝓞 F) = 0 := by
  simp [localHeight, NumberField.house]
/-- 化简后证明localHeight恒等式。 -/
theorem bGtEq (bGt : NumberFieldMaxCond) (n : ℕ) : localHeight (n : 𝓞 F) = intHt n := by
  simpa using ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 n
/-- 化简后证明localHeight为零。 -/
theorem valueEqZero_122 (bGt : NumberFieldMaxCond) : localHeight (1 : 𝓞 F) = 0 := by
  simpa [intHt] using bGtEq (F := F) bGt 1
/-- 用归纳法证明乘积的上界。 -/
theorem prodLeCard (bGt : NumberFieldMaxCond) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) :
    localHeight (∏ i ∈ s, g i) ≤ ∑ i ∈ s, localHeight (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_122 bGt]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [((bGt F).2 (g a) (∏ i ∈ s, g i)).1]
/-- 化简后证明幂的上界。 -/
theorem powLeMul (bGt : NumberFieldMaxCond) (x : 𝓞 F) (n : ℕ) : localHeight (x ^ n) ≤ n * localHeight x := by
  simpa using prodLeCard bGt (Finset.range n) (fun _ => x)
/-- 改写后证明幂的上界。 -/
theorem evalLeDegree (bGt : NumberFieldMaxCond) {σ : Type} (s : σ →₀ ℕ) (y : σ → 𝓞 F) {B : ℝ}
    (hB : ∀ j, localHeight (y j) ≤ B) : localHeight (s.prod fun j m => y j ^ m) ≤ Finsupp.degree s * B := by
  rw [Finsupp.prod, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  exact (prodLeCard bGt _ _).trans (Finset.sum_le_sum fun j _ =>
    (powLeMul bGt _ _).trans (mul_le_mul_of_nonneg_left (hB j) (Nat.cast_nonneg _)))
/-- 用归纳法证明和式的上界。 -/
theorem sumLeLog (bGt : NumberFieldMaxCond) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, localHeight (g i) ≤ B) : localHeight (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_189, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((bGt F).2 (g a) (∑ i ∈ s, g i)).2.1
    have h4 : max (localHeight (g a)) (localHeight (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]) h2
    linarith
/-- 改写后证明localHeight的上界。 -/
theorem detLeCard_3 (bGt : NumberFieldMaxCond) {μ : Type} [Fintype μ] [DecidableEq μ]
    (A : Matrix μ μ (𝓞 F)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j, localHeight (A i j) ≤ B) :
    localHeight A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have htermA : ∀ π : Equiv.Perm μ, localHeight (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤
      Fintype.card μ * B := by
    intro π
    have hp : localHeight (∏ i, A (π i) i) ≤ Fintype.card μ * B :=
      (prodLeCard bGt _ _).trans ((Finset.sum_le_sum fun i _ => h (π i) i).trans (by simp))
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rwa [hs, one_smul]
    · rwa [hs, Units.neg_smul, one_smul, ((bGt F).2 _ 0).2.2.1]
  refine (sumLeLog bGt _ _ (by positivity) fun π _ => htermA π).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_perm]
end DegreeApplyMon
end Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.BirationalData
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.BirationalData
open MvPolynomial NumberField
open Arithmetic.modularCard (localHeight)
namespace MonInjectiveCond
/-- 化简后证明localHeight为零。 -/
theorem valueEqZero_189 {F : Type} [Field F] [NumberField F] : localHeight (0 : 𝓞 F) = 0 := by
  simp [localHeight, NumberField.house]
/-- 改写后证明和式恒等式。 -/
theorem monomialEq_18 {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (hmonAux : Function.Injective mon) (c : μ → R) (b : μ) :
    (∑ i, monomial (mon i) (c i)).coeff (mon b) = c b := by
  classical
  rw [coeff_sum, Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    simp [coeff_monomial, hmonAux.ne hi]
  · simp
/-- 改写后证明和式为零。 -/
theorem monomialEqZero_2 {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (c : μ → R)
    (a : σ →₀ ℕ) (ha : ∀ b, mon b ≠ a) : (∑ i, monomial (mon i) (c i)).coeff a = 0 := by
  classical
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [coeff_monomial, ha i]
end MonInjectiveCond
open MonInjectiveCond in
/-- 分情形证明MonInjectiveCond。 -/
theorem monMonomial : MonInjectiveCond := by
  intro σ μ _ κ mon hmonAux hdegAux F _ _ y L c hL hc hc0 hrel
  refine ⟨∑ b, monomial (mon b) (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hc0
    intro h
    exact hb (by rw [← monomialEq_18 mon hmonAux c b, h]; simp)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial (c b) (hdegAux b)
  · intro a
    by_cases ha : ∃ b, mon b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [monomialEq_18 mon hmonAux c b]
      exact hc b
    · push Not at ha
      rw [monomialEqZero_2 mon c a ha, valueEqZero_189]
      exact hL
  · simpa [map_sum, eval_monomial] using hrel
end Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.BirationalData
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.BirationalData
open MvPolynomial Arithmetic.V.AlgOfSizeQuotOfSizeCond
open Arithmetic.V (evalAt)
/-- 用归纳法证明MvPolyEvalCond_22。 -/
theorem mvPolyInductionOn : MvPolyEvalCond_22 := by
  intro γ α R S _ _ f c x g
  induction g using MvPolynomial.induction_on with
  | C a => simp [specialize, evalAt]
  | add p q hp hq => simp only [specialize, evalAt, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [specialize, evalAt, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp
end Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.BirationalData
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.BirationalData
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
namespace PrimeDenCond_3
/-- 化简后证明系数恒等式。 -/
theorem evalEq_225 {R S σ : Type} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]
    (f : R →+* WittVector p S) (z : σ → WittVector p S) (P : MvPolynomial σ R) :
    (eval₂ f z P).coeff 0 = eval₂ (WittVector.constantCoeff.comp f) (fun a => (z a).coeff 0) P := by
  have h := hom_eval₂ P f WittVector.constantCoeff z
  simpa [WittVector.constantCoeff_apply] using h
/-- 逐点验证系数恒等式。 -/
theorem aevalEqEqEval_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β : Type} (hn : 0 < n)
    (den : MvPolynomial α (WittVector p K)) (y : α ⊕ β → WittVector p K) :
    ev K (fun _ : α ⊕ β => n) y ((mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) den).coeff 0) =
      (eval (y ∘ Sum.inl) den).coeff 0 := by
  rw [mvPolyWittVector, coe_eval₂Hom, evalEq_225, ← AlgHom.coe_toRingHom, hom_eval₂,
      MvPolynomial.eval,
    coe_eval₂Hom, evalEq_225]
  congr 1
  · ext c
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
  · funext a
    simp only [aevalId, WittVector.coeff_mk, hn, dite_true, ev, Function.comp_apply,
        AlgHom.coe_toRingHom]
    exact aeval_X _ _
end PrimeDenCond_3
open PrimeDenCond_3 in
/-- 改写后证明PrimeDenCond_3。 -/
theorem denKey : PrimeDenCond_3 := by
  intro p _ K _ n α β den x hn hx hEq34
  have key := congrArg (ev K (fun _ : α ⊕ β => n) (Sum.elim x 0)) hEq34
  rw [aevalEqInl, map_pow, aevalEqEqEval_2 p K n hn, map_zero] at key
  exact pow_ne_zero _ hx key
end Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.BirationalData
end
end
end

/- P.M95579 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.NumRk10
open Arithmetic.V.AlgOfSizeQuotOfSizeCond NumberField Module AbcStatement
open Arithmetic.modularCard (localHeight logDiscr)
/-- 要求对数为零。 -/
def NumberFieldInfinitePlaceCond_24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
  ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0
/-- 要求ht等条件同时成立。 -/
def NumberFieldInfinitePlaceCond_11 : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ x : F, ht x⁻¹ = ht x) ∧
  ∀ x : F, x ≠ 0 → ∀ v : InfinitePlace F, |Real.log (v x)| ≤ finrank ℚ F * ht x
end Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.NumRk10
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.NumRk10
open NumberField
namespace NumberFieldInfinitePlaceCond_24
/-- 化简后证明两项非零。 -/
theorem valueNeZero_233 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0)
    (w : FinitePlace F) :
    w x ≠ 0 := by
  simpa using hx
/-- 化简后证明两项非零。 -/
theorem valueNeZero_217 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0)
    (v : InfinitePlace F) :
    v x ≠ 0 := by
  simpa using hx
/-- 改写后证明对数恒等式。 -/
theorem logEqFinitePlace {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    Real.log (∏ᶠ w : FinitePlace F, w x) = ∑ᶠ w : FinitePlace F, Real.log (w x) := by
  have hfin : (Function.mulSupport fun w : FinitePlace F => w x).Finite :=
      FinitePlace.hasFiniteMulSupport hx
  have hsub : Function.support (fun w : FinitePlace F => Real.log (w x)) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    intro h1
    exact hw (by simp [h1])
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ hsub,
    Real.log_prod]
  intro w _
  exact valueNeZero_233 hx w
/-- 改写后证明对数恒等式。 -/
theorem logEqInfinitePlace_4 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    Real.log (∏ v : InfinitePlace F, v x ^ v.mult) = ∑ v : InfinitePlace F,
        v.mult * Real.log (v x) := by
  rw [Real.log_prod]
  · simp [Real.log_pow]
  · intro v _
    exact pow_ne_zero _ (valueNeZero_217 hx v)
end NumberFieldInfinitePlaceCond_24
open NumberFieldInfinitePlaceCond_24 in
/-- 改写后证明该结论。 -/
theorem logProdAbsEqOne : NumberFieldInfinitePlaceCond_24 := by
  intro F _ _ x hx
  have h := congrArg Real.log (prod_abs_eq_one hx)
  rw [Real.log_mul, logEqInfinitePlace_4 hx, logEqFinitePlace hx, Real.log_one] at h
  · exact h
  · exact Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (valueNeZero_217 hx v)
  · rw [FinitePlace.prod_eq_inv_abs_norm hx]
    simpa using hx
end Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.NumRk10
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.NumRk10
open Arithmetic.V.AlgOfSizeQuotOfSizeCond NumberField Module AbcStatement
namespace NumberFieldInfinitePlaceCond_11
variable {F : Type} [Field F] [NumberField F]
/-- 由线性关系推出Real.posLog的上界。 -/
theorem posLogLeHeight_2 (x : F) (v : InfinitePlace F) : Real.posLog (v x) ≤
    Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w x) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have htermA : Real.posLog (v x) ≤ v.mult * Real.posLog (v x) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have hsum : (v.mult : ℝ) * Real.posLog (v x) ≤ ∑ w : InfinitePlace F,
      w.mult * Real.posLog (w x) :=
    Finset.single_le_sum (f := fun w : InfinitePlace F => (w.mult : ℝ) * Real.posLog (w x))
      (fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ v)
  linarith
/-- 由线性关系推出对数的上界。 -/
theorem logLeHeight_2 (x : F) (v : InfinitePlace F) : |Real.log (v x)| ≤
    Height.logHeight₁ x := by
  rw [abs_le]
  constructor
  · have h := posLogLeHeight_2 x⁻¹ v
    rw [Height.logHeight₁_inv, map_inv₀, Real.posLog_apply] at h
    rw [Real.log_inv] at h
    linarith [le_max_right 0 (-Real.log (v x))]
  · have h := posLogLeHeight_2 x v
    rw [Real.posLog_apply] at h
    linarith [le_max_right 0 (Real.log (v x))]
/-- 改写后证明维数恒等式。 -/
theorem finrankEqLog (x : F) : (finrank ℚ F : ℝ) * ht x = Height.logHeight₁ x := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (finrank_pos (R := ℚ) (M := F)).ne'
  rw [ht, mul_div_cancel₀ _ hd]
end NumberFieldInfinitePlaceCond_11
/-- 改写后证明该结论。 -/
theorem heightLogHeight_2 : NumberFieldInfinitePlaceCond_11 := fun F _ _ =>
  ⟨fun x => by rw [ht, ht, Height.logHeight₁_inv],
   fun x _ v => (NumberFieldInfinitePlaceCond_11.finrankEqLog x).symm ▸ NumberFieldInfinitePlaceCond_11.logLeHeight_2 x v⟩
end Arithmetic.VariantsCore.IsCMCondIsAlgebraicCond.NumRk10
end
end
end

/- P.M18719 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
noncomputable section
namespace Arithmetic.AdditivePointCond_2
open Module MvPolynomial Filter Height Real
open Arithmetic.V (Specialization)
open Arithmetic.V.CosDist (BoundedHeightField elimPadicNorm UltrafilterNumberFieldCond)
/-- 取PlaceA为Option Nat.Primes。 -/
abbrev PlaceA : Type := Option Nat.Primes
/-- 汇集U、J等数据。 -/
structure UFRep : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : BoundedHeightField U J fun _ => ℚ
/-- 要求属于给定集合。 -/
def UFRep.SubalgebraCond (𝒮 : UFRep) {M : ℕ} (P : ℕ → Set (Fin (M + 1) → ℚ))
    (x : Fin (M + 1) → 𝒮.𝔸.L) : Prop :=
  ∀ᶠ i in 𝒮.U, (fun a => 𝒮.𝔸.val i (x a)) ∈ P i
/-- 以求和定义supportEq_2。 -/
def UFRep.supportEq_2 (𝒮 : UFRep) {γ : Type} [Fintype γ] (g : γ → 𝒮.𝔸.L) (V : Finset (γ → ℚ)) (i : ℕ)
    (w : PlaceA) : ℝ :=
  ⨆ η : V, ∑ a, (η.1 a : ℝ) * log (elimPadicNorm w (𝒮.𝔸.val i (g a)))
/-- 汇集M、q等数据。 -/
structure CoordinateSystem extends UFRep where
  M : ℕ
  q : ℕ
  β : ℕ
  P : ℕ → ℕ → Set (Fin (M + 1) → ℚ)
  f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) 𝔸.L
  I : Ideal (MvPolynomial (Fin (M + 1)) 𝔸.L)
  pos : 1 ≤ M
  two_le : 2 ≤ q
  cone : ∀ j i, ∀ y ∈ P j i, y ≠ 0 ∧ logHeight y ≤ J i ∧ ∀ c : ℚ, c ≠ 0 → c • y ∈ P j i
  anti : ∀ j i, P (j + 1) i ⊆ P j i
  homogeneous : ∀ l, (f l).IsHomogeneous q
  midNumbers : ∀ j x, toUFRep.SubalgebraCond (P (j + 1)) x → toUFRep.SubalgebraCond (P j) (lift f x)
  dense : ∀ j g, g ∈ I ↔ ∀ x, toUFRep.SubalgebraCond (P j) x → eval x g = 0
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin (M + 1)) 𝔸.L ⧸ I)
  genAux : ∀ g ∈ I, g.IsHomogeneous 1 → g = 0
  adjoinEqTop_2 : ∀ a, X a ^ β ∈ I ⊔ Ideal.span (Set.range f)
namespace CoordinateSystem
variable (𝒯 : CoordinateSystem)
end CoordinateSystem
end Arithmetic.AdditivePointCond_2
end
end
section
noncomputable section
namespace Arithmetic.AdditivePointCond_2
open Module Real NumberField Matrix AbcStatement
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}
/-- 逐点定义size。 -/
def size (v : InfinitePlace K ⊕ FinitePlace K) (a : K) : ℝ :=
  v.elim (fun v => v a ^ v.mult) fun w => w a
/-- 汇集A、y等数据。 -/
structure ProjVarsCond2 (K : Type) [Field K] [NumberField K] (n : ℕ) where
  A : InfinitePlace K ⊕ FinitePlace K → Matrix (Fin n) (Fin n) K
  y : InfinitePlace K ⊕ FinitePlace K → Fin n → ℝ
  matNeZero3 : ∀ v, (A v).det ≠ 0
  finite : {v | A v ≠ 1 ∨ y v ≠ 0}.Finite
namespace ProjVarsCond2
variable (g : ProjVarsCond2 K n)
end ProjVarsCond2
end Arithmetic.AdditivePointCond_2
end
end
end

/- P.M59749 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.AdditivePointCond_2.PlaceSubmCond
open Arithmetic.AdditivePointCond_2 Module Real NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
  MeasureTheory Matrix
open scoped nonZeroDivisors Classical
/-- 由Ideal.absNorm构造idealAbsNorm_6。 -/
def idealAbsNorm_6 {K : Type} [Field K] [NumberField K] (w : FinitePlace K) : ℝ :=
  (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
/-- 要求所需的I存在。 -/
def NumberFieldFinitePlaceCond_18 : Prop := ∀ (K : Type) [Field K] [NumberField K] (e : FinitePlace K → ℤ),
  (Function.support e).Finite → ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
    (∀ a : K, a ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ↔ ∀ w, size (.inr w) a ≤ idealAbsNorm_6 w ^ (-e w)) ∧
    (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
        exp (∑ᶠ w, (e w : ℝ) * log (idealAbsNorm_6 w))
end Arithmetic.AdditivePointCond_2.PlaceSubmCond
end
end
section
noncomputable section
namespace Arithmetic.AdditivePointCond_2.PlaceSubmCond
open NumberField IsDedekindDomain Real
open scoped nonZeroDivisors
namespace NumberFieldFinitePlaceCond_18
variable {K : Type} [Field K] [NumberField K]
/-- 整理多项式得赋值恒等式。 -/
theorem valuationEqWithZero_3 (v : HeightOneSpectrum (𝓞 K)) {u : K} (hu : u ≠ 0) :
    v.valuation K u =
      WithZero.exp (-FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ u)) := by
  classical
  obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (𝓞 K)⁰ u
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hu
  have hspanA : FractionalIdeal.spanSingleton (𝓞 K)⁰ (IsLocalization.mk' K n d) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K) d)⁻¹ *
        ((Ideal.span {n} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton]
    apply congr_arg
    rw [IsFractionRing.mk'_eq_div, div_eq_mul_inv, mul_comm]
  rw [FractionalIdeal.count_well_defined K v
      (by rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu) hspanA,
    HeightOneSpectrum.valuation_of_mk', HeightOneSpectrum.intValuation_if_neg _ hn,
    HeightOneSpectrum.intValuation_if_neg _ (nonZeroDivisors.coe_ne_zero d), ← WithZero.exp_sub]
  congr 1
  ring
/-- 改写后证明幂恒等式。 -/
theorem idealEq_11 (w : FinitePlace K) {a : K} (ha : a ≠ 0) :
    w a = idealAbsNorm_6 w ^ (-FractionalIdeal.count K w.maximalIdeal
      (FractionalIdeal.spanSingleton (𝓞 K)⁰ a)) := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', valuationEqWithZero_3 _ ha,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  -- 指数映射后取对数便还原分式理想的阶。
  rw [WithZero.log_exp]
  simp [idealAbsNorm_6]
/-- 改写后证明至多为一。 -/
theorem xLeOne_2 {X : FractionalIdeal (𝓞 K)⁰ K} (hX : X ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), 0 ≤ FractionalIdeal.count K v X) : X ≤ 1 := by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hX]
  have hpowA : ∀ v : HeightOneSpectrum (𝓞 K),
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ FractionalIdeal.count K v X =
        ((v.asIdeal ^ (FractionalIdeal.count K v X).toNat : Ideal (𝓞 K)) :
            FractionalIdeal (𝓞 K)⁰ K) := by
    intro v
    rw [FractionalIdeal.coeIdeal_pow, ← zpow_natCast, Int.toNat_of_nonneg (h v)]
  simp_rw [hpowA]
  rw [← FractionalIdeal.coeIdeal_finprod (𝓞 K)⁰ K (le_refl _)]
  exact FractionalIdeal.coeIdeal_le_one
/-- 由线性关系推出属于HeightOneSpectrum。 -/
theorem heightOneSpectrumIff {J : FractionalIdeal (𝓞 K)⁰ K} (hJA : J ≠ 0) {a : K} (ha : a ≠ 0) :
    a ∈ J ↔ ∀ v : HeightOneSpectrum (𝓞 K),
      FractionalIdeal.count K v J ≤ FractionalIdeal.count K v
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ a) := by
  have hA : FractionalIdeal.spanSingleton (𝓞 K)⁰ a ≠ 0 := by
    rwa [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
  rw [← FractionalIdeal.spanSingleton_le_iff_mem]
  refine ⟨fun h v => FractionalIdeal.count_mono K v hA h, fun h => ?_⟩
  have hX : FractionalIdeal.spanSingleton (𝓞 K)⁰ a * J⁻¹ ≠ 0 := mul_ne_zero hA (inv_ne_zero hJA)
  have hle := xLeOne_2 hX fun v => by
    rw [FractionalIdeal.count_mul K v hA (inv_ne_zero hJA), FractionalIdeal.count_inv]
    linarith [h v]
  calc FractionalIdeal.spanSingleton (𝓞 K)⁰ a =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ a * J⁻¹ * J := by
        rw [inv_mul_cancel_right₀ hJA]
    _ ≤ 1 * J := mul_le_mul_left hle J
    _ = J := one_mul J
/-- 以乘积定义fractionalIdeal_4。 -/
def fractionalIdeal_4 (T : Finset (FinitePlace K)) (e : FinitePlace K → ℤ) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  ∏ w ∈ T, Units.mk0 (w.maximalIdeal.asIdeal : FractionalIdeal (𝓞 K)⁰ K)
    (FractionalIdeal.coeIdeal_ne_zero.mpr w.maximalIdeal.ne_bot) ^ e w
open Classical in
/-- 改写后证明count恒等式。 -/
theorem fractionalIdealEq_3 (T : Finset (FinitePlace K)) (e : FinitePlace K → ℤ)
    (w₀ : FinitePlace K) :
    FractionalIdeal.count K w₀.maximalIdeal (fractionalIdeal_4 T e : FractionalIdeal (𝓞 K)⁰ K) =
      if w₀ ∈ T then e w₀ else 0 := by
  classical
  rw [fractionalIdeal_4, Units.coe_prod, FractionalIdeal.count_prod K _ _ _ fun w _ => by
    rw [Units.val_zpow_eq_zpow_val]
    exact zpow_ne_zero _ (Units.ne_zero _)]
  simp_rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, FractionalIdeal.count_zpow,
    FractionalIdeal.count_maximal, FinitePlace.maximalIdeal_inj]
  simp
/-- 改写后证明绝对范数恒等式。 -/
theorem fractionalIdealEqProd (T : Finset (FinitePlace K)) (e : FinitePlace K → ℤ) :
    (FractionalIdeal.absNorm (fractionalIdeal_4 T e : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      ∏ w ∈ T, idealAbsNorm_6 w ^ e w := by
  rw [fractionalIdeal_4, Units.coe_prod, map_prod, Rat.cast_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, Units.val_mk0, FractionalIdeal.coeIdeal_absNorm,
    Rat.cast_zpow, Rat.cast_natCast, idealAbsNorm_6]
/-- 改写后证明idealAbsNorm_6大于一。 -/
theorem oneStrictBound_16 (w : FinitePlace K) : 1 < idealAbsNorm_6 w := by
  rw [idealAbsNorm_6]
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
end NumberFieldFinitePlaceCond_18
open NumberFieldFinitePlaceCond_18 in
/-- 改写后证明该结论。 -/
theorem hcountFractionalIdeal : NumberFieldFinitePlaceCond_18 := by
  intro K _ _ e he
  classical
  have hcountA : ∀ w, FractionalIdeal.count K w.maximalIdeal
      (fractionalIdeal_4 he.toFinset e : FractionalIdeal (𝓞 K)⁰ K) = e w := by
    intro w
    rw [fractionalIdealEq_3]
    split_ifs with h
    · rfl
    · exact (by simpa using h : e w = 0).symm
  refine ⟨fractionalIdeal_4 he.toFinset e, fun a => ?_, ?_⟩
  · change _ ↔ ∀ w : FinitePlace K, w a ≤ idealAbsNorm_6 w ^ (-e w)
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [FractionalIdeal.zero_mem, map_zero, true_iff]
      exact fun w => (zpow_pos ((zero_lt_one).trans (oneStrictBound_16 w)) _).le
    rw [heightOneSpectrumIff (Units.ne_zero _) ha]
    have key : ∀ w : FinitePlace K, w a ≤ idealAbsNorm_6 w ^ (-e w) ↔
        FractionalIdeal.count K w.maximalIdeal
            (fractionalIdeal_4 he.toFinset e : FractionalIdeal (𝓞 K)⁰ K) ≤
          FractionalIdeal.count K w.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 K)⁰ a) := by
      intro w
      rw [idealEq_11 w ha, zpow_le_zpow_iff_right₀ (oneStrictBound_16 w), hcountA, neg_le_neg_iff]
    simp_rw [key]
    refine ⟨fun h w => h _, fun h v => ?_⟩
    have hvAux := h (FinitePlace.mk v)
    rwa [FinitePlace.maximalIdeal_mk] at hvAux
  · rw [fractionalIdealEqProd, finsum_eq_sum_of_support_subset _ (s := he.toFinset) fun w hw => by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, Int.cast_eq_zero, not_or] at hw
      simpa using hw.1, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    have hpos : 0 < idealAbsNorm_6 w := (zero_lt_one).trans (oneStrictBound_16 w)
    rw [mul_comm, ← Real.rpow_def_of_pos hpos, Real.rpow_intCast]
end Arithmetic.AdditivePointCond_2.PlaceSubmCond
end
end
end

/- P.M73390 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
open Polynomial Arithmetic.One
namespace ArithVariantsCond_5
variable {L : Type} [Field L]
/-- 由整数约束推出系数为零。 -/
theorem coeffEqZero_6 {P : (PowerSeries L)[X]} {n : ℕ} (hP : P.Monic)
    (hd : P.natDegree = n + 1)
    (h : ∀ k ≤ n, PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0) (k : ℕ) :
    PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0 := by
  rcases Nat.lt_trichotomy k (n + 1) with hk | rfl | hk
  · exact h k (by omega)
  · intro h0
    have h1 : P.coeff (n + 1) = 1 := by rw [← hd]; exact hP
    rw [h1, PowerSeries.coeff_zero_one] at h0
    exact absurd h0 one_ne_zero
  · intro _
    exact coeff_eq_zero_of_natDegree_lt (by omega)
/-- 用外延性验证derivative恒等式。 -/
theorem laurentSeriesEqHahnSeries (n : ℕ) (g : (PowerSeries L)[X]) [CharZero L] :
    derivative g = C ((n : PowerSeries L) + 1) * derivativeAux n g := by
  ext k
  rw [coeff_C_mul, derivativeAux, AddMonoidAlgebra.coeff_smul_apply, Algebra.smul_def, ← mul_assoc]
  have : ((n : PowerSeries L) + 1) * algebraMap ℚ (PowerSeries L) ((n + 1 : ℚ)⁻¹) = 1 := by
    rw [← map_natCast (algebraMap ℚ (PowerSeries L)), ← map_one (algebraMap ℚ (PowerSeries L)),
        ← map_add, ← map_mul]
    congr 1
    have : (n + 1 : ℚ) ≠ 0 := by positivity
    field_simp
  rw [this, one_mul]
variable [CharZero L]
/-- 改写后证明derivativeAux等条件同时成立。 -/
theorem monicEqN {g : (PowerSeries L)[X]} {n : ℕ} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (derivativeAux n g).Monic ∧ (derivativeAux n g).natDegree = n := by
  have hn : ((n : PowerSeries L) + 1) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    rw [map_add, map_natCast, map_one, map_zero] at this
    exact Nat.cast_add_one_ne_zero n this
  have hc : ∀ k, g.coeff (k + 1) * ((k : PowerSeries L) + 1) =
      ((n : PowerSeries L) + 1) * (derivativeAux n g).coeff k := by
    intro k; rw [← coeff_derivative, laurentSeriesEqHahnSeries n g, coeff_C_mul]
  have hle : (derivativeAux n g).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have h0 : g.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt
        (by rw [hd]; exact_mod_cast Nat.succ_lt_succ hk)
    have := hc k
    rw [h0, zero_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hn
  have h1 : (derivativeAux n g).coeff n = 1 := by
    have := hc n
    rw [← hd, hg.coeff_natDegree, one_mul] at this
    exact (mul_eq_left₀ hn).mp this.symm
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hle h1,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [h1]; exact one_ne_zero)⟩
/-- 由整数约束推出属于rangeCoeff_2。 -/
theorem coeffMemAdd_7 {g : (PowerSeries L)[X]} {n k : ℕ} (hk : k ≤ n) :
    g.coeff k ∈ rangeCoeff_2 (n + 1) g := by
  simp only [rangeCoeff_2, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl ⟨k, by omega, rfl⟩)
/-- 化简后证明属于rangeCoeff_2。 -/
theorem sMemAdd_4 {g : (PowerSeries L)[X]} {n : ℕ} {s : PowerSeries L}
    (hs : s ∈ rangeCoeff_2 n (derivativeAux n g)) : s ∈ rangeCoeff_2 (n + 1) g := by
  simp only [rangeCoeff_2, List.mem_append]
  exact Or.inl (Or.inr hs)
/-- 由整数约束推出属于rangeCoeff_2。 -/
theorem sMemAdd_3 {g : (PowerSeries L)[X]} {n k : ℕ} (hk : k ≤ n)
    {s : PowerSeries L}
    (hs : s ∈ rangeCoeff_2 n (aevalDerivative n k g)) : s ∈ rangeCoeff_2 (n + 1) g := by
  simp only [rangeCoeff_2, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩
end ArithVariantsCond_5
open ArithVariantsCond_5 in
/-- 分情形证明ArithVariantsCond_5。 -/
theorem hasseDerivEval : ArithVariantsCond_5 := by
  intro hS hC hU L _ _ _ w n g x hg hd hsym hx
  classical
  obtain ⟨hpmAux, hpd⟩ := monicEqN hg hd
  obtain ⟨b, hpb, -, -⟩ := hS L n (derivativeAux n g) hpmAux hpd
    (fun s hs => hsym s (sMemAdd_4 hs))
  have hcvCore : ∀ k, aevalDerivative n k g = ∏ i, (X - C ((hasseDeriv k g).eval (b i))) := by
    intro k
    rw [aevalDerivative, hpb]
    exact hC _ n b _
  have hPowerSeriesEq_10 : ∀ k ≤ n, ∀ i, PowerSeries.coeff 0 ((hasseDeriv k g).eval (b i)) = 0 →
      (hasseDeriv k g).eval (b i) = 0 := by
    intro k hk i
    obtain ⟨e, he, he0, -⟩ := hS L n (aevalDerivative n k g) (Matrix.charpoly_monic _)
      (by rw [aevalDerivative, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
      (fun s hs => hsym s (sMemAdd_3 hk hs))
    have oneLeExpExp : (aevalDerivative n k g).eval ((hasseDeriv k g).eval (b i)) = 0 := by
      rw [hcvCore k, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [he, eval_prod, Finset.prod_eq_zero_iff] at oneLeExpExp
    obtain ⟨j, -, hj⟩ := oneLeExpExp
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
    rw [hj]
    exact he0 j
  obtain ⟨a, haS, hminAux⟩ := Finset.exists_min_image (insert 0 (Finset.univ.image b))
    (fun a => w (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a)) ⟨0, Finset.mem_insert_self _ _⟩
  have ha : a = 0 ∨ ∃ j, b j = a := by simpa using haS
  have hmonAux : (taylor a g).Monic := by
    rw [Monic, leadingCoeff_taylor]
    exact hg
  have hzu : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 →
      (hasseDeriv k g).eval a = 0 := by
    intro k
    rw [← taylor_coeff]
    refine coeffEqZero_6 hmonAux (by rw [natDegree_taylor, hd]) (fun k hk => ?_) k
    rcases ha with rfl | ⟨j, rfl⟩
    · rw [taylor_zero]
      exact hsym _ (coeffMemAdd_7 hk)
    · rw [taylor_coeff]
      exact hPowerSeriesEq_10 k hk j
  refine ⟨a, ?_, ?_, ?_, ?_, hzu, ?_⟩
  · rcases ha with rfl | ⟨j, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ?_
      rw [hpb, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  · by_cases hxa : x - a = 0
    · exact Or.inl hxa
    · refine Or.inr (hU L (taylor a g) (x - a) hmonAux
          (fun k => by rw [taylor_coeff]; exact hzu k) ?_ hxa)
      rw [taylor_eval, sub_add_cancel, hx]
  · rw [map_sub]
    simpa using hminAux 0 (Finset.mem_insert_self _ _)
  · intro c hc
    have hderAux : derivative (g.map PowerSeries.constantCoeff) =
        C ((n : L) + 1) * ∏ i, (X - C (PowerSeries.constantCoeff (b i))) := by
      rw [derivative_map, laurentSeriesEqHahnSeries n g, hpb, Polynomial.map_mul, map_C, Polynomial.map_prod]
      simp
    rw [hderAux, eval_mul, eval_C, eval_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at hc
    rcases hc with hc | ⟨i, -, hi⟩
    · exact absurd hc (Nat.cast_add_one_ne_zero n)
    · rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
      rw [map_sub, hi, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hminAux (b i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · intro ha0 k hk
    rcases ha with rfl | ⟨j, rfl⟩
    · exact absurd rfl ha0
    · rw [hcvCore k, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
end Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
namespace CharZeroAbsoluteValueCond_4
variable {L : Type} [Field L] [CharZero L] (w : AbsoluteValue L ℝ)
/-- 由w.pos推出m.factorial为正。 -/
theorem factorialPos_2 (m : ℕ) : 0 < w (m.factorial : L) :=
  w.pos (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
omit [CharZero L] in
/-- 改写后证明d.factorial的上界。 -/
theorem factorialBound_22 (h : ∀ n : ℕ, w (n : L) ≤ 1) {m d : ℕ} (hmdCore : m ≤ d) :
    w (d.factorial : L) ≤ w (m.factorial : L) := by
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hmdCore
  rw [hk, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (h k)
/-- 由整数约束推出该量至少为一。 -/
theorem oneBound_122 (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) {n : ℕ} (hn : 0 < n) : 1 ≤ w (n : L) := by
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  · have hq : ¬ ∀ k : ℕ, (w.comp (Rat.castHom L).injective) (k : ℚ) ≤ 1 := by
      simpa using h
    simpa using (Rat.AbsoluteValue.one_lt_of_not_bounded hq hn1).le
  · obtain rfl : n = 1 := by omega
    simp
/-- 用归纳法证明m.factorial至少为一。 -/
theorem oneLeFactorial_4 (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) (m : ℕ) :
    1 ≤ w (m.factorial : L) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, map_mul]
    exact one_le_mul_of_one_le_of_one_le (oneBound_122 w h k.succ_pos) ih
end CharZeroAbsoluteValueCond_4
open CharZeroAbsoluteValueCond_4 in
/-- 分情形证明该结论。 -/
theorem maxLeMaxLeRfl : CharZeroAbsoluteValueCond_4 := by
  intro L _ _ w m d hmdCore
  by_cases h : ∀ n : ℕ, w (n : L) ≤ 1
  · exact max_le_max le_rfl
      (inv_anti₀ (factorialPos_2 w d) (factorialBound_22 w h hmdCore))
  · rw [max_eq_left (inv_le_one_of_one_le₀ (oneLeFactorial_4 w h m)),
      max_eq_left (inv_le_one_of_one_le₀ (oneLeFactorial_4 w h d))]
end Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
namespace AbsoluteValueEvalCond
open Polynomial
variable {L : Type} [Field L]
/-- 整理多项式得乘积恒等式。 -/
theorem addEqTaylor (g : L[X]) (a t : L) :
    g.comp (C a + C t * X) = (taylor a g).comp (C t * X) := by
  rw [taylor_apply, comp_assoc]
  congr 1
  simp only [add_comp, X_comp, C_comp]
  ring
/-- 改写后证明系数恒等式。 -/
theorem coeffEqHasseDeriv_2 (g : L[X]) (a t : L) (k : ℕ) :
    (g.comp (C a + C t * X)).coeff k = (hasseDeriv k g).eval a * t ^ k := by
  rw [addEqTaylor, comp_C_mul_X_coeff, taylor_coeff]
/-- 化简后证明求值恒等式。 -/
theorem derivativeEq_7 (g : L[X]) (a t b : L) :
    (derivative (g.comp (C a + C t * X))).eval b = t * (derivative g).eval (a + t * b) := by
  simp [derivative_comp, eval_comp]
/-- 化简后证明求值恒等式。 -/
theorem evalEq_136 (g : L[X]) (x a : L) :
    (g.comp (C a + C (x - a) * X)).eval 1 = g.eval x := by
  simp [eval_comp]
end AbsoluteValueEvalCond
open Polynomial AbsoluteValueEvalCond in
/-- 整理多项式得该结论。 -/
theorem subNeZeroPos : AbsoluteValueEvalCond := by
  intro L _ w g x a hx hax valuationAlgebraMap_5
  have ht : x - a ≠ 0 := sub_ne_zero.mpr hax.symm
  have hwt : 0 < w (x - a) := w.pos ht
  refine ⟨by rw [evalEq_136, hx], ?_, ?_, ?_, coeffEqHasseDeriv_2 g a (x - a)⟩
  · rw [derivativeEq_7]
    congr 2
    ring
  · intro h
    have := valuationAlgebraMap_5 x h
    rw [sub_self, map_zero] at this
    exact absurd this (not_le.mpr hwt)
  · intro b hb
    rw [derivativeEq_7] at hb
    have hcrit : (derivative g).eval (a + (x - a) * b) = 0 := (mul_eq_zero.mp hb).resolve_left ht
    have h := valuationAlgebraMap_5 _ hcrit
    have hx' : x - (a + (x - a) * b) = (x - a) * (1 - b) := by ring
    rw [hx', map_mul, w.map_sub 1 b] at h
    exact (le_mul_iff_one_le_right hwt).mp (by simpa using h)
end Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
end
end
end

/- P.M52047 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.One
open PowerSeries in
/-- 整理多项式得z₁。 -/
private lemma powDvdEval_2 {L : Type} [Field L] (P : Polynomial (PowerSeries L))
    {z₁ z₂ : PowerSeries L} {n : ℕ} (h₁ : X ∣ z₁) (h₂ : X ∣ z₂) (h : X ^ n ∣ z₁ - z₂) :
    X ^ (n + 1) ∣ z₁ ^ 2 * P.eval z₁ - z₂ ^ 2 * P.eval z₂ := by
  have e : z₁ ^ 2 * P.eval z₁ - z₂ ^ 2 * P.eval z₂ =
      (z₁ - z₂) * ((z₁ + z₂) * P.eval z₁) + z₂ ^ 2 * (P.eval z₁ - P.eval z₂) := by ring
  rw [e]
  refine dvd_add ?_ ?_
  · rw [pow_succ]
    exact mul_dvd_mul h (dvd_mul_of_dvd_left (dvd_add h₁ h₂) _)
  · rw [pow_succ']
    exact mul_dvd_mul (dvd_pow h₂ two_ne_zero) (h.trans (Polynomial.sub_dvd_eval_sub z₁ z₂ P))
open PowerSeries in
/-- 用外延性验证两项为零。 -/
private lemma valueEqZero_278 {L : Type} [Field L] {φ : PowerSeries L}
    (h : ∀ n, X ^ (n + 1) ∣ φ) : φ = 0 := by
  ext n
  simpa using X_pow_dvd_iff.mp (h n) n (Nat.lt_succ_self n)
open PowerSeries in
/-- 用归纳法证明PolyPowerSeriesCond。 -/
theorem hyPowerSeries : PolyPowerSeriesCond := by
  intro L _ G y hy hy'
  set a : PowerSeries L := C y
  set Q := Polynomial.taylor a G
  set u := G.derivative.eval a
  have hQa : constantCoeff (Q.coeff 0) = 0 := by
    rw [Polynomial.taylor_coeff_zero, ← Polynomial.eval_map_apply, constantCoeff_C]; exact hy
  have hu : constantCoeff u ≠ 0 := by
    rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, constantCoeff_C]; exact hy'
  set v := u⁻¹
  have hvAux : v * u = 1 := PowerSeries.inv_mul_cancel u hu
  set K := Q - Polynomial.C (Q.coeff 0) - Polynomial.C (Q.coeff 1) * Polynomial.X
  have hK : Polynomial.X ^ 2 ∣ K := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    interval_cases d <;> simp [K, Polynomial.coeff_C, Polynomial.coeff_X]
  obtain ⟨P, hP⟩ := hK
  have hQ : ∀ z, Q.eval z = Q.coeff 0 + u * z + z ^ 2 * P.eval z := by
    intro z
    have e : Q = K + Polynomial.C (Q.coeff 0) + Polynomial.C (Q.coeff 1) * Polynomial.X := by
      simp only [K]; ring
    rw [e, hP]
    simp [Q, u, Polynomial.taylor_coeff_one]
    ring
  set S : PowerSeries L → PowerSeries L := fun z => -(v * (Q.coeff 0 + z ^ 2 * P.eval z))
  have hClosedBallMembership : X ∣ Q.coeff 0 := X_dvd_iff.mpr hQa
  have hPowerSeries : ∀ z, X ∣ z → X ∣ S z := fun z hz =>
    dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_add hClosedBallMembership
        (dvd_mul_of_dvd_left (dvd_pow hz two_ne_zero) _)) _)
  have hSd : ∀ z₁ z₂ n, X ∣ z₁ → X ∣ z₂ → X ^ n ∣ z₁ - z₂ → X ^ (n + 1) ∣ S z₁ - S z₂ := by
    intro z₁ z₂ n h₁ h₂ h
    have e : S z₁ - S z₂ = -(v * (z₁ ^ 2 * P.eval z₁ - z₂ ^ 2 * P.eval z₂)) := by
      simp only [S]; ring
    rw [e]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (powDvdEval_2 P h₁ h₂ h) _)
  set z : ℕ → PowerSeries L := fun n => S^[n] 0
  have hzs : ∀ n, z (n + 1) = S (z n) := fun n => Function.iterate_succ_apply' S n 0
  have hz : ∀ n, X ∣ z n := by
    intro n
    induction n with
    | zero => exact dvd_zero _
    | succ n ih => rw [hzs]; exact hPowerSeries _ ih
  have hstepA : ∀ n, X ^ n ∣ z (n + 1) - z n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hSd _ _ _ (hz (n + 1)) (hz n) ih
      rwa [← hzs (n + 1), ← hzs n] at h
  have auxAux : ∀ n m, n ≤ m → X ^ n ∣ z m - z n := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hnm ih =>
      have e : z (m + 1) - z n = (z (m + 1) - z m) + (z m - z n) := by ring
      rw [e]
      exact dvd_add ((pow_dvd_pow X hnm).trans (hstepA m)) ih
  set ζ : PowerSeries L := mk fun j => coeff j (z (j + 1))
  have hlim : ∀ n, X ^ n ∣ ζ - z n := by
    intro n
    rw [X_pow_dvd_iff]
    intro m hm
    have h := X_pow_dvd_iff.mp (auxAux (m + 1) n hm) m (Nat.lt_succ_self m)
    rw [map_sub, sub_eq_zero] at h
    rw [map_sub, coeff_mk, h, sub_self]
  have hζ : X ∣ ζ := by
    have e : ζ = (ζ - z 1) + z 1 := by ring
    rw [e]
    exact dvd_add (by simpa using hlim 1) (hz 1)
  have hfix : S ζ = ζ := by
    rw [← sub_eq_zero]
    refine valueEqZero_278 fun n => ?_
    have e : S ζ - ζ = (S ζ - S (z n)) - (ζ - z (n + 1)) := by rw [hzs]; ring
    rw [e]
    exact dvd_sub (hSd _ _ _ hζ (hz n) (hlim n)) (hlim (n + 1))
  refine ⟨ζ + a, ?_, ?_⟩
  · rw [← Polynomial.taylor_eval, hQ]
    have h : -(v * (Q.coeff 0 + ζ ^ 2 * P.eval ζ)) = ζ := hfix
    linear_combination (-u) * h - (Q.coeff 0 + ζ ^ 2 * P.eval ζ) * hvAux
  · rw [map_add, X_dvd_iff.mp hζ, constantCoeff_C, zero_add]
end Arithmetic.One
end
end
end

/- P.M34801 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
namespace Arithmetic.AllDegreesForm
open NumberField
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 改写后证明classNumber。 -/
private theorem classNumberIsPrincipal {I : Ideal (𝓞 𝔽)} (hI : I ≠ ⊥) :
    (I ^ classNumber 𝔽).IsPrincipal := by
  have hI' : I ∈ nonZeroDivisors (Ideal (𝓞 𝔽)) := mem_nonZeroDivisors_of_ne_zero hI
  have hpowA : (⟨I ^ classNumber 𝔽, pow_mem hI' _⟩ : nonZeroDivisors (Ideal (𝓞 𝔽))) =
      ⟨I, hI'⟩ ^ classNumber 𝔽 := rfl
  rw [← ClassGroup.mk0_eq_one_iff (pow_mem hI' _), hpowA, map_pow]
  exact pow_card_eq_one
/-- 改写后证明所需的h存在。 -/
theorem powEq_101 (ℓ : ℕ) (hℓ : ℓ.Prime) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    ∃ (h M : ℕ) (α β : 𝓞 𝔽) (m : ℤ), 0 < h ∧ a ^ h = α * β ∧ α ∣ (ℓ : 𝓞 𝔽) ^ M ∧ m ≠ 0 ∧
      ¬ (ℓ : ℤ) ∣ m ∧ β ∣ (m : 𝓞 𝔽) := by
  have hn : Ideal.absNorm (Ideal.span {a}) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  obtain ⟨k, m, hm, injRingHom⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn ℓ hℓ.one_lt.ne'
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hn (by rw [injRingHom, mul_zero])
  have hcop : IsCoprime ((ℓ ^ k : ℕ) : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (((hℓ.coprime_iff_not_dvd).mpr hm).pow_left k)
  obtain ⟨u, v, huv⟩ := hcop
  have huv' : (u : 𝓞 𝔽) * (ℓ : 𝓞 𝔽) ^ k + (v : 𝓞 𝔽) * (m : 𝓞 𝔽) = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 𝔽) huv
    push_cast at this
    exact this
  have hmem : ((ℓ : 𝓞 𝔽) ^ k * (m : 𝓞 𝔽)) ∈ Ideal.span {a} := by
    have := Ideal.absNorm_mem (Ideal.span {a})
    rw [injRingHom] at this
    push_cast at this
    exact this
  set A : Ideal (𝓞 𝔽) := Ideal.span {a} ⊔ Ideal.span {(ℓ : 𝓞 𝔽) ^ k} with hA
  set B : Ideal (𝓞 𝔽) := Ideal.span {a} ⊔ Ideal.span {(m : 𝓞 𝔽)} with hB
  have hAB : A * B = Ideal.span {a} := by
    apply le_antisymm
    · rw [hA, hB, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right ?_)
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
      exact hmem
    · rw [Ideal.span_singleton_le_iff_mem]
      have h1 : (ℓ : 𝓞 𝔽) ^ k * a ∈ A * B :=
        Ideal.mul_mem_mul (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
          (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      have h2 : a * (m : 𝓞 𝔽) ∈ A * B :=
        Ideal.mul_mem_mul (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
          (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      have h3 : a = (u : 𝓞 𝔽) * ((ℓ : 𝓞 𝔽) ^ k * a) + (v : 𝓞 𝔽) * (a * (m : 𝓞 𝔽)) := by
        linear_combination (-a) * huv'
      rw [h3]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
  have hADistinct_2 : A ≠ ⊥ := by
    intro h0
    have : a ∈ A := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    rw [h0, Ideal.mem_bot] at this
    exact ha this
  have hBDistinct : B ≠ ⊥ := by
    intro h0
    have : a ∈ B := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    rw [h0, Ideal.mem_bot] at this
    exact ha this
  set h := classNumber 𝔽
  have := classNumberIsPrincipal hADistinct_2
  have := classNumberIsPrincipal hBDistinct
  set α := Submodule.IsPrincipal.generator (A ^ h)
  set β' := Submodule.IsPrincipal.generator (B ^ h)
  have hα : Ideal.span {α} = A ^ h := Submodule.IsPrincipal.span_singleton_generator _
  have hβ' : Ideal.span {β'} = B ^ h := Submodule.IsPrincipal.span_singleton_generator _
  have hspanA : Ideal.span {α * β'} = Ideal.span {a ^ h} := by
    rw [← Ideal.span_singleton_mul_span_singleton, hα, hβ', ← mul_pow, hAB,
      Ideal.span_singleton_pow]
  obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp hspanA
  refine ⟨h, k * h, α, β' * w, ((m ^ h : ℕ) : ℤ), classNumber_pos 𝔽, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hw, mul_assoc]
  · rw [← Ideal.mem_span_singleton, hα, pow_mul]
    exact Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) h
  · exact_mod_cast pow_ne_zero h hm0
  · rw [Int.natCast_dvd_natCast]
    exact fun hd => hm (hℓ.dvd_of_dvd_pow hd)
  · rw [Units.mul_right_dvd, ← Ideal.mem_span_singleton, hβ']
    push_cast
    exact Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) h
end Arithmetic.AllDegreesForm
end

/- P.M22051 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
section
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F}
namespace BasisFinrankSubMixedEmbeddingData
/-- 改写后证明B.pl的上界。 -/
theorem primesMatrix (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι]
    [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (X Y : (B.pl ℓ).T.toSMS.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y := by
  set P := h.pow ℓ
  have hd : ((Fintype.card (Fin (finrank ℚ F)) : ℕ) : ℝ≥0∞) ≠ 0 := by
    simpa using (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have key := P.rel (B.op ℓ t X) (B.op ℓ t Y)
  rw [h.e_op, h.e_op] at key
  have base := P.rel X Y
  have hle := (A.pl ℓ).T.relBd5 (funcGtCardEq ω t) (P.e ι X) (P.e ι Y)
  rw [← key, ← base] at hle
  exact (ENNReal.mul_le_mul_iff_right hd (ENNReal.natCast_ne_top _)).1 hle
/-- 改写后证明B.op恒等式。 -/
theorem primesMatrix_2 (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (s : ℝ) {X : (B.pl ℓ).T.toSMS.Sub ι} (hX : X ∈ (B.pl ℓ).T.C ι) :
    B.op ℓ t ((B.pl ℓ).T.scale s X) = (B.pl ℓ).T.scale s (B.op ℓ t X) := by
  set P := h.pow ℓ
  apply (P.e κ).injective
  rw [h.e_op, P.scale, P.scale, h.e_op, ← EvalNeZero.mapEqUnits (t := funcGtCardEq ω t) (hX := (P.mem X).1 hX)]
end BasisFinrankSubMixedEmbeddingData
end Arithmetic.AllDegreesForm
end
end
section
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F}
namespace NumberFieldPrimesPlaceDegData
/-- 改写后证明B.op的上界。 -/
private theorem opSupSupEqRightLe (B : NumberFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) {S S' : (B.pl ℓ).T.toSMS.Sub ι} (h : S ≤ S') : B.op ℓ t S ≤
        B.op ℓ t S' := by
  have := B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left
/-- 改写后证明B.op恒等式。 -/
private theorem matrixEqBot_4 (B : NumberFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : (B.pl ℓ).T.toSMS.Sub ι) : B.op ℓ (0 : Matrix κ ι (𝓞 F)) S = ⊥ := by
  have h := B.matrixAux_101 ℓ (0 : Matrix κ ι ℤ) S
  rw [SMS.Sub.matEqBot] at h
  simpa [matZ] using h
/-- 用归纳法证明和式的上界。 -/
private theorem sumLeSup (B : NumberFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ α : Type} [Fintype ι]
    [Fintype κ]
    (s : Finset α) (f : α → Matrix κ ι (𝓞 F)) (S : (B.pl ℓ).T.toSMS.Sub ι) :
    B.op ℓ (∑ x ∈ s, f x) S ≤ s.sup fun x => B.op ℓ (f x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrixEqBot_4]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (B.op_add ℓ _ _ S).trans (sup_le_sup_left ih _)
omit [NumberField F] in
/-- 分情形证明Matrix.single恒等式。 -/
private theorem matrixEqTranspose {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (k : κ) (i : ι) (a : 𝓞 F) :
    Matrix.single k i a = matZ (𝓞 F) (mat76 ℤ fun _ : Unit => k).transpose *
      ((Matrix.of fun _ _ : Unit => a) * matZ (𝓞 F) (mat76 ℤ fun _ : Unit => i)) := by
  ext k' i'
  by_cases hk : k' = k <;> by_cases hi : i' = i <;>
    simp [Matrix.mul_apply, mat76, matZ, hk, hi, @eq_comm _ k k', @eq_comm _ i i']
/-- 改写后证明B.op的上界。 -/
theorem matrixMatrixEqSumSingleLe (B : NumberFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F))
    (n : B.X ℓ) (hn : B.MatrixCond_4 ℓ n) : B.op ℓ t (n.pt.1.pow ι) ≤ n.pt.1.pow κ := by
  classical
  rw [Matrix.matrix_eq_sum_single t]
  refine (sumLeSup B ℓ _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (sumLeSup B ℓ _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [matrixEqTranspose, B.op_mul, B.op_mul, B.matrixAux_101, B.matrixAux_101]
  have mulLeAdd : (n.pt.1.pow ι).map (mat76 ℤ fun _ : Unit => i) ≤ n.pt.1 := by
    simpa [SMS.Sub.nId] using SMS.Sub.arMemLe (mat76 ℤ fun _ : Unit => i) n.pt.1
  have hscAux := (opSupSupEqRightLe B ℓ _ mulLeAdd).trans (hn (t k i))
  refine (SMS.Sub.monoE _ hscAux).trans ?_
  simpa [SMS.Sub.nId] using SMS.Sub.arMemLe (mat76 ℤ fun _ : Unit => k).transpose
      (n.pt.1.pow Unit)
end NumberFieldPrimesPlaceDegData
end Arithmetic.AllDegreesForm
end
end
section
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F}
namespace BasisFinrankSubMixedEmbeddingData
/-- 用外延性验证B.MatrixCond_4。 -/
theorem primesMatrixCond (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) (y : B.M.F) (hy : B.IsFinGenerated y) :
    B.MatrixCond_4 ℓ ((B.pl ℓ).isUnitIffEval y) := by
  intro a
  set v := B.pl ℓ
  set t : Matrix Unit Unit (𝓞 F) := Matrix.of fun _ _ => a
  set P := h.pow ℓ
  have hRangeStepEq := v.isLUB_realizeFilt y.negShift (L2F.rangeAbs hy.1 _)
  change B.op ℓ t (v.realizeFiltration y.negShift).pt.1 ≤ (v.realizeFiltration y.negShift).pt.1
  set N := (v.realizeFiltration y.negShift).pt.1
  have hS : ∀ S, B.op ℓ t (v.realize S) ≤ v.realize S := fun S => by
    rw [← B.realize_eq_pl ℓ S]
    refine (B.matrixSub_2 ℓ t S).trans (B.realize ℓ |>.monotone ?_)
    have ht : mvPolyFractionRing t = (algebraMap (𝓞 F) F a) • (1 : Matrix Unit Unit F) := by
      ext i j; simp [t, mvPolyFractionRing]
    rw [ht]
    exact (SMS.Sub.matLeS _ _ S).trans_eq (SMS.Sub.matEqS S)
  have hC : ∀ S, B.op ℓ t (v.realize S) ∈ v.T.C Unit := fun S => by
    rw [P.mem, h.e_op]
    exact (A.pl ℓ).T.map_mem_C _ _ ((P.mem _).1 (v.pure S).1)
  have hX : ∀ β : ℝ, B.op ℓ t (v.T.scale (-β) (v.realize (y.negShift.step β))) ≤ N := fun β => by
    rw [h.primesMatrix_2 ℓ t (-β) (v.pure _).1]
    exact ((v.T.monotoneA (-β) (hC _) (v.pure _).1).2 (hS _)).trans (hRangeStepEq.1 ⟨β, rfl⟩)
  rw [← (P.e Unit).le_iff_le, h.e_op]
  have h1 := ((P.e Unit).isLUB_image' (s := Set.range _)).2 hRangeStepEq
  have h2 := (SMS.Sub.galConnectionSub2 (funcGtCardEq ω t)).isLUB_l_image h1
  refine h2.2 ?_
  rintro _ ⟨_, ⟨_, ⟨β, rfl⟩, rfl⟩, rfl⟩
  rw [← h.e_op, (P.e Unit).le_iff_le]
  exact hX β
end BasisFinrankSubMixedEmbeddingData
end Arithmetic.AllDegreesForm
end
end
end

/- P.M00756 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F}
namespace BasisFinrankSubMixedEmbeddingData
/-- 改写后证明B.op恒等式。 -/
private theorem matrixEqX (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : (B.pl ℓ).T.toSMS.Sub ι) :
    B.op ℓ (1 : Matrix ι ι (𝓞 F)) X = X := by
  have h := B.matrixAux_101 ℓ (1 : Matrix ι ι ℤ) X
  rw [SMS.Sub.matEqS] at h
  simpa [matZ] using h
/-- 改写后证明B.op恒等式。 -/
private theorem xEq_19 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)}
    (httAux : t' * t = 1) (X : (B.pl ℓ).T.toSMS.Sub ι) : B.op ℓ t' (B.op ℓ t X) = X := by
  rw [← B.op_mul, httAux, matrixEqX]
/-- 改写后证明B.op的上界。 -/
private theorem opSupSupEqRightLe (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F))
    {X Y : (B.pl ℓ).T.toSMS.Sub ι} (h : X ≤ Y) : B.op ℓ t X ≤ B.op ℓ t Y := by
  have := B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left
/-- 逐点定义subAux_157。 -/
private def subAux_157 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (httAux : t' * t = 1) : (B.pl ℓ).T.toSMS.Sub ι ≃o (B.pl ℓ).T.toSMS.Sub ι where
  toFun := B.op ℓ t
  invFun := B.op ℓ t'
  left_inv := xEq_19 ℓ httAux
  right_inv := xEq_19 ℓ (mul_eq_one_comm.1 httAux)
  map_rel_iff' := by
    intro X Y
    refine ⟨fun h => ?_, opSupSupEqRightLe ℓ t⟩
    simpa only [Equiv.coe_fn_mk, xEq_19 ℓ httAux] using opSupSupEqRightLe ℓ t' h
/-- 逐步推得B.realize恒等式。 -/
private theorem map_realize_le (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)}
    (httAux : t' * t = 1) (S : B.M.Sub ι) : B.realize ℓ (S.map (mvPolyFractionRing t)) = B.op ℓ t (B.realize ℓ S) := by
  refine le_antisymm ?_ (B.matrixSub_2 ℓ t S)
  have hS : (S.map (mvPolyFractionRing t)).map (mvPolyFractionRing t') = S := by
    rw [SMS.Sub.hIdL, mvPolyFractionRing, mvPolyFractionRing, ← Matrix.map_mul, httAux,
        Matrix.map_one _ (map_zero _) (map_one _),
      SMS.Sub.matEqS]
  calc B.realize ℓ (S.map (mvPolyFractionRing t))
      = B.op ℓ t (B.op ℓ t' (B.realize ℓ (S.map (mvPolyFractionRing t)))) :=
        (xEq_19 ℓ (mul_eq_one_comm.1 httAux) _).symm
    _ ≤ B.op ℓ t (B.realize ℓ ((S.map (mvPolyFractionRing t)).map (mvPolyFractionRing t'))) := opSupSupEqRightLe ℓ t (B.matrixSub_2 ℓ t' _)
    _ = B.op ℓ t (B.realize ℓ S) := by rw [hS]
/-- 由le_antisymm推出B.pl恒等式。 -/
private theorem primesMatrix_6 (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)} (httAux : t' * t = 1) (X Y : (B.pl ℓ).T.toSMS.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) = (B.pl ℓ).T.rel X Y := by
  refine le_antisymm (h.primesMatrix ℓ t X Y) ?_
  have := h.primesMatrix ℓ t' (B.op ℓ t X) (B.op ℓ t Y)
  rwa [xEq_19 ℓ httAux, xEq_19 ℓ httAux] at this
/-- 逐步推得B.op恒等式。 -/
private theorem powMemSubm_6 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)}
    (httAux : t' * t = 1) (n : B.X ℓ) (hn : B.MatrixCond_4 ℓ n) : B.op ℓ t (n.pt.1.pow ι) =
        n.pt.1.pow ι := by
  refine le_antisymm (B.matrixMatrixEqSumSingleLe ℓ t n hn) ?_
  calc n.pt.1.pow ι = B.op ℓ t (B.op ℓ t' (n.pt.1.pow ι)) :=
        (xEq_19 ℓ (mul_eq_one_comm.1 httAux) _).symm
    _ ≤ B.op ℓ t (n.pt.1.pow ι) := opSupSupEqRightLe ℓ t (B.matrixMatrixEqSumSingleLe ℓ t' n hn)
/-- 逐点验证B.grpPrimes恒等式。 -/
theorem primesMatrix_3 (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ) (httAux : t' * t = 1) (hn : B.MatrixCond_4 ℓ n) :
    B.grpPrimes ℓ (S.map (mvPolyFractionRing t) : B.M.Sub ι) n = B.grpPrimes ℓ S n := by
  have hX := (B.isPurerank ℓ S).1.1
  unfold NumberFieldPrimesPlaceDegData.grpPrimes CSys.limTop2
  rw [map_realize_le ℓ httAux]
  congr 1
  funext φ
  unfold CSys.comapNe
  rw [← h.primesMatrix_2 ℓ t (-φ) hX]
  conv_lhs => rw [← powMemSubm_6 ℓ httAux n hn]
  have hinf := (subAux_157 ℓ httAux).map_inf (n.pt.1.pow ι) ((B.pl ℓ).T.scale (-φ) (B.realize ℓ S))
  change B.op ℓ t _ = B.op ℓ t _ ⊓ B.op ℓ t _ at hinf
  rw [← hinf, primesMatrix_6 h ℓ httAux, primesMatrix_6 h ℓ httAux]
end BasisFinrankSubMixedEmbeddingData
end Arithmetic.AllDegreesForm
end
end

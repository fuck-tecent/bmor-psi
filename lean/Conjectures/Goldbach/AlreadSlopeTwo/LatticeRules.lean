import Conjectures.Goldbach.AlreadSlopeTwo.NullSpaceCertificates
import Conjectures.Goldbach.AlreadSlopeTwo.ScaleBounds3

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 在格表达式中组合消失条件，控制良素数处的秩与误差。 通过积分基和加权齐次化，把二元型的估计推广到任意次数的数域。 对加权齐次多项式指定有限位整除条件和无穷位大小条件，定义统一消失所需的高度阈值。 -/

section -- P.M98778
namespace Arithmetic
open modularCard
/-- 用矩阵定义 lamEqBlockSize。 -/
def lamEqBlockSize (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (d t : ℕ) : ℕ := powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t))
/-- 用和定义 matrixBlockSize。 -/ def matrixBlockSize (B blockSize : ℕ → ℕ) (cF : ℕ → ℕ → ℕ) (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (d t : ℕ) : ℕ :=
  matrixAux_63 cF d t (B (blockSize (lamEqBlockSize s memSupportIffCoeffSum kf d t))) ((B (blockSize (lamEqBlockSize s memSupportIffCoeffSum kf d t)) + 1) * blockSize (lamEqBlockSize s memSupportIffCoeffSum kf d t))
/-- 用和定义 constantSizeCAux_7。 -/ def constantSizeCAux_7 (B constantSizeC : ℕ → ℕ) (k : ℕ) : ℕ := (B (constantSizeC k) + B (constantSizeC k) + 1) * constantSizeC k
/-- 以 3 ^ A 1 n 定义此量。 -/ def arithmeticAux_246 (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ A 1 n
/-- 要求满足 T.ValConj (B T.k) (B T.k)。 -/ def NumFieldRulesCondCond (B : ℕ → ℕ) : Prop := ∀ T : FinRules, T.ArBd → T.ValConj (B T.k) (B T.k)
/-- 规定有限类型的基数所需满足的全称条件。 -/ def CardCond_5 (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → IntegerPrimeVanishingCriterion ι κ φ n s k (B k) (B k)
/-- 借助整数运算证明关于CardCond_5的断言。 -/
theorem cardCondConstantSizeC {B constantSizeC : ℕ → ℕ} (mBImpl : Monotone B) (hM : NumFieldRulesCondCond B) (hC : CardConstantSizeCCond constantSizeC) :
    CardCond_5 (constantSizeCAux_7 B constantSizeC) := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 h6Aux
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 h6Aux
  exact (h _ _ fun T hT' => (hM T (hT T hT').1).mono (mBImpl (hT T hT').2) (mBImpl (hT T hT').2)).mono le_rfl
    (Nat.mul_le_mul_right _ (by omega))
/-- 逐步推得关于商的断言。 -/
theorem abcStatementRelativeInequalityAt_3 {B blockSize memSupportIffCoeffSum kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} {s : ℕ} (hB : CardCond_5 B) (hO : BlockSizeCardCond blockSize)
    (hF : NumFieldLmulCharpolyCond cF) (hA : CardPrimeCond) (hc : MvPMonic s memSupportIffCoeffSum kf) (d t : ℕ) :
    AbcStatement.RelativeAt d (1 / (t + 1)) (matrixBlockSize B blockSize cF s memSupportIffCoeffSum kf d t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact mvPEqZero2 _ _
  refine liE cF hF hA s _ _ d t _ _ hd (hc (lamE s d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := cardLeAdd_4 s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t)) hd (unfoldLe d t)
  rw [lamEqBlockSize]
  generalize powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t)) = k at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have hkkImpl : k ≤ blockSize k := le_trans (by nlinarith) hs
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
      (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h4.trans hkkImpl) (h3.trans hkkImpl))
/-- 证明关于Computable的断言。 -/
theorem computableConstantSizeC {B constantSizeC : ℕ → ℕ} (cBImpl : Computable B) (mvPolyBound : Computable constantSizeC) : Computable (constantSizeCAux_7 B constantSizeC) :=
  coeffMemW (coeffEq (coeffEq (cBImpl.comp mvPolyBound) (cBImpl.comp mvPolyBound)) (computableGtC 1)) mvPolyBound
/-- 证明关于Computable₂的断言。 -/
theorem computableBlockSize_2 {B blockSize memSupportIffCoeffSum kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (s : ℕ) (cBImpl : Computable B) (isAdicCompleteSpan : Computable blockSize)
    (cc : Computable₂ cF) (cm : Computable memSupportIffCoeffSum) (mat23 : Computable kf) : Computable₂ (matrixBlockSize B blockSize cF s memSupportIffCoeffSum kf) := by
  have cl := computableGtLamEq s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => lamEqBlockSize s memSupportIffCoeffSum kf a.1 a.2 :=
    computableGt_35 s Computable.fst (computableGt_47 Computable.fst Computable.snd) cl (cm.comp cl) (mat23.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => blockSize (lamEqBlockSize s memSupportIffCoeffSum kf a.1 a.2) := isAdicCompleteSpan.comp hk
  have h2 : Computable fun a : ℕ × ℕ => B (blockSize (lamEqBlockSize s memSupportIffCoeffSum kf a.1 a.2)) := cBImpl.comp h1
  exact computableGtMatrix_2 cc Computable.fst Computable.snd h2 (coeffMemW (coeffEq h2 (computableGtC 1)) h1)
/-- 证明 Computable (arithmeticAux_246 A)。 -/ theorem computableAux_25 {A : ℕ → ℕ → ℕ} (isAdicIdeal2 : Computable₂ A) : Computable (arithmeticAux_246 A) :=
  computableGtPow (computableGtC 3) (isAdicIdeal2.comp (computableGtC 1) Computable.id)
end Arithmetic
end

section -- P.M44363
namespace Arithmetic.E
open modularCard
/-- 以 2 ^ 2 ^ (100000 * m + 100000) 定义此量。 -/ def auxiliaryConstant (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)
/-- 以 P (2 * k * D (20 * k ^ 4)) 定义此量。 -/ def constantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))
/-- 用和定义 constantC。 -/ def constantC (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (ConstTuple.constantSizeC k) + 1) * ConstTuple.constantSizeC k
/-- 用乘方定义 constantH。 -/ def constantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2
/-- 用constantH定义 derivativeConstant。 -/ def derivativeConstant (D P : ℕ → ℕ) : ℕ → ℕ := constantH (constantC (constantM D P))
end Arithmetic.E
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits MvPolynomial modularCard
open APF.PPM (sm6 UFRep)
/-- 要求存在 q 使 q.Prime。 -/ def PrimeZMODCondCond (T : FinRules) (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ M : ℤ, M ≠ 0 → intHt M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmRules T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      ∀ y', (∀ v, ZMODH q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → T.RulesSumCond_2 p N y' fun v l => intHt (y v l) / J
/-- 要求满足 PrimeZMODCondCond T (F T.k) (F T.k)。 -/ def ArithCond_649 (F : ℕ → ℕ) : Prop := ∀ T : FinRules, T.ArBd → (∀ l, T.τ l ≤ 1) → PrimeZMODCondCond T (F T.k) (F T.k)
/-- 要求存在 s 使 s.A ≤ F k。 -/ def DepCardCond_2 (F : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : UFRep, s.A ≤ F k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : BotCases W n) (σ : ℝ)
      (E : G.mat2 dep → ResGeo.MSS → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ), PPM.ValMvP ζ (σ ^ 2) → ResGeo.LocU (fun ω α => E α ω) → F k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ F k * G.relDep s ζ E σ ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) → x'.ForAllA (IhCases.SrLam k) → PPM.WittGeo.saMvP2 x + PPM.WittGeo.saMvP2 x' ≤ k →
        |RLat.rel (G.sub4 s ζ E σ y x) (G.sub4 s ζ E σ y x') - G.relDep s ζ E σ * comapA p dep (s.N * σ) y x x'| ≤
          1 / k * G.relDep s ζ E σ
/-- 要求 ℕ, Computable F 等条件。 -/ def ComputableMonotoneCond_3 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ DepCardCond_2 F
/-- 规定和所需满足的全称条件。 -/ def RulesSumCond (T : FinRules) (len : sm6 (IhCases T.ι T.V) → sm6 (IhCases T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e
/-- 要求存在 q 使 q.Prime。 -/ def PrimeNeZeroCond_75 (T : FinRules) (s : UFRep) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → intHt M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmRules T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : ResGeo.ResGG p) (ζ : BotCases W T.n) (σ : ℝ)
      (E : G.mat2 T.dep → ResGeo.MSS → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ PPM.ValMvP ζ (σ ^ 2) ∧ ResGeo.LocU (fun ω α => E α ω) ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
      ∀ y', (∀ v, ZMODH q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
        RulesSumCond T (fun x x' => RLat.rel (G.sub4 s ζ E σ y' x) (G.sub4 s ζ E σ y' x')) (fun v l => intHt (y v l) / J) (1 / m)
/-- 要求满足 PrimeNeZeroCond_75 T s m (F m) J。 -/ def ConstantMCond (F : ℕ → ℕ) : Prop := ∀ (T : FinRules) (s : UFRep) (m : ℕ), T.ArBd →
  (∀ l, T.τ l ≤ 1) → T.k ≤ m → s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N → ∀ J : ℝ, F m ≤ J → PrimeNeZeroCond_75 T s m (F m) J
/-- 要求满足 ArithCond_649 (constantM D P)。 -/ def ConstantMCondConstantMCond : Prop := ∀ D P : ℕ → ℕ, DepCardCond_2 D → ConstantMCond P → ArithCond_649 (constantM D P)
/-- 要求满足 PairwiseIsCoprime ι κ φ n s k (F k) (F k)。 -/ def CardComputableCond (F : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → PairwiseIsCoprime ι κ φ n s k (F k) (F k)
/-- 要求 ℕ, Computable F 等条件。 -/ def ComputableConstantCCond : Prop := ∃ F : ℕ → ℕ, Computable F ∧ CardCond_5 F
/-- 要求满足 CardComputableCond (constantC F)。 -/ def ConstantCConstantHCond : Prop := ∀ F : ℕ → ℕ, ArithCond_649 F → CardComputableCond (constantC F)
/-- 要求满足 CardCond_5 (constantH F)。 -/ def ConstStmt : Prop := ∀ F : ℕ → ℕ, CardComputableCond F → CardCond_5 (constantH F)
/-- 规定乘方所需满足的全称条件。 -/
def NaturalInequalityAtOfLogRadicalBound : Prop := ∀ n A : ℕ, AbcStatement.RelativeAt 1 (1 / (n + 1)) A → AbcStatement.NaturalInequalityAt (1 / (n + 1)) (3 ^ A : ℕ)
/-- 证明 CardCond_5 (derivativeConstant D P)。 -/
theorem derivativeConstantAux {D P : ℕ → ℕ} (hD : DepCardCond_2 D) (hP : ConstantMCond P) (h₁ : ConstantMCondConstantMCond) (h₂ : ConstantCConstantHCond) (h₃ : ConstStmt) :
    CardCond_5 (derivativeConstant D P) := h₃ _ (h₂ _ (h₁ D P hD hP))
/-- 要求满足 AbcStatement.ComputableRelativeAbc。 -/
def BlockSizeComputableCond : Prop := ∀ (blockSize : ℕ → ℕ) (cF : ℕ → ℕ → ℕ), Computable blockSize → Computable₂ cF → BlockSizeCardCond blockSize → NumFieldLmulCharpolyCond cF →
  CardPrimeCond → MaxCandidateOrderCond → ComputableCond_25 → ComputableConstantCCond → AbcStatement.ComputableRelativeAbc
/-- 要求满足 AbcStatement.ComputableNaturalAbc。 -/ def AbcStatementComputableRelativeAbc : Prop := AbcStatement.ComputableRelativeAbc → AbcStatement.ComputableNaturalAbc
/-- 要求 Computable auxiliaryConstant 等条件。 -/
def ComputableAuxConstantCond : Prop := Computable auxiliaryConstant ∧ ∀ D P : ℕ → ℕ, Computable D → Computable P → Computable (derivativeConstant D P)
/-- 证明关于abcStatementComputableRelativeAbc的断言。 -/
theorem abcStatementComputableRelativeAbc (h : AbcStatement.ComputableRelativeAbc) : AbcStatement.ComputableRelativeAbcFixedExponent := let ⟨A, hA, h⟩ := h
  ⟨_, fun d => A d 0, hA.comp Computable.id (Computable.const 0), fun d => h d 0⟩
end Arithmetic.E
end
end

section -- P.M47063
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM.WCP MvPolynomial NumberField modularCard
open APF.PPM (sm6 relativeFinrank)
/-- 以 WittVector p (ResGeo.PFC p) 定义此量。 -/ abbrev WittVectorSubfieldCarrier (p : ℕ) [Fact p.Prime] : Type := WittVector p (ResGeo.PFC p)
/-- 用维数定义 logNorm。 -/ def logNorm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ := intHt (Algebra.norm ℤ x) / Module.finrank ℚ F
/-- 要求 ρ.totalDegree ≤ k 等条件。 -/ def TotalDegreeCoeffCond {F : Type} [Field F] [NumberField F] {ι : Type} (k Q : ℕ) (J : ℝ) (ρ : MvPolynomial ι (𝓞 F)) : Prop :=
  ρ.totalDegree ≤ k ∧ ∀ a, Q * varLocalHeight (ρ.coeff a) ≤ J
/-- 给出 submodSubfield_6 的逐点定义。 -/
def submodSubfield_6 (p : ℕ) [Fact p.Prime] {ι κ : Type} (n k : ℕ) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) : ℕ → Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n) := null (φ := Unit) p (ResGeo.PFC p) n k
    (fun i => eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ i)) τ γ
    fun j _ => grpOver p _ _ (X (u j)) ^ g j
/-- 要求 ev (ResGeo.PFC p) (fun _ : ι => n) z G = 0。 -/
def SubmodSubfieldSubfieldCond (p : ℕ) [Fact p.Prime] {ι κ : Type} (n s k : ℕ) (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop := ∀ G ∈ submodSubfield_6 p n k ρ u g τ γ s, ev (ResGeo.PFC p) (fun _ : ι => n) z G = 0
section Calculus
variable (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k Q : ℕ) (J : ℝ)
/-- 要求存在满足多元多项式条件的 p。 -/ def MvPolyEvalCond_30 (ok : 𝓞 F → Prop) : Prop :=
  ∀ (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F),
    (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) → (∀ i, TotalDegreeCoeffCond k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ ok (z (u j)) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) → M ≠ 0 → logNorm M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittVectorSubfieldCarrier p), IsUnit (σ M) ∧ k < p ∧
      SubmodSubfieldSubfieldCond p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ
/-- 记录与MvPolyEvalCond_30有关的约束。 -/ def ArithAllDegreesFormCond_6 : Prop := MvPolyEvalCond_30 F ι κ n s k Q J fun u => u ≠ 0
/-- 要求 +* ℂ, house (u : F) ≤ 3 * ‖φ u‖。 -/ def HouseCond : Prop := MvPolyEvalCond_30 F ι κ n s k Q J fun u => ∀ φ : F →+* ℂ, house (u : F) ≤ 3 * ‖φ u‖
/-- 要求存在 q 使 q.Prime。 -/ def NormFinrankPrimeCond_2 : Prop :=
  ∀ (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ logNorm (w j) ≤ J / 4 ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (w j) / J)) →
    M ≠ 0 → logNorm M ≤ k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧ ∀ (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (varLocalHeight (y l) - e l * Real.log q) ≤ J) →
      (∀ i, TotalDegreeCoeffCond k Q J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) → (∀ j < s, y (pl j) = w j) →
      ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittVectorSubfieldCarrier p), p ≠ q ∧ IsUnit (σ M) ∧ k < p ∧
        ∀ z : ι → WittVectorSubfieldCarrier p, (∀ l, (q : WittVectorSubfieldCarrier p) ^ e l * z l = σ (y l)) →
          SubmodSubfieldSubfieldCond p n s k z (fun i => MvPolynomial.map σ (ρ i)) pl g τ γ
end Calculus
/-- 要求满足 P F ι κ n s k (B k) J。 -/ def NumFieldCardCond_28 (P : ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ], ℕ → ℕ → ℕ → ℕ → ℝ → Prop)
    (B : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (J : ℝ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k → sizeMvPoly (B k) F ≤ J → P F ι κ n s k (B k) J
/-- 记录与NumFieldCardCond_28有关的约束。 -/ def HouseCondCond (B : ℕ → ℕ) : Prop := NumFieldCardCond_28 (fun F _ _ ι κ _ _ => ArithAllDegreesFormCond_6 F ι κ) B
/-- 记录与NumFieldCardCond_28有关的约束。 -/ def HouseCondCond_2 (B : ℕ → ℕ) : Prop := NumFieldCardCond_28 (fun F _ _ ι κ _ _ => HouseCond F ι κ) B
/-- 记录与NumFieldCardCond_28有关的约束。 -/ def ArithAllDegreesFormCond_89 (B : ℕ → ℕ) : Prop := NumFieldCardCond_28 (fun F _ _ ι κ _ _ => NormFinrankPrimeCond_2 F ι κ) B
section Mirror
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → WittVectorSubfieldCarrier p)
/-- 用IhCases定义 submodSubfield_13。 -/ def submodSubfield_13 : IhCases ι V → Submodule (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N)
  | .t z T θ => natEqPoly p dep _ N (smDep4 dep _ (y z) (valLtOne2 T) (θ * N))
  | .c ω γ => natEqPoly p dep _ N (smDep6 p dep _ (fun l => (ω l : ℝ)) (γ * N))
/-- 用维数定义 evalSubmodSubfield。 -/ def evalSubmodSubfield (x x' : sm6 (IhCases ι V)) : ℝ :=
  relativeFinrank (x.eval (submodSubfield_13 p dep N y)) (x'.eval (submodSubfield_13 p dep N y)) / Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N)
end Mirror
section Machine
variable {F : Type} [Field F] [NumberField F] (T : FinRules)
/-- 将 zero、adm 等组织成一组数据。 -/ structure AdmLogSmallMachineData (Q : ℕ) (J : ℝ) (q : ℕ) (M : 𝓞 F) (y : T.V → T.ι → 𝓞 F) (e : T.V → T.ι → ℕ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧ Q * (varLocalHeight (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  mvPIffVal : ∀ r ∈ T.rules, ∀ f ∈ r.pl, y r.z f.ϖ ∣ M ∧ 2 * logNorm (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J
  flat : logFinrank_4 T.n F ≤ J ∧ (∀ l, logFinrank_4 T.n F ≤ T.τ l * J) ∧ (∀ v l, RedBaseCond T.n (y v l)) ∧ ∀ v ∈ T.small, ∀ l, ∃ c : ℤ, y v l = c
variable (F) in
/-- 要求存在 q 使 q.Prime。 -/ def NormFinrankPrimeCond_3 (Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → logNorm M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmLogSmallMachineData T Q J q M y e → ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittVectorSubfieldCarrier p) (N : ℝ),
      p ≠ q ∧ IsUnit (σ M) ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧ ∀ y' : T.V → T.ι → WittVectorSubfieldCarrier p,
        (∀ v l, (q : WittVectorSubfieldCarrier p) ^ e v l * y' v l = (WittVector.frobenius)^[T.n - T.dep l] (σ (y v l))) →
        E.RulesSumCond T (evalSubmodSubfield p T.dep N y') (fun v l => logNorm (y v l) / J) (1 / T.k)
end Machine
/-- 要求 r.pl.length ≤ 1。 -/ def RulesCond (T : FinRules) : Prop := ∀ r ∈ T.rules, r.pl.length ≤ 1
/-- 要求满足 NormFinrankPrimeCond_3 F T (B T.k) J。 -/ def NumFieldRulesCondCond (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : FinRules) (J : ℝ), T.ArBd → RulesCond T → (∀ l, T.τ l ≤ 1) → sizeMvPoly (B T.k) F ≤ J → NormFinrankPrimeCond_3 F T (B T.k) J
/-- 要求满足 ArithAllDegreesFormCond_89 (E.constantC B)。 -/
def ConstantCConstantHCond_2 : Prop := ∀ B : ℕ → ℕ, NumFieldRulesCondCond B → ArithAllDegreesFormCond_89 (E.constantC B)
/-- 要求满足 HouseCondCond_2 (E.constantH B)。 -/ def ConstantHArithCond : Prop := ∀ B : ℕ → ℕ, ArithAllDegreesFormCond_89 B → HouseCondCond_2 (E.constantH B)
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
/-- 以 100 * k ^ 2 * (B (8 * k ^ 2) + 1) 定义此量。 -/ def arithmeticAllDegreesForm_9 (B : ℕ → ℕ) (k : ℕ) : ℕ := 100 * k ^ 2 * (B (8 * k ^ 2) + 1)
/-- 要求满足 HouseCondCond (arithmeticAllDegreesForm_9 B)。 -/
def ArithAllDegreesFormCond_63 : Prop := ∀ B : ℕ → ℕ, HouseCondCond_2 B → HouseCondCond (arithmeticAllDegreesForm_9 B)
/-- 证明关于HouseCondCond的断言。 -/
theorem constantHConstantC_2 {B : ℕ → ℕ} (hM : NumFieldRulesCondCond B) (h₁ : ConstantCConstantHCond_2) (h₂ : ConstantHArithCond) (h₃ : ArithAllDegreesFormCond_63) :
    HouseCondCond (arithmeticAllDegreesForm_9 (E.constantH (E.constantC B))) := h₃ _ (h₂ _ (h₁ _ hM))
end Arithmetic.AllDegreesForm
end
end

section -- P.M37643
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 要求 r.S.ForAllA (Arithmetic.IhCases.SrLam k') 等条件。 -/ def ArithRulesCond : Prop := ∀ (T : Arithmetic.FinRules), T.ArBd → ∀ k' : ℕ, T.k ≤ k' → ∀ r ∈ T.rules,
  r.S.ForAllA (Arithmetic.IhCases.SrLam k') ∧ (r.K T.o).ForAllA (Arithmetic.IhCases.SrLam k') ∧ saMvP2 (r.K T.o) ≤ T.k ∧ 0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.ForAllA (Arithmetic.IhCases.SrLam k') ∧ saMvP2 f.P ≤ T.k ∧
    (sm6.atom (Arithmetic.IhCases.t r.z {f.ϖ} r.θ) : sm6 (Arithmetic.IhCases T.ι T.V)).ForAllA (Arithmetic.IhCases.SrLam k')
/-- 要求 0 ≤ Arithmetic.intHt (y v l) / J 等条件。 -/ def ArithCond_601 : Prop := ∀ (T : Arithmetic.FinRules) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  T.ArBd → 1 ≤ Q → 0 < J → Arithmetic.E.AdmRules T Q J q y e → ∀ v l, 0 ≤ Arithmetic.intHt (y v l) / J ∧ Arithmetic.intHt (y v l) / J ≤ 3
/-- 要求满足 Arithmetic.E.AdmRules T Q J q y e。 -/ def ArithCond_621 : Prop := ∀ (T : Arithmetic.FinRules) (Q Q' : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  Q ≤ Q' → 0 ≤ J → Arithmetic.E.AdmRules T Q' J q y e → Arithmetic.E.AdmRules T Q J q y e
/-- 限制 ((pl.map c).sum - γ) * D 的上界。 -/ def SumCond_2 : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R D l₀ η e : ℝ),
  0 < l₀ → 0 ≤ η → (∀ f ∈ pl, 0 ≤ c f) → |R - l₀ * D| ≤ η * l₀ → (∀ f ∈ pl, |a f - l₀ * a' f| ≤ η * l₀ ∧ |b f - l₀ * b' f| ≤ η * l₀) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e → ((pl.map c).sum - γ) * D ≤ (pl.map fun f => c f * (a' f + b' f)).sum +
    ((|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * η + e / l₀)
/-- 要求 0 ≤ (pl.map c).sum 等条件。 -/ def SumCond : Prop := ∀ {α : Type} (pl : List α) (c : α → ℝ) (k : ℕ) (b : ℝ),
  pl.length ≤ k → 0 ≤ b → (∀ f ∈ pl, 0 ≤ c f ∧ c f ≤ b) → 0 ≤ (pl.map c).sum ∧ (pl.map c).sum ≤ k * b
/-- 要求以 1 / (k : ℝ) 为上界。 -/ def ArithCond_181 : Prop := ∀ (k F m : ℕ) (C γ l₀ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * l₀ → 0 ≤ C → C ≤ k * (3 * k) →
  0 ≤ γ → γ ≤ k → (|C - γ| + 2 * C) * (1 / ((20 * k ^ 4 : ℕ) : ℝ)) + 1 / (m : ℝ) / l₀ ≤ 1 / (k : ℝ)
/-- 要求 k + 1 ≤ 20 * k ^ 4 等条件。 -/ def ArithCond_141 : Prop := ∀ (k F m : ℕ) (A spanList : ℝ), 1 ≤ k → m = 2 * k * F → A ≤ F → spanList ≤ 1 → 1 ≤ F * spanList →
  k + 1 ≤ 20 * k ^ 4 ∧ k ≤ m ∧ A ≤ m ∧ 1 ≤ (m : ℝ) * spanList
/-- 要求 (k : ℝ) ≤ spanList * σ 等条件。 -/ def ArithCond_182 : Prop := ∀ (k F m p : ℕ) (spanList σ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * spanList → spanList ≤ 1 → (m : ℝ) ≤ σ →
  σ ^ 3 ≤ p → (k : ℝ) ≤ spanList * σ ∧ (spanList * σ) ^ 3 ≤ p ∧ k < p ∧ (F : ℝ) ≤ σ
/-- 规定乘方所需满足的全称条件。 -/ def ComputableMonotoneCond_7 : Prop := ∀ valNonneg15 FP : ℕ → ℕ, Computable valNonneg15 → Computable FP → Monotone valNonneg15 → Monotone FP →
  Computable (fun k => FP (2 * k * valNonneg15 (20 * k ^ 4)) + 1) ∧ Monotone (fun k => FP (2 * k * valNonneg15 (20 * k ^ 4)) + 1)
end Arithmetic.E.AtomRulesTh
end

section -- P.M45695
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module
/-- 要求存在 q 使 q.Prime。 -/ def LogFinrankNormFinrankCond (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k Q : ℕ) (J : ℝ) : Prop :=
  ∀ (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 4 * logFinrank_4 n F ≤ J → (∀ l, logFinrank_4 n F ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ logNorm (w j) ≤ J / 4 ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (w j) / J)) →
    M ≠ 0 → logNorm M ≤ k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧ ∀ (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ),
      (∀ l, RedBaseCond n (y l) ∧ e l * Real.log q ≤ τ l * J ∧ Q * (varLocalHeight (y l) - e l * Real.log q) ≤ J) →
      (∀ i, CharZeroH k Q J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) → (∀ j < s, y (pl j) = w j) →
      ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittVectorSubfieldCarrier p), p ≠ q ∧ IsUnit (σ M) ∧ k < p ∧
        ∀ z : ι → WittVectorSubfieldCarrier p, (∀ l, (q : WittVectorSubfieldCarrier p) ^ e l * z l = σ (y l)) →
          SubmodSubfieldSubfieldCond p n s k z (fun i => MvPolynomial.map (Int.castRingHom (WittVectorSubfieldCarrier p)) (ρ i)) pl g τ γ
/-- 规定维数所需满足的全称条件。 -/ def NumFieldCardCond_8 (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (s k : ℕ) (J : ℝ), Fintype.card ι ≤ a →
    Fintype.card κ ≤ a → s ≤ a → a ≤ k → B k * (1 + Real.log (finrank ℚ F)) ^ E ≤ J → LogFinrankNormFinrankCond F ι κ n s k (B k) J
end Arithmetic.Flat
end
end

section -- P.M09725
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Module
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
/-- 以 Fin 10 ⊕ Fin (r ^ 2 + 1) 定义此量。 -/ abbrev ArithAllDegreesFormCarrier (r : ℕ) : Type := Fin 10 ⊕ Fin (r ^ 2 + 1)
/-- 用连乘积定义 mvPolyAux_33。 -/ def mvPolyAux_33 {R : Type} [CommRing R] (r K : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) :
    Fin 5 → MvPolynomial (ArithAllDegreesFormCarrier r) R := ![C (s₀ ^ r) * rename ![.inl 0, .inl 1] G - X (.inl 2) ^ r * X (.inl 3),
    C n₀ * rename ![.inl 0, .inl 1] G - (∏ j, X (.inr j) ^ ex r j) * X (.inl 6), X (.inl 4) * X (.inl 2) + X (.inl 5) * X (.inl 7) - C s₀,
    X (.inl 7) - X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1), X (.inl 8) * X (.inl 0) + X (.inl 9) * X (.inl 1) - C M]
/-- 用代入值定义 mvPolyAux_46。 -/ def mvPolyAux_46 {R : Type} [CommRing R] (j : ℕ) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C (j : R) * X 1, X 1] G
/-- 将 rel、lead 等组织成一组数据。 -/ structure NumFieldMvPolyRelInlData {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (h N A o : ℝ)
    (z : ArithAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (mvPolyAux_33 r K G s₀ n₀ M i) = 0
  lead : eval ![0, 1] G ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  castNonnegDivNonneg : r * varLocalHeight s₀ ≤ o ∧ varLocalHeight n₀ ≤ o ∧ varLocalHeight M ≤ o ∧ ∀ i, varLocalHeight (G.coeff i) ≤ o
  range : 0 ≤ A ∧ A ≤ q * h + o
  point : varLocalHeight (z (.inl 0)) ≤ h + o ∧ varLocalHeight (z (.inl 1)) ≤ h + o ∧ h - o ≤ logNorm (z (.inl 0))
  unit : r * varLocalHeight (z (.inl 2)) ≤ q * h - A + o ∧ varLocalHeight (z (.inl 3)) ≤ A + o
  mvP4 : K * (h - o) + ((1 - 2 / r) * A - N - o) ≤ logNorm (z (.inl 7))
  all : ∀ l, varLocalHeight (z l) ≤ (K + q + 1) * (h + o)
/-- 用维数定义 logFinrank_7。 -/ def logFinrank_7 (q r : ℕ) (F : Type) [Field F] [NumberField F] (H : ℝ) : ℝ :=
  100 * ((q : ℝ) + r) ^ 5 * (H + (1 + Real.log (finrank ℚ F) + logRootDiscr F))
/-- 要求存在满足高度条件的 j。 -/ def NumFieldMvPolyCond_14 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ) (a b : 𝓞 F), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 → eval ![a, b] G ≠ 0 → logFinrank_7 q r F H ≤ AbcStatement.ht ((a : F) / b) →
    ∃ (j : ℕ) (A : ℝ) (z : ArithAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
      NumFieldMvPolyRelInlData q r K (mvPolyAux_46 j G) (AbcStatement.ht ((a : F) / b)) (heightOneSpectrumIntVal_2 q G a b) A (logFinrank_7 q r F H) z s₀ n₀ M
/-- 要求满足 ArithAllDegreesFormCond_94 (Φ B)。 -/
def ArithAllDegreesFormCond_29 (Φ : (ℕ → ℕ) → ℕ → ℕ → ℕ) : Prop := ∀ B : ℕ → ℕ, HouseCondCond B → ArithAllDegreesFormCond_94 (Φ B)
/-- 证明和的等式。 -/ theorem addGtFactorial {Φ : (ℕ → ℕ) → ℕ → ℕ → ℕ} {B : ℕ → ℕ} (hB : HouseCondCond B) (h₁ : ArithAllDegreesFormCond_29 Φ)
    (h₂ : ArithAllDegreesFormCond_92) (h₃ : NumFieldFactorialCond_2) : ArithAllDegreesFormCond_87 (fun n => Φ B 3 (n + 1)) ∧
      AbcStatementRelativeInequalityAt_4 fun n => 9 * Φ B 3 (n + 1) * (Φ B 3 (n + 1)).factorial :=
  have h : ArithAllDegreesFormCond_87 fun n => Φ B 3 (n + 1) := fun n => h₂ n _ (h₁ B hB 3 (n + 1) le_rfl)
  ⟨h, factorialGt_7 h₃ h⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M92201
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial NumberField modularCard
/-- 以 ι ⊕ Fin s ⊕ Fin s 定义此量。 -/ abbrev ArithAllDegreesFormCarrier_2 (ι : Type) (s : ℕ) : Type := ι ⊕ Fin s ⊕ Fin s
/-- 以 κ ⊕ Fin s 定义此量。 -/ abbrev ArithAllDegreesFormCarrier_3 (κ : Type) (s : ℕ) : Type := κ ⊕ Fin s
variable {R : Type} [CommRing R] {ι κ : Type} {s : ℕ}
/-- 以 Sum.elim z (Sum.elim U V) 定义此量。 -/ def elimAux_25 (z : ι → R) (U V : Fin s → R) : ArithAllDegreesFormCarrier_2 ι s → R := Sum.elim z (Sum.elim U V)
/-- 给出 mvPolyAux_129 的逐点定义。 -/
def mvPolyAux_129 (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) : ArithAllDegreesFormCarrier_3 κ s → MvPolynomial (ArithAllDegreesFormCarrier_2 ι s) R :=
  Sum.elim (fun i => rename Sum.inl (ρ i))
    fun j => C (m j) * X (Sum.inl (u j)) - X (Sum.inr (Sum.inl j)) * X (Sum.inr (Sum.inr j))
/-- 根据条件分段定义 inrInl_11。 -/ def inrInl_11 (u : ℕ → ι) (s : ℕ) : ℕ → ArithAllDegreesFormCarrier_2 ι s := fun j =>
  if h : j < s then Sum.inr (Sum.inl ⟨j, h⟩) else Sum.inl (u j)
/-- 给出 elimAux_28 的逐点定义。 -/ def elimAux_28 (τ : ι → ℝ) : ArithAllDegreesFormCarrier_2 ι s → ℝ := Sum.elim (fun l => τ l / 2) fun _ => 1 / 4
/-- 以 8 * k ^ 2 定义此量。 -/ def arithmeticAllDegreesForm_12 (k : ℕ) : ℕ := 8 * k ^ 2
/-- 用维数定义 finrankExp_3。 -/ def finrankExp_3 (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)
/-- 要求 finrankExp_3 F * c ≤ w (x : F) 等条件。 -/ def InfinitePlaceFinrankExpCond {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) : Prop :=
  ∀ w : InfinitePlace F, finrankExp_3 F * c ≤ w (x : F) ∧ w (x : F) ≤ 3 * finrankExp_3 F * c
/-- 给出 renameElimInr 的逐点定义。 -/ def renameElimInr (K : Type) [CommRing K] (n : ℕ) {ι ι' : Type} (f : ι → ι') :
    psIdl K (fun _ : ι => n) →ₐ[K] psIdl K (fun _ : ι' => n) := rename fun v : inrE (fun _ : ι => n) => (⟨(f v.1.1, v.1.2), v.2⟩ : inrE (fun _ : ι' => n))
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end

section -- P.M64596
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
variable (T : Arithmetic.FinRules)
/-- 以 T 定义此量。 -/ private abbrev fieldProjectionType64596 {T : Sort*} (_ : T) := T
/-- 为类型推断提供 fieldProjectionType64596 实例。 -/ instance fieldProjection64596Aux1Part0 : fieldProjectionType64596 @RelativeAr.rk := @RelativeAr.rk
/-- 给出 unifEqRoot 的逐点定义。 -/ def unifEqRoot (s : UFRep) : List (sm6 (RelativeAt T)) := T.rules.flatMap fun r =>
  up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]
/-- 要求存在 q 使 q.Prime。 -/ def ArithPrimeCond (s : UFRep) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → Arithmetic.intHt M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧ ∀ y e, Arithmetic.E.AdmRules T Q J q y e →
    ∃ L : RelativeAr T s m (fun v l => Arithmetic.intHt (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : ResGeo.ResGG p) (ζ : Ultralimits.BotCases W T.n) (σ : ℝ)
          (E : G.mat2 T.dep → ResGeo.MSS → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ PPM.ValMvP ζ (σ ^ 2) ∧ ResGeo.LocU (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, Arithmetic.E.ZMODH q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → L.DepAll2 T (unifEqRoot T s) ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))
variable {T}
variable (T)
end Arithmetic.E.AtomRulesTh
end
end

section -- P.M57821
namespace Arithmetic.E.AtomRulesTh
open APF
/-- 要求 0 ≤ Arithmetic.intHt (y r.z f.ϖ) / J 等条件。 -/
def ArithRulesCond_2 : Prop := ∀ (T : Arithmetic.FinRules) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  T.ArBd → 0 < J → Arithmetic.E.AdmRules T Q J q y e → ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ Arithmetic.intHt (y r.z f.ϖ) / J ∧ Arithmetic.intHt (y r.z f.ϖ) / J ≤ 1
/-- 要求 J 为正。 -/ def PrimeCond_15 : Prop := ∀ (q : ℕ) (J : ℝ), q.Prime → 0 ≤ J → (q : ℝ) ≤ 2 * J ^ 10 → 0 < J
/-- 要求满足 Computable (Arithmetic.E.constantM D P)。 -/ def ComputableArithCond_2 : Prop := ∀ D P : ℕ → ℕ, Computable D → Computable P → Computable (Arithmetic.E.constantM D P)
end Arithmetic.E.AtomRulesTh
end

section -- P.M02966
end

section -- P.M08194
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 要求满足 ArithPrimeCond T s m (F m) J。 -/ def ArithCond_266 (F : ℕ → ℕ) : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), T.ArBd → (∀ l, T.τ l ≤ 1) → T.k ≤ m →
  s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N → ∀ J : ℝ, F m ≤ J → ArithPrimeCond T s m (F m) J
/-- 要求满足 Arithmetic.E.ConstantMCond F。 -/ def ArithCondArith : Prop := ∀ F : ℕ → ℕ, ArithCond_266 F → Arithmetic.E.ConstantMCond F
/-- 要求 saMvP2 (up T s b x) ≤ 7 * m ^ 2 * saMvP2 x。 -/
def ArithOrderReductionHypotheses_7 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m → ∀ (b : Bool) (x : sm6 (Arithmetic.IhCases T.ι T.V)),
  saMvP2 (up T s b x) ≤ 7 * m ^ 2 * saMvP2 x
/-- 规定和所需满足的全称条件。 -/ def ArithRulesCond_3 : Prop := ∀ (T : Arithmetic.FinRules), T.ArBd → ∀ r ∈ T.rules,
  saMvP2 (r.K T.o) = 1 + (r.pl.map fun f => saMvP2 f.P + 1).sum ∧ ∀ f ∈ r.pl, f.P.ForAllA (fun a => a.SrLam T.k ∧ a.saA T.small) ∧
    (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ) : Arithmetic.IhCases T.ι T.V).SrLam T.k
/-- 规定G.UFRep.M所需满足的全称条件。 -/ def ArithOrderReductionHypotheses_5 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m →
  (G.UFRep.M T.dep s : sm6 (RelativeAt T)).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a) ∧
  (G.UFRep.psIdl T.dep s : sm6 (RelativeAt T)).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a)
/-- 规定up所需满足的全称条件。 -/
def ArithOrderReductionHypotheses_4 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m → ∀ x : sm6 (Arithmetic.IhCases T.ι T.V),
  x.ForAllA (fun a => a.SrLam T.k ∧ a.saA T.small) → (up T s false x).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T none a)
/-- 规定up所需满足的全称条件。 -/
def ArithOrderReductionHypotheses_6 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m → ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ),
  (Arithmetic.IhCases.t z U θ : Arithmetic.IhCases T.ι T.V).SrLam T.k →
  (up T s true (.atom (.t z U θ))).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T (some z) a)
/-- 限制 (up T s b x).eval val 的上界。 -/ def ArithLatticeCond_3 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏) (b : Bool)
  (x : sm6 (Arithmetic.IhCases T.ι T.V)), (up T s b x).eval val ≤ (G.UFRep.M T.dep s : sm6 (RelativeAt T)).eval val
/-- 要求以 val ⟨0, 0, Pi.single β 1, 0⟩ 为上界。 -/
def ArithLatticeCond : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏) (β : G.InrD T.dep),
  (G.UFRep.M T.dep s : sm6 (RelativeAt T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩
/-- 规定下确界所需满足的全称条件。 -/
def ArithLatticeCond_2 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏) (r : Arithmetic.SmRules T.ι T.V),
  (up T s false (.atom (.c r.ω r.γ))).eval val ≤ (up T s false (r.K T.o)).eval val ∧
  ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓ (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))).eval val ≤ (up T s false (r.K T.o)).eval val
/-- 限制 -((3 * (saMvP2 x : ℝ) - 2) * ε) 的上界。 -/ def ArithRelativeInequalityAt : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε) (v : Option T.V) (x : sm6 (RelativeAt T)), x.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) → saMvP2 x ≤ w →
  -((3 * (saMvP2 x : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val)
/-- 限制 L.io (x.eval L.val) (x'.eval L.val) 的上界。 -/
def ArithRelativeInequalityAt_2 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), 0 ≤ ε → ∀ (v : Option T.V) (x x' : sm6 (RelativeAt T)),
  x.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) → x'.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) → saMvP2 x + saMvP2 x' ≤ w →
  L.io (x.eval L.val) (x'.eval L.val) ≤ 3 * w * ε
/-- 要求满足 ArithRelativeInequalityAt_2。 -/ def ArithCond_169 : Prop := ArithRelativeInequalityAt → ArithRelativeInequalityAt_2
/-- 要求以 7 * w * ε 为上界。 -/ def ArithOrderReductionHypotheses_11 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), OrderHypotheses T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.ixA r f (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) (L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w * ε
/-- 要求满足 ArithOrderReductionHypotheses_11。 -/
def ArithOrderReductionHypotheses_8 : Prop := ArithRelativeInequalityAt_2 → ArithOrderReductionHypotheses_5 → ArithOrderReductionHypotheses_6 → ArithOrderReductionHypotheses_4 → ArithOrderReductionHypotheses_7 → ArithRulesCond_3 → ArithRulesCond → ArithOrderReductionHypotheses_11
/-- 规定乘方所需满足的全称条件。 -/ def ArithOrderReductionHypotheses_10 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), OrderHypotheses T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl, L.ixA r f (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    dp r.z f.ϖ * (f.g * s.N) * (RLat.rel (L.ev T true r.S) (L.ev T false f.P) + RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε
/-- 要求满足 ArithOrderReductionHypotheses_10。 -/
def ArithOrderReductionHypotheses_9 : Prop := ArithRelativeInequalityAt_2 → ArithOrderReductionHypotheses_11 → ArithOrderReductionHypotheses_4 → ArithOrderReductionHypotheses_6 → ArithOrderReductionHypotheses_7 → ArithRulesCond_3 → ArithRulesCond → ArithLatticeCond_2 → ArithOrderReductionHypotheses_10
/-- 规定乘方所需满足的全称条件。 -/ def ArithOrderReductionHypotheses : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), OrderHypotheses T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules,
  ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (RLat.rel (L.ev T true r.S) (L.ev T false f.P) +
      RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum + 14 * (m : ℝ) * (w : ℝ) * ε / s.N
/-- 要求满足 ArithOrderReductionHypotheses。 -/
def ArithCond_189 : Prop := ArithOrderReductionHypotheses_10 → ArithRelativeInequalityAt → ArithOrderReductionHypotheses_4 → ArithOrderReductionHypotheses_6 → ArithOrderReductionHypotheses_7 → ArithLatticeCond_3 → ArithLatticeCond → ArithRulesCond_3 → ArithRulesCond → ArithLatticeCond_2 → ArithOrderReductionHypotheses
/-- 规定 G.sub4 s ζ E σ y' x 的等价表达式。 -/ def ArithPrimeCond_2 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p)
  (ζ : Ultralimits.BotCases W T.n) (σ : ℝ) (E : G.mat2 T.dep → ResGeo.MSS → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ),
  (∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) → ∀ (b : Bool) (x : sm6 (Arithmetic.IhCases T.ι T.V)), G.sub4 s ζ E σ y' x =
    ((up T s b x).map (G.DepTight.map fun v : Pt T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))).eval (G.prodGt2 ζ E σ)
/-- 要求 ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0。 -/ def ArithZModCond : Prop := ∀ (T : Arithmetic.FinRules) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)
  (p : ℕ) (y' : T.V → T.ι → ℤ), T.ArBd → Arithmetic.E.AdmRules T Q J q y e →
  (∀ v, Arithmetic.E.ZMODH q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0
/-- 规定下确界所需满足的全称条件。 -/ def ArithOrderReductionHypotheses_2 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m →
  (∀ x ∈ unifEqRoot T s, x.ForAllA (RelativeAt.SrLam T m) ∧ saMvP2 x ≤ 35 * m ^ 3) ∧ ((unifEqRoot T s).map saMvP2).sum ≤ 35 * m ^ 3 ∧
  ∀ r ∈ T.rules, up T s true r.S ∈ unifEqRoot T s ∧ (up T s true r.S ⊓ up T s false (r.K T.o)) ∈ unifEqRoot T s ∧
    ∀ f ∈ r.pl, (up T s true r.S ⊓ up T s false f.P) ∈ unifEqRoot T s ∧ (up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ unifEqRoot T s
/-- 要求满足 ArithOrderReductionHypotheses_2。 -/
def ArithCond_146 : Prop := ArithOrderReductionHypotheses_7 → ArithOrderReductionHypotheses_4 → ArithOrderReductionHypotheses_6 → ArithRulesCond_3 → ArithRulesCond → ArithOrderReductionHypotheses_2
/-- 要求 |RLat.rel a b - RLat.rel a' b'| ≤ α + β。 -/ def LatticeRelCond : Prop := ∀ {L₁ L₂ : Type} [Lattice L₁] [RLat L₁] [Lattice L₂] [RLat L₂] (a b : L₁) (a' b' : L₂)
  (α β : ℝ), |RLat.val a - RLat.val a'| ≤ α → |RLat.val (a ⊓ b) - RLat.val (a' ⊓ b')| ≤ β →
  |RLat.rel a b - RLat.rel a' b'| ≤ α + β
/-- 规定模整数环所需满足的全称条件。 -/ def ArithOrderReductionHypotheses_3 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), OrderHypotheses T s m → 0 ≤ ε → 35 * m ^ 3 ≤ w →
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : Ultralimits.BotCases W T.n) (σ : ℝ)
    (E : G.mat2 T.dep → ResGeo.MSS → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ), (∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) →
  L.DepAll2 T (unifEqRoot T s) ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))) → ∀ r ∈ T.rules,
  |RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) -
      RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' (r.K T.o))| ≤ 2 * (w * ε) ∧ ∀ f ∈ r.pl, |RLat.rel (L.ev T true r.S) (L.ev T false f.P) -
      RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' f.P)| ≤ 2 * (w * ε) ∧
    |RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) -
      RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ)))| ≤ 2 * (w * ε)
/-- 要求满足 ArithOrderReductionHypotheses_3。 -/ def SumCond_4 : Prop := ArithPrimeCond_2 → ArithOrderReductionHypotheses_2 → LatticeRelCond → ArithOrderReductionHypotheses_3
/-- 限制 ((pl.map c).sum - γ) * R' 的上界。 -/ def SumCond_3 : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R R' e δ : ℝ),
  0 ≤ δ → (∀ f ∈ pl, 0 ≤ c f) → |R - R'| ≤ δ → (∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ) → ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * R' ≤ (pl.map fun f => c f * (a' f + b' f)).sum + (e + (|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * δ)
/-- 要求以 1 / (m : ℝ) 为上界。 -/ def ArithCond_174 : Prop := ∀ (k m : ℕ) (C γ spanList : ℝ), 1 ≤ k → k ≤ m → 1 ≤ (m : ℝ) * spanList → 0 ≤ C → C ≤ k * k → 0 ≤ γ → γ ≤ k →
  14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / spanList +
    (|C - γ| + 2 * C) * (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) ≤ 1 / (m : ℝ)
end Arithmetic.E.AtomRulesTh
end
end

section -- P.M88900
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open scoped NNReal
namespace ForallMemMapMemToListTheory
variable {T : Arithmetic.FinRules} {s : UFRep} {m : ℕ}
/-- 改写后证明 (1 : ℝ≥0) / 2 ≤ 1。 -/ theorem oneBound_132 : (1 : ℝ≥0) / 2 ≤ 1 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num
/-- 以 1 为上界。 -/ theorem singleDep (β β' : G.InrD T.dep) : (Pi.single β (1 : ℝ≥0) : G.InrD T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | hNeA
  · simp
  · simp [hNeA]
/-- 选取 β 使 G.InrD.submatId β = l。 -/ theorem rangeE (h : T.ArBd) (l : T.ι) : ∃ β : G.InrD T.dep, G.InrD.submatId β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩
/-- 利用外延性证明 Fintype.card (G.InrD T.dep) ≤ T.k ^ 2。 -/ theorem cardBound_46 (h : T.ArBd) : Fintype.card (G.InrD T.dep) ≤ T.k ^ 2 := by
  have hinj : Fintype.card (G.InrD T.dep) ≤ Fintype.card (T.ι × Fin T.n) := Fintype.card_le_of_injective
      (fun β : G.InrD T.dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h.dep _).2⟩ : Fin T.n))) (by
        intro a b e
        simp only [Prod.mk.injEq, Fin.mk.injEq] at e
        exact Subtype.ext (Prod.ext e.1 e.2))
  rw [Fintype.card_prod, Fintype.card_fin] at hinj
  rw [sq]
  exact hinj.trans (Nat.mul_le_mul h.card.1 h.card.2.1)
/-- 逐步推得 G.sgEval T.dep U ≤ T.k ^ 2。 -/ theorem depLePow (h : T.ArBd) (U : Finset T.ι) : G.sgEval T.dep U ≤ T.k ^ 2 := by
  unfold G.sgEval
  exact (Finset.card_le_univ _).trans (cardBound_46 h)
/-- 逐步推得 (1 : ℝ) ≤ m。 -/ theorem logBd2 (h : OrderHypotheses T s m) : (1 : ℝ) ≤ m := by
  have : 1 ≤ m := (Nat.succ_le_of_lt h.wf.card.2.2).trans h.k
  exact_mod_cast this
/-- 用多项式估计证明 (m : ℝ) ≤ (m : ℝ) ^ 3。 -/ theorem cardLePow6 (h : OrderHypotheses T s m) : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m)
    (mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ m + 1))]
/-- 用线性估计证明 |s.A| ≤ 2 * (m : ℝ) ^ 3。 -/ theorem powBoundAux_1506 (h : OrderHypotheses T s m) : |s.A| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  have h3 := cardLePow6 h
  have hA := h.A
  have hA0Aux := s.cartanMatrixPosDef
  rw [abs_le]; constructor <;> linarith
/-- 用线性估计证明 |s.A + s.ε * s.N| ≤ 2 * (m : ℝ) ^ 3。 -/ theorem addLePow_205 (h : OrderHypotheses T s m) : |s.A + s.ε * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  have h3 := cardLePow6 h
  have hA := h.A
  have hA0Aux := s.cartanMatrixPosDef
  have hMulEqMulLeMulOfNonnegRight_3 : s.ε * s.N ≤ 1 * s.N := mul_le_mul_of_nonneg_right h.e s.valPos7.le
  have hN := h.N
  have hMulEqMulPos_16 : 0 < s.ε * s.N := mul_pos s.ε_pos s.valPos7
  rw [abs_le]; constructor <;> linarith
/-- 用线性估计证明 |γ * s.N| ≤ 2 * (m : ℝ) ^ 3。 -/
theorem mulLePow_121 (h : OrderHypotheses T s m) {γ : ℝ} (hValueNonneg_24 : 0 ≤ γ) (hγ : γ ≤ m) : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  have h3 := cardLePow6 h
  have hle : γ * s.N ≤ γ := mul_le_of_le_one_right hValueNonneg_24 h.N
  have h0 : 0 ≤ γ * s.N := mul_nonneg hValueNonneg_24 s.valPos7.le
  rw [abs_le]; constructor <;> linarith
/-- 给出 |(G.sgEval T.dep U : ℝ) * s.A - θ * s.N| 的上界。 -/ theorem depLogBound (h : OrderHypotheses T s m) (U : Finset T.ι) {θ : ℝ} (hValuePos_26 : 0 ≤ θ) (hθ : θ ≤ m) :
    |(G.sgEval T.dep U : ℝ) * s.A - θ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  have h3 := cardLePow6 h
  have hnb : (G.sgEval T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : G.sgEval T.dep U ≤ m ^ 2 := (depLePow h.wf U).trans (Nat.pow_le_pow_left h.k 2)
    exact_mod_cast this
  have hA := h.A
  have hA0Aux := s.cartanMatrixPosDef
  have hDepEqMulLeMul : (G.sgEval T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m := mul_le_mul hnb hA hA0Aux.le (sq_nonneg _)
  have toIntegerAux : (m : ℝ) ^ 2 * m = (m : ℝ) ^ 3 := by ring
  have hDepEqMulNonneg : 0 ≤ (G.sgEval T.dep U : ℝ) * s.A := mul_nonneg (Nat.cast_nonneg _) hA0Aux.le
  have hNBound_7 : θ * s.N ≤ θ := mul_le_of_le_one_right hValuePos_26 h.N
  have hMulEqMulNonneg_70 : 0 ≤ θ * s.N := mul_nonneg hValuePos_26 s.valPos7.le
  rw [abs_le]; constructor <;> linarith
/-- 改写后证明RelativeAt.SrLam的等式。 -/ theorem relativeInequalityAtIntegral (h : OrderHypotheses T s m) (β : G.InrD T.dep) {α : ℝ} (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    RelativeAt.SrLam T m (G.UFRep.intE (V := Pt T) T.dep β α) ∧ RelativeAt.DistH T (G.UFRep.intE (V := Pt T) T.dep β α) := by
  refine ⟨?_, rfl, le_rfl⟩
  unfold RelativeAt.SrLam
  refine ⟨fun β' => ⟨singleDep β β', singleDep β β'⟩, ⟨β, Or.inl ?_⟩, hα, fun _ => h.wf.zero⟩
  show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.InrD T.dep → ℝ≥0) β
  rw [Pi.single_eq_same]
  exact oneBound_132
/-- 改写后证明关于RelativeAt.SrLam的断言。 -/ theorem relativeInequalityAtSingle (h : OrderHypotheses T s m) (β : G.InrD T.dep) :
    RelativeAt.SrLam T m (⟨0, 0, Pi.single β 1, 0⟩ : RelativeAt T) ∧ RelativeAt.DistH T (⟨0, 0, Pi.single β 1, 0⟩ : RelativeAt T) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold RelativeAt.SrLam
  refine ⟨fun β' => ⟨zero_le_one, singleDep β β'⟩, ⟨β, Or.inr ?_⟩, ?_, fun _ => h.wf.zero⟩
  · show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.InrD T.dep → ℝ≥0) β
    rw [Pi.single_eq_same]
    exact oneBound_132
  · have := cardLePow6 h
    have := logBd2 h
    show |(0 : ℝ)| ≤ 2 * (m : ℝ) ^ 3
    rw [abs_zero]
    positivity
/-- 改写后证明RelativeAt.SrLam的等式。 -/ theorem relativeInequalityAt_28 (h : OrderHypotheses T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1) (hSc4 : ∃ l, 1 / 2 ≤ ω l)
    (hγ : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3) : RelativeAt.SrLam T m (G.UFRep.evRange (V := Pt T) T.dep s ω γ) ∧ RelativeAt.DistH T (G.UFRep.evRange (V := Pt T) T.dep s ω γ) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold RelativeAt.SrLam
  obtain ⟨l, hl⟩ := hSc4
  obtain ⟨β, hβ⟩ := rangeE h.wf l
  refine ⟨fun β' => ⟨zero_le_one, hω _⟩, ⟨β, Or.inr ?_⟩, hγ, fun _ => h.wf.zero⟩
  show 1 / 2 ≤ ω (G.InrD.submatId β)
  rw [hβ]
  exact hl
/-- 分情况证明RelativeAt.SrLam的等式。 -/ theorem relativeInequalityAt_27 (h : OrderHypotheses T s m) {y : Pt T} {U : Finset T.ι} {θ : ℝ} (hU : U.Nonempty) (hValuePos_26 : 0 ≤ θ)
    (hθ : θ ≤ T.k) (hy : y.2 = false → y.1 ∈ T.small) : RelativeAt.SrLam T m (G.UFRep.opTgt (V := Pt T) T.dep s y U θ) := by
  unfold RelativeAt.SrLam
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, hβ⟩ := rangeE h.wf l
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, Or.inl ?_⟩, depLogBound h U hValuePos_26 (hθ.trans hk), hy⟩
  · show (if G.InrD.submatId β' ∈ U then (1 : ℝ≥0) else 0) ≤ 1
    split_ifs <;> simp
  · show (1 : ℝ≥0) / 2 ≤ if G.InrD.submatId β ∈ U then 1 else 0
    rw [hβ]
    simp only [hl, ↓reduceIte]
    exact oneBound_132
/-- 改写后证明G.UFRep.M的等式。 -/ theorem depAux_64 (h : OrderHypotheses T s m) :
    (G.UFRep.M (V := Pt T) T.dep s).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a) := by
  have hDepEq_5 : ∀ β, (G.UFRep.dep7 (V := Pt T) T.dep s β).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a) :=
    fun β => ⟨relativeInequalityAtIntegral h β (powBoundAux_1506 h), relativeInequalityAtSingle h β⟩
  obtain ⟨l⟩ := h.wf.ne
  obtain ⟨β₀, -⟩ := rangeE h.wf l
  have hNeA : (Finset.univ : Finset (G.InrD T.dep)).toList ≠ [] := fun e => by
    have := Finset.mem_toList.2 (Finset.mem_univ β₀)
    rw [e] at this
    simp at this
  unfold G.UFRep.M
  split
  · rename_i he
    exact absurd he hNeA
  · exact (sm6.smIffAll ..).2 ⟨hDepEq_5 _, List.forall_mem_map.2 fun β _ => hDepEq_5 β⟩
/-- 证明G.UFRep.psIdl的等式。 -/ theorem depAux_57 (h : OrderHypotheses T s m) :
    (G.UFRep.psIdl (V := Pt T) T.dep s).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a) := by
  obtain ⟨l⟩ := h.wf.ne
  exact ⟨depAux_64 h, (sm6.forAllD ..).2 ⟨relativeInequalityAt_28 h (fun _ => le_rfl) ⟨l, oneBound_132⟩
    (mulLePow_121 h zero_le_one (logBd2 h)), List.forall_mem_map.2 fun β _ => relativeInequalityAtIntegral h β (addLePow_205 h)⟩⟩
end ForallMemMapMemToListTheory
open ForallMemMapMemToListTheory
/-- 由 h 推出 ArithOrderReductionHypotheses_5。 -/ theorem depAux_43 : ArithOrderReductionHypotheses_5 := fun _ _ _ h => ⟨depAux_64 h, depAux_57 h⟩
/-- 逐步推得条件 ArithOrderReductionHypotheses_4。 -/ theorem relativeInequalityAtDistCond : ArithOrderReductionHypotheses_4 := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  have hfix : ∀ a : RelativeAt T, RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a → RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T none a :=
    fun a ha => ⟨ha.1, by show a.y.2 = false; rw [ha.2.1]; rfl⟩
  refine sm6.ForAllA.accCard (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    have hDecEq : (U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ)) ∧ z ∈ T.small := hℓ
    exact ⟨⟨sm6.ForAllA.mono hfix (depAux_64 h), ⟨relativeInequalityAt_27 h hDecEq.1.1 hDecEq.1.2.1 hDecEq.1.2.2 (fun _ => hDecEq.2), rfl⟩⟩,
      sm6.ForAllA.mono hfix (depAux_57 h)⟩
  | c ω γ =>
    have hDecEq : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (T.k : ℝ) := hℓ.1
    exact ⟨⟨sm6.ForAllA.mono hfix (depAux_64 h), hfix _ (relativeInequalityAt_28 h hDecEq.1 hDecEq.2.1
      (mulLePow_121 h hDecEq.2.2.1 (hDecEq.2.2.2.trans hk)))⟩, sm6.ForAllA.mono hfix (depAux_57 h)⟩
/-- 化简后得到条件 ArithOrderReductionHypotheses_6。 -/ theorem hokRelativeInequalityAt : ArithOrderReductionHypotheses_6 := by
  intro T s m h z U θ hok
  have hok' : U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ) := hok
  have hfix : ∀ a : RelativeAt T, RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a → RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T (some z) a :=
    fun a ha => ⟨ha.1, Or.inr ha.2⟩
  exact ⟨⟨sm6.ForAllA.mono hfix (depAux_64 h), ⟨relativeInequalityAt_27 h hok'.1 hok'.2.1 hok'.2.2 (fun e => by simp at e), Or.inl rfl⟩⟩, sm6.ForAllA.mono hfix (depAux_57 h)⟩
end Arithmetic.E.AtomRulesTh
end
end

section -- P.M46796
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 证明l的比较关系。 -/ theorem sumBound_68 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (sumBound_68 l x hx).trans (Nat.le_add_left _ _)
/-- 证明l的比较关系。 -/ theorem sumBound_67 {α : Type} (c b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (sumBound_67 c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
/-- 证明l的比较关系。 -/ theorem flatMapLeSum {α β : Type} (g : α → List β) (c : β → ℕ) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (flatMapLeSum g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
/-- 逐步推得条件 ArithCond_146。 -/ theorem rulesForAllData : ArithCond_146 := by
  intro hW hS hM hR hQ T s m h
  have hk : T.k ≤ m := h.k
  have hMaxEqEq : ∀ r ∈ T.rules, (up T s true r.S).ForAllA (RelativeAt.SrLam T m) := fun r hr =>
    (hM T s m h r.z r.T r.θ (h.wf.rule r hr).1).mono fun _ ha => ha.1
  have hForAllDataEq_2 : ∀ r ∈ T.rules, (up T s false (r.K T.o)).ForAllA (RelativeAt.SrLam T m) := fun r hr =>
    (hS T s m h _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have hForAllDataEq_3 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (up T s false f.P).ForAllA (RelativeAt.SrLam T m) := fun r hr f hf =>
    (hS T s m h _ ((hR T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have hRules_2 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (up T s true (.atom (.t r.z {f.ϖ} r.θ))).ForAllA (RelativeAt.SrLam T m) := fun r hr f hf =>
    (hM T s m h r.z {f.ϖ} r.θ ((hQ T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have hallAux : ∀ x ∈ unifEqRoot T s, x.ForAllA (RelativeAt.SrLam T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hMaxEqEq r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxEqEq r hr, hForAllDataEq_2 r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxEqEq r hr, hForAllDataEq_3 r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxEqEq r hr, hRules_2 r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have hupAux : ∀ (b : Bool) x, saMvP2 (up T s b x) ≤ c * saMvP2 x := fun b x => hW T s m h b x
  have hrule : ∀ r ∈ T.rules, ((up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          saMvP2).sum ≤ c * (3 * saMvP2 (r.K T.o)) := by
    intro r hr
    have hS1 : saMvP2 (up T s true r.S) ≤ c := by simpa [SmRules.S, saMvP2] using hupAux true r.S
    have hK := hupAux false (r.K T.o)
    have hplAux : ((r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          saMvP2).sum ≤ (r.pl.map fun f => c * (saMvP2 f.P + 1 + 1 + 1)).sum := by
      refine flatMapLeSum _ _ _ r.pl fun f _ => ?_
      have h1 := hupAux false f.P
      have h2 : saMvP2 (up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [saMvP2] using hupAux true (.atom (.t r.z {f.ϖ} r.θ))
      show saMvP2 (up T s true r.S) + saMvP2 (up T s false f.P) + (saMvP2 (up T s true r.S) + saMvP2 (up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have htLeRk := (hR T h.wf r hr).1
    have htwo : (r.pl.map fun f => saMvP2 f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (saMvP2 f.P + 1)).sum := sumBound_67 _ _ r.pl fun f _ => by
        have := APF.PPM.WittGeo.oneBd17 f.P
        omega
    rw [List.sum_map_mul_left] at hplAux htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * saMvP2 (r.K T.o) = c + c * (r.pl.map fun f => saMvP2 f.P + 1).sum := by rw [htLeRk]; ring
    have e0 : saMvP2 (up T s true r.S ⊓ up T s false (r.K T.o)) = saMvP2 (up T s true r.S) + saMvP2 (up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have coeff52 : ((unifEqRoot T s).map saMvP2).sum ≤ 35 * m ^ 3 := by
    have h1 := flatMapLeSum _ saMvP2 (fun r => c * (3 * saMvP2 (r.K T.o))) T.rules hrule
    have h2 : (T.rules.map fun r => c * (3 * saMvP2 (r.K T.o))).sum = c * 3 * (T.rules.map fun r => saMvP2 (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((unifEqRoot T s).map saMvP2).sum ≤ c * 3 * (T.rules.map fun r => saMvP2 (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨hallAux x hx, (sumBound_68 _ _ (List.mem_map_of_mem hx)).trans coeff52⟩, coeff52, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]) → x ∈ unifEqRoot T s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
end Arithmetic.E.AtomRulesTh.WinWt
end

section -- P.M42227
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 证明 (a ⊓ b).ForAllA q ↔ a.ForAllA q 等条件。 -/ theorem forAllDataIff_2 {α : Type} (q : α → Prop) (a b : sm6 α) : (a ⊓ b).ForAllA q ↔ a.ForAllA q ∧ b.ForAllA q := Iff.rfl
/-- 用归纳法证明 saMvP2 (x.accCard g) ≤ c * saMvP2 x。 -/ theorem accCardLeMul {α β : Type} (g : α → sm6 β) (c : ℕ) (hg : ∀ a, saMvP2 (g a) ≤ c) (x : sm6 α) :
    saMvP2 (x.accCard g) ≤ c * saMvP2 x := by
  induction x with
  | atom a => simpa [sm6.accCard, saMvP2] using hg a
  | sup x y ih ih' =>
    simp only [sm6.accCard, saMvP2]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'
  | inf x y ih ih' =>
    simp only [sm6.accCard, saMvP2]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'
/-- 借助整数运算证明和的等式。 -/ theorem sumEq_49 {α : Type} (x₀ : sm6 α) : ∀ l : List (sm6 α), saMvP2 (sm6.sm45 x₀ l) = saMvP2 x₀ + (l.map saMvP2).sum
  | [] => by simp [sm6.sm45]
  | a :: l => by
    have ih := sumEq_49 x₀ l
    simp only [sm6.sm45] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, saMvP2, ih]
    omega
/-- 借助整数运算证明和的等式。 -/ theorem submodEqSum_5 {α : Type} (x₀ : sm6 α) : ∀ l : List (sm6 α), saMvP2 (sm6.sm118 x₀ l) = saMvP2 x₀ + (l.map saMvP2).sum
  | [] => by simp [sm6.sm118]
  | a :: l => by
    have ih := submodEqSum_5 x₀ l
    simp only [sm6.sm118] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, saMvP2, ih]
    omega
/-- 证明l的等式。 -/ theorem submodEq_124 {α β : Type} (f : β → α) :
    ∀ l : List β, ((l.map fun b => sm6.atom (f b)).map saMvP2).sum = l.length
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, submodEq_124 f l, saMvP2]
    omega
section UFRep
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (s : UFRep) {V : Type} [Zero V]
/-- 以 2 * max (Fintype.card (G.InrD dep)) 1 为上界。 -/ theorem depLeMax : saMvP2 (G.UFRep.M dep s : sm6 (G.DepTight dep V)) ≤ 2 * max (Fintype.card (G.InrD dep)) 1 := by
  have hlen := Finset.length_toList (Finset.univ : Finset (G.InrD dep))
  rw [Finset.card_univ] at hlen
  unfold G.UFRep.M
  split
  · simp only [saMvP2]
    omega
  · next β l h =>
    rw [h, List.length_cons] at hlen
    rw [submodEqSum_5, List.map_map]
    have hfunAux : (saMvP2 ∘ G.UFRep.dep7 dep s (V := V) : G.InrD dep → ℕ) = fun _ => 2 := funext fun _ => rfl
    rw [hfunAux, List.map_const', List.sum_replicate, smul_eq_mul, ← hlen]
    have h2 : saMvP2 (G.UFRep.dep7 dep s β : sm6 (G.DepTight dep V)) = 2 := rfl
    rw [h2]
    omega
/-- 借助整数运算证明有限类型的基数的等式。 -/ theorem depEq_56 : saMvP2 (G.UFRep.psIdl dep s : sm6 (G.DepTight dep V)) =
    saMvP2 (G.UFRep.M dep s : sm6 (G.DepTight dep V)) + 1 + Fintype.card (G.InrD dep) := by
  have h := sumEq_49 (sm6.atom (G.UFRep.evRange dep s 1 1 : G.DepTight dep V))
    ((Finset.univ : Finset (G.InrD dep)).toList.map fun β => sm6.atom (G.UFRep.intE dep β (s.A + s.ε * s.N)))
  rw [submodEq_124, Finset.length_toList, Finset.card_univ] at h
  show saMvP2 (G.UFRep.M dep s : sm6 (G.DepTight dep V)) + saMvP2 (sm6.sm45 _ _) = _
  rw [h]
  simp only [saMvP2]
  omega
/-- 求出 saMvP2 (G.UFRep.S dep s a) 的等价表达式。 -/ theorem depEq_70 (a : Arithmetic.IhCases ι V) : saMvP2 (G.UFRep.S dep s a) =
    saMvP2 (G.UFRep.M dep s : sm6 (G.DepTight dep V)) + 1 + saMvP2 (G.UFRep.psIdl dep s : sm6 (G.DepTight dep V)) := by
  cases a <;> rfl
/-- 给出 saMvP2 (G.UFRep.S dep s a) 的上界。 -/ theorem depLeMax_2 (a : Arithmetic.IhCases ι V) :
    saMvP2 (G.UFRep.S dep s a) ≤ 5 * max (Fintype.card (G.InrD dep)) 1 + 2 := by
  rw [depEq_70, depEq_56]
  have h1 := depLeMax dep s (V := V)
  have h2 : Fintype.card (G.InrD dep) ≤ max (Fintype.card (G.InrD dep)) 1 := le_max_left _ _
  omega
/-- 给出 Fintype.card (G.InrD dep) 的上界。 -/ theorem cardBound_46 (n : ℕ) (h : ∀ l, dep l ≤ n) : Fintype.card (G.InrD dep) ≤ Fintype.card ι * n := by
  have hc : Fintype.card (G.InrD dep) ≤ Fintype.card (ι × Fin n) := Fintype.card_le_of_injective (fun v : G.InrD dep => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (h _)⟩ : Fin n)))
      (by
        intro v w hvw
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hvw
        exact Subtype.ext (Prod.ext hvw.1 hvw.2))
  simpa [Fintype.card_prod, Fintype.card_fin] using hc
end UFRep
/-- 逐步推得条件 ArithOrderReductionHypotheses_7。 -/ theorem cardDep : ArithOrderReductionHypotheses_7 := by
  intro T s m h b x
  have hk := h.wf.card
  have hAddBound_18 : Fintype.card (G.InrD T.dep) ≤ m ^ 2 := by
    have h1 := cardBound_46 T.dep T.n fun l => (h.wf.dep l).2
    have h2 : Fintype.card T.ι * T.n ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
    rw [sq]
    exact h1.trans h2
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hm2Aux : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hS : ∀ a : Arithmetic.IhCases T.ι T.V, saMvP2 (G.UFRep.S (V := Pt T) T.dep s (G.ptA (fun v => ((v, b) : Pt T)) a)) ≤ 7 * m ^ 2 := by
    intro a
    have h3 := depLeMax_2 (V := Pt T) T.dep s (G.ptA (fun v => ((v, b) : Pt T)) a)
    have h4 : max (Fintype.card (G.InrD T.dep)) 1 ≤ m ^ 2 := max_le hAddBound_18 hm2Aux
    generalize m ^ 2 = M at *
    omega
  exact accCardLeMul _ _ hS x
/-- 改写后证明条件 ArithRulesCond_3。 -/ theorem ruleUnfold : ArithRulesCond_3 := by
  intro T hT r hr
  have hK := (hT.rule r hr).2.1
  unfold Arithmetic.SmRules.K at hK
  rw [sm6.forAllD] at hK
  refine ⟨?_, fun f hf => ?_⟩
  · unfold Arithmetic.SmRules.K
    rw [sumEq_49, List.map_map]
    rfl
  · have hf' := (forAllDataIff_2 _ _ _).1 (hK.2 _ (List.mem_map.2 ⟨f, hf, rfl⟩))
    exact ⟨hf'.1, ((sm6.atomIff _ _).1 hf'.2).1⟩
end Arithmetic.E.AtomRulesTh
end
end

section -- P.M08147
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 给出 (l.map X).sum 的上界。 -/ private theorem sumBound_70 {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith
/-- 求出 (l.map fun f => u f * N).sum 的等价表达式。 -/ private theorem sumEq_193 {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]
/-- 清除分母后证明条件 ArithCond_189。 -/ theorem leRflValuePos : ArithCond_189 := by
  intro hPl hTSubsetIcc hVal2 hZAux hWs hUp hML ruleAux_3 hW1Impl ruleAux_2
  intro T s m dp w ε L hH hε hw r hr
  obtain ⟨-, -, hKBound_3, -, -, hlen, -⟩ := hW1Impl T hH.wf T.k le_rfl r hr
  have hN := s.valPos7
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.subsetAdjoinInlMem
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have hAStrictBound : 1 ≤ m := by exact_mod_cast hm1
  have injRingHom := hH.k
  have hForAllDataEq_4 : (up T s true r.S).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T (some r.z) a) := hZAux T s m hH r.z r.T r.θ (hH.wf.rule r hr).1
  have hForAllDataEq : (up T s false (r.K T.o)).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T none a) := hVal2 T s m hH (r.K T.o) (hH.wf.rule r hr).2.1
  have hPowEqBy_10 : saMvP2 (up T s true r.S) ≤ 7 * m ^ 2 := by
    simpa [Arithmetic.SmRules.S, saMvP2] using hWs T s m hH true r.S
  have hPowEqBy_9 : saMvP2 (up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := hWs T s m hH false (r.K T.o)
    have h2 : saMvP2 (r.K T.o) ≤ m := hKBound_3.trans injRingHom
    calc saMvP2 (up T s false (r.K T.o)) ≤ 7 * m ^ 2 * saMvP2 (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have hMaxEqDivEqOneIffEq : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hAStrictBound (by norm_num)
  have htLeRk : saMvP2 (up T s true r.S) + saMvP2 (up T s false (r.K T.o)) ≤ w := by omega
  have hCutEqMin : ((up T s true r.S).eval L.val ⊔ (up T s false (r.K T.o)).eval L.val) ⊓ L.val (G.UFRep.evRange T.dep s r.ω r.γ) ≤ (up T s false (r.K T.o)).eval L.val := by
    have hc : ((G.UFRep.M T.dep s : sm6 (RelativeAt T)).eval L.val ⊓ L.val (G.UFRep.evRange T.dep s r.ω r.γ)) ⊔
        (G.UFRep.psIdl T.dep s : sm6 (RelativeAt T)).eval L.val ≤ (up T s false (r.K T.o)).eval L.val := (ruleAux_2 T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (hUp T s L.val true r.S) (hUp T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have hl : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) * RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.ixA r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum - L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.bLeFinrank r hr _ _ (hForAllDataEq_4.mono fun _ h => h.1) (hForAllDataEq.mono fun _ h => h.1) (hForAllDataEq_4.mono fun _ h => h.2)
      (hForAllDataEq.mono fun _ h => h.2) htLeRk
      (fun β => (hUp T s L.val true r.S).trans (hML T s L.val β)) hCutEqMin
  have hTS : -((3 * (saMvP2 (up T s true r.S) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true r.S) := hTSubsetIcc T s m dp w ε L (some r.z) _ hForAllDataEq_4 (by omega)
  have hTK : -((3 * (saMvP2 (up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) := hTSubsetIcc T s m dp w ε L none _ hForAllDataEq (by omega)
  have hAddEq_67 : (saMvP2 (up T s true r.S) : ℝ) + saMvP2 (up T s false (r.K T.o)) ≤ w := by exact_mod_cast htLeRk
  have equationA : -L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right hAddEq_67 hε
    nlinarith
  have hSumBound_3 : (r.pl.map fun f => L.ixA r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (RLat.rel (L.ev T true r.S) (L.ev T false f.P) + RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := sumBound_70 r.pl (fun f => L.ixA r f (L.ev T true r.S) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (RLat.rel (L.ev T true r.S) (L.ev T false f.P) +
        RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := hPl T s m dp w ε L hH hε hw r hr f hf
        linarith
    rwa [sumEq_193] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact sumEq_193 _ _ _
  rw [hC] at hl
  have hToNatEqAdd : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans injRingHom
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hMulEqBy_39 : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right hToNatEqAdd hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have hdivAux : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, hdivAux]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) * RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith
end Arithmetic.E.AtomRulesTh
end
end

section -- P.M93410
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 逐步推得a的比较关系。 -/ theorem arithmeticAux_350 {ι V : Type} {k k' : ℕ} (h : k ≤ k') : ∀ (a : Arithmetic.IhCases ι V), a.SrLam k → a.SrLam k'
  | .t _ T θ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.trans hk⟩ : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k' : ℝ))
  | .c ω γ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.trans hk⟩ : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k' : ℝ))
/-- 证明l的比较关系。 -/ theorem sumBound_158 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (sumBound_158 l x hx).trans (Nat.le_add_left _ _)
/-- 借助整数运算证明和的比较关系。 -/ theorem oneBound_440 {α : Type} : ∀ (x : sm6 α), 1 ≤ saMvP2 x
  | .atom _ => le_rfl
  | .sup x y => by
    show 1 ≤ saMvP2 x + saMvP2 y
    have := oneBound_440 x
    omega
  | .inf x y => by
    show 1 ≤ saMvP2 x + saMvP2 y
    have := oneBound_440 x
    omega
/-- 证明和的比较关系。 -/ theorem submodBound_117 {α : Type} (x₀ : sm6 α) : ∀ (l : List (sm6 α)), ∀ x ∈ l, saMvP2 x ≤ saMvP2 (sm6.sm45 x₀ l)
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    show saMvP2 x ≤ saMvP2 y + saMvP2 (sm6.sm45 x₀ l)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (submodBound_117 x₀ l x hx).trans (Nat.le_add_left _ _)
/-- 借助整数运算证明和的比较关系。 -/ theorem submodBound_96 {α : Type} (x₀ : sm6 α) : ∀ (l : List (sm6 α)), l.length ≤ saMvP2 (sm6.sm45 x₀ l)
  | [] => Nat.zero_le _
  | y :: l => by
    show l.length + 1 ≤ saMvP2 y + saMvP2 (sm6.sm45 x₀ l)
    have h1 := submodBound_96 x₀ l
    have h2 := oneBound_440 y
    omega
/-- 逐步推得条件 ArithRulesCond。 -/ theorem ruleForAllData : ArithRulesCond := by
  intro T hT k' hk r hr
  have hValueEqZero_15 : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have hForAllDataEq : (r.K T.o).ForAllA (Arithmetic.IhCases.SrLam T.k) := sm6.ForAllA.mono (fun a ha => ha.1) hK
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  have hSubmodAtom : (sm6.sm45 (sm6.atom (Arithmetic.IhCases.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)))).ForAllA (Arithmetic.IhCases.SrLam T.k) := hForAllDataEq
  have hKs := (sm6.forAllD _ _ _).1 hSubmodAtom
  have hγ : (∀ l, r.ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ r.ω l) ∧ 0 ≤ r.γ ∧ r.γ ≤ (T.k : ℝ) := hKs.1
  have htLeRk : saMvP2 (r.K T.o) ≤ T.k := (sumBound_158 _ _ (List.mem_map.2 ⟨r, hr, rfl⟩)).trans hT.size
  have hsz' : saMvP2 (sm6.sm45 (sm6.atom (Arithmetic.IhCases.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)))) ≤ T.k := htLeRk
  refine ⟨sm6.ForAllA.mono (arithmeticAux_350 hk) hS, sm6.ForAllA.mono (arithmeticAux_350 hk) hForAllDataEq, htLeRk, hγ.2.2.1, hγ.2.2.2, ?_, ?_⟩
  · have h := submodBound_96 (sm6.atom (Arithmetic.IhCases.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)))
    rw [List.length_map] at h
    exact h.trans hsz'
  · intro f hf
    have hmem : (f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))) ∈ r.pl.map (fun f => f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))) :=
      List.mem_map.2 ⟨f, hf, rfl⟩
    have hw := hKs.2 _ hmem
    have hw' : f.P.ForAllA (Arithmetic.IhCases.SrLam T.k) ∧
        (sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)) : sm6 (Arithmetic.IhCases T.ι T.V)).ForAllA (Arithmetic.IhCases.SrLam T.k) := hw
    have ht : ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ (T.k : ℝ) := hw'.2
    have hg0 : 0 ≤ f.g := (hg f hf).2
    refine ⟨hg0, by linarith [ht.2.2, hθ.2.1], sm6.ForAllA.mono (arithmeticAux_350 hk) hw'.1, ?_, ?_⟩
    · have h1 := submodBound_117 (sm6.atom (Arithmetic.IhCases.c r.ω r.γ)) _ _ hmem
      have h2 : saMvP2 f.P ≤ saMvP2 (f.P ⊓ sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))) :=
        Nat.le_add_right (saMvP2 f.P) (saMvP2 (sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ))))
      exact h2.trans (h1.trans hsz')
    · exact (⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans hValueEqZero_15⟩ : ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (k' : ℝ))
end Arithmetic.E.AtomRulesTh.WinWt
end

section -- P.M85996
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
section CMProps
variable {α β : Type}
/-- 由定义直接得到 (x ⊓ y).map g = x.map g ⊓ y.map g。 -/ theorem arithmeticEq_9 (g : α → β) (x y : sm6 α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl
/-- 由定义直接得到 (x ⊔ y).map g = x.map g ⊔ y.map g。 -/ theorem arithmeticEq_6 (g : α → β) (x y : sm6 α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl
/-- 由定义直接得到 (sm6.atom a).map g = sm6.atom (g a)。 -/ theorem submodEq_99 (g : α → β) (a : α) : (sm6.atom a).map g = sm6.atom (g a) := rfl
/-- 求出 (sm6.sm118 x₀ l).map g 的等价表达式。 -/ theorem submodEq_71 (g : α → β) (x₀ : sm6 α) (l : List (sm6 α)) :
    (sm6.sm118 x₀ l).map g = sm6.sm118 (x₀.map g) (l.map (sm6.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sm6.inf (y.map g)) ih
/-- 求出 (sm6.sm45 x₀ l).map g 的等价表达式。 -/ theorem submodEq_66 (g : α → β) (x₀ : sm6 α) (l : List (sm6 α)) :
    (sm6.sm45 x₀ l).map g = sm6.sm45 (x₀.map g) (l.map (sm6.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sm6.sup (y.map g)) ih
/-- 证明x.accCard的等式。 -/ theorem accCardEq_4 {γ : Type} (g : α → sm6 β) (h : β → γ) (x : sm6 α) :
    (x.accCard g).map h = x.accCard fun a => (g a).map h := sm6.accCardE _ _ _
end CMProps
section UFRep
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (s : UFRep) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
include hf
/-- 求出 a.map f 的等价表达式。 -/ theorem depEq_52 (a : G.DepTight dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : G.DepTight dep V') := by
  unfold G.DepTight.map
  rw [ha, hf]
/-- 逐点验证G.UFRep.M的等式。 -/ theorem depAux_65 : (G.UFRep.M dep s (V := V)).map (G.DepTight.map f) = G.UFRep.M dep s (V := V') := by
  have hDepEq_5 : ∀ b, (G.UFRep.dep7 dep s b : sm6 (G.DepTight dep V)).map (G.DepTight.map f) = G.UFRep.dep7 dep s b := fun b =>
    congrArg₂ sm6.inf (congrArg sm6.atom (depEq_52 f hf _ rfl))
      (congrArg sm6.atom (depEq_52 f hf _ rfl))
  unfold G.UFRep.M
  generalize (Finset.univ : Finset (G.InrD dep)).toList = L
  cases L with
  | nil => exact congrArg sm6.atom (depEq_52 f hf _ rfl)
  | cons b l =>
    rw [submodEq_71, hDepEq_5, List.map_map, show (sm6.map (G.DepTight.map f) ∘ G.UFRep.dep7 dep s) = G.UFRep.dep7 dep s from
      funext hDepEq_5]
/-- 改写后证明G.UFRep.psIdl的等式。 -/ theorem depAux_73 : (G.UFRep.psIdl dep s (V := V)).map (G.DepTight.map f) = G.UFRep.psIdl dep s (V := V') := by
  unfold G.UFRep.psIdl
  rw [arithmeticEq_9, depAux_65 s f hf, submodEq_66, List.map_map, submodEq_99, depEq_52 f hf _ rfl]
  congr 2
  refine List.map_congr_left fun b _ => ?_
  exact congrArg sm6.atom (depEq_52 f hf _ rfl)
/-- 改写后证明左端表达式等于 G.UFRep.S dep s (G.ptA (f ∘ g) a)。 -/ theorem depEq_43 {W : Type} (g : W → V) (a : Arithmetic.IhCases ι W) :
    (G.UFRep.S dep s (G.ptA g a)).map (G.DepTight.map f) = G.UFRep.S dep s (G.ptA (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.ptA, G.UFRep.S]
    rw [arithmeticEq_6, arithmeticEq_9, depAux_65 s f hf, depAux_73 s f hf, submodEq_99]
    rfl
  | c ω γ =>
    simp only [G.ptA, G.UFRep.S]
    rw [arithmeticEq_6, arithmeticEq_9, depAux_65 s f hf, depAux_73 s f hf, submodEq_99, depEq_52 f hf _ rfl]
    rfl
end UFRep
/-- 逐点验证条件 ArithPrimeCond_2。 -/ theorem zModUnfold : ArithPrimeCond_2 := by
  intro T s p _ _ W ζ σ E y' h0 b x
  have hf : (fun v : Pt T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n))) 0 = 0 := funext h0
  unfold G.sub4 up
  rw [accCardEq_4]
  refine congrArg (sm6.eval _) (congrArg (fun F => sm6.accCard F x) (funext fun a => ?_))
  exact (depEq_43 s (fun v : Pt T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n))) hf
    (fun v => ((v, b) : Pt T)) a).symm
/-- 改写后证明条件 ArithZModCond。 -/ theorem zModEqZero_2 : ArithZModCond := by
  intro T Q J q y e p y' hOverEqAr hV hR l
  have hy : y T.o l = 0 := by rw [hV.zero]; rfl
  have he : e T.o l = 0 := by rw [hV.small T.o hOverEqAr.zero]; rfl
  have h := hR T.o l
  rw [hy, he, pow_zero, one_mul] at h
  have h' : ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = ((0 : ℤ) : ZMod (p ^ T.n)) := (ZMod.intCast_eq_intCast_iff _ _ _).2 (by rw [Nat.cast_pow]; exact h)
  rw [h', Int.cast_zero]
end Arithmetic.E.AtomRulesTh
end
end

section -- P.M81095
namespace Arithmetic.E.AtomRulesTh
open APF
/-- 用线性估计证明条件 LatticeRelCond。 -/ theorem relAbsSub : LatticeRelCond := by
  intro L₁ L₂ _ _ _ _ a b a' b' α β ha hb
  have e : RLat.rel a b - RLat.rel a' b' = (RLat.val a - RLat.val a') - (RLat.val (a ⊓ b) - RLat.val (a' ⊓ b')) := by
    simp only [RLat.rel]; ring
  rw [e]
  have h := abs_sub (RLat.val a - RLat.val a') (RLat.val (a ⊓ b) - RLat.val (a' ⊓ b'))
  linarith
/-- 给出 (pl.map fun f => c f * (a f + b f)).sum 的上界。 -/ theorem sumBound_155 {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (δ : ℝ) :
    (∀ f ∈ pl, 0 ≤ c f) → (∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ) → (pl.map fun f => c f * (a f + b f)).sum ≤
      (pl.map fun f => c f * (a' f + b' f)).sum + 2 * δ * (pl.map c).sum := by
  induction pl with
  | nil => intro _ _; simp
  | cons x t ih =>
    intro hc hab
    have hcx : 0 ≤ c x := hc x (by simp)
    obtain ⟨ha, hb⟩ := hab x (by simp)
    have hSum := ih (fun f hf => hc f (by simp [hf])) (fun f hf => hab f (by simp [hf]))
    have h1 : a x - a' x ≤ δ := (abs_le.mp ha).2
    have h2 : b x - b' x ≤ δ := (abs_le.mp hb).2
    have hx : c x * (a x + b x) ≤ c x * (a' x + b' x) + 2 * δ * c x := by nlinarith
    simp only [List.map_cons, List.sum_cons]
    linarith
/-- 逐步推得条件 SumCond_3。 -/ theorem sumCond_3 : SumCond_3 := by
  intro α pl c a b a' b' γ R R' e δ hδ hc hR hab hmainA
  have hs := sumBound_155 pl c a b a' b' δ hc hab
  have hS0 : 0 ≤ (pl.map c).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    exact hc f hf
  have hD : ((pl.map c).sum - γ) * (R' - R) ≤ |(pl.map c).sum - γ| * δ := by
    calc ((pl.map c).sum - γ) * (R' - R) ≤ |((pl.map c).sum - γ) * (R' - R)| := le_abs_self _
      _ = |(pl.map c).sum - γ| * |R' - R| := abs_mul _ _
      _ ≤ |(pl.map c).sum - γ| * δ := mul_le_mul_of_nonneg_left (by rwa [abs_sub_comm]) (abs_nonneg _)
  have hsplit : ((pl.map c).sum - γ) * R' = ((pl.map c).sum - γ) * R + ((pl.map c).sum - γ) * (R' - R) := by ring
  rw [hsplit]
  nlinarith [hs, hmainA, hD]
/-- 用反证法证明条件 ArithCond_174。 -/ theorem leTransPushNeg : ArithCond_174 := by
  intro k m C γ spanList hk injRingHom hmN hC0Aux hC hValueNonneg_24 hKBound_4
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hExpBd11 : (k : ℝ) ≤ m := by exact_mod_cast injRingHom
  have hM : (1 : ℝ) ≤ m := le_trans hK hExpBd11
  have hsN : 0 < spanList := by
    by_contra h; push_neg at h; nlinarith
  have hw : ((35 * m ^ 3 : ℕ) : ℝ) = 35 * (m : ℝ) ^ 3 := by push_cast; ring
  rw [hw]
  have hkkImpl : (k : ℝ) * k ≤ (m : ℝ) ^ 2 := by nlinarith
  have habs : |C - γ| ≤ (m : ℝ) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hX : |C - γ| + 2 * C ≤ 3 * (m : ℝ) ^ 2 := by linarith
  have e1 : 14 * (m : ℝ) * (35 * (m : ℝ) ^ 3) * (1 / (1200 * (m : ℝ) ^ 6)) / spanList = 490 / (1200 * (m : ℝ) ^ 2 * spanList) := by
    field_simp; ring
  have h1 : 490 / (1200 * (m : ℝ) ^ 2 * spanList) ≤ 490 / (1200 * (m : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hmN (show (0 : ℝ) ≤ m by linarith)]
  have e2 : 2 * (35 * (m : ℝ) ^ 3 * (1 / (1200 * (m : ℝ) ^ 6))) = 70 / (1200 * (m : ℝ) ^ 3) := by
    field_simp; ring
  have h2 : (|C - γ| + 2 * C) * (70 / (1200 * (m : ℝ) ^ 3)) ≤ 210 / (1200 * (m : ℝ)) := by
    calc (|C - γ| + 2 * C) * (70 / (1200 * (m : ℝ) ^ 3))
        ≤ 3 * (m : ℝ) ^ 2 * (70 / (1200 * (m : ℝ) ^ 3)) := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = 210 / (1200 * (m : ℝ)) := by field_simp; ring
  have h3 : 490 / (1200 * (m : ℝ)) + 210 / (1200 * (m : ℝ)) ≤ 1 / (m : ℝ) := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [e1, e2]
  linarith
end Arithmetic.E.AtomRulesTh
end

section -- P.M85510
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain
section ExpSr
variable (p : ℕ) [Fact p.Prime] (n : ℕ) {ι κ Ψ : Type}
/-- 为每个变量配置 n 个维特坐标，并以剩余域的代数闭包为系数域。 -/ abbrev ExpSr (ι : Type) : Type := psIdl (ResGeo.PFC p) fun _ : ι => n
/-- 把整系数多项式代入通用维特向量，逐分量记录所得多项式。 -/ def symbol (f : MvPolynomial ι ℤ) : WittVector p (ExpSr p n ι) :=
  eval₂ (Int.castRingHom _) (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) f
/-- 先将整数系数模 p 约化，再把多项式送入维特坐标的多项式环。 -/ def mvPolySubfield (f : MvPolynomial ι ℤ) : ExpSr p n ι := grpOver p _ _ (map (Int.castRingHom (ResGeo.PFC p)) f)
/-- 由给定关系的维特分量生成子模，并乘上次数受限的多项式空间。 -/ def submodAux_57 (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) : Submodule (ResGeo.PFC p) (ExpSr p n ι) :=
  sm15 p (ResGeo.PFC p) n k (fun i => symbol p n (ρ i)) * smDep p _ _ 1 k
/-- 要求首项乘以待检多项式后，在给定关系模掉的商中可由受权限制的项表示。 -/
def InfinitePlaceFinitePlaceCond (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) (w : ι → ℕ) (Λ : MvPolynomial ι ℤ) (μ : Ψ → MvPolynomial ι ℤ) (m : Ψ → ℕ)
    (use : Finset Ψ) (E : ℕ) (P : ExpSr p n ι) : Prop := mvPolySubfield p n Λ * P ∈ (⨆ ψ ∈ use, Submodule.span (ResGeo.PFC p) {mvPolySubfield p n (μ ψ)} *
    (smDep p _ _ 1 k ⊓ smDep p _ _ (fun l => (w l : ℝ)) ((E : ℝ) - m ψ))) ⊔ submodAux_57 p n k ρ
end ExpSr
/-- 计算素理想在代数整数生成的主理想中的重数。 -/ def valIdL {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) : ℕ :=
  multiplicity v.asIdeal (Ideal.span {x})
/-- 每个有限位的权取为相应素理想的绝对范数的对数。 -/ def eNNRealLeMetric {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) : ℝ := Real.log (Ideal.absNorm v.asIdeal)
/-- 要求多项式按给定权齐次，并对总次数、系数和加权次数规定上界。 -/ def IsForm {ι : Type} (k : ℕ) (w : ι → ℕ) (f : MvPolynomial ι ℤ) (D : ℕ) : Prop :=
  f.totalDegree ≤ k ∧ (∀ a, |f.coeff a| ≤ 2 ^ k) ∧ f.IsWeightedHomogeneous w D ∧ D ≤ k ^ 2
/-- 汇集加权坐标、消失关系、首项、有限位的整除条件、无穷位的大小以及对应的总和约束。 -/ structure UniformlyEncardCond (F : Type) [Field F] [NumberField F] (n k : ℕ) (ι κ Φ Ψ : Type) where
  θ : ℝ
  w : ι → ℕ
  z : ι → 𝓞 F
  ρ : κ → MvPolynomial ι ℤ
  Λ : Φ → MvPolynomial ι ℤ
  lam : Φ → ℕ
  μ : Φ → Ψ → MvPolynomial ι ℤ
  mu : Φ → Ψ → ℕ
  use : Φ → Finset Ψ
  S : Finset (HeightOneSpectrum (𝓞 F))
  fin : HeightOneSpectrum (𝓞 F) → Φ
  up : HeightOneSpectrum (𝓞 F) → ℕ
  inf : InfinitePlace F → Φ
  V : InfinitePlace F → ℝ
  E : ℕ
  size : logFinrank_4 n F ≤ θ ∧ E ≤ k ∧ ∀ l, 0 < w l ∧ w l ≤ k ∧ RedBaseCond n (z l) ∧ varLocalHeight (z l) ≤ w l * θ
  rel : ∀ i, (∃ D, IsForm k w (ρ i) D) ∧ aeval z (ρ i) = 0
  lead : ∀ f, IsForm k w (Λ f) (lam f) ∧ aeval z (Λ f) ≠ 0 ∧ varLocalHeight (aeval z (Λ f)) ≤ lam f * θ
  term : ∀ f, ∀ ψ ∈ use f, IsForm k w (μ f ψ) (mu f ψ) ∧ varLocalHeight (aeval z (μ f ψ)) ≤ mu f ψ * θ
  finite : ∀ v ∈ S, ∀ ψ ∈ use (fin v), aeval z (μ (fin v) ψ) ∈ v.asIdeal ^ up v
  infinite : ∀ v : InfinitePlace F, ∀ ψ ∈ use (inf v), v ((aeval z (μ (inf v) ψ) : 𝓞 F) : F) * Real.exp (V v + lam (inf v) * θ) ≤
      v ((aeval z (Λ (inf v)) : 𝓞 F) : F) * Real.exp (mu (inf v) ψ * θ)
  bounded : ∑ v ∈ S, up v * eNNRealLeMetric v + ∑ v : InfinitePlace F, v.mult * |V v| ≤ finrank ℚ F * (k ^ 3 * θ)
  completionE : finrank ℚ F * ((E + 4) * θ) ≤ ∑ v ∈ S, ((up v : ℝ) - valIdL v (aeval z (Λ (fin v)))) * eNNRealLeMetric v + ∑ v : InfinitePlace F, v.mult * V v
/-- 在指定素数处，要求多项式的次数受限，且每一种局部表示均满足给定的子模归属条件。 -/
def UniformlyEncardCond.ClassesCond {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ : Type} (c : UniformlyEncardCond F n k ι κ Φ Ψ) (p : ℕ)
    [Fact p.Prime] (P : ExpSr p n ι) : Prop := P ∈ smDep p _ _ 1 k ∧ ∀ f, InfinitePlaceFinitePlaceCond p n k c.ρ c.w (c.Λ f) (c.μ f) (c.mu f) (c.use f) (c.E + c.lam f) P
/-- 把原始规模 k 扩为 1000k⁴，供无权消失定理使用。 -/ def arithmeticFlat_2 (k : ℕ) : ℕ := 1000 * k ^ 4
/-- 以扩大的规模代入原阈值函数 B，再乘上规模因子并平方。 -/ def arithmeticFlat (B : ℕ → ℕ) (k : ℕ) : ℕ := (100 * arithmeticFlat_2 k * (B (arithmeticFlat_2 k) + 1)) ^ 2
/-- 当高度超过阈值时，要求存在一个大素数和一个维特求值，使指定的 M 可逆而所有合格多项式同时消失。 -/ def NumFieldCardCond_26 (E n a : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype ι] [Fintype κ] [Fintype Φ] [Fintype Ψ] (k : ℕ)
    (c : UniformlyEncardCond F n k ι κ Φ Ψ) (M : 𝓞 F), Fintype.card ι ≤ a → Fintype.card κ ≤ a → Fintype.card Φ ≤ a →
    Fintype.card Ψ ≤ a → a ≤ k → M ≠ 0 → logNorm M ≤ k * c.θ → C k * (1 + Real.log (finrank ℚ F)) ^ E ≤ c.θ →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittVectorSubfieldCarrier p) (u : WittVectorSubfieldCarrier p), IsUnit u ∧ IsUnit (σ M) ∧ k < p ∧
      ∀ P, c.ClassesCond p P → ev (ResGeo.PFC p) (fun _ : ι => n) (fun l => u ^ c.w l * σ (c.z l)) P = 0
/-- 在规模 5a² 上应用给定的消失估计，导出规模 a 的加权版本。 -/ def IdealMvPolyCond_21 : Prop := ∀ (E n a : ℕ) (B : ℕ → ℕ), 0 < n → 3 ≤ a → NumFieldCardCond_8 E n (5 * a ^ 2) B →
  NumFieldCardCond_26 E n a (arithmeticFlat B)
end Arithmetic.Flat
end
end

section -- P.M12165
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 逐步推得条件 ArithCondArith。 -/
theorem orderReductionHypothesesLeTrans (hR : ArithOrderReductionHypotheses) (hCardLeR : ArithOrderReductionHypotheses_3) (hZImpl : ArithZModCond) (hW1Impl : ArithRulesCond) (hD : ArithRulesCond_2)
    (hJpImpl : PrimeCond_15) (h5 : SumCond) (sumCond_5 : SumCond_3) (hE : ArithCond_174) : ArithCondArith := by
  intro F hF T s m hT hτ injRingHom hA hε hN hmN J hJA M hM hMJ
  have hH : OrderHypotheses T s m := ⟨hT, hτ, injRingHom, hA, hε, hN, hmN⟩
  have hJ0Aux : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJA
  obtain ⟨q, hq, hMBd, hq2Aux, hqyImpl⟩ := hF T s m hT hτ injRingHom hA hε hN hmN J hJA M hM hMJ
  have hIdealEqBy : 0 < J := hJpImpl q J hq hJ0Aux hq2Aux
  refine ⟨q, hq, hMBd, hq2Aux, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := hqyImpl y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvPoly, hEx, hU, hMinpolyEq_5, hCardEqLeAddRight, hred⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvPoly, hEx, hU, hMinpolyEq_5, hCardEqLeAddRight, fun y' hy' => ?_⟩
  have h0 := hZImpl T _ J q y e p y' hT hV hy'
  have hrd := hCardLeR T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (hred y' hy')
  have hdpImpl := hD T _ J q y e hT hIdealEqBy hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have hrule := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, hValueNonneg_24, hKBound_4, hlen, hplAux⟩ := hW1Impl T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic.intHt (y r.z f.ϖ) / J * f.g ∧ Arithmetic.intHt (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h1Impl := hdpImpl r hr f hf
    have h2' := hplAux f hf
    refine ⟨mul_nonneg h1Impl.1 h2'.1, ?_⟩
    have := mul_le_mul h1Impl.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨hC0Aux, hC⟩ := h5 r.pl (fun f => Arithmetic.intHt (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, hr2Aux⟩ := hrd r hr
  have ht := sumCond_5 r.pl (fun f => Arithmetic.intHt (y r.z f.ϖ) / J * f.g)
    (fun f => RLat.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' f.P))
    (fun f => RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 hr2Aux hrule
  have he := hE T.k m _ r.γ s.N hk injRingHom hmN hC0Aux hC hValueNonneg_24 hKBound_4
  exact ht.trans (add_le_add le_rfl he)
/-- 由 hIntegrableOnEqBy 推出 ArithCondArith。 -/
theorem arithmeticAux_231 (h1a : ArithOrderReductionHypotheses_7) (h1b : ArithRulesCond_3) (h2aImpl : ArithOrderReductionHypotheses_5) (h2b : ArithOrderReductionHypotheses_4) (h2Aux_4 : ArithOrderReductionHypotheses_6) (h2Aux_3 : ArithLatticeCond_3)
    (h2Aux_5 : ArithLatticeCond) (h2f : ArithLatticeCond_2) (h3a : ArithRelativeInequalityAt) (h3bImpl : ArithCond_169) (lamAux_86 : ArithOrderReductionHypotheses_8) (lamAux_87 : ArithOrderReductionHypotheses_9) (lamAux_97 : ArithCond_189) (lamAux_94 : ArithPrimeCond_2)
    (lamAux_96 : ArithZModCond) (lamAux_100 : ArithCond_146) (mvPowerSeries_50 : LatticeRelCond) (mvPowerSeries_48 : SumCond_4) (sumCond_6 : SumCond_3) (arithmeticCond_178 : ArithCond_174)
    (hW1Impl : ArithRulesCond) (hD : ArithRulesCond_2) (hJpImpl : PrimeCond_15) (h5 : SumCond) : ArithCondArith := have hIntegrableOnEqBy := h3bImpl h3a
  have hOneEq_19 := lamAux_86 hIntegrableOnEqBy h2aImpl h2Aux_4 h2b h1a h1b hW1Impl
  have hPl := lamAux_87 hIntegrableOnEqBy hOneEq_19 h2b h2Aux_4 h1a h1b hW1Impl h2f
  have isOpenAux_31 := lamAux_100 h1a h2b h2Aux_4 h1b hW1Impl
  orderReductionHypothesesLeTrans (lamAux_97 hPl h3a h2b h2Aux_4 h1a h2Aux_3 h2Aux_5 h1b hW1Impl h2f) (mvPowerSeries_48 lamAux_94 isOpenAux_31 mvPowerSeries_50) lamAux_96 hW1Impl hD hJpImpl h5 sumCond_6 arithmeticCond_178
end Arithmetic.E.AtomRulesTh
end
end

section -- P.M35861
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 用反证法证明条件 Arithmetic.E.ConstantMCondConstantMCond。 -/
theorem arithmeticAux_243 (h1 : ArithRulesCond) (h2 : ArithRulesCond_2) (h3 : PrimeCond_15) (h4 : SumCond_2) (h5 : SumCond)
    (h6Aux : ArithCond_181) (h7 : ArithCond_141) (h8Aux : ArithCond_182) : Arithmetic.E.ConstantMCondConstantMCond := by
  intro valNonneg15 FP hD hP T hT hτ
  have hk : 1 ≤ T.k := hT.card.2.2
  have hPowLeT_2 : T.k + 1 ≤ 20 * T.k ^ 4 := (h7 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, hPolyEq_3, hsN, hSqrtEqSqrtLeSqrt, hs⟩ := hD T.dep T.n (20 * T.k ^ 4) hT.ne hT.dep (by have := hT.card.1; omega)
    (by have := hT.card.2.1; omega)
  obtain ⟨-, injRingHom, isCoprimeAlgebraMap_2, hmN⟩ := h7 T.k (valNonneg15 (20 * T.k ^ 4)) (2 * T.k * valNonneg15 (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN hSqrtEqSqrtLeSqrt
  intro J hJA M hM hMJ
  have hJ1 : ((FP (2 * T.k * valNonneg15 (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := hJA
  have hJ0Aux : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have monicAux_38 : Arithmetic.intHt M ≤ ((2 * T.k * valNonneg15 (20 * T.k ^ 4) : ℕ) : ℝ) * J := hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast injRingHom) hJ0Aux)
  obtain ⟨q, hq, hMBd, hq2Aux, hy⟩ := hP T s (2 * T.k * valNonneg15 (20 * T.k ^ 4)) hT hτ injRingHom isCoprimeAlgebraMap_2 hPolyEq_3 hsN hmN J hJ1 M hM monicAux_38
  have hIdealEqBy : 0 < J := h3 q J hq hJ0Aux hq2Aux
  refine ⟨q, hq, hMBd, hq2Aux, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvPoly, hEx, hU, hMinpolyEq_5, hCardEqLeAddRight, hR⟩ := hy y e hV
  obtain ⟨hkN, hPowBd4, hkp, hDifferentiableOnEqPullIff⟩ :=
    h8Aux T.k (valNonneg15 (20 * T.k ^ 4)) (2 * T.k * valNonneg15 (20 * T.k ^ 4)) p s.N σ hk rfl hSqrtEqSqrtLeSqrt hsN hMinpolyEq_5 hCardEqLeAddRight
  refine ⟨p, hp, s.N * σ, hHkillMvPoly, hkp, hkN, hPowBd4, fun y' hy' => ?_⟩
  obtain ⟨hAlgNeZero, hDepHalfPos⟩ := hs p W ζ σ E y' hEx hU hDifferentiableOnEqPullIff hCardEqLeAddRight
  have injectiveAlgebraMap_26 := hR y' hy'
  have hdpImpl := h2 T _ J q y e hT hIdealEqBy hV
  intro r hr
  obtain ⟨hS, hK, hPowEqBy_9, hValueNonneg_24, hKBound_4, hlen, hplAux⟩ := h1 T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic.intHt (y r.z f.ϖ) / J * f.g ∧ Arithmetic.intHt (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h1Impl := hdpImpl r hr f hf
    have h2' := hplAux f hf
    refine ⟨mul_nonneg h1Impl.1 h2'.1, ?_⟩
    have := mul_le_mul h1Impl.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨hC0Aux, hC⟩ := h5 r.pl (fun f => Arithmetic.intHt (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have hErrBd := h6Aux T.k (valNonneg15 (20 * T.k ^ 4)) (2 * T.k * valNonneg15 (20 * T.k ^ 4)) _ r.γ _ hk rfl hAlgNeZero hC0Aux hC hValueNonneg_24 hKBound_4
  have hRelDepEq : 0 < G.relDep s ζ E σ := by
    by_contra h
    push_neg at h
    have : (valNonneg15 (20 * T.k ^ 4) : ℝ) * G.relDep s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hPowEqBy_10 : saMvP2 r.S = 1 := rfl
  have ht := h4 r.pl (fun f => Arithmetic.intHt (y r.z f.ϖ) / J * f.g)
    (fun f => RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' f.P))
    (fun f => RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => Arithmetic.comapA p T.dep (s.N * σ) y' r.S f.P)
    (fun f => Arithmetic.comapA p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' (r.K T.o)))
    (Arithmetic.comapA p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.relDep s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * valNonneg15 (20 * T.k ^ 4) : ℕ) : ℝ)) hRelDepEq (by positivity) (fun f hf => (hc f hf).1)
    (hDepHalfPos _ _ hS hK (by rw [hPowEqBy_10]; omega))
    (fun f hf => ⟨hDepHalfPos _ _ hS (hplAux f hf).2.2.1 (by have := (hplAux f hf).2.2.2.1; rw [hPowEqBy_10]; omega),
      hDepHalfPos _ _ hS (hplAux f hf).2.2.2.2 (by rw [hPowEqBy_10]; show 1 + 1 ≤ _; omega)⟩)
    (injectiveAlgebraMap_26 r hr)
  exact ht.trans (add_le_add le_rfl hErrBd)
end Arithmetic.E.AtomRulesTh
end

section -- P.M81235
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
variable {T : Arithmetic.FinRules} {s : UFRep} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
/-- 化简后得到 L.ixA r f S S' ≤ 0。 -/ private theorem RelativeAr.valueNonpos_33 (L : RelativeAr T s m dp w ε) {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) {S S' : L.𝔏} (h : S ≤ S') : L.ixA r f S S' ≤ 0 := by
  have h0 : RLat.rel S S' = 0 := by simp [RLat.rel, inf_eq_left.mpr h]
  simpa [h0] using L.finBd2 r hr f hf S S'
/-- 用多项式估计证明条件 ArithOrderReductionHypotheses_8。 -/ theorem eqZeroOrPosAbsurd_2 : ArithOrderReductionHypotheses_8 := by
  intro hIntegrableOnEqBy _ boundedDegreeGBound argument2 atomAux_2 atomAux_3 ihxAux_4 T s m dp w ε L hH hε hw r hr f hf
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h' := hH.subsetAdjoinInlMem
      simp [h] at h'
      exact absurd h' (by norm_num)
    · exact h
  have hOneEq_26 : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : sm6 (RelativeAt T) := G.UFRep.M T.dep s (V := Pt T)
  set O : sm6 (RelativeAt T) := G.UFRep.psIdl T.dep s (V := Pt T)
  set Y : sm6 (RelativeAt T) := .atom (G.UFRep.opTgt T.dep s ((r.z, true) : Pt T) {f.ϖ} r.θ)
  set Y' : sm6 (RelativeAt T) := .atom (G.UFRep.opTgt T.dep s (0 : Pt T) {f.ϖ} (f.g + r.θ))
  have hAZ : ((M ⊓ Y) ⊔ O).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T (some r.z) a) :=
    boundedDegreeGBound T s m hH r.z {f.ϖ} r.θ ((ihxAux_4 T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have hAO : ((M ⊓ Y') ⊔ O).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T none a) :=
    argument2 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨((atomAux_3 T hH.wf r hr).2 f hf).2, hH.wf.zero⟩
  have sZ : saMvP2 (M ⊓ Y) + saMvP2 O ≤ w := by
    have h : saMvP2 (M ⊓ Y) + saMvP2 O ≤ 7 * m ^ 2 * 1 := atomAux_2 T s m hH true (.atom (.t r.z {f.ϖ} r.θ))
    linarith
  have overSpec_2 : saMvP2 M + saMvP2 Y' ≤ w := by
    have h : saMvP2 M + saMvP2 Y' + saMvP2 O ≤ 7 * m ^ 2 * 1 := atomAux_2 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    linarith
  have cardBound_14 := hIntegrableOnEqBy T s m dp w ε L hε (some r.z) (M ⊓ Y) O hAZ.1 hAZ.2 sZ
  have cardBound_43 := hIntegrableOnEqBy T s m dp w ε L hε none M Y' hAO.1.1 hAO.1.2 overSpec_2
  have con : L.ixA r f (Y.eval L.val) (Y'.eval L.val) ≤ ε := L.con r hr f hf
  have split := L.valLeAdd2 r hr f hf (M ⊓ Y) O (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have meet := L.valLeAdd r hr f hf M Y' (M.eval L.val ⊓ Y.eval L.val)
  have submodMemSupRightMem := L.addBd25 r hr f hf (M.eval L.val ⊓ Y.eval L.val) (M.eval L.val ⊓ Y'.eval L.val)
    (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have mulEqZero_8 := L.addBd25 r hr f hf (M.eval L.val ⊓ Y.eval L.val) (Y.eval L.val) (Y'.eval L.val)
  have h1 := L.valueNonpos_33 hr hf
    (le_sup_right : O.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h2 := L.valueNonpos_33 hr hf
    (le_sup_left : M.eval L.val ⊓ Y'.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h3 := L.valueNonpos_33 hr hf (inf_le_left : M.eval L.val ⊓ Y.eval L.val ≤ M.eval L.val)
  have h4 := L.valueNonpos_33 hr hf (inf_le_right : M.eval L.val ⊓ Y.eval L.val ≤ Y.eval L.val)
  simp only [sm6.eval20, sm6.eval23] at cardBound_14 cardBound_43 split meet
  have hLeTransEq_51 : ε ≤ w * ε := by nlinarith
  show L.ixA r f (M.eval L.val ⊓ Y.eval L.val ⊔ O.eval L.val) (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val) ≤ 7 * w * ε
  linarith
end Arithmetic.E.AtomRulesTh
end
end

section -- P.M24715
namespace Arithmetic.E.AtomRulesTh
open APF
/-- 用反证法证明条件 ArithCond_181。 -/ theorem eqZeroOrPos : ArithCond_181 := by
  intro k F m C γ l₀ hk hm depAux_134 hC0Aux hC hValueNonneg_24 hγ
  subst hm
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hKpAux : (0:ℝ) < k := by linarith
  have hK0 : (k:ℝ) ≠ 0 := ne_of_gt hKpAux
  have hFactorialEqFactorialPos : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at depAux_134
    · exact h0
  have hF : (1:ℝ) ≤ F := by exact_mod_cast hFactorialEqFactorialPos
  have hl : 0 < l₀ := by
    by_contra hl; push_neg at hl
    nlinarith
  push_cast
  have habs : |C - γ| ≤ 3 * (k:ℝ) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hX : |C - γ| + 2 * C ≤ 9 * (k:ℝ) ^ 2 := by nlinarith
  have subgroupAux_124 : (k:ℝ) ^ 3 ≤ (k:ℝ) ^ 4 := by nlinarith [pow_nonneg hKpAux.le 3]
  have h1 : (|C - γ| + 2 * C) * (1 / (20 * (k:ℝ) ^ 4)) ≤ 1 / (2 * k) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hX (show (0:ℝ) ≤ 2 * k by linarith)]
  have h2 : 1 / (2 * (k:ℝ) * F) / l₀ ≤ 1 / (2 * k) := by
    rw [div_div]
    apply one_div_le_one_div_of_le (by linarith)
    nlinarith
  have h3 : 1 / (2 * (k:ℝ)) + 1 / (2 * k) = 1 / k := by
    rw [← add_div]; rw [div_eq_div_iff (by linarith) hK0]; ring
  linarith
/-- 用多项式估计证明条件 ArithCond_141。 -/ theorem eqZeroOrPosLeSelfPow : ArithCond_141 := by
  intro k F m A spanList hk hm hA hs hFs
  have hFactorialEqFactorialPos : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at hFs
    · exact h0
  subst hm
  have hF : (1:ℝ) ≤ F := by exact_mod_cast hFactorialEqFactorialPos
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [Nat.le_self_pow (by norm_num : (4:ℕ) ≠ 0) k, Nat.one_le_pow 4 k hk]
  · nlinarith
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 * k by linarith) (show (0:ℝ) ≤ F by linarith)]
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 * k by linarith) (show (0:ℝ) ≤ F * spanList by linarith)]
/-- 用反证法证明条件 ArithCond_182。 -/ theorem eqZeroOrPos_2 : ArithCond_182 := by
  intro k F m p spanList σ hk hm hFs hs hσ hp
  have hFactorialEqFactorialPos : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at hFs
    · exact h0
  subst hm
  push_cast at hσ
  have hF : (1:ℝ) ≤ F := by exact_mod_cast hFactorialEqFactorialPos
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hsN : 0 < spanList := by
    by_contra h; push_neg at h; nlinarith
  have hKLeF : (2:ℝ) * k ≤ 2 * k * F := by nlinarith
  have hσ2 : (2:ℝ) ≤ σ := by linarith
  have hSBound_9 : spanList * (2 * k * F) ≤ spanList * σ := mul_le_mul_of_nonneg_left hσ hsN.le
  have hk1Aux : (k:ℝ) ≤ spanList * σ := by
    nlinarith [mul_le_mul_of_nonneg_left hFs (show (0:ℝ) ≤ 2 * k by linarith)]
  have hle : spanList * σ ≤ σ := by nlinarith
  refine ⟨hk1Aux, ?_, ?_, ?_⟩
  · have := pow_le_pow_left₀ (by linarith) hle 3
    linarith
  · have h3 : σ ≤ σ ^ 3 := by nlinarith [mul_nonneg (show (0:ℝ) ≤ σ by linarith) (show (0:ℝ) ≤ σ - 1 by linarith)]
    have : (k:ℝ) < p := by linarith
    exact_mod_cast this
  · nlinarith
end Arithmetic.E.AtomRulesTh
end

section -- P.M75054
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 用归纳法证明条件 ArithRelativeInequalityAt。 -/ theorem atomSup : ArithRelativeInequalityAt := by
  intro T s m dp w ε L v x hx hw
  -- 对 x 作归纳，分别处理初始情形与归纳步骤。
  induction x with
  | atom a =>
    have h := L.valuationPrimesMulVecLin v a hx.1 hx.2
    show -((3 * ((1 : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (L.val a)
    push_cast
    linarith
  | sup x y ih ih' =>
    have hxy : x.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) ∧ y.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) := hx
    have hw' : saMvP2 x + saMvP2 y ≤ w := hw
    have hok : (sm6.inf x y).ForAllA (RelativeAt.SrLam T m) := (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.ForAllA (RelativeAt.SrLam T m) ∧ y.ForAllA (RelativeAt.SrLam T m))
    have ht : L.Ψ v (x.eval L.val ⊓ y.eval L.val) ≤ ε := L.top v (sm6.inf x y) hok hw'
    have hs := L.fromColsBound v x y
    have inl59 := L.hEvalNonneg x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((saMvP2 x + saMvP2 y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊔ y.eval L.val)
    push_cast
    linarith
  | inf x y ih ih' =>
    have hxy : x.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) ∧ y.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) := hx
    have hw' : saMvP2 x + saMvP2 y ≤ w := hw
    have hok : (sm6.sup x y).ForAllA (RelativeAt.SrLam T m) := (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.ForAllA (RelativeAt.SrLam T m) ∧ y.ForAllA (RelativeAt.SrLam T m))
    have ht : L.Ψ v (x.eval L.val ⊔ y.eval L.val) ≤ ε := L.top v (sm6.sup x y) hok hw'
    have hs := L.fromColsBound v x y
    have inl59 := L.hEvalNonneg x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((saMvP2 x + saMvP2 y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊓ y.eval L.val)
    push_cast
    linarith
/-- 用多项式估计证明条件 ArithCond_169。 -/ theorem hxSubmod : ArithCond_169 := by
  intro hT T s m dp w ε L hε v x x' hx hx' hw
  have hok : ∀ y : sm6 (RelativeAt T), y.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) → y.ForAllA (RelativeAt.SrLam T m) :=
    fun y hy => hy.mono fun _ h => h.1
  have hsup : L.Ψ v (x.eval L.val ⊔ x'.eval L.val) ≤ ε :=
    L.top v (sm6.sup x x') (⟨hok x hx, hok x' hx'⟩ : x.ForAllA (RelativeAt.SrLam T m) ∧ x'.ForAllA (RelativeAt.SrLam T m)) hw
  have hinf : L.Ψ v (x.eval L.val ⊓ x'.eval L.val) ≤ ε :=
    L.top v (sm6.inf x x') (⟨hok x hx, hok x' hx'⟩ : x.ForAllA (RelativeAt.SrLam T m) ∧ x'.ForAllA (RelativeAt.SrLam T m)) hw
  have hs := L.fromColsBound v x x'
  have h1 := hT T s m dp w ε L v x hx (by omega)
  have h2 := hT T s m dp w ε L v x' hx' (by omega)
  have hcast : ((saMvP2 x : ℝ) + (saMvP2 x' : ℝ)) * ε ≤ (w : ℝ) * ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  nlinarith
end Arithmetic.E.AtomRulesTh.WinWt
end

section -- P.M43995
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 化简后得到 RLat.rel a b = 0。 -/ private theorem relEqZero_4 {𝔏 : Type} [Lattice 𝔏] [RLat 𝔏] {a b : 𝔏} (hab : a ≤ b) : RLat.rel a b = 0 := by
  simp [RLat.rel, inf_eq_left.mpr hab]
/-- 逐步推得条件 ArithOrderReductionHypotheses_9。 -/ theorem unfoldAtom : ArithOrderReductionHypotheses_9 := by
  unfold ArithOrderReductionHypotheses_9 ArithOrderReductionHypotheses_10
  intro hIntegrableOnEqBy hOneEq_19 ep3 _ atomAux_2 hRS hW ruleAux_2 T s m dp w ε L hH hε hw r hr f hf
  set S := L.ev T true r.S
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set aevalMemSubmod_2 := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, hRuleUnfold⟩ := hRS T hH.wf r hr
  obtain ⟨hMatrixEq_10, hRules_4⟩ := hRuleUnfold f hf
  have hLeRflEq_9 : saMvP2 f.P ≤ T.k := ((hW T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have hRules := ep3 T s m hH f.P hMatrixEq_10
  have hAtomEq := ep3 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨hRules_4, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have htLeRk : saMvP2 (up T s false f.P) + saMvP2 (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := atomAux_2 T s m hH false f.P
    have h2 := atomAux_2 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : saMvP2 (sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)) : sm6 (Arithmetic.IhCases T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * saMvP2 f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (hLeRflEq_9.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * saMvP2 f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.addBd25 r hr f hf S (P ⊓ O) K
  have e2 := L.finBd2 r hr f hf (P ⊓ O) K
  have hValueEq_4 : P ⊓ O ≤ K := (ruleAux_2 T s L.val r).2 f hf
  rw [relEqZero_4 hValueEq_4, mul_zero] at e2
  have e3A := L.valLeAdd r hr f hf (up T s false f.P) (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have e4 := L.addBd25 r hr f hf S aevalMemSubmod_2 O
  have e5 := L.finBd2 r hr f hf S P
  have e6 := L.finBd2 r hr f hf S aevalMemSubmod_2
  have e7A := hOneEq_19 T s m dp w ε L hH hε hw r hr f hf
  have e8 := hIntegrableOnEqBy T s m dp w ε L hε none _ _ hRules hAtomEq htLeRk
  change L.ixA r f S (P ⊓ O) ≤ L.ixA r f S P + L.ixA r f S O + L.io P O at e3A
  change L.io P O ≤ 3 * w * ε at e8
  change L.ixA r f S K ≤ c * (RLat.rel S P + RLat.rel S aevalMemSubmod_2) + 10 * w * ε
  rw [mul_add]
  linarith
end Arithmetic.E.AtomRulesTh
end
end

section -- P.M46294
noncomputable section
namespace Arithmetic.E.AtomRulesTh.ExpBd
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 以 2 * (w * ε) 为上界。 -/
theorem relMulLeMulOfNonnegRight (hVolumeBound : ArithPrimeCond_2) (isOpenAux_31 : ArithOrderReductionHypotheses_2) (injectiveAlgebraMap_27 : LatticeRelCond) {T : Arithmetic.FinRules} {s : UFRep} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : RelativeAr T s m dp w ε) (hH : OrderHypotheses T s m) (hε : 0 ≤ ε)
    (hw : 35 * m ^ 3 ≤ w) {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} (ζ : Ultralimits.BotCases W T.n)
    (σ : ℝ) (E : G.mat2 T.dep → ResGeo.MSS → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (hRed : L.DepAll2 T (unifEqRoot T s) ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : sm6 (Arithmetic.IhCases T.ι T.V)) (h₁ : up T s b u ∈ unifEqRoot T s)
    (h₂ : (up T s b u ⊓ up T s b' u') ∈ unifEqRoot T s) :
    |RLat.rel (L.ev T b u) (L.ev T b' u') - RLat.rel (G.sub4 s ζ E σ y' u) (G.sub4 s ζ E σ y' u')| ≤
      2 * (w * ε) := by
  have frobFp := (isOpenAux_31 T s m hH).1
  have htLeRk : ∀ x ∈ unifEqRoot T s, (saMvP2 x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (frobFp x hx).2 hw) hε
  have e₁ := le_trans (hRed _ h₁) (htLeRk _ h₁)
  have e₂ := le_trans (hRed _ h₂) (htLeRk _ h₂)
  rw [hVolumeBound T s p W ζ σ E y' hy b u, hVolumeBound T s p W ζ σ E y' hy b' u']
  exact le_of_le_of_eq (injectiveAlgebraMap_27 (L.ev T b u) (L.ev T b' u') _ _ (w * ε) (w * ε) e₁ e₂) (two_mul _).symm
/-- 由 hVolumeBound 推出 SumCond_4。 -/ theorem sumCond_4 : SumCond_4 := by
  intro hVolumeBound isOpenAux_31 injectiveAlgebraMap_27 T s m dp w ε L hH hε hw p _ _ W ζ σ E y' hy hRed r hr
  have hmem := (isOpenAux_31 T s m hH).2.2 r hr
  have key := relMulLeMulOfNonnegRight hVolumeBound isOpenAux_31 injectiveAlgebraMap_27 L hH hε hw ζ σ E y' hy hRed
  exact ⟨key _ _ _ _ hmem.1 hmem.2.1, fun f hf =>
    ⟨key _ _ _ _ hmem.1 (hmem.2.2 f hf).1, key _ _ _ _ hmem.1 (hmem.2.2 f hf).2⟩⟩
end Arithmetic.E.AtomRulesTh.ExpBd
end
end

section -- P.M92978
noncomputable section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6 UFRep)
/-- 改写后证明G.UFRep.psIdl的比较关系。 -/ theorem depAux_119 (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏) :
    (G.UFRep.psIdl T.dep s (V := Pt T)).eval val ≤ (G.UFRep.M T.dep s (V := Pt T)).eval val := by
  rw [G.UFRep.psIdl, sm6.eval20]
  exact inf_le_left
/-- 改写后证明G.UFRep.S的比较关系。 -/ theorem depBound_26 (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏)
    (a : Arithmetic.IhCases T.ι (Pt T)) : (G.UFRep.S T.dep s a).eval val ≤ (G.UFRep.M T.dep s (V := Pt T)).eval val := by
  cases a <;>
  · rw [G.UFRep.S, sm6.eval23, sm6.eval20]
    exact sup_le inf_le_left (depAux_119 T s val)
/-- 用归纳法证明条件 ArithLatticeCond_3。 -/ theorem submodEvalEq : ArithLatticeCond_3 := by
  intro T s 𝔏 _ val b x
  rw [up, sm6.evalId8]
  induction x with
  | atom a => exact depBound_26 T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih
/-- 改写后证明G.UFRep.dep7的比较关系。 -/ theorem depAux_97 (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏)
    (β : G.InrD T.dep) : (G.UFRep.dep7 T.dep s β (V := Pt T)).eval val ≤ val ⟨(0 : Pt T), 0, Pi.single β 1, 0⟩ := by
  rw [G.UFRep.dep7, sm6.eval20, sm6.atomE, sm6.atomE]
  exact inf_le_right
/-- 逐步推得条件 ArithLatticeCond。 -/ theorem univDep : ArithLatticeCond := by
  intro T s 𝔏 _ val β
  have hβ : β ∈ (Finset.univ : Finset (G.InrD T.dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold G.UFRep.M
  split
  · next h =>
    rw [h] at hβ
    exact absurd hβ List.not_mem_nil
  · next β₀ l h =>
    rw [h] at hβ
    have hle := (sm6.smIffEval2 val).1
      (le_refl ((sm6.sm118 (G.UFRep.dep7 T.dep s β₀ (V := Pt T)) (l.map (G.UFRep.dep7 T.dep s))).eval val))
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact hle.1.trans (depAux_97 T s val _)
    · exact (hle.2 _ (List.mem_map_of_mem hm)).trans (depAux_97 T s val _)
end Arithmetic.E.AtomRulesTh.WinWt
end
end

section -- P.M54510
namespace Arithmetic.E.AtomRulesTh.WinWt
/-- 给出 (pl.map fun f => c f * (a f + b f)).sum 的上界。 -/ theorem sumBound_247 {α : Type} (c a b a' b' : α → ℝ) (l₀ η : ℝ) :
    ∀ pl : List α, (∀ f ∈ pl, 0 ≤ c f) → (∀ f ∈ pl, |a f - l₀ * a' f| ≤ η * l₀ ∧ |b f - l₀ * b' f| ≤ η * l₀) → (pl.map fun f => c f * (a f + b f)).sum ≤
      l₀ * (pl.map fun f => c f * (a' f + b' f)).sum + 2 * η * l₀ * (pl.map c).sum := by
  intro pl
  induction pl with
  | nil => intro _ _; simp
  | cons x t ih =>
    intro hc hab
    have hcx : 0 ≤ c x := hc x (List.mem_cons_self ..)
    have hx := hab x (List.mem_cons_self ..)
    have ht := ih (fun f hf => hc f (List.mem_cons_of_mem _ hf))
      (fun f hf => hab f (List.mem_cons_of_mem _ hf))
    have ha := (abs_le.mp hx.1).2
    have hb := (abs_le.mp hx.2).2
    have hm : c x * (a x + b x) ≤ c x * (l₀ * (a' x + b' x) + 2 * η * l₀) := mul_le_mul_of_nonneg_left (by linarith) hcx
    simp only [List.map_cons, List.sum_cons]
    nlinarith
/-- 逐步推得条件 SumCond_2。 -/ theorem sumCond_2 : SumCond_2 := by
  intro α pl c a b a' b' γ R D l₀ η e hl hη hc hR hab h1
  have hX := sumBound_247 c a b a' b' l₀ η pl hc hab
  set S := (pl.map c).sum with hS
  set X := (pl.map fun f => c f * (a f + b f)).sum with hDerivativeEq_3
  set Y := (pl.map fun f => c f * (a' f + b' f)).sum with differentiableOnBall_3
  have key : (S - γ) * (l₀ * D - R) ≤ |S - γ| * (η * l₀) := by
    calc (S - γ) * (l₀ * D - R) ≤ |(S - γ) * (l₀ * D - R)| := le_abs_self _
      _ = |S - γ| * |l₀ * D - R| := abs_mul _ _
      _ ≤ |S - γ| * (η * l₀) := mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hR) (abs_nonneg _)
  have he : l₀ * (e / l₀) = e := mul_div_cancel₀ e (ne_of_gt hl)
  have hmainA : l₀ * ((S - γ) * D) ≤ l₀ * (Y + ((|S - γ| + 2 * S) * η + e / l₀)) := by
    rw [mul_add, mul_add, he]
    linarith
  exact le_of_mul_le_mul_left hmainA hl
end Arithmetic.E.AtomRulesTh.WinWt
end

section -- P.M85664
namespace Arithmetic.E.AtomRulesTh
open APF
/-- 证明 Arithmetic.intHt x 非负。 -/ theorem arithmeticNonneg_5 (x : ℤ) : 0 ≤ Arithmetic.intHt x := by
  unfold Arithmetic.intHt
  exact Real.log_nonneg (le_max_left _ _)
/-- 用线性估计证明条件 ArithRulesCond_2。 -/ theorem tauArithNonneg : ArithRulesCond_2 := by
  intro T Q J q y e hOverEqAr hJA hV r hr f hf
  have h := (hV.mvPIffVal r hr).1 f hf
  have ht := (hOverEqAr.tau f.ϖ).2
  have hk : (0:ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have h0 := arithmeticNonneg_5 (y r.z f.ϖ)
  refine ⟨div_nonneg h0 hJA.le, ?_⟩
  rw [div_le_one hJA]
  have h2 : ((T.τ f.ϖ : ℝ) - 1 / (T.k : ℝ)) * J ≤ 2 * J := by
    apply mul_le_mul_of_nonneg_right _ hJA.le
    linarith
  linarith [h.2.2]
/-- 用反证法证明条件 PrimeCond_15。 -/ theorem primeCond : PrimeCond_15 := by
  intro q J hq hJA hle
  by_contra hNeA
  have h0 : J = 0 := le_antisymm (not_lt.mp hNeA) hJA
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  rw [h0] at hle
  have h3 : (2:ℝ) * (0:ℝ) ^ 10 = 0 := by norm_num
  linarith
/-- 用归纳法证明条件 SumCond。 -/ theorem sumCond : SumCond := by
  intro α pl c k b hlen hb hc
  induction pl generalizing k with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact ⟨le_refl 0, mul_nonneg (Nat.cast_nonneg _) hb⟩
  | cons a t ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      have hlen' : t.length ≤ k' := by simp at hlen; omega
      have ih' := ih k' hlen' (fun f hf => hc f (List.mem_cons_of_mem _ hf))
      have ha := hc a (by simp)
      simp only [List.map_cons, List.sum_cons]
      push_cast
      constructor <;> nlinarith [ih'.1, ih'.2, ha.1, ha.2]
end Arithmetic.E.AtomRulesTh
end

section -- P.M28530
namespace Arithmetic.E.MonicCond
/-- 以 4 ^ ((l + b + 1) / 2) - 1 定义此量。 -/ def mBImpl (b l : ℕ) : ℕ := 4 ^ ((l + b + 1) / 2) - 1
/-- 以 (N + 1) * N 定义此量。 -/ def inlA2 (N : ℕ) : ℕ := (N + 1) * N
/-- 以 inlA2^[S] N 定义此量。 -/ def inlAux_14 (S N : ℕ) : ℕ := inlA2^[S] N
/-- 以 6 定义此量。 -/ def boundedDegreeMvPoly_6 : ℕ := 6
/-- 以 22 定义此量。 -/ def mvPolyBound : ℕ := 22
/-- 用和定义 isAdicIdeal2。 -/ def isAdicIdeal2 : ℕ := boundedDegreeMvPoly_6 + 1 + 2 * mvPolyBound
/-- 以 isAdicIdeal2 + 3 定义此量。 -/ def submodAux_50 : ℕ := isAdicIdeal2 + 3
/-- 以 mBImpl boundedDegreeMvPoly_6 l 定义此量。 -/ def inlAux_6 (l : ℕ) : ℕ := mBImpl boundedDegreeMvPoly_6 l
/-- 用乘方定义 inlAux_18。 -/ def inlAux_18 (l : ℕ) : ℕ := inlAux_14 (2 * inlAux_6 l) (2 * (8 * (inlAux_6 l + 1) ^ 2 * (l + (isAdicIdeal2 + 2))))
/-- 由定义直接得到 submodAux_50 = 54。 -/ theorem submodEq_49 : submodAux_50 = 54 := rfl
end Arithmetic.E.MonicCond
end

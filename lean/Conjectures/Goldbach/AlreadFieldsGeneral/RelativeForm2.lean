import Conjectures.Goldbach.AlreadFieldsGeneral.TowerConstants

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

/- P.M40798 -/
/- 逐层比较幂塔中出现的指数。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.submoduleMatrix.RationalPointAux modularCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open AbcStatement (ht)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.V.AlgOfSizeQuotOfSizeCond (specialize SubmDenCond MvPDen MvPolyHomogCond_5)
open Arithmetic.V.EffectiveForm (BddDegA NumberFieldQuotOfSizeCond ChainValid)
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)
/-- 要求该结论。 -/
def NumberFieldCardCond_13 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s y k : ℕ) (J : ℝ),
  card ι + card κ + n + s ≤ y → y ≤ k → 0 < n → (k + 2) ^ G y * logFinrank (G y) F ≤ J →
    ArithAllDegreesFormCond_6 F ι κ n s k ((k + 2) ^ G y) J
/-- 要求所需的ρ存在。 -/
def CardNumberFieldCond_2 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ (k + 2) ^ G (card ι + card κ + n + s) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), logFinrank (G (card ι + card κ + n + s)) F ≤ ρ * J →
    (∀ l, localHeight (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, localHeight ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (normFinrank (z (u j)) / J)) → M ≠ 0 → normFinrank M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittField p), IsUnit (σ M) ∧ k < p ∧
      SubmSubfieldSubfieldCond p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ
/-- 要求所需的ρ存在。 -/
def DenMvPolyCond : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k b a' κ E g Q : ℕ) (r : ℝ),
  card σ ≤ a → 0 < n → n + k + b + a' + κ + E + card γ + card α + card β + card σ ≤ g → BddDegA g den →
  (∀ l, BddDegA g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolyMonData den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ b * normFinrank (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittField p), k < p → IsUnit (s M) →
      aevalEqInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      SubmDenCond p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' b a' κ E k) →
    MvPolyHomogCond_5 κ (r * J) fun i => z (.inl (e i))
/-- 要求所需的ρ存在。 -/
def DenMvPolyCond_2 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k κ g Q : ℕ) (r : ℝ),
  card σ ≤ a → 0 < n → 0 < k → n + k + κ + card γ + card α + card β + card σ ≤ g → BddDegA g den →
  (∀ l, BddDegA g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolyMonData den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ normFinrank (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittField p), k < p → IsUnit (s M) →
      MvPDen p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    MvPolyHomogCond_5 κ (r * J) fun i => z (.inl (e i))
/-- 要求所需的ρ存在。 -/
def IdealMvPolyCond_23 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e g Q : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → n + card σ ≤ a →
    𝒜.CharZeroMvPolyCond_2 I → (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, AevalCond_2 I c → SubfieldMvPolyCond 𝒜 p n k e c) →
    k + e + card γ + card ν + card ζ + card φ ≤ g → EffectiveForm.MatFld.BoundedDegreeCond_2 g 𝒜 → 1 ≤ g * δ → C ≤ g → 1 ≤ (Q + 1) * r →
      ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧ ExplicitInequalitiesCore.NumberFieldInfinitePlaceCond_3 𝒜 I e (G g) δ C r ρ
/-- 要求MvPolyAevalCond_2。 -/
def ModelIsAdmissibleCond_2 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : BinGauss γ s Φ Unit) I (𝒞 : WittVectorData Φ η ψ ζ) (n g Q : ℕ), IsAdmissible g 𝓜 I → 𝒞.CardAbs g → 0 < s → 0 < n → n + s ≤ a →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, AevalCond_2 I c → InjectiveAlgeCond 𝓜 𝒞 p n c g) →
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (v : Φ → F) (u : η → Fˣ) (f₀ : InfinitePlace F → ψ) (f₁ : FinitePlace F → ψ),
    (Q + 2) ^ G g * logFinrank (G g) F ≤ J → (∀ j, (Q + 2) ^ G g * ht (c j) ≤ J) → AevalCond_2 I c →
    TaylorExpansionCore.IsPointAux 𝓜 c t ϑ v → (∀ f, ht (v f) ≤ g * J) → (∀ j, ht (u j : F) ≤ g * J) →
    (∀ (w : InfinitePlace F) i, w (𝒞.evalE2 v u (f₀ w) i) ≤ 1) →
    (∀ (w : FinitePlace F) i, w (𝒞.evalE2 v u (f₁ w) i) ≤ 1) →
    finrank ℚ F * J ≤ g * infinitePlaceMult_2 (𝒞.mvP4 v u) f₀ f₁ → MvPolyAevalCond_2 (G g) (J / (Q + 1)) t
/-- 要求maxConstantFamily。 -/
def ArithRelativeFormCond_16 : Prop := ∀ n b : ℕ, 0 < n → n ≤ b →
  KeepKeep.NumberFieldCardCond_4 (fun F _ _ ι κ _ _ => ArithAllDegreesFormCond_6 F ι κ) (KeepKeep.maxConstantFamily n) n b (KeepKeep.towerConstantsMax_2 n b)
/-- 要求该结论。 -/
def ExplicitInequalitiesCond_3 : Prop := ArithRelativeFormCond_16 → IntermediateFieldSubmMatrixData NumberFieldCardCond_13
/-- 要求两项条件等条件同时成立。 -/
def ExplicitInequalitiesEffectiveForm_5 : Prop := IntermediateFieldSubmMatrixData ExplicitInequalitiesCore.CardNumberFieldCond_3 ∧ IntermediateFieldSubmMatrixData ExplicitInequalitiesCore.PrimeDenCond ∧ IntermediateFieldSubmMatrixData ExplicitInequalitiesCore.CardNumberFieldCond
/-- 要求G'。 -/
def ExplicitInequalitiesEffectiveForm_2 : Prop := NumberFieldLogFinrankCond → ∀ a G G', MatIsSymmCases a G G' → NumberFieldCardCond_13 G → CardNumberFieldCond_2 G'
/-- 要求DenMvPolyCond。 -/
def ExplicitInequalitiesEffectiveForm_3 : Prop := NumberFieldLogFinrankCond → NumberFieldCond_5 → ∀ a G G', MatIsSymmCases a G G' → (∀ b Q, G (b + Q) ≤ (Q + 2) ^ G b) →
  CardNumberFieldCond_2 G → ExplicitInequalitiesCore.PrimeDenCond G → ExplicitInequalitiesCore.CardNumberFieldCond_3 G → EffectiveForm.MatFld.MvPolyBoundedDegreeCond_2 G → DenMvPolyCond a G'
/-- 要求DenMvPolyCond_2。 -/
def EffectiveFormExplicitInequalities : Prop := NumberFieldLogFinrankCond → ∀ a G G', MatIsSymmCases a G G' → EffectiveForm.MatFld.PrimeCharPCond_23 G →
  EffectiveForm.MatFld.MvPolyBoundedDegreeCond_2 G → DenMvPolyCond a G → DenMvPolyCond_2 a G'
/-- 要求IdealMvPolyCond_23。 -/
def ExplicitInequalitiesEffectiveForm : Prop := NumberFieldLogFinrankCond → NumberFieldAbcStatementCond → ∀ a G G', MatIsSymmCases a G G' → DenMvPolyCond_2 a G →
  ExplicitInequalitiesCore.CardNumberFieldCond G → EffectiveForm.MatFld.NatDegreeCardCond G → DenCofCond_2 G → EffectiveForm.MatFld.MvPolyBoundedDegreeCond_2 G → NumberFieldQuotOfSizeCond G →
  IdealMvPolyCond_23 a G' (· = 1)
/-- 要求IdealMvPolyCond_23。 -/
def ExplicitInequalitiesEffectiveForm_4 : Prop := NumberFieldLogFinrankCond → ExplicitInequalitiesCore.IdealMvPolyCond_9 → ∀ a G G', MatIsSymmCases a G G' → EffectiveForm.MatFld.MvPolyBoundedDegreeCond_5 G →
  EffectiveForm.MatFld.MvPolyNatDegreeCond G → IdealMvPolyCond_31 a G → IdealMvPolyCond_23 a G (· = 1) → IdealMvPolyCond_23 a G' fun _ => True
/-- 要求G'。 -/
def WittVectorCond_2 : Prop := NumberFieldLogFinrankCond → FinitePlaceCore.NumberFieldInfinitePlaceCond_4 → ∀ a G G', MatIsSymmCases a G G' → ModelIsAdmissibleCond_3 a G →
  ModelPrimeCond G → (IdealMvPolyCond_23 a G fun _ => True) → ModelIsAdmissibleCond_2 a G'
/-- 汇集maxAux_9、field等数据。 -/
structure MaxFieldWideLeafData : Prop where
  maxAux_9 : ExplicitInequalitiesCond_3
  field : ExplicitInequalitiesEffectiveForm_5
  wide : ExplicitInequalitiesEffectiveForm_2
  filter2 : ExplicitInequalitiesEffectiveForm_3
  trueGt : EffectiveFormExplicitInequalities
  mvPolyDistinct : ExplicitInequalitiesEffectiveForm
  cover : ExplicitInequalitiesEffectiveForm_4
  formula : WittVectorCond_2
variable {a} in
/-- 由up推出ChainValid。 -/
theorem bGtLtSuccSelf (s : MaxFieldWideLeafData) (maxAux_9 : ArithRelativeFormCond_16) (logA : NumberFieldLogFinrankCond) (cancel : NumberFieldCond_5)
    (denominator : NumberFieldAbcStatementCond) (lifts : ExplicitInequalitiesCore.IdealMvPolyCond_9) (sizes : FinitePlaceCore.NumberFieldInfinitePlaceCond_4) (bGt : MonotoneCondCond)
    (rankLePow : ArithCond_16) (height : IntermediateFieldSubmMatrixData NumberFieldQuotOfSizeCond) (formallySmoothIsLocalRing : IntermediateFieldSubmMatrixData EffectiveForm.MatFld.MvPolyBoundedDegreeCond_2)
    (numBoundAux : IntermediateFieldSubmMatrixData EffectiveForm.MatFld.PrimeCharPCond_23) (matrixCard : IntermediateFieldSubmMatrixData EffectiveForm.MatFld.NatDegreeCardCond) (input : IntermediateFieldSubmMatrixData DenCofCond_2)
    (weights : IntermediateFieldSubmMatrixData EffectiveForm.MatFld.MvPolyBoundedDegreeCond_5) (base : IntermediateFieldSubmMatrixData EffectiveForm.MatFld.MvPolyNatDegreeCond) (cover : IntermediateFieldSubmMatrixData ModelPrimeCond)
    (descendsCore : IdealMvPolyCond_31 a (degreeError a 5)) (family : ModelIsAdmissibleCond_3 a (degreeError a 6)) :
    ChainValid (degreeError a 7) (ModelIsAdmissibleCond_2 a) := by
  have up : ∀ i, MatIsSymmCases a (degreeError a i) (degreeError a (i + 1)) := fun _ => bGtPowLePowRight bGt (Nat.lt_succ_self _)
  have leaf : ∀ {P}, IntermediateFieldSubmMatrixData P → ∀ j, P (degreeError a (j + 1)) := fun h j => h a _ _ (bGtPowLePowRight bGt j.succ_pos)
  have matEqPlace : ∀ b Q, degreeError a 2 (b + Q) ≤ (Q + 2) ^ degreeError a 2 b := fun b Q => by
    have := rankLePow a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have st := s.filter2 logA cancel a _ _ (up 2) matEqPlace
    (s.wide logA a _ _ (up 1) (leaf (s.maxAux_9 maxAux_9) 0)) (leaf s.field.2.1 1) (leaf s.field.1 1) (leaf formallySmoothIsLocalRing 1)
  have aevalMemSubmodule := s.mvPolyDistinct logA denominator a _ _ (up 4) (s.trueGt logA a _ _ (up 3) (leaf numBoundAux 2) (leaf formallySmoothIsLocalRing 2) st)
    (leaf s.field.2.2 3) (leaf matrixCard 3) (leaf input 3) (leaf formallySmoothIsLocalRing 3) (leaf height 3)
  exact fun _ h => s.formula logA sizes a _ _ (stepEqTop_2 bGt h) family (leaf cover 5)
    (s.cover logA lifts a _ _ (up 5) (leaf weights 4) (leaf base 4) descendsCore aevalMemSubmodule)
end Arithmetic.RelativeForm
end
end

/- P.M04379 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.One modularCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
open Arithmetic.V.TaylorExpansionCore (IsPointAux)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open AbcStatement (ht)
open Fintype (card)
section Defs
variable {F : Type} [Field F] [NumberField F]
/-- 由WithZero.log构造order。 -/
def order (w : FinitePlace F) (x : F) : ℤ := -WithZero.log (w.maximalIdeal.valuation F x)
/-- 要求所需的c存在。 -/
def IdealAbsNormCond {ι : Type} (w : FinitePlace F) (x v : ι → F) : Prop :=
  ∃ c : F, w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ ∀ l, w (v l / x l - c * order w (x l)) ≤ 1
/-- 要求所需的S存在。 -/
def FinitePlaceInfinitePlaceCond {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → F) (V : Matrix σ ι F)
    (G : ℝ) : Prop :=
  ∃ (S : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ),
      (∀ w ∉ S, o w = 0) ∧
    finrank ℚ F * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w ∧ ∀ C : Matrix σ σ F,
        C.det ≠ 0 →
      (∀ w, (∀ a, IdealAbsNormCond w x ((C * V) a)) → o w ≤ -Real.log (w C.det)) ∧
      ∀ w : InfinitePlace F, (∀ a l, w ((C * V) a l / x l) ≤ 1) → o' w ≤ -Real.log (w C.det)
/-- 取heightCore为1 + ∑ k, ht (c k)。 -/
def heightCore {γ : Type} [Fintype γ] (c : γ → F) : ℝ := 1 + ∑ k, ht (c k)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : EliminationChart σ r) (c : 𝓛.γ → F)
/-- 要求和式为零。 -/
def DerivationPderivCond (x v : σ ⊕ Fin r → F) : Prop :=
  ∀ i, ∑ l, evalAt c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0
/-- 汇集ne_zero、zero等数据。 -/
structure RelativeInequalityAt (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) :
    Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, evalAt c x (𝓛.ρ i) = 0
  hAevalNeZero : aeval x (matrixDependent fun i => subst c (𝓛.ρ i)) ≠ 0
  etale : AevalPderivCond (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, DerivationPderivCond 𝓛 c x (V i)
  existsSubmSpan : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  cAux : ∀ k, DerivationPderivCond 𝓛 c x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, evalAt c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0
/-- 要求所需的B存在。 -/
def MatrixIsSymmHermiteHermiteData {s r' : ℕ} {ι : Type} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r') ι F)
    (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)
/-- 要求DerivationPderivCond等条件同时成立。 -/
def SubEqCases {r' : ℕ} (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
    (Λ : ℝ) : Prop :=
  (∀ b, DerivationPderivCond 𝓛 c x (ν b)) ∧ (∀ z : σ → F, ∃ y y', ∀ i, z i =
      (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m : 𝓞 F, m ≠ 0 ∧ localHeight m ≤ Λ ∧ (∀ w : FinitePlace F, MatrixIsSymmHermiteHermiteData x A ν fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, MatrixIsSymmHermiteHermiteData x A ν fun t => w t ≤ Real.exp Λ
/-- 要求所需的γ'存在。 -/
def MatrixCardCond_2 (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (g : ℕ)
    (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) F),
      card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, QuotOfSizeCore g (Sum.elim c' x) (ν b l)) ∧
        SubEqCases 𝓛 c x A ν Λ
/-- 逐点定义arithRelativeForm。 -/
def arithRelativeForm {ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → F) (V : Matrix σ ι F)
    (A : Matrix (Fin s') ι F)
    (ν : Matrix (Fin r') ι F) : PrimeSubfieldCond ι s s' r' F :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩
/-- 用幂运算定义adjIdeal。 -/
def adjIdeal (u : Bool × Bool → Fˣ) (b : Bool) (y : F × F × ℤ × ℤ) : F :=
  y.1 / y.2.1 * (u (false, b) : F) ^ y.2.2.1 * (u (true, b) : F) ^ y.2.2.2
end Defs
/-- 要求所需的u存在。 -/
def NumberFieldMatrixCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ]
    [DecidableEq σ]
  (r r' s K k D W l' : ℕ) (𝓛 : EliminationChart σ r) (c : 𝓛.γ → F) (ε : Fin s ≃ σ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (J Λ : ℝ), 0 < r →
      s + r ≤ K → 0 < k → l' ≤ D →
  D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤ l' → RelativeInequalityAt 𝓛 c x V A → SubEqCases 𝓛 c x A ν Λ →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * (cfAux_2 F + Λ) ≤ J → ∑ l, ht (x l) ≤ K * J →
      FinitePlaceInfinitePlaceCond x V (J / k) →
  let z := arithRelativeForm ε x V A ν
  ∃ (u : Bool × Bool → Fˣ) (infPlace : InfinitePlace F → EtaleCoordinates σ s 𝓛.s r)
      (κ₁ : FinitePlace F → EtaleCoordinates σ s 𝓛.s r),
    (∀ b, ht (u b : F) ≤ (6 * K + 1) * J) ∧ (∀ κ ∈ Set.range infPlace ∪ Set.range κ₁, κ.RegularCore z W) ∧
    (∀ (w : InfinitePlace F) i, w (adjIdeal u (infPlace w).real ((infPlace w).evalE2 z i)) ≤ 1) ∧
    (∀ (w : FinitePlace F) i, w (adjIdeal u (κ₁ w).real ((κ₁ w).evalE2 z i)) ≤ 1) ∧
    finrank ℚ F * J ≤ infinitePlaceMult_2 (fun κ : EtaleCoordinates σ s 𝓛.s r => adjIdeal u κ.real (κ.mvP4 z D W l')) infPlace κ₁
variable (a : ℕ) (G : ℕ → ℕ)
/-- 要求MvPolyAevalCond_2等条件至少一项成立。 -/
def NumberFieldMatrixCond_26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ γ' : Type) [Fintype σ]
    [DecidableEq σ] [Fintype γ']
  (s r r' δ g D W l' : ℕ) (𝓛 : EliminationChart σ r) (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (c' : γ' → F)
  (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (Λ : ℝ), 0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤
      a ^ 3 → 𝓛.CardAbs g →
  card γ' ≤ g → (∀ k, ht (c' k) ≤ Λ) → (∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) →
      RelativeInequalityAt 𝓛 c₀ x V A →
  SubEqCases 𝓛 c₀ x A ν Λ → (∀ b l, QuotOfSizeCore g (Sum.elim c' x) (ν b l)) →
  (MvPolyAevalCond_2 (G g) (G g * (heightCore c₀ + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : BinGauss γ 𝓛.s Φ Unit)
      (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → F) (j : 𝓛.γ → γ) (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (ϑ : F) (v : Φ → F), IsAdmissible (G g) 𝓜 I ∧
        𝒩.classes.CardAbs (G g) ∧
    AevalCond_2 I c ∧ (∀ k, ht (c k) ≤ G g * (heightCore c₀ + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), AevalCond_2 I c'' →
        IsPointAux 𝓜 c'' T Θ v' →
      𝒩.MatPosBits 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    IsPointAux 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧
        (∀ f, ht (v f) ≤ G g * (heightCore c₀ + Λ + ∑ l, ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = arithRelativeForm ε x V A ν ∧
    ∀ κ : EtaleCoordinates σ s 𝓛.s r, κ.RegularCore (arithRelativeForm ε x V A ν) W → κ ∈ Set.range 𝒩.chartA
/-- 要求MvPolyAevalCond_2。 -/
def NumberFieldCardCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ]
    [DecidableEq σ] (r : ℕ) (𝓛 : EliminationChart σ r)
  (c : 𝓛.γ → F) (K k δ l y g Q : ℕ) (x : σ ⊕ Fin r → F) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k →
      card σ + r ≤ K →
  (∀ i, (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.CardAbs g → RelativeInequalityAt 𝓛 c x V A →
      MatrixCardCond_2 𝓛 c x A g Λ →
  (Q + 2) ^ G g * (heightCore c + Λ + logFinrank (G g) F) ≤ J → ∑ l, ht (x l) ≤ K * J →
      FinitePlaceInfinitePlaceCond x V (J / k) →
    MvPolyAevalCond_2 (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))
/-- 要求MvPolyAevalCond_2。 -/
def NumberFieldRelativeInequalityAt : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L Q s r : ℕ)
    (𝓛 : EliminationChart (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K → 𝓛.s = s →
      𝓛.CardAbs (2 ^ 2 ^ L) →
  RelativeInequalityAt 𝓛 c x V A → ((Q + 2) ^ 2 ^ 2 ^ arithOne_2 K k L : ℕ) *
      (heightCore c + logFinrank (2 ^ 2 ^ arithOne_2 K k L) F) ≤ J →
  ∑ l, ht (x l) ≤ K * J → FinitePlaceInfinitePlaceCond x V (J / k) →
      MvPolyAevalCond_2 (2 ^ 2 ^ arithOne_2 K k L) (J / (Q + 1)) (x ∘ .inl)
/-- 要求该结论。 -/
def ArithRelativeFormCond_5 : Prop := NumberFieldFinitePlaceCond_2 → NumberFieldInfinitePlaceCond_13 → NumberFieldMatrixCond_4
/-- 要求G'。 -/
def ArithRelativeFormCond : Prop := PolyBounds → MonotoneCondCond → ∀ a G G', SubIffFam.MatIsSymmCases a G G' → NumberFieldMvPolyCond_7 a G →
    NumberFieldMatrixCond_26 a G'
/-- 要求NumberFieldCardCond。 -/
def ArithRelativeFormCond_7 : Prop := NumberFieldLogFinrankCond → MonotoneCondCond → NumberFieldMatrixCond_4 → ModelIdealCond_8 → ∀ a G G',
    SubIffFam.MatIsSymmCases a G G' →
  NumberFieldMatrixCond_26 a G → ModelIsAdmissibleCond_2 a G → NumberFieldCardCond a G'
/-- 要求该结论。 -/
def ArithRelativeFormCond_3 : Prop := NumberFieldLogFinrankCond → MonotoneCondCond → (∀ a, NumberFieldCardCond a (degreeError a 8)) → NumberFieldRelativeInequalityAt
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open Polynomial NumberField Module Arithmetic.One Arithmetic.AllDegreesForm
open AbcStatement (ht logarithmicRadical)
section Defs
variable (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
/-- 逐点定义lmulCharpoly。 -/
def lmulCharpoly (d : ℕ) (x₀ : F) : Fin d → k := fun i => (Algebra.lmul k F x₀).charpoly.coeff i
/-- 由ht构造intCoeff。 -/
def intCoeff (x₀ : F) : ℝ := ht x₀ - logarithmicRadical x₀ - logRootDiscriminant F
variable {k} {d : ℕ}
/-- 以求和定义val5。 -/
def val5 (x₀ : F) (u : Fin d → k) : F :=
  let μ := rootMultiplicity x₀ ((arithOne_3 (lmulCharpoly k d x₀)).map (algebraMap k F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀
      (derivative (hasseDeriv μ (arithOne_3 (lmulCharpoly k d x₀))))
/-- 要求PowerSeries.coeff等条件同时成立。 -/
def PowerSeriesCoeffCond (t u : Fin d → k) (γ : Fin d → PowerSeries k) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ rangeCoeffSymbols γ, PowerSeries.coeff 0 f = 0 → f = 0
/-- 以求和定义valuationEq_9。 -/
def valuationEq_9 (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ) : k :=
  (∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.aeval t f
/-- 要求所需的γ存在。 -/
def PowerSeriesCoeffCond_3 {σ ι : Type} [Fintype σ] (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → k)
    (v : Matrix σ (Fin d) k) : Prop :=
  ∀ c : σ → k, ∃ γ : Fin d → PowerSeries k, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, MvPolynomial.aeval a (ξ i) = 0 →
        MvPolynomial.aeval γ (ξ i) = 0
/-- 要求所需的m存在。 -/
def AlgebraMapDefsCond (P : FinitePlace F) (w : FinitePlace k) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z, P (algebraMap k F z) = w z ^ m
end Defs
/-- 要求所需的N存在。 -/
def MvPolyEffectiveFormCond : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ factorialAux_3 d ∧
  (∀ i, V.EffectiveForm.BddDegA (factorialAux_3 d) (ξ i)) ∧
      ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (x₀ : F) (s : ℕ) (v : Matrix (Fin s) (Fin d) k), finrank k F = d → x₀ ≠ 0 →
        x₀ ≠ 1 →
    LinearIndependent k v.row → PowerSeriesCoeffCond_3 ξ (lmulCharpoly k d x₀) v →
    FinitePlaceInfinitePlaceCond (fun i : {i // MvPolynomial.aeval (lmulCharpoly k d x₀) (ξ i) ≠ 0} =>
        MvPolynomial.aeval (lmulCharpoly k d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, MvPolynomial.aeval (lmulCharpoly k d x₀)
          (MvPolynomial.pderiv l (ξ i)) * v b l)
      (s * intCoeff x₀ - factorialAux_3 d)
/-- 要求所需的e存在。 -/
def CharZeroIsAlgClosedCond_57 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n q : ℕ) (N : ℝ)
  (ρ : L) (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n →
      g.eval x = 0 → x ≠ 0 →
  (∀ s ∈ rangeCoeff_2 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (powerSeriesCoeff s) ≤ 1) → q.Prime → d < q →
      IsNonarchimedean w →
  w q < 1 → 1 < N → w ρ ≤ 1 →
  (∀ s ∈ rangeCoeff_2 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = N ^ (-e) ∧
      w (powerSeriesCoeff s - ρ * e) < 1) →
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = N ^ (-(e : ℝ)) ∧ w (powerSeriesCoeff x - ρ * e) < 1
/-- 要求所需的η存在。 -/
def NumberFieldCharZeroCond_3 : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Field L]
  [CharZero L] [IsAlgClosed L] [Algebra k L] (d : ℕ) (x₀ : F) (σ : Fin d ≃ (F →ₐ[k] L))
      (u : Fin d → k)
  (γ : Fin d → PowerSeries k), finrank k F = d → PowerSeriesCoeffCond (lmulCharpoly k d x₀) u γ → ∃ η : Fin d →
      PowerSeries L,
    arithOne_3 (fun l => PowerSeries.map (algebraMap k L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (val5 x₀ u)
/-- 要求val5的上界。 -/
def NumberFieldAbsoluteValueCond : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  (w : AbsoluteValue F ℝ) (d : ℕ) (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k),
      finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  PowerSeriesCoeffCond (lmulCharpoly k d x₀) u γ → (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (algebraMap k F (valuationEq_9 (lmulCharpoly k d x₀) u f)) ≤ 1) →
    w (val5 x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (val5 x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 →
          (∀ f ∈ 𝒮, MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 →
        ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (lmulCharpoly k d x₀) f)) = N ^ (-e) ∧
          w (algebraMap k F (valuationEq_9 (lmulCharpoly k d x₀) u f - ρ * e)) < 1) → w x₀ = 1 →
              w (val5 x₀ u) < 1
/-- 要求所需的L存在。 -/
def NumberFieldMatrixCond_8 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) k), finrank k F = d → LinearIndependent k v.row →
      (∀ b, ∃ γ, PowerSeriesCoeffCond (lmulCharpoly k d x₀) (v b) γ) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L) (ψ : Fin s → F →ₐ[k] L),
      (Matrix.of fun b a => ψ a (val5 x₀ (v b))).det ≠ 0 ∧ ∀ C : Matrix (Fin s) (Fin s) k,
        (Matrix.of fun b a => ψ a (val5 x₀ ((C * v) b))).det =
          algebraMap k L C.det * (Matrix.of fun b a => ψ a (val5 x₀ (v b))).det
/-- 要求below等条件同时成立。 -/
def NumberFieldBelowCond : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (ι : K →+* L),
  (∃ (below : FinitePlace L → FinitePlace K) (m : FinitePlace L → ℕ),
      (∀ W, 0 < m W ∧ ∀ z, W (ι z) = below W z ^ m W) ∧
    ∀ w, ∃ s : Finset (FinitePlace L), (∀ W, W ∈ s ↔ below W = w) ∧ finrank ℚ K * ∑ W ∈ s, m W =
        finrank ℚ L) ∧
  ∀ f : InfinitePlace K → ℝ, (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L, W.mult * f (W.comap ι) =
    finrank ℚ L * ∑ w : InfinitePlace K, w.mult * f w
/-- 要求属于Real.log。 -/
def NumberFieldFinitePlaceCond_5 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  (s : Finset (FinitePlace F)) (e : FinitePlace F → ℤ),
  (∀ P ∈ s, ∃ (w : FinitePlace k) (π : k), AlgebraMapDefsCond P w ∧ order w π = 1 ∧
      order P (algebraMap k F π) = e P) →
    ∑ P ∈ s, ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤
        finrank ℚ F * logRootDiscriminant F
/-- 要求对数的上界。 -/
def NumberFieldInfinitePlaceCond_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → y ≠ 1 →
  ∑ w : InfinitePlace F, w.mult * Real.log (min (w y) (w (1 - y))) +
    ∑ᶠ P : FinitePlace F, Real.log (min (P y) (P (1 - y))) ≤ finrank ℚ F * (2 - ht y)
/-- 要求所需的s存在。 -/
def NumberFieldFinrankCond_116 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ) (x₀ : F),
  finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → ∃ (s : Finset (FinitePlace F)) (logA : FinitePlace F → ℝ),
      (∀ P ∉ s, logA P = 0) ∧
    ∑ P ∈ s, logA P ≤ finrank ℚ F * (logarithmicRadical x₀ + logRootDiscriminant F + 10 * (d + 1) ^ 3) ∧
    ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), AlgebraMapDefsCond P w →
      (∀ t : k, ∃ γ, PowerSeriesCoeffCond (lmulCharpoly k d x₀) (t • u) γ) → w c ≤
          Ideal.absNorm w.maximalIdeal.asIdeal →
      (∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
          MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 →
        w (valuationEq_9 (lmulCharpoly k d x₀) u f -
          c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f)) ≤ 1) →
      P (val5 x₀ u) ≤ Real.exp (logA P) * min (P x₀) (P (1 - x₀))
/-- 要求intCoeff。 -/
def NumberFieldMatrixCond_9 : Prop := ∀ (k F ι : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s e : ℕ)
  (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k), finrank k F = d →
      x₀ ≠ 0 → x₀ ≠ 1 →
  LinearIndependent k v.row → (∀ c : Fin s → k, ∃ γ,
      PowerSeriesCoeffCond (lmulCharpoly k d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f ∧
      ∀ b, V b l / x l = valuationEq_9 (lmulCharpoly k d x₀) (v b) f) →
  FinitePlaceInfinitePlaceCond x V (s * intCoeff x₀ - factorialAux_3 d)
/-- 要求该结论。 -/
def ArithRelativeFormCond_13 : Prop := IsDomainAevalCond → CharZeroIsAlgClosedCond_24 → CharZeroIsAlgClosedCond_12 → CharZeroIsAlgClosedCond_57
/-- 要求该结论。 -/
def ArithRelativeFormCond_4 : Prop := MvPolyFactorialCond → CharZeroIsAlgClosedCond_24 → NumberFieldCharZeroCond_3
/-- 要求该结论。 -/
def ArithRelativeFormCond_10 : Prop := MvPolyFactorialCond → NumberFieldCharZeroCond_3 → CharZeroIsAlgClosedCond_19 → CharZeroIsAlgClosedCond_18 →
    CharZeroIsAlgClosedCond_57 → NumberFieldAbsoluteValueCond
/-- 要求该结论。 -/
def ArithRelativeFormCond_9 : Prop := NumberFieldCharZeroCond_3 → NumberFieldMatrixCond_8
/-- 要求该结论。 -/
def ArithRelativeFormCond_12 : Prop := NumberFieldAbsoluteValueCond → NumberFieldFinitePlaceCond_5 → NumberFieldFinrankCond_116
/-- 要求该结论。 -/
def ArithRelativeFormCond_11 : Prop := NumberFieldAbsoluteValueCond → NumberFieldMatrixCond_8 → NumberFieldBelowCond → NumberFieldInfinitePlaceCond_8 → NumberFieldFinrankCond_116 → NumberFieldMatrixCond_9
/-- 要求该结论。 -/
def ArithRelativeFormCond_8 : Prop := MvPolyFactorialCond → NumberFieldMatrixCond_9 → MvPolyEffectiveFormCond
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.One Arithmetic.AllDegreesForm
  Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
open AbcStatement (ht tower)
section Defs
variable {k : Type} [Field k] {d : ℕ} (𝓛 : EliminationChart (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
/-- 要求AevalPderivCond。 -/
def LamAevalCond : Prop := AevalPderivCond (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
/-- 要求两项条件等条件同时成立。 -/
def UnivDerivationCond (v : Matrix (Fin 𝓛.s) (Fin d) k) : Prop :=
  (∀ i j, v i (𝓛.e j) = if i = j then 1 else 0) ∧
  ∀ b, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, evalAt c a (pderiv (.inr l) (𝓛.R i)) * v b l = 0
end Defs
/-- 要求所需的v存在。 -/
def ArithRelativeFormCond_2 : Prop := ∀ (k : Type) [Field k] (d : ℕ) (𝓛 : EliminationChart (Fin d) 0) (c : 𝓛.γ → k)
    (a : Fin d → k),
  LamAevalCond 𝓛 c a → ∃ v, UnivDerivationCond 𝓛 c a v
/-- 要求所需的γ存在。 -/
def MvPolyAevalCond_18 : Prop := ∀ (k ι : Type) [Field k] [Fintype ι] (T : Finset ι)
    (ρ : ι → MvPolynomial ι k) (a u : ι → k),
  AevalPderivCond T ρ a → (∀ i ∉ T, ∑ l, u l * aeval a (pderiv l (ρ i)) = 0) → ∃ γ : ι → PowerSeries k,
    (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧ ∀ i ∉ T,
        aeval γ (ρ i) = 0
/-- 要求所需的renameAux_8存在。 -/
def NumberFieldCardCond_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : EliminationChart (Fin d) 0)
    (c : 𝓛.γ → k) (a : Fin d → k)
  (h : ℝ), 𝓛.CardAbs g → LamAevalCond 𝓛 c a → MvPolyAevalCond_2 g h (a ∘ 𝓛.e) →
      ∃ (renameAux_8 : EliminationChart (Fin d) 0) (c' : renameAux_8.γ → k),
    renameAux_8.CardAbs ((g + 2) ^ (d + 3)) ∧ LamAevalCond renameAux_8 c' a ∧ renameAux_8.s + 1 = 𝓛.s ∧ heightCore c' ≤
        heightCore c + (g + 1) ^ d * h
variable (b : ℕ) (G : ℕ → ℕ)
/-- 要求和式的上界。 -/
def NumberFieldHeightCond_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : EliminationChart (Fin d) 0)
    (c : 𝓛.γ → k) (a : Fin d → k),
  d ≤ b → 𝓛.CardAbs g → LamAevalCond 𝓛 c a → 𝓛.s = 0 → ∑ l, ht (a l) + d < G g * heightCore c
/-- 要求MvPolyAevalCond_2等条件至少一项成立。 -/
def NumberFieldMatrixCond_15 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g N : ℕ)
    (𝓛 : EliminationChart (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), d ≤ b →
      𝓛.CardAbs g → LamAevalCond 𝓛 c a →
  UnivDerivationCond 𝓛 c a v → (∀ i, BddDegA g (ξ i)) → MvPolyAevalCond_2 (G g) (G g * heightCore c) (a ∘ 𝓛.e) ∨
      PowerSeriesCoeffCond_3 ξ a v
/-- 要求所需的r存在。 -/
def NumberFieldMatrixCond_6 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g e N : ℕ) (𝓛 : EliminationChart (Fin d) 0)
    (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), 0 < e → e ≤
      g → 𝓛.CardAbs g →
  LamAevalCond 𝓛 c a → UnivDerivationCond 𝓛 c a v → (∀ i, BddDegA e (ξ i)) → (∀ i, a (𝓛.e i) ≠ 0) →
  ∃ (r : ℕ) (renameAux_8 : EliminationChart (Fin 𝓛.s) r) (c' : renameAux_8.γ → k) (x : Fin 𝓛.s ⊕ Fin r → k) (V : _) (A : _)
    (f : {i // aeval a (ξ i) ≠ 0} → Fin 𝓛.s ⊕ Fin r), 0 < r ∧ 𝓛.s + r ≤ d + N + 1 ∧ renameAux_8.s = 𝓛.s ∧
        renameAux_8.CardAbs (2 * g + 1) ∧
    heightCore c' = heightCore c ∧ RelativeInequalityAt renameAux_8 c' x V A ∧ x ∘ .inl = a ∘ 𝓛.e ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * v j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, BddDegA e P ∧ x l = aeval a P
/-- 要求ht的上界。 -/
def NumberFieldFinrankCond_26 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F), finrank k F = d → ht x₀ ≤ ∑ l, ht (lmulCharpoly k d x₀ l) + d ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin d) ℤ), BddDegA e P → ht (aeval (lmulCharpoly k d x₀) P) ≤
        e * d ^ 2 * (ht x₀ + 1) + e
/-- 要求g'。 -/
def NumberFieldMatrixCond_3 : Prop := ∀ (k σ ι ι' : Type) [Field k] [NumberField k] [Fintype σ] [DecidableEq σ]
    (f : ι → ι') (x : ι' → k)
  (V : Matrix σ ι' k) (g g' : ℝ), g' ≤ g → FinitePlaceInfinitePlaceCond (x ∘ f) (V.submatrix id f) g →
      FinitePlaceInfinitePlaceCond x V g'
/-- 要求MvPolyAevalCond_2。 -/
def NumberFieldFinrankCond_24 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d n L Q : ℕ) (x₀ : F)
  (𝓛 : EliminationChart (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.CardAbs (2 ^ 2 ^ L) →
  LamAevalCond 𝓛 c (lmulCharpoly k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ intCoeff x₀ →
  ((Q + 2) ^ 2 ^ 2 ^ factorialAux_18 d n L : ℕ) * (heightCore c + logFinrank (2 ^ 2 ^ factorialAux_18 d n L) k) ≤ ht x₀ →
  MvPolyAevalCond_2 (2 ^ 2 ^ factorialAux_18 d n L) (ht x₀ / (Q + 1)) (lmulCharpoly k d x₀ ∘ 𝓛.e)
/-- 定义valEqMap的取值规则。 -/
def valEqMap (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => degreeError d 3 (2 ^ 2 ^ L)
  | s + 1, L => (2 * (2 ^ 2 ^ factorialAux_18 d n L + 1) ^ d * valEqMap d n s
                  (factorialAux_18 d n L + d + 3) + 2) ^ 2 ^ 2 ^ factorialAux_18 d n L
/-- 取arithRelativeForm_2为2 * valEqMap d n d (d + n + 2)。 -/
def arithRelativeForm_2 (d n : ℕ) : ℕ := 2 * valEqMap d n d (d + n + 2)
/-- 逐点定义arithRelativeForm_3。 -/
def arithRelativeForm_3 (d n : ℕ) : ℕ := 2 ^ 2 ^ (fun L => factorialAux_18 d n L + d + 3)^[d] (d + n + 2)
/-- 要求该结论。 -/
def LiftCardCondCond : Prop := PrimeCharPCond.CutWt → NumberFieldCardCond_2
/-- 要求G'。 -/
def LangCond_7 : Prop := ∀ b G G', SubIffFam.MatIsSymmCases b G G' → LangCore.NumberFieldPolyCond G → CharZeroMvPolyCond_4 b G →
    NumberFieldHeightCond_2 b G'
/-- 要求G'。 -/
def ArithRelativeFormCond_6 : Prop := MvPolyAevalCond_18 → ∀ b G G', SubIffFam.MatIsSymmCases b G G' → NumberFieldQuotOfSizeCond G →
    CharZeroMvPolyCond_4 b G →
  NumberFieldMatrixCond_15 b G'
/-- 要求该结论。 -/
def AbcRelativeFixedDegreeCond_2 : Prop := NumberFieldLogFinrankCond → MonotoneCondCond → ArithRelativeFormCond_2 →
    (∀ d, NumberFieldMatrixCond_15 d (degreeError d 3)) → NumberFieldMatrixCond_6 →
  NumberFieldFinrankCond_26 → NumberFieldMatrixCond_3 → MvPolyEffectiveFormCond → NumberFieldRelativeInequalityAt → NumberFieldFinrankCond_24
/-- 要求RelativeAt。 -/
def AbcRelativeFixedDegreeCond : Prop := NumberFieldLogFinrankCond → NumberFieldCardCond_2 → (∀ d, NumberFieldHeightCond_2 d (degreeError d 3)) →
    NumberFieldFinrankCond_26 → NumberFieldFinrankCond_24 →
  ∀ d n : ℕ, RelativeAt d n (arithRelativeForm_2 d n) (arithRelativeForm_3 d n)
/-- 要求arithRelativeForm_2的上界。 -/
def TowerFactorialCond : Prop := MonotoneCondCond → ∀ d n : ℕ,
  arithRelativeForm_2 d n ≤ tower 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) ∧
  arithRelativeForm_3 d n ≤ tower 2 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))
end Arithmetic.RelativeForm
end
end

/- P.M41442 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm.BinGauss
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One Arithmetic.V.TaylorExpansionCore
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)
open Arithmetic.VariantsCore.PrAxioms.MatFld
/-- 要求QuotOfSizeCore等条件同时成立。 -/
def MatrixRelativeInequalityAtCond : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : EliminationChart σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F}
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.CardAbs g →
      RelativeInequalityAt 𝓛 c₀ x V A →
  ∀ l, (∀ i, QuotOfSizeCore (arithVariants_2 (card σ + r) g) (Sum.elim c₀ x) (V i l)) ∧
    ∀ k, QuotOfSizeCore (arithVariants_2 (card σ + r) g) (Sum.elim c₀ x) (A k l)
/-- 要求所需的span存在。 -/
def MatrixVecMulCond : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) {F : Type} [Field F]
  (A : Matrix (Fin s') σ F)
  (ν : Matrix (Fin r') σ F), (∀ z : σ → F, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j =>
      Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0
/-- 要求该结论。 -/
def ArithVariantsCond : Prop := PolyBounds → MatrixMvPolyCond_2 → MatrixRelativeInequalityAtCond
/-- 汇集size、degree等数据。 -/
structure MatrixClassesData {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : EliminationChart σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F)
    (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F)
    (nm : Ξ → Φ) : Prop where
  size : 𝓛.CardAbs g
  degree : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : RelativeInequalityAt 𝓛 c₀ x V A
  normal : ∀ b, DerivationPderivCond 𝓛 c₀ x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = arithRelativeForm 𝒩.ε x V A ν
  named : ∀ k φ, evalEqUniv 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (matrixDependent fun i => subst c₀ (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j =>
      if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
    else evalAt c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det
  span : ∃ p, q (nm p) = (Matrix.of fun i j => Sum.elim ((arithRelativeForm 𝒩.ε x V A ν).A (.inl i))
    ((arithRelativeForm 𝒩.ε x V A ν).ν (.inl i)) (𝒩.span j)).det
  chartShiftCond : ∀ f, (𝒩.chartA f).ShiftCond W
  matrixGt : ∀ f, (∃ p, q (nm p) = (𝒩.chartA f).algMap (arithRelativeForm 𝒩.ε x V A ν)) ∧
    ∀ i, ∃ p, q (nm p) = (𝒩.chartA f).mvPolyAux_31 (arithRelativeForm 𝒩.ε x V A ν) i
  classes : ∀ f, (𝒩.classes.β f).1 ∈ Set.range nm ∧ ∀ i μ, 𝒩.classes.z f i = some μ →
      μ.1 ∈ Set.range nm
  addSubgroupAux_4 : ∀ f, IdealSpanCond q (𝒩.chartA f).real (some (𝒩.classes.β f))
      ((𝒩.chartA f).mvP4 (arithRelativeForm 𝒩.ε x V A ν) D W l') ∧
    ∀ i, IdealSpanCond q (𝒩.chartA f).real (𝒩.classes.z f i)
        ((𝒩.chartA f).evalE2 (arithRelativeForm 𝒩.ε x V A ν) i)
/-- 要求name.map等条件同时成立。 -/
def MatrixCond_10 : Prop := PolyBounds →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : EliminationChart σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
  (v : Φ → S),
  MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  MvPolyBoundedDegreeCond_3 (arithVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  (∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  (∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, evalAt c z.x (𝓛.ρ i) = 0 ∧ (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) ∧
    IsUnit (eval z.x (matrixDependent fun i => subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, evalAt c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else evalAt c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det
/-- 要求和式恒等式。 -/
def MatrixCond_11 : Prop := PolyBounds → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : EliminationChart σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  MvPolyBoundedDegreeCond_3 (arithVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      evalAt c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
      (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, evalAt c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det
/-- 要求name.map等条件同时成立。 -/
def MatrixCond_12 : Prop := PolyBounds → EtaleCoordinatesEvalEq →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : EliminationChart σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  MvPolyBoundedDegreeCond_3 (arithVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.chartA f).RegularCore z W ∧ IdealSpanCond v (𝒩.chartA f).real (some (𝒩.classes.β f))
      ((𝒩.chartA f).mvP4 z D W l') ∧
    ∀ i, IdealSpanCond v (𝒩.chartA f).real (𝒩.classes.z f i) ((𝒩.chartA f).evalE2 z i)
/-- 按条件分段定义aevalMatrixDependent。 -/
def aevalMatrixDependent {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : EliminationChart σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (W D l' : ℕ)
    (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set F :=
  let z := arithRelativeForm ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = evalEqUniv z k) ∨ y = aeval x (matrixDependent fun i => subst c₀ (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else evalAt c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : EtaleCoordinates σ s 𝓛.s r, κ.RegularCore z W ∧ (y = κ.algMap z ∨ (∃ i, y = κ.mvPolyAux_31 z i) ∨
      y = (κ.mvP4 z D W l').1 / (κ.mvP4 z D W l').2.1 ∨ ∃ i, y =
          (κ.evalE2 z i).1 / (κ.evalE2 z i).2.1))}
/-- 要求aevalMatrixDependent等条件同时成立。 -/
def MatrixSpanCond : Prop := PolyBounds → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ']
    (s r r' g D W l' : ℕ)
  (𝓛 : EliminationChart σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.CardAbs g → RelativeInequalityAt 𝓛 c₀ x V A → r' ≤ card σ →
  (∀ b l, QuotOfSizeCore g (Sum.elim c' x) (ν b l)) →
  let P := aevalMatrixDependent 𝓛 c₀ ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ arithVariants_5 (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, QuotOfSizeCore (arithVariants_4 (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y
/-- 要求BddDegA等条件同时成立。 -/
def RelativeInequalityAtBoundedDegree : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : EliminationChart σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (c' : γ' → F)
  (x : σ ⊕ Fin r → F) V A, 𝓛.CardAbs g → RelativeInequalityAt 𝓛 c₀ x V A → (∀ i, BddDegA g (mvPolyAux_104 𝓛 γ' i)) ∧
    AevalPderivCond (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => subst (Sum.elim c₀ c') (mvPolyAux_104 𝓛 γ' i)) x
/-- 要求MatPosBits。 -/
def ModelIdealCond_7 : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : EliminationChart σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (𝓜 : BinGauss γ 𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → F) (matrixMvPoly : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F)
  (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), AevalCondIsUnitCond 𝓜 I → q ∘ co = x →
  MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, BddDegA e (num f) ∧ BddDegA e (den f) ∧ evalAt (Sum.elim c₀ c') x (den f) ≠ 0 ∧
    evalAt (Sum.elim c₀ c') x (den f) * q (sym f) = evalAt (Sum.elim c₀ c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), AevalCond_2 I c →
      IsPointAux 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (evalAt (c ∘ matrixMvPoly) (v ∘ co) (den f)) ∧
      v (sym f) * evalAt (c ∘ matrixMvPoly) (v ∘ co) (den f) = evalAt (c ∘ matrixMvPoly) (v ∘ co) (num f)) →
    (∀ h, BddDegA (2 * (arithVariants (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      evalAt (Sum.elim c₀ c') x h = 0 → evalAt (c ∘ matrixMvPoly) (v ∘ co) h = 0) →
    𝒩.MatPosBits 𝓛 δ D W l' (c ∘ matrixMvPoly ∘ Sum.inl) T v
/-- 要求MatrixSpanCond。 -/
def MatrixCondCond_3 : Prop := MatrixRelativeInequalityAtCond → MvPolyQuotOfSizeCond → EtaleCoordinatesEvalEq → EtaleCoordinatesCardCond_2 →
    EtaleCoordinatesShiftCond →
  MatrixSpanCond
/-- 要求ModelIdealCond_7。 -/
def MatrixCondCond_4 : Prop := PolyBounds → NumDenCond → MatrixCond_10 → MatrixCond_11 → MatrixCond_12 →
    EtaleCoordinatesEvalEq →
  ModelIdealCond_7
/-- 要求该结论。 -/
def ArithVariantsCond_2 : Prop := RelativeInequalityAtBoundedDegree → MatrixSpanCond → MatrixVecMulCond → EtaleCoordinatesShiftCond →
    ModelIdealCond_7 → ArithVariantsCond_3 →
  ArithRelativeFormCond
end Arithmetic.RelativeForm.BinGauss
end
noncomputable section
namespace Arithmetic.RelativeForm.BinGauss
open Arithmetic.VariantsCore.PrAxioms.MatFld
variable {F : Type} [Field F]
namespace MatrixVecMulCond
/-- 逐点定义mvPIffEval。 -/
def mvPIffEval {σ : Type} {s' r' : ℕ} (A : Matrix (Fin s') σ F) (ν : Matrix (Fin r') σ F) :
    Fin s' ⊕ Fin r' → σ → F :=
  Sum.elim (fun a => A a) (fun b => ν b)
/-- 改写后证明Submodule.span恒等式。 -/
theorem submEqTop_7 {σ : Type} [Fintype σ] {s' r' : ℕ} (A : Matrix (Fin s') σ F)
    (ν : Matrix (Fin r') σ F) (h : ∀ z : σ → F, ∃ y y', z =
        Matrix.vecMul y A + Matrix.vecMul y' ν) :
    Submodule.span F (Set.range (mvPIffEval A ν)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨y, y', rfl⟩ := h z
  refine Submodule.add_mem _ ?_ ?_
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr b, rfl⟩)
end MatrixVecMulCond
open MatrixVecMulCond in
/-- 逐点验证MatrixVecMulCond。 -/
theorem hspanExistsLinearIndependent : MatrixVecMulCond := by
  intro σ _ _ s' r' F _ A ν h
  obtain ⟨κ, a, -, hspanA, hli⟩ := exists_linearIndependent' F (mvPIffEval A ν)
  have htop : ⊤ ≤ Submodule.span F (Set.range (mvPIffEval A ν ∘ a)) := by
    rw [hspanA, submEqTop_7 A ν h]
  let e : σ ≃ κ := (Pi.basisFun F σ).indexEquiv (Module.Basis.mk hli htop)
  refine ⟨a ∘ e, ?_⟩
  have hcol : LinearIndependent F
      (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col := by
    have : (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col =
        (mvPIffEval A ν ∘ a) ∘ e := by
      funext j i
      simp only [Matrix.col_apply, Matrix.of_apply, Function.comp_apply, mvPIffEval]
      cases a (e j) <;> rfl
    rw [this]
    exact hli.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_cols_iff_isUnit.1 hcol) |>.ne_zero
end Arithmetic.RelativeForm.BinGauss
end
noncomputable section
namespace Arithmetic.RelativeForm.BinGauss
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.One
open Fintype (card)
open Arithmetic.VariantsCore.PrAxioms.MatFld
variable {F : Type} [Field F]
namespace MatrixCond_12
/-- 由hB推出BddDegA。 -/
private theorem boundedDegree (hB : PolyBounds) {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ}
    (h : g ≤ g')
    (hP : BddDegA g P) : BddDegA g' P :=
  (hB τ τ g g' P P).1 h hP
/-- 由hB推出BddDegA。 -/
private theorem boundedDegreeMvPoly (hB : PolyBounds) {τ : Type} (i : τ) :
    BddDegA 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ τ 0 0 0 0).2.2.1 i
/-- 化简后证明BddDegA。 -/
private theorem boundedDegreeMvPoly_2 (hB : PolyBounds) {τ : Type} (g : ℕ) :
    BddDegA g (1 : MvPolynomial τ ℤ) := by
  have h := (hB τ τ g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  rwa [C_1] at h
/-- 由hB推出BddDegA。 -/
private theorem boundedDegreeMvPoly_3 (hB : PolyBounds) {τ : Type} (g : ℕ) :
    BddDegA g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1
/-- 由定义得evalEqUniv恒等式。 -/
private theorem matrixCondEq {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : PrimeSubfieldCond ι s s' r' S)
    (k : ArHyperbolicCarrier ι s s' r') : evalEqUniv (z.map f) k = f (evalEqUniv z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl
/-- 化简后证明求值恒等式。 -/
private theorem aevalAux_14 {ι S : Type} [CommRing S] {s s' r' : ℕ} (z : PrimeSubfieldCond ι s s' r' S) :
    (mvPolyAux_83 ι s s' r').map (aeval (R := ℤ) (evalEqUniv z)).toRingHom = z := by
  cases z
  simp [PrimeSubfieldCond.map, mvPolyAux_83, evalEqUniv]
/-- 改写后证明κ.mvPolyAux_31等条件同时成立。 -/
private theorem aevalEq_143 (hN : EtaleCoordinatesEvalEq) {σ : Type} [Fintype σ] [DecidableEq σ]
    {s s' r r' : ℕ}
    (κ : EtaleCoordinates σ s s' r) {R : Type} [CommRing R] (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' R) (D W l' : ℕ) :
    (∀ i, κ.mvPolyAux_31 z i = aeval (evalEqUniv z) (κ.mvPolyAux_31 (mvPolyAux_83 (σ ⊕ Fin r) s s' r') i)) ∧
      κ.algMap z = aeval (evalEqUniv z) (κ.algMap (mvPolyAux_83 (σ ⊕ Fin r) s s' r')) ∧
      (∀ i, κ.evalE2 z i = Prod.map (aeval (evalEqUniv z)) (Prod.map (aeval (evalEqUniv z)) id)
        (κ.evalE2 (mvPolyAux_83 (σ ⊕ Fin r) s s' r') i)) ∧
      κ.mvP4 z D W l' = Prod.map (aeval (evalEqUniv z)) (Prod.map (aeval (evalEqUniv z)) id)
        (κ.mvP4 (mvPolyAux_83 (σ ⊕ Fin r) s s' r') D W l') := by
  have h := hN σ s s' r r' D W l' κ _ R (aeval (R := ℤ) (evalEqUniv z)).toRingHom
      (mvPolyAux_83 (σ ⊕ Fin r) s s' r')
  rw [aevalAux_14] at h
  exact h
open scoped Classical in
/-- 按条件分段定义mvPolyAux_338。 -/
def mvPolyAux_338 {ι Φ Ξ γ : Type} {s s' r' : ℕ} (name : PrimeSubfieldCond ι s s' r' (Option Φ)) (nm : Ξ → Φ)
    (k : ArHyperbolicCarrier ι s s' r') : MvPolynomial (γ ⊕ Ξ) ℤ :=
  if h : ∃ p, evalEqUniv name k = some (nm p) then X (.inr h.choose) else 0
/-- 由mvPolyAux_338推出BddDegA。 -/
private theorem boundedDegreeMvPoly_29 (hB : PolyBounds) {ι Φ Ξ γ : Type} {s s' r' : ℕ}
    (name : PrimeSubfieldCond ι s s' r' (Option Φ)) (nm : Ξ → Φ) (k : ArHyperbolicCarrier ι s s' r') :
    BddDegA 1 (mvPolyAux_338 (γ := γ) name nm k) := by
  unfold mvPolyAux_338
  split_ifs
  exacts [boundedDegreeMvPoly hB _, boundedDegreeMvPoly_3 hB 1]
/-- 改写后证明求值恒等式。 -/
private theorem aevalEqName {ι Φ Ξ γ R : Type} [CommRing R] {s s' r' : ℕ}
    (name : PrimeSubfieldCond ι s s' r' (Option Φ))
    (nm : Ξ → Φ) (hRangeMembership_2 : ∀ k φ, evalEqUniv name k = some φ → φ ∈ Set.range nm) (d : γ → R) (u : Φ → R)
    (k : ArHyperbolicCarrier ι s s' r') :
    aeval (Sum.elim d (u ∘ nm)) (mvPolyAux_338 name nm k) = evalEqUniv (name.map fun o => o.elim 0 u) k := by
  rw [matrixCondEq]
  unfold mvPolyAux_338
  split_ifs with h
  · rw [aeval_X]
    exact (congrArg (fun o => Option.elim o 0 u) h.choose_spec).symm
  · cases hk : evalEqUniv name k with
    | none => simp
    | some φ =>
      obtain ⟨p, rfl⟩ := hRangeMembership_2 k φ hk
      exact absurd ⟨p, hk⟩ h
variable {sm25 γ Ξ S : Type} [CommRing S]
/-- 逐点验证求值恒等式。 -/
private theorem aevalEq_15 {R : Type} [CommRing R] (θ : sm25 → MvPolynomial (γ ⊕ Ξ) ℤ)
    (y : γ ⊕ Ξ → R)
    (e : sm25 → R) (h : ∀ k, aeval y (θ k) = e k) (P : MvPolynomial sm25 ℤ) : aeval y (aeval θ P) =
        aeval e P := by
  rw [show aeval θ P = bind₁ θ P from rfl, aeval_bind₁]
  exact congrArg (aeval · P) (funext h)
/-- 由整数约束推出求值恒等式。 -/
private theorem transfer (hB : PolyBounds) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : sm25 → MvPolynomial (γ ⊕ Ξ) ℤ}
    (hθ : ∀ k, BddDegA 1 (θ k)) {y : γ ⊕ Ξ → F} {w : γ ⊕ Ξ → S} (cardAux_136 : MvPolyBoundedDegreeCond_3 G y w)
    {eyA : sm25 → F}
    {vAddRingChar : sm25 → S} (hy : ∀ k, aeval y (θ k) = eyA k) (hw : ∀ k, aeval w (θ k) = vAddRingChar k)
    {P Q : MvPolynomial sm25 ℤ}
    (hP : BddDegA b P) (hQ : BddDegA b Q) (o : Option Ξ)
    (h : aeval eyA Q * o.elim 1 (y ∘ .inr) = aeval eyA P) :
    aeval vAddRingChar Q * o.elim 1 (w ∘ .inr) = aeval vAddRingChar P := by
  have hP' := (hB sm25 (γ ⊕ Ξ) b 1 P P).2.2.2.2.2.2.2.2.2.2.2.1 hP θ hθ
  have hQ' := (hB sm25 (γ ⊕ Ξ) b 1 Q Q).2.2.2.2.2.2.2.2.2.2.2.1 hQ θ hθ
  have ho : BddDegA 1 (o.elim 1 (X ∘ .inr) : MvPolynomial (γ ⊕ Ξ) ℤ) := by
    cases o
    exacts [boundedDegreeMvPoly_2 hB 1, boundedDegreeMvPoly hB _]
  have hE : BddDegA G (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) := by
    have hm := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ Q)
        (o.elim 1 (X ∘ .inr))).2.2.2.2.2.2.1 hQ' ho
    have hn := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ P) 0).2.2.2.2.1 hP'
    have hs := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1 + 1) 1 _ _).2.2.2.2.2.1 hm
      (boundedDegree hB (Nat.le_succ _) hn)
    exact boundedDegree hB (by omega) hs
  have htRank : ∀ {R : Type} [CommRing R] (u : γ ⊕ Ξ → R) (e : sm25 → R), (∀ k, aeval u (θ k) = e k) →
      aeval u (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) =
          aeval e Q * o.elim 1 (u ∘ .inr) - aeval e P := by
    intro R _ u e he
    rw [map_add, map_neg, map_mul, aevalEq_15 θ u e he, aevalEq_15 θ u e he, ← sub_eq_add_neg]
    cases o <;> simp
  have h0 := cardAux_136 _ hE (by rw [htRank y eyA hy, h, sub_self])
  rwa [htRank w vAddRingChar hw, sub_eq_zero] at h0
/-- 改写后证明IdealSpanCond。 -/
private theorem aevalAux_11 (hB : PolyBounds) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : sm25 → MvPolynomial (γ ⊕ Ξ) ℤ} (hθ : ∀ k, BddDegA 1 (θ k)) {y : γ ⊕ Ξ → F} {w : γ ⊕ Ξ → S}
    (cardAux_136 : MvPolyBoundedDegreeCond_3 G y w) {eyA : sm25 → F} {vAddRingChar : sm25 → S} (hy : ∀ k, aeval y (θ k) = eyA k)
    (hw : ∀ k, aeval w (θ k) = vAddRingChar k) {Φ : Type} {q : Φ → F} {v : Φ → S} {nm : Ξ → Φ}
    (hq : ∀ p, y (.inr p) = q (nm p)) (hvAux : ∀ p, w (.inr p) = v (nm p)) (optionLeft2 : Bool)
    (μ : Option (Φ × (Bool × Bool → ℤ))) (hμ : ∀ m, μ = some m → m.1 ∈ Set.range nm)
    (Y : MvPolynomial sm25 ℤ × MvPolynomial sm25 ℤ × ℤ × ℤ) (h₁ : BddDegA b Y.1) (h₂ : BddDegA b Y.2.1)
    (h : IdealSpanCond q optionLeft2 μ (Prod.map (aeval eyA) (Prod.map (aeval eyA) id) Y)) :
    IdealSpanCond v optionLeft2 μ (Prod.map (aeval vAddRingChar) (Prod.map (aeval vAddRingChar) id) Y) := by
  cases μ with
  | none =>
    have h' : aeval eyA Y.1 = 0 := h
    have := transfer hB hG hθ cardAux_136 hy hw h₁ (boundedDegreeMvPoly_3 hB b) none
        (by rw [map_zero, zero_mul, h'])
    show aeval vAddRingChar Y.1 = 0
    rw [← this, map_zero, zero_mul]
  | some m =>
    obtain ⟨p, hp⟩ := hμ m rfl
    obtain ⟨hd, he⟩ := h
    refine ⟨?_, he⟩
    have := transfer hB hG hθ cardAux_136 hy hw h₁ h₂ (some p)
      (by show aeval eyA Y.2.1 * y (.inr p) = _; rw [hq, hp]; exact hd)
    change aeval vAddRingChar Y.2.1 * w (.inr p) = aeval vAddRingChar Y.1 at this
    rwa [hvAux, hp] at this
end MatrixCond_12
open MatrixCond_12 in
/-- 由整数约束推出MatrixCond_12。 -/
theorem hunitCard : MatrixCond_12 := by
  intro hB hN σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c v elimSym_2 cardAux_136 hunit z f
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hl := elimSym_2.chartShiftCond f
  obtain ⟨sumApply, hbase, hNormLeX, hSphereMem⟩ := cardCardCongr hB σ s 𝓛.s r r' D W l' (𝒩.chartA f) hs hl
  have hG : 2 * arithAbelianHeights_6 (card σ + r) W D l' + 2 ≤ arithVariants (card σ + r) g W D l' := by
    unfold arithVariants
    omega
  have hθ := boundedDegreeMvPoly_29 (γ := 𝓛.γ) hB 𝒩.name nm
  have hy := aevalEqName 𝒩.name nm elimSym_2.named c₀ q
  rw [elimSym_2.names] at hy
  have hw := aevalEqName 𝒩.name nm elimSym_2.named c v
  obtain ⟨hAevalEqChart_5, hAevalEqChart_8, hAevalEqChart_7, hAevalEqChart_3⟩ := aevalEq_143 hN (𝒩.chartA f) (arithRelativeForm 𝒩.ε x V A ν) D W l'
  obtain ⟨hAevalEqChart, hAevalEqChart_6, hAevalEqChart_4, hAevalEqChart_2⟩ := aevalEq_143 hN (𝒩.chartA f) z D W l'
  have unit : ∀ P, BddDegA (arithAbelianHeights_6 (card σ + r) W D l') P → ∀ p,
      q (nm p) = aeval (evalEqUniv (arithRelativeForm 𝒩.ε x V A ν)) P → IsUnit (aeval (evalEqUniv z) P) := by
    intro P hP p hp
    have := transfer hB hG hθ cardAux_136 hy hw hP (boundedDegreeMvPoly_2 hB _) (some p)
        (by rw [map_one, one_mul]; exact hp)
    rw [map_one, one_mul] at this
    rw [← this]
    exact hunit _
  refine ⟨⟨hl, ?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := (elimSym_2.matrixGt f).1
    rw [hAevalEqChart_6]
    exact unit _ hbase p (hp.trans hAevalEqChart_8)
  · obtain ⟨p, hp⟩ := (elimSym_2.matrixGt f).2 i
    rw [hAevalEqChart]
    exact unit _ (sumApply i) p (hp.trans (hAevalEqChart_5 i))
  · have h := (elimSym_2.addSubgroupAux_4 f).1
    rw [hAevalEqChart_3] at h
    rw [hAevalEqChart_2]
    exact aevalAux_11 hB hG hθ cardAux_136 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      (fun m hm => by cases hm; exact (elimSym_2.classes f).1) _ hSphereMem.1 hSphereMem.2 h
  · have h := (elimSym_2.addSubgroupAux_4 f).2 i
    rw [hAevalEqChart_7] at h
    rw [hAevalEqChart_4]
    exact aevalAux_11 hB hG hθ cardAux_136 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      ((elimSym_2.classes f).2 i) _ (hNormLeX i).1 (hNormLeX i).2 h
end Arithmetic.RelativeForm.BinGauss
end
end

/- P.M17151 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm.BinGauss
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
open Arithmetic.VariantsCore.PrAxioms.MatFld
variable {F : Type} [Field F]
namespace MatrixCond_10
/-- 由hB推出BddDegA。 -/
theorem boundedDegree (hB : PolyBounds) {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : g ≤ g')
    (hP : BddDegA g P) : BddDegA g' P := (hB ι ι g g' P P).1 h hP
/-- 由hB推出BddDegA。 -/
theorem boundedDegreeMvPoly (hB : PolyBounds) {ι : Type} (i : ι) : BddDegA 1 (X i : MvPolynomial ι ℤ) :=
  (hB ι ι 0 0 0 0).2.2.1 i
/-- 由hB推出BddDegA。 -/
theorem boundedDegreeMvPoly_3 (hB : PolyBounds) {ι : Type} (g : ℕ) : BddDegA g (0 : MvPolynomial ι ℤ) :=
  (hB ι ι g g 0 0).2.1
/-- 化简后证明BddDegA。 -/
theorem boundedDegreeMvPoly_2 (hB : PolyBounds) {ι : Type} (g : ℕ) : BddDegA g (1 : MvPolynomial ι ℤ) := by
  simpa using (hB ι ι g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
/-- 由hB推出BddDegA。 -/
theorem boundedDegree_5 (hB : PolyBounds) {ι : Type} {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : BddDegA g P) :
    BddDegA g (-P) := (hB ι ι g g P P).2.2.2.2.1 hP
/-- 由hB推出BddDegA。 -/
theorem boundedDegree_6 (hB : PolyBounds) {ι : Type} {g : ℕ} {P Q : MvPolynomial ι ℤ}
    (hP : BddDegA g P)
    (hQ : BddDegA g Q) : BddDegA (g + 1) (P + Q) := (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ
/-- 由convert推出BddDegA。 -/
theorem boundedDegreeMvPoly_5 (hB : PolyBounds) {ι : Type} [DecidableEq ι] {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : BddDegA g P) (i : ι) : BddDegA (2 * g) (pderiv i P) := by
  convert (hB ι ι g g P P).2.2.2.2.2.2.2.2.1 hP i
/-- 由hB推出BddDegA。 -/
theorem boundedDegreeRename (hB : PolyBounds) {ι τ : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (f : ι → τ)
    (hP : BddDegA g P) : BddDegA g (rename f P) := (hB ι τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f
/-- 由hB推出BddDegA。 -/
theorem boundedDegreeCard (hB : PolyBounds) {ι τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial ι ℤ)) (h : ∀ i j, BddDegA g (M i j)) :
    BddDegA (card τ * (g + card τ)) M.det := (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h
/-- 由hB推出BddDegA。 -/
theorem boundedDegreeSumAlgEquiv_2 (hB : PolyBounds) {ι τ : Type} {g : ℕ} (R : MvPolynomial (ι ⊕ τ) ℤ)
    (hR : BddDegA g R)
    (a : ι →₀ ℕ) : BddDegA g ((sumAlgEquiv ℤ ι τ R).coeff a) :=
        (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR a
/-- 由整数约束推出arithVariants的上界。 -/
theorem addBound_62 {N g W D l' : ℕ} : g ≤ arithVariants N g W D l' := by
  unfold arithVariants arithVariants_2
  have : g ≤ (N + 1) * (2 * g + N + 2) := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  omega
/-- 由整数约束推出乘积的上界。 -/
theorem addBound_185 {N g W D l' a : ℕ} (ha : a ≤ N) : a * (2 * g + a) + 2 ≤
    arithVariants N g W D l' := by
  unfold arithVariants arithVariants_2
  have : a * (2 * g + a) ≤ (N + 1) * (2 * g + N + 2) := Nat.mul_le_mul (by omega) (by omega)
  omega
/-- 化简后证明evalAt恒等式。 -/
theorem derivationEqAeval {γ ι S : Type} [CommRing S] (c : γ → S) (y : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    evalAt c y P = aeval (Sum.elim c y) P := by
  simp [evalAt, aeval_def, algebraMap_int_eq]
/-- 逐点验证求值恒等式。 -/
theorem aevalElim_3 {γ ι Ξ S : Type} [CommRing S] (pt : ι → Ξ) (a : γ → S) (b : Ξ → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim a b) (rename (Sum.map id pt) P) =
        evalAt a (b ∘ pt) P := by
  have h : Sum.elim a b ∘ Sum.map id pt = Sum.elim a (b ∘ pt) := by
    funext k
    cases k <;> rfl
  rw [aeval_rename, derivationEqAeval, h]
/-- 改写后证明evalAt为零。 -/
theorem transfer {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : PolyBounds) {G : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : MvPolyBoundedDegreeCond_3 G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : BddDegA G P) (h0 : evalAt c₀ (q ∘ pt) P = 0) :
    evalAt c (v ∘ pt) P = 0 := by
  rw [← aevalElim_3]
  exact hI _ (boundedDegreeRename hB _ hP) (by rw [aevalElim_3]; exact h0)
/-- 由整数约束推出evalAt恒等式。 -/
theorem derivationEq_19 {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : PolyBounds) {G B : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : MvPolyBoundedDegreeCond_3 G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : BddDegA B P) (hbasisApply : B + 2 ≤ G) (p : Ξ)
    (hp : q p = evalAt c₀ (q ∘ pt) P) : evalAt c (v ∘ pt) P = v p := by
  have hb : BddDegA (B + 1) (rename (Sum.map id pt) P) :=
    boundedDegreeRename hB _ (boundedDegree hB (by omega) hP)
  have hX : BddDegA (B + 1) (-X (Sum.inr p) : MvPolynomial (γ ⊕ Ξ) ℤ) :=
    boundedDegree_5 hB (boundedDegree hB (by omega) (boundedDegreeMvPoly hB _))
  have h := hI _ (boundedDegree hB hbasisApply (boundedDegree_6 hB hb hX)) (by
    rw [map_add, map_neg, aevalElim_3, aeval_X, Sum.elim_inr, ← hp, add_neg_cancel])
  rw [map_add, map_neg, aevalElim_3, aeval_X, Sum.elim_inr, add_neg_eq_zero] at h
  exact h
/-- 用归纳法证明subst恒等式。 -/
theorem aevalEq_76 {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ) :
    subst c P = map (aeval c).toRingHom (sumAlgEquiv ℤ τ γ (rename Sum.swap P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
/-- 改写后证明系数恒等式。 -/
theorem coeffEqAeval_2 {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ)
    (m : τ →₀ ℕ) :
    (subst c P).coeff m = aeval c ((sumAlgEquiv ℤ τ γ (rename Sum.swap P)).coeff m) := by
  rw [aevalEq_76, coeff_map]
  rfl
/-- 用归纳法证明求值恒等式。 -/
theorem mvPolyEq_31 {γ τ S : Type} [CommRing S] (c : γ → S) (y : τ → S)
    (P : MvPolynomial (γ ⊕ τ) ℤ) :
    eval y (subst c P) = evalAt c y P := by
  rw [derivationEqAeval]
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp
/-- 用归纳法证明pderiv恒等式。 -/
theorem pderivEqAeval_2 {γ τ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq τ] (c : γ → S) (j : τ)
    (P : MvPolynomial (γ ⊕ τ) ℤ) : pderiv j (subst c P) = subst c (pderiv (Sum.inr j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul, pderiv_mul, map_add] at *
    rw [hp]
    rcases k with a | b
    · simp [pderiv_X]
    · by_cases hb : b = j
      · subst hb; simp [pderiv_X]
      · simp [pderiv_X, hb]
/-- 逐点验证求值恒等式。 -/
theorem evalEqDerivation_4 {γ σ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq σ] {r : ℕ}
    (c : γ → S)
    (ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ) (y : σ ⊕ Fin r → S) :
    eval y (matrixDependent fun i => subst c (ρ i)) =
      evalAt c y (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
  have h : (matrixDependent fun i => subst c (ρ i)) =
      subst c (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
    rw [matrixDependent, show subst c (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det =
      (aeval (Sum.elim (fun k => C (c k)) X) :
          MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ →ₐ[ℤ] MvPolynomial (σ ⊕ Fin r) S).toRingHom
        (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det from rfl, RingHom.map_det]
    congr 1
    funext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact pderivEqAeval_2 c (Sum.inr j) (ρ i)
  rw [h, mvPolyEq_31]
/-- 用外延性验证evalAt恒等式。 -/
theorem derivationEqMatrix {γ σ S : Type} [CommRing S] [Fintype σ] [DecidableEq σ] [DecidableEq γ]
    (E : Finset σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (c : γ → S) (y : σ → S) :
    evalAt c y (Matrix.of fun i j => if i ∈ E then (if i = j then 1 else 0) else pderiv (Sum.inr j)
        (R i)).det =
      (Matrix.of fun i j => if i ∈ E then (if i = j then 1 else 0) else evalAt c y
          (pderiv (Sum.inr j) (R i))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp
/-- 改写后证明所需的p存在。 -/
theorem nonempbin {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' δ g W D l' : ℕ}
    {𝓛 : EliminationChart σ r} {c₀ : 𝓛.γ → F}
    {𝒩 : NameKind σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F} {ν : Matrix (Fin r') (σ ⊕ Fin r) F} {q : Φ → F}
    {nm : Ξ → Φ}
    (h : MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm) (l : σ ⊕ Fin r) : ∃ p, 𝒩.name.x l =
        some (nm p) := by
  have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg PrimeSubfieldCond.x h.names) l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hl
    exact absurd hl.symm (h.point.ne_zero l)
  | some φ =>
    obtain ⟨p, rfl⟩ := h.named (.inl l) φ hn
    exact ⟨p, rfl⟩
end MatrixCond_10
open MatrixCond_10 in
/-- 用反证法证明MatrixCond_10。 -/
theorem nameEqName : MatrixCond_10 := by
  intro hB σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c T v h hI hvAux hT z
  classical
  choose pt hptAux using nonempbin h
  have hx : x = (q ∘ nm) ∘ pt := funext fun l => by
    have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg PrimeSubfieldCond.x h.names) l
    rw [hptAux l] at hl
    exact hl.symm
  have hz : z.x = (v ∘ nm) ∘ pt := funext fun l => by
    show (𝒩.name.x l).elim 0 v = _
    rw [hptAux l]
    rfl
  have hG : g ≤ arithVariants (card σ + r) g W D l' := addBound_62
  refine ⟨fun l => ?_, hT, fun i => ⟨?_, ?_⟩, ?_, fun i hi => ?_, ?_⟩
  · rw [hz]
    exact hvAux _
  · rw [hz]
    exact transfer hB hI pt _ (boundedDegree hB hG (h.size.2.2 i))
        (by rw [← hx]; exact h.point.zero i)
  · apply Finset.sup_le
    intro m hm
    by_contra hlt
    have e₀ := coeffEqAeval_2 c₀ (𝓛.ρ i) m
    have e₁ := coeffEqAeval_2 c (𝓛.ρ i) m
    have h0 : aeval c₀ ((sumAlgEquiv ℤ (σ ⊕ Fin r) 𝓛.γ (rename Sum.swap (𝓛.ρ i))).coeff m) = 0 := by
      rw [← e₀]
      by_contra hNeA
      exact hlt (le_trans (le_totalDegree (mem_support_iff.2 hNeA)) (h.degree i))
    have hQ := boundedDegreeSumAlgEquiv_2 hB _ (boundedDegreeRename hB Sum.swap (h.size.2.2 i)) m
    have h1 := hI (rename Sum.inl _) (boundedDegree hB hG (boundedDegreeRename hB Sum.inl hQ))
      (by rw [aeval_rename, Sum.elim_comp_inl]; exact h0)
    rw [aeval_rename, Sum.elim_comp_inl, ← e₁] at h1
    exact mem_support_iff.1 hm h1
  · obtain ⟨p, hp⟩ := h.jacobian
    have hJA := boundedDegreeCard hB (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))
      (fun i _ => boundedDegreeMvPoly_5 hB (h.size.2.2 i) _)
    rw [Fintype.card_fin] at hJA
    rw [evalEqDerivation_4, hz, derivationEq_19 hB hI pt _ hJA (addBound_185 (by omega)) p
      (by rw [← hx, ← evalEqDerivation_4, ← coe_aeval_eq_eval]; exact hp)]
    exact hvAux _
  · have h0 : eval (x ∘ Sum.inl) (subst c₀ (𝓛.R i)) = 0 := by
      have h0 := h.point.etale.1 i hi
      rw [aeval_def, Algebra.algebraMap_self] at h0
      exact h0
    rw [mvPolyEq_31, hx] at h0
    rw [hz]
    exact transfer hB hI (pt ∘ Sum.inl) _ (boundedDegree hB hG (h.size.2.1 i)) h0
  · obtain ⟨p, hp⟩ := h.etale
    have hE := boundedDegreeCard hB (g := 2 * g) (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then
        (if i = j then (1 : MvPolynomial (𝓛.γ ⊕ σ) ℤ) else 0) else pderiv (Sum.inr j) (𝓛.R i))
      (fun i j => by
        simp only [Matrix.of_apply]
        split_ifs
        · exact boundedDegreeMvPoly_2 hB _
        · exact boundedDegreeMvPoly_3 hB _
        · exact boundedDegreeMvPoly_5 hB (h.size.2.1 i) _)
    rw [hx] at hp
    have e := derivationEq_19 hB hI (pt ∘ Sum.inl) _ hE (addBound_185 (by omega)) p
      (by rw [derivationEqMatrix]; exact hp)
    rw [hz, ← derivationEqMatrix]
    exact (congrArg IsUnit e).mpr (hvAux (nm p))
end Arithmetic.RelativeForm.BinGauss
end
noncomputable section
namespace Arithmetic.RelativeForm.BinGauss
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
open Arithmetic.VariantsCore.PrAxioms.MatFld
variable {F : Type} [Field F]
namespace ArithVariantsCond
/-- 改写后证明evalAt恒等式。 -/
theorem derivationEqAeval {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    evalAt c x P = aeval (Sum.elim c x) P := by
  rw [evalAt, coe_eval₂Hom, aeval_def, algebraMap_int_eq]
/-- 用归纳法证明求值恒等式。 -/
theorem aevalEq_15 {γ ι : Type} (c : γ → F) (x : ι → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp
/-- 用归纳法证明pderiv恒等式。 -/
theorem pderivEqAeval_2 {γ ι : Type} (c : γ → F) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]
/-- 改写后证明求值恒等式。 -/
theorem aevalEq_44 {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (subst c q)) = aeval (Sum.elim c x) (pderiv (Sum.inr l) q) := by
  rw [pderivEqAeval_2, aevalEq_15]
/-- 由ha推出QuotOfSizeCore。 -/
theorem quotOfSize (hB : PolyBounds) {g g' : ℕ} (h : g ≤ g') {τ : Type} {w : τ → F} {y : F}
    (hy : QuotOfSizeCore g w y) : QuotOfSizeCore g' w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨a, b, (hB τ τ g g' a a).1 h ha, (hB τ τ g g' b b).1 h hb, h0, hab⟩
/-- 由hB推出BddDegA。 -/
theorem boundedDegreeMvPoly_3 (hB : PolyBounds) {τ : Type} (g : ℕ) : BddDegA g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1
/-- 由hB推出BddDegA。 -/
theorem boundedDegreeMvPoly_5 (hB : PolyBounds) {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : BddDegA g P) (i : τ) :
    BddDegA (2 * g) (pderiv i P) :=
  (hB τ τ g g P P).2.2.2.2.2.2.2.2.1 h i
/-- 由hB推出BddDegA。 -/
theorem boundedDegreeRename (hB : PolyBounds) {τ τ' : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : BddDegA g P)
    (f : τ → τ') : BddDegA g (rename f P) :=
  (hB τ τ' g g P P).2.2.2.2.2.2.2.2.2.1 h f
/-- 化简后证明BddDegA。 -/
theorem boundedDegreeMvPoly_17 (hB : PolyBounds) {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    BddDegA g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  · exact boundedDegreeMvPoly_3 hB g
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : EliminationChart σ r) {c₀ : 𝓛.γ → F}
/-- 按条件分段定义matrixMvPoly_16。 -/
def matrixMvPoly_16 : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim (fun j => if l = .inl j then 1 else 0)
      (fun i => pderiv (.inr l) (𝓛.ρ i)) a
/-- 按条件分段定义mvPolyAux_341。 -/
def mvPolyAux_341 (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0
/-- 按条件分段定义matrixMvPoly_15。 -/
def matrixMvPoly_15 : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim
    (fun j => if j ∈ Finset.univ.map 𝓛.e then (if l = .inl j then 1 else 0) else
      Sum.elim (fun l' => rename (Sum.map id Sum.inl) (pderiv (.inr l') (𝓛.R j))) 0 l)
    (fun i => pderiv (.inr l) (𝓛.ρ i)) a
/-- 按条件分段定义mvPolyAux_366。 -/
def mvPolyAux_366 (k : Fin 𝓛.s) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if j = 𝓛.e k then 1 else 0) 0
/-- 逐点验证两项为零。 -/
theorem uEqZero_2 {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    (isInt181 : RelativeInequalityAt 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F) (hσ : ∀ j, u (.inl j) = 0)
    (htan : ∀ i, ∑ l, aeval (Sum.elim c₀ x) (pderiv (.inr l) (𝓛.ρ i)) * u l = 0) : u = 0 := by
  set J : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun i m => aeval (Sum.elim c₀ x) (pderiv (.inr (.inr m)) (𝓛.ρ i)) with hJA
  have hdetAux : J.det ≠ 0 := by
    have h := isInt181.hAevalNeZero
    rw [matrixDependent, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [hJA, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.coe_toRingHom]
    rw [aevalEq_44]
  have hvAux : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := htan i
    rw [Fintype.sum_sum_type] at h
    simpa [hσ, hJA, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdetAux hvAux
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m
variable {𝓛} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
omit [Fintype σ] in
/-- 化简后证明BddDegA。 -/
theorem boundedDegree_41 (hB : PolyBounds) {g : ℕ} (hS : 𝓛.CardAbs g) (a l : σ ⊕ Fin r) :
    BddDegA (2 * g) (matrixMvPoly_16 𝓛 a l) := by
  rcases a with j | i
  · simp only [matrixMvPoly_16, Matrix.of_apply, Sum.elim_inl]
    exact boundedDegreeMvPoly_17 hB _ _
  · exact boundedDegreeMvPoly_5 hB (hS.2.2 i) (.inr l)
omit [Fintype σ] in
/-- 由i'推出BddDegA。 -/
theorem boundedDegreeMvPoly_27 (hB : PolyBounds) (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    BddDegA (2 * g) (mvPolyAux_341 𝓛 i a) := by
  rcases a with j | i'
  · exact boundedDegreeMvPoly_17 hB _ _
  · exact boundedDegreeMvPoly_3 hB _
omit [Fintype σ] in
/-- 分情形证明BddDegA。 -/
theorem boundedDegree_37 (hB : PolyBounds) {g : ℕ} (hS : 𝓛.CardAbs g) (a l : σ ⊕ Fin r) :
    BddDegA (2 * g) (matrixMvPoly_15 𝓛 a l) := by
  rcases a with j | i
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · simp only [matrixMvPoly_15, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      exact boundedDegreeMvPoly_17 hB _ _
    · simp only [matrixMvPoly_15, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      rcases l with l' | m
      · exact boundedDegreeRename hB (boundedDegreeMvPoly_5 hB (hS.2.1 j) (.inr l')) _
      · exact boundedDegreeMvPoly_3 hB _
  · exact boundedDegreeMvPoly_5 hB (hS.2.2 i) (.inr l)
omit [Fintype σ] in
/-- 由i'推出BddDegA。 -/
theorem boundedDegreeMvPoly_30 (hB : PolyBounds) (g : ℕ) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    BddDegA (2 * g) (mvPolyAux_366 𝓛 k a) := by
  rcases a with j | i'
  · exact boundedDegreeMvPoly_17 hB _ _
  · exact boundedDegreeMvPoly_3 hB _
/-- 化简后证明和式恒等式。 -/
theorem aevalEq_133 (isInt181 : RelativeInequalityAt 𝓛 c₀ x V A) (i : σ) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim c₀ x) (matrixMvPoly_16 𝓛 a l) * V i l = aeval (Sum.elim c₀ x) (mvPolyAux_341 𝓛 i a) := by
  rcases a with j | i'
  · simp [matrixMvPoly_16, mvPolyAux_341, apply_ite, isInt181.dual i j]
  · simpa [matrixMvPoly_16, mvPolyAux_341, derivationEqAeval] using isInt181.tangent i i'
/-- 化简后证明两项为零。 -/
theorem uEqZero_4 (isInt181 : RelativeInequalityAt 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F)
    (hu : ∀ a, ∑ l, aeval (Sum.elim c₀ x) (matrixMvPoly_16 𝓛 a l) * u l = 0) : u = 0 := by
  refine uEqZero_2 𝓛 isInt181 u (fun j => ?_) (fun i => ?_)
  · simpa [matrixMvPoly_16, apply_ite] using hu (.inl j)
  · simpa only [matrixMvPoly_16, Matrix.of_apply, Sum.elim_inr] using hu (.inr i)
/-- 分情形证明和式恒等式。 -/
theorem aevalEq_126 (isInt181 : RelativeInequalityAt 𝓛 c₀ x V A) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim c₀ x) (matrixMvPoly_15 𝓛 a l) * A k l = aeval (Sum.elim c₀ x) (mvPolyAux_366 𝓛 k a) := by
  rcases a with j | i'
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      simp [matrixMvPoly_15, mvPolyAux_366, apply_ite, isInt181.existsSubmSpan k i, 𝓛.e.injective.eq_iff, eq_comm]
    · have hNeA : j ≠ 𝓛.e k := fun h => hj (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ k))
      have h := (isInt181.cAux k).2 j hj
      simp only [derivationEqAeval] at h
      simp only [matrixMvPoly_15, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      simp [mvPolyAux_366, hNeA, Fintype.sum_sum_type, aeval_rename, Sum.elim_comp_map, h]
  · simpa [matrixMvPoly_15, mvPolyAux_366, derivationEqAeval] using (isInt181.cAux k).1 i'
/-- 改写后证明两项为零。 -/
theorem uEqZero_5 (isInt181 : RelativeInequalityAt 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F)
    (hu : ∀ a, ∑ l, aeval (Sum.elim c₀ x) (matrixMvPoly_15 𝓛 a l) * u l = 0) : u = 0 := by
  have hσ : u ∘ Sum.inl = 0 := by
    refine isInt181.etale.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · have h := hu (.inl l)
      simp only [matrixMvPoly_15, Matrix.of_apply, Sum.elim_inl, hl, ↓reduceIte] at h
      simpa [apply_ite] using h
    · have h := hu (.inl i)
      simp only [matrixMvPoly_15, Matrix.of_apply, Sum.elim_inl, hi, ↓reduceIte, Fintype.sum_sum_type,
          Sum.elim_inr,
        Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, aeval_rename,
            Sum.elim_comp_map] at h
      simp only [aevalEq_44, Function.comp_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      rfl
  exact uEqZero_2 𝓛 isInt181 u (fun j => congrFun hσ j)
    (fun i => by simpa only [matrixMvPoly_15, Matrix.of_apply, Sum.elim_inr] using hu (.inr i))
end ArithVariantsCond
open ArithVariantsCond in
/-- 由整数约束推出ArithVariantsCond。 -/
theorem hsizeCard : ArithVariantsCond := by
  intro hB hC σ _ _ r g 𝓛 F _ c₀
    x V A hS isInt181 l
  have hsize : (card (σ ⊕ Fin r) + 1) * (2 * g + card (σ ⊕ Fin r) + 1) ≤
      arithVariants_2 (card σ + r) g := by
    rw [Fintype.card_sum, Fintype.card_fin, arithVariants_2]
    exact Nat.mul_le_mul le_rfl (by omega)
  refine ⟨fun i => ?_, fun k => ?_⟩
  · exact quotOfSize hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ F (Sum.elim c₀ x) (matrixMvPoly_16 𝓛)
        (mvPolyAux_341 𝓛 i)
      (V i) (boundedDegree_41 hB hS) (boundedDegreeMvPoly_27 hB g i) (uEqZero_4 isInt181)
          (aevalEq_133 isInt181 i) l)
  · exact quotOfSize hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ F (Sum.elim c₀ x) (matrixMvPoly_15 𝓛)
        (mvPolyAux_366 𝓛 k)
      (A k) (boundedDegree_37 hB hS) (boundedDegreeMvPoly_30 hB g k) (uEqZero_5 isInt181)
          (aevalEq_126 isInt181 k) l)
end Arithmetic.RelativeForm.BinGauss
end
end

/- P.M50448 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open Polynomial NumberField Module Arithmetic.One Arithmetic.AllDegreesForm
open AbcStatement (ht logarithmicRadical)
/-- 要求所需的m存在。 -/
def BGtAdmSub {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] (ι : A →+* B)
    (W : FinitePlace B)
    (w : FinitePlace A) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z, W (ι z) = w z ^ m
/-- 逐点定义matrixValuationEq。 -/
def matrixValuationEq {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    [Field L]
    [Algebra k L] {d s : ℕ} (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (v : Matrix (Fin s) (Fin d) k) : L :=
  (Matrix.of fun b a => ψ a (val5 x₀ (v b))).det
open Classical in
/-- 按条件分段定义factorialLog。 -/
def factorialLog {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) (e : FinitePlace F → ℤ)
    (P : FinitePlace F) : ℝ :=
  if P (d.factorial : F) = 1 then
    ((e P : ℝ) - 1 + if P x₀ = 1 ∧ P (1 - x₀) = 1 then 0 else 1) * Real.log
        (Ideal.absNorm P.maximalIdeal.asIdeal)
  else e P * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) + d * Real.log (4 * d * 4 ^ d) -
    d * Real.log (P (d.factorial : F))
/-- 要求val5的上界。 -/
def FinitePlaceLmulCharpolyCond (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ) (x₀ : F)
    (logA : FinitePlace F → ℝ) : Prop :=
  ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), AlgebraMapDefsCond P w →
    (∀ t : k, ∃ γ, PowerSeriesCoeffCond (lmulCharpoly k d x₀) (t • u) γ) → w c ≤
        Ideal.absNorm w.maximalIdeal.asIdeal →
    (∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 →
      w (valuationEq_9 (lmulCharpoly k d x₀) u f -
        c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f)) ≤ 1) →
    P (val5 x₀ u) ≤ Real.exp (logA P) * min (P x₀) (P (1 - x₀))
/-- 要求维数恒等式。 -/
def FinrankLinearIndependentCond_2 (k : Type) {F ι : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s e : ℕ)
    (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k) : Prop :=
  finrank k F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent k v.row ∧
  (∀ c : Fin s → k, ∃ γ, PowerSeriesCoeffCond (lmulCharpoly k d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f ∧
      ∀ b, V b l / x l = valuationEq_9 (lmulCharpoly k d x₀) (v b) f
/-- 要求FinitePlace等条件同时成立。 -/
def NumberFieldFinitePlaceCond_11 : Prop := ∀ (A B : Type) [Field A] [NumberField A] [Field B] [NumberField B]
    (ι : A →+* B),
  (∀ W : FinitePlace B, ∃ w, BGtAdmSub ι W w) ∧ (∀ W w w', BGtAdmSub ι W w → BGtAdmSub ι W w' → w = w') ∧
    ∀ w : FinitePlace A, ∃ π : A, order w π = 1
/-- 要求Ideal.absNorm等条件同时成立。 -/
def FAux_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F),
  (∀ z : F, z ≠ 0 → P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z)) ∧
    ∀ y z : F, z ≠ 0 → P y < P z → P y * Ideal.absNorm P.maximalIdeal.asIdeal ≤ P z
/-- 要求所需的q存在。 -/
def NumberFieldFinitePlaceCond_14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F), ∃ q : ℕ,
    q.Prime ∧ P q < 1 ∧
  (∀ m : ℕ, ¬ q ∣ m → P m = 1) ∧ (q : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal
/-- 要求对数为零。 -/
def NumberFieldInfinitePlaceCond_32 : Prop := ∀ (L : Type) [Field L] [NumberField L] (M : L), M ≠ 0 →
  ∑ W : InfinitePlace L, W.mult * Real.log (W M) + ∑ᶠ W : FinitePlace L, Real.log (W M) = 0
/-- 要求和式恒等式。 -/
def NumberFieldBelowCond_2 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  (below : FinitePlace L → FinitePlace F) (m : FinitePlace L → ℕ) (f : FinitePlace F → ℝ),
  (∀ v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below W = v) ∧ finrank ℚ F * ∑ W ∈ t, m W =
      finrank ℚ L) →
  (Function.support f).Finite →
    (finrank ℚ F : ℝ) * ∑ᶠ W, (m W : ℝ) * f (below W) = finrank ℚ L * ∑ᶠ v, f v
/-- 要求乘积的上界。 -/
def NumberFieldFinitePlaceCond_40 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (P : FinitePlace F) (w : FinitePlace k) (π : k) (u : Fin d → k) (c : k) (e : ℕ),
      finrank k F = d →
  x₀ ≠ 0 → x₀ ≠ 1 → AlgebraMapDefsCond P w → order w π = 1 →
      (∀ t : k, ∃ γ, PowerSeriesCoeffCond (lmulCharpoly k d x₀) (t • u) γ) →
  w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
  (∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 →
    w (valuationEq_9 (lmulCharpoly k d x₀) u f -
      c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f)) ≤ 1) →
  P (val5 x₀ u) * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P (val5 x₀ u) * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧
        (P x₀ = 1 → P (val5 x₀ u) * P (algebraMap k F π) < 1)
/-- 要求所需的w存在。 -/
def FinitePlaceOrderCond (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    (e : FinitePlace F → ℤ) : Prop :=
  ∀ P, ∃ (w : FinitePlace k) (π : k), AlgebraMapDefsCond P w ∧ order w π = 1 ∧
      order P (algebraMap k F π) = e P
/-- 要求属于s.filter。 -/
def NumberFieldFinitePlaceCond_13 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), FinitePlaceOrderCond k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) ≠ 1), factorialLog d x₀ e P ≤
        finrank ℚ F * (10 * (d + 1) ^ 3)
/-- 要求属于s.filter。 -/
def NumberFieldFinitePlaceCond_39 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), x₀ ≠ 0 → x₀ ≠ 1 →
      FinitePlaceOrderCond k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) = 1), factorialLog d x₀ e P ≤
        finrank ℚ F * (logarithmicRadical x₀ + logRootDiscriminant F)
/-- 要求Function.support。 -/
def NumberFieldFinitePlaceCond_45 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ), x₀ ≠ 0 → x₀ ≠ 1 → FinitePlaceOrderCond k e →
    (Function.support (factorialLog d x₀ e)).Finite
/-- 要求该结论。 -/
def ArithRelativeFormCond_18 : Prop := NumberFieldFinitePlaceCond_11 → FAux_3 → NumberFieldFinitePlaceCond_14 → NumberFieldFinitePlaceCond_40 → NumberFieldFinitePlaceCond_13 → NumberFieldFinitePlaceCond_39 →
    NumberFieldFinitePlaceCond_45 →
  NumberFieldFinrankCond_116
/-- 要求N.det的上界。 -/
def AbsoluteValueMatrixCond_8 : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (s : ℕ)
    (N : Matrix (Fin s) (Fin s) L)
  (b : Fin s → ℝ), IsNonarchimedean v → (∀ a a', v (N a a') ≤ b a') → v N.det ≤ ∏ a', b a'
/-- 要求乘积的上界。 -/
def NumberFieldMatrixCond_46 : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k)
      (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (logA : FinitePlace F → ℝ) (W : FinitePlace L)
  (w : FinitePlace k)
  (P : Fin s → FinitePlace F) (m : Fin s → ℕ) (C : Matrix (Fin s) (Fin s) k),
      FinrankLinearIndependentCond_2 k d s e x₀ v x V →
  FinitePlaceLmulCharpolyCond k d x₀ logA → BGtAdmSub (algebraMap k L) W w → (∀ a z, W (ψ a z) = P a z ^ m a) →
  (∀ a, IdealAbsNormCond w x ((C * V) a)) →
    W (matrixValuationEq x₀ ψ (C * v)) ≤ ∏ a, (Real.exp (logA (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a
/-- 要求乘积的上界。 -/
def NumberFieldMatrixCond_50 : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k)
      (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L)
  (C : Matrix (Fin s) (Fin s) k),
  FinrankLinearIndependentCond_2 k d s e x₀ v x V → (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
    W (matrixValuationEq x₀ ψ (C * v)) ≤
      s.factorial * (4 * d * 4 ^ d) ^ (d * s) * ∏ a, min (W (ψ a x₀)) (W (1 - ψ a x₀))
/-- 要求该结论。 -/
def NumberFieldMatrixCond_44 : Prop := ∀ (k L σ ι : Type) [Field k] [NumberField k] [Field L] [NumberField L]
    [Algebra k L]
  [Fintype σ] [DecidableEq σ] (x : ι → k) (V : Matrix σ ι k) (M : L) (β : FinitePlace L → ℝ)
  (β' : InfinitePlace L → ℝ) (G : ℝ), M ≠ 0 → (Function.support β).Finite →
  (∀ C : Matrix σ σ k, C.det ≠ 0 →
    (∀ (w : FinitePlace k) (W : FinitePlace L), BGtAdmSub (algebraMap k L) W w →
        (∀ a, IdealAbsNormCond w x ((C * V) a)) →
      β W ≤ -Real.log (W (algebraMap k L C.det * M))) ∧
    ∀ W : InfinitePlace L, (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
      β' W ≤ -Real.log (W (algebraMap k L C.det * M))) →
  finrank ℚ L * G ≤ ∑ᶠ W, β W + ∑ W, W.mult * β' W → FinitePlaceInfinitePlaceCond x V G
/-- 要求对数的上界。 -/
def NumberFieldLogCond_29 : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (s : ℕ) (x₀ : F) (ψ : Fin s → F →ₐ[k] L)
      (logA : FinitePlace F → ℝ)
  (S : Finset (FinitePlace F)) (B : ℝ) (below : Fin s → FinitePlace L → FinitePlace F)
  (m : Fin s → FinitePlace L → ℕ),
  x₀ ≠ 0 → x₀ ≠ 1 → (∀ P ∉ S, logA P = 0) → ∑ P ∈ S, logA P ≤ B →
  (∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W) →
  (∀ a v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below a W = v) ∧
    finrank ℚ F * ∑ W ∈ t, m a W = finrank ℚ L) →
  ∑ᶠ W, ∑ a, (m a W : ℝ) * (logA (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) +
      ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) ≤
    s * finrank ℚ L * (B / finrank ℚ F + 2 - ht x₀)
/-- 要求对数的上界。 -/
def LogFactorialCond_3 : Prop := ∀ d s : ℕ, s ≤ d →
  s * (2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d)) + Real.log s.factorial ≤
      factorialAux_3 d
/-- 要求该结论。 -/
def ArithVariantsCond_7 : Prop := NumberFieldMatrixCond_8 → NumberFieldBelowCond → NumberFieldFinrankCond_116 → NumberFieldMatrixCond_46 → NumberFieldMatrixCond_50 →
    NumberFieldMatrixCond_44 →
  NumberFieldLogCond_29 → LogFactorialCond_3 → NumberFieldMatrixCond_9
/-- 要求该结论。 -/
def ArithVariantsCond_19 : Prop := NumberFieldAbsoluteValueCond → FAux_3 → NumberFieldFinitePlaceCond_40
/-- 要求该结论。 -/
def ArithVariantsCond_18 : Prop := NumberFieldFinitePlaceCond_5 → NumberFieldFinitePlaceCond_39
/-- 要求该结论。 -/
def ArithVariantsCond_27 : Prop := NumberFieldFinitePlaceCond_5 → NumberFieldFinitePlaceCond_45
/-- 要求该结论。 -/
def ArithVariantsCond_21 : Prop := AbsoluteValueMatrixCond_8 → NumberFieldFinitePlaceCond_11 → NumberFieldMatrixCond_46
/-- 要求该结论。 -/
def ArithVariantsCond_20 : Prop := NumberFieldAbsoluteValueCond → Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond.MatrixDetCond_10 → NumberFieldMatrixCond_50
/-- 要求该结论。 -/
def ArithRelativeFormCond_17 : Prop := NumberFieldBelowCond → NumberFieldInfinitePlaceCond_32 → NumberFieldBelowCond_2 → NumberFieldMatrixCond_44
/-- 要求该结论。 -/
def ArithRelativeFormCond_19 : Prop := NumberFieldBelowCond → NumberFieldBelowCond_2 → NumberFieldInfinitePlaceCond_8 → NumberFieldLogCond_29
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField Module
/-- 改写后证明该结论。 -/
theorem belowHsupp : NumberFieldBelowCond_2 := by
  classical
  intro F L _ _ _ _ below m f hSLeUniv hf
  choose t ht hsum using hSLeUniv
  have hsupp : Function.support (fun W => (m W : ℝ) * f (below W)) ⊆ ↑(hf.toFinset.biUnion t) := by
    intro W hW
    have hNeA : f (below W) ≠ 0 := right_ne_zero_of_mul hW
    rw [Finset.coe_biUnion]
    exact Set.mem_biUnion (hf.mem_toFinset.2 hNeA) ((ht _ W).2 rfl)
  have hdisj : (↑hf.toFinset : Set (FinitePlace F)).PairwiseDisjoint t := by
    intro v _ v' _ hvv'
    rw [Function.onFun, Finset.disjoint_left]
    intro W h h'
    exact hvv' (((ht v W).1 h).symm.trans ((ht v' W).1 h'))
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    finsum_eq_sum_of_support_subset f (fun v hvAux => hf.mem_toFinset.2 hvAux),
    Finset.sum_biUnion hdisj, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hcast : (finrank ℚ F : ℝ) * ∑ W ∈ t v, (m W : ℝ) = finrank ℚ L := by
    exact_mod_cast hsum v
  rw [Finset.sum_congr rfl fun W hW => by rw [(ht v W).1 hW], ← Finset.sum_mul, ← mul_assoc, hcast]
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField Module
open AbcStatement (ht)
namespace ArithRelativeFormCond_19
/-- 用反证法证明Function.support。 -/
theorem supportGtLog_8 {F : Type} [Field F] [NumberField F] {y : F} (h0 : y ≠ 0)
    (h1 : y ≠ 1) :
    (Function.support fun P : FinitePlace F => Real.log (min (P y) (P (1 - y)))).Finite := by
  refine ((FinitePlace.hasFiniteMulSupport h0).union
    (FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr (Ne.symm h1)))).subset ?_
  intro P hP
  by_contra hn
  simp only [Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hn
  apply hP
  simp [hn.1, hn.2]
/-- 由hg.preimage'推出Function.support。 -/
theorem supportGtBelow {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    (below : FinitePlace L → FinitePlace F) (m : FinitePlace L → ℕ) (g : FinitePlace F → ℝ)
    (hSLeUniv : ∀ v, ∃ t : Finset (FinitePlace L), ∀ W, W ∈ t ↔ below W = v)
    (hg : (Function.support g).Finite) :
    (Function.support fun W => (m W : ℝ) * g (below W)).Finite := by
  refine (hg.preimage' (f := below) fun v _ => ?_).subset ?_
  · obtain ⟨t, ht⟩ := hSLeUniv v
    exact t.finite_toSet.subset fun W hW => (ht W).mpr hW
  · intro W hW
    exact right_ne_zero_of_mul hW
end ArithRelativeFormCond_19
open ArithRelativeFormCond_19 in
/-- 用反证法证明该结论。 -/
theorem belowFinrank : ArithRelativeFormCond_19 := by
  intro hMulEq_11 hCS isWeightedHomogeneous_34 k F L _ _ _ _ _ _ _ _ s x₀ ψ logA S B below m h0 h1 hS hB _ hSLeUniv
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set g : FinitePlace F → ℝ := fun P => logA P + Real.log (min (P x₀) (P (1 - x₀))) with finitePlaceLog_9
  set h : InfinitePlace F → ℝ := fun v => Real.log (min (v x₀) (v (1 - x₀))) with hHEqSum
  have hPowLeJ_5 : (Function.support logA).Finite :=
    S.finite_toSet.subset fun P hP => by_contra fun hn => hP (hS P hn)
  have hSupportEqBy_3 : (Function.support g).Finite :=
    (hPowLeJ_5.union (supportGtLog_8 h0 h1)).subset (Function.support_add _ _)
  have hLogEq_180 : ∑ᶠ P, logA P = ∑ P ∈ S, logA P :=
    finsum_eq_sum_of_support_subset _ fun P hP => by_contra fun hn => hP (hS P hn)
  have hFinitePlaceEqBy : ∑ᶠ P, g P ≤ B + ∑ᶠ P : FinitePlace F, Real.log (min (P x₀) (P (1 - x₀))) := by
    rw [finitePlaceLog_9, finsum_add_distrib hPowLeJ_5 (supportGtLog_8 h0 h1), hLogEq_180]
    linarith
  have hcusp := isWeightedHomogeneous_34 F x₀ h0 h1
  have hcol : ∀ a, (finrank ℚ F : ℝ) * (∑ᶠ W, (m a W : ℝ) * g (below a W) +
      ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom)) ≤
        finrank ℚ L * (B + finrank ℚ F * (2 - ht x₀)) := by
    intro a
    have hfin := hCS F L (below a) (m a) g (hSLeUniv a) hSupportEqBy_3
    have hinf := (hMulEq_11 F L (ψ a).toRingHom).2 h
    rw [mul_add, hfin, hinf, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * h w =
        ∑ w : InfinitePlace F, w.mult * Real.log (min (w x₀) (w (1 - x₀))) := rfl
    linarith
  have hswap : ∑ᶠ W, ∑ a, (m a W : ℝ) * g (below a W) = ∑ a, ∑ᶠ W, (m a W : ℝ) * g (below a W) :=
    finsum_sum_comm _ _ fun a _ => supportGtBelow (below a) (m a) g
      (fun v => (hSLeUniv a v).imp fun t ht => ht.1) hSupportEqBy_3
  have hInfinitePlaceEq_11 : ∑ W : InfinitePlace L, W.mult * ∑ a,
      Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) =
      ∑ a, ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [hHEqSum, InfinitePlace.comap_apply]
  have hLHS : ∑ᶠ W, ∑ a, (m a W : ℝ) * (logA (below a W) + Real.log
      (min (below a W x₀) (below a W (1 - x₀)))) +
      ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) =
        ∑ a, (∑ᶠ W, (m a W : ℝ) * g (below a W) + ∑ W : InfinitePlace L,
            W.mult * h (W.comap (ψ a).toRingHom)) := by
    rw [hswap, hInfinitePlaceEq_11, Finset.sum_add_distrib]
  rw [hLHS]
  have key : (finrank ℚ F : ℝ) * ∑ a, (∑ᶠ W, (m a W : ℝ) * g (below a W) +
      ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom)) ≤
        (finrank ℚ F : ℝ) * (s * finrank ℚ L * (B / finrank ℚ F + 2 - ht x₀)) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _a : Fin s, (finrank ℚ L : ℝ) * (B + finrank ℚ F * (2 - ht x₀)) :=
          Finset.sum_le_sum fun a _ => hcol a
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
  exact le_of_mul_le_mul_left key hF
end Arithmetic.RelativeForm
end
namespace Arithmetic.RelativeForm
/-- 借助单调性证明该结论。 -/
theorem matrixDetApply_3 : AbsoluteValueMatrixCond_8 := by
  intro L _ v s N b hvAux hN
  classical
  rw [Matrix.det_apply']
  obtain ⟨σ, -, hσ⟩ := hvAux.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm (Fin s) => ((Equiv.Perm.sign σ : ℤ) : L) * ∏ i, N (σ i) i)
        Finset.univ_nonempty
  refine hσ.trans ?_
  have hLtAux_10 : v ((Equiv.Perm.sign σ : ℤ) : L) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [map_mul, hLtAux_10, one_mul, map_prod]
  gcongr with i
  exact hN _ _
end Arithmetic.RelativeForm
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField
namespace NumberFieldInfinitePlaceCond_32
/-- 改写后证明对数恒等式。 -/
theorem logEqFinitePlace {L : Type} [Field L] [NumberField L] {M : L} (hM : M ≠ 0) :
    Real.log (∏ᶠ W : FinitePlace L, W M) = ∑ᶠ W : FinitePlace L, Real.log (W M) := by
  have hfin : (Function.mulSupport fun W : FinitePlace L => W M).Finite :=
    FinitePlace.hasFiniteMulSupport hM
  have hsub : (Function.support fun W : FinitePlace L => Real.log (W M)) ⊆ hfin.toFinset := by
    intro W hW
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    intro h1
    exact hW (by simp [h1])
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ hsub,
    Real.log_prod]
  intro W _
  exact (map_ne_zero W).mpr hM
end NumberFieldInfinitePlaceCond_32
/-- 改写后证明该结论。 -/
theorem numberFieldProdAbsEqOne : NumberFieldInfinitePlaceCond_32 := by
  intro L _ _ M hM
  have h := NumberField.prod_abs_eq_one hM
  have hinf : ∀ W : InfinitePlace L, W M ^ W.mult ≠ 0 := fun W =>
    pow_ne_zero _ (by simpa using hM)
  have hfin : (∏ᶠ W : FinitePlace L, W M) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  have diffExp := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun W _ => hinf W) hfin,
    Real.log_prod (fun W _ => hinf W), NumberFieldInfinitePlaceCond_32.logEqFinitePlace hM] at diffExp
  simpa [Real.log_pow] using diffExp
end Arithmetic.RelativeForm
end
end

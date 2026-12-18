import Conjectures.Goldbach.AlreadFieldsFixed.CoverEvaluationAtPlaces
import Conjectures.Goldbach.AlreadFieldsFixed.FactorialUpperBounds
import Conjectures.Goldbach.AlreadFieldsFixed.RelativeTangentConditions
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.DiscriminantBound

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 从子域的线性空间传递高度约束，分别处理有限处和无穷处的贡献。 -/

/- P.M30886 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.submoduleMatrix.RationalPointAux modularCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.UniformlyEncardCond (submodAux_17)
open Arithmetic.V.DegreeOneTransfer (specialize XEqGetCond LeadInlCarrier InrInlCarrier)
open Arithmetic.V.EffectiveForm (BddDegA NumFieldQuotOfSizeCond)
open APF.ResGeo (PFC)
open AbcStatement (ht)
open Fintype (card)
/-- 逐点定义submodAux_57。 -/
def submodAux_57 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) {κ S : Type} [CommRing S] [Algebra K S]
    (r : Pt p κ S) : Submodule K S :=
  (smDep3 p (fun _ : κ => n) K 1 1 ⊓ smDep p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap
/-- 要求所需的ℕ存在。 -/
def SubmodLenCond {K S φ : Type} [Field K] [CommRing S] [Algebra K S] (𝒪 𝓡 : Submodule K S) (𝓕 : ℕ → φ → Submodule K S)
    (len : ℕ) : Prop := ∃ 𝒞 : ℕ → Submodule K S, 𝒞 0 = ⊥ ∧
  (∀ a < len, 𝒞 (a + 1) ≤ 𝒪 ∧ ∀ f, 𝒞 (a + 1) ≤ 𝓕 a f ⊔ (𝒞 a ⊔ 𝓡) * 𝒪) ∧ (1 : S) ∈ (𝒞 len ⊔ 𝓡) * 𝒪
/-- 汇集D、z等数据。 -/
structure MvPLenD (γ ι ζ φ μ κ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  z : μ → φ → ζ → MvPolynomial (γ ⊕ ι) ℤ
  β : μ → φ → MvPolynomial (γ ⊕ ι) ℤ
  ρ : κ → MvPolynomial (γ ⊕ ι) ℤ
namespace MvPLenD
variable {γ ι ζ φ μ κ : Type} (𝒜 : MvPLenD γ ι ζ φ μ κ)
/-- 要求BddDegA等条件同时成立。 -/
def CardAbs (g : ℕ) : Prop :=
  BddDegA g 𝒜.D ∧ (∀ j f i, BddDegA g (𝒜.z j f i)) ∧ (∀ j f, BddDegA g (𝒜.β j f)) ∧ ∀ i, BddDegA g (𝒜.ρ i)
/-- 逐点定义val6。 -/
def val6 (j : μ) : UniformlyEncardCond γ ι ζ φ :=
  ⟨𝒜.D, Polynomial.X, fun f i => Polynomial.C (𝒜.z j f i), fun f => Polynomial.C (𝒜.β j f), Polynomial.monic_X⟩
/-- 要求SubmodLenCond。 -/
def SubfieldWittVectorCond_2 (p : ℕ) [Fact p.Prime] (n k len : ℕ) (evalEqZero_3 : ℕ → μ) (c : γ → WittVectorSubfieldCarrier p) : Prop :=
  ∀ (S : Type) [Field S] [Algebra (PFC p) S] (x : Pt p ι S) (E : WittVector p S),
    let val := derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) x
    val 𝒜.D * E = 1 → SubmodLenCond (submodAux_17 p (PFC p) n (fun o : Option ι => o.elim E x) k)
      (submodAux_57 p (PFC p) n k fun i => val (𝒜.ρ i))
      (fun a f => Submodule.span (PFC p) {(E * val (𝒜.β (evalEqZero_3 a) f)).coeff 0 ^ p ^ (n - 1)} *
        submodAux_17 p (PFC p) n (fun i => E * val (𝒜.z (evalEqZero_3 a) f i)) k) len
end MvPLenD
section CoordinateSystem
variable (p : ℕ) [Fact p.Prime] (n : ℕ) {α β κ : Type} (den : MvPolynomial α (WittVectorSubfieldCarrier p)) (num : β → MvPolynomial α (WittVectorSubfieldCarrier p))
  (ρ : κ → MvPolynomial α (WittVectorSubfieldCarrier p))
/-- 要求所需的ℕ存在。 -/
def DepLamCond (u : ℕ → α) (τ : α ⊕ β → ℝ) (γ : ℕ → ℝ) (k len : ℕ) : Prop :=
  ∀ (S : Type) [Field S] [Algebra (PFC p) S] (x : Pt p (α ⊕ β) S) (E : WittVector p S),
    mvPolyWittVector p (PFC p) (x ∘ .inl) den * E = 1 → (∀ l, x (.inr l) = E * mvPolyWittVector p (PFC p) (x ∘ .inl) (num l)) →
    let 𝒪 := submodAux_17 p (PFC p) n (fun o : Option α => o.elim E (x ∘ .inl)) k
    let 𝓡 := submodAux_57 p (PFC p) n k fun i => mvPolyWittVector p (PFC p) (x ∘ .inl) (ρ i)
    ∃ 𝒞 : ℕ → Submodule (PFC p) S, 𝒞 0 = ⊥ ∧ (∀ a < len, 𝒞 (a + 1) ≤ 𝒪 ∧ ∀ q ∈ 𝒞 (a + 1),
      ∃ P R : MatCoeffCarrier (PFC p) n (α ⊕ β), P ∈ smDep p _ _ τ (γ a) ∧ P ∈ smDep p _ _ 1 k ∧ R ∈ smDep p _ _ 1 k ∧
        q ∈ Submodule.span (PFC p) {ev (PFC p) _ x P} * 𝒪 ⊔ (𝒞 a ⊔ 𝓡) * 𝒪 ∧
        ev (PFC p) _ x (P - aevalEqInl_2 p (PFC p) n (u a) * R) ∈ (𝒞 a ⊔ 𝓡) * 𝒪) ∧ (1 : S) ∈ (𝒞 len ⊔ 𝓡) * 𝒪
end CoordinateSystem
/-- 定义mvPolyAux_88的取值规则。 -/
def mvPolyAux_88 {α β κ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R)
    (ρ : κ → MvPolynomial α R) : Option (β ⊕ κ) → MvPolynomial ((α ⊕ β) ⊕ Bool) R
  | some (.inl l) => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | some (.inr i) => rename (.inl ∘ .inl) (ρ i)
  | none => X (.inr true) - (1 + X (.inr false) * rename (.inl ∘ .inl) den)
/-- 要求EvalCond。 -/
def PrimeCharPCond_27 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β S : Type) [Field K] [CharP K p] [Field S] [Algebra K S] (n : ℕ)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (x : Pt p (α ⊕ β) S)
  (A : MatCoeffCarrier K n (α ⊕ β)), 0 < n → Function.Injective (ev K (fun _ : α => n) (x ∘ .inl)) →
  (mvPolyWittVector p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, mvPolyWittVector p K (x ∘ .inl) den * x (.inr l) = mvPolyWittVector p K (x ∘ .inl) (num l)) → ev K _ x A = 0 →
    EvalCond p K n den num A
/-- 要求系数为零。 -/
def LenPrimeCond : Prop := ∀ (N n k H len t c : ℕ), 0 < n → c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 →
  ∀ k' ≥ c ^ 3, ∀ (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ]
    (den : MvPolynomial α (WittVectorSubfieldCarrier p)) (num : β → MvPolynomial α (WittVectorSubfieldCarrier p)) (ρ : κ → MvPolynomial α (WittVectorSubfieldCarrier p)) (u : ℕ → α)
    (τ : (α ⊕ β) ⊕ Bool → ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → (∀ l, (num l).totalDegree ≤ N) →
    (∀ i, (ρ i).totalDegree ≤ N) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → DepLamCond p n den num ρ u (τ ∘ .inl) γ k len →
    ∀ x : (α ⊕ β) ⊕ Bool → WittVectorSubfieldCarrier p, (∀ i, eval x (mvPolyAux_88 den num ρ i) = 0) →
      SubmodSubfieldSubfieldCond p n (3 * len) k' x (mvPolyAux_88 den num ρ)
        (fun j => if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)
        (fun j => if j % 3 = 1 then H * (H + 2) ^ (j / 3) else c + 1) τ
        (fun j => if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ (j / 3) + (t * (n * N + N + 1) : ℕ) else c) →
      (eval (fun l => x (.inl (.inl l))) den).coeff 0 = 0
variable (G : ℕ → ℕ)
/-- 要求DepLamCond。 -/
def DenMvPolyCond_4 : Prop := ∀ (γ α β κ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype κ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) (u : ℕ → α)
  (n len y g : ℕ), 0 < n → n + len + card α + card β + card κ ≤ y → y ≤ g → BddDegA g den → (∀ l, BddDegA g (num l)) →
  (∀ i, BddDegA g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (γ' : ℕ → ℝ) (c : γ → 𝓞 F) z τ M,
    NumFieldDenMvPolyMonData den num g (G y) (1 / (g + 2) ^ G y) J c z τ M → (∀ i, derivationAux_2 c (z ∘ .inl) (ρ i) = 0) →
    (∀ a < len, 0 ≤ γ' a ∧ (γ' a + 1 / g) * J ≤ logNorm (z (.inl (u a)))) →
    ¬ ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittVectorSubfieldCarrier p), g < p → IsUnit (s M) →
      DepLamCond p n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) (fun i => specialize (s ∘ c) (ρ i)) u τ γ'
        g len
/-- 逐点定义algebraMapEq_9。 -/
def algebraMapEq_9 {γ ι φ μ : Type} (j : μ) : Option γ ⊕ LeadInlCarrier ι φ → Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) :=
  Sum.map id (Sum.map id fun w => (j, w))
/-- 要求DepLamCond。 -/
def LenDenCond : Prop := ∀ (γ ι ζ φ μ κ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
  [Nonempty μ] (𝒜 : MvPLenD γ ι ζ φ μ κ) (n k len g : ℕ) (evalEqZero_3 : ℕ → μ) (den cof : μ → _) (num : μ → _)
  (ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ), 0 < n →
  (∀ j, XEqGetCond (𝒜.val6 j) (n * k) 0 (den j) (cof j) (num j)) → n + k + card φ + card μ ≤ g → 𝒜.CardAbs g →
  (∀ j, BddDegA g (den j) ∧ BddDegA g (cof j) ∧ ∀ l, BddDegA g (num j l)) →
  (∀ (R : Type) [CommRing R] c' x (c : γ → R) (t : ι → R), (∀ a, c' (some a) = c' none * c a) →
    (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
    ∀ i, derivationAux_2 c' x (ρ' i) = (c' none * x (.inl none)) ^ g * derivationAux_2 c t (𝒜.ρ i)) →
  ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVectorSubfieldCarrier p) (c : γ → WittVectorSubfieldCarrier p), (∀ a, c' (some a) = c' none * c a) →
    𝒜.SubfieldWittVectorCond_2 p n k len evalEqZero_3 c → ∀ (τ : _ ⊕ μ × InrInlCarrier ζ φ → ℝ) (s s' : μ → ℝ), (∀ j, 0 ≤ s j ∧ ∀ f,
      τ (.inl (.inr (j, .inl (f, 1)))) ≤ s j ∧ τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' j ∧
        ∀ i, τ (.inr (j, some (f, true, i))) ≤ s j) → ∀ k' ≥ G g,
    DepLamCond p n (specialize c' (∏ j, rename (algebraMapEq_9 j) (den j)))
      (fun l => specialize c' (rename (algebraMapEq_9 l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1, rename (algebraMapEq_9 j) (den j)))
      (fun i => specialize c' (ρ' i)) (fun a => .inr (evalEqZero_3 a, .inr 0)) τ
      (fun a => τ (.inl (.inr (evalEqZero_3 a, .inr 1))) + s' (evalEqZero_3 a) + (n * k : ℕ) * s (evalEqZero_3 a)) k' len
/-- 要求维数的上界。 -/
def LenCardCond : Prop := ∀ (γ ι ζ φ μ κ : Type) [Fintype γ] [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [Fintype κ]
  [Nonempty μ] (𝒜 : MvPLenD γ ι ζ φ μ κ) (n len y g : ℕ) (evalEqZero_3 : ℕ → μ), 0 < n →
  n + len + card ι + card κ + card μ * (card φ + 1) * (card ζ + 1) ≤ y → y ≤ g → card γ ≤ g → 𝒜.CardAbs g →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, 𝒜.SubfieldWittVectorCond_2 p n g len evalEqZero_3 c) →
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F) (a : μ → InfinitePlace F → φ)
    (b : μ → FinitePlace F → φ), (g + 2) ^ G y * (RelativeForm.height c + logFinrank (G y) F) ≤ J → (∀ l, ht (t l) ≤ g * J) →
    derivationAux_2 c t 𝒜.D ≠ 0 → (∀ j f, derivationAux_2 c t (𝒜.β j f) ≠ 0) → (∀ i, derivationAux_2 c t (𝒜.ρ i) = 0) →
    (∀ j (w : InfinitePlace F) i, w (derivationAux_2 c t (𝒜.z j (a j w) i) / derivationAux_2 c t 𝒜.D) ≤ 1) →
    (∀ j (w : FinitePlace F) i, w (derivationAux_2 c t (𝒜.z j (b j w) i) / derivationAux_2 c t 𝒜.D) ≤ 1) →
    ¬ ∀ i < len, finrank ℚ F * J ≤
      infinitePlaceMult_2 (fun f => derivationAux_2 c t (𝒜.β (evalEqZero_3 i) f) / derivationAux_2 c t 𝒜.D) (a (evalEqZero_3 i)) (b (evalEqZero_3 i))
/-- 要求PrimeCharPCond_27。 -/
def RelativeFormEffectiveFormCond_2 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PrimeCharPCond_27
/-- 要求LenPrimeCond。 -/
def RelativeFormEffectiveFormCond : Prop := BallEtaleSizedIteratesData → UniformlyEncardCond.PrimeCharPCond_2 → PrimeCharPCond_27 → LenPrimeCond
/-- 要求CardNumFieldCond_2。 -/
def RelativeFormEffectiveFormCond_3 : Prop := NumFieldLogFinrankCond → MonotoneCondCond → RelativeForm.NumFieldCardCond_13 (exLogCard 0 1) →
  RelativeForm.CardNumFieldCond_2 fun y => (y + 2) ^ (6 * 10 ^ 18)
/-- 要求DenMvPolyCond_4。 -/
def EffectiveFormRelativeFormCond : Prop := NumFieldLogFinrankCond → MonotoneCondCond → NumFieldCond_5 → EffectiveForm.MatFld.MvPolyBddDegreeCond_2 (exLogCard 0 1) →
  (RelativeForm.CardNumFieldCond_2 fun y => (y + 2) ^ (6 * 10 ^ 18)) → LenPrimeCond → DenMvPolyCond_4 fun y => (y + 2) ^ (2 * 10 ^ 19)
/-- 要求LenDenCond。 -/
def TaylorExpansionEffectiveForm : Prop := UniformlyEncardCond.PrimeCharPCond_2 → WittTaylorExpansion.PrimeCharPCond_8 → LenDenCond fun g => (g + 2) ^ 20
/-- 要求LenCardCond。 -/
def EffectiveFormExplicitInequalities_2 : Prop := NumFieldLogFinrankCond → MonotoneCondCond → NumFieldAbcStatementCond → EffectiveForm.MvPolyBddDegreeCond →
  ExplicitInequalities.CardNumFieldCond (exLogCard 0 1) → EffectiveForm.MatFld.NatDegreeCardCond (exLogCard 0 1) → NumFieldQuotOfSizeCond (exLogCard 0 1) →
  (LenDenCond fun g => (g + 2) ^ 20) → (DenMvPolyCond_4 fun y => (y + 2) ^ (2 * 10 ^ 19)) →
  LenCardCond fun y => (y + 2) ^ 10 ^ 20
end Arithmetic.FixedDegree
end
end

/- P.M84686 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam
  Arithmetic.submoduleMatrix.RationalPointAux modularCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.DegreeOneTransfer (specialize XEqGetCond LeadInlCarrier InrInlCarrier)
open Arithmetic.V.EffectiveForm (BddDegA NumFieldQuotOfSizeCond)
open AbcStatement (ht)
open Fintype (card)
/-- 由div_nonneg推出ht非负。 -/
private theorem valueNonneg_18 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 由线性关系推出logNorm的上界。 -/
private theorem arithmeticFinrankLe {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : logNorm x ≤
    varLocalHeight x := by
  have h := ((Arithmetic.V.DegreeOneTransfer.finrankFinrankPos F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm
  rw [div_le_iff₀ hd]
  linarith
/-- 逐点验证derivationAux_2恒等式。 -/
private theorem derivationEq_48 {γ ι φ μ S : Type} [CommRing S] (c : Option γ → S)
    (x : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → S) (j : μ)
    (P : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) :
    derivationAux_2 c x (rename (algebraMapEq_9 j) P) = derivationAux_2 c
        (Sum.elim (fun o => x (.inl o)) fun v => x (.inr (j, v))) P := by
  simp only [derivationAux_2, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext v
  rcases v with o | o | v <;> rfl
/-- 清分母后证明维数的上界。 -/
theorem numberFieldInfinitePlace (logA : NumFieldLogFinrankCond) (denominator : NumFieldAbcStatementCond)
    (bGt : EffectiveForm.MvPolyBddDegreeCond)
    {matSmZMod SubringMvPolyCond sa8 : ℕ → ℕ} (input : LenDenCond matSmZMod) (formula : DenMvPolyCond_4 SubringMvPolyCond)
    (merge : ExplicitInequalities.CardNumFieldCond sa8)
    {γ ι ζ φ μ κ : Type} [Fintype γ] [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
        [Fintype κ]
    [Nonempty μ] (𝒜 : MvPLenD γ ι ζ φ μ κ) (n k len infinitePlaceAux_43 g₀ continuousLinearMapProj_3 periodPairDerivWeierstrassP B B' H : ℕ) (P : ℝ) (evalEqZero_3 : ℕ → μ)
    (den cof : μ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (num : μ → InrInlCarrier ζ φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ) (hn : 0 < n)
    (hchain : ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, 𝒜.SubfieldWittVectorCond_2 p n k len evalEqZero_3 c)
    (hpres : ∀ j, XEqGetCond (𝒜.val6 j) (n * k) 0 (den j) (cof j) (num j))
    (hLamBd4 : ∀ (R : Type) [CommRing R] (c' : Option γ → R)
        (x : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → R) (c : γ → R)
      (t : ι → R), (∀ a, c' (some a) = c' none * c a) →
          (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      ∀ i, derivationAux_2 c' x (ρ' i) = (c' none * x (.inl none)) ^ infinitePlaceAux_43 * derivationAux_2 c t (𝒜.ρ i))
    (hgIImpl : n + k + card φ + card μ ≤ infinitePlaceAux_43) (hBB_2 : 𝒜.CardAbs infinitePlaceAux_43)
    (boundedDegreeDen_2 : ∀ j, BddDegA infinitePlaceAux_43 (den j) ∧ BddDegA infinitePlaceAux_43 (cof j) ∧ ∀ l, BddDegA infinitePlaceAux_43 (num j l))
    (hLe_48 : matSmZMod infinitePlaceAux_43 ≤ continuousLinearMapProj_3)
    (hyL : n + len + card (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) + card
        (μ × InrInlCarrier ζ φ) + card κ ≤ periodPairDerivWeierstrassP)
    (hyg : periodPairDerivWeierstrassP ≤ continuousLinearMapProj_3) (hden : BddDegA continuousLinearMapProj_3 (∏ j, rename (algebraMapEq_9 j) (den j)))
    (hnum : ∀ l : μ × InrInlCarrier ζ φ, BddDegA continuousLinearMapProj_3
      (rename (algebraMapEq_9 l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1, rename (algebraMapEq_9 j) (den j)))
    (boundedDegree_142 : ∀ i, BddDegA continuousLinearMapProj_3 (ρ' i)) (hB : SubringMvPolyCond periodPairDerivWeierstrassP = B) (hB1 : 1 ≤ B)
    (hg₀ : card ζ + card φ + n * k ≤ g₀) (hH : H ≤ g₀) (hN : 4 * sa8 g₀ + 4 ≤ continuousLinearMapProj_3)
    (hKStrictBound : k < continuousLinearMapProj_3) (eNNRealOfReal_13 : card γ + 2 ≤ continuousLinearMapProj_3) (eNNRealOfReal_9 : card ι * k + 2 ≤ continuousLinearMapProj_3) (hBB' : B ≤ B')
    (hP : 3 * ((continuousLinearMapProj_3 : ℝ) + 2) ^ B ≤ P)
    (carrier15 : ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F), 1 ≤ J →
      (∀ a, ht (c a) ≤ J) → (∀ l, ht (t l) ≤ k * J) → derivationAux_2 c t 𝒜.D ≠ 0 →
      (∀ j f i, ht (derivationAux_2 c t (𝒜.z j f i) / derivationAux_2 c t 𝒜.D) ≤ H * J) ∧
        ∀ j f, ht (derivationAux_2 c t (𝒜.β j f) / derivationAux_2 c t 𝒜.D) ≤ H * J) :
    ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F)
        (a : μ → InfinitePlace F → φ)
      (b : μ → FinitePlace F → φ), P * (RelativeForm.height c + logFinrank B' F) ≤ J →
          (∀ l, ht (t l) ≤ k * J) →
      derivationAux_2 c t 𝒜.D ≠ 0 → (∀ j f, derivationAux_2 c t (𝒜.β j f) ≠ 0) → (∀ i, derivationAux_2 c t (𝒜.ρ i) = 0) →
      (∀ j (w : InfinitePlace F) i, w (derivationAux_2 c t (𝒜.z j (a j w) i) / derivationAux_2 c t 𝒜.D) ≤ 1) →
      (∀ j (w : FinitePlace F) i, w (derivationAux_2 c t (𝒜.z j (b j w) i) / derivationAux_2 c t 𝒜.D) ≤ 1) →
      ¬ ∀ i < len, finrank ℚ F * J ≤
        infinitePlaceMult_2 (fun f => derivationAux_2 c t (𝒜.β (evalEqZero_3 i) f) / derivationAux_2 c t 𝒜.D) (a (evalEqZero_3 i))
            (b (evalEqZero_3 i)) := by
  classical
  subst hB
  obtain ⟨N, hMulBound_25, hCardEqBy_15⟩ := merge ζ φ (n * k) g₀ (H : ℝ) hg₀ (by exact_mod_cast hH)
  intro F _ _ J c t a b hJA httAux hD hβ hρ hinf hfin horder
  have house := Arithmetic.V.DegreeOneTransfer.finrankFinrankPos
  have hHouseEq : ∀ x : 𝓞 F, 0 ≤ varLocalHeight x := fun x => ((house F).2 x 0).2.2.2.1
  have inj := IsFractionRing.injective (𝓞 F) F
  have hNeA : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hd0Aux : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hs1 : 1 ≤ logFinrank B' F := ((logA F).2 B').1
  have hfE : cfAux_2 F ≤ logFinrank B' F := by
    rw [← (logA F).1]; exact ((logA F).2 1).2.2 _ (hB1.trans hBB')
  have hRels_3 : 1 ≤ cfAux_2 F := by rw [← (logA F).1]; exact ((logA F).2 1).1
  have hsB : logFinrank (SubringMvPolyCond periodPairDerivWeierstrassP) F ≤ logFinrank B' F := ((logA F).2 _).2.2 _ hBB'
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((continuousLinearMapProj_3 : ℝ) + 2) ^ SubringMvPolyCond periodPairDerivWeierstrassP := ⟨_, rfl⟩
  have hCastNonnegEq_5 : (0 : ℝ) ≤ continuousLinearMapProj_3 := Nat.cast_nonneg continuousLinearMapProj_3
  have hMvPolyEq_14 : (continuousLinearMapProj_3 : ℝ) + 2 ≤ Q := by
    rw [hQ]; exact le_self_pow₀ (by linarith) (by omega)
  have hAevalGtElim : 0 < Q := by linarith
  have hN' : 4 * (N : ℝ) + 4 ≤ continuousLinearMapProj_3 := by
    have : 4 * N + 4 ≤ continuousLinearMapProj_3 := by omega
    exact_mod_cast this
  have hRangeEqSumNonneg : 0 ≤ ∑ x, ht (c x) := Finset.sum_nonneg fun x _ => valueNonneg_18 _
  have hContDiffOnEq : RelativeForm.height c = 1 + ∑ x, ht (c x) := rfl
  have hPQ : 3 * Q * (RelativeForm.height c + logFinrank B' F) ≤ J :=
    le_trans (mul_le_mul_of_nonneg_right (hQ ▸ hP) (by linarith)) hJA
  have hQs : 2 * logFinrank B' F ≤ Q * logFinrank B' F :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have multinomialAux_2 : 2 * RelativeForm.height c ≤ Q * RelativeForm.height c :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hJ1 : 1 ≤ J := by linarith
  have hJ0Aux : 0 < J := by linarith
  have hRels_2 : cfAux_2 F ≤ J := by linarith
  have hSpanEq_3 : Q * (∑ x, ht (c x) + 2 * cfAux_2 F) ≤ J := by
    have h1 : Q * ∑ x, ht (c x) ≤ Q * RelativeForm.height c :=
      mul_le_mul_of_nonneg_left (by linarith) hAevalGtElim.le
    have h2 : Q * cfAux_2 F ≤ Q * logFinrank B' F := mul_le_mul_of_nonneg_left hfE hAevalGtElim.le
    linarith
  have hLogFinrankEqBy : Q * logFinrank (SubringMvPolyCond periodPairDerivWeierstrassP) F ≤ J := by
    have h1 : Q * logFinrank (SubringMvPolyCond periodPairDerivWeierstrassP) F ≤ Q * logFinrank B' F := mul_le_mul_of_nonneg_left hsB hAevalGtElim.le
    linarith
  have hdivAux : ∀ x : ℝ, Q * x ≤ J → x ≤ 1 / Q * J := fun x h => by
    rw [one_div_mul_eq_div, le_div_iff₀' hAevalGtElim]; exact h
  have hCBound_4 : ∑ x, ht (c x) + 2 * cfAux_2 F ≤ 1 / Q * J := hdivAux _ hSpanEq_3
  have hcJ : ∀ x, ht (c x) ≤ J := fun x => by
    have h1 : ht (c x) ≤ ∑ x, ht (c x) :=
      Finset.single_le_sum (fun y _ => valueNonneg_18 (c y)) (Finset.mem_univ x)
    linarith
  have hcg : ∑ x, ht (c x) + 2 * cfAux_2 F ≤ continuousLinearMapProj_3 * J := by
    have h1 : 1 / Q * J ≤ J := by
      rw [one_div_mul_eq_div, div_le_iff₀ hAevalGtElim]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Q by linarith) hJ0Aux.le
      linarith
    have h2 : 1 * J ≤ continuousLinearMapProj_3 * J := mul_le_mul_of_nonneg_right (by linarith) hJ0Aux.le
    linarith
  have h12 : 12 * (N * cfAux_2 F) ≤ J := by
    have h1 : 4 * (N : ℝ) * cfAux_2 F ≤ Q * cfAux_2 F :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : Q * cfAux_2 F ≤ Q * logFinrank B' F := mul_le_mul_of_nonneg_left hfE hAevalGtElim.le
    linarith
  have hNLeJ : (N : ℝ) * J ≤ continuousLinearMapProj_3 * J := mul_le_mul_of_nonneg_right (by linarith) hJ0Aux.le
  have hgJ : 1 / (continuousLinearMapProj_3 : ℝ) * J ≤ J / 4 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by linarith) hJ0Aux.le
  obtain ⟨mat8, pointSubmod_2, hMatrixPointSubmod_2, hMatrixPointSubmod, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, isSymmOneUnivEq, hSubNeNormPosIff, hDenominatorUniv, hytImpl⟩ := denominator F ι Finset.univ t
  have htBImpl : ∑ l ∈ Finset.univ, ht (t l) + 2 * cfAux_2 F ≤ continuousLinearMapProj_3 * J := by
    have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card ι * (k * J) :=
      calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : ι, (k : ℝ) * J := Finset.sum_le_sum fun l _ => httAux l
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hCardEq_77 : (card ι : ℝ) * k + 2 ≤ continuousLinearMapProj_3 := by exact_mod_cast eNNRealOfReal_9
    have h1 := mul_le_mul_of_nonneg_right hCardEq_77 hJ0Aux.le
    linarith
  obtain ⟨hz, formHeightAux_10⟩ := carrier15 F J c t hJ1 hcJ httAux hD
  have hm := fun j : μ => hCardEqBy_15 F J (fun f i => derivationAux_2 c t (𝒜.z j f i) / derivationAux_2 c t 𝒜.D)
    (fun f => derivationAux_2 c t (𝒜.β j f) / derivationAux_2 c t 𝒜.D) (a j) (b j) hRels_2 (hz j)
    (fun f => ⟨div_ne_zero (hβ j f) hD, formHeightAux_10 j f⟩) (hfin j) (hinf j)
  choose nn ww matrixAux_43 gg mat45 subalgebraAux_6 matrixSubalgebra_2 matrixSubalgebra_4 matrixSubalgebra_3 hmjAux using hm
  have real32 : ∀ j, 0 ≤ matrixSubalgebra_4 j ∧ 0 ≤ matrixSubalgebra_3 j := fun j => by
    obtain ⟨hLe_49, hyg, -, -, -, -, -, -, -, hS0, -, -⟩ := hmjAux j
    obtain ⟨pairIdentity, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
    exact ⟨(hHouseEq _).trans (hLe_49 pairIdentity true).2.1, (hHouseEq _).trans (hyg pairIdentity).1⟩
  let cs : Option γ → 𝓞 F := fun o => o.elim mat8 pointSubmod_2
  let zzA : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ → 𝓞 F := Sum.elim
    (Sum.elim (fun o => o.elim mt isSymmOneUnivEq)
      (fun q => Sum.elim
        (fun r => if r.2 = 2 then matrixAux_43 q.1 r.1 else if r.2 =
            3 then gg q.1 r.1 else nn q.1 r.1 (decide (r.2 = 1)))
        (fun r => if r = 0 then mat45 q.1 else subalgebraAux_6 q.1) q.2))
    (fun l => l.2.elim (matrixSubalgebra_2 l.1) fun r => ww l.1 r.1 r.2.1 r.2.2)
  let τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (continuousLinearMapProj_3 : ℝ))
      (fun q => Sum.elim
        (fun r => if r.2 = 2 then matrixSubalgebra_3 q.1 / J else if r.2 = 3 then (continuousLinearMapProj_3 : ℝ) else matrixSubalgebra_4 q.1 / J)
        (fun r => if r = 0 then (continuousLinearMapProj_3 : ℝ) else varLocalHeight (subalgebraAux_6 q.1) / J) q.2))
    (fun l => l.2.elim (continuousLinearMapProj_3 : ℝ) fun _ => matrixSubalgebra_4 l.1 / J)
  let xj : μ → LeadInlCarrier ι φ → 𝓞 F := fun j =>
    Sum.elim (fun o => zzA (.inl (.inl o))) fun v => zzA (.inl (.inr (j, v)))
  have hkeyAux : ∀ j P, derivationAux_2 cs (zzA ∘ Sum.inl) (rename (algebraMapEq_9 j) P) = derivationAux_2 cs (xj j) P :=
    fun j P => derivationEq_48 cs _ j P
  have hfam : ∀ j, derivationAux_2 cs (xj j) (den j) ≠ 0 ∧
      ∀ o, derivationAux_2 cs (xj j) (den j) * zzA (.inr (j, o)) = derivationAux_2 cs (xj j) (num j o) := by
    intro j
    obtain ⟨hLe_49, hyg, hNormEqLtOfLeOfLt_4, hMatrixHnorm, hU0Aux, hMem_28, hM0Aux, hValuePos_36, formHeightAux_9, hS0, hidAux, hnorm⟩ := hmjAux j
    have hxd : ∀ f s, xj j (LeadInlCarrier.polynomialMvPoly_5 f s) = nn j f s := by intro f s; cases s <;> rfl
    have hx2 : ∀ f, xj j (.inr (.inl (f, 2))) = matrixAux_43 j f := fun f => rfl
    have hx3 : ∀ f, xj j (.inr (.inl (f, 3))) = gg j f := fun f => rfl
    have hP := (hpres j F (fun o => algebraMap (𝓞 F) F (cs o))
        (fun v => algebraMap (𝓞 F) F (xj j v))).2 c t 0
      (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (hytImpl l (Finset.mem_univ _)).1)
      (by simp [evalDerivation, MvPLenD.val6])
    simp only [MvPLenD.val6, evalDerivation, Polynomial.eval₂_C] at hP
    obtain ⟨hHpost_3, -, hHpost_4⟩ := hP
    have hBallMembership_2 := fun r s => Arithmetic.V.DegreeOneTransfer.MvPowerSeriesCond.inrInlEqInr (n * k)
      (fun v => algebraMap (𝓞 F) F (xj j v)) (derivationAux_2 c t 𝒜.D) (fun f => derivationAux_2 c t (𝒜.β j f)) hD
          (hβ j) r s
    have hS : ∑ f, algebraMap (𝓞 F) F (xj j (.inr (.inl (f, 2)))) *
        algebraMap (𝓞 F) F (xj j (LeadInlCarrier.polynomialMvPoly_5 f true)) ^ (n * k) /
          (derivationAux_2 c t (𝒜.β j f) / derivationAux_2 c t 𝒜.D) =
        ∑ f, (matrixAux_43 j f : F) * nn j f true ^ (n * k) / (derivationAux_2 c t (𝒜.β j f) / derivationAux_2 c t 𝒜.D) := by
      simp only [hx2, hxd]
      try rfl
    have frameAux_2 : ∑ f, algebraMap (𝓞 F) F (xj j (.inr (.inl (f, 3)))) *
        algebraMap (𝓞 F) F (xj j (LeadInlCarrier.polynomialMvPoly_5 f false)) ^ (n * k) /
          (derivationAux_2 c t (𝒜.β j f) / derivationAux_2 c t 𝒜.D) =
        ∑ f, (gg j f : F) * nn j f false ^ (n * k) / (derivationAux_2 c t (𝒜.β j f) / derivationAux_2 c t 𝒜.D) := by
      simp only [hx3, hxd]
      try rfl
    have hprodA : ∏ f, derivationAux_2 c t (𝒜.β j f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ j f
    have hunit : IsUnit (derivationAux_2 (fun o => algebraMap (𝓞 F) F (cs o))
        (fun v => algebraMap (𝓞 F) F (xj j v)) (den j)) := by
      refine hHpost_3.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f =>
          isUnit_iff_ne_zero.mpr (hβ j f),
        ?_, ?_, ?_⟩
      · exact isUnit_iff_ne_zero.mpr (hNeA hMatrixPointSubmod_2)
      · exact isUnit_iff_ne_zero.mpr (hNeA hSubNeNormPosIff)
      · intro f s
        rw [hxd]
        exact isUnit_iff_ne_zero.mpr (hNeA (hLe_49 f s).1)
      · intro r
        fin_cases r
        · exact isUnit_iff_ne_zero.mpr (hNeA hU0Aux)
        · exact isUnit_iff_ne_zero.mpr (hNeA hM0Aux)
      · rw [hBallMembership_2, hS]
        exact isUnit_iff_ne_zero.mpr (mul_ne_zero hprodA hS0)
    have hden : algebraMap (𝓞 F) F (derivationAux_2 cs (xj j) (den j)) =
        derivationAux_2 (fun o => algebraMap (𝓞 F) F (cs o)) (fun v => algebraMap (𝓞 F) F (xj j v))
            (den j) :=
      Arithmetic.V.DegreeOneTransfer.MvPowerSeriesCond.algebraMapEqDerivation _ _ _
    have hrel := (hHpost_4 hunit (fun l => algebraMap (𝓞 F) F (zzA (.inr (j, l))))).mpr
        ⟨fun f s i => by
        change derivationAux_2 c t 𝒜.D * algebraMap (𝓞 F) F (ww j f s i) = _
        have hw : algebraMap (𝓞 F) F (ww j f s i) = algebraMap (𝓞 F) F (nn j f s) *
            (derivationAux_2 c t (𝒜.z j f i) / derivationAux_2 c t 𝒜.D) := ((hLe_49 f s).2.2 i).1
        rw [hxd, hw]
        field_simp, by
        rw [hBallMembership_2, hBallMembership_2, hS, frameAux_2]
        change algebraMap (𝓞 F) F (subalgebraAux_6 j) * _ =
          algebraMap (𝓞 F) F (mat45 j) * (_ + algebraMap (𝓞 F) F (matrixSubalgebra_2 j) * _)
        linear_combination (∏ f, derivationAux_2 c t (𝒜.β j f)) * hidAux⟩
    refine ⟨fun h0 => hunit.ne_zero (by rw [← hden, h0, map_zero]), fun o => inj ?_⟩
    rw [map_mul, hden, Arithmetic.V.DegreeOneTransfer.MvPowerSeriesCond.algebraMapEqDerivation]
    exact hrel o
  have hptAux : NumFieldDenMvPolyMonData (∏ j, rename (algebraMapEq_9 j) (den j))
      (fun l : μ × InrInlCarrier ζ φ => rename (algebraMapEq_9 l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1,
        rename (algebraMapEq_9 j) (den j)) continuousLinearMapProj_3 (SubringMvPolyCond periodPairDerivWeierstrassP) (1 / ((continuousLinearMapProj_3 : ℝ) + 2) ^ SubringMvPolyCond periodPairDerivWeierstrassP) J cs zzA τ mat8 := by
    rw [← hQ]
    refine ⟨hdivAux _ hLogFinrankEqBy, ?_, ?_, ?_, ?_, ⟨hMatrixPointSubmod_2, (arithmeticFinrankLe mat8).trans (hMatrixPointSubmod.trans hcg)⟩⟩
    · intro o
      cases o with
      | none => exact hMatrixPointSubmod.trans hCBound_4
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans hCBound_4
    · rintro ((o | ⟨j, ⟨f, r⟩ | r⟩) | ⟨j, o⟩)
      · cases o with
        | none => exact ⟨hDenominatorUniv.trans htBImpl, le_rfl⟩
        | some l => exact ⟨(hytImpl l (Finset.mem_univ _)).2.trans htBImpl, le_rfl⟩
      · obtain ⟨hLe_49, hyg, hNormEqLtOfLeOfLt_4, hMatrixHnorm, -⟩ := hmjAux j
        fin_cases r
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (nn j f false) ≤ matrixSubalgebra_4 j / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact (hLe_49 f false).2.1
          · change matrixSubalgebra_4 j / J ≤ continuousLinearMapProj_3
            rw [div_le_iff₀ hJ0Aux]; exact hNormEqLtOfLeOfLt_4.trans hNLeJ
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (nn j f true) ≤ matrixSubalgebra_4 j / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact (hLe_49 f true).2.1
          · change matrixSubalgebra_4 j / J ≤ continuousLinearMapProj_3
            rw [div_le_iff₀ hJ0Aux]; exact hNormEqLtOfLeOfLt_4.trans hNLeJ
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (matrixAux_43 j f) ≤ matrixSubalgebra_3 j / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact (hyg f).1
          · change matrixSubalgebra_3 j / J ≤ continuousLinearMapProj_3
            rw [div_le_iff₀ hJ0Aux]; exact hMatrixHnorm.trans hNLeJ
        · refine ⟨?_, le_rfl⟩
          change varLocalHeight (gg j f) ≤ continuousLinearMapProj_3 * J
          exact (hyg f).2.trans hNLeJ
      · obtain ⟨-, -, -, -, -, hMem_28, -, hValuePos_36, -⟩ := hmjAux j
        fin_cases r
        · refine ⟨?_, le_rfl⟩
          change varLocalHeight (mat45 j) ≤ continuousLinearMapProj_3 * J
          exact hMem_28.trans hNLeJ
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (subalgebraAux_6 j) ≤ varLocalHeight (subalgebraAux_6 j) / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']
          · change varLocalHeight (subalgebraAux_6 j) / J ≤ continuousLinearMapProj_3
            rw [div_le_iff₀ hJ0Aux]
            exact (hValuePos_36.trans (mul_le_mul_of_nonneg_left hRels_2 (Nat.cast_nonneg N))).trans hNLeJ
      · obtain ⟨hLe_49, -, hNormEqLtOfLeOfLt_4, -, -, -, -, -, formHeightAux_9, -⟩ := hmjAux j
        cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change varLocalHeight (matrixSubalgebra_2 j) ≤ continuousLinearMapProj_3 * J
          exact formHeightAux_9.trans hNLeJ
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change varLocalHeight (ww j f s i) ≤ matrixSubalgebra_4 j / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact ((hLe_49 f s).2.2 i).2
          · change matrixSubalgebra_4 j / J ≤ continuousLinearMapProj_3
            rw [div_le_iff₀ hJ0Aux]; exact hNormEqLtOfLeOfLt_4.trans hNLeJ
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => by rw [hkeyAux]; exact (hfam j).1
    · rintro ⟨j, o⟩
      change derivationAux_2 cs (zzA ∘ Sum.inl) (∏ j, rename (algebraMapEq_9 j) (den j)) * zzA (.inr (j, o)) =
        derivationAux_2 cs (zzA ∘ Sum.inl) (rename (algebraMapEq_9 j) (num j o) * ∏ j' ∈ Finset.univ.erase j,
          rename (algebraMapEq_9 j') (den j'))
      rw [map_prod, map_mul, map_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [hkeyAux]
      rw [mul_right_comm, (hfam j).2 o]
  have hDenBound : ∀ i, derivationAux_2 cs (zzA ∘ Sum.inl) (ρ' i) = 0 := by
    intro i
    apply inj
    have h := hLamBd4 F (fun g => algebraMap (𝓞 F) F (cs g))
        (fun l => algebraMap (𝓞 F) F ((zzA ∘ Sum.inl) l)) c t
      (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (hytImpl l (Finset.mem_univ _)).1) i
    rw [Arithmetic.V.DegreeOneTransfer.MvPowerSeriesCond.algebraMapEqDerivation, h, hρ i, mul_zero, map_zero]
  have hγ : ∀ i < len, 0 ≤ varLocalHeight (subalgebraAux_6 (evalEqZero_3 i)) / J + matrixSubalgebra_3 (evalEqZero_3 i) / J + ((n * k : ℕ) : ℝ) *
      (matrixSubalgebra_4 (evalEqZero_3 i) / J) ∧
      (varLocalHeight (subalgebraAux_6 (evalEqZero_3 i)) / J + matrixSubalgebra_3 (evalEqZero_3 i) / J + ((n * k : ℕ) : ℝ) * (matrixSubalgebra_4 (evalEqZero_3 i) / J) + 1 / continuousLinearMapProj_3) * J ≤
        logNorm (zzA (.inl (.inr (evalEqZero_3 i, .inr 0)))) := by
    intro i hi
    obtain ⟨-, -, -, -, -, -, -, hValuePos_36, -, -, -, hnorm⟩ := hmjAux (evalEqZero_3 i)
    refine ⟨add_nonneg (add_nonneg (div_nonneg (hHouseEq _) hJ0Aux.le) (div_nonneg (real32 _).2 hJ0Aux.le))
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (real32 _).1 hJ0Aux.le)), ?_⟩
    change _ ≤ logNorm (mat45 (evalEqZero_3 i))
    have subgroupZMod_3 : J ≤ infinitePlaceMult_2 (fun f => derivationAux_2 c t (𝒜.β (evalEqZero_3 i) f) / derivationAux_2 c t 𝒜.D) (a (evalEqZero_3 i))
        (b (evalEqZero_3 i)) /
        finrank ℚ F := by
      rw [le_div_iff₀ hd0Aux]; linarith only [horder i hi]
    have expand : (varLocalHeight (subalgebraAux_6 (evalEqZero_3 i)) / J + matrixSubalgebra_3 (evalEqZero_3 i) / J + ((n * k : ℕ) : ℝ) *
        (matrixSubalgebra_4 (evalEqZero_3 i) / J) + 1 / continuousLinearMapProj_3) * J =
        varLocalHeight (subalgebraAux_6 (evalEqZero_3 i)) + matrixSubalgebra_3 (evalEqZero_3 i) + ((n * k : ℕ) : ℝ) * matrixSubalgebra_4 (evalEqZero_3 i) + 1 / continuousLinearMapProj_3 * J := by
      rw [add_mul, add_mul, add_mul, div_mul_cancel₀ _ hJ0Aux.ne', div_mul_cancel₀ _ hJ0Aux.ne',
          mul_assoc,
        div_mul_cancel₀ _ hJ0Aux.ne']
    refine expand.trans_le ?_
    have h1 : matrixSubalgebra_3 (evalEqZero_3 i) + ((n * k : ℕ) : ℝ) * matrixSubalgebra_4 (evalEqZero_3 i) + J - N * cfAux_2 F ≤
        logNorm (mat45 (evalEqZero_3 i)) := by
      linarith only [hnorm, subgroupZMod_3]
    linarith only [h1, hValuePos_36, h12, hgJ, hJ0Aux]
  refine formula (Option γ) (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) (μ × InrInlCarrier ζ φ) κ _ _ ρ'
    (fun a => .inr (evalEqZero_3 a, .inr 0)) n len periodPairDerivWeierstrassP continuousLinearMapProj_3 hn hyL hyg hden hnum boundedDegree_142 F J
    (fun a => varLocalHeight (subalgebraAux_6 (evalEqZero_3 a)) / J + matrixSubalgebra_3 (evalEqZero_3 a) / J + ((n * k : ℕ) : ℝ) * (matrixSubalgebra_4 (evalEqZero_3 a) / J)) cs zzA
        τ mat8 hptAux
    hDenBound hγ ?_
  intro p _ s hp hsN
  have hu : s mat8 * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
  have hcWImpl : ∀ g, (s ∘ cs) (some g) = (s ∘ cs) none * (↑hsN.unit⁻¹ * s (pointSubmod_2 g)) := fun g => by
    change s (pointSubmod_2 g) = s mat8 * (↑hsN.unit⁻¹ * s (pointSubmod_2 g))
    rw [← mul_assoc, hu, one_mul]
  exact input γ ι ζ φ μ κ 𝒜 n k len infinitePlaceAux_43 evalEqZero_3 den cof num ρ' hn hpres hgIImpl hBB_2 boundedDegreeDen_2 hLamBd4 p
      (s ∘ cs) _ hcWImpl
    (hchain p (hKStrictBound.trans hp) _) τ (fun j => matrixSubalgebra_4 j / J) (fun j => matrixSubalgebra_3 j / J)
    (fun j => ⟨div_nonneg (real32 j).1 hJ0Aux.le, fun f =>
        ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩⟩)
    continuousLinearMapProj_3 hLe_48
end Arithmetic.FixedDegree
end
end

/- P.M87342 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V
open Arithmetic.V.DegreeOneTransfer (specialize)
open Arithmetic.V.EffectiveForm (BddDegA)
open Arithmetic.V.EffectiveForm.MatFld.FiniteOfDegreeEqTotalDegreeTheory (boundedDegreeMvPoly boundedDegree_21)
open Arithmetic.V.EffectiveForm.CardAbs.PolyMvPolyCond_5 (boundedDegree_6 boundedDegree_3 boundedDegree)
open Arithmetic.V.EffectiveForm.HeightBounds.MvPolyIsHomogCond_11 (boundedDegreeRename)
open Arithmetic.V.DegreeOneTransfer.SubstitutionMonTheory (renameEq)
open Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalities.NormAlgebraMapMulSuccTheory (boundedDegreeMvPoly_2)
variable {γ α β κ : Type}
/-- 定义mvPolyAux_351的取值规则。 -/
def mvPolyAux_351 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) : Option (β ⊕ κ) → MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ
  | some (.inl l) => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | some (.inr i) => rename (Sum.map id (Sum.inl ∘ Sum.inl)) (ρ i)
  | none => X (.inr (.inr true)) - (1 + X (.inr (.inr false)) * rename
              (Sum.map id (Sum.inl ∘ Sum.inl)) den)
/-- 化简后证明specialize恒等式。 -/
theorem mvPolyEq_110 {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) (c : γ → R)
    (i : Option (β ⊕ κ)) :
    specialize c (mvPolyAux_351 den num ρ i) =
      mvPolyAux_88 (specialize c den) (fun l => specialize c (num l))
          (fun i => specialize c (ρ i)) i := by
  have hX : ∀ v : (α ⊕ β) ⊕ Bool, specialize c
      (X (Sum.inr v) : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P - Q) =
      specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have haddAux : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P + Q) =
      specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P * Q) =
      specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have honeA : specialize c (1 : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ) = 1 := map_one _
  rcases i with _ | l | i
  · simp only [mvPolyAux_351, mvPolyAux_88, hsub, haddAux, hmul, honeA, hX, renameEq]
  · simp only [mvPolyAux_351, mvPolyAux_88, hsub, hmul, hX, renameEq]
  · simp only [mvPolyAux_351, mvPolyAux_88, renameEq]
/-- 由整数约束推出BddDegA。 -/
theorem boundedDegreeMvPoly_28 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) {g : ℕ} (hden : BddDegA g den) (hnum : ∀ l, BddDegA g (num l))
    (hρ : ∀ i, BddDegA g (ρ i)) (i : Option (β ⊕ κ)) :
        BddDegA (2 * g + 4) (mvPolyAux_351 den num ρ i) := by
  rcases i with _ | l | i
  · simp only [mvPolyAux_351]
    have h1 := boundedDegree_3 (boundedDegreeMvPoly (Sum.inr (Sum.inr false) : γ ⊕ ((α ⊕ β) ⊕ Bool)))
      (boundedDegreeRename (Sum.map id (Sum.inl ∘ Sum.inl)) hden)
    have h2 := boundedDegree_6 (boundedDegree (Nat.zero_le (1 + g)) boundedDegreeMvPoly_2) h1
    exact boundedDegree (by omega) (boundedDegree_21
        (boundedDegree (by omega : 1 ≤ 1 + g + 1) (boundedDegreeMvPoly _)) h2)
  · simp only [mvPolyAux_351]
    exact boundedDegree (by omega) (boundedDegree_21 (boundedDegree_3 (boundedDegreeRename _ hden) (boundedDegreeMvPoly _))
      (boundedDegree (by omega) (boundedDegreeRename _ (hnum l))))
  · simp only [mvPolyAux_351]
    exact boundedDegree (by omega) (boundedDegreeRename _ (hρ i))
/-- 改写后证明求值为零。 -/
theorem evalEqZero_41 {R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R)
    (ρ : κ → MvPolynomial α R) (x : (α ⊕ β) ⊕ Bool → R)
    (hw : ∀ l, eval (fun a => x (.inl (.inl a))) den * x (.inl (.inr l)) =
        eval (fun a => x (.inl (.inl a))) (num l))
    (hρ : ∀ i, eval (fun a => x (.inl (.inl a))) (ρ i) = 0)
    (hU : x (.inr true) = 1 + x (.inr false) * eval (fun a => x (.inl (.inl a))) den)
    (i : Option (β ⊕ κ)) :
    eval x (mvPolyAux_88 den num ρ i) = 0 := by
  have hr : ∀ P : MvPolynomial α R, eval x (rename (Sum.inl ∘ Sum.inl) P) =
      eval (fun a => x (.inl (.inl a))) P :=
    fun P => by rw [eval_rename]; rfl
  rcases i with _ | l | i
  · simp only [mvPolyAux_88, map_sub, map_add, map_mul, map_one, eval_X, hr, hU, sub_self]
  · simp only [mvPolyAux_88, map_sub, map_mul, eval_X, hr, hw, sub_self]
  · simp only [mvPolyAux_88, hr, hρ]
end Arithmetic.FixedDegree
end
end

/- P.M24708 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam
  Arithmetic.submoduleMatrix.RationalPointAux modularCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.DegreeOneTransfer (specialize XEqGetCond LeadInlCarrier InrInlCarrier)
open Arithmetic.V.EffectiveForm (BddDegA NumFieldQuotOfSizeCond)
open AbcStatement (ht)
open Fintype (card)
/-- 取该量为(n + 3) * g。 -/
def arithmeticFixedDegree_12 (n g : ℕ) : ℕ := (n + 3) * g
/-- 由exLogCard构造该量。 -/
def arithmeticFixedDegree_10 (n g : ℕ) : ℕ := exLogCard 0 1 (arithmeticFixedDegree_12 n g) + 4 * g
/-- 由exLogCard构造该量。 -/
def arithmeticFixedDegree_8 (g : ℕ) : ℕ := exLogCard 0 1 g * (g * g + g + 1)
/-- 定义该量的取值规则。 -/
def arithmeticFixedDegree_17 (n g : ℕ) : ℕ := arithmeticFixedDegree_8 g + arithmeticFixedDegree_12 n g
/-- 取该量为5 * y + 1。 -/
def arithmeticFixedDegree_11 (y : ℕ) : ℕ := 5 * y + 1
/-- 用幂运算定义该量。 -/
def arithmeticFixedDegree_16 (n y g : ℕ) : ℕ := (arithmeticFixedDegree_10 n g + 2) ^ 20 + 4 * exLogCard 0 1
    (arithmeticFixedDegree_17 n g) + 4 + arithmeticFixedDegree_11 y +
  g * exLogCard 0 1 (arithmeticFixedDegree_12 n g) + 2 * arithmeticFixedDegree_10 n g + g * g + 2 * g + 2
/-- 改写后证明exLogCard的上界。 -/
private theorem powBoundAux_266 (bGt : MonotoneCondCond) (b : ℕ) : exLogCard 0 1 b ≤ (b + 2) ^ 11 ^ 18 := by
  have h := (bGt 0).2.1 9 b
  rw [zero_add, zero_add, show (2 : ℕ) * 9 = 18 from rfl] at h
  change (arithmeticAux 0)^[9 ^ 1] b ≤ _
  rw [pow_one]
  exact h
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_649 {L : ℕ → ℕ} {c : ℕ} (hL : ∀ b, L b ≤ (b + 2) ^ c) (hc : 1 ≤ c)
    {n y g : ℕ}
    (hny : n ≤ y) (hyg : y ≤ g) (hg : 1 ≤ g) :
    (L ((n + 3) * g) + 4 * g + 2) ^ 20 + 4 * L (L g * (g * g + g + 1) + (n + 3) * g) + 4 +
        (5 * y + 1) +
      g * L ((n + 3) * g) + 2 * (L ((n + 3) * g) + 4 * g) + g * g + 2 * g + 2 + 2 ≤
      (g + 2) ^ ((c + 3) * c + 40 * c + 43) := by
  obtain ⟨d, hd⟩ : ∃ d, d = (c + 3) * c := ⟨_, rfl⟩
  have hdc : c ≤ d := by rw [hd]; exact Nat.le_mul_of_pos_left c (by omega)
  have mono : ∀ {i j : ℕ}, i ≤ j → (g + 2) ^ i ≤ (g + 2) ^ j :=
      fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨s, hs⟩ : ∃ s, s = (n + 3) * g := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = L g * (g * g + g + 1) := ⟨_, rfl⟩
  rw [← hs, ← hh]
  have hEval6 : s + 2 ≤ (g + 2) ^ 2 := by
    have := Nat.mul_le_mul_right g (show n + 3 ≤ g + 3 by omega)
    have e : (g + 2) ^ 2 = (g + 3) * g + g + 4 := by ring
    rw [hs, e]
    omega
  have hPowEq_393 : L s ≤ (g + 2) ^ (2 * c) :=
    calc L s ≤ (s + 2) ^ c := hL _
      _ ≤ ((g + 2) ^ 2) ^ c := Nat.pow_le_pow_left hEval6 c
      _ = (g + 2) ^ (2 * c) := (pow_mul _ _ _).symm
  obtain ⟨X, hX⟩ : ∃ X, X = (g + 2) ^ (2 * c) := ⟨_, rfl⟩
  have hsq : (g + 2) ^ 2 ≤ X := by
    rw [hX]
    exact mono (by omega)
  have hPowEqBy_127 : L s + 4 * g + 2 ≤ (g + 2) ^ (2 * c + 1) := by
    rw [pow_succ, ← hX]
    rw [← hX] at hPowEq_393
    have e : X * (g + 2) = X * g + 2 * X := by ring
    have e2 : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
    rw [e]
    omega
  have carrier15 : h ≤ (g + 2) ^ (c + 2) := by
    rw [pow_add, hh]
    have e : (g + 2) ^ 2 = g * g + g + 1 + (3 * g + 3) := by ring
    exact Nat.mul_le_mul (hL g) (by rw [e]; exact Nat.le_add_right _ _)
  have hCardEqBy_15 : h + s + 2 ≤ (g + 2) ^ (c + 3) := by
    have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (c + 2) := mono (by omega)
    obtain ⟨Y, hY⟩ : ∃ Y, Y = (g + 2) ^ (c + 2) := ⟨_, rfl⟩
    rw [← hY] at h1 carrier15
    have e : Y * (g + 2) = Y * g + 2 * Y := by ring
    rw [pow_succ, ← hY, e]
    omega
  have hPowEq_316 : L (h + s) ≤ (g + 2) ^ d :=
    calc L (h + s) ≤ (h + s + 2) ^ c := hL _
      _ ≤ ((g + 2) ^ (c + 3)) ^ c := Nat.pow_le_pow_left hCardEqBy_15 c
      _ = (g + 2) ^ d := by rw [hd, pow_mul]
  obtain ⟨M, hM⟩ : ∃ M, M = (g + 2) ^ (d + 40 * c + 40) := ⟨_, rfl⟩
  have a1 : (L s + 4 * g + 2) ^ 20 ≤ M := by
    have h1 := Nat.pow_le_pow_left hPowEqBy_127 20
    rw [← pow_mul] at h1
    refine h1.trans ?_
    rw [hM]
    exact mono (by omega)
  have a2 : L (h + s) ≤ M := by
    refine hPowEq_316.trans ?_
    rw [hM]
    exact mono (by omega)
  have a3 : (g + 2) ^ (2 * c + 1) ≤ M := by
    rw [hM]
    exact mono (by omega)
  have a4A : g * L s ≤ M := by
    refine le_trans ?_ a3
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul hPowEq_393 (by omega)
  have ackBd2 : g * g + 7 * g + 9 ≤ 4 * M := by
    have : (g + 2) ^ 2 ≤ M := by
      rw [hM]
      exact mono (by omega)
    have e : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
    omega
  have toIntegerAux : 12 ≤ (g + 2) ^ 3 := by
    have := Nat.pow_le_pow_left (show 3 ≤ g + 2 by omega) 3
    omega
  calc (L s + 4 * g + 2) ^ 20 + 4 * L (h + s) + 4 + (5 * y + 1) + g * L s + 2 *
        (L s + 4 * g) + g * g + 2 * g + 2
        + 2 ≤ 12 * M := by omega
    _ ≤ (g + 2) ^ 3 * M := Nat.mul_le_mul_right M toIntegerAux
    _ = (g + 2) ^ ((c + 3) * c + 40 * c + 43) := by
      rw [hM, ← pow_add, ← hd]
      congr 1
      omega
/-- 由整数约束推出乘积的上界。 -/
private theorem logBound_6 {c : ℕ} (hc : c ≤ 10 ^ 19) {y : ℕ} (hy : 1 ≤ y) :
    (c + 3) * c + 40 * c + 43 + 1 ≤ (y + 2) ^ 100 :=
  calc (c + 3) * c + 40 * c + 43 + 1 ≤ (10 ^ 19 + 3) * 10 ^ 19 + 40 * 10 ^ 19 + 44 := by
        have := Nat.mul_le_mul (show c + 3 ≤ 10 ^ 19 + 3 by omega) hc
        omega
    _ ≤ 3 ^ 100 := by norm_num
    _ ≤ (y + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_835 {S G E B T : ℕ} (hS : S ≤ G ^ E) (hG : 3 ≤ G) (hB : 1 ≤ B)
    (hT : (E + 1) * B ≤ T) : 3 * S ^ B ≤ G ^ T :=
  calc 3 * S ^ B ≤ G * (G ^ E) ^ B := Nat.mul_le_mul hG (Nat.pow_le_pow_left hS B)
    _ = G ^ (E * B + 1) := by rw [← pow_mul, pow_succ, mul_comm]
    _ ≤ G ^ T := Nat.pow_le_pow_right (by omega) (by rw [add_mul, one_mul] at hT; omega)
/-- 由多项式不等式推出幂的上界。 -/
theorem powBoundAux_270 (bGt : MonotoneCondCond) {n y g : ℕ} (hn : 0 < n) (hny : n ≤ y) (hyg : y ≤ g) :
    (arithmeticFixedDegree_11 y + 2) ^ (2 * 10 ^ 19) ≤ (y + 2) ^ 10 ^ 20 ∧
      3 * ((arithmeticFixedDegree_16 n y g : ℝ) + 2) ^ ((arithmeticFixedDegree_11 y + 2) ^ (2 * 10 ^ 19)) ≤
          ((g : ℝ) + 2) ^ ((y + 2) ^ 10 ^ 20) := by
  have hy : 1 ≤ y := by omega
  have hpos : 0 < y + 2 := by omega
  have hB : (arithmeticFixedDegree_11 y + 2) ^ (2 * 10 ^ 19) ≤ (y + 2) ^ (6 * 10 ^ 19) :=
    calc (arithmeticFixedDegree_11 y + 2) ^ (2 * 10 ^ 19) ≤ ((y + 2) ^ 3) ^ (2 * 10 ^ 19) :=
          Nat.pow_le_pow_left (by
            have h3 := Nat.mul_le_mul (show 3 ≤ y + 2 by omega) (show 3 ≤ y + 2 by omega)
            rw [pow_succ, pow_two]
            unfold arithmeticFixedDegree_11
            nlinarith) _
      _ = (y + 2) ^ (6 * 10 ^ 19) := by rw [← pow_mul, show 3 * (2 * 10 ^ 19) =
                                          6 * 10 ^ 19 by norm_num]
  refine ⟨hB.trans (Nat.pow_le_pow_right hpos (by norm_num)), ?_⟩
  have hS : arithmeticFixedDegree_16 n y g + 2 ≤ _ :=
    powBoundAux_649 (powBoundAux_266 bGt) (Nat.one_le_pow _ _ (by norm_num)) hny hyg (by omega)
  have hE := logBound_6 (c := 11 ^ 18) (by norm_num) hy
  have hB1 : 1 ≤ (arithmeticFixedDegree_11 y + 2) ^ (2 * 10 ^ 19) := Nat.one_le_pow _ _ (by omega)
  generalize (arithmeticFixedDegree_11 y + 2) ^ (2 * 10 ^ 19) = B at hB hB1 ⊢
  have hT : ((11 ^ 18 + 3) * 11 ^ 18 + 40 * 11 ^ 18 + 43 + 1) * B ≤ (y + 2) ^ 10 ^ 20 :=
    calc ((11 ^ 18 + 3) * 11 ^ 18 + 40 * 11 ^ 18 + 43 + 1) * B ≤
          (y + 2) ^ 100 * (y + 2) ^ (6 * 10 ^ 19) :=
          Nat.mul_le_mul hE hB
      _ = (y + 2) ^ (100 + 6 * 10 ^ 19) := (pow_add _ _ _).symm
      _ ≤ (y + 2) ^ 10 ^ 20 := Nat.pow_le_pow_right hpos (by norm_num)
  generalize (y + 2) ^ 10 ^ 20 = T at hT ⊢
  have h := powBoundAux_835 hS (by omega : 3 ≤ g + 2) hB1 hT
  exact_mod_cast h
end Arithmetic.FixedDegree
end
end

/- P.M50854 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial NumberField Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.EffectiveForm (BddDegA)
/-- 由多项式不等式推出乘积至少为一。 -/
theorem oneLeDerivation (bGt : NumFieldLogFinrankCond) (cancel : NumFieldCond_5) {G : ℕ → ℕ}
    (bound : EffectiveForm.MatFld.MvPolyBddDegreeCond_2 G) {γ α β : Type} (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) {g B : ℕ} (hden : BddDegA g den) (hB : 1 ≤ B) {F : Type}
        [Field F]
    [NumberField F] {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F}
    (hP : NumFieldDenMvPolyMonData den num g B ρ J c z τ M) (kAux : 0 < ρ) (hρ : ρ ≤ 1 / 2) :
    1 ≤ J ∧ 1 ≤ ρ * J ∧ varLocalHeight (derivationAux_2 c (z ∘ Sum.inl) den) ≤ G g * ((g + 1) * J) ∧
      ∃ a : 𝓞 F, varLocalHeight a ≤ J + 2 ∧ J ≤ logNorm (1 + a * derivationAux_2 c (z ∘ Sum.inl) den) ∧
        varLocalHeight (1 + a * derivationAux_2 c (z ∘ Sum.inl) den) ≤ (G g * (g + 1) + 4) * J := by
  obtain ⟨hfE, hSLImpl⟩ := bGt F
  have hl := Arithmetic.V.DegreeOneTransfer.finrankFinrankPos F
  have hRels_3 : 1 ≤ cfAux_2 F := hfE ▸ (hSLImpl 1).1
  have hMulEqLog : cfAux_2 F ≤ ρ * J := by rw [← hfE]; exact ((hSLImpl 1).2.2 B hB).trans hP.logA
  have hJ0Aux : 0 < J := pos_of_mul_pos_right (by linarith) kAux.le
  have hMulEqMulLeOfLeOneLeft_2 : ρ * J ≤ J / 2 := by nlinarith
  have hMulEq_23 : 1 ≤ ρ * J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hMulEq_10 : J ≤ (g + 1) * J := by nlinarith
  have hgJ : (g : ℝ) * J ≤ (g + 1) * J := by nlinarith
  have hDle : varLocalHeight (derivationAux_2 c (z ∘ Sum.inl) den) ≤ G g * ((g + 1) * J) :=
    ((bound γ α den g hden).2 F c ((g + 1) * J) (hJ1.trans hMulEq_10)
      (fun j => (hP.small j).trans (by linarith))).2 (z ∘ Sum.inl) fun l =>
        ((hP.size (.inl l)).1.trans
          (mul_le_mul_of_nonneg_right (hP.size (.inl l)).2 hJ0Aux.le)).trans hgJ
  refine ⟨hJ1, hMulEq_23, hDle, ?_⟩
  obtain ⟨a, ha, hU⟩ := cancel F (derivationAux_2 c (z ∘ Sum.inl) den) (J + 1) hP.denNeZero (by linarith)
  refine ⟨a, by linarith, by linarith, ?_⟩
  have h1 := (hl.2 1 (a * derivationAux_2 c (z ∘ Sum.inl) den)).2.1
  rw [Arithmetic.Variants.UniformVojtaSteps.BirationalData.DegreeApplyMonTheory.valueEqZero_122 Arithmetic.V.DegreeOneTransfer.finrankFinrankPos,
    max_eq_right (hl.2 _ 0).2.2.2.1] at h1
  have h2 := (hl.2 a (derivationAux_2 c (z ∘ Sum.inl) den)).1
  have h4 : ((G g : ℝ) * (g + 1) + 4) * J = G g * ((g + 1) * J) + 4 * J := by ring
  linarith
end Arithmetic.FixedDegree
end
end

/- P.M43174 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V
open Arithmetic.V.EffectiveForm (BddDegA)
section SystemLeadCond
variable {γ ι ω : Type}
/-- 以求和定义supportCoeff_2。 -/
private def supportCoeff_2 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 改写后证明supportCoeff_2恒等式。 -/
private theorem supportCoeffEqCoeff {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : supportCoeff_2 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]
/-- 改写后证明和式的上界。 -/
private theorem supportCoeffBound_6 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  rw [supportCoeffEqCoeff (support_add (p := P) (q := Q)),
    supportCoeffEqCoeff (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)
/-- 改写后证明supportCoeff_2恒等式。 -/
private theorem supportCoeffLeNatAbs_2 {σ : Type} (m : σ →₀ ℕ) (a : ℤ) :
    supportCoeff_2 (monomial m a) = a.natAbs := by
  classical
  unfold supportCoeff_2
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]
/-- 改写后证明和式的上界。 -/
private theorem supportCoeffBound_4 {σ κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, supportCoeff_2 (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeff_2]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (supportCoeffBound_6 _ _).trans (Nat.add_le_add_left ih _)
/-- 逐点定义elimInl_3。 -/
private def elimInl_3 : γ ⊕ ι → Option γ ⊕ Option ι ⊕ ω :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))
/-- 逐点定义sumElimAux_2。 -/
private def sumElimAux_2 (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => e) (fun _ => 0) v
/-- 逐点定义sumElimAux。 -/
private def sumElimAux (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => 0) (fun _ => e) v
/-- 改写后证明和式恒等式。 -/
private theorem sumElimEqSum (s : γ ⊕ ι →₀ ℕ) :
    sumElimAux_2 s + sumElimAux s = s.sum fun _ e => e := by
  unfold sumElimAux_2 sumElimAux
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp
/-- 由s.mapDomain构造mapDomainElimInl。 -/
private def mapDomainElimInl (ω : Type) (K : ℕ) (s : γ ⊕ ι →₀ ℕ) : Option γ ⊕ Option ι ⊕ ω →₀ ℕ :=
  s.mapDomain elimInl_3 + Finsupp.single (.inl none) (K - sumElimAux_2 s) +
    Finsupp.single (.inr (.inl none)) (K - sumElimAux s)
/-- 以求和定义evalNe2。 -/
private def evalNe2 (ω : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial (Option γ ⊕ Option ι ⊕ ω) ℤ :=
  ∑ s ∈ P.support, monomial (mapDomainElimInl ω K s) (P.coeff s)
/-- 化简后证明derivationAux_2恒等式。 -/
private theorem derivationEqProd {κ μ R : Type} [CommRing R] (c : κ → R) (x : μ → R)
    (m : κ ⊕ μ →₀ ℕ) (a : ℤ) :
    derivationAux_2 c x (monomial m a) = a * m.prod fun v e => Sum.elim c x v ^ e := by
  simp [derivationAux_2, eval₂_monomial]
/-- 改写后证明幂恒等式。 -/
private theorem prodEqSumElim {R : Type} [CommRing R] (N M : R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v e => Sum.elim (fun _ => N) (fun _ => M) v ^ e) =
      N ^ sumElimAux_2 s * M ^ sumElimAux s := by
  unfold sumElimAux_2 sumElimAux Finsupp.sum Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp
/-- 由整数约束推出derivationAux_2恒等式。 -/
private theorem derivationEqInl (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hK : P.totalDegree ≤ K)
    {R : Type} [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ ω → R) (c : γ → R) (t : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    derivationAux_2 c' x (evalNe2 ω K P) = (c' none * x (.inl none)) ^ K * derivationAux_2 c t P := by
  have hvAux : ∀ v, Sum.elim c' x (elimInl_3 (ω := ω) v) =
      Sum.elim (fun _ => c' none) (fun _ => x (.inl none)) v * Sum.elim c t v := by
    rintro (g | l) <;> simp [elimInl_3, hc, hx]
  have hmonAux : ∀ s ∈ P.support, derivationAux_2 c' x (monomial (mapDomainElimInl ω K s) (P.coeff s)) =
      (c' none * x (.inl none)) ^ K * derivationAux_2 c t (monomial s (P.coeff s)) := by
    intro s hs
    have hd := (le_totalDegree hs).trans hK
    have hlr := sumElimEqSum s
    have e1 : c' none ^ sumElimAux_2 s * c' none ^ (K - sumElimAux_2 s) = c' none ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have e2 :
        x (.inl none) ^ sumElimAux s * x (.inl none) ^ (K - sumElimAux s) = x (.inl none) ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [derivationEqProd, derivationEqProd, mapDomainElimInl,
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ => pow_add _ _ _)]
    simp only [hvAux, mul_pow, Finsupp.prod_mul, prodEqSumElim, Sum.elim_inl, Sum.elim_inr]
    rw [← e1, ← e2]
    ring
  simp only [evalNe2, map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl hmonAux
/-- 由整数约束推出BddDegA。 -/
private theorem boundedDegreeEvalDistinct (K : ℕ) {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : BddDegA K P) :
    BddDegA (2 * K) (evalNe2 ω K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hd := (le_totalDegree hs).trans hP.1
    have hlr := sumElimEqSum s
    rw [mapDomainElimInl, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    change (s.sum fun _ e => e) + _ + _ ≤ _
    simp only [id_eq]
    omega
  · have h : supportCoeff_2 (evalNe2 ω K P) ≤ supportCoeff_2 P :=
      (supportCoeffBound_4 _ _).trans_eq (by simp only [supportCoeffLeNatAbs_2]; rfl)
    exact h.trans (hP.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
end SystemLeadCond
/-- 由evalNe2推出所需的ρ'存在。 -/
theorem inlEq_24 {γ ι κ ω : Type} (ρ : κ → MvPolynomial (γ ⊕ ι) ℤ) (K : ℕ)
    (hρ : ∀ i, BddDegA K (ρ i)) :
    ∃ ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ ω) ℤ, (∀ i, BddDegA (2 * K) (ρ' i)) ∧
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ ω → R) (c : γ → R) (t : ι → R),
        (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ i, derivationAux_2 c' x (ρ' i) = (c' none * x (.inl none)) ^ K * derivationAux_2 c t (ρ i) :=
  ⟨fun i => evalNe2 ω K (ρ i), fun i => boundedDegreeEvalDistinct K (hρ i),
    fun _ _ c' x c t hc hx i => derivationEqInl K (ρ i) (hρ i).1 c' x c t hc hx⟩
end Arithmetic.FixedDegree
end
end

/- P.M78713 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.submoduleMatrix.RationalPointAux modularCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.DegreeOneTransfer (specialize)
open Arithmetic.V.EffectiveForm (BddDegA)
open Arithmetic.Variants.UniformVojtaSteps.BirationalData (mvPolyInductionOn)
open Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond.IdealBirationalCond (mulEqAdd_7 finrankFinrankPosLe)
open Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalities.NormAlgebraMapMulSuccTheory (mvPolyInductionOnEq coeffNeZero_2)
open Fintype (card)
/-- 验证exLogCard的上界。 -/
private theorem leRflLe_3 (arithmeticAux_17 : MonotoneCondCond) {b b' : ℕ} (h : b ≤ b') : exLogCard 0 1 b ≤ exLogCard 0 1 b' :=
  ((arithmeticAux_17 0).2.2 _ (arithmeticAux_17 0).1).1 _ _ _ _ le_rfl h
/-- 由Nat.zero_le推出exLogCard的上界。 -/
private theorem xLePow_8 (arithmeticAux_17 : MonotoneCondCond) (b : ℕ) : b ≤ exLogCard 0 1 b :=
  ((arithmeticAux_17 0).2.2 _ (arithmeticAux_17 0).1).1 0 (9 ^ 1) b b (Nat.zero_le _) le_rfl
/- 沿用前节同一参数界 powBoundAux_266。 -/
/-- 逐点验证该结论。 -/
theorem bGtCancel_2 : EffectiveFormRelativeFormCond := by
  intro bGt arithmeticAux_17 cancel bound wide algebra γ α β κ _ _ _ _ den num ρ u n len y g hn hy hyg hden hnum hρ F _ _ J
    γ' c z τ M hP hNormEq_2 hγ' hallAux
  have hy1 : 1 ≤ y := by omega
  have hg1 : 1 ≤ g := le_trans hy1 hyg
  set T := exLogCard 0 1 (2 * g + 4) with hTdef
  have hT : T ≤ (2 * g + 6) ^ 11 ^ 18 := powBoundAux_266 arithmeticAux_17 _
  have hExp3 : exLogCard 0 1 g ≤ T := leRflLe_3 arithmeticAux_17 (by omega)
  have cofNorm : 2 * g + 4 ≤ T := xLePow_8 arithmeticAux_17 _
  set t := arithmeticFixedDegree_7 T g with htdef
  set H := arithmeticFixedDegree_6 T g n with hP3
  set cc := lenAux_4 T g n len with antidiagonalTupleAux_7
  set k' := lenAux_3 T g n len with lenAux_15
  have hPowEq_243 : k' = cc ^ 3 + t + 2 * g + 4 := rfl
  have htT : t = T * (g + 1) + g + 4 := rfl
  have hHt : H = g * (g + t * (n * g + g + 1) + 1) := rfl
  have hCcEqLen : cc = ((g + n + g + t + 2) * (H + 2) ^ len) ^ 10 := rfl
  have hPowEqLen : ∀ a < len, H * (H + 2) ^ a ≤ k' := fun a ha => powLeLen T g n len ha
  have hLeTransEq_55 : cc + 1 ≤ k' := lenBound_2 T g n len
  have hLenEq := lenLePow hT (n := n) (len := len) (by omega) (by omega) hyg hy1
  rw [← lenAux_15] at hLenEq
  clear_value k' cc H t
  have hGT : exLogCard 0 1 g * (g + 1) ≤ T * (g + 1) := Nat.mul_le_mul_right _ hExp3
  have hLeAddRightEq : 2 * g + 4 ≤ k' := by omega
  have hMulEqHt : t ≤ k' := by omega
  have hAddEq_105 : exLogCard 0 1 g * (g + 1) + g ≤ k' := by omega
  have hPowEq_194 : k' ≥ cc ^ 3 := by omega
  have hValueNonneg_89 : 0 < k' := by omega
  have evalAux_32 := powBoundAux_288 hy1
  have hB1 : 1 ≤ (y + 2) ^ (2 * 10 ^ 19) := Nat.one_le_pow _ _ (by omega)
  beta_reduce at hP
  generalize (y + 2) ^ (2 * 10 ^ 19) = B at hP hLenEq evalAux_32 hB1
  have hCardEqBy_4 : card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len ≤ 3 * y + 3 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_bool]
    omega
  have hWY := Nat.pow_le_pow_left
    (show card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len + 2 ≤ 3 * y + 3 + 2 by omega) (6 * 10 ^ 18)
  obtain ⟨ρW, hHcalcWide, hcalc⟩ := wide ((α ⊕ β) ⊕ Bool) (Option (β ⊕ κ)) n (3 * len) k' hn hValueNonneg_89
  beta_reduce at hHcalcWide hcalc
  generalize (card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len + 2) ^ (6 * 10 ^ 18) = hInrEq_12
    at hHcalcWide hcalc hWY
  generalize (3 * y + 3 + 2) ^ (6 * 10 ^ 18) = diagonalFMembershipDiagonal at hLenEq evalAux_32 hWY
  set ρ₀ : ℝ := 1 / ((g : ℝ) + 2) ^ B with lenAux_14
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hg2 : (1 : ℝ) ≤ (g : ℝ) + 2 := by linarith
  have hQPos : (0 : ℝ) < ((g : ℝ) + 2) ^ B := pow_pos (by linarith) _
  have kAux : 0 < ρ₀ := one_div_pos.2 hQPos
  have hByEq_191 : ρ₀ ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have h2 : (g : ℝ) + 2 ≤ ((g : ℝ) + 2) ^ B := le_self_pow₀ hg2 (by omega)
    linarith
  obtain ⟨hJ1, hMulEq_23, hDle, a0, ha0, hNormFinrankEqBy, hUle⟩ :=
    oneLeDerivation bGt cancel bound den num hden hB1 hP kAux hByEq_191
  have hJ0Aux : 0 < J := by linarith
  have hCastNonnegEq_28 : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
  have hPowBound_99 : (1 : ℝ) ≤ (k' : ℝ) + 2 := by linarith
  have hPosOfMulPosRightEq : (0 : ℝ) < ((k' : ℝ) + 2) ^ hInrEq_12 := pow_pos (by linarith) _
  have hPosOfMulPosRightEq_2 : 0 < ρW := pos_of_mul_pos_right (by linarith) hPosOfMulPosRightEq.le
  have hPowEq_274 : (T : ℝ) * ((k' : ℝ) + 2) ^ diagonalFMembershipDiagonal ≤ ((g : ℝ) + 2) ^ B := by exact_mod_cast hLenEq
  have logHt11 : ((k' : ℝ) + 2) ^ hInrEq_12 ≤ ((k' : ℝ) + 2) ^ diagonalFMembershipDiagonal := pow_le_pow_right₀ hPowBound_99 hWY
  have hT0Aux : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hMulEqBy_102 : (T : ℝ) * ρ₀ ≤ ρW := by
    rw [lenAux_14, mul_one_div, div_le_iff₀ hQPos]
    have h1 : (T : ℝ) ≤ T * (((k' : ℝ) + 2) ^ hInrEq_12 * ρW) := le_mul_of_one_le_right hT0Aux hHcalcWide
    have h2 : (T : ℝ) * (((k' : ℝ) + 2) ^ hInrEq_12 * ρW) ≤ T * ((k' : ℝ) + 2) ^ diagonalFMembershipDiagonal * ρW := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left logHt11 hT0Aux) hPosOfMulPosRightEq_2.le
    have h3 := mul_le_mul_of_nonneg_right hPowEq_274 hPosOfMulPosRightEq_2.le
    linarith
  have hLen_5 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hLeTransEq_89 : ρ₀ ≤ ρW := le_trans (le_mul_of_one_le_left kAux.le hLen_5) hMulEqBy_102
  set D := derivationAux_2 c (z ∘ Sum.inl) den with den12
  set U := 1 + a0 * D with hUdef
  set algebraMapEq_13 : (α ⊕ β) ⊕ Bool → 𝓞 F := Sum.elim z fun b => if b then U else a0 with elimAux_178
  set τ' : (α ⊕ β) ⊕ Bool → ℝ := Sum.elim τ fun b => varLocalHeight (algebraMapEq_13 (.inr b)) / J with matrixAux_983
  have inl57 : ∀ l, 0 ≤ τ l := fun l =>
    (mul_nonneg_iff_of_pos_right hJ0Aux).1 ((valueNonneg_7 _).trans (hP.size l).1)
  have hgt : (g : ℝ) ≤ t := by exact_mod_cast (show g ≤ t by omega)
  have hLen_4 : (t : ℝ) ≤ k' := by exact_mod_cast hMulEqHt
  have hAddEqBy_63 : (exLogCard 0 1 g : ℝ) * (g + 1) + 4 ≤ t := by
    have h : exLogCard 0 1 g * (g + 1) + 4 ≤ t := by omega
    exact_mod_cast h
  have hByEq_285 : ∀ l, 0 ≤ τ' l ∧ τ' l ≤ t := by
    rintro (l | _ | _)
    · exact ⟨inl57 l, (hP.size l).2.trans hgt⟩
    · refine ⟨div_nonneg (valueNonneg_7 _) hJ0Aux.le, ?_⟩
      change varLocalHeight a0 / J ≤ t
      rw [div_le_iff₀ hJ0Aux]
      have h3 : (3 : ℝ) ≤ t := by exact_mod_cast (show 3 ≤ t by omega)
      have h4 := mul_le_mul_of_nonneg_right h3 hJ0Aux.le
      linarith
    · refine ⟨div_nonneg (valueNonneg_7 _) hJ0Aux.le, ?_⟩
      change varLocalHeight U / J ≤ t
      rw [div_le_iff₀ hJ0Aux]
      exact hUle.trans (mul_le_mul_of_nonneg_right hAddEqBy_63 hJ0Aux.le)
  have hHsizeEq : ∀ l, varLocalHeight (algebraMapEq_13 l) ≤ τ' l * J ∧ τ' l ≤ k' := by
    rintro (l | b)
    · exact ⟨(hP.size l).1, (hByEq_285 _).2.trans hLen_4⟩
    · exact ⟨(div_mul_cancel₀ _ hJ0Aux.ne').symm.le, (hByEq_285 _).2.trans hLen_4⟩
  have htRank : ∀ f, eval (z ∘ Sum.inl) (specialize c f) = derivationAux_2 c (z ∘ Sum.inl) f := fun f =>
    mvPolyInductionOn γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) f
  have hDenBound : ∀ i, (specialize c (mvPolyAux_351 den num ρ i)).totalDegree ≤ k' ∧
      (∀ a, varLocalHeight ((specialize c (mvPolyAux_351 den num ρ i)).coeff a) ≤ ρW * J) ∧
      eval algebraMapEq_13 (specialize c (mvPolyAux_351 den num ρ i)) = 0 := by
    intro i
    have hbq := bound γ ((α ⊕ β) ⊕ Bool) (mvPolyAux_351 den num ρ i) (2 * g + 4)
      (boundedDegreeMvPoly_28 den num ρ hden hnum hρ i)
    refine ⟨(hbq.1 _ c).trans hLeAddRightEq, fun a => ((hbq.2 F c (ρ₀ * J) hMulEq_23 hP.small).1 a).trans ?_, ?_⟩
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hMulEqBy_102 hJ0Aux.le
    · rw [mvPolyEq_110]
      apply evalEqZero_41
      · intro l
        change eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) = eval (z ∘ Sum.inl) (specialize c (num l))
        rw [htRank, htRank]
        exact hP.rel l
      · intro i
        change eval (z ∘ Sum.inl) (specialize c (ρ i)) = 0
        rw [htRank]
        exact hNormEq_2 i
      · change U = 1 + a0 * eval (z ∘ Sum.inl) (specialize c den)
        rw [htRank]
  have hRels_4 := powBoundAux_447 (H := H) (c := cc) (t₀ := t * (n * g + g + 1)) hJ0Aux hg1 hHt
    (by omega) hPowEqLen hLeTransEq_55 γ' (fun j => logNorm (algebraMapEq_13 (if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)))
    (fun a ha => by
      have h1 : (3 * a + 1) % 3 = 1 := by omega
      have h2 : (3 * a + 1) / 3 = a := by omega
      simp only [h1, h2, ↓reduceIte]
      refine ⟨(hγ' a ha).1, (hγ' a ha).2, ?_⟩
      change logNorm (z (.inl (u a))) ≤ g * J
      exact (finrankFinrankPosLe _).trans ((hP.size _).1.trans (mul_le_mul_of_nonneg_right (hP.size _).2 hJ0Aux.le)))
    (fun j _ hj => by
      simp only [hj, ↓reduceIte]
      exact hNormFinrankEqBy)
  have hM0Aux : M * D ≠ 0 := mul_ne_zero hP.modulus.1 hP.denNeZero
  have hMle : logNorm (M * D) ≤ k' * J := by
    rw [mulEqAdd_7 hP.modulus.1 hP.denNeZero]
    have h1 := hP.modulus.2
    have h2 := (finrankFinrankPosLe D).trans hDle
    have h3 : ((exLogCard 0 1 g * (g + 1) + g : ℕ) : ℝ) ≤ k' := by exact_mod_cast hAddEq_105
    push_cast at h3
    have h4 := mul_le_mul_of_nonneg_right h3 hJ0Aux.le
    have h5 : (exLogCard 0 1 g : ℝ) * ((g + 1) * J) + g * J = ((exLogCard 0 1 g : ℝ) * (g + 1) + g) * J := by ring
    linarith
  have hPowLeJ_5 : logFinrank hInrEq_12 F ≤ ρW * J :=
    (((bGt F).2 hInrEq_12).2.2 B (hWY.trans evalAux_32)).trans (hP.logA.trans (mul_le_mul_of_nonneg_right hLeTransEq_89 hJ0Aux.le))
  obtain ⟨p, hp, σ, hunit, hkp, hDerivationLam⟩ := hcalc F J algebraMapEq_13 (fun i => specialize c (mvPolyAux_351 den num ρ i))
    (fun j => if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)
    (fun j => if j % 3 = 1 then H * (H + 2) ^ (j / 3) else cc + 1) τ'
    (fun j => if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ' (j / 3) + (t * (n * g + g + 1) : ℕ) else cc)
    (M * D) hPowLeJ_5 hHsizeEq hDenBound hRels_4 hM0Aux hMle
  have := hp
  have hValEqOne : IsUnit (σ D) := isUnit_of_dvd_unit (map_dvd σ (dvd_mul_left D M)) hunit
  have boundedDegree_139 : IsUnit (σ M) := isUnit_of_dvd_unit (map_dvd σ (dvd_mul_right M D)) hunit
  have hL := hallAux p σ (lt_of_le_of_lt (by omega) hkp) boundedDegree_139
  have hEvalEq_6 : ∀ f, eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) f) = σ (derivationAux_2 c (z ∘ Sum.inl) f) := fun f =>
    mvPolyInductionOn γ α _ _ σ c (z ∘ Sum.inl) f
  have hMvPolyEq_34 : (fun i => MvPolynomial.map σ (specialize c (mvPolyAux_351 den num ρ i))) =
      mvPolyAux_88 (specialize (σ ∘ c) den) (fun l => specialize (σ ∘ c) (num l)) (fun i => specialize (σ ∘ c) (ρ i)) :=
    funext fun i => by rw [mvPolyInductionOnEq, mvPolyEq_110]
  rw [hMvPolyEq_34] at hDerivationLam
  have hvan : ∀ i, eval (fun l => σ (algebraMapEq_13 l))
      (mvPolyAux_88 (specialize (σ ∘ c) den) (fun l => specialize (σ ∘ c) (num l))
        (fun i => specialize (σ ∘ c) (ρ i)) i) = 0 := by
    apply evalEqZero_41
    · intro l
      change eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) den) * σ (z (.inr l)) =
        eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) (num l))
      rw [hEvalEq_6, hEvalEq_6, ← map_mul, hP.rel l]
    · intro i
      change eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) (ρ i)) = 0
      rw [hEvalEq_6, hNormEq_2 i, map_zero]
    · change σ U = 1 + σ a0 * eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) den)
      rw [hEvalEq_6, hUdef, map_add, map_one, map_mul]
  have hzeroA := algebra g n g H len t cc hn hCcEqLen k' hPowEq_194 p α β κ (specialize (σ ∘ c) den)
    (fun l => specialize (σ ∘ c) (num l)) (fun i => specialize (σ ∘ c) (ρ i)) u τ' γ'
    ((bound γ α den g hden).1 _ _) (fun l => (bound γ α (num l) g (hnum l)).1 _ _)
    (fun i => (bound γ α (ρ i) g (hρ i)).1 _ _) hByEq_285 hL (fun l => σ (algebraMapEq_13 l)) hvan hDerivationLam
  have hD : eval (fun l => σ (algebraMapEq_13 (.inl (.inl l)))) (specialize (σ ∘ c) den) = σ D := hEvalEq_6 den
  rw [hD] at hzeroA
  exact coeffNeZero_2 hValEqOne hzeroA
end Arithmetic.FixedDegree
end
end

/- P.M19556 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam
  Arithmetic.submoduleMatrix.RationalPointAux modularCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.DegreeOneTransfer (specialize XEqGetCond LeadInlCarrier InrInlCarrier)
open Arithmetic.V.EffectiveForm (BddDegA NumFieldQuotOfSizeCond)
open AbcStatement (ht)
open Fintype (card)
/-- 化简后证明derivationAux_2恒等式。 -/
private theorem derivationEqAeval_3 {γ ι F : Type} [Field F] (c : γ → F) (t : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationAux_2 c t P = aeval (Sum.elim c t) P := by
  simp [derivationAux_2, aeval_def, algebraMap_int_eq]
/-- 由多项式不等式推出商的上界。 -/
private theorem derivationLeAdd_3 {γ ι : Type} [Fintype γ] [Fintype ι] {G : ℕ → ℕ}
    (quot : NumFieldQuotOfSizeCond G) {g : ℕ}
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F)
    (t : ι → F)
    (hJA : 1 ≤ J) (hc : ∀ a, ht (c a) ≤ J) (hct : ∀ l, ht (t l) ≤ g * J)
    {P D : MvPolynomial (γ ⊕ ι) ℤ}
    (hP : BddDegA g P) (hDb : BddDegA g D) (hD : derivationAux_2 c t D ≠ 0) :
    ht (derivationAux_2 c t P / derivationAux_2 c t D) ≤ (G g * (g * g + g + 1) : ℕ) * J := by
  have hq : Arithmetic.V.EffectiveForm.QuotOfSize g (Sum.elim c t) (derivationAux_2 c t P / derivationAux_2 c t D) := by
    refine ⟨P, D, hP, hDb, ?_, ?_⟩
    · rwa [← derivationEqAeval_3]
    · rw [← derivationEqAeval_3, ← derivationEqAeval_3, mul_div_cancel₀ _ hD]
  have h := quot g F (γ ⊕ ι) (Sum.elim c t) _ hq
  have hJ0Aux : (0 : ℝ) ≤ J := zero_le_one.trans hJA
  have hsum : ∑ l, ht (Sum.elim c t l) ≤ (g : ℝ) * J + g * (g * J) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ a, ht (c a) ≤ (g : ℝ) * J := by
      calc ∑ a, ht (c a) ≤ ∑ _a : γ, J := Finset.sum_le_sum fun a _ => hc a
        _ = (card γ : ℝ) * J := by simp
        _ ≤ (g : ℝ) * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) hJ0Aux
    have h2 : ∑ l, ht (t l) ≤ (g : ℝ) * (g * J) := by
      calc ∑ l, ht (t l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hct l
        _ = (card ι : ℝ) * (g * J) := by simp
        _ ≤ (g : ℝ) * (g * J) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hι) (mul_nonneg (Nat.cast_nonneg _) hJ0Aux)
    linarith
  have hG : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (derivationAux_2 c t P / derivationAux_2 c t D) ≤ G g * (1 + ∑ l, ht (Sum.elim c t l)) := h
    _ ≤ G g * (((g : ℝ) * g + g + 1) * J) := by
      refine mul_le_mul_of_nonneg_left ?_ hG
      nlinarith
    _ = (G g * (g * g + g + 1) : ℕ) * J := by push_cast; ring
/-- 由hDb推出ht等条件同时成立。 -/
theorem derivationLeAdd {γ ι ζ φ μ κ : Type} [Fintype γ] [Fintype ι] (𝒜 : MvPLenD γ ι ζ φ μ κ)
    {G : ℕ → ℕ}
    (quot : NumFieldQuotOfSizeCond G) {g : ℕ} (hsize : 𝒜.CardAbs g) (hγ : card γ ≤ g) (hι : card ι ≤ g) (F : Type)
        [Field F]
    [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F) (hJA : 1 ≤ J) (hc : ∀ a, ht (c a) ≤ J)
    (hct : ∀ l, ht (t l) ≤ g * J) (hD : derivationAux_2 c t 𝒜.D ≠ 0) :
    (∀ j f i, ht (derivationAux_2 c t (𝒜.z j f i) / derivationAux_2 c t 𝒜.D) ≤ (G g * (g * g + g + 1) : ℕ) * J) ∧
      ∀ j f, ht (derivationAux_2 c t (𝒜.β j f) / derivationAux_2 c t 𝒜.D) ≤ (G g * (g * g + g + 1) : ℕ) * J := by
  obtain ⟨hDb, hz, hβ, -⟩ := hsize
  exact ⟨fun j f i => derivationLeAdd_3 quot hγ hι F J c t hJA hc hct (hz j f i) hDb hD,
    fun j f => derivationLeAdd_3 quot hγ hι F J c t hJA hc hct (hβ j f) hDb hD⟩
end Arithmetic.FixedDegree
end
end

/- P.M40260 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.submoduleMatrix.RationalPointAux modularCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.DegreeOneTransfer (specialize XEqGetCond LeadInlCarrier InrInlCarrier)
open Arithmetic.V.EffectiveForm (BddDegA NumFieldQuotOfSizeCond)
open AbcStatement (ht)
open Fintype (card)
/-- 化简后证明g'等条件同时成立。 -/
private theorem mvPolyMemBddDegree (bGt : EffectiveForm.MvPolyBddDegreeCond) {σ τ : Type} :
    (∀ {g g' : ℕ} {P : MvPolynomial σ ℤ}, g ≤ g' → BddDegA g P → BddDegA g' P) ∧
      (∀ g, BddDegA g (0 : MvPolynomial σ ℤ)) ∧ (∀ g, BddDegA g (1 : MvPolynomial σ ℤ)) ∧
      (∀ {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ), BddDegA g P → BddDegA g (rename f P)) ∧
      (∀ {g g' : ℕ} {P Q : MvPolynomial σ ℤ}, BddDegA g P → BddDegA g' Q → BddDegA (g + g') (P * Q)) ∧
      ∀ {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ), (∀ i ∈ s, BddDegA g (f i)) →
        BddDegA (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨fun {g g' P} h hP => (bGt σ τ g g' P P).1 h hP, fun g => (bGt σ τ g g 0 0).2.1, fun g => ?_,
    fun {g P} f hP => (bGt σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f,
    fun {g g' P Q} hP hQ => (bGt σ τ g g' P Q).2.2.2.2.2.2.1 hP hQ,
    fun {g} s f hf => ((bGt σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2⟩
  have h := (bGt σ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h
/-- 改写后证明Polynomial.C。 -/
private theorem polynomialAux_9 (bGt : EffectiveForm.MvPolyBddDegreeCond) {σ : Type} {g : ℕ} {q : MvPolynomial σ ℤ}
    (hq : BddDegA g q) : EffectiveForm.NatDegreeBddDegreeCond g (Polynomial.C q) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hq
  · exact (mvPolyMemBddDegree (τ := σ) bGt).2.1 g
/-- 改写后证明Polynomial.X。 -/
private theorem effectiveFormPoly (bGt : EffectiveForm.MvPolyBddDegreeCond) {σ : Type} {g : ℕ} (hg : 1 ≤ g) :
    EffectiveForm.NatDegreeBddDegreeCond g (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨by simpa using hg, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  · exact (mvPolyMemBddDegree (τ := σ) bGt).2.2.1 g
  · exact (mvPolyMemBddDegree (τ := σ) bGt).2.1 g
/-- 由多项式不等式推出乘积的上界。 -/
private theorem lenLeAdd {n len i k m f z y : ℕ} (h : n + len + i + k + m * (f + 1) * (z + 1) ≤ y) :
    n + len + (i + 1 + m * (f * 4 + 2)) + m * (f * (2 * z) + 1) + k ≤ 5 * y + 1 := by
  nlinarith [Nat.zero_le (m * z), Nat.zero_le (m * f), Nat.zero_le (m * f * z)]
/-- 由多项式不等式推出该结论。 -/
theorem logDenominator : EffectiveFormExplicitInequalities_2 := by
  intro logA arithmeticAux denominator bGt merge sys quot input formula γ ι ζ φ μ κ _ _ _ _ _ _ _ 𝒜 n len y g evalEqZero_3 hn hy
    hyg hγ hsize hchain F _ _ J c t a b hJA hct hD hβ hρ hza hzb
  classical
  have hμ1 : 0 < card μ := Fintype.card_pos
  have hexpAux : card μ * (card φ + 1) * (card ζ + 1) =
      card μ * card φ * card ζ + card μ * card φ + card μ * card ζ + card μ := by ring
  have hCardEqLeMulOfPosLeft : card φ ≤ card μ * card φ := Nat.le_mul_of_pos_left _ hμ1
  have hCardEqLeMulOfPosLeft_2 : card ζ ≤ card μ * card ζ := Nat.le_mul_of_pos_left _ hμ1
  have hny : n ≤ y := by omega
  have hg1 : 1 ≤ g := by omega
  have hι : card ι ≤ g := by omega
  have hμg : card μ ≤ g := by omega
  have hφg : card φ ≤ g := by omega
  have hCardEq_49 : card ζ ≤ g := by omega
  obtain ⟨mono, -, -, -, mul, prod⟩ := mvPolyMemBddDegree (σ := Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2))
    (τ := μ) bGt
  obtain ⟨hBGt_4, -, -, -, -, -⟩ := mvPolyMemBddDegree (σ := γ ⊕ ι) (τ := μ) bGt
  obtain ⟨mono₁, -, -, hMonoAux_3, -, -⟩ := mvPolyMemBddDegree (σ := Option γ ⊕ LeadInlCarrier ι φ)
    (τ := Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) bGt
  have hEval6 : arithmeticFixedDegree_12 n g = (n + 3) * g := rfl
  have hng : n * g + card ζ + card φ ≤ arithmeticFixedDegree_12 n g := by rw [hEval6, add_mul]; omega
  have hgSImpl : g ≤ arithmeticFixedDegree_12 n g := by rw [hEval6, add_mul]; omega
  have hgIImpl : exLogCard 0 1 (arithmeticFixedDegree_12 n g) + 4 * g = arithmeticFixedDegree_10 n g := rfl
  have hcover : ∀ j, EffectiveForm.MatFld.BddDegreeCond_2 (arithmeticFixedDegree_12 n g) (𝒜.val6 j) := fun j =>
    ⟨hBGt_4 hgSImpl hsize.1, effectiveFormPoly bGt (by omega), fun f i => polynomialAux_9 bGt (hBGt_4 hgSImpl (hsize.2.1 j f i)),
      fun f => polynomialAux_9 bGt (hBGt_4 hgSImpl (hsize.2.2.1 j f))⟩
  choose den cof num hden hValuedStrictBound hnum hpres using fun j =>
    sys γ ι ζ φ (𝒜.val6 j) (n * g) 0 (arithmeticFixedDegree_12 n g) Polynomial.natDegree_X (by omega) (hcover j)
  obtain ⟨ρ', hInlEq_78, hLamBd4⟩ := inlEq_24 (ω := μ × (φ × Fin 4 ⊕ Fin 2)) 𝒜.ρ (arithmeticFixedDegree_10 n g)
    fun i => hBGt_4 (by omega) (hsize.2.2.2 i)
  have hL := powBoundAux_270 arithmeticAux hn hny hyg
  have hsL : arithmeticFixedDegree_16 n y g = (arithmeticFixedDegree_10 n g + 2) ^ 20 + 4 * exLogCard 0 1 (arithmeticFixedDegree_17 n g) + 4 + arithmeticFixedDegree_11 y +
      g * exLogCard 0 1 (arithmeticFixedDegree_12 n g) + 2 * arithmeticFixedDegree_10 n g + g * g + 2 * g + 2 := rfl
  have hPowEq_340 : arithmeticFixedDegree_10 n g ≤ (arithmeticFixedDegree_10 n g + 2) ^ 20 :=
    (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by norm_num) _)
  have algebraMapAux_178 : card μ * exLogCard 0 1 (arithmeticFixedDegree_12 n g) ≤ g * exLogCard 0 1 (arithmeticFixedDegree_12 n g) := Nat.mul_le_mul_right _ hμg
  have hCardEqMulLeMulRight : card ι * g ≤ g * g := Nat.mul_le_mul_right _ hι
  refine numberFieldInfinitePlace logA denominator bGt (matSmZMod := fun g => (g + 2) ^ 20) (SubringMvPolyCond := fun y => (y + 2) ^ (2 * 10 ^ 19))
    input formula merge 𝒜 n g len (arithmeticFixedDegree_10 n g) (arithmeticFixedDegree_17 n g) (arithmeticFixedDegree_16 n y g) (arithmeticFixedDegree_11 y)
    ((arithmeticFixedDegree_11 y + 2) ^ (2 * 10 ^ 19)) ((y + 2) ^ 10 ^ 20) (arithmeticFixedDegree_8 g) (((g : ℝ) + 2) ^ ((y + 2) ^ 10 ^ 20))
    evalEqZero_3 den cof num ρ' hn hchain hpres hLamBd4 (by omega)
    ?_ (fun j => ⟨mono₁ (by omega) (hden j), mono₁ (by omega) (hValuedStrictBound j), fun l => mono₁ (by omega) (hnum j l)⟩)
    (by rw [hsL]; omega) ?_ (by rw [hsL, arithmeticFixedDegree_11]; omega) ?_ ?_ (fun i => mono (by rw [hsL]; omega) (hInlEq_78 i)) rfl
    (Nat.one_le_pow _ _ (by omega)) ?_ (by rw [arithmeticFixedDegree_17]; omega) (by rw [hsL]; omega) (by rw [hsL]; omega)
    (by rw [hsL]; omega) (by rw [hsL]; omega) hL.1 hL.2
    (fun F _ _ J c t hJ1 hc hct hD => derivationLeAdd 𝒜 quot hsize hγ hι F J c t hJ1 hc hct hD)
    F J c t a b hJA hct hD hβ hρ hza hzb
  · have h : g ≤ arithmeticFixedDegree_10 n g := by omega
    exact ⟨hBGt_4 h hsize.1, fun j f i => hBGt_4 h (hsize.2.1 j f i), fun j f => hBGt_4 h (hsize.2.2.1 j f),
      fun i => hBGt_4 h (hsize.2.2.2 i)⟩
  · simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      arithmeticFixedDegree_11]
    exact lenLeAdd hy
  · refine mono ?_ (prod Finset.univ _ fun j _ => hMonoAux_3 (algebraMapEq_9 j) (hden j))
    rw [Finset.card_univ, hsL]
    omega
  · intro l
    have herase : (Finset.univ.erase l.1).card * exLogCard 0 1 (arithmeticFixedDegree_12 n g) ≤ g * exLogCard 0 1 (arithmeticFixedDegree_12 n g) :=
      Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans (by simpa using hμg))
    refine mono ?_ (mul (hMonoAux_3 _ (hnum l.1 l.2)) (prod _ _ fun j _ => hMonoAux_3 (algebraMapEq_9 j) (hden j)))
    rw [hsL]
    omega
  · rw [arithmeticFixedDegree_17]
    omega
end Arithmetic.FixedDegree
end
end

/- P.M92837 -/
/- 用维特坐标理想刻画消失条件。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam modularCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Fintype (card)
/-- 由多项式不等式推出乘积的上界。 -/
private theorem cardLePow {k y : ℕ} (hk : 0 < k) : 4 * k * (y + k) + 2 ≤ (k + 2) ^ (2 * y + 3) := by
  have hA : y + 1 ≤ (k + 2) ^ y :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) y)
  have e : (k + 2) ^ (2 * y + 3) = (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hyk : y + k ≤ (y + 1) * (k + 1) := by nlinarith
  have hsq : 1 ≤ (y + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hk3 : 4 * k * (k + 1) + 2 ≤ (k + 2) ^ 3 := by
    have e3A : (k + 2) ^ 3 = k ^ 3 + 6 * (k * k) + 12 * k + 8 := by ring
    rw [e3A]
    nlinarith [Nat.zero_le (k ^ 3)]
  calc 4 * k * (y + k) + 2 ≤ 4 * k * ((y + 1) * (k + 1)) + 2 := by gcongr
    _ ≤ (4 * k * (k + 1) + 2) * (y + 1) ^ 2 := by
        have hy2 : y + 1 ≤ (y + 1) ^ 2 := by nlinarith
        have h4 := Nat.mul_le_mul_left (4 * k * (k + 1)) hy2
        have e4 : 4 * k * ((y + 1) * (k + 1)) = 4 * k * (k + 1) * (y + 1) := by ring
        rw [e4, add_mul]
        omega
    _ ≤ (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by gcongr
    _ = (k + 2) ^ (2 * y + 3) := e.symm
/-- 由多项式不等式推出幂的上界。 -/
private theorem finrankBound_8 {G G' : ℕ → ℕ} {k y : ℕ} (hE : (2 * y + 3) * G y + 1 ≤ G' y)
    (hk : 0 < k) :
    (4 * k * (y + k) + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := by
  have h1 : (4 * k * (y + k) + 2) ^ G y ≤ (k + 2) ^ ((2 * y + 3) * G y) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (cardLePow hk) _
  have h2 : (k + 2) ^ ((2 * y + 3) * G y) + 1 ≤ (k + 2) ^ ((2 * y + 3) * G y + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow ((2 * y + 3) * G y) (k + 2) (by omega)
    nlinarith
  exact (Nat.add_le_add_right h1 1).trans (h2.trans (Nat.pow_le_pow_right (by omega) hE))
/-- 由多项式不等式推出G'的上界。 -/
private theorem arithmeticFixedDegreeLe {G G' : ℕ → ℕ} {y : ℕ} (hE : (2 * y + 3) * G y + 1 ≤ G' y) :
    G y ≤ G' y := by
  nlinarith
/-- 化简后证明logNorm为零。 -/
private theorem normFinrankEqZero (F : Type) [Field F] [NumberField F] : logNorm (0 : 𝓞 F) = 0 := by
  simp [logNorm, Arithmetic.intHt]
/-- 清分母后证明CardNumFieldCond_2。 -/
private theorem relativeForm_6 (hframesAux : NumFieldLogFinrankCond) {G G' : ℕ → ℕ}
    (hG : ∀ y, (2 * y + 3) * G y + 1 ≤ G' y) (hcalc : RelativeForm.NumFieldCardCond_13 G) :
    RelativeForm.CardNumFieldCond_2 G' := by
  intro ι κ _ _ n s k hn hk
  set y := card ι + card κ + n + s with cardAux_146
  set b := y + k with hcposAux_3
  set c := 4 * k with submodAux_696
  have hc : 0 < c := by omega
  have hkbAux : k ≤ b := by omega
  have hKBound : k ≤ c * b := hkbAux.trans (Nat.le_mul_of_pos_left b hc)
  have hIsIntegralEq : y ≤ c * b := (by omega : y ≤ b).trans (Nat.le_mul_of_pos_left b hc)
  have hT : (c * b + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := finrankBound_8 (hG y) hk
  set Q : ℕ := (c * b + 2) ^ G y with hcposAux_4
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ : (0 : ℝ) < Q + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hT
  intro F _ _ J z r u g τ γ M hslAux hz hr hg hM hMJ
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  obtain ⟨-, hPowEqMatrix⟩ := hframesAux F
  have hL1Aux : 1 ≤ logFinrank (G y) F := (hPowEqMatrix (G y)).1
  have hmono : logFinrank (G y) F ≤ logFinrank (G' y) F :=
    (hPowEqMatrix (G y)).2.2 _ (arithmeticFixedDegreeLe (hG y))
  have hMulEqLeMulOfOneLeRight_2 := scale _ hslAux
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have hJ0Aux : 0 < J := by linarith
  have hk1Aux : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 4 * k := by rw [submodAux_696]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have hJJ : J ≤ c * J := by nlinarith
  have hbkAux : (k : ℝ) ≤ b := by exact_mod_cast hkbAux
  have hMulDistinct_2 : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  have hFieldTermLeMul : ((c * b + 2 : ℕ) : ℝ) ^ G y * logFinrank (G y) F ≤ c * J := by
    have e : ((c * b + 2 : ℕ) : ℝ) ^ G y = Q := by rw [hcposAux_4]; push_cast; ring
    rw [e]
    nlinarith
  have hC := hcalc F ι κ n s y (c * b) (c * J) le_rfl hIsIntegralEq hn (by exact_mod_cast hFieldTermLeMul)
  obtain ⟨p, hp, σ, hPDvdM, hkp, mvPolyAux_1019⟩ :=
    hC z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans hKBound, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ varLocalHeight ((r i).coeff a) := Arithmetic.modularCard.valueNonneg_7 _
      have h2 : (Q : ℝ) * varLocalHeight ((r i).coeff a) ≤ J := by nlinarith
      exact_mod_cast h2.trans hJJ)
    (fun j hj => by
      obtain ⟨hg1, hValueNonneg_24, hγ⟩ := hg j hj
      refine ⟨hg1.trans hKBound, fun h0 => ?_, div_nonneg hValueNonneg_24 hcpos.le, ?_⟩
      · rw [h0, normFinrankEqZero, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (logNorm (z (u j)) / (c * J)) =
            (g j * (logNorm (z (u j)) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [hMulDistinct_2]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hbkAux hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [hMulDistinct_2]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) hJJ hJ0Aux.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, hPDvdM, lt_of_le_of_lt hKBound hkp, fun P hP =>
    mvPolyAux_1019 P (Arithmetic.submoduleMatrix.Core.nullBound_2 p _ n hKBound hcpos _ _ γ _ s hP)⟩
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addLePow_181 (bGt : MonotoneCondCond) (y : ℕ) :
    (2 * y + 3) * exLogCard 0 1 y + 1 ≤ (y + 2) ^ (6 * 10 ^ 18) := by
  have h1 : exLogCard 0 1 y ≤ (0 + y + 2) ^ (0 + 11) ^ (2 * 9) := by
    unfold exLogCard
    rw [pow_one]
    exact (bGt 0).2.1 9 y
  rw [zero_add, zero_add] at h1
  set E : ℕ := 11 ^ (2 * 9) with hE
  have hE2Aux : E + 2 ≤ 6 * 10 ^ 18 := by rw [hE]; norm_num
  set X : ℕ := (y + 2) ^ E with hX
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hsq : (y + 2) ^ (E + 2) = (y + 2) ^ 2 * X := by rw [pow_add, mul_comm]
  calc (2 * y + 3) * exLogCard 0 1 y + 1 ≤ (2 * y + 3) * X + 1 := by gcongr
    _ ≤ (y + 2) ^ 2 * X := by nlinarith [Nat.zero_le (y * y * X)]
    _ = (y + 2) ^ (E + 2) := hsq.symm
    _ ≤ (y + 2) ^ (6 * 10 ^ 18) := Nat.pow_le_pow_right (by omega)  hE2Aux
/-- 由hframesAux推出该结论。 -/
theorem hcalcRelativeForm : RelativeFormEffectiveFormCond_3 := fun hframesAux arithmeticAux_17 hcalc =>
  relativeForm_6 hframesAux (addLePow_181 arithmeticAux_17) hcalc
end Arithmetic.FixedDegree
end
end

/- P.M15184 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open Arithmetic.V.SubIffFam Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
namespace ExplicitInequalitiesEffectiveForm_5
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_914 {y c i j : ℕ} (hy : 2 ≤ y) (hc : c ≤ 2 ^ j) (hij : i + j ≤ 100) :
    c * y ^ i ≤ y ^ 100 :=
  calc c * y ^ i ≤ y ^ j * y ^ i := Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hy j))
    _ = y ^ (j + i) := (pow_add y j i).symm
    _ ≤ y ^ 100 := Nat.pow_le_pow_right (by omega) (by omega)
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_752 {a : ℕ} {G G' : ℕ → ℕ} (hs : MatIsSymmCases a G G') (b : ℕ) : (b + 2) ^ 100 ≤
    G' b := by
  obtain ⟨⟨hmono, hcastAux⟩, hiterImpl⟩ := hs
  have hidAux : id ≤ G := fun x => by
    have h1 : x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      (by omega : x + 2 ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
    have h2 := hcastAux x
    unfold arithmeticAux at h2
    show x ≤ G x
    omega
  have hfb : (b + 2) ^ 100 ≤ G b := by
    have h2 := hcastAux b
    unfold arithmeticAux at h2
    have h3 : 100 ≤ (a + 10) ^ 2 := (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2).trans'
        (by norm_num)
    calc (b + 2) ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
      _ ≤ G b := h2
  calc (b + 2) ^ 100 ≤ G b := hfb
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le hidAux 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := hiterImpl b
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_791 {a : ℕ} {G G' : ℕ → ℕ} (hs : MatIsSymmCases a G G') (b : ℕ) : 16 * (b + 4) ^ 4 ≤
    G' b := by
  have h1 : (b + 4) ^ 4 ≤ (2 * (b + 2)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : 16 * (2 * (b + 2)) ^ 4 = 256 * (b + 2) ^ 4 := by ring
  have h3 : 256 * (b + 2) ^ 4 ≤ (b + 2) ^ 100 :=
      powBoundAux_914 (j := 8) (by omega) (by norm_num) (by norm_num)
  have h4 := powBoundAux_752 hs b
  have h5 : 16 * (b + 4) ^ 4 ≤ 16 * (2 * (b + 2)) ^ 4 := Nat.mul_le_mul_left 16 h1
  omega
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_925 {a : ℕ} {G G' : ℕ → ℕ} (hs : MatIsSymmCases a G G') (b : ℕ) :
    100 * (b + 2) ^ 4 ≤ G' b :=
  (powBoundAux_914 (j := 7) (by omega) (by norm_num) (by norm_num)).trans
      (powBoundAux_752 hs b)
/-- 由整数约束推出乘积的上界。 -/
theorem addBound_248 {a : ℕ} {G G' : ℕ → ℕ} (hs : MatIsSymmCases a G G') (b : ℕ) : 20 * (b + 1) ≤ G' b := by
  have h1 : 32 * (b + 2) ^ 1 ≤ (b + 2) ^ 100 :=
      powBoundAux_914 (j := 5) (by omega) (by norm_num) (by norm_num)
  have h2 := powBoundAux_752 hs b
  have h3 : 20 * (b + 1) ≤ 32 * (b + 2) ^ 1 := by rw [pow_one]; omega
  omega
end ExplicitInequalitiesEffectiveForm_5
open ExplicitInequalitiesEffectiveForm_5 Variants.BelowCond Variants.BelowCond.ExplicitInequalitiesCond_2 Variants.BelowCond.ExplicitInequalitiesCond in
/-- 由整数约束推出该结论。 -/
theorem shortFilter : ExplicitInequalitiesEffectiveForm_5 := by
  have short := isEmptyOrNonemptyIsEmptyElim (infinitePlaceExp_2 hnormValuePos) huFractionalIdeal
  have filter2 := hkDen V.arithmeticSubmodMatrix
  have merge := oneBoundMax (valuationDistinctOneEq hnormValuePos) (isEmptyIsEmptyElim hnormUnits)
    (hcoverFractionalIdeal hnormUnits hnormValuePos)
  refine ⟨fun a G G' hs => ?_, fun a G G' hs => ?_, fun a G G' hs => ?_⟩
  · intro μ _ _
    refine ⟨20 * ((Fintype.card μ : ℝ) + 1), ?_, short μ⟩
    exact_mod_cast addBound_248 hs (Fintype.card μ)
  · intro N n k a' a'' κ E hn
    refine ⟨(E + 1) * (N + 1) * (κ + 1) * (a'' + 1) + a' + k,
      (logLePow_2 N k a' a'' κ E _ (by omega)).trans (powBoundAux_791 hs _),
      fun Γ k' hk' => filter2 N n k a' a'' κ E hn Γ k' ?_⟩
    exact (degLeDeg N k a' a'' κ E Γ _ (by omega)).trans ((powBoundAux_791 hs _).trans hk')
  · intro ζ φ _ _ A g C hcard hC
    exact ⟨cardMax ζ φ A C, (powBoundAux_159 ζ φ A g C hcard hC).trans (powBoundAux_925 hs g),
      merge ζ φ A C⟩
end Arithmetic.RelativeForm
end
end

/- P.M93706 -/
/- 在正特征下逐步消去多项式变量。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCond (submodAux_17)
open APF.ResGeo (PFC)
/-- 汇集n、N等数据。 -/
structure Data (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ] where
  n : ℕ
  N : ℕ
  k : ℕ
  H : ℕ
  len : ℕ
  t : ℕ
  c : ℕ
  k' : ℕ
  den : MvPolynomial α (WittVectorSubfieldCarrier p)
  num : β → MvPolynomial α (WittVectorSubfieldCarrier p)
  ρ : κ → MvPolynomial α (WittVectorSubfieldCarrier p)
  u : ℕ → α
  τ : (α ⊕ β) ⊕ Bool → ℝ
  γ : ℕ → ℝ
  nStrictBound : 0 < n
  range9 : c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10
  hPowBound_30 : c ^ 3 ≤ k'
  hDenLeN : den.totalDegree ≤ N
  num_le : ∀ l, (num l).totalDegree ≤ N
  hTotalDegreeLeN : ∀ i, (ρ i).totalDegree ≤ N
  hValueNonneg_11 : ∀ l, 0 ≤ τ l ∧ τ l ≤ t
  hSubfieldNeZero : aevalEqInl p (PFC p) n (β := β) den ≠ 0
  T : MatCoeffCarrier (PFC p) n (α ⊕ β) →ₗ[PFC p] MatCoeffCarrier (PFC p) n (α ⊕ β)
  topLeMapMatrix : ∀ F A, T (pull p (PFC p) n .inl F * A) = pull p (PFC p) n .inl F * T A
  T_one : T 1 = aevalEqInl p (PFC p) n (β := β) den ^ n
  natDegreeLeAdd : ∀ (ω : α ⊕ β → ℝ) (t₀ δ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ ω l ∧ ω l ≤ t₀) →
      A ∈ smDep p _ (PFC p) ω δ →
    T A ∈ smDep p _ (PFC p) ω (δ + t₀ * (n * N + N + 1 : ℕ))
  submodDepSubfield : ∀ (b : ℕ) A, 1 ≤ b → A ∈ smDep p _ (PFC p) 1 b → EvalCond p (PFC p) n den num A →
    aevalEqInl p (PFC p) n (β := β) den ^ (n * (b - 1)) * T A ∈
      sm15 p (PFC p) n b (rel p (PFC p) n den num) * smDep p _ (PFC p) 1 (b + n * N * b : ℕ)
  primeCharP_2 : InjectiveSubmodDepCond p (PFC p) n
  monotoneWittVector : Arithmetic.V.UniformlyEncardCond.PrimeCharPCond_2
  specIdentity : PrimeCharPCond_27
namespace Data
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data p α β κ)
/-- 用幂运算定义subfieldAux_12。 -/
def subfieldAux_12 : MatCoeffCarrier (PFC p) D.n α := (mvPolyWittVector p (PFC p) (aevalId p _ (PFC p)) D.den).coeff 0 ^ p ^ (D.n - 1)
/-- 由FractionRing构造Field。 -/
abbrev Field : Type := FractionRing (MatCoeffCarrier (PFC p) D.n α)
/-- 逐点定义denAux_2。 -/
def denAux_2 : Pt p α D.Field := fun a =>
  WittVector.map (algebraMap (MatCoeffCarrier (PFC p) D.n α) D.Field) (aevalId p (fun _ : α => D.n) (PFC p) a)
/-- 由Ring.inverse构造wittVector_50。 -/
def wittVector_50 : WittVector p D.Field := Ring.inverse (mvPolyWittVector p (PFC p) D.denAux_2 D.den)
/-- 逐点定义val4。 -/
def val4 : Pt p (α ⊕ β) D.Field := Sum.elim D.denAux_2 fun l =>
    D.wittVector_50 * mvPolyWittVector p (PFC p) D.denAux_2 (D.num l)
/-- 取subfieldAux_22为ev (PFC p) _ D.val4。 -/
def subfieldAux_22 : MatCoeffCarrier (PFC p) D.n (α ⊕ β) →ₐ[PFC p] D.Field := ev (PFC p) _ D.val4
/-- 逐点定义isUnitGtElim。 -/
def isUnitGtElim (b : ℝ) : Submodule (PFC p) D.Field :=
  submodAux_17 p (PFC p) D.n (fun o : Option α => o.elim D.wittVector_50 D.denAux_2) b
/-- 逐点定义evalEqZero_4。 -/
def evalEqZero_4 : Submodule (PFC p) D.Field :=
  submodAux_57 p (PFC p) D.n D.k fun i => mvPolyWittVector p (PFC p) D.denAux_2 (D.ρ i)
/-- 要求并恒等式。 -/
def LenSubfieldCond (𝒞 : ℕ → Submodule (PFC p) D.Field) : Prop :=
  𝒞 0 = ⊥ ∧ (∀ a < D.len, 𝒞 (a + 1) ≤ D.isUnitGtElim D.k ∧ ∀ q ∈ 𝒞 (a + 1),
    ∃ P R : MatCoeffCarrier (PFC p) D.n (α ⊕ β), P ∈ smDep p _ _ (D.τ ∘ .inl) (D.γ a) ∧ P ∈ smDep p _ _ 1 D.k ∧
        R ∈ smDep p _ _ 1 D.k ∧
      q ∈ Submodule.span (PFC p) {D.subfieldAux_22 P} * D.isUnitGtElim D.k ⊔ (𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k ∧
      D.subfieldAux_22 (P - aevalEqInl_2 p (PFC p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k) ∧
  (1 : D.Field) ∈ (𝒞 D.len ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k
/-- 逐点定义valueEqZero_46。 -/
def valueEqZero_46 : Pt p (Option (β ⊕ κ)) (MatCoeffCarrier (PFC p) D.n ((α ⊕ β) ⊕ Bool)) := fun i =>
  eval₂ (WittVector.map C) (aevalId p _ (PFC p)) (mvPolyAux_88 D.den D.num D.ρ i)
/-- 按条件分段定义surjIffVal。 -/
def surjIffVal (j : ℕ) : (α ⊕ β) ⊕ Bool := if j % 3 = 1 then .inl (.inl (D.u (j / 3))) else .inr true
/-- 按条件分段定义eeA。 -/
def eeA (j : ℕ) : ℕ := if j % 3 = 1 then D.H * (D.H + 2) ^ (j / 3) else D.c + 1
/-- 按条件分段定义bound。 -/
def bound (j : ℕ) : ℝ :=
  if j % 3 = 1 then ((D.H + 1) * (D.H + 2) ^ (j / 3) : ℕ) * D.γ (j / 3) +
      (D.t * (D.n * D.N + D.N + 1) : ℕ) else D.c
/-- 由submodSubfield_6构造dAt。 -/
def dAt (j : ℕ) : Submodule (PFC p) (MatCoeffCarrier (PFC p) D.n ((α ⊕ β) ⊕ Bool)) :=
  submodSubfield_6 p D.n D.k' (mvPolyAux_88 D.den D.num D.ρ) D.surjIffVal D.eeA D.τ D.bound j
/-- 由sm15构造submodSubfield_9。 -/
def submodSubfield_9 : Submodule (PFC p) (MatCoeffCarrier (PFC p) D.n ((α ⊕ β) ⊕ Bool)) := sm15 p (PFC p) D.n D.k' D.valueEqZero_46
/-- 逐点定义mvPolyElimInr。 -/
def mvPolyElimInr : MatCoeffCarrier (PFC p) D.n α →ₐ[PFC p] MatCoeffCarrier (PFC p) D.n ((α ⊕ β) ⊕ Bool) :=
  pull p (PFC p) D.n fun a => .inl (.inl a)
/-- 取subfieldAux_34为pull p (PFC p) D.n .inl。 -/
def subfieldAux_34 : MatCoeffCarrier (PFC p) D.n (α ⊕ β) →ₐ[PFC p] MatCoeffCarrier (PFC p) D.n ((α ⊕ β) ⊕ Bool) :=
  pull p (PFC p) D.n .inl
/-- 取matrixEq_59为(D.N + 2) * (D.k + 1)。 -/
def matrixEq_59 : ℕ := (D.N + 2) * (D.k + 1)
/-- 用幂运算定义polynomialMvPoly_7。 -/
def polynomialMvPoly_7 (a : ℕ) : ℕ := D.matrixEq_59 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.matrixEq_59 *
    (D.H + 2) ^ D.len
/-- 用幂运算定义matrixEqLen。 -/
def matrixEqLen : ℕ := 2 * D.matrixEq_59 * (D.H + 2) ^ (2 * D.len)
/-- 取mvPolyAux_80为D.n * D.matrixEqLen。 -/
def mvPolyAux_80 : ℕ := D.n * D.matrixEqLen
/-- 要求属于D.dAt。 -/
def ContainsSpecialLinearNumField (𝒞 : ℕ → Submodule (PFC p) D.Field) (a : ℕ) : Prop :=
  ∀ y ∈ (𝒞 a ⊔ D.evalEqZero_4) ^ ((D.H + 2) ^ a) * D.isUnitGtElim (D.polynomialMvPoly_7 a), ∀ Q : MatCoeffCarrier (PFC p) D.n α,
    algebraMap _ D.Field Q = algebraMap _ D.Field D.subfieldAux_12 ^ D.mvPolyAux_80 * y →
    D.mvPolyElimInr Q ∈ (D.dAt (3 * a) ⊔ D.submodSubfield_9) * smDep p _ (PFC p) 1 (D.c ^ 2 : ℕ)
end Data
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
end
noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCond (submodAux_17)
open APF.ResGeo (PFC)
namespace PosMatSubD
/-- 由多项式不等式推出幂的上界。 -/
theorem matrixBound_87 (N n k t H len : ℕ) :
    (t + 1) * (4 * (n + 1) * (n * N + 1) *
        (2 * ((N + 2) * (k + 1)) * (H + 2) ^ (2 * len)) + n * N + N + 1) ≤
      ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 := by
  have hh : 1 ≤ (H + 2) ^ len := Nat.one_le_pow _ _ (by omega)
  rw [mul_comm 2 len, pow_mul]
  generalize (H + 2) ^ len = h at hh ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = N + n + k + t + 2 := ⟨_, rfl⟩
  rw [← hs]
  have h2 : 2 ≤ s := by omega
  have ht : t + 1 ≤ s := by omega
  have hn : n + 1 ≤ s := by omega
  have hnN : n * N + 1 ≤ s ^ 2 := by nlinarith
  have hw : (N + 2) * (k + 1) ≤ s ^ 2 := by nlinarith
  have hB : n * N + N + 1 ≤ s ^ 2 := by nlinarith
  have hh2Impl : h ^ 2 ≤ h ^ 10 := Nat.pow_le_pow_right hh (by norm_num)
  have hh1Impl : 1 ≤ h ^ 2 := Nat.one_le_pow _ _ hh
  have hSBound_4 : 9 ≤ s ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  have absDiv : s ^ 2 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * h ^ 2) + n * N + N + 1)
      = (t + 1) * (8 * ((n + 1) * (n * N + 1) * ((N + 2) * (k + 1))) * h ^ 2 +
          (n * N + N + 1)) := by ring
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 2) := by gcongr
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 5 * h ^ 2) := by
        gcongr
        exact le_trans absDiv (Nat.le_mul_of_pos_right _ hh1Impl)
    _ = 9 * s ^ 6 * h ^ 2 := by ring
    _ ≤ s ^ 4 * s ^ 6 * h ^ 10 := Nat.mul_le_mul (Nat.mul_le_mul_right _ hSBound_4) hh2Impl
    _ = (s * h) ^ 10 := by ring
end PosMatSubD
namespace Data
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data p α β κ)
/-- 由整数约束推出D.c的上界。 -/
theorem lenOneLePowLe : 4 ≤ D.c := by
  have hh : 1 ≤ (D.H + 2) ^ D.len := Nat.one_le_pow _ _ (by omega)
  have h1 : 2 ≤ (D.N + D.n + D.k + D.t + 2) * (D.H + 2) ^ D.len :=
    le_trans (by omega) (Nat.mul_le_mul (le_refl _) hh)
  rw [D.range9]
  exact le_trans (by norm_num) (Nat.pow_le_pow_left h1 10)
/-- 整理多项式得幂的上界。 -/
theorem powBoundAux_287 : 4 * D.c ^ 2 ≤ D.k' :=
  calc 4 * D.c ^ 2 ≤ D.c * D.c ^ 2 := Nat.mul_le_mul_right _ D.lenOneLePowLe
    _ = D.c ^ 3 := by ring
    _ ≤ D.k' := D.hPowBound_30
/-- 改写后证明乘积的上界。 -/
theorem addBound_59 :
    (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixEqLen + D.n * D.N + D.N + 1) ≤ D.c := by
  rw [D.range9]
  exact PosMatSubD.matrixBound_87 D.N D.n D.k D.t D.H D.len
/-- 由整数约束推出幂的上界。 -/
theorem matrixEqBound {a : ℕ} (ha : a < D.len) :
    D.polynomialMvPoly_7 (a + 1) + D.matrixEq_59 * ((D.H + 1) * (D.H + 2) ^ (a + 1)) ≤ D.polynomialMvPoly_7 a := by
  have hle : (D.H + 2) ^ (a + 1 + 1) ≤ (D.H + 2) ^ (D.len + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : (D.H + 2) ^ (a + 1 + 1) =
      (D.H + 2) ^ (a + 1) + (D.H + 1) * (D.H + 2) ^ (a + 1) := by ring
  unfold polynomialMvPoly_7
  rw [hsplit] at hle ⊢
  generalize (D.H + 1) * (D.H + 2) ^ (a + 1) = R at hle ⊢
  generalize (D.H + 2) ^ (a + 1) = Q at hle ⊢
  generalize (D.H + 2) ^ (D.len + 1) = P at hle ⊢
  generalize D.matrixEq_59 * (D.H + 2) ^ D.len = L
  have hPQ : P - (Q + R) + R = P - Q := by omega
  rw [← hPQ, Nat.mul_add]
  omega
/-- 由多项式不等式推出幂的上界。 -/
theorem powBoundAux_149 {a : ℕ} (ha : a ≤ D.len) :
    D.polynomialMvPoly_7 a + (D.H + 2) ^ a * ((D.N + 1) * D.k) ≤ D.matrixEqLen := by
  have hk : (D.N + 1) * D.k ≤ D.matrixEq_59 := by unfold matrixEq_59; nlinarith
  unfold polynomialMvPoly_7 matrixEqLen
  rcases Nat.eq_zero_or_pos D.len with h0 | hpos
  · obtain rfl : a = 0 := by omega
    simp only [h0, Nat.sub_self, Nat.mul_zero, Nat.zero_add, pow_zero, Nat.mul_one, Nat.one_mul]
    omega
  · have hX : 0 < D.H + 2 := by omega
    have hQ : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (D.len + 1) := Nat.pow_le_pow_right hX (by omega)
    have hP : (D.H + 2) ^ (D.len + 1) ≤ (D.H + 2) ^ (2 * D.len) :=
        Nat.pow_le_pow_right hX (by omega)
    have hL : (D.H + 2) ^ D.len ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hA : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right hX (by omega)
    calc D.matrixEq_59 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.matrixEq_59 * (D.H + 2) ^ D.len +
          (D.H + 2) ^ a * ((D.N + 1) * D.k)
        ≤ D.matrixEq_59 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.matrixEq_59 * (D.H + 2) ^ D.len +
          D.matrixEq_59 * (D.H + 2) ^ (a + 1) := by
          rw [Nat.mul_comm D.matrixEq_59 ((D.H + 2) ^ (a + 1))]
          exact Nat.add_le_add_left (Nat.mul_le_mul hA hk) _
      _ = D.matrixEq_59 * (D.H + 2) ^ (D.len + 1) + D.matrixEq_59 * (D.H + 2) ^ D.len := by
          rw [Nat.add_right_comm, ← Nat.mul_add, Nat.sub_add_cancel hQ]
      _ ≤ D.matrixEq_59 * (D.H + 2) ^ (2 * D.len) + D.matrixEq_59 * (D.H + 2) ^ (2 * D.len) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hP) (Nat.mul_le_mul_left _ hL)
      _ = 2 * D.matrixEq_59 * (D.H + 2) ^ (2 * D.len) := by ring
/-- 由多项式不等式推出幂的上界。 -/
theorem lenBound : (D.H + 2) ^ D.len * D.k ≤ D.polynomialMvPoly_7 D.len := by
  have hk : D.k ≤ D.matrixEq_59 := by unfold matrixEq_59; nlinarith
  unfold polynomialMvPoly_7
  rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.mul_comm D.matrixEq_59]
  exact Nat.mul_le_mul_left _ hk
/-- 由整数约束推出幂的上界。 -/
theorem matrixEqBound_9 {a : ℕ} (ha : a < D.len) : (D.H + 2) ^ (a + 1) * D.matrixEq_59 ≤
    D.matrixEqLen := by
  have hle : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (2 * D.len) :=
      Nat.pow_le_pow_right (by omega) (by omega)
  unfold matrixEqLen
  calc (D.H + 2) ^ (a + 1) * D.matrixEq_59 ≤ (D.H + 2) ^ (2 * D.len) * D.matrixEq_59 :=
        Nat.mul_le_mul_right _ hle
    _ ≤ 2 * ((D.H + 2) ^ (2 * D.len) * D.matrixEq_59) := Nat.le_mul_of_pos_left _ (by norm_num)
    _ = 2 * D.matrixEq_59 * (D.H + 2) ^ (2 * D.len) := by ring
end Data
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
end
noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCond (submodAux_17)
open APF.ResGeo (PFC)
namespace Data
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data p α β κ)
/-- 由定义得D.val4恒等式。 -/
private theorem valuationEqEqDen : D.val4 ∘ Sum.inl = D.denAux_2 := rfl
/-- 改写后证明ev恒等式。 -/
private theorem subfieldEqAlgebraMap_2 (F : MatCoeffCarrier (PFC p) D.n α) :
    ev (PFC p) (fun _ : α => D.n) D.denAux_2 F = algebraMap _ D.Field F := by
  have h : ev (PFC p) (fun _ : α => D.n) D.denAux_2 =
      IsScalarTower.toAlgHom (PFC p) (MatCoeffCarrier (PFC p) D.n α) D.Field := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [depEqCoeff, IsScalarTower.coe_toAlgHom', denAux_2, WittVector.map_coeff]
    simp [aevalId, v.2]
    rfl
  rw [h, IsScalarTower.coe_toAlgHom']
/-- 改写后证明mvPolyWittVector恒等式。 -/
private theorem subfieldEqWittVector_2 (P : MvPolynomial α (WittVectorSubfieldCarrier p)) :
    mvPolyWittVector p (PFC p) D.denAux_2 P =
      WittVector.map (algebraMap (MatCoeffCarrier (PFC p) D.n α) D.Field)
          (mvPolyWittVector p (PFC p) (aevalId p _ (PFC p)) P) := by
  rw [mvPolyWittVector, mvPolyWittVector, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1
/-- 改写后证明pull恒等式。 -/
theorem pullEqSubfield : pull p (PFC p) D.n .inl D.subfieldAux_12 = aevalEqInl p (PFC p) D.n (β := β) D.den := by
  have h := congrArg (fun w => WittVector.coeff w 0)
      (Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory.wittVectorEqEval (p := p) (K := PFC p) D.n
    (Sum.inl : α → α ⊕ β) id D.den)
  simp only [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, id] at h
  rw [subfieldAux_12, map_pow, aevalEqInl, mvPolyWittVector, mvPolyWittVector, coe_eval₂Hom, coe_eval₂Hom,
      MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) h
/-- 改写后证明系数非零。 -/
theorem subfieldNeZero : (mvPolyWittVector p (PFC p) (D.val4 ∘ .inl) D.den).coeff 0 ≠ 0 := by
  rw [valuationEqEqDen, subfieldEqWittVector_2, WittVector.map_coeff]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h0 => D.hSubfieldNeZero ?_
  rw [← pullEqSubfield, subfieldAux_12, h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), map_zero]
/-- 由CharP推出乘积为一。 -/
theorem subfieldEqOne : mvPolyWittVector p (PFC p) D.denAux_2 D.den * D.wittVector_50 = 1 := by
  have : CharP D.Field p :=
    charP_of_injective_algebraMap (algebraMap (PFC p) D.Field).injective p
  exact Ring.mul_inverse_cancel _ (WittVector.isUnit_of_coeff_zero_ne_zero _ D.subfieldNeZero)
/-- 改写后证明乘积恒等式。 -/
theorem subfieldEq_14 (l : β) :
    mvPolyWittVector p (PFC p) (D.val4 ∘ .inl) D.den * D.val4 (.inr l) =
        mvPolyWittVector p (PFC p) (D.val4 ∘ .inl) (D.num l) := by
  rw [valuationEqEqDen, show D.val4 (.inr l) =
      D.wittVector_50 * mvPolyWittVector p (PFC p) D.denAux_2 (D.num l) from rfl,
    ← mul_assoc, subfieldEqOne, one_mul]
/-- 改写后证明D.subfieldAux_22恒等式。 -/
theorem sfEqMap (F : MatCoeffCarrier (PFC p) D.n α) : D.subfieldAux_22 (pull p (PFC p) D.n .inl F) =
    algebraMap _ D.Field F := by
  rw [subfieldAux_22, (D.primeCharP_2 Sum.inl Sum.inl_injective).2.2.1, valuationEqEqDen, subfieldEqAlgebraMap_2]
/-- 改写后证明Function.Injective。 -/
theorem injectiveGtValEq : Function.Injective (ev (PFC p) (fun _ : α => D.n) (D.val4 ∘ .inl)) := by
  intro F G h
  rw [valuationEqEqDen, subfieldEqAlgebraMap_2, subfieldEqAlgebraMap_2] at h
  exact IsFractionRing.injective _ _ h
/-- 由定义得所需的ℕ存在。 -/
theorem existsSubmodSubfield (h : DepLamCond p D.n D.den D.num D.ρ D.u (D.τ ∘ .inl) D.γ D.k D.len) :
    ∃ 𝒞 : ℕ → Submodule (PFC p) D.Field, D.LenSubfieldCond 𝒞 := by
  obtain ⟨𝒞, h𝒞⟩ := h D.Field D.val4 D.wittVector_50 D.subfieldEqOne fun _ => rfl
  exact ⟨𝒞, h𝒞⟩
end Data
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
end
noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCond (submodAux_17)
open APF.ResGeo (PFC)
namespace Data
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data p α β κ)
/-- 改写后证明D.subfieldAux_34恒等式。 -/
private theorem pullEq_13 (F : MatCoeffCarrier (PFC p) D.n α) : D.subfieldAux_34 (pull p (PFC p) D.n .inl F) =
    D.mvPolyElimInr F := by
  have h1 : pull p (PFC p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (PFC p) _ (fun s => aevalId p (fun _ : α ⊕ β => D.n) (PFC p) (Sum.inl s)) F := rfl
  rw [subfieldAux_34, mvPolyElimInr, h1, Arithmetic.submoduleMatrix.ConstSaturation.pullEqWittVector]
  simp only [Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory.wittVectorEqAevalEq_3]
  rfl
/-- 化简后证明WittVector.map恒等式。 -/
private theorem toRingHomEqEval (l : β) :
    WittVector.map (pull p (PFC p) D.n (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool)).toRingHom
      (rel p (PFC p) D.n D.den D.num l) = D.valueEqZero_46 (some (.inl l)) := by
  simp only [rel, valueEqZero_46, mvPolyAux_88, mvPolyWittVector, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub,
      map_mul,
    Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory.wittVectorEqEval,
        Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory.wittVectorEqAevalEq_3, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]
/-- 由线性关系推出属于D.submodSubfield_9。 -/
theorem transfer {b e : ℕ} (hb : 1 ≤ b) (hbkAux : 2 * b ≤ D.k') (he : e * D.N ≤ b)
    {A : MatCoeffCarrier (PFC p) D.n (α ⊕ β)}
    {Q : MatCoeffCarrier (PFC p) D.n α} (hA : A ∈ smDep p _ (PFC p) 1 b) (hQ : Q ∈ smDep p _ (PFC p) 1 b)
    (h : algebraMap _ D.Field D.subfieldAux_12 ^ e * D.subfieldAux_22 A = algebraMap _ D.Field Q) :
    D.mvPolyElimInr D.subfieldAux_12 ^ (e + D.n * (2 * b - 1)) * D.subfieldAux_34 (D.T A) -
      D.mvPolyElimInr D.subfieldAux_12 ^ (D.n * (2 * b)) * D.mvPolyElimInr Q ∈
        D.submodSubfield_9 * smDep p _ (PFC p) 1 (2 * b + D.n * D.N * (2 * b) : ℕ) := by
  obtain ⟨dBImpl, hpd⟩ : ∃ dBImpl, pull p (PFC p) D.n (Sum.inl : α → α ⊕ β) D.subfieldAux_12 = dBImpl := ⟨_, rfl⟩
  have hdB : aevalEqInl p (PFC p) D.n (β := β) D.den = dBImpl := D.pullEqSubfield.symm.trans hpd
  obtain ⟨A', hA'⟩ : ∃ A', A' = dBImpl ^ e * A - pull p (PFC p) D.n (Sum.inl : α → α ⊕ β) Q := ⟨_, rfl⟩
  have hgvImpl : ev (PFC p) _ D.val4 A' = 0 := by
    change D.subfieldAux_22 A' = 0
    rw [hA', map_sub, map_mul, map_pow, ← hpd, D.sfEqMap, D.sfEqMap, h, sub_self]
  have hvan : EvalCond p (PFC p) D.n D.den D.num A' :=
    D.specIdentity p (PFC p) α β D.Field D.n D.den D.num D.val4 A' D.nStrictBound D.injectiveGtValEq
        D.subfieldNeZero
      D.subfieldEq_14 hgvImpl
  have hfacts := D.primeCharP_2 (Sum.inl : α → α ⊕ β) Sum.inl_injective
  have hSubfieldEq_23 : pull p (PFC p) D.n (Sum.inl : α → α ⊕ β) Q ∈ smDep p _ (PFC p) 1 b :=
    hfacts.1 1 b Q (by rw [Pi.one_comp]; exact hQ)
  have hpowA : dBImpl ^ e ∈ smDep p _ (PFC p) 1 (e * D.N : ℕ) := by
    have := powDep (Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.denSubmodDep (β := β) D.nStrictBound D.hDenLeN) e
    rw [hdB] at this
    simpa [Nat.cast_mul] using this
  have hSubfieldEqBy : A' ∈ smDep p _ (PFC p) 1 ((2 * b : ℕ) : ℝ) := by
    have hb' : (e : ℝ) * D.N ≤ b := by exact_mod_cast he
    rw [hA']
    refine sub_mem (Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.qMemDep (mulDep hpowA hA) ?_)
      (Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.qMemDep hSubfieldEq_23 ?_)
    · push_cast; linarith
    · push_cast; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hT := D.submodDepSubfield (2 * b) A' (by omega) hSubfieldEqBy hvan
  rw [hdB] at hT
  have hPowEqBy_138 : D.T A' = dBImpl ^ e * D.T A - pull p (PFC p) D.n (Sum.inl : α → α ⊕ β) Q * dBImpl ^ D.n := by
    have hQ1Aux : D.T (pull p (PFC p) D.n (Sum.inl : α → α ⊕ β) Q) =
        pull p (PFC p) D.n (Sum.inl : α → α ⊕ β) Q * dBImpl ^ D.n := by
      rw [← mul_one (pull p (PFC p) D.n (Sum.inl : α → α ⊕ β) Q), D.topLeMapMatrix, D.T_one, mul_one, hdB]
    rw [hA', map_sub, hQ1Aux, ← hpd, ← map_pow, D.topLeMapMatrix]
  have hkeyAux : dBImpl ^ (e + D.n * (2 * b - 1)) * D.T A - dBImpl ^ (D.n * (2 * b)) * pull p (PFC p) D.n
      (Sum.inl : α → α ⊕ β) Q =
      dBImpl ^ (D.n * (2 * b - 1)) * D.T A' := by
    have h2 : D.n * (2 * b) = D.n * (2 * b - 1) + D.n := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [hPowEqBy_138, h2]
    ring
  have mvPolyAux_1019 : (sm15 p (PFC p) D.n (2 * b) (rel p (PFC p) D.n D.den D.num)).map
      D.subfieldAux_34.toLinearMap ≤ D.submodSubfield_9 :=
    ((D.primeCharP_2 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).2.2.2.2
        (some ∘ Sum.inl) _ D.valueEqZero_46 (2 * b)
      ((Option.some_injective _).comp Sum.inl_injective) fun l j _ => by
        rw [Function.comp_apply, ← D.toRingHomEqEval l]).trans (Arithmetic.submoduleMatrix.IntegerPointTransfer.unfoldSubmodLe hbkAux _)
  have hdegAux : ∀ c : ℝ, (smDep p _ (PFC p) 1 c).map D.subfieldAux_34.toLinearMap ≤ smDep p _ (PFC p) 1 c := by
    rintro c _ ⟨B, hB, rfl⟩
    exact (D.primeCharP_2 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 c B
        (by rw [Pi.one_comp]; exact hB)
  have h1 := Submodule.mem_map_of_mem (f := D.subfieldAux_34.toLinearMap) hT
  rw [Submodule.map_mul] at h1
  rw [← hkeyAux] at h1
  have h2 := mul_le_mul' mvPolyAux_1019 (hdegAux _) h1
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_mul, map_pow, map_pow, ← hpd, D.pullEq_13,
    D.pullEq_13] at h2
  exact h2
end Data
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
end
end

/- P.M03507 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
namespace Arithmetic.RelativeForm.NumFieldLogHeightCond_6
open NumberField Module IntermediateField
open AbcStatement (ht)
/-- 改写后证明ht恒等式。 -/
theorem arithmeticEq_4 {K : Type} [Field K] [NumberField K] (x : K) : ht x =
    Arithmetic.Roth.Subspace.affHt ![x, 1] := by
  have h1 : (![x, 1] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  rw [ht, Arithmetic.Roth.Subspace.affHt, Arithmetic.Roth.Subspace.relativeLogHeightEqHeight_2 h1,
      Height.logHeight₁_eq_log_mulHeight₁,
    Height.mulHeight₁_eq_mulHeight]
/-- 逐点验证ht恒等式。 -/
theorem finCasesArithEqEq {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (φ : K →+* L)
    (x : K) :
    ht (φ x) = ht x := by
  have hvAux : (fun i => φ ((![x, 1] : Fin 2 → K) i)) = ![φ x, 1] := by
    funext i
    fin_cases i <;> simp
  rw [arithmeticEq_4, arithmeticEq_4, ← hvAux, Arithmetic.Roth.Subspace.toAlgebraAux K L φ 2 ![x, 1]]
/-- 逐步推得ht恒等式。 -/
theorem isIntegralIsIntegralEq {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    [Field L] [NumberField L] [Algebra k L] (x : F) (r : L)
    (hr : ((minpoly k x).map (algebraMap k L)).IsRoot r) : ht r = ht x := by
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  have hmem : r ∈ (minpoly k x).aroots L := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hx))]
    exact hr
  set φ := (algHomAdjoinIntegralEquiv k hx).symm ⟨r, hmem⟩
  have hφ : φ (AdjoinSimple.gen k x) = r := algHomAdjoinIntegralEquiv_symm_apply_gen k hx _
  have hvalAux : (k⟮x⟯).val (AdjoinSimple.gen k x) = x := rfl
  rw [← hφ]
  refine (finCasesArithEqEq (φ : k⟮x⟯ →+* L) (AdjoinSimple.gen k x)).trans ?_
  calc ht (AdjoinSimple.gen k x) = ht ((k⟮x⟯).val (AdjoinSimple.gen k x)) :=
        (finCasesArithEqEq ((k⟮x⟯).val : k⟮x⟯ →+* F) _).symm
    _ = ht x := by rw [hvalAux]
end Arithmetic.RelativeForm.NumFieldLogHeightCond_6
end

/- P.M49722 -/
/- 使用已证的斜率估计给出有界次数模型的基数界。 -/
section
namespace Arithmetic.RelativeForm
open APF Arithmetic.AllDegreesForm
/-- 将数域斜率估计应用于 n 个变量的情形，并保留辅助参数 b。 -/
theorem boundedDegreeCardEq : ArithRelativeFormCond_16 :=
  fun _ _ hn hb => SlopeReduction.leSelfPowTwoNeZeroGt BoundedDegree.slopeBound hn hb
end Arithmetic.RelativeForm
end

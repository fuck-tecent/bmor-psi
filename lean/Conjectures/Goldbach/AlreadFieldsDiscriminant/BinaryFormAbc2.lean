import Conjectures.Goldbach.AlreadFieldsDiscriminant.NumberFieldAtomBounds
import Conjectures.Goldbach.AlreadFieldsDiscriminant.BinaryFormAbc
import Conjectures.Goldbach.AlreadFieldsDiscriminant.DerivativeIdealElimination
import Conjectures.Goldbach.AlreadFieldsDiscriminant.RankDimensionComparison2

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- P.M08980 -/
/- 控制二元齐次式的平移、取模和候选消失阶。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.modularCard Arithmetic.HomogSquarefreeCond
/-- 逐点定义elimInl。 -/
def elimInl (r : ℕ) : HomogSquarefreeCond.IhCases r → ArithAllDegreesFormCarrier r :=
  Sum.elim (fun i => Sum.inl ((5 : Fin 10).succAbove i)) Sum.inr
/-- 定义inlAux_19的取值规则。 -/
def inlAux_19 (r : ℕ) : ℕ → ArithAllDegreesFormCarrier r
  | 0 => .inl 7
  | _ + 1 => .inl 0
/-- 定义submAux_151的取值规则。 -/
def submAux_151 (q s l m κ : ℕ) : ℕ → ℕ
  | 0 => submAux_77 s l m
  | _ + 1 => submMaxBeta_3 1 q s l m κ 1
/-- 以乘积定义mvPolyAux_67。 -/
def mvPolyAux_67 {R : Type} [CommRing R] {q : ℕ} (g₀ : R) (θ : Fin q → R) : MvPolynomial (Fin 2) R :=
  C g₀ * ∏ v, (X 1 - C (θ v) * X 0)
/-- 要求所需的E存在。 -/
def PrimeIsUnitCond : Prop :=
  ∀ q s l m κ r k : ℕ, PrimeInfiniteCond_2 q s l m κ → 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l →
      cardAux 1 q r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : WittField p) (θ : Fin q → WittField p) (s₀ n₀ M : WittField p),
        IsUnit g₀ →
      Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
      ∀ τ : ArithAllDegreesFormCarrier r → ℝ, (∀ x, 0 ≤ τ x) →
      ∃ E : ℕ, grpOver p (fun _ : ArithAllDegreesFormCarrier r => m + 1) (ResGeo.PFC p) (X (.inl 0) ^ E) ∈
        submSubfield_6 p (m + 1) k (mvPolyAux_33 r (submMaxBeta_2 q m) (mvPolyAux_67 g₀ θ) s₀ n₀ M) (inlAux_19 r)
          (submAux_151 q s l m κ) τ (inlAux_4 1 q r s l m κ (τ ∘ elimInl r)) 2
end Arithmetic.AllDegreesForm.FpDual
end
end

/- P.M85428 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
/-- 取IhCases为ArithAllDegreesFormCarrier r。 -/
abbrev IhCases (r : ℕ) : Type := ArithAllDegreesFormCarrier r
namespace IhCases
variable {r : ℕ}
/-- 取polynomialMvPoly_4为.inl 0。 -/
abbrev polynomialMvPoly_4 : IhCases r := .inl 0
/-- 取valuationEqSubring为.inl 1。 -/
abbrev valuationEqSubring : IhCases r := .inl 1
/-- 取beta为.inl 2。 -/
abbrev beta : IhCases r := .inl 2
/-- 取sEval为.inl 3。 -/
abbrev sEval : IhCases r := .inl 3
/-- 取zeta为.inl 4。 -/
abbrev zeta : IhCases r := .inl 4
/-- 取inlLead为.inl 5。 -/
abbrev inlLead : IhCases r := .inl 5
/-- 取sumSm2为.inl 6。 -/
abbrev sumSm2 : IhCases r := .inl 6
/-- 取lead为.inl 7。 -/
abbrev lead : IhCases r := .inl 7
/-- 取inlInr_9为.inl 8。 -/
abbrev inlInr_9 : IhCases r := .inl 8
/-- 取inlInr_12为.inl 9。 -/
abbrev inlInr_12 : IhCases r := .inl 9
/-- 取zRange为.inr j。 -/
abbrev zRange (j : Fin (r ^ 2 + 1)) : IhCases r := .inr j
end IhCases
/-- 逐点定义arithAux_2。 -/
abbrev arithAux_2 (r m : ℕ) : IhCases r → ℕ := fun _ => m + 1
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
/-- 逐点定义aevalAevalEq。 -/
def aevalAevalEq (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) :
    Pt p (Fin 5) (psIdl K (arithAux_2 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* psIdl K (arithAux_2 r m))) (aevalId p (arithAux_2 r m) K) (ρ j)
/-- 由sm15构造submAux_76。 -/
def submAux_76 (k : ℕ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) :
    Submodule K (psIdl K (arithAux_2 r m)) :=
  sm15 p K (m + 1) k (aevalAevalEq p K r m ρ)
/-- 由grpOver构造grpOver_2。 -/
def grpOver_2 (y : IhCases r) : psIdl K (arithAux_2 r m) := grpOver p (arithAux_2 r m) K (X y)
/-- 由aevalId构造aevalEq_29。 -/
def aevalEq_29 : Pt p (Fin 2) (psIdl K (arithAux_2 r m)) :=
  ![aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4, aevalId p (arithAux_2 r m) K IhCases.valuationEqSubring]
/-- 以乘积定义mvPolyWittVector_4。 -/
def mvPolyWittVector_4 (K' : ℕ) {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    Fin 5 → MvPolynomial (IhCases r) (WittVector p K) :=
  mvPolyAux_33 r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M
/-- 由eval₂构造wittVector_16。 -/
def wittVector_16 (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (psIdl K (arithAux_2 r m)) :=
  eval₂ (WittVector.map (C : K →+* psIdl K (arithAux_2 r m))) (aevalEq_29 p K r m) G
/-- 以乘积定义wittVector_14。 -/
def wittVector_14 {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (psIdl K (arithAux_2 r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (aevalId p (arithAux_2 r m) K IhCases.valuationEqSubring - WittVector.map C (θ w) * aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4)
end
/-- 由比值定义maxBeta。 -/
def maxBeta (q r : ℕ) (τ : IhCases r → ℝ) : ℝ :=
  max (τ IhCases.polynomialMvPoly_4) (max (τ IhCases.valuationEqSubring) ((r * τ IhCases.beta + τ IhCases.sEval) / q))
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.HomogSquarefreeCond (submAux_85)
open Arithmetic.HomogSquarefreeCond.AlgA (supportFilter residualPow depAux_2)
/-- 要求所需的R存在。 -/
def PrimeWittVectorCond_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : psIdl K (depA 2 (m + 1))) (I : ProjH (depA 2 (m + 1))) (y : IhCases r)
    (L U : WittVector p (psIdl K (arithAux_2 r m)))
    (N : ℕ), P ∈ submAux_85 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * idlEqP p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : inrE (arithAux_2 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : inrE (arithAux_2 r m)) ∉ (U.coeff j).vars) →
    ∃ R : psIdl K (arithAux_2 r m),
      ev K (depA 2 (m + 1)) ![L, WittVector.map C θ * L + aevalId p (arithAux_2 r m) K y ^ e * U]
          (D p K I P) =
        grpOver_2 p K r m y ^ N * R
/-- 要求属于smDep。 -/
def PrimeCond_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r) (N : ℕ)
      (Q R : psIdl K (arithAux_2 r m))
    (ω : IhCases r → ℝ) (γ : ℝ), Q = grpOver_2 p K r m y ^ N * R → Q ∈ smDep p (arithAux_2 r m) K ω γ →
    R ∈ smDep p (arithAux_2 r m) K ω (γ - N * ω y)
/-- 要求所需的R存在。 -/
def PrimeInjectiveCond : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → IhCases r) (N : Fin n → ℕ)
    (Q : psIdl K (arithAux_2 r m)), Function.Injective y → (∀ j, ∃ R, Q = grpOver_2 p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, grpOver_2 p K r m (y j) ^ N j) * R
/-- 要求属于submAux_76。 -/
def PrimeMvPolyCond_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ)
      (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : psIdl K (depA 2 (m + 1)))
    (x : Pt p (Fin 2) (psIdl K (arithAux_2 r m)))
    (w : WittVector p (psIdl K (arithAux_2 r m))) (D' Λ Γ : ℝ),
    P ∈ smDep p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ smDep p (arithAux_2 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ smDep p (arithAux_2 r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w]) P -
        supportFilter p K m P x ![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] ∈
      submAux_76 p K r m k ρ * smDep p (arithAux_2 r m) K 1 ((Λ + Γ) * D')
/-- 要求赋值恒等式。 -/
def PrimeWittVectorCond_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (psIdl K (arithAux_2 r m))),
    WittVector.truncate (m + 1) (wittVector_14 p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          aevalId p (arithAux_2 r m) K IhCases.valuationEqSubring) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p
            ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4) +
          wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)
/-- 要求属于submAux_76。 -/
def PrimeWittVectorCond_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) (j₀ : Fin 5)
    (c' : WittVector p K)
    (Y w : WittVector p (psIdl K (arithAux_2 r m))) (P : psIdl K (depA 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (wittVector_14 p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
        WittVector.map C c' * aevalAevalEq p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (depAux_2 p (depA 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤
        Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4).coeff j ∈ smDep p (arithAux_2 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p
        ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4) + Y * w).coeff j ∈ smDep p (arithAux_2 r m) K 1
                (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ smDep p (arithAux_2 r m) K 1 (Γ * p ^ j / p ^ m)) →
    (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (aevalEq_29 p K r m) P -
        ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          supportFilter p K m P
            ![WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4,
              WittVector.map C (θ v) * (WittVector.teichmuller p
                  ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4) + Y * w]
            ![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] ∈
      submAux_76 p K r m k ρ * smDep p (arithAux_2 r m) K 1 ((Λ + Γ + (m + 1) * q) * D)
/-- 要求所需的R存在。 -/
def PrimeWittVectorCond_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : psIdl K (depA 2 (m + 1))) (y : IhCases r) (L U : WittVector p (psIdl K (arithAux_2 r m)))
    (E' : Pt p (Fin 2) (psIdl K (arithAux_2 r m))) (N : ℕ), P ∈ submAux_85 p K m θ e g → (N : ℝ) ≤
        g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : inrE (arithAux_2 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : inrE (arithAux_2 r m)) ∉ (U.coeff j).vars) →
    ∃ R, supportFilter p K m P ![L, WittVector.map C θ * L + aevalId p (arithAux_2 r m) K y ^ e * U] E' =
        grpOver_2 p K r m y ^ N * R
/-- 要求属于submAux_76。 -/
def PrimeCharPCond_15 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    grpOver p (arithAux_2 r m) K (map (residualPow p K m) (ρ j)) ∈ submAux_76 p K r m k ρ
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.HomogSquarefreeCond (submAux_78 submAux_143 submMaxBeta submAux_99 submAux_77 submMaxBeta_2 totalDegreeNatDegree cardAux)
open Arithmetic.HomogSquarefreeCond.AlgA (PrimeCharPCond_14 PrimeDepCond PrimeDepCond_3 PrimeWittVectorCond_2 depAux_2 cardAux_10)
open Arithmetic.HomogSquarefreeCond (InjectiveMvPolyCond_2)
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex)
/-- 以乘积定义mvPolyAux_93。 -/
def mvPolyAux_93 (K : Type) [CommRing K] (r : ℕ) : MvPolynomial (IhCases r) K :=
  ∏ j, X (IhCases.zRange j) ^ (ex r j - 1)
/-- 要求所需的Pt存在。 -/
def PrimeCharPCond_22 : Prop := PrimeCharPCond_14 → PrimeDepCond → PrimeWittVectorCond_3 → PrimeWittVectorCond_6 → PrimeDepCond_3 →
    PrimeCond_4 →
  InjectiveMvPolyCond_2 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardAux 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : psIdl K (depA 2 (m + 1))) (N₀ : ℕ),
    P ∈ submAux_78 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (depAux_2 p (depA 2 (m + 1))) N₀ →
    ∃ Pt : psIdl K (arithAux_2 r m),
      grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P -
          grpOver_2 p K r m IhCases.beta ^ submAux_99 r s l m * Pt ∈
        submAux_76 p K r m k (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) *
          smDep p (arithAux_2 r m) K 1 (cardAux_10 q r s l m κ : ℝ) ∧
      Pt ∈ smDep p (arithAux_2 r m) K 1 (cardAux_10 q r s l m κ : ℝ) ∧
      ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
        Pt ∈ smDep p (arithAux_2 r m) K τ
          ((submMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submAux_99 r s l m * τ IhCases.beta)
/-- 要求属于Submodule.span。 -/
def PrimeCharPCond_37 : Prop := PrimeCharPCond_14 → PrimeDepCond → PrimeWittVectorCond_3 → PrimeWittVectorCond_6 → PrimeInjectiveCond →
    InjectiveMvPolyCond_2 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardAux 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : psIdl K (depA 2 (m + 1))) (N₀ : ℕ),
    P ∈ submAux_78 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (depAux_2 p (depA 2 (m + 1))) N₀ →
    ev K _ (aevalEq_29 p K r m) P ∈
      (Submodule.span K {grpOver p (arithAux_2 r m) K (mvPolyAux_93 K r) ^ submAux_77 s l m} ⊔
          submAux_76 p K r m k (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M)) *
        smDep p (arithAux_2 r m) K 1 (cardAux_10 q r s l m κ : ℝ)
/-- 要求所需的n存在。 -/
def PrimeCharPCond_44 : Prop := PrimeWittVectorCond_2 → PrimeCharPCond_22 → PrimeCharPCond_37 → PrimeCharPCond_15 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardAux 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    grpOver p _ K h ∈ submAux_143 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∃ (n : ℕ) (Pt A : Fin n → psIdl K (arithAux_2 r m)),
      grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submMaxBeta q s l m *
            grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) -
          ∑ j, grpOver_2 p K r m IhCases.beta ^ submAux_99 r s l m * Pt j * A j ∈
        submAux_76 p K r m k (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) *
          smDep p (arithAux_2 r m) K 1 (2 * cardAux_10 q r s l m κ : ℝ) ∧
      ∀ j, A j ∈ smDep p (arithAux_2 r m) K 1 κ ∧
          Pt j ∈ smDep p (arithAux_2 r m) K 1 (2 * cardAux_10 q r s l m κ : ℝ) ∧
        (∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
          Pt j ∈ smDep p (arithAux_2 r m) K τ
            ((submMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submAux_99 r s l m * τ
                IhCases.beta)) ∧
        Pt j ∈ (Submodule.span K {grpOver_2 p K r m IhCases.lead ^ submAux_77 s l m} ⊔
            submAux_76 p K r m k (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M)) *
          smDep p (arithAux_2 r m) K 1 (4 * cardAux_10 q r s l m κ : ℝ)
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.FpDual
open Arithmetic.HomogSquarefreeCond (submAux_143 submMaxBeta submMaxBeta_2 cardAux inlAux_4)
open Arithmetic.HomogSquarefreeCond.AlgA (PrimeWittVectorCond_2)
/-- 由submSubfield_6构造submSubfield_12。 -/
def submSubfield_12 (p : ℕ) [Fact p.Prime] (q s l m κ r k : ℕ) {n : ℕ} (g₀ : WittField p) (θ : Fin n → WittField p)
    (s₀ n₀ M : WittField p)
    (τ : IhCases r → ℝ) : ℕ → Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (arithAux_2 r m)) :=
  submSubfield_6 p (m + 1) k (mvPolyAux_33 r (submMaxBeta_2 q m) (mvPolyAux_67 g₀ θ) s₀ n₀ M) (inlAux_19 r)
      (submAux_151 q s l m κ) τ
    (inlAux_4 1 q r s l m κ (τ ∘ elimInl r))
/-- 要求所需的Q₁存在。 -/
def MvPolyHomogCond_29 : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (c : K), h ≠ 0 →
      h.IsHomogeneous δ → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (IhCases r) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 2 * G + δ ∧
      C c ^ G * X IhCases.polynomialMvPoly_4 ^ δ = aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h * Q₁ + X
          IhCases.polynomialMvPoly_4 ^ G * Q₂ +
        (X IhCases.inlInr_9 * X IhCases.polynomialMvPoly_4 + X IhCases.inlInr_12 * X IhCases.valuationEqSubring - C c) * Q₃
/-- 要求属于submSubfield_12。 -/
def PrimeLocalResolutionDataCond : Prop := PrimeWittVectorCond_2 → PrimeCharPCond_22 → PrimeCharPCond_37 → PrimeCharPCond_15 → PrimeCharPCond_44 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardAux 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : WittField p) (θ : Fin q → WittField p) (s₀ n₀ M : WittField p),
      IsUnit g₀ →
    Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (ResGeo.PFC p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    grpOver p _ (ResGeo.PFC p) h ∈ submAux_143 p (ResGeo.PFC p) m θ (r ^ 2) l
            (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
    grpOver p (arithAux_2 r m) (ResGeo.PFC p) (X IhCases.polynomialMvPoly_4 ^ submMaxBeta q s l m * aeval
            ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) ∈
      (submSubfield_12 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 ⊔
        submAux_76 p (ResGeo.PFC p) r m k
            (mvPolyWittVector_4 p (ResGeo.PFC p) r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M)) *
      smDep p (arithAux_2 r m) (ResGeo.PFC p) 1 ((cardAux 1 q r s l m κ / 2 : ℕ) : ℝ)
/-- 要求属于Submodule.span。 -/
def CardPrimeCond_9 : Prop := PrimeCharPCond_15 → MvPolyHomogCond_29 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → cardAux 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : WittField p) (θ : Fin q → WittField p) (s₀ n₀ M : WittField p),
      IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (ResGeo.PFC p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
    grpOver p (arithAux_2 r m) (ResGeo.PFC p) (X IhCases.polynomialMvPoly_4 ^ (submMaxBeta q s l m + δ)) ∈
      (Submodule.span (ResGeo.PFC p) {(grpOver p (arithAux_2 r m) (ResGeo.PFC p)
          (X IhCases.polynomialMvPoly_4) ^ submAux_151 q s l m κ 1)} ⊔
        submAux_76 p (ResGeo.PFC p) r m k
            (mvPolyWittVector_4 p (ResGeo.PFC p) r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) ⊔
        Submodule.span (ResGeo.PFC p)
          {(grpOver p (arithAux_2 r m) (ResGeo.PFC p)
              (X IhCases.polynomialMvPoly_4 ^ submMaxBeta q s l m * aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h))}) *
      smDep p (arithAux_2 r m) (ResGeo.PFC p) 1 ((cardAux 1 q r s l m κ / 2 : ℕ) : ℝ)
/-- 要求属于smDep。 -/
def PrimeGrpOverCond_2 : Prop :=
  ∀ (q s l m κ r : ℕ), 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
      (δ : ℕ), δ ≤ κ →
    ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
      grpOver p (arithAux_2 r m) K (X IhCases.polynomialMvPoly_4 ^ (submMaxBeta q s l m + δ)) ∈ smDep p (arithAux_2 r m) K 1
              (cardAux 1 q r s l m κ : ℝ) ∧
      grpOver p (arithAux_2 r m) K (X IhCases.polynomialMvPoly_4 ^ (submMaxBeta q s l m + δ)) ∈
        smDep p (arithAux_2 r m) K τ (inlAux_4 1 q r s l m κ (τ ∘ elimInl r) 1)
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.FpDual
open Arithmetic.HomogSquarefreeCond (submMaxBeta submMaxBeta_2 cardAux submMaxBeta_3 submMaxBeta_5 submMaxBeta_4 inlAux_4)
open Arithmetic.HomogSquarefreeCond.AlgA (PrimeWittVectorCond_2)
/-- 由多项式不等式推出PrimeIsUnitCond。 -/
theorem mulPosUnfold (hIso : PrimeWittVectorCond_2) (mulPos_21 : PrimeCharPCond_22) (mulPos_20 : PrimeCharPCond_37) (inverseAux_4 : PrimeCharPCond_15)
    (hOne : PrimeCharPCond_44) (mulPos_22 : PrimeLocalResolutionDataCond) (leOfDvd_2 : MvPolyHomogCond_29) (stepsAux : CardPrimeCond_9)
    (lKCond : PrimeGrpOverCond_2) : PrimeIsUnitCond := by
  intro q s l m κ r k hC hq hr hl hk p _ hp g₀ θ s₀ n₀ M hg hθ hs hn hM τ hτ
  have hX : 0 < 100 * 1 * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
  have hY : 0 < submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 1 q s l m κ (1 + 1) := by
    unfold submMaxBeta_3 submMaxBeta_5; positivity
  have hSB : cardAux 1 q r s l m κ =
      100 * 1 * q * r ^ 4 * (submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 1 q s l m κ
          (1 + 1)) := rfl
  have hr2Aux : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * 1 * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * 1 * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ submMaxBeta_3 1 q s l m κ (1 + 1) := by
      unfold submMaxBeta_3 submMaxBeta_5
      have : 1 ≤ (8 * 1) ^ (1 + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 1 q s
        l m κ (1 + 1)) hX
    omega
  obtain ⟨h, δ, listHeightLog, hhom, hδ, hmem⟩ := hC p (ResGeo.PFC p) θ (r ^ 2) hθ hr2Aux hκ
  refine ⟨submMaxBeta q s l m + δ, ?_⟩
  have hkkCore : 2 * (cardAux 1 q r s l m κ / 2) ≤ k := by omega
  have h0 := mulPos_22 hIso mulPos_21 mulPos_20 inverseAux_4 hOne q s l m κ r k hq hr hl hk p hp g₀ θ s₀ n₀ M hg hθ hs
      hn hM h δ hhom hδ
    hmem τ hτ
  have h1 := stepsAux inverseAux_4 leOfDvd_2 q s l m κ r k hq hr hk p hp g₀ θ s₀ n₀ M hM h δ listHeightLog hhom hδ
  obtain ⟨h2, h3⟩ := lKCond q s l m κ r hq hr p (ResGeo.PFC p) δ hδ τ hτ
  have key := Arithmetic.A.arithMembership (p := p) (K := ResGeo.PFC p) (n := m + 1) (k := k) (φ := Unit)
    (rr := fun i => eval₂ (WittVector.map C) (aevalId p (fun _ : IhCases r => m + 1) (ResGeo.PFC p))
      (mvPolyAux_33 r (submMaxBeta_2 q m) (mvPolyAux_67 g₀ θ) s₀ n₀ M i)) (τ := τ)
    (γ := inlAux_4 1 q r s l m κ (τ ∘ elimInl r))
    (U := fun j _ => grpOver p _ _ (X (inlAux_19 r j)) ^ submAux_151 q s l m κ j)
    (F := fun j => if j = 0 then
      grpOver p (arithAux_2 r m) (ResGeo.PFC p)
              (X IhCases.polynomialMvPoly_4 ^ submMaxBeta q s l m * aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h)
      else grpOver p (arithAux_2 r m) (ResGeo.PFC p) (X IhCases.polynomialMvPoly_4 ^ (submMaxBeta q s l m + δ)))
    (d := 1) le_rfl hkkCore ?_ ?_ ?_
  · exact key
  · exact h0
  · intro j hj f
    obtain rfl : j = 0 := by omega
    exact h1
  · intro j hj1 hj2
    obtain rfl : j = 1 := by omega
    exact ⟨Arithmetic.A.submDepBound_4 (by exact_mod_cast hk) h2, h3⟩
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
end

/- P.M76522 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.HomogSquarefreeCond (mvPolyAux_221)
open Arithmetic.HomogSquarefreeCond.AlgA (PrimeCharPCond_14 PrimeDepCond PrimeDepCond_3 supportFilter residualPow)
namespace RootSubPowCharPow
section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
variable (p K r m) in
/-- 要求属于smDep。 -/
def CoeffSubmDepCond (ω : IhCases r → ℝ) (lam : ℝ) (x : WittVector p (psIdl K (arithAux_2 r m))) : Prop :=
  ∀ j ≤ m, x.coeff j ∈ smDep p (arithAux_2 r m) K ω (lam * p ^ j / p ^ m)
/-- 由depIffSupp.2推出属于smDep。 -/
theorem depBound {ω : IhCases r → ℝ} {γ γ' : ℝ} {Q : psIdl K (arithAux_2 r m)}
    (h : Q ∈ smDep p (arithAux_2 r m) K ω γ)
    (hγ : γ ≤ γ') : Q ∈ smDep p (arithAux_2 r m) K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hγ
/-- 借助单调性证明CoeffSubmDepCond。 -/
theorem CoeffSubmDepCond.mono {ω : IhCases r → ℝ} {lam mvPolyAux_1020 : ℝ} {x : WittVector p (psIdl K (arithAux_2 r m))}
    (h : CoeffSubmDepCond p K r m ω lam x) (hle : lam ≤ mvPolyAux_1020) : CoeffSubmDepCond p K r m ω mvPolyAux_1020 x := fun j hj =>
  depBound (h j hj) (by gcongr)
variable {ω : IhCases r → ℝ}
/-- 由hj推出CoeffSubmDepCond。 -/
theorem CoeffSubmDepCond.mul (hW : PrimeDepCond) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (psIdl K (arithAux_2 r m))}
    (hlam : 0 ≤ lam) (hmuCore : 0 ≤ mu) (hx : CoeffSubmDepCond p K r m ω lam x) (hy : CoeffSubmDepCond p K r m ω mu y) :
    CoeffSubmDepCond p K r m ω (lam + mu) (x * y) := fun j hj =>
  ((hW p K (arithAux_2 r m) m ω hω).1 x y lam mu hlam hmuCore hx hy j hj).1
/-- 由hj推出CoeffSubmDepCond。 -/
theorem CoeffSubmDepCond.add (hW : PrimeDepCond) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (psIdl K (arithAux_2 r m))}
    (hlam : 0 ≤ lam) (hmuCore : 0 ≤ mu) (hx : CoeffSubmDepCond p K r m ω lam x) (hy : CoeffSubmDepCond p K r m ω mu y) :
    CoeffSubmDepCond p K r m ω (max lam mu) (x + y) := fun j hj =>
  ((hW p K (arithAux_2 r m) m ω hω).1 x y lam mu hlam hmuCore hx hy j hj).2.1
/-- 由hj推出CoeffSubmDepCond。 -/
theorem CoeffSubmDepCond.midFldGt (hW : PrimeDepCond) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (psIdl K (arithAux_2 r m))}
    (hlam : 0 ≤ lam) (hmuCore : 0 ≤ mu) (hx : CoeffSubmDepCond p K r m ω lam x) (hy : CoeffSubmDepCond p K r m ω mu y) :
    CoeffSubmDepCond p K r m ω (max lam mu) (x - y) := fun j hj =>
  ((hW p K (arithAux_2 r m) m ω hω).1 x y lam mu hlam hmuCore hx hy j hj).2.2
/-- 化简后证明CoeffSubmDepCond。 -/
theorem CoeffSubmDepCond.const (hW : PrimeDepCond) (hω : ∀ l, 0 ≤ ω l) (c : WittVector p K) :
    CoeffSubmDepCond p K r m ω 0 (WittVector.map C c) := fun j _ => by
  simpa using (hW p K (arithAux_2 r m) m ω hω).2.2.1 c j
/-- 由定义得CoeffSubmDepCond。 -/
theorem CoeffSubmDepCond.aevalId (hW : PrimeDepCond) (hω : ∀ l, 0 ≤ ω l) (l : IhCases r) :
    CoeffSubmDepCond p K r m ω (ω l) (aevalId p (arithAux_2 r m) K l) :=
  (hW p K (arithAux_2 r m) m ω hω).2.2.2 l rfl
/-- 由hW推出CoeffSubmDepCond。 -/
theorem CoeffSubmDepCond.lamVec (hW : PrimeDepCond) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam)
    {c : psIdl K (arithAux_2 r m)}
    (hc : c ∈ smDep p (arithAux_2 r m) K ω (lam / p ^ m)) :
        CoeffSubmDepCond p K r m ω lam (WittVector.teichmuller p c) :=
  (hW p K (arithAux_2 r m) m ω hω).2.1 c lam hlam hc
omit [Fact p.Prime] in
/-- 化简后证明属于smDep。 -/
theorem CoeffSubmDepCond.hahnEqPS {lam : ℝ} {x : WittVector p (psIdl K (arithAux_2 r m))}
    (h : CoeffSubmDepCond p K r m ω lam x) :
    x.coeff 0 ∈ smDep p (arithAux_2 r m) K ω (lam / p ^ m) := by
  simpa using h 0 (Nat.zero_le m)
/-- 用归纳法证明CoeffSubmDepCond。 -/
theorem CoeffSubmDepCond.pow (hW : PrimeDepCond) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam)
    {x : WittVector p (psIdl K (arithAux_2 r m))} (hx : CoeffSubmDepCond p K r m ω lam x) (n : ℕ) :
    CoeffSubmDepCond p K r m ω (n * lam) (x ^ n) := by
  induction n with
  | zero =>
    have h1 := CoeffSubmDepCond.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul hW hω (by positivity) hlam hx
/-- 用归纳法证明CoeffSubmDepCond。 -/
theorem CoeffSubmDepCond.inlMemInr (hW : PrimeDepCond) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam) {ι : Type}
    (s : Finset ι) (f : ι → WittVector p (psIdl K (arithAux_2 r m)))
    (hf : ∀ i ∈ s, CoeffSubmDepCond p K r m ω lam (f i)) :
    CoeffSubmDepCond p K r m ω (s.card * lam) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := CoeffSubmDepCond.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_one_mul,
        (add_comm)]
    exact (hf a (Finset.mem_insert_self a s)).mul hW hω hlam (by positivity)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
end Degrees
section Free
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
variable (r m) in
/-- 组合各分量定义elimInr_25。 -/
abbrev elimInr_25 : inrE (arithAux_2 r m) := ⟨(IhCases.beta, 0), Nat.succ_pos m⟩
variable (p K r m) in
/-- 由WittVector.map构造subringWittVector_3。 -/
def subringWittVector_3 : Subring (WittVector p (psIdl K (arithAux_2 r m))) :=
  (WittVector.map (supported K {v : inrE (arithAux_2 r m) | v ≠ elimInr_25 r m}).val.toRingHom).range
/-- 用外延性验证属于subringWittVector_3。 -/
theorem coeffIff_5 {x : WittVector p (psIdl K (arithAux_2 r m))} :
    x ∈ subringWittVector_3 p K r m ↔ ∀ j, x.coeff j ∈ supported K
        {v : inrE (arithAux_2 r m) | v ≠ elimInr_25 r m} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]
/-- 由定义得不属于x.coeff。 -/
theorem elimInrNotMemCoeff {x : WittVector p (psIdl K (arithAux_2 r m))} (hx : x ∈ subringWittVector_3 p K r m)
    (j : ℕ) :
    elimInr_25 r m ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (coeffIff_5.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl
/-- 改写后证明属于subringWittVector_3。 -/
theorem wittVectorMembership (c : WittVector p K) :
    WittVector.map (C : K →+* psIdl K (arithAux_2 r m)) c ∈ subringWittVector_3 p K r m :=
  coeffIff_5.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _
/-- 化简后证明属于subringWittVector_3。 -/
theorem aevalEqMembership_4 {l : IhCases r} (hl : l ≠ IhCases.beta) :
    aevalId p (arithAux_2 r m) K l ∈ subringWittVector_3 p K r m :=
  coeffIff_5.2 fun j => by
    simp only [aevalId, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he =>
          hl (congrArg (fun v : inrE (arithAux_2 r m) => v.1.1) he)
    · exact zero_mem _
/-- 改写后证明属于subringWittVector_3。 -/
theorem wittVectorMembership_2 {c : psIdl K (arithAux_2 r m)}
    (hc : c ∈ supported K {v : inrE (arithAux_2 r m) | v ≠ elimInr_25 r m}) :
    WittVector.teichmuller p c ∈ subringWittVector_3 p K r m :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩
end Free
section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
/-- 用外延性验证所需的w存在。 -/
theorem exWittTruncate [CharP K p] (hInv : PrimeCharPCond_14) (y : WittVector p (psIdl K (arithAux_2 r m))) :
    ∃ w : WittVector p (psIdl K (arithAux_2 r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ (ω : IhCases r → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) → CoeffSubmDepCond p K r m ω lam y →
        CoeffSubmDepCond p K r m ω (m * lam) w) ∧
      (y ∈ subringWittVector_3 p K r m → w ∈ subringWittVector_3 p K r m) := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (arithAux_2 r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1)
        (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro ω lam hlam hω hy j hj
    simp only [WittVector.coeff_mk, hj, ↓reduceIte]
    exact h2 ω lam hlam hω hy j hj
  · intro hy
    refine coeffIff_5.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v hvAux => ?_
      rintro rfl
      exact h3 (elimInr_25 r m) (fun i _ => elimInrNotMemCoeff hy i) j hj hvAux
    · exact zero_mem _
/-- 化简后证明乘积恒等式。 -/
theorem prodEqWittVector {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) :
    wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C g₀ * ∏ u, (aevalId p (arithAux_2 r m) K IhCases.valuationEqSubring -
        WittVector.map C (θ u) * aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4) := by
  simp [wittVector_16, aevalEq_29, eval₂_prod]
/-- 改写后证明aevalAevalEq恒等式。 -/
theorem wittVectorEq_20 {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    aevalAevalEq p K r m (mvPolyWittVector_4 p K r K' g₀ θ s₀ n₀ M) 0 =
      WittVector.map C s₀ ^ r * wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        aevalId p (arithAux_2 r m) K IhCases.beta ^ r * aevalId p (arithAux_2 r m) K IhCases.sEval := by
  rw [prodEqWittVector]
  simp [aevalAevalEq, mvPolyWittVector_4, mvPolyAux_33, eval₂_prod]
/-- 改写后证明赋值恒等式。 -/
theorem grpOverEqWittVector [CharP K p] {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) :
    grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring]
            (mvPolyAux_221 (residualPow p K m g₀) (fun w => residualPow p K m (θ w)) v)) =
      (wittVector_14 p K r m g₀ θ v).coeff 0 ^ p ^ m := by
  have key : ∀ x : WittVector p (psIdl K (arithAux_2 r m)), x.coeff 0 ^ p ^ m =
      ((iterateFrobenius (psIdl K (arithAux_2 r m)) p m).comp WittVector.constantCoeff) x := fun x => by
    simp [iterateFrobenius_def]
  rw [key, wittVector_14, map_mul, map_prod]
  simp [mvPolyAux_221, residualPow, iterateFrobenius_def, grpOver, map_prod]
  left
  refine Finset.prod_congr rfl fun x _ => ?_
  have hsub : ∀ a b : WittVector p (psIdl K (arithAux_2 r m)), (a - b).coeff 0 = a.coeff 0 - b.coeff 0 :=
    fun a b => map_sub WittVector.constantCoeff a b
  rw [hsub, WittVector.mul_coeff_zero, sub_pow_char_pow, mul_pow]
  simp [WittVector.map_coeff]
end Algebra
section Bounds
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : IhCases r → ℝ}
/-- 由hτ推出maxBeta非负。 -/
theorem maxBetaNonneg (hτ : ∀ l, 0 ≤ τ l) : 0 ≤ maxBeta q r τ :=
  (hτ _).trans (le_max_left _ _)
/-- 由le_max_left推出polynomialMvPoly_4的上界。 -/
theorem maxBetaBound : τ IhCases.polynomialMvPoly_4 ≤ maxBeta q r τ := le_max_left _ _
/-- 由le_max_left推出赋值的上界。 -/
theorem maxBetaBound_2 : τ IhCases.valuationEqSubring ≤ maxBeta q r τ :=
  (le_max_left _ _).trans (le_max_right _ _)
/-- 由线性关系推出乘积的上界。 -/
theorem betaLeMaxBeta (hq : 1 ≤ q) :
    r * τ IhCases.beta + τ IhCases.sEval ≤ q * maxBeta q r τ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h : (r * τ IhCases.beta + τ IhCases.sEval) / q ≤ maxBeta q r τ :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [div_le_iff₀ hq'] at h
  linarith
/-- 化简后证明CoeffSubmDepCond。 -/
theorem maxBetaAevalEq (hW : PrimeDepCond) (hτ : ∀ l, 0 ≤ τ l) (θ : WittVector p K) :
    CoeffSubmDepCond p K r m τ (maxBeta q r τ) (aevalId p (arithAux_2 r m) K IhCases.valuationEqSubring -
      WittVector.map C θ * aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4) := by
  have h := (CoeffSubmDepCond.aevalId (p := p) (K := K) (m := m) hW hτ IhCases.valuationEqSubring).midFldGt hW hτ (hτ _)
    (by simpa using hτ IhCases.polynomialMvPoly_4) ((CoeffSubmDepCond.const hW hτ θ).mul hW hτ le_rfl (hτ _)
        (CoeffSubmDepCond.aevalId hW hτ IhCases.polynomialMvPoly_4))
  refine h.mono (max_le maxBetaBound_2 ?_)
  simpa using maxBetaBound
/-- 改写后证明CoeffSubmDepCond。 -/
theorem maxBetaWittVector (hW : PrimeDepCond) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    CoeffSubmDepCond p K r m τ (((q : ℝ) - 1) * maxBeta q r τ) (wittVector_14 p K r m g₀ θ v) := by
  have hχ := maxBetaNonneg (q := q) hτ
  have h := (CoeffSubmDepCond.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (CoeffSubmDepCond.inlMemInr hW hτ hχ (Finset.univ.erase v) _ fun u _ => maxBetaAevalEq hW hτ (θ u))
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hq, Nat.cast_one, zero_add] at h
  exact h
/-- 改写后证明CoeffSubmDepCond。 -/
theorem maxBetaWittVector_4 (hW : PrimeDepCond) (hτ : ∀ l, 0 ≤ τ l) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) :
    CoeffSubmDepCond p K r m τ (q * maxBeta q r τ)
        (wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
  have hχ := maxBetaNonneg (q := q) hτ
  have h := (CoeffSubmDepCond.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (CoeffSubmDepCond.inlMemInr hW hτ hχ Finset.univ _ fun u _ => maxBetaAevalEq hW hτ (θ u))
  rw [Finset.card_univ, Fintype.card_fin, zero_add] at h
  rw [prodEqWittVector]
  exact h
/-- 由线性关系推出CoeffSubmDepCond。 -/
theorem maxBetaWittVector_3 (hW : PrimeDepCond) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (c : WittVector p K) :
    CoeffSubmDepCond p K r m τ (q * maxBeta q r τ)
      (WittVector.map C c * aevalId p (arithAux_2 r m) K IhCases.beta ^ r * aevalId p
          (arithAux_2 r m) K IhCases.sEval) := by
  have hb : 0 ≤ (r : ℝ) * τ IhCases.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  have h := ((CoeffSubmDepCond.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl hb
    ((CoeffSubmDepCond.aevalId hW hτ IhCases.beta).pow hW hτ (hτ _) r)).mul hW hτ (by linarith) (hτ _)
      (CoeffSubmDepCond.aevalId hW hτ IhCases.sEval)
  exact h.mono (by linarith [betaLeMaxBeta (τ := τ) hq])
/-- 由线性关系推出CoeffSubmDepCond。 -/
theorem maxBetaWittVector_2 (hW : PrimeDepCond) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (K' : ℕ)
    (c : WittVector p K)
    (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    CoeffSubmDepCond p K r m τ (q * maxBeta q r τ)
      (WittVector.map C c * aevalAevalEq p K r m (mvPolyWittVector_4 p K r K' g₀ θ s₀ n₀ M) 0) := by
  have hχ : 0 ≤ (q : ℝ) * maxBeta q r τ :=
      mul_nonneg (Nat.cast_nonneg _) (maxBetaNonneg hτ)
  have hb : 0 ≤ (r : ℝ) * τ IhCases.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  rw [wittVectorEq_20, ← map_pow]
  have h1 := (CoeffSubmDepCond.const (r := r) (m := m) hW hτ (s₀ ^ r)).mul hW hτ le_rfl hχ
    (maxBetaWittVector_4 hW hτ g₀ θ)
  have h2 := ((CoeffSubmDepCond.aevalId (p := p) (K := K) (m := m) hW hτ IhCases.beta).pow hW hτ
      (hτ _) r).mul hW hτ
    hb (hτ _) (CoeffSubmDepCond.aevalId hW hτ IhCases.sEval)
  have h3 := h1.midFldGt hW hτ (by linarith) (by linarith [hτ IhCases.sEval]) h2
  have h4 := (CoeffSubmDepCond.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl
      (le_max_of_le_left (by linarith)) h3
  refine h4.mono ?_
  rw [zero_add, zero_add]
  exact max_le le_rfl (betaLeMaxBeta hq)
end Bounds
section Root
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : IhCases r → ℝ}
/-- 由多项式不等式推出属于smDep。 -/
theorem coeffMemSubmDep_2 (hW : PrimeDepCond) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (psIdl K (arithAux_2 r m))} (θ : WittVector p K)
    (hy : CoeffSubmDepCond p K r m τ (((q : ℝ) - 1) * maxBeta q r τ) y)
    (hw : CoeffSubmDepCond p K r m τ (m * (((q : ℝ) - 1) * maxBeta q r τ)) w)
    (hY : CoeffSubmDepCond p K r m τ (q * maxBeta q r τ) Y)
    (hZImpl : CoeffSubmDepCond p K r m τ (q * maxBeta q r τ) Z) :
    y.coeff 0 ^ (m + 1) ∈ smDep p (arithAux_2 r m) K τ
        ((m + 1) * (((q : ℝ) - 1) * maxBeta q r τ) / p ^ m) ∧
    CoeffSubmDepCond p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4) ∧
    CoeffSubmDepCond p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ)
      (WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalId p
          (arithAux_2 r m) K IhCases.polynomialMvPoly_4) +
        Y * w) ∧
    CoeffSubmDepCond p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ) (Z * w) := by
  have hχ : 0 ≤ maxBeta q r τ := maxBetaNonneg hτ
  have hq1Aux : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h0 : 0 ≤ ((q : ℝ) - 1) * maxBeta q r τ := mul_nonneg hq1Aux hχ
  have h1 : 0 ≤ (m + 1 : ℝ) * (((q : ℝ) - 1) * maxBeta q r τ) := mul_nonneg (by positivity) h0
  have h2 : 0 ≤ (m : ℝ) * (((q : ℝ) - 1) * maxBeta q r τ) := mul_nonneg (by positivity) h0
  have h3 : 0 ≤ (q : ℝ) * maxBeta q r τ := mul_nonneg (Nat.cast_nonneg _) hχ
  have hΛ : 0 ≤ ((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ :=
    mul_nonneg (by nlinarith) hχ
  have hc : y.coeff 0 ^ (m + 1) ∈ smDep p (arithAux_2 r m) K τ
      ((m + 1) * (((q : ℝ) - 1) * maxBeta q r τ) / p ^ m) := by
    have := powDep hy.hahnEqPS (m + 1)
    rw [mul_div_assoc]
    push_cast at this
    exact this
  have hL := (CoeffSubmDepCond.lamVec hW hτ h1 hc).mul hW hτ h1 (hτ _) (CoeffSubmDepCond.aevalId hW hτ IhCases.polynomialMvPoly_4)
  have hL' : CoeffSubmDepCond p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4) :=
    hL.mono (by nlinarith [maxBetaBound (q := q) (τ := τ)])
  have hMulEqAevalEq := hY.mul hW hτ h3 h2 hw
  have hPointEq := hZImpl.mul hW hτ h3 h2 hw
  have hIsIntegralEq_4 := (CoeffSubmDepCond.const (r := r) (m := m) hW hτ θ).mul hW hτ le_rfl hΛ hL'
  refine ⟨hc, hL', ?_, hPointEq.mono (le_of_eq (by ring))⟩
  refine (hIsIntegralEq_4.add hW hτ (by linarith) (by linarith) hMulEqAevalEq).mono ?_
  rw [zero_add]
  exact max_le le_rfl (le_of_eq (by ring))
/-- 清分母后证明属于smDep。 -/
theorem coeffMemSubmDep (hW : PrimeDepCond) (betaAux_4 : PrimeDepCond_3) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (psIdl K (arithAux_2 r m))} (θ : WittVector p K)
    (hy : CoeffSubmDepCond p K r m τ (((q : ℝ) - 1) * maxBeta q r τ) y)
    (hw : CoeffSubmDepCond p K r m τ (m * (((q : ℝ) - 1) * maxBeta q r τ)) w)
    (hY : CoeffSubmDepCond p K r m τ (q * maxBeta q r τ) Y)
    (hZImpl : CoeffSubmDepCond p K r m τ (q * maxBeta q r τ) Z)
    (P : psIdl K (depA 2 (m + 1))) (N₀ D : ℕ) (hP : P ∈ smDep p _ K 1 ((N₀ : ℝ) / p ^ m))
    (hN : N₀ ≤ p ^ m * D) :
    (y.coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
        supportFilter p K m P
          ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4,
            WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalId p
                (arithAux_2 r m) K IhCases.polynomialMvPoly_4) +
              Y * w]
          ![0, Z * w] ∈
      smDep p (arithAux_2 r m) K τ ((((q : ℝ) - 1) * ((m + 1) * D) + D) * maxBeta q r τ) := by
  obtain ⟨hc, hL, hx1, hPointEq⟩ := coeffMemSubmDep_2 hW hτ hq θ hy hw hY hZImpl
  have hχ : 0 ≤ maxBeta q r τ := maxBetaNonneg hτ
  have hq1Aux : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hΛ : 0 ≤ ((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ := mul_nonneg (by nlinarith) hχ
  have hlowAux := betaAux_4 p K (arithAux_2 r m) m τ P
    ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4,
      WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalId p
          (arithAux_2 r m) K IhCases.polynomialMvPoly_4) +
        Y * w] ![0, Z * w] _ _ hΛ hτ ?_ hP
  · refine depBound (mulDep (powDep hc (p ^ m * D - N₀)) hlowAux) ?_
    have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have key : (N₀ : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast hN
    rw [Nat.cast_sub hN, ← sub_nonneg]
    push_cast
    have : (((q : ℝ) - 1) * ((m + 1) * D) + D) * maxBeta q r τ -
        (((p : ℝ) ^ m * D - N₀) * ((m + 1) * (((q : ℝ) - 1) * maxBeta q r τ) / p ^ m) +
          ((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ * (N₀ / p ^ m)) =
        maxBeta q r τ * ((p : ℝ) ^ m * D - N₀) / p ^ m := by
      field_simp
      ring
    rw [this]
    exact div_nonneg (mul_nonneg hχ (sub_nonneg.2 key)) hp0.le
  · intro i j hj
    fin_cases i
    · refine ⟨hL j hj, ?_⟩
      simp
    · exact ⟨hx1 j hj, hPointEq j hj⟩
end Root
end RootSubPowCharPow
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
end

/- P.M93338 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
namespace PrimeCond_4
/-- 取bottomCore为⟨(y, 0), Nat.succ_pos m⟩。 -/
abbrev bottomCore (r m : ℕ) (y : IhCases r) : inrE (arithAux_2 r m) := ⟨(y, 0), Nat.succ_pos m⟩
/-- 化简后证明grpOver_2恒等式。 -/
theorem grpOverEqElimInr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r) :
    grpOver_2 p K r m y = X (bottomCore r m y) ^ p ^ m := by
  simp [grpOver_2, grpOver, aevalId, arithAux_2, bottomCore]
/-- 改写后证明幂恒等式。 -/
theorem grpOverEqMonomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r)
    (N : ℕ) :
    grpOver_2 p K r m y ^ N = monomial (Finsupp.single (bottomCore r m y) (p ^ m * N)) 1 := by
  rw [grpOverEqElimInr, ← pow_mul, X_pow_eq_monomial]
/-- 清分母后证明幂恒等式。 -/
theorem finsuppEqMul_2 (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : IhCases r) (N : ℕ)
    (ω : IhCases r → ℝ) :
    idlEqP p ω (Finsupp.single (bottomCore r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul]
  simp only [natBd, arithAux_2]
  push_cast
  field_simp
  ring
end PrimeCond_4
open PrimeCond_4 in
/-- 由线性关系推出PrimeCond_4。 -/
theorem primeCond_2 : PrimeCond_4 := by
  intro p _ K _ r m y N Q R ω γ hQ hmem
  rw [smDep, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (bottomCore r m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, grpOverEqMonomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have hdegAux : idlEqP p ω (Finsupp.single (bottomCore r m y) (p ^ m * N) + a) ≤ γ :=
      hmem (Finset.mem_coe.mpr hs)
  rw [mLeAdd, finsuppEqMul_2] at hdegAux
  show idlEqP p ω a ≤ γ - N * ω y
  linarith
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.HomogSquarefreeCond.AlgA (residualPow)
namespace PrimeCharPCond_15
/-- 化简后证明grpOver恒等式。 -/
theorem grpOverEqEval (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (IhCases r) (WittVector p K)) :
    grpOver p (arithAux_2 r m) K (map (residualPow p K m) f) =
      (eval₂ (WittVector.map (C : K →+* psIdl K (arithAux_2 r m))) (aevalId p (arithAux_2 r m) K) f).coeff
          0 ^ p ^ m := by
  have : CharP (psIdl K (arithAux_2 r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (psIdl K (arithAux_2 r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (grpOver p (arithAux_2 r m) K).toRingHom.comp (map (residualPow p K m)) =
      (iterateFrobenius (psIdl K (arithAux_2 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (WittVector.map (C : K →+* psIdl K (arithAux_2 r m))) (aevalId p (arithAux_2 r m) K))) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun y => ?_)
    · simp [residualPow, iterateFrobenius_def, WittVector.constantCoeff_apply, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq]
    · simp [grpOver, iterateFrobenius_def, WittVector.constantCoeff_apply, arithAux_2]
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coe_eval₂Hom,
    iterateFrobenius_def, WittVector.constantCoeff_apply] at this
  exact this
/-- 清分母后证明幂为一。 -/
theorem finsuppEqMul_2 (p : ℕ) [Fact p.Prime] {ι : Type} (m : ℕ) (v : inrE (fun _ : ι => m + 1))
    (hvAux : v.1.2 = 0) : idlEqP p (1 : ι → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [natBd, nsmul_eq_mul, Nat.cast_pow, hvAux, zero_add]
  field_simp
  ring
end PrimeCharPCond_15
open PrimeCharPCond_15 in
/-- 改写后证明PrimeCharPCond_15。 -/
theorem haveICharP : PrimeCharPCond_15 := by
  intro p _ K _ _ r m k ρ j hk
  let v : inrE (fun _ : Fin 5 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : psIdl K (fun _ : Fin 5 => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdegAux := finsuppEqMul_2 p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (depIffSupp3 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hdegAux.ge
  · refine (depIffSupp (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hdegAux]
    exact_mod_cast hk
  · rw [grpOverEqEval]
    simp only [AlgHom.toLinearMap_apply, map_pow, depEqCoeff]
    rfl
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.HomogSquarefreeCond (submAux_78 submMaxBeta submAux_99 submAux_77 submMaxBeta_2 totalDegreeNatDegree cardAux submMaxBeta_4 submMaxBeta_3
  submAux_85 InjectiveMvPolyCond_2)
open Arithmetic.HomogSquarefreeCond.AlgA (PrimeCharPCond_14 PrimeDepCond PrimeDepCond_3 depAux_2 cardAux_10 supportFilter residualPow)
namespace PrimeCharPCond_22
open RootSubPowCharPow
section Misc
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
/-- 整理多项式得idlEqP恒等式。 -/
theorem sum14 (a : ProjH (depA 2 (m + 1))) :
    idlEqP p 1 a = (Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a : ℝ) / p ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, depAux_2, natBd, Pi.one_apply, one_mul,
      smul_eq_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [depA]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
  ring
/-- 由线性关系推出属于smDep。 -/
theorem powBoundAux_138 {P : psIdl K (depA 2 (m + 1))} {N₀ : ℕ}
    (hP : P.IsWeightedHomogeneous (depAux_2 p (depA 2 (m + 1))) N₀) :
    P ∈ smDep p _ K 1 ((N₀ : ℝ) / p ^ m) ∧
      ∀ D : ℕ, P ≠ 0 → P ∈ smDep p _ K 1 (D : ℝ) → N₀ ≤ p ^ m * D := by
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hdegAux : ∀ a ∈ P.support, idlEqP p 1 a = (N₀ : ℝ) / p ^ m := fun a ha => by
    rw [sum14, hP (mem_support_iff.1 ha)]
  refine ⟨depIffSupp.2 fun a ha => (hdegAux a ha).le, fun D hNeA hD => ?_⟩
  obtain ⟨a, ha⟩ : P.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 fun h => hNeA (support_eq_empty.1 h)
  have h := depIffSupp.1 hD a ha
  rw [hdegAux a ha, div_le_iff₀ hp0] at h
  exact_mod_cast (by linarith : (N₀ : ℝ) ≤ (p : ℝ) ^ m * D)
/-- 改写后证明属于smDep。 -/
theorem powOneMemSingletonMem (ω : IhCases r → ℝ) (y : IhCases r) :
    grpOver_2 p K r m y ∈ smDep p (arithAux_2 r m) K ω (ω y) := by
  have h := PrimeCond_4.grpOverEqMonomial p K r m y 1
  rw [pow_one] at h
  rw [h]
  refine depIffSupp.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), PrimeCond_4.finsuppEqMul_2]
  simp
/-- 由多项式不等式推出属于smDep。 -/
theorem grpOverMemMul {q : ℕ} {τ : IhCases r → ℝ} {h : MvPolynomial (Fin 2) K} {n : ℕ}
    (hh : h.IsHomogeneous n) :
    grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) ∈
      smDep p (arithAux_2 r m) K τ (n * maxBeta q r τ) := by
  rw [h.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := hh (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    AlgHom.commutes, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  refine depBound (mulDep (powDep (powOneMemSingletonMem τ IhCases.polynomialMvPoly_4) (d 0))
    (powDep (powOneMemSingletonMem τ IhCases.valuationEqSubring) (d 1))) ?_
  rw [← hw]
  push_cast
  nlinarith [maxBetaBound (q := q) (τ := τ), maxBetaBound_2 (q := q) (τ := τ),
    (Nat.cast_nonneg (d 0) : (0 : ℝ) ≤ d 0), (Nat.cast_nonneg (d 1) : (0 : ℝ) ≤ d 1)]
/-- 改写后证明属于smDep。 -/
theorem mulMemAdd_5 {I : Submodule K (psIdl K (arithAux_2 r m))} {a b : ℝ} {x H : psIdl K (arithAux_2 r m)}
    (hx : x ∈ I * smDep p (arithAux_2 r m) K 1 a) (hH : H ∈ smDep p (arithAux_2 r m) K 1 b) :
    H * x ∈ I * smDep p (arithAux_2 r m) K 1 (a + b) := by
  refine Submodule.mul_induction_on hx (fun i hi n hn => ?_) (fun x y hx hy => ?_)
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [add_comm]; exact mulDep hH hn)
  · rw [mul_add]
    exact add_mem hx hy
end Misc
section NumHt
/-- 由整数约束推出乘积的上界。 -/
theorem mulBoundAux_58 {q s l m : ℕ} (hl : 5 * s + 2 ≤ l) : q * submMaxBeta_4 s l m ≤ submMaxBeta q s l m := by
  unfold submMaxBeta_4 totalDegreeNatDegree submMaxBeta submMaxBeta_2 submAux_77
  have h : 2 * (l + s) ≤ 4 * (l - (2 * s + 1)) := by omega
  calc q * ((m + 1) * (2 * submAux_26 m * (l + s))) = q * (m + 1) * submAux_26 m * (2 * (l + s)) := by ring
    _ ≤ q * (m + 1) * submAux_26 m * (4 * (l - (2 * s + 1))) := Nat.mul_le_mul_left _ h
    _ = 4 * q * (m + 1) * (submAux_26 m * (l - (2 * s + 1))) := by ring
/-- 由多项式不等式推出submAux_99的上界。 -/
theorem powBoundAux_412 {r s l m : ℕ} (hr : 2 ≤ r) (hl : 5 * s + 2 ≤ l) :
    (submAux_99 r s l m : ℝ) ≤
      ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * l - s * r) - (r + m + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  have h1 : (s + 1) * (r + 2) ≤ (r + 2 - 1) * l := by
    rw [show r + 2 - 1 = r + 1 by omega]
    nlinarith
  unfold submAux_99 submAux_26
  rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_mul, show r + 2 - 1 = r + 1 by omega]
  push_cast
  have key : (r : ℝ) + 2 + m + 1 ≤ 8 * ((m : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      sq_nonneg (m : ℝ), mul_nonneg (sq_nonneg (m : ℝ)) (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  linarith [key]
/-- 由线性关系推出maxBeta的上界。 -/
theorem addBound_226 {q r : ℕ} (hq : 1 ≤ q) : maxBeta q r 1 ≤ r + 1 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  unfold maxBeta
  simp only [Pi.one_apply, mul_one]
  refine max_le (by linarith) (max_le (by linarith) ?_)
  exact div_le_self (by linarith) hq'
/-- 由多项式不等式推出乘积的上界。 -/
theorem addBound_237 {q r s l m κ : ℕ} (hr : 2 ≤ r) :
    3 * q * (r + 1) * (submMaxBeta_4 s l m + submMaxBeta q s l m) ≤ cardAux_10 q r s l m κ := by
  unfold cardAux_10
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 48 * (r + 1) ≤ 100 * r ^ 4 := by nlinarith [pow_le_pow_left₀ (Nat.zero_le 2) hr 3]
  unfold cardAux
  have hle : submMaxBeta_4 s l m + submMaxBeta q s l m ≤
      submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 1 q s l m κ (1 + 1) := by omega
  calc 3 * q * (r + 1) * (submMaxBeta_4 s l m + submMaxBeta q s l m) * 16
      = q * (48 * (r + 1)) * (submMaxBeta_4 s l m + submMaxBeta q s l m) := by ring
    _ ≤ q * (100 * r ^ 4) * (submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 1 q s l m κ
        (1 + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) hle
    _ = 100 * 1 * q * r ^ 4 * (submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 1 q s l m κ
        (1 + 1)) := by
      ring
end NumHt
section GenLogCond
/-- 由多项式不等式推出乘积的上界。 -/
theorem disjointUnionBound {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    (((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r 1 + m * (((q : ℝ) - 1) * maxBeta q r 1) +
        (m + 1) * q) *
          (totalDegreeNatDegree s l m : ℝ) +
        ((submMaxBeta q s l m - (q - 1) * submMaxBeta_4 s l m : ℕ) : ℝ) * maxBeta q r 1 ≤
            cardAux_10 q r s l m κ ∧
      (submMaxBeta q s l m + totalDegreeNatDegree s l m : ℝ) * maxBeta q r 1 ≤ cardAux_10 q r s l m κ := by
  have hχ : maxBeta q r 1 ≤ r + 1 := addBound_226 hq
  have hValueEqZero_20 : 0 ≤ maxBeta q r 1 := maxBetaNonneg fun _ => zero_le_one
  have hcap : ((3 * q * (r + 1) * (submMaxBeta_4 s l m + submMaxBeta q s l m) : ℕ) : ℝ) ≤
      cardAux_10 q r s l m κ := by
    exact_mod_cast addBound_237 hr
  have hK : ((submMaxBeta q s l m - (q - 1) * submMaxBeta_4 s l m : ℕ) : ℝ) ≤ submMaxBeta q s l m := by
    exact_mod_cast Nat.sub_le _ _
  have hC : (submMaxBeta_4 s l m : ℝ) = (m + 1) * totalDegreeNatDegree s l m := by
    unfold submMaxBeta_4
    push_cast
    ring
  push_cast at hcap
  rw [hC] at hcap
  have hq1Aux : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hD0 : (0 : ℝ) ≤ totalDegreeNatDegree s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ submMaxBeta q s l m := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hX : (0 : ℝ) ≤ (m + 1) * q * (r + 1) := by positivity
  have e1 : ((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r 1 ≤ (m + 1) * q * (r + 1) := by
    have h : (m + 1) * ((q : ℝ) - 1) + 1 ≤ (m + 1) * q := by nlinarith
    calc _ ≤ ((m + 1) * q) * maxBeta q r 1 := mul_le_mul_of_nonneg_right h hValueEqZero_20
      _ ≤ (m + 1) * q * (r + 1) := mul_le_mul_of_nonneg_left hχ (by positivity)
  have e2 : m * (((q : ℝ) - 1) * maxBeta q r 1) ≤ (m + 1) * q * (r + 1) := by
    have h : ((q : ℝ) - 1) * maxBeta q r 1 ≤ q * (r + 1) := by nlinarith
    nlinarith
  have e3A : ((m : ℝ) + 1) * q ≤ (m + 1) * q * (r + 1) := by nlinarith
  have e4 : ((submMaxBeta q s l m - (q - 1) * submMaxBeta_4 s l m : ℕ) : ℝ) * maxBeta q r 1 ≤
      submMaxBeta q s l m * (r + 1) :=
    mul_le_mul hK hχ hValueEqZero_20 hK0
  constructor
  · calc _ ≤ (3 * ((m + 1) * q * (r + 1))) * (totalDegreeNatDegree s l m : ℝ) + submMaxBeta q s l m * (r + 1) :=
          (add_le_add) (mul_le_mul_of_nonneg_right (by linarith) hD0) e4
      _ ≤ 3 * q * (r + 1) * ((m + 1) * totalDegreeNatDegree s l m + submMaxBeta q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1))
              (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ cardAux_10 q r s l m κ := hcap
  · calc (submMaxBeta q s l m + totalDegreeNatDegree s l m : ℝ) * maxBeta q r 1 ≤
          (submMaxBeta q s l m + totalDegreeNatDegree s l m) * (r + 1) :=
          mul_le_mul_of_nonneg_left hχ (by positivity)
      _ ≤ 3 * q * (r + 1) * ((m + 1) * totalDegreeNatDegree s l m + submMaxBeta q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1))
              (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0,
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1))
                (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0)
              (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ cardAux_10 q r s l m κ := hcap
/-- 由整数约束推出totalDegreeNatDegree的上界。 -/
theorem kBound {q r s l m κ k : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r)
    (hk : cardAux 1 q r s l m κ ≤ k) :
    totalDegreeNatDegree s l m ≤ k := by
  have h1 := addBound_237 (q := q) (s := s) (l := l) (m := m) (κ := κ) hr
  have h2 : cardAux_10 q r s l m κ ≤ cardAux 1 q r s l m κ := Nat.div_le_self _ _
  have h3 : totalDegreeNatDegree s l m ≤ submMaxBeta_4 s l m := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  have h4 : submMaxBeta_4 s l m + submMaxBeta q s l m ≤ 3 * q * (r + 1) * (submMaxBeta_4 s l m + submMaxBeta q s l m) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega
end GenLogCond
end PrimeCharPCond_22
open PrimeCharPCond_22 RootSubPowCharPow in
/-- 分情形证明PrimeCharPCond_22。 -/
theorem hRootZeroMem : PrimeCharPCond_22 := by
  intro hInv hW hRoot finrankLog_3 betaAux_4 hRootAux_24 overAux_24 q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀
      hn₀ hM P N₀
    hP hhom
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, ?_, zero_mem _, fun τ _ => zero_mem _⟩
    simp [hP0]
  have hPdeg : P ∈ smDep p _ K 1 ((totalDegreeNatDegree s l m : ℕ) : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + s))) = ((totalDegreeNatDegree s l m : ℕ) : ℝ) := by
      unfold totalDegreeNatDegree submAux_26
      push_cast
      ring
    rwa [he] at h
  have hframe : ∀ v, P ∈ submAux_85 p K m (θ v) r
      (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * l - s * r)) := by
    intro v
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v r (by omega) (by nlinarith)
  obtain ⟨hMvPolyEqZero_2, hdAux⟩ := powBoundAux_138 hhom
  have hN : N₀ ≤ p ^ m * totalDegreeNatDegree s l m := hdAux _ hP0 hPdeg
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * s₀ ^ r = 1 :=
    ⟨(↑hs₀.unit⁻¹ : WittVector p K) ^ r, by rw [← mul_pow, IsUnit.val_inv_mul, one_pow]⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (psIdl K (arithAux_2 r m)),
      Y = WittVector.map C c' * aevalId p (arithAux_2 r m) K IhCases.beta ^ r * aevalId p
          (arithAux_2 r m) K IhCases.sEval := ⟨_, rfl⟩
  have hCardEqBy_4 : ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) → CoeffSubmDepCond p K r m τ (q * maxBeta q r τ) Y :=
      fun τ hτ => by
    rw [hY]
    exact maxBetaWittVector_3 hW hτ hq c'
  have hsplit : wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * aevalAevalEq p K r m
          (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) 0 + Y := by
    have h1 : WittVector.map (C : K →+* psIdl K (arithAux_2 r m)) c' * WittVector.map C s₀ ^ r = 1 := by
      rw [← map_pow, ← map_mul, hc', map_one]
    rw [wittVectorEq_20, hY]
    linear_combination (-wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  choose w hw1 hw2Core hPowEq_11 using fun v => exWittTruncate (r := r) (m := m) hInv
      (wittVector_14 p K r m g₀ θ v)
  have hWittVectorEq_5 : ∀ v, wittVector_14 p K r m g₀ θ v ∈ subringWittVector_3 p K r m := fun v =>
    Subring.mul_mem _ (wittVectorMembership g₀) (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (aevalEqMembership_4 (by simp)) (Subring.mul_mem _ (wittVectorMembership _) (aevalEqMembership_4 (by simp))))
  have hdivAux : ∀ v, ∃ R, supportFilter p K m P
      ![WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) * aevalId p
          (arithAux_2 r m) K IhCases.polynomialMvPoly_4,
        WittVector.map C (θ v) * (WittVector.teichmuller p
            ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4) + Y * w v]
      ![0, WittVector.map C c' * aevalAevalEq p K r m
          (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) 0 * w v] =
        grpOver_2 p K r m IhCases.beta ^ submAux_99 r s l m * R := by
    intro v
    have hMulEqAevalEq : Y * w v = aevalId p (arithAux_2 r m) K IhCases.beta ^ r *
        (WittVector.map C c' * aevalId p (arithAux_2 r m) K IhCases.sEval * w v) := by
      rw [hY]
      ring
    rw [hMulEqAevalEq]
    have hc : (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : inrE (arithAux_2 r m) | x ≠ elimInr_25 r m} :=
      Subalgebra.pow_mem _ (coeffIff_5.1 (hWittVectorEq_5 v) 0) _
    have hL := Subring.mul_mem _ (wittVectorMembership_2 hc)
        (aevalEqMembership_4 (p := p) (K := K) (r := r) (m := m)
      (l := IhCases.polynomialMvPoly_4) (by simp))
    have hU := Subring.mul_mem _ (Subring.mul_mem _ (wittVectorMembership c')
        (aevalEqMembership_4 (p := p) (K := K)
      (r := r) (m := m) (l := IhCases.sEval) (by simp))) (hPowEq_11 v (hWittVectorEq_5 v))
    exact finrankLog_3 p K r m (θ v) r _ P IhCases.beta _ _ _ (submAux_99 r s l m) (hframe v) (powBoundAux_412 hr hl)
      fun j _ => ⟨elimInrNotMemCoeff hL j, elimInrNotMemCoeff hU j⟩
  choose R hR using hdivAux
  have hq1Aux : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hDegreeLeMul : ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) → ∀ v,
      ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R v ∈
        smDep p (arithAux_2 r m) K τ ((((q : ℝ) - 1) *
                ((m + 1) * (totalDegreeNatDegree s l m : ℝ)) + totalDegreeNatDegree s l m) *
          maxBeta q r τ - submAux_99 r s l m * τ IhCases.beta) := by
    intro τ hτ v
    have hy := maxBetaWittVector (m := m) hW hτ hq g₀ θ v
    have hdegAux := coeffMemSubmDep hW betaAux_4 hτ hq (θ v) hy
      (hw2Core v τ _ (mul_nonneg hq1Aux (maxBetaNonneg hτ)) hτ hy)
      (hCardEqBy_4 τ hτ) (maxBetaWittVector_2 hW hτ hq (submMaxBeta_2 q m) c' g₀ θ s₀ n₀ M)
      P N₀ (totalDegreeNatDegree s l m) hMvPolyEqZero_2 hN
    refine hRootAux_24 p K r m IhCases.beta (submAux_99 r s l m) _ _ τ _ ?_ hdegAux
    rw [hR v]
    ring
  have hg' : residualPow p K m g₀ ≠ 0 := (hg₀.map (residualPow p K m)).ne_zero
  have hIcoMem : Function.Injective fun v => residualPow p K m (θ v) :=
      fun a b h => hθ (iterateFrobenius_inj K p m h)
  obtain ⟨hh, permAux_12, hsum⟩ := overAux_24 K q (submMaxBeta_4 s l m) (submMaxBeta q s l m) (residualPow p K m g₀)
    (fun v => residualPow p K m (θ v)) hq hg' hIcoMem (mulBoundAux_58 hl) (X 0 ^ submMaxBeta q s l m)
        (isHomogeneous_X_pow _ _)
  have hEq34 : grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submMaxBeta q s l m = ∑ v, grpOver p (arithAux_2 r m) K
      (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
        (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) := by
    have h := congrArg (fun f => grpOver p (arithAux_2 r m) K
        (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] f)) hsum
    simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, grpOverEqWittVector] at h
    rw [grpOver_2, h]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← pow_mul, submMaxBeta_4]
  obtain ⟨coeff52, hCardEq_17⟩ := disjointUnionBound (s := s) (l := l) (m := m) (κ := κ) hq hr
  have hKC : (q - 1) * submMaxBeta_4 s l m ≤ submMaxBeta q s l m :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (mulBoundAux_58 hl)
  have hMulEq_94 : ((submMaxBeta q s l m - (q - 1) * submMaxBeta_4 s l m : ℕ) : ℝ) =
      submMaxBeta q s l m - ((q : ℝ) - 1) * ((m + 1) * totalDegreeNatDegree s l m) := by
    rw [Nat.cast_sub hKC, Nat.cast_mul, Nat.cast_sub hq]
    unfold submMaxBeta_4
    push_cast
    ring
  have hBeta : ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
      ∑ v, grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
          (((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l
              m - N₀) * R v) ∈
        smDep p (arithAux_2 r m) K τ ((submMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ -
          submAux_99 r s l m * τ IhCases.beta) := by
    intro τ hτ
    refine Submodule.sum_mem _ fun v _ =>
        depBound (mulDep (grpOverMemMul (q := q) (permAux_12 v)) (hDegreeLeMul τ hτ v)) ?_
    rw [hMulEq_94]
    nlinarith
  refine ⟨_, ?_, depBound (hBeta 1 fun _ => zero_le_one) ?_, hBeta⟩
  · rw [hEq34, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun v _ => ?_
    have hτ1 : ∀ l : IhCases r, (0 : ℝ) ≤ (1 : IhCases r → ℝ) l := fun _ => zero_le_one
    have hy := maxBetaWittVector (m := m) hW hτ1 hq g₀ θ v
    have hw := hw2Core v 1 _ (mul_nonneg hq1Aux (maxBetaNonneg hτ1)) hτ1 hy
    obtain ⟨-, hL, hx1, -⟩ := coeffMemSubmDep_2 hW hτ1 hq (θ v) hy hw (hCardEqBy_4 1 hτ1)
      (maxBetaWittVector_2 hW hτ1 hq (submMaxBeta_2 q m) c' g₀ θ s₀ n₀ M)
    have h1 := hRoot p K r m k q g₀ θ v (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) 0 c' Y
        (w v) P N₀
      (totalDegreeNatDegree s l m) _ _ (hw1 v) hsplit hhom hN (by exact_mod_cast kBound hq hr hk)
      (mul_nonneg (by nlinarith) (maxBetaNonneg hτ1)) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg hq1Aux (maxBetaNonneg hτ1))) hL hx1 hw
    have h2 := mulMemAdd_5 h1 (grpOverMemMul (q := q) (τ := 1) (permAux_12 v))
    have h3 : grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
        (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) *
          ev K (depA 2 (m + 1)) (aevalEq_29 p K r m) P -
        grpOver_2 p K r m IhCases.beta ^ submAux_99 r s l m *
          (grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
            (((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l
                m - N₀) * R v)) =
        grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) *
            ev K (depA 2 (m + 1)) (aevalEq_29 p K r m) P -
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) *
            supportFilter p K m P
              ![WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4,
                WittVector.map C (θ v) *
                    (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4) + Y * w v]
              ![0, WittVector.map C c' * aevalAevalEq p K r m
                  (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) 0 *
                w v]) := by
      rw [hR v]
      ring
    rw [h3]
    refine SetLike.le_def.1 (mul_le_mul' le_rfl ?_) h2
    exact fun x hx => depBound hx coeff52
  · simp only [Pi.one_apply, mul_one]
    have : (0 : ℝ) ≤ submAux_99 r s l m := Nat.cast_nonneg _
    linarith
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
end

/- P.M92926 -/
/- 控制二元齐次式的平移、取模和候选消失阶。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial NumberField Arithmetic.modularCard Arithmetic.F
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex)
/-- 由aeval构造mvPDvdEval。 -/
def mvPDvdEval {R : Type} [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C j * X 1, X 1] G
end Arithmetic.HomogSquarefreeCond
end
end

/- P.M68218 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.AlgA
open APF APF.PPM.WCP MvPolynomial
namespace PrimeWittVectorCond_3
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 由线性关系推出属于smDep。 -/
theorem pMemSubmDep_3 {m N₀ D : ℕ} {P : psIdl K (depA 2 (m + 1))}
    (hP : P.IsWeightedHomogeneous (depAux_2 p (depA 2 (m + 1))) N₀) (hN : N₀ ≤ p ^ m * D) :
    P ∈ smDep p _ K 1 D := by
  refine depIffSupp.2 fun a ha => ?_
  have hw : Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a = N₀ := hP (mem_support_iff.1 ha)
  have hw' : (N₀ : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * (p : ℝ) ^ v.1.2 := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    push_cast
    simp [depAux_2, smul_eq_mul]
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [PrimeDepCond_9.supportEq_11]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← hw', div_le_iff₀ hpmAux]
  have : ((N₀ : ℕ) : ℝ) ≤ ((p ^ m * D : ℕ) : ℝ) := Nat.cast_le.2 hN
  push_cast at this
  linarith
/-- 用归纳法证明属于smDep。 -/
theorem mulMemDep_2 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {I : Submodule K (psIdl K dep)} {A B : ℝ}
    {s t : psIdl K dep} (hs : s ∈ smDep p dep K ω B) (ht : t ∈ I * smDep p dep K ω A) :
    s * t ∈ I * smDep p dep K ω (A + B) := by
  induction ht using Submodule.mul_induction_on' with
  | mem_mul_mem i hi u hu =>
    rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [mul_comm]; exact mulDep hu hs)
  | add x _ z _ hx hz =>
    rw [mul_add]
    exact add_mem hx hz
end PrimeWittVectorCond_3
end Arithmetic.HomogSquarefreeCond.AlgA
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.AlgA
open APF APF.PPM.WCP MvPolynomial
namespace PrimeCharPCond_14
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ)
/-- 逐点定义depAux_80。 -/
def depAux_80 (m : ℕ) (ω : ι → ℝ) (lam : ℝ) : WVD.MulSubgroups (psIdl K dep) where
  F γ := (smDep p dep K ω (γ * lam / p ^ m)).toAddSubgroup
  one := by
    have h := powDep (p := p) (dep := dep) (K := K) (ω := ω) (Q := 0)
        (zero_mem (smDep p dep K ω 0)) 0
    simpa using h
  mul := fun {x y a b} ha hb => by
    have h := mulDep (p := p) ha hb
    show a * b ∈ smDep p dep K ω (((x + y : ℤ) : ℝ) * lam / p ^ m)
    convert h using 2
    push_cast
    ring
/-- 逐点定义depAux_14。 -/
def depAux_14 (u : inrE dep) : WVD.MulSubgroups (psIdl K dep) where
  F _ :=
    { carrier := {P | u ∉ P.vars}, add_mem' := fun {a b} ha hb h => by
        classical
        exact (Finset.mem_union.1 (vars_add_subset a b h)).elim ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa [vars_neg] using ha }
  one := by simp
  mul := fun {_ _ a b} ha hb h => by
    classical
    exact (Finset.mem_union.1 (vars_mul a b h)).elim ha hb
end PrimeCharPCond_14
/-- 整理多项式得PrimeCharPCond_14。 -/
theorem depArith : PrimeCharPCond_14 := by
  intro p _ K _ _ ι dep m y
  refine ⟨Arithmetic.submoduleMatrix.ConstSaturation.wittVector_15 (m + 1) y, ?_, ?_, ?_⟩
  · rw [Arithmetic.submoduleMatrix.ConstSaturation.wittVectorEq_33]
    exact congrArg _ (map_pow _ _ _).symm
  · intro ω lam _ _ hy j hj
    have hI : WVD.AnalyticAtH (PrimeCharPCond_14.depAux_80 p K dep m ω lam) 1 m y := fun i hi => by
      show y.coeff i ∈ smDep p dep K ω _
      convert hy i hi using 2
      push_cast
      ring
    have h := Arithmetic.submoduleMatrix.ConstSaturation.wittVector_55 (m + 1) hI j hj
    change _ ∈ smDep p dep K ω _ at h
    convert h using 2
    push_cast
    ring
  · intro u hu j hj
    exact Arithmetic.submoduleMatrix.ConstSaturation.wittVector_55 (Φ := PrimeCharPCond_14.depAux_14 K dep u) (m + 1) (D := y)
        (fun i hi => hu i hi) j hj
end Arithmetic.HomogSquarefreeCond.AlgA
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.HomogSquarefreeCond
namespace PrimeCondCond_6
section CharZeroIntermediateFieldCond
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
/-- 由depIffSupp.2推出属于smDep。 -/
theorem qMemDep2 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω γ) :
    Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 改写后证明属于smDep。 -/
theorem algebraMapMemSubmDep (ω : ι → ℝ) (c : K) : algebraMap K (psIdl K dep) c ∈ smDep p dep K ω 0 := by
  have h := powDep (Submodule.zero_mem (smDep p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ h
/-- 由2推出属于smDep。 -/
theorem submDepBound_2 (N : Submodule K (psIdl K dep)) {c c' : ℝ} (h : c ≤ c') {x : psIdl K dep}
    (hx : x ∈ N * smDep p dep K 1 c) : x ∈ N * smDep p dep K 1 c' :=
  Submodule.mul_le.2 (fun _ hu _ hvAux => Submodule.mul_mem_mul hu (qMemDep2 h hvAux)) hx
omit [Fact p.Prime] in
/-- 由2推出属于N'。 -/
theorem xMemSubmDep (N N' : Submodule K (psIdl K dep)) {c : ℝ} {x : psIdl K dep}
    (hx : x ∈ N * smDep p dep K 1 c) :
    x ∈ (N' ⊔ N) * smDep p dep K 1 c :=
  Submodule.mul_le.2 (fun _ hu _ hvAux => Submodule.mul_mem_mul (Submodule.mem_sup_right hu) hvAux) hx
/-- 改写后证明属于smDep。 -/
theorem mulMemDep_2 (N : Submodule K (psIdl K dep)) {c c' : ℝ} {x y : psIdl K dep}
    (hx : x ∈ N * smDep p dep K 1 c) (hy : y ∈ smDep p dep K 1 c') :
        x * y ∈ N * smDep p dep K 1 (c + c') := by
  have h : N * smDep p dep K 1 c * smDep p dep K 1 c' ≤ N * smDep p dep K 1 (c + c') := by
    rw [mul_assoc]
    exact Submodule.mul_le.2 fun u hu v hvAux =>
      Submodule.mul_mem_mul hu (Submodule.mul_le.2 (fun f hf g hg => mulDep hf hg) hvAux)
  exact h (Submodule.mul_mem_mul hx hy)
/-- 由整数约束推出属于Finset.range。 -/
theorem sumMemRange_2 {x y : psIdl K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ smDep p dep K 1 c)
    (hy : y ∈ smDep p dep K 1 c) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) ∈ smDep p dep K 1 (n * c) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  refine qMemDep2 ?_ (mulDep (powDep hx i) (powDep hy (n - 1 - i)))
  have h : (i : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.2 (by omega)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h hc
end CharZeroIntermediateFieldCond
/-- 由多项式不等式推出幂的上界。 -/
theorem powBoundAux_317 {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * submAux_99 r s l m + submMaxBeta_2 q m * submAux_77 s l m +
        submAux_77 s l m * (submMaxBeta_2 q m + (r ^ 2 + 1) * r ^ 2 + 1) + κ ≤ cardAux_10 q r s l m κ := by
  unfold cardAux_10
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have hg : submAux_99 r s l m ≤ submAux_26 m * (r * l) :=
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have hG : submAux_77 s l m ≤ submAux_26 m * l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hC : 2 * (submAux_26 m * l) ≤ submMaxBeta_4 s l m := by
    unfold submMaxBeta_4 totalDegreeNatDegree
    nlinarith [Nat.zero_le (submAux_26 m * s)]
  have hr4 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hPowEqOneLePow_37 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hΨ : (r ^ 2 + 1) * r ^ 2 ≤ 2 * r ^ 4 := by nlinarith [Nat.one_le_pow 2 r (by omega)]
  have h1 : 2 * submAux_99 r s l m ≤ r ^ 4 * submMaxBeta_4 s l m := by
    calc 2 * submAux_99 r s l m ≤ r * (2 * (submAux_26 m * l)) := by nlinarith
      _ ≤ r ^ 4 * submMaxBeta_4 s l m := Nat.mul_le_mul hr4 hC
  have h2 : submAux_77 s l m * ((r ^ 2 + 1) * r ^ 2) ≤ r ^ 4 * submMaxBeta_4 s l m := by
    calc submAux_77 s l m * ((r ^ 2 + 1) * r ^ 2) ≤ submAux_26 m * l * (2 * r ^ 4) := Nat.mul_le_mul hG hΨ
      _ = r ^ 4 * (2 * (submAux_26 m * l)) := by ring
      _ ≤ r ^ 4 * submMaxBeta_4 s l m := Nat.mul_le_mul_left _ hC
  have h3 : submAux_77 s l m ≤ r ^ 4 * submMaxBeta_4 s l m :=
    (hG.trans (by omega)).trans (Nat.le_mul_of_pos_left _ hPowEqOneLePow_37)
  set Y := submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 1 q s l m κ (1 + 1) with hY
  have hY' : submMaxBeta_3 1 q s l m κ (1 + 1) = 64 * (submMaxBeta q s l m + κ + 1) := by
    simp [submMaxBeta_3, submMaxBeta_5]
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hHahnSeriesEq : r ^ 4 * submMaxBeta_4 s l m ≤ q * r ^ 4 * Y :=
    calc r ^ 4 * submMaxBeta_4 s l m ≤ q * r ^ 4 * submMaxBeta_4 s l m := by nlinarith
      _ ≤ q * r ^ 4 * Y := Nat.mul_le_mul_left _ (by omega)
  have hOneEq_12 : submMaxBeta q s l m + κ ≤ q * r ^ 4 * Y :=
      (show submMaxBeta q s l m + κ ≤ Y by omega).trans (Nat.le_mul_of_pos_left _ hqr)
  have hA : submMaxBeta_2 q m * submAux_77 s l m = submMaxBeta q s l m := rfl
  have e : submAux_77 s l m * (submMaxBeta_2 q m + (r ^ 2 + 1) * r ^ 2 + 1) =
      submMaxBeta q s l m + submAux_77 s l m * ((r ^ 2 + 1) * r ^ 2) + submAux_77 s l m := by
    rw [← hA]; ring
  rw [hA, e, show cardAux 1 q r s l m κ = 100 * (q * r ^ 4 * Y) by unfold cardAux; ring]
  omega
end PrimeCondCond_6
end Arithmetic.HomogSquarefreeCond.AlgA
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.HomogSquarefreeCond
namespace ArithCondCond_3
section projectiveVarieties_2
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}
/-- 由depIffSupp.2推出属于smDep。 -/
theorem qMemDep {x y : ℝ} {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω x) (h : x ≤ y) :
    Q ∈ smDep p dep K ω y :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 由2推出属于M'。 -/
theorem xMemMul {M M' N N' : Submodule K (psIdl K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : psIdl K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx
/-- 由hQ推出smDep的上界。 -/
theorem depBound {x y : ℝ} (h : x ≤ y) : smDep p dep K ω x ≤ smDep p dep K ω y :=
  fun _ hQ => qMemDep hQ h
end projectiveVarieties_2
section exMatDiagonal
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 化简后证明属于smDep。 -/
theorem depMembership_4 {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (y : ι) :
    grpOver p (fun _ : ι => m + 1) K (X y) ∈ smDep p (fun _ : ι => m + 1) K 1 1 := by
  simpa using SigDep.qDep (grpDep (p := p) (dep := fun _ : ι => m + 1) (K := K)
    (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X K y))
end exMatDiagonal
section existsMatrixBlockDiagonal
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
omit [Fact p.Prime] in
/-- 改写后证明属于Arithmetic.null。 -/
theorem xMemArith {ι κ φ : Type} {n k : ℕ} {rr : Pt p κ (psIdl K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → psIdl K fun _ : ι => n} {j : ℕ} {x : psIdl K fun _ : ι => n}
    (h1 : x ∈ smDep p (fun _ : ι => n) K 1 k) (h2 : x ∈ smDep p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U j) *
      smDep p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)
end existsMatrixBlockDiagonal
/-- 由整数约束推出乘积的上界。 -/
theorem finrankBound_10 {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    d * cardAux 1 q r s l m κ ≤ cardAux d q r s l m κ ∧
    2 * cardAux_10 q r s l m κ + submAux_99 r s l m + κ + submMaxBeta q s l m ≤ cardAux 1 q r s l m κ / 2 ∧
    submAux_77 s l m + 2 * cardAux_10 q r s l m κ ≤ cardAux 1 q r s l m κ := by
  have hB : submMaxBeta_3 1 q s l m κ (1 + 1) ≤ submMaxBeta_3 d q s l m κ (d + 1) := by
    simp only [submMaxBeta_3]
    refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num)
        (by omega : 1 + 1 ≤ d + 1)).trans
      (Nat.pow_le_pow_left (by omega) _))
  have hκ : κ ≤ submMaxBeta_3 1 q s l m κ (1 + 1) := by
    simp only [submMaxBeta_3, submMaxBeta_5]
    rw [show (8 * 1) ^ (1 + 1) = 64 by norm_num]; omega
  have hlead : submAux_77 s l m ≤ submMaxBeta q s l m := by
    unfold submMaxBeta submMaxBeta_2; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hbeta : submAux_99 r s l m ≤ r * submMaxBeta_4 s l m := by
    have h1 : submAux_99 r s l m ≤ r * (submAux_26 m * l) := by
      unfold submAux_99
      calc submAux_26 m * ((r - 1) * l - (s + 1) * r) ≤ submAux_26 m * (r * l) :=
            Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
        _ = r * (submAux_26 m * l) := by ring
    have h2 : submAux_26 m * l ≤ submMaxBeta_4 s l m := by
      unfold submMaxBeta_4 totalDegreeNatDegree
      have e : 2 * submAux_26 m * (l + s) = submAux_26 m * l + (submAux_26 m * l + 2 * submAux_26 m * s) := by ring
      calc submAux_26 m * l ≤ 2 * submAux_26 m * (l + s) := by rw [e]; exact Nat.le_add_right _ _
        _ ≤ (m + 1) * (2 * submAux_26 m * (l + s)) := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  set X₁ := submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 1 q s l m κ (1 + 1) with hX₁
  have hr4 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hBNotMemRoots : submAux_99 r s l m ≤ r ^ 4 * X₁ := hbeta.trans (Nat.mul_le_mul hr4 (by omega))
  have polynomialAux_119 : X₁ ≤ r ^ 4 * X₁ := Nat.le_mul_of_pos_left _ (by positivity)
  have realAux_31 : r ^ 4 * X₁ ≤ q * (r ^ 4 * X₁) := Nat.le_mul_of_pos_left _ (by omega)
  have hS1 : cardAux 1 q r s l m κ = 100 * (q * (r ^ 4 * X₁)) := by
    simp only [cardAux, hX₁]; ring
  have hSd : cardAux d q r s l m κ = 100 * d * q * r ^ 4 *
      (submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 d q s l m κ (d + 1)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hS1, hSd]
    have : X₁ ≤ submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 d q s l m κ
        (d + 1) := by omega
    calc d * (100 * (q * (r ^ 4 * X₁))) = 100 * d * q * r ^ 4 * X₁ := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · unfold cardAux_10; rw [hS1]; omega
  · unfold cardAux_10; rw [hS1]; omega
end ArithCondCond_3
end Arithmetic.HomogSquarefreeCond.AlgA
end
end
end

/- P.M99866 -/
/- 通过无穷位估计二元齐次式的系数大小。 -/
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial NumberField Module Arithmetic.modularCard Arithmetic.F
/-- 要求对数恒等式。 -/
def NumberFieldFinrankCond_40 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (finrank ℚ F : ℝ) * AbcStatement.ht ((x : F) / y) + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) =
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (x : F)) (w (y : F)))
/-- 要求所需的j存在。 -/
def NumberFieldMvPolyCond_26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)),
  G ≠ 0 → G.IsHomogeneous q → ∀ (x y : 𝓞 F) (H : ℝ),
      (∀ w : InfinitePlace F, H ≤ Real.log (max (w (x : F)) (w (y : F)))) →
    ∃ j : ℕ, j ≤ finrank ℚ F + q ∧ rangeCoeff G (-(j : 𝓞 F)) 1 ≠ 0 ∧
      ∀ w : InfinitePlace F, H - Real.log (2 * (finrank ℚ F + q + 1)) ≤
          Real.log (w ((x : F) + j * y))
/-- 要求G.IsHomogeneous等条件同时成立。 -/
def MvPolyHomogCond_17 : Prop := ∀ (R : Type) [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R),
  (∀ q, G.IsHomogeneous q → (mvPDvdEval j G).IsHomogeneous q) ∧
  (∀ x y : R, rangeCoeff (mvPDvdEval j G) (x + j * y) y = rangeCoeff G x y) ∧
  rangeCoeff (mvPDvdEval j G) 0 1 = rangeCoeff G (-j) 1 ∧
  (∀ (S : Type) [CommRing S] (f : R →+* S), map f (mvPDvdEval j G) = mvPDvdEval (f j) (map f G)) ∧
  mvPDvdEval (-j) (mvPDvdEval j G) = G
/-- 要求Squarefree。 -/
def MvPolySquarefreeCond : Prop := ∀ (K : Type) [Field K] (j : K) (G : MvPolynomial (Fin 2) K),
  Squarefree G → Squarefree (mvPDvdEval j G)
/-- 要求系数的上界。 -/
def NumberFieldMvPolyCond_27 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (j : ℕ), G.IsHomogeneous q → 0 ≤ B → (∀ i, localHeight (G.coeff i) ≤ B) →
    ∀ i, localHeight ((mvPDvdEval (j : 𝓞 F) G).coeff i) ≤ B + q * Real.log (2 * (j + 1)) + Real.log (q + 1)
/-- 要求polynomialAux_7等条件同时成立。 -/
def MvPolyHomogCond_21 : Prop := ∀ (R : Type) [CommRing R] (q : ℕ) (G : MvPolynomial (Fin 2) R),
    G.IsHomogeneous q →
  (∀ i, (polynomialAux_7 G).coeff i =
    if i ≤ q then G.coeff (Finsupp.single 0 (q - i) + Finsupp.single 1 i) else 0) ∧
  ∀ (S : Type) [CommRing S] (f : R →+* S), polynomialAux_7 (map f G) = (polynomialAux_7 G).map f
/-- 要求polynomialAux_7恒等式。 -/
def CharZeroMvPolyCond_23 : Prop := ∀ (K : Type) [Field K] [CharZero K] (q : ℕ)
    (G : MvPolynomial (Fin 2) K),
  G.IsHomogeneous q → Squarefree G → rangeCoeff G 0 1 ≠ 0 →
    (polynomialAux_7 G).natDegree = q ∧ (polynomialAux_7 G).Separable
/-- 要求存在性。 -/
def NumberFieldPolyCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (f : Polynomial (𝓞 F))
    (B' : ℝ),
  1 ≤ q → f.natDegree = q → (f.map (algebraMap (𝓞 F) F)).Separable → 0 ≤ B' →
      (∀ i, localHeight (f.coeff i) ≤ B') →
    ∃ (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), wittVectorSubfield_16 ≠ 0 ∧ u * f + w * Polynomial.derivative f =
        Polynomial.C wittVectorSubfield_16 ∧
      localHeight wittVectorSubfield_16 ≤ 8 * q ^ 2 * (B' + 1)
/-- 要求Ideal.span的上界。 -/
def NumberFieldMvPolyCond_23 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (x y : 𝓞 F), y ≠ 0 → rangeCoeff G x y ≠ 0 →
    uniqueFactorizationMonoidAux (Ideal.span {rangeCoeff G x y}) ≤
      finrank ℚ F * heightOneSpectrumIntValuation q G x y + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ)
/-- 要求a₁恒等式。 -/
def NumberFieldMvPolyCond_19 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (a b a₁ μ : 𝓞 F), G.IsHomogeneous q → b ≠ 0 → μ ≠ 0 → a₁ * b = μ * a →
    heightOneSpectrumIntValuation q G a₁ μ = heightOneSpectrumIntValuation q G a b
/-- 要求乘积恒等式。 -/
def NumberFieldMvPolyCond_28 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (j : ℕ) (x y : 𝓞 F), heightOneSpectrumIntValuation q (mvPDvdEval (j : 𝓞 F) G) (x + j * y) y =
      heightOneSpectrumIntValuation q G x y
/-- 要求localHeight的上界。 -/
def NumberFieldMvPolyCond_17 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (x y : 𝓞 F), G.IsHomogeneous q → 0 ≤ B → (∀ i, localHeight (G.coeff i) ≤ B) →
    localHeight (rangeCoeff G x y) ≤ B + Real.log (q + 1) + q * max (localHeight x) (localHeight y)
/-- 要求该结论。 -/
def ArithCond_86 : Prop := NumberFieldFinrankCond_62 → NumberFieldFinrankCond_40
/-- 要求MvPolySquarefreeCond。 -/
def ArithCond_184 : Prop := MvPolyHomogCond_17 → MvPolySquarefreeCond
/-- 要求该结论。 -/
def ArithCond_166 : Prop := MvPolyHomogCond_17 → NumberFieldMvPolyCond_28
end Arithmetic.HomogSquarefreeCond
end
end

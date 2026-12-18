import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldAtomBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.RankDimensionComparison2
import Conjectures.Goldbach.AlreadFieldsGeneral.ScaleRegimes2
import Conjectures.Goldbach.AlreadFieldsGeneral.Ultralimits3
import Conjectures.Goldbach.AlreadFieldsGeneral.Ultralimits4
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials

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

/- P.M05060 -/
/- 在维特坐标中验证消失条件与加权次数界。 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
open APF.PPM (sig)
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex mulMemBall)
namespace SigCoeffMonomialMul
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable {r m : ℕ}
variable (p K r m) in
/-- 用幂运算定义algMap。 -/
def algMap : Pt p (Fin 2) (psIdl K (arithAux_2 r m)) :=
  ![aevalId p (arithAux_2 r m) K LtA.coeffGt ^ r * aeval (aevalId p (arithAux_2 r m) K) (mvPolyAux_269 r),
    aevalId p (arithAux_2 r m) K LtA.equivPerm_2 ^ r * aeval (aevalId p (arithAux_2 r m) K) (mvPolyAux_246 r)]
end SigCoeffMonomialMul
open SigCoeffMonomialMul
end Arithmetic.A
end
end

/- P.M57360 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.One
open MvPolynomial NumberField Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.CoreNatAbs
/-- 要求所需的c存在。 -/
def IdealAbsNormCond {ι : Type} (q : ℕ) (x v : ι → ℚ) : Prop :=
  ∃ c : ℚ, 0 ≤ padicValRat q (q * c) ∧ ∀ l, 0 ≤ padicValRat q (v l / x l - c * padicValRat q (x l))
/-- 要求所需的S存在。 -/
def FinitePlaceInfinitePlaceCond {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → ℚ) (V : Matrix σ ι ℚ)
    (G : ℝ) : Prop :=
  ∃ (S : Finset Nat.Primes) (o : Nat.Primes → ℝ) (o' : ℝ), (∀ q ∉ S, o q = 0) ∧
    G ≤ ∑ q ∈ S, o q * Real.log (q : ℕ) + o' ∧ ∀ C : Matrix σ σ ℚ, C.det ≠ 0 →
      (∀ q : Nat.Primes, (∀ a, IdealAbsNormCond q x ((C * V) a)) → o q ≤ padicValRat q C.det) ∧
      ((∀ a l, |(C * V) a l / x l| ≤ 1) → o' ≤ -Real.log |(C.det : ℝ)|)
/-- 用幂运算定义arithOne_2。 -/
def arithOne_2 (K k L : ℕ) : ℕ := 10 ^ 12 * (K + 1) ^ 3 * k * (L + 1)
/-- 要求所需的γ存在。 -/
def PowerSeriesCoeffCond_3 {σ ι : Type} [Fintype σ] {d : ℕ} (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → ℚ)
    (v : Matrix σ (Fin d) ℚ) :
    Prop :=
  ∀ c : σ → ℚ, ∃ γ : Fin d → PowerSeries ℚ, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, aeval a (ξ i) = 0 → aeval γ (ξ i) = 0
/-- 取factorialAux_3为(d + 3).factorial ^ 6。 -/
def factorialAux_3 (d : ℕ) : ℕ := (d + 3).factorial ^ 6
/-- 要求所需的N存在。 -/
def MvPolyEffectiveFormCond : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ factorialAux_3 d ∧
  (∀ i, MatDer 2 (factorialAux_3 d) (ξ i)) ∧ ∀ (F : Type) [Field F] [NumberField F] (x₀ : F) (s : ℕ)
    (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
        LinearIndependent ℚ v.row →
    PowerSeriesCoeffCond_3 ξ (lmulCharpoly d x₀) v →
    FinitePlaceInfinitePlaceCond (fun i : {i // aeval (lmulCharpoly d x₀) (ξ i) ≠ 0} => aeval (lmulCharpoly d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, aeval (lmulCharpoly d x₀) (pderiv l (ξ i)) * v b l)
      (s * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) - factorialAux_3 d)
end Arithmetic.One
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.One
open MvPolynomial NumberField Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.CoreNatAbs
/-- 要求所需的η存在。 -/
def PolyPowerSeriesCond : Prop := ∀ (L : Type) [Field L] (G : Polynomial (PowerSeries L)) (y : L),
  (G.map PowerSeries.constantCoeff).eval y = 0 →
      (G.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 →
    ∃ η : PowerSeries L, G.eval η = 0 ∧ PowerSeries.constantCoeff η = y
/-- 用幂运算定义factorialAux_18。 -/
def factorialAux_18 (d n L : ℕ) : ℕ := arithOne_2 (factorialAux_3 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3))
/-- 要求ValSMon。 -/
def MatIsSymmCases : Prop := ∀ (d n L m X s r : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (S : RationalChart X (2 ^ 2 ^ L) s r (lmulCharpoly d x₀)), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → s + r =
      d → 0 < s → 2 ≤ X →
  d + n + 2 ≤ L → AbcStatement.ht x₀ / (n + 2) ≤
      AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d →
  ((m + 2) ^ 2 ^ 2 ^ factorialAux_18 d n L : ℕ) * Real.log X ≤ AbcStatement.ht x₀ →
  ValSMon (2 ^ 2 ^ factorialAux_18 d n L) m (AbcStatement.ht x₀) S.imEqLm
end Arithmetic.One
end
end
section
noncomputable section
namespace Arithmetic.One
open Polynomial Arithmetic.submoduleMatrix.CoreNatAbs
section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]
/-- 按条件分段定义matrixNatDegree。 -/
def matrixNatDegree (n : ℕ) (g : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j.1 + 1 = n then -g.coeff i else if i.1 = j.1 + 1 then 1 else 0
/-- 由derivative构造derivativeAux。 -/
def derivativeAux (n : ℕ) (g : R[X]) : R[X] := ((n + 1 : ℚ)⁻¹) • derivative g
/-- 由aeval构造aevalDerivative。 -/
def aevalDerivative (n k : ℕ) (g : R[X]) : R[X] :=
  (aeval (matrixNatDegree n (derivativeAux n g)) (hasseDeriv k g)).charpoly
/-- 定义rangeCoeff_2的取值规则。 -/
def rangeCoeff_2 : ℕ → R[X] → List R
  | 0, _ => []
  | n + 1, g => (List.range (n + 1)).map g.coeff ++ rangeCoeff_2 n (derivativeAux n g) ++
      (List.range (n + 1)).flatMap fun k => rangeCoeff_2 n (aevalDerivative n k g)
/-- 以求和定义arithOne_3。 -/
def arithOne_3 {d : ℕ} (t : Fin d → R) : R[X] := X ^ d + ∑ i, C (t i) * X ^ (i : ℕ)
/-- 用幂运算定义rangeCoeffSymbols。 -/
def rangeCoeffSymbols {d : ℕ} (t : Fin d → R) : List R :=
  rangeCoeff_2 d (arithOne_3 t) ++ rangeCoeff_2 d ((-1) ^ d * (arithOne_3 t).comp (1 - X))
end Symbols
/-- 要求CommRing等条件同时成立。 -/
def MvPolyFactorialCond : Prop := (∀ (R S : Type) [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (d : ℕ)
    (t : Fin d → R), rangeCoeffSymbols (φ ∘ t) = (rangeCoeffSymbols t).map φ) ∧
  ∀ d : ℕ, let 𝒮 := rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
    𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, MatDer 2 (factorialAux_3 d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f
/-- 要求系数的上界。 -/
def CharZeroIsAlgClosedCond_12 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (G : L[X]) (n k : ℕ),
  G.natDegree ≤ n → G.eval 1 = 0 → (∀ b, (derivative G).eval b = 0 → 1 ≤ w (b - 1)) →
    w (G.coeff k) ≤ 4 ^ n * max 1 (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1) ∧
      (IsNonarchimedean w → w (G.coeff k) ≤ (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1))
/-- 由比值定义powerSeriesCoeff。 -/
def powerSeriesCoeff {L : Type} [Field L] (y : PowerSeries L) : L :=
  PowerSeries.coeff 1 y / PowerSeries.coeff 0 y
/-- 要求乘积恒等式。 -/
def IsDomainAevalCond : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] (n : ℕ)
    (a : Fin n → R) (h : R[X]),
  (aeval (matrixNatDegree n (∏ i, (X - C (a i)))) h).charpoly = ∏ i, (X - C (h.eval (a i)))
/-- 要求所需的a存在。 -/
def CharZeroIsAlgClosedCond_24 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ)
    (g : (PowerSeries L)[X]),
  g.Monic → g.natDegree = n → (∀ s ∈ rangeCoeff_2 n g, PowerSeries.coeff 0 s = 0 → s = 0) →
    ∃ a : Fin n → PowerSeries L, g = ∏ i, (X - C (a i)) ∧
        (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧
      ∀ i j, PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j
/-- 要求powerSeriesCoeff的上界。 -/
def CharZeroIsAlgClosedCond_19 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x =
      0 → x ≠ 0 →
  (∀ s ∈ rangeCoeff_2 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (powerSeriesCoeff s) ≤ 1) →
    w (powerSeriesCoeff x) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n ∧
    ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w q = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      (∀ s ∈ rangeCoeff_2 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
          w (powerSeriesCoeff s - ρ * e) < 1) →
      ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧
          w (powerSeriesCoeff x - ρ * e) < 1
/-- 要求powerSeriesCoeff至多为一。 -/
def CharZeroIsAlgClosedCond_18 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 →
  IsNonarchimedean w → w (d.factorial : L) = 1 →
  (∀ s ∈ rangeCoeff_2 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (powerSeriesCoeff s) ≤ 1) → w (powerSeriesCoeff x) ≤ 1
/-- 要求该结论。 -/
def ArithOneCond : Prop := PolyPowerSeriesCond → IsDomainAevalCond → CharZeroIsAlgClosedCond_24
/-- 要求两项条件等条件同时成立。 -/
def ArithOneCond_2 : Prop := IsDomainAevalCond → CharZeroIsAlgClosedCond_24 → CharZeroIsAlgClosedCond_12 → CharZeroIsAlgClosedCond_19 ∧
    CharZeroIsAlgClosedCond_18
end Arithmetic.One
end
end
end

/- P.M31033 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.One
open Polynomial
namespace ArithOneCond
variable {L : Type} [Field L] [CharZero L]
/-- 要求所需的a存在。 -/
def PowerSeriesCoeffCond_5 (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∃ a : Fin n → PowerSeries L, g = ∏ i, (X - C (a i)) ∧
      (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧
    ∀ i j, PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j
omit [CharZero L] in
/-- 改写后证明两项为零。 -/
theorem rEqZero_2 {n : ℕ} {g : (PowerSeries L)[X]} (hg : PowerSeriesCoeffCond_5 n g)
    {r : PowerSeries L}
    (hr : g.eval r = 0) (h0 : PowerSeries.constantCoeff r = 0) : r = 0 := by
  obtain ⟨a, rfl, ha, -⟩ := hg
  rw [eval_prod, Finset.prod_eq_zero_iff] at hr
  obtain ⟨i, -, hi⟩ := hr
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
  rw [hi] at h0 ⊢
  exact ha i (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply])
/-- 改写后证明乘积恒等式。 -/
theorem derivativeEq_5 {R : Type} [CommRing R] [Algebra ℚ R] (n : ℕ) (g : R[X]) :
    C ((n : R) + 1) * derivativeAux n g = derivative g := by
  have h : C ((n : R) + 1) = algebraMap ℚ R[X] ((n : ℚ) + 1) := by
    rw [Polynomial.algebraMap_apply]; simp
  rw [h, ← Algebra.smul_def, derivativeAux, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
/-- 改写后证明系数恒等式。 -/
theorem derivativeEqCoeff_4 {R : Type} [CommRing R] [Algebra ℚ R] (n m : ℕ) (g : R[X]) :
    (derivativeAux n g).coeff m = ((n + 1 : ℚ)⁻¹ * (m + 1)) • g.coeff (m + 1) := by
  rw [derivativeAux, AddMonoidAlgebra.coeff_smul_apply, coeff_derivative, mul_smul]
  congr 1
  rw [Algebra.smul_def, mul_comm]
  simp
/-- 改写后证明derivativeAux等条件同时成立。 -/
theorem derivativeEqN {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] {n : ℕ}
    {g : R[X]}
    (hg : g.Monic) (hd : g.natDegree = n + 1) :
    (derivativeAux n g).Monic ∧ (derivativeAux n g).natDegree = n := by
  have hle : (derivativeAux n g).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [derivativeEqCoeff_4, coeff_eq_zero_of_natDegree_lt
        (by rw [hd]; exact_mod_cast Nat.succ_lt_succ hm),
      smul_zero]
  have hn : (derivativeAux n g).coeff n = 1 := by
    rw [derivativeEqCoeff_4, ← hd, hg.coeff_natDegree, inv_mul_cancel₀ (by positivity), one_smul]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hle hn,
      natDegree_eq_of_le_of_coeff_ne_zero hle (by simp [hn])⟩
/-- 改写后证明aevalDerivative等条件同时成立。 -/
theorem aevalDerivativeEqN {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] (n k : ℕ)
    (g : R[X]) :
    (aevalDerivative n k g).Monic ∧ (aevalDerivative n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [aevalDerivative, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
/-- 改写后证明求值为零。 -/
theorem hasseDerivEqZero {p : L[X]} {α : L} {m : ℕ} (hm : m < rootMultiplicity α p) :
    (hasseDeriv m p).eval α = 0 := by
  have h := isRoot_iterate_derivative_of_lt_rootMultiplicity hm
  rw [IsRoot.def, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast m.factorial_ne_zero)
/-- 改写后证明所需的j存在。 -/
theorem powerSeriesEq_14 {n : ℕ} {g : (PowerSeries L)[X]} {b : Fin n → PowerSeries L}
    (hb : derivativeAux n g = ∏ j, (X - C (b j))) {α : L}
    (hα : (derivative (g.map PowerSeries.constantCoeff)).IsRoot α) :
    ∃ j, PowerSeries.constantCoeff (b j) = α := by
  rw [derivative_map, ← derivativeEq_5, hb, IsRoot.def, eval_map, eval₂_mul,
      eval₂_finsetProd,
    mul_eq_zero, Finset.prod_eq_zero_iff] at hα
  rcases hα with h | ⟨j, -, hj⟩
  · have h' : (n : L) + 1 = 0 := by simpa using h
    exact absurd h' (Nat.cast_add_one_ne_zero n)
  · rw [eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero] at hj
    exact ⟨j, hj.symm⟩
/-- 改写后证明求值为零。 -/
theorem aevalDerivativeEqZero (hC : IsDomainAevalCond) {n : ℕ} (k : ℕ) {g : (PowerSeries L)[X]}
    {b : Fin n → PowerSeries L} (hb : derivativeAux n g = ∏ j, (X - C (b j))) (j : Fin n) :
    (aevalDerivative n k g).eval ((hasseDeriv k g).eval (b j)) = 0 := by
  rw [aevalDerivative, hb, hC (PowerSeries L) n b (hasseDeriv k g), eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
/-- 由整数约束推出PowerSeries.coeff等条件同时成立。 -/
theorem sEqZero_2 (n : ℕ) (g : (PowerSeries L)[X])
    (hs : ∀ s ∈ rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) :
    (∀ i ≤ n, PowerSeries.coeff 0 (g.coeff i) = 0 → g.coeff i = 0) ∧
      (∀ s ∈ rangeCoeff_2 n (derivativeAux n g), PowerSeries.coeff 0 s = 0 → s = 0) ∧
      ∀ k ≤ n, ∀ s ∈ rangeCoeff_2 n (aevalDerivative n k g), PowerSeries.coeff 0 s = 0 → s = 0 := by
  rw [rangeCoeff_2] at hs
  refine ⟨fun i hi => hs _ ?_, fun s h => hs s ?_, fun k hk s h => hs s ?_⟩
  · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ h)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), h⟩)
/-- 分情形证明所需的β存在。 -/
theorem exliftA (hS : PolyPowerSeriesCond) (hC : IsDomainAevalCond) {n : ℕ}
    (ih : ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n →
      (∀ s ∈ rangeCoeff_2 n g, PowerSeries.coeff 0 s = 0 → s = 0) → PowerSeriesCoeffCond_5 n g)
    {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1)
    (hs : ∀ s ∈ rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) {α : L}
    (hα : (g.map PowerSeries.constantCoeff).IsRoot α) :
    ∃ β, PowerSeries.constantCoeff β = α ∧
      (X - C β) ^ rootMultiplicity α (g.map PowerSeries.constantCoeff) ∣ g := by
  obtain ⟨-, hsdCore, hscAux⟩ := sEqZero_2 n g hs
  have hNeA : g.map PowerSeries.constantCoeff ≠ 0 := (hg.map _).ne_zero
  by_cases hderAux : (derivative (g.map PowerSeries.constantCoeff)).IsRoot α
  · obtain ⟨hm, hmdCore⟩ := derivativeEqN hg hd
    obtain ⟨b, hb, -, -⟩ := ih _ hm hmdCore hsdCore
    obtain ⟨j, hj⟩ := powerSeriesEq_14 hb hderAux
    refine ⟨b j, hj, (le_rootMultiplicity_iff hg.ne_zero).mp ?_⟩
    have hμ : rootMultiplicity α (g.map PowerSeries.constantCoeff) ≤ n + 1 := by
      classical
      rw [← count_roots, ← hd, ← hg.natDegree_map PowerSeries.constantCoeff]
      exact (Multiset.count_le_card _ _).trans (card_roots' _)
    obtain ⟨m, hm'⟩ : ∃ m, rootMultiplicity α (g.map PowerSeries.constantCoeff) = m + 1 :=
      ⟨_ - 1, (Nat.succ_pred_eq_of_pos ((rootMultiplicity_pos hNeA).mpr hα)).symm⟩
    rw [hm', Nat.succ_le_iff]
    refine lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors hg.ne_zero
        (fun i hi => ?_)
      (mem_nonZeroDivisors_of_ne_zero ?_)
    · have hc : (hasseDeriv i g).eval (b j) = 0 := by
        obtain ⟨hcmCore, hcd⟩ := aevalDerivativeEqN n i g
        refine rEqZero_2 (ih _ hcmCore hcd (hscAux i (by omega)))
            (aevalDerivativeEqZero hC i hb j) ?_
        rw [← eval₂_hom, ← eval_map, ← hasseDeriv_map, hj]
        exact hasseDerivEqZero (by omega)
      rw [IsRoot.def, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, hc, smul_zero]
    · intro h
      have h' := congrArg PowerSeries.constantCoeff h
      rw [map_natCast, map_zero] at h'
      exact m.factorial_ne_zero (by exact_mod_cast h')
  · obtain ⟨η, hη, hUnivEqInf'Le⟩ := hS L g α hα hderAux
    refine ⟨η, hUnivEqInf'Le, (pow_dvd_pow _ ?_).trans (by rw [pow_one]; exact dvd_iff_isRoot.mpr hη)⟩
    exact not_lt.mp fun h => hderAux ((one_lt_rootMultiplicity_iff_isRoot hNeA).mp h).2
omit [CharZero L] in
/-- 改写后证明差恒等式。 -/
theorem gEqPowerSeries [IsAlgClosed L] [DecidableEq L] {g : (PowerSeries L)[X]} (hg : g.Monic)
    (β : L → PowerSeries L)
    (hβ : ∀ α ∈ (g.map PowerSeries.constantCoeff).roots, PowerSeries.constantCoeff (β α) = α ∧
      (X - C (β α)) ^ (g.map PowerSeries.constantCoeff).roots.count α ∣ g) :
    g = (((g.map PowerSeries.constantCoeff).roots.map β).map fun r => X - C r).prod := by
  refine eq_of_monic_of_dvd_of_natDegree_le
      (monic_multiset_prod_of_monic _ _ fun r _ => monic_X_sub_C r) hg ?_ ?_
  · rw [Multiset.map_map, Finset.prod_multiset_map_count]
    refine Finset.prod_dvd_of_coprime (fun α hα α' hα' hNeA => ?_)
      fun α hα => (hβ α (Multiset.mem_toFinset.mp hα)).2
    simp only [Function.onFun, Function.comp_apply]
    refine IsCoprime.pow (isCoprime_X_sub_C_of_isUnit_sub ?_)
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, (hβ α (Multiset.mem_toFinset.mp hα)).1,
      (hβ α' (Multiset.mem_toFinset.mp hα')).1]
    exact (sub_ne_zero.mpr hNeA).isUnit
  · rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map,
        IsAlgClosed.card_roots_eq_natDegree,
      hg.natDegree_map]
omit [CharZero L] in
/-- 改写后证明所需的a存在。 -/
theorem subE9 (M : Multiset (PowerSeries L)) {m : ℕ} (hm : M.card = m) :
    ∃ a : Fin m → PowerSeries L, (M.map fun r => X - C r).prod = ∏ i, (X - C (a i)) ∧ ∀ i,
        a i ∈ M := by
  obtain ⟨l, rfl⟩ : ∃ l : List (PowerSeries L), (l : Multiset (PowerSeries L)) = M :=
    ⟨M.toList, Multiset.coe_toList M⟩
  have hl : l.length = m := by simpa using hm
  subst hl
  refine ⟨fun i => l[i], ?_, fun i => Multiset.mem_coe.mpr (List.getElem_mem _)⟩
  rw [Multiset.map_coe, Multiset.prod_coe]
  exact (Fin.prod_univ_fun_getElem l fun r => X - C r).symm
/-- 改写后证明该结论。 -/
theorem powerSeriesConstantCoeff [IsAlgClosed L] (hS : PolyPowerSeriesCond) (hC : IsDomainAevalCond) {n : ℕ}
    (ih : ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n →
      (∀ s ∈ rangeCoeff_2 n g, PowerSeries.coeff 0 s = 0 → s = 0) → PowerSeriesCoeffCond_5 n g)
    {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1)
    (hs : ∀ s ∈ rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) : PowerSeriesCoeffCond_5 (n + 1) g := by
  classical
  have hNeA : g.map PowerSeries.constantCoeff ≠ 0 := (hg.map _).ne_zero
  have hlift : ∀ α ∈ (g.map PowerSeries.constantCoeff).roots, ∃ β, PowerSeries.constantCoeff β = α ∧
      (X - C β) ^ (g.map PowerSeries.constantCoeff).roots.count α ∣ g := fun α hα => by
    rw [count_roots]
    exact exliftA hS hC ih hg hd hs ((mem_roots hNeA).mp hα)
  choose! β hβ using hlift
  have hprodA := gEqPowerSeries hg β hβ
  have hcard : ((g.map PowerSeries.constantCoeff).roots.map β).card = n + 1 := by
    rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, hg.natDegree_map, hd]
  obtain ⟨a, ha, hmem⟩ := subE9 _ hcard
  have oneLeExpExp : ∀ i, ∃ α ∈ (g.map PowerSeries.constantCoeff).roots,
      β α = a i ∧ PowerSeries.constantCoeff (a i) = α := fun i => by
    obtain ⟨α, hα, h⟩ := Multiset.mem_map.mp (hmem i)
    exact ⟨α, hα, h, h ▸ (hβ α hα).1⟩
  refine ⟨a, hprodA.trans ha, fun i h0 => ?_, fun i j hij => ?_⟩
  · obtain ⟨α, hα, hβα, hα0⟩ := oneLeExpExp i
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hα0] at h0
    subst h0
    have hc0 : g.coeff 0 = 0 := by
      refine (sEqZero_2 n g hs).1 0 (Nat.zero_le n) ?_
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ← coeff_map, coeff_zero_eq_eval_zero]
      exact (mem_roots hNeA).mp hα
    have hg0 : g.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hc0]
    rw [hprodA, eval_multiset_prod, Multiset.prod_eq_zero_iff] at hg0
    simp only [Multiset.map_map, Function.comp_apply, eval_sub, eval_X, eval_C, zero_sub,
        neg_eq_zero,
      Multiset.mem_map] at hg0
    obtain ⟨α', hα', h'⟩ := hg0
    have h0Aux : α' = 0 := by rw [← (hβ α' hα').1, h', map_zero]
    rw [← hβα, ← h0Aux, h']
  · obtain ⟨α, -, hβα, hα⟩ := oneLeExpExp i
    obtain ⟨α', -, hPowerSeries_12, hα'⟩ := oneLeExpExp j
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hα,
      hα'] at hij
    rw [← hβα, ← hPowerSeries_12, hij]
/-- 用归纳法证明该结论。 -/
theorem powerSeriesMonic [IsAlgClosed L] (hS : PolyPowerSeriesCond) (hC : IsDomainAevalCond) (n : ℕ) :
    ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n →
      (∀ s ∈ rangeCoeff_2 n g, PowerSeries.coeff 0 s = 0 → s = 0) → PowerSeriesCoeffCond_5 n g := by
  induction n with
  | zero =>
    intro g hg hd _
    refine ⟨Fin.elim0, ?_, fun i => i.elim0, fun i => i.elim0⟩
    rw [eq_one_of_monic_natDegree_zero hg hd, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih => exact fun g hg hd hs => powerSeriesConstantCoeff hS hC ih hg hd hs
end ArithOneCond
/-- 由hS推出ArithOneCond。 -/
theorem powerSeries_10 : ArithOneCond := fun hS hC _ _ _ _ n g hg hd hs =>
  ArithOneCond.powerSeriesMonic hS hC n g hg hd hs
end Arithmetic.One
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
open Polynomial Arithmetic.One
section Defs
variable {L : Type} [Field L] [CharZero L]
/-- 要求PowerSeries.coeff等条件同时成立。 -/
def PowerSeriesCoeffCond_2 (w : AbsoluteValue L ℝ) (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ rangeCoeff_2 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (powerSeriesCoeff s) ≤ 1
/-- 要求所需的e存在。 -/
def PowerSeriesCoeffCond_4 (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ)
    (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ rangeCoeff_2 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
      w (powerSeriesCoeff s - ρ * e) < 1
/-- 要求powerSeriesCoeff的上界。 -/
def PowerSeriesMonicCond_4 (w : AbsoluteValue L ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → PowerSeriesCoeffCond_2 w n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → w (powerSeriesCoeff x) ≤ B
/-- 要求所需的e存在。 -/
def PowerSeriesMonicCond_3 (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → PowerSeriesCoeffCond_2 w n g →
      PowerSeriesCoeffCond_4 w q ρ n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) =
        (q : ℝ) ^ (-(e : ℝ)) ∧
      w (powerSeriesCoeff x - ρ * e) < 1
end Defs
/-- 要求Finset.range等条件同时成立。 -/
def PowerSeriesEvalCond : Prop := ∀ (L : Type) [Field L] (g : (PowerSeries L)[X]) (a y : PowerSeries L),
  g.eval (a + y) = 0 → PowerSeries.coeff 0 y ≠ 0 →
  (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) →
  (∑ k ∈ Finset.range (g.natDegree + 1),
      PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k = 0) ∧
    (∑ k ∈ Finset.range (g.natDegree + 1),
        (k : L) * (PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)) *
            powerSeriesCoeff y +
      ∑ k ∈ Finset.range (g.natDegree + 1),
        PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k * powerSeriesCoeff
            ((hasseDeriv k g).eval a) = 0
/-- 要求系数非零。 -/
def PowerSeriesMonicCond : Prop := ∀ (L : Type) [Field L] (P : (PowerSeries L)[X]) (y : PowerSeries L),
    P.Monic →
  (∀ k, PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0) → P.eval y = 0 → y ≠ 0 →
      PowerSeries.coeff 0 y ≠ 0
/-- 要求求值恒等式。 -/
def AbsoluteValueEvalCond : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (g : L[X]) (x a : L),
  g.eval x = 0 → a ≠ x → (∀ b, (derivative g).eval b = 0 → w (x - a) ≤ w (x - b)) →
  (g.comp (C a + C (x - a) * X)).eval 1 = 0 ∧
    (derivative (g.comp (C a + C (x - a) * X))).eval 1 = (x - a) * (derivative g).eval x ∧
    (derivative g).eval x ≠ 0 ∧ (∀ b, (derivative (g.comp (C a + C (x - a) * X))).eval b = 0 → 1 ≤
        w (b - 1)) ∧
    ∀ k, (g.comp (C a + C (x - a) * X)).coeff k = (hasseDeriv k g).eval a * (x - a) ^ k
/-- 要求所需的a存在。 -/
def CharZeroIsAlgClosedCond_50 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), g.Monic → g.natDegree = n + 1 →
  (∀ s ∈ rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) → g.eval x = 0 →
  ∃ a : PowerSeries L, (a = 0 ∨ (derivativeAux n g).eval a = 0) ∧
    (x - a = 0 ∨ PowerSeries.coeff 0 (x - a) ≠ 0) ∧
    w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x) ∧
    (∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x - b)) ∧
    (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) ∧
    (a ≠ 0 → ∀ k ≤ n, (aevalDerivative n k g).eval ((hasseDeriv k g).eval a) = 0)
/-- 要求max的上界。 -/
def CharZeroAbsoluteValueCond_4 : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ)
    (m d : ℕ), m ≤ d →
  max 1 (w (m.factorial : L))⁻¹ ≤ max 1 (w (d.factorial : L))⁻¹
/-- 要求所需的f存在。 -/
def AbsoluteValuePrimeCond_2 : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q N : ℕ) (c : ℕ → L)
    (e : ℕ → ℚ) (y : L),
  q.Prime → N < q → IsNonarchimedean w → y ≠ 0 → c N ≠ 0 → ∑ k ∈ Finset.range (N + 1),
      c k * y ^ k = 0 →
  (∀ k ≤ N, c k ≠ 0 → ¬ q ∣ (e k).den ∧ w (c k) = (q : ℝ) ^ (-(e k : ℝ))) →
  ∃ f : ℚ, ¬ q ∣ f.den ∧ w y = (q : ℝ) ^ (-(f : ℝ))
/-- 要求乘积小于一。 -/
def CharZeroAbsoluteValueCond_2 : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (q N : ℕ)
    (ρ j : L) (z padicAlgCl_2 : ℕ → L)
  (e : ℕ → ℚ) (f : ℚ), q.Prime → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      ¬ q ∣ f.den →
  ∑ i ∈ Finset.range (N + 1), z i = 0 → ∑ i ∈ Finset.range (N + 1), (i : L) * z i ≠ 0 →
  (∀ k ≤ N, w (z k) ≤ w (∑ i ∈ Finset.range (N + 1), (i : L) * z i)) →
  (∀ k ≤ N, z k ≠ 0 → ¬ q ∣ (e k).den ∧ w (z k) = (q : ℝ) ^ (-((e k + k * f : ℚ) : ℝ)) ∧
    w (padicAlgCl_2 k - ρ * (e k : L)) < 1) →
  (∑ i ∈ Finset.range (N + 1), (i : L) * z i) * j + ∑ i ∈ Finset.range (N + 1), z i * padicAlgCl_2 i = 0 →
  w (j - ρ * (f : L)) < 1
/-- 要求max。 -/
def CharZeroIsAlgClosedCond_68 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
    (d n : ℕ),
  n + 1 ≤ d → PowerSeriesMonicCond_4 w n ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n) →
    PowerSeriesMonicCond_4 w (n + 1) ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ (n + 1))
/-- 要求该结论。 -/
def CharZeroIsAlgClosedCond_67 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
    (d n : ℕ),
  n + 1 ≤ d → IsNonarchimedean w → w (d.factorial : L) = 1 → PowerSeriesMonicCond_4 w n 1 →
      PowerSeriesMonicCond_4 w (n + 1) 1
/-- 要求该结论。 -/
def CharZeroIsAlgClosedCond_66 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
    (q n : ℕ) (ρ : L),
  q.Prime → n + 1 < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
    PowerSeriesMonicCond_3 w q ρ n → PowerSeriesMonicCond_3 w q ρ (n + 1)
/-- 要求该结论。 -/
def ArithVariantsCond_5 : Prop := CharZeroIsAlgClosedCond_24 → IsDomainAevalCond → PowerSeriesMonicCond → CharZeroIsAlgClosedCond_50
/-- 要求该结论。 -/
def ArithVariantsCond_12 : Prop := CharZeroIsAlgClosedCond_12 → PowerSeriesMonicCond → PowerSeriesEvalCond → AbsoluteValueEvalCond → CharZeroIsAlgClosedCond_50 →
    CharZeroAbsoluteValueCond_4 → CharZeroIsAlgClosedCond_68
/-- 要求该结论。 -/
def ArithVariantsCond_11 : Prop := CharZeroIsAlgClosedCond_12 → PowerSeriesMonicCond → PowerSeriesEvalCond → AbsoluteValueEvalCond → CharZeroIsAlgClosedCond_50 →
    CharZeroIsAlgClosedCond_67
/-- 要求该结论。 -/
def ArithVariantsCond_4 : Prop :=
  CharZeroIsAlgClosedCond_12 → PowerSeriesMonicCond → PowerSeriesEvalCond → AbsoluteValueEvalCond → CharZeroIsAlgClosedCond_50 → AbsoluteValuePrimeCond_2 → CharZeroAbsoluteValueCond_2 →
      CharZeroIsAlgClosedCond_66
section MaxCandidateOrderCond
variable {L : Type} [Field L] [CharZero L]
/-- 改写后证明该结论。 -/
private theorem polynomialEqOneOfMonicNatDegree_2 (w : AbsoluteValue L ℝ) (B : ℝ) : PowerSeriesMonicCond_4 w 0 B := by
  intro g hg hd _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero
/-- 改写后证明该结论。 -/
private theorem polynomialEqOneOfMonicNatDegree (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) :
    PowerSeriesMonicCond_3 w q ρ 0 := by
  intro g hg hd _ _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero
end MaxCandidateOrderCond
/-- 用归纳法证明ArithOneCond_2。 -/
theorem boundMax (h₁ : PowerSeriesEvalCond) (h₂ : PowerSeriesMonicCond) (h₃ : AbsoluteValueEvalCond)
    (h₄ : ArithVariantsCond_5)
    (h₅ : CharZeroAbsoluteValueCond_4) (h₆ : AbsoluteValuePrimeCond_2) (h₇ : CharZeroAbsoluteValueCond_2) (h₈ : ArithVariantsCond_12) (h₉ : ArithVariantsCond_11)
    (h₁₀ : ArithVariantsCond_4) :
    ArithOneCond_2 := by
  intro hC hS hB
  have cp := h₄ hS hC h₂
  have bs := h₈ hB h₂ h₁ h₃ cp h₅
  have existsSubalgebraIsAlgebraic := h₉ hB h₂ h₁ h₃ cp
  have cs := h₁₀ hB h₂ h₁ h₃ cp h₆ h₇
  refine ⟨?_, ?_⟩
  · intro L _ _ _ w d n g x hn hg hdegAux hx hx0 hsym
    have bound : ∀ m ≤ d, PowerSeriesMonicCond_4 w m
        ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ m) := by
      intro m
      induction m with
      | zero => intro _; exact polynomialEqOneOfMonicNatDegree_2 w _
      | succ m ih => intro hm; exact bs L w d m hm (ih (by omega))
    have idealEq_2 : ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ →
        w ρ ≤ 1 →
        ∀ m ≤ d, PowerSeriesMonicCond_3 w q ρ m := by
      intro q ρ hq hDLtQ hna hwq hρ m
      induction m with
      | zero => intro _; exact polynomialEqOneOfMonicNatDegree w q ρ
      | succ m ih => intro hm; exact cs L w q m ρ hq (by omega) hna hwq hρ (ih (by omega))
    refine ⟨bound n hn g hg hdegAux hsym x hx hx0, ?_⟩
    intro q ρ hq hDLtQ hna hwq hρ hcong
    exact idealEq_2 q ρ hq hDLtQ hna hwq hρ n hn g hg hdegAux hsym hcong x hx hx0
  · intro L _ _ _ w d n g x hn hg hdegAux hx hna hd hsym
    have powDvdIdeal : ∀ m ≤ d, PowerSeriesMonicCond_4 w m 1 := by
      intro m
      induction m with
      | zero => intro _; exact polynomialEqOneOfMonicNatDegree_2 w _
      | succ m ih => intro hm; exact existsSubalgebraIsAlgebraic L w d m hm hna hd (ih (by omega))
    by_cases hx0 : x = 0
    · subst hx0; simp [powerSeriesCoeff]
    · exact powDvdIdeal n hn g hg hdegAux hsym x hx hx0
end Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
open Polynomial NumberField IsDedekindDomain Arithmetic.One Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.CoreNatAbs
/-- 要求范数的上界。 -/
def MatrixDetCond_10 : Prop := ∀ (s : ℕ) (N : Matrix (Fin s) (Fin s) ℂ) (K : ℝ) (m : Fin s → ℝ), 0 ≤ K →
  (∀ a a', ‖N a a'‖ ≤ K * m a') → ‖N.det‖ ≤ s.factorial * K ^ s * ∏ a', m a'
end Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
end
end
end

/- P.M97238 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.One
open Polynomial
namespace MapFlatMapLengthFlatMap
variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
/-- 用外延性验证derivativeAux恒等式。 -/
theorem polynomialCoeffSmulEq (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    derivativeAux n (g.map (φ : R →+* S)) = (derivativeAux n g).map (φ : R →+* S) := by
  ext i
  simp [derivativeAux, Polynomial.coeff_smul, coeff_derivative, coeff_map, map_mul]
/-- 用外延性验证matrixNatDegree恒等式。 -/
theorem matrixOfApplyEq_3 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    matrixNatDegree n (g.map (φ : R →+* S)) = (matrixNatDegree n g).map φ := by
  ext i j
  simp only [matrixNatDegree, Matrix.of_apply, Matrix.map_apply, coeff_map]
  split_ifs <;> simp
set_option maxHeartbeats 500000 in
omit [Algebra ℚ R] [Algebra ℚ S] in
/-- 用外延性验证求值恒等式。 -/
theorem aevalEq_231 (φ : R →+* S) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    aeval (M.map φ) (p.map φ) = (aeval M p).map φ := by
  have hc : (algebraMap S (Matrix (Fin n) (Fin n) S)).comp φ =
      φ.mapMatrix.comp (algebraMap R (Matrix (Fin n) (Fin n) R)) := by
    ext r i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.algebraMap_eq_diagonal,
        Matrix.map_apply,
      Matrix.diagonal_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs <;> simp
  rw [aeval_def, aeval_def, eval₂_map, hc, ← RingHom.mapMatrix_apply]
  exact (hom_eval₂ p _ φ.mapMatrix M).symm
/-- 改写后证明aevalDerivative恒等式。 -/
theorem hasseDerivMapMatrixEq (φ : R →ₐ[ℚ] S) (n k : ℕ) (g : R[X]) :
    aevalDerivative n k (g.map (φ : R →+* S)) = (aevalDerivative n k g).map (φ : R →+* S) := by
  rw [aevalDerivative, aevalDerivative, polynomialCoeffSmulEq, matrixOfApplyEq_3, hasseDeriv_map,
    ← Matrix.charpoly_map]
  congr 1
  exact aevalEq_231 (φ : R →+* S) _ _
/-- 用归纳法证明rangeCoeff_2恒等式。 -/
theorem succMapAppendEq (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    rangeCoeff_2 n (g.map (φ : R →+* S)) = (rangeCoeff_2 n g).map φ := by
  induction n generalizing g with
  | zero => simp [rangeCoeff_2]
  | succ n ih =>
    simp only [rangeCoeff_2, List.map_append, List.map_map, List.map_flatMap, polynomialCoeffSmulEq, ih,
      hasseDerivMapMatrixEq]
    have hc : (g.map (φ : R →+* S)).coeff = φ ∘ g.coeff := funext fun i => coeff_map _ _
    rw [hc]
/-- 用归纳法证明和式恒等式。 -/
theorem addEqFactorial (n : ℕ) (g : R[X]) : (rangeCoeff_2 n g).length + 1 = (n + 1).factorial := by
  induction n generalizing g with
  | zero => simp [rangeCoeff_2]
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m, (n + 1).factorial = m + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)).symm⟩
    have h : ∀ q : R[X], (rangeCoeff_2 n q).length = m := fun q => by have := ih q; omega
    simp only [rangeCoeff_2, List.length_append, List.length_map, List.length_range,
        List.length_flatMap, h,
      List.map_const', List.sum_replicate, smul_eq_mul]
    rw [Nat.factorial_succ (n + 1), hm]
    ring
/-- 化简后证明arithOne_3恒等式。 -/
theorem polynomialMapAddEq (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    arithOne_3 (φ ∘ t) = (arithOne_3 t).map (φ : R →+* S) := by
  simp [arithOne_3, Polynomial.map_add, Polynomial.map_sum]
/-- 改写后证明rangeCoeffSymbols恒等式。 -/
theorem polynomialMapMulEq (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    rangeCoeffSymbols (φ ∘ t) = (rangeCoeffSymbols t).map φ := by
  have h2 : (-1) ^ d * (arithOne_3 (φ ∘ t)).comp (1 - X) =
      ((-1) ^ d * (arithOne_3 t).comp (1 - X)).map (φ : R →+* S) := by
    simp [polynomialMapAddEq, Polynomial.map_mul, Polynomial.map_comp]
  rw [rangeCoeffSymbols, rangeCoeffSymbols, h2, polynomialMapAddEq, succMapAppendEq, succMapAppendEq, List.map_append]
/-- 由整数约束推出rangeCoeffSymbols的上界。 -/
theorem factorialBound_9 {d : ℕ} (t : Fin d → R) : (rangeCoeffSymbols t).length ≤
    2 * (d + 1).factorial := by
  have h1 := addEqFactorial d (arithOne_3 t)
  have h2 := addEqFactorial d ((-1) ^ d * (arithOne_3 t).comp (1 - X))
  rw [rangeCoeffSymbols, List.length_append]
  omega
end MapFlatMapLengthFlatMap
end Arithmetic.One
end
end
section
noncomputable section
namespace Arithmetic.One
open Polynomial
namespace XPowCompNatDegreeHasseDerivLe
variable {σ : Type}
/-- 要求系数的上界。 -/
def CoeffTotalDegreeCond (e : ℕ) (p : (MvPolynomial σ ℚ)[X]) : Prop := ∀ i, (p.coeff i).totalDegree ≤ e
/-- 由trans推出CoeffTotalDegreeCond。 -/
theorem CoeffTotalDegreeCond.mono {e e' : ℕ} {p : (MvPolynomial σ ℚ)[X]} (h : CoeffTotalDegreeCond e p) (he : e ≤ e') :
    CoeffTotalDegreeCond e' p := fun i => (h i).trans he
/-- 改写后证明CoeffTotalDegreeCond。 -/
theorem coeffC {e : ℕ} {a : MvPolynomial σ ℚ} (ha : a.totalDegree ≤ e) : CoeffTotalDegreeCond e (C a) := by
  intro i
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp
/-- 改写后证明CoeffTotalDegreeCond。 -/
theorem mvPolyAux_427 (k : ℕ) : CoeffTotalDegreeCond 0 ((X : (MvPolynomial σ ℚ)[X]) ^ k) := by
  intro i
  rw [coeff_X_pow]
  split_ifs <;> simp
/-- 改写后证明CoeffTotalDegreeCond。 -/
theorem CoeffTotalDegreeCond.add {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeCond e p) (hq : CoeffTotalDegreeCond e q) :
    CoeffTotalDegreeCond e (p + q) := fun i => by
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp i) (hq i))
/-- 改写后证明CoeffTotalDegreeCond。 -/
theorem CoeffTotalDegreeCond.exAlgClos {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeCond e p) : CoeffTotalDegreeCond e (-p) :=
  fun i => by rw [coeff_neg, MvPolynomial.totalDegree_neg]; exact hp i
/-- 改写后证明CoeffTotalDegreeCond。 -/
theorem CoeffTotalDegreeCond.midFldGt {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeCond e p) (hq : CoeffTotalDegreeCond e q) :
    CoeffTotalDegreeCond e (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.exAlgClos
/-- 改写后证明CoeffTotalDegreeCond。 -/
theorem CoeffTotalDegreeCond.mul {e f : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeCond e p)
    (hq : CoeffTotalDegreeCond f q) :
    CoeffTotalDegreeCond (e + f) (p * q) := fun i => by
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp _) (hq _))
/-- 改写后证明CoeffTotalDegreeCond。 -/
theorem sumMembership_29 {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, CoeffTotalDegreeCond e (f i)) : CoeffTotalDegreeCond e (∑ i ∈ s, f i) := fun k => by
  rw [finsetSum_coeff]
  exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => h i hi k)
/-- 用归纳法证明CoeffTotalDegreeCond。 -/
theorem cardMembership_12 {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, CoeffTotalDegreeCond e (f i)) : CoeffTotalDegreeCond (s.card * e) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffC (σ := σ) (a := 1) (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 化简后证明CoeffTotalDegreeCond。 -/
theorem CoeffTotalDegreeCond.pow {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeCond e p) (k : ℕ) :
    CoeffTotalDegreeCond (k * e) (p ^ k) := by
  simpa using cardMembership_12 (Finset.range k) (fun _ => p) (fun _ _ => hp)
/-- 改写后证明乘积的上界。 -/
theorem totalDegreeLeAdd {n : ℕ} {e f : ℕ} (A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (hB : ∀ i j, (B i j).totalDegree ≤ f) (i j : Fin n) :
    ((A * B) i j).totalDegree ≤ e + f := by
  rw [Matrix.mul_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hA i l) (hB l j))
/-- 用归纳法证明幂的上界。 -/
theorem totalDegreeLeMul_2 {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (m : ℕ) (i j : Fin n) : ((A ^ m) i j).totalDegree ≤
        m * e := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact totalDegreeLeAdd _ _ ih hA i j
/-- 改写后证明CoeffTotalDegreeCond。 -/
theorem charpolyAux {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) : CoeffTotalDegreeCond (n * e) A.charpoly := by
  have hNormLeX : ∀ i j, CoeffTotalDegreeCond e (A.charmatrix i j) := fun i j => by
    rw [Matrix.charmatrix_apply]
    refine CoeffTotalDegreeCond.midFldGt ?_ (coeffC (hA i j))
    rw [Matrix.diagonal_apply]
    split_ifs
    · have h1 := (mvPolyAux_427 (σ := σ) 1).mono (Nat.zero_le e)
      rwa [pow_one] at h1
    · exact fun i => by simp
  rw [Matrix.charpoly, Matrix.det_apply]
  refine sumMembership_29 _ _ fun p _ => ?_
  have hp : CoeffTotalDegreeCond (n * e) (∏ i, A.charmatrix (p i) i) := by
    simpa using cardMembership_12 Finset.univ _ fun i _ => hNormLeX (p i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
  · simpa using hp
  · simpa using hp.exAlgClos
/-- 改写后证明A.charpoly.natDegree的上界。 -/
theorem charpolyLeN {n : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ)) :
    A.charpoly.natDegree ≤ n := by
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
/-- 由整数约束推出derivativeAux的上界。 -/
theorem natDegreeBound_10 {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
    (hc : CoeffTotalDegreeCond δ g) : (derivativeAux n g).natDegree ≤ n ∧
        CoeffTotalDegreeCond δ (derivativeAux n g) := by
  refine ⟨(natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans (by omega)), fun i => ?_⟩
  rw [derivativeAux, AddMonoidAlgebra.coeff_smul_apply, coeff_derivative]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((↑i + 1 : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [show (↑i + 1 : MvPolynomial σ ℚ) = MvPolynomial.C ((i : ℚ) + 1) by simp]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.add_zero]
  exact hc _
/-- 改写后证明matrixNatDegree的上界。 -/
theorem totalDegreeBound_11 {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : CoeffTotalDegreeCond δ g)
    (i j : Fin n) :
    (matrixNatDegree n g i j).totalDegree ≤ δ := by
  simp only [matrixNatDegree, Matrix.of_apply]
  split_ifs
  · rw [MvPolynomial.totalDegree_neg]; exact hc _
  · simp
  · simp
/-- 改写后证明CoeffTotalDegreeCond。 -/
theorem hasseDerivAux {δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : CoeffTotalDegreeCond δ g) (k : ℕ) :
    CoeffTotalDegreeCond δ (hasseDeriv k g) := fun i => by
  rw [hasseDeriv_coeff]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((((i + k).choose k : ℕ) : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := ℚ))]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.zero_add]
  exact hc _
/-- 由整数约束推出aevalDerivative的上界。 -/
theorem natDegreeLeAdd_3 {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
    (hc : CoeffTotalDegreeCond δ g) (k : ℕ) :
    (aevalDerivative n k g).natDegree ≤ n ∧ CoeffTotalDegreeCond (n * ((n + 2) * δ)) (aevalDerivative n k g) := by
  refine ⟨charpolyLeN _, charpolyAux _ fun i j => ?_⟩
  set M := matrixNatDegree n (derivativeAux n g)
  have hM : ∀ i j, (M i j).totalDegree ≤ δ :=
    totalDegreeBound_11 (natDegreeBound_10 hg hc).2
  have hh := hasseDerivAux hc k
  have hdegAux : (hasseDeriv k g).natDegree ≤ n + 1 := (natDegree_hasseDeriv_le g k).trans (by omega)
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [Matrix.smul_apply, smul_eq_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hm' : m ≤ n + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hdegAux
  have := totalDegreeLeMul_2 M hM m i j
  calc _ ≤ δ + m * δ := Nat.add_le_add (hh m) this
    _ ≤ δ + (n + 1) * δ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hm') _
    _ = (n + 2) * δ := by ring
/-- 用归纳法证明s.totalDegree的上界。 -/
theorem totalDegreeLeFactorial (n δ : ℕ) (g : (MvPolynomial σ ℚ)[X]) (hg : g.natDegree ≤ n)
    (hc : ∀ i, (g.coeff i).totalDegree ≤ δ) : ∀ s ∈ rangeCoeff_2 n g, s.totalDegree ≤
        n.factorial ^ 2 * δ := by
  induction n generalizing δ g with
  | zero => simp [rangeCoeff_2]
  | succ n ih =>
    intro s hs
    simp only [rangeCoeff_2, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hs
    have hf : n.factorial ^ 2 ≤ (n + 1).factorial ^ 2 :=
      Nat.pow_le_pow_left (Nat.factorial_le (Nat.le_succ n)) 2
    rcases hs with (⟨i, -, rfl⟩ | hs) | ⟨k, -, hs⟩
    · exact (hc i).trans (Nat.le_mul_of_pos_left _ (pow_pos (Nat.factorial_pos _) _))
    · obtain ⟨h1, h2⟩ := natDegreeBound_10 hg hc
      exact (ih δ _ h1 h2 s hs).trans (Nat.mul_le_mul_right _ hf)
    · obtain ⟨h1, h2⟩ := natDegreeLeAdd_3 hg hc k
      refine (ih _ _ h1 h2 s hs).trans ?_
      rw [Nat.factorial_succ]
      have hn : n * (n + 2) ≤ (n + 1) ^ 2 := by nlinarith
      calc n.factorial ^ 2 * (n * ((n + 2) * δ)) = n.factorial ^ 2 * δ * (n * (n + 2)) := by ring
        _ ≤ n.factorial ^ 2 * δ * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hn
        _ = ((n + 1) * n.factorial) ^ 2 * δ := by ring
/-- 化简后证明arithOne_3的上界。 -/
theorem mvPolyNatDegree (d : ℕ) :
    (arithOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).natDegree ≤ d ∧
      CoeffTotalDegreeCond 1 (arithOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)) := by
  refine ⟨natDegree_add_le_of_degree_le (natDegree_X_pow_le d)
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans i.2.le), ?_⟩
  refine ((mvPolyAux_427 d).mono (Nat.zero_le 1)).add (sumMembership_29 _ _ fun i _ => ?_)
  simpa using (coeffC (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul
      (mvPolyAux_427 (σ := Fin d) i)
/-- 逐步推得幂的上界。 -/
theorem mvPolyNatDegree_2 (d : ℕ) :
    ((-1) ^ d * (arithOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
        (1 - X)).natDegree ≤ d ∧
      CoeffTotalDegreeCond 1 ((-1) ^ d * (arithOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
          (1 - X)) := by
  have hX : CoeffTotalDegreeCond 0 (1 - X : (MvPolynomial (Fin d) ℚ)[X]) := by
    have h0 := mvPolyAux_427 (σ := Fin d) 0
    have h1 := mvPolyAux_427 (σ := Fin d) 1
    rw [pow_zero] at h0
    rw [pow_one] at h1
    exact h0.midFldGt h1
  have hs : CoeffTotalDegreeCond 0 ((-1) ^ d : (MvPolynomial (Fin d) ℚ)[X]) := by
    have h0 := mvPolyAux_427 (σ := Fin d) 0
    rw [pow_zero] at h0
    simpa using h0.exAlgClos.pow d
  have hAddNeZero_4 : (1 - X : (MvPolynomial (Fin d) ℚ)[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  refine ⟨(natDegree_mul_le).trans ?_, ?_⟩
  · have ha : ((-1) ^ d : (MvPolynomial (Fin d) ℚ)[X]).natDegree = 0 := by
      rw [← C_1, ← C_neg, ← C_pow, natDegree_C]
    rw [ha, Nat.zero_add]
    refine (natDegree_comp_le).trans ?_
    calc _ ≤ d * 1 := Nat.mul_le_mul (mvPolyNatDegree d).1 hAddNeZero_4
      _ = d := Nat.mul_one d
  · rw [show (1 : ℕ) = 0 + 1 from rfl]
    refine hs.mul ?_
    rw [arithOne_3, add_comp, sum_comp, X_pow_comp]
    refine ((hX.pow d).mono (Nat.zero_le 1)).add (sumMembership_29 _ _ fun i _ => ?_)
    rw [mul_comp, C_comp, X_pow_comp]
    simpa using (coeffC (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul (hX.pow i)
/-- 改写后证明f.totalDegree的上界。 -/
theorem mvPolyLeFactorial (d : ℕ) :
    ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), f.totalDegree ≤
        d.factorial ^ 2 := by
  intro f hf
  rw [rangeCoeffSymbols, List.mem_append] at hf
  rw [← Nat.mul_one (d.factorial ^ 2)]
  rcases hf with hf | hf
  · exact totalDegreeLeFactorial d 1 _ (mvPolyNatDegree d).1 (mvPolyNatDegree d).2 f hf
  · exact totalDegreeLeFactorial d 1 _ (mvPolyNatDegree_2 d).1 (mvPolyNatDegree_2 d).2 f hf
end XPowCompNatDegreeHasseDerivLe
end Arithmetic.One
end
end
end

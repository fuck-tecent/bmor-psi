import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.BinaryForms2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldGeometry2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldVanishing3

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 利用二元齐次型的消失阶，比较分式的高度与赋值满足限制的素理想之和。 对整系数剪切变换取平均，控制互素条件与阿拉凯洛夫次数的变化。 沿超滤子比较点列的高度及相依矩阵的极限。 -/

/- P.M85428 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm

abbrev IhCases (r : ℕ) : Type := ArithAllDegreesFormCarrier r

namespace IhCases
variable {r : ℕ}
abbrev polynomialMvPoly_4 : IhCases r := .inl 0
abbrev valuationEqSubring : IhCases r := .inl 1
abbrev beta : IhCases r := .inl 2
abbrev sEval : IhCases r := .inl 3
abbrev zeta : IhCases r := .inl 4
abbrev inlLead : IhCases r := .inl 5
abbrev sumSm2 : IhCases r := .inl 6
abbrev lead : IhCases r := .inl 7
abbrev inlInr_9 : IhCases r := .inl 8
abbrev inlInr_12 : IhCases r := .inl 9
abbrev zRange (j : Fin (r ^ 2 + 1)) : IhCases r := .inr j
end IhCases

abbrev arithmeticAux_2 (r m : ℕ) : IhCases r → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def aevalAevalEq (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) :
    Pt p (Fin 5) (psIdl K (arithmeticAux_2 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* psIdl K (arithmeticAux_2 r m))) (aevalId p (arithmeticAux_2 r m) K) (ρ j)

def submodAux_76 (k : ℕ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) :
    Submodule K (psIdl K (arithmeticAux_2 r m)) :=
  sm15 p K (m + 1) k (aevalAevalEq p K r m ρ)

def grpOver_2 (y : IhCases r) : psIdl K (arithmeticAux_2 r m) := grpOver p (arithmeticAux_2 r m) K (X y)

def aevalEq_29 : Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m)) :=
  ![aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4, aevalId p (arithmeticAux_2 r m) K IhCases.valuationEqSubring]

def mvPolyWittVector_4 (K' : ℕ) {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    Fin 5 → MvPolynomial (IhCases r) (WittVector p K) :=
  mvPolyAux_33 r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

def wittVector_16 (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (psIdl K (arithmeticAux_2 r m)) :=
  eval₂ (WittVector.map (C : K →+* psIdl K (arithmeticAux_2 r m))) (aevalEq_29 p K r m) G

def wittVector_14 {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (psIdl K (arithmeticAux_2 r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (aevalId p (arithmeticAux_2 r m) K IhCases.valuationEqSubring - WittVector.map C (θ w) * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4)

end

def maxBeta (q r : ℕ) (τ : IhCases r → ℝ) : ℝ :=
  max (τ IhCases.polynomialMvPoly_4) (max (τ IhCases.valuationEqSubring) ((r * τ IhCases.beta + τ IhCases.sEval) / q))

end Arithmetic.AllDegreesForm.FpDual.AlgA

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (submodAux_85)
open Arithmetic.BinaryForms.AlgA (supportFilter residualPow depAux_2)

def PrimeWittVectorCond_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : psIdl K (depA 2 (m + 1))) (I : ProjH (depA 2 (m + 1))) (y : IhCases r)
    (L U : WittVector p (psIdl K (arithmeticAux_2 r m)))
    (N : ℕ), P ∈ submodAux_85 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * idlEqP p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : inrE (arithmeticAux_2 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : inrE (arithmeticAux_2 r m)) ∉ (U.coeff j).vars) →
    ∃ R : psIdl K (arithmeticAux_2 r m),
      ev K (depA 2 (m + 1)) ![L, WittVector.map C θ * L + aevalId p (arithmeticAux_2 r m) K y ^ e * U]
          (D p K I P) =
        grpOver_2 p K r m y ^ N * R

def PrimeCond_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r) (N : ℕ)
      (Q R : psIdl K (arithmeticAux_2 r m))
    (ω : IhCases r → ℝ) (γ : ℝ), Q = grpOver_2 p K r m y ^ N * R → Q ∈ smDep p (arithmeticAux_2 r m) K ω γ →
    R ∈ smDep p (arithmeticAux_2 r m) K ω (γ - N * ω y)

def PrimeInjectiveCond : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → IhCases r) (N : Fin n → ℕ)
    (Q : psIdl K (arithmeticAux_2 r m)), Function.Injective y → (∀ j, ∃ R, Q = grpOver_2 p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, grpOver_2 p K r m (y j) ^ N j) * R

def PrimeMvPolyCond_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ)
      (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : psIdl K (depA 2 (m + 1)))
    (x : Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m)))
    (w : WittVector p (psIdl K (arithmeticAux_2 r m))) (D' Λ Γ : ℝ),
    P ∈ smDep p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ smDep p (arithmeticAux_2 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ smDep p (arithmeticAux_2 r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w]) P -
        supportFilter p K m P x ![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] ∈
      submodAux_76 p K r m k ρ * smDep p (arithmeticAux_2 r m) K 1 ((Λ + Γ) * D')

def PrimeWittVectorCond_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (psIdl K (arithmeticAux_2 r m))),
    WittVector.truncate (m + 1) (wittVector_14 p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          aevalId p (arithmeticAux_2 r m) K IhCases.valuationEqSubring) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p
            ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) +
          wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)

/-- 规定维特向量所需满足的全称条件。 -/
def PrimeWittVectorCond_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) (j₀ : Fin 5)
    (c' : WittVector p K)
    (Y w : WittVector p (psIdl K (arithmeticAux_2 r m))) (P : psIdl K (depA 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (wittVector_14 p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
        WittVector.map C c' * aevalAevalEq p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (depAux_2 p (depA 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤
        Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4).coeff j ∈ smDep p (arithmeticAux_2 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p
        ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) + Y * w).coeff j ∈ smDep p (arithmeticAux_2 r m) K 1
                (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ smDep p (arithmeticAux_2 r m) K 1 (Γ * p ^ j / p ^ m)) →
    (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (aevalEq_29 p K r m) P -
        ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          supportFilter p K m P
            ![WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4,
              WittVector.map C (θ v) * (WittVector.teichmuller p
                  ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) + Y * w]
            ![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] ∈
      submodAux_76 p K r m k ρ * smDep p (arithmeticAux_2 r m) K 1 ((Λ + Γ + (m + 1) * q) * D)

def PrimeWittVectorCond_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : psIdl K (depA 2 (m + 1))) (y : IhCases r) (L U : WittVector p (psIdl K (arithmeticAux_2 r m)))
    (E' : Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m))) (N : ℕ), P ∈ submodAux_85 p K m θ e g → (N : ℝ) ≤
        g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : inrE (arithmeticAux_2 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : inrE (arithmeticAux_2 r m)) ∉ (U.coeff j).vars) →
    ∃ R, supportFilter p K m P ![L, WittVector.map C θ * L + aevalId p (arithmeticAux_2 r m) K y ^ e * U] E' =
        grpOver_2 p K r m y ^ N * R

def PrimeCharPCond_15 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    grpOver p (arithmeticAux_2 r m) K (map (residualPow p K m) (ρ j)) ∈ submodAux_76 p K r m k ρ

end Arithmetic.AllDegreesForm.FpDual.AlgA

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (submodAux_78 submodAux_143 submodMaxBeta submodAux_99 submodAux_77 submodMaxBeta_2 totalDegreeNatDegree cardAux)
open Arithmetic.BinaryForms.AlgA (PrimeCharPCond_14 PrimeDepCond PrimeDepCond_3 PrimeWittVectorCond_2 depAux_2 cardAux_10)
open Arithmetic.BinaryForms (InjectiveMvPolyCond_2)
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)

def mvPolyAux_93 (K : Type) [CommRing K] (r : ℕ) : MvPolynomial (IhCases r) K :=
  ∏ j, X (IhCases.zRange j) ^ (ex r j - 1)

/-- 要求存在满足维特向量条件的 Pt。 -/
def PrimeCharPCond_22 : Prop := PrimeCharPCond_14 → PrimeDepCond → PrimeWittVectorCond_3 → PrimeWittVectorCond_6 → PrimeDepCond_3 →
    PrimeCond_4 →
  InjectiveMvPolyCond_2 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardAux 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : psIdl K (depA 2 (m + 1))) (N₀ : ℕ),
    P ∈ submodAux_78 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (depAux_2 p (depA 2 (m + 1))) N₀ →
    ∃ Pt : psIdl K (arithmeticAux_2 r m),
      grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submodMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P -
          grpOver_2 p K r m IhCases.beta ^ submodAux_99 r s l m * Pt ∈
        submodAux_76 p K r m k (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) *
          smDep p (arithmeticAux_2 r m) K 1 (cardAux_10 q r s l m κ : ℝ) ∧
      Pt ∈ smDep p (arithmeticAux_2 r m) K 1 (cardAux_10 q r s l m κ : ℝ) ∧
      ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
        Pt ∈ smDep p (arithmeticAux_2 r m) K τ
          ((submodMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submodAux_99 r s l m * τ IhCases.beta)

def PrimeCharPCond_37 : Prop := PrimeCharPCond_14 → PrimeDepCond → PrimeWittVectorCond_3 → PrimeWittVectorCond_6 → PrimeInjectiveCond →
    InjectiveMvPolyCond_2 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardAux 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : psIdl K (depA 2 (m + 1))) (N₀ : ℕ),
    P ∈ submodAux_78 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (depAux_2 p (depA 2 (m + 1))) N₀ →
    ev K _ (aevalEq_29 p K r m) P ∈
      (Submodule.span K {grpOver p (arithmeticAux_2 r m) K (mvPolyAux_93 K r) ^ submodAux_77 s l m} ⊔
          submodAux_76 p K r m k (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M)) *
        smDep p (arithmeticAux_2 r m) K 1 (cardAux_10 q r s l m κ : ℝ)

/-- 要求存在满足赋值条件的 n。 -/
def PrimeCharPCond_44 : Prop := PrimeWittVectorCond_2 → PrimeCharPCond_22 → PrimeCharPCond_37 → PrimeCharPCond_15 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardAux 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    grpOver p _ K h ∈ submodAux_143 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∃ (n : ℕ) (Pt A : Fin n → psIdl K (arithmeticAux_2 r m)),
      grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submodMaxBeta q s l m *
            grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) -
          ∑ j, grpOver_2 p K r m IhCases.beta ^ submodAux_99 r s l m * Pt j * A j ∈
        submodAux_76 p K r m k (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) *
          smDep p (arithmeticAux_2 r m) K 1 (2 * cardAux_10 q r s l m κ : ℝ) ∧
      ∀ j, A j ∈ smDep p (arithmeticAux_2 r m) K 1 κ ∧
          Pt j ∈ smDep p (arithmeticAux_2 r m) K 1 (2 * cardAux_10 q r s l m κ : ℝ) ∧
        (∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
          Pt j ∈ smDep p (arithmeticAux_2 r m) K τ
            ((submodMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submodAux_99 r s l m * τ
                IhCases.beta)) ∧
        Pt j ∈ (Submodule.span K {grpOver_2 p K r m IhCases.lead ^ submodAux_77 s l m} ⊔
            submodAux_76 p K r m k (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M)) *
          smDep p (arithmeticAux_2 r m) K 1 (4 * cardAux_10 q r s l m κ : ℝ)

end Arithmetic.AllDegreesForm.FpDual.AlgA

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.FpDual
open Arithmetic.BinaryForms (submodAux_143 submodMaxBeta submodMaxBeta_2 cardAux stageDegreeBound)
open Arithmetic.BinaryForms.AlgA (PrimeWittVectorCond_2)

def submodSubfield_12 (p : ℕ) [Fact p.Prime] (q s l m κ r k : ℕ) {n : ℕ} (g₀ : WittVectorSubfieldCarrier p) (θ : Fin n → WittVectorSubfieldCarrier p)
    (s₀ n₀ M : WittVectorSubfieldCarrier p)
    (τ : IhCases r → ℝ) : ℕ → Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (arithmeticAux_2 r m)) :=
  submodSubfield_6 p (m + 1) k (mvPolyAux_33 r (submodMaxBeta_2 q m) (mvPolyAux_67 g₀ θ) s₀ n₀ M) (inlAux_19 r)
      (submodAux_151 q s l m κ) τ
    (stageDegreeBound 1 q r s l m κ (τ ∘ elimInl r))

def MvPolyIsHomogCond_29 : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (c : K), h ≠ 0 →
      h.IsHomogeneous δ → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (IhCases r) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 2 * G + δ ∧
      C c ^ G * X IhCases.polynomialMvPoly_4 ^ δ = aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h * Q₁ + X
          IhCases.polynomialMvPoly_4 ^ G * Q₂ +
        (X IhCases.inlInr_9 * X IhCases.polynomialMvPoly_4 + X IhCases.inlInr_12 * X IhCases.valuationEqSubring - C c) * Q₃

def PrimeLocalResolutionDataCond : Prop := PrimeWittVectorCond_2 → PrimeCharPCond_22 → PrimeCharPCond_37 → PrimeCharPCond_15 → PrimeCharPCond_44 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardAux 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : WittVectorSubfieldCarrier p) (θ : Fin q → WittVectorSubfieldCarrier p) (s₀ n₀ M : WittVectorSubfieldCarrier p),
      IsUnit g₀ →
    Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (ResGeo.PFC p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    grpOver p _ (ResGeo.PFC p) h ∈ submodAux_143 p (ResGeo.PFC p) m θ (r ^ 2) l
            (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
    grpOver p (arithmeticAux_2 r m) (ResGeo.PFC p) (X IhCases.polynomialMvPoly_4 ^ submodMaxBeta q s l m * aeval
            ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) ∈
      (submodSubfield_12 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 ⊔
        submodAux_76 p (ResGeo.PFC p) r m k
            (mvPolyWittVector_4 p (ResGeo.PFC p) r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M)) *
      smDep p (arithmeticAux_2 r m) (ResGeo.PFC p) 1 ((cardAux 1 q r s l m κ / 2 : ℕ) : ℝ)

def CardPrimeCond_9 : Prop := PrimeCharPCond_15 → MvPolyIsHomogCond_29 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → cardAux 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : WittVectorSubfieldCarrier p) (θ : Fin q → WittVectorSubfieldCarrier p) (s₀ n₀ M : WittVectorSubfieldCarrier p),
      IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (ResGeo.PFC p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
    grpOver p (arithmeticAux_2 r m) (ResGeo.PFC p) (X IhCases.polynomialMvPoly_4 ^ (submodMaxBeta q s l m + δ)) ∈
      (Submodule.span (ResGeo.PFC p) {(grpOver p (arithmeticAux_2 r m) (ResGeo.PFC p)
          (X IhCases.polynomialMvPoly_4) ^ submodAux_151 q s l m κ 1)} ⊔
        submodAux_76 p (ResGeo.PFC p) r m k
            (mvPolyWittVector_4 p (ResGeo.PFC p) r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) ⊔
        Submodule.span (ResGeo.PFC p)
          {grpOver p (arithmeticAux_2 r m) (ResGeo.PFC p)
              (X IhCases.polynomialMvPoly_4 ^ submodMaxBeta q s l m * aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h)}) *
      smDep p (arithmeticAux_2 r m) (ResGeo.PFC p) 1 ((cardAux 1 q r s l m κ / 2 : ℕ) : ℝ)

def PrimeGrpOverCond_2 : Prop :=
  ∀ (q s l m κ r : ℕ), 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
      (δ : ℕ), δ ≤ κ →
    ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
      grpOver p (arithmeticAux_2 r m) K (X IhCases.polynomialMvPoly_4 ^ (submodMaxBeta q s l m + δ)) ∈ smDep p (arithmeticAux_2 r m) K 1
              (cardAux 1 q r s l m κ : ℝ) ∧
      grpOver p (arithmeticAux_2 r m) K (X IhCases.polynomialMvPoly_4 ^ (submodMaxBeta q s l m + δ)) ∈
        smDep p (arithmeticAux_2 r m) K τ (stageDegreeBound 1 q r s l m κ (τ ∘ elimInl r) 1)

end Arithmetic.AllDegreesForm.FpDual.AlgA

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.FpDual
open Arithmetic.BinaryForms (submodMaxBeta submodMaxBeta_2 cardAux submodMaxBeta_3 submodMaxBeta_5 submodMaxBeta_4 stageDegreeBound)
open Arithmetic.BinaryForms.AlgA (PrimeWittVectorCond_2)

/-- 用多项式估计证明条件 PrimeIsUnitCond。 -/
theorem mulPosUnfold (hIso : PrimeWittVectorCond_2) (mulPos_21 : PrimeCharPCond_22) (mulPos_20 : PrimeCharPCond_37) (inverseAux_4 : PrimeCharPCond_15)
    (hOne : PrimeCharPCond_44) (mulPos_22 : PrimeLocalResolutionDataCond) (leOfDvd_2 : MvPolyIsHomogCond_29) (stepsA : CardPrimeCond_9)
    (lKCond : PrimeGrpOverCond_2) : PrimeIsUnitCond := by
  intro q s l m κ r k hC hq hr hl hk p _ hp g₀ θ s₀ n₀ M hg hθ hs hn hM τ hτ
  have hX : 0 < 100 * 1 * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
  have hY : 0 < submodMaxBeta_2 q m + submodMaxBeta_4 s l m + submodMaxBeta q s l m + submodMaxBeta_3 1 q s l m κ (1 + 1) := by
    unfold submodMaxBeta_3 submodMaxBeta_5; positivity
  have hSB : cardAux 1 q r s l m κ =
      100 * 1 * q * r ^ 4 * (submodMaxBeta_2 q m + submodMaxBeta_4 s l m + submodMaxBeta q s l m + submodMaxBeta_3 1 q s l m κ
          (1 + 1)) := rfl
  have hr2Aux : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * 1 * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * 1 * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ submodMaxBeta_3 1 q s l m κ (1 + 1) := by
      unfold submodMaxBeta_3 submodMaxBeta_5
      have : 1 ≤ (8 * 1) ^ (1 + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (submodMaxBeta_2 q m + submodMaxBeta_4 s l m + submodMaxBeta q s l m + submodMaxBeta_3 1 q s
        l m κ (1 + 1)) hX
    omega
  obtain ⟨h, δ, listHeightLog, hhom, hδ, hmem⟩ := hC p (ResGeo.PFC p) θ (r ^ 2) hθ hr2Aux hκ
  refine ⟨submodMaxBeta q s l m + δ, ?_⟩
  have hkkImpl : 2 * (cardAux 1 q r s l m κ / 2) ≤ k := by omega
  have h0 := mulPos_22 hIso mulPos_21 mulPos_20 inverseAux_4 hOne q s l m κ r k hq hr hl hk p hp g₀ θ s₀ n₀ M hg hθ hs
      hn hM h δ hhom hδ
    hmem τ hτ
  have h1 := stepsA inverseAux_4 leOfDvd_2 q s l m κ r k hq hr hk p hp g₀ θ s₀ n₀ M hM h δ listHeightLog hhom hδ
  obtain ⟨h2, h3⟩ := lKCond q s l m κ r hq hr p (ResGeo.PFC p) δ hδ τ hτ
  have key := Arithmetic.A.arithmeticMembership (p := p) (K := ResGeo.PFC p) (n := m + 1) (k := k) (φ := Unit)
    (rr := fun i => eval₂ (WittVector.map C) (aevalId p (fun _ : IhCases r => m + 1) (ResGeo.PFC p))
      (mvPolyAux_33 r (submodMaxBeta_2 q m) (mvPolyAux_67 g₀ θ) s₀ n₀ M i)) (τ := τ)
    (γ := stageDegreeBound 1 q r s l m κ (τ ∘ elimInl r))
    (U := fun j _ => grpOver p _ _ (X (inlAux_19 r j)) ^ submodAux_151 q s l m κ j)
    (F := fun j => if j = 0 then
      grpOver p (arithmeticAux_2 r m) (ResGeo.PFC p)
              (X IhCases.polynomialMvPoly_4 ^ submodMaxBeta q s l m * aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h)
      else grpOver p (arithmeticAux_2 r m) (ResGeo.PFC p) (X IhCases.polynomialMvPoly_4 ^ (submodMaxBeta q s l m + δ)))
    (d := 1) le_rfl hkkImpl ?_ ?_ ?_
  · exact key
  · exact h0
  · intro j hj f
    obtain rfl : j = 0 := by omega
    exact h1
  · intro j hj1 hj2
    obtain rfl : j = 1 := by omega
    exact ⟨Arithmetic.A.submodDepBound_4 (by exact_mod_cast hk) h2, h3⟩

end Arithmetic.AllDegreesForm.FpDual.AlgA

end
end

/- P.M76522 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (mvPolyAux_221)
open Arithmetic.BinaryForms.AlgA (PrimeCharPCond_14 PrimeDepCond PrimeDepCond_3 supportFilter residualPow)

namespace RootSubPowCharPowTheory

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (p K r m) in
def CoeffSubmodDepCond (ω : IhCases r → ℝ) (lam : ℝ) (x : WittVector p (psIdl K (arithmeticAux_2 r m))) : Prop :=
  ∀ j ≤ m, x.coeff j ∈ smDep p (arithmeticAux_2 r m) K ω (lam * p ^ j / p ^ m)

omit [Fact p.Prime] in
theorem depBound {ω : IhCases r → ℝ} {γ γ' : ℝ} {Q : psIdl K (arithmeticAux_2 r m)}
    (h : Q ∈ smDep p (arithmeticAux_2 r m) K ω γ)
    (hγ : γ ≤ γ') : Q ∈ smDep p (arithmeticAux_2 r m) K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hγ

theorem CoeffSubmodDepCond.mono {ω : IhCases r → ℝ} {lam mvPolyAux_1020 : ℝ} {x : WittVector p (psIdl K (arithmeticAux_2 r m))}
    (h : CoeffSubmodDepCond p K r m ω lam x) (hle : lam ≤ mvPolyAux_1020) : CoeffSubmodDepCond p K r m ω mvPolyAux_1020 x := fun j hj =>
  depBound (h j hj) (by gcongr)

variable {ω : IhCases r → ℝ}

theorem CoeffSubmodDepCond.mul (hW : PrimeDepCond) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (psIdl K (arithmeticAux_2 r m))}
    (hlam : 0 ≤ lam) (hmuImpl : 0 ≤ mu) (hx : CoeffSubmodDepCond p K r m ω lam x) (hy : CoeffSubmodDepCond p K r m ω mu y) :
    CoeffSubmodDepCond p K r m ω (lam + mu) (x * y) := fun j hj =>
  ((hW p K (arithmeticAux_2 r m) m ω hω).1 x y lam mu hlam hmuImpl hx hy j hj).1

theorem CoeffSubmodDepCond.add (hW : PrimeDepCond) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (psIdl K (arithmeticAux_2 r m))}
    (hlam : 0 ≤ lam) (hmuImpl : 0 ≤ mu) (hx : CoeffSubmodDepCond p K r m ω lam x) (hy : CoeffSubmodDepCond p K r m ω mu y) :
    CoeffSubmodDepCond p K r m ω (max lam mu) (x + y) := fun j hj =>
  ((hW p K (arithmeticAux_2 r m) m ω hω).1 x y lam mu hlam hmuImpl hx hy j hj).2.1

theorem CoeffSubmodDepCond.midFldGt (hW : PrimeDepCond) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (psIdl K (arithmeticAux_2 r m))}
    (hlam : 0 ≤ lam) (hmuImpl : 0 ≤ mu) (hx : CoeffSubmodDepCond p K r m ω lam x) (hy : CoeffSubmodDepCond p K r m ω mu y) :
    CoeffSubmodDepCond p K r m ω (max lam mu) (x - y) := fun j hj =>
  ((hW p K (arithmeticAux_2 r m) m ω hω).1 x y lam mu hlam hmuImpl hx hy j hj).2.2

theorem CoeffSubmodDepCond.const (hW : PrimeDepCond) (hω : ∀ l, 0 ≤ ω l) (c : WittVector p K) :
    CoeffSubmodDepCond p K r m ω 0 (WittVector.map C c) := fun j _ => by
  simpa using (hW p K (arithmeticAux_2 r m) m ω hω).2.2.1 c j

theorem CoeffSubmodDepCond.aevalId (hW : PrimeDepCond) (hω : ∀ l, 0 ≤ ω l) (l : IhCases r) :
    CoeffSubmodDepCond p K r m ω (ω l) (aevalId p (arithmeticAux_2 r m) K l) :=
  (hW p K (arithmeticAux_2 r m) m ω hω).2.2.2 l rfl

theorem CoeffSubmodDepCond.lamVec (hW : PrimeDepCond) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam)
    {c : psIdl K (arithmeticAux_2 r m)}
    (hc : c ∈ smDep p (arithmeticAux_2 r m) K ω (lam / p ^ m)) :
        CoeffSubmodDepCond p K r m ω lam (WittVector.teichmuller p c) :=
  (hW p K (arithmeticAux_2 r m) m ω hω).2.1 c lam hlam hc

omit [Fact p.Prime] in
theorem CoeffSubmodDepCond.hahnEqPS {lam : ℝ} {x : WittVector p (psIdl K (arithmeticAux_2 r m))}
    (h : CoeffSubmodDepCond p K r m ω lam x) :
    x.coeff 0 ∈ smDep p (arithmeticAux_2 r m) K ω (lam / p ^ m) := by
  simpa using h 0 (Nat.zero_le m)

theorem CoeffSubmodDepCond.pow (hW : PrimeDepCond) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam)
    {x : WittVector p (psIdl K (arithmeticAux_2 r m))} (hx : CoeffSubmodDepCond p K r m ω lam x) (n : ℕ) :
    CoeffSubmodDepCond p K r m ω (n * lam) (x ^ n) := by
  induction n with
  | zero =>
    have h1 := CoeffSubmodDepCond.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul hW hω (by positivity) hlam hx

/-- 用归纳法证明基数的归属条件。 -/
theorem CoeffSubmodDepCond.inlMemInr (hW : PrimeDepCond) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam) {ι : Type}
    (s : Finset ι) (f : ι → WittVector p (psIdl K (arithmeticAux_2 r m)))
    (hf : ∀ i ∈ s, CoeffSubmodDepCond p K r m ω lam (f i)) :
    CoeffSubmodDepCond p K r m ω (s.card * lam) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := CoeffSubmodDepCond.const (r := r) (m := m) hW hω (1 : WittVector p K)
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
abbrev elimInr_25 : inrE (arithmeticAux_2 r m) := ⟨(IhCases.beta, 0), Nat.succ_pos m⟩

variable (p K r m) in
def subringWittVector_3 : Subring (WittVector p (psIdl K (arithmeticAux_2 r m))) :=
  (WittVector.map (supported K {v : inrE (arithmeticAux_2 r m) | v ≠ elimInr_25 r m}).val.toRingHom).range

theorem coeffIff_5 {x : WittVector p (psIdl K (arithmeticAux_2 r m))} :
    x ∈ subringWittVector_3 p K r m ↔ ∀ j, x.coeff j ∈ supported K
        {v : inrE (arithmeticAux_2 r m) | v ≠ elimInr_25 r m} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]

theorem elimInrNotMemCoeff {x : WittVector p (psIdl K (arithmeticAux_2 r m))} (hx : x ∈ subringWittVector_3 p K r m)
    (j : ℕ) :
    elimInr_25 r m ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (coeffIff_5.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl

theorem wittVectorMembership (c : WittVector p K) :
    WittVector.map (C : K →+* psIdl K (arithmeticAux_2 r m)) c ∈ subringWittVector_3 p K r m :=
  coeffIff_5.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _

theorem aevalEqMembership_4 {l : IhCases r} (hl : l ≠ IhCases.beta) :
    aevalId p (arithmeticAux_2 r m) K l ∈ subringWittVector_3 p K r m :=
  coeffIff_5.2 fun j => by
    simp only [aevalId, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he =>
          hl (congrArg (fun v : inrE (arithmeticAux_2 r m) => v.1.1) he)
    · exact zero_mem _

theorem wittVectorMembership_2 {c : psIdl K (arithmeticAux_2 r m)}
    (hc : c ∈ supported K {v : inrE (arithmeticAux_2 r m) | v ≠ elimInr_25 r m}) :
    WittVector.teichmuller p c ∈ subringWittVector_3 p K r m :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩

end Free

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

/-- 构造满足维特向量条件的 w。 -/
theorem exWittTruncate [CharP K p] (hInv : PrimeCharPCond_14) (y : WittVector p (psIdl K (arithmeticAux_2 r m))) :
    ∃ w : WittVector p (psIdl K (arithmeticAux_2 r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ (ω : IhCases r → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) → CoeffSubmodDepCond p K r m ω lam y →
        CoeffSubmodDepCond p K r m ω (m * lam) w) ∧
      (y ∈ subringWittVector_3 p K r m → w ∈ subringWittVector_3 p K r m) := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (arithmeticAux_2 r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1)
        (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro ω lam hlam hω hy j hj
    simp only [hj, ↓reduceIte]
    exact h2 ω lam hlam hω hy j hj
  · intro hy
    refine coeffIff_5.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v hvAux => ?_
      rintro rfl
      exact h3 (elimInr_25 r m) (fun i _ => elimInrNotMemCoeff hy i) j hj hvAux
    · exact zero_mem _

theorem prodEqWittVector {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) :
    wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C g₀ * ∏ u, (aevalId p (arithmeticAux_2 r m) K IhCases.valuationEqSubring -
        WittVector.map C (θ u) * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) := by
  simp [wittVector_16, aevalEq_29, eval₂_prod]

theorem wittVectorEq_20 {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    aevalAevalEq p K r m (mvPolyWittVector_4 p K r K' g₀ θ s₀ n₀ M) 0 =
      WittVector.map C s₀ ^ r * wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        aevalId p (arithmeticAux_2 r m) K IhCases.beta ^ r * aevalId p (arithmeticAux_2 r m) K IhCases.sEval := by
  rw [prodEqWittVector]
  simp [aevalAevalEq, mvPolyWittVector_4, mvPolyAux_33, eval₂_prod]

/-- 改写后证明赋值的等式。 -/
theorem grpOverEqWittVector [CharP K p] {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) :
    grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring]
            (mvPolyAux_221 (residualPow p K m g₀) (fun w => residualPow p K m (θ w)) v)) =
      (wittVector_14 p K r m g₀ θ v).coeff 0 ^ p ^ m := by
  have key : ∀ x : WittVector p (psIdl K (arithmeticAux_2 r m)), x.coeff 0 ^ p ^ m =
      ((iterateFrobenius (psIdl K (arithmeticAux_2 r m)) p m).comp WittVector.constantCoeff) x := fun x => by
    simp [iterateFrobenius_def]
  rw [key, wittVector_14, map_mul, map_prod]
  simp [mvPolyAux_221, residualPow, iterateFrobenius_def, grpOver, map_prod]
  left
  refine Finset.prod_congr rfl fun x _ => ?_
  have hsub : ∀ a b : WittVector p (psIdl K (arithmeticAux_2 r m)), (a - b).coeff 0 = a.coeff 0 - b.coeff 0 :=
    fun a b => map_sub WittVector.constantCoeff a b
  rw [hsub, WittVector.mul_coeff_zero, sub_pow_char_pow, mul_pow]
  simp [WittVector.map_coeff]

end Algebra

section Bounds
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : IhCases r → ℝ}

theorem maxBetaNonneg (hτ : ∀ l, 0 ≤ τ l) : 0 ≤ maxBeta q r τ :=
  (hτ _).trans (le_max_left _ _)

theorem maxBetaBound : τ IhCases.polynomialMvPoly_4 ≤ maxBeta q r τ := le_max_left _ _

theorem maxBetaBound_2 : τ IhCases.valuationEqSubring ≤ maxBeta q r τ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem betaLeMaxBeta (hq : 1 ≤ q) :
    r * τ IhCases.beta + τ IhCases.sEval ≤ q * maxBeta q r τ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h : (r * τ IhCases.beta + τ IhCases.sEval) / q ≤ maxBeta q r τ :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [div_le_iff₀ hq'] at h
  linarith

theorem maxBetaAevalEq (hW : PrimeDepCond) (hτ : ∀ l, 0 ≤ τ l) (θ : WittVector p K) :
    CoeffSubmodDepCond p K r m τ (maxBeta q r τ) (aevalId p (arithmeticAux_2 r m) K IhCases.valuationEqSubring -
      WittVector.map C θ * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) := by
  have h := (CoeffSubmodDepCond.aevalId (p := p) (K := K) (m := m) hW hτ IhCases.valuationEqSubring).midFldGt hW hτ (hτ _)
    (by simpa using hτ IhCases.polynomialMvPoly_4) ((CoeffSubmodDepCond.const hW hτ θ).mul hW hτ le_rfl (hτ _)
        (CoeffSubmodDepCond.aevalId hW hτ IhCases.polynomialMvPoly_4))
  refine h.mono (max_le maxBetaBound_2 ?_)
  simpa using maxBetaBound

theorem maxBetaWittVector (hW : PrimeDepCond) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    CoeffSubmodDepCond p K r m τ (((q : ℝ) - 1) * maxBeta q r τ) (wittVector_14 p K r m g₀ θ v) := by
  have hχ := maxBetaNonneg (q := q) hτ
  have h := (CoeffSubmodDepCond.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (CoeffSubmodDepCond.inlMemInr hW hτ hχ (Finset.univ.erase v) _ fun u _ => maxBetaAevalEq hW hτ (θ u))
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hq, Nat.cast_one, zero_add] at h
  exact h

theorem maxBetaWittVector_4 (hW : PrimeDepCond) (hτ : ∀ l, 0 ≤ τ l) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) :
    CoeffSubmodDepCond p K r m τ (q * maxBeta q r τ)
        (wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
  have hχ := maxBetaNonneg (q := q) hτ
  have h := (CoeffSubmodDepCond.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (CoeffSubmodDepCond.inlMemInr hW hτ hχ Finset.univ _ fun u _ => maxBetaAevalEq hW hτ (θ u))
  rw [Finset.card_univ, Fintype.card_fin, zero_add] at h
  rw [prodEqWittVector]
  exact h

theorem maxBetaWittVector_3 (hW : PrimeDepCond) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (c : WittVector p K) :
    CoeffSubmodDepCond p K r m τ (q * maxBeta q r τ)
      (WittVector.map C c * aevalId p (arithmeticAux_2 r m) K IhCases.beta ^ r * aevalId p
          (arithmeticAux_2 r m) K IhCases.sEval) := by
  have hb : 0 ≤ (r : ℝ) * τ IhCases.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  have h := ((CoeffSubmodDepCond.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl hb
    ((CoeffSubmodDepCond.aevalId hW hτ IhCases.beta).pow hW hτ (hτ _) r)).mul hW hτ (by linarith) (hτ _)
      (CoeffSubmodDepCond.aevalId hW hτ IhCases.sEval)
  exact h.mono (by linarith [betaLeMaxBeta (τ := τ) hq])

/-- 用线性估计证明关于维特向量的断言。 -/
theorem maxBetaWittVector_2 (hW : PrimeDepCond) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (K' : ℕ)
    (c : WittVector p K)
    (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    CoeffSubmodDepCond p K r m τ (q * maxBeta q r τ)
      (WittVector.map C c * aevalAevalEq p K r m (mvPolyWittVector_4 p K r K' g₀ θ s₀ n₀ M) 0) := by
  have hχ : 0 ≤ (q : ℝ) * maxBeta q r τ :=
      mul_nonneg (Nat.cast_nonneg _) (maxBetaNonneg hτ)
  have hb : 0 ≤ (r : ℝ) * τ IhCases.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  rw [wittVectorEq_20, ← map_pow]
  have h1 := (CoeffSubmodDepCond.const (r := r) (m := m) hW hτ (s₀ ^ r)).mul hW hτ le_rfl hχ
    (maxBetaWittVector_4 hW hτ g₀ θ)
  have h2 := ((CoeffSubmodDepCond.aevalId (p := p) (K := K) (m := m) hW hτ IhCases.beta).pow hW hτ
      (hτ _) r).mul hW hτ
    hb (hτ _) (CoeffSubmodDepCond.aevalId hW hτ IhCases.sEval)
  have h3 := h1.midFldGt hW hτ (by linarith) (by linarith [hτ IhCases.sEval]) h2
  have h4 := (CoeffSubmodDepCond.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl
      (le_max_of_le_left (by linarith)) h3
  refine h4.mono ?_
  rw [zero_add, zero_add]
  exact max_le le_rfl (betaLeMaxBeta hq)

end Bounds

section Root
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : IhCases r → ℝ}

/-- 用多项式估计证明维特向量的归属条件。 -/
theorem coeffMemSubmodDep_2 (hW : PrimeDepCond) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (psIdl K (arithmeticAux_2 r m))} (θ : WittVector p K)
    (hy : CoeffSubmodDepCond p K r m τ (((q : ℝ) - 1) * maxBeta q r τ) y)
    (hw : CoeffSubmodDepCond p K r m τ (m * (((q : ℝ) - 1) * maxBeta q r τ)) w)
    (hY : CoeffSubmodDepCond p K r m τ (q * maxBeta q r τ) Y)
    (hZImpl : CoeffSubmodDepCond p K r m τ (q * maxBeta q r τ) Z) :
    y.coeff 0 ^ (m + 1) ∈ smDep p (arithmeticAux_2 r m) K τ
        ((m + 1) * (((q : ℝ) - 1) * maxBeta q r τ) / p ^ m) ∧
    CoeffSubmodDepCond p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) ∧
    CoeffSubmodDepCond p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ)
      (WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalId p
          (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) +
        Y * w) ∧
    CoeffSubmodDepCond p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ) (Z * w) := by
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
  have hc : y.coeff 0 ^ (m + 1) ∈ smDep p (arithmeticAux_2 r m) K τ
      ((m + 1) * (((q : ℝ) - 1) * maxBeta q r τ) / p ^ m) := by
    have := powDep hy.hahnEqPS (m + 1)
    rw [mul_div_assoc]
    push_cast at this
    exact this
  have hL := (CoeffSubmodDepCond.lamVec hW hτ h1 hc).mul hW hτ h1 (hτ _) (CoeffSubmodDepCond.aevalId hW hτ IhCases.polynomialMvPoly_4)
  have hL' : CoeffSubmodDepCond p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) :=
    hL.mono (by nlinarith [maxBetaBound (q := q) (τ := τ)])
  have hMulEqAevalEq := hY.mul hW hτ h3 h2 hw
  have hPointEq := hZImpl.mul hW hτ h3 h2 hw
  have hIsIntegralEq_4 := (CoeffSubmodDepCond.const (r := r) (m := m) hW hτ θ).mul hW hτ le_rfl hΛ hL'
  refine ⟨hc, hL', ?_, hPointEq.mono (le_of_eq (by ring))⟩
  refine (hIsIntegralEq_4.add hW hτ (by linarith) (by linarith) hMulEqAevalEq).mono ?_
  rw [zero_add]
  exact max_le le_rfl (le_of_eq (by ring))

/-- 清除分母后证明维特向量的归属条件。 -/
theorem coeffMemSubmodDep (hW : PrimeDepCond) (betaAux_4 : PrimeDepCond_3) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (psIdl K (arithmeticAux_2 r m))} (θ : WittVector p K)
    (hy : CoeffSubmodDepCond p K r m τ (((q : ℝ) - 1) * maxBeta q r τ) y)
    (hw : CoeffSubmodDepCond p K r m τ (m * (((q : ℝ) - 1) * maxBeta q r τ)) w)
    (hY : CoeffSubmodDepCond p K r m τ (q * maxBeta q r τ) Y)
    (hZImpl : CoeffSubmodDepCond p K r m τ (q * maxBeta q r τ) Z)
    (P : psIdl K (depA 2 (m + 1))) (N₀ D : ℕ) (hP : P ∈ smDep p _ K 1 ((N₀ : ℝ) / p ^ m))
    (hN : N₀ ≤ p ^ m * D) :
    (y.coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
        supportFilter p K m P
          ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4,
            WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalId p
                (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) +
              Y * w]
          ![0, Z * w] ∈
      smDep p (arithmeticAux_2 r m) K τ ((((q : ℝ) - 1) * ((m + 1) * D) + D) * maxBeta q r τ) := by
  obtain ⟨hc, hL, hx1, hPointEq⟩ := coeffMemSubmodDep_2 hW hτ hq θ hy hw hY hZImpl
  have hχ : 0 ≤ maxBeta q r τ := maxBetaNonneg hτ
  have hq1Aux : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hΛ : 0 ≤ ((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ := mul_nonneg (by nlinarith) hχ
  have hlowAux := betaAux_4 p K (arithmeticAux_2 r m) m τ P
    ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4,
      WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalId p
          (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) +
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

end RootSubPowCharPowTheory
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
end

/- P.M93338 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm

namespace PrimeCond_4

abbrev bottomA (r m : ℕ) (y : IhCases r) : inrE (arithmeticAux_2 r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem grpOverEqElimInr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r) :
    grpOver_2 p K r m y = X (bottomA r m y) ^ p ^ m := by
  simp [grpOver_2, grpOver, aevalId, arithmeticAux_2, bottomA]

theorem grpOverEqMonom (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r)
    (N : ℕ) :
    grpOver_2 p K r m y ^ N = monomial (Finsupp.single (bottomA r m y) (p ^ m * N)) 1 := by
  rw [grpOverEqElimInr, ← pow_mul, X_pow_eq_monomial]

theorem finsuppEqMul_2 (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : IhCases r) (N : ℕ)
    (ω : IhCases r → ℝ) :
    idlEqP p ω (Finsupp.single (bottomA r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul]
  simp only [natBd, arithmeticAux_2]
  push_cast
  field_simp
  ring

end PrimeCond_4

open PrimeCond_4 in
/-- 用线性估计证明条件 PrimeCond_4。 -/
theorem primeCond_2 : PrimeCond_4 := by
  intro p _ K _ r m y N Q R ω γ hQ hmem
  rw [smDep, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (bottomA r m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, grpOverEqMonom, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have hdegAux : idlEqP p ω (Finsupp.single (bottomA r m y) (p ^ m * N) + a) ≤ γ :=
      hmem (Finset.mem_coe.mpr hs)
  rw [mLeAdd, finsuppEqMul_2] at hdegAux
  show idlEqP p ω a ≤ γ - N * ω y
  linarith

end Arithmetic.AllDegreesForm.FpDual.AlgA

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms.AlgA (residualPow)

namespace PrimeCharPCond_15

/-- 化简后得到维特向量的等式。 -/
theorem grpOverEqEval (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (IhCases r) (WittVector p K)) :
    grpOver p (arithmeticAux_2 r m) K (map (residualPow p K m) f) =
      (eval₂ (WittVector.map (C : K →+* psIdl K (arithmeticAux_2 r m))) (aevalId p (arithmeticAux_2 r m) K) f).coeff
          0 ^ p ^ m := by
  have : CharP (psIdl K (arithmeticAux_2 r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (psIdl K (arithmeticAux_2 r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (grpOver p (arithmeticAux_2 r m) K).toRingHom.comp (map (residualPow p K m)) =
      (iterateFrobenius (psIdl K (arithmeticAux_2 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (WittVector.map (C : K →+* psIdl K (arithmeticAux_2 r m))) (aevalId p (arithmeticAux_2 r m) K))) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun y => ?_)
    · simp [residualPow, iterateFrobenius_def, WittVector.constantCoeff_apply, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq]
    · simp [grpOver, iterateFrobenius_def, WittVector.constantCoeff_apply, arithmeticAux_2]
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coe_eval₂Hom,
    iterateFrobenius_def, WittVector.constantCoeff_apply] at this
  exact this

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
/-- 改写后证明条件 PrimeCharPCond_15。 -/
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
open Arithmetic.BinaryForms (submodAux_78 submodMaxBeta submodAux_99 submodAux_77 submodMaxBeta_2 totalDegreeNatDegree cardAux submodMaxBeta_4 submodMaxBeta_3
  submodAux_85 InjectiveMvPolyCond_2)
open Arithmetic.BinaryForms.AlgA (PrimeCharPCond_14 PrimeDepCond PrimeDepCond_3 depAux_2 cardAux_10 supportFilter residualPow)

namespace PrimeCharPCond_22
open RootSubPowCharPowTheory

section Misc
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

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

theorem powOneMemSingletonMem (ω : IhCases r → ℝ) (y : IhCases r) :
    grpOver_2 p K r m y ∈ smDep p (arithmeticAux_2 r m) K ω (ω y) := by
  have h := PrimeCond_4.grpOverEqMonom p K r m y 1
  rw [pow_one] at h
  rw [h]
  refine depIffSupp.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), PrimeCond_4.finsuppEqMul_2]
  simp

/-- 用多项式估计证明赋值的归属条件。 -/
theorem grpOverMemMul {q : ℕ} {τ : IhCases r → ℝ} {h : MvPolynomial (Fin 2) K} {n : ℕ}
    (hh : h.IsHomogeneous n) :
    grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) ∈
      smDep p (arithmeticAux_2 r m) K τ (n * maxBeta q r τ) := by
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

omit [Fact p.Prime] in
theorem mulMemAdd_5 {I : Submodule K (psIdl K (arithmeticAux_2 r m))} {a b : ℝ} {x H : psIdl K (arithmeticAux_2 r m)}
    (hx : x ∈ I * smDep p (arithmeticAux_2 r m) K 1 a) (hH : H ∈ smDep p (arithmeticAux_2 r m) K 1 b) :
    H * x ∈ I * smDep p (arithmeticAux_2 r m) K 1 (a + b) := by
  refine Submodule.mul_induction_on hx (fun i hi n hn => ?_) (fun x y hx hy => ?_)
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [add_comm]; exact mulDep hH hn)
  · rw [mul_add]
    exact add_mem hx hy

end Misc

section NumHt

theorem mulBoundAux_58 {q s l m : ℕ} (hl : 5 * s + 2 ≤ l) : q * submodMaxBeta_4 s l m ≤ submodMaxBeta q s l m := by
  unfold submodMaxBeta_4 totalDegreeNatDegree submodMaxBeta submodMaxBeta_2 submodAux_77
  have h : 2 * (l + s) ≤ 4 * (l - (2 * s + 1)) := by omega
  calc q * ((m + 1) * (2 * sm26 m * (l + s))) = q * (m + 1) * sm26 m * (2 * (l + s)) := by ring
    _ ≤ q * (m + 1) * sm26 m * (4 * (l - (2 * s + 1))) := Nat.mul_le_mul_left _ h
    _ = 4 * q * (m + 1) * (sm26 m * (l - (2 * s + 1))) := by ring

theorem powBoundAux_412 {r s l m : ℕ} (hr : 2 ≤ r) (hl : 5 * s + 2 ≤ l) :
    (submodAux_99 r s l m : ℝ) ≤
      ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * l - s * r) - (r + m + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  have h1 : (s + 1) * (r + 2) ≤ (r + 2 - 1) * l := by
    rw [show r + 2 - 1 = r + 1 by omega]
    nlinarith
  unfold submodAux_99 sm26
  rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_mul, show r + 2 - 1 = r + 1 by omega]
  push_cast
  have key : (r : ℝ) + 2 + m + 1 ≤ 8 * ((m : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      sq_nonneg (m : ℝ), mul_nonneg (sq_nonneg (m : ℝ)) (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  linarith [key]

theorem addBound_226 {q r : ℕ} (hq : 1 ≤ q) : maxBeta q r 1 ≤ r + 1 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  unfold maxBeta
  simp only [Pi.one_apply, mul_one]
  refine max_le (by linarith) (max_le (by linarith) ?_)
  exact div_le_self (by linarith) hq'

/-- 以 cardAux_10 q r s l m κ 为上界。 -/
theorem addBound_237 {q r s l m κ : ℕ} (hr : 2 ≤ r) :
    3 * q * (r + 1) * (submodMaxBeta_4 s l m + submodMaxBeta q s l m) ≤ cardAux_10 q r s l m κ := by
  unfold cardAux_10
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 48 * (r + 1) ≤ 100 * r ^ 4 := by nlinarith [pow_le_pow_left₀ (Nat.zero_le 2) hr 3]
  unfold cardAux
  have hle : submodMaxBeta_4 s l m + submodMaxBeta q s l m ≤
      submodMaxBeta_2 q m + submodMaxBeta_4 s l m + submodMaxBeta q s l m + submodMaxBeta_3 1 q s l m κ (1 + 1) := by omega
  calc 3 * q * (r + 1) * (submodMaxBeta_4 s l m + submodMaxBeta q s l m) * 16
      = q * (48 * (r + 1)) * (submodMaxBeta_4 s l m + submodMaxBeta q s l m) := by ring
    _ ≤ q * (100 * r ^ 4) * (submodMaxBeta_2 q m + submodMaxBeta_4 s l m + submodMaxBeta q s l m + submodMaxBeta_3 1 q s l m κ
        (1 + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) hle
    _ = 100 * 1 * q * r ^ 4 * (submodMaxBeta_2 q m + submodMaxBeta_4 s l m + submodMaxBeta q s l m + submodMaxBeta_3 1 q s l m κ
        (1 + 1)) := by
      ring

end NumHt

section GenLogCond

/-- 逐步推得总次数的比较关系。 -/
theorem disjointUnionBound {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    (((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r 1 + m * (((q : ℝ) - 1) * maxBeta q r 1) +
        (m + 1) * q) *
          (totalDegreeNatDegree s l m : ℝ) +
        ((submodMaxBeta q s l m - (q - 1) * submodMaxBeta_4 s l m : ℕ) : ℝ) * maxBeta q r 1 ≤
            cardAux_10 q r s l m κ ∧
      (submodMaxBeta q s l m + totalDegreeNatDegree s l m : ℝ) * maxBeta q r 1 ≤ cardAux_10 q r s l m κ := by
  have hχ : maxBeta q r 1 ≤ r + 1 := addBound_226 hq
  have hValueEqZero_20 : 0 ≤ maxBeta q r 1 := maxBetaNonneg fun _ => zero_le_one
  have hcap : ((3 * q * (r + 1) * (submodMaxBeta_4 s l m + submodMaxBeta q s l m) : ℕ) : ℝ) ≤
      cardAux_10 q r s l m κ := by
    exact_mod_cast addBound_237 hr
  have hK : ((submodMaxBeta q s l m - (q - 1) * submodMaxBeta_4 s l m : ℕ) : ℝ) ≤ submodMaxBeta q s l m := by
    exact_mod_cast Nat.sub_le _ _
  have hC : (submodMaxBeta_4 s l m : ℝ) = (m + 1) * totalDegreeNatDegree s l m := by
    unfold submodMaxBeta_4
    push_cast
    ring
  push_cast at hcap
  rw [hC] at hcap
  have hq1Aux : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hD0 : (0 : ℝ) ≤ totalDegreeNatDegree s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ submodMaxBeta q s l m := Nat.cast_nonneg _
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
  have e4 : ((submodMaxBeta q s l m - (q - 1) * submodMaxBeta_4 s l m : ℕ) : ℝ) * maxBeta q r 1 ≤
      submodMaxBeta q s l m * (r + 1) :=
    mul_le_mul hK hχ hValueEqZero_20 hK0
  constructor
  · calc _ ≤ (3 * ((m + 1) * q * (r + 1))) * (totalDegreeNatDegree s l m : ℝ) + submodMaxBeta q s l m * (r + 1) :=
          (add_le_add) (mul_le_mul_of_nonneg_right (by linarith) hD0) e4
      _ ≤ 3 * q * (r + 1) * ((m + 1) * totalDegreeNatDegree s l m + submodMaxBeta q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1))
              (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ cardAux_10 q r s l m κ := hcap
  · calc (submodMaxBeta q s l m + totalDegreeNatDegree s l m : ℝ) * maxBeta q r 1 ≤
          (submodMaxBeta q s l m + totalDegreeNatDegree s l m) * (r + 1) :=
          mul_le_mul_of_nonneg_left hχ (by positivity)
      _ ≤ 3 * q * (r + 1) * ((m + 1) * totalDegreeNatDegree s l m + submodMaxBeta q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1))
              (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0,
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1))
                (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0)
              (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ cardAux_10 q r s l m κ := hcap

theorem kBound {q r s l m κ k : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r)
    (hk : cardAux 1 q r s l m κ ≤ k) :
    totalDegreeNatDegree s l m ≤ k := by
  have h1 := addBound_237 (q := q) (s := s) (l := l) (m := m) (κ := κ) hr
  have h2 : cardAux_10 q r s l m κ ≤ cardAux 1 q r s l m κ := Nat.div_le_self _ _
  have h3 : totalDegreeNatDegree s l m ≤ submodMaxBeta_4 s l m := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  have h4 : submodMaxBeta_4 s l m + submodMaxBeta q s l m ≤ 3 * q * (r + 1) * (submodMaxBeta_4 s l m + submodMaxBeta q s l m) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

end GenLogCond

end PrimeCharPCond_22

open PrimeCharPCond_22 RootSubPowCharPowTheory in
/-- 分情况证明条件 PrimeCharPCond_22。 -/
theorem hRootZeroMem : PrimeCharPCond_22 := by
  intro hInv hW hRoot finrankLog_3 betaAux_4 hRootAux_24 overAux_24 q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀
      hn₀ hM P N₀
    hP hhom
  classical
  -- 按条件 hP0 是否成立分支。
  by_cases hP0 : P = 0
  · refine ⟨0, ?_, zero_mem _, fun τ _ => zero_mem _⟩
    simp [hP0]
  have hPdeg : P ∈ smDep p _ K 1 ((totalDegreeNatDegree s l m : ℕ) : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + s))) = ((totalDegreeNatDegree s l m : ℕ) : ℝ) := by
      unfold totalDegreeNatDegree sm26
      push_cast
      ring
    rwa [he] at h
  have hframe : ∀ v, P ∈ submodAux_85 p K m (θ v) r
      (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * l - s * r)) := by
    intro v
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v r (by omega) (by nlinarith)
  obtain ⟨hMvPolyEqZero_2, hdAux⟩ := powBoundAux_138 hhom
  have hN : N₀ ≤ p ^ m * totalDegreeNatDegree s l m := hdAux _ hP0 hPdeg
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * s₀ ^ r = 1 :=
    ⟨(↑hs₀.unit⁻¹ : WittVector p K) ^ r, by rw [← mul_pow, IsUnit.val_inv_mul, one_pow]⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (psIdl K (arithmeticAux_2 r m)),
      Y = WittVector.map C c' * aevalId p (arithmeticAux_2 r m) K IhCases.beta ^ r * aevalId p
          (arithmeticAux_2 r m) K IhCases.sEval := ⟨_, rfl⟩
  have hCardEqBy_4 : ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) → CoeffSubmodDepCond p K r m τ (q * maxBeta q r τ) Y :=
      fun τ hτ => by
    rw [hY]
    exact maxBetaWittVector_3 hW hτ hq c'
  have hsplit : wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * aevalAevalEq p K r m
          (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) 0 + Y := by
    have h1 : WittVector.map (C : K →+* psIdl K (arithmeticAux_2 r m)) c' * WittVector.map C s₀ ^ r = 1 := by
      rw [← map_pow, ← map_mul, hc', map_one]
    rw [wittVectorEq_20, hY]
    linear_combination (-wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  choose w hw1 hw2Aux hPowEq_11 using fun v => exWittTruncate (r := r) (m := m) hInv
      (wittVector_14 p K r m g₀ θ v)
  have hWittVectorEq_5 : ∀ v, wittVector_14 p K r m g₀ θ v ∈ subringWittVector_3 p K r m := fun v =>
    Subring.mul_mem _ (wittVectorMembership g₀) (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (aevalEqMembership_4 (by simp)) (Subring.mul_mem _ (wittVectorMembership _) (aevalEqMembership_4 (by simp))))
  have hdivAux : ∀ v, ∃ R, supportFilter p K m P
      ![WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) * aevalId p
          (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4,
        WittVector.map C (θ v) * (WittVector.teichmuller p
            ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) + Y * w v]
      ![0, WittVector.map C c' * aevalAevalEq p K r m
          (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) 0 * w v] =
        grpOver_2 p K r m IhCases.beta ^ submodAux_99 r s l m * R := by
    intro v
    have hMulEqAevalEq : Y * w v = aevalId p (arithmeticAux_2 r m) K IhCases.beta ^ r *
        (WittVector.map C c' * aevalId p (arithmeticAux_2 r m) K IhCases.sEval * w v) := by
      rw [hY]
      ring
    rw [hMulEqAevalEq]
    have hc : (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : inrE (arithmeticAux_2 r m) | x ≠ elimInr_25 r m} :=
      Subalgebra.pow_mem _ (coeffIff_5.1 (hWittVectorEq_5 v) 0) _
    have hL := Subring.mul_mem _ (wittVectorMembership_2 hc)
        (aevalEqMembership_4 (p := p) (K := K) (r := r) (m := m)
      (l := IhCases.polynomialMvPoly_4) (by simp))
    have hU := Subring.mul_mem _ (Subring.mul_mem _ (wittVectorMembership c')
        (aevalEqMembership_4 (p := p) (K := K)
      (r := r) (m := m) (l := IhCases.sEval) (by simp))) (hPowEq_11 v (hWittVectorEq_5 v))
    exact finrankLog_3 p K r m (θ v) r _ P IhCases.beta _ _ _ (submodAux_99 r s l m) (hframe v) (powBoundAux_412 hr hl)
      fun j _ => ⟨elimInrNotMemCoeff hL j, elimInrNotMemCoeff hU j⟩
  choose R hR using hdivAux
  have hq1Aux : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hDegLeMul : ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) → ∀ v,
      ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R v ∈
        smDep p (arithmeticAux_2 r m) K τ ((((q : ℝ) - 1) *
                ((m + 1) * (totalDegreeNatDegree s l m : ℝ)) + totalDegreeNatDegree s l m) *
          maxBeta q r τ - submodAux_99 r s l m * τ IhCases.beta) := by
    intro τ hτ v
    have hy := maxBetaWittVector (m := m) hW hτ hq g₀ θ v
    have hdegAux := coeffMemSubmodDep hW betaAux_4 hτ hq (θ v) hy
      (hw2Aux v τ _ (mul_nonneg hq1Aux (maxBetaNonneg hτ)) hτ hy)
      (hCardEqBy_4 τ hτ) (maxBetaWittVector_2 hW hτ hq (submodMaxBeta_2 q m) c' g₀ θ s₀ n₀ M)
      P N₀ (totalDegreeNatDegree s l m) hMvPolyEqZero_2 hN
    refine hRootAux_24 p K r m IhCases.beta (submodAux_99 r s l m) _ _ τ _ ?_ hdegAux
    rw [hR v]
    ring
  have hg' : residualPow p K m g₀ ≠ 0 := (hg₀.map (residualPow p K m)).ne_zero
  have hIcoMem : Function.Injective fun v => residualPow p K m (θ v) :=
      fun a b h => hθ (iterateFrobenius_inj K p m h)
  obtain ⟨hh, permAux_12, hsum⟩ := overAux_24 K q (submodMaxBeta_4 s l m) (submodMaxBeta q s l m) (residualPow p K m g₀)
    (fun v => residualPow p K m (θ v)) hq hg' hIcoMem (mulBoundAux_58 hl) (X 0 ^ submodMaxBeta q s l m)
        (isHomogeneous_X_pow _ _)
  have hEq34 : grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submodMaxBeta q s l m = ∑ v, grpOver p (arithmeticAux_2 r m) K
      (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
        (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) := by
    have h := congrArg (fun f => grpOver p (arithmeticAux_2 r m) K
        (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] f)) hsum
    simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, grpOverEqWittVector] at h
    rw [grpOver_2, h]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← pow_mul, submodMaxBeta_4]
  obtain ⟨coeff52, hCardEq_17⟩ := disjointUnionBound (s := s) (l := l) (m := m) (κ := κ) hq hr
  have hKC : (q - 1) * submodMaxBeta_4 s l m ≤ submodMaxBeta q s l m :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (mulBoundAux_58 hl)
  have hMulEq_94 : ((submodMaxBeta q s l m - (q - 1) * submodMaxBeta_4 s l m : ℕ) : ℝ) =
      submodMaxBeta q s l m - ((q : ℝ) - 1) * ((m + 1) * totalDegreeNatDegree s l m) := by
    rw [Nat.cast_sub hKC, Nat.cast_mul, Nat.cast_sub hq]
    unfold submodMaxBeta_4
    push_cast
    ring
  have hBeta : ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
      ∑ v, grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
          (((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l
              m - N₀) * R v) ∈
        smDep p (arithmeticAux_2 r m) K τ ((submodMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ -
          submodAux_99 r s l m * τ IhCases.beta) := by
    intro τ hτ
    refine Submodule.sum_mem _ fun v _ =>
        depBound (mulDep (grpOverMemMul (q := q) (permAux_12 v)) (hDegLeMul τ hτ v)) ?_
    rw [hMulEq_94]
    nlinarith
  refine ⟨_, ?_, depBound (hBeta 1 fun _ => zero_le_one) ?_, hBeta⟩
  · rw [hEq34, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun v _ => ?_
    have hτ1 : ∀ l : IhCases r, (0 : ℝ) ≤ (1 : IhCases r → ℝ) l := fun _ => zero_le_one
    have hy := maxBetaWittVector (m := m) hW hτ1 hq g₀ θ v
    have hw := hw2Aux v 1 _ (mul_nonneg hq1Aux (maxBetaNonneg hτ1)) hτ1 hy
    obtain ⟨-, hL, hx1, -⟩ := coeffMemSubmodDep_2 hW hτ1 hq (θ v) hy hw (hCardEqBy_4 1 hτ1)
      (maxBetaWittVector_2 hW hτ1 hq (submodMaxBeta_2 q m) c' g₀ θ s₀ n₀ M)
    have h1 := hRoot p K r m k q g₀ θ v (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) 0 c' Y
        (w v) P N₀
      (totalDegreeNatDegree s l m) _ _ (hw1 v) hsplit hhom hN (by exact_mod_cast kBound hq hr hk)
      (mul_nonneg (by nlinarith) (maxBetaNonneg hτ1)) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg hq1Aux (maxBetaNonneg hτ1))) hL hx1 hw
    have h2 := mulMemAdd_5 h1 (grpOverMemMul (q := q) (τ := 1) (permAux_12 v))
    have h3 : grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
        (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) *
          ev K (depA 2 (m + 1)) (aevalEq_29 p K r m) P -
        grpOver_2 p K r m IhCases.beta ^ submodAux_99 r s l m *
          (grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
            (((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l
                m - N₀) * R v)) =
        grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) *
            ev K (depA 2 (m + 1)) (aevalEq_29 p K r m) P -
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) *
            supportFilter p K m P
              ![WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4,
                WittVector.map C (θ v) *
                    (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) + Y * w v]
              ![0, WittVector.map C c' * aevalAevalEq p K r m
                  (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) 0 *
                w v]) := by
      rw [hR v]
      ring
    rw [h3]
    refine IsConcreteLE.le_iff.1 (mul_le_mul' le_rfl ?_) h2
    exact fun x hx => depBound hx coeff52
  · simp only [Pi.one_apply, mul_one]
    have : (0 : ℝ) ≤ submodAux_99 r s l m := Nat.cast_nonneg _
    linarith

end Arithmetic.AllDegreesForm.FpDual.AlgA

end
end

/- P.M78305 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (submodAux_78 submodMaxBeta submodAux_99 submodAux_77 submodMaxBeta_2 totalDegreeNatDegree cardAux submodMaxBeta_4 submodMaxBeta_3
  submodAux_85 InjectiveMvPolyCond_2)
open Arithmetic.BinaryForms.AlgA (PrimeCharPCond_14 PrimeDepCond PrimeDepCond_3 PrimeDepCond_9 depAux_2 cardAux_10
  supportFilter residualPow
  depSubmod depAsSum)
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex mulMemBall)

namespace PrimeCharPCond_37
open RootSubPowCharPowTheory PrimeCharPCond_22

section Free
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (p K r m) in
def subringWittVector (u : inrE (arithmeticAux_2 r m)) : Subring (WittVector p (psIdl K (arithmeticAux_2 r m))) :=
  (WittVector.map (supported K {v : inrE (arithmeticAux_2 r m) | v ≠ u}).val.toRingHom).range

theorem coeffIff_15 {u : inrE (arithmeticAux_2 r m)} {x : WittVector p (psIdl K (arithmeticAux_2 r m))} :
    x ∈ subringWittVector p K r m u ↔ ∀ j, x.coeff j ∈ supported K {v : inrE (arithmeticAux_2 r m) | v ≠ u} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]

theorem uNotMemCoeff {u : inrE (arithmeticAux_2 r m)} {x : WittVector p (psIdl K (arithmeticAux_2 r m))}
    (hx : x ∈ subringWittVector p K r m u) (j : ℕ) : u ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (coeffIff_15.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl

theorem wittVectorMembership_3 (u : inrE (arithmeticAux_2 r m)) (c : WittVector p K) :
    WittVector.map (C : K →+* psIdl K (arithmeticAux_2 r m)) c ∈ subringWittVector p K r m u :=
  coeffIff_15.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _

theorem aevalEqMembership_11 {u : inrE (arithmeticAux_2 r m)} {l : IhCases r} (hl : l ≠ u.1.1) :
    aevalId p (arithmeticAux_2 r m) K l ∈ subringWittVector p K r m u :=
  coeffIff_15.2 fun j => by
    simp only [aevalId, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he => hl (by rw [← he])
    · exact zero_mem _

theorem wittVectorMembership_4 {u : inrE (arithmeticAux_2 r m)} {c : psIdl K (arithmeticAux_2 r m)}
    (hc : c ∈ supported K {v : inrE (arithmeticAux_2 r m) | v ≠ u}) :
        WittVector.teichmuller p c ∈ subringWittVector p K r m u :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩

/-- 构造满足维特向量条件的 w。 -/
theorem wMembership_11 [CharP K p] (hInv : PrimeCharPCond_14) (y : WittVector p (psIdl K (arithmeticAux_2 r m))) :
    ∃ w : WittVector p (psIdl K (arithmeticAux_2 r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ lam : ℝ, 0 ≤ lam → CoeffSubmodDepCond p K r m 1 lam y → CoeffSubmodDepCond p K r m 1 (m * lam) w) ∧
      ∀ u, y ∈ subringWittVector p K r m u → w ∈ subringWittVector p K r m u := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (arithmeticAux_2 r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1)
        (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro lam hlam hy j hj
    simp only [hj, ↓reduceIte]
    exact h2 1 lam hlam (fun _ => zero_le_one) hy j hj
  · intro u hy
    refine coeffIff_15.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v hvAux => ?_
      intro he
      exact h3 u (fun i _ => uNotMemCoeff hy i) j hj (he ▸ hvAux)
    · exact zero_mem _

end Free

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

omit [Fact p.Prime] in
theorem depMemSubmodDep_3 (c : K) : (C c : psIdl K (arithmeticAux_2 r m)) ∈ smDep p (arithmeticAux_2 r m) K 1 0 := by
  classical
  refine depIffSupp.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : inrE (arithmeticAux_2 r m) =>
        (1 : IhCases r → ℝ) v.1.1 * natBd p v)).le
  · exact absurd rfl ha

theorem wittVectorEq_67 {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    aevalAevalEq p K r m (mvPolyWittVector_4 p K r K' g₀ θ s₀ n₀ M) 1 =
      WittVector.map C n₀ * wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        (∏ j, aevalId p (arithmeticAux_2 r m) K (IhCases.zRange j) ^ ex r j) * aevalId p
            (arithmeticAux_2 r m) K IhCases.sumSm2 := by
  rw [prodEqWittVector]
  simp [aevalAevalEq, mvPolyWittVector_4, mvPolyAux_33, eval₂_prod]

omit [Fact p.Prime] in
theorem grpOverEq_21 (G : ℕ) :
    grpOver p (arithmeticAux_2 r m) K (mvPolyAux_93 K r) ^ G = ∏ j,
            grpOver_2 p K r m (IhCases.zRange j) ^ ((ex r j - 1) * G) := by
  rw [mvPolyAux_93, map_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, ← pow_mul]
  rfl

theorem grpOverEq_19 [CharP K p] {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    grpOver p (arithmeticAux_2 r m) K (map (residualPow p K m) (mvPolyWittVector_4 p K r K' g₀ θ s₀ n₀ M 4)) =
      grpOver_2 p K r m IhCases.inlInr_9 * grpOver_2 p K r m IhCases.polynomialMvPoly_4 +
        grpOver_2 p K r m IhCases.inlInr_12 * grpOver_2 p K r m IhCases.valuationEqSubring - C (residualPow p K m M) := by
  simp [mvPolyWittVector_4, mvPolyAux_33, grpOver_2, MvPolynomial.algebraMap_eq]

theorem grpOverMemSubmodDep_13 {h : MvPolynomial (Fin 2) K} {n : ℕ} (hh : h.IsHomogeneous n) :
    grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) ∈ smDep p
            (arithmeticAux_2 r m) K 1 n := by
  rw [h.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := hh (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    AlgHom.commutes, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  refine depBound (mulDep (powDep (powOneMemSingletonMem 1 IhCases.polynomialMvPoly_4) (d 0))
    (powDep (powOneMemSingletonMem 1 IhCases.valuationEqSubring) (d 1))) ?_
  rw [← hw]
  simp

theorem rMemSubmodDep_2 {n : ℕ} (y : Fin n → IhCases r) (N : Fin n → ℕ) (S : Finset (Fin n))
    {γ : ℝ} :
    ∀ {Q R : psIdl K (arithmeticAux_2 r m)}, Q ∈ smDep p (arithmeticAux_2 r m) K 1 γ →
      Q = (∏ j ∈ S, grpOver_2 p K r m (y j) ^ N j) * R → R ∈ smDep p (arithmeticAux_2 r m) K 1 γ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro Q R hQ h
    rw [Finset.prod_empty, one_mul] at h
    rwa [← h]
  | insert a S ha ih =>
    intro Q R hQ h
    rw [Finset.prod_insert ha, mul_assoc] at h
    have h' := primeCond_2 p K r m (y a) (N a) Q _ 1 γ h hQ
    refine ih (depBound h' ?_) rfl
    simp only [Pi.one_apply, mul_one]
    linarith [(Nat.cast_nonneg (N a) : (0 : ℝ) ≤ N a)]

end Algebra

theorem submodLePow_10 {s l m e : ℕ} (he : 2 ≤ e) (hl : 5 * s + 2 ≤ l) :
    (((e - 1) * submodAux_77 s l m : ℕ) : ℝ) ≤
      ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e) - (e + m + 1) := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
  unfold submodAux_77 sm26
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 * s + 1 ≤ l), show e + 2 - 1 =
      e + 1 by omega]
  push_cast
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_nonneg (mul_nonneg hs he0) (sq_nonneg ((m : ℝ) + 1)),
      mul_nonneg he0 (sq_nonneg (m : ℝ)),
    mul_nonneg he0 hm, sq_nonneg (m : ℝ)]

/-- 以 cardAux_10 q r s l m κ 为上界。 -/
theorem powBd218 {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * submodMaxBeta q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * submodMaxBeta_4 s l m ≤
        cardAux_10 q r s l m κ := by
  unfold cardAux_10
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  unfold cardAux
  have exp148 : 16 ≤ r ^ 4 := by
    have := Nat.pow_le_pow_left hr 4
    simpa using this
  have hr2Aux : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hq4 : q * 16 ≤ q * r ^ 4 := Nat.mul_le_mul_left q exp148
  have hr4 : r ^ 4 ≤ q * r ^ 4 := Nat.le_mul_of_pos_left _ hq
  have hA : 32 ≤ 100 * q * r ^ 4 := by nlinarith
  have hB : 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) ≤ 100 * q * r ^ 4 := by nlinarith
  have hle : submodMaxBeta_4 s l m + submodMaxBeta q s l m ≤
      submodMaxBeta_2 q m + submodMaxBeta_4 s l m + submodMaxBeta q s l m + submodMaxBeta_3 1 q s l m κ (1 + 1) := by omega
  calc (2 * submodMaxBeta q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * submodMaxBeta_4 s l m) * 16
      = 32 * submodMaxBeta q s l m + 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * submodMaxBeta_4 s l m := by ring
    _ ≤ 100 * q * r ^ 4 * submodMaxBeta q s l m + 100 * q * r ^ 4 * submodMaxBeta_4 s l m :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hB)
    _ = 100 * q * r ^ 4 * (submodMaxBeta_4 s l m + submodMaxBeta q s l m) := by ring
    _ ≤ 100 * q * r ^ 4 * (submodMaxBeta_2 q m + submodMaxBeta_4 s l m + submodMaxBeta q s l m + submodMaxBeta_3 1 q s l m κ
        (1 + 1)) :=
        Nat.mul_le_mul_left _ hle
    _ = 100 * 1 * q * r ^ 4 * (submodMaxBeta_2 q m + submodMaxBeta_4 s l m + submodMaxBeta q s l m + submodMaxBeta_3 1 q s l m κ
        (1 + 1)) := by
        ring

def hcoeffHnorm (q r m : ℕ) : ℝ := (m + 1) * q + q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1 + m * q

end PrimeCharPCond_37

open PrimeCharPCond_37 PrimeCharPCond_22 RootSubPowCharPowTheory in
/-- 分情况证明条件 PrimeCharPCond_37。 -/
theorem hRootZeroLeOne : PrimeCharPCond_37 := by
  intro hInv hW hRoot finrankLog_3 clsAux_10 overAux_24 q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀
      hn₀ hM P N₀
    hP hhom
  classical
  -- 按条件 hP0 是否成立分支。
  by_cases hP0 : P = 0
  · simp [hP0]
  have hω : ∀ l : IhCases r, (0 : ℝ) ≤ (1 : IhCases r → ℝ) l := fun _ => zero_le_one
  have hU : ∀ l : IhCases r, CoeffSubmodDepCond p K r m 1 1 (aevalId p (arithmeticAux_2 r m) K l) :=
      fun l => CoeffSubmodDepCond.aevalId hW hω l
  have hPdeg : P ∈ smDep p _ K 1 ((totalDegreeNatDegree s l m : ℕ) : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + s))) = ((totalDegreeNatDegree s l m : ℕ) : ℝ) := by
      unfold totalDegreeNatDegree sm26
      push_cast
      ring
    rwa [he] at h
  have hframe : ∀ v (e : ℕ), 1 ≤ e → e ≤ r ^ 2 →
      P ∈ submodAux_85 p K m (θ v) e (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e)) := by
    intro v e h1 h2
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v e h1 h2
  have hN : N₀ ≤ p ^ m * totalDegreeNatDegree s l m := (powBoundAux_138 hhom).2 _ hP0 hPdeg
  have hKBoundEq := kBound hq hr hk
  have hValueEqZero_19 : (totalDegreeNatDegree s l m : ℝ) ≤ k := by exact_mod_cast hKBoundEq
  have hD1 : 1 ≤ totalDegreeNatDegree s l m := by
    unfold totalDegreeNatDegree sm26
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by positivity)) (by omega)
  have hk1Aux : 1 ≤ k := hD1.trans hKBoundEq
  have hq0Aux : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hD0 : (0 : ℝ) ≤ totalDegreeNatDegree s l m := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ ((r : ℝ) ^ 2 + 1) * r ^ 2 := by positivity
  have hValueNonneg_23 : 0 ≤ hcoeffHnorm q r m := by unfold hcoeffHnorm; positivity
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * n₀ = 1 := ⟨↑hn₀.unit⁻¹, IsUnit.val_inv_mul hn₀⟩
  obtain ⟨PpImpl, hPp⟩ : ∃ PpImpl : WittVector p (psIdl K (arithmeticAux_2 r m)),
      PpImpl = ∏ j, aevalId p (arithmeticAux_2 r m) K (IhCases.zRange j) ^ ex r j := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (psIdl K (arithmeticAux_2 r m)),
      Y = WittVector.map C c' * PpImpl * aevalId p (arithmeticAux_2 r m) K IhCases.sumSm2 := ⟨_, rfl⟩
  have hsplit : wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * aevalAevalEq p K r m
          (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) 1 + Y := by
    have h1 : WittVector.map (C : K →+* psIdl K (arithmeticAux_2 r m)) c' * WittVector.map C n₀ = 1 := by
      rw [← map_mul, hc', map_one]
    rw [wittVectorEq_67, hY, hPp]
    linear_combination (-wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  have hlinAux : ∀ t : WittVector p K, CoeffSubmodDepCond p K r m 1 1
      (aevalId p (arithmeticAux_2 r m) K IhCases.valuationEqSubring - WittVector.map C t * aevalId p
          (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) := fun t => by
    have h := (hU IhCases.valuationEqSubring).midFldGt hW hω zero_le_one (by norm_num)
      ((CoeffSubmodDepCond.const hW hω t).mul hW hω le_rfl zero_le_one (hU IhCases.polynomialMvPoly_4))
    exact h.mono (by norm_num)
  have hy : ∀ v, CoeffSubmodDepCond p K r m 1 q (wittVector_14 p K r m g₀ θ v) := fun v => by
    have h := (CoeffSubmodDepCond.const (r := r) (m := m) hW hω g₀).mul hW hω le_rfl
      (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (CoeffSubmodDepCond.inlMemInr hW hω zero_le_one (Finset.univ.erase v)
          (fun w => aevalId p (arithmeticAux_2 r m) K IhCases.valuationEqSubring -
        WittVector.map C (θ w) * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) fun w _ => hlinAux (θ w))
    unfold wittVector_14
    refine h.mono ?_
    rw [zero_add, mul_one, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        Fintype.card_fin]
    exact_mod_cast Nat.sub_le q 1
  have hfW : CoeffSubmodDepCond p K r m 1 q (wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
    rw [prodEqWittVector]
    refine ((CoeffSubmodDepCond.const hW hω g₀).mul hW hω le_rfl (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (CoeffSubmodDepCond.inlMemInr hW hω zero_le_one Finset.univ (fun u => aevalId p (arithmeticAux_2 r m) K IhCases.valuationEqSubring -
        WittVector.map C (θ u) * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) fun u _ =>
            hlinAux (θ u))).mono (le_of_eq ?_)
    simp
  have hPowEqBy_118 : CoeffSubmodDepCond p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2) PpImpl := by
    rw [hPp]
    have h := CoeffSubmodDepCond.inlMemInr (p := p) (K := K) (r := r) (m := m) hW hω
        (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 2)
      Finset.univ (fun j => aevalId p (arithmeticAux_2 r m) K (IhCases.zRange j) ^ ex r j) fun j _ =>
        ((hU _).pow hW hω zero_le_one (ex r j)).mono (by
          rw [mul_one]
          exact_mod_cast (mulMemBall (by omega) j).2)
    refine h.mono (le_of_eq ?_)
    simp
  have hLocGt : CoeffSubmodDepCond p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) Y := by
    rw [hY]
    refine (((CoeffSubmodDepCond.const hW hω c').mul hW hω le_rfl hS0 hPowEqBy_118).mul hW hω
        (by positivity) zero_le_one
      (hU IhCases.sumSm2)).mono (le_of_eq ?_)
    ring
  have hrel : CoeffSubmodDepCond p K r m 1 (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1)
      (aevalAevalEq p K r m (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) 1) := by
    rw [wittVectorEq_67, ← hPp]
    refine (((CoeffSubmodDepCond.const hW hω n₀).mul hW hω le_rfl hq0Aux hfW).midFldGt hW hω (by positivity)
        (by positivity)
      (hPowEqBy_118.mul hW hω hS0 zero_le_one (hU IhCases.sumSm2))).mono ?_
    exact max_le (by linarith) (by linarith)
  choose w hw1 hw2Aux hPowEq_11 using fun v => wMembership_11 (r := r) (m := m) hInv
      (wittVector_14 p K r m g₀ θ v)
  have hWittVectorEq_5 : ∀ v j, wittVector_14 p K r m g₀ θ v ∈ subringWittVector p K r m
      (PrimeCond_4.bottomA r m (IhCases.zRange j)) :=
    fun v j => Subring.mul_mem _ (wittVectorMembership_3 _ g₀)
        (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (aevalEqMembership_11 (by intro h; cases h))
          (Subring.mul_mem _ (wittVectorMembership_3 _ _) (aevalEqMembership_11 (by intro h; cases h))))
  have oneLeExpExp : ∀ v, ∃ R, R ∈ smDep p (arithmeticAux_2 r m) K 1
      ((((m : ℝ) + 1) * q + hcoeffHnorm q r m) * totalDegreeNatDegree s l m) ∧
      (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) * ev K _
          (aevalEq_29 p K r m) P -
          grpOver p (arithmeticAux_2 r m) K (mvPolyAux_93 K r) ^ submodAux_77 s l m * R ∈
        submodAux_76 p K r m k (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) *
          smDep p (arithmeticAux_2 r m) K 1 ((hcoeffHnorm q r m + m * q + (m + 1) * q) * totalDegreeNatDegree s l m) := by
    intro v
    have hLamNonneg_2 : (0 : ℝ) ≤ ((m : ℝ) + 1) * q := by positivity
    have hc : (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        smDep p (arithmeticAux_2 r m) K 1 (((m : ℝ) + 1) * q / p ^ m) := by
      have := powDep (hy v).hahnEqPS (m + 1)
      rw [mul_div_assoc]
      push_cast at this
      exact this
    have hL := ((CoeffSubmodDepCond.lamVec hW hω hLamNonneg_2 hc).mul hW hω hLamNonneg_2 zero_le_one (hU IhCases.polynomialMvPoly_4)).mono
      (show ((m : ℝ) + 1) * q + 1 ≤ hcoeffHnorm q r m by unfold hcoeffHnorm; nlinarith)
    have hwc : CoeffSubmodDepCond p K r m 1 (m * q) (w v) := hw2Aux v q hq0Aux (hy v)
    have hMulEqAevalEq := hLocGt.mul hW hω (by positivity) (by positivity) hwc
    have hX2 := (((CoeffSubmodDepCond.const hW hω (θ v)).mul hW hω le_rfl hValueNonneg_23 hL).add hW hω (by linarith)
        (by positivity)
      hMulEqAevalEq).mono (max_le (by linarith) (by unfold hcoeffHnorm; nlinarith))
    have hE2Aux := (((CoeffSubmodDepCond.const hW hω c').mul hW hω le_rfl (by positivity) hrel).mul hW hω
        (by positivity)
      (by positivity) hwc).mono (show 0 + (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) + m * q ≤
          hcoeffHnorm q r m by
        unfold hcoeffHnorm; nlinarith)
    have h1 := hRoot p K r m k q g₀ θ v (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) 1 c' Y
        (w v) P N₀
      (totalDegreeNatDegree s l m) (hcoeffHnorm q r m) (m * q) (hw1 v) hsplit hhom hN hValueEqZero_19 hValueNonneg_23
          (by positivity) hL hX2 hwc
    have hcF : ∀ j, (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : inrE (arithmeticAux_2 r m) | x ≠ PrimeCond_4.bottomA r m (IhCases.zRange j)} := fun j =>
      Subalgebra.pow_mem _ (coeffIff_15.1 (hWittVectorEq_5 v j) 0) _
    have hLF : ∀ j, WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4 ∈ subringWittVector p K r m
                (PrimeCond_4.bottomA r m (IhCases.zRange j)) := fun j =>
      Subring.mul_mem _ (wittVectorMembership_4 (hcF j)) (aevalEqMembership_11 (by intro h; cases h))
    generalize WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
      aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4 = L at h1 hL hX2 hLF
    generalize WittVector.map C c' * aevalAevalEq p K r m
        (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) 1 *
      w v = E at h1 hE2Aux
    have hlowAux := depSubmod p K (arithmeticAux_2 r m) m 1 P
        ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E]
      (hcoeffHnorm q r m) (totalDegreeNatDegree s l m) hValueNonneg_23 hω (fun i j hj => by
        fin_cases i
        · exact ⟨hL j hj, by simp⟩
        · exact ⟨hX2 j hj, hE2Aux j hj⟩) hPdeg
    have hdivAux : ∀ j, ∃ R, supportFilter p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] =
        grpOver_2 p K r m (IhCases.zRange j) ^ ((ex r j - 1) * submodAux_77 s l m) * R := by
      intro j
      by_cases he : ex r j ≤ 1
      · exact ⟨_, by rw [Nat.sub_eq_zero_of_le he, zero_mul, pow_zero, one_mul]⟩
      replace he : 2 ≤ ex r j := by omega
      have hMulEqAevalEq_2 : Y * w v = aevalId p (arithmeticAux_2 r m) K (IhCases.zRange j) ^ ex r j *
          (WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j,
              aevalId p (arithmeticAux_2 r m) K (IhCases.zRange j') ^ ex r j') *
            aevalId p (arithmeticAux_2 r m) K IhCases.sumSm2 * w v) := by
        rw [hY, hPp, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        ring
      rw [hMulEqAevalEq_2]
      have independentAux_3 : WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j,
          aevalId p (arithmeticAux_2 r m) K (IhCases.zRange j') ^ ex r j') *
          aevalId p (arithmeticAux_2 r m) K IhCases.sumSm2 * w v ∈ subringWittVector p K r m
                  (PrimeCond_4.bottomA r m (IhCases.zRange j)) :=
        Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (wittVectorMembership_3 _ c')
        (Subring.prod_mem _ fun j' hj' => Subring.pow_mem _ (aevalEqMembership_11 (by
          intro h
          exact Finset.ne_of_mem_erase hj' (Sum.inr_injective h))) _))
        (aevalEqMembership_11 (by intro h; cases h))) (hPowEq_11 v _ (hWittVectorEq_5 v j))
      exact finrankLog_3 p K r m (θ v) (ex r j) _ P (IhCases.zRange j) _ _ _ _
        (hframe v (ex r j) (mulMemBall (by omega) j).1 (mulMemBall (by omega) j).2) (submodLePow_10 he hl)
        fun i _ => ⟨uNotMemCoeff (hLF j) i, uNotMemCoeff independentAux_3 i⟩
    generalize supportFilter p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] = Q at h1 hlowAux hdivAux
    obtain ⟨R', hR'⟩ := clsAux_10 p K r m (r ^ 2 + 1) (fun j => IhCases.zRange j)
        (fun j => (ex r j - 1) * submodAux_77 s l m)
      Q (fun a b h => Sum.inr_injective h) hdivAux
    have hUnivEq_3 := rMemSubmodDep_2 _ _ Finset.univ hlowAux hR'
    refine ⟨((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R',
      depBound (mulDep (powDep hc _) hUnivEq_3) ?_, ?_⟩
    · have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
      have hE : ((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * totalDegreeNatDegree s l m := by
        exact_mod_cast Nat.sub_le _ _
      have h2 : ((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) * (((m : ℝ) + 1) * q / p ^ m) ≤
          ((m : ℝ) + 1) * q * totalDegreeNatDegree s l m :=
        calc _ ≤ ((p : ℝ) ^ m * totalDegreeNatDegree s l m) * (((m : ℝ) + 1) * q / p ^ m) :=
              mul_le_mul_of_nonneg_right hE (by positivity)
          _ = ((m : ℝ) + 1) * q * totalDegreeNatDegree s l m := by field_simp
      nlinarith
    · rw [show grpOver p (arithmeticAux_2 r m) K (mvPolyAux_93 K r) ^ submodAux_77 s l m *
          (((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R') =
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * Q by
        rw [hR', grpOverEq_21]
        ring]
      exact h1
  choose R hDegLeMul hNsmulMem using oneLeExpExp
  have hg' : residualPow p K m g₀ ≠ 0 := (hg₀.map (residualPow p K m)).ne_zero
  have hIcoMem : Function.Injective fun v => residualPow p K m (θ v) :=
      fun a b h => hθ (iterateFrobenius_inj K p m h)
  have hLinearIndependent : 2 * (submodMaxBeta q s l m : ℝ) + 2 * (hcoeffHnorm q r m + (m + 1) * q) * totalDegreeNatDegree s l m ≤
      cardAux_10 q r s l m κ := by
    have h : ((2 * submodMaxBeta q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * submodMaxBeta_4 s l m : ℕ) : ℝ) ≤
        cardAux_10 q r s l m κ := by exact_mod_cast powBd218 (s := s) (l := l) (m := m) (κ := κ) hq hr
    have hC : (submodMaxBeta_4 s l m : ℝ) = (m + 1) * totalDegreeNatDegree s l m := by
      unfold submodMaxBeta_4
      push_cast
      ring
    push_cast at h
    rw [hC] at h
    unfold hcoeffHnorm
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith [mul_nonneg (mul_nonneg hq0Aux (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)) hD0,
      mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) ^ 4 + 2 * r ^ 2 + 2) hm0) hD0]
  have realAux_47 : 1 ≤ hcoeffHnorm q r m := by
    unfold hcoeffHnorm
    nlinarith [mul_nonneg hm0 hq0Aux]
  have hK0 : (0 : ℝ) ≤ submodMaxBeta q s l m := Nat.cast_nonneg _
  set Z := (Submodule.span K {grpOver p (arithmeticAux_2 r m) K (mvPolyAux_93 K r) ^ submodAux_77 s l m} ⊔
    submodAux_76 p K r m k (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M)) *
      smDep p (arithmeticAux_2 r m) K 1 (cardAux_10 q r s l m κ : ℝ) with hZImpl
  have hIZ : ∀ {x : psIdl K (arithmeticAux_2 r m)} {γ : ℝ}, γ ≤ cardAux_10 q r s l m κ →
      x ∈ submodAux_76 p K r m k (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) * smDep p
          (arithmeticAux_2 r m) K 1 γ →
        x ∈ Z := fun hγ hx =>
    IsConcreteLE.le_iff.1 (mul_le_mul' le_sup_right fun y hy => depBound hy hγ) hx
  have hXMemSubmodDep_2 : ∀ {x : psIdl K (arithmeticAux_2 r m)} {γ : ℝ}, γ ≤ cardAux_10 q r s l m κ →
      x ∈ smDep p (arithmeticAux_2 r m) K 1 γ →
      grpOver p (arithmeticAux_2 r m) K (mvPolyAux_93 K r) ^ submodAux_77 s l m * x ∈ Z := fun hγ hx =>
    Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (depBound hx hγ)
  have hSphereMembership_4 : ev K _ (aevalEq_29 p K r m) P ∈ smDep p (arithmeticAux_2 r m) K 1 (totalDegreeNatDegree s l m) := by
    have h := depAsSum p K (arithmeticAux_2 r m) m 1 2 (aevalEq_29 p K r m) 1
        (totalDegreeNatDegree s l m) P zero_le_one hω
      (fun i j hj => by
        fin_cases i
        · simpa [aevalEq_29] using hU IhCases.polynomialMvPoly_4 j hj
        · simpa [aevalEq_29] using hU IhCases.valuationEqSubring j hj) hPdeg
    rwa [one_mul] at h
  have hmono : ∀ i ≤ submodMaxBeta q s l m, (grpOver_2 p K r m IhCases.inlInr_9 ^ i *
      grpOver_2 p K r m IhCases.inlInr_12 ^ (submodMaxBeta q s l m - i)) *
        (grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ i * grpOver_2 p K r m IhCases.valuationEqSubring ^ (submodMaxBeta q s l m - i)) *
          ev K _ (aevalEq_29 p K r m) P ∈ Z := by
    intro i hi
    obtain ⟨hh, permAux_12, hsum⟩ := overAux_24 K q (submodMaxBeta_4 s l m) (submodMaxBeta q s l m) (residualPow p K m g₀)
      (fun v => residualPow p K m (θ v)) hq hg' hIcoMem (mulBoundAux_58 hl)
          (X 0 ^ i * X 1 ^ (submodMaxBeta q s l m - i)) (by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul
            (isHomogeneous_X_pow (1 : Fin 2) (submodMaxBeta q s l m - i))
        rwa [Nat.add_sub_cancel' hi] at this)
    have hEq34 : grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ i * grpOver_2 p K r m IhCases.valuationEqSubring ^ (submodMaxBeta q s l m - i) =
        ∑ v, grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
          (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) := by
      have h := congrArg (fun f => grpOver p (arithmeticAux_2 r m) K
          (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] f)) hsum
      simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          grpOverEqWittVector] at h
      rw [grpOver_2, grpOver_2, h]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← pow_mul, submodMaxBeta_4]
    have hμ : grpOver_2 p K r m IhCases.inlInr_9 ^ i * grpOver_2 p K r m
        IhCases.inlInr_12 ^ (submodMaxBeta q s l m - i) ∈
        smDep p (arithmeticAux_2 r m) K 1 (submodMaxBeta q s l m) := by
      refine depBound (mulDep (powDep (powOneMemSingletonMem 1 IhCases.inlInr_9) i)
        (powDep (powOneMemSingletonMem 1 IhCases.inlInr_12) _)) (le_of_eq ?_)
      simp [Nat.cast_sub hi]
    rw [hEq34, Finset.mul_sum, Finset.sum_mul]
    refine Z.sum_mem fun v _ => ?_
    have hhv := grpOverMemSubmodDep_13 (p := p) (r := r) (m := m) (permAux_12 v)
    have hGrpOverMembership : grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) ∈
        smDep p (arithmeticAux_2 r m) K 1 (submodMaxBeta q s l m) :=
      depBound hhv (by exact_mod_cast Nat.sub_le _ _)
    rw [show (grpOver_2 p K r m IhCases.inlInr_9 ^ i * grpOver_2 p K r m
        IhCases.inlInr_12 ^ (submodMaxBeta q s l m - i)) *
        (grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
          (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m))) *
            ev K _ (aevalEq_29 p K r m) P =
        grpOver p (arithmeticAux_2 r m) K (mvPolyAux_93 K r) ^ submodAux_77 s l m *
          ((grpOver_2 p K r m IhCases.inlInr_9 ^ i * grpOver_2 p K r m
              IhCases.inlInr_12 ^ (submodMaxBeta q s l m - i)) *
            grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) * R v) +
        (grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
          (grpOver_2 p K r m IhCases.inlInr_9 ^ i * grpOver_2 p K r m
              IhCases.inlInr_12 ^ (submodMaxBeta q s l m - i))) *
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) *
              ev K _ (aevalEq_29 p K r m) P -
            grpOver p (arithmeticAux_2 r m) K (mvPolyAux_93 K r) ^ submodAux_77 s l m * R v) by ring]
    refine Z.add_mem (hXMemSubmodDep_2 ?_ (mulDep (mulDep hμ hGrpOverMembership) (hDegLeMul v)))
        (hIZ ?_ (mulMemAdd_5 (hNsmulMem v) (mulDep hGrpOverMembership hμ)))
    · nlinarith [mul_nonneg (add_nonneg hValueNonneg_23 (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0]
    · nlinarith [mul_nonneg (add_nonneg hValueNonneg_23 (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0,
        mul_nonneg (by unfold hcoeffHnorm; nlinarith : (0 : ℝ) ≤
                         hcoeffHnorm q r m + q - m * q + (m + 1) * q) hD0]
  obtain ⟨FrameH, hLbImpl⟩ : ∃ FrameH : psIdl K (arithmeticAux_2 r m), FrameH =
      grpOver_2 p K r m IhCases.inlInr_9 * grpOver_2 p K r m IhCases.polynomialMvPoly_4 +
      grpOver_2 p K r m IhCases.inlInr_12 * grpOver_2 p K r m IhCases.valuationEqSubring := ⟨_, rfl⟩
  have hLK : FrameH ^ submodMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P ∈ Z := by
    rw [hLbImpl, add_pow, Finset.sum_mul]
    refine Z.sum_mem fun i hi => ?_
    have hi' : i ≤ submodMaxBeta q s l m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show (grpOver_2 p K r m IhCases.inlInr_9 * grpOver_2 p K r m IhCases.polynomialMvPoly_4) ^ i *
        (grpOver_2 p K r m IhCases.inlInr_12 * grpOver_2 p K r m IhCases.valuationEqSubring) ^ (submodMaxBeta q s l m - i) *
          ((submodMaxBeta q s l m).choose i : psIdl K (arithmeticAux_2 r m)) * ev K _ (aevalEq_29 p K r m) P =
        (submodMaxBeta q s l m).choose i • ((grpOver_2 p K r m IhCases.inlInr_9 ^ i *
          grpOver_2 p K r m IhCases.inlInr_12 ^ (submodMaxBeta q s l m - i)) *
            (grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ i * grpOver_2 p K r m IhCases.valuationEqSubring ^ (submodMaxBeta q s l m - i)) *
              ev K _ (aevalEq_29 p K r m) P) by rw [nsmul_eq_mul]; ring]
    exact nsmul_mem (hmono i hi') _
  have h4 : FrameH - C (residualPow p K m M) ∈ submodAux_76 p K r m k
      (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) := by
    rw [hLbImpl, ← grpOverEq_19]
    exact haveICharP p K r m k _ 4 hk1Aux
  have hSubmodDepEqBy_7 : FrameH ∈ smDep p (arithmeticAux_2 r m) K 1 2 := by
    rw [hLbImpl]
    refine add_mem (depBound (mulDep (powOneMemSingletonMem 1 _) (powOneMemSingletonMem 1 _)) ?_)
      (depBound (mulDep (powOneMemSingletonMem 1 _) (powOneMemSingletonMem 1 _)) ?_) <;> norm_num
  have hgeom : (∑ i ∈ Finset.range (submodMaxBeta q s l m),
      FrameH ^ i * C (residualPow p K m M) ^ (submodMaxBeta q s l m - 1 - i)) ∈
      smDep p (arithmeticAux_2 r m) K 1 (2 * submodMaxBeta q s l m) := by
    refine Submodule.sum_mem _ fun i hi =>
        depBound (mulDep (powDep hSubmodDepEqBy_7 i) (powDep (depMemSubmodDep_3 _) _)) ?_
    have : (i : ℝ) ≤ submodMaxBeta q s l m := by exact_mod_cast (Finset.mem_range.1 hi).le
    rw [mul_zero, add_zero]
    linarith
  have hCt : C (residualPow p K m M) ^ submodMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P ∈ Z := by
    rw [show C (residualPow p K m M) ^ submodMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P =
        FrameH ^ submodMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P - (FrameH - C (residualPow p K m M)) *
          ((∑ i ∈ Finset.range (submodMaxBeta q s l m),
              FrameH ^ i * C (residualPow p K m M) ^ (submodMaxBeta q s l m - 1 - i)) *
            ev K _ (aevalEq_29 p K r m) P) by
      linear_combination (ev K _ (aevalEq_29 p K r m) P) *
          (geom_sum₂_mul FrameH (C (residualPow p K m M)) (submodMaxBeta q s l m))]
    refine Z.sub_mem hLK (hIZ ?_ (Submodule.mul_mem_mul h4 (mulDep hgeom hSphereMembership_4)))
    nlinarith [mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ 2 * (hcoeffHnorm q r m + (m + 1) * q) by nlinarith) hD0]
  have htMImpl : residualPow p K m M ^ submodMaxBeta q s l m ≠ 0 := pow_ne_zero _ (hM.map (residualPow p K m)).ne_zero
  rw [show ev K _ (aevalEq_29 p K r m) P = (residualPow p K m M ^ submodMaxBeta q s l m)⁻¹ •
      (C (residualPow p K m M) ^ submodMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P) by
    rw [← C_pow, C_mul', inv_smul_smul₀ htMImpl]]
  exact Z.smul_mem _ hCt

end Arithmetic.AllDegreesForm.FpDual.AlgA
end
end

/- P.M48805 -/
section
section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCond
open APF APF.PPM.WCP MvPolynomial

namespace PrimeWittVectorCond_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
private def depAux_41 (v : inrE (depA 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem univGt (σ : ℤ) (t : Fin 3) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) (if t = 1 then 0 else σ) m
        (aevalId p (depA 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < depA 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : inrE (depA 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (aevalId p (depA 3 (m + 1)) K t).coeff j = X w := by
    rw [aevalId, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * depAux_41 p m w := by
    by_cases ht : t = 1 <;> simp [depAux_41, w, ht]
  rw [hc, hw]
  exact WVD.mvPMem2 (R := K) (fun v => σ * depAux_41 p m v) w

private theorem wittVectorGt_3 (σ : ℤ) (θ : WittVector p K) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) 0 m
        (WittVector.map (C : K →+* psIdl K (depA 3 (m + 1))) θ) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WVD.mvPMem _ _

private theorem mulGt_18 (σ : ℤ) (θ : WittVector p K) (e : ℕ) (i : Fin 2) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) σ m (finrankEqDep p K m θ e i) := by
  have h0 := univGt (p := p) (K := K) (m := m) σ 0
  have h1 := univGt (p := p) (K := K) (m := m) σ 1
  have h2 := univGt (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hθ := ((wittVectorGt_3 σ θ).mul h0).ofeqA (zero_add σ)
  have hl := ((h1.pow e).mul h2).ofeqA (δ := σ) (by ring)
  fin_cases i
  · exact h0
  · exact hθ.add hl

/-- 求出 Finsupp.weight (depAux_41 p m) b 的等价表达式。 -/
private theorem finsuppEqSum_8 {θ : WittVector p K} {e : ℕ} {a : ProjH (depA 2 (m + 1))} {c : K}
    {b : ProjH (depA 3 (m + 1))} (hb : b ∈ (ev K _ (finrankEqDep p K m θ e) (monomial a c)).support) :
    Finsupp.weight (depAux_41 p m) b = ∑ i, (domDeg p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (depAux_41 p m) b ≤ σ * ∑ i, (domDeg p a i : ℤ) := by
    intro σ
    have htRank : ev K _ (finrankEqDep p K m θ e) (monomial a c) ∈
        (WVD.mvP14 K fun v => σ * depAux_41 p m v).F (σ * ∑ i, (domDeg p a i : ℤ)) := by
      refine depMem7 (K := K) (dep := depA 2 (m + 1)) (WVD.mvP14 K fun v => σ * depAux_41 p m v)
          (WVD.monotoneMvP _)
        (fun c => ?_) (z := finrankEqDep p K m θ e) (g := fun _ => σ)
            (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact WVD.mvPMem _ c
      · exact mulGt_18 σ θ e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := WVD.mvPIffSupp.1 htRank b hb
    have hσ : Finsupp.weight (fun v => σ * depAux_41 p m v) b = σ * Finsupp.weight (depAux_41 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

private theorem finsuppEq_32 {θ : WittVector p K} {e : ℕ} {I : ProjH (depA 2 (m + 1))}
    {P : psIdl K (depA 2 (m + 1))} {b : ProjH (depA 3 (m + 1))}
    (hb : b ∈ (ev K _ (finrankEqDep p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support,
      idlEqP p 1 a = (Finsupp.weight (depAux_41 p m) b : ℤ) *
              ((p : ℝ) / (p : ℝ) ^ (m + 1)) + idlEqP p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, htwAux⟩ := add12 ha'
  refine ⟨a, ha, ?_⟩
  rw [finsuppEqSum_8 hb']
  simp only [depE, htwAux, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring

/-- 改写后证明 P ∈ submodAux_85 p K m θ e g。 -/
private theorem pMembership_7 {θ : WittVector p K} {e : ℕ} {g γ : ℝ} {P P' : psIdl K (depA 2 (m + 1))}
    (h : P + P' ∈ submodAux_85 p K m θ e g) (hP : ∀ a ∈ P.support, idlEqP p 1 a = γ)
    (hP' : ∀ a ∈ P'.support, idlEqP p 1 a ≠ γ) : P ∈ submodAux_85 p K m θ e g := by
  simp only [submodAux_85, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (finrankEqDep p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * idlEqP p 1 I ≤ (b (succPos m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (finrankEqDep p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * idlEqP p 1 I ≤ (b (succPos m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (finrankEqDep p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := finsuppEq_32 hb
    obtain ⟨a', ha', hd'⟩ := finsuppEq_32 hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end PrimeWittVectorCond_2

open PrimeWittVectorCond_2 in
/-- 改写后证明条件 PrimeWittVectorCond_2。 -/
theorem supportNonemptyWeightedHomog : PrimeWittVectorCond_2 := by
  intro p _ K _ m q θ r l T s P h h0
  classical
  obtain ⟨a₀, ha₀⟩ := support_nonempty.2 h0
  set P₁ := weightedHomogeneousComponent (fun v => (1 : Fin 2 → ℝ) v.1.1 * natBd p v) (idlEqP p 1 a₀) P
  have hc : ∀ a, P₁.coeff a = if idlEqP p 1 a = idlEqP p 1 a₀ then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, idlEqP p 1 a = idlEqP p 1 a₀ ∧ a ∈ P.support := fun a ha => by
    rw [mem_support_iff, hc] at ha
    simpa using ha
  have hrestA : ∀ a ∈ (P - P₁).support, idlEqP p 1 a ≠ idlEqP p 1 a₀ := fun a ha hdegAux => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hdegAux, sub_self] at ha
    exact ha rfl
  refine ⟨P₁, idlEqP p 1 a₀, fun hz => ?_, ?_, depIffSupp2.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  simp only [submodAux_78, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨depIffSupp.2 fun a ha => depIffSupp.1 h.1 a (hsupp a ha).2, fun v e he torsionPoints_2 => ?_⟩
  refine pMembership_7 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) hrestA
  rw [add_sub_cancel]
  exact h.2 v e he torsionPoints_2

end Arithmetic.BinaryForms.MonicCond

end

end

namespace Arithmetic.BinaryForms.MonicCond

theorem factorialMulLeMulRight (m N : ℕ) (hN : 2 * m + 3 ≤ N) : PrimeCharPCond_31 m N ((N + 1) ^ (4 * m + 2)) := by
  have le : WittVan.fac5 2 m N ≤ (N + 1) ^ (4 * m + 2) :=
    calc _ ≤ (N + 1) * (N + 1) * (N + 1) ^ (2 * m) * (N + 1) ^ (2 * m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
            ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))
      _ = _ := by ring
  intro p _ hp K _ _ Q γ h₀ h₁ h₂
  obtain ⟨h, δ, a, b, c, e⟩ := WittVan.elim p K 2 m N Q γ (by omega) (le.trans_lt hp) h₀ h₁ h₂
  exact ⟨h, δ, a, b, c.trans le, e⟩

theorem factorialAux_40 (q : ℕ) : IhCasesCond q (arithmeticMonicCond q) (sizeDepthFactorial q) (arithmeticMonicCond_5 q) :=
  zeroLe (mulLeMulRightSupp (infiniteOfInjective finCasesArithAction) castNeZeroOut)
      (supportNonemptySubmod degreeNonnegZeroLeOne supportNonemptyWeightedHomog)
    (fun q l => Arithmetic.E.MonicCond.WinWt.outPrime_3 2 q _ _ l
      (Arithmetic.E.MonicCond.WinWt.arithmeticBddDegree 2 (q + 1) (arithmeticMonicCond_2 q) (arithmeticMonicCond_4 q) (unfoldMulLeMulLeft q).1
          (unfoldMulLeMulLeft q).2 l))
    factorialMulLeMulRight q

end Arithmetic.BinaryForms.MonicCond
end

/- P.M82468 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory
open APF APF.Ultralimits RMA

variable {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ]

structure Datum (Z : σ → sm16) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ)
    (π' : ℝ) where
  g : Fin k → sgEquiv
  one : ∀ v, N v = 0 → g v = 1
  off : ∀ v, saMvP (submodAux_21 (g v) Z) (sm42 Z α γ 1 (N v)) π'
  E : AGG.SuppDeg A k
  exIsFac : ∀ v, E.exIsFac v = PrimesMass.exMvIdeal (N v)
  lab : ∀ v, E.z v = g v • y
  range : ∀ v, E.R v = ρ
  diteEqLeftConstEq : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H

namespace Datum
variable {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : Datum Z α γ y ρ k N H π')
def rHBd (s : ℤ × ℤ) : A.M.F := F.E.rHBd (atTopElim s)
def SrLam (_F : Datum Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop :=
  IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2
def suppLeUniv (_F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) : ℝ :=
  k * d.D y + S.c₀ * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))
end Datum
end Arithmetic.E.PminBigOperatorsTheory
end
end

/- P.M56630 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory
open APF APF.Ultralimits RMA Arithmetic.E.InlH

def SubmodInjectiveCond : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (α γ : σ)
      (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π : ℝ),
    LocMes Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.IsFinGenerated y →
        BinFm.IntStep y ρ →
    Nonempty (Datum Z α γ y ρ k N H (2 * π + 2 * H * Real.exp (z γ - z α)))

def SubmodCond_14 : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') (s : ℤ × ℤ), F.SrLam s → F.E.saMvP (atTopElim s)

def SubmodSupportMonomCond : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
    (s : ℤ × ℤ),
    A.IsFinGenerated y → F.SrLam s → A.IsFinGenerated (F.rHBd s) ∧ BinFm.IntStep (F.rHBd s) (k * ρ) ∧ (F.rHBd s).mom1 =
        k * y.mom1 ∧
      d.D (F.rHBd s) ≤ F.suppLeUniv S + (k * ρ : ℝ) ^ 2 * ht s

def SubmodCond_18 : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') (s s' : ℤ × ℤ), F.SrLam s → F.SrLam s' →
        radius (F.rHBd s).negShift = radius (F.rHBd s').negShift

def SubmodLocCond_3 : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
    (s : ℤ × ℤ) (a : σ × Fin n → ℝ≥0) (e p m T : ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.IsFinGenerated y → SmBd S Z a y e p m →
    SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2 * k + 8 ≤ S.pmin ∧
        2 * H < S.pmin → F.SrLam s →
    ht s + Real.log (H + 1) ≤ T →
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) + S.srScale2 k
        (∑ x, (a x : ℝ))
    let m' := m + 4 * (k * ρ) * F.suppLeUniv S / S.η + 2 * (k + 1) * T
    SmBd S (sm42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.rHBd s) (δ / k + √(2 * μ / k)) (p - π') m' ∧
      ∀ m'', FamA S Z (p - π') m'' → m' + m'' < S.W.card →
        k * valLtOne S a 0 ^ 2 - μ - δ * valLtOne S a 0 ≤ radius (F.rHBd s).negShift * valLtOne S a 0 ∧ radius (F.rHBd s).negShift ≤
            k * valLtOne S a 0 + δ

def NumFieldFinrankCond_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n) (κ κ₁ : ℝ)
      (l : ℝ≥0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e e₀ b : ℝ)
    (E : σ → MSS → ZMod (p ^ n)) (N : Fin k → ℤ) (s₁ s₂ : ℤ) (u : Fin k → W.M.F) (x : W.M.F),
    SmOnePt ζ κ κ₁ l → Ar5 ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → LocU (fun ω α => E α ω) →
    Function.Injective (fun v => (N v : ZMod p)) → ¬ (p : ℤ) ∣ s₂ →
    (∀ v, dist (u v) (ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω)
        a) ≤ e₀) →
    dist x (evalE7 (K := AlgebraicClosure (ZMod p)) p (fun v => oneCl (N v : ZMod p)) u
        (oneCl ((s₁ : ZMod p) / s₂))) ≤ b →
    let EsImpl := Function.update E α fun ω => (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω
    let r := radius (ζ E a)
    let δ := k * e₀ + b
    let μ := eNNRealLeMetric n κ (fun j => a (α, j)) - eNNRealLeMetric n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ cPair x (ζ EsImpl a) ∧ dist ((k : ℝ≥0)⁻¹ • x) (ζ EsImpl a) ≤ δ / k + √(2 * μ / k) ∧
      radius x ≤ k * r + δ

def SubmodPminCond : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
    (s : ℤ × ℤ) (T : ℝ),
    F.SrLam s → 2 * H < S.pmin → ht s + Real.log (H + 1) ≤ T →
    S.EvalGtNcard (4 * (k * ρ) * F.suppLeUniv S / S.η + 2 * (k + 1) * T) fun P =>
      ¬ ((P : ℕ) : ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v : ZMod P)) ∧
      (∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0) ∧
      dist (A.reduceFil P (F.rHBd s)) (evalE7 (K := AlgebraicClosure (ZMod P)) P (fun v => oneCl (N v : ZMod P))
        (fun v => A.reduceFil P (F.E.z v)) (oneCl ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η)

def SubmodPrimesCond : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n),
    A.IsFinGenerated y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.suppLeUniv S) ∧
      ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u →
        let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).isUnitIffEval (m • (k : ℝ≥0)⁻¹ • F.rHBd (0, 1)))
            ((A.pl ℓ).isUnitIffEval (m • (k : ℝ≥0)⁻¹ • F.rHBd ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (radius (F.rHBd (0, 1)).negShift / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)

def ArithCond_65 : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0), 0 ≤ κ → SubMem a a' →
    0 ≤ eNNRealLeMetric n κ a - eNNRealLeMetric n κ a' ∧ eNNRealLeMetric n κ a - eNNRealLeMetric n κ a' ≤ n * κ

def SubmodContainsSpecialLinear : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
    (b C : ℕ) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    PowSqLe S b J t → LogScale n b C S.c₀ J t → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.IsFinGenerated y →
            SmBd S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → SubMem (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k : ℝ) ≤ t ^ 9 → (H : ℝ) ≤ t ^ 10 → (ρ : ℝ) ≤ t ^ (b + 16) →
    d.D y ≤ J ^ (5 / 4 : ℝ) → F.SrLam s → ht s ≤ J ^ (3 / 2 : ℝ) →
    F.suppLeUniv S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.rHBd s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      SmBd S (sm42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.rHBd s) (e + 1 + S.lam * √(n / k)) (p - π')
          (m + J ^ 5)

def SubmodCondCond : Prop := NumFieldFinrankCond_14 ∧ SubmodPminCond ∧ SubmodInjectiveCond ∧ SubmodCond_14 ∧ SubmodSupportMonomCond ∧ SubmodCond_18 ∧ SubmodLocCond_3 ∧
    SubmodPrimesCond ∧ ArithCond_65

def ArithCond_74 : Prop := SubmodContainsSpecialLinear

end Arithmetic.E.PminBigOperatorsTheory
end
end

/- P.M96003 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.CoeIntIsUnitIffIsCoprimePrimeIffTheory
open APF APF.Ultralimits RMA APF.ResGeo APF.Ultralimits.PrimesMass APF.Ultralimits.IdxDiscrete
  Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory

theorem updateGt {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω) {α γ : σ} (hNeA : α ≠ γ)
    {b : ZMod (p ^ n)}
    (hb : IsUnit b) (c : ZMod (p ^ n)) :
    LocU fun ω δ => Function.update E α (fun ω => b * E α ω + c * E γ ω) δ ω := by
  have := hE.comp (cardEqSubtype (poly8 α γ b c) (surjPoly hNeA hb c))
  convert this using 1
  funext ω δ
  by_cases hδ : δ = α
  · subst hδ
    simp [poly8]
  · simp [poly8, hδ]

/-- 用线性估计证明条件 NumFieldFinrankCond_14。 -/
theorem dsimpZMod : NumFieldFinrankCond_14 := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn hNeA hk hE hN hs₂ hu hx
  dsimp only
  have hp : ((s₂ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have isUnit : IsUnit ((s₂ : ℤ) : ZMod (p ^ n)) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => ((N v : ℤ) : ZMod (p ^ n))) ((s₂ : ℤ) : ZMod (p ^ n))
      ((s₁ : ℤ) : ZMod (p ^ n))
    (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) hE (by simpa only [zMod37 hn] using hN) isUnit
    (by rw [zMod37 hn, zMod37 hn, div_mul_cancel₀ _ hp])
  simp only [zMod37 hn] at bound
  have hinj : Function.Injective fun v => oneCl (((N v : ℤ) : ZMod p)) := injGtMod.comp hN
  have hSizeNonneg : ∀ v, LocU fun ω δ =>
      Function.update E α (fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using updateGt hE hNeA isUnit_one ((N v : ℤ) : ZMod (p ^ n))
  have hUs := updateGt hE hNeA isUnit ((s₁ : ℤ) : ZMod (p ^ n))
  have hZMod_11 := sqEqNonnegEq2 hζ hUs hE a
  set z : Fin k → W.M.F := fun v =>
    ζ (Function.update E α fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) a with hz
  set s := oneCl (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) with hs
  set h := evalE7 (K := AlgebraicClosure (ZMod p)) p (fun v => oneCl (((N v : ℤ) : ZMod p))) z s with hh
  have evalBd := distBd22 p hinj u z s
  have normLeMul := distBd22 p hinj z z s
  have hAddBd20 : RMA.radius h ≤ k * RMA.radius (ζ E a) := normLeMul.2.trans_eq (by
    rw [Finset.sum_congr rfl fun v _ => sqEqNonnegEq2 hζ (hSizeNonneg v) hE a, Finset.sum_const,
        Finset.card_fin,
      nsmul_eq_mul])
  have hsum : ∑ v, dist (u v) (z v) ≤ k * e₀ := by
    refine (Finset.sum_le_sum fun v _ => hu v).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have opTgt : dist x h ≤ k * e₀ + b := by
    have t := dist_triangle x (evalE7 (K := AlgebraicClosure (ZMod p)) p
        (fun v => oneCl (((N v : ℤ) : ZMod p))) u s) h
    linarith [evalBd.1]
  have matA : k * RMA.radius (ζ E a) ^ 2 -
      (eNNRealLeMetric n κ (fun j => a (α, j)) - eNNRealLeMetric n κ (fun j => a (γ, j)) + e) ≤
      RMA.cPair h (ζ (Function.update E α fun ω =>
          ((s₂ : ℤ) : ZMod (p ^ n)) * E α ω + ((s₁ : ℤ) : ZMod (p ^ n)) * E γ ω) a) := by
    have := bound
    linarith
  have notBallCountable := powLeMat10 hk hAddBd20 hZMod_11 matA opTgt
  refine ⟨notBallCountable.1, notBallCountable.2, ?_⟩
  have t := dist_triangle x h 0
  change dist x 0 ≤ _
  have e1 : RMA.radius h = dist h 0 := rfl
  linarith

end Arithmetic.E.PminBigOperatorsTheory.WinWt.CoeIntIsUnitIffIsCoprimePrimeIffTheory
end
end

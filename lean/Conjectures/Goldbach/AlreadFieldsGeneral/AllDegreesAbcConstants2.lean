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

/- P.M22463 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial NumberField
open Arithmetic.E.IsPoslyHomog (ArithCarrier ArithCarrier_3 evalIff5 inrAux mvPolySupport zilberHeights trEqMul mvPolySupport_2 subgroupAux_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPoly)
section
variable {ι κ : Type} {s : ℕ}
/-- 逐点定义mvPolyAux_138。 -/
def mvPolyAux_138 (u : ℕ → ι) : ℕ → Unit → MvPolynomial ι ℤ := fun j _ => X (u j)
/-- 由inlSubgroup构造mvPolyAux_70。 -/
def mvPolyAux_70 (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) : ArithCarrier ι Unit s → ℝ := inlSubgroup n k τ (mvPolyAux_138 u)
/-- 取arithAllDegreesForm_6为inrAevalIff s j ()。 -/
def arithAllDegreesForm_6 (s : ℕ) (j : ℕ) : ArithCarrier ι Unit s := inrAevalIff s j ()
/-- 以求和定义mvPolyAux_76。 -/
def mvPolyAux_76 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    MvPolynomial (ArithCarrier ι Unit s) R :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (evalIff5 : ArithCarrier ι Unit s)
      (E - Finsupp.weight w a))
    (U.coeff a)
/-- 定义relativeLogHeightCore的取值规则。 -/
def relativeLogHeightCore {R : Type} [CommRing R] (n k : ℕ) (τ : ι → ℝ) (E : κ → ℕ) (ρ : κ → MvPolynomial ι R)
    (u : ℕ → ι) :
    ArithCarrier_3 κ Unit s → MvPolynomial (ArithCarrier ι Unit s) R
  | Sum.inl i => mvPolyAux_76 (zilberHeights n k τ) (E i) (ρ i)
  | Sum.inr ((j, f), a) => (![X (Sum.inl (u j)) - X (inrAux j f 0) * X (inrAux j f 1),
      X (inrAux j f 2) * X evalIff5 + X (inrAux j f 3) * X (inrAux j f 0) - 1] : Fin 2 →
          MvPolynomial (ArithCarrier ι Unit s) R) a
end
section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}
/-- 由Nat.log构造eeA。 -/
def eeA (q : ℕ) (x : 𝓞 F) : ℕ := Nat.log q ⌊house (x : F)⌋₊
/-- 取arithAllDegreesForm_3为M * ∏ j : Fin s, z (u j)。 -/
def arithAllDegreesForm_3 (s : ℕ) (z : ι → 𝓞 F) (u : ℕ → ι) (M : 𝓞 F) : 𝓞 F := M * ∏ j : Fin s, z (u j)
/-- 定义inlInr_19的取值规则。 -/
def inlInr_19 (n k q : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : ArithCarrier ι Unit s → 𝓞 F
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, _), a)) => (![z (u j), (q : 𝓞 F) ^ eeA q (z (u j)),
      (q : 𝓞 F) ^ (logMvPoly n k q J + eeA q (z (u j)) + 1) - c j * z (u j), c j] : Fin 4 → 𝓞 F) a
/-- 定义inlInr_20的取值规则。 -/
def inlInr_20 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) : ArithCarrier ι Unit s → ℕ
  | Sum.inl l => logMvPoly n k q J * zilberHeights n k τ l
  | Sum.inr (Sum.inl _) => logMvPoly n k q J
  | Sum.inr (Sum.inr ((j, _), a)) => (![eeA q (z (u j)), logMvPoly n k q J * zilberHeights n k τ (u j),
                                       eeA q (z (u j)) + 1,
      logMvPoly n k q J + 1] : Fin 4 → ℕ) a
/-- 逐点定义supportSup_2。 -/
def supportSup_2 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (i : κ) : ℕ :=
  (ρ i).support.sup fun a => Finsupp.weight (zilberHeights n k τ) a
end Field
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial NumberField
open Arithmetic.modularCard (localHeight)
open Arithmetic.E.IsPoslyHomog (ArithCarrier ArithCarrier_3 evalIff5 inrAux mvPolySupport zilberHeights trEqMul mvPolySupport_2 subgroupAux_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPoly)
/-- 用指数函数定义rkExp2。 -/
def rkExp2 (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)
/-- 要求所需的c存在。 -/
def NumberFieldInfinitePlaceCond_31 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ rkExp2 F * w (u : F)
/-- 要求两项条件等条件同时成立。 -/
def CardMvPolyCond_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, localHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (normFinrank (z (u j)) / J)) →
    M ≠ 0 → normFinrank M ≤ k * J →
  (∀ l, 0 ≤ τ l) ∧ (∀ l, 0 ≤ mvPolyAux_70 (s := s) n k τ u l ∧ mvPolyAux_70 (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, g j ≤ trEqMul k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ arithAllDegreesForm_3 s z u M ∧ normFinrank (z (u j)) ≤ mvPolySupport_2 k * J / 4 ∧
    0 ≤ inrAevalIff_2 k γ j ∧ inrAevalIff_2 k γ j + 1 / (trEqMul k : ℝ) ≤ g j * (normFinrank (z (u j)) / (mvPolySupport_2 k * J)) ∧ γ j ≤
        (k : ℝ) ^ 2 / 4) ∧
  arithAllDegreesForm_3 s z u M ≠ 0 ∧ normFinrank (arithAllDegreesForm_3 s z u M) ≤ trEqMul k * (mvPolySupport_2 k * J)
/-- 要求ArithCarrier_3等条件同时成立。 -/
def NumberFieldCardCond_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (AevalEqSubmSystem Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
    (c : ℕ → 𝓞 F), 0 < J → Q' + 1 ≤ AevalEqSubmSystem → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ i, TotalDegreeCoeffCond k AevalEqSubmSystem J (ρ i) ∧ eval z (ρ i) = 0) → q.Prime →
  (∀ i : ArithCarrier_3 κ Unit s, TotalDegreeCoeffCond (trEqMul k) Q' (mvPolySupport_2 k * J) (relativeLogHeightCore n k τ (supportSup_2 n k τ ρ) ρ u i) ∧
    aeval (fun l => (inlInr_19 n k q J z u c l : F) / (q : F) ^ inlInr_20 n k q J τ z u l)
        (relativeLogHeightCore n k τ (supportSup_2 n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, inlInr_19 n k q J z u c (arithAllDegreesForm_6 (ι := ι) s j) = z (u j)
/-- 要求ArithCarrier_3等条件同时成立。 -/
def NumberFieldMvPolyCond_33 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (n s k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ i : ArithCarrier_3 κ Unit s, MvPolynomial.map σ (relativeLogHeightCore n k τ (supportSup_2 n k τ ρ) ρ u i) =
      relativeLogHeightCore n k τ (supportSup_2 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u i) ∧
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (zilberHeights n k τ) a ≤ supportSup_2 n k τ ρ i) ∧
    supportSup_2 n k τ ρ i ≤ (n + 1) * k ^ 3
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.IsPoslyHomog (ArithCarrier ArithCarrier_3 evalIff5 inrAux mvPolySupport zilberHeights trEqMul mvPolySupport_2 subgroupAux_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPoly)
/-- 要求zilberHeights。 -/
def CardMvPolyCond_4 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
      (ρ : κ → MvPolynomial ι (WittField p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
        (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (zilberHeights n k τ) a ≤ E i) ∧
      E i ≤ (n + 1) * k ^ 3) →
  ∀ (m : WittField p) (z' : ArithCarrier ι Unit s → WittField p), m * z' evalIff5 = 1 →
    SubmSubfieldSubfieldCond p n s (trEqMul k) z' (relativeLogHeightCore n k τ E ρ u) (arithAllDegreesForm_6 s) g (mvPolyAux_70 n k τ u) (inrAevalIff_2 k γ) →
    SubmSubfieldSubfieldCond p n s k (fun l => m ^ zilberHeights n k τ l * z' (Sum.inl l)) ρ u g τ γ
/-- 要求IsUnit。 -/
def PrimeCoprimeCond_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (q : ℕ), q.Coprime p → IsUnit ((q : ℕ) : WittField p)
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial NumberField
open Arithmetic.modularCard (localHeight)
open Arithmetic.E.IsPoslyHomog (ArithCarrier ArithCarrier_3 evalIff5 inrAux mvPolySupport zilberHeights trEqMul mvPolySupport_2 subgroupAux_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPoly)
/-- 由hu推出该结论。 -/
theorem arithAllDegreesForm_29 (h : NumberFieldInfinitePlaceCond) : NumberFieldInfinitePlaceCond_31 :=
  fun F _ _ a u hu => h F a u hu
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
end

/- P.M85750 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial NumberField
open Arithmetic.modularCard (localHeight)
open Arithmetic.E.IsPoslyHomog (ArithCarrier ArithCarrier_3 evalIff5 inrAux mvPolySupport mvPolySupport_3 zilberHeights trEqMul mvPolySupport_2 subgroupAux_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPoly)
/-- 要求house等条件同时成立。 -/
def NumberFieldMaxCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  (x ≠ 0 → 1 ≤ house (x : F)) ∧ (∀ w : InfinitePlace F, w (x : F) ≤ house (x : F)) ∧
  (∃ w : InfinitePlace F, house (x : F) = w (x : F)) ∧
  0 ≤ normFinrank x ∧ normFinrank x ≤ localHeight x ∧ normFinrank (x * y) ≤ normFinrank x + normFinrank y
/-- 要求mvPolySupport等条件同时成立。 -/
def MvPolyCond_3 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l, (mvPolySupport n k : ℝ) * τ l ≤ zilberHeights n k τ l ∧ zilberHeights n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ l : ArithCarrier ι Unit s, 0 ≤ mvPolyAux_70 (s := s) n k τ u l ∧ mvPolyAux_70 (s := s) n k τ u l ≤ 1 / 4) ∧
  ∀ j : Fin s, mvPolyAux_70 (s := s) n k τ u (inrAux j () 1) = zilberHeights n k τ (u j) * subgroupAux_14 n k
/-- 要求trEqMul等条件同时成立。 -/
def NumberFieldCond_30 : Prop := NumberFieldMaxCond → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, localHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (normFinrank (z (u j)) / J)) →
    M ≠ 0 → normFinrank M ≤ k * J →
  (∀ j < s, g j ≤ trEqMul k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ arithAllDegreesForm_3 s z u M ∧ normFinrank (z (u j)) ≤ mvPolySupport_2 k * J / 4 ∧
    0 ≤ inrAevalIff_2 k γ j ∧ inrAevalIff_2 k γ j + 1 / (trEqMul k : ℝ) ≤ g j * (normFinrank (z (u j)) / (mvPolySupport_2 k * J)) ∧ γ j ≤
        (k : ℝ) ^ 2 / 4) ∧
  arithAllDegreesForm_3 s z u M ≠ 0 ∧ normFinrank (arithAllDegreesForm_3 s z u M) ≤ trEqMul k * (mvPolySupport_2 k * J)
/-- 要求inlInr_20等条件同时成立。 -/
def NumberFieldPrimeCond_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ mvPolySupport_3 k * J → (∀ l, localHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l : ι, inlInr_20 (s := s) n k q J τ z u (Sum.inl l) * Real.log q ≤
      mvPolyAux_70 (s := s) n k τ u (Sum.inl l) * (mvPolySupport_2 k * J) ∧
    Q' * (localHeight (inlInr_19 (s := s) n k q J z u c (Sum.inl l)) - inlInr_20 (s := s) n k q J τ z u
        (Sum.inl l) * Real.log q) ≤
      mvPolySupport_2 k * J) ∧
  inlInr_20 (s := s) n k q J τ z u evalIff5 * Real.log q ≤ mvPolyAux_70 (s := s) n k τ u evalIff5 * (mvPolySupport_2 k * J) ∧
    Q' * (localHeight (inlInr_19 (s := s) n k q J z u c evalIff5) - inlInr_20 (s := s) n k q J τ z u evalIff5 * Real.log q) ≤
        mvPolySupport_2 k * J
/-- 要求对数恒等式。 -/
def NumberFieldPrimeCond_14 : Prop := NumberFieldMaxCond → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ mvPolySupport_3 k * J → Q' * Real.log q ≤ mvPolySupport_2 k * J →
        (∀ l, localHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 0 ∨ a = 1 →
    inlInr_20 (s := s) n k q J τ z u (inrAux j () a) * Real.log q ≤
        mvPolyAux_70 (s := s) n k τ u (inrAux j () a) * (mvPolySupport_2 k * J) ∧
    Q' * (localHeight (inlInr_19 (s := s) n k q J z u c (inrAux j () a)) - inlInr_20 (s := s) n k q J τ z u
        (inrAux j () a) * Real.log q) ≤
      mvPolySupport_2 k * J
/-- 要求对数恒等式。 -/
def NumberFieldPrimeCond_10 : Prop := NumberFieldMaxCond → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ mvPolySupport_3 k * J → Q' * Real.log q ≤ mvPolySupport_2 k * J → Q' * Real.log (3 + rkExp2 F) ≤
        mvPolySupport_2 k * J →
    (∀ l, localHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    (∀ j : Fin s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (logMvPoly n k q J + eeA q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          rkExp2 F * w (z (u j) : F)) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 2 ∨ a = 3 →
    inlInr_20 (s := s) n k q J τ z u (inrAux j () a) * Real.log q ≤
        mvPolyAux_70 (s := s) n k τ u (inrAux j () a) * (mvPolySupport_2 k * J) ∧
    Q' * (localHeight (inlInr_19 (s := s) n k q J z u c (inrAux j () a)) - inlInr_20 (s := s) n k q J τ z u
        (inrAux j () a) * Real.log q) ≤
      mvPolySupport_2 k * J
/-- 要求TotalDegreeCoeffCond。 -/
def NumberFieldMvPolyCond_73 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (AevalEqSubmSystem Q' : ℕ) (J : ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ), 0 < J →
      Q' + 1 ≤ AevalEqSubmSystem →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, TotalDegreeCoeffCond k AevalEqSubmSystem J (ρ i)) →
  ∀ i : ArithCarrier_3 κ Unit s, TotalDegreeCoeffCond (trEqMul k) Q' (mvPolySupport_2 k * J) (relativeLogHeightCore n k τ (supportSup_2 n k τ ρ) ρ u i)
/-- 要求ArithCarrier_3等条件同时成立。 -/
def NumberFieldMvPolyCond_50 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ)
  (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
  (c : ℕ → 𝓞 F), q.Prime →
    (∀ i, eval z (ρ i) = 0) →
  (∀ i : ArithCarrier_3 κ Unit s,
    aeval (fun l => (inlInr_19 n k q J z u c l : F) / (q : F) ^ inlInr_20 n k q J τ z u l)
        (relativeLogHeightCore n k τ (supportSup_2 n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, inlInr_19 n k q J z u c (arithAllDegreesForm_6 (ι := ι) s j) = z (u j)
/-- 要求MvPolynomial.map恒等式。 -/
def MvPolyCond_24 : Prop := ∀ (ι : Type) (s : ℕ) (R R' : Type) [CommRing R] [CommRing R'] (σ : R →+* R')
    (w : ι → ℕ) (E : ℕ)
  (U : MvPolynomial ι R), MvPolynomial.map σ (mvPolyAux_76 (s := s) w E U) =
      mvPolyAux_76 (s := s) w E (MvPolynomial.map σ U)
/-- 要求MvPolynomial.map的上界。 -/
def NumberFieldMvPolyCond_70 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (zilberHeights n k τ) a ≤ supportSup_2 n k τ ρ i) ∧
    supportSup_2 n k τ ρ i ≤ (n + 1) * k ^ 3
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial NumberField
open Arithmetic.modularCard (localHeight)
open Arithmetic.E.IsPoslyHomog (ArithCarrier ArithCarrier_3 evalIff5 inrAux mvPolySupport mvPolySupport_3 zilberHeights trEqMul mvPolySupport_2 subgroupAux_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPoly)
/-- 用反证法证明该量非负。 -/
private theorem logNonneg5 {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (hJA : 0 < J)
    (h : localHeight x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ localHeight x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 hJA
  linarith
/-- 由hn推出CardMvPolyCond_3。 -/
theorem logNonneg_27 (hH : NumberFieldMaxCond) (hW : MvPolyCond_3) (hP : NumberFieldCond_30) : CardMvPolyCond_3 := by
  intro F _ _ ι _ n s k _ hn hnk hs J z u g τ γ M hJA hz hu hM hMJ
  have inl57 : ∀ l, 0 ≤ τ l := fun l => logNonneg5 hJA (hz l).1
  exact ⟨inl57, (hW ι n s k τ u hn hnk fun l => ⟨inl57 l, (hz l).2⟩).2.1,
    hP hH F ι n s k hn hnk hs J z u g τ γ M hJA hz hu hM hMJ⟩
/-- 由hn推出该结论。 -/
theorem arithAllDegreesForm_28 (hS : NumberFieldMvPolyCond_73) (hV : NumberFieldMvPolyCond_50) : NumberFieldCardCond_6 := by
  intro F _ _ ι κ _ _ n s k _ _ hn hnk _ AevalEqSubmSystem Q' J z ρ u τ q c hJA hQ hτ hρ hq
  obtain ⟨hvan, hplAux⟩ := hV F ι κ n s k J z ρ u τ q c hq fun i => (hρ i).2
  exact ⟨fun i => ⟨hS F ι κ n s k hn hnk AevalEqSubmSystem Q' J ρ u τ hJA hQ hτ (fun i => (hρ i).1) i, hvan i⟩, hplAux⟩
/-- 化简后证明该结论。 -/
theorem supportSupFinCases (hM : MvPolyCond_24) (hW : NumberFieldMvPolyCond_70) : NumberFieldMvPolyCond_33 := by
  intro F _ _ ι κ _ _ n s k τ ρ u R _ σ hτ hρ
  refine ⟨?_, hW F ι κ n k τ ρ R σ hτ hρ⟩
  rintro (i | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hM ι s (𝓞 F) R σ (zilberHeights n k τ) (supportSup_2 n k τ ρ i) (ρ i)
  · fin_cases a <;> simp [relativeLogHeightCore]
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open NumberField
namespace OneLeHouseOfIsIntegralNormNormLe
/-- 由Real.log_nonneg推出intHt非负。 -/
theorem valueNonneg_15 (a : ℤ) : 0 ≤ intHt a := Real.log_nonneg (le_max_left _ _)
/-- 改写后证明乘积的上界。 -/
theorem arithBound (a b : ℤ) : intHt (a * b) ≤ intHt a + intHt b := by
  unfold intHt
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  refine max_le (one_le_mul_of_one_le_of_one_le ha hb) ?_
  rw [Int.cast_mul, abs_mul]
  exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)
/-- 逐步推得Algebra.norm的上界。 -/
theorem normHouse {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have h := norm_norm_le_norm_mul_house_pow (x : F) σ
  have hcast : ((Algebra.norm ℤ x : ℤ) : ℝ) = ((Algebra.norm ℚ (x : F) : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]; push_cast; rfl
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  rw [hcast, ← Real.norm_eq_abs]
  calc ‖((Algebra.norm ℚ (x : F) : ℚ) : ℝ)‖ = ‖Algebra.norm ℚ (x : F)‖ := Rat.norm_cast_real _
    _ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) := h
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) := by
        exact mul_le_mul_of_nonneg_right (norm_embedding_le_house (x : F) σ)
          (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]
end OneLeHouseOfIsIntegralNormNormLe
open OneLeHouseOfIsIntegralNormNormLe in
/-- 改写后证明NumberFieldMaxCond。 -/
theorem finrankFinrankPos : NumberFieldMaxCond := by
  intro F _ _ x y
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine ⟨fun hx => one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe x)
      (RingOfIntegers.coe_ne_zero_iff.mpr hx), fun w => ?_, ?_, ?_, ?_, ?_⟩
  · rw [← w.norm_embedding_eq]
    exact norm_embedding_le_house _ _
  · obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun φ : F →+* ℂ => ‖φ (x : F)‖₊)
    refine ⟨InfinitePlace.mk φ, ?_⟩
    rw [InfinitePlace.apply, house_eq_sup', hφ, coe_nnnorm]
  · exact div_nonneg (valueNonneg_15 _) hd.le
  · unfold normFinrank Arithmetic.modularCard.localHeight intHt
    rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    refine max_le (one_le_pow₀ (le_max_left _ _)) ((normHouse x).trans ?_)
    exact pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _
  · unfold normFinrank
    rw [map_mul, ← add_div]
    exact div_le_div_of_nonneg_right (arithBound _ _) hd.le
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open MvPolynomial
open Arithmetic.E.IsPoslyHomog (inrAux mvPolySupport mvPolySupport_3 zilberHeights mvPolySupport_2 subgroupAux_14 inlSubgroup supportSup)
namespace SupportXCeilLe
/-- 化简后证明mvPolySupport恒等式。 -/
theorem powEq_111 (n k : ℕ) : (mvPolySupport n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [mvPolySupport]
/-- 由多项式不等式推出zilberHeights的上界。 -/
theorem powLeRightLeTransLe {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    zilberHeights n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold zilberHeights
  rw [Nat.ceil_le, powEq_111]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith
/-- 由线性关系推出商为正。 -/
theorem valuePos_74 (k : ℕ) (hk : 1 ≤ k) : 0 < mvPolySupport_3 k ∧ mvPolySupport_3 k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h6Aux : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold mvPolySupport_3
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
/-- 由多项式不等式推出商为正。 -/
theorem valuePos_87 (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (mvPolySupport n k : ℝ) ∧ 1 / (mvPolySupport n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h8Aux : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [powEq_111]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) h8Aux⟩
/-- 由线性关系推出mvPolySupport_2的上界。 -/
theorem castMulCastOfNatLe (k : ℕ) (hk : 1 ≤ k) : (4 : ℝ) ≤ mvPolySupport_2 k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [mvPolySupport_2, Nat.cast_mul, Nat.cast_ofNat]
  linarith
/-- 由多项式不等式推出商非负。 -/
theorem valueNonneg_253 (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 ≤ a / mvPolySupport_2 k ∧ a / mvPolySupport_2 k ≤ 1 / 4 := by
  have h4 := castMulCastOfNatLe k hk
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith
/-- 由线性关系推出商非负。 -/
theorem subgroupNonneg_2 (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ subgroupAux_14 n k ∧ subgroupAux_14 n k ≤ 1 / 4 := by
  have := valuePos_74 k hk
  have := valuePos_87 n k hk
  exact valueNonneg_253 k hk (by linarith) (by linarith)
/-- 清分母后证明幂的上界。 -/
theorem subgroupLeMul (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * subgroupAux_14 n k ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have extAux_14 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * subgroupAux_14 n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold subgroupAux_14 mvPolySupport_3 mvPolySupport_2
    rw [powEq_111]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e]
  have := valueNonneg_253 k hk (a := 1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) (by positivity)
      (by linarith)
  simpa [mvPolySupport_2] using this.2
/-- 逐步推得乘积非负。 -/
theorem subgroupNonneg {ι : Type} (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) (τ : ι → ℝ) (l : ι)
    (h : τ l ≤ 1 / 4) : 0 ≤ (zilberHeights n k τ l : ℝ) * subgroupAux_14 n k ∧ (zilberHeights n k τ l : ℝ) * subgroupAux_14 n k ≤
        1 / 4 := by
  have ht := subgroupNonneg_2 n k hk
  have hκ : (zilberHeights n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by exact_mod_cast powLeRightLeTransLe n k τ l h
  refine ⟨mul_nonneg (Nat.cast_nonneg _) ht.1, ?_⟩
  calc (zilberHeights n k τ l : ℝ) * subgroupAux_14 n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * subgroupAux_14 n k :=
        mul_le_mul_of_nonneg_right hκ ht.1
    _ ≤ 1 / 4 := subgroupLeMul n k hk hnk
/-- 化简后证明supportSup恒等式。 -/
theorem supportSupEq {ι : Type} (w : ι → ℕ) (i : ι) : supportSup w (X i : MvPolynomial ι ℤ) = w i := by
  simp [supportSup, support_X, Finsupp.weight_apply, Finsupp.sum_single_index]
end SupportXCeilLe
open SupportXCeilLe in
/-- 由线性关系推出MvPolyCond_3。 -/
theorem subgroupNonnegValuePos : MvPolyCond_3 := by
  intro ι n s k τ u hn hnk hτ
  have hk : 1 ≤ k := by omega
  have ht := subgroupNonneg_2 n k hk
  have he := valuePos_74 k hk
  have hr := valuePos_87 n k hk
  refine ⟨fun l => ⟨Nat.le_ceil _, powLeRightLeTransLe n k τ l (hτ l).2⟩, ?_, fun j => ?_⟩
  · intro l
    rcases l with l | (_ | ⟨⟨j, f⟩, a⟩)
    · exact subgroupNonneg n k hk hnk τ l (hτ l).2
    · exact ht
    · fin_cases a <;> simp only [mvPolyAux_70, inlSubgroup, mvPolyAux_138, supportSupEq] <;> simp
      · exact inv_le_one_of_one_le₀ (by linarith [castMulCastOfNatLe k hk])
      · simpa [one_div] using subgroupNonneg n k hk hnk τ (u j) (hτ (u j)).2
      · simpa [one_div] using valueNonneg_253 k hk (a := 1 / 4 + mvPolySupport_3 k) (by linarith) (by linarith)
      · simpa [one_div] using valueNonneg_253 k hk (a := 1 / (mvPolySupport n k : ℝ) + 2 * mvPolySupport_3 k) (by linarith)
            (by linarith)
  · simp [mvPolyAux_70, inlSubgroup, inrAux, mvPolyAux_138, supportSupEq]
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open NumberField
open Arithmetic.modularCard (localHeight)
open Arithmetic.E.IsPoslyHomog (trEqMul mvPolySupport_2 inrAevalIff_2)
namespace ProdUnivEqProdRangeProdRangeSucc
variable {F : Type} [Field F] [NumberField F]
/-- 由线性关系推出秩为零。 -/
theorem normFinrankEqZero (hH : NumberFieldMaxCond) : normFinrank (0 : 𝓞 F) = 0 := by
  obtain ⟨-, -, -, h0, h1, -⟩ := hH F 0 0
  have : localHeight (0 : 𝓞 F) = 0 := by simp [Arithmetic.modularCard.localHeight, NumberField.house]
  linarith
/-- 用归纳法证明乘积的上界。 -/
theorem normFinrankBound_3 (hH : NumberFieldMaxCond) (M : 𝓞 F) (f : ℕ → 𝓞 F) (t : ℕ) :
    normFinrank (M * ∏ i ∈ Finset.range t, f i) ≤ normFinrank M + ∑ i ∈ Finset.range t, normFinrank (f i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← mul_assoc]
    have := (hH F (M * ∏ i ∈ Finset.range t, f i) (f t)).2.2.2.2.2
    linarith
end ProdUnivEqProdRangeProdRangeSucc
open ProdUnivEqProdRangeProdRangeSucc in
/-- 清分母后证明NumberFieldCond_30。 -/
theorem ltOfLtOfLeOneDivPos : NumberFieldCond_30 := by
  intro hH F _ _ ι n s k hn hnk hsk J z u g τ γ M hJA hz hg hM hMJ
  have hk0Aux : 0 < k := lt_of_lt_of_le hn hnk
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk0Aux
  have hkAux : (0 : ℝ) < k := by linarith
  have hKNeIdeal : (k : ℝ) ≠ 0 := ne_of_gt hkAux
  have hinv : (0 : ℝ) < 1 / k := one_div_pos.mpr hkAux
  have hL : ∀ j, 0 ≤ normFinrank (z (u j)) ∧ normFinrank (z (u j)) ≤ J / 4 := by
    intro j
    obtain ⟨-, -, -, h0, h1, -⟩ := hH F (z (u j)) 1
    obtain ⟨h2, h3⟩ := hz (u j)
    exact ⟨h0, by nlinarith⟩
  have hNeA : ∀ j < s, z (u j) ≠ 0 := by
    intro j hj h0
    obtain ⟨-, hγ, hγ'⟩ := hg j hj
    rw [h0, normFinrankEqZero hH, zero_div, mul_zero] at hγ'
    linarith
  have hB : arithAllDegreesForm_3 s z u M ≠ 0 := by
    unfold arithAllDegreesForm_3
    refine mul_ne_zero hM ?_
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact hNeA j j.isLt
  have hscAux : ((mvPolySupport_2 k : ℕ) : ℝ) = 4 * k := by simp [mvPolySupport_2]
  have hkH : ((trEqMul k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [trEqMul]
  refine ⟨fun j hj => ?_, hB, ?_⟩
  · obtain ⟨hgjAux, hValueNonneg_24, hγ'⟩ := hg j hj
    have hMulEq_113 : (0 : ℝ) < 4 * k := by linarith
    have e1 : inrAevalIff_2 k γ j = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) := by simp [inrAevalIff_2, hscAux]
    refine ⟨?_, hNeA j hj, ?_, ?_, ?_, ?_, ?_⟩
    · show g j ≤ 1000 * k ^ 8
      exact le_trans hgjAux (le_trans (Nat.le_self_pow (by norm_num) k)
          (Nat.le_mul_of_pos_left _ (by norm_num)))
    · unfold arithAllDegreesForm_3
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun i : Fin s => z (u i))
          (Finset.mem_univ ⟨j, hj⟩)) M
    · rw [hscAux]
      nlinarith [(hL j).2]
    · rw [e1]
      have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := one_div_pos.mpr (by linarith)
      exact div_nonneg (by linarith) hMulEq_113.le
    · have e2 : (g j : ℝ) * (normFinrank (z (u j)) / ((mvPolySupport_2 k : ℕ) * J)) =
          (g j * (normFinrank (z (u j)) / J)) / (4 * k) := by
        rw [hscAux]; field_simp
      rw [e1, e2, hkH]
      have hmid : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (8 * (k : ℝ) ^ 2) =
          (γ j + 1 / k) / (4 * k) := by
        field_simp; ring
      have hk2Aux : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk (by norm_num)
      have finsuppSingle_53 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (8 * (k : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hdivAux : (γ j + 1 / k) / (4 * k) ≤ (g j * (normFinrank (z (u j)) / J)) / (4 * k) := by gcongr
      linarith
    · have fieldRangeAux_3 : normFinrank (z (u j)) / J ≤ 1 / 4 := by
        rw [div_le_iff₀ hJA]; linarith [(hL j).2]
      have hNormFinrankEqDivNonneg : 0 ≤ normFinrank (z (u j)) / J := div_nonneg (hL j).1 hJA.le
      have hgk : (g j : ℝ) ≤ k := by exact_mod_cast hgjAux
      have := mul_le_mul hgk fieldRangeAux_3 hNormFinrankEqDivNonneg (by linarith)
      nlinarith
  · have hAlgMap8 : normFinrank (arithAllDegreesForm_3 s z u M) ≤ (k : ℝ) * J + k * (J / 4) := by
      unfold arithAllDegreesForm_3
      rw [Fin.prod_univ_eq_prod_range (fun j => z (u j)) s]
      refine (normFinrankBound_3 hH M _ s).trans ?_
      have hsum : ∑ i ∈ Finset.range s, normFinrank (z (u i)) ≤ ∑ _i ∈ Finset.range s, J / 4 :=
        Finset.sum_le_sum fun i _ => (hL i).2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hs : (s : ℝ) ≤ k := by exact_mod_cast hsk
      have := mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ J / 4)
      linarith
    rw [hkH, hscAux]
    have hKBound_2 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk
    have := mul_le_mul_of_nonneg_right hKBound_2 (by positivity : (0 : ℝ) ≤ k * J)
    nlinarith
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open MvPolynomial
/-- 改写后证明MvPolyCond_24。 -/
theorem tagA : MvPolyCond_24 := by
  intro ι s R R' _ _ σ w E U
  unfold mvPolyAux_76
  rw [map_sum]
  simp only [map_monomial, coeff_map]
  symm
  refine Finset.sum_subset (MvPolynomial.support_map_subset σ U) ?_
  intro a _ hna
  rw [mem_support_iff, coeff_map, not_not] at hna
  rw [hna, monomial_zero]
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
end

/- P.M62678 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.IsPoslyHomog (ArithCarrier evalIff5 zilberHeights inlInr_3 inlInr_14 supportMonomial_2 aevalEqInl_3 submAux_111 PrimeSubmCond PrimeRestrictSupportCond)
/-- 要求幂恒等式。 -/
def PrimeSubfieldCond_25 : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (N : ℕ)
  (F : psIdl (ResGeo.PFC p) (fun _ : ArithCarrier ι Unit s => n)), F ∈ submAux_111 p (ResGeo.PFC p) n k τ N →
  ∀ (x : ArithCarrier ι Unit s → WittField p) (c : ResGeo.PFC p),
    ev (ResGeo.PFC p) _ (fun l => WittVector.teichmuller p (c ^ inlInr_14 n k τ l) * x l) F =
        c ^ N * ev (ResGeo.PFC p) _ x F
/-- 要求ev恒等式。 -/
def PrimeSubfieldCond_21 : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ)
    [Fact p.Prime] (E : ℕ)
  (F : psIdl (ResGeo.PFC p) (fun _ : ArithCarrier ι Unit s => n)) (x : ArithCarrier ι Unit s → WittField p),
      (x evalIff5).coeff 0 = 1 →
    ev (ResGeo.PFC p) _ x (supportMonomial_2 p (ResGeo.PFC p) n k hn τ E F) = ev (ResGeo.PFC p) _ x F
/-- 要求ev恒等式。 -/
def PrimeSubfieldCond_26 : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (P : psIdl (ResGeo.PFC p) (fun _ : ι => n)) (x : ArithCarrier ι Unit s → WittField p) (v : WittField p), 0 < n →
    (x evalIff5).coeff 0 = 1 → v * x evalIff5 = 1 →
    ev (ResGeo.PFC p) _ x (aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ P) =
      ev (ResGeo.PFC p) _ (fun l => v ^ zilberHeights n k τ l * x (Sum.inl l)) P
/-- 要求幂为零。 -/
def PrimeSubfieldCond_27 : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (P : psIdl (ResGeo.PFC p) (fun _ : ι => n)),
  aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ P ∈ smDep p _ (ResGeo.PFC p) (inlInr_3 n k τ) E →
  ∀ (m : WittField p) (z' : ArithCarrier ι Unit s → WittField p), m * z' evalIff5 = 1 →
    ev (ResGeo.PFC p) _ z' (supportMonomial_2 p (ResGeo.PFC p) n k hn τ E
        (aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ P)) = 0 →
    ev (ResGeo.PFC p) _ (fun l => m ^ zilberHeights n k τ l * z' (Sum.inl l)) P = 0
/-- 要求PrimeSubfieldCond_27。 -/
def ArithAllDegreesFormCond_14 : Prop := PrimeSubmCond → PrimeRestrictSupportCond → PrimeSubfieldCond_25 → PrimeSubfieldCond_21 → PrimeSubfieldCond_26 → PrimeSubfieldCond_27
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.IsPoslyHomog (ArithCarrier ArithCarrier_3 evalIff5 inrAux mvPolySupport zilberHeights trEqMul mvPolySupport_2 subgroupAux_14 inlSubgroup inrAevalIff_2 inlInr_3 supportMonomial_2 aevalEqInl_3 submAux_111 PrimeSubmCond PrimeRestrictSupportCond PrimeWittVectorCond_5
  PrimeWittVectorCond_7 arithAux_15
  arithAux_29 wittVector_5 inrInl_8 pNeTotalDegree inrInl_9)
section
variable (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ)
/-- 逐点定义evalWittVector_2。 -/
def evalWittVector_2 (ρ : κ → MvPolynomial ι (WittField p)) : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n) :=
  fun i => eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ i)
/-- 逐点定义subfieldAux_41。 -/
def subfieldAux_41 (u : ℕ → ι) (g : ℕ → ℕ) : ℕ → Unit → psIdl (ResGeo.PFC p) fun _ : ι => n :=
  fun j _ => grpOver p _ _ (X (u j)) ^ g j
end
/-- 要求totalDegree的上界。 -/
def TotalDegreeSupportCond_2 {ι κ : Type} (n k : ℕ) (τ : ι → ℝ) {R : Type} [CommSemiring R] (ρ : κ → MvPolynomial ι R)
    (E : κ → ℕ) : Prop :=
  ∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (zilberHeights n k τ) a ≤ E i) ∧ E i ≤
      (n + 1) * k ^ 3
/-- 要求属于smDep。 -/
def PrimeMvPolyCond_54 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤
    k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
      (ρ : κ → MvPolynomial ι (WittField p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
        (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    TotalDegreeSupportCond_2 n k τ ρ E →
  ∀ i < s, ∀ P ∈ ConstTuple.submSubfield_8 p n k (evalWittVector_2 p n ρ) τ γ (subfieldAux_41 p n u g) i,
    aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ P ∈ smDep p _ (ResGeo.PFC p) (inlInr_3 n k τ)
        (arithAux_15 n k γ i) ∧
    supportMonomial_2 p (ResGeo.PFC p) n k hn τ (arithAux_15 n k γ i)
        (aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ P) ∈
      null p (ResGeo.PFC p) n (trEqMul k) (evalWittVector_2 p n (relativeLogHeightCore n k τ E ρ u)) (mvPolyAux_70 n k τ u) (inrAevalIff_2 k γ)
        (subfieldAux_41 p n (arithAllDegreesForm_6 s) g) (i + 1)
/-- 要求系数恒等式。 -/
def PrimeMvPolyCond_24 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittField p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (zilberHeights n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (WittVector.map (aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ).toRingHom
      (evalWittVector_2 p n ρ i)).coeff j =
    (wittVector_5 (ι := ι) (φ := Unit) (s := s) p (ResGeo.PFC p) n (E i) *
      eval₂ (WittVector.map C) (inrInl_8 p (ResGeo.PFC p) n)
          (mvPolyAux_76 (s := s) (zilberHeights n k τ) (E i) (ρ i))).coeff j ∧
  pNeTotalDegree (ResGeo.PFC p) n hn ((evalWittVector_2 p n (relativeLogHeightCore (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
    (eval₂ (WittVector.map C) (inrInl_8 p (ResGeo.PFC p) n)
        (mvPolyAux_76 (s := s) (zilberHeights n k τ) (E i) (ρ i))).coeff j
/-- 要求属于submAux_111。 -/
def PrimeMvPolyCond_25 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittField p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (zilberHeights n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (evalWittVector_2 p n (relativeLogHeightCore (s := s) n k τ E ρ u) (Sum.inl i)).coeff j ∈ submAux_111 p (ResGeo.PFC p) n k τ
      (E i * p ^ j)
/-- 要求属于smDep。 -/
def PrimeMvPolyCond_53 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittField p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → TotalDegreeSupportCond_2 n k τ ρ E →
  ∀ c ∈ sm15 p (ResGeo.PFC p) n k (evalWittVector_2 p n ρ), ∀ A ∈ smDep p _ (ResGeo.PFC p) 1 k,
    aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ (c * A) ∈ smDep p _ (ResGeo.PFC p)
        (inlInr_3 n k τ) (arithAux_29 n k) ∧
    supportMonomial_2 p (ResGeo.PFC p) n k hn τ (arithAux_29 n k)
        (aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ (c * A)) ∈
      sm15 p (ResGeo.PFC p) n (trEqMul k) (evalWittVector_2 p n (relativeLogHeightCore n k τ E ρ u)) * smDep p _ (ResGeo.PFC p) 1
          (2 * (arithAux_29 n k : ℝ))
/-- 要求PrimeMvPolyCond_53。 -/
def ArithAllDegreesFormCond_57 : Prop := PrimeSubmCond → PrimeRestrictSupportCond → PrimeWittVectorCond_5 → PrimeWittVectorCond_7 → PrimeMvPolyCond_24 → PrimeMvPolyCond_25 →
    PrimeMvPolyCond_53
/-- 要求属于smDep。 -/
def PrimeMvPolyCond_21 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
    (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittField p))
      (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, g j ≤ k → ∀ A ∈ smDep p _ (ResGeo.PFC p) 1 k,
    aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ (subfieldAux_41 p n u g j () * A) ∈
      smDep p _ (ResGeo.PFC p) (inlInr_3 n k τ) (arithAux_29 n k) ∧
    supportMonomial_2 p (ResGeo.PFC p) n k hn τ (arithAux_29 n k)
        (aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ (subfieldAux_41 p n u g j () * A)) ∈
      (Submodule.span _ {subfieldAux_41 p n (arithAllDegreesForm_6 (ι := ι) s) g j ()} ⊔
        sm15 p (ResGeo.PFC p) n (trEqMul k) (evalWittVector_2 p n (relativeLogHeightCore n k τ E ρ u))) * smDep p _
            (ResGeo.PFC p) 1 (2 * (arithAux_29 n k : ℝ))
/-- 要求属于sm15。 -/
def PrimeMvPolyCond_23 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), 1 ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittField p)) (E : κ → ℕ)
      (j : Fin s),
  ((evalWittVector_2 p n (relativeLogHeightCore n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) ∈
      sm15 p (ResGeo.PFC p) n (trEqMul k) (evalWittVector_2 p n (relativeLogHeightCore n k τ E ρ u)) ∧
  ∀ a G : ℕ, ∃ α β γ : psIdl (ResGeo.PFC p) (fun _ : ArithCarrier ι Unit s => n),
    α ∈ smDep p _ _ 1 (2 * (a + G)) ∧ β ∈ smDep p _ _ 1 (2 * (a + G)) ∧ γ ∈ smDep p _ _ 1 (2 * (a + G)) ∧
    1 = inrInl_9 p _ n hn ^ a * α + grpOver p _ _ (X (inrAux j () 0)) ^ G * β +
      ((evalWittVector_2 p n (relativeLogHeightCore n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) * γ
/-- 要求zilberHeights等条件同时成立。 -/
def ArithAllDegreesFormCond_59 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ),
    0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
  (∀ l, (zilberHeights n k τ l : ℝ) ≤ mvPolySupport n k * τ l + 1 ∧ zilberHeights n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, (mvPolySupport n k : ℝ) * γ i + n * k ≤ arithAux_15 n k γ i ∧ n * k + arithAux_15 n k γ i ≤ arithAux_29 n k ∧
      subgroupAux_14 n k * arithAux_15 n k γ i ≤ inrAevalIff_2 k γ i) ∧
  4 * arithAux_29 n k + 2 * k ≤ trEqMul k
/-- 要求PrimeMvPolyCond_54。 -/
def ArithAllDegreesFormCond_52 : Prop := PrimeSubmCond → PrimeRestrictSupportCond → PrimeMvPolyCond_53 → PrimeMvPolyCond_21 → PrimeMvPolyCond_23 → ArithAllDegreesFormCond_59 → PrimeMvPolyCond_54
/-- 要求CardMvPolyCond_4。 -/
def ArithAllDegreesFormCond_13 : Prop := PrimeMvPolyCond_54 → PrimeSubfieldCond_27 → CardMvPolyCond_4
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open Arithmetic.E.IsPoslyHomog (PrimeSubmCond PrimeRestrictSupportCond PrimeWittVectorCond_5 PrimeWittVectorCond_7)
/-- 由eReal_11推出CardMvPolyCond_4。 -/
theorem hPdimT_2 (hH : PrimeSubmCond) (hΦ : PrimeRestrictSupportCond) (hB : PrimeWittVectorCond_5) (hW : PrimeWittVectorCond_7) (hRP : PrimeMvPolyCond_24)
    (nhdsAux : PrimeMvPolyCond_25)
    (hRT : ArithAllDegreesFormCond_57) (hPdimT : PrimeMvPolyCond_21) (argumentAux_77 : PrimeMvPolyCond_23) (hN : ArithAllDegreesFormCond_59) (hC : ArithAllDegreesFormCond_52)
    (hSc : PrimeSubfieldCond_25)
    (hOne : PrimeSubfieldCond_21) (argumentAux_22 : PrimeSubfieldCond_26) (hE : ArithAllDegreesFormCond_14) (eReal_11 : ArithAllDegreesFormCond_13) : CardMvPolyCond_4 :=
  eReal_11 (hC hH hΦ (hRT hH hΦ hB hW hRP nhdsAux) hPdimT argumentAux_77 hN) (hE hH hΦ hSc hOne argumentAux_22)
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF
/-- 改写后证明PrimeCoprimeCond_3。 -/
theorem wittVectorIsUnitOfCoeffZeroNeZero_2 : PrimeCoprimeCond_3 := by
  intro p _ q hq
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  rw [CharP.cast_eq_zero_iff (ResGeo.PFC p) p] at h
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hq.symm h
end Arithmetic.AllDegreesForm.IsPoslyHomog
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.IsPoslyHomog (ArithCarrier inlInr_14 dep3 submAux_111)
variable {ι : Type} {s n : ℕ} {p : ℕ} [Fact p.Prime]
/-- 改写后证明系数恒等式。 -/
private theorem wittVectorEqInlInr (k : ℕ) (τ : ι → ℝ) (x : ArithCarrier ι Unit s → WittField p)
    (c : ResGeo.PFC p) (l : ArithCarrier ι Unit s) (j : ℕ) :
    (WittVector.teichmuller p (c ^ inlInr_14 n k τ l) * x l).coeff j =
        c ^ (inlInr_14 n k τ l * p ^ j) * (x l).coeff j := by
  rw [WVD.wittEqCoeff, ← pow_mul]
/-- 整理多项式得幂恒等式。 -/
private theorem subfieldEqDep (k : ℕ) (τ : ι → ℝ) (x : ArithCarrier ι Unit s → WittField p)
    (c : ResGeo.PFC p)
    (a : ProjH (fun _ : ArithCarrier ι Unit s => n)) (r : ResGeo.PFC p) :
    ev (ResGeo.PFC p) (fun _ : ArithCarrier ι Unit s => n)
        (fun l => WittVector.teichmuller p (c ^ inlInr_14 n k τ l) * x l) (monomial a r) =
      c ^ dep3 p n k τ a * ev (ResGeo.PFC p) (fun _ : ArithCarrier ι Unit s => n) x (monomial a r) := by
  simp only [ev, aeval_monomial, wittVectorEqInlInr, mul_pow, Finsupp.prod_mul]
  have hw : (a.prod fun v e => (c ^ (inlInr_14 n k τ v.1.1 * p ^ v.1.2)) ^ e) = c ^ dep3 p n k τ a := by
    simp only [Arithmetic.E.IsPoslyHomog.dep3, Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by simp [mul_comm]
  rw [hw]
  ring
/-- 改写后证明PrimeSubfieldCond_25。 -/
theorem hsuppSupport_2 : PrimeSubfieldCond_25 := by
  intro ι s n k τ p _ N F hF x c
  have hsupp : ∀ a ∈ F.support, dep3 p n k τ a = N := fun a ha =>
    ((mem_restrictSupport_iff _).mp hF) ha
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [subfieldEqDep, hsupp a ha]
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.IsPoslyHomog (ArithCarrier evalIff5 tendstoAtTop)
/-- 改写后证明系数恒等式。 -/
private theorem finsuppEqProd_4 {ι : Type} {s n : ℕ} (hn : 0 < n) {p : ℕ} [Fact p.Prime]
    (x : ArithCarrier ι Unit s → WittField p) (hx : (x evalIff5).coeff 0 = 1) (b : ProjH (fun _ : ArithCarrier ι Unit s => n))
    (e : ℕ) :
    ((b + Finsupp.single (tendstoAtTop n hn) e).prod fun (i : inrE (fun _ : ArithCarrier ι Unit s => n)) (k : ℕ) =>
        (x i.1.1).coeff i.1.2 ^ k) =
      b.prod fun (i : inrE (fun _ : ArithCarrier ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k := by
  have hs := Finsupp.prod_single_index (a := tendstoAtTop n hn) (b := e) (pow_zero ((x evalIff5).coeff 0))
    (h := fun (i : inrE (fun _ : ArithCarrier ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k)
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  have h1 : (x (tendstoAtTop (ι := ι) (φ := Unit) (s := s) n hn).1.1).coeff
      (tendstoAtTop (ι := ι) (φ := Unit) (s := s) n hn).1.2 = 1 := hx
  erw [hs, h1, one_pow, mul_one]
/-- 改写后证明PrimeSubfieldCond_21。 -/
theorem supportMonomial_20 : PrimeSubfieldCond_21 := by
  intro ι s n k hn τ p _ E F x hx
  show ev _ _ x (∑ a ∈ F.support, monomial (a + Finsupp.single (tendstoAtTop n hn) _) (F.coeff a)) = _
  conv_rhs => rw [F.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ev, aeval_monomial]
  congr 1
  exact finsuppEqProd_4 hn x hx a _
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.IsPoslyHomog (ArithCarrier evalIff5 zilberHeights wittVector_5 aevalEqInl_3 depEq_18 coeffTruncatedWittVectorGt wittVectorGtToRingHom)
/-- 逐步推得PrimeSubfieldCond_26。 -/
theorem subfieldAevalEq : PrimeSubfieldCond_26 := by
  intro ι s n k τ p _ P x v _ hx hvAux
  rw [show aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ P =
      ev (ResGeo.PFC p) (fun _ : ι => n)
          (fun l => aevalId p (fun _ : ArithCarrier ι Unit s => n) (ResGeo.PFC p) (Sum.inl l) *
        wittVector_5 (ι := ι) (φ := Unit) (s := s) p (ResGeo.PFC p) n (zilberHeights n k τ l)) P from rfl, depEq_18]
  refine coeffTruncatedWittVectorGt (fun l => ?_) P
  obtain ⟨b, hb1, hb2⟩ := wittVectorGtToRingHom (n := n) k τ x hx l
  have hinv : WittVector.truncate n v ^ zilberHeights n k τ l * WittVector.truncate n
      (x evalIff5) ^ zilberHeights n k τ l = 1 := by
    rw [← mul_pow, ← map_mul, hvAux, map_one, one_pow]
  have hb : b = WittVector.truncate n v ^ zilberHeights n k τ l := by
    calc b = (WittVector.truncate n v ^ zilberHeights n k τ l * WittVector.truncate n
          (x evalIff5) ^ zilberHeights n k τ l) * b := by
          rw [hinv, one_mul]
      _ = WittVector.truncate n v ^ zilberHeights n k τ l := by rw [mul_assoc, hb2, mul_one]
  change WittVector.truncate n (WittVector.map _ _) = _
  rw [hb1, hb, map_mul, map_pow, mul_comm]
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.IsPoslyHomog (ArithCarrier evalIff5 zilberHeights inlInr_3 inlInr_14 supportMonomial_2 BinFm aevalEqInl_3 submAux_111 tendstoAtTop)
namespace ArithAllDegreesFormCond_14
variable {ι : Type} {s n k : ℕ} {p : ℕ} [Fact p.Prime]
/-- 清分母后证明dep3的上界。 -/
theorem powBoundAux_502 (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (a : ProjH (fun _ : ArithCarrier ι Unit s => n))
    (h : idlEqP p (inlInr_3 n k τ) a ≤ E) : Arithmetic.E.IsPoslyHomog.dep3 p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : ArithCarrier ι Unit s, inlInr_3 n k τ t = (inlInr_14 n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [inlInr_3, inlInr_14]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (Arithmetic.E.IsPoslyHomog.dep3 p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * idlEqP p (inlInr_3 (m + 1) k τ) a := by
    simp only [Arithmetic.E.IsPoslyHomog.dep3, idlEqP, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, natBd]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  have h' : (Arithmetic.E.IsPoslyHomog.dep3 p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : Arithmetic.E.IsPoslyHomog.dep3 p (m + 1) k τ a ≤ p ^ m * E)
/-- 由整数约束推出属于submAux_111。 -/
theorem subfieldMembership_2 (hn : 0 < n) (τ : ι → ℝ) (N : ℕ)
    (F : psIdl (ResGeo.PFC p) (fun _ : ArithCarrier ι Unit s => n))
    (hF : ∀ a ∈ F.support, Arithmetic.E.IsPoslyHomog.dep3 p n k τ a ≤ N) :
    BinFm p (ResGeo.PFC p) n k hn τ N F ∈ submAux_111 p (ResGeo.PFC p) n k τ N := by
  refine Submodule.sum_mem _ fun a ha => ?_
  refine (MvPolynomial.mem_restrictSupport_iff _).2 fun b hb => ?_
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
  show Arithmetic.E.IsPoslyHomog.dep3 p n k τ _ = N
  have h1 : Arithmetic.E.IsPoslyHomog.dep3 p n k τ (Finsupp.single (tendstoAtTop (ι := ι) (φ := Unit) (s := s) n hn)
      (N - Arithmetic.E.IsPoslyHomog.dep3 p n k τ a)) =
      N - Arithmetic.E.IsPoslyHomog.dep3 p n k τ a := by
    show Finsupp.weight (fun v : inrE (fun _ : ArithCarrier ι Unit s => n) => inlInr_14 n k τ v.1.1 * p ^ v.1.2)
      (Finsupp.single _ _) = _
    rw [Finsupp.weight_single, smul_eq_mul]
    show _ * (1 * p ^ 0) = _
    rw [pow_zero, mul_one, mul_one]
  have h2 := hF a ha
  rw [show Arithmetic.E.IsPoslyHomog.dep3 p n k τ (a + _) =
      Arithmetic.E.IsPoslyHomog.dep3 p n k τ a + Arithmetic.E.IsPoslyHomog.dep3 p n k τ _ from map_add _ _ _, h1]
  omega
end ArithAllDegreesFormCond_14
open ArithAllDegreesFormCond_14 in
/-- 逐点验证该结论。 -/
theorem sub92 : ArithAllDegreesFormCond_14 := by
  intro _ _ rpowNonneg_2 hEval argumentAux_22 ι s n k hn τ p _ E P hP m z' mulRightAux hzeroA
  set c : ResGeo.PFC p := (z' evalIff5).coeff 0 with hCEqAdd
  have hmcCore : m.coeff 0 * c = 1 := by
    rw [hCEqAdd, ← WittVector.mul_coeff_zero, mulRightAux, WittVector.one_coeff_zero]
  have hc : c ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hmcCore
    exact zero_ne_one hmcCore
  have hcc : WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  set x : ArithCarrier ι Unit s → WittField p := fun l =>
      WittVector.teichmuller p (c⁻¹ ^ inlInr_14 n k τ l) * z' l with hx
  have hxt : (x evalIff5).coeff 0 = 1 := by
    simp only [hx, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    rw [show inlInr_14 n k τ (evalIff5 : ArithCarrier ι Unit s) = 1 from rfl, pow_one, ← hCEqAdd, inv_mul_cancel₀ hc]
  have hW := subfieldMembership_2 (k := k) hn τ (p ^ (n - 1) * E)
    (aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ P)
    fun a ha => powBoundAux_502 hn τ E a (((Finsupp.mem_supported (ResGeo.PFC p) _).mp hP) ha)
  have h1 := rpowNonneg_2 ι s n k τ p _ _ hW z' c⁻¹
  have h0 : ev (ResGeo.PFC p) _ z' (BinFm p (ResGeo.PFC p) n k hn τ (p ^ (n - 1) * E)
      (aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ P)) = 0 := hzeroA
  rw [h0, mul_zero] at h1
  have h2 : ev (ResGeo.PFC p) _ x (aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ P) = 0 := by
    rw [← hEval ι s n k hn τ p E _ x hxt]
    exact h1
  have hvAux : (WittVector.teichmuller p c * m) * x evalIff5 = 1 := by
    simp only [hx]
    rw [show inlInr_14 n k τ (evalIff5 : ArithCarrier ι Unit s) = 1 from rfl, pow_one,
      show WittVector.teichmuller p c * m * (WittVector.teichmuller p c⁻¹ * z' evalIff5) =
        (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) * (m * z' evalIff5) by
          ring, hcc, mulRightAux, one_mul]
  rw [argumentAux_22 ι s n k τ p P x _ hn hxt hvAux] at h2
  refine Eq.trans ?_ h2
  refine congrArg (fun y => ev (ResGeo.PFC p) _ y P) (funext fun l => ?_)
  simp only [hx]
  rw [show inlInr_14 n k τ (Sum.inl l : ArithCarrier ι Unit s) = zilberHeights n k τ l from rfl, map_pow,
    show (WittVector.teichmuller p c * m) ^ zilberHeights n k τ l *
        (WittVector.teichmuller p c⁻¹ ^ zilberHeights n k τ l * z' (Sum.inl l)) =
      (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) ^ zilberHeights n k τ l *
        (m ^ zilberHeights n k τ l * z' (Sum.inl l)) by ring, hcc, one_pow, one_mul]
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
end

/- P.M90441 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open NumberField Module
open Arithmetic.E.IsPoslyHomog (trEqMul mvPolySupport_2 mvPolySupport_3)
namespace LogDivLogPos
/-- 由线性关系推出对数的上界。 -/
theorem logBound_261 (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    Real.log y ≤ Real.log c + y / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hc)
  rw [Real.log_div hy.ne' hc.ne'] at h
  linarith
/-- 清分母后证明对数的上界。 -/
theorem pId8 (a X : ℝ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) : a * Real.log X ≤ X - 2 * a := by
  have ha0 : 0 < a := by linarith
  have hClosedBallMembership : 0 < X := by nlinarith
  have h1 := logBound_261 X (2 * a) hClosedBallMembership (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 * a by linarith)
  have h3 : a * (X / (2 * a)) = X / 2 := by field_simp
  calc a * Real.log X ≤ a * (Real.log (2 * a) + X / (2 * a) - 1) :=
        mul_le_mul_of_nonneg_left h1 ha0.le
    _ = a * Real.log (2 * a) + X / 2 - a := by rw [mul_sub, mul_add, h3, mul_one]
    _ ≤ a * (2 * a - 1) + X / 2 - a := by nlinarith [mul_le_mul_of_nonneg_left h2 ha0.le]
    _ ≤ X - 2 * a := by nlinarith
/-- 由多项式不等式推出对数的上界。 -/
theorem logLeX_2 (a X : ℝ) (q : ℕ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) (hq : q.Prime)
    (hqX : (q : ℝ) ≤ 2 * X ^ 10) : a / 10 * Real.log q ≤ X := by
  have hClosedBallMembership : 0 < X := by nlinarith
  have hq0Aux : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hl : Real.log q ≤ Real.log 2 + 10 * Real.log X := by
    calc Real.log q ≤ Real.log (2 * X ^ 10) := Real.log_le_log hq0Aux hqX
      _ = Real.log 2 + 10 * Real.log X := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hm := pId8 a X ha hX
  calc a / 10 * Real.log q ≤ a / 10 * (1 + 10 * Real.log X) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ = a / 10 + a * Real.log X := by ring
    _ ≤ X := by linarith
/-- 由多项式不等式推出对数的上界。 -/
theorem logBound_141 (F : Type) [Field F] [NumberField F] (h0 : 0 ≤ logRootDiscriminant F) :
    Real.log (3 + rkExp2 F) ≤ 4 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp h0
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) he
  have hpos : 0 < (finrank ℚ F : ℝ) := by linarith
  have hle : 3 + rkExp2 F ≤ 5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) := by
    unfold rkExp2
    nlinarith
  have h5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    linarith
  have diffExp : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  calc Real.log (3 + rkExp2 F)
        ≤ Real.log (5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) :=
        Real.log_le_log (by unfold rkExp2; positivity) hle
    _ = Real.log 5 + 2 * Real.log (finrank ℚ F) + logRootDiscriminant F := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
            Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_exp]
        push_cast
        ring
    _ ≤ 4 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by linarith
end LogDivLogPos
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open NumberField
open Arithmetic.modularCard (localHeight)
open Arithmetic.E.IsPoslyHomog (mvPolySupport mvPolySupport_3 mvPolySupport_2 zilberHeights subgroupAux_14 logMvPoly)
/-- 由mvPolySupport推出mvPolySupport的上界。 -/
private theorem unfoldLt_3 {n k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < mvPolySupport n k := by
  unfold mvPolySupport
  have : 0 < 4 * (n + 1) * k ^ 2 := by positivity
  exact_mod_cast this
/-- 清分母后证明乘积恒等式。 -/
private theorem subgroupEqAdd_2 {n k : ℕ} (hk : 1 ≤ k) (J : ℝ) :
    subgroupAux_14 n k * (mvPolySupport_2 k * J) = (1 / (mvPolySupport n k : ℝ) + mvPolySupport_3 k) * J := by
  have hs : (mvPolySupport_2 k : ℝ) ≠ 0 := by
    unfold mvPolySupport_2
    have : 0 < 4 * k := by omega
    exact_mod_cast this.ne'
  unfold subgroupAux_14
  field_simp
/-- 由多项式不等式推出商的上界。 -/
private theorem logBound_374 {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (J : ℝ) :
    J / (mvPolySupport n k : ℝ) ≤ logMvPoly n k q J * Real.log q := by
  have hr := unfoldLt_3 (n := n) hk
  have h := Nat.le_ceil (J / ((mvPolySupport n k : ℝ) * Real.log q))
  unfold logMvPoly
  rw [div_le_iff₀ hr]
  rw [div_le_iff₀ (mul_pos hr hL)] at h
  nlinarith
/-- 清分母后证明对数的上界。 -/
private theorem logLeAdd_12 {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) {J : ℝ} (hJA : 0 < J)
    (hq : Real.log q ≤ mvPolySupport_3 k * J) : logMvPoly n k q J * Real.log q ≤ (1 / (mvPolySupport n k : ℝ) + mvPolySupport_3 k) * J := by
  have hr := unfoldLt_3 (n := n) hk
  have h := Nat.ceil_lt_add_one (div_nonneg hJA.le (mul_pos hr hL).le)
  unfold logMvPoly
  have e : J / ((mvPolySupport n k : ℝ) * Real.log q) * Real.log q = 1 / (mvPolySupport n k : ℝ) * J := by
    field_simp
  nlinarith
/-- 化简后证明localHeight为零。 -/
private theorem endAux_5 {F : Type} [Field F] [NumberField F] : localHeight (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_pow (1 : F) 0
  simp [localHeight, h]
/-- 由多项式不等式推出该结论。 -/
theorem logLogPos_2 : NumberFieldPrimeCond_11 := by
  intro F _ _ ι n s k hn hnk Q' J z u τ q c hJA hqp hq hz
  have hk : 1 ≤ k := by omega
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hqp.one_lt)
  have hr := unfoldLt_3 (n := n) hk
  have hupAux := logLeAdd_12 (n := n) hk hL hJA hq
  have hlowAux := logBound_374 (n := n) hk hL J
  have hscAux : (0 : ℝ) ≤ mvPolySupport_2 k * J := by positivity
  have hT := subgroupEqAdd_2 (n := n) hk J
  refine ⟨fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · show (logMvPoly n k q J * zilberHeights n k τ l : ℕ) * Real.log q ≤ (zilberHeights n k τ l * subgroupAux_14 n k) * (mvPolySupport_2 k * J)
    push_cast
    rw [mul_assoc (zilberHeights n k τ l : ℝ) (subgroupAux_14 n k), hT]
    have : (0 : ℝ) ≤ zilberHeights n k τ l := Nat.cast_nonneg _
    nlinarith
  · show (Q' : ℝ) * (localHeight (z l) - ((logMvPoly n k q J * zilberHeights n k τ l : ℕ) : ℝ) * Real.log q) ≤ mvPolySupport_2 k * J
    have realAux_51 : (mvPolySupport n k : ℝ) * τ l ≤ zilberHeights n k τ l := Nat.le_ceil _
    have h1 : τ l * J ≤ zilberHeights n k τ l * (J / (mvPolySupport n k : ℝ)) := by
      rw [mul_div_assoc']
      rw [le_div_iff₀ hr]
      nlinarith
    have h2 : (zilberHeights n k τ l : ℝ) * (J / (mvPolySupport n k : ℝ)) ≤ zilberHeights n k τ l * (logMvPoly n k q J * Real.log q) :=
      mul_le_mul_of_nonneg_left hlowAux (Nat.cast_nonneg _)
    have hneg : localHeight (z l) - ((logMvPoly n k q J * zilberHeights n k τ l : ℕ) : ℝ) * Real.log q ≤ 0 := by
      push_cast
      nlinarith [(hz l).1]
    have : (Q' : ℝ) * (localHeight (z l) - ((logMvPoly n k q J * zilberHeights n k τ l : ℕ) : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
    linarith
  · show (logMvPoly n k q J : ℝ) * Real.log q ≤ subgroupAux_14 n k * (mvPolySupport_2 k * J)
    rw [hT]
    exact hupAux
  · show (Q' : ℝ) * (localHeight (1 : 𝓞 F) - (logMvPoly n k q J : ℝ) * Real.log q) ≤ mvPolySupport_2 k * J
    rw [endAux_5]
    have : 0 ≤ (logMvPoly n k q J : ℝ) * Real.log q := by positivity
    have : (Q' : ℝ) * (0 - (logMvPoly n k q J : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    linarith
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open MvPolynomial NumberField
open Arithmetic.modularCard (localHeight)
open Arithmetic.E.IsPoslyHomog (inrAux mvPolySupport_3 zilberHeights mvPolySupport_2 subgroupAux_14 inlSubgroup logMvPoly mvPolySupport supportSup)
/-- 由线性关系推出幂的上界。 -/
private lemma powLeHouse (hH : NumberFieldMaxCond) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ eeA q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (eeA q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have h0 : ⌊house (x : F)⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  unfold eeA
  refine ⟨?_, ?_⟩
  · calc (q : ℝ) ^ Nat.log q ⌊house (x : F)⌋₊ = ((q ^ Nat.log q ⌊house (x : F)⌋₊ : ℕ) : ℝ) := by
          push_cast; rfl
      _ ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self q h0
      _ ≤ house (x : F) := Nat.floor_le (by linarith)
  · calc house (x : F) < (⌊house (x : F)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((q ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self hq.one_lt _)
      _ = (q : ℝ) ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) := by push_cast; rfl
/-- 改写后证明幂恒等式。 -/
private lemma powEqLog_5 (hH : NumberFieldMaxCond) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : 1 ≤ q) (i : ℕ) :
    localHeight ((q : 𝓞 F) ^ i) = i * Real.log q := by
  obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ i) 0).2.2.1
  have hc : (((q : 𝓞 F) ^ i : 𝓞 F) : F) = ((q ^ i : ℕ) : F) := by push_cast; rfl
  have hh : house (((q : 𝓞 F) ^ i : 𝓞 F) : F) = (q : ℝ) ^ i := by
    rw [hw, hc, InfinitePlace.map_natCast]; push_cast; rfl
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  rw [localHeight, hh, max_eq_right h1, Real.log_pow]
/-- 化简后证明supportSup恒等式。 -/
private lemma mvPolyEq_279 {ι : Type} (w : ι → ℕ) (l : ι) : supportSup w (X l : MvPolynomial ι ℤ) = w l := by
  simp [supportSup, MvPolynomial.support_X, Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 清分母后证明该结论。 -/
theorem logLogPos_3 : NumberFieldPrimeCond_14 := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c hJA hq hη hQ hz hu j a ha
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hs : (0 : ℝ) < mvPolySupport_2 k := by simp only [mvPolySupport_2]; push_cast; linarith
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  obtain ⟨hlo, hhi⟩ := powLeHouse hH hq (hu j)
  have h1 : 1 ≤ house (z (u j) : F) := (hH F (z (u j)) (z (u j))).1 (hu j)
  have hLogEq_144 : localHeight (z (u j)) = Real.log (house (z (u j) : F)) := by rw [localHeight, max_eq_right h1]
  have hLogEqBy_125 : (eeA q (z (u j)) : ℝ) * Real.log q ≤ localHeight (z (u j)) := by
    rw [hLogEq_144, ← Real.log_pow]; exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) hlo
  have hlt : localHeight (z (u j)) - eeA q (z (u j)) * Real.log q < Real.log q := by
    rw [hLogEq_144]
    have h2 := Real.log_lt_log (by linarith) hhi
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  obtain ⟨hzlCore, inl57, hLe_55⟩ := hz (u j)
  rcases ha with rfl | rfl
  · simp only [inlInr_20, mvPolyAux_70, inlSubgroup, inlInr_19, inrAux, mvPolyAux_138, Matrix.cons_val_zero]
    refine ⟨?_, ?_⟩
    · have he : 1 / (4 * (mvPolySupport_2 k : ℝ)) * (mvPolySupport_2 k * J) = J / 4 := by field_simp
      rw [he]; nlinarith
    · calc (Q' : ℝ) * (localHeight (z (u j)) - eeA q (z (u j)) * Real.log q) ≤ Q' * Real.log q :=
            mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)
        _ ≤ mvPolySupport_2 k * J := hQ
  · simp only [inlInr_20, mvPolyAux_70, inlSubgroup, inlInr_19, inrAux, mvPolyAux_138, Matrix.cons_val_one,
        Matrix.cons_val_zero, mvPolyEq_279]
    have hR : (0 : ℝ) < mvPolySupport n k := by simp only [mvPolySupport]; push_cast; positivity
    have hCircleIntegrableEqContinuousOn : J / (mvPolySupport n k * Real.log q) ≤ logMvPoly n k q J := Nat.le_ceil _
    have hLogEqCeilLtAddOne_2 : (logMvPoly n k q J : ℝ) < J / (mvPolySupport n k * Real.log q) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
    have realAux_51 : (mvPolySupport n k : ℝ) * τ (u j) ≤ zilberHeights n k τ (u j) := Nat.le_ceil _
    have hdivAux : J / (mvPolySupport n k * Real.log q) * Real.log q = J / mvPolySupport n k := by field_simp
    refine ⟨?_, ?_⟩
    · have key : (zilberHeights n k τ (u j) : ℝ) * subgroupAux_14 n k * (mvPolySupport_2 k * J) =
          zilberHeights n k τ (u j) * (J / mvPolySupport n k + mvPolySupport_3 k * J) := by
        unfold subgroupAux_14; field_simp
      have hb : (logMvPoly n k q J : ℝ) * Real.log q ≤ J / mvPolySupport n k + mvPolySupport_3 k * J := by
        have := mul_lt_mul_of_pos_right hLogEqCeilLtAddOne_2 hlq
        rw [add_mul, hdivAux, one_mul] at this; linarith
      rw [key]; push_cast
      rw [mul_comm (logMvPoly n k q J : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    · rw [powEqLog_5 hH hq.one_lt.le]
      have hMulEqDivMulCancel : τ (u j) * J ≤ zilberHeights n k τ (u j) * (logMvPoly n k q J * Real.log q) := by
        have h3 : J / mvPolySupport n k ≤ logMvPoly n k q J * Real.log q := by
          rw [← hdivAux]; exact mul_le_mul_of_nonneg_right hCircleIntegrableEqContinuousOn hlq.le
        have h4 : τ (u j) * J = (mvPolySupport n k * τ (u j)) * (J / mvPolySupport n k) := by field_simp
        rw [h4]
        exact mul_le_mul realAux_51 h3 (by positivity) (Nat.cast_nonneg _)
      have hneg : (eeA q (z (u j)) : ℝ) * Real.log q - ((logMvPoly n k q J * zilberHeights n k τ (u j) : ℕ) : ℝ) *
          Real.log q ≤ 0 := by
        push_cast; nlinarith
      calc (Q' : ℝ) * ((eeA q (z (u j)) : ℝ) * Real.log
            q - ((logMvPoly n k q J * zilberHeights n k τ (u j) : ℕ) : ℝ) * Real.log q)
          ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
        _ ≤ mvPolySupport_2 k * J := by positivity
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial NumberField
open Arithmetic.modularCard (localHeight)
open Arithmetic.E.IsPoslyHomog (ArithCarrier ArithCarrier_3 evalIff5 inrAux mvPolySupport mvPolySupport_3 zilberHeights trEqMul mvPolySupport_2 subgroupAux_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPoly)
/-- 由rkExp2推出rkExp2非负。 -/
private theorem valueNonneg_207 (F : Type) [Field F] [NumberField F] : 0 ≤ rkExp2 F := by
  unfold rkExp2; positivity
/-- 由线性关系推出幂的上界。 -/
private theorem powLeHouse_2 (hH : NumberFieldMaxCond) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ eeA q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (eeA q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have hfl : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
  constructor
  · have h2 := Nat.pow_log_le_self q (Nat.one_le_iff_ne_zero.mp hfl)
    have h3 : ((q ^ eeA q x : ℕ) : ℝ) ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast h2
    push_cast at h3
    exact h3.trans (Nat.floor_le (by linarith))
  · have h2 := Nat.lt_pow_succ_log_self hq.one_lt ⌊house (x : F)⌋₊
    have h3 : ((⌊house (x : F)⌋₊ : ℕ) : ℝ) + 1 ≤ ((q ^ (eeA q x + 1) : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h3
    have h4 := Nat.lt_floor_add_one (house (x : F))
    linarith
/-- 由多项式不等式推出对数的上界。 -/
private theorem logBound_89 {F : Type} [Field F] [NumberField F] {y : 𝓞 F} {B : ℝ} {q m : ℕ}
    (hq : 1 ≤ q)
    (hB : 1 ≤ B) (h : house (y : F) ≤ B * (q : ℝ) ^ m) : localHeight y - m * Real.log q ≤ Real.log B := by
  have hqm : (1 : ℝ) ≤ (q : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hq)
  have hmax : max 1 (house (y : F)) ≤ B * (q : ℝ) ^ m := max_le (by nlinarith) h
  have h2 := Real.log_le_log (lt_max_of_lt_left one_pos) hmax
  rw [Real.log_mul (by linarith) (by linarith), Real.log_pow] at h2
  simp only [Arithmetic.modularCard.localHeight]
  linarith
/-- 由hx推出乘积的上界。 -/
private theorem mulBd15 {Q' : ℕ} {x L J : ℝ} (hx : x ≤ L) (hL : Q' * L ≤ J) : Q' * x ≤ J :=
  (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans hL
/-- 清分母后证明该结论。 -/
theorem ltOfLtOfLeUnfold_3 : NumberFieldPrimeCond_10 := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c hJA hq houseAux_16 _ negYAux hz hbal_2 hrem j a ha
  set x := z (u j)
  set i := eeA q x
  have hx : x ≠ 0 := (hbal_2 j).1
  have hk : (0 : ℝ) < mvPolySupport_2 k := by
    have : 0 < k := lt_of_lt_of_le hn hnk
    unfold mvPolySupport_2; push_cast; positivity
  have logAux_150 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hr0 := valueNonneg_207 F
  have hB : (1 : ℝ) ≤ 3 + rkExp2 F := by linarith
  obtain ⟨hDegreeOfNeZero, hSqrtEq_6⟩ := powLeHouse_2 hH hq hx
  rcases ha with rfl | rfl
  ·
    have hden : (inlInr_20 (s := s) n k q J τ z u (inrAux j () 2) : ℝ) = i + 1 := by
      show ((eeA q (z (u j)) + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have hUnfoldE : mvPolyAux_70 (s := s) n k τ u (inrAux j () 2) * (mvPolySupport_2 k * J) = (1 / 4 + mvPolySupport_3 k) * J := by
      show (1 / 4 + mvPolySupport_3 k) / (mvPolySupport_2 k : ℝ) * (mvPolySupport_2 k * J) = _
      field_simp
    rw [hden, hUnfoldE]
    constructor
    · have h1 : (i : ℝ) * Real.log q ≤ localHeight x := by
        rw [← Real.log_pow]
        simp only [Arithmetic.modularCard.localHeight]
        exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) (hDegreeOfNeZero.trans (le_max_right _ _))
      obtain ⟨hl, -, hτ⟩ := hz (u j)
      have : τ (u j) * J ≤ 1 / 4 * J := mul_le_mul_of_nonneg_right hτ hJA.le
      nlinarith
    · refine mulBd15 ?_ negYAux
      have hnum : inlInr_19 (s := s) n k q J z u c (inrAux j () 2) =
          (q : 𝓞 F) ^ (logMvPoly n k q J + i + 1) - c j * x := rfl
      rw [hnum]
      have hcast : ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine logBound_89 hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ (logMvPoly n k q J + i + 1) - c j * x) 1).2.2.1
      rw [hw]
      calc w (((q : 𝓞 F) ^ (logMvPoly n k q J + i + 1) - c j * x : 𝓞 F) : F) ≤ rkExp2 F * w (x : F) :=
            hrem j w
        _ ≤ rkExp2 F * house (x : F) := mul_le_mul_of_nonneg_left ((hH F x x).2.1 w) hr0
        _ ≤ rkExp2 F * (q : ℝ) ^ (i + 1) := mul_le_mul_of_nonneg_left hSqrtEq_6.le hr0
        _ ≤ (3 + rkExp2 F) * (q : ℝ) ^ (i + 1) := by
          have : (0 : ℝ) ≤ (q : ℝ) ^ (i + 1) := by positivity
          nlinarith
  ·
    have hden : (inlInr_20 (s := s) n k q J τ z u (inrAux j () 3) : ℝ) = logMvPoly n k q J + 1 := by
      show ((logMvPoly n k q J + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have hUnfoldE : mvPolyAux_70 (s := s) n k τ u (inrAux j () 3) * (mvPolySupport_2 k * J) =
        (1 / (mvPolySupport n k : ℝ) + 2 * mvPolySupport_3 k) * J := by
      show (1 / (mvPolySupport n k : ℝ) + 2 * mvPolySupport_3 k) / (mvPolySupport_2 k : ℝ) * (mvPolySupport_2 k * J) = _
      field_simp
    rw [hden, hUnfoldE]
    constructor
    · have hr : (0 : ℝ) < mvPolySupport n k := by
        have : 0 < k := lt_of_lt_of_le hn hnk
        unfold mvPolySupport; push_cast; positivity
      have hc := Nat.ceil_lt_add_one (div_nonneg hJA.le (mul_pos hr logAux_150).le)
      have h1 : (logMvPoly n k q J : ℝ) * Real.log q < J / mvPolySupport n k + Real.log q := by
        have h2 := mul_lt_mul_of_pos_right hc logAux_150
        have h3 : J / ((mvPolySupport n k : ℝ) * Real.log q) * Real.log q = J / mvPolySupport n k := by
          field_simp
        unfold logMvPoly; nlinarith
      have h4 : J / (mvPolySupport n k : ℝ) = 1 / mvPolySupport n k * J := by ring
      nlinarith
    · refine mulBd15 ?_ negYAux
      have hnum : inlInr_19 (s := s) n k q J z u c (inrAux j () 3) = c j := rfl
      rw [hnum]
      have hcast : ((logMvPoly n k q J : ℝ) + 1) = ((logMvPoly n k q J + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine logBound_89 hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F (c j) 1).2.2.1
      rw [hw, ← w.norm_embedding_eq]
      set e := w.embedding
      have hU : 0 < ‖e (x : F)‖ := by
        rw [norm_pos_iff, map_ne_zero]
        exact_mod_cast hx
      have hbx : house (x : F) ≤ 3 * ‖e (x : F)‖ := (hbal_2 j).2 e
      have hsx : ‖e ((((q : 𝓞 F) ^ (logMvPoly n k q J + i + 1) - c j * x : 𝓞 F) : F))‖ ≤
          rkExp2 F * ‖e (x : F)‖ := by
        rw [w.norm_embedding_eq, w.norm_embedding_eq]; exact hrem j w
      have hidAux : e ((c j : 𝓞 F) : F) * e (x : F) =
          (q : ℂ) ^ (logMvPoly n k q J + i + 1) - e
              ((((q : 𝓞 F) ^ (logMvPoly n k q J + i + 1) - c j * x : 𝓞 F) : F)) := by
        push_cast; simp only [map_sub, map_mul, map_pow, map_natCast]; ring
      have hprodA : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
          (q : ℝ) ^ (logMvPoly n k q J + 1) * (3 * ‖e (x : F)‖) + rkExp2 F * ‖e (x : F)‖ := by
        rw [← norm_mul, hidAux]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, Complex.norm_natCast]
        have hN : (q : ℝ) ^ (logMvPoly n k q J + i + 1) =
            (q : ℝ) ^ (logMvPoly n k q J + 1) * (q : ℝ) ^ i := by ring
        have hq0Aux : (0 : ℝ) ≤ (q : ℝ) ^ (logMvPoly n k q J + 1) := by positivity
        have := mul_le_mul_of_nonneg_left (hDegreeOfNeZero.trans hbx) hq0Aux
        rw [hN]
        linarith
      have hcU : ‖e ((c j : 𝓞 F) : F)‖ ≤ (q : ℝ) ^ (logMvPoly n k q J + 1) * 3 + rkExp2 F := by
        have : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
            ((q : ℝ) ^ (logMvPoly n k q J + 1) * 3 + rkExp2 F) * ‖e (x : F)‖ := by
          nlinarith
        exact le_of_mul_le_mul_right this hU
      have hq1Aux : (1 : ℝ) ≤ (q : ℝ) ^ (logMvPoly n k q J + 1) :=
          one_le_pow₀ (by exact_mod_cast hq.one_lt.le)
      nlinarith
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
end

/- P.M11578 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.IsPoslyHomog (ArithCarrier evalIff5 zilberHeights trEqMul inrAevalIff_2 inlInr_3 supportMonomial_2 aevalEqInl_3 arithAux_15)
namespace ArithAllDegreesFormCond_13
/-- 用归纳法证明null的上界。 -/
theorem nullBound_4 {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : Pt p κ (psIdl K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → psIdl K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)
end ArithAllDegreesFormCond_13
/-- 用归纳法证明该结论。 -/
theorem hkillKey : ArithAllDegreesFormCond_13 := by
  intro hkill_3 schemeAux_22 ι κ _ _ n s k _ _ hn hnk hs τ γ u g p _ ρ E hτ hg hρ m z' mulRightAux hkill
  have key : ∀ j ≤ s, ∀ F ∈ submSubfield_6 p n k ρ u g τ γ j,
      ev (ResGeo.PFC p) (fun _ : ι => n) (fun l => m ^ zilberHeights n k τ l * z' (Sum.inl l)) F = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ F hF
      rw [(Submodule.mem_bot _).1 hF, map_zero]
    | succ j ih =>
      intro hj F hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
      rw [map_add, ih (by omega) a ha, zero_add]
      obtain ⟨hle, mvPolyAux_1019⟩ := hkill_3 ι κ n s k hn hnk hs τ γ u g p ρ E hτ hg hρ j (by omega) b hb
      exact schemeAux_22 ι s n k hn τ p (arithAux_15 n k γ j) b hle m z' mulRightAux
        (hkill _ (ArithAllDegreesFormCond_13.nullBound_4 p _ n (trEqMul k) _ _ _ _ (by omega : j + 1 ≤ s) mvPolyAux_1019))
  exact key s le_rfl
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open Arithmetic.E.IsPoslyHomog (mvPolySupport zilberHeights trEqMul subgroupAux_14 inrAevalIff_2 arithAux_15 arithAux_29 mvPolySupport_3 mvPolySupport_2)
/-- 整理多项式得mvPolySupport恒等式。 -/
private theorem powEq_204 (n k : ℕ) : (mvPolySupport n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  unfold mvPolySupport
  push_cast
  ring
/-- 由多项式不等式推出乘积的上界。 -/
private theorem mulLePow_45 {n k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(mvPolySupport n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  apply Nat.ceil_le.2
  rw [powEq_204]
  push_cast
  have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx hpos]
/-- 由线性关系推出arithAux_15的上界。 -/
private theorem powBoundAux_432 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : arithAux_15 n k γ i ≤ 3 * k ^ 5 := by
  have hc := mulLePow_45 (n := n) hγ
  have a1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
    calc (n + 1) * k ^ 4 ≤ (2 * k) * k ^ 4 := Nat.mul_le_mul (by omega) le_rfl
      _ = 2 * k ^ 5 := by ring
  have a2 : n * k ≤ k ^ 5 := by
    calc n * k ≤ k * k := Nat.mul_le_mul hn le_rfl
      _ = k ^ 2 := by ring
      _ ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold arithAux_15
  linarith
/-- 清分母后证明乘积的上界。 -/
private theorem mulBoundAux_116 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hValueNonneg_24 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : subgroupAux_14 n k * (arithAux_15 n k γ i : ℝ) ≤ inrAevalIff_2 k γ i := by
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0 : (k : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hR0Aux : (0 : ℝ) < (mvPolySupport n k : ℝ) := by rw [powEq_204]; positivity
  have hr0 : (0 : ℝ) ≤ (mvPolySupport n k : ℝ) * γ i := mul_nonneg hR0Aux.le hValueNonneg_24
  have hD1 : (arithAux_15 n k γ i : ℝ) ≤ (mvPolySupport n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ) := by
    unfold arithAux_15
    push_cast
    have := Nat.ceil_lt_add_one hr0
    nlinarith
  have hD2Core : (arithAux_15 n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by
    exact_mod_cast powBoundAux_432 hk hn hγ
  have hA : 1 / (mvPolySupport n k : ℝ) * (arithAux_15 n k γ i : ℝ) ≤ γ i + 1 / (4 * (k : ℝ)) := by
    calc 1 / (mvPolySupport n k : ℝ) * (arithAux_15 n k γ i : ℝ)
        ≤ 1 / (mvPolySupport n k : ℝ) * ((mvPolySupport n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = γ i + 1 / (4 * (k : ℝ)) := by
          rw [powEq_204]
          field_simp
  have hB : mvPolySupport_3 k * (arithAux_15 n k γ i : ℝ) ≤ 1 / (4 * (k : ℝ)) := by
    have hη : (0 : ℝ) ≤ mvPolySupport_3 k := by unfold mvPolySupport_3; positivity
    calc mvPolySupport_3 k * (arithAux_15 n k γ i : ℝ) ≤ mvPolySupport_3 k * (3 * (k : ℝ) ^ 5) := mul_le_mul_of_nonneg_left hD2Core hη
      _ = 3 / 40 * (1 / (k : ℝ)) := by
          unfold mvPolySupport_3
          field_simp
      _ ≤ 1 / 4 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / (4 * (k : ℝ)) := by ring
  have key : (1 / (mvPolySupport n k : ℝ) + mvPolySupport_3 k) * (arithAux_15 n k γ i : ℝ) ≤ γ i + 1 / (2 * (k : ℝ)) := by
    have h2 : 1 / (2 * (k : ℝ)) = 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) := by ring
    rw [add_mul, h2]
    linarith
  have hS : (0 : ℝ) < (mvPolySupport_2 k : ℝ) := by unfold mvPolySupport_2; push_cast; positivity
  unfold subgroupAux_14 inrAevalIff_2
  rw [← sub_nonneg]
  have e : (γ i + 1 / (2 * (k : ℝ))) / (mvPolySupport_2 k : ℝ) - (1 / (mvPolySupport n k : ℝ) + mvPolySupport_3 k) / (mvPolySupport_2 k : ℝ) *
      (arithAux_15 n k γ i : ℝ) =
      (γ i + 1 / (2 * (k : ℝ)) - (1 / (mvPolySupport n k : ℝ) + mvPolySupport_3 k) * (arithAux_15 n k γ i : ℝ)) /
          (mvPolySupport_2 k : ℝ) := by ring
  rw [e]
  exact div_nonneg (by linarith) hS.le
/-- 由多项式不等式推出该结论。 -/
theorem unfoldMulNonneg : ArithAllDegreesFormCond_59 := by
  intro ι n s k τ γ g hn hnk hτ hCardLeG_3
  have hk : 1 ≤ k := by omega
  have hk0Aux : 0 < k := by omega
  have e : arithAux_29 n k = 12 * ((n + 1) * k ^ 5) := by unfold arithAux_29 mvPolySupport; ring
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h0, h4⟩ := hτ l
    have hr0 : (0 : ℝ) ≤ (mvPolySupport n k : ℝ) * τ l := mul_nonneg (Nat.cast_nonneg _) h0
    refine ⟨(Nat.ceil_lt_add_one hr0).le, ?_⟩
    unfold zilberHeights
    apply Nat.ceil_le.2
    rw [powEq_204]
    push_cast
    have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  · obtain ⟨-, hValueNonneg_24, hγ⟩ := hCardLeG_3 i hi
    refine ⟨?_, ?_, mulBoundAux_116 hk hnk hValueNonneg_24 hγ⟩
    · unfold arithAux_15
      push_cast
      linarith [Nat.le_ceil ((mvPolySupport n k : ℝ) * γ i)]
    · have hc := mulLePow_45 (n := n) hγ
      have a1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right hk0Aux (by norm_num))
      have a2 : n * k ≤ (n + 1) * k ^ 5 := by
        apply Nat.mul_le_mul (by omega)
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 5 := Nat.pow_le_pow_right hk0Aux (by norm_num)
      rw [e]
      unfold arithAux_15
      linarith
  · have b1A : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ (2 * k) * k ^ 5 := Nat.mul_le_mul (by omega) le_rfl
        _ = 2 * k ^ 6 := by ring
    have b2A : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right hk0Aux (by norm_num)
    have b3A : k ≤ k ^ 8 := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 8 := Nat.pow_le_pow_right hk0Aux (by norm_num)
    rw [e]
    unfold trEqMul
    linarith
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial ConstTuple ConstTuple.ContainsSpecialLinearNumberField
open Arithmetic.E.IsPoslyHomog (ArithCarrier evalIff5 inrAux mvPolySupport zilberHeights trEqMul inlSubgroup inrAevalIff_2 inlInr_3 supportMonomial_2 aevalEqInl_3 PrimeSubmCond PrimeRestrictSupportCond arithAux_15 arithAux_29 inrInl_9 nullBound)
section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ}
/-- 用归纳法证明属于smDep。 -/
private theorem pMemDep_4 {ω ω₁ ω₂ : L → ℝ} {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l, ω l ≤ x * ω₁ l + y * ω₂ l) {P : psIdl K dep} (h₁ : P ∈ smDep p dep K ω₁ a)
    (h₂ : P ∈ smDep p dep K ω₂ b) :
    P ∈ smDep p dep K ω (x * a + y * b) := depIffSupp.2 fun m hm => by
  have e : ∀ m : ProjH dep, idlEqP p (fun l => x * ω₁ l + y * ω₂ l) m =
      x * idlEqP p ω₁ m + y * idlEqP p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [idlEqP]
    | add a b ha hb => rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
    | single v c => simp only [idlEqP, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (suppLeSumLe h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (depIffSupp.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (depIffSupp.1 h₂ m hm) hy
/-- 化简后证明属于smDep。 -/
private theorem depMembership_15 {ω : L → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    (1 : psIdl K dep) ∈ smDep p dep K ω x := by
  refine depBound_3 hx ?_
  simpa using powDep (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
end Degrees
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_390 {n k : ℕ} (hk : 1 ≤ k) {γ : ℕ → ℝ} {j : ℕ} (h : γ j ≤ (k : ℝ) ^ 2 / 4) :
    arithAux_15 n k γ j + ((n + 1) * k ^ 2 * k + n * k) ≤ arithAux_29 n k := by
  have h1 : ⌈(mvPolySupport n k : ℝ) * γ j⌉₊ ≤ (n + 1) * k ^ 4 := Nat.ceil_le.2 (by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [mvPolySupport]
    push_cast
    ring)
  have rkEqSm : ∀ a ≤ 5, (n + 1) * k ^ a ≤ (n + 1) * k ^ 5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := rkEqSm 4 (by norm_num)
  have h3 := rkEqSm 3 (by norm_num)
  have h4 := rkEqSm 1 (by norm_num)
  have e : arithAux_29 n k = 12 * ((n + 1) * k ^ 5) := by rw [arithAux_29, mvPolySupport]; ring
  have e3A : (n + 1) * k ^ 2 * k = (n + 1) * k ^ 3 := by ring
  have e1 : (n + 1) * k ^ 1 = n * k + k := by ring
  rw [arithAux_15, e, e3A]
  omega
/-- 用归纳法证明该结论。 -/
theorem powNeZeroCastNeZero : ArithAllDegreesFormCond_52 := by
  intro hH hΦ hR hP hB hN ι κ _ _ n s k hn ofNatH _ τ γ u g p _ ρ E hτ hγ hρ
  have hk : 1 ≤ k := by omega
  have hp : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨hFlag, cardAux_147, oneLeOneLeOneLe2⟩ := hN ι n s k τ γ g hn ofNatH hτ hγ
  have law := hH ι Unit n s k hn τ p (ResGeo.PFC p)
  have phi := hΦ ι Unit n s k hn τ p (ResGeo.PFC p)
  have rel := hR ι κ n s k hn ofNatH τ u p ρ E hτ hρ
  have mvPIffVal := hP ι κ n s k hn ofNatH τ u g p ρ E hτ
  have finsuppSingle6 := fun j : Fin s => hB ι κ n s k hn hk τ u p ρ E j
  have hSmNe2 : 4 * (arithAux_29 n k : ℝ) + 2 * k ≤ trEqMul k := by exact_mod_cast oneLeOneLeOneLe2
  have mvPA : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have subalgebraAux_4 : (0 : ℝ) ≤ arithAux_29 n k := Nat.cast_nonneg _
  generalize aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ = Φ at phi rel mvPIffVal ⊢
  have mul : ∀ {a b : ℕ} {F G : psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι Unit s => n},
      F ∈ smDep p _ _ (inlInr_3 n k τ) a →
      G ∈ smDep p _ _ (inlInr_3 n k τ) b → supportMonomial_2 p _ n k hn τ (a + b) (F * G) =
          supportMonomial_2 p _ n k hn τ a F * supportMonomial_2 p _ n k hn τ b G := by
    intro a b F G hF hG
    rw [supportMonomial_2, mul_add]
    exact (law _ _ F G).1 (((law 0 0 F F).2.2.2.2.2.2.2.1 a).1 hF)
        (((law 0 0 G G).2.2.2.2.2.2.2.1 b).1 hG)
  have dg : ∀ (a : ℕ) {d : ℝ} {F : psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι Unit s => n},
      F ∈ smDep p _ _ 1 d →
      supportMonomial_2 p _ n k hn τ a F ∈ smDep p _ _ 1 (d + a) := by
    intro a d F hF
    have := (law (p ^ (n - 1) * a) 0 F F).2.2.2.2.2.1 d hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  have cof : ∀ A ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k,
      Φ A ∈ smDep p _ _ (inlInr_3 n k τ) ((n + 1) * k ^ 2 * k + n * k : ℕ) ∧ Φ A ∈ smDep p _ _ 1 (n * k) :=
          fun A hA => by
    have h2 := (phi A).2.2.1 _ _ hA (pMemDep_4 (x := ((n + 1) * k ^ 2 : ℕ))
        (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2
                     (hFlag l).2) hA hA)
    refine ⟨depBound_3 ?_ h2.1, h2.2⟩
    push_cast
    linarith
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi P hSumMemRange
  obtain ⟨d1, d2, d3⟩ := cardAux_147 i hi
  have hDistGtInl : (n : ℝ) * k + arithAux_15 n k γ i ≤ arithAux_29 n k := by exact_mod_cast d2
  have wt : Φ P ∈ smDep p _ _ (inlInr_3 n k τ) (arithAux_15 n k γ i) := by
    refine depBound_3 ?_ ((phi P).2.2.1 _ _ hSumMemRange.1.1
        (pMemDep_4 (Nat.cast_nonneg (mvPolySupport n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (hFlag l).1) hSumMemRange.1.2 hSumMemRange.1.1)).1
    linarith
  have derivationSubm := depBound_3 hDistGtInl (dg (arithAux_15 n k γ i) (cof P hSumMemRange.1.1).2)
  refine ⟨wt, ?_⟩
  rw [nullEq]
  refine Submodule.mem_sup_right ⟨⟨depBound_3 (by linarith) derivationSubm, ?_⟩,
      (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2 : supportMonomial_2 p _ n k hn τ (arithAux_15 n k γ i) (Φ P) ∈ smDep p _ _ (inlInr_3 n k τ) (arithAux_15 n k γ i) :=
      ((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).2 fun a ha => le_of_eq
        ((law _ 0 (Φ P) 0).2.2.2.2.1 (((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).1 wt) ha)
    have h3 := (law (p ^ (n - 1) * arithAux_15 n k γ i) 0 (Φ P) 0).2.2.2.2.2.2.1 0 (phi P).2.1
    have t0 : 0 ≤ Arithmetic.E.IsPoslyHomog.subgroupAux_14 n k := by unfold Arithmetic.E.IsPoslyHomog.subgroupAux_14 Arithmetic.E.IsPoslyHomog.mvPolySupport_3; positivity
    refine depBound_3 (by linarith) (pMemDep_4 (y := ∑ l, |mvPolyAux_70 (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum (f := fun l => |mvPolyAux_70 (s := s) n k τ u l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [mvPolyAux_70, inlSubgroup, inlInr_3, Arithmetic.E.IsPoslyHomog.algebraicIndependent_2]; ring)
    · exact le_of_eq (by simp only [mvPolyAux_70, inlSubgroup, inlInr_3, Arithmetic.E.IsPoslyHomog.algebraicIndependent_2]; ring)
    · simpa only [inlInr_3, Arithmetic.E.IsPoslyHomog.algebraicIndependent_2, mul_zero, mul_one, zero_add] using h4
  obtain ⟨S, hS⟩ : ∃ S, S = Submodule.span _ {subfieldAux_41 p n (arithAllDegreesForm_6 (ι := ι) s) g i f} ⊔
    sm15 p (ResGeo.PFC p) n (trEqMul k) (evalWittVector_2 p n (relativeLogHeightCore n k τ E ρ u)) ⊔ null p
        (ResGeo.PFC p) n (trEqMul k)
      (evalWittVector_2 p n (relativeLogHeightCore n k τ E ρ u)) (mvPolyAux_70 n k τ u) (inrAevalIff_2 k γ) (subfieldAux_41 p n (arithAllDegreesForm_6 s) g) i :=
          ⟨_, rfl⟩
  have s1 : Submodule.span _ {subfieldAux_41 p n (arithAllDegreesForm_6 (ι := ι) s) g i f} ⊔
    sm15 p (ResGeo.PFC p) n (trEqMul k) (evalWittVector_2 p n (relativeLogHeightCore n k τ E ρ u)) ≤ S := hS ▸ le_sup_left
  have s2 : null p (ResGeo.PFC p) n (trEqMul k) (evalWittVector_2 p n (relativeLogHeightCore n k τ E ρ u)) (mvPolyAux_70 n k τ u)
      (inrAevalIff_2 k γ)
    (subfieldAux_41 p n (arithAllDegreesForm_6 s) g) i ≤ S := hS ▸ le_sup_right
  rw [← hS]
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ supportMonomial_2 p _ n k hn τ (arithAux_29 n k) (Φ X) ∈ S * smDep p _ _ 1 (2 * (arithAux_29 n k : ℝ)) :=
    ⟨(S * smDep p _ _ 1 (2 * (arithAux_29 n k : ℝ))).comap (({
      toFun := supportMonomial_2 p _ n k hn τ (arithAux_29 n k)
      map_add' := fun F G => (law _ 0 F G).2.2.1
      map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[ResGeo.PFC p] _) ∘ₗ Φ.toLinearMap),
          fun _ => Iff.rfl⟩
  have matrixValRing : g i ≤ k := (hγ i hi).1
  have toLexE : ∀ j ≤ i, null p _ n k (evalWittVector_2 p n ρ) τ γ (subfieldAux_41 p n u g) j * smDep p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j ihjCore =>
      rw [nullEq, Submodule.sup_mul]
      refine sup_le (ihjCore (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => (hZImpl _).2 ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) Q hQ
      have logBd := powBoundAux_390 (n := n) hk (hγ j (by omega)).2.2
      obtain ⟨b, hb⟩ : ∃ b, arithAux_29 n k = arithAux_15 n k γ j + b := Nat.exists_eq_add_of_le (by omega)
      have hb' : (n : ℝ) * k + b ≤ 2 * arithAux_29 n k := by
        exact_mod_cast (show n * k + b ≤ 2 * arithAux_29 n k by omega)
      have e := mul w (depBound_3 (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [map_mul, e]
      exact Submodule.mul_mem_mul (s2 (nullBound p _ n _ _ _ _ _ hj hw))
          (depBound_3 hb' (dg b (cof A hA).2))
  have exists_ne_zero_ne_one : P ∈ Z := by
    refine (?_ : _ ≤ Z) ((Submodule.mem_iInf _).1 hSumMemRange.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (toLexE i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((hZImpl _).2 (mul_le_mul' s1 le_rfl (mvPIffVal i hi matrixValRing A hA).2))
    · exact (hZImpl _).2 (mul_le_mul' (le_sup_right.trans s1) le_rfl (rel c hc A hA).2)
  obtain ⟨a, ha⟩ : ∃ a, arithAux_29 n k = arithAux_15 n k γ i + a := Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) ≤ arithAux_29 n k := Nat.cast_le.2 (by omega)
  have hCastLeEq_2 : (g i : ℝ) ≤ k := Nat.cast_le.2 matrixValRing
  have e := mul wt (depMembership_15 (Nat.cast_nonneg a))
  have e1 : supportMonomial_2 (ι := ι) (φ := Unit) (s := s) p (ResGeo.PFC p) n k hn τ a 1 =
      inrInl_9 p _ n hn ^ a := by
    rw [inrInl_9, ← pow_mul]
    exact (law 0 _ 0 0).2.1
  rw [← ha, mul_one, e1] at e
  rw [hZImpl, e] at exists_ne_zero_ne_one
  obtain ⟨α, β, γ', hα, hβ, hγ', honeA⟩ := (finsuppSingle6 ⟨i, hi⟩).2 a (g i)
  have toFunFinsupp : subfieldAux_41 p n (arithAllDegreesForm_6 (ι := ι) s) g i f = grpOver p _ _ (X (inrAux ⟨i, hi⟩ () 0)) ^ g i := by
    simp only [subfieldAux_41, arithAllDegreesForm_6, Arithmetic.E.IsPoslyHomog.inrAevalIff, hi, dite_true]
  rw [← toFunFinsupp] at honeA
  have hb := (finsuppSingle6 ⟨i, hi⟩).1
  generalize supportMonomial_2 p (ResGeo.PFC p) n k hn τ (arithAux_15 n k γ i) (Φ P) = T at exists_ne_zero_ne_one derivationSubm ⊢
  rw [← mul_one T, honeA, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul exists_ne_zero_ne_one hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (depBound_13.trans (depBound_3 (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (depBound_3 (by linarith) (mulDep derivationSubm hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb))
        (depBound_3 (by linarith) (mulDep derivationSubm hγ'))
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.IsPoslyHomog (ArithCarrier ArithCarrier_3 inrAux evalIff5 trEqMul subfieldAux_16 mvPolyAux_53 inrInl_9 haveICharP_3 finsuppEqOne_2)
/-- 改写后证明属于sm15。 -/
private theorem coeffMemAdd {σ ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (m k' : ℕ)
    (hk : 1 ≤ k') (r : Pt p σ (psIdl K fun _ : ι => m + 1)) (i : σ) :
    ((r i).coeff 0) ^ p ^ m ∈ sm15 p K (m + 1) k' r := by
  let v : inrE (fun _ : σ => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : psIdl K (fun _ : σ => m + 1)).support = {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdegAux := finsuppEqOne_2 (σ := σ) p m v rfl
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
  · simp only [AlgHom.toLinearMap_apply, map_pow, depEqCoeff]
    rfl
/-- 化简后证明evalWittVector_2恒等式。 -/
private theorem relativeLogHeightEqSubfield {ι κ : Type} (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (WittField p)) (E : κ → ℕ) (j : Fin s) :
    evalWittVector_2 p n (relativeLogHeightCore n k τ E ρ u) (Sum.inr ((j, ()), 1)) =
      subfieldAux_16 (κ := Empty) (φ := Unit) (s := s) p n k τ Empty.elim (mvPolyAux_138 u)
          (Sum.inr ((j, ()), 1)) := by
  simp [evalWittVector_2, relativeLogHeightCore, subfieldAux_16, mvPolyAux_53]
/-- 由整数约束推出PrimeMvPolyCond_23。 -/
theorem oneLePowUnfold : PrimeMvPolyCond_23 := by
  intro ι κ _ _ n s k hn hk τ u p _ ρ E j
  refine ⟨?_, fun a G => ?_⟩
  · have hkH : 1 ≤ trEqMul k := by
      have h8Aux := Nat.one_le_pow 8 k hk
      unfold trEqMul
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      coeffMemAdd p (ResGeo.PFC p) m (trEqMul k) hkH
          (evalWittVector_2 p (m + 1) (relativeLogHeightCore (m + 1) k τ E ρ u))
        (Sum.inr ((j, ()), 1))
  · rw [relativeLogHeightEqSubfield]
    exact haveICharP_3 ι Empty Unit n s k hn τ Empty.elim (mvPolyAux_138 u) p j () a G
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end

/- P.M36672 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.AllDegreesForm
open scoped nonZeroDivisors
namespace NumberFieldInfinitePlaceCond_10
variable {F : Type} [Field F] [NumberField F]
omit [NumberField F] in
/-- 改写后证明Ideal.span不等。 -/
theorem idealNeBot {a b : 𝓞 F} (hb : b ≠ 0) : Ideal.span {a, b} ≠ ⊥ := by
  rw [Ne, Ideal.span_eq_bot]
  push Not
  exact ⟨b, by simp, hb⟩
/-- 改写后证明绝对范数的上界。 -/
theorem idealStrictBound_2 {a b : 𝓞 F} (hb : b ≠ 0) :
    (0 : ℝ) < Ideal.absNorm (Ideal.span {a, b}) := by
  have h := idealNeBot (a := a) hb
  rw [Ne, ← Ideal.absNorm_eq_zero_iff] at h
  exact_mod_cast Nat.pos_of_ne_zero h
/-- 由2推出Ideal.span非零。 -/
theorem idealNeZero_5 {a b : 𝓞 F} (hb : b ≠ 0) :
    (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
  FractionalIdeal.coeIdeal_ne_zero.2 (idealNeBot hb)
/-- 改写后证明绝对范数恒等式。 -/
theorem fractionalIdealEqIdeal (a b : 𝓞 F) :
    ((FractionalIdeal.absNorm ((Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) : ℚ) : ℝ) =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  rw [map_inv₀, FractionalIdeal.coeIdeal_absNorm]
  push_cast
  rfl
/-- 由线性关系推出对数恒等式。 -/
theorem infinitePlaceEqIdeal (hP : Arithmetic.HomogSquarefreeCond.NumberFieldFinrankCond_40) {a b : 𝓞 F} (hb : b ≠ 0) :
    ∏ w : InfinitePlace F, Real.exp (AbcStatement.ht ((a : F) / b) - Real.log
        (max (w (a : F)) (w (b : F)))) ^ w.mult =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  have key := hP F a b hb
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) =
      -Real.log (Ideal.absNorm (Ideal.span {a, b}) : ℝ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
    linarith
  calc ∏ w : InfinitePlace F, Real.exp (AbcStatement.ht ((a : F) / b) - Real.log
        (max (w (a : F)) (w (b : F)))) ^ w.mult
      = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) *
          (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) :=
        Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
    _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) *
          (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) :=
              (Real.exp_sum _ _).symm
    _ = _ := by rw [hsum, Real.exp_neg, Real.exp_log (idealStrictBound_2 hb)]
/-- 改写后证明a₁等条件同时成立。 -/
theorem mulEq_747 {a b : 𝓞 F} (hb : b ≠ 0) {u : F}
    (hu : u ∈ (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) :
    (∃ a₁ : 𝓞 F, (a₁ : F) = u * a) ∧ ∃ b₁ : 𝓞 F, (b₁ : F) = u * b := by
  rw [FractionalIdeal.mem_inv_iff (idealNeZero_5 hb)] at hu
  have ha := hu (a : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨a, Ideal.subset_span (by simp), rfl⟩)
  have hb' := hu (b : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨b, Ideal.subset_span (by simp), rfl⟩)
  obtain ⟨a₁, ha₁⟩ := (FractionalIdeal.mem_one_iff _).1 ha
  obtain ⟨b₁, hb₁⟩ := (FractionalIdeal.mem_one_iff _).1 hb'
  exact ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩
end NumberFieldInfinitePlaceCond_10
open NumberFieldInfinitePlaceCond_10 in
/-- 由多项式不等式推出该结论。 -/
theorem infinitePlaceMax (hB : NumberFieldFractionalIdealCond) (hP : Arithmetic.HomogSquarefreeCond.NumberFieldFinrankCond_40) (hC : NumberFieldLogCond_3) :
    NumberFieldInfinitePlaceCond_10 := by
  intro F _ _ a b hb
  have hμ : 0 < finrankExp F := by linarith [(hC F).2.1]
  have hM : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (b : F)) := fun w =>
    lt_max_of_lt_right (w.pos_iff.2 (by exact_mod_cast hb))
  obtain ⟨u, hu, hw⟩ := hB F _ (fun w =>
      Real.exp (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))))
    (inv_ne_zero (idealNeZero_5 hb)) (fun w => Real.exp_pos _)
    (by rw [fractionalIdealEqIdeal, infinitePlaceEqIdeal hP hb])
  obtain ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩ := mulEq_747 hb hu
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hu0 : u ≠ 0 := by
    intro h0
    have := (hw w₀).1
    rw [h0, map_zero] at this
    exact absurd this (not_le.2 (mul_pos hμ (Real.exp_pos _)))
  have hHbounds : b₁ ≠ 0 := by
    intro h0
    have : (b₁ : F) = 0 := by rw [h0]; rfl
    rw [hb₁] at this
    exact mul_ne_zero hu0 (by exact_mod_cast hb) this
  have hmax : ∀ w : InfinitePlace F, max (w (a₁ : F)) (w (b₁ : F)) =
      w u * max (w (a : F)) (w (b : F)) := by
    intro w
    rw [ha₁, hb₁, map_mul, map_mul, mul_max_of_nonneg _ _ (apply_nonneg w u)]
  have evalEqNatDegree : ∀ w : InfinitePlace F, Real.exp
      (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) *
      max (w (a : F)) (w (b : F)) = Real.exp (AbcStatement.ht ((a : F) / b)) := by
    intro w
    rw [Real.exp_sub, Real.exp_log (hM w), div_mul_cancel₀ _ (hM w).ne']
  have hbounds : ∀ w : InfinitePlace F,
      finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b)) := by
    intro w
    rw [hmax w, ← evalEqNatDegree w, ← mul_assoc, ← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right (hw w).1 (hM w).le,
        mul_le_mul_of_nonneg_right (hw w).2 (hM w).le⟩
  have hdivAux : (a₁ : F) / b₁ = (a : F) / b := by
    rw [ha₁, hb₁, mul_div_mul_left _ _ hu0]
  refine ⟨a₁, b₁, hHbounds, ?_, hbounds, ?_⟩
  · exact_mod_cast (show (a₁ : F) * b = b₁ * a by rw [ha₁, hb₁]; ring)
  · have key := hP F a₁ b₁ hHbounds
    rw [hdivAux] at key
    have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hle : ∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        logAux_25 F + AbcStatement.ht ((a : F) / b) := by
      intro w
      have hpos : 0 < finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b)) :=
          mul_pos hμ (Real.exp_pos _)
      calc Real.log (max (w (a₁ : F)) (w (b₁ : F)))
          ≤ Real.log (3 * finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b))) :=
            Real.log_le_log (lt_of_lt_of_le hpos (hbounds w).1) (hbounds w).2
        _ = logAux_25 F + AbcStatement.ht ((a : F) / b) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, logAux_25]
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        finrank ℚ F * (logAux_25 F + AbcStatement.ht ((a : F) / b)) := by
      rw [← hm, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle w) (Nat.cast_nonneg _)
    nlinarith
end Arithmetic.AllDegreesForm.FpDual.Data
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.modularCard Arithmetic.AllDegreesForm
open scoped nonZeroDivisors
section primeAlgebraicNumbers
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明共轭绝对值的上界。 -/
private theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding
/-- 由hpos推出对数的上界。 -/
private theorem logBound_258 {x : 𝓞 F} (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ localHeight x := by
  have hpos : 0 < w (x : F) := InfinitePlace.pos_iff.2 (by exact_mod_cast hx)
  exact Real.log_le_log hpos ((houseBound w _).trans (le_max_right _ _))
/-- 逐步推得localHeight的上界。 -/
private theorem lBound_17 {x : 𝓞 F} (hx : x ≠ 0) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w : InfinitePlace F, Real.log (w (x : F)) ≤ L) : localHeight x ≤ L := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    have hpos : 0 < InfinitePlace.mk φ (x : F) := InfinitePlace.pos_iff.2 hx'
    have h2 := (Real.log_le_iff_le_exp hpos).1 (h (InfinitePlace.mk φ))
    simpa using h2
  unfold localHeight
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (by positivity) (max_le (Real.one_le_exp hL) h1)
    _ = L := Real.log_exp L
/-- 改写后证明Algebra.norm恒等式。 -/
private theorem normInfinitePlace (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  have h1 := InfinitePlace.prod_eq_abs_norm (x : F)
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  rw [← h2] at h1
  rw [h1]
  push_cast
  rfl
/-- 改写后证明对数恒等式。 -/
private theorem infinitePlaceEqLog {x : 𝓞 F} (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) =
        Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  rw [normInfinitePlace, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]
end primeAlgebraicNumbers
/-- 清分母后证明NumberFieldLogCond_6。 -/
theorem hrLog (hB : NumberFieldFractionalIdealCond) (hC : NumberFieldLogCond_3) (hL : NumberFieldNormFinrankCond) :
    NumberFieldLogCond_6 := by
  classical
  intro F _ _ r hr y hy
  obtain ⟨-, coeffFinsupp_4, -, -, -⟩ := hC F
  obtain ⟨hA0Core, hAle, -, -, hLogEqBy_106⟩ := hL F y y hy hy
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hμ0 : 0 < finrankExp F := by linarith
  have hℓ : logAux_25 F = Real.log 3 + Real.log (finrankExp F) := by
    unfold logAux_25
    rw [Real.log_mul (by norm_num) hμ0.ne']
  have hLogEq_23 : 0 ≤ Real.log (finrankExp F) := Real.log_nonneg (by linarith)
  have hLogEq_5 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hValueNonneg_25 : 0 ≤ logAux_25 F := by linarith
  set A := normFinrank y with hA
  set g : InfinitePlace F → ℝ := fun w => (Real.log (w (y : F)) - A) / r with hg
  have hrgCore : ∀ w, (r : ℝ) * g w = Real.log (w (y : F)) - A := fun w => by
    simp only [hg]
    field_simp
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * g w = 0 := by
    have e : ∀ w : InfinitePlace F,
        (w.mult : ℝ) * g w = ((w.mult : ℝ) * Real.log (w (y : F)) - (w.mult : ℝ) * A) / r := by
      intro w
      simp only [hg]
      ring
    have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [Finset.sum_congr rfl fun w _ => e w, ← Finset.sum_div, Finset.sum_sub_distrib,
        ← Finset.sum_mul,
      infinitePlaceEqLog hy, hLogEqBy_106, hm, sub_self, zero_div]
  have hprodA : ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult = 1 := by
    rw [← Real.exp_zero, ← hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Real.exp_nat_mul]
  obtain ⟨b, hb1, hb⟩ := hB F 1 (fun w => Real.exp (g w)) one_ne_zero (fun w => Real.exp_pos _)
    (by rw [hprodA, FractionalIdeal.absNorm_one]; simp)
  obtain ⟨β, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hb1
  change ∀ w : InfinitePlace F, finrankExp F * Real.exp (g w) ≤ w (β : F) ∧
    w (β : F) ≤ 3 * finrankExp F * Real.exp (g w) at hb
  have finsuppStrictBd : InfinitePlace F := Classical.arbitrary _
  have hValuationEq_13 : ∀ w : InfinitePlace F, 0 < w (β : F) := fun w =>
    lt_of_lt_of_le (by positivity) (hb w).1
  have hβ' : (β : F) ≠ 0 := fun h => by simpa [h] using hValuationEq_13 finsuppStrictBd
  have hLogBound_62 : ∀ w : InfinitePlace F, Real.log (finrankExp F) + g w ≤ Real.log (w (β : F)) ∧
      Real.log (w (β : F)) ≤ logAux_25 F + g w := by
    intro w
    constructor
    · rw [← Real.log_exp (g w), ← Real.log_mul hμ0.ne' (Real.exp_pos _).ne']
      exact Real.log_le_log (by positivity) (hb w).1
    · rw [← Real.log_exp (g w), logAux_25, ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
      exact Real.log_le_log (hValuationEq_13 w) (hb w).2
  have hnorm : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, (3 * finrankExp F) ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton]
    have e : ((|Algebra.norm ℚ (β : F)| : ℚ) : ℝ) = ∏ w : InfinitePlace F, w (β : F) ^ w.mult := by
      rw [InfinitePlace.prod_eq_abs_norm]
    rw [e]
    calc ∏ w : InfinitePlace F, w (β : F) ^ w.mult
        ≤ ∏ w : InfinitePlace F, (3 * finrankExp F * Real.exp (g w)) ^ w.mult :=
by
          gcongr with w
          exact (hb w).2
      _ = ∏ w : InfinitePlace F, (3 * finrankExp F) ^ w.mult := by
          rw [← mul_one (∏ w : InfinitePlace F, (3 * finrankExp F) ^ w.mult), ← hprodA,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun w _ => ?_
          rw [mul_pow]
  have hI : FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F) ≠ 0 := by
    rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact hβ'
  obtain ⟨s, hs1, hs⟩ := hB F _ (fun _ => 3 * finrankExp F) hI (fun _ => by positivity) hnorm
  obtain ⟨ζ, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hs1
  have hMulEq_44 : ζ • (β : F) = ((ζ * β : 𝓞 F) : F) := by
    rw [Algebra.smul_def]
    push_cast
    rfl
  rw [hMulEq_44] at hs
  have hws : ∀ w : InfinitePlace F, 0 < w ((ζ * β : 𝓞 F) : F) := fun w =>
    lt_of_lt_of_le (by positivity) (hs w).1
  have hs0 : ζ * β ≠ 0 := fun h => by simpa [h] using hws finsuppStrictBd
  have hValueNonneg_2 : ζ ≠ 0 := left_ne_zero_of_mul hs0
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast hValueNonneg_2
  have logAux_155 : ∀ w : InfinitePlace F, Real.log (w ((ζ * β : 𝓞 F) : F)) ≤ 2 * logAux_25 F := by
    intro w
    have h := Real.log_le_log (hws w) (hs w).2
    rw [Real.log_mul (by positivity) (by positivity)] at h
    have hc : logAux_25 F = Real.log (3 * finrankExp F) := rfl
    linarith
  refine ⟨β, ζ, ζ * β, rfl, hs0, lBound_17 hs0 (by linarith) logAux_155, ?_, ?_⟩
  ·
    have filter54 : β ≠ 0 := by exact_mod_cast hβ'
    have hL0Aux : 0 ≤ logAux_25 F + (localHeight y - A) / r := add_nonneg hValueNonneg_25 (div_nonneg (by linarith) hr'.le)
    have h := lBound_17 filter54 hL0Aux fun w => by
      have h1 : g w ≤ (localHeight y - A) / r := by
        simp only [hg]
        exact div_le_div_of_nonneg_right (by linarith [logBound_258 hy w]) hr'.le
      linarith [(hLogBound_62 w).2]
    have h2 := mul_le_mul_of_nonneg_left h hr'.le
    rw [mul_add, mul_div_cancel₀ _ hr'.ne'] at h2
    linarith
  ·
    have hPowNeMulNeZero : y * ζ ^ r ≠ 0 := mul_ne_zero hy (pow_ne_zero _ hValueNonneg_2)
    refine lBound_17 hPowNeMulNeZero (by positivity) fun w => ?_
    have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    have hInfinitePlaceEq_3 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e1 : Real.log (w ((y * ζ ^ r : 𝓞 F) : F)) =
        Real.log (w (y : F)) + r * Real.log (w (ζ : F)) := by
      push_cast
      rw [map_mul, map_pow, Real.log_mul hwy.ne' (pow_pos hInfinitePlaceEq_3 r).ne', Real.log_pow]
    have e2 : Real.log (w ((ζ * β : 𝓞 F) : F)) = Real.log (w (ζ : F)) + Real.log (w (β : F)) := by
      push_cast
      rw [map_mul, Real.log_mul hInfinitePlaceEq_3.ne' (hValuationEq_13 w).ne']
    have hValuationEqNeZero : Real.log (w (ζ : F)) ≤ 2 * logAux_25 F - Real.log (finrankExp F) - g w := by
      linarith [logAux_155 w, (hLogBound_62 w).1]
    have h3 := mul_le_mul_of_nonneg_left hValuationEqNeZero hr'.le
    rw [mul_sub, mul_sub, hrgCore w] at h3
    rw [e1]
    nlinarith [mul_nonneg hr'.le hLogEq_23]
end Arithmetic.AllDegreesForm.FpDual.Data
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.modularCard Arithmetic.AllDegreesForm
/-- 由线性关系推出幂的上界。 -/
private lemma powBoundAux_446 {q r : ℕ} (hr : 2 ≤ r) :
    (q : ℝ) ^ 2 + 6 * q + 2 * (r : ℝ) ^ 4 + 4 * r + 14 ≤ 27 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set s : ℝ := (q : ℝ) + r with hs
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h1 : s ≤ s ^ 5 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 5 by norm_num)
  have h2 : s ^ 2 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h4 : s ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h0 : 1 ≤ s ^ 5 := one_le_pow₀ hs1
  have hq2Aux : (q : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hq (by linarith) 2
  have hr4 : (r : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  linarith
/-- 由多项式不等式推出对数的上界。 -/
private lemma logLePow_68 {q r : ℕ} (hr : 2 ≤ r) {H ℓ L Λ : ℝ} (hH : 0 ≤ H) (hΛ : 1 ≤ Λ)
    (hℓ : ℓ ≤ 2 * Λ) (hL : L ≤ Λ * (2 + Real.log (q + 1))) :
    H + Real.log (q + 1) + ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ + q * L + L ≤
      100 * ((q : ℝ) + r) ^ 5 * (H + Λ) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have diffExp : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ ≤
      ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * (2 * Λ) :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h2 : ((q : ℝ) + 1) * L ≤ ((q : ℝ) + 1) * (Λ * (2 + q)) :=
    mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
        (by linarith)
  have h3 : (q : ℝ) ≤ q * Λ := le_mul_of_one_le_right hq hΛ
  have h4 := mul_le_mul_of_nonneg_left (powBoundAux_446 (q := q) hr) (show 0 ≤ Λ by linarith)
  have hp : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have h5 : H ≤ ((q : ℝ) + r) ^ 5 * H := le_mul_of_one_le_left hH hp
  have h6Aux : 0 ≤ ((q : ℝ) + r) ^ 5 * Λ := by positivity
  nlinarith
/-- 由线性关系推出该结论。 -/
theorem castNonnegHr (hC : NumberFieldLogCond_3) (hL : NumberFieldNormFinrankCond) : NumberFieldMvPolyCond_60 := by
  intro F _ _ q r K G H h N j z s₀ n₀ M hr hH hOLeH R
  obtain ⟨hD, hμ, hByEq_30, hΛ, hLamEq_4⟩ := hC F
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hℓ : 0 ≤ logAux_25 F := Real.log_nonneg (by linarith)
  have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hL0Aux : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have hlength : Real.log ((finrank ℚ F : ℝ) + q + 1) ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hLogEqBy_124 : Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) ≤
      logFinrank_3 F * (2 + Real.log ((q : ℝ) + 1)) := by
    have hd1Core : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_natCast_nonneg (finrank ℚ F)]
    have hLogEqBy_23 : 1 + Real.log (finrank ℚ F) ≤ logFinrank_3 F := by
      unfold logFinrank_3
      linarith
    exact (hLamEq_4 q).trans (mul_le_mul_of_nonneg_right hLogEqBy_23 (by linarith))
  have hE := logLePow_68 hr hH hΛ hByEq_30 hLogEqBy_124
  have ho : logFinrank_7 q r F H = 100 * ((q : ℝ) + r) ^ 5 * (H + logFinrank_3 F) := rfl
  rw [← ho] at hE
  have hLogEqMulNonneg_20 : 0 ≤ (q : ℝ) * logAux_25 F := mul_nonneg hq hℓ
  have hMeasurePrimeEqMulNonneg : 0 ≤ (r : ℝ) * logAux_25 F := mul_nonneg (by linarith) hℓ
  have hLogEqMulNonneg_18 : 0 ≤ (r : ℝ) ^ 4 * logAux_25 F := mul_nonneg (by positivity) hℓ
  have hqL : 0 ≤ (q : ℝ) * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := mul_nonneg hq hL0Aux
  have hONonneg_2 : 0 ≤ logFinrank_7 q r F H := by linarith
  have listHeightLog : 0 ≤ h := hONonneg_2.trans hOLeH
  have coeffAux_59 : 0 ≤ (q : ℝ) * h := mul_nonneg hq listHeightLog
  have hQMembership_3 : 0 ≤ (q : ℝ) * logFinrank_7 q r F H := mul_nonneg hq hONonneg_2
  have hLe_64 : 0 ≤ (K : ℝ) * h := mul_nonneg hK listHeightLog
  have depAux_136 : 0 ≤ (K : ℝ) * logFinrank_7 q r F H := mul_nonneg hK hONonneg_2
  obtain ⟨hA0Core, hMatrixEqRhs, -⟩ := hL F (evalInl j G z) (evalInl j G z) R.iffBasicOpen R.iffBasicOpen
  have hY := R.value
  obtain ⟨hs₀, hn₀, hM⟩ := R.const
  obtain ⟨ha, hb, hna⟩ := R.point
  obtain ⟨hβ, hy⟩ := R.unit
  obtain ⟨h4, h5, h6Aux, h8Aux, h9Aux, hu⟩ := R.sizes
  have hφ := R.hInlBound
  have hIsRootEqMemRoots : localHeight (z (.inl 2)) ≤ r * localHeight (z (.inl 2)) :=
    le_mul_of_one_le_left (valueNonneg_7 _) (by linarith)
  have isPrimeMemOrMem : localHeight (z (.inl 0)) ≤ h + logFinrank_7 q r F H := by linarith
  have infinitePlaceAux_44 : (K : ℝ) * localHeight (z (.inl 0)) ≤ K * (h + logFinrank_7 q r F H) :=
      mul_le_mul_of_nonneg_left isPrimeMemOrMem hK
  have hAbvEq : h - logFinrank_7 q r F H ≤ normFinrank (z (.inl 0)) := by linarith
  have hKn : (K : ℝ) * (h - logFinrank_7 q r F H) ≤ K * normFinrank (z (.inl 0)) :=
      mul_le_mul_of_nonneg_left hAbvEq hK
  have hLogEqMulLeMulOfNonnegLeft_4 : (r : ℝ) * localHeight s₀ ≤ r * (2 * logAux_25 F) := mul_le_mul_of_nonneg_left hs₀ (by linarith)
  have b0A : localHeight (z (.inl 0)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have b1A : localHeight (z (.inl 1)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have b2A : localHeight (z (.inl 2)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have b3A : localHeight (z (.inl 3)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have phi2 : localHeight (z (.inl 7)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have b4A : localHeight (z (.inl 4)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have ptLePow : localHeight (z (.inl 5)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have phiA : localHeight (z (.inl 6)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have aclA : localHeight (z (.inl 8)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have reindexFromBlocks : localHeight (z (.inl 9)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  refine ⟨R.rel, R.lead, R.ne, ⟨by linarith, by linarith, by linarith,
      fun i => by linarith [R.coeff i]⟩,
    ⟨hA0Core, by linarith⟩, ⟨isPrimeMemOrMem, by linarith, hAbvEq⟩, ⟨by linarith, by linarith⟩, by
      linarith [R.mvP4], ?_⟩
  rintro (i | i)
  · fin_cases i
    exacts [b0A, b1A, b2A, b3A, b4A, ptLePow, phiA, phi2, aclA, reindexFromBlocks]
  · linarith [hu i]
end Arithmetic.AllDegreesForm.FpDual.Data
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open Arithmetic.AllDegreesForm
/-- 由hcoefHlead推出该结论。 -/
theorem hcoefHleadHcoeffHnorm (hBECore : NumberFieldFractionalIdealCond) (hSR : NumberFieldInfinitePlaceCond) : NumberFieldMvPolyCond_14 :=
  arithAllDegreesForm_38 (finrankFinrankPos_13 finrankBoundValueNonneg)
    (hcoefHlead finrankBoundValueNonneg finrankFinrankPos_5
      (hcoeffHnorm_2 (infinitePlaceMax hBECore (Arithmetic.HomogSquarefreeCond.hySumAddDistrib Arithmetic.F.finrankCastPos_2) finrankBoundValueNonneg)
          finrankBoundValueNonneg
        Arithmetic.HomogSquarefreeCond.finrankSmall Arithmetic.HomogSquarefreeCond.arithAux_47 Arithmetic.HomogSquarefreeCond.castNonnegCoefficientNorm
        Arithmetic.HomogSquarefreeCond.maxHouse_2 Arithmetic.HomogSquarefreeCond.idealSpan_10
            Arithmetic.HomogSquarefreeCond.unfoldFinsumCongr
        (Arithmetic.HomogSquarefreeCond.unfoldMaxEq Arithmetic.HomogSquarefreeCond.arithAux_47))
      (hrLog hBECore finrankBoundValueNonneg finrankFinrankPos_5)
          (arithAux_133 hBECore Arithmetic.F.primeFactorsFactorization finrankBoundValueNonneg finrankFinrankPos_5)
      (logBoundLeMaxLeft hSR finrankBoundValueNonneg) (hnormFractionalIdeal hBECore hSR finrankBoundValueNonneg))
    (castNonnegHr finrankBoundValueNonneg finrankFinrankPos_5)
end Arithmetic.AllDegreesForm.FpDual.Data
end
end

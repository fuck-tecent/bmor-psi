import Conjectures.Goldbach.AlreadSumProduct.GrowthFunctionSizes5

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

/-! 通过雅可比矩阵构造平展坐标。估计局部坐标变换的分子和分母。 -/

/- P.M43986 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.One
open MvPolynomial NumberField APF APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
open Arithmetic.V.WittTaylorExpansion (IsPointAux)
open Arithmetic.submoduleMatrix.Core (BinGauss)
section MatrixDetCarrier
variable {ι S : Type} [CommRing S] {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι)
/-- 用行列式定义 lead。 -/ def lead (i : Fin (n + 1)) : S := (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)).det
/-- 取值为 lead M (Function.update τ i l) i.succ。 -/ def adjugateEqPerm (i : Fin n) (l : ι) : S := lead M (Function.update τ i l) i.succ
end MatrixDetCarrier
/-- 要求存在满足所列约束的 τ。 -/ def AbsValMatrixCond : Prop := ∀ (L ι : Type) [Field L] (w : AbsoluteValue L ℝ) (n : ℕ) (M : Matrix ι (Fin n) L) (τ₀ : Fin n ≃ ι),
  lead M τ₀ (Fin.last n) ≠ 0 → ∃ τ : Fin n ≃ ι, (∀ i, lead M τ i ≠ 0) ∧ ∀ i : Fin n,
    (∀ l, w (adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ)) ∧ ∀ B : ℝ, (∀ l, w (M l i) ≤ B) →
      w (lead M τ i.succ) ≤ 2 ^ n * B * w (lead M τ i.castSucc) ∧
        (IsNonarchimedean w → w (lead M τ i.succ) ≤ B * w (lead M τ i.castSucc))
/-- 要求存在 c 使 c i = 1。 -/ def MatrixLeadCond_2 : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (i : Fin n),
  lead M τ i.castSucc ≠ 0 → ∃ c : Fin n → L, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧
    ∀ l, adjugateEqPerm M τ i l = lead M τ i.castSucc * ∑ j, M l j * c j
/-- 汇集 x、V 等数据。 -/ structure PrimeSubfieldCond (ι : Type) (s s' r' : ℕ) (S : Type) where
  x : ι → S
  V : ι → Fin s → S
  A : ι → Fin s' → S
  ν : ι → Fin r' → S
/-- 由 l 构造 map。 -/ def PrimeSubfieldCond.map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : PrimeSubfieldCond ι s s' r' S) : PrimeSubfieldCond ι s s' r' S' :=
  ⟨fun l => f (z.x l), fun l a => f (z.V l a), fun l a => f (z.A l a), fun l a => f (z.ν l a)⟩
/-- 用商定义 arithmeticRelativeForm。 -/ def arithmeticRelativeForm {σ ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → ℚ) (V : Matrix σ ι ℚ) (A : Matrix (Fin s') ι ℚ)
    (ν : Matrix (Fin r') ι ℚ) : PrimeSubfieldCond ι s s' r' ℚ :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩
/-- 汇集 kind、real 等数据。 -/ structure EtaleCoord (σ : Type) (s s' r : ℕ) where
  kind : Fin 3
  real : Bool
  e : σ ⊕ Fin r → ℤ
  i₀ : σ ⊕ Fin r
  τ : Fin (s + r) ≃ σ ⊕ Fin r
  B : Fin s' → σ ⊕ Fin r
namespace EtaleCoord
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : EtaleCoord σ s s' r) {S : Type} [CommRing S]
  (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' S)
/-- 规定所列各项条件。 -/ def ShiftCond (W : ℕ) : Prop := (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧ (κ.kind = 1 → κ.e κ.i₀ ≠ 0)
/-- 用有限和定义 valuationEqOne_2。 -/ def valuationEqOne_2 (D W : ℕ) : ℕ := ![0, D + 2 * ∑ l, (κ.e l).natAbs, W + ∑ l, (κ.e l).natAbs] κ.kind
/-- 根据输入逐点分情况定义 fmA。 -/ def fmA : Matrix (σ ⊕ Fin r) (Fin (s + r)) S := fun l c =>
  let col := fun l => Fin.append (z.V l) (fun j => if l = .inr j then (1 : S) else 0) c
  if κ.kind = 1 ∧ l ≠ κ.i₀ then κ.e κ.i₀ * col l - κ.e l * col κ.i₀ else col l
/-- 取值为 lead (κ.fmA z) κ.τ i。 -/ def mvPolyAux_31 (i : Fin (s + r + 1)) : S := lead (κ.fmA z) κ.τ i
/-- 用行列式定义 algMap。 -/ def algMap : S := (Matrix.of fun i j => z.A (κ.B i) j).det
/-- 区分条件成立与否，分段定义 radial。 -/ def radial (i : ℕ) : ℤ := if κ.kind = 1 ∧ (κ.τ.symm κ.i₀ : ℕ) < i then 1 else 0
/-- 按构造子分别给出 evalE2 的值。 -/ def evalE2 : LeadCarrier (σ ⊕ Fin r) r' r → S × S × ℤ × ℤ
  | .inl (.inl (.inl none)) => (1, 1, 1, 0)
  | .inl (.inl (.inl (some l))) => (z.x l, 1, -κ.e l, 0)
  | .inl (.inl (.inr l)) => (1, z.x l, κ.e l + if κ.kind = 2 then 1 else 0, 0)
  | .inl (.inr (none, .inl _)) => (0, 1, 0, 0)
  | .inl (.inr (some l, .inl a)) => ((if κ.kind = 1 then (κ.e κ.i₀ : S) else 1) *
      lead (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a))
        (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _), κ.algMap z, 0, 1)
  | .inl (.inr (none, .inr j)) => (if κ.kind = 1 then adjugateEqPerm (κ.fmA z) κ.τ (j.natAdd s) κ.i₀ else 0,
      κ.mvPolyAux_31 z (j.natAdd s).succ, 1 - κ.radial (s + j + 1), 0)
  | .inl (.inr (some l, .inr j)) => (if κ.kind = 1 ∧ l = κ.i₀ then 0 else adjugateEqPerm (κ.fmA z) κ.τ (j.natAdd s) l,
      κ.mvPolyAux_31 z (j.natAdd s).succ, κ.radial (s + j) - κ.radial (s + j + 1), 0)
  | .inr none => (1, 1, 0, 1)
  | .inr (some j) => (κ.mvPolyAux_31 z (j.natAdd s).succ, (if κ.real then 2 ^ (s + r) else 1) * κ.mvPolyAux_31 z (j.natAdd s).castSucc,
      κ.radial (s + j + 1) - κ.radial (s + j), 0)
/-- 用有限积定义 mvP4。 -/ def mvP4 (D W l' : ℕ) : S × S × ℤ × ℤ :=
  ((∏ l, z.x l) ^ D * κ.mvPolyAux_31 z (Fin.last _) ^ l', κ.mvPolyAux_31 z ⟨s, by omega⟩ ^ l',
    l' * (κ.radial (s + r) - κ.radial s) - κ.valuationEqOne_2 D W, -(card (σ ⊕ Fin r) * (D + 1) : ℕ))
/-- 规定 κ.ShiftCond W 等条件。 -/ def Regular (W : ℕ) : Prop := κ.ShiftCond W ∧ IsUnit (κ.algMap z) ∧ ∀ i, IsUnit (κ.mvPolyAux_31 z i)
end EtaleCoord
/-- 用幂定义 adjIdeal。 -/ def adjIdeal (u : Bool × Bool → ℚˣ) (b : Bool) (y : ℚ × ℚ × ℤ × ℤ) : ℚ :=
  y.1 / y.2.1 * (u (false, b) : ℚ) ^ y.2.2.1 * (u (true, b) : ℚ) ^ y.2.2.2
/-- 规定所列各项理想条件。 -/ def NumFieldMatrixCond_4 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r r' s K k D W l' : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (ε : Fin s ≃ σ)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (J Λ : ℝ), 0 < r → s + r ≤ K → 0 < k → l' ≤ D → D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤ l' → 𝓛.RelativeAt x V A →
  𝓛.SubEqCases x A ν Λ → (8 * (K + 1) * (W + 1) ^ 2 : ℕ) * (1 + Λ) ≤ J → ∑ l, Height.logHeight₁ (x l) ≤ K * J →
  FinitePlaceInfinitePlaceCond x V (J / k) → let z := arithmeticRelativeForm ε x V A ν
  ∃ (u : Bool × Bool → ℚˣ) (infPlace : InfinitePlace ℚ → EtaleCoord σ s 𝓛.s r) (κ₁ : FinitePlace ℚ → EtaleCoord σ s 𝓛.s r),
    (∀ b, AbcStatement.ht (u b : ℚ) ≤ (4 * K + 1) * J) ∧ (∀ κ ∈ Set.range infPlace ∪ Set.range κ₁, κ.Regular z W) ∧
    (∀ (w : InfinitePlace ℚ) i, w (adjIdeal u (infPlace w).real ((infPlace w).evalE2 z i)) ≤ 1) ∧
    (∀ (w : FinitePlace ℚ) i, w (adjIdeal u (κ₁ w).real ((κ₁ w).evalE2 z i)) ≤ 1) ∧
    J ≤ infinitePlaceMult_2 (fun κ : EtaleCoord σ s 𝓛.s r => adjIdeal u κ.real (κ.mvP4 z D W l')) infPlace κ₁
/-- 汇集 ε、name 等数据。 -/ structure NameKind (σ : Type) (s s' r r' : ℕ) (Φ ψ : Type) where
  ε : Fin s ≃ σ
  name : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' (Option Φ)
  span : σ → Fin s' ⊕ Fin r'
  chartA : ψ → EtaleCoord σ s s' r
  classes : WittVectorData Φ (Bool × Bool) ψ (LeadCarrier (σ ⊕ Fin r) r' r)
/-- 规定所列各项积条件。 -/ def IdealSpanCond {Φ S : Type} [CommRing S] (v : Φ → S) (b : Bool) (μ : Option (Φ × (Bool × Bool → ℤ))) (y : S × S × ℤ × ℤ) :
    Prop := μ.elim (y.1 = 0) fun μ =>
  y.2.1 * v μ.1 = y.1 ∧ μ.2 = Pi.single (false, b) y.2.2.1 + Pi.single (true, b) y.2.2.2
/-- 规定所列各项总次数条件。 -/ def NameKind.MatPosBits {σ Φ ψ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r r' : ℕ} (𝓛 : IsAlgClosedCharZeroCond_2 σ r)
    (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (δ D W l' : ℕ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S) (v : Φ → S) : Prop :=
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l, derivationAux_2 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  ((∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, derivationAux_2 c z.x (𝓛.ρ i) = 0 ∧ (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) ∧
    IsUnit (eval z.x (matrixDependent fun i => subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, derivationAux_2 c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else derivationAux_2 c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det) ∧
  ((∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧ (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, derivationAux_2 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det) ∧
  ∀ f, (𝒩.chartA f).Regular z W ∧ IdealSpanCond v (𝒩.chartA f).real (some (𝒩.classes.β f)) ((𝒩.chartA f).mvP4 z D W l') ∧
    ∀ i, IdealSpanCond v (𝒩.chartA f).real (𝒩.classes.z f i) ((𝒩.chartA f).evalE2 z i)
/-- 规定 InjectiveAlgeCond 的适用条件。 -/ def ModelIdealCond_8 : Prop := ∀ (σ γ Φ ψ : Type) [Fintype σ] [DecidableEq σ] (s r r' K δ l y l' : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 σ r)
  (𝓜 : BinGauss γ 𝓛.s Φ Unit) (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (j : 𝓛.γ → γ) (I : Ideal (MvPolynomial γ ℤ)),
  let D := l + 10 * K + 10
  let W := K * 2 ^ l * D
  0 < r → s + r ≤ K → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → l' + (r - 1) * (D + 1) = r * (l - y - 4) →
  (∀ (S : Type) [CommRing S] (c : γ → S) T Θ (v : Φ → S), AevalCond_2 I c → IsPointAux 𝓜 c T Θ v →
    𝒩.MatPosBits 𝓛 δ D W l' (c ∘ j) T v) →
  ∀ (p : ℕ) [Fact p.Prime], W < p → ∀ c, AevalCond_2 I c → InjectiveAlgeCond 𝓜 𝒩.classes p (2 ^ l + 1) c (20 * K * W)
/-- 规定所列各项高度条件。 -/ def NumFieldMatrixCond_26 (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' δ g D W l' : ℕ)
  (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (Λ : ℝ),
  0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤ a ^ 3 → 𝓛.CardAbs g → card γ' ≤ g → (∀ k, AbcStatement.ht (c' k) ≤ Λ) →
  (∀ i, (subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → 𝓛.RelativeAt x V A → 𝓛.SubEqCases x A ν Λ →
  (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) →
  (MvPolyAevalCond_2 (G g) (G g * (𝓛.height + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : BinGauss γ 𝓛.s Φ Unit) (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → ℚ) (j : 𝓛.γ → γ) (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (ϑ : ℚ) (v : Φ → ℚ), IsAdmissible (G g) 𝓜 I ∧ 𝒩.classes.CardAbs (G g) ∧
    AevalCond_2 I c ∧ (∀ k, AbcStatement.ht (c k) ≤ G g * (𝓛.height + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), AevalCond_2 I c'' → IsPointAux 𝓜 c'' T Θ v' →
      𝒩.MatPosBits 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    IsPointAux 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧ (∀ f, AbcStatement.ht (v f) ≤ G g * (𝓛.height + Λ + ∑ l, AbcStatement.ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = arithmeticRelativeForm ε x V A ν ∧
    ∀ κ : EtaleCoord σ s 𝓛.s r, κ.Regular (arithmeticRelativeForm ε x V A ν) W → κ ∈ Set.range 𝒩.chartA
/-- 规定给定约束下非零消失多项式的存在性。 -/ def SubmodMatrixCoreCond : Prop := ∀ (s e m : ℕ) (J : ℝ) (t : Fin s → ℚ), 0 ≤ J →
  MvPolyAevalCond_2 e (J / ((m * (e + 1) ^ s : ℕ) + 1)) t → submoduleMatrix.Core.ValSMon e m J t
/-- 规定条件 NumFieldMatrixCond_4。 -/ def ArithRelativeFormCond_5 : Prop := AbsValMatrixCond → MatrixLeadCond_2 → NumFieldMatrixCond_4
/-- 规定条件 ModelIdealCond_8。 -/ def EtaleCoordinatesCond_6 : Prop :=
  UniformlyEncardCond.PrimeCharPCond_2 → MatrixLeadCond_2 → PrimeCharPCond_24 → PrimeCharPCond_9 → PrimeCharPCond_7 → ModelIdealCond_8
/-- 规定条件 NumFieldMatrixCond_26 a G'。 -/ def ArithRelativeFormCond : Prop := MvPolyBddDegreeCond → MonotoneCondCond → ∀ a G G', SubIffFam.MatIsSymmCases a G G' → NumFieldMvPolyCond_7 a G → NumFieldMatrixCond_26 a G'
/-- 规定条件 NumFieldCardCond a G'。 -/ def ArithRelativeFormCond_7 : Prop := MonotoneCondCond → NumFieldMatrixCond_4 → ModelIdealCond_8 → ∀ a G G', SubIffFam.MatIsSymmCases a G G' → NumFieldMatrixCond_26 a G →
  ModelIsAdmissibleCond_2 a G → NumFieldCardCond a G'
/-- 规定条件 NumFieldRelativeInequalityAt。 -/ def ArithRelativeFormCond_3 : Prop := MonotoneCondCond → SubmodMatrixCoreCond → (∀ a, NumFieldCardCond a (arithmeticAux a)^[9 ^ 8]) → NumFieldRelativeInequalityAt
end Arithmetic.One
end
end

/- P.M93299 -/
section
namespace Arithmetic.One
open Matrix
section
variable {L ι : Type} [Field L] {n : ℕ} (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (i : Fin n)
/-- 证明 ∑ b : Fin m, f (b.castLE h) = ∑ j, f j。 -/ theorem castLEEqSum {m : ℕ} (h : m ≤ n) (f : Fin n → L) (hf : ∀ j : Fin n, m ≤ j → f j = 0) :
    ∑ b : Fin m, f (b.castLE h) = ∑ j, f j :=
  Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _
    (fun j hj => hf j (not_lt.1 fun hl => hj ⟨⟨j, hl⟩, rfl⟩)) fun _ => rfl
/-- 给出 adjugateEqPerm M τ i l 的等价表达式。 -/ theorem evalEq_15 {c : Fin n → L} (h₁ : c i = 1) (h₂ : ∀ j, i < j → c j = 0) (h₃ : ∀ a < i, ∑ j, M (τ a) j * c j = 0) (l : ι) :
    adjugateEqPerm M τ i l = lead M τ i.castSucc * ∑ j, M l j * c j := by
  let P : Matrix (Fin (i + 1)) (Fin (i + 1)) L := M.submatrix (Function.update τ i l ∘ Fin.castLE i.2) (Fin.castLE i.2)
  have key := det_updateCol_sum P (Fin.last i) fun b => c (b.castLE i.2)
  have row : ∀ a : Fin i, Function.update τ i l (Fin.castLE i.2 a.castSucc) = τ (Fin.castLE i.2.le a) := fun a =>
    Function.update_of_ne (Fin.ne_of_val_ne a.2.ne) _ _
  have col : ∀ a, ∑ b, c (Fin.castLE i.2 b) • P a b = ∑ j, M (Function.update τ i l (Fin.castLE i.2 a)) j * c j := fun a => by
    rw [← castLEEqSum i.2 _ fun j hj => by rw [h₂ j hj, mul_zero]]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [show c (Fin.castLE i.2 (Fin.last i)) = 1 from h₁, one_smul, det_succ_column _ (Fin.last _), Fin.sum_univ_castSucc,
    Finset.sum_eq_zero fun a _ => by rw [updateCol_self, col, row, h₃ _ a.2, mul_zero, zero_mul], zero_add, updateCol_self,
    col, show Fin.castLE i.2 (Fin.last i) = i from rfl, Function.update_self, Even.neg_one_pow ⟨_, rfl⟩, one_mul,
    Fin.succAbove_last] at key
  refine key.symm.trans ((mul_comm _ _).trans (congrArg (· * _) (congrArg det ?_)))
  ext a b
  rw [submatrix_apply, updateCol_ne (Fin.castSucc_lt_last b).ne]
  exact congrArg (M · _) (row a)
/-- 给出 adjugateEqPerm M τ i (τ i) 的等价表达式。 -/ theorem leadEq_4 : adjugateEqPerm M τ i (τ i) = lead M τ i.succ := by rw [adjugateEqPerm, Function.update_eq_self]
/-- 选取 c 使 c i = 1。 -/ theorem sumEq_31 (h : lead M τ i.castSucc ≠ 0) :
    ∃ c : Fin n → L, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧ ∀ a < i, ∑ j, M (τ a) j * c j = 0 := by
  let N : Matrix (Fin i) (Fin i) L := M.submatrix (τ ∘ Fin.castLE i.2.le) (Fin.castLE i.2.le)
  obtain ⟨d, hd⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 (Ne.isUnit h))
    fun a => -M (τ (a.castLE i.2.le)) i
  refine ⟨fun j => (if h : j < i then d ⟨j, h⟩ else 0) + if j = i then 1 else 0, by simp,
    fun j hj => by simp [hj.ne', hj.not_gt], fun a ha => ?_⟩
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← castLEEqSum i.2.le _ fun j hj => by rw [dif_neg (show ¬ j < i from not_lt.2 hj), mul_zero], add_eq_zero_iff_eq_neg]
  exact (Finset.sum_congr rfl fun b _ => by rw [dif_pos (show Fin.castLE i.2.le b < i from b.2)]; rfl).trans (congrFun hd ⟨a, ha⟩)
end
/-- 证明条件 MatrixLeadCond_2。 -/ theorem sumEqEvalEq : MatrixLeadCond_2 := fun _ _ _ _ M τ i h =>
  let ⟨c, h₁, h₂, h₃⟩ := sumEq_31 M τ i h
  ⟨c, h₁, h₂, evalEq_15 M τ i h₁ h₂ h₃⟩
/-- 证明条件 AbsValMatrixCond。 -/ theorem aEqEmpty : AbsValMatrixCond := by
  classical
  intro L ι _ w n M τ₀ h₀
  have := Finite.of_equiv _ τ₀
  have : Nonempty (Fin n ≃ ι) := ⟨τ₀⟩
  obtain ⟨τ, hτ⟩ := Finite.exists_max fun τ : Fin n ≃ ι => toLex fun i : Fin n => w (lead M τ i.succ)
  have congr : ∀ (τ τ' : Fin n → ι) (i : Fin (n + 1)), (∀ a : Fin n, (a : ℕ) < i → τ a = τ' a) → lead M τ i = lead M τ' i :=
    fun τ τ' i h => congrArg (fun f => (M.submatrix f _).det) (funext fun a => h _ a.2)
  have mLeN_3 : ∀ i a : Fin n, i ≤ a → w (adjugateEqPerm M τ i (τ a)) ≤ w (lead M τ i.succ) := fun i a hia => by
    have low : ∀ b < i, ((Equiv.swap i a).trans τ) b = τ b := fun b hb => by
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hb.ne (hb.trans_le hia).ne]
    refine not_lt.1 fun hlt => (hτ ((Equiv.swap i a).trans τ)).not_gt ⟨i, fun j hj => congrArg w
      (congr _ _ _ fun b hb => (low b (lt_of_le_of_lt (Nat.le_of_lt_succ hb) hj)).symm), hlt.trans_eq (congrArg w ?_)⟩
    refine congr _ _ _ fun b hb => ?_
    rcases (show b ≤ i from Nat.le_of_lt_succ hb).eq_or_lt with rfl | hb
    · rw [Function.update_self, Equiv.trans_apply, Equiv.swap_apply_left]
    · rw [Function.update_of_ne hb.ne, low b hb]
  have step : ∀ i : Fin n, lead M τ i.castSucc ≠ 0 → lead M τ i.succ ≠ 0 ∧ ∀ l, w (adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ) := by
    intro i h
    obtain ⟨c, h₁, h₂, h₃⟩ := sumEq_31 M τ i h
    have le : ∀ l, w (adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ) := fun l => by
      obtain ⟨a, rfl⟩ := τ.surjective l
      rcases lt_or_ge a i with ha | ha
      · rw [evalEq_15 M τ i h₁ h₂ h₃, h₃ a ha, mul_zero, map_zero]
        exact w.nonneg _
      · exact mLeN_3 i a ha
    refine ⟨fun e => one_ne_zero (h₁.symm.trans (congrFun (eq_zero_of_mulVec_eq_zero h₀ (v := c) (funext fun a => ?_)) i)), le⟩
    have := le (τ₀ a)
    rw [e, map_zero, evalEq_15 M τ i h₁ h₂ h₃] at this
    exact (mul_eq_zero.1 (w.eq_zero.1 (le_antisymm this (w.nonneg _)))).resolve_left h
  have ne : ∀ i, lead M τ i ≠ 0 := Fin.induction (det_fin_zero.trans_ne one_ne_zero) fun i h => (step i h).1
  refine ⟨τ, ne, fun i => ⟨(step i (ne _)).2, fun B hB => ?_⟩⟩
  have red : ∀ j : ℕ, j ≤ i → ∃ c : Fin n → L, c i = 1 ∧ (∀ k, i < k → c k = 0) ∧
      (∀ a : Fin n, (a : ℕ) < j → ∑ k, M (τ a) k * c k = 0) ∧ ∀ l, w (∑ k, M l k * c k) ≤ 2 ^ j * B ∧
        (IsNonarchimedean w → w (∑ k, M l k * c k) ≤ B) := by
    intro j
    induction j with
    | zero =>
      exact fun _ => ⟨Pi.single i 1, by simp, fun k hk => by simp [hk.ne'], fun _ h => absurd h (Nat.not_lt_zero _),
        fun l => by simp [Pi.single_apply, hB l]⟩
    | succ j ih =>
      intro hj
      obtain ⟨c, h₁, h₂, h₃, h₄⟩ := ih (by omega)
      let j' : Fin n := ⟨j, by omega⟩
      obtain ⟨d, d₁, d₂, d₃⟩ := sumEq_31 M τ j' (ne _)
      have hd := evalEq_15 M τ j' d₁ d₂ d₃
      have e : ∀ l, ∑ k, M l k * (c k - (∑ k, M (τ j') k * c k) * (lead M τ j'.castSucc / lead M τ j'.succ) * d k) =
          ∑ k, M l k * c k + -((∑ k, M (τ j') k * c k) * (adjugateEqPerm M τ j' l / lead M τ j'.succ)) := fun l => by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (M l _), ← Finset.mul_sum, hd]
        ring
      have b : ∀ l, w (-((∑ k, M (τ j') k * c k) * (adjugateEqPerm M τ j' l / lead M τ j'.succ))) ≤ w (∑ k, M (τ j') k * c k) :=
        fun l => by
          rw [w.map_neg, map_mul, map_div₀]
          exact mul_le_of_le_one_right (w.nonneg _) (div_le_one_of_le₀ ((step j' (ne _)).2 l) (w.nonneg _))
      refine ⟨fun k => c k - (∑ k, M (τ j') k * c k) * (lead M τ j'.castSucc / lead M τ j'.succ) * d k,
        by simp only [h₁, d₂ i hj, mul_zero, sub_zero],
        fun k hk => by simp only [h₂ k hk, d₂ k (lt_trans hj hk), mul_zero, sub_zero], fun a ha => ?_, fun l => ?_⟩
      · rw [e]
        rcases (show a ≤ j' from Nat.le_of_lt_succ ha).eq_or_lt with rfl | ha
        · rw [leadEq_4, div_self (ne _), mul_one, add_neg_cancel]
        · rw [h₃ a ha, hd, d₃ a ha, mul_zero, zero_div, mul_zero, neg_zero, add_zero]
      · rw [e, pow_succ]
        exact ⟨(w.add_le _ _).trans (by linarith [(h₄ l).1, (h₄ (τ j')).1, b l]),
          fun hw => (hw _ _).trans (max_le ((h₄ l).2 hw) ((b l).trans ((h₄ _).2 hw)))⟩
  obtain ⟨c, h₁, h₂, h₃, h₄⟩ := red i le_rfl
  rw [← leadEq_4, evalEq_15 M τ i h₁ h₂ h₃, map_mul, mul_comm]
  exact ⟨mul_le_mul_of_nonneg_right ((h₄ _).1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two i.2.le)
    ((w.nonneg _).trans (hB (τ i))))) (w.nonneg _), fun hw => mul_le_mul_of_nonneg_right ((h₄ _).2 hw) (w.nonneg _)⟩
open MvPolynomial in
/-- 证明条件 SubmodMatrixCoreCond。 -/ theorem expSymConstantZero : SubmodMatrixCoreCond := by
  classical
  rintro s e m J t hJA ⟨H, H0, hd, hc, expSym_6⟩
  have constZeroA : 0 ≤ J / ((m * (e + 1) ^ s : ℕ) + 1) := by positivity
  obtain ⟨N, x, inlInr_2, hx, -, hl, -⟩ := submoduleMatrix.IntegerPointTransfer.mvPolyNumUniv H.support (fun a => H.coeff a) _
    (fun a => by simpa [AbcStatement.ht] using hc a) constZeroA
  let P : MvPolynomial (Fin s) ℤ := ∑ a : H.support, monomial a.1 (x a)
  have hP : P.map (Int.castRingHom ℚ) = C (N : ℚ) * H := by
    conv_rhs => rw [H.as_sum, Finset.mul_sum, ← Finset.sum_coe_sort]
    simp only [P, map_sum, map_monomial, C_mul_monomial, eq_intCast, hx]
  have hRBound_3 : (N : ℚ) ≠ 0 := Int.cast_ne_zero.2 inlInr_2.ne'
  have co : ∀ a, (P.coeff a : ℚ) = N * H.coeff a := fun a => by rw [← coeff_C_mul, ← hP, coeff_map, eq_intCast]
  have supp : P.support = H.support := by
    ext a
    rw [mem_support_iff, mem_support_iff, ← Int.cast_ne_zero (α := ℚ), co, mul_ne_zero_iff_left hRBound_3]
  have derivationSubmod : P.totalDegree ≤ e := by rwa [totalDegree, supp]
  refine ⟨P, fun h => H0 (support_eq_empty.1 (by rw [← supp, h, support_zero])), ⟨derivationSubmod, fun a => ?_⟩, ?_⟩
  · by_cases ha : a ∈ H.support
    · have card : (Fintype.card H.support : ℝ) ≤ ((e + 1) ^ s : ℕ) := by
        rw [Fintype.card_coe, ← supp]
        exact Nat.cast_le.2 (submoduleMatrix.NumberFieldSide.OneLePowIffForallCongrRightTheory.supportLeTotalDegree derivationSubmod)
      rw [show P.coeff a = x ⟨a, ha⟩ from Int.cast_injective ((co a).trans (hx ⟨a, ha⟩).symm)]
      refine (mul_le_mul_of_nonneg_left ((hl _).trans (mul_le_mul_of_nonneg_right card constZeroA)) m.cast_nonneg).trans ?_
      rw [← mul_assoc, ← Nat.cast_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    · rw [notMem_support_iff.1 (supp ▸ ha)]
      simpa [intHt] using hJA
  · rw [aeval_def, eval₂_eq_eval_map, show algebraMap ℤ ℚ = Int.castRingHom ℚ from rfl, hP, map_mul, expSym_6, mul_zero]
end Arithmetic.One
end

/- P.M87488 -/
section
noncomputable section
namespace Arithmetic.One
open MvPolynomial APF APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.V.UniformlyEncardCond
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Arithmetic.V.WittTaylorExpansion (IsPointAux)
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (mvPolyWittVector)
open APF.ResGeo (PFC)
section CharZeroDerivationCond
variable {γ ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
/-- 给出 f (derivationAux_2 c x P) 的等价表达式。 -/ theorem wittVectorEqDerivation (c : γ → S) (x : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) : f (derivationAux_2 c x P) = derivationAux_2 (f ∘ c) (f ∘ x) P :=
  RingHom.congr_fun (derivationEq_2 f c x) P
/-- 给出 eval₂ f x (subst c P) 的等价表达式。 -/ theorem evalEqZero_26 (c : γ → S) (x : ι → S') (P : MvPolynomial (γ ⊕ ι) ℤ) : eval₂ f x (subst c P) = derivationAux_2 (f ∘ c) x P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [eq_intCast C a, subst, map_intCast, map_intCast, ← coe_eval₂Hom, map_intCast]
  | add P Q hP hQ => simp only [subst, map_add, eval₂_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul, eval₂_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [derivationAux_2]
/-- 归纳得 (subst c P).map f = subst (f ∘ c) P。 -/ theorem unfoldMvPolyGt (c : γ → S) (P : MvPolynomial (γ ⊕ ι) ℤ) : (subst c P).map f = subst (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul] at *
    rw [hP]
    rcases v with v | v <;> simp
/-- 给出 pderiv l (subst c P) 的等价表达式。 -/ theorem pderivEqAeval_2 (c : γ → S) (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) : pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul, map_add, Derivation.leibniz, smul_eq_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [pderiv_X, Pi.single_apply, apply_ite (aeval _)]
/-- 将左端的代入值写成右端的行列式。 -/ theorem evalEqMatrix_3 {σ ν : Type} [Fintype ν] [DecidableEq ν] (c : γ → S) (x : σ ⊕ ν → S')
    (ρ : ν → MvPolynomial (γ ⊕ σ ⊕ ν) ℤ) : eval₂ f x (matrixDependent fun i => subst c (ρ i)) =
      (Matrix.of fun i j => derivationAux_2 (f ∘ c) x (pderiv (.inr (.inr j)) (ρ i))).det := by
  rw [matrixDependent, ← coe_eval₂Hom, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => (congrArg (eval₂ f x) (pderivEqAeval_2 c _ _)).trans (evalEqZero_26 f c x _))
/-- 证明条件 IsPointAux。 -/ theorem isPointGt {Φ : Type} {s : ℕ} {𝓜 : BinGauss γ s Φ Unit} {c : γ → S} {T : Fin s → S} {Θ : S} {v : Φ → S}
    (h : IsPointAux 𝓜 c T Θ v) : IsPointAux 𝓜 (f ∘ c) (f ∘ T) (f Θ) (f ∘ v) := by
  have root : ∀ a, f (evalDerivation c T Θ a) = evalDerivation (f ∘ c) (f ∘ T) (f Θ) a := fun a => by
    rw [evalDerivation, Polynomial.hom_eval₂, derivationEq_2]
    rfl
  exact ⟨wittVectorEqDerivation f c T _ ▸ h.1.map f, by rw [← root, h.2.1, map_zero],
    fun g => by rw [← root, ← h.2.2, map_mul, wittVectorEqDerivation]; rfl⟩
/-- 证明条件 AevalCond_2 I (f ∘ c)。 -/ theorem wittVectorGt {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (h : AevalCond_2 I c) : AevalCond_2 I (f ∘ c) := fun g hg => by
  have := congrArg f.toIntAlgHom (h g hg)
  rwa [map_zero, comp_aeval_apply] at this
/-- 化简左端为 derivationAux_2 c (x ∘ .inl) R。 -/ theorem derivationEq_8 {σ ν : Type} (c : γ → S) (x : σ ⊕ ν → S) (R : MvPolynomial (γ ⊕ σ) ℤ) :
    derivationAux_2 c x (rename (Sum.map id .inl) R) = derivationAux_2 c (x ∘ .inl) R := by
  rw [derivationAux_2, coe_eval₂Hom, eval₂_rename]
  exact congrArg (eval₂ _ · R) (funext fun v => by rcases v with v | v <;> rfl)
/-- 给出有限和的等价表达式。 -/ theorem derivationEq_13 {σ ν : Type} [Fintype σ] [Fintype ν] (c : γ → S) (x w : σ ⊕ ν → S) (R : MvPolynomial (γ ⊕ σ) ℤ) :
    ∑ l, derivationAux_2 c x (pderiv (.inr l) (rename (Sum.map id .inl) R)) * w l =
      ∑ l, derivationAux_2 c (x ∘ .inl) (pderiv (.inr l) R) * w (.inl l) := by
  classical
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (f := fun l : ν => _) fun l _ => ?_, add_zero]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [← derivationEq_8, ← pderiv_rename (Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩)]
    rfl
  · rw [pderiv_eq_zero_of_notMem_vars fun h => ?_, map_zero, zero_mul]
    obtain ⟨_ | _, -, e⟩ := mem_vars_rename _ _ h <;> cases e
/-- 给出 y.2.1 * μ.elim 0 (wittVector_13 v u) 的等价表达式。 -/ theorem IdealSpanCond.spec {Φ : Type} {v : Φ → S} {b : Bool} {μ : Option (Φ × (Bool × Bool → ℤ))} {y : S × S × ℤ × ℤ}
    (h : IdealSpanCond v b μ y) (u : Bool × Bool → Sˣ) :
    y.2.1 * μ.elim 0 (wittVector_13 v u) = y.1 * (u (false, b) ^ y.2.2.1 * u (true, b) ^ y.2.2.2 : Sˣ) := by
  have one : ∀ i (a : ℤ), ∏ j, u j ^ (Pi.single i a : Bool × Bool → ℤ) j = u i ^ a := fun i a => by
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero]) (by simp), Pi.single_eq_same]
  rcases μ with _ | μ
  · rw [show y.1 = 0 from h, zero_mul]
    exact mul_zero _
  · simp only [Option.elim, wittVector_13, h.2, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, one, ← mul_assoc, h.1]
/-- 给出 f (μ.elim 0 (wittVector_13 v u)) 的等价表达式。 -/ theorem elimEq_4 {Φ η : Type} [Fintype η] (v : Φ → S) (u : η → Sˣ) (μ : Option (Φ × (η → ℤ))) :
    f (μ.elim 0 (wittVector_13 v u)) = μ.elim 0 (wittVector_13 (f ∘ v) fun j => Units.map (f : S →* S') (u j)) := by
  rcases μ with _ | μ
  · exact map_zero f
  · simp only [Option.elim, wittVector_13, map_mul, ← map_zpow, ← map_prod, Units.coe_map, MonoidHom.coe_coe, Function.comp]
/-- 给出 P 0 * ∏ j, π j 的等价表达式。 -/ theorem telescope : ∀ {r : ℕ} (P : Fin (r + 1) → S) (π : Fin r → S), (∀ j, P j.castSucc * π j = P j.succ) →
    P 0 * ∏ j, π j = P (Fin.last r)
  | 0, P, _, _ => by simp
  | r + 1, P, π, h => by
    rw [Fin.prod_univ_castSucc, ← mul_assoc, show P 0 = (P ∘ Fin.castSucc) 0 from rfl,
      telescope (P ∘ Fin.castSucc) (fun j => π j.castSucc) fun j => h j.castSucc]
    exact h (Fin.last r)
end CharZeroDerivationCond
/-- 选取满足所列约束的 R'。 -/ theorem wittVectorEq_14 (hS : PrimeCharPCond_2) {p : ℕ} [Fact p.Prime] {K ζ : Type} [Field K] [CharP K p] {n : ℕ} {k : ℝ} (a : ζ → ℤ)
    {R : psIdl K fun _ : ζ => n} (hR : R ∈ smDep p _ K 1 k) : ∃ R' ∈ smDep p (fun _ : ζ => n) K 1 k,
      ∀ (S : Type) [CommRing S] [Algebra K S] (z : Pt p ζ S), ev K _ z R' = ev K _ (fun i => (a i : WittVector p S) * z i) R := by
  obtain ⟨-, -, -, gen, int, -, mul, sub⟩ := hS p K n ζ _ (aevalId p (fun _ : ζ => n) K)
  obtain ⟨R', h₁, h₂⟩ := sub ζ (fun i => (a i : WittVector p _) * aevalId p (fun _ : ζ => n) K i) 1 k
    (fun i => mul 0 1 _ _ (by simpa using int (a i)) (by simpa using gen i)) ⟨R, hR, rfl⟩
  refine ⟨R', by simpa using h₁, fun S _ _ z => ?_⟩
  rw [show R' = ev K _ (fun i => (a i : WittVector p _) * aevalId p (fun _ : ζ => n) K i) R from (depEqQ R').symm.trans h₂, sfE]
  refine congrArg (aeval · R) (funext fun v => ?_)
  have e : WittVector.truncate n (WittVector.map (ev K (fun _ : ζ => n) z : (psIdl K fun _ : ζ => n) →+* S)
      (aevalId p (fun _ : ζ => n) K v.1.1)) =
      WittVector.truncate n (z v.1.1) := TruncatedWittVector.ext fun j => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, aevalId, WittVector.coeff_mk, dif_pos j.2]
    exact aeval_X _ _
  refine (WittVector.coeff_truncate _ ⟨_, v.2⟩).symm.trans (Eq.trans ?_ (WittVector.coeff_truncate _ ⟨_, v.2⟩))
  rw [Pt.map, map_mul, map_intCast, map_mul, map_mul, e]
section FieldOfModuli
variable {σ L : Type} [Fintype σ] [DecidableEq σ] [Field L] {s s' r r' : ℕ}
/-- 证明 w = 0。 -/ theorem uEqZero_2 {γ : Type} {c : γ → L} {x w : σ ⊕ Fin r → L} {ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ}
    (hJA : IsUnit (eval x (matrixDependent fun i => subst c (ρ i)))) (h₀ : ∀ i, w (.inl i) = 0)
    (h : ∀ i, ∑ l, derivationAux_2 c x (pderiv (.inr l) (ρ i)) * w l = 0) : w = 0 := by
  have := Matrix.eq_zero_of_mulVec_eq_zero ((evalEqMatrix_3 (RingHom.id L) c x ρ).symm.trans_ne hJA.ne_zero)
    (v := fun j => w (.inr j))
    (funext fun i => by simpa [Fintype.sum_sum_type, h₀, Matrix.mulVec, dotProduct] using h i)
  exact funext fun l => l.rec h₀ (congrFun this)
/-- 选取满足所列约束的 b。 -/ theorem combEq {A : σ → Fin s' → L} {ν : σ → Fin r' → L} {span : σ → Fin s' ⊕ Fin r'}
    (h : IsUnit (Matrix.of fun i j => Sum.elim (A i) (ν i) (span j)).det) (y : σ → L) :
    ∃ (b : Fin s' → L) (b' : Fin r' → L), ∀ i, y i = ∑ k, A i k * b k + ∑ a, ν i a * b' a := by
  classical
  obtain ⟨d, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h) y
  refine ⟨fun k => ∑ j with span j = .inl k, d j, fun a => ∑ j with span j = .inr a, d j, fun i => ?_⟩
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_fiberwise _ span, Fintype.sum_sum_type]
  simp only [Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun j hj => ?_ <;>
    rw [Matrix.of_apply, (Finset.mem_filter.1 hj).2] <;> rfl
/-- 证明条件 IsAdaptedBasis。 -/ theorem inlGtElim (κ : EtaleCoord σ s s' r) (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' L) {W : ℕ} (hκ : κ.Regular z W) (u lam : Lˣ)
    (E : LeadCarrier (σ ⊕ Fin r) r' r → L) {e₀ : L} (he : e₀ = if κ.kind = 1 then (κ.e κ.i₀ : L) else 1) (he₀ : e₀ ≠ 0)
    (hE : ∀ i, (κ.evalE2 z i).2.1 * E i = (κ.evalE2 z i).1 * (u ^ (κ.evalE2 z i).2.2.1 * lam ^ (κ.evalE2 z i).2.2.2 : Lˣ))
    (hV : ∀ a, ∃ (b : Fin s' → L) (b' : Fin r' → L), ∀ l, z.V l a = ∑ k, z.A l k * b k + ∑ a, z.ν l a * b' a) :
    IsAdaptedBasis z.A z.ν (fun l a => (E (.inl (.inr (some l, a))) + κ.e l * E (.inl (.inr (none, a))) / u) / e₀)
      fun o => o.elim 1 (fun _ => if κ.real then 2 ^ (s + r) else 1) * E (.inr o) := by
  have u0 := u.ne_zero
  refine ⟨fun a => ?_, fun j => ?_⟩
  · let M : Matrix (σ ⊕ Fin r) (Fin (s' + 1)) L := Matrix.of fun l' => Fin.snoc (α := fun _ => L) (z.A l') (z.ν l' a)
    have base : lead M (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B κ.i₀) (Fin.last s').castSucc = κ.algMap z :=
      congrArg Matrix.det (Matrix.ext fun i k : Fin s' => by
        change M (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B κ.i₀ i.castSucc) k.castSucc = _
        simp [M])
    obtain ⟨c, c₁, c₂, c₃⟩ := sumEq_31 M _ _ (base ▸ hκ.2.1.ne_zero)
    refine ⟨fun k => lam * c k.castSucc, fun l => ?_⟩
    have h₁ := hE (.inl (.inr (some l, .inl a)))
    have h₂ := hE (.inl (.inr (none, .inl a)))
    have h₃ := hE (.inr none)
    have h₄ := evalEq_15 M _ _ c₁ c₂ c₃ l
    rw [adjugateEqPerm, Fin.update_snoc_last, base, Fin.sum_univ_castSucc, c₁] at h₄
    simp only [EtaleCoord.evalE2, ← he, zpow_zero, zpow_one, one_mul, zero_mul] at h₁ h₂ h₃
    simp only [M, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last] at h₄
    simp only [h₂, h₃, Option.elim, one_mul, mul_zero, zero_div, add_zero, mul_left_comm _ (lam : L), ← Finset.mul_sum]
    rw [div_eq_iff he₀]
    refine mul_left_cancel₀ hκ.2.1.ne_zero (h₁.trans ?_)
    erw [h₄]
    ring
  · obtain ⟨c, c₁, c₂, c₃⟩ := sumEq_31 (κ.fmA z) κ.τ (j.natAdd s) (hκ.2.2 _).ne_zero
    have hm := evalEq_15 (κ.fmA z) κ.τ _ c₁ c₂ c₃
    choose b b' hb using hV
    obtain ⟨C, hC⟩ : ∃ C : σ ⊕ Fin r → L, ∀ l, C l =
      ∑ k, Fin.append (z.V l) (fun j => if l = .inr j then (1 : L) else 0) k * c k := ⟨_, fun _ => rfl⟩
    have hF : ∀ l, ∑ k, κ.fmA z l k * c k = if κ.kind = 1 ∧ l ≠ κ.i₀ then κ.e κ.i₀ * C l - κ.e l * C κ.i₀ else C l := by
      intro l
      simp only [EtaleCoord.fmA, hC]
      split_ifs
      · simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      · rfl
    refine ⟨fun k => ∑ a, b a k * c (a.castAdd r), fun k => ∑ a, b' a k * c (a.castAdd r), fun i => c (i.natAdd s), c₁,
      fun i hi => c₂ _ (by simpa using hi), fun l => Eq.trans (b := C l) ?_ ?_⟩
    · have h₁ := hE (.inl (.inr (some l, .inr j)))
      have h₂ := hE (.inl (.inr (none, .inr j)))
      have h₃ := hE (.inr (some j))
      have p₀ := (hκ.2.2 (j.natAdd s).castSucc).ne_zero
      have p₁ := (hκ.2.2 (j.natAdd s).succ).ne_zero
      have idealMem : κ.radial (s + j) = 0 ∨ C κ.i₀ = 0 := by
        rw [EtaleCoord.radial]
        split_ifs with h
        · have := c₃ _ h.2
          rw [Equiv.apply_symm_apply, hF, if_neg fun h => h.2 rfl] at this
          exact .inr this
        · exact .inl rfl
      simp only [EtaleCoord.evalE2, hm, hF, zpow_zero, mul_one, Units.val_zpow_eq_zpow_val, zpow_sub₀ u0, zpow_one,
        ne_eq, not_true, and_false, if_false] at h₁ h₂ h₃
      simp only [Option.elim]
      rw [mul_right_comm] at h₃
      change lead (κ.fmA z) κ.τ _ ≠ 0 at p₀
      have a₀ := zpow_ne_zero (κ.radial (s + j)) u0
      have a₁ := zpow_ne_zero (κ.radial (s + j + 1)) u0
      rw [eq_div_of_mul_eq p₀ h₃, eq_div_of_mul_eq p₁ ((mul_comm _ _).trans h₁), eq_div_of_mul_eq p₁ ((mul_comm _ _).trans h₂)]
      by_cases hk : κ.kind = 1
      · rw [if_pos hk] at he
        subst he
        by_cases hl : l = κ.i₀ <;> rcases idealMem with h | h <;> simp only [hk, hl, h, true_and, if_true, if_false,
          not_false_eq_true, zpow_zero] <;> field_simp <;> ring
      · rw [if_neg hk] at he
        simp only [hk, he, false_and, if_false]
        field_simp
        ring
    · rw [hC, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, hb, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
        mul_assoc]
      rw [Finset.sum_comm, Finset.sum_comm (γ := Fin s)]
      rcases l with l | l <;> simp
end FieldOfModuli
end Arithmetic.One
end
end

/- P.M94440 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.MatFld
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.One
/-- 规定 aeval w h = 0。 -/ def MvPolyBddDegreeCond_3 (g : ℕ) {ι K S : Type} [CommRing K] [CommRing S] (y : ι → K) (w : ι → S) : Prop :=
  ∀ h : MvPolynomial ι ℤ, BddDegA g h → aeval y h = 0 → aeval w h = 0
/-- 用ι定义 ArHyperbolicCarrier。 -/ abbrev ArHyperbolicCarrier (ι : Type) (s s' r' : ℕ) : Type := ι ⊕ ι × Fin s ⊕ ι × Fin s' ⊕ ι × Fin r'
/-- 按构造子分别给出 evalEqUniv 的值。 -/ def evalEqUniv {ι S : Type} {s s' r' : ℕ} (z : PrimeSubfieldCond ι s s' r' S) : ArHyperbolicCarrier ι s s' r' → S
  | .inl l => z.x l
  | .inr (.inl (l, a)) => z.V l a
  | .inr (.inr (.inl (l, a))) => z.A l a
  | .inr (.inr (.inr (l, a))) => z.ν l a
/-- 用多元多项式定义 mvPolyAux_83。 -/ def mvPolyAux_83 (ι : Type) (s s' r' : ℕ) : PrimeSubfieldCond ι s s' r' (MvPolynomial (ArHyperbolicCarrier ι s s' r') ℤ) :=
  ⟨fun l => X (.inl l), fun l a => X (.inr (.inl (l, a))), fun l a => X (.inr (.inr (.inl (l, a)))),
    fun l a => X (.inr (.inr (.inr (l, a))))⟩
/-- 用幂定义 arithmeticVariants_3。 -/ def arithmeticVariants_3 (N s' W : ℕ) : ℕ := 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1)
/-- 取值为 (N + 2) * (W + N + 2) * (D + l' + 2)。 -/ def arithmeticAbelianHeights_6 (N W D l' : ℕ) : ℕ := (N + 2) * (W + N + 2) * (D + l' + 2)
/-- 取值为 (N + 1) * (2 * g + N + 2)。 -/ def arithmeticVariants_2 (N g : ℕ) : ℕ := (N + 1) * (2 * g + N + 2)
/-- 用高度定义 arithmeticVariants。 -/ def arithmeticVariants (N g W D l' : ℕ) : ℕ := 4 * (arithmeticAbelianHeights_6 N W D l' + arithmeticVariants_2 N g + N * N + 4)
end Arithmetic.Variants.TowerComparisons.MatFld
end
end

/- P.M40739 -/
section
noncomputable section
namespace Arithmetic.One
open Arithmetic.V.SubIffFam Matrix
variable {σ L : Type} [Fintype σ] [DecidableEq σ] [Field L] {s s' r r' : ℕ}
/-- 给出 lead 的计算公式。 -/ theorem leadEqCastLE {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) L) (t : ι → L) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (of fun l c => t l * M l c) τ i = (∏ a : Fin i, t (τ (a.castLE i.is_le))) * lead M τ i := det_mul_column _ _
namespace EtaleCoord
variable (κ : EtaleCoord σ s s' r) (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' L)
/-- 区分条件成立与否，分段定义 matrixAux_274。 -/ def matrixAux_274 (u : L) (l : σ ⊕ Fin r) : L := if κ.kind = 1 ∧ l = κ.i₀ then u else 1
/-- 化简左端为 u ^ κ.radial i。 -/ theorem matrixEqPoly (u : L) {i : ℕ} (h : i ≤ s + r) : ∏ a : Fin i, κ.matrixAux_274 u (κ.τ (a.castLE h)) = u ^ κ.radial i := by
  rw [radial]
  split_ifs with hk
  · rw [Finset.prod_eq_single ⟨_, hk.2⟩ (fun a _ ha => ?_) (by simp), zpow_one]
    exacts [if_pos ⟨hk.1, κ.τ.apply_symm_apply _⟩,
      if_neg fun e : _ ∧ κ.τ _ = _ => ha (Fin.ext (congrArg Fin.val (κ.τ.eq_symm_apply.2 e.2) :))]
  · exact (Finset.prod_eq_one fun a _ => if_neg fun e => hk ⟨e.1, by
      rw [← e.2, Equiv.symm_apply_apply]; exact a.2⟩).trans (zpow_zero u).symm
/-- 化简左端为 u ^ κ.radial i * κ.mvPolyAux_31 z i。 -/ theorem leadEqPoly (u : L) (i : Fin (s + r + 1)) :
    lead (of fun l c => κ.matrixAux_274 u l * κ.fmA z l c) κ.τ i = u ^ κ.radial i * κ.mvPolyAux_31 z i := by
  rw [leadEqCastLE, matrixEqPoly, mvPolyAux_31]
/-- 给出 adjugateEqPerm 的计算公式。 -/ theorem matrixEqPoly_2 (u : L) (i : Fin (s + r)) (l : σ ⊕ Fin r) :
    adjugateEqPerm (of fun l c => κ.matrixAux_274 u l * κ.fmA z l c) κ.τ i l =
      u ^ κ.radial i * κ.matrixAux_274 u l * adjugateEqPerm (κ.fmA z) κ.τ i l := by
  rw [adjugateEqPerm, leadEqCastLE, ← κ.matrixEqPoly u i.2.le]
  refine congrArg (· * _) ((Fin.prod_univ_castSucc (n := i) _).trans (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun a _ => congrArg _ (Function.update_of_ne (Fin.ne_of_val_ne a.2.ne) _ _)) ?_))
  exact congrArg _ (Function.update_self i l κ.τ)
/-- 化简左端为 1。 -/ theorem lastEqOne (w : AbsoluteValue L ℝ) (ε : Fin s ≃ σ) (he : κ.kind = 1 → w (κ.e κ.i₀) = 1)
    (hV : ∀ a b, z.x (.inl (ε b)) * z.V (.inl (ε b)) a = if a = b then 1 else 0) :
    w (κ.mvPolyAux_31 z (Fin.last _)) * w (∏ i, z.x (.inl i)) = 1 := by
  let col : Matrix (σ ⊕ Fin r) (Fin (s + r)) L := of fun l => Fin.append (z.V l) fun j => if l = .inr j then 1 else 0
  let f : σ ⊕ Fin r → L := fun l => if κ.kind = 1 ∧ l ≠ κ.i₀ then κ.e κ.i₀ else 1
  let τ₀ : Fin (s + r) ≃ σ ⊕ Fin r := finSumFinEquiv.symm.trans (ε.sumCongr (Equiv.refl _))
  have h₁ : κ.mvPolyAux_31 z (Fin.last _) = (of fun i c => f (κ.τ i) * col.submatrix κ.τ id i c).det :=
    det_eq_of_forall_row_eq_smul_add_const (fun i => if κ.kind = 1 ∧ κ.τ i ≠ κ.i₀ then -κ.e (κ.τ i) else 0) (κ.τ.symm κ.i₀)
      (by simp) fun i c => by
        change κ.fmA z (κ.τ i) c = _
        simp only [fmA, f, col, of_apply, submatrix_apply, Equiv.apply_symm_apply, ne_eq, not_true, and_false, if_false, id]
        split_ifs <;> ring
  have h₂ : col.submatrix κ.τ id = (col.submatrix τ₀ id).submatrix (κ.τ.trans τ₀.symm) id := by
    ext i c
    simp
  have h₃ : (col.submatrix τ₀ id).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (of fun b a => z.V (.inl (ε b)) a) 0 (of fun j a => z.V (.inr j) a) 1 := by
    ext (i | i) (j | j) <;> simp [col, τ₀, Matrix.one_apply]
  have h₄ : (∏ b, z.x (.inl (ε b))) * (of fun b a => z.V (.inl (ε b)) a).det = 1 := by
    rw [← det_mul_column, ← det_one (n := Fin s)]
    exact congrArg det (Matrix.ext fun b a => (hV a b).trans (by simp [Matrix.one_apply, eq_comm]))
  have h₅ : w (∏ i, f (κ.τ i)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [f]
    split_ifs with h
    exacts [he h.1, map_one w]
  rw [h₁, det_mul_column, h₂, det_permute, ← det_submatrix_equiv_self finSumFinEquiv, h₃, det_fromBlocks_zero₁₂, det_one,
    mul_one, map_mul, map_mul, h₅, one_mul, mul_assoc, ← map_mul, ← ε.prod_comp, mul_comm (det _), h₄]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (κ.τ.trans τ₀.symm)) with h | h <;> simp [h]
/-- 选取满足所列约束的 c。 -/ theorem actEqY2 (h : κ.algMap z ≠ 0) (a : Fin r') : ∃ c : Fin s' → L,
    (∀ j, z.ν (κ.B j) a + ∑ k, z.A (κ.B j) k * c k = 0) ∧ ∀ l,
      lead (of fun l' => Fin.snoc (α := fun _ => L) (z.A l') (z.ν l' a)) (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l)
        (Fin.last _) = κ.algMap z * (z.ν l a + ∑ k, z.A l k * c k) := by
  let M : Matrix (σ ⊕ Fin r) (Fin (s' + 1)) L := of fun l' => Fin.snoc (α := fun _ => L) (z.A l') (z.ν l' a)
  have base : lead M (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B κ.i₀) (Fin.last s').castSucc = κ.algMap z :=
    congrArg det (Matrix.ext fun i k : Fin s' => by
      change M (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B κ.i₀ i.castSucc) k.castSucc = _
      simp [M])
  obtain ⟨c, c₁, c₂, c₃⟩ := sumEq_31 M _ _ (base ▸ h)
  have sum : ∀ l, ∑ k, M l k * c k = z.ν l a + ∑ k, z.A l k * c k.castSucc := fun l => by
    simp [M, Fin.sum_univ_castSucc, c₁, add_comm]
  refine ⟨fun k => c k.castSucc, fun j => ?_, fun l => ?_⟩
  · rw [← sum, ← c₃ j.castSucc (Fin.castSucc_lt_last j), Fin.snoc_castSucc]
  · rw [← sum, ← base, ← evalEq_15 M _ _ c₁ c₂ c₃ l, adjugateEqPerm, Fin.update_snoc_last]
    rfl
end EtaleCoord
/-- 选取满足所列约束的 τ。 -/ theorem valuationDistinct_5 (w : AbsoluteValue L ℝ) (infPlace : EtaleCoord σ s s' r) (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' L) (ε : Fin s ≃ σ)
    {u lam : L} (u0 : u ≠ 0) (hu : w u ≤ 1) (hl : w lam ≤ 1)
    (hV : ∀ a b, z.x (.inl (ε b)) * z.V (.inl (ε b)) a = if a = b then 1 else 0)
    (hw : if infPlace.real then w 2 = 2 else IsNonarchimedean w)
    (hk : infPlace.kind = 1 → w (infPlace.e infPlace.i₀) = 1 ∧ ∀ l, w (infPlace.e l) ≤ 1) (hx : ∀ l, w (z.x l / 1 * u ^ (-infPlace.e l)) ≤ 1 ∧
      w (1 / z.x l * u ^ (infPlace.e l + if infPlace.kind = 2 then 1 else 0)) ≤ 1) (hB : infPlace.algMap z ≠ 0)
    (hν : ∀ a (c : Fin s' → L), (∀ j, z.ν (infPlace.B j) a + ∑ k, z.A (infPlace.B j) k * c k = 0) →
      ∀ l, w (lam * (z.ν l a + ∑ k, z.A l k * c k)) ≤ 1) :
    ∃ τ, let κ : EtaleCoord σ s s' r := {infPlace with τ := τ}
      (∀ i, κ.mvPolyAux_31 z i ≠ 0) ∧
      (∀ i, w ((κ.evalE2 z i).1 / (κ.evalE2 z i).2.1 * u ^ (κ.evalE2 z i).2.2.1 * lam ^ (κ.evalE2 z i).2.2.2) ≤ 1) ∧
      ∃ C : Matrix (Fin s) (Fin s) L, u ^ κ.radial s * κ.mvPolyAux_31 z ⟨s, by omega⟩ * C.det = 1 ∧ ∀ a, ∃ ρ : L,
        w (u * ρ) ≤ 1 ∧ (infPlace.kind ≠ 1 → ρ = 0) ∧ ∀ l, w (∑ b, C a b * z.V l b - ρ * infPlace.e l) ≤ 1 := by
  classical
  obtain ⟨τ, ne, hτ⟩ := aEqEmpty L _ w _ (of fun l c => infPlace.matrixAux_274 u l * infPlace.fmA z l c) infPlace.τ (by
    rw [EtaleCoord.leadEqPoly]
    exact mul_ne_zero (zpow_ne_zero _ u0) (w.ne_zero_iff.1 (left_ne_zero_of_mul_eq_one
      (infPlace.lastEqOne z w ε (fun h => (hk h).1) hV))))
  refine ⟨τ, ?_⟩
  intro κ
  change ∀ i, lead (of fun l c => κ.matrixAux_274 u l * κ.fmA z l c) κ.τ i ≠ 0 at ne
  have p0 : ∀ i, κ.mvPolyAux_31 z i ≠ 0 := fun i => right_ne_zero_of_mul ((κ.leadEqPoly z u i).symm.trans_ne (ne i))
  have isHomogEqEval : ∀ (i : Fin (s + r)) l, w (u ^ κ.radial i * κ.matrixAux_274 u l * adjugateEqPerm (κ.fmA z) κ.τ i l /
      (u ^ κ.radial (i + 1) * κ.mvPolyAux_31 z i.succ)) ≤ 1 := fun i l => by
    rw [← EtaleCoord.matrixEqPoly_2, map_div₀]
    exact div_le_one_of_le₀ (((hτ i).1 l).trans_eq (congrArg w (κ.leadEqPoly z u i.succ))) (w.nonneg _)
  have z1A : w 0 ≤ 1 := by simp
  refine ⟨p0, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j)) <;>
      simp only [EtaleCoord.evalE2, zpow_zero, zpow_one, mul_one, div_self (one_ne_zero' L), one_mul, zero_div]
    · exact hu
    · exact (hx l).1
    · exact (hx l).2
    · exact z1A
    · split_ifs with h
      · have := isHomogEqEval (j.natAdd s) κ.i₀
        by_cases h' : (κ.τ.symm κ.i₀ : ℕ) < s + j
        · obtain ⟨c, c₁, c₂, c₃⟩ := sumEq_31 (κ.fmA z) κ.τ (j.natAdd s) (p0 _)
          have := c₃ _ h'
          rw [Equiv.apply_symm_apply] at this
          rwa [evalEq_15 _ _ _ c₁ c₂ c₃, this, mul_zero, zero_div, zero_mul]
        · rw [show κ.radial (j.natAdd s) = 0 from if_neg fun e => h' e.2, show κ.matrixAux_274 u κ.i₀ = u from if_pos ⟨h, rfl⟩] at this
          refine (congrArg w ?_).trans_le this
          rw [zpow_sub₀ u0, zpow_one, zpow_zero, one_mul, div_mul_div_comm, mul_comm, mul_comm (κ.mvPolyAux_31 _ _)]
          rfl
      · rwa [zero_div, zero_mul]
    · obtain ⟨c, c₁, c₂⟩ := κ.actEqY2 z hB a
      rw [c₂, mul_div_assoc, mul_div_cancel_left₀ _ (show κ.algMap z ≠ 0 from hB), mul_assoc, map_mul, mul_comm _ lam]
      refine mul_le_one₀ ?_ (w.nonneg _) (hν a c c₁ l)
      split_ifs with h
      exacts [(hk h).1.le, (map_one w).le]
    · split_ifs with h
      · rwa [zero_div, zero_mul]
      · refine (congrArg w ?_).trans_le (isHomogEqEval (j.natAdd s) l)
        rw [show κ.matrixAux_274 u l = 1 from if_neg h, zpow_sub₀ u0, mul_one, div_mul_div_comm, mul_comm, mul_comm (κ.mvPolyAux_31 _ _)]
        rfl
    · exact hl
    · obtain ⟨h₁, h₂⟩ := (hτ (j.natAdd s)).2 1 fun l => by
        simp only [of_apply, EtaleCoord.matrixAux_274, EtaleCoord.fmA, Fin.append_right]
        by_cases h : infPlace.kind = 1
        · have h₃ := (hk h).2 l
          by_cases e : l = infPlace.i₀ <;> by_cases e₁ : l = .inr j <;> by_cases e₂ : infPlace.i₀ = .inr j <;> simp_all
        · by_cases e₁ : l = .inr j <;> simp [h, e₁]
      erw [κ.leadEqPoly, κ.leadEqPoly] at h₁ h₂
      rw [zpow_sub₀ u0, div_mul_div_comm, mul_comm, mul_assoc, mul_comm (κ.mvPolyAux_31 _ _), map_div₀]
      refine div_le_one_of_le₀ ?_ (w.nonneg _)
      rw [map_mul w (ite _ _ _)]
      split_ifs at hw ⊢
      · rwa [map_pow, hw, ← mul_one (2 ^ _ : ℝ)]
      · rw [map_one]
        exact h₂ hw
  · choose c c₁ c₂ c₃ using fun a : Fin s => sumEq_31 _ κ.τ (a.castAdd r) (ne _)
    obtain ⟨P, hP⟩ : ∃ P, P = lead (of fun l c => κ.matrixAux_274 u l * κ.fmA z l c) κ.τ := ⟨_, rfl⟩
    have hm := fun a => evalEq_15 _ _ _ (c₁ a) (c₂ a) (c₃ a)
    have le : ∀ i l, w (adjugateEqPerm (of fun l c => κ.matrixAux_274 u l * κ.fmA z l c) κ.τ i l / P i.succ) ≤ 1 := fun i l => by
      rw [map_div₀, hP]
      exact div_le_one_of_le₀ ((hτ i).1 l) (w.nonneg _)
    rw [← hP] at ne hm
    refine ⟨of fun a b => P (a.castAdd r).castSucc / P (a.castAdd r).succ * c a (b.castAdd r), ?_, fun a => ?_⟩
    · have := telescope (fun a : Fin (s + 1) => (P ⟨a, by omega⟩)⁻¹)
        (fun a => P (a.castAdd r).castSucc / P (a.castAdd r).succ) fun a => by
          rw [div_eq_mul_inv]
          exact inv_mul_cancel_left₀ (ne _) _
      rw [show P ⟨(0 : Fin (s + 1)), _⟩ = 1 from hP ▸ det_fin_zero, inv_one, one_mul] at this
      rw [det_of_lowerTriangular _ fun a b h => by rw [of_apply, c₂ a _ h, mul_zero], ← κ.leadEqPoly z u ⟨s, by omega⟩, ← hP]
      simp only [of_apply, c₁, mul_one, this]
      exact mul_inv_cancel₀ (ne _)
    · obtain ⟨Y, hY⟩ : ∃ Y : σ ⊕ Fin r → L, ∀ l, ∑ b, P (a.castAdd r).castSucc / P (a.castAdd r).succ * c a (b.castAdd r) *
        z.V l b = Y l := ⟨_, fun _ => rfl⟩
      have key : ∀ l, w (infPlace.matrixAux_274 u l * if infPlace.kind = 1 ∧ l ≠ infPlace.i₀ then infPlace.e infPlace.i₀ * Y l - infPlace.e l * Y infPlace.i₀ else Y l) ≤ 1 := by
        refine fun l => (congrArg w ?_).trans_le (le (a.castAdd r) l)
        rw [hm, Fin.sum_univ_add, Finset.sum_eq_zero (f := fun j : Fin r => _) fun j _ => by
          rw [c₂ a _ (a.2.trans_le (Nat.le_add_right _ _)), mul_zero], add_zero]
        simp only [← hY, of_apply, EtaleCoord.fmA, Fin.append_left, Finset.mul_sum, Finset.sum_div, κ, EtaleCoord.matrixAux_274]
        by_cases h : infPlace.kind = 1 ∧ l ≠ infPlace.i₀ <;> simp only [h, if_true, if_false, ← Finset.sum_sub_distrib, Finset.mul_sum,
          ne_eq, not_false_eq_true, and_self] <;> exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [of_apply, hY]
      by_cases h : infPlace.kind = 1
      · have e0 : (infPlace.e infPlace.i₀ : L) ≠ 0 := w.ne_zero_iff.1 ((hk h).1.trans_ne one_ne_zero)
        refine ⟨Y infPlace.i₀ / infPlace.e infPlace.i₀, ?_, fun h' => absurd h h', fun l => ?_⟩
        · simpa [EtaleCoord.matrixAux_274, h, (hk h).1] using key infPlace.i₀
        · by_cases e : l = infPlace.i₀
          · rwa [e, div_mul_cancel₀ _ e0, sub_self]
          · have := key l
            rw [EtaleCoord.matrixAux_274, if_neg fun h => e h.2, if_pos ⟨h, e⟩, one_mul] at this
            rwa [show Y l - Y infPlace.i₀ / infPlace.e infPlace.i₀ * infPlace.e l = (infPlace.e infPlace.i₀ * Y l - infPlace.e l * Y infPlace.i₀) / infPlace.e infPlace.i₀ by field_simp,
              map_div₀, (hk h).1, div_one]
      · exact ⟨0, by simp, fun _ => rfl, fun l => by simpa [EtaleCoord.matrixAux_274, h] using key l⟩
end Arithmetic.One
end
end

/- P.M49288 -/
section
noncomputable section
namespace Arithmetic.One
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
namespace ArithRelativeFormCond_3
section Algebra
variable {γ ι S : Type} [CommRing S]
/-- 证明 derivationAux_2 c x P = eval x (subst c P)。 -/ lemma derivationEqEval_3 (c : γ → S) (x : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationAux_2 c x P = eval x (subst c P) := by
  simp only [subst]
  induction P using MvPolynomial.induction_on with
  | C a => simp [derivationAux_2]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [map_mul, hp, map_mul, map_mul]
    cases n <;> simp [derivationAux_2]
/-- 化简左端为 eval x (pderiv l (subst c P))。 -/ lemma derivationEqEval_4 (c : γ → S) (x : ι → S) (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationAux_2 c x (pderiv (Sum.inr l) P) = eval x (pderiv l (subst c P)) := by
  simp only [subst]
  induction P using MvPolynomial.induction_on with
  | C a => simp [derivationAux_2]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    have e1 := derivationEqEval_3 c x p
    simp only [subst] at e1
    rw [pderiv_mul, map_mul, pderiv_mul, map_add, map_add, map_mul, map_mul, map_mul, hp, e1]
    cases n with
    | inl k => simp [derivationAux_2]
    | inr j =>
      by_cases h : j = l
      · subst h; simp [derivationAux_2]
      · simp [derivationAux_2, h]
/-- 估计 P.support.card 的上界。 -/ lemma supportLeTotalDegree {ι : Type} [Fintype ι] {D : ℕ} (P : MvPolynomial ι ℤ) (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ m ∈ P.support, ∀ v, m v < D + 1 := by
    intro m hm v
    have h1 := le_totalDegree hm
    have h2 : m v ≤ m.sum fun _ e => e := by
      show m v ≤ ∑ v ∈ m.support, m v
      by_cases hvAux : v ∈ m.support
      · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) hvAux
      · simp [Finsupp.notMem_support_iff.mp hvAux]
    omega
  calc P.support.card = Fintype.card P.support := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (ι → Fin (D + 1)) := Fintype.card_le_of_injective
        (fun m v => ⟨(m : ι →₀ ℕ) v, key m m.2 v⟩) (by
          intro m m' h
          apply Subtype.ext
          ext v
          simpa using congrArg Fin.val (congrFun h v))
    _ = (D + 1) ^ Fintype.card ι := by simp
/-- 以 t.card 作为有限和的上界。 -/ lemma monomialLeCard_2 {α τ : Type} (t : Finset α) (e : α → τ →₀ ℕ) :
    ∑ a ∈ (∑ j ∈ t, monomial (e j) (1 : ℤ)).support, ((∑ j ∈ t, monomial (e j) (1 : ℤ)).coeff a).natAbs
      ≤ t.card := by
  classical
  have hc : ∀ a, (∑ j ∈ t, monomial (e j) (1 : ℤ)).coeff a = ((t.filter (e · = a)).card : ℤ) := by
    intro a
    simp [coeff_monomial, Finset.sum_boole]
  have hsub : (∑ j ∈ t, monomial (e j) (1 : ℤ)).support ⊆ t.image e := by
    intro a ha
    rw [mem_support_iff, hc] at ha
    have hNeA : (t.filter (e · = a)).Nonempty := Finset.card_ne_zero.mp (by exact_mod_cast ha)
    obtain ⟨j, hj⟩ := hNeA
    rw [Finset.mem_filter] at hj
    exact Finset.mem_image.mpr ⟨j, hj.1, hj.2⟩
  calc _ ≤ ∑ a ∈ t.image e, ((∑ j ∈ t, monomial (e j) (1 : ℤ)).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset hsub
    _ = ∑ a ∈ t.image e, (t.filter (e · = a)).card := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hc]; simp
    _ = t.card := (Finset.card_eq_sum_card_image e t).symm
end Algebra
section Locus
variable {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)
/-- 取值为 Σ i : Fin r, (ρ i).support。 -/ abbrev supportAux_2 := Σ i : Fin r, (ρ i).support
/-- 用有限和定义 specIdentity。 -/ def specIdentity (i : Fin r) : MvPolynomial (supportAux_2 ρ ⊕ Fin s ⊕ Fin r) ℤ :=
  ∑ m ∈ (ρ i).support.attach, X (Sum.inl ⟨i, m⟩) * rename Sum.inr (monomial (m : Fin s ⊕ Fin r →₀ ℕ) 1)
/-- 取值为 (ρ k.1).coeff k.2。 -/ def mat74 (k : supportAux_2 ρ) : ℚ := (ρ k.1).coeff k.2
/-- 用支撑定义 supportMatrix。 -/ def supportMatrix : IsAlgClosedCharZeroCond_2 (Fin s) r where
  γ := supportAux_2 ρ
  c := mat74 ρ
  s := s
  e := Function.Embedding.refl _
  R _ := 0
  ρ := specIdentity ρ
/-- 给出 subst (mat74 ρ) (specIdentity ρ i) 的等价表达式。 -/ lemma matrixEqCastRingHom (i : Fin r) :
    subst (mat74 ρ) (specIdentity ρ i) = map (Int.castRingHom ℚ) (ρ i) := by
  conv_rhs => rw [as_sum (ρ i), map_sum, ← Finset.sum_attach (ρ i).support]
  rw [specIdentity, subst, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, Sum.elim_inl, aeval_monomial, map_monomial,
    monomial_eq (s := (m : Fin s ⊕ Fin r →₀ ℕ))]
  simp [mat74, Finsupp.prod]
/-- 化简左端为 aeval x (ρ i)。 -/ lemma derivationEqAeval_8 (x : Fin s ⊕ Fin r → ℚ) (i : Fin r) :
    derivationAux_2 (supportMatrix ρ).c x ((supportMatrix ρ).ρ i) = aeval x (ρ i) := by
  show derivationAux_2 (mat74 ρ) x (specIdentity ρ i) = _
  rw [derivationEqEval_3, matrixEqCastRingHom, eval_map, aeval_def, algebraMap_int_eq]
/-- 化简左端为 aeval x (pderiv l (ρ i))。 -/ lemma derivationEqAeval_7 (x : Fin s ⊕ Fin r → ℚ) (i : Fin r) (l : Fin s ⊕ Fin r) :
    derivationAux_2 (supportMatrix ρ).c x (pderiv (Sum.inr l) ((supportMatrix ρ).ρ i)) = aeval x (pderiv l (ρ i)) := by
  show derivationAux_2 (mat74 ρ) x (pderiv (Sum.inr l) (specIdentity ρ i)) = _
  rw [derivationEqEval_4, matrixEqCastRingHom, pderiv_map, eval_map, aeval_def, algebraMap_int_eq]
/-- 化简左端为 aeval x (matrixDependent ρ)。 -/ lemma aevalEq_407 (x : Fin s ⊕ Fin r → ℚ) :
    aeval x (matrixDependent fun i => subst (supportMatrix ρ).c ((supportMatrix ρ).ρ i)) = aeval x (matrixDependent ρ) := by
  show aeval x (matrixDependent fun i => subst (mat74 ρ) (specIdentity ρ i)) = _
  simp_rw [matrixEqCastRingHom]
  have h : matrixDependent (fun i => map (Int.castRingHom ℚ) (ρ i)) = map (Int.castRingHom ℚ) (matrixDependent ρ) := by
    unfold matrixDependent
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [pderiv_map]
  rw [h, ← algebraMap_int_eq, aeval_map_algebraMap]
/-- 证明含支撑的等式。 -/ lemma inlEqMonomial (k : supportAux_2 ρ) (m : Fin s ⊕ Fin r →₀ ℕ) :
    (X (Sum.inl k) * rename Sum.inr (monomial m 1) : MvPolynomial (supportAux_2 ρ ⊕ Fin s ⊕ Fin r) ℤ) =
      monomial (Finsupp.single (Sum.inl k) 1 + m.mapDomain Sum.inr) 1 := by
  rw [rename_monomial, X, monomial_mul_monomial, one_mul]
/-- 证明所列各项总次数条件。 -/ lemma specEqBound (i : Fin r) {D : ℕ} (hD : (ρ i).totalDegree ≤ D) :
    (specIdentity ρ i).totalDegree ≤ D + 1 ∧
      ∑ a ∈ (specIdentity ρ i).support, ((specIdentity ρ i).coeff a).natAbs ≤ (ρ i).support.card := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans hD
  · have h : specIdentity ρ i = ∑ m ∈ (ρ i).support.attach,
        monomial (Finsupp.single (Sum.inl ⟨i, m⟩) 1 + (m : Fin s ⊕ Fin r →₀ ℕ).mapDomain Sum.inr) (1 : ℤ) :=
      Finset.sum_congr rfl fun m _ => inlEqMonomial ρ _ _
    rw [h]
    exact (monomialLeCard_2 _ _).trans (Finset.card_attach).le
end Locus
section Growth
/-- 证明 n ≤ 2 ^ 2 ^ n。 -/ lemma yLeTower (n : ℕ) : n ≤ 2 ^ 2 ^ n :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)
/-- 证明 2 ^ 2 ^ p ≤ 2 ^ 2 ^ q。 -/ lemma monotoneTower {p q : ℕ} (h : p ≤ q) : 2 ^ 2 ^ p ≤ 2 ^ 2 ^ q :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)
/-- 证明 2 ^ 2 ^ (p + 1) = 2 ^ 2 ^ p * 2 ^ 2 ^ p。 -/ lemma towerEq_2 (p : ℕ) : 2 ^ 2 ^ (p + 1) = 2 ^ 2 ^ p * 2 ^ 2 ^ p := by
  rw [pow_succ, pow_mul, sq]
/-- 证明 x + y ≤ 2 ^ 2 ^ (p + 1)。 -/ lemma towerEq {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x + y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [towerEq_2]
  have : 2 ≤ 2 ^ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ p := Nat.pow_le_pow_right two_pos Nat.one_le_two_pow
  nlinarith
/-- 证明 x * y ≤ 2 ^ 2 ^ (p + 1)。 -/ lemma mulLePow_14 {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x * y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [towerEq_2]
  exact Nat.mul_le_mul hx hy
/-- 证明 x ^ e ≤ 2 ^ 2 ^ (p + q)。 -/ lemma powBoundAux_198 {x e p q : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (he : e ≤ 2 ^ q) : x ^ e ≤ 2 ^ 2 ^ (p + q) := by
  calc x ^ e ≤ (2 ^ 2 ^ p) ^ e := Nat.pow_le_pow_left hx e
    _ ≤ (2 ^ 2 ^ p) ^ 2 ^ q := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (p + q) := by rw [← pow_mul, ← pow_add]
/-- 以 2 ^ 2 ^ (L + K + l + 5) 作为左端的上界。 -/ lemma powBd61 (L K l : ℕ) :
    2 ^ (l + 1) + (K * (2 ^ 2 ^ L + 1) ^ K + (2 ^ 2 ^ L + 1)) + 2 ≤ 2 ^ 2 ^ (L + K + l + 5) := by
  have one : ∀ p, 1 ≤ 2 ^ 2 ^ p := fun p => Nat.one_le_two_pow
  have hD : 2 ^ 2 ^ L + 1 ≤ 2 ^ 2 ^ (L + 1) := towerEq le_rfl (one L)
  have algMap152 : (2 ^ 2 ^ L + 1) ^ K ≤ 2 ^ 2 ^ (L + 1 + K) := powBoundAux_198 hD (Nat.lt_two_pow_self).le
  have hK : K ≤ 2 ^ 2 ^ (L + 1 + K) := (yLeTower K).trans (monotoneTower (by omega))
  have h1 : K * (2 ^ 2 ^ L + 1) ^ K ≤ 2 ^ 2 ^ (L + 1 + K + 1) := mulLePow_14 hK algMap152
  have h2 : 2 ^ 2 ^ L + 1 ≤ 2 ^ 2 ^ (L + 1 + K + 1) := hD.trans (monotoneTower (by omega))
  have hg := (towerEq h1 h2).trans (monotoneTower (p := L + 1 + K + 1 + 1) (q := L + K + l + 3) (by omega))
  have ha : 2 ^ (l + 1) ≤ 2 ^ 2 ^ (L + K + l + 3) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (monotoneTower (by omega))
  have hagImpl := towerEq ha hg
  have htwo : 2 ≤ 2 ^ 2 ^ (L + K + l + 3 + 1) := (yLeTower 2).trans (monotoneTower (by omega))
  exact towerEq hagImpl htwo
/-- 以 2 ^ 2 ^ (Z + (l + 5) * (2 * 9 ^ 8)) 作为左端的上界。 -/ lemma powLeSize (hcastAux : MonotoneCondCond) (l g Z : ℕ) (hZImpl : 2 ^ (l + 1) + g + 2 ≤ 2 ^ 2 ^ Z) :
    (arithmeticAux (2 ^ (l + 1)))^[9 ^ 8] g ≤ 2 ^ 2 ^ (Z + (l + 5) * (2 * 9 ^ 8)) := by
  refine ((hcastAux _).2.1 _ g).trans (powBoundAux_198 hZImpl ?_)
  rw [pow_mul (2 : ℕ) (l + 5)]
  refine Nat.pow_le_pow_left ?_ _
  have : 1 ≤ 2 ^ (l + 1) := Nat.one_le_two_pow
  have h : 2 ^ (l + 5) = 16 * 2 ^ (l + 1) := by rw [show l + 5 = (l + 1) + 4 by omega, pow_add]; ring
  omega
/-- 证明关于 logBound_6 的条件。 -/ lemma logBound_6 (K k L : ℕ) (hk : 0 < k) :
    let l := 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)
    L + K + l + 5 + (l + 5) * (2 * 9 ^ 8) + 2 ≤ arithmeticOne_2 K k L := by
  intro l
  set P := k * (K + 1) ^ 3 * (L + 1) with hP
  have hP1 : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hLP : L ≤ P := by
    have : 1 ≤ k * (K + 1) ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hKP : K ≤ P := by
    have h1 : K + 1 ≤ (K + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : (K + 1) ^ 3 ≤ P := by
      rw [hP]
      exact (Nat.le_mul_of_pos_left _ hk).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos L))
    omega
  have hy : 2 * L + 4 * K + 40 + K + 1 ≤ 41 * ((K + 1) * (L + 1)) := by nlinarith
  have hl : l ≤ 4100 * P := by
    calc l ≤ 100 * k * (K + 1) ^ 2 * (41 * ((K + 1) * (L + 1))) := Nat.mul_le_mul_left _ hy
      _ = 4100 * P := by rw [hP]; ring
  have hN : arithmeticOne_2 K k L = 10 ^ 12 * P := by rw [arithmeticOne_2, hP]; ring
  rw [hN]
  norm_num
  omega
/-- 以 (m + 2) ^ B 作为左端的上界。 -/ lemma sqrtBound_3 (m E s K g D B : ℕ) (hE : 1 ≤ E) (hgEImpl : g ≤ E) (hD : D ≤ g) (hs : s ≤ K)
    (hB : (K + 3) * E ^ 2 ≤ B) : (m * (E + 1) ^ s + 2) ^ E * (2 + g * D) ≤ (m + 2) ^ B := by
  have hu : 2 ≤ m + 2 := by omega
  have h1 : 1 ≤ (E + 1) ^ s := Nat.one_le_pow _ _ (by omega)
  have hE2Aux : E + 1 ≤ (m + 2) ^ E :=
    Nat.succ_le_of_lt ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hu E))
  have hbase : m * (E + 1) ^ s + 2 ≤ (m + 2) ^ (1 + E * s) := by
    calc m * (E + 1) ^ s + 2 ≤ (m + 2) * (E + 1) ^ s := by nlinarith
      _ ≤ (m + 2) * ((m + 2) ^ E) ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE2Aux s)
      _ = (m + 2) ^ (1 + E * s) := by rw [← pow_mul, pow_add, pow_one]
  have hDiscrEqOne : 2 + g * D ≤ (m + 2) ^ (E * E + 1) := by
    have : g * D ≤ E * E := Nat.mul_le_mul hgEImpl (hD.trans hgEImpl)
    have h2 : E * E + 1 < 2 ^ (E * E + 1) := Nat.lt_two_pow_self
    have h3 : 2 ^ (E * E + 1) ≤ (m + 2) ^ (E * E + 1) := Nat.pow_le_pow_left hu _
    omega
  have hexpAux : (1 + E * s) * E + (E * E + 1) ≤ B := by
    have : E ≤ E * E := Nat.le_mul_self E
    have : E * s * E ≤ K * (E * E) := by nlinarith
    nlinarith
  calc (m * (E + 1) ^ s + 2) ^ E * (2 + g * D)
      ≤ ((m + 2) ^ (1 + E * s)) ^ E * (m + 2) ^ (E * E + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hbase E) hDiscrEqOne
    _ = (m + 2) ^ ((1 + E * s) * E + (E * E + 1)) := by rw [← pow_mul, ← pow_add]
    _ ≤ (m + 2) ^ B := Nat.pow_le_pow_right (by omega) hexpAux
/-- 以 2 ^ (2 * L + 4 * K + 40) 作为左端的上界。 -/ lemma powBoundAux_137 (K k L : ℕ) (hKStrictBound : k ≤ 2 ^ L) :
    (K + 1) * (2 * (100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)) + 2 ^ L + 10 * K + 20) ≤
      2 ^ (2 * L + 4 * K + 40) := by
  have h2 : 2 ^ (2 * L + 4 * K + 40) = 2 ^ 40 * (2 ^ L * 2 ^ L * (2 ^ K * 2 ^ K * (2 ^ K * 2 ^ K))) := by ring
  set A := 2 ^ L with hA
  set B := 2 ^ K with hB
  have hA1 : L + 1 ≤ A := Nat.lt_two_pow_self
  have hB1 : K + 1 ≤ B := Nat.lt_two_pow_self
  rw [h2]
  have hy : 2 * L + 4 * K + 40 + K + 1 ≤ 41 * (A * B) := by nlinarith
  have hk2Aux : (K + 1) ^ 2 ≤ B * B := by nlinarith
  have step : 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) ≤ 100 * A * (B * B) * (41 * (A * B)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hKStrictBound) hk2Aux) hy
  have finsuppSingle_53 : A + 10 * K + 20 ≤ 31 * (A * B) := by nlinarith
  calc (K + 1) * (2 * (100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)) + A + 10 * K + 20)
      ≤ B * (2 * (100 * A * (B * B) * (41 * (A * B))) + 31 * (A * B)) := by
        apply Nat.mul_le_mul hB1; omega
    _ ≤ 2 ^ 40 * (A * A * (B * B * (B * B))) := by
        have : 1 ≤ A := by omega
        have : 1 ≤ B := by omega
        have : A * B ≤ A * A * (B * B * B) := by
          have : 1 ≤ A * (B * B) := Nat.one_le_iff_ne_zero.mpr (by positivity)
          nlinarith
        nlinarith
end Growth
section MvPowerSeriesCond
variable {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)
/-- 证明 (map f P).totalDegree ≤ P.totalDegree。 -/ lemma mvPolyLeTotalDegree {σ : Type} (f : ℤ →+* ℚ) (P : MvPolynomial σ ℤ) :
    (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset f P)
/-- 证明 AbcStatement.ht (n : ℚ) ≤ Real.log B。 -/ lemma abcStatementLeLog (n : ℤ) {B : ℕ} (hB : 1 ≤ B) (hn : n.natAbs ≤ B) : AbcStatement.ht (n : ℚ) ≤ Real.log B := by
  rw [AbcStatement.ht, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max, Rat.num_intCast,
    Rat.den_intCast]
  have h0 : (0 : ℝ) < (max n.natAbs 1 : ℕ) := by exact_mod_cast lt_max_of_lt_right one_pos
  exact Real.log_le_log h0 (by exact_mod_cast max_le hn hB)
/-- 估计 Fintype.card (supportAux_2 ρ) 的上界。 -/ lemma cardLePow_36 {D K : ℕ} (hD : ∀ i, (ρ i).totalDegree ≤ D) (hK : s + r ≤ K) :
    Fintype.card (supportAux_2 ρ) ≤ K * (D + 1) ^ K := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  calc ∑ i, (ρ i).support.card ≤ ∑ _i : Fin r, (D + 1) ^ K := Finset.sum_le_sum fun i _ =>
        (supportLeTotalDegree _ (hD i)).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
          (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hK))
    _ = r * (D + 1) ^ K := by simp
    _ ≤ K * (D + 1) ^ K := Nat.mul_le_mul_right _ (by omega)
/-- 估计 (supportMatrix ρ).height 的上界。 -/ lemma exceptionalLeHt {X D : ℕ} (hX : 2 ≤ X) (hρ : ∀ i, submoduleMatrix.NumberFieldSide.MatDer X D (ρ i)) :
    (supportMatrix ρ).height ≤ 1 + Fintype.card (supportAux_2 ρ) * (D * Real.log X) := by
  show 1 + ∑ k : supportAux_2 ρ, AbcStatement.ht (mat74 ρ k) ≤ _
  have h : ∀ k : supportAux_2 ρ, AbcStatement.ht (mat74 ρ k) ≤ D * Real.log X := by
    intro k
    have hn : ((ρ k.1).coeff k.2).natAbs ≤ X ^ D :=
      (Finset.single_le_sum (f := fun a => ((ρ k.1).coeff a).natAbs) (fun _ _ => Nat.zero_le _) k.2.2).trans
        (hρ k.1).2
    have h1 := abcStatementLeLog ((ρ k.1).coeff k.2) (Nat.one_le_pow _ _ (by omega)) hn
    rwa [Nat.cast_pow, Real.log_pow] at h1
  have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h k
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith
/-- 证明关于支撑的条件。 -/ lemma supportMatrix_3 {D K : ℕ} (hr : 0 < r) (hD : ∀ i, (ρ i).totalDegree ≤ D) (hK : s + r ≤ K) :
    (supportMatrix ρ).CardAbs (K * (D + 1) ^ K + (D + 1)) := by
  refine ⟨(cardLePow_36 ρ hD hK).trans (Nat.le_add_right _ _), fun _ => ?_, fun i => ?_⟩
  · show BddDegA _ (0 : MvPolynomial (supportAux_2 ρ ⊕ Fin s) ℤ)
    exact ⟨by simp, by simp⟩
  · show BddDegA _ (specIdentity ρ i)
    obtain ⟨h1, h2⟩ := specEqBound ρ i (hD i)
    refine ⟨h1.trans (Nat.le_add_left _ _), h2.trans ?_⟩
    have hc : (ρ i).support.card ≤ (D + 1) ^ K := (supportLeTotalDegree _ (hD i)).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hK))
    have hK1 : (D + 1) ^ K ≤ K * (D + 1) ^ K := Nat.le_mul_of_pos_left _ (by omega)
    exact hc.trans (hK1.trans ((Nat.le_add_right _ _).trans (Nat.lt_two_pow_self).le))
/-- 证明条件 (supportMatrix ρ).RelativeAt x V V。 -/ lemma supportMatrixRelativeInequalityAt (x : Fin s ⊕ Fin r → ℚ) (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) (hx : ∀ l, x l ≠ 0)
    (hzeroA : ∀ i, aeval x (ρ i) = 0) (hjacImpl : aeval x (matrixDependent ρ) ≠ 0) (htan : EqnH ρ x V) :
    (supportMatrix ρ).RelativeAt x V V where
  ne_zero := hx
  zero i := by rw [derivationEqAeval_8]; exact hzeroA i
  hAevalNeZero := by rw [aevalEq_407]; exact hjacImpl
  etale := ⟨fun i hi => (hi (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim,
    fun v hvAux _ => funext fun l => hvAux l (Finset.mem_map.mpr ⟨l, Finset.mem_univ _, rfl⟩)⟩
  dual := htan.1
  tangent a := by
    unfold IsAlgClosedCharZeroCond_2.DerivationPderivCond
    intro i
    simp only [derivationEqAeval_7]
    exact htan.2 a i
  existsSubmodSpan a j := htan.1 a j
  cAux a := by
    refine ⟨?_, fun i hi => (hi (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim⟩
    unfold IsAlgClosedCharZeroCond_2.DerivationPderivCond
    intro i
    simp only [derivationEqAeval_7]
    exact htan.2 a i
/-- 证明关于支撑的条件。 -/ lemma supportMatrix_4 (x : Fin s ⊕ Fin r → ℚ) (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) (htan : EqnH ρ x V)
    (g : ℕ) : (supportMatrix ρ).MatrixCardCond_2 x V g 0 := by
  refine ⟨Empty, inferInstance, Empty.elim, 0, 0, by simp, fun k => k.elim, Nat.zero_le _, fun b => b.elim0, ?_⟩
  refine ⟨fun b => b.elim0, fun z => ⟨z, 0, fun i => ?_⟩, 1, 1, one_pos, one_pos, by simp, fun _ => ⟨Sum.inl, ?_,
    fun b => b.elim0⟩⟩
  · have hd := htan.1
    simp only [Matrix.vecMul, dotProduct, Pi.add_apply, Matrix.zero_vecMul, Pi.zero_apply, add_zero]
    show z i = ∑ a : Fin s, z a * V a (Sum.inl i)
    simp [hd]
  · have h : V.submatrix id Sum.inl = 1 := by
      ext a b
      simp [htan.1, Matrix.one_apply]
    show (V.submatrix id Sum.inl).det ≠ 0
    rw [h, Matrix.det_one]
    exact one_ne_zero
end MvPowerSeriesCond
end ArithRelativeFormCond_3
open ArithRelativeFormCond_3 in
/-- 证明条件 ArithRelativeFormCond_3。 -/ theorem hgateTotalDegree : ArithRelativeFormCond_3 := by
  intro hcastAux hint hgate K k L m hk hKStrictBound s r X ρ x V J hs hr hK hX hρ hjacImpl hx htan hJA hsum hSphereMem
  have hD : ∀ i, (ρ i).totalDegree ≤ 2 ^ 2 ^ L := fun i => (hρ i).1.1
  obtain ⟨l, hl⟩ : ∃ l, l = 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = K * (2 ^ 2 ^ L + 1) ^ K + (2 ^ 2 ^ L + 1) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, G = (arithmeticAux (2 ^ (l + 1)))^[9 ^ 8] := ⟨_, rfl⟩
  have hgate' : NumFieldCardCond (2 ^ (l + 1)) G := hG ▸ hgate _
  obtain ⟨W, hW⟩ : ∃ W, W = L + K + l + 5 + (l + 5) * (2 * 9 ^ 8) := ⟨_, rfl⟩
  have hgEImpl : g ≤ G g := by
    have hidAux : id ≤ arithmeticAux (2 ^ (l + 1)) := fun b => by
      show b ≤ arithmeticAux _ b
      unfold arithmeticAux
      exact le_trans ((Nat.le_add_left b (2 ^ (l + 1))).trans (Nat.le_add_right _ 2)) (Nat.le_self_pow (by positivity) _)
    rw [hG]
    exact Function.id_le_iterate_of_id_le hidAux _ g
  have hEle : G g ≤ 2 ^ 2 ^ W := by
    rw [hG, hW]
    exact powLeSize hcastAux l g _ (hg ▸ powBd61 L K l)
  have hWDvdN : W + 2 ≤ arithmeticOne_2 K k L := by
    subst hl hW
    exact logBound_6 K k L hk
  have hKW : K + 3 ≤ W + 1 := by rw [hW]; omega
  clear hG hgate hW
  obtain ⟨E, hE⟩ : ∃ E, E = G g := ⟨_, rfl⟩
  rw [← hE] at hgEImpl hEle
  have hCastSuccEq : 2 ^ 2 ^ L ≤ g := by rw [hg]; exact (Nat.le_succ _).trans (Nat.le_add_left _ _)
  have hE1 : 1 ≤ E := Nat.one_le_two_pow.trans (hCastSuccEq.trans hgEImpl)
  have hB : (K + 3) * E ^ 2 ≤ 2 ^ 2 ^ arithmeticOne_2 K k L := by
    have hE2Aux : E ^ 2 ≤ 2 ^ 2 ^ (W + 1) := by
      rw [sq]
      exact mulLePow_14 hEle hEle
    have subgroupAux_124 : K + 3 ≤ 2 ^ 2 ^ (W + 1) := (yLeTower _).trans (monotoneTower hKW)
    exact (mulLePow_14 subgroupAux_124 hE2Aux).trans (monotoneTower (by omega))
  have hnatImpl := sqrtBound_3 m E s K g (2 ^ 2 ^ L) _ hE1 hgEImpl hCastSuccEq (by omega) hB
  have hLog3 : 1 ≤ 2 * Real.log X := by
    have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
    have := Real.log_two_gt_d9
    linarith
  have hLogNonneg : 0 ≤ Real.log X := by linarith
  have hT0Aux : (0 : ℝ) ≤ ((m + 2) ^ 2 ^ 2 ^ arithmeticOne_2 K k L : ℕ) * Real.log X :=
    mul_nonneg (Nat.cast_nonneg _) hLogNonneg
  have hJ0Aux : 0 ≤ J := hT0Aux.trans hJA
  have carrier15 : (supportMatrix ρ).height + 0 ≤ ((2 + g * 2 ^ 2 ^ L : ℕ) : ℝ) * Real.log X := by
    have hh := exceptionalLeHt ρ hX fun i => hρ i |>.1
    have hcard : (Fintype.card (supportAux_2 ρ) : ℝ) ≤ g := by
      exact_mod_cast (cardLePow_36 ρ hD hK).trans (by rw [hg]; exact Nat.le_add_right _ _)
    have hDX : (0 : ℝ) ≤ ((2 ^ 2 ^ L : ℕ) : ℝ) * Real.log X := mul_nonneg (Nat.cast_nonneg _) hLogNonneg
    have := mul_le_mul_of_nonneg_right hcard hDX
    push_cast at hh this ⊢
    nlinarith
  have hJcAux : ((((m * (E + 1) ^ s : ℕ) : ℝ) + 2) ^ E * ((supportMatrix ρ).height + 0)) ≤ J := by
    calc ((((m * (E + 1) ^ s : ℕ) : ℝ) + 2) ^ E * ((supportMatrix ρ).height + 0))
        ≤ ((((m * (E + 1) ^ s : ℕ) : ℝ) + 2) ^ E * (((2 + g * 2 ^ 2 ^ L : ℕ) : ℝ) * Real.log X)) := by
          gcongr
      _ = (((m * (E + 1) ^ s + 2) ^ E * (2 + g * 2 ^ 2 ^ L) : ℕ) : ℝ) * Real.log X := by push_cast; ring
      _ ≤ (((m + 2) ^ 2 ^ 2 ^ arithmeticOne_2 K k L : ℕ) : ℝ) * Real.log X :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnatImpl) hLogNonneg
      _ ≤ J := hJA
  have hrel : MvPolyAevalCond_2 E (J / (((m * (E + 1) ^ s : ℕ) : ℝ) + 1)) fun i => x (.inl i) := by
    have h := hgate'  (Fin s) r (supportMatrix ρ) K k (2 ^ L) l (2 * L + 4 * K + 40) g (m * (E + 1) ^ s) x V V
      J 0 hr hs hk (by rw [Fintype.card_fin]; exact hK)
      (fun i => by
        show (subst (mat74 ρ) (specIdentity ρ i)).totalDegree ≤ _
        rw [matrixEqCastRingHom]
        exact (mvPolyLeTotalDegree _ _).trans (hD i))
      (by rw [hl]; exact powBoundAux_137 K k L hKStrictBound) hl.symm.le le_rfl (hg ▸ supportMatrix_3 ρ hr hD hK)
      (supportMatrixRelativeInequalityAt ρ x V hx (fun i => (hρ i).2) hjacImpl htan) (supportMatrix_4 ρ x V htan g)
      (by rw [← hE]; exact hJcAux) hsum hSphereMem
    rw [← hE] at h
    exact h
  obtain ⟨H, hH0, ⟨hdegAux, hcoefA⟩, htRank⟩ := hint s E m J (fun i => x (.inl i)) hJ0Aux hrel
  have hκ : E ≤ 2 ^ 2 ^ arithmeticOne_2 K k L := by
    have : E ≤ (K + 3) * E ^ 2 := by nlinarith
    omega
  exact ⟨H, hH0, ⟨hdegAux.trans hκ, hcoefA⟩, htRank⟩
end Arithmetic.One
end
end

/- P.M27481 -/
section
noncomputable section
namespace Arithmetic.One
open MvPolynomial NumberField APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm
/-- 证明条件 MvPolyAevalCond_2 e' h' t。 -/ theorem arithmeticOne {σ : Type} {e e' : ℕ} {h h' : ℝ} {t : σ → ℚ} (H : MvPolyAevalCond_2 e h t) (he : e ≤ e') (hh : h ≤ h') :
    MvPolyAevalCond_2 e' h' t :=
  let ⟨P, h₁, h₂, h₃, h₄⟩ := H
  ⟨P, h₁, h₂.trans he, fun a => (h₃ a).trans hh, h₄⟩
/-- 给出 μ.elim 0 (wittVector_13 v u) 的等价表达式。 -/ theorem IdealSpanCond.elimEq_32 {Φ : Type} {v : Φ → ℚ} {b : Bool} {μ : Option (Φ × (Bool × Bool → ℤ))} {y : ℚ × ℚ × ℤ × ℤ}
    (h : IdealSpanCond v b μ y) (u : Bool × Bool → ℚˣ) (h₀ : y.2.1 ≠ 0) : μ.elim 0 (wittVector_13 v u) = adjIdeal u b y := by
  refine mul_left_cancel₀ h₀ ((h.spec u).trans ?_)
  rw [adjIdeal, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h₀, mul_assoc]
  simp
/-- 证明 (κ.evalE2 z i).2.1 非零。 -/ theorem EtaleCoord.denNeZero2 {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' W : ℕ} {κ : EtaleCoord σ s s' r}
    {z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' ℚ} (h : κ.Regular z W) (hx : ∀ l, z.x l ≠ 0) : ∀ i, (κ.evalE2 z i).2.1 ≠ 0 := by
  rintro ((((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j))
  exacts [one_ne_zero, one_ne_zero, hx l, one_ne_zero, (h.2.2 _).ne_zero, h.2.1.ne_zero, (h.2.2 _).ne_zero, one_ne_zero,
    mul_ne_zero (by split_ifs <;> positivity) (h.2.2 _).ne_zero]
/-- 选取满足所列不等式的 l'。 -/ theorem addEqPow_5 {r K k l y : ℕ} (hr : 0 < r) (hK : r ≤ K) (hk : 0 < k) (hl : 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l) :
    ∃ l', l' + (r - 1) * (l + 10 * K + 10 + 1) = r * (l - y - 4) ∧ l' ≤ l + 10 * K + 10 ∧
      2 * k * (K * (l + 10 * K + 10 - l') + 4 * (K + 1) ^ 2) ≤ l' ∧ 10 * K + 10 ≤ l := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨T, hT⟩ : ∃ T, T = (K + 1) * (y + K + 1) := ⟨_, rfl⟩
  have h₁ : r * (y + 10 * K + 15) + (y + 10 * K + 15) ≤ 15 * T :=
    (Nat.succ_mul _ _).ge.trans ((Nat.mul_le_mul (by omega : _ ≤ K + 1) (by omega : _ ≤ 15 * (y + K + 1))).trans_eq
      (by rw [hT]; ring))
  have h₂ : 100 * (k * ((K + 1) * T)) ≤ l := le_of_eq_of_le (by rw [hT]; ring) hl
  have h₃ : T ≤ k * ((K + 1) * T) := (Nat.le_mul_of_pos_left _ K.succ_pos).trans (Nat.le_mul_of_pos_left _ hk)
  have h₄ : (K + 1) ^ 2 ≤ (K + 1) * T := by
    rw [sq, hT]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (by omega : r * (y + 10 * K + 15) + (y + 4) ≤ l)
  refine ⟨t, ?_, by omega, ?_, by omega⟩
  · rw [show r * (y + 10 * K + 15) + (y + 4) + t - y - 4 = r * (y + 10 * K + 15) + t by omega, Nat.succ_sub_one,
      Nat.succ_eq_add_one]
    ring
  · have h₅ : K * (r * (y + 10 * K + 15) + (y + 4) + t + 10 * K + 10 - t) ≤ (K + 1) * (15 * T) :=
      Nat.mul_le_mul K.le_succ (by omega)
    refine (Nat.mul_le_mul_left _ (by linarith : _ ≤ 19 * ((K + 1) * T))).trans ?_
    linarith
/-- 证明条件 ArithRelativeFormCond_7。 -/ theorem bGtHc : ArithRelativeFormCond_7 := by
  classical
  rintro bGt pderiv11 midAux_2 a G G' ⟨arithmeticAux, up⟩ hM hF σ _ _ r 𝓛 K k δ l y g Q x V A J Λ hr hs hk hK hδ hy hl ha hg isInt181
    ⟨γ', _, c', r', ν, hCommuteEqUnits, hc', hr', hq, hN⟩ hJA hH hSphereMem
  obtain ⟨mono, scale, add, -⟩ := (bGt a).2.2 G arithmeticAux
  obtain ⟨l', e₁, e₂, e₃, e₄⟩ := addEqPow_5 hr (by omega : r ≤ K) hk hl
  have lt : l < 2 ^ l := Nat.lt_two_pow_self
  rw [pow_succ] at ha
  have sec := fun γ Φ ψ 𝓜 𝒩 j I => midAux_2 σ γ Φ ψ (Fintype.card σ) r r' K δ l y l' 𝓛 𝓜 𝒩 j I hr hK hy e₁
  have hPowEqLeMulOfPosLeft : l + 10 * K + 10 ≤ K * 2 ^ l * (l + 10 * K + 10) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have Wa : K * 2 ^ l * (l + 10 * K + 10) ≤ a ^ 3 := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  generalize K * 2 ^ l * (l + 10 * K + 10) = W at sec hPowEqLeMulOfPosLeft Wa
  generalize l + 10 * K + 10 = D at sec hPowEqLeMulOfPosLeft e₂ e₃
  have pa : ∀ e ≤ 100, a ^ e ≤ G^[1] g := fun e he => scale 0 g a e (by omega) (he.trans (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))
  have K1 : K ≤ G^[1] g := le_trans (by rw [pow_one]; omega) (pa 1 (by norm_num))
  have unifIffSr : W ≤ G^[1] g := Wa.trans (pa 3 (by norm_num))
  have n₁ : _ ≤ G^[2] g := (add 1 g K W K1 unifIffSr).1
  have n₂ : _ ≤ G^[2] g := (add 1 g (G g) K le_rfl K1).1
  have n₃ : _ ≤ G^[2] g := (add 1 g W W unifIffSr unifIffSr).1
  have n₄ : _ ≤ G^[3] g := (add 2 g ((W + 1) ^ 2) (K + 1) (by nlinarith) (by omega)).1
  have hSummableEq : G (G^[2] g) = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have hValueNeZero_33 : _ ≤ G^[4] g := (add 3 g _ _ le_rfl le_rfl).1
  have hPowEqMono_6 : G^[4] g ≤ G' g := (mono 4 9 g g (by norm_num) le_rfl).trans (up g)
  have hPowEqMono_3 : G^[2] g ≤ G^[3] g := mono 2 3 g g (by norm_num) le_rfl
  clear mono scale add pa up
  generalize G^[2] g = g₂ at *
  generalize G^[3] g = g₃ at *
  have hValueNonneg_39 : 0 ≤ Λ := by
    obtain ⟨-, -, m₀, m₁, -, -, h, -⟩ := hN
    exact le_trans (by exact_mod_cast Real.log_natCast_nonneg (m₀ * m₁)) h
  have H1 : 1 + Λ ≤ 𝓛.height + Λ := add_le_add (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))) le_rfl
  have facBd : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (𝓛.height + Λ) ≤ J := fun t h => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hJA
    exact_mod_cast h.trans ((Nat.mul_le_mul_left _ (Nat.lt_pow_self (by omega : 1 < Q + 2)).le).trans
      ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))))
  have IsNoetherianRingIsAlgCond : Q + 2 ≤ (Q + 2) ^ g₃ := Nat.le_self_pow (by omega) _
  have HJ : 𝓛.height + Λ ≤ J := by simpa using facBd 1 (Nat.mul_pos (by omega) (by omega))
  have J0A : 0 ≤ J := by linarith
  obtain ⟨u, infPlace, κ₁, u₁, lamSm, u₃, u₄, u₅⟩ := pderiv11 σ r r' _ K k D W l' 𝓛 (Fintype.equivFin σ).symm x V A ν J Λ hr hK hk e₂ hPowEqLeMulOfPosLeft e₃
    isInt181 hN ((mul_le_mul_of_nonneg_left H1 (Nat.cast_nonneg _)).trans
      (facBd _ (le_trans (by rw [mul_assoc, mul_comm (K + 1)]; omega) (Nat.le_mul_of_pos_left _ (by omega))))) hH hSphereMem
  rcases hM σ γ' _ r r' δ g D W l' 𝓛 (Fintype.equivFin σ).symm c' x V A ν Λ hs (by omega) hr' e₂ hPowEqLeMulOfPosLeft Wa hg hCommuteEqUnits hc' hδ isInt181 hN hq
    with h | ⟨γ, Φ, ψ, _, _, _, 𝓜, I, c, j, 𝒩, ϑ, v, val, size, sat, hc, mulEqCard, pt, hvAux, hz, all⟩
  · refine arithmeticOne h (by omega) ((le_div_iff₀' (by positivity)).2 ?_)
    have := facBd ((Q + 1) * G g) (Nat.mul_le_mul (by omega) (by omega))
    push_cast at this
    linarith
  choose f₀ hf₀ using fun w => all _ (lamSm _ (.inl ⟨w, rfl⟩))
  choose f₁ hf₁ using fun w => all _ (lamSm _ (.inr ⟨w, rfl⟩))
  obtain ⟨-, -, rep⟩ := mulEqCard ℚ c _ ϑ v sat pt
  rw [hz] at rep
  have partEnt := fun f i => ((rep f).2.2 i).elimEq_32 u (EtaleCoord.denNeZero2 (rep f).1 isInt181.ne_zero i)
  have mvP4 := fun f => (rep f).2.1.elimEq_32 u (pow_ne_zero _ ((rep f).1.2.2 _).ne_zero)
  have le : G g ≤ g₂ := by omega
  have valLePow : ∀ {ι : Type} {P : MvPolynomial ι ℤ}, BddDegA (G g) P → BddDegA g₂ P := fun h =>
    ⟨h.1.trans le, h.2.trans (Nat.pow_le_pow_right two_pos le)⟩
  have deg : ∀ {p : ℕ} [Fact p.Prime] {ι : Type} {P : psIdl (APF.ResGeo.PFC p) fun _ : ι => 2 ^ l + 1},
      P ∈ smDep p _ _ 1 (20 * K * W : ℕ) → P ∈ smDep p _ _ 1 g₂ := fun h =>
    depIffSupp.2 fun b hb => (depIffSupp.1 h b hb).trans (Nat.cast_le.2 (by linarith))
  obtain ⟨v₁, v₂, v₃, hExistsCongr, hClasses, hClasses_3, hClasses_2⟩ := val
  have cs : 𝓛.s ≤ Fintype.card σ := (Fintype.card_fin _).ge.trans (Fintype.card_le_of_embedding 𝓛.e)
  refine arithmeticOne (hF γ Φ _ ψ _ _ 𝓜 I 𝒩.classes (2 ^ l + 1) g₂ Q ⟨v₁, v₂, v₃.trans le, valLePow hExistsCongr,
    ⟨hClasses.1.trans le, fun i => valLePow (hClasses.2 i)⟩, fun f => ⟨(hClasses_3 f).1.trans le, fun i => valLePow ((hClasses_3 f).2 i)⟩, fun b => valLePow (hClasses_2 b)⟩
    ⟨size.1.trans le, fun f i => ⟨(size.2 f i).1.trans le, fun b μ h => ((size.2 f i).2 b μ h).trans le⟩⟩ hs (Nat.succ_pos _)
    (fun p _ hp c hc Ω _ _ T Θ v h₁ h₂ => ?_) ℚ (by rw [Module.finrank_self]; omega) J c _ ϑ v u f₀ f₁ ?_ (fun i => ?_) sat pt
    (fun f => (hvAux f).trans ?_) (fun b => (u₁ b).trans (mul_le_mul_of_nonneg_right ?_ J0A)) (fun w i => ?_) (fun w i => ?_) ?_)
    (by omega) le_rfl
  · obtain ⟨P, P₁, P₂, P₃⟩ := sec γ Φ ψ 𝓜 𝒩 j I mulEqCard p (by omega) c hc Ω T Θ v h₁ h₂
    exact ⟨P, deg P₁, P₂, fun f => let ⟨R, R₁, R₂⟩ := P₃ f; ⟨R, deg R₁, R₂⟩⟩
  · have := facBd ((Q + 2) ^ g₃) (Nat.le_mul_of_pos_right _ (by omega))
    rw [hSummableEq, discr_rat, Int.cast_one, abs_one, Real.log_one]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans this
  · have := facBd ((Q + 2) ^ g₃ * G g) (Nat.mul_le_mul_left _ (by omega))
    rw [hSummableEq]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (hc i) (by positivity)).trans (by rwa [← mul_assoc])
  · have h₁ : ∑ l, AbcStatement.ht (x l) ≤ K * J := by simpa [AbcStatement.ht] using hH
    have h₂ : (G g * (K + 1) : ℝ) ≤ g₂ := by exact_mod_cast (by linarith : G g * (K + 1) ≤ g₂)
    linarith [mul_le_mul_of_nonneg_left (add_le_add HJ h₁) (Nat.cast_nonneg (α := ℝ) (G g)), mul_le_mul_of_nonneg_right h₂ J0A]
  · exact_mod_cast (by omega : 4 * K + 1 ≤ g₂)
  · exact (congrArg w (partEnt _ i)).trans_le (hf₀ w ▸ u₃ w i)
  · exact (congrArg w (partEnt _ i)).trans_le (hf₁ w ▸ u₄ w i)
  · have e : ∀ f, 𝒩.classes.mvP4 v u f = _ := mvP4
    have h : J ≤ infinitePlaceMult_2 (𝒩.classes.mvP4 v u) f₀ f₁ := by simpa only [infinitePlaceMult_2, e, hf₀, hf₁] using u₅
    exact h.trans (le_mul_of_one_le_left (J0A.trans h) (Nat.one_le_cast.2 (by omega)))
end Arithmetic.One
end
end

/- P.M27645 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.MatFld
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
/-- 规定分子分母的多项式规模界。 -/ def MvPolyQuotOfSizeCond : Prop := MvPolyBddDegreeCond → ∀ (g e : ℕ) (τ Ψ K : Type) [Fintype Ψ] [Field K] (w : τ → K)
  (q : Ψ → K) (P Q : MvPolynomial (τ ⊕ Ψ) ℤ), (∀ f, QuotOfSize e w (q f)) → BddDegA g P → BddDegA g Q →
  aeval (Sum.elim w q) Q ≠ 0 →
    QuotOfSize (2 * (g + 1) * (card Ψ * e + 1)) w (aeval (Sum.elim w q) P / aeval (Sum.elim w q) Q)
/-- 规定 MvPolyBddDegreeCond_3 的适用条件。 -/ def NumDenCond : Prop := MvPolyBddDegreeCond → ∀ (g e : ℕ) (τ Ψ K S : Type) [Fintype Ψ] [Field K] [CommRing S]
  (y : τ → K) (w : τ → S) (num den : Ψ → MvPolynomial τ ℤ) (q : Ψ → K) (q' : Ψ → S),
  (∀ f, BddDegA e (num f) ∧ BddDegA e (den f)) → (∀ f, aeval y (den f) ≠ 0 ∧ aeval y (den f) * q f = aeval y (num f)) →
  (∀ f, IsUnit (aeval w (den f)) ∧ aeval w (den f) * q' f = aeval w (num f)) →
  MvPolyBddDegreeCond_3 (2 * (g + 1) * (card Ψ * e + 1)) y w → MvPolyBddDegreeCond_3 g (Sum.elim y q) (Sum.elim w q')
/-- 规定分子分母的多项式规模界。 -/ def MatrixMvPolyCond_2 : Prop := MvPolyBddDegreeCond → ∀ (g : ℕ) (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Field K] (w : τ → K)
  (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (y : ι → K), (∀ i j, BddDegA g (M i j)) →
  (∀ i, BddDegA g (b i)) → (∀ u : ι → K, (∀ i, ∑ j, aeval w (M i j) * u j = 0) → u = 0) →
  (∀ i, ∑ j, aeval w (M i j) * y j = aeval w (b i)) → ∀ j, QuotOfSize ((card ι + 1) * (g + card ι + 1)) w (y j)
/-- 逐一检验参数所需的条件。 -/ def MatrixRelativeInequalityAtCond : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 σ r)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ), 𝓛.CardAbs g → 𝓛.RelativeAt x V A →
  ∀ l, (∀ i, QuotOfSize (arithmeticVariants_2 (card σ + r) g) (Sum.elim 𝓛.c x) (V i l)) ∧
    ∀ k, QuotOfSize (arithmeticVariants_2 (card σ + r) g) (Sum.elim 𝓛.c x) (A k l)
/-- 规定所列各项条件。 -/ def EtaleCoordinatesEvalEq : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ) (κ : EtaleCoord σ s s' r)
  (S S' : Type) [CommRing S] [CommRing S'] (f : S →+* S') (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' S),
  (∀ i, κ.mvPolyAux_31 (z.map f) i = f (κ.mvPolyAux_31 z i)) ∧ κ.algMap (z.map f) = f (κ.algMap z) ∧
    (∀ i, κ.evalE2 (z.map f) i = Prod.map f (Prod.map f id) (κ.evalE2 z i)) ∧
    κ.mvP4 (z.map f) D W l' = Prod.map f (Prod.map f id) (κ.mvP4 z D W l')
/-- 规定所列各项高度条件。 -/ def EtaleCoordinatesCardCond_2 : Prop := MvPolyBddDegreeCond → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ)
  (κ : EtaleCoord σ s s' r), s' ≤ card σ → κ.ShiftCond W →
  let z := mvPolyAux_83 (σ ⊕ Fin r) s s' r'
  let b := arithmeticAbelianHeights_6 (card σ + r) W D l'
  (∀ i, BddDegA b (κ.mvPolyAux_31 z i)) ∧ BddDegA b (κ.algMap z) ∧
    (∀ i, BddDegA b (κ.evalE2 z i).1 ∧ BddDegA b (κ.evalE2 z i).2.1) ∧
    BddDegA b (κ.mvP4 z D W l').1 ∧ BddDegA b (κ.mvP4 z D W l').2.1
/-- 规定所列各项基数条件。 -/ def EtaleCoordinatesShiftCond : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ),
  {κ : EtaleCoord σ s s' r | κ.ShiftCond W}.Finite ∧
    Set.ncard {κ : EtaleCoord σ s s' r | κ.ShiftCond W} ≤ arithmeticVariants_3 (card σ + r) s' W
/-- 要求存在满足所列不等条件的 span。 -/ def MatrixVecMulCond : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) (A : Matrix (Fin s') σ ℚ)
  (ν : Matrix (Fin r') σ ℚ), (∀ z : σ → ℚ, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0
/-- 规定条件 MatrixRelativeInequalityAtCond。 -/ def ArithVariantsCond : Prop := MvPolyBddDegreeCond → MatrixMvPolyCond_2 → MatrixRelativeInequalityAtCond
end Arithmetic.Variants.TowerComparisons.MatFld
end
end

/- P.M90271 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.MatFld
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
/-- 汇集 size、degree 等数据。 -/ structure MatrixClassesData {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : IsAlgClosedCharZeroCond_2 σ r)
    (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) : Prop where
  size : 𝓛.CardAbs g
  degree : ∀ i, (subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : 𝓛.RelativeAt x V A
  normal : ∀ b, 𝓛.DerivationPderivCond x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = arithmeticRelativeForm 𝒩.ε x V A ν
  named : ∀ k φ, evalEqUniv 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (matrixDependent fun i => subst 𝓛.c (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
    else derivationAux_2 𝓛.c (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det
  span : ∃ p, q (nm p) = (Matrix.of fun i j => Sum.elim ((arithmeticRelativeForm 𝒩.ε x V A ν).A (.inl i))
    ((arithmeticRelativeForm 𝒩.ε x V A ν).ν (.inl i)) (𝒩.span j)).det
  chartShiftCond : ∀ f, (𝒩.chartA f).ShiftCond W
  matrixGt : ∀ f, (∃ p, q (nm p) = (𝒩.chartA f).algMap (arithmeticRelativeForm 𝒩.ε x V A ν)) ∧
    ∀ i, ∃ p, q (nm p) = (𝒩.chartA f).mvPolyAux_31 (arithmeticRelativeForm 𝒩.ε x V A ν) i
  classes : ∀ f, (𝒩.classes.β f).1 ∈ Set.range nm ∧ ∀ i μ, 𝒩.classes.z f i = some μ → μ.1 ∈ Set.range nm
  addSubgroupAux_4 : ∀ f, IdealSpanCond q (𝒩.chartA f).real (some (𝒩.classes.β f))
      ((𝒩.chartA f).mvP4 (arithmeticRelativeForm 𝒩.ε x V A ν) D W l') ∧
    ∀ i, IdealSpanCond q (𝒩.chartA f).real (𝒩.classes.z f i) ((𝒩.chartA f).evalE2 (arithmeticRelativeForm 𝒩.ε x V A ν) i)
/-- 规定所列各项总次数条件。 -/ def MatrixCond_10 : Prop := MvPolyBddDegreeCond → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S) (v : Φ → S),
  MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν q nm →
  MvPolyBddDegreeCond_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  (∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  (∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, derivationAux_2 c z.x (𝓛.ρ i) = 0 ∧ (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) ∧
    IsUnit (eval z.x (matrixDependent fun i => subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, derivationAux_2 c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else derivationAux_2 c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det
/-- 规定所列各项导子条件。 -/ def MatrixCond_11 : Prop := MvPolyBddDegreeCond → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν q nm →
  MvPolyBddDegreeCond_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l, derivationAux_2 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧ (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, derivationAux_2 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det
/-- 规定所列各项张成空间条件。 -/ def MatrixCond_12 : Prop := MvPolyBddDegreeCond → EtaleCoordinatesEvalEq → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν q nm →
  MvPolyBddDegreeCond_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.chartA f).Regular z W ∧ IdealSpanCond v (𝒩.chartA f).real (some (𝒩.classes.β f)) ((𝒩.chartA f).mvP4 z D W l') ∧
    ∀ i, IdealSpanCond v (𝒩.chartA f).real (𝒩.classes.z f i) ((𝒩.chartA f).evalE2 z i)
end Arithmetic.Variants.TowerComparisons.MatFld
end
end

/- P.M20765 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.MatFld
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One Arithmetic.V.WittTaylorExpansion
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)
/-- 用幂定义 arithmeticVariants_5。 -/ def arithmeticVariants_5 (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (arithmeticVariants_3 N s' W + 1)
/-- 用高度定义 arithmeticVariants_4。 -/ def arithmeticVariants_4 (N g W D l' : ℕ) : ℕ :=
  100 * (arithmeticAbelianHeights_6 N W D l' + arithmeticVariants_2 N g + 3) * (N + 1) ^ 2 * (arithmeticVariants_2 N g + g + 2)
/-- 取值为 (a + g + 2) ^ (5 * a + 50)。 -/ def arithmeticVariants_36 (a g : ℕ) : ℕ := (a + g + 2) ^ (5 * a + 50)
/-- 用多项式取值定义 aevalMatrixDependent。 -/ def aevalMatrixDependent {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (ε : Fin s ≃ σ) (W D l' : ℕ)
    (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set ℚ :=
  let z := arithmeticRelativeForm ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = evalEqUniv z k) ∨ y = aeval x (matrixDependent fun i => subst 𝓛.c (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else derivationAux_2 𝓛.c (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : EtaleCoord σ s 𝓛.s r, κ.Regular z W ∧ (y = κ.algMap z ∨ (∃ i, y = κ.mvPolyAux_31 z i) ∨
      y = (κ.mvP4 z D W l').1 / (κ.mvP4 z D W l').2.1 ∨ ∃ i, y = (κ.evalE2 z i).1 / (κ.evalE2 z i).2.1))}
/-- 按构造子分别给出 mvPolyAux_104 的值。 -/ def mvPolyAux_104 {σ : Type} {r : ℕ} (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)
/-- 规定所列各项多项式取值条件。 -/ def MatrixSpanCond : Prop := MvPolyBddDegreeCond → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' g D W l' : ℕ)
  (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.CardAbs g → 𝓛.RelativeAt x V A → r' ≤ card σ →
  (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) →
  let P := aevalMatrixDependent 𝓛 ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ arithmeticVariants_5 (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, QuotOfSize (arithmeticVariants_4 (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y
/-- 逐一检验参数所需的条件。 -/ def RelativeInequalityAtBddDegree : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (c' : γ' → ℚ)
  (x : σ ⊕ Fin r → ℚ) V A, 𝓛.CardAbs g → 𝓛.RelativeAt x V A → (∀ i, BddDegA g (mvPolyAux_104 𝓛 γ' i)) ∧
    AevalPderivCond (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => subst (Sum.elim 𝓛.c c') (mvPolyAux_104 𝓛 γ' i)) x
/-- 规定 MatPosBits 的适用条件。 -/ def ModelIdealCond_7 : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (𝓜 : BinGauss γ 𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → ℚ) (matrixMvPoly : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), AevalCondIsUnitCond 𝓜 I → q ∘ co = x →
  MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, BddDegA e (num f) ∧ BddDegA e (den f) ∧ derivationAux_2 (Sum.elim 𝓛.c c') x (den f) ≠ 0 ∧
    derivationAux_2 (Sum.elim 𝓛.c c') x (den f) * q (sym f) = derivationAux_2 (Sum.elim 𝓛.c c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), AevalCond_2 I c → IsPointAux 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (derivationAux_2 (c ∘ matrixMvPoly) (v ∘ co) (den f)) ∧
      v (sym f) * derivationAux_2 (c ∘ matrixMvPoly) (v ∘ co) (den f) = derivationAux_2 (c ∘ matrixMvPoly) (v ∘ co) (num f)) →
    (∀ h, BddDegA (2 * (arithmeticVariants (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      derivationAux_2 (Sum.elim 𝓛.c c') x h = 0 → derivationAux_2 (c ∘ matrixMvPoly) (v ∘ co) h = 0) →
    𝒩.MatPosBits 𝓛 δ D W l' (c ∘ matrixMvPoly ∘ Sum.inl) T v
/-- 规定所列各项幂条件。 -/ def ArithVariantsCond_99 : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + arithmeticVariants_5 N s' W ≤ arithmeticVariants_36 a g ∧ arithmeticVariants_4 N g W D l' ≤ arithmeticVariants_36 a g ∧
    2 * (arithmeticVariants N g W D l' + 1) * (arithmeticVariants_5 N s' W * arithmeticVariants_4 N g W D l' + 1) ≤ arithmeticVariants_36 a g ∧
    arithmeticVariants_3 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ arithmeticVariants_36 a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤ arithmeticVariants_36 a g ∧
    arithmeticVariants_36 a g ≤ arithmeticAux a g
/-- 规定条件 MatrixSpanCond。 -/ def MatrixCondCond_3 : Prop := MatrixRelativeInequalityAtCond → MvPolyQuotOfSizeCond → EtaleCoordinatesEvalEq → EtaleCoordinatesCardCond_2 → EtaleCoordinatesShiftCond →
  MatrixSpanCond
/-- 规定条件 ModelIdealCond_7。 -/ def MatrixCondCond_4 : Prop := MvPolyBddDegreeCond → NumDenCond → MatrixCond_10 → MatrixCond_11 → MatrixCond_12 → EtaleCoordinatesEvalEq →
  ModelIdealCond_7
/-- 规定条件 ArithRelativeFormCond。 -/ def ArithVariantsCond_101 : Prop := RelativeInequalityAtBddDegree → MatrixSpanCond → MatrixVecMulCond → EtaleCoordinatesShiftCond → ModelIdealCond_7 → ArithVariantsCond_99 →
  ArithRelativeFormCond
end Arithmetic.Variants.TowerComparisons.MatFld
end
end

/- P.M24606 -/
section
namespace Arithmetic.Variants.TowerComparisons.MatFld
open Arithmetic.V.SubIffFam Arithmetic.One
/-- 取值为 (a + g + 2) ^ (6 * a + 50)。 -/ def arithmeticVariants_6 (a g : ℕ) : ℕ := (a + g + 2) ^ (6 * a + 50)
/-- 规定所列各项幂条件。 -/ def ArithVariantsCond_3 : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + arithmeticVariants_5 N s' W ≤ arithmeticVariants_6 a g ∧ arithmeticVariants_4 N g W D l' ≤ arithmeticVariants_6 a g ∧
    2 * (arithmeticVariants N g W D l' + 1) * (arithmeticVariants_5 N s' W * arithmeticVariants_4 N g W D l' + 1) ≤ arithmeticVariants_6 a g ∧
    arithmeticVariants_3 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ arithmeticVariants_6 a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤ arithmeticVariants_6 a g ∧
    arithmeticVariants_6 a g ≤ arithmeticAux a g
/-- 规定条件 ArithRelativeFormCond。 -/ def ArithVariantsCond_2 : Prop := RelativeInequalityAtBddDegree → MatrixSpanCond → MatrixVecMulCond → EtaleCoordinatesShiftCond → ModelIdealCond_7 → ArithVariantsCond_3 →
  ArithRelativeFormCond
end Arithmetic.Variants.TowerComparisons.MatFld
end

/- P.M23389 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.MatFld
namespace MatrixVecMulCond
/-- 由 elim 构造 mvPIffEval。 -/ def mvPIffEval {σ : Type} {s' r' : ℕ} (A : Matrix (Fin s') σ ℚ) (ν : Matrix (Fin r') σ ℚ) :
    Fin s' ⊕ Fin r' → σ → ℚ :=
  Sum.elim (fun a => A a) (fun b => ν b)
/-- 化简左端为 ⊤。 -/ theorem submodEqTop_7 {σ : Type} [Fintype σ] {s' r' : ℕ} (A : Matrix (Fin s') σ ℚ)
    (ν : Matrix (Fin r') σ ℚ) (h : ∀ z : σ → ℚ, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) :
    Submodule.span ℚ (Set.range (mvPIffEval A ν)) = ⊤ := by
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
/-- 证明条件 MatrixVecMulCond。 -/ theorem hspanExistsLinearIndependent : MatrixVecMulCond := by
  intro σ _ _ s' r' A ν h
  obtain ⟨κ, a, -, hspanA, hli⟩ := exists_linearIndependent' ℚ (mvPIffEval A ν)
  have htop : ⊤ ≤ Submodule.span ℚ (Set.range (mvPIffEval A ν ∘ a)) := by
    rw [hspanA, submodEqTop_7 A ν h]
  let e : σ ≃ κ := (Pi.basisFun ℚ σ).indexEquiv (Module.Basis.mk hli htop)
  refine ⟨a ∘ e, ?_⟩
  have hcol : LinearIndependent ℚ
      (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col := by
    have : (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col =
        (mvPIffEval A ν ∘ a) ∘ e := by
      funext j i
      simp only [Matrix.col_apply, Matrix.of_apply, Function.comp_apply, mvPIffEval]
      cases a (e j) <;> rfl
    rw [this]
    exact hli.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hcol) |>.ne_zero
end Arithmetic.Variants.TowerComparisons.MatFld
end
end

end

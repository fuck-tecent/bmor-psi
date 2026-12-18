import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders4
import Conjectures.Goldbach.AlreadSlopeTwo.PrimeErrors
import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders5
import Conjectures.Goldbach.AlreadSlopeTwo.SlopeTwoReduction2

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

/-! 控制素数处约化的误差，用距离三角不等式把估计传递给附近的点。 迭代多项式的消失条件，寻找使零空间中各式同时消失的素数。 沿超滤子研究归一化随机变量的极限，比较概率分布和高度界。 -/

section -- P.M79558
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH
open APF APF.Ultralimits RMA
/-- 规定指数函数所需满足的全称条件。 -/ def SubmodFamCond_4 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
    LocMes Z z π → FamA S Z (π + ∑ α, 2 * Real.exp (n * S.real18 - z α)) 0
/-- 要求满足 FamA S (sm42 Z α γ β χ) p (m + 2 * T)。 -/ def SubmodFamCond_3 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    FamA S Z p m → α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T → FamA S (sm42 Z α γ β χ) p (m + 2 * T)
/-- 规定矩阵所需满足的全称条件。 -/ def SubmodMatrixCond_8 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → sm16) (p m m' : ℝ) (M : Matrix τ σ ℤ),
    FamA S Z p m → S.EvalGtNcard m' (fun P => Function.Surjective (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVec) → FamA S (fun β ω => ∑ α, M β α * Z α ω) p (m + m')
/-- 规定极化配对所需满足的全称条件。 -/ def HtTransferA : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (y y' : A.M.F), S.SmH y → S.SmH y' → S.EvalGtNcard S.lamBinEntropy_2 fun P => A.scalarIm P y y' ≤ S.η ∧
      dist (A.reduceFil P (APF.RMA.box y y')) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')) ≤ S.algIndepEqZero ∧
      dist y y' ≤ dist (A.reduceFil P y) (A.reduceFil P y') + S.algIndepEqZero ∧ cPair (A.reduceFil P y) (A.reduceFil P y') ≤ cPair y y' + S.algIndepEqZero ^ 2 / 2
/-- 限制 dist (S.ζ P E a) (S.ζ P E' a) 的上界。 -/ def SubmodPrimesCond_2 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (P : Nat.Primes) (E E' : σ → MSS → ZMod ((P : ℕ) ^ n)) (p p' : ℝ) (a : σ × Fin n → ℝ≥0),
    P ∈ S.W → ZMod2 ((P : ℕ) ^ n) Z E p → ZMod2 ((P : ℕ) ^ n) Z E' p' → p + p' ≤ 1 / 2 → dist (S.ζ P E a) (S.ζ P E' a) ≤ (∑ x, (a x : ℝ)) * S.binBd (p + p')
/-- 规定半径所需满足的全称条件。 -/ def PrimesSubmodCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (P : Nat.Primes) (E : σ → MSS → ZMod ((P : ℕ) ^ n)) (a b : σ × Fin n → ℝ≥0),
    P ∈ S.W → LocU (fun ω α => E α ω) → dist (S.ζ P E a) (S.ζ P E b) = valLtOne S a b ∧ radius (S.ζ P E a) = valLtOne S a 0 ∧
      cPair (S.ζ P E a) (S.ζ P E b) = singleLe S (fun x => (a x : ℝ)) fun x => (b x : ℝ)
/-- 限制 valLtOne S a b ^ 2 的上界。 -/ def ArithInlCondCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (a b : σ × Fin n → ℝ≥0),
    valLtOne S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2
/-- 要求存在 y 使 A.IsFinGenerated y。 -/ def SubmodSizesCond_2 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (π p : ℝ) (α : σ) (j : Fin n) (ξ : ℝ≥0),
    z α ∈ S.sizes → Sized (Z α) (z α) π → S.real26 + π + p ≤ 1 / 2 → ∃ y, A.IsFinGenerated y ∧ BinFm.IntStep y (⌈(ξ : ℝ) * S.hEvenA⌉₊ + 1) ∧
      d.D y ≤ ξ * ((1 + S.hL) * ((j : ℕ) + 1) * S.κ * z α + S.logAck) ∧ ∀ P ∈ S.W, ∀ E, ZMod2 ((P : ℕ) ^ n) Z E p →
        dist (A.reduceFil P y) (S.ζ P E (Pi.single (α, j) ξ)) ≤ ξ * (S.eL + S.binBd (S.real26 + π + p)) + 2
/-- 要求存在 y 使 A.IsFinGenerated y。 -/ def SubmodSizesCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (π p : ℝ) (a : σ × Fin n → ℝ≥0) (r : ℕ),
    (∀ α, z α ∈ S.sizes ∧ Sized (Z α) (z α) π) → (∀ x, ⌈(a x : ℝ) * S.hEvenA⌉₊ + 1 ≤ r) → Fintype.card (σ × Fin n) * r ≤ S.ratFuncSubmodule → S.real26 + π + p ≤ 1 / 2 →
    ∃ y, A.IsFinGenerated y ∧ BinFm.IntStep y (Fintype.card (σ × Fin n) * r) ∧ d.D y ≤ htKImpl S z a ∧
      SmBd S Z a y ((∑ x, (a x : ℝ)) * (S.eL + S.binBd (S.real26 + π + p)) + Fintype.card (σ × Fin n) * (2 + S.algIndepEqZero)) p
        (2 * htKImpl S z a / S.η)
/-- 要求 SubApp2 S (fun P E => S.ζ P E a) 等条件。 -/ def ArithInlCondCond_3 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin n → ℝ≥0), SubApp2 S (fun P E => S.ζ P E a) ∧ SubApp2 S fun P E => S.ζ' P E a
/-- 要求满足 ZModCondDistCond S Z w y e' p' m'。 -/ def SubmodCond_23 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ) (e' p' m' : ℝ), ZModCondDistCond S Z w y e p m → e ≤ e' → p' ≤ p → m ≤ m' → ZModCondDistCond S Z w y e' p' m'
/-- 规定ZModCondDistCond所需满足的全称条件。 -/ def SubmodCond_37 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ), ZModCondDistCond S Z w y e p m → ZModCondDistCond S Z (fun P E => (w P E).negShift) y.negShift e p m
/-- 要求 dist (A.reduceFil P (g • y)) (w P E) ≤ e。 -/ def SubmodLocCond_7 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ), ZModCondDistCond S Z w y e p m → SubApp2 S w → (∀ α, Loc (Z α)) →
    S.EvalGtNcard m fun P => ∀ (g : sgEquiv) E, ZMod2 ((P : ℕ) ^ n) (submodAux_21 g Z) E p → dist (A.reduceFil P (g • y)) (w P E) ≤ e
/-- 规定ZModCondDistCond所需满足的全称条件。 -/ def SubmodSubgroupEquivCond_6 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ) (g : sgEquiv), ZModCondDistCond S Z w y e p m → SubApp2 S w → (∀ α, Loc (Z α)) → ZModCondDistCond S (submodAux_21 g Z) w (g • y) e p m
/-- 要求满足 ZModCondDistCond S Z' w y e (p - π) m。 -/ def SubmodCond_33 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ) (Z' : σ → sm16) (π : ℝ), ZModCondDistCond S Z w y e p m → saMvP Z Z' π → ZModCondDistCond S Z' w y e (p - π) m
/-- 要求满足 ZModCondDistCond S Z w y' (e + e') p m。 -/ def SubmodDistCond_2 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ) (y' : A.M.F) (e' : ℝ), ZModCondDistCond S Z w y e p m → dist y' y ≤ e' → ZModCondDistCond S Z w y' (e + e') p m
/-- 要求满足 ZModCondDistCond S Z w' y (e + e') p m。 -/ def SubmodDistCond_3 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ) (w' : MvPolyIsAlgCond A n σ) (e' : ℝ), ZModCondDistCond S Z w y e p m →
    (∀ P ∈ S.W, ∀ E, LocU (fun ω α => E α ω) → dist (w P E) (w' P E) ≤ e') → ZModCondDistCond S Z w' y (e + e') p m
/-- 规定模整数环所需满足的全称条件。 -/ def SubmodPrimesCond_3 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → sm16) (Y : τ → sm16) (v : MvPolyIsAlgCond A n τ) (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))), ZModCondDistCond S Y v y e p m → S.EvalGtNcard m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (Z α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Y β ω : ZMod ((P : ℕ) ^ n))) →
    ZModCondDistCond S Z (fun P E => v P fun β ω => Φ P (fun α => E α ω) β) y e p (m + m')
/-- 规定和所需满足的全称条件。 -/ def SubmodCond_34 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ) (w' : MvPolyIsAlgCond A n σ) (y' : A.M.F) (e' m' : ℝ),
    ZModCondDistCond S Z w y e p m → ZModCondDistCond S Z w' y' e' p m' → S.SmH y → S.SmH y' →
    ZModCondDistCond S Z (fun P E => (APF.RMA.box (w P E) (w' P E))) (APF.RMA.box y y') (e + e' + S.algIndepEqZero) p (m + m' + S.lamBinEntropy_2)
/-- 要求存在满足距离条件的 P。 -/ def SubmodMCond_2 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ) (w' : MvPolyIsAlgCond A n σ) (y' : A.M.F) (e' m' m'' : ℝ),
    ZModCondDistCond S Z w y e p m → ZModCondDistCond S Z w' y' e' p m' → S.SmH y → S.SmH y' → FamA S Z p m'' → m + m' + m'' + S.lamBinEntropy_2 < S.W.card →
    ∃ P ∈ S.W, ∃ E, LocU (fun ω α => E α ω) ∧ |dist y y' - dist (w P E) (w' P E)| ≤ e + e' + S.algIndepEqZero
/-- 要求满足 SmBd S Z a y.negShift e p m。 -/ def SubmodCond_44 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    SmBd S Z a y e p m → SmBd S Z a y.negShift e p m
/-- 要求满足 SmBd S Z a y e p m。 -/ def SubmodRangeCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ ↪ σ) (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    SmBd S (Z ∘ i) (fun x => a (i x.1, x.2)) y e p m → (∀ x, x.1 ∉ Set.range i → a x = 0) → SmBd S Z a y e p m
/-- 规定指数函数所需满足的全称条件。 -/ def SubmodExpCond_2 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T → (∀ l, subMemL (fun j => a (α, j)) l ≤ subMemL (fun j => a (γ, j)) l) →
    (SmBd S Z a y e p m → SmBd S (sm42 Z α γ β χ) a y e p (m + 2 * T)) ∧ (SmBd S (sm42 Z α γ β χ) a y e p m → SmBd S Z a y e p (m + 2 * T))
/-- 规定指数函数所需满足的全称条件。 -/ def SubmodExpCond_4 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (β : σ → ℤ) (T : ℝ),
    SmBd S Z a y e p m → ∏ α, β α ≠ 0 → |((∏ α, β α : ℤ) : ℝ)| ≤ Real.exp T → SmBd S (fun α ω => β α * Z α ω) a y e p (m + 2 * T)
/-- 规定和所需满足的全称条件。 -/ def SubmodCond_45 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
    SmBd S Z a y e p m → SmBd S Z b y' e' p m' → S.SmH y → S.SmH y' → SmBd S Z (a + b) (APF.RMA.box y y') (e + e' + S.algIndepEqZero) p (m + m' + S.lamBinEntropy_2)
/-- 要求满足 SmBd S Z (ξ • a) (ξ • y) (ξ * e) p m。 -/ def SubmodCond_31 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0),
    SmBd S Z a y e p m → SmBd S Z (ξ • a) (ξ • y) (ξ * e) p m
/-- 规定半径所需满足的全称条件。 -/ def SubmodMCond_3 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    SmBd S Z a y e p m → SmBd S Z b y' e' p m' → S.SmH y → S.SmH y' → FamA S Z p m'' → m + m' + m'' + S.lamBinEntropy_2 < S.W.card →
    |dist y y' - valLtOne S a b| ≤ e + e' + S.algIndepEqZero ∧
      |cPair y y' - singleLe S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * valLtOne S b 0 + e' * radius y + S.algIndepEqZero ^ 2 / 2
/-- 规定多项式所需满足的全称条件。 -/ def SubmodPrimesCond_4 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ) (f : A.M.F → A.M.F) (mvPolynomialPowerSeries : ∀ P : Nat.Primes, (A.res P).M.F → (A.res P).M.F),
    (∀ P ∈ S.W, LipschitzWith 1 (mvPolynomialPowerSeries P)) → (∀ P ∈ S.W, ∀ x, A.reduceFil P (f x) = mvPolynomialPowerSeries P (A.reduceFil P x)) →
    ZModCondDistCond S Z w y e p m → ZModCondDistCond S Z (fun P E => mvPolynomialPowerSeries P (w P E)) (f y) e p m
/-- 规定半径所需满足的全称条件。 -/ def SubmodMCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    SmBd S Z a y e p m → SmBd S Z b y' e' p m' → S.SmH y → S.SmH y' → FamA S Z p m'' → m + m' + m'' + S.lamBinEntropy_2 < S.W.card →
    |cPair y.negShift y'.negShift - singleLe S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * valLtOne S b 0 + e' * radius y + S.algIndepEqZero ^ 2 / 2 + e * e'
/-- 要求 |radius y - valLtOne S a 0| ≤ e 等条件。 -/ def SubmodMCond_4 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m m'' : ℝ),
    SmBd S Z a y e p m → FamA S Z p m'' → m + m'' < S.W.card →
    |radius y - valLtOne S a 0| ≤ e ∧ |radius y.negShift - valLtOne S a 0| ≤ e ∧ |y.mom1| ≤ e
/-- 规定和式所需满足的全称条件。 -/ def SubmodCond_43 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    SmBd S Z a y e p m → ZModCondDistCond S Z (fun P E => S.ζ' P E a) y (e + S.eXA * ∑ x, (a x : ℝ)) p m
/-- 要求 A.IsFinGenerated (g • y) 等条件。 -/ def SubgroupEquivSupportMonom : Prop :=
  ∀ {A : AGG} (d : ArakDeg A) (y : A.M.F) (R : ℕ) (g : sgEquiv), A.IsFinGenerated y → BinFm.IntStep y R →
    A.IsFinGenerated (g • y) ∧ BinFm.IntStep (g • y) R ∧ d.D (g • y) = d.D y
/-- 要求 A.IsFinGenerated ((k : ℝ≥0) • y) 等条件。 -/ def SupportMonomCond_4 : Prop :=
  ∀ {A : AGG} (d : ArakDeg A) (y : A.M.F) (R k : ℕ), A.IsFinGenerated y → BinFm.IntStep y R →
    A.IsFinGenerated ((k : ℝ≥0) • y) ∧ BinFm.IntStep ((k : ℝ≥0) • y) (k * R) ∧ d.D ((k : ℝ≥0) • y) ≤ k * d.D y
/-- 要求 SubmodFamCond_4 等条件。 -/ def HeightTransferSubmodCond : Prop :=
  SubmodFamCond_4 ∧ SubmodFamCond_3 ∧ SubmodMatrixCond_8 ∧ HtTransferA ∧ SubmodPrimesCond_2 ∧ PrimesSubmodCond ∧ ArithInlCondCond ∧ SubmodSizesCond_2 ∧ SubmodSizesCond ∧ ArithInlCondCond_3 ∧
  SubmodCond_23 ∧ SubmodCond_37 ∧ SubmodLocCond_7 ∧ SubmodSubgroupEquivCond_6 ∧ SubmodCond_33 ∧ SubmodDistCond_2 ∧ SubmodDistCond_3 ∧ SubmodPrimesCond_3 ∧ SubmodCond_34 ∧ SubmodMCond_2 ∧
  SubmodCond_44 ∧ SubmodRangeCond ∧ SubmodExpCond_2 ∧ SubmodExpCond_4 ∧ SubmodCond_45 ∧ SubmodCond_31 ∧ SubmodMCond_3 ∧ SubmodMCond_4 ∧ SubmodCond_43 ∧ SubmodPrimesCond_4 ∧ SubmodMCond ∧ SubgroupEquivSupportMonom ∧ SupportMonomCond_4
/-- 要求满足 FamA S Z (π + J⁻¹) 0。 -/ def SubmodContainsSpecialLinear_4 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (b C : ℕ) (J t : ℝ) (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
    PowSqLe S b J t → LogScale n b C S.c₀ J t → LocMes Z z π → (∀ α, t ^ 2 ≤ z α) → (Fintype.card σ : ℝ) ≤ J → FamA S Z (π + J⁻¹) 0
/-- 要求存在 y 使 A.IsFinGenerated y。 -/ def SubmodContainsSpecialLinear_3 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (b C : ℕ) (J t : ℝ) (Z : σ → sm16) (z : σ → ℝ) (π : ℝ) (a : σ × Fin n → ℝ≥0),
    PowSqLe S b J t → LogScale n b C S.c₀ J t → (∀ α, z α ∈ S.sizes ∧ Sized (Z α) (z α) π) → π ≤ J ^ (-1 / 2 : ℝ) →
    ((Fintype.card σ : ℝ) * n ≤ t ^ 7) → ∑ x, (a x : ℝ) ≤ t ^ 3 → ∃ y, A.IsFinGenerated y ∧ BinFm.IntStep y ⌊t ^ (b + 16)⌋₊ ∧ S.SmH y ∧
      d.D y ≤ (1 + 3 / √(t)) * ∑ α, eNNRealLeMetric n S.κ (fun j => a (α, j)) * z α + (S.lam : ℝ) ^ 2 * J / t ^ 13 ∧
      SmBd S Z a y (S.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5)
/-- 要求 SubmodContainsSpecialLinear_4 等条件。 -/ def ArithInlCondCond_2 : Prop := SubmodContainsSpecialLinear_4 ∧ SubmodContainsSpecialLinear_3
end Arithmetic.E.InlH
end
end

section -- P.M44110
namespace Arithmetic.E.InlH
/-- 要求满足 SubmodFamCond_4。 -/ def HeightTransferCond_32 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodFamCond_4
/-- 要求满足 SubmodFamCond_3。 -/ def HeightTransferCond_38 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodFamCond_3
/-- 要求满足 SubmodMatrixCond_8。 -/ def HeightTransferCond_29 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodMatrixCond_8
/-- 要求满足 HtTransferA。 -/ def HeightTransferCond_36 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HtTransferA
/-- 要求满足 SubmodPrimesCond_2。 -/ def HeightTransferCond_28 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodPrimesCond_2
/-- 要求满足 PrimesSubmodCond。 -/ def HeightTransferCond_31 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → PrimesSubmodCond
/-- 要求满足 ArithInlCondCond。 -/ def HeightTransferCond_35 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → ArithInlCondCond
/-- 要求满足 ArithInlCondCond_3。 -/ def HeightTransferCond_51 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → ArithInlCondCond_3
/-- 要求满足 SubmodSizesCond_2。 -/ def HeightTransferCond_42 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodPrimesCond_2 → ArithInlCondCond_3 → SubmodSizesCond_2
/-- 要求满足 SubmodSizesCond。 -/
def HeightTransferCond_30 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HtTransferA → SubmodPrimesCond_2 → ArithInlCondCond_3 → SubmodSizesCond_2 → SubmodSizesCond
/-- 要求满足 SubmodCond_23。 -/ def SubmodCondCond_17 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodCond_23
/-- 要求满足 SubmodCond_37。 -/ def SubmodCondCond_20 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodCond_37
/-- 要求满足 SubmodLocCond_7。 -/ def SubmodCondCond_31 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodLocCond_7
/-- 要求满足 SubmodSubgroupEquivCond_6。 -/ def HeightTransferCond_46 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodLocCond_7 → SubmodSubgroupEquivCond_6
/-- 要求满足 SubmodCond_33。 -/ def HeightTransferCond_44 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodCond_33
/-- 要求满足 SubmodDistCond_2。 -/ def HeightTransferCond_37 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodDistCond_2
/-- 要求满足 SubmodDistCond_3。 -/ def HeightTransferCond_40 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodDistCond_3
/-- 要求满足 SubmodPrimesCond_3。 -/ def HeightTransferCond_49 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodPrimesCond_3
/-- 要求满足 SubmodCond_34。 -/ def HeightTransferCond_47 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HtTransferA → SubmodCond_34
/-- 要求满足 SubmodMCond_2。 -/ def HeightTransferCond_48 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HtTransferA → SubmodMCond_2
/-- 要求满足 SubmodCond_44。 -/ def SubmodCondCond_26 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodCond_37 → SubmodCond_44
/-- 要求满足 SubmodRangeCond。 -/ def HeightTransferCond_41 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodRangeCond
/-- 要求满足 SubmodExpCond_2。 -/ def HeightTransferCond_39 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodExpCond_2
/-- 要求满足 SubmodExpCond_4。 -/ def HeightTransferCond_43 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodExpCond_4
/-- 要求满足 SubmodCond_45。 -/ def HeightTransferCond_45 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodCond_34 → SubmodCond_45
/-- 要求满足 SubmodCond_31。 -/ def HeightTransferCond_34 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodCond_31
/-- 要求满足 SubmodMCond_3。 -/ def HeightTransferCond_33 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HtTransferA → PrimesSubmodCond → SubmodMCond_2 → SubmodMCond_3
/-- 要求满足 SubmodMCond_4。 -/ def SubmodMCondSubmod : Prop := SubmodCondZSubmod → MaxCondCardCondCond → PrimesSubmodCond → SubmodMCond_4
/-- 要求满足 SubmodCond_43。 -/ def SubmodCondSubmodCond : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodCond_43
/-- 要求满足 SubmodPrimesCond_4。 -/ def SubmodMCondCond_2 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodPrimesCond_4
/-- 要求满足 SubmodMCond。 -/ def SubmodMCondCond : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodMCond_3 → SubmodMCond_4 → SubmodMCond
/-- 要求满足 SubgroupEquivSupportMonom。 -/ def ArithInlCondCond_7 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubgroupEquivSupportMonom
/-- 要求满足 SupportMonomCond_4。 -/ def ArithInlCondCond_6 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SupportMonomCond_4
/-- 要求满足 SubmodContainsSpecialLinear_4。 -/
def ArithInlCondCond_4 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodContainsSpecialLinear_4
/-- 要求满足 SubmodContainsSpecialLinear_3。 -/
def ArithInlCondCond_5 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodContainsSpecialLinear_3
end Arithmetic.E.InlH
end

section -- P.M83151
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.ExpBd.PowSqLe
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
/-- 给出 ∑ α, 2 * Real.exp (n * real18 - z α) 的上界。 -/ theorem expLeCard2 {n : ℕ} {σ : Type} [Fintype σ] (J t real18 : ℝ) (z : σ → ℝ)
    (hJA : 20 ≤ J) (diffExp : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t) (hValueNonneg_30 : real18 = 11 * t)
    (hz : ∀ α, t ^ 2 ≤ z α) (hcard : (Fintype.card σ : ℝ) ≤ J) : ∑ α, 2 * Real.exp (n * real18 - z α) ≤ J⁻¹ := by
  have hJ0Aux : 0 < J := by linarith
  have hLog9 : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht0Aux : 0 ≤ t := by linarith
  have h3 : 3 * Real.log J = Real.log (J ^ 3) := by rw [Real.log_pow]; norm_num
  have hw : Real.exp (-(3 * Real.log J)) = (J ^ 3)⁻¹ := by
    rw [Real.exp_neg, h3, Real.exp_log (by positivity)]
  have htermA : ∀ α, 2 * Real.exp (n * real18 - z α) ≤ 2 * (J ^ 3)⁻¹ := by
    intro α
    rw [← hw]
    have h1 : (n : ℝ) * real18 - z α ≤ -(3 * Real.log J) := by
      rw [hValueNonneg_30]
      have := hz α
      nlinarith [mul_nonneg ht0Aux (sub_nonneg.2 ht)]
    have := Real.exp_le_exp.mpr h1
    linarith
  have hc0 : (0 : ℝ) ≤ 2 * (J ^ 3)⁻¹ := by positivity
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∑ α, 2 * Real.exp (n * real18 - z α) ≤ ∑ _α : σ, 2 * (J ^ 3)⁻¹ := Finset.sum_le_sum fun α _ => htermA α
    _ = (Fintype.card σ : ℝ) * (2 * (J ^ 3)⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ J * (2 * (J ^ 3)⁻¹) := mul_le_mul_of_nonneg_right hcard hc0
    _ = 2 / J * J⁻¹ := by field_simp <;> ring
    _ ≤ 1 * J⁻¹ := by
        have : 2 / J ≤ 1 := by rw [div_le_one hJ0Aux]; linarith
        exact mul_le_mul_of_nonneg_right this (inv_nonneg.2 hJ0Aux.le)
    _ = J⁻¹ := one_mul _
/-- 逐步推得条件 SubmodContainsSpecialLinear_4。 -/ theorem hclosureHcard_2 (hR : HeightTransferSubmodCond) : SubmodContainsSpecialLinear_4 := by
  obtain ⟨hclosureImpl, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π hN hB hC hz hcard
  have h := hclosureImpl S Z z π hC
  have hs := expLeCard2 (n := n) J t S.real18 z hB.hJBound hB.logBd7 hB.hPowBd14.2.1 hN.real18 hz hcard
  unfold FamA PrimesPmin.EvalGtNcard at h ⊢
  obtain ⟨B, hBc, hq⟩ := h
  refine ⟨B, hBc, fun P hP logHt8 => ?_⟩
  obtain ⟨E, hE1, hE2Aux⟩ := hq P hP logHt8
  exact ⟨E, hE1, hE2Aux.trans (by linarith)⟩
/-- 由 hR 推出 ArithInlCondCond_4。 -/ theorem hclosureHcard : ArithInlCondCond_4 := fun _ _ hR => hclosureHcard_2 hR
/-- 用反证法证明乘方的比较关系。 -/ theorem tol (J : ℝ) (hJA : 64 ≤ J) :
    J⁻¹ ^ 4 + J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) ∧ 2 * J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by
  have hJ0Aux : 0 < J := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = J ^ (-1 / 6 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.rpow_nonneg hJ0Aux.le _
  have hpowA : ∀ k : ℕ, s ^ k = J ^ (-1 / 6 * (k : ℝ)) := by
    intro k; rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux.le]
  have h6Aux : s ^ 6 = J⁻¹ := by
    rw [hpowA, show (-1 / 6 * ((6 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  have h2 : s ^ 2 = J ^ (-1 / 3 : ℝ) := by
    rw [hpowA, show (-1 / 6 * ((2 : ℕ) : ℝ)) = -1 / 3 by norm_num]
  have h3 : s ^ 3 = J ^ (-1 / 2 : ℝ) := by
    rw [hpowA, show (-1 / 6 * ((3 : ℕ) : ℝ)) = -1 / 2 by norm_num]
  have hJi : J⁻¹ ≤ 1 / 64 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hJA
  have hExpBd9 : s ≤ 1 / 2 := by
    by_contra h
    push_neg at h
    have : (1 / 2 : ℝ) ^ 6 < s ^ 6 := by gcongr
    rw [h6Aux] at this
    norm_num at this
    linarith
  have zModCastHom_3 : J⁻¹ ^ 4 = s ^ 2 * s ^ 22 := by rw [← h6Aux, ← pow_mul, ← pow_add]
  have memComplSingletonIff_2 : s ^ 22 ≤ 1 / 2 := (pow_le_of_le_one hs0 (by linarith) (by norm_num)).trans hExpBd9
  rw [← h2, ← h3, zModCastHom_3]
  have hs2Aux : 0 ≤ s ^ 2 := by positivity
  constructor
  · have e : s ^ 3 = s ^ 2 * s := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left memComplSingletonIff_2 hs2Aux, mul_le_mul_of_nonneg_left hExpBd9 hs2Aux]
  · nlinarith [mul_le_mul_of_nonneg_left hExpBd9 hs0]
/-- 求出 htKImpl S z a 的等价表达式。 -/ theorem cardEq_129 {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : htKImpl S z a = (1 + S.hL) * ∑ α, eNNRealLeMetric n S.κ (fun j => a (α, j)) * z α + S.logAck * ∑ x, (a x : ℝ) +
      Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) := by
  unfold htKImpl
  congr 1
  simp only [Ultralimits.eNNRealLeMetric, Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
/-- 化简后得到和式的等式。 -/ theorem eNNRealEq_2 {n : ℕ} {σ : Type} [Fintype σ] (κ : ℝ) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    ∑ α, eNNRealLeMetric n κ (fun j => a (α, j)) * z α = ∑ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * κ * z x.1) := by
  simp only [Ultralimits.eNNRealLeMetric, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
/-- 清除分母后证明条件 SubmodContainsSpecialLinear_3。 -/ theorem hcardCastNonneg (hW : MaxCondCardCondCond) (hR : HeightTransferSubmodCond) : SubmodContainsSpecialLinear_3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hNS⟩ := hW
  obtain ⟨-, -, -, -, -, -, -, -, hBddUniv, -, symplecticGroupAux_18, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π a hN hB hz hπ hcard ha
  obtain ⟨-, htrAux, hCardEqBy⟩ := hNS S b C J t hN hB
  have hn0Aux : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hTol := hB.hPowBd14.2.1
  have hLog12 : 20 ≤ t := by linarith
  have ht1Aux : 1 ≤ t := by linarith
  have ht0Aux : 0 ≤ t := by linarith
  have hnt : (n : ℝ) ≤ t := by linarith
  have hb20 : 20 ≤ b := hB.hBBd2
  have hJpow : t ^ (10 * (b + 30)) ≤ J := hB.hPowLeJ_3
  have htJ : t ^ 2 ≤ J := (pow_le_pow_right₀ ht1Aux (by omega)).trans hJpow
  have htsq : 400 ≤ t ^ 2 := by nlinarith only [hLog12]
  have hJBound_4 : 400 ≤ J := htsq.trans htJ
  have hJ0Aux : 0 < J := by linarith
  have ha0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun x _ => (a x).2
  have hax : ∀ x, (a x : ℝ) ≤ t ^ 3 := fun x =>
    (Finset.single_le_sum (f := fun y => (a y : ℝ)) (fun y _ => (a y).2) (Finset.mem_univ x)).trans ha
  have hK : (Fintype.card (σ × Fin n) : ℝ) ≤ t ^ 7 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcard
  have hK0 : (0 : ℝ) ≤ Fintype.card (σ × Fin n) := Nat.cast_nonneg _
  have hTranscendentalDistinct_2 : (0 : ℝ) ≤ t ^ b := by positivity
  have hL1Aux : t ^ b ≤ (S.lam : ℝ) := by rw [hN.lam]; exact Nat.le_ceil _
  have hL2 : (S.lam : ℝ) ≤ t ^ b + 1 := by rw [hN.lam]; exact (Nat.ceil_lt_add_one hTranscendentalDistinct_2).le
  have hL0Aux : (0 : ℝ) ≤ S.lam := S.lam.2
  have hPowEqOneLePow_36 : 1 ≤ t ^ b := one_le_pow₀ ht1Aux
  obtain ⟨hTol_4, hTol_3⟩ := tol J (by linarith)
  have hp0 : 0 ≤ J ^ (-1 / 3 : ℝ) := Real.rpow_nonneg hJ0Aux.le _
  have listHeightLog : 0 ≤ J ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hJ0Aux.le _
  have hπ' : max π 0 ≤ J ^ (-1 / 2 : ℝ) := max_le hπ listHeightLog
  have hz' : ∀ α, z α ∈ S.sizes ∧ Sized (Z α) (z α) (max π 0) := fun α =>
    ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩
  have hq0Aux : 0 ≤ S.real26 + max π 0 + J ^ (-1 / 3 : ℝ) := by
    have := hN.real26.1; have := le_max_right π 0; linarith
  have hq1Aux : S.real26 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 2 * J ^ (-1 / 3 : ℝ) := by
    have := hN.real26.2; linarith
  have coeffA59 : S.real26 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by linarith
  have hρ := hN.hEvenA
  have hr : ∀ x, ⌈(a x : ℝ) * S.hEvenA⌉₊ + 1 ≤ ⌈t ^ 3 * (S.hEvenA : ℝ)⌉₊ + 1 := fun x =>
    Nat.add_le_add_right (Nat.ceil_mono (mul_le_mul_of_nonneg_right (hax x) (Nat.cast_nonneg _))) 1
  have hrR : ((⌈t ^ 3 * (S.hEvenA : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ t ^ (b + 8) + 2 := by
    have h1 := Nat.ceil_lt_add_one (mul_nonneg (pow_nonneg ht0Aux 3) (Nat.cast_nonneg S.hEvenA))
    have h2 : t ^ 3 * (S.hEvenA : ℝ) ≤ t ^ (b + 8) := by
      calc t ^ 3 * (S.hEvenA : ℝ) ≤ t ^ 3 * t ^ (b + 5) := mul_le_mul_of_nonneg_left hρ (by positivity)
        _ = t ^ (b + 8) := by ring
    push_cast
    linarith
  have hKr : (((Fintype.card (σ × Fin n)) * (⌈t ^ 3 * (S.hEvenA : ℝ)⌉₊ + 1) : ℕ) : ℝ) ≤ t ^ (b + 16) := by
    rw [Nat.cast_mul]
    have h1 : (Fintype.card (σ × Fin n) : ℝ) * ((⌈t ^ 3 * (S.hEvenA : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ t ^ 7 * (t ^ (b + 8) + 2) :=
      mul_le_mul hK hrR (Nat.cast_nonneg _) (by positivity)
    have e1 : t ^ 7 * (t ^ (b + 8) + 2) = t ^ (b + 15) + 2 * t ^ 7 := by ring
    have e2 : t ^ (b + 16) = t * t ^ (b + 15) := by ring
    have h7 : t ^ 7 ≤ t ^ (b + 15) := pow_le_pow_right₀ ht1Aux (by omega)
    have hpos : 0 ≤ t ^ (b + 15) := by positivity
    nlinarith only [h1, e1, e2, h7, hpos, hLog12]
  have h4 : (t ^ (b + 16)) ^ 4 ≤ J := by
    calc (t ^ (b + 16)) ^ 4 = t ^ (4 * b + 64) := by ring
      _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ ht1Aux (by omega)
      _ ≤ J := hJpow
  have htbAux : t ^ (b + 16) ≤ J ^ (1 / 4 : ℝ) := by
    calc t ^ (b + 16) = ((t ^ (b + 16)) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ J ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by positivity)
      _ = J ^ (1 / 4 : ℝ) := by norm_num
  have isLtAux_6 : Fintype.card (σ × Fin n) * (⌈t ^ 3 * (S.hEvenA : ℝ)⌉₊ + 1) ≤ S.ratFuncSubmodule := by
    rw [hN.ratFuncSubmodule]; exact Nat.le_floor (hKr.trans htbAux)
  have hByEq_26 : (S.ratFuncSubmodule : ℝ) ^ 2 ≤ J := by
    have h1 : (S.ratFuncSubmodule : ℝ) ≤ J ^ (1 / 4 : ℝ) := by
      rw [hN.ratFuncSubmodule]; exact Nat.floor_le (Real.rpow_nonneg hJ0Aux.le _)
    have h2 : (J ^ (1 / 4 : ℝ)) ^ 4 = J := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux.le]; norm_num
    have h3 : (1 : ℝ) ≤ S.ratFuncSubmodule := by exact_mod_cast S.one_le
    calc (S.ratFuncSubmodule : ℝ) ^ 2 ≤ (S.ratFuncSubmodule : ℝ) ^ 4 := pow_le_pow_right₀ h3 (by norm_num)
      _ ≤ (J ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
      _ = J := h2
  obtain ⟨y, onePtD, hCardEq_16, hD, hunitAux_4⟩ := hBddUniv S Z z (max π 0) (J ^ (-1 / 3 : ℝ)) a _ hz' hr isLtAux_6 coeffA59
  have hLogEqMulNonneg_2 : S.hL = 3 / √t := hN.hL
  have hsq : 3 ≤ √t := Real.le_sqrt_of_sq_le (by linarith only [hLog12])
  have hSqrtEqMulNonneg : 0 < √t := by linarith
  have h3s : 3 / √t ≤ 1 := (div_le_one hSqrtEqMulNonneg).2 hsq
  have hTol_2 : 0 ≤ 3 / √t := by positivity
  have hValueNonneg_22 := S.hValueNonneg_3
  have hκ : S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2 := hN.zilberHeights.2.1.trans hN.zilberHeights.2.2.2
  set L : ℝ := (S.lam : ℝ) with hLdef
  set M : ℝ := ∑ α, eNNRealLeMetric n S.κ (fun j => a (α, j)) * z α with hMdefA
  have hsplit := cardEq_129 S z a
  rw [← hMdefA, hLogEqMulNonneg_2] at hsplit
  have hX : t ^ 26 ≤ L ^ 2 / t ^ 14 := by
    rw [le_div_iff₀ (by positivity)]
    calc t ^ 26 * t ^ 14 = (t ^ 20) ^ 2 := by ring
      _ ≤ (t ^ b) ^ 2 := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ ht1Aux hb20) 2
      _ ≤ L ^ 2 := pow_le_pow_left₀ hTranscendentalDistinct_2 hL1Aux 2
  have hALeL : S.logAck * ∑ x, (a x : ℝ) ≤ L ^ 2 / t ^ 14 * J := by
    calc S.logAck * ∑ x, (a x : ℝ) ≤ L ^ 2 * J / t ^ 17 * t ^ 3 := mul_le_mul hN.logAck.2 ha ha0 (by positivity)
      _ = L ^ 2 / t ^ 14 * J := by field_simp <;> ring
  have hc : (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) ≤ 2 * t ^ 9 * J := by
    have h1 : 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ 2 * t ^ 2 * J := by
      have hR0Aux : (0 : ℝ) ≤ (S.ratFuncSubmodule : ℝ) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hN.c₀ hR0Aux
      have := mul_le_mul_of_nonneg_left hByEq_26 (sq_nonneg t)
      linarith
    calc (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2)
        ≤ (Fintype.card (σ × Fin n) : ℝ) * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_left h1 hK0
      _ ≤ t ^ 7 * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 2 * t ^ 9 * J := by ring
  have finsuppSingle_53 : S.logAck * ∑ x, (a x : ℝ) + (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2)
      ≤ L ^ 2 * J / t ^ 13 := by
    have e : L ^ 2 * J / t ^ 13 = L ^ 2 / t ^ 14 * t * J := by field_simp <;> ring
    rw [e]
    have h9Aux : t ^ 9 ≤ t ^ 26 := pow_le_pow_right₀ ht1Aux (by norm_num)
    have hClBallMem : 0 ≤ L ^ 2 / t ^ 14 := by positivity
    have : 2 * t ^ 9 ≤ L ^ 2 / t ^ 14 * (t - 1) := by
      have hA : t ^ 26 * 19 ≤ t ^ 26 * (t - 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hB' := mul_le_mul_of_nonneg_right hX (by linarith : (0 : ℝ) ≤ t - 1)
      have : (0 : ℝ) ≤ t ^ 9 := by positivity
      linarith
    have hJLeIsRing := mul_le_mul_of_nonneg_right this hJ0Aux.le
    have e2 : L ^ 2 / t ^ 14 * (t - 1) * J = L ^ 2 / t ^ 14 * t * J - L ^ 2 / t ^ 14 * J := by ring
    have e3A : 2 * t ^ 9 * J = 2 * t ^ 9 * J := rfl
    linarith
  have hPowEqBy_229 : htKImpl S z a ≤ (1 + 3 / √t) * M + L ^ 2 * J / t ^ 13 := by
    rw [hsplit]; linarith
  have hMb : M ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
    rw [hMdefA, eNNRealEq_2]
    have htermA : ∀ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * S.κ * z x.1) ≤ (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
      intro x
      have hj : ((x.2 : ℕ) : ℝ) + 1 ≤ t := by
        have : (x.2 : ℕ) + 1 ≤ n := x.2.isLt
        have : (((x.2 : ℕ) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this; linarith
      have hzx := hN.sizes _ (hz x.1).1
      have hz0Aux : 0 ≤ z x.1 := (sq_nonneg t).trans hzx.1
      apply mul_le_mul_of_nonneg_left _ (a x).2
      apply mul_le_mul _ hzx.2 hz0Aux (by positivity)
      exact mul_le_mul hj hκ hValueNonneg_22 ht0Aux
    calc ∑ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * S.κ * z x.1)
        ≤ ∑ x : σ × Fin n, (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := Finset.sum_le_sum fun x _ => htermA x
      _ = (∑ x, (a x : ℝ)) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by rw [Finset.sum_mul]
      _ ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := mul_le_mul_of_nonneg_right ha (by positivity)
  have hPowEqBy_291 : L ^ 2 ≤ 4 * (t ^ b) ^ 2 := by
    have := pow_le_pow_left₀ hL0Aux (by linarith : L ≤ 2 * t ^ b) 2
    linarith [show (2 * t ^ b) ^ 2 = 4 * (t ^ b) ^ 2 by ring]
  have hJ2 : t ^ (2 * b + 7) ≤ J := (pow_le_pow_right₀ ht1Aux (by omega)).trans hJpow
  have hPowEqBy_170 : htKImpl S z a ≤ J ^ 3 / 2 := by
    have h1 : (1 + 3 / √t) * M ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) := by
      calc (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) := mul_le_mul_of_nonneg_left hMb (by linarith)
        _ ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : L ^ 2 * J / t ^ 13 ≤ L ^ 2 * J := div_le_self (by positivity) (one_le_pow₀ ht1Aux)
    have h3 : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J ≤ t ^ (2 * b + 7) * J := by
      have e : t ^ (2 * b + 7) = (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by ring
      have addBd7 : 8000 ≤ t ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hLog12 3
        norm_num at this; linarith
      have idealMembershipAddBound : 1 ≤ t ^ 4 := one_le_pow₀ ht1Aux
      have hA : 0 ≤ (t ^ b) ^ 2 * t ^ 4 := by positivity
      rw [e]
      have : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J = (8 / 5 * t ^ 4 + 1) * L ^ 2 * J := by ring
      rw [this]
      have hLogHeightEq_3 : (8 / 5 * t ^ 4 + 1) * L ^ 2 ≤ (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) := mul_le_mul_of_nonneg_left hPowEqBy_291 (by positivity)
      have : (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) ≤ (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by
        have q1A := mul_le_mul_of_nonneg_left idealMembershipAddBound (sq_nonneg (t ^ b))
        have q2A := mul_le_mul_of_nonneg_right addBd7 hA
        linarith
      have := mul_le_mul_of_nonneg_right (hLogHeightEq_3.trans this) hJ0Aux.le
      linarith
    have h4 : t ^ (2 * b + 7) * J ≤ J * J := mul_le_mul_of_nonneg_right hJ2 hJ0Aux.le
    have h5 : J * J ≤ J ^ 3 / 2 := by
      have := mul_le_mul_of_nonneg_left hJBound_4 (mul_self_nonneg J)
      linarith only [this, mul_self_nonneg J]
    linarith
  refine ⟨y, onePtD, hCardEq_16.mono (Nat.le_floor hKr), ⟨onePtD, hCardEq_16.mono isLtAux_6, ?_⟩, hD.trans hPowEqBy_229, ?_⟩
  · rw [hN.TrdegOverCondition]; have : (0 : ℝ) ≤ J ^ 3 := by positivity
    linarith
  · refine symplecticGroupAux_18 S Z (fun P E => S.ζ P E a) y _ _ _ _ _ _ hunitAux_4 ?_ le_rfl ?_
    ·
      have hf := hCardEqBy _ hq0Aux hq1Aux
      have hELeL := hN.eL
      have hTranscendentalEqRestrictScalars : S.algIndepEqZero ≤ 3 := by
        have : J ^ (-7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        linarith
      have hAnalyticAtEqFunProp : (Fintype.card (σ × Fin n) : ℝ) * (2 + S.algIndepEqZero) ≤ 5 * t ^ 7 := by
        calc (Fintype.card (σ × Fin n) : ℝ) * (2 + S.algIndepEqZero) ≤ (Fintype.card (σ × Fin n) : ℝ) * 5 := mul_le_mul_of_nonneg_left (by linarith) hK0
          _ ≤ t ^ 7 * 5 := mul_le_mul_of_nonneg_right hK (by norm_num)
          _ = 5 * t ^ 7 := by ring
      have h1 : 1 / t ^ 5 + 1 / t ^ 6 ≤ 1 / t ^ 4 := by
        have e : 1 / t ^ 5 + 1 / t ^ 6 = 1 / t ^ 4 * (1 / t + 1 / t ^ 2) := by field_simp <;> ring
        rw [e]
        have : 1 / t ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hLog12
        have : 1 / t ^ 2 ≤ 1 / 400 := one_div_le_one_div_of_le (by norm_num) htsq
        have : 0 ≤ 1 / t ^ 4 := by positivity
        have := mul_le_mul_of_nonneg_left (by linarith : 1 / t + 1 / t ^ 2 ≤ 1) this
        linarith
      have h2 : 5 * t ^ 7 ≤ L / t ^ 4 := by
        rw [le_div_iff₀ (by positivity)]
        have : t ^ 12 ≤ t ^ b := pow_le_pow_right₀ ht1Aux (by omega)
        have e : 5 * t ^ 7 * t ^ 4 = 5 * t ^ 11 := by ring
        have e2 : t ^ 12 = t * t ^ 11 := by ring
        have : 0 ≤ t ^ 11 := by positivity
        have := mul_le_mul_of_nonneg_right hLog12 this
        linarith
      set genSubgroupEquiv : ℝ := ∑ x, (a x : ℝ) with hIsRatBound
      calc genSubgroupEquiv * (S.eL + S.binBd (S.real26 + max π 0 + J ^ (-1 / 3 : ℝ))) + (Fintype.card (σ × Fin n) : ℝ) * (2 + S.algIndepEqZero)
          ≤ genSubgroupEquiv * (L * (4 / t ^ 3 + 1 / t ^ 5) + L / t ^ 6) + 5 * t ^ 7 :=
            (add_le_add) (mul_le_mul_of_nonneg_left (add_le_add hELeL hf) ha0) hAnalyticAtEqFunProp
        _ = 4 * genSubgroupEquiv * L / t ^ 3 + genSubgroupEquiv * L * (1 / t ^ 5 + 1 / t ^ 6) + 5 * t ^ 7 := by ring
        _ ≤ 4 * genSubgroupEquiv * L / t ^ 3 + genSubgroupEquiv * L * (1 / t ^ 4) + L / t ^ 4 :=
            (add_le_add) (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (mul_nonneg ha0 hL0Aux))) h2
        _ = L * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + genSubgroupEquiv) / t ^ 4) := by
            rw [← Finset.sum_div, ← hIsRatBound]; ring
    ·
      rw [hN.η, div_eq_mul_inv, inv_pow, inv_inv]
      have : 0 ≤ J ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hPowEqBy_170 this
      linarith
/-- 由 hW 推出 ArithInlCondCond_5。 -/ theorem arithmeticInlCond_3 : ArithInlCondCond_5 := fun _ hW hR => hcardCastNonneg hW hR
end Arithmetic.E.InlH.ExpBd.PowSqLe
end
end

section -- P.M72367
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.ExpBd.EqSelfIffTrueSqrtEqZeroTheory
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 分情况证明 cardEqT σ n κ x y = cardEqT σ n κ y x。 -/ lemma unfoldIfPosEq (κ : ℝ) (x y : σ × Fin n) : cardEqT σ n κ x y = cardEqT σ n κ y x := by
  unfold cardEqT
  by_cases h : x.1 = y.1
  · rw [if_pos h, if_pos h.symm, min_comm]
  · rw [if_neg h, if_neg (Ne.symm h)]
/-- 改写后证明 singleLe S a b = singleLe S b a。 -/ lemma unfoldSumCommEq (S : PrimesPmin d n) (a b : σ × Fin n → ℝ) : singleLe S a b = singleLe S b a := by
  unfold singleLe
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [unfoldIfPosEq]; ring
/-- 改写后证明和的等式。 -/ lemma subEqAdd (S : PrimesPmin d n) (a b : σ × Fin n → ℝ) :
    singleLe S (fun x => a x - b x) (fun x => a x - b x) = singleLe S a a + singleLe S b b - 2 * singleLe S a b := by
  have h : singleLe S (fun x => a x - b x) (fun x => a x - b x) = singleLe S a a - singleLe S a b - singleLe S b a + singleLe S b b := by
    simp only [singleLe, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, unfoldSumCommEq S b a]; ring
/-- 改写后证明 RMA.cPair x x = RMA.radius x ^ 2。 -/ lemma matEqPow {X : Type*} [MetricSpace X] [RMA X] (x : X) : RMA.cPair x x = RMA.radius x ^ 2 := by
  unfold RMA.cPair; rw [dist_self]; ring
/-- 逐点验证条件 PrimesSubmodCond。 -/ theorem gramAux_4 : PrimesSubmodCond := by
  intro A d n S σ _ _ P E a b hP hU
  have hZImpl := S.lam3 P hP
  have hip : ∀ u v : σ × Fin n → ℝ≥0, RMA.cPair (S.ζ P E u) (S.ζ P E v) = singleLe S (fun x => (u x : ℝ)) fun x => (v x : ℝ) := fun u v => hZImpl.gram E u v hU
  have hn : ∀ u : σ × Fin n → ℝ≥0, RMA.radius (S.ζ P E u) ^ 2 = singleLe S (fun x => (u x : ℝ)) fun x => (u x : ℝ) := by
    intro u; rw [← hip u u, matEqPow]
  have hs := subEqAdd S (fun x => (a x : ℝ)) (fun x => (b x : ℝ))
  have hd : dist (S.ζ P E a) (S.ζ P E b) ^ 2 = singleLe S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x := by
    rw [hs, ← hn a, ← hn b, ← hip a b]; unfold RMA.cPair; ring
  refine ⟨?_, ?_, hip a b⟩
  · unfold valLtOne; rw [← hd, Real.sqrt_sq dist_nonneg]
  · unfold valLtOne
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x; simp
    rw [h0, ← hn a, Real.sqrt_sq (by unfold RMA.radius; exact dist_nonneg)]
/-- 改写后证明左端表达式等于 n * S.κ * |c x| * ∑ k, |c (x.1, k)|。 -/ lemma row (S : PrimesPmin d n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) = n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eq_self_iff_true, if_true]
    ring
  · intro β hβ
    simp [Ne.symm hβ]
/-- 给出 singleLe S c c 的上界。 -/ lemma multiplicativeIff (S : PrimesPmin d n) (c : σ × Fin n → ℝ) :
    singleLe S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.hValueNonneg_3
  have step : singleLe S c c ≤ ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold singleLe
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold cardEqT
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have hgleImpl : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ := mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 hgleImpl ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right hgleImpl hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => row S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring
/-- 分情况证明条件 ArithInlCondCond。 -/ theorem keyUnfold : ArithInlCondCond := by
  intro A d n S σ _ _ a b
  have key := multiplicativeIff S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.hValueNonneg_3; positivity
  unfold valLtOne
  by_cases h0 : 0 ≤ singleLe S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR
/-- 由 gramAux_4 推出 HeightTransferCond_31。 -/ theorem gramKeyUnfold : HeightTransferCond_31 := fun _ _ => gramAux_4
/-- 由 keyUnfold 推出 HeightTransferCond_35。 -/ theorem keyUnfold_2 : HeightTransferCond_35 := fun _ _ => keyUnfold
end Arithmetic.E.InlH.ExpBd.EqSelfIffTrueSqrtEqZeroTheory
end
end

section -- P.M18023
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.ExpBd.SubmodPrimesCond_2
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
/-- 证明 ResGeo.LocU (E β)。 -/ theorem evalAddMonoidHomZMod_2 {q : ℕ} [NeZero q] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MSS → ZMod q}
    (h : ResGeo.LocU (fun ω α => E α ω)) (β : σ) : ResGeo.LocU (E β) :=
  h.comp (ResGeo.cardEqSubtype (Pi.evalAddMonoidHom (fun _ : σ => ZMod q) β) fun c => ⟨fun _ => c, rfl⟩)
section
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {κ κ₁ : ℝ} {l : ℝ≥0}
/-- 求出 ζ F (fun q => if q.1 = β then a q else 0) 的等价表达式。 -/ theorem subsingletonElimGt_2 (hz : SmOnePt ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ) (hF : ResGeo.LocU (fun ω α => F α ω)) :
    ζ F (fun q => if q.1 = β then a q else 0) = ζ (fun _ : Unit => F β) (fun q => a (β, q.2)) := by
  let i : Unit ↪ σ := ⟨fun _ => β, fun x y _ => Subsingleton.elim x y⟩
  have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (if q.1 = β then a q else 0) = 0 := by
    intro q hq
    rw [if_neg]
    intro h
    exact hq ⟨(), h.symm⟩
  rw [hz.sub F i _ hF hc]
  congr 1
  funext q
  exact if_pos rfl
/-- 改写后证明距离的比较关系。 -/ theorem distLeSum_8 (hz : SmOnePt ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ)
    (hE : ResGeo.LocU (fun ω α => E α ω)) (hEImpl : ResGeo.LocU (fun ω α => E' α ω)) :
    dist (ζ E (fun q => if q.1 = β then a q else 0)) (ζ E' (fun q => if q.1 = β then a q else 0))
      ≤ 4 * (l * ∑ j, a (β, j)) * √(ResGeo.H fun ω => E β ω - E' β ω) := by
  rw [subsingletonElimGt_2 hz E a β hE, subsingletonElimGt_2 hz E' a β hEImpl]
  exact hz.mod (E β) (E' β) (fun q => a (β, q.2)) (evalAddMonoidHomZMod_2 hE β) (evalAddMonoidHomZMod_2 hEImpl β)
/-- 给出 dist (ζ E a) (ζ E' a) 的上界。 -/ theorem distLeSum_7 (hz : SmOnePt ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : ResGeo.LocU (fun ω α => E α ω)) (hEImpl : ResGeo.LocU (fun ω α => E' α ω)) :
    dist (ζ E a) (ζ E' a) ≤ ∑ α, 4 * (l * ∑ j, a (α, j)) * √(ResGeo.H fun ω => E α ω - E' α ω) := by
  have hsplit : ∀ s : Finset σ, dist (ζ E fun q => if q.1 ∈ s then a q else 0) (ζ E' fun q => if q.1 ∈ s then a q else 0)
      ≤ ∑ α ∈ s, 4 * (l * ∑ j, a (α, j)) * √(ResGeo.H fun ω => E α ω - E' α ω) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      let i : Empty ↪ σ := Function.Embedding.ofIsEmpty
      have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (if q.1 ∈ (∅ : Finset σ) then a q else 0) = 0 := fun q _ => by simp
      rw [hz.sub E i _ hE hc, hz.sub E' i _ hEImpl hc, show E ∘ i = E' ∘ i from funext fun x => x.elim, dist_self]
      simp
    | insert β s hβ ih =>
      have hspImpl : (fun q : σ × Fin n => if q.1 ∈ insert β s then a q else 0) = (fun q => if q.1 = β then a q else 0) + fun q => if q.1 ∈ s then a q else 0 := by
        funext q
        by_cases h : q.1 = β
        · simp [h, hβ]
        · simp [h]
      rw [hspImpl, hz.add E _ _ hE, hz.add E' _ _ hEImpl, Finset.sum_insert hβ]
      exact (distBd _ _ _ _).trans (add_le_add (distLeSum_8 hz E E' a β hE hEImpl) ih)
  simpa using hsplit Finset.univ
end
/-- 利用单调性证明条件 HeightTransferCond_28。 -/ theorem hEHu : HeightTransferCond_28 := by
  intro hV isAffineOpen_4
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPAux_6, -⟩ := hV
  intro A d n S σ _ _ Z P E E' p p' a hP hE hEImpl hpp
  obtain ⟨hu, hpr⟩ := hE
  obtain ⟨hu', hpr'⟩ := hEImpl
  have hp0 : 0 ≤ p := le_trans (by exact MeasureTheory.measureReal_nonneg) hpr
  have hConstantCoeffEqZero_3 : 0 ≤ p' := le_trans (by exact MeasureTheory.measureReal_nonneg) hpr'
  have diffExp : Real.log (((P : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.real18 := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
  have hH : ∀ α, ResGeo.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * (n * S.real18) := by
    intro α
    have h1 := hPAux_6 _ Z E E' p p' ⟨hu, hpr⟩ ⟨hu', hpr'⟩ hpp α
    have h2 := mul_le_mul_of_nonneg_left diffExp (add_nonneg hp0 hConstantCoeffEqZero_3)
    linarith
  refine (distLeSum_7 (S.lam3 P hP) E E' a hu hu').trans ?_
  calc ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(ResGeo.H fun ω => E α ω - E' α ω)
      ≤ ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(Real.binEntropy (p + p') + (p + p') * (n * S.real18)) := by
        gcongr with α
        exact hH α
    _ = (∑ x, (a x : ℝ)) * S.binBd (p + p') := by
        rw [PrimesPmin.binBd, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        push_cast
        ring
end Arithmetic.E.InlH.ExpBd.SubmodPrimesCond_2
end
end

section -- P.M08720
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.ExpBd.SubmodFamCond_2
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
section EvalGtNcard
variable {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
/-- 用线性估计证明 S.EvalGtNcard (m + m') fun P => q P 等条件。 -/ theorem addGt_50 {m m' : ℝ} {q q' : Nat.Primes → Prop} (h : S.EvalGtNcard m q) (h' : S.EvalGtNcard m' q') :
    S.EvalGtNcard (m + m') fun P => q P ∧ q' P := by
  obtain ⟨B, hB, hq⟩ := h
  obtain ⟨B', hB', hq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP hn => ⟨hq P hP fun hb => hn (Finset.mem_union_left _ hb), hq' P hP fun hb => hn (Finset.mem_union_right _ hb)⟩⟩
  have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le B B'
  linarith
/-- 选取 P 使 q P。 -/ theorem existsPushNegCard {m : ℝ} {q : Nat.Primes → Prop} (h : S.EvalGtNcard m q) (hlt : m < S.W.card) : ∃ P ∈ S.W, q P := by
  obtain ⟨B, hB, hq⟩ := h
  by_contra hNeA
  push_neg at hNeA
  have hsub : S.W ⊆ B := fun P hP => by
    by_contra hn
    exact hNeA P hP (hq P hP hn)
  have hc : (S.W.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hsub
  linarith
end EvalGtNcard
/-- 改写后证明条件 HeightTransferCond_45。 -/ theorem hyDist : HeightTransferCond_45 := by
  intro _ _ hTB A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := hTB S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP hn E hE => ?_⟩
  have hU : LocU (fun ω α => E α ω) := hE.1
  have t := hT P hP hn E hE
  simp only at t
  show dist (A.reduceFil P (APF.RMA.box y y')) (S.ζ P E (a + b)) ≤ _
  rw [(S.lam3 P hP).add E a b hU]
  exact t
/-- 逐步推得条件 SubmodMCondSubmod。 -/ theorem mAddGt : SubmodMCondSubmod := by
  intro _ _ extAux_22 A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := existsPushNegCard S (addGt_50 S h hF) hlt
  have hd : dist (A.reduceFil P y) (S.ζ P E a) ≤ e := hT E hE
  have hU : LocU (fun ω α => E α ω) := hE.1
  obtain ⟨-, hn, -⟩ := extAux_22 S P E a a hP hU
  have hm : (S.ζ P E a).mom1 = 0 := (S.lam3 P hP).mean E a hU
  have key : ∀ x z : (A.res P).M.F, |radius x - radius z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  refine ⟨?_, ?_, ?_⟩
  · rw [← AGG.res3 P y, ← hn]
    exact (key _ _).trans hd
  · have hc : A.reduceFil P y.negShift = (A.reduceFil P y).negShift := by
      rw [show y.negShift = y.shift (-y.mom1) from rfl, AGG.res9, ← AGG.resE2 P y]
      rfl
    have hz : (S.ζ P E a).negShift = S.ζ P E a := by
      rw [show (S.ζ P E a).negShift = (S.ζ P E a).shift (-(S.ζ P E a).mom1) from rfl, hm, neg_zero]
      simp
    rw [← AGG.res3 P y.negShift, hc, ← hn, ← hz]
    exact (key _ _).trans ((L2F.distBd2 (L := (A.res P).M.Sub Unit) (A.res P).mass _ _).trans hd)
  · have t := L2F.subLeDist2 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.reduceFil P y) (S.ζ P E a)
    rw [AGG.resE2, hm, sub_zero] at t
    exact t.trans hd
/-- 用线性估计证明条件 HeightTransferCond_33。 -/ theorem mHy_3 : HeightTransferCond_33 := by
  intro _ _ hTr extAux_22 _ A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, ⟨⟨h1, h2⟩, E, hE⟩, hX⟩ :=
    existsPushNegCard S (addGt_50 S (addGt_50 S (addGt_50 S h h') hF) (hTr S y y' hy hy')) hlt
  obtain ⟨-, -, hd, hip⟩ := hX
  have d1 : dist (A.reduceFil P y) (S.ζ P E a) ≤ e := h1 E hE
  have d2 : dist (A.reduceFil P y') (S.ζ P E b) ≤ e' := h2 E hE
  have hU : LocU (fun ω α => E α ω) := hE.1
  obtain ⟨hdist, -, hgam⟩ := extAux_22 S P E a b hP hU
  obtain ⟨-, hnb, -⟩ := extAux_22 S P E b a hP hU
  have evalBd : dist (A.reduceFil P y) (A.reduceFil P y') ≤ dist y y' := by
    simpa using (AGG.distBd3 (A := A) P).dist_le_mul y y'
  have hMatrixBoundEq_2 := AGG.matBd4 (A := A) P y y'
  constructor
  · rw [← hdist]
    have q := dist_dist_dist_le (A.reduceFil P y) (A.reduceFil P y') (S.ζ P E a) (S.ζ P E b)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · rw [← hgam]
    have i1A := matLeDist2 (A.reduceFil P y) (A.reduceFil P y') (S.ζ P E b)
    have i2A := matLeDist2 (S.ζ P E b) (A.reduceFil P y) (S.ζ P E a)
    rw [matE (S.ζ P E b) (A.reduceFil P y), matE (S.ζ P E b) (S.ζ P E a), hnb] at i2A
    rw [AGG.res3] at i1A
    have hg : 0 ≤ valLtOne S b 0 := Real.sqrt_nonneg _
    have m1 : radius y * dist (A.reduceFil P y') (S.ζ P E b) ≤ e' * radius y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (valNN _)
    have prodEqMul : valLtOne S b 0 * dist (A.reduceFil P y) (S.ζ P E a) ≤ e * valLtOne S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have j1A := abs_le.1 i1A
    have j2A := abs_le.1 i2A
    rw [abs_le]
    constructor <;> linarith [j1A.1, j1A.2, j2A.1, j2A.2]
end Arithmetic.E.InlH.ExpBd.SubmodFamCond_2
end
end

section -- P.M70352
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.ExpBd.SubmodSizesCond_2
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
/-- 分情况证明条件 SubmodSizesCond_2。 -/ theorem hCompAux (hV : SubmodCondZSubmod) (hZN : SubmodPrimesCond_2) : SubmodSizesCond_2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hHComp_3, -, -, -, oneInfty2, hZAux, -, -, -, -, -, -, -, hComp, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π p α j ξ hz hZImpl hp
  have hz0Aux : 0 ≤ z α := S.hZNonneg _ hz
  obtain ⟨g, hg⟩ := hHComp_3 (Z α) (z α) π hZImpl hz0Aux
  obtain ⟨fL, lL, matrixIdentityToLieHom, hL⟩ := S.lift_spec (z α) hz j
  obtain ⟨y, xEqZero, valueEqZero_14, ny, ly⟩ := TransIsLtOne.exAlgRange d (fL.valStrictBd g) ξ
  refine ⟨y, xEqZero, ly _ (TransIsLtOne.mapTopBot lL g), ?_, ?_⟩
  · rw [d.actAbsEq g fL] at valueEqZero_14
    exact valueEqZero_14.trans (mul_le_mul_of_nonneg_left matrixIdentityToLieHom ξ.coe_nonneg)
  intro P hP E hE
  have hZP := S.lam3 P hP
  obtain ⟨subalgebraAux_4, hE0, hSubalgebra_3⟩ := hL P hP
  have loc : Loc (ResGeo.sm60 (z α) 0) := ⟨_, ResGeo.dependsSm (z α) 0⟩
  have h1 := hZAux _ _ _ _ hE0 (fun _ => loc) g
  have hoff : saMvP (submodAux_21 g fun _ : Unit => ResGeo.sm60 (z α) 0) (fun _ : Unit => Z α) π := by
    unfold saMvP submodAux_21
    simpa using hg
  have h1Impl := oneInfty2 _ _ _ _ _ _ h1 hoff
  have h2 := hComp _ _ _ _ hE (IsBigAsymptotics.only α)
  have opTgt := hZN S (fun _ : Unit => Z α) P (fun u => moveVar g (subalgebraAux_4 u)) (E ∘ IsBigAsymptotics.only α) (S.real26 + π) p
    (Pi.single ((), j) 1) hP h1Impl h2 (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul] at opTgt
  have valuationEqOne_5 : g • S.ζ P subalgebraAux_4 (Pi.single ((), j) 1) = S.ζ P (fun u => moveVar g (subalgebraAux_4 u)) (Pi.single ((), j) 1) :=
    hZP.zMod_5 subalgebraAux_4 _ g hE0.1
  have logDetEqMax : S.ζ P E (Pi.single (α, j) 1) = S.ζ P (E ∘ IsBigAsymptotics.only α) (Pi.single ((), j) 1) := IsBigAsymptotics.single23 hZP hE.1 (α, j) 1
  have smA : S.ζ P E (Pi.single (α, j) ξ) = ξ • S.ζ P E (Pi.single (α, j) 1) := by
    rw [← hZP.smul E ξ _ hE.1]
    congr 1
    funext x
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp
  have red : A.reduceFil P (ξ • A.toGsGeo.actFil g (S.lift (z α) j)) = ξ • (A.res P).actFil g (A.reduceFil P (S.lift (z α) j)) := by
    rw [AGG.resE, AGG.res5]
  have t1 : dist (A.reduceFil P y) (A.reduceFil P (ξ • A.toGsGeo.actFil g (S.lift (z α) j))) ≤ 2 := ((AGG.distBd3 P).dist_le_mul _ _).trans (by simpa using ny)
  have iso : dist ((A.res P).actFil g (A.reduceFil P (S.lift (z α) j))) (g • S.ζ P subalgebraAux_4 (Pi.single ((), j) 1)) ≤ S.eL := by
    rw [GsGeo.arLeftMat, ((A.res P).isoAux2 g).dist_eq]
    exact hSubalgebra_3
  have t2 : dist ((A.res P).actFil g (A.reduceFil P (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) 1)) ≤ S.eL + S.binBd (S.real26 + π + p) := by
    rw [logDetEqMax]
    calc _ ≤ dist ((A.res P).actFil g (A.reduceFil P (S.lift (z α) j))) (g • S.ζ P subalgebraAux_4 (Pi.single ((), j) 1)) +
          dist (g • S.ζ P subalgebraAux_4 (Pi.single ((), j) 1)) (S.ζ P (E ∘ IsBigAsymptotics.only α) (Pi.single ((), j) 1)) := dist_triangle _ _ _
      _ ≤ S.eL + S.binBd (S.real26 + π + p) := by
          exact add_le_add iso (by rw [valuationEqOne_5]; exact opTgt)
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc dist (A.reduceFil P y) (S.ζ P E (Pi.single (α, j) ξ))
      ≤ dist (A.reduceFil P y) (A.reduceFil P (ξ • A.toGsGeo.actFil g (S.lift (z α) j))) +
        dist (A.reduceFil P (ξ • A.toGsGeo.actFil g (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) ξ)) := dist_triangle _ _ _
    _ ≤ 2 + ξ * (S.eL + S.binBd (S.real26 + π + p)) := by
        refine add_le_add t1 ?_
        rw [red, smA, RMA.distE]
        exact mul_le_mul_of_nonneg_left t2 ξ.coe_nonneg
    _ = ξ * (S.eL + S.binBd (S.real26 + π + p)) + 2 := by ring
/-- 由 hV 推出 HeightTransferCond_42。 -/ theorem hCompAux_2 : HeightTransferCond_42 := fun hV _ hZN _ => hCompAux hV hZN
end Arithmetic.E.InlH.ExpBd.SubmodSizesCond_2
end
end

section -- P.M06163
namespace Arithmetic.E.InlH
/-- 由 hTransfer_4 推出 HeightTransferSubmodCond。 -/ theorem transferHeightTransfer_2 (hV : SubmodCondZSubmod) (hW : MaxCondCardCondCond)
    (transferAux_37 : HeightTransferCond_32)
    (transferAux_27 : HeightTransferCond_38)
    (transferAux_21 : HeightTransferCond_29)
    (transferAux_8 : HeightTransferCond_36)
    (transferAux_24 : HeightTransferCond_28)
    (transferAux_6 : HeightTransferCond_31)
    (transferAux_15 : HeightTransferCond_35)
    (transferAux_5 : HeightTransferCond_51)
    (transferAux_20 : HeightTransferCond_42)
    (transferAux_9 : HeightTransferCond_30)
    (transferAux_38 : SubmodCondCond_17)
    (transferAux_10 : SubmodCondCond_20)
    (transferAux_7 : SubmodCondCond_31)
    (transferAux_34 : HeightTransferCond_46)
    (transferAux_35 : HeightTransferCond_44)
    (transferAux_32 : HeightTransferCond_37)
    (transferAux_26 : HeightTransferCond_40)
    (transferAux_13 : HeightTransferCond_49)
    (transferAux_28 : HeightTransferCond_47)
    (transferAux_31 : HeightTransferCond_48)
    (transferAux_30 : SubmodCondCond_26)
    (transferAux_12 : HeightTransferCond_41)
    (transferAux_25 : HeightTransferCond_39)
    (transferAux_19 : HeightTransferCond_43)
    (transferAux_29 : HeightTransferCond_45)
    (transferAux_17 : HeightTransferCond_34)
    (transferAux_14 : HeightTransferCond_33)
    (transferAux_23 : SubmodMCondSubmod)
    (transferAux_36 : SubmodCondSubmodCond)
    (transferAux_18 : SubmodMCondCond_2)
    (transferAux_22 : SubmodMCondCond)
    (transferAux_4 : ArithInlCondCond_7)
    (transferAux_11 : ArithInlCondCond_6) : HeightTransferSubmodCond := by
  have hTransfer_4 : SubmodFamCond_4 := transferAux_37 hV hW
  have hTransfer_3 : SubmodFamCond_3 := transferAux_27 hV hW
  have hTransfer_6 : SubmodMatrixCond_8 := transferAux_21 hV hW
  have transfer : HtTransferA := transferAux_8 hV hW
  have hTransfer_8 : SubmodPrimesCond_2 := transferAux_24 hV hW
  have gramAux_4 : PrimesSubmodCond := transferAux_6 hV hW
  have keyUnfold : ArithInlCondCond := transferAux_15 hV hW
  have zModZeta : ArithInlCondCond_3 := transferAux_5 hV hW
  have hCompAux : SubmodSizesCond_2 := transferAux_20 hV hW hTransfer_8 zModZeta
  have hTransferEq_2 : SubmodSizesCond := transferAux_9 hV hW transfer hTransfer_8 zModZeta hCompAux
  have submodCond_8 : SubmodCond_23 := transferAux_38 hV hW
  have liftRes : SubmodCond_37 := transferAux_10 hV hW
  have hTransfer_10 : SubmodLocCond_7 := transferAux_7 hV hW
  have hTransfer : SubmodSubgroupEquivCond_6 := transferAux_34 hV hW hTransfer_10
  have subAddCancel : SubmodCond_33 := transferAux_35 hV hW
  have distDistLeMul : SubmodDistCond_2 := transferAux_32 hV hW
  have distTriangle : SubmodDistCond_3 := transferAux_26 hV hW
  have hTransfer_9 : SubmodPrimesCond_3 := transferAux_13 hV hW
  have hyHB_2 : SubmodCond_34 := transferAux_28 hV hW transfer
  have mHy : SubmodMCond_2 := transferAux_31 hV hW transfer
  have hLiftResEq : SubmodCond_44 := transferAux_30 hV hW liftRes
  have hTransfer_2 : SubmodRangeCond := transferAux_12 hV hW
  have hTransfer_7 : SubmodExpCond_2 := transferAux_25 hV hW
  have hTransfer_5 : SubmodExpCond_4 := transferAux_19 hV hW
  have hSubmodCondEq_7 : SubmodCond_45 := transferAux_29 hV hW hyHB_2
  have hSubmodCondEq_2 : SubmodCond_31 := transferAux_17 hV hW
  have hTransferEq : SubmodMCond_3 := transferAux_14 hV hW transfer gramAux_4 mHy
  have hGramEq : SubmodMCond_4 := transferAux_23 hV hW gramAux_4
  have hSubmodCondEq_8 : SubmodCond_43 := transferAux_36 hV hW
  have distLeMul_48 : SubmodPrimesCond_4 := transferAux_18 hV hW
  have hSubmodMCondEq : SubmodMCond := transferAux_22 hV hW hTransferEq hGramEq
  have arithmeticInlCond_2 : SubgroupEquivSupportMonom := transferAux_4 hV hW
  have smulLeOfEq : SupportMonomCond_4 := transferAux_11 hV hW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption
/-- 由 transferAux_16 推出 ArithInlCondCond_2。 -/
theorem arithmeticInlCond (hV : SubmodCondZSubmod) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmodCond) (transferAux_16 : ArithInlCondCond_4) (transferAux_33 : ArithInlCondCond_5) :
    ArithInlCondCond_2 := ⟨transferAux_16 hV hW hR, transferAux_33 hV hW hR⟩
end Arithmetic.E.InlH
end

section -- P.M00386
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.ExpBd.UnitSpecIsUnitOfDvdUnitTheory
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
/-- 改写后证明条件 HeightTransferCond_39。 -/ theorem castAbs : HeightTransferCond_39 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, botAux_3, hZMod_20, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, primesCond_5, hAnd, -, -, -, -, hLevelEq, -⟩ := hW
  intro A d n S σ _ _ Z a y e p m α γ β χ T hNeA hβ hT hlev
  have transcendentalZMod := hLevelEq S β T hβ (by simpa [Int.cast_abs] using hT)
  constructor
  · intro h
    refine primesCond_5 S _ _ _ _ (hAnd S m (2 * T) _ _ h transcendentalZMod) le_rfl ?_
    rintro P hP ⟨h1, -, hu⟩ E' hEImpl
    obtain ⟨E, hE, rfl⟩ := hZMod_20 ((P : ℕ) ^ n) Z E' p α γ β χ hNeA hu hEImpl
    show dist (A.reduceFil P y) (S.ζ P _ a) ≤ e
    rw [(S.lam3 P hP).mvPDvdEval E a α γ (β : ZMod ((P : ℕ) ^ n)) (χ : ZMod ((P : ℕ) ^ n)) hNeA hu hE.1 hlev]
    exact h1 E hE
  · intro h
    refine primesCond_5 S _ _ _ _ (hAnd S m (2 * T) _ _ h transcendentalZMod) le_rfl ?_
    rintro P hP ⟨h1, -, hu⟩ E hE
    have h2 : dist (A.reduceFil P y) (S.ζ P _ a) ≤ e := h1 _ (botAux_3 ((P : ℕ) ^ n) Z E p α γ β χ hE hNeA hu)
    rwa [(S.lam3 P hP).mvPDvdEval E a α γ (β : ZMod ((P : ℕ) ^ n)) (χ : ZMod ((P : ℕ) ^ n)) hNeA hu hE.1 hlev] at h2
/-- 逐点验证条件 HeightTransferCond_43。 -/ theorem castAbs_2 : HeightTransferCond_43 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hconstAux, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, primesCond_5, hAnd, -, -, -, -, hLevelEq, -⟩ := hW
  intro A d n S σ _ _ Z a y e p m β T h hβ hT
  have transcendentalZMod := hLevelEq S (∏ α, β α) T hβ (by simpa [Int.cast_abs] using hT)
  refine primesCond_5 S _ _ _ _ (hAnd S m (2 * T) _ _ h transcendentalZMod) le_rfl ?_
  rintro P hP ⟨h1, -, hu⟩ E' hEImpl
  have hu' : ∀ α, IsUnit ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) := fun α =>
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom (ZMod ((P : ℕ) ^ n)))
      (Finset.dvd_prod_of_mem β (Finset.mem_univ α))) hu
  let u : σ → (ZMod ((P : ℕ) ^ n))ˣ := fun α => (hu' α).unit
  have hu1 : ∀ α, ((u α : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) = ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) := fun α => (hu' α).unit_spec
  let Φ : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun v α => (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * v α
      map_zero' := by funext α; simp
      map_add' := by intro v w; funext α; simp [mul_add] }
  have hsurj : Function.Surjective Φ := by
    intro w
    refine ⟨fun α => (u α : ZMod ((P : ℕ) ^ n)) * w α, ?_⟩
    funext α
    show (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * ((u α : ZMod ((P : ℕ) ^ n)) * w α) = w α
    rw [← mul_assoc, Units.inv_mul, one_mul]
  have hcomp : ∀ ω, Φ (fun α => (((fun α ω => β α * Z α ω) α ω : ℤ) : ZMod ((P : ℕ) ^ n))) = fun α => ((Z α ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω
    funext α
    show (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * (((β α * Z α ω : ℤ)) : ZMod ((P : ℕ) ^ n)) = _
    rw [Int.cast_mul, ← hu1 α, ← mul_assoc, Units.inv_mul, one_mul]
  have hE := hconstAux ((P : ℕ) ^ n) (fun α ω => β α * Z α ω) E' p Z Φ hEImpl hsurj hcomp
  have hEqAux : (fun α ω => (u α : ZMod ((P : ℕ) ^ n)) * Φ (fun α' => E' α' ω) α) = E' := by
    funext α ω
    show (u α : ZMod ((P : ℕ) ^ n)) * ((((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * E' α ω) = E' α ω
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have h2 := S.unit P hP (fun α ω => Φ (fun α' => E' α' ω) α) a u hE.1
  rw [hEqAux] at h2
  show dist (A.reduceFil P y) (S.ζ P E' a) ≤ e
  rw [h2]
  exact h1 _ hE
end Arithmetic.E.InlH.ExpBd.UnitSpecIsUnitOfDvdUnitTheory
end
end

section -- P.M11536
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.ExpBd.SubmodSizesCond
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA Arithmetic.E Arithmetic.E.InlH
/-- 逐步推得条件 HeightTransferCond_30。 -/ theorem hcardAux_2 : HeightTransferCond_30 := by
  intro _ hW _ _ _ hK
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hclosedAux, -⟩ := hW
  intro A d n S σ _ _ Z z π p a r hZImpl hr hcard hπ
  have hx : ∀ x : σ × Fin n, ∃ y, A.IsFinGenerated y ∧ BinFm.IntStep y (⌈(a x : ℝ) * S.hEvenA⌉₊ + 1) ∧
      d.D y ≤ a x * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.logAck) ∧ ∀ P ∈ S.W, ∀ E, ZMod2 ((P : ℕ) ^ n) Z E p →
        dist (A.reduceFil P y) (S.ζ P E (Pi.single x (a x))) ≤ a x * (S.eL + S.binBd (S.real26 + π + p)) + 2 :=
    fun x => hK S Z z π p x.1 x.2 (a x) (hZImpl x.1).1 (hZImpl x.1).2 hπ
  choose y xEqZero ly algMap8 ry using hx
  have hs : (Finset.univ : Finset (σ × Fin n)).card * r ≤ S.ratFuncSubmodule := by
    rw [Finset.card_univ]; exact hcard
  obtain ⟨Y, err, core14, hY⟩ := exErrMonomial d y S.hA (r := r) S.one_le xEqZero (fun x => (ly x).lam2 (hr x))
    Finset.univ hs
  rw [Finset.card_univ] at core14
  have hD : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)), d.D (y x) +
      (Finset.univ : Finset (σ × Fin n)).card * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) ≤ htKImpl S z a := by
    rw [Finset.card_univ, htKImpl]
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (σ × Fin n))) fun x _ => algMap8 x
    linarith
  have hY0Aux := d.valNonneg4 hY.fin
  have hM := hclosedAux S err (htKImpl S z a) S.η hY.valueNonneg_13 S.hValuePos_2 fun s => by
    linarith [hY.height s]
  refine ⟨Y, hY.fin, core14, ?_, ?_⟩
  · have h0 := hY.height ∅
    simp only [Finset.sum_empty, add_zero] at h0
    linarith
  obtain ⟨B, hB, hgood⟩ := hM
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have hErrBd := hgood P hP logHt8
  have hz := S.lam3 P hP
  have pairIdentity : S.ζ P E 0 = 0 := by
    have h := hz.smul E 0 0 hE.1
    rwa [zero_smul, zero_smul'] at h
  have red := hY.red P (fun w => S.ζ P E w) (fun x => Pi.single x (a x)) pairIdentity
    (fun u v => hz.add E u v hE.1)
  rw [Finset.univ_sum_single a] at red
  have htermA : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)), dist (A.reduceFil P (y x)) (S.ζ P E (Pi.single x (a x))) ≤
      (∑ x, (a x : ℝ)) * (S.eL + S.binBd (S.real26 + π + p)) + Fintype.card (σ × Fin n) * 2 := by
    refine (Finset.sum_le_sum fun x _ => ry x P hP E hE).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : √(8 * (S.ratFuncSubmodule : ℝ) * err P) ≤ S.algIndepEqZero := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hErrBd (by positivity))
  have hcs := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) (Finset.univ : Finset (σ × Fin n)).card)
  rw [Finset.card_univ] at hcs
  have existsBasisRepr : dist (A.reduceFil P Y) (S.ζ P E a) ≤ ∑ x ∈ (Finset.univ : Finset (σ × Fin n)), dist (A.reduceFil P (y x)) (S.ζ P E (Pi.single x (a x))) +
        (Finset.univ : Finset (σ × Fin n)).card * √(8 * (S.ratFuncSubmodule : ℝ) * err P) := red
  rw [Finset.card_univ] at existsBasisRepr
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc dist (A.reduceFil P Y) (S.ζ P E a) ≤ _ := existsBasisRepr
    _ ≤ _ := add_le_add htermA hcs
    _ = _ := by ring
end Arithmetic.E.InlH.ExpBd.SubmodSizesCond
end
end

section -- P.M87892
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.SubmodCond_34
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
/-- 逐步推得条件 SubmodCond_34。 -/ theorem hyHB_2 (hT : HtTransferA) : SubmodCond_34 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' h h' hy hy'
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP logHt8 E hE => ?_⟩
  · have h1 := Finset.card_union_le (B ∪ B') C
    have h2 := Finset.card_union_le B B'
    have h3 : ((B ∪ B' ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  · simp only [Finset.mem_union, not_or] at logHt8
    obtain ⟨⟨hP1, hP2⟩, hdimLe⟩ := logHt8
    have t := (hc P hP hdimLe).2.1
    have d1 := hw P hP hP1 E hE
    have d2 := hw' P hP hP2 E hE
    have powInj := APF.RMA.distBd (A.reduceFil P y) (A.reduceFil P y') (w P E) (w' P E)
    have triA := dist_triangle (A.reduceFil P (APF.RMA.box y y')) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')) (APF.RMA.box (w P E) (w' P E))
    linarith
/-- 用反证法证明条件 SubmodMCond_2。 -/ theorem mHy (hT : HtTransferA) : SubmodMCond_2 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' m'' h h' hy hy' hF hlt
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨F, hFc, hf⟩ := hF
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  have hcard : ((B ∪ B' ∪ F ∪ C).card : ℝ) < S.W.card := by
    have h1 := Finset.card_union_le (B ∪ B' ∪ F) C
    have h2 := Finset.card_union_le (B ∪ B') F
    have h3 := Finset.card_union_le B B'
    have h4 : ((B ∪ B' ∪ F ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + F.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  obtain ⟨P, hP, logHt8⟩ : ∃ P ∈ S.W, P ∉ B ∪ B' ∪ F ∪ C := by
    by_contra hNeA
    push_neg at hNeA
    have hsub : S.W ⊆ B ∪ B' ∪ F ∪ C := fun P hP => hNeA P hP
    have h5 : (S.W.card : ℝ) ≤ (B ∪ B' ∪ F ∪ C).card := by exact_mod_cast Finset.card_le_card hsub
    linarith
  simp only [Finset.mem_union, not_or] at logHt8
  obtain ⟨⟨⟨hP1, hP2⟩, hdimLe⟩, modularGroup⟩ := logHt8
  obtain ⟨E, hE⟩ := hf P hP hdimLe
  refine ⟨P, hP, E, hE.1, ?_⟩
  have d1 := hw P hP hP1 E hE
  have d2 := hw' P hP hP2 E hE
  have t := (hc P hP modularGroup).2.2.1
  have evalBd : dist (A.reduceFil P y) (A.reduceFil P y') ≤ dist y y' := by
    simpa using (APF.AGG.distBd3 (A := A) P).dist_le_mul y y'
  have dDvdT : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
  have submodMemSupRightMem := dist_triangle4 (w P E) (A.reduceFil P y) (A.reduceFil P y') (w' P E)
  have mulEqZero_8 := dist_triangle4 (A.reduceFil P y) (w P E) (w' P E) (A.reduceFil P y')
  rw [dist_comm (w P E) (A.reduceFil P y)] at submodMemSupRightMem
  rw [dist_comm (w' P E) (A.reduceFil P y')] at mulEqZero_8
  rw [abs_le]
  constructor <;> linarith
/-- 由 hT 推出 HeightTransferCond_47。 -/ theorem arithmeticInlCond_9 : HeightTransferCond_47 := fun _ _ hT => hyHB_2 hT
/-- 由 hT 推出 HeightTransferCond_48。 -/ theorem mHy_4 : HeightTransferCond_48 := fun _ _ hT => mHy hT
end Arithmetic.E.InlH.WinWt.SubmodCond_34
end
end

section -- P.M03142
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.ExpBd.FamA
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
/-- 给出 ((P : ℕ) : ℝ) ^ n 的上界。 -/ theorem powLeExp2 (n : ℕ) {real18 : ℝ} (P : Nat.Primes) (h : Real.log (P : ℕ) ≤ real18) :
    ((P : ℕ) : ℝ) ^ n ≤ Real.exp (n * real18) := by
  have hp : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.2.pos
  have h1 : ((P : ℕ) : ℝ) ≤ Real.exp real18 := by
    rw [← Real.exp_log hp]; exact Real.exp_le_exp.mpr h
  calc ((P : ℕ) : ℝ) ^ n ≤ Real.exp real18 ^ n := pow_le_pow_left₀ hp.le h1 n
    _ = Real.exp (n * real18) := by rw [← Real.exp_nat_mul]
/-- 分情况证明条件 HeightTransferCond_32。 -/ theorem unfoldFam_2 : HeightTransferCond_32 := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hclosedAux_4, hEx, -, -, -, -, -, -, -, -, -, primesCond_5, -, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π hC
  unfold FamA
  refine ⟨∅, by simp, fun P hP _ => ?_⟩
  have hq : ∀ α : σ, 1 ≤ (fun _ : σ => (P : ℕ) ^ n) α := fun _ => Nat.one_le_pow _ _ P.2.pos
  have hR := hclosedAux_4 Z z π hC _ hq
  obtain ⟨E, hE⟩ := hEx ((P : ℕ) ^ n) Z _ hC.1 hR
  refine ⟨E, primesCond_5 _ Z E _ _ hE ?_⟩
  beta_reduce
  gcongr with α
  split_ifs
  · positivity
  · rw [Real.exp_sub, ← mul_div_assoc]
    gcongr
    push_cast
    exact powLeExp2 n P (S.hP P hP).2
/-- 由 hV 推出 HeightTransferCond_38。 -/ theorem unfoldFam_3 : HeightTransferCond_38 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, botAux_3, -, -, -, -, -, -, -, -, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, hMulEqOne_2, hCoeffEqMulPos, -, -, -, -, transcendentalZMod, -, -, -⟩ := hW
  intro A d n S σ _ _ Z p m α γ β χ T hF hαγ hβ hT
  unfold FamA at hF ⊢
  refine hMulEqOne_2 S _ _ _ _ (hCoeffEqMulPos S _ _ _ _ hF (transcendentalZMod S β T hβ hT)) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, botAux_3 _ Z E p α γ β χ hE hαγ hu⟩
/-- 逐点验证条件 HeightTransferCond_29。 -/ theorem unfoldFam : HeightTransferCond_29 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hconstAux, -, -, -, -, -, -, -, -, -, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, hMulEqOne_2, hCoeffEqMulPos, -, -, -, -, -, -, -, -⟩ := hW
  intro A d n S σ _ _ τ _ _ Z p m m' M hF hM
  unfold FamA at hF ⊢
  refine hMulEqOne_2 S _ _ _ _ (hCoeffEqMulPos S _ _ _ _ hF hM) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, hs⟩
  refine ⟨_, hconstAux _ Z E p _ (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom hE (by exact hs) ?_⟩
  intro ω
  funext β
  simp [Matrix.mulVec, dotProduct]
end Arithmetic.E.InlH.ExpBd.FamA
end
end

section -- P.M75531
open scoped NNReal BigOperators
namespace Arithmetic.E.InlH.ExpBd.HtTransferA
open Arithmetic.E Arithmetic.E.InlH APF APF.Ultralimits RMA
/-- 利用单调性证明条件 HtTransferA。 -/ theorem transfer : HtTransferA := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨xEqZero, ly, algMap8⟩ := hy
  obtain ⟨closeA, hHy_3, hHy_2⟩ := hy'
  set B : Finset Nat.Primes := S.W.filter fun P => S.η < A.scalarIm P y y' with hB
  have hsum := APF.Ultralimits.BddDeg.scalarLePow d S.hA S.one_le xEqZero closeA ly hHy_3 B
  have hD0 := d.valNonneg4 (xEqZero.box closeA)
  have hη := S.hValuePos_2
  have hcard : (B.card : ℝ) * (S.η / 2) ≤ ∑ P ∈ B, A.scalarIm P y y' * Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := APF.Ultralimits.PrimesCard2.logBd26 P.2
    nlinarith
  refine ⟨B, ?_, fun P hP logHt8 => ?_⟩
  · unfold PrimesPmin.lamBinEntropy_2
    rw [le_div_iff₀ hη]
    nlinarith
  · have hc : A.scalarIm P y y' ≤ S.η := not_lt.1 fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)
    have my := suppMonomialIff.2 ly
    have hMsE := suppMonomialIff.2 hHy_3
    obtain ⟨h1, h2⟩ := d.distLeIm one_pos xEqZero closeA my hMsE P
    have c0 := AGG.scalarNonneg P y y'
    have hR0Aux : (0 : ℝ) ≤ S.ratFuncSubmodule := Nat.cast_nonneg _
    have hSumEqDivLeIff : 0 ≤ 8 * (S.ratFuncSubmodule : ℝ) * S.η := by positivity
    have htrAux : S.algIndepEqZero ^ 2 = 8 * (S.ratFuncSubmodule : ℝ) * S.η := Real.sq_sqrt hSumEqDivLeIff
    have hTraceIntermediateField : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
    have key : 8 * (S.ratFuncSubmodule : ℝ) * A.scalarIm P y y' ≤ 8 * (S.ratFuncSubmodule : ℝ) * S.η := by gcongr
    have h2' := h2
    simp only [RMA.cPair, AGG.res3] at h2'
    have d0 := dist_nonneg (x := A.reduceFil P y) (y := A.reduceFil P y')
    have d1 := dist_nonneg (x := y) (y := y')
    refine ⟨hc, ?_, ?_, ?_⟩
    · calc dist (A.reduceFil P (APF.RMA.box y y')) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P y'))
          = √(dist (A.reduceFil P (APF.RMA.box y y')) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
        _ ≤ √(8 * (S.ratFuncSubmodule : ℝ) * S.η) := Real.sqrt_le_sqrt (h1.trans key)
        _ = S.algIndepEqZero := rfl
    · have hsq : dist y y' ^ 2 ≤ dist (A.reduceFil P y) (A.reduceFil P y') ^ 2 + S.algIndepEqZero ^ 2 := by nlinarith
      nlinarith [mul_nonneg d0 hTraceIntermediateField]
    · nlinarith
/-- 由 transfer 推出 HeightTransferCond_36。 -/ theorem transferAux_3 : HeightTransferCond_36 := fun _ _ => transfer
end Arithmetic.E.InlH.ExpBd.HtTransferA
end

section -- P.M36131
namespace Arithmetic.E.InlH.ExpBd.DistLeMulMassTheory
open APF Arithmetic.E Arithmetic.E.InlH
/-- 逐步推得条件 SubmodCond_23。 -/ theorem submodCond_8 : SubmodCond_23 := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP logHt8 E hE => (h P hP logHt8 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩
/-- 逐步推得条件 SubmodCond_37。 -/ theorem liftRes : SubmodCond_37 := by
  intro A d n S σ _ _ Z w y e p m h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  rw [APF.ResGeo.Lift.res6]
  exact (L2F.distBd2 (show APF.totalRank ((A.res P).M.Sub Unit) = 1 from (A.res P).mass) _ _).trans (h P hP logHt8 E hE)
/-- 改写后证明条件 SubmodCond_33。 -/ theorem subAddCancel (hV : SubmodCondZSubmod) : SubmodCond_33 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, zModAddBound, _, _, _, _, _, unfoldLeTrans_2, _⟩ := hV
  intro A d n S σ _ _ Z w y e p m Z' π h hoff
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => h P hP logHt8 E ?_⟩
  have := zModAddBound _ Z' Z E (p - π) π hE (unfoldLeTrans_2 Z Z' π hoff)
  rwa [sub_add_cancel] at this
/-- 用线性估计证明条件 SubmodDistCond_2。 -/ theorem distDistLeMul : SubmodDistCond_2 := by
  intro A d n S σ _ _ Z w y e p m y' e' h hy
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have h1 : dist (A.reduceFil P y') (A.reduceFil P y) ≤ dist y' y := by
    simpa using (AGG.distBd3 (A := A) P).dist_le_mul y' y
  linarith [dist_triangle (A.reduceFil P y') (A.reduceFil P y) (w P E), h P hP logHt8 E hE]
/-- 用线性估计证明条件 SubmodDistCond_3。 -/ theorem distTriangle : SubmodDistCond_3 := by
  intro A d n S σ _ _ Z w y e p m w' e' h hw
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  linarith [dist_triangle (A.reduceFil P y) (w P E) (w' P E), h P hP logHt8 E hE, hw P hP E hE.1]
/-- 由 submodCond_8 推出 SubmodCondCond_17。 -/ theorem liftResDistTriangle_2 : SubmodCondCond_17 := fun _ _ => submodCond_8
/-- 由 liftRes 推出 SubmodCondCond_20。 -/ theorem liftResDistTriangle : SubmodCondCond_20 := fun _ _ => liftRes
/-- 由 hV 推出 HeightTransferCond_44。 -/ theorem distTriangle_2 : HeightTransferCond_44 := fun hV _ => subAddCancel hV
/-- 由 distDistLeMul 推出 HeightTransferCond_37。 -/ theorem distTriangle_4 : HeightTransferCond_37 := fun _ _ => distDistLeMul
/-- 由 distTriangle 推出 HeightTransferCond_40。 -/ theorem distTriangle_3 : HeightTransferCond_40 := fun _ _ => distTriangle
end Arithmetic.E.InlH.ExpBd.DistLeMulMassTheory
end

section -- P.M79714
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.ExpBd.HCompMeanTheory
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
/-- 改写后证明条件 SubmodCondCond_26。 -/ theorem lamMean : SubmodCondCond_26 := by
  intro _ _ hT
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := hT S Z _ y e p m h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have h1 := hq P hP logHt8 E hE
  have hm : (S.ζ P E a).mom1 = 0 := (S.lam3 P hP).mean E a hE.1
  have hc : (S.ζ P E a).negShift = S.ζ P E a := by
    simp only [L2F.negShift, hm, neg_zero, L2F.natAbsEqX]
  dsimp only at h1 ⊢
  rwa [hc] at h1
/-- 改写后证明条件 HeightTransferCond_41。 -/ theorem hCompHE : HeightTransferCond_41 := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hComp, -, -, -⟩ := hV
  intro A d n S σ _ _ τ _ _ i Z a y e p m h ha
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have hEImpl := hComp _ Z E p hE i
  have h1 := hq P hP logHt8 (E ∘ i) hEImpl
  dsimp only at h1 ⊢
  rwa [(S.lam3 P hP).sub E i a hE.1 ha]
/-- 改写后证明条件 HeightTransferCond_34。 -/ theorem dsimpResEq : HeightTransferCond_34 := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m ξ h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have h1 := hq P hP logHt8 E hE
  dsimp only at h1 ⊢
  rw [AGG.resE, (S.lam3 P hP).smul E ξ a hE.1, RMA.distE]
  exact mul_le_mul_of_nonneg_left h1 ξ.coe_nonneg
/-- 逐步推得条件 SubmodCondSubmodCond。 -/ theorem dsimpDist : SubmodCondSubmodCond := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have h1 := hq P hP logHt8 E hE
  have h2 := S.opTgt P hP E a hE.1
  dsimp only at h1 ⊢
  calc dist (A.reduceFil P y) (S.ζ' P E a)
      ≤ dist (A.reduceFil P y) (S.ζ P E a) + dist (S.ζ P E a) (S.ζ' P E a) := dist_triangle _ _ _
    _ ≤ e + S.eXA * ∑ x, (a x : ℝ) := by rw [dist_comm (S.ζ P E a)]; linarith
end Arithmetic.E.InlH.ExpBd.HCompMeanTheory
end
end

section -- P.M53353
namespace Arithmetic.E.InlH.WinWt.SubmodSubgroupEquivCond_6
open APF APF.Ultralimits Arithmetic.E Arithmetic.E.InlH
/-- 逐点验证条件 SubmodCondCond_31。 -/ theorem submodEEq : SubmodCondCond_31 := by
  intro hV _ A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hZAux, _⟩ := hV
  obtain ⟨B, hB, hT⟩ := h
  refine ⟨B, hB, fun P hP logHt8 g E hE => ?_⟩
  have hZImpl : submodAux_21 g⁻¹ (submodAux_21 g Z) = Z := funext fun α => ResGeo.ILeSqLe.eIdL g (Z α)
  have hEImpl : ZMod2 ((P : ℕ) ^ n) Z (fun α => moveVar g⁻¹ (E α)) p := by
    have := hZAux _ (submodAux_21 g Z) E p hE (fun α => (hL α).locA g) g⁻¹
    rwa [hZImpl] at this
  have hEE : (fun α => moveVar g (moveVar g⁻¹ (E α))) = E := funext fun α => by
    simpa using ResGeo.ILeSqLe.eIdL g⁻¹ (E α)
  have key := hw P hP (fun α => moveVar g⁻¹ (E α)) g hEImpl.1
  rw [hEE] at key
  have hred : A.reduceFil P (g • y) = g • A.reduceFil P y := AGG.res5 P g y
  rw [← key, hred, dist_smul]
  exact hT P hP logHt8 _ hEImpl
/-- 由 hA 推出 HeightTransferCond_46。 -/ theorem arithmeticInlCond_6 : HeightTransferCond_46 := by
  intro _ _ hA A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h'⟩ := hA S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP logHt8 E hE => h' P hP logHt8 g E hE⟩
end Arithmetic.E.InlH.WinWt.SubmodSubgroupEquivCond_6
end

section -- P.M32689
namespace Arithmetic.E.InlH.ExpBd.SubmodMCond
open APF Arithmetic.E Arithmetic.E.InlH RMA
/-- 逐步推得条件 SubmodMCondCond。 -/ theorem mHy_2 : SubmodMCondCond := by
  intro _ _ valSr116 hNM
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' hy hy' hMulEq_27 mHy_5 hF hcard
  have h2 := (valSr116 S Z a b y y' e e' p m m' m'' hy hy' hMulEq_27 mHy_5 hF hcard).2
  have hm0 : 0 ≤ m := by
    obtain ⟨B, hB, -⟩ := hy
    exact (Nat.cast_nonneg _).trans hB
  have hPderivEq : 0 ≤ m' := by
    obtain ⟨B, hB, -⟩ := hy'
    exact (Nat.cast_nonneg _).trans hB
  have hByEq_2 : 0 ≤ S.lamBinEntropy_2 := by
    have hD : 0 ≤ S.TrdegOverCondition := (d.valNonneg4 hMulEq_27.1).trans hMulEq_27.2.2
    unfold PrimesPmin.lamBinEntropy_2
    exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg hD (mul_nonneg S.hA.nonneg (by positivity))))
      S.hValuePos_2.le
  have hymImpl := (hNM S Z a y e p m m'' hy hF (by linarith)).2.2
  have hMEq_2 := (hNM S Z b y' e' p m' m'' hy' hF (by linarith)).2.2
  have hprodA : |y.mom1 * y'.mom1| ≤ e * e' := by
    rw [abs_mul]
    exact mul_le_mul hymImpl hMEq_2 (abs_nonneg _) ((abs_nonneg _).trans hymImpl)
  rw [L2F.matE23 (show APF.totalRank (A.M.Sub Unit) = 1 from A.mass)]
  have a1 := abs_le.mp h2
  have a2 := abs_le.mp hprodA
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
end Arithmetic.E.InlH.ExpBd.SubmodMCond
end

section -- P.M47076
open scoped NNReal
namespace Arithmetic.E.InlH.WinWt.SmH
open APF Arithmetic.E Arithmetic.E.InlH
/-- 由 A 推出 SubgroupEquivSupportMonom。 -/ theorem arithmeticInlCond_2 : SubgroupEquivSupportMonom := by
  intro A d y R g hF hI
  exact ⟨hF.valStrictBd g, APF.Ultralimits.TransIsLtOne.mapTopBot hI g, d.actAbsEq g hF⟩
/-- 改写后证明条件 SupportMonomCond_4。 -/ theorem smulLeOfEq : SupportMonomCond_4 := by
  intro A d y R k hF hI
  refine ⟨hF.smul _, hI.smul k, le_of_eq ?_⟩
  have h := d.natAbsEqMul2 (k : ℝ≥0) 0 y
  rw [APF.L2F.natAbsEqX] at h
  rw [h, NNReal.coe_natCast]
/-- 由 arithmeticInlCond_2 推出 ArithInlCondCond_7。 -/ theorem arithmeticInlCond_8 : ArithInlCondCond_7 := fun _ _ => arithmeticInlCond_2
/-- 由 smulLeOfEq 推出 ArithInlCondCond_6。 -/ theorem arithmeticInlCond_7 : ArithInlCondCond_6 := fun _ _ => smulLeOfEq
end Arithmetic.E.InlH.WinWt.SmH
end

section -- P.M87947
namespace Arithmetic.E.InlH.WinWt.SubmodPrimesCond_3
open Arithmetic.E Arithmetic.E.InlH
/-- 逐步推得条件 HeightTransferCond_49。 -/ theorem hBCard_2 : HeightTransferCond_49 := by
  intro hV _ A d n S σ _ _ τ _ _ Z Y v y e p m m' Φ hT hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP logHt8 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at logHt8
    obtain ⟨hs, hc⟩ := hM P hP logHt8.2
    exact hT P hP logHt8.1 _ (hH _ Z E p Y (Φ P) hE hs hc)
end Arithmetic.E.InlH.WinWt.SubmodPrimesCond_3
end

section -- P.M81756
namespace Arithmetic.E.InlH.WinWt.SubmodPrimesCond_4
open Arithmetic.E Arithmetic.E.InlH
/-- 逐步推得条件 SubmodPrimesCond_4。 -/ theorem distLeMul_48 : SubmodPrimesCond_4 := by
  intro A d n S σ _ _ Z w y e p m f mvPolynomialPowerSeries hL hc h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  rw [hc P hP]
  exact ((hL P hP).dist_le_mul _ _).trans (by simpa using h P hP logHt8 E hE)
/-- 由 distLeMul_48 推出 SubmodMCondCond_2。 -/ theorem arithmeticInlCond_4 : SubmodMCondCond_2 := fun _ _ => distLeMul_48
end Arithmetic.E.InlH.WinWt.SubmodPrimesCond_4
end

section -- P.M60342
namespace Arithmetic.E.InlH.WinWt.ArithInlCondCond_3
open Arithmetic.E Arithmetic.E.InlH
/-- 由 A 推出 ArithInlCondCond_3。 -/ theorem zModZeta : ArithInlCondCond_3 := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.lam3 P hP).zMod_5 E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨κ₁, l, hz⟩ := (S.exact P hP).zeta
  exact hz.zMod_5 E a g hU
/-- 由 zModZeta 推出 HeightTransferCond_51。 -/ theorem arithmeticInlCond_5 : HeightTransferCond_51 := fun _ _ => zModZeta
end Arithmetic.E.InlH.WinWt.ArithInlCondCond_3
end

section -- P.M12275
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AbsCast
open APF APF.ResGeo APF.PPM RMA
section CoeffH
variable [K : srA] {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
/-- 用线性估计证明 s.erA a ≤ s.erA a' 等条件。 -/ theorem monotoneLift {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in subIff2,
    s.erA a ≤ s.erA a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [antitoneBd, lamBd2] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩
/-- 证明 SubIffFamCond_3 d n C₀ j a' c'。 -/ theorem SubIffFamCond_3.mono {j a a' c c' : ℕ} (h : SubIffFamCond_3 d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') :
    SubIffFamCond_3 d n C₀ j a' c' := by
  filter_upwards [h, monotoneLift ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩
/-- 用线性估计证明 SubIffFam4 d n C₀ C₁ j a c'。 -/ theorem SubIffFam4.mono {C₁ : ℝ} {j a c c' : ℕ} (h : SubIffFam4 d n C₀ C₁ j a c) (hc : c ≤ c') :
    SubIffFam4 d n C₀ C₁ j a c' := by
  filter_upwards [h, monotoneLift (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩
/-- 用ℕ定义 subringMvPowerSeries_2。 -/ def subringMvPowerSeries_2 : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * subringMvPowerSeries_2 j + 1729
omit K in
/-- 求出 subringMvPowerSeries_2 j + 1729 的等价表达式。 -/ theorem addEqPow_13 (j : ℕ) : subringMvPowerSeries_2 j + 1729 = 1729 * 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [subringMvPowerSeries_2, pow_succ]; omega
variable [Bd (n : ℝ)] [Bd (C₀ : ℝ)] [Bd C]
/-- 用归纳法证明乘方的比较关系。 -/ theorem succPosLe (hA : d.NumMap C) (h₀ : 10 ≤ C₀) :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 3) ≤ K.al → subringMvPowerSeries_2 j ≤ K.be → SubIffFamCond_3 d n C₀ j a (subringMvPowerSeries_2 j) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => filterUpwardsIsRat hA a
  | succ j ih =>
    intro hj a₅ halAux hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a₅ + 3) = 1755 ^ j * (1755 * a₅ + 5265) := by ring
    have low : 1755 * a₅ + 5265 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ halAux)
    rw [subringMvPowerSeries_2] at hbe ⊢
    obtain ⟨a₄, e₄, h₅⟩ := maxIdealId2 hA h₀ hj a₅ (by omega)
    obtain ⟨a₃, e₃, h₄⟩ := castEqV hA h₀ hj a₄ (by omega)
    obtain ⟨a₂, e₂, h₃⟩ := eval8 hA h₀ hj a₃ (by omega)
    obtain ⟨a₁, e₁, h₂⟩ := starE hA h₀ hj a₂ (by omega)
    have hc := ih (Nat.le_of_lt hj) a₁ ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ halAux)) (by omega)
    obtain ⟨c₂, f₂, k₂⟩ := h₂ (subringMvPowerSeries_2 j) (by omega)
    obtain ⟨c₃, f₃, k₃⟩ := h₃ c₂ (by omega)
    obtain ⟨c₄, f₄, k₄⟩ := h₄ c₃ (by omega)
    obtain ⟨diagonalAux_6, f₅, hCBd3⟩ := h₅ c₄ (by omega)
    exact (hCBd3 (k₄ (k₃ (k₂ hc)) (hc.mono (by omega) (by omega)))).mono le_rfl (by omega)
/-- 用归纳法证明乘方的比较关系。 -/ theorem monoZeroLeLe (hA : d.NumMap C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [Bd C₁] :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 12) ≤ K.al → subringMvPowerSeries_2 j + 225 ≤ K.be → SubIffFam4 d n C₀ C₁ j a (subringMvPowerSeries_2 j + 224) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => (ar30 hA h₀ C₁ a).mono (Nat.zero_le _)
  | succ j ih =>
    intro hj a' halAux hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a' + 12) = 1755 ^ j * (1755 * a' + 21060) := by ring
    have low : 1755 * a' + 21060 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ halAux)
    have hS : subringMvPowerSeries_2 (j + 1) = 2 * subringMvPowerSeries_2 j + 1729 := rfl
    obtain ⟨a, singleIdentity, h⟩ := fgDefMapSpanGt hA h₀ C₁ hj a' (by omega)
    have h₁ := succPosLe hA h₀ (j + 1) hj a ((Nat.mul_le_mul_left _ (by omega)).trans halAux) (by omega)
    have h₂ := ih (Nat.le_of_lt hj) a ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ halAux)) (by omega)
    obtain ⟨c, polynomialEqMvPolynomial, hc⟩ := h (subringMvPowerSeries_2 (j + 1)) (by omega)
    exact polynomialEqMvPolynomial ▸ hc h₁ (h₂.mono (by omega))
/-- 借助整数运算证明乘方的比较关系。 -/ theorem zLeValEq (hA : d.NumMap C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [Bd C₁] (halAux : 17 * 1755 ^ n ≤ K.al)
    {c : ℕ} (hc : 1729 * 2 ^ n ≤ c) (hbe : c ≤ K.be) : ∀ᶠ s : Sc in subIff2, ∀ j : Fin n, ∀ (𝒮 : FamA A n C₀ s) (z : ℝ), 10 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J →
      IsRatVal d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.erA 5) (s.val5 * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  refine eventually_all.2 fun j => ?_
  have h₁ : 1755 ^ ((j : ℕ) + 1) ≤ 1755 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₂ : 2 ^ ((j : ℕ) + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₃ := addEqPow_13 ((j : ℕ) + 1)
  exact (monoZeroLeLe hA h₀ C₁ (j + 1) j.2 5 (by omega) (by omega)).mono (by omega)
end CoeffH
open Classical in
/-- 用存在条件刻画与对数有关的性质。 -/ def resLog {A : AGG} (d : ArakDeg A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), ExpSr (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop := ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd ((Real.log J)⁻¹ ^ 2) l ≤ lo ((Real.log J)⁻¹ ^ 2) l') → ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        ExpSr (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ, (∀ p h h', (𝒥 p h h').SmMod2 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : MSS → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → MesUnif J z L →
        ∃ (y : A.M.F) (suppLeLog : Finset ℕ), A.IsFinGenerated y ∧ y.mom1 = 0 ∧ y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * lo ((Real.log J)⁻¹ ^ 2) l * winMass ((Real.log J)⁻¹ ^ 2) * z + Real.log J ^ C ∧
          (suppLeLog.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 * ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ suppLeLog → ∀ (E : MSS → ZMod ((p : ℕ) ^ n)) (I : Finset MAI), LocU E →
            SampPart.IsSuppOn (Setoid.ker E) I → SampPart.IsSuppOn (Setoid.ker L) I → sz3 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.reduceFil p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤ 2 * (Real.log J)⁻¹ ^ 5
/-- 利用单调性证明最大值的等式。 -/ theorem resLogGt {A : AGG} (d : ArakDeg A) {C : ℝ} (h : d.NumMap C) {n C₀ m b c : ℕ} {C₁ J : ℝ} (h₀ : 10 ≤ C₀)
    (aeval0 : n ≤ m) (hMBound_15 : C₀ ≤ m) (hMBound_14 : C₁ ≤ m) (max6 : C ≤ m) (hb : 17 * 1755 ^ n + m + 5 ≤ b)
    (hc : 1729 * 2 ^ n ≤ c)
    (hT : 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ Real.log J) (finsuppSingle_53 : Real.log J ^ (b * c) ≤ J) : resLog d (fun p _ _ _ 𝒥 => LamSm (p := p) 𝒥) n C₀ C₁ b
      (max (b * c) (10 * ((n + 4) * C₀ + 21))) J := by
  have two : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  let K : srA := ⟨m, b - 1, c, by omega, by omega⟩
  have : Bd (n : ℝ) := ⟨Nat.cast_le.2 aeval0⟩
  have : Bd (C₀ : ℝ) := ⟨Nat.cast_le.2 hMBound_15⟩
  have : Bd C₁ := ⟨hMBound_14⟩
  have : Bd C := ⟨max6⟩
  have all := iffIffSr.1 ((zLeValEq (n := n) h h₀ C₁ (show _ ≤ b - 1 by omega) hc le_rfl).and
    ((mulLePow2 n (C₀ := C₀) (by omega)).and (lamBd2.and (lamBd 2 1 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))))))
  have idealLeOne : (7 : ℝ) ≤ Real.log J := (xLeSr (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ Real.log J := by linarith
  have hJA : (7 : ℝ) ≤ J := idealLeOne.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans finsuppSingle_53)
  have ok : ∀ l : ℝ, Real.log J ^ b / 2 ≤ l → l ≤ Real.log J ^ b → srA.SrLam ⟨J, l⟩ := fun l hl hl' => by
    have hpowA : Real.log J ^ (b - 1) ≤ l :=
      calc Real.log J ^ (b - 1) = Real.log J ^ (b - 1) * 2 / 2 := by ring
        _ ≤ Real.log J ^ (b - 1) * Real.log J / 2 := by gcongr; linarith
        _ = Real.log J ^ b / 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ l := hl
    refine ⟨hT, hpowA, ?_⟩
    calc l ^ c ≤ (Real.log J ^ b) ^ c := pow_le_pow_left₀ (le_trans (by positivity) hpowA) hl' c
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  clear all ok hT finsuppSingle_53 idealLeOne
  intro Λ hΛ hd
  have hη : (0 : ℝ) < (Real.log J)⁻¹ ^ 2 := by positivity
  have existsCongr : (Real.log J)⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    combEqAdd_3 (p := p) (A.res p) n _ Λ hη existsCongr (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hJA.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logSubIff ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log J by linarith)
    simp only [Sc.t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, suppLeLog, hUnivGtGood, hgood⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, suppLeLog, hy.fin, hy.mean, hy.range.2 _ (by simp [Sc.t]), ?_, hy.ht.trans ?_, hUnivGtGood, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [Sc.t]))
  · have h1 : (l : ℝ) ^ c ≤ Real.log J ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) := (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Sc.val5, Sc.t, Sc.srMem]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hDepPos_3 : DependsOn (fun ω => E ω ≠ sm2 _ L ω) (I : Set MAI) := fun ω ω' hω => by
      simp only [sm2, dependsIffInr.2 hI hω, dependsIffInr.2 hI' hω]
    have := hgood ⟨p, h₁, h₂⟩ hp E ⟨hE, (smUnivEq hDepPos_3).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Sc.erA, Sc.t]; linarith)
end Arithmetic.AbsCast
end
end

section -- P.M02618
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 relativeFinrank)
/-- 规定有限类型的基数所需满足的全称条件。 -/
def CardPrimeCond_4 : Prop := PrimeDepCond_7 → PrimeDepCond_4 → ArFm → ConstantSizeCIntermediateField → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (x : CardZModCond ι Unit s k) (N : ℝ) (dp : elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ), (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p → (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → HeightGap x dq →
    E.RulesSumCond (subgroupElim_2 ι κ Unit n s k x) (evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)) dp (1 / (constantSizeC k : ℝ)) →
    ∀ i : Fin s, evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (submodSubgroup_2 κ n i) (sgElim κ n x i) ≤ arTuple k s i / constantSizeC k
/-- 规定有限类型的基数所需满足的全称条件。 -/
def CardPrimeCond_5 : Prop := PrimeDepCond_7 → PrimeDepCond_12 → PrimeDepCond_4 → ArFm → CardPrimeCond → CardPrimeCond_4 → ConstantSizeCIntermediateField → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι Unit s k) (N : ℝ)
    (dp : elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ), (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p → (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → HeightGap x dq →
    E.RulesSumCond (subgroupElim_2 ι κ Unit n s k x) (evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)) dp (1 / (constantSizeC k : ℝ)) →
    MaxSubgroupCond x (fun j _ => g j) τ γ → SubmodSubfieldSubfieldCond p n s k z ρ pl g τ γ
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end

section -- P.M04705
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion modularCard
open APF.PPM (sm6 relativeFinrank)
variable [CardAbs]
/-- 规定有限类型的基数所需满足的全称条件。 -/ def CardPrimeCond_8 : Prop := PrimeDepCond_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) → ∀ (i : Fin s) (B : ProjH (fun _ : κ => n)) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) (DA : ℝ),
      3 * intermediateFieldAux_2 k s * N < idlEqP p 1 B → A ∈ smDep p _ _ 1 DA → k * idlEqP p 1 B + DA < N →
      DepSubmodDepCond p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (singleLe κ n i ⊓ natAddZeta κ n)
        (supId (κ := κ) (φ := Unit) (s := s) p n
          (ev (ResGeo.PFC p) (fun _ : κ => n) (evalWittVector p n ρ) (monomial B 1)) * A)
/-- 规定有限类型的基数所需满足的全称条件。 -/ def CardPrimeCond_3 : Prop := PrimeDepCond_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) (DA : ℝ),
      0 ≤ gg → (gg + 3 * intermediateFieldAux_2 k s) * N < E → A ∈ smDep p _ _ 1 DA → k * (E : ℝ) + DA < N →
      DepSubmodDepCond p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
        (singleLe κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + intermediateFieldAux_2 k s)))
        (supId (κ := κ) (φ := Unit) (s := s) p n (grpOver p _ _ (X (pl i))) ^ E * A)
/-- 用存在条件刻画与有限类型的基数有关的性质。 -/ def CardPrimeCond_7 : Prop := PrimeDepCond_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (C : psIdl (ResGeo.PFC p) (fun _ : ι => n)) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) (ElimCardValSubringCond DA : ℝ),
      0 < (i : ℕ) → C ∈ smDep p _ _ 1 ElimCardValSubringCond → A ∈ smDep p _ _ 1 DA → ElimCardValSubringCond + DA < N →
      ∃ S : Finset (ProjH (fun _ : ι => n)), (∀ J ∈ S, idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N ∧
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈ smDep p _ _ 1 ElimCardValSubringCond ∧
          ∀ i' : Fin s, i' < i → subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              smDep p _ _ (valLtOne2 (subgroupAux_10 κ i')) (2 * intermediateFieldAux_2 k s * N)) ∧
        DepSubmodDepCond p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (singleLe κ n i) (supId (κ := κ) (φ := Unit) (s := s) p n C * A -
          ∑ J ∈ S, subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) * A)
/-- 规定有限类型的基数所需满足的全称条件。 -/ def CardPrimeCond : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι Unit s k) (N : ℝ), MaxSubgroupCond x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    CardAbs.sz k < p → (CardAbs.sz k : ℝ) ≤ N → N ^ 3 ≤ p → ∀ (i : Fin s) (P : Fin (max6 k s (i + 1) N) → psIdl (ResGeo.PFC p) (fun _ : ι => n)),
      (∀ a, P a ∈ submodSubfield_8 p n k (evalWittVector p n ρ) τ γ (fun j (_ : Unit) => grpOver p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s), R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
        R ∈ smDep p _ _ 1 (intermediateFieldIoc_2 k s (i + 1) * N) →
        DepSubmodDepCond p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (sgElim κ n x i)
          ((∏ a, supId (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)
/-- 要求满足 CardPrimeCond。 -/
def ArithAllDegreesFormCond_40 : Prop := PrimeDepCond_4 → CardPrimeCond_2 → PrimeMvPolyCond_14 → CardPrimeCond_8 → CardPrimeCond_3 → CardPrimeCond_7 → CardPrimeCond
/-- 规定有限类型的基数所需满足的全称条件。 -/
def CardPrimeCond_4 : Prop := PrimeDepCond_7 → PrimeDepCond_4 → PrimeDepCond_8 CardAbs.normLePow → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (x : CardZModCond ι Unit s k) (N : ℝ) (dp : elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ), (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    CardAbs.sz k < p → (CardAbs.sz k : ℝ) ≤ N → N ^ 3 ≤ p → (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → HeightGap x dq →
    E.RulesSumCond (subgroupElim_2 ι κ Unit n s k x) (evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)) dp (1 / (CardAbs.sz k : ℝ)) →
    ∀ i : Fin s, evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (submodSubgroup_2 κ n i) (sgElim κ n x i) ≤ arTuple k s i / CardAbs.sz k
/-- 规定有限类型的基数所需满足的全称条件。 -/
def CardPrimeCond_5 : Prop := PrimeDepCond_7 → PrimeDepCond_12 → PrimeDepCond_4 → PrimeDepCond_8 CardAbs.normLePow → CardPrimeCond → CardPrimeCond_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι Unit s k) (N : ℝ)
    (dp : elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ), (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    CardAbs.sz k < p → (CardAbs.sz k : ℝ) ≤ N → N ^ 3 ≤ p → (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → HeightGap x dq →
    E.RulesSumCond (subgroupElim_2 ι κ Unit n s k x) (evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)) dp (1 / (CardAbs.sz k : ℝ)) →
    MaxSubgroupCond x (fun j _ => g j) τ γ → SubmodSubfieldSubfieldCond p n s k z ρ pl g τ γ
/-- 规定ι所需满足的全称条件。 -/ def RulesCondSubgroupElimCond : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : CardZModCond ι Unit s k),
  RulesCond (subgroupElim_2 ι κ Unit n s k x)
/-- 规定对数所需满足的全称条件。 -/ def NumFieldCardCond_5 : Prop := NumFieldMvPolyCond_24 → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : CardZModCond ι Unit s k), (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ logNorm (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) * (varLocalHeight (y l) - e l * Real.log q) ≤ J) →
    (∀ i, TotalDegreeCoeffCond k ((Q + 1) * CardAbs.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) → MaxSubgroupCond x (fun j _ => g j) τ γ →
    AdmLogSmallMachineData (subgroupElim_2 ι κ Unit n s k x) Q J q M (elimTraceEnd (s := s) (k := k) n y ρ pl)
      (elimTraceEnd_3 (s := s) (k := k) n e pl)
end Arithmetic.ConstTuple.RuleSystem.Over
end
end

section -- P.M25967
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion ConstTuple.PlaceA ConstTuple.ContainsSpecialLinearNumField
open APF.PPM (sm6 relativeFinrank)
section unifEqRoot
variable {L V : Type} [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ} {y : V → L → WittVectorSubfieldCarrier p}
variable (p dep N y) in
/-- 用submodDep_8定义 submodSubfield_18。 -/ private def submodSubfield_18 (w : APF.PPM.sm6 (IhCases L V)) : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) dep) :=
  (submodDep_8 p dep N y w).map (smDep5 p dep (ResGeo.PFC p) N).subtype
/-- 证明子域的等价条件。 -/ private theorem submodSubfieldIffDep_2 {w : APF.PPM.sm6 (IhCases L V)} {Q : psIdl (ResGeo.PFC p) dep} :
    Q ∈ submodSubfield_18 p dep N y w ↔ DepSubmodDepCond p dep N y w Q := ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩
/-- 求出 submodSubfield_18 p dep N y (w ⊓ w') 的等价表达式。 -/ private theorem submodSubfieldEq_3 (w w' : APF.PPM.sm6 (IhCases L V)) :
    submodSubfield_18 p dep N y (w ⊓ w') = submodSubfield_18 p dep N y w ⊔ submodSubfield_18 p dep N y w' := Submodule.map_sup _ _ _
/-- 用归纳法证明左端元素属于 submodSubfield_18 p dep N y (.sm45 w l)。 -/ private theorem qMemSubmodSubfield {w : APF.PPM.sm6 (IhCases L V)} {l : List (APF.PPM.sm6 (IhCases L V))}
    {Q : psIdl (ResGeo.PFC p) dep} (h : Q ∈ submodSubfield_18 p dep N y w) (hl : ∀ x ∈ l, Q ∈ submodSubfield_18 p dep N y x) :
    Q ∈ submodSubfield_18 p dep N y (.sm45 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := submodSubfieldIffDep_2.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := submodSubfieldIffDep_2.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact submodSubfieldIffDep_2.2 ⟨h1, h2, h3⟩
/-- 证明子域的归属条件。 -/ private theorem qMemSubmodSubfield_3 {v : V} {T : Finset L} {θ : ℝ} {Q : psIdl (ResGeo.PFC p) dep}
    (h : Q ∈ smDep5 p dep (ResGeo.PFC p) N) (hQ : Q ∈ smDep4 dep (ResGeo.PFC p) (y v) (valLtOne2 T) (θ * N)) : Q ∈ submodSubfield_18 p dep N y (.atom (.t v T θ)) :=
  submodSubfieldIffDep_2.2 ⟨h, hQ⟩
end unifEqRoot
/-- 改写后证明左端表达式等于 C ((y l).coeff 0) + X (bottomA l h)。 -/ private theorem depEqCoeff_3 {L : Type} {dep : L → ℕ} {p : ℕ} [Fact p.Prime] (y : Pt p L (ResGeo.PFC p)) (l : L)
    (h : 0 < dep l) : algIndepEqZero dep (ResGeo.PFC p) y (X (bottomA l h)) = C ((y l).coeff 0) + X (bottomA l h) := by
  rw [algIndepEqZero, ev, aeval_X]
  show ((Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) dep) y + aevalId p dep (ResGeo.PFC p) : Pt p L _) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, aevalEqEqBottom l h]
  rfl
/-- 用归纳法证明 w.coeff 0 ^ p ^ j = w.coeff 0。 -/
private theorem coeffEq_96 {p : ℕ} [Fact p.Prime] {w : WittVectorSubfieldCarrier p} (hw : WittVector.frobenius w = w) (j : ℕ) : w.coeff 0 ^ p ^ j = w.coeff 0 := by
  induction j with
  | zero => rw [pow_zero, pow_one]
  | succ j ih => rw [pow_succ, pow_mul, ih, ← WittVector.coeff_frobenius_charP, hw]
/-- 分情况证明条件 CardPrimeCond_3。 -/ theorem oneLeCastInl [CardAbs] : CardPrimeCond_3 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N i gg E A DA _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hm0 : 0 < subgroupAux_11 ι κ Unit (m + 1) s (.inl (pl i)) := Nat.succ_pos m
  have h0 : 0 < subgroupAux_11 ι κ Unit (m + 1) s (.inr (.inr (.inl (i, ())))) := Nat.one_pos
  have toFunFinsupp : supId (κ := κ) (φ := Unit) (s := s) p (m + 1) (grpOver p _ _ (X (pl i))) = X (bottomA _ hm0) ^ p ^ m := by
    rw [grpOver, aeval_X, map_pow, aevalEqEqBottom (pl i) (Nat.succ_pos m), Nat.add_sub_cancel]
    exact congrArg (· ^ p ^ m) (rename_X _ _)
  rw [toFunFinsupp]
  have logDetGt := fun ω j => depMembership_13 (p := p) (K := ResGeo.PFC p) (ω := ω) hm0 rfl j
  have hDepMembershipEq := fun ω j => depMembership_13 (p := p) (K := ResGeo.PFC p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at hDepMembershipEq
  have hBottomEqBy : (X (bottomA _ h0) : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit (m + 1) s)) ∈ smDep p _ _ 1 k := by
    have := SigDep.qDep (hDepMembershipEq 1 1)
    rw [pow_one] at this
    exact depBound_3 (by simpa using hk) this
  have hBottomEqBy_2 : (X (bottomA _ hm0) ^ p ^ m : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit (m + 1) s)) ∈ smDep p _ _ 1 k := by
    have := SigDep.qDep (logDetGt 1 1)
    rw [pow_one] at this
    exact depBound_3 (by simpa using hk) this
  have iU : ∀ g : ι → Fin (trEnd ι (m + 1) s k + 1), algIndepEqZero (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p)
      (valuesAux (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
      (X (bottomA _ hm0) ^ p ^ m - X (bottomA _ h0)) ∈ smDep3 p _ _ (valLtOne2 (subgroupAux_10 κ i)) 1 := fun g => by
    have sr57 : valuesAux (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inl (pl i)) = ((g (pl i) : ℕ) : WittVectorSubfieldCarrier p) := by
      show (⇑WittVector.frobenius)^[m + 1 - (m + 1)] _ = _
      rw [Nat.sub_self]
      rfl
    have submoduleZMod_12 : valuesAux (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inl (i, ())))) =
        ((g (pl i) : ℕ) : WittVectorSubfieldCarrier p) := Function.iterate_fixed (map_natCast _ _) _
    have hw : WittVector.frobenius ((g (pl i) : ℕ) : WittVectorSubfieldCarrier p) = ((g (pl i) : ℕ) : WittVectorSubfieldCarrier p) := map_natCast _ _
    rw [map_sub, map_pow, depEqCoeff_3, depEqCoeff_3, sr57, submoduleZMod_12, add_pow_char_pow, ← map_pow, coeffEq_96 hw, (add_sub_add_left_eq_sub)]
    have h1 := SigDep.qDep5 (logDetGt (valLtOne2 (subgroupAux_10 κ i)) 1)
    have h2 := SigDep.qDep5 (hDepMembershipEq (valLtOne2 (subgroupAux_10 κ i)) 1)
    rw [pow_one, Nat.cast_one, one_mul, valLtOne2, ite_eq_left (by simp [subgroupAux_10])] at h1 h2
    exact Submodule.sub_mem _ h1 h2
  have y0A : valuesAux (s := s) (k := k) (m + 1) z ρ pl (.inl ()) = 0 := funext fun _ => Function.iterate_fixed (map_zero _) _
  -- 用 U 代表上式，随后只需处理这个新变量。
  generalize (X (bottomA _ hm0) ^ p ^ m : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit (m + 1) s)) = U at hBottomEqBy_2 iU ⊢
  generalize (X (bottomA _ h0) : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit (m + 1) s)) = π at hDepMembershipEq hBottomEqBy iU ⊢
  refine submodSubfieldIffDep_2.1 ?_
  have toFunFinsupp : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [submodSubfieldEq_3, toFunFinsupp, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjE : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hOT : π ^ j * (U - π) ^ (E - j) * A ∈ smDep5 p (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p) N :=
    SigDep.qDep3 (mulDep (mulDep (powDep hBottomEqBy j) (powDep (Submodule.sub_mem _ hBottomEqBy_2 hBottomEqBy) _)) hA) (by
      rw [Nat.cast_sub hjE]
      linarith)
  by_cases hj' : (gg + intermediateFieldAux_2 k s) * N < j
  · refine Submodule.mem_sup_right (qMemSubmodSubfield_3 hOT ?_)
    rw [y0A, depE9, mul_assoc]
    refine SigDep.mulSmDep (SigDep.valNonneg21 _)
      (SigDep.qDep2 (SigDep.qDep5 (hDepMembershipEq _ j)) ?_) _
    rwa [valLtOne2, ite_eq_left (Finset.mem_singleton_self _), mul_one]
  · have normLePow : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ submodSubfield_18 p _ N (valuesAux (s := s) (k := k) (m + 1) z ρ pl)
        (.atom (.t (.inr (.inr (i, g))) (subgroupAux_10 κ i) (2 * intermediateFieldAux_2 k s))) := fun g =>
      qMemSubmodSubfield_3 hOT (powMemSubmodDep (SigDep.valNonneg21 _) (iU g) (by
        rw [Nat.cast_sub hjE]
        linarith) _ _)
    refine Submodule.mem_sup_left (qMemSubmodSubfield (normLePow _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact normLePow _
end Arithmetic.ConstTuple.RuleSystem.Over
end
end

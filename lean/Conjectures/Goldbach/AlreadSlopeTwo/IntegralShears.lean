import Conjectures.Goldbach.AlreadSlopeTwo.SlopeTwoReduction3
import Conjectures.Goldbach.AlreadSlopeTwo.WittVectorReduction
import Conjectures.Goldbach.AlreadSlopeTwo.PrimeReduction
import Conjectures.Goldbach.AlreadSlopeTwo.SlopeTwoReduction4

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

/-! 对整系数剪切变换取平均，控制互素条件与阿拉凯洛夫次数的变化。 移动坐标使支撑不交，借此验证随机变量的独立性与剩余条件。 借助阿廷–哈塞指数的整性，在截断维特向量上处理加法与乘法的转换。 -/

section -- P.M56630
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory
open APF APF.Ultralimits RMA Arithmetic.E.InlH
/-- 规定指数函数所需满足的全称条件。 -/ def SubmodInjectiveCond : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (α γ : σ) (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π : ℝ), LocMes Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.IsFinGenerated y → BinFm.IntStep y ρ →
    Nonempty (Datum Z α γ y ρ k N H (2 * π + 2 * H * Real.exp (z γ - z α)))
/-- 要求 (Datum Z α γ y ρ k N H π') 的非空性。 -/ def SubmodLocCond_8 : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (α γ : σ) (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π' : ℝ), (∀ δ, Loc (Z δ)) → 0 ≤ π' → (∀ v, fderivEqAdd (castGtNeSec Z) (castGtNeSec (sm42 Z α γ 1 (N v))) ≤ π') → Function.Injective N →
    (∀ v, |N v| ≤ H) → 1 ≤ H → A.IsFinGenerated y → BinFm.IntStep y ρ → Nonempty (Datum Z α γ y ρ k N H π')
/-- 要求以 π + 2 * |(χ : ℝ)| * Real.exp (c - x) 为上界。 -/ def SubmodDisjointCond_3 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (α γ : σ) (I I' : Finset MAI) (x c π : ℝ) (χ : ℤ),
    α ≠ γ → DependsMes (fun _ : Unit => Z α) (fun _ => x) I' → Disjoint I I' → (∀ δ, δ ≠ α → DependsOn (Z δ) (I : Set MAI)) →
    eventProb (fun ω => Real.exp c < |(Z γ ω : ℝ)|) ≤ π → fderivEqAdd (castGtNeSec Z) (castGtNeSec (sm42 Z α γ 1 χ)) ≤ π + 2 * |(χ : ℝ)| * Real.exp (c - x)
/-- 要求满足 F.E.saMvP (atTopElim s)。 -/ def SubmodCond_14 : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') (s : ℤ × ℤ), F.SrLam s → F.E.saMvP (atTopElim s)
/-- 要求 A.IsFinGenerated (F.rHBd s) 等条件。 -/ def SubmodSupportMonomCond : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (s : ℤ × ℤ),
    A.IsFinGenerated y → F.SrLam s → A.IsFinGenerated (F.rHBd s) ∧ BinFm.IntStep (F.rHBd s) (k * ρ) ∧ (F.rHBd s).mom1 = k * y.mom1 ∧
      d.D (F.rHBd s) ≤ F.suppLeUniv S + (k * ρ : ℝ) ^ 2 * ht s
/-- 规定 radius (F.rHBd s).negShift 的等价表达式。 -/ def SubmodCond_18 : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') (s s' : ℤ × ℤ), F.SrLam s → F.SrLam s' → radius (F.rHBd s).negShift = radius (F.rHBd s').negShift
/-- 规定对数所需满足的全称条件。 -/ def SubmodLocCond_3 : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (s : ℤ × ℤ) (a : σ × Fin n → ℝ≥0) (e p m T : ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.IsFinGenerated y → SmBd S Z a y e p m →
    SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2 * k + 8 ≤ S.pmin ∧ 2 * H < S.pmin → F.SrLam s → ht s + Real.log (H + 1) ≤ T →
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) + S.srScale2 k (∑ x, (a x : ℝ))
    let m' := m + 4 * (k * ρ) * F.suppLeUniv S / S.η + 2 * (k + 1) * T
    SmBd S (sm42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.rHBd s) (δ / k + √(2 * μ / k)) (p - π') m' ∧ ∀ m'', FamA S Z (p - π') m'' → m' + m'' < S.W.card →
        k * valLtOne S a 0 ^ 2 - μ - δ * valLtOne S a 0 ≤ radius (F.rHBd s).negShift * valLtOne S a 0 ∧ radius (F.rHBd s).negShift ≤ k * valLtOne S a 0 + δ
/-- 规定半径所需满足的全称条件。 -/ def NumFieldFinrankCond_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n) (κ κ₁ : ℝ) (l : ℝ≥0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e e₀ b : ℝ)
    (E : σ → MSS → ZMod (p ^ n)) (N : Fin k → ℤ) (s₁ s₂ : ℤ) (u : Fin k → W.M.F) (x : W.M.F),
    SmOnePt ζ κ κ₁ l → Ar5 ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → LocU (fun ω α => E α ω) → Function.Injective (fun v => (N v : ZMod p)) → ¬ (p : ℤ) ∣ s₂ →
    (∀ v, dist (u v) (ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a) ≤ e₀) →
    dist x (evalE7 (K := AlgebraicClosure (ZMod p)) p (fun v => oneCl (N v : ZMod p)) u (oneCl ((s₁ : ZMod p) / s₂))) ≤ b →
    let EsImpl := Function.update E α fun ω => (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω
    let r := radius (ζ E a)
    let δ := k * e₀ + b
    let μ := eNNRealLeMetric n κ (fun j => a (α, j)) - eNNRealLeMetric n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ cPair x (ζ EsImpl a) ∧ dist ((k : ℝ≥0)⁻¹ • x) (ζ EsImpl a) ≤ δ / k + √(2 * μ / k) ∧ radius x ≤ k * r + δ
/-- 规定对数所需满足的全称条件。 -/ def SubmodPminCond : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (s : ℤ × ℤ) (T : ℝ),
    F.SrLam s → 2 * H < S.pmin → ht s + Real.log (H + 1) ≤ T → S.EvalGtNcard (4 * (k * ρ) * F.suppLeUniv S / S.η + 2 * (k + 1) * T) fun P =>
      ¬ ((P : ℕ) : ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v : ZMod P)) ∧ (∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0) ∧
      dist (A.reduceFil P (F.rHBd s)) (evalE7 (K := AlgebraicClosure (ZMod P)) P (fun v => oneCl (N v : ZMod P))
        (fun v => A.reduceFil P (F.E.z v)) (oneCl ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η)
/-- 用存在条件刻画与素进赋值有关的性质。 -/ def SubmodPrimesCond : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n),
    A.IsFinGenerated y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.suppLeUniv S) ∧ ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u → let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).isUnitIffEval (m • (k : ℝ≥0)⁻¹ • F.rHBd (0, 1))) ((A.pl ℓ).isUnitIffEval (m • (k : ℝ≥0)⁻¹ • F.rHBd ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (radius (F.rHBd (0, 1)).negShift / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)
/-- 规定积所需满足的全称条件。 -/ def ArithCond_65 : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0), 0 ≤ κ → SubMem a a' →
    0 ≤ eNNRealLeMetric n κ a - eNNRealLeMetric n κ a' ∧ eNNRealLeMetric n κ a - eNNRealLeMetric n κ a' ≤ n * κ
/-- 要求 NumFieldFinrankCond_14 等条件。 -/
def SubmodCondCond_36 : Prop := NumFieldFinrankCond_14 ∧ SubmodPminCond ∧ SubmodLocCond_8 ∧ SubmodDisjointCond_3 ∧ SubmodInjectiveCond ∧ SubmodCond_14 ∧ SubmodSupportMonomCond ∧ SubmodCond_18 ∧ SubmodLocCond_3 ∧ SubmodPrimesCond ∧ ArithCond_65
/-- 要求 0 < k 等条件。 -/ def SubmodContainsSpecialLinear : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (b C : ℕ) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    PowSqLe S b J t → LogScale n b C S.c₀ J t → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.IsFinGenerated y → SmBd S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k ∧ (k : ℝ) ≤ t ^ 9 → (H : ℝ) ≤ t ^ 10 → (ρ : ℝ) ≤ t ^ (b + 16) →
    d.D y ≤ J ^ (5 / 4 : ℝ) → F.SrLam s → ht s ≤ J ^ (3 / 2 : ℝ) →
    F.suppLeUniv S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.rHBd s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      SmBd S (sm42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.rHBd s) (e + 1 + S.lam * √(n / k)) (p - π') (m + J ^ 5)
/-- 要求 NumFieldFinrankCond_14 等条件。 -/
def SubmodCondCond : Prop := NumFieldFinrankCond_14 ∧ SubmodPminCond ∧ SubmodInjectiveCond ∧ SubmodCond_14 ∧ SubmodSupportMonomCond ∧ SubmodCond_18 ∧ SubmodLocCond_3 ∧ SubmodPrimesCond ∧ ArithCond_65
/-- 引入条件 SubmodContainsSpecialLinear。 -/ def ArithCond_74 : Prop := SubmodContainsSpecialLinear
end Arithmetic.E.PminBigOperatorsTheory
end
end

section -- P.M96003
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.ExpBd.CoeIntIsUnitIffIsCoprimePrimeIffTheory
open APF APF.Ultralimits RMA APF.ResGeo APF.Ultralimits.PrimesMass APF.Ultralimits.IdxDiscrete Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory
/-- 分情况证明和的等式。 -/ theorem updateGt {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω) {α γ : σ} (hNeA : α ≠ γ) {b : ZMod (p ^ n)}
    (hb : IsUnit b) (c : ZMod (p ^ n)) : LocU fun ω δ => Function.update E α (fun ω => b * E α ω + c * E γ ω) δ ω := by
  have := hE.comp (cardEqSubtype (poly8 α γ b c) (surjPoly hNeA hb c))
  convert this using 1
  funext ω δ
  by_cases hδ : δ = α
  · subst hδ
    simp [poly8]
  · simp [poly8, hδ]
/-- 用线性估计证明条件 NumFieldFinrankCond_14。 -/ theorem dsimpZMod : NumFieldFinrankCond_14 := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn hNeA hk hE hN hs₂ hu hx
  dsimp only
  have hp : ((s₂ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have isUnit : IsUnit ((s₂ : ℤ) : ZMod (p ^ n)) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => ((N v : ℤ) : ZMod (p ^ n))) ((s₂ : ℤ) : ZMod (p ^ n)) ((s₁ : ℤ) : ZMod (p ^ n))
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
    rw [Finset.sum_congr rfl fun v _ => sqEqNonnegEq2 hζ (hSizeNonneg v) hE a, Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  have hsum : ∑ v, dist (u v) (z v) ≤ k * e₀ := by
    refine (Finset.sum_le_sum fun v _ => hu v).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have opTgt : dist x h ≤ k * e₀ + b := by
    have t := dist_triangle x (evalE7 (K := AlgebraicClosure (ZMod p)) p (fun v => oneCl (((N v : ℤ) : ZMod p))) u s) h
    linarith [evalBd.1]
  have matA : k * RMA.radius (ζ E a) ^ 2 - (eNNRealLeMetric n κ (fun j => a (α, j)) - eNNRealLeMetric n κ (fun j => a (γ, j)) + e) ≤
      RMA.cPair h (ζ (Function.update E α fun ω => ((s₂ : ℤ) : ZMod (p ^ n)) * E α ω + ((s₁ : ℤ) : ZMod (p ^ n)) * E γ ω) a) := by
    have := bound
    linarith
  have notBallCountable := powLeMat10 hk hAddBd20 hZMod_11 matA opTgt
  refine ⟨notBallCountable.1, notBallCountable.2, ?_⟩
  have t := dist_triangle x h 0
  change dist x 0 ≤ _
  have e1 : RMA.radius h = dist h 0 := rfl
  linarith
end Arithmetic.E.PminBigOperatorsTheory.ExpBd.CoeIntIsUnitIffIsCoprimePrimeIffTheory
end
end

section -- P.M01980
open scoped NNReal BigOperators
namespace Arithmetic.E.PminBigOperatorsTheory.ExpBd.CoeSumSumFilterTheory
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory
/-- 求出 ∑ l ∈ Finset.range n, subMemL a l 的等价表达式。 -/ theorem inrLeMul (n : ℕ) (a : Fin n → ℝ≥0) :
    ∑ l ∈ Finset.range n, subMemL a l = ∑ j, a j * ((j : ℕ) + 1) := by
  unfold Ultralimits.subMemL
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hj := j.isLt
  have e : (Finset.range n).filter (fun l => l ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e, Finset.card_range]
  push_cast
  ring
/-- 求出 eNNRealLeMetric n κ a 的等价表达式。 -/ theorem matEqRange (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    eNNRealLeMetric n κ a = κ * ∑ l ∈ Finset.range n, (subMemL a l : ℝ) := by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (inrLeMul n a)
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h
  rw [h, Ultralimits.eNNRealLeMetric, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
/-- 逐步推得条件 ArithCond_65。 -/ theorem mulSubSumSubDistrib : ArithCond_65 := by
  intro n κ a a' hκ ilImpl
  simp only [matEqRange]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have h0 : ∀ l ∈ Finset.range n, (0 : ℝ) ≤ (subMemL a l : ℝ) - subMemL a' l := fun l _ =>
    sub_nonneg.2 (NNReal.coe_le_coe.2 (ilImpl l).1)
  have h1 : ∀ l ∈ Finset.range n, (subMemL a l : ℝ) - subMemL a' l ≤ 1 := fun l _ => by
    have := NNReal.coe_le_coe.2 (ilImpl l).2.1
    push_cast at this
    linarith
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg h0), ?_⟩
  have hs : ∑ l ∈ Finset.range n, ((subMemL a l : ℝ) - subMemL a' l) ≤ n := by
    calc _ ≤ ∑ l ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum h1
      _ = n := by simp
  have := mul_le_mul_of_nonneg_left hs hκ
  linarith
/-- 用线性估计证明条件 SubmodSupportMonomCond。 -/ theorem offData (hoff : SubmodCond_14) : SubmodSupportMonomCond := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have off : F.E.saMvP (atTopElim s) := hoff F s hs
  have dEqAdd : F.E.sumR = k * ρ := by
    simp only [BinFm.Data.sumR, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨AGG.imSubset F.E.toData F.E.fin (atTopElim s), ?_, ?_, ?_⟩
  · have h := IsCoprimeInt.oneInfty F.E off
    rw [dEqAdd] at h
    exact h
  · show (F.E.rHBd (atTopElim s)).mom1 = k * y.mom1
    rw [IsCoprimeInt.sum3 F.E off]
    have e : ∀ v, (F.E.z v).mom1 = y.mom1 := fun v => by
      rw [F.lab v]
      exact GsGeo.sgMatEq A.toGsGeo (F.g v) y
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · have h := S.hA.clsA F.E s hs.1 off
    have e : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.lab v]
      exact d.actAbsEq (F.g v) hy
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, dEqAdd, F.diteEqLeftConstEq] at h
    show d.D (F.E.rHBd (atTopElim s)) ≤ _
    unfold Datum.suppLeUniv
    push_cast at h ⊢
    linarith
end Arithmetic.E.PminBigOperatorsTheory.ExpBd.CoeSumSumFilterTheory
end

section -- P.M39488
namespace Arithmetic.E.PminBigOperatorsTheory
open Arithmetic.E.InlH
/-- 要求满足 SubmodLocCond_8。 -/ def SubmodCondCond_46 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodLocCond_8
/-- 要求满足 SubmodDisjointCond_3。 -/ def SubmodCondCond_47 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodDisjointCond_3
/-- 要求满足 SubmodInjectiveCond。 -/ def SubmodCondCond_5 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodInjectiveCond
/-- 要求满足 SubmodCond_14。 -/ def SubmodCondCond_10 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCond_14
/-- 要求满足 ArithCond_65。 -/ def SubmodCondCond_19 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → ArithCond_65
/-- 要求满足 SubmodSupportMonomCond。 -/
def SubmodCondCond_24 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCond_14 → SubmodSupportMonomCond
/-- 要求满足 SubmodCond_18。 -/ def SubmodCondCond_13 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCond_14 → SubmodCond_18
/-- 要求满足 SubmodPrimesCond。 -/
def SubmodCondCond_4 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCond_14 → SubmodSupportMonomCond → SubmodCond_18 → SubmodPrimesCond
/-- 要求满足 NumFieldFinrankCond_14。 -/ def SubmodCondCond_18 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → NumFieldFinrankCond_14
/-- 要求满足 SubmodPminCond。 -/
def SubmodCondCond_3 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCond_14 → SubmodSupportMonomCond → SubmodPminCond
/-- 要求满足 SubmodLocCond_3。 -/
def SubmodCondCond_6 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCond_14 → SubmodSupportMonomCond → SubmodCond_18 → ArithCond_65 → NumFieldFinrankCond_14 → SubmodPminCond → SubmodLocCond_3
/-- 要求满足 SubmodContainsSpecialLinear。 -/
def ArithCond_553 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCondCond_36 → SubmodContainsSpecialLinear
/-- 要求满足 SubmodContainsSpecialLinear。 -/
def ArithCond_112 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCondCond → SubmodContainsSpecialLinear
end Arithmetic.E.PminBigOperatorsTheory
end

section -- P.M55892
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.ExpBd.SubmodPrimesCond
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory
/-- 以 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) 为上界。 -/ theorem midMem {L : Type} [CRL L] (v : GeoPlace L) (x0 x1 z : L2F L) (m : ℝ≥0) (X c : ℝ)
    (hClBallMem : radius x0.negShift = X) (hX1 : radius x1.negShift = X) (hz : dist z x0 ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x1 (v.isUnitIffEval (m • z))) :
    dist (v.isUnitIffEval (m • x0)) (v.isUnitIffEval (m • x1)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ X := hClBallMem ▸ valNN _
  have m0 : (0 : ℝ) ≤ m := m.2
  have opTgt : dist (v.isUnitIffEval (m • x0)) (v.isUnitIffEval (m • z)) ≤ 2 * m := by
    refine (v.intgIdL _ _).1.trans ?_
    rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, RMA.distE]
    have h : dist x0.negShift z.negShift ≤ 2 := (L2F.distBd2 v.totalRank_eq_one x0 z).trans ((dist_comm x0 z).le.trans hz)
    nlinarith
  have e0 : dist (v.isUnitIffEval (m • x0)) L2Pt.o = m * X := by rw [v.dist5, L2F.eqNeSimpEq, RMA.val3, hClBallMem]
  have ho : dist (v.isUnitIffEval (m • z)) L2Pt.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x0)) L2Pt.o, dist_comm (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x0))]
  have hvol := (v.intgIdL (m • z) (m • z)).2.1
  have limTop := (v.matEqDist (m • x1) (m • z)).2 _ hvol
  have bs : v.b (m • x1) (v.isUnitIffEval (m • z)) = m * v.b x1 (v.isUnitIffEval (m • z)) := by
    have h := v.natAbsEqMul m 0 x1 (v.isUnitIffEval (m • z))
    rwa [L2F.natAbsEqX] at h
  rw [bs, L2F.eqNeSimpEq, RMA.val3, hX1] at limTop
  have d0 := dist_nonneg (x := v.isUnitIffEval (m • z)) (y := L2Pt.o)
  have sq : dist (v.isUnitIffEval (m • z)) L2Pt.o ^ 2 ≤ (m * (X + 2)) ^ 2 := pow_le_pow_left₀ d0 ho 2
  have key : dist (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x1)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb m0]
  linarith [dist_triangle (v.isUnitIffEval (m • x0)) (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x1))]
/-- 清除分母后证明条件 SubmodPrimesCond。 -/
theorem kposIsCoprimeZeroLeft (oneInfty2 : SubmodCond_14) (onePtD : SubmodSupportMonomCond) (submodCond_69 : SubmodCond_18) : SubmodPrimesCond := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have valuationBound_17 : F.SrLam (0, 1) := ⟨isCoprime_zero_left.2 isUnit_one, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have hAlgClosId2 := oneInfty2 F (0, 1) valuationBound_17
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.hA.stepBd2 F.E (by simpa [atTopElim] using hAlgClosId2)
  have hCardLeR : F.E.sumR = k * ρ := by simp [BinFm.Data.sumR, F.range]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.E.z v) = d.D y := fun v => by rw [F.lab]; exact d.actAbsEq _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hCardLeR, F.diteEqLeftConstEq, Datum.suppLeUniv]
    push_cast
    ring
  dsimp only
  have hIsCoprimeOneRightEq : F.SrLam ((u : ℤ), 1) := ⟨isCoprime_one_right, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have hKposAux := oneInfty2 F ((u : ℤ), 1) hIsCoprimeOneRightEq
  obtain ⟨powMemSubmod_2, isIntegralAux_15, -, -⟩ := onePtD F S (0, 1) hy valuationBound_17
  obtain ⟨z, sr8, -, totalDegreeEqElim, isIntegralAux⟩ := TransIsLtOne.exAlgRange d powMemSubmod_2 ((k : ℝ≥0)⁻¹)
  have hSupportMonomEqBy : BinFm.IntStep z (ρ + 1) := by
    have h := isIntegralAux _ isIntegralAux_15
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne') (by simpa [atTopElim] using hKposAux) sr8 hSupportMonomEqBy
  have addBd2 := BinFm.addBd2 A.mass F.E.toData hk 1 (by simp) (by simpa [atTopElim] using hAlgClosId2) k (by simp) (by positivity) z (ρ + 1) hSupportMonomEqBy
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero, NNReal.coe_natCast] at addBd2
  have short := L2F.distBd2 (A.pl ℓ).totalRank_eq_one z ((k : ℝ≥0)⁻¹ • F.E.rHBd (0, 1))
  rw [L2F.eqNeSimpEq] at short
  have e0 : F.rHBd (0, 1) = F.E.rHBd (0, 1) := by simp only [Datum.rHBd, atTopElim, Int.cast_zero, Int.cast_one]
  have e1 : F.rHBd ((u : ℤ), 1) = F.E.rHBd (((u : ℤ) : ℚ), 1) := by simp only [Datum.rHBd, atTopElim, Int.cast_one]
  have hDistEq_12 : dist z ((k : ℝ≥0)⁻¹ • F.E.rHBd (0, 1)) ≤ 2 := by rw [← e0]; exact totalDegreeEqElim
  have ContainsSpecialLinearPtsCondition : 0 ≤ radius (F.E.rHBd (0, 1)).negShift := valNN _
  have hQ : radius (F.E.rHBd (0, 1)).negShift ^ 2 / k - 2 * radius (F.E.rHBd (0, 1)).negShift ≤
      (F.E.h A.mass).matUnder 1 z (ρ + 1) - z.mom1 * ∑ v, (F.E.z v).mom1 := by
    nlinarith [addBd2, mul_le_mul_of_nonneg_right (short.trans hDistEq_12) ContainsSpecialLinearPtsCondition]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((radius (F.rHBd (0, 1)).negShift / k) ^ 2 - 2 * (radius (F.rHBd (0, 1)).negShift / k)) -
      2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤ (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.rHBd ((u : ℤ), 1)) ((A.pl ℓ).isUnitIffEval (m • z)) := by
    have h := (A.pl ℓ).natAbsEqMul (k : ℝ≥0)⁻¹ 0 (F.rHBd ((u : ℤ), 1)) ((A.pl ℓ).isUnitIffEval (m • z))
    rw [L2F.natAbsEqX, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e0, e1]
    have hm1 := mul_le_mul_of_nonneg_left hQ m.2
    rw [← mm] at G
    have hG : (m : ℝ) * (radius (F.E.rHBd (0, 1)).negShift ^ 2 / k - 2 * radius (F.E.rHBd (0, 1)).negShift) - 2 * ((ρ : ℝ) + 1) * τ₀ ℓ ≤
        (A.pl ℓ).b (F.E.rHBd (((u : ℤ) : ℚ), 1)) ((A.pl ℓ).isUnitIffEval (m • z)) := (sub_le_sub_right hm1 (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hClBallMem : radius ((k : ℝ≥0)⁻¹ • F.rHBd (0, 1)).negShift = radius (F.rHBd (0, 1)).negShift / k := by
    rw [L2F.eqNeSimpEq, RMA.val3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : radius ((k : ℝ≥0)⁻¹ • F.rHBd ((u : ℤ), 1)).negShift = radius (F.rHBd (0, 1)).negShift / k := by
    rw [L2F.eqNeSimpEq, RMA.val3, submodCond_69 F _ _ hIsCoprimeOneRightEq valuationBound_17, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  refine (midMem (A.pl ℓ) _ _ z m _ _ hClBallMem hX1 totalDegreeEqElim hb).trans (le_of_eq ?_)
  congr 2
  ring
/-- 由 oneInfty2 推出 SubmodCondCond_4。 -/
theorem arithmeticFilter_7 : SubmodCondCond_4 := fun _ _ _ oneInfty2 onePtD submodCond_69 => kposIsCoprimeZeroLeft oneInfty2 onePtD submodCond_69
end Arithmetic.E.PminBigOperatorsTheory.ExpBd.SubmodPrimesCond
end
end

section -- P.M11380
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.ExpBd.SubmodLocCond_3
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory
/-- 改写后证明 let EsImpl。 -/
theorem sEval (resAux_25 : NeZeroSubmodCond_5) (resAux_22 : NeZeroSubmodCond_4) (submodCond_68 : SubmodCond_29) (hCA : NumFieldFinrankCond_14)
    {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (s : ℤ × ℤ)
    (a : σ × Fin n → ℝ≥0) (e p : ℝ) (P : Nat.Primes) (hP : P ∈ S.W)
    (hn : 0 < n) (hαγ : α ≠ γ) (hk : 0 < k) (hAddLePmin : 2 * k + 8 ≤ S.pmin)
    (hint : SubMem (fun j => a (α, j)) (fun j => a (γ, j)))
    (subgroupEquiv_26 : ∀ (g : sgEquiv) E, ZMod2 ((P : ℕ) ^ n) (submodAux_21 g Z) E p → dist (A.reduceFil P (g • y)) (S.ζ P E a) ≤ e)
    (hnd : ¬ ((P : ℕ) : ℤ) ∣ s.2) (hinj : Function.Injective (fun v => (N v : ZMod P)))
    (hred : dist (A.reduceFil P (F.rHBd s)) (evalE7 (K := AlgebraicClosure (ZMod P)) P (fun v => oneCl (N v : ZMod P))
        (fun v => A.reduceFil P (F.E.z v)) (oneCl ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η))
    (E : σ → MSS → ZMod ((P : ℕ) ^ n)) (hE : ZMod2 ((P : ℕ) ^ n) Z E (p - π')) :
    let EsImpl := Function.update E α fun ω => (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω
    let r := radius (S.ζ P E a)
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) + S.srScale2 k (∑ x, (a x : ℝ))
    k * r ^ 2 - μ - δ * r ≤ cPair (A.reduceFil P (F.rHBd s)) (S.ζ P EsImpl a) ∧
      dist ((k : ℝ≥0)⁻¹ • A.reduceFil P (F.rHBd s)) (S.ζ P EsImpl a) ≤ δ / k + √(2 * μ / k) ∧ radius (A.reduceFil P (F.rHBd s)) ≤ k * r + δ := by
  have hu : ∀ v, dist (A.reduceFil P (F.E.z v))
      (S.ζ P (Function.update E α fun ω => E α ω + (N v : ZMod ((P : ℕ) ^ n)) * E γ ω) a) ≤ e := by
    intro v
    have h1 := resAux_25 ((P : ℕ) ^ n) Z E (p - π') α γ 1 (N v) hE hαγ (by rw [Int.cast_one]; exact isUnit_one)
    have h2 := resAux_22 ((P : ℕ) ^ n) _ (submodAux_21 (F.g v) Z) _ (p - π') π' h1 (submodCond_68 _ _ _ (F.off v))
    rw [sub_add_cancel] at h2
    have h3 := subgroupEquiv_26 (F.g v) _ h2
    simp only [Int.cast_one, one_mul] at h3
    rw [F.lab v]
    exact h3
  exact hCA (P : ℕ) (A.res P) n (S.ζ P) S.κ S.κ₁ S.lam α γ a k (S.srScale2 k (∑ x, (a x : ℝ))) e
    (√(4 * (k * ρ) * S.η)) E N s.1 s.2 (fun v => A.reduceFil P (F.E.z v)) (A.reduceFil P (F.rHBd s))
    (S.lam3 P hP) (S.cbA P hP α γ a k hαγ hint hAddLePmin) hn hαγ hk hE.1 hinj hnd hu hred
/-- 逐步推得 ((b : ℤ) : ZMod ((P : ℕ) ^ n)) 的可逆性。 -/ theorem isUnitZMod_2 (P : Nat.Primes) (n : ℕ) (b : ℤ) (h : ¬ ((P : ℕ) : ℤ) ∣ b) :
    IsUnit ((b : ℤ) : ZMod ((P : ℕ) ^ n)) := by
  have hp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
  have hc : IsCoprime (((P : ℕ) : ℤ) ^ n) b := (hp.coprime_iff_not_dvd.2 h).pow_left
  obtain ⟨u, v, huv⟩ := hc
  have h' := congrArg (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) huv
  push_cast at h'
  have h0 : ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [h0, mul_zero, zero_add] at h'
  exact ⟨⟨_, _, (mul_comm _ _).trans h', h'⟩, rfl⟩
/-- 逐步推得条件 SubmodCondCond_6。 -/ theorem arithmeticFilter_6 : SubmodCondCond_6 := by
  intro hV hW hR _ _ _ _ hCA injectiveAlgebraMap_26
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, resAux_22, -, -, resAux_25, hRes_10, -, submodCond_68, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, -, hRes_9, -, hRes_7, -⟩ := hW
  obtain ⟨-, -, -, -, -, transferAux_6, -, -, -, transferAux_5, -, -, transferAux_7, -⟩ := hR
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ hLoc _ hrep hint hk hpmAux ep3 hT
  obtain ⟨hAddLePmin, hLogEqLogLeLog_2⟩ := hpmAux
  intro δ μ m'
  have h1 := transferAux_7 S Z (fun P E => S.ζ P E a) y e p m hrep (transferAux_5 S a).1 hLoc
  have h2 := injectiveAlgebraMap_26 F S s T ep3 hLogEqLogLeLog_2 hT
  obtain ⟨B, hB, hgood⟩ := hRes_9 S _ _ _ _ h1 h2
  have hB' : (B.card : ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP logHt8 E' hEImpl => ?_⟩, fun m'' hF hcard => ?_⟩
  · obtain ⟨subgroupEquiv_26, hnd, hinj, -, hred⟩ := hgood P hP logHt8
    obtain ⟨E, hE, rfl⟩ := hRes_10 _ Z E' (p - π') α γ s.2 s.1 hαγ (isUnitZMod_2 P n s.2 hnd) hEImpl
    have hc := sEval resAux_25 resAux_22 submodCond_68 hCA F S s a e p P hP hn hαγ hk hAddLePmin hint subgroupEquiv_26 hnd hinj hred E hE
    dsimp only at hc
    show dist (A.reduceFil P ((k : ℝ≥0)⁻¹ • F.rHBd s)) _ ≤ _
    rw [AGG.resE]
    exact hc.2.1
  · obtain ⟨P, hP, ⟨subgroupEquiv_26, hnd, hinj, -, hred⟩, E, hE⟩ :=
      hRes_7 S _ _ (hRes_9 S _ _ _ _ ⟨B, hB', hgood⟩ hF) hcard
    have hc := sEval resAux_25 resAux_22 submodCond_68 hCA F S s a e p P hP hn hαγ hk hAddLePmin hint subgroupEquiv_26 hnd hinj hred E hE
    dsimp only at hc
    obtain ⟨c1, -, c3A⟩ := hc
    have submodSpanAux_53 := (resAux_25 _ Z E (p - π') α γ s.2 s.1 hE hαγ (isUnitZMod_2 P n s.2 hnd)).1
    obtain ⟨EsImpl, hUpdate_14⟩ : ∃ EsImpl, EsImpl = Function.update E α fun ω =>
      (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω := ⟨_, rfl⟩
    rw [← hUpdate_14] at submodSpanAux_53 c1
    have hr : radius (S.ζ P E a) = valLtOne S a 0 := (transferAux_6 S P E a a hP hE.1).2.1
    have hrs := (transferAux_6 S P _ a a hP submodSpanAux_53).2.1
    have spanUniv_33 := (S.lam3 P hP).mean _ a submodSpanAux_53
    have hip := L2F.matE23 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.reduceFil P (F.rHBd s)) (S.ζ P EsImpl a)
    rw [spanUniv_33, mul_zero, sub_zero] at hip
    have e2 : radius (A.reduceFil P (F.rHBd s)).negShift = radius (F.rHBd s).negShift := by
      rw [← ResGeo.Lift.res6, AGG.res3]
    rw [hr] at c1 c3A
    refine ⟨c1.trans ?_, (L2F.rBd2 (L := A.M.Sub Unit) A.mass _).trans ?_⟩
    · rw [← hip, ← e2, ← hrs]
      refine (le_abs_self _).trans ((matLeMul _ _).trans ?_)
      exact mul_le_mul_of_nonneg_left (L2F.rBd2 (L := (A.res P).M.Sub Unit) (A.res P).mass _) (valNN _)
    · rw [← AGG.res3 P (F.rHBd s)]
      exact c3A
end Arithmetic.E.PminBigOperatorsTheory.ExpBd.SubmodLocCond_3
end
end

section -- P.M07680
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.ExpBd.SubmodPminCond
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory
/-- 改写后证明 ∑ v, d.D (F.E.z v) = k * d.D y。 -/ theorem sumEqMul_6 {A : AGG} (d : ArakDeg A) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') : ∑ v, d.D (F.E.z v) = k * d.D y := by
  have h : ∀ v, d.D (F.E.z v) = d.D y := by
    intro v
    have e := d.actAbsEq (F.g v)⁻¹ (F.E.fin v)
    rw [F.lab v] at e ⊢
    have back : A.toGsGeo.actFil (F.g v)⁻¹ (F.g v • y) = y := inv_smul_smul (F.g v) y
    rw [back] at e
    exact e.symm
  simp [h]
/-- 化简后得到 (F.E.sumR : ℝ) = k * ρ。 -/ theorem mulEq_120 {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') : (F.E.sumR : ℝ) = k * ρ := by
  show ((∑ v, F.E.R v : ℕ) : ℝ) = _
  simp [F.range]
/-- 逐步推得条件 SubmodCondCond_3。 -/ theorem completionEqGoodReduction : SubmodCondCond_3 := by
  intro _hV hW fibreAux_2 backAux_2 hPresheafEq_2
  obtain ⟨-, -, -, -, -, -, -, -, -, primesCard, -, -, filterLeDivIff, filterPrimes_3, -, -, -⟩ := hW
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s T hok hH hT
  obtain ⟨-, hs2Aux, elimNode⟩ := hok
  obtain ⟨evalA2, hEvalCompletionEq_2, hEvalCompletionEq, completionE⟩ := S.hA.goodReduction F.E
  have hCardLeR : (F.E.sumR : ℝ) = k * ρ := mulEq_120 F
  have hsum : ∀ t : Finset Nat.Primes, ∑ P ∈ t, evalA2 P * Real.log (P : ℕ) ≤ 2 * ((k : ℝ) * ρ) * F.suppLeUniv S := by
    intro t
    refine (hEvalCompletionEq t).trans (le_of_eq ?_)
    rw [hCardLeR, sumEqMul_6 d F, F.diteEqLeftConstEq]
    unfold Datum.suppLeUniv
    ring
  have m1 := filterLeDivIff S evalA2 (2 * ((k : ℝ) * ρ) * F.suppLeUniv S) S.η hEvalCompletionEq_2 S.hValuePos_2 hsum
  have hM : ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) = Real.exp (ht s) := by
    unfold ht
    rw [Real.exp_log]
    exact Nat.cast_pos.2 (lt_of_lt_of_le (Int.natAbs_pos.2 hs2Aux) (le_max_right _ _))
  have habs : ∀ x : ℤ, x.natAbs ≤ max s.1.natAbs s.2.natAbs → |(x : ℝ)| ≤ Real.exp (ht s) := by
    intro x hx
    have c : ((x.natAbs : ℕ) : ℝ) ≤ ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) := Nat.cast_le.2 hx
    rw [Nat.cast_natAbs] at c
    rw [← hM, ← Int.cast_abs]
    exact c
  have diffExp : 0 ≤ Real.log ((H : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)])
  have e1 := habs s.1 (le_max_left _ _)
  have e2 := habs s.2 (le_max_right _ _)
  have hb2 : |(s.2 : ℝ)| ≤ Real.exp T := e2.trans (Real.exp_le_exp.2 (by linarith))
  have hbv : ∀ v, |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    intro v
    have aevalAux_81 : |((N v : ℤ) : ℝ)| ≤ H := by
      rw [← Int.cast_abs]
      exact_mod_cast F.le v
    have hm : |((N v : ℤ) : ℝ) * s.2| ≤ H * Real.exp (ht s) := by
      rw [abs_mul]
      exact mul_le_mul aevalAux_81 e2 (abs_nonneg _) (Nat.cast_nonneg _)
    have hsub : |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := by
      push_cast
      have a1 := le_abs_self (s.1 : ℝ)
      have a2 := neg_abs_le (s.1 : ℝ)
      have a3 := le_abs_self (((N v : ℤ) : ℝ) * s.2)
      have a4A := neg_abs_le (((N v : ℤ) : ℝ) * s.2)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    calc |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := hsub
      _ = Real.exp (Real.log ((H : ℝ) + 1) + ht s) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        ring
      _ ≤ Real.exp T := Real.exp_le_exp.2 (by linarith)
  have prodEqMul := filterPrimes_3 S s.2 T hs2Aux (by push_cast; exact hb2)
  have maxLeMaxRightMap := primesCard S (Finset.univ : Finset (Fin k)) (2 * T)
    (fun v P => ¬ ((P : ℕ) : ℤ) ∣ (s.1 - N v * s.2) ∧ IsUnit ((s.1 - N v * s.2 : ℤ) : ZMod ((P : ℕ) ^ n)))
    (fun v _ => filterPrimes_3 S (s.1 - N v * s.2) T (sub_ne_zero.2 (elimNode v)) (by push_cast at hbv ⊢; exact hbv v))
  obtain ⟨B1A, c1, h1⟩ := m1
  obtain ⟨B2A, c2, h2⟩ := prodEqMul
  obtain ⟨MatDet, c3A, h3⟩ := maxLeMaxRightMap
  refine ⟨B1A ∪ B2A ∪ MatDet, ?_, ?_⟩
  · have u1 := Finset.card_union_le (B1A ∪ B2A) MatDet
    have primrecGtUnpair := Finset.card_union_le B1A B2A
    have hc : ((B1A ∪ B2A ∪ MatDet).card : ℝ) ≤ B1A.card + B2A.card + MatDet.card := by
      have : (B1A ∪ B2A ∪ MatDet).card ≤ B1A.card + B2A.card + MatDet.card := by omega
      exact_mod_cast this
    simp only [Finset.card_univ, Fintype.card_fin] at c3A
    calc ((B1A ∪ B2A ∪ MatDet).card : ℝ) ≤ B1A.card + B2A.card + MatDet.card := hc
      _ ≤ 2 * (2 * ((k : ℝ) * ρ) * F.suppLeUniv S) / S.η + 2 * T + k * (2 * T) := by linarith
      _ = _ := by ring
  · intro P hP hB
    simp only [Finset.mem_union, not_or] at hB
    obtain ⟨⟨hB1, hB2⟩, frameAux_3⟩ := hB
    have q1A : evalA2 P ≤ S.η := h1 P hP hB1
    obtain ⟨q2A, -⟩ := h2 P hP hB2
    have q3A := h3 P hP frameAux_3
    have hP2 : ((s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 := fun e => q2A ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hP1 : ∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 := fun v e =>
      (q3A v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hp : 2 * (H : ℤ) < ((P : ℕ) : ℤ) := by
      have := (S.hP P hP).1
      omega
    have hinj : Function.Injective (fun v => (N v : ZMod (P : ℕ))) := by
      intro v w e
      have e' : ((N v : ℤ) : ZMod (P : ℕ)) = ((N w : ℤ) : ZMod (P : ℕ)) := e
      have hd : ((P : ℕ) : ℤ) ∣ N w - N v := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e'
      obtain ⟨a1, a2⟩ := abs_le.1 (F.le v)
      obtain ⟨b1A, b2A⟩ := abs_le.1 (F.le w)
      have hlt : |N w - N v| < ((P : ℕ) : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
      exact F.inj (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm
    have opTgt := PrimesMass.distRes F.E F.exIsFac P (b := 4 * ((k : ℝ) * ρ) * S.η)
      (fun E' red off => ((completionE P E' red).2 s off).trans (by
        rw [hCardLeR]
        exact mul_le_mul_of_nonneg_left q1A (by positivity))) hinj hP2 hP1
    exact ⟨q2A, hinj, hP1, Real.le_sqrt_of_sq_le opTgt⟩
end Arithmetic.E.PminBigOperatorsTheory.ExpBd.SubmodPminCond
end
end

section -- P.M13151
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.ExpBd.Datum
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory
/-- 改写后证明条件 SubmodCond_14。 -/ theorem castAux_19 : SubmodCond_14 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s hs
  obtain ⟨-, h2, hN⟩ := hs
  refine ⟨fun e => h2 (by simpa [atTopElim] using congrArg Prod.snd e), fun v => ?_⟩
  have hg : F.E.g v = matZ ℚ (PrimesMass.exMvIdeal (N v)) := by rw [F.E.cast v, F.exIsFac v]
  have hl := PrimesMass.mul160 F.E.toData hg s.1 s.2
  change F.E.toData.degNeEval v ((s.1 : ℚ), (s.2 : ℚ)) ≠ 0
  rw [hl]
  exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hN v))
/-- 由 castAux_19 推出 SubmodCondCond_10。 -/ theorem castAux_25 : SubmodCondCond_10 := fun _ _ _ => castAux_19
/-- 分情况证明 sm42 Z α γ 1 0 = Z。 -/ theorem smEqZ {σ : Type} [DecidableEq σ] (Z : σ → sm16) (α γ : σ) : sm42 Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h; simp [sm42]
  · simp [sm42, Function.update_of_ne h]
/-- 分情况证明条件 SubmodInjectiveCond。 -/ theorem keySubgroupEquiv (hV : SubmodCondZSubmod) : SubmodInjectiveCond := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, primesCond_5, botAux_3, hEx⟩ := hV
  intro A σ _ _ Z z α γ y ρ k H N π hC hαγ hinj hle hH hfin hint
  classical
  have key : ∀ v, ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (sm42 Z α γ 1 (N v)) (2 * π + 2 * H * Real.exp (z γ - z α)) := by
    intro v
    have h1 := botAux_3 Z z π hC α γ hαγ (N v)
    have aevalAux_81 : |((N v : ℤ) : ℝ)| ≤ (H : ℝ) := by
      have := hle v
      exact_mod_cast this
    have hexpAux := Real.exp_pos (z γ - z α)
    have h2 := primesCond_5 _ z _ (π + 2 * H * Real.exp (z γ - z α)) h1
      (by nlinarith [mul_le_mul_of_nonneg_right aevalAux_81 hexpAux.le])
    obtain ⟨g, hg⟩ := hEx Z _ z π _ hC h2
    refine ⟨g, ?_⟩
    convert hg using 1
    ring
  choose g0A hg0 using key
  let g : Fin k → sgEquiv := fun v => if N v = 0 then 1 else g0A v
  have hb : ∀ v, (N v).natAbs ≤ H := fun v => by
    have := hle v
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  let E : AGG.SuppDeg A k :=
    { g := fun v => matZ ℚ (PrimesMass.exMvIdeal (N v))
      det := fun v => by simp [matZ, Matrix.det_fin_two]
      pairwise_point_ne := fun v w hvw e => hvw (hinj (by
        simp [matZ] at e
        first | exact_mod_cast e.symm | exact_mod_cast e))
      z := fun v => g v • y
      R := fun _ => ρ
      int := fun v => TransIsLtOne.mapTopBot (A := A.toGsGeo) hint (g v)
      exIsFac := fun v => PrimesMass.exMvIdeal (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => hfin.valStrictBd (g v)
      H := H
      bound := fun v => by
        unfold maxAbs
        refine Finset.sup_le fun p _ => ?_
        have h1 := hb v
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [PrimesMass.exMvIdeal, Int.natAbs_neg] <;> omega }
  refine ⟨⟨g, fun v h => if_pos h, fun v => ?_, E, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, hinj, hle⟩⟩
  -- 按条件 h 是否成立分支。
  by_cases h : N v = 0
  · have e : g v = 1 := if_pos h
    have h0 : 0 ≤ 2 * π + 2 * H * Real.exp (z γ - z α) := le_trans (by simp only [eventProb]; exact MeasureTheory.measureReal_nonneg) (hg0 v)
    rw [e, h, smEqZ]
    change eventProb (fun ω => ∃ β, Z β ω ≠ Z β ω) ≤ _
    simpa [eventProb] using h0
  · have e : g v = g0A v := if_neg h
    rw [e]
    exact hg0 v
/-- 由 hV 推出 SubmodCondCond_5。 -/ theorem arithmeticFilter_4 : SubmodCondCond_5 := fun hV _ _ => keySubgroupEquiv hV
end Arithmetic.E.PminBigOperatorsTheory.ExpBd.Datum
end
end

section -- P.M07946
namespace Arithmetic.E.PminBigOperatorsTheory
open Arithmetic.E.InlH
/-- 化简后得到条件 SubmodCondCond_36。 -/ theorem offData_4 (hV : SubmodCondZSubmod) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmodCond)
    (argumentAux_108 : SubmodCondCond_46)
    (argumentAux_96 : SubmodCondCond_47)
    (argumentAux_79 : SubmodCondCond_5)
    (argumentAux_89 : SubmodCondCond_10)
    (argumentAux_70 : SubmodCondCond_19)
    (argumentAux_76 : SubmodCondCond_24)
    (argumentAux_63 : SubmodCondCond_13)
    (argumentAux_61 : SubmodCondCond_4)
    (argumentAux_75 : SubmodCondCond_18)
    (argumentAux_78 : SubmodCondCond_3)
    (argumentAux_82 : SubmodCondCond_6) : SubmodCondCond_36 := by
  have hIntermediate_16 : SubmodLocCond_8 := argumentAux_108 hV hW hR
  have hIntermediate_27 : SubmodDisjointCond_3 := argumentAux_96 hV hW hR
  have keySubgroupEquiv : SubmodInjectiveCond := argumentAux_79 hV hW hR
  have castAux_19 : SubmodCond_14 := argumentAux_89 hV hW hR
  have mulSubSumSubDistrib : ArithCond_65 := argumentAux_70 hV hW hR
  have offData : SubmodSupportMonomCond := argumentAux_76 hV hW hR castAux_19
  have hsDistNonneg : SubmodCond_18 := argumentAux_63 hV hW hR castAux_19
  have kposIsCoprimeZeroLeft : SubmodPrimesCond := argumentAux_61 hV hW hR castAux_19 offData hsDistNonneg
  have dsimpZMod : NumFieldFinrankCond_14 := argumentAux_75 hV hW hR
  have resAux_2 : SubmodPminCond := argumentAux_78 hV hW hR castAux_19 offData
  have hCastEq_2 : SubmodLocCond_3 := argumentAux_82 hV hW hR castAux_19 offData hsDistNonneg mulSubSumSubDistrib dsimpZMod resAux_2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption
/-- 由 argumentAux_65 推出 ArithCond_74。 -/
theorem arithmeticAux_333 (hV : SubmodCondZSubmod) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmodCond) (hF : SubmodCondCond_36) (argumentAux_65 : ArithCond_553) : ArithCond_74 :=
  argumentAux_65 hV hW hR hF
/-- 化简后得到条件 SubmodCondCond。 -/ theorem offData_2 (hV : SubmodCondZSubmod) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmodCond)
    (argumentAux_79 : SubmodCondCond_5)
    (argumentAux_89 : SubmodCondCond_10)
    (argumentAux_70 : SubmodCondCond_19)
    (argumentAux_76 : SubmodCondCond_24)
    (argumentAux_63 : SubmodCondCond_13)
    (argumentAux_61 : SubmodCondCond_4)
    (argumentAux_75 : SubmodCondCond_18)
    (argumentAux_78 : SubmodCondCond_3)
    (argumentAux_82 : SubmodCondCond_6) : SubmodCondCond := by
  have keySubgroupEquiv : SubmodInjectiveCond := argumentAux_79 hV hW hR
  have castAux_19 : SubmodCond_14 := argumentAux_89 hV hW hR
  have mulSubSumSubDistrib : ArithCond_65 := argumentAux_70 hV hW hR
  have offData : SubmodSupportMonomCond := argumentAux_76 hV hW hR castAux_19
  have hsDistNonneg : SubmodCond_18 := argumentAux_63 hV hW hR castAux_19
  have kposIsCoprimeZeroLeft : SubmodPrimesCond := argumentAux_61 hV hW hR castAux_19 offData hsDistNonneg
  have dsimpZMod : NumFieldFinrankCond_14 := argumentAux_75 hV hW hR
  have resAux_2 : SubmodPminCond := argumentAux_78 hV hW hR castAux_19 offData
  have hCastEq_2 : SubmodLocCond_3 := argumentAux_82 hV hW hR castAux_19 offData hsDistNonneg mulSubSumSubDistrib dsimpZMod resAux_2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption
/-- 由 argumentAux_65 推出 ArithCond_74。 -/
theorem arithmeticAux_149 (hV : SubmodCondZSubmod) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmodCond) (hF : SubmodCondCond)
    (argumentAux_65 : ArithCond_112) : ArithCond_74 := argumentAux_65 hV hW hR hF
end Arithmetic.E.PminBigOperatorsTheory
end

section -- P.M62913
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.ExpBd.MassSqrtSqTheory
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory
/-- 求出 radius (F.rHBd t).negShift ^ 2 的等价表达式。 -/ theorem powEqRange_2 {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') (t : ℤ × ℤ) (ht : F.E.saMvP (atTopElim t)) : radius (F.rHBd t).negShift ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.E.sumR), FMS.rank (F.E.sections (e + 1)) - (2 * F.E.sumR + 1) * ∑ v, (F.E.z v).mom1 - F.E.sumR * (F.E.sumR + 1) * A.M.mass -
        (∑ v, (F.E.z v).mom1) ^ 2 := by
  have a := BinFm.Data.rangeEqSum F.E.toData ht.1
  have b := BinFm.Data.sum3 F.E.toData ht.1
  rw [BinFm.Data.stepVarEq F.E.toData ht] at a b
  have hm : totalRank (A.M.Sub Unit) = 1 := A.mass
  rw [L2F.pow3 hm, Datum.rHBd]
  rw [b]
  linarith
/-- 改写后证明条件 SubmodCond_18。 -/ theorem hsDistNonneg (oneInfty2 : SubmodCond_14) : SubmodCond_18 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have n1 : 0 ≤ radius (F.rHBd s).negShift := dist_nonneg
  have n2A : 0 ≤ radius (F.rHBd s').negShift := dist_nonneg
  rw [← Real.sqrt_sq n1, ← Real.sqrt_sq n2A, powEqRange_2 F s (oneInfty2 F s hs), powEqRange_2 F s' (oneInfty2 F s' hs')]
/-- 由 oneInfty2 推出 SubmodCondCond_13。 -/ theorem arithmeticFilter_5 : SubmodCondCond_13 := fun _ _ _ oneInfty2 => hsDistNonneg oneInfty2
end Arithmetic.E.PminBigOperatorsTheory.ExpBd.MassSqrtSqTheory
end
end

section -- P.M60837
namespace Arithmetic.E.PminBigOperatorsTheory.ExpBd.SubmodSupportMonomCond
open Arithmetic.E.PminBigOperatorsTheory Arithmetic.E.PminBigOperatorsTheory.ExpBd.CoeSumSumFilterTheory
/-- 由 mulSubSumSubDistrib 推出 SubmodCondCond_19。 -/ theorem arithmeticFilter_8 : SubmodCondCond_19 := fun _ _ _ => mulSubSumSubDistrib
/-- 由 hoff 推出 SubmodCondCond_24。 -/ theorem offData_3 : SubmodCondCond_24 := fun _ _ _ hoff => offData hoff
end Arithmetic.E.PminBigOperatorsTheory.ExpBd.SubmodSupportMonomCond
end

section -- P.M81860
namespace Arithmetic.E.PminBigOperatorsTheory.ExpBd.NumFieldFinrankCond_14
open Arithmetic.E.PminBigOperatorsTheory
/-- 化简后得到条件 SubmodCondCond_18。 -/ theorem formMonic : SubmodCondCond_18 := fun _ _ _ => ExpBd.CoeIntIsUnitIffIsCoprimePrimeIffTheory.dsimpZMod
end Arithmetic.E.PminBigOperatorsTheory.ExpBd.NumFieldFinrankCond_14
end

section -- P.M85672
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH
open APF APF.Ultralimits RMA Arithmetic.E.InlH
/-- 要求 Indep (moveVar g E) E 等条件。 -/ def SubmodSubgroupEquivCond_4 : Prop :=
  ∀ {Γ : Type} (E : MSS → Γ) (I K K' : Finset MAI) (g : sgEquiv), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K : Finset MAI) : Set MAI) → ResGeo.EquivPermH g K K' → Indep E (ResGeo.smSz I) →
    Indep (moveVar g E) E ∧ Indep (ResGeo.pairV (moveVar g E) E) (ResGeo.smSz I)
/-- 要求 dist w (g • w) = dist w (g' • w)。 -/ def MetricSpaceMulActionCond : Prop :=
  ∀ {X : Type} [MetricSpace X] [MulAction sgEquiv X] [IsIsometricSMul sgEquiv X] {Γ : Type} (E : MSS → Γ) (w : X) (g g' : sgEquiv),
    (∀ h : sgEquiv, moveVar h E = E → h • w = w) → Indep (moveVar g E) E → Indep (moveVar g' E) E → dist w (g • w) = dist w (g' • w)
/-- 要求存在满足半径条件的 g。 -/ def SubgroupEquivDisjointCond : Prop :=
  ∀ {A : AGG} (y : A.M.F), A.IsFinGenerated y → ∀ N : Finset MAI, ∃ (g : sgEquiv) (N' : Finset MAI), Disjoint N N' ∧
    dist y (g • y) ^ 2 = 2 * radius y.negShift ^ 2 ∧ ∀ {Γ : Type} (E : MSS → Γ), DependsOn E (N : Set MAI) → DependsOn (moveVar g E) (N' : Set MAI)
/-- 要求存在 g 使 DisjointRenamingCond I g。 -/ def SubgroupEquivCardCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (I : Finset MAI) (y : A.M.F) (e m : ℝ),
    S.SmH y → SmBd2 S I y e m → 0 ≤ e → m + 2 * S.lamBinEntropy_2 < S.W.card →
    ∃ g : sgEquiv, DisjointRenamingCond I g ∧ radius (APF.RMA.box y (g • y)).negShift ≤ Real.sqrt 2 * radius y.negShift + (4 * e + S.algIndepEqZero) ∧
      SmBd2 S I (APF.RMA.box y (g • y)) (2 * e + S.algIndepEqZero) (m + S.lamBinEntropy_2)
/-- 限制 Φ y 的上界。 -/ def SubgroupEquivCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (I : Finset MAI) (Φ : A.M.F → ℝ) (a a' μ : ℝ),
    SubgroupEquivBoxPminData S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.lamBinEntropy_2 →
    ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D e m : ℝ), A.IsFinGenerated y → BinFm.IntStep y ρ → d.D y ≤ D → 2 ^ j * ρ ≤ S.ratFuncSubmodule →
      2 ^ j * (D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) ≤ S.TrdegOverCondition → SmBd2 S I y e m → 0 ≤ e → m + 2 * j * S.lamBinEntropy_2 < S.W.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + 2 * a') * radius y.negShift + 4 * j * (a + 2 * a') * (e + S.algIndepEqZero) + μ
/-- 要求满足 SmBd2 S I y e' m'。 -/ def ArithCond_81 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (I : Finset MAI) (y : A.M.F) (e m e' m' : ℝ), SmBd2 S I y e m → e ≤ e' → m ≤ m' → SmBd2 S I y e' m'
/-- 要求 ZMod q, ZMod2 q V E p 等条件。 -/ def NeZeroSubmodCond_3 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → sm16) (I I' : Finset MAI) (E₀ : σ → MSS → ZMod q)
    (p : ℝ), (∀ α, DependsOn (V α) (I' : Set MAI)) → Disjoint I I' → ZMod2 q V E₀ p →
    ∃ E : σ → MSS → ZMod q, ZMod2 q V E p ∧ Indep (fun ω α => E α ω) (ResGeo.smSz I)
/-- 要求满足 SmBd2 S I (g⁻¹ • y) e (m + m')。 -/ def SubmodSubgroupEquivCond_7 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset MAI) (F : σ → sm16)
    (g : sgEquiv) (y : A.M.F) (e p m m' : ℝ), NatDegreeBddDegreeCond_2 S F y e p m → LeadInlCarrier S I F g p m' → SmBd2 S I (g⁻¹ • y) e (m + m')
/-- 要求满足 NatDegreeBddDegreeCond_2 S F y e p (m + m')。 -/ def SubmodPrimesCond_5 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] {τ : Type} [Fintype τ] [DecidableEq τ]
    (F : σ → sm16) (Z : τ → sm16) (w : MvPolyIsAlgCond A n τ) (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))), ZModCondDistCond S Z w y e p m → SubApp2 S w →
    S.EvalGtNcard m' (fun P => Function.Surjective (Φ P) ∧ ∀ ω, Φ P (fun α => (F α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Z β ω : ZMod ((P : ℕ) ^ n))) →
    NatDegreeBddDegreeCond_2 S F y e p (m + m')
/-- 规定和所需满足的全称条件。 -/ def SubmodCond_42 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → sm16) (y y' : A.M.F)
    (e e' p m m' : ℝ), NatDegreeBddDegreeCond_2 S F y e p m → NatDegreeBddDegreeCond_2 S F y' e' p m' → S.SmH y → S.SmH y' →
    NatDegreeBddDegreeCond_2 S F (APF.RMA.box y y') (e + e' + S.algIndepEqZero) p (m + m' + S.lamBinEntropy_2)
/-- 规定积所需满足的全称条件。 -/ def SubmodCond_26 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → sm16) (y : A.M.F)
    (e p m : ℝ) (ξ : ℝ≥0), NatDegreeBddDegreeCond_2 S F y e p m → NatDegreeBddDegreeCond_2 S F (ξ • y) (ξ * e) p m
/-- 要求满足 NatDegreeBddDegreeCond_2 S F y' (e + e') p m。 -/ def SubmodDistCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → sm16) (y y' : A.M.F)
    (e e' p m : ℝ), NatDegreeBddDegreeCond_2 S F y e p m → dist y' y ≤ e' → NatDegreeBddDegreeCond_2 S F y' (e + e') p m
/-- 要求满足 NatDegreeBddDegreeCond_2 S F y e' p' m'。 -/ def SubmodCond_24 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → sm16) (y : A.M.F)
    (e p m e' p' m' : ℝ), NatDegreeBddDegreeCond_2 S F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → NatDegreeBddDegreeCond_2 S F y e' p' m'
/-- 规定NatDegreeBddDegreeCond_2所需满足的全称条件。 -/ def SubmodLipschitzWithCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → sm16) (y : A.M.F)
    (e p m : ℝ) (φ : ℝ → ℝ) (hφ : APF.L2F.PrimesPmin φ), LipschitzWith 1 φ →
    NatDegreeBddDegreeCond_2 S F y e p m → NatDegreeBddDegreeCond_2 S F (APF.L2F.comp φ hφ y) e p m
/-- 要求 SubmodSubgroupEquivCond_4 等条件。 -/ def SubmodCondCond_2 : Prop :=
  SubmodSubgroupEquivCond_4 ∧ MetricSpaceMulActionCond ∧ SubgroupEquivDisjointCond ∧ SubgroupEquivCardCond ∧ SubgroupEquivCond ∧ ArithCond_81 ∧
  NeZeroSubmodCond_3 ∧ SubmodSubgroupEquivCond_7 ∧ SubmodPrimesCond_5 ∧ SubmodCond_42 ∧ SubmodCond_26 ∧ SubmodDistCond ∧ SubmodCond_24 ∧ SubmodLipschitzWithCond
end Arithmetic.E.UnivFilterH
end
end

section -- P.M64945
namespace Arithmetic.E.UnivFilterH
open Arithmetic.E.InlH
/-- 要求满足 SubmodSubgroupEquivCond_4。 -/ def ArithCond_106 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodSubgroupEquivCond_4
/-- 要求满足 MetricSpaceMulActionCond。 -/ def ArithCond_113 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → MetricSpaceMulActionCond
/-- 要求满足 SubgroupEquivDisjointCond。 -/ def ArithCond_85 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubgroupEquivDisjointCond
/-- 要求满足 SubgroupEquivCardCond。 -/
def ArithCond_108 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodSubgroupEquivCond_4 → MetricSpaceMulActionCond → SubgroupEquivDisjointCond → SubgroupEquivCardCond
/-- 要求满足 ArithCond_81。 -/ def SubmodCondCond_15 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → ArithCond_81
/-- 要求满足 SubgroupEquivCond。 -/
def SubmodCondCond_16 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubgroupEquivCardCond → SubgroupEquivCond
/-- 要求满足 NeZeroSubmodCond_3。 -/ def SubmodCondCond_23 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → NeZeroSubmodCond_3
/-- 要求满足 SubmodSubgroupEquivCond_7。 -/ def SubmodCondCond_21 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodSubgroupEquivCond_7
/-- 要求满足 SubmodPrimesCond_5。 -/ def SubmodCondCond_7 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodPrimesCond_5
/-- 要求满足 SubmodCond_42。 -/ def SubmodCondCond_8 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCond_42
/-- 要求满足 SubmodCond_26。 -/ def SubmodCondCond_11 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodCond_26
/-- 要求满足 SubmodDistCond。 -/ def SubmodCondCond_12 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodDistCond
/-- 要求满足 SubmodCond_24。 -/ def SubmodCondCond_27 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodCond_24
/-- 要求满足 SubmodLipschitzWithCond。 -/ def ArithCond_92 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → SubmodLipschitzWithCond
end Arithmetic.E.UnivFilterH
end

section -- P.M34584
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.ExpBd.TranscendentalEval
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.UnivFilterH
/-- 求出 (APF.RMA.box u.negShift v.negShift) 的等价表达式。 -/
theorem negAddRevEq_3 {L : Type*} [CRL L] (u v : L2F L) : (APF.RMA.box u.negShift v.negShift) = (APF.RMA.box u v).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 证明 DependsOn E (J' : Set MAI)。 -/ theorem dependsOnAux_10 {Γ : Type} {E : MSS → Γ} {J J' : Finset MAI} (h : DependsOn E (J : Set MAI)) (hJA : J ⊆ J') :
    DependsOn E (J' : Set MAI) := fun _ _ hx => h fun i hi => hx i (Finset.mem_coe.2 (hJA (Finset.mem_coe.1 hi)))
/-- 选取 N 使 q i N。 -/ theorem val6 {ι : Type} (W : Finset ι) (q : ι → Finset MAI → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) : ∃ N : Finset MAI, ∀ i ∈ W, q i N := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨∅, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a s ha ih =>
    obtain ⟨N, hN⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨J, hJA⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨N ∪ J, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact mono _ _ _ Finset.subset_union_right hJA
    · exact mono _ _ _ Finset.subset_union_left (hN i hi)
/-- 用多项式估计证明 X ≤ Real.sqrt 2 * r + δ。 -/ theorem xLeSqrt_3 {X r D δ : ℝ} (hClBallMem : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) : X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsr : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by rw [mul_pow, hs]
  have hB : 0 ≤ Real.sqrt 2 * r + δ := by positivity
  have hsq : X ^ 2 ≤ (Real.sqrt 2 * r + δ) ^ 2 := by
    rcases le_total δ (Real.sqrt 2 * r) with hc | hc
    · have h2 : (Real.sqrt 2 * r - δ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) hD 2
      nlinarith [sq_nonneg δ, mul_nonneg (mul_nonneg hs0 hr) hδ]
    · have hAddNeZero : 2 * r ≤ Real.sqrt 2 * r + δ := by nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr]
      have h4 : (2 * r) ^ 2 ≤ (Real.sqrt 2 * r + δ)     ^ 2 := pow_le_pow_left₀ (by positivity) hAddNeZero 2
      nlinarith [sq_nonneg D]
  exact (pow_le_pow_iff_left₀ hClBallMem hB two_ne_zero).1 hsq
/-- 用线性估计证明半径的等式。 -/ theorem powEqDist {A : AGG} (g : sgEquiv) (y : A.M.F) :
    radius (APF.RMA.box y (g • y)).negShift ^ 2 = 4 * radius y.negShift ^ 2 - dist y (g • y) ^ 2 := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have hnm : radius (g • y).negShift = radius y.negShift := CastSeparable.isoEqEq3 g y
  have spanUniv_33 : (g • y).mom1 = y.mom1 := GsGeo.sgMatEq A.toGsGeo g y
  have e1 := RMA.powEqMat y.negShift (g • y).negShift
  have e2 := RMA.intIoi y.negShift (g • y).negShift
  have e3A : dist y (g • y) ^ 2 = dist y.negShift (g • y).negShift ^ 2 := by
    rw [L2F.distE12 hm y (g • y), spanUniv_33]; ring
  rw [← negAddRevEq_3]
  rw [hnm] at e1 e2
  linarith
/-- 用反证法证明条件 SubgroupEquivCardCond。 -/
theorem heightTransferHlocMon (hR : HeightTransferSubmodCond) (hX : SubmodSubgroupEquivCond_4) (hD : MetricSpaceMulActionCond) (hF : SubgroupEquivDisjointCond) : SubgroupEquivCardCond := by
  classical
  have hT : HtTransferA := hR.2.2.2.1
  have hlocMon : SubgroupEquivSupportMonom := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro A d n S I y e m finrankLog_3 withTopAux_4 he hAddLeFoldl
  obtain ⟨onePtD, cAux_3, hDy⟩ := id finrankLog_3
  have transferAux_4 : ∀ g : sgEquiv, S.SmH (g • y) := fun g => by
    obtain ⟨a, b, c⟩ := hlocMon d y S.ratFuncSubmodule g onePtD cAux_3
    exact (show A.IsFinGenerated (g • y) ∧ BinFm.IntStep (g • y) S.ratFuncSubmodule ∧ d.D (g • y) ≤ S.TrdegOverCondition from ⟨a, b, c.le.trans hDy⟩)
  have htrAux : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
  have algMap147 : ∀ (P : Nat.Primes) (k : sgEquiv), A.reduceFil P (k • y) = k • A.reduceFil P y := fun P k => A.res5 P k y
  obtain ⟨B1A, hB1, h1⟩ := withTopAux_4
  obtain ⟨N₀, hN₀⟩ := val6 S.W (fun P J => P ∉ B1A → ∃ (Γ : Type) (E : MSS → Γ) (w : (A.res P).M.F),
      DependsOn E (J : Set MAI) ∧ Indep E (ResGeo.smSz I) ∧ (∀ h : sgEquiv, moveVar h E = E → h • w = w) ∧ dist (A.reduceFil P y) w ≤ e)
    (fun P J J' hJA hq hP => by
      obtain ⟨Γ, E, w, hE, hrestA⟩ := hq hP
      exact ⟨Γ, E, w, dependsOnAux_10 hE hJA, hrestA⟩)
    (fun P hP => by
      by_cases logHt8 : P ∈ B1A
      · exact ⟨∅, fun h => absurd logHt8 h⟩
      · obtain ⟨Γ, E, w, overIndep_2, hfix, hdist⟩ := h1 P hP logHt8
        obtain ⟨J, hJA⟩ := overIndep_2.1
        exact ⟨J, fun _ => ⟨Γ, E, w, hJA, overIndep_2, hfix, hdist⟩⟩)
  have hN : ∀ P ∈ S.W, P ∉ B1A → ∃ (Γ : Type) (E : MSS → Γ) (w : (A.res P).M.F), DependsOn E ((I ∪ N₀ : Finset MAI) : Set MAI) ∧ Indep E (ResGeo.smSz I) ∧
      (∀ h : sgEquiv, moveVar h E = E → h • w = w) ∧ dist (A.reduceFil P y) w ≤ e := fun P hP logHt8 => by
    obtain ⟨Γ, E, w, hE, hrestA⟩ := hN₀ P hP logHt8
    exact ⟨Γ, E, w, dependsOnAux_10 hE Finset.subset_union_right, hrestA⟩
  obtain ⟨g, K', hK', hEx⟩ := ResGeo.exDisjoint ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
  have hd1Aux : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
    rcases Finset.mem_union.1 hx with h | h
    · exact (Finset.mem_sdiff.1 h).2 hxI
    · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
  have hd2Impl : Disjoint K' ((I ∪ N₀) \ I) := Finset.disjoint_left.2 fun x hx hx' => Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
  have hsub1Impl : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
    simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
  have oneInfty2 : DisjointRenamingCond I g := by
    unfold DisjointRenamingCond; exact ⟨(I ∪ N₀) \ I ∪ K', hd1Aux, (ResGeo.EquivPermH.renaming hEx).1⟩
  obtain ⟨g', N', hNN', hfarAux, homMove⟩ := hF y onePtD (I ∪ N₀)
  obtain ⟨MatDet, frameAux_3, h3⟩ := hT S y (g' • y) finrankLog_3 (transferAux_4 g')
  obtain ⟨P, hPW, logHt8⟩ : ∃ P ∈ S.W, P ∉ B1A ∪ MatDet := by
    by_contra hno
    push_neg at hno
    have hc1 := Finset.card_le_card (show S.W ⊆ B1A ∪ MatDet from fun P hP => hno P hP)
    have hc2Aux := Finset.card_union_le B1A MatDet
    have hc : (S.W.card : ℝ) ≤ B1A.card + MatDet.card := by exact_mod_cast hc1.trans hc2Aux
    have h0 : (0 : ℝ) ≤ MatDet.card := Nat.cast_nonneg _
    linarith
  rw [Finset.mem_union, not_or] at logHt8
  obtain ⟨Γ, E, w, primesAux_23, overIndep_2, hfix, hdist⟩ := hN P hPW logHt8.1
  obtain ⟨-, -, lamAux_82, -⟩ := h3 P hPW logHt8.2
  rw [algMap147 P g'] at lamAux_82
  have hGDivisibility := hX E I ((I ∪ N₀) \ I) K' g hd1Aux hd2Impl (dependsOnAux_10 primesAux_23 hsub1Impl) hEx overIndep_2
  have hIndepEqHNN : Indep (moveVar g' E) E := ResGeo.indepA (homMove E primesAux_23) primesAux_23 hNN'.symm
  have heq := hD E w g g' hfix hGDivisibility.1 hIndepEqHNN
  have hlip : dist (A.reduceFil P y) (A.reduceFil P (g • y)) ≤ dist y (g • y) := by
    simpa using (A.distBd3 P).dist_le_mul y (g • y)
  rw [algMap147 P g] at hlip
  have a1 := dist_triangle4 w (A.reduceFil P y) (g • A.reduceFil P y) (g • w)
  have a2 := dist_triangle4 (A.reduceFil P y) w (g' • w) (g' • A.reduceFil P y)
  have b1A := dist_smul g (A.reduceFil P y) w
  have b2A := dist_smul g' w (A.reduceFil P y)
  have b3A := dist_comm w (A.reduceFil P y)
  have hd' : Real.sqrt 2 * radius y.negShift ≤ dist y (g' • y) := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hB : 0 ≤ Real.sqrt 2 * radius y.negShift := mul_nonneg (Real.sqrt_nonneg _) (RMA.valNN _)
    refine (pow_le_pow_iff_left₀ hB dist_nonneg two_ne_zero).1 ?_
    rw [hfarAux, mul_pow, hs]
  have hchain : Real.sqrt 2 * radius y.negShift - (4 * e + S.algIndepEqZero) ≤ dist y (g • y) := by linarith
  have hnorm : radius (APF.RMA.box y (g • y)).negShift ≤ Real.sqrt 2 * radius y.negShift + (4 * e + S.algIndepEqZero) :=
    xLeSqrt_3 (RMA.valNN _) (RMA.valNN _) (by linarith) dist_nonneg (powEqDist g y) hchain
  obtain ⟨B2A, hB2, h2⟩ := hT S y (g • y) finrankLog_3 (transferAux_4 g)
  refine ⟨g, oneInfty2, hnorm, ?_⟩
  unfold SmBd2 PrimesPmin.EvalGtNcard
  refine ⟨B1A ∪ B2A, ?_, fun Q hQ hQLeB => ?_⟩
  · have hc := Finset.card_union_le B1A B2A
    have hc' : ((B1A ∪ B2A).card : ℝ) ≤ B1A.card + B2A.card := by exact_mod_cast hc
    linarith
  · rw [Finset.mem_union, not_or] at hQLeB
    obtain ⟨Γ, E, w, primesAux_23, overIndep_2, hfix, hdist⟩ := hN Q hQ hQLeB.1
    obtain ⟨-, h2b, -, -⟩ := h2 Q hQ hQLeB.2
    rw [algMap147 Q g] at h2b
    have hGDivisibility := hX E I ((I ∪ N₀) \ I) K' g hd1Aux hd2Impl (dependsOnAux_10 primesAux_23 hsub1Impl) hEx overIndep_2
    refine ⟨Γ × Γ, ResGeo.pairV (moveVar g E) E, (APF.RMA.box w (g • w)), hGDivisibility.2, fun h hh => ?_, ?_⟩
    · have hA : moveVar h (moveVar g E) = moveVar g E := congrArg (fun F : MSS → Γ × Γ => fun ω => (F ω).1) hh
      have hB : moveVar h E = E := congrArg (fun F : MSS → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have hEvalEqZero : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          show moveVar g⁻¹ (moveVar h (moveVar g E)) = E
          rw [hA]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (APF.RMA.box w (g • w)) = (APF.RMA.box (h • w) (h • (g • w))) := GsGeo.sgAbsEq2 (A.res Q) h w (g • w)
        _ = (APF.RMA.box w (g • w)) := by rw [hw, hEvalEqZero]
    · have prodMulDistribHprod := RMA.distBd (A.reduceFil Q y) (g • A.reduceFil Q y) w (g • w)
      have b1A := dist_smul g (A.reduceFil Q y) w
      have triA := dist_triangle (A.reduceFil Q (APF.RMA.box y (g • y))) (APF.RMA.box (A.reduceFil Q y) (g • A.reduceFil Q y)) (APF.RMA.box w (g • w))
      linarith
/-- 由 hR 推出 ArithCond_108。 -/ theorem arithmeticFilter_3 : ArithCond_108 := fun _ _ hR hX hD hF => heightTransferHlocMon hR hX hD hF
end Arithmetic.E.UnivFilterH.ExpBd.TranscendentalEval
end
end

section -- P.M99027
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.ExpBd.Indep
open APF APF.ResGeo Arithmetic.E.UnivFilterH
/-- 根据条件分段定义 elimBound_3。 -/ def elimBound_3 (I : Finset MAI) (t : (n : I) → Fin (CoordAlph.size (n : MAI))) (ω : MSS) : MSS :=
  fun n => if h : n ∈ I then t ⟨n, h⟩ else ω n
/-- 分情况证明 elimBound_3 I (smSz I ω) ω = ω。 -/ theorem elimBoundEq_20 (I : Finset MAI) (ω : MSS) : elimBound_3 I (smSz I ω) ω = ω :=
  funext fun n => by
    unfold elimBound_3
    split_ifs with h
    · rfl
    · rfl
/-- 证明 elimBound_3 I t ω = ω。 -/ theorem elimBoundEq_19 {I : Finset MAI} {t : (n : I) → Fin (CoordAlph.size (n : MAI))} {ω : MSS} (h : smSz I ω = t) :
    elimBound_3 I t ω = ω := h ▸ elimBoundEq_20 I ω
/-- 分情况证明DependsOn的等式。 -/ theorem dependsOnGtElimBound {Γ : Type} {E : MSS → Γ} {I K : Finset MAI}
    (hE : DependsOn E ((I ∪ K : Finset MAI) : Set MAI)) (t : (n : I) → Fin (CoordAlph.size (n : MAI))) :
    DependsOn (fun ω => E (elimBound_3 I t ω)) (K : Set MAI) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold elimBound_3
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)
/-- 证明 eventProb (fun ω => smSz I ω = t) 为正。 -/ theorem submodSizePos (I : Finset MAI) (t : (n : I) → Fin (CoordAlph.size (n : MAI))) :
    0 < eventProb (fun ω => smSz I ω = t) := ExpDep.valPos22 ((ExpDep.locSmSz I).comp (· = t)) (ω := extendZero I t) (ExpDep.smSzEqX I t)
/-- 逐步推得条件 SubmodSubgroupEquivCond_4。 -/ theorem disjointMonoRight : SubmodSubgroupEquivCond_4 := by
  intro Γ E I K K' g hDisjointEqDisjointUnionRight hKInclusion hDepPos_3 hex hind
  classical
  have hIK : Disjoint I K := hDisjointEqDisjointUnionRight.mono_right Finset.subset_union_left
  have hGDivisibility : moveVar g (smSz I) = smSz I :=
    ResGeo.Renaming.zId2 (ResGeo.EquivPermH.renaming hex).1 hDisjointEqDisjointUnionRight.symm (ExpDep.dependsSz I)
  have hB : ∀ (b : Γ) (t : (n : I) → Fin (CoordAlph.size (n : MAI))), DependsOn (fun ω => E (elimBound_3 I t ω) = b) (K : Set MAI) := fun b t =>
    ExpDep.dependsOn3 (dependsOnGtElimBound hDepPos_3 t) (ExpDep.dependsGt _ (· = b))
  have integralClosureAdjoin : ∀ (a : Γ) (t : (n : I) → Fin (CoordAlph.size (n : MAI))),
      DependsOn (moveVar g fun ω => E (elimBound_3 I t ω) = a) (K' : Set MAI) := fun a t => by
    have := ResGeo.EquivPermH.dependsOn4 hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (elimBound_3 I t ω) = a) (by rw [Finset.empty_union]; exact hB a t)
    rw [Finset.empty_union] at this
    exact this
  have algebraicClosureAux_18 : ∀ t : (n : I) → Fin (CoordAlph.size (n : MAI)), DependsOn (fun ω => smSz I ω = t) (I : Set MAI) := fun t =>
    ExpDep.dependsOn3 (ExpDep.dependsSz I) (ExpDep.dependsGt _ (· = t))
  have pB : ∀ (b : Γ) (t : (n : I) → Fin (CoordAlph.size (n : MAI))),
      eventProb (fun ω => E (elimBound_3 I t ω) = b) = eventProb (fun ω => E ω = b) := fun b t => by
    have h1 : eventProb (fun ω => E ω = b ∧ smSz I ω = t) = eventProb (fun ω => E ω = b) * eventProb (fun ω => smSz I ω = t) := hind.2.2 b t
    have h2 : eventProb (fun ω => E ω = b ∧ smSz I ω = t) = eventProb (fun ω => smSz I ω = t) * eventProb (fun ω => E (elimBound_3 I t ω) = b) := by
      rw [← ExpDep.mul115 (algebraicClosureAux_18 t) (hB b t) hIK]
      exact ExpDep.propextSmEq fun ω => ⟨fun ⟨e, x⟩ => ⟨x, by rw [elimBoundEq_19 x]; exact e⟩, fun ⟨x, e⟩ => ⟨by rw [elimBoundEq_19 x] at e; exact e, x⟩⟩
    exact mul_left_cancel₀ (submodSizePos I t).ne' (h2.symm.trans (h1.trans (mul_comm _ _)))
  have triple : ∀ (a b : Γ) (t : (n : I) → Fin (CoordAlph.size (n : MAI))), eventProb (fun ω => smSz I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) =
        eventProb (fun ω => smSz I ω = t) * (eventProb (fun ω => E ω = a) * eventProb (fun ω => E ω = b)) := fun a b t => by
    have hDependsOnEqLoc : DependsOn (fun ω => E (elimBound_3 I t ω) = b ∧ moveVar g (fun ω => E (elimBound_3 I t ω) = a) ω)
        ((K ∪ K' : Finset MAI) : Set MAI) := fun ω ω' e =>
      congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
        (integralClosureAdjoin a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have e1 : eventProb (fun ω => smSz I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) =
        eventProb (fun ω => smSz I ω = t ∧ (E (elimBound_3 I t ω) = b ∧ moveVar g (fun ω => E (elimBound_3 I t ω) = a) ω)) := by
      refine ExpDep.propextSmEq fun ω => and_congr_right fun x => ?_
      have x' : smSz I (g.1.symm ω) = t := (congrFun hGDivisibility ω).trans x
      have s1 : (moveVar g E ω = a) ↔ moveVar g (fun ω => E (elimBound_3 I t ω) = a) ω := by
        show E (g.1.symm ω) = a ↔ E (elimBound_3 I t (g.1.symm ω)) = a
        rw [elimBoundEq_19 x']
      rw [s1, elimBoundEq_19 x, and_comm]
    rw [e1, ExpDep.mul115 (algebraicClosureAux_18 t) hDependsOnEqLoc hDisjointEqDisjointUnionRight,
      ExpDep.mul115 (hB b t) (integralClosureAdjoin a t) hKInclusion.symm, locE2 g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (eventProb fun ω => E ω = b)]
  have hLoc : ∀ a b : Γ, Loc (fun ω => moveVar g E ω = a ∧ E ω = b) := fun a b =>
    ((hind.1.locA g).evalEqZero hind.1).comp fun x => x.1 = a ∧ x.2 = b
  have valLtOne7 : ∀ a b : Γ, eventProb (fun ω => moveVar g E ω = a ∧ E ω = b) = eventProb (fun ω => E ω = a) * eventProb (fun ω => E ω = b) := fun a b => by
    rw [← ExpDep.sum27 (ExpDep.locSmSz I) (hLoc a b) (s := Finset.univ) fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul, ExpDep.iccEqW (ExpDep.locSmSz I) fun _ => Finset.mem_univ _, one_mul]
  have sr22 : ∀ a : Γ, eventProb (fun ω => moveVar g E ω = a) = eventProb (fun ω => E ω = a) := fun a =>
    locE2 g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.locA g, hind.1, fun a b => by rw [valLtOne7, sr22]⟩, (hind.1.locA g).evalEqZero hind.1, ExpDep.locSmSz I, fun c t => ?_⟩
  obtain ⟨a, b⟩ := c
  have e2 : eventProb (fun ω => ResGeo.pairV (moveVar g E) E ω = (a, b) ∧ smSz I ω = t) = eventProb (fun ω => smSz I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) :=
    ExpDep.propextSmEq fun ω => by rw [Prod.ext_iff, and_comm]
  have e3A : eventProb (fun ω => ResGeo.pairV (moveVar g E) E ω = (a, b)) = eventProb (fun ω => moveVar g E ω = a ∧ E ω = b) :=
    ExpDep.propextSmEq fun ω => Prod.ext_iff
  rw [e2, e3A, triple, valLtOne7, mul_comm]
/-- 逐点验证条件 MetricSpaceMulActionCond。 -/ theorem locAux_39 : MetricSpaceMulActionCond := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have l : SameLaw (moveVar g E) (moveVar g' E) := fun c =>
    (ExpDep.locA6 h1.2.1 g c).trans (ExpDep.locA6 h1.2.1 g' c).symm
  obtain ⟨γ, hSubMemIdeal_2, vecVec⟩ := ExpDep.residualEqLog (h1.1.evalEqZero h1.2.1) (h2.1.evalEqZero h2.2.1)
    (ExpDep.extIffHE h1 h2 l fun _ => rfl)
  have hw : γ • w = w := hfix γ vecVec
  have hk : moveVar (g'⁻¹ * γ * g) E = E := by
    funext ω
    have := congrFun hSubMemIdeal_2 (g'.1 ω)
    show E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine this.trans ?_
    show E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have hk' : (g'⁻¹ * γ * g) • w = w := hfix _ hk
  have hCardLeG_3 : γ • (g • w) = g' • w := by
    have := congrArg (g' • ·) hk'
    simpa [mul_smul] using this
  calc dist w (g • w) = dist (γ • w) (γ • (g • w)) := (dist_smul γ w (g • w)).symm
    _ = dist w (g' • w) := by rw [hw, hCardLeG_3]
/-- 由 disjointMonoRight 推出 ArithCond_106。 -/ theorem arithmeticCond_31 : ArithCond_106 := fun _ _ => disjointMonoRight
/-- 由 locAux_39 推出 ArithCond_113。 -/ theorem locAux_31 : ArithCond_113 := fun _ _ => locAux_39
end Arithmetic.E.UnivFilterH.ExpBd.Indep
end
end

section -- P.M11860
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.ExpBd.MatAlg
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.UnivFilterH
/-- 求出 L2F.mapRank f hvAux ht (L2F.comp φ h x) 的等价表达式。 -/ theorem pushNegEq {L L' : Type*} [CRL L] [CRL L'] (f : L →o L') (hvAux) (ht : f ⊤ = ⊤)
    {φ : ℝ → ℝ} (h : L2F.PrimesPmin φ) (hc : Continuous φ) (x : L2F L) : L2F.mapRank f hvAux ht (L2F.comp φ h x) = L2F.comp φ h (L2F.mapRank f hvAux ht x) := by
  refine L2F.ext (funext fun a => ?_)
  rw [L2F.stepE2]
  by_cases h1 : ∀ b, a ≤ φ b
  · rw [L2F.IntAemeasurable.stepEqTop4 h _ h1, L2F.IntAemeasurable.stepEqTop4 h _ h1, ht]
  by_cases h2 : ∀ b, φ b < a
  · rw [L2F.IntAemeasurable.stepEqBot4 h _ h2, L2F.IntAemeasurable.stepEqBot4 h _ h2, L2F.bot2 f hvAux]
  push_neg at h1 h2
  obtain ⟨b0A, hb0Aux⟩ := h1
  obtain ⟨b1A, hb1⟩ := h2
  have hbdd : BddBelow {b | a ≤ φ b} := ⟨b0A, fun b hb => by
    by_contra hlt
    push_neg at hlt
    exact absurd ((show a ≤ φ b from hb).trans (h.mono hlt.le)) (not_le.2 hb0Aux)⟩
  have hNeA : ({b | a ≤ φ b} : Set ℝ).Nonempty := ⟨b1A, hb1⟩
  have hclAux : IsClosed {b | a ≤ φ b} := isClosed_le continuous_const hc
  have hmem : a ≤ φ (sInf {b | a ≤ φ b}) := hclAux.csInf_mem hNeA hbdd
  have hiff : ∀ b, a ≤ φ b ↔ sInf {b | a ≤ φ b} ≤ b := fun b =>
    ⟨fun hb => csInf_le hbdd hb, fun hb => hmem.trans (h.mono hb)⟩
  rw [L2F.IntAemeasurable.step21 h _ hiff, L2F.IntAemeasurable.step21 h _ hiff]
  all_goals exact rfl
/-- 逐点验证条件 SubmodCondCond_7。 -/ theorem hBCard : SubmodCondCond_7 := by
  intro hV _ _ A d n S σ _ _ τ _ _ F Z w y e p m m' Φ hT hw hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP logHt8 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at logHt8
    obtain ⟨hs, hc⟩ := hM P hP logHt8.2
    have hEImpl := hH _ F E p Z (Φ P) hE hs hc
    refine ⟨w P fun β ω => Φ P (fun α => E α ω) β, fun g hg => ?_, hT P hP logHt8.1 _ hEImpl⟩
    rw [hw P hP _ g hEImpl.1]
    congr 1
    funext β ω
    show Φ P (fun α => E α (g.1.symm ω)) β = Φ P (fun α => E α ω) β
    exact congrArg (fun v => Φ P v β) (funext fun α => congrFun (hg α) ω)
/-- 逐步推得条件 SubmodCondCond_8。 -/ theorem hyHB : SubmodCondCond_8 := by
  intro _ _ hR A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨-, -, -, hT, -⟩ := hR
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
    obtain ⟨u, hu, d1⟩ := hw P hP hP1 E hE
    obtain ⟨u', hu', d2⟩ := hw' P hP hP2 E hE
    refine ⟨(APF.RMA.box u u'), fun g hg => ?_, ?_⟩
    · show (A.res P).actFil g (APF.RMA.box u u') = (APF.RMA.box u u')
      rw [GsGeo.sgAbsEq2]
      exact congrArg₂ (APF.RMA.box · ·) (hu g hg) (hu' g hg)
    · have t := (hc P hP hdimLe).2.1
      have powInj := APF.RMA.distBd (A.reduceFil P y) (A.reduceFil P y') u u'
      have triA := dist_triangle (A.reduceFil P (APF.RMA.box y y')) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')) (APF.RMA.box u u')
      linarith
/-- 改写后证明条件 SubmodCondCond_11。 -/ theorem resAux_12 : SubmodCondCond_11 := by
  intro _ _ A d n S σ _ _ F y e p m ξ h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP logHt8 E hE
  refine ⟨ξ • u, fun g hg => ?_, ?_⟩
  · show (A.res P).actFil g (ξ • u) = ξ • u
    rw [GsGeo.sgAbsEq]
    exact congrArg (ξ • ·) (hu g hg)
  · rw [AGG.resE, APF.RMA.distE]
    exact mul_le_mul_of_nonneg_left d1 ξ.coe_nonneg
/-- 用线性估计证明条件 SubmodCondCond_12。 -/ theorem evalBoundDist : SubmodCondCond_12 := by
  intro _ _ A d n S σ _ _ F y y' e e' p m h hd
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP logHt8 E hE
  refine ⟨u, hu, ?_⟩
  have evalBd : dist (A.reduceFil P y') (A.reduceFil P y) ≤ dist y' y := by
    simpa using (APF.AGG.distBd3 (A := A) P).dist_le_mul y' y
  have triA := dist_triangle (A.reduceFil P y') (A.reduceFil P y) u
  linarith
/-- 逐步推得条件 ArithCond_92。 -/ theorem resAct : ArithCond_92 := by
  intro _ _ A d n S σ _ _ F y e p m φ hφ hL h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP logHt8 E hE
  refine ⟨L2F.comp φ hφ u, fun g hg => ?_, ?_⟩
  · have e0 := pushNegEq (⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩ : (A.res P).M.Sub Unit →o (A.res P).M.Sub Unit) ((A.res P).rank_act g Unit)
        (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous u
    exact e0.trans (congrArg (L2F.comp φ hφ) (hu g hg))
  · have e1 : A.reduceFil P (L2F.comp φ hφ y) = L2F.comp φ hφ (A.reduceFil P y) :=
      pushNegEq (A.red P (ι := Unit)) (A.rank_red P) (A.redEqTop2 P) hφ hL.continuous y
    rw [e1]
    refine ((L2F.lipschitzWith4 hφ hL).dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact d1
end Arithmetic.E.UnivFilterH.ExpBd.MatAlg
end
end

section -- P.M24169
open scoped NNReal BigOperators
namespace Arithmetic.E.UnivFilterH.ExpBd.Top
open Arithmetic.E Arithmetic.E.InlH Arithmetic.E.UnivFilterH APF APF.Ultralimits RMA
/-- 逐步推得条件 SubmodCondCond_15。 -/ theorem arithmeticFilter : SubmodCondCond_15 := by
  intro _ _ A d n S I y e m e' m' h he hm
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans hm, fun P hP logHt8 => ?_⟩
  obtain ⟨Γ, E, w, hi, hf, hd⟩ := hq P hP logHt8
  exact ⟨Γ, E, w, hi, hf, hd.trans he⟩
/-- 用归纳法证明条件 SubmodCondCond_16。 -/ theorem haMatrix : SubmodCondCond_16 := by
  intro _ _ _ num5 A d n S I Φ a a' μ hΦ ha ha' hμ hByEq_2 j
  have c0 : 0 ≤ S.c₀ := S.hA.nonneg
  have matrixAux_11 : 0 ≤ S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 := mul_nonneg c0 (sq_nonneg _)
  have htrAux : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt 2 := by nlinarith
  have hLe_89 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  -- 对 j 作归纳，分别处理初始情形与归纳步骤。
  induction j with
  | zero =>
    intro y ρ D e m xEqZero ly hD hρ hMaxBound_2 _ _ _
    have hD0 := d.valNonneg4 xEqZero
    simp only [pow_zero, one_mul] at hρ hMaxBound_2
    have low : S.SmH y := ⟨xEqZero, ly.mono hρ, by linarith⟩
    have h1 := hΦ.le y low
    have hY := valNN y.negShift
    have h2 : 0 ≤ a' * radius y.negShift := mul_nonneg ha' hY
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    nlinarith
  | succ j ih =>
    intro y ρ D e m xEqZero ly hD hρ hMaxBound_2 hsym he hm
    have hD0 := d.valNonneg4 xEqZero
    have hRStrictBound : ρ ≤ S.ratFuncSubmodule := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have algMap151 : 2 ^ j * (2 * ρ) ≤ S.ratFuncSubmodule := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    rw [pow_succ] at hMaxBound_2
    push_cast at hm ⊢
    have hjl : 0 ≤ (j : ℝ) * S.lamBinEntropy_2 := mul_nonneg (Nat.cast_nonneg j) hByEq_2
    have hDD : D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ S.TrdegOverCondition := by nlinarith
    have low : S.SmH y := ⟨xEqZero, ly.mono hRStrictBound, by linarith⟩
    have logBd : m + 2 * S.lamBinEntropy_2 < S.W.card := by linarith
    obtain ⟨g, hoff, hnorm, hIsSymmEqMatrix⟩ := num5 S I y e m low hsym he logBd
    have fg : A.IsFinGenerated (g • y) := xEqZero.valStrictBd g
    have logAbs : BinFm.IntStep (g • y) S.ratFuncSubmodule := TransIsLtOne.mapTopBot (ly.mono hRStrictBound) g
    have hSupportMonomEq_2 : BinFm.IntStep (g • y) ρ := TransIsLtOne.mapTopBot ly g
    have Dg : d.D (g • y) = d.D y := d.actAbsEq g xEqZero
    have hMonoEq_8 : S.SmH (g • y) := ⟨fg, logAbs, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low hMonoEq_8
    have hi := hΦ.inv g y hoff low
    have sr8 : A.IsFinGenerated (APF.RMA.box y (g • y)) := xEqZero.box fg
    have mvP15 : BinFm.IntStep (APF.RMA.box y (g • y)) (2 * ρ) := by rw [two_mul]; exact ly.box hSupportMonomEq_2
    have prodMulDistribHprod := TransIsLtOne.logBd70 d c0 S.hA.box S.one_le xEqZero fg (ly.mono hRStrictBound) logAbs
    have SizedSubringUnivDescPochhammerClass : d.D (APF.RMA.box y (g • y)) ≤ 2 * D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 := by linarith
    have hPowEq_395 : 2 ^ j * ((2 * D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) ≤ S.TrdegOverCondition := by linarith
    have heAux : 0 ≤ 2 * e + S.algIndepEqZero := by linarith
    have scAux_2 : m + S.lamBinEntropy_2 + 2 * (j : ℝ) * S.lamBinEntropy_2 < S.W.card := by linarith
    have IH := ih (APF.RMA.box y (g • y)) (2 * ρ) (2 * D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) (2 * e + S.algIndepEqZero) (m + S.lamBinEntropy_2)
      sr8 mvP15 SizedSubringUnivDescPochhammerClass algMap151 hPowEq_395 hIsSymmEqMatrix heAux scAux_2
    have hq1Aux : 1 ≤ Real.sqrt 2 ^ j := one_le_pow₀ hs1
    have hq0Aux : Real.sqrt 2 ^ j ≠ 0 := by positivity
    have hsne : Real.sqrt 2 ≠ 0 := by positivity
    have hT : a / Real.sqrt 2 ^ (j + 1) * Real.sqrt 2 = a / Real.sqrt 2 ^ j := by
      rw [pow_succ]; field_simp
    have htle : a / Real.sqrt 2 ^ j ≤ a := div_le_self ha hq1Aux
    have ht0Aux : 0 ≤ a / Real.sqrt 2 ^ j := div_nonneg ha (by positivity)
    set t := a / Real.sqrt 2 ^ j with ht
    set T := a / Real.sqrt 2 ^ (j + 1) with hTdef
    set s := Real.sqrt 2 with hs
    set Y := radius y.negShift with hAlgebraMapEqAeval
    set Z := radius (APF.RMA.box y (g • y)).negShift with space38
    have hY : 0 ≤ Y := valNN _
    have hPowEqLeTrans_3 : 2 * T = t * s := by linear_combination s * hT - T * hsq
    have hA : 0 ≤ t + 2 * a' := by linarith
    have hc : 0 ≤ 4 * e + S.algIndepEqZero := by linarith
    have k2A : (t + 2 * a') * Z ≤ (t + 2 * a') * (s * Y + (4 * e + S.algIndepEqZero)) := mul_le_mul_of_nonneg_left hnorm hA
    have k3 : 2 * (T * Y) = t * (s * Y) := by linear_combination Y * hPowEqLeTrans_3
    have k4 : a' * (s * Y) ≤ a' * (3 / 2 * Y) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLe_89 hY) ha'
    have k5 : t * (4 * e + S.algIndepEqZero) ≤ a * (4 * e + S.algIndepEqZero) := mul_le_mul_of_nonneg_right htle hc
    have k6 : 0 ≤ (a + 2 * a') * (4 * e + 7 * S.algIndepEqZero) := mul_nonneg (by linarith) (by linarith)
    have frameA6 : 0 ≤ a' * Y := mul_nonneg ha' hY
    have frame7 : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.algIndepEqZero) := mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (by linarith)) (by linarith)
    nlinarith
end Arithmetic.E.UnivFilterH.ExpBd.Top
end

section -- P.M31793
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.ExpBd.AtTopHQ
open APF APF.Ultralimits RMA CAT0 Arithmetic.E.InlH Arithmetic.E.UnivFilterH
section Copy
variable {K : Type} [Field K]
/-- 记录与SMS.GeneratedBy有关的约束。 -/ def SMSH (A : GsGeo K) (I : Finset MAI) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) ι S
/-- 证明 SMSH A J S。 -/ theorem SMSH.mono {A : GsGeo K} {I J : Finset MAI} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : SMSH A I S) (le : I ⊆ J) : SMSH A J S := SMS.GeneratedBy.mono (𝒰 := stepSubspsOn PathP.FSF A.F I) (𝒱 := stepSubspsOn PathP.FSF A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.elimFin le, e⟩) h
/-- 选取 I 使 SMSH A I S。 -/ theorem atTopSubmodSystem {A : GsGeo K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.StepGen S) :
    ∃ I, SMSH A I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, SMSH A I S) → (∃ I, SMSH A I T) → ∃ I, SMSH A I S ∧ SMSH A I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, a.mono Finset.subset_union_left, b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a
/-- 构造满足半径条件的 g。 -/ theorem disjointEqValBound (A : GsGeo K) (prod : IndepMultiply PathP.FSF A.F) {y : A.M.F}
    (fin : (Set.range y.step).Finite) (unifEqRoot : ∀ a, A.StepGen (y.step a)) (mean : y.mom1 = 0) (N : Finset MAI) :
    ∃ (g : APF.renamingGroup MAI) (I I' : Finset MAI), N ⊆ I ∧ Disjoint I I' ∧ (coordPart I).move g.1 = coordPart I' ∧
      dist y (A.actFil g y) ^ 2 = 2 * RMA.radius y ^ 2 := by
  choose! J hJA using fun (S : A.M.Sub Unit) (hS : A.StepGen S) => atTopSubmodSystem hS
  obtain ⟨I', g, hd, -, hSetoid_3, hSdiffSubset⟩ := KerEqFin.disjointEqMove (fin.toFinset.biUnion J ∪ N)
  have on : ∀ a, SMSH A (fin.toFinset.biUnion J ∪ N) (y.step a) := fun a =>
    (hJA _ (unifEqRoot a)).mono ((Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩)).trans
      Finset.subset_union_left)
  have hcovA : ∀ a, SMSH A I' ((A.actFil g y).step a) := fun a =>
    (A.act.hom g).matNeAbs (𝒰 := stepSubspsOn PathP.FSF A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move hSetoid_3 hSdiffSubset, e ▸ A.act_step_eq_step_move g x b hx⟩) (on a)
  have zero : ∀ I a, SMSH A I ((0 : A.M.F).step a) := fun I a => by
    rw [L2F.stepEqBot]
    split_ifs
    exacts [SMS.GeneratedBy.top _, SMS.GeneratedBy.bot _]
  have signE := FMS.Indep.dist29 (prod.pEqZero hd) (SMS.smsGt _) (SMS.smsGt _) A.mass on (zero _)
    (zero _) hcovA (mean.trans L2F.valEqZero6.symm)
  rw [boxEqTop, xIdL, dist_comm 0, ← RMA.radius, ← RMA.radius, ← matEqPow (A.actFil g y), A.mat34, matEqPow] at signE
  exact ⟨g, _, I', Finset.subset_union_right, hd, hSetoid_3, signE.trans (two_mul _).symm⟩
end Copy
/-- 改写后证明 DependsOn (moveVar g E) (I' : Set MAI)。 -/ theorem dependsOn5 {Γ : Type} {g : sgEquiv} {I I' N : Finset MAI} (hN : N ⊆ I)
    (mv : (coordPart I).move g.1 = coordPart I') (E : MSS → Γ) (hE : DependsOn E (N : Set MAI)) : DependsOn (moveVar g E) (I' : Set MAI) := by
  intro ω ω' e
  have h1 : (coordPart I') ω ω' := ElimH.valBdIff.2 fun n hn => e n hn
  rw [← mv] at h1
  have h2 := ElimH.valBdIff.1 (ElimH.elimInrIff.1 h1)
  exact hE fun n hn => h2 n (hN hn)
/-- 改写后证明条件 SubgroupEquivDisjointCond。 -/ theorem subMass_3 : SubgroupEquivDisjointCond := by
  intro A y hy N
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have powLeAck : (Set.range y.negShift.step).Finite := hy.1.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - -y.mom1, rfl⟩)
  have words' : ∀ a, A.toGsGeo.StepGen (y.negShift.step a) := fun a => hy.2 (a - -y.mom1)
  obtain ⟨g, I, I', hN, hd, mv, signE⟩ :=
    disjointEqValBound A.toGsGeo A.prod powLeAck words' (L2F.valEqZero13 hm y) N
  refine ⟨g, I', hd.mono_left hN, ?_, fun E hE => dependsOn5 hN mv E hE⟩
  have psiLeEq : (A.actFil g y).negShift = A.actFil g y.negShift := by
    show (A.actFil g y).shift (-(A.actFil g y).mom1) = A.actFil g (y.shift (-y.mom1))
    rw [A.toGsGeo.sgMatEq, A.toGsGeo.natAbs3]
  show dist y (A.actFil g y) ^ 2 = 2 * radius y.negShift ^ 2
  rw [L2F.distE12 hm, psiLeEq, A.toGsGeo.sgMatEq, sub_self, zero_pow two_ne_zero, add_zero]
  exact signE
/-- 由 subMass_3 推出 ArithCond_85。 -/ theorem subMass : ArithCond_85 := fun _ _ => subMass_3
end Arithmetic.E.UnivFilterH.ExpBd.AtTopHQ
end
end

section -- P.M45569
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.WinWt.FilterPrimesPrimes
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.UnivFilterH
/-- 逐点验证条件 NeZeroSubmodCond_3。 -/ theorem existsDisjointRenaming_2 (hV : SubmodCondZSubmod) : NeZeroSubmodCond_3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVarArithVar, -⟩ := hV
  intro σ _ _ q _ V I I' E₀ p ratFunc_84 disjointAux_23 dist12
  obtain ⟨⟨J, hJA⟩, -⟩ := dist12.1
  obtain ⟨g, K, hK, hex⟩ := ResGeo.exDisjoint (J \ I') (I ∪ I')
  have hEval4 := (ResGeo.EquivPermH.renaming hex).1
  have hdisj : Disjoint (J \ I' ∪ K) I' := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_sdiff.1 hx).2 hx'
    · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_right _ hx'))
  have hfix : submodAux_21 g V = V := funext fun α => ResGeo.Renaming.zId2 hEval4 hdisj (ratFunc_84 α)
  have submoduleZMod_124 := hVarArithVar q V E₀ p dist12 (fun α => ⟨I', ratFunc_84 α⟩) g
  rw [hfix] at submoduleZMod_124
  refine ⟨fun α => moveVar g (E₀ α), submoduleZMod_124, ?_⟩
  have hJ' : DependsOn (fun ω α => E₀ α ω) (((J ∩ I' ∪ J \ I' : Finset MAI)) : Set MAI) := by
    have e : J ∩ I' ∪ J \ I' = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [e]; exact hJA
  have hJdImpl : Disjoint (J ∩ I') (J \ I' ∪ K) := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    have hMemInterEq := (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx' with hx' | hx'
    · exact (Finset.mem_sdiff.1 hx').2 hMemInterEq
    · exact hK hx' (Finset.mem_union_right _ (Finset.mem_union_right _ hMemInterEq))
  have hDepPos_3 : DependsOn (fun ω α => moveVar g (E₀ α) ω) (((J ∩ I' ∪ K : Finset MAI)) : Set MAI) := ResGeo.EquivPermH.dependsOn4 hex hJdImpl hJ'
  refine ResGeo.indepA hDepPos_3 (ResGeo.ILeSqLe.dependsSz I) ?_
  rw [Finset.disjoint_left] at hK disjointAux_23 ⊢
  intro x hx hxI
  rcases Finset.mem_union.1 hx with hx | hx
  · exact disjointAux_23 hxI (Finset.mem_inter.1 hx).2
  · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
/-- 逐点验证条件 SubmodSubgroupEquivCond_7。 -/ theorem leRflZMod_2 (hW : MaxCondCardCondCond) : SubmodSubgroupEquivCond_7 := by
  obtain ⟨-, -, -, -, -, -, -, primesCond_5, hAnd, -⟩ := hW
  intro A d n S σ _ _ I F g y e p m m' hS hF
  refine primesCond_5 S (m + m') (m + m') _ _ (hAnd S m m' _ _ hS hF) le_rfl ?_
  rintro P - ⟨hSP, E, hE, hind⟩
  obtain ⟨w, hw, hd⟩ := hSP E hE
  refine ⟨σ → ZMod ((P : ℕ) ^ n), fun ω α => moveVar g⁻¹ (E α) ω, g⁻¹ • w, hind, ?_, ?_⟩
  · intro h hh
    have hT : moveVar (g * h * g⁻¹) (fun ω α => E α ω) = fun ω α => E α ω := by
      calc moveVar (g * h * g⁻¹) (fun ω α => E α ω) = moveVar g (moveVar h (moveVar g⁻¹ (fun ω α => E α ω))) := rfl
        _ = moveVar g (moveVar g⁻¹ (fun ω α => E α ω)) := congrArg (moveVar g) hh
        _ = moveVar (g * g⁻¹) (fun ω α => E α ω) := rfl
        _ = fun ω α => E α ω := by rw [mul_inv_cancel]; rfl
    have hfix : (g * h * g⁻¹) • w = w := hw _ fun α => funext fun ω => congrFun (congrFun hT ω) α
    calc h • g⁻¹ • w = g⁻¹ • ((g * h * g⁻¹) • w) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • w := by rw [hfix]
  · have hr : A.reduceFil P (g⁻¹ • y) = g⁻¹ • A.reduceFil P y := AGG.res5 P g⁻¹ y
    rw [hr, dist_smul]
    exact hd
/-- 逐步推得条件 SubmodCond_24。 -/ theorem submodCond_9 (hW : MaxCondCardCondCond) : SubmodCond_24 := by
  obtain ⟨-, -, -, -, -, -, -, primesCond_5, -⟩ := hW
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine primesCond_5 S m m' _ _ hS hm ?_
  intro P _ hq E hE
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩
/-- 由 hV 推出 SubmodCondCond_23。 -/ theorem submodCond_23 : SubmodCondCond_23 := fun hV _ => existsDisjointRenaming_2 hV
/-- 由 hW 推出 SubmodCondCond_21。 -/ theorem submodCond_21 : SubmodCondCond_21 := fun _ hW => leRflZMod_2 hW
/-- 由 hW 推出 SubmodCondCond_27。 -/ theorem submodCond_19 : SubmodCondCond_27 := fun _ hW => submodCond_9 hW
end Arithmetic.E.UnivFilterH.WinWt.FilterPrimesPrimes
end
end

section -- P.M03444
namespace Arithmetic.E.UnivFilterH
open Arithmetic.E.InlH
/-- 由 hIntermediate_2 推出 SubmodCondCond_2。 -/ theorem arithmeticAux_119 (hV : SubmodCondZSubmod) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmodCond)
    (argumentAux_69 : ArithCond_106)
    (argumentAux_71 : ArithCond_113)
    (argumentAux_84 : ArithCond_85)
    (argumentAux_74 : ArithCond_108)
    (argumentAux_80 : SubmodCondCond_15)
    (argumentAux_49 : SubmodCondCond_16)
    (argumentAux_73 : SubmodCondCond_23)
    (argumentAux_53 : SubmodCondCond_21)
    (argumentAux_58 : SubmodCondCond_7)
    (argumentAux_72 : SubmodCondCond_8)
    (argumentAux_56 : SubmodCondCond_11)
    (argumentAux_66 : SubmodCondCond_12)
    (argumentAux_60 : SubmodCondCond_27)
    (argumentAux_57 : ArithCond_92) : SubmodCondCond_2 := by
  have hIntermediate_2 : SubmodSubgroupEquivCond_4 := argumentAux_69 hV hW
  have hIntermediate_7 : MetricSpaceMulActionCond := argumentAux_71 hV hW
  have hIntermediate_10 : SubgroupEquivDisjointCond := argumentAux_84 hV hW
  have hIntermediate : SubgroupEquivCardCond := argumentAux_74 hV hW hR hIntermediate_2 hIntermediate_7 hIntermediate_10
  have hIntermediate_6 : ArithCond_81 := argumentAux_80 hV hW
  have hIntermediate_5 : SubgroupEquivCond := argumentAux_49 hV hW hR hIntermediate
  have hIntermediate_4 : NeZeroSubmodCond_3 := argumentAux_73 hV hW
  have hIntermediate_3 : SubmodSubgroupEquivCond_7 := argumentAux_53 hV hW
  have hIntermediate_8 : SubmodPrimesCond_5 := argumentAux_58 hV hW hR
  have hSubmodCondEq_10 : SubmodCond_42 := argumentAux_72 hV hW hR
  have hSubmodCondEq_11 : SubmodCond_26 := argumentAux_56 hV hW
  have hIntermediate_11 : SubmodDistCond := argumentAux_66 hV hW
  have hSubmodCondEq_9 : SubmodCond_24 := argumentAux_60 hV hW
  have hIntermediate_12 : SubmodLipschitzWithCond := argumentAux_57 hV hW
  exact ⟨hIntermediate_2, hIntermediate_7, hIntermediate_10, hIntermediate, hIntermediate_5, hIntermediate_6, hIntermediate_4, hIntermediate_3, hIntermediate_8,
    hSubmodCondEq_10, hSubmodCondEq_11, hIntermediate_11, hSubmodCondEq_9, hIntermediate_12⟩
end Arithmetic.E.UnivFilterH
end

section -- P.M27578
namespace Arithmetic.E.UnivFilterH
open Arithmetic.E.InlH
/-- 由 arithmeticAux_119 推出 SubmodCondCond_2。 -/
theorem indepTop (hV : SubmodCondZSubmod) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmodCond) : SubmodCondCond_2 :=
  arithmeticAux_119 hV hW hR ExpBd.Indep.arithmeticCond_31 ExpBd.Indep.locAux_31 ExpBd.AtTopHQ.subMass ExpBd.TranscendentalEval.arithmeticFilter_3
    ExpBd.Top.arithmeticFilter ExpBd.Top.haMatrix WinWt.FilterPrimesPrimes.submodCond_23 WinWt.FilterPrimesPrimes.submodCond_21 ExpBd.MatAlg.hBCard
    ExpBd.MatAlg.hyHB ExpBd.MatAlg.resAux_12 ExpBd.MatAlg.evalBoundDist WinWt.FilterPrimesPrimes.submodCond_19 ExpBd.MatAlg.resAct
end Arithmetic.E.UnivFilterH
end

section -- P.M03349
noncomputable section
namespace Arithmetic.E
open APF
/-- 由 d 推出 LogResLogCond。 -/ theorem arithmeticAux_278 : LogResLogCond :=
  fun d _ h _ _ _ _ _ _ _ h₀ aeval0 hMBound_15 hMBound_14 max6 hb hc hT hs => Arithmetic.AbsCast.resLogGt d h h₀ aeval0 hMBound_15 hMBound_14 max6 hb hc hT hs
/-- 由 maxLeTrans_2 推出 SubmodMaxCond。 -/ theorem arithmeticAux_368 : SubmodMaxCond :=
  maxLeTrans_2 PairUpper.logCastNonneg arithmeticAux_278 PairUpper.unfoldLtOfLtOfLe_2
/-- 由 leTransAux_6 推出 AuxConstantPowerSeries。 -/ theorem leTransArith_2 : AuxConstantPowerSeries :=
  leTransAux_6 arithmeticAux_368 PairUpper.unfoldSubmod_2
/-- 由 analyticAtAux_42 推出 MaxCondCardCondCond。 -/ theorem arithmeticAux_83 : MaxCondCardCondCond :=
  analyticAtAux_42 PairUpper.maxCond_3 PairUpper.maxCond_6 PairUpper.maxCond PairUpper.absPowMulComm PairUpper.cardCond_27 PairUpper.cardCond_32 PairUpper.cardCond_30
    PairUpper.primesCond_2 PairUpper.hBHq PairUpper.primesCard PairUpper.cardTransLt PairUpper.arithmeticAux_110 PairUpper.filterLeDivIff PairUpper.filterPrimes_3
    PairUpper.logCastNonneg arithmeticAux_278 PairUpper.unfoldLtOfLtOfLe_2 PairUpper.castNonnegLog PairUpper.hzNonneg PairUpper.partsDep
    PairUpper.ExpBd.oneLeLeTrans2 PairUpper.logTpos PairUpper.ExpBd.leTransLtOfLtOfLe PairUpper.hzErr PairUpper.logPowBd PairUpper.powLog PairUpper.powBoundCastNonneg
end Arithmetic.E
end
end

section -- P.M46179
namespace Arithmetic.E.InlH
/-- 化简后得到条件 HeightTransferSubmodCond。 -/ theorem arithmeticFilter_2 : HeightTransferSubmodCond :=
  transferHeightTransfer_2 arithmeticElimInr arithmeticAux_83
    ExpBd.FamA.unfoldFam_2
    ExpBd.FamA.unfoldFam_3
    ExpBd.FamA.unfoldFam
    ExpBd.HtTransferA.transferAux_3
    ExpBd.SubmodPrimesCond_2.hEHu
    ExpBd.EqSelfIffTrueSqrtEqZeroTheory.gramKeyUnfold
    ExpBd.EqSelfIffTrueSqrtEqZeroTheory.keyUnfold_2
    WinWt.ArithInlCondCond_3.arithmeticInlCond_5
    ExpBd.SubmodSizesCond_2.hCompAux_2
    ExpBd.SubmodSizesCond.hcardAux_2
    ExpBd.DistLeMulMassTheory.liftResDistTriangle_2
    ExpBd.DistLeMulMassTheory.liftResDistTriangle
    WinWt.SubmodSubgroupEquivCond_6.submodEEq
    WinWt.SubmodSubgroupEquivCond_6.arithmeticInlCond_6
    ExpBd.DistLeMulMassTheory.distTriangle_2
    ExpBd.DistLeMulMassTheory.distTriangle_4
    ExpBd.DistLeMulMassTheory.distTriangle_3
    WinWt.SubmodPrimesCond_3.hBCard_2
    WinWt.SubmodCond_34.arithmeticInlCond_9
    WinWt.SubmodCond_34.mHy_4
    ExpBd.HCompMeanTheory.lamMean
    ExpBd.HCompMeanTheory.hCompHE
    ExpBd.UnitSpecIsUnitOfDvdUnitTheory.castAbs
    ExpBd.UnitSpecIsUnitOfDvdUnitTheory.castAbs_2
    ExpBd.SubmodFamCond_2.hyDist
    ExpBd.HCompMeanTheory.dsimpResEq
    ExpBd.SubmodFamCond_2.mHy_3
    ExpBd.SubmodFamCond_2.mAddGt
    ExpBd.HCompMeanTheory.dsimpDist
    WinWt.SubmodPrimesCond_4.arithmeticInlCond_4
    ExpBd.SubmodMCond.mHy_2
    WinWt.SmH.arithmeticInlCond_8
    WinWt.SmH.arithmeticInlCond_7
/-- 由 arithmeticInlCond 推出 ArithInlCondCond_2。 -/ theorem arithmeticArithFilter : ArithInlCondCond_2 :=
  arithmeticInlCond arithmeticElimInr arithmeticAux_83 arithmeticFilter_2 ExpBd.PowSqLe.hclosureHcard ExpBd.PowSqLe.arithmeticInlCond_3
end Arithmetic.E.InlH
end

section -- P.M84160
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.E.ConstantFamily
open APF.ResGeo (PFC ResGG)
section Algebra
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 规定 (WittVector.frobenius)^[D + β.1.2] (x β) 的等价表达式。 -/
def LiesOver (D : ℕ) (x : inrE dep → WittVectorSubfieldCarrier p) (y : ι → WittVectorSubfieldCarrier p) : Prop :=
  ∀ β : inrE dep, (WittVector.frobenius)^[D + β.1.2] (x β) = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1)
/-- 要求 MvPolynomial.constantCoeff e = 1 等条件。 -/
def MvPolyConstantCoeffCond (π : ∀ N : ℝ, psIdl (PFC p) dep →ₗ[PFC p] DualCarrier p dep (PFC p) N) (e : psIdl (PFC p) dep) (y : ι → WittVectorSubfieldCarrier p) : Prop :=
  MvPolynomial.constantCoeff e = 1 ∧ ∀ N : ℝ, N ≤ p → ∀ (T : Finset ι) (θ : ℝ),
    ((smDep10 p dep (PFC p) (valLtOne2 T) θ).map (LinearMap.mulLeft (PFC p) e)).map (π N) = natEqPoly p dep (PFC p) N (smDep4 dep (PFC p) y (valLtOne2 T) θ)
/-- 要求存在满足和式条件的 J。 -/ def MatrixValueZModIntCastData {A : Type} [Ring A] [Algebra (PFC p) A] (D : ℕ) (t : ProjH (WCP.elimInrDep dep) →₀ A)
    (ϱ : psIdl (PFC p) dep →ₐ[PFC p] A) (e : psIdl (PFC p) dep) (x : inrE dep → WittVectorSubfieldCarrier p) : Prop :=
  ∃ J ∈ iteratedPreimage p (PFC p) t fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2),
    ϱ e - val t x * J ∈ iteratedPreimage p (PFC p) t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
end Algebra
/-- 要求存在满足矩阵条件的 π、e。 -/ def PrimeDepCond_14 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  ∃ π e, ∃ χ : (ι → WittVectorSubfieldCarrier p) → psIdl (PFC p) dep, DepSurjDep p dep (PFC p) π e ∧ (∀ y, MvPolyConstantCoeffCond π (χ y) y) ∧
    ∀ (A : Type) [Ring A] [Algebra (PFC p) A] (D : ℕ) (t : ProjH (WCP.elimInrDep dep) →₀ A), SmBd p (PFC p) t →
      (∀ I (β : inrE dep), p ^ (D + β.1.2 + 1) ≤ domDeg p I β → t I = 0) →
      ∃ ϱ ν, Lift p (PFC p) D t e ϱ ν ∧ ∀ x y, LiesOver D x y → MatrixValueZModIntCastData D t ϱ (χ y) x
/-- 用存在条件刻画与维特向量有关的性质。 -/ def PrimeSubfieldCond_20 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : MatZeroLocus p Ω j κ) (P : BindD), P.SrLam j κ → ∀ c : ℕ, ∀ᶠ D in atTop, ∀ u : SACell X D c,
    ∃ m : distLeAdd X P D, ∀ (x : B → WittVectorSubfieldCarrier p) (T : Finset B) (Y : ℝ → Ω.Sub Unit), T.Nonempty →
      (∀ a, (X.Y 0 (eval3 T) 0 a).sub3 (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D)) →
      ∀ d (a : ℝ), a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - WittGeo.comapA p j D d β) → (m.a.G.midFldGt {d}).sub3 (idealSpan m.a.T x) ≤ m.lift (Y a)
section PrimeDepDepthDepData
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : SrCan dep)
/-- 将 len、move组织成一组数据。 -/ structure SubLenAevalEqDepData (y : ι → WittVectorSubfieldCarrier S.p) (T : Finset ι) (Y : ℝ → S.Ω.Sub Unit) : Prop where
  len : ∀ a, FMS.rank (S.X.M S.P ⊓ Y a ⊔ S.X.psIdl S.P) = FMS.rank (S.X.M S.P ⊓ S.X.Y 0 (eval3 (evalEqZero3 dep T)) 0 a ⊔ S.X.psIdl S.P)
  move : ∃ (x : inrE dep → WittVectorSubfieldCarrier S.p) (e : psIdl (PFC S.p) dep), MvPolyConstantCoeffCond S.h.π e y ∧ MatrixValueZModIntCastData S.ddA S.m.a.T S.h.ϱ e x ∧
    ∀ d (a : ℝ), a ≤ ∑ β ∈ evalEqZero3 dep T, (S.P.A + S.P.Δ - 3 - WittGeo.comapA S.p (fIff dep) S.ddA d β) →
      (S.m.a.G.midFldGt {d}).sub3 (idealSpan S.m.a.T x) ≤ S.m.lift (Y a)
/-- 用存在条件刻画与基数有关的性质。 -/ def ExpAlgebraMapCond (Z : S.Ω.Sub Unit) (b : Submodule (PFC S.p) (DualCarrier S.p dep (PFC S.p) S.P.N)) : Prop :=
  (∃ y T Y θ, (evalEqZero3 dep T).Nonempty ∧ SubLenAevalEqDepData S y T Y ∧ Z = S.X.M S.P ⊓ Y ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P ∧
    b = natEqPoly S.p dep (PFC S.p) S.P.N (smDep4 dep (PFC S.p) y (valLtOne2 T) θ)) ∨ S.Pair Z b
end PrimeDepDepthDepData
/-- 要求以 C * S.P.ε * S.X.analyticAtA S.P 为上界。 -/ def DepDepCondCond_8 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_22 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ y T Y θ, (evalEqZero3 dep T).Nonempty → SubLenAevalEqDepData S y T Y →
    RLat.rkDist (S.existsAlgIndepOnInjective t (S.X.M S.P ⊓ Y ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P))
      (S.subDep t (natEqPoly S.p dep (PFC S.p) S.P.N (smDep4 dep (PFC S.p) y (valLtOne2 T) θ))) ≤ C * S.P.ε * S.X.analyticAtA S.P
/-- 规定维数所需满足的全称条件。 -/ def DepDepCondCond_5 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  DepCond_16 dep (maxAux_15 (sgEval dep)) 1 fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : sm6 α),
    (x.ForAllA fun a => ExpAlgebraMapCond S (Z a) (b a)) → (y.ForAllA fun a => ExpAlgebraMapCond S (Z a) (b a)) →
    |RLat.rel (x.eval Z) (y.eval Z) - S.X.analyticAtA S.P * (relativeFinrank (x.eval b) (y.eval b) /
      Module.finrank (PFC S.p) (DualCarrier S.p dep (PFC S.p) S.P.N))| ≤ C * (saMvP2 x + saMvP2 y) * S.P.ε * S.X.analyticAtA S.P
/-- 规定 RLat.val (x.eval (subAux_29 ξ Z w σ)) 的等价表达式。 -/
def PrimeNeZeroCond_58 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n)
  (κ σ : ℝ) (l : ℝ≥0) {ι A A' : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  (dep : ι → ℕ) (Z : A → MSS → ZMod (p ^ n)) (w : G.mat2 dep → A → WittVectorSubfieldCarrier p) (Z' : A' → MSS → ZMod (p ^ n))
  (w' : G.mat2 dep → A' → WittVectorSubfieldCarrier p) (x : sm6 (G.DepTight dep (ι → WittVectorSubfieldCarrier p))), ModuleRealization ζ ξ κ l → LocU (fun ω α => Z α ω) →
    IsFrame (Matrix.of w) → LocU (fun ω α => Z' α ω) → IsFrame (Matrix.of w') → RLat.val (x.eval (subAux_29 ξ Z w σ)) = RLat.val (x.eval (subAux_29 ξ Z' w' σ))
/-- 要求存在满足维特向量条件的 d。 -/ def PrimeNeZeroCond_57 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n)
  (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (s : Finset (ι → WittVectorSubfieldCarrier p)), p ≠ 2 → (∀ i, dep i ≤ n) → ModuleRealization ζ ξ κ l → LocU (fun ω α => E α ω) →
    ∃ (d : CardSubMemH ζ κ (fIff dep) E) (c : ℕ), ∀ᶠ D in atTop, ∃ u : SACell d.midMem D c, ∀ y ∈ s, ∀ x, LiesOver D x y →
      ∀ (T : Finset (inrE dep)) (a : ℝ), (d.midMem.Y 0 (eval3 T) 0 a).sub3 (u.U x).1 ≤ subAux_29 ξ E (fun α => Pi.single α 1) 1
          ⟨fun i => (WittVector.frobenius)^[dep i - 1] (y i), eval3 T, 0, a - c / (p : ℝ) ^ D⟩
/-- 要求满足 DepDepCondCond_8。 -/ def ComparisonConstantDiagonalCond : Prop := DepMaxCond_2 → DepElimInrCond → DepGeneralPositionCond → DepDepCondCond_8
/-- 要求满足 DepDepCondCond_5。 -/
def ComparisonConstantDiagonalCond_2 : Prop := DepDepCondCond_6 → DepDepCondCond_8 → DepDepCondCond_2 → DepDepCondCond_3 → DepMaxCond_2 → DepDepCondCond_4 → DepDepCondCond_5
/-- 要求满足 DepCardCond_3 comparisonConstantDiagonal。 -/
def ArithCond_53 : Prop := PrimeDepCond_14 → PrimeSubfieldCond_20 → PrimeNeZeroCond_58 → PrimeNeZeroCond_57 → DepDepCondCond_5 →
  DepCardCond_3 comparisonConstantDiagonal
end Arithmetic.AllDegreesForm
end
end

section -- P.M00784
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm
open APF.ResGeo (ResGG)
section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]
/-- 以 fun α => Pi.single α 1 定义此量。 -/ def valuationDistinct_6 : G.mat2 dep → G.mat2 dep → WittVectorSubfieldCarrier p := fun α => Pi.single α 1
variable {dep p} [NeZero p] {W : ResGG p} {n : ℕ}
/-- 用赋值定义 subAux_105。 -/
def subAux_105 (ξ : SubmodZModCarrier W n) (E : G.mat2 dep → MSS → ZMod (p ^ n)) (z : ι → WittVectorSubfieldCarrier p) (T : Finset ι) (a : ℝ) : W.M.Sub Unit :=
  subAux_29 ξ E (valuationDistinct_6 dep p) 1 ⟨z, eval3 (evalEqZero3 dep T), 0, a⟩
end Frame
section Constants
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
/-- 要求 v₀ ≤ relDep_2 ξ Z w σ s 等条件。 -/ def PrimeNeZeroCond_85 (n k : ℕ) (s : UFRep) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (σ : ℝ) (l : ℝ≥0)
    {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (w : G.mat2 dep → A → WittVectorSubfieldCarrier p) {V : Type}
    (y : V → ι → WittVectorSubfieldCarrier p), ModuleRealization ζ ξ (σ ^ 2) l → LocU (fun ω α => Z α ω) → IsFrame (Matrix.of w) → σ₀ ≤ σ →
    σ ^ 3 ≤ p → v₀ ≤ relDep_2 ξ Z w σ s ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) → x'.ForAllA (IhCases.SrLam k) → saMvP2 x + saMvP2 x' ≤ k →
      |RLat.rel (subAux_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (subAux_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        relDep_2 ξ Z w σ s * evalSubmodSubfield p dep (s.N * σ) y x x'| ≤ 1 / k * relDep_2 ξ Z w σ s
/-- 规定赋值所需满足的全称条件。 -/ def PrimeNeZeroCond_88 (n k : ℕ) (s : UFRep) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (σ : ℝ) (l : ℝ≥0)
    (E : G.mat2 dep → MSS → ZMod (p ^ n)) {V : Type} (y : V → ι → WittVectorSubfieldCarrier p), ModuleRealization ζ ξ (σ ^ 2) l →
    LocU (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p → v₀ ≤ relDep_2 ξ E (valuationDistinct_6 dep p) σ s ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) →
      x'.ForAllA (IhCases.SrLam k) → saMvP2 x + saMvP2 x' ≤ k →
      |RLat.rel (subAux_57 ξ E (valuationDistinct_6 dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (subAux_57 ξ E (valuationDistinct_6 dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        relDep_2 ξ E (valuationDistinct_6 dep p) σ s * evalSubmodSubfield p dep (s.N * σ) y x x'| ≤ 1 / k * relDep_2 ξ E (valuationDistinct_6 dep p) σ s
end Constants
/-- 用存在条件刻画与乘方有关的性质。 -/ def DepConstantFamilyCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.ConstantFamily.sgEval dep : ℝ) + 1) * ε ≤ 1 → E.ConstantFamily.maxAux_15 (E.ConstantFamily.sgEval dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ → (∀ σ, σ₀ ≤ σ → ∃ P : BindD, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.SrLam (fIff dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (coeffCond (WCP.inrE dep) P.N)) → PrimeNeZeroCond_85 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))
/-- 用存在条件刻画与乘方有关的性质。 -/ def DepConstantFamilyCond_2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.ConstantFamily.sgEval dep : ℝ) + 1) * ε ≤ 1 → E.ConstantFamily.maxAux_15 (E.ConstantFamily.sgEval dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ → (∀ σ, σ₀ ≤ σ → ∃ P : BindD, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.SrLam (fIff dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (coeffCond (WCP.inrE dep) P.N)) → PrimeNeZeroCond_88 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))
end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

section -- P.M04605
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM APF.PPM.WittGeo Arithmetic.E.ConstantFamily
open FMS SMS
open APF.ResGeo (PFC)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : SrCan dep)
/-- 逐步推得多元多项式的比较关系。 -/ private theorem depMvPoly_5 {t : WCP.inrE dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionA t C₀)
    {Y : ℝ → S.Ω.Sub Unit} (x : WCP.inrE dep → WittVectorSubfieldCarrier S.p) (T : Finset ι)
    (homMove : ∀ d (c : ℝ), c ≤ ∑ β ∈ evalEqZero3 dep T, (S.P.A + S.P.Δ - 3 - WittGeo.comapA S.p (fIff dep) S.ddA d β) →
      (S.m.a.G.midFldGt {d}).sub3 (idealSpan S.m.a.T x) ≤ S.m.lift (Y c))
    {θ : ℝ} {a : WCP.ProjH dep}
    (ha : WCP.finsuppWt S.p (WCP.valLtOne2 T) a ≤ θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ) {J : S.m.N.toSMS.saEnd}
    (hJA : J ∈ WCP.iteratedPreimage S.p (midCl S.p) (dep := WCP.elimInrDep dep) S.m.a.T
      fun w => ∀ β, w β ≤ 2 * S.p ^ (S.ddA + β.1.2)) : (S.oneLeVal t).sub3 (WCP.val (dep := WCP.elimInrDep dep) S.m.a.T x * J *
        S.h.ϱ (MvPolynomial.monomial a 1)) ≤ S.m.lift (Y ((evalEqZero3 dep T).card * S.P.A - θ)) := by
  rw [Sub.mul15, Sub.mul15]
  refine (Sub.monotoneLLe _ ((Sub.monotoneLLe J (S.mvPolyLeDep a t)).trans (S.depSubmod_2 hJA _))).trans ?_
  refine S.m.a.G.sBd3 ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine homMove _ _ ?_
  have powNeZero : ∀ β ∈ evalEqZero3 dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤ S.P.A + S.P.Δ - 3 - S.comapA (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.ddA + β.1.2) ≤ 2 := (div_le_iff₀ (pow_pos (ProbabilityMono.castPosOutLt S) _)).2 (by exact_mod_cast hw β)
    linarith [ProbabilityMono.comapEq_17 S d w β, (ProbabilityMono.powLeComap h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum powNeZero)
  rw [← hs, ProbabilityMono.elimInrE] at ha
  simp only [← ProbabilityMono.aevalEqEq_32, ProbabilityMono.evalIdEqSum] at ha
  have card : ((evalEqZero3 dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (WCP.inrE dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.factorialBoundValuePosLe]) (by linarith [S.factorialBoundValuePosLe])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith
/-- 逐步推得维数的比较关系。 -/ private theorem depLeLift_2 {t : WCP.inrE dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionA t C₀)
    {Y : ℝ → S.Ω.Sub Unit} {x : WCP.inrE dep → WittVectorSubfieldCarrier S.p} {e : WCP.psIdl (PFC S.p) dep}
    (T : Finset ι) (θ : ℝ) (htrAux : MatrixValueZModIntCastData S.ddA S.m.a.T S.h.ϱ e x)
    (homMove : ∀ d (c : ℝ), c ≤ ∑ β ∈ evalEqZero3 dep T, (S.P.A + S.P.Δ - 3 - WittGeo.comapA S.p (fIff dep) S.ddA d β) →
      (S.m.a.G.midFldGt {d}).sub3 (idealSpan S.m.a.T x) ≤ S.m.lift (Y c)) : (WCP.smDep10 S.p dep (midCl S.p) (WCP.valLtOne2 T)
        (θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ)).map (LinearMap.mulLeft (midCl S.p) e) ≤
      ProbabilityMono.finrankBound_4 S t (S.m.lift (S.X.M S.P ⊓ Y ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P)) := by
  refine Submodule.map_le_iff_le_comap.2 (ProbabilityMono.mvPolyLeU fun a ha => ?_)
  obtain ⟨J, hJA, err⟩ := htrAux
  have main := (depMvPoly_5 S h x T homMove ha hJA).trans (ProbabilityMono.liftBound_6 _)
  have small := (ProbabilityMono.logLeMax err ((S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.X.M S.P ⊓ Y ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P))
  rw [← Sub.mul15] at small
  have total := (Sub.addBd11 _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total
/-- 改写后证明有限类型的基数的比较关系。 -/ private theorem depBound_27 {t : WCP.inrE dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionA t C₀) {y : ι → WittVectorSubfieldCarrier S.p}
    {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : SubLenAevalEqDepData S y T Y) (θ : ℝ) :
    S.subDep t (WCP.natEqPoly S.p dep (PFC S.p) S.P.N (WCP.smDep4 dep (PFC S.p) y (WCP.valLtOne2 T)
        (θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ))) ≤
      S.existsAlgIndepOnInjective t (S.X.M S.P ⊓ Y ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P) := by
  obtain ⟨x, e, real21, tr, mv⟩ := hY.move
  rw [← real21.2 _ S.cutValuePosLe]
  refine singleEqIffScalarColumnImage.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.scalarColumnImageBound_8 h φ le_sup_right (depLeLift_2 S h T θ tr mv hφ)
/-- 逐步推得WCP.natEqPoly的比较关系。 -/
private theorem depBound_29 {y : ι → WittVectorSubfieldCarrier S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : SubLenAevalEqDepData S y T Y)
    {θ θ' : ℝ} (hθ : θ ≤ θ') : WCP.natEqPoly S.p dep (PFC S.p) S.P.N (WCP.smDep4 dep (PFC S.p) y (WCP.valLtOne2 T) θ) ≤
      WCP.natEqPoly S.p dep (PFC S.p) S.P.N (WCP.smDep4 dep (PFC S.p) y (WCP.valLtOne2 T) θ') := by
  obtain ⟨x, e, real21, -⟩ := hY.move
  rw [← real21.2 _ S.cutValuePosLe, ← real21.2 _ S.cutValuePosLe]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans hθ))
/-- 利用外延性证明维数的等式。 -/ private theorem finrankEqDep_6 (y : ι → WittVectorSubfieldCarrier S.p) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (midCl S.p) (WCP.natEqPoly S.p dep (PFC S.p) S.P.N
        (WCP.smDep4 dep (PFC S.p) y (WCP.valLtOne2 T) θ)) : ℝ) = ProbabilityMono.logLeRk S (fun β => eval3 (evalEqZero3 dep T) β) θ := by
  rw [WCP.finrankEqDep, ProbabilityMono.logLeRk]
  simp only [ProbabilityMono.aevalEqEq_32]
  exact congrArg (fun s : Set (WCP.ProjH dep) => (s.ncard : ℝ))
    (Set.ext fun a => (ProbabilityMono.ptsIff S _ θ a).symm)
/-- 用线性估计证明秩的比较关系。 -/
private theorem depBound_28 {y : ι → WittVectorSubfieldCarrier S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : SubLenAevalEqDepData S y T Y)
    (θ : ℝ) : rank (S.X.M S.P ⊓ Y ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P) - rank (S.X.psIdl S.P) ≤
      (exCastSubmat (fIff dep) S.κ).real (S.P.subringAux_55 (CoeffEvalH (fun β => eval3 (evalEqZero3 dep T) β)
        (θ + Fintype.card (WCP.inrE dep) * S.P.Δ) S.P.N)) := by
  rw [hY.len]
  exact ProbabilityMono.aevalEqLeReal S.X S.P (by linarith [S.factorialBoundValuePosLe]) _ _ θ
/-- 逐步推得条件 ComparisonConstantDiagonalCond。 -/ theorem depWide_2 : ComparisonConstantDiagonalCond := by
  intro depAux_140 encardBoundDep encardBd2 ι _ _ dep C₀ S hε t h y T Y θ hT hY
  have hτ := ProbabilityMono.submodGtAevalEq hT
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ with hIcoMem
  set Z := S.X.M S.P ⊓ Y ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P with hZImpl
  set b := fun c : ℝ => WCP.natEqPoly S.p dep (PFC S.p) S.P.N
    (WCP.smDep4 dep (PFC S.p) y (WCP.valLtOne2 T) c) with hb
  have below : S.subDep t (b θ') ≤ S.existsAlgIndepOnInjective t Z := depBound_27 S h hY θ
  have hIioE : S.subDep t (b θ') ≤ S.subDep t (b θ) := ProbabilityMono.leRflSubmodLe S t (depBound_29 S hY (show θ' ≤ θ by linarith))
  have triA := RLat.relBd4 (S.existsAlgIndepOnInjective t Z) (S.subDep t (b θ')) (S.subDep t (b θ))
  rw [RLat.supInfCommEq _ (S.subDep t (b θ')), RLat.subE3 below, RLat.subE3 hIioE] at triA
  simp only [subCardEq, ProbabilityMono.finrankEq_7, hb, finrankEqDep_6] at triA
  have len := (abs_le.1 (depAux_140 dep C₀ S hε t h Z le_sup_right (sup_le inf_le_left S.interSubsetLeftEventuallyLELe))).2
  have szZMod := depBound_28 S hY θ
  have flat := (abs_le.1 (ProbabilityMono.depLeCard S (fun β => eval3 (evalEqZero3 dep T) β)
    (θ + Fintype.card (WCP.inrE dep) * S.P.Δ))).2
  have cut := (ProbabilityMono.zModBound_5 S _ (c := θ + Fintype.card (WCP.inrE dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (encardBoundDep dep S _ θ' hτ)
  have low := ProbabilityMono.zModLeAnalyticAt h hτ θ'
  have high := encardBd2 dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : maxAux_22 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P = maxAux_28 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P +
      20 * (Fintype.card (WCP.inrE dep) : ℝ) * S.P.ε * S.X.analyticAtA S.P + maxAux_26 (sgEval dep) * S.P.ε * S.X.analyticAtA S.P +
      maxAux_35 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P + 2 * (2 * |C₀| * S.P.ε * S.X.analyticAtA S.P) := by
    simp only [maxAux_22, Arithmetic.E.ConstantFamily.sgEval]; ring
  show _ ≤ maxAux_22 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P
  rw [split]
  linarith
end Arithmetic.AllDegreesForm
end
end

section -- P.M42632
namespace Arithmetic.AllDegreesForm.CMProps
/-- 证明关于arithmeticAllDegreesForm_61的断言。 -/
theorem arithmeticAllDegreesForm_61 : Arithmetic.AllDegreesForm.ComparisonConstantDiagonalCond := Arithmetic.AllDegreesForm.depWide_2
end Arithmetic.AllDegreesForm.CMProps
end

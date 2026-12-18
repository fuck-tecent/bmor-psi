import Mathlib
import Conjectures.Goldbach.AlreadSlopeTwo.SlopeTwoBound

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

/-! 按维特坐标赋权，控制代入的次数并证明变换保留非零性。最后定义二元型消元所需的条件、三个一次型与覆盖参数。 -/

section -- P.M74175
noncomputable section
namespace Arithmetic.submoduleMatrix.Core
open Arithmetic

/-- 为规模有界的三个指标集寻求共同的高度门槛和系数参数，使整数点的消失准则成立。 -/
def CardCond_11 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → ∃ J₀ Q : ℕ, IntegerPrimeVanishingCriterion ι κ φ n s k J₀ Q

/-- 先取有限个候选系统，再用单调性为它们选同一组阈值。 -/
theorem cardCond_43 {constantSizeC : ℕ → ℕ} (hM : ComputableMonotoneCond) (hC : CardConstantSizeCCond constantSizeC) : CardCond_11 := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 h6Aux
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 h6Aux
  obtain ⟨J₀, Q, hH⟩ := existsNilCons hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

end Arithmetic.submoduleMatrix.Core
end
end

section -- P.M24050
namespace AbcStatement

open NumberField Real Module

/-- 固定域次数 d，规定根基与对数根判别式的系数都为 1+ε，常数项为 C。 -/
def SharpInequalityAt (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * (logarithmicRadical x + log |(discr F : ℝ)| / d) + C

/-- 每个正 ε 和次数 d 允许选取相应的常数 C。 -/
def SharpInequalityAtCond : Prop := ∀ ε > 0, ∀ d, ∃ C, SharpInequalityAt d ε C

/-- 将 ε 取为 1/(n+1)，要求常数可由 d 和 n 共同算出。 -/
def ComputableSharpInequalityAtCond : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ d n : ℕ, SharpInequalityAt d (1 / (n + 1)) (C d n)

end AbcStatement
end

section -- P.M98485
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.Core
open APF APF.PPM.WCP MvPolynomial NumberField IsDedekindDomain

/-- 以整数环中高度为一的素理想表示有限位。 -/
abbrev PrA (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)
section
variable {L : Type} [Field L] [NumberField L]
/-- 将乘法赋值取对数再变号，得到加法阶数。 -/
def valIdL (w : PrA L) (y : L) : ℤ := -WithZero.log (w.valuation L y)
/-- 记录有限位位于有理素数 q 之上。 -/
def Over (w : PrA L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal
/-- 用 q 自身在该位的阶数归一化元素的阶数。 -/
def pMemIdeal (w : PrA L) (q : ℕ) (y : L) : ℝ := (valIdL w y : ℝ) / (valIdL w (q : L) : ℝ)
/-- 要求自同构对所有局部整元都保持剩余类。 -/
def ActsTriviallyOnResidueField (w : PrA L) (g : L ≃ₐ[ℚ] L) : Prop := ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1
/-- 规定元素在所有保持剩余类的自同构下不动。 -/
def FixedByInertia (w : PrA L) (y : L) : Prop := ∀ g, ActsTriviallyOnResidueField w g → g y = y
end

/-- 分别代入整数参数和变量，得到多项式环上的求值同态。 -/
def polynomialAlgNumbers {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)
/-- 先对各系数代入参数，再对主变量代入 Θ。 -/
def sub4 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (polynomialAlgNumbers c x) Θ
/-- 要求两个维特向量在前 n 个分量上一致。 -/
def rowAux {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop := ∀ j < n, a.coeff j = b.coeff j
/-- 要求有一个次数与高度均受控的非零整系数多项式在有理点 t 处消失。 -/
def ValSMon {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ CharZeroH κ m J H ∧ aeval t H = 0

/-- 若分母首项可逆且有理关系在截断后成立，规定原坐标与新坐标上的求值如何对应。 -/
def SubfieldIsUnitCond (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n) (R : psIdl (ResGeo.PFC p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S) (y : Pt p ζ S),
    IsUnit ((aeval x D).coeff 0) → (∀ w, rowAux n (aeval x D * y w) (aeval x (b w))) →
    ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ = (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ y R
/-- 每个有限位选一个坐标模型，无穷位另选一个。若加权阶数和足够大，要求从局部关系得到整数多项式的消失。 -/
def MvPolyClsCond (σ ν ζ φ : Type) (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (t : σ ⊕ ν → ℚ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
    (cls : Nat.Primes → φ) (M : ℤ), J₀ ≤ J → (∀ l, Height.logHeight₁ (t l) ≤ k * J) → CharZeroH k Q J D → (∀ f w, CharZeroH k Q J (b f w)) →
    aeval t D ≠ 0 → (∀ f, t (.inr (bi f)) ≠ 0) →
    (∀ (q : Nat.Primes) w, 0 ≤ padicValRat q (aeval t (b (some (cls q)) w) / aeval t D)) →
    (∀ w, Q * Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J) →
    J / k ≤ (∑ᶠ q : Nat.Primes, (padicValRat q (t (.inr (bi (some (cls q))))) : ℝ) * Real.log (q : ℕ)) -
      Real.log |(t (.inr (bi none)) : ℝ)| →
    M ≠ 0 → Arithmetic.intHt M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
      ∃ (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n) (R : Option φ → psIdl (ResGeo.PFC p) fun _ : ζ => n), Q₀ ≠ 0 ∧
        Q₀ ∈ smDep p _ _ 1 k ∧ ∀ f, R f ∈ smDep p _ _ 1 k ∧ SubfieldIsUnitCond p n D (b f) (bi f) Q₀ (R f)) →
    ValSMon κ m J fun l => t (.inl l)
/-- 在指标集和尺度固定时，对每个 m 选择可统一使用的高度与系数阈值。 -/
def submodSubmod_2 : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q, MvPolyClsCond σ ν ζ φ n k κ m J₀ Q

/-- 记录代数参数满足的首一方程、公共分母及由参数表示的各个坐标。 -/
structure AlgA (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  polyMvP : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  idealMvPolynomial : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  zzA : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  multiplicityLeMul : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (idealMvPolynomial f i).Monic
namespace AlgA
variable {γ σ ν η ζ φ : Type} (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)
/-- 在分母可逆处要求首一方程的根是单根，并要求各辅助值满足指定的整方程。 -/
def ValConj : Prop := ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (polynomialAlgNumbers c x 𝒜.D) → sub4 c x Θ 𝒜.W = 0 →
  IsUnit (sub4 c x Θ (Polynomial.derivative 𝒜.W)) ∧ ∀ f i, sub4 c x (sub4 c x Θ (𝒜.polyMvP f i)) (𝒜.idealMvPolynomial f i) = 0
/-- 在剩余特征下，规定截断维特向量的求值如何通过辅助坐标和零层幂次分解。 -/
def FpDual (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n)
    (R : psIdl (ResGeo.PFC p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S) (Θ : WittVector p S) (Y : η → S)
    (Z : Pt p ζ S) (β : S), IsUnit ((polynomialAlgNumbers c x 𝒜.D).coeff 0) → rowAux n (sub4 c x Θ 𝒜.W) 0 →
    (∀ i, (polynomialAlgNumbers c x 𝒜.D).coeff 0 * Y i = (sub4 c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, rowAux n (polynomialAlgNumbers c x 𝒜.D * Z i) (sub4 c x (sub4 c x Θ (𝒜.polyMvP f i)) (𝒜.zzA f i))) →
    (polynomialAlgNumbers c x 𝒜.D).coeff 0 * β = (sub4 c x Θ (𝒜.be f)).coeff 0 →
    ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R
variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)
/-- 逐项把有理坐标嵌入数域。 -/
def homCoords (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] : σ ⊕ ν → L := fun l => (t l : L)
/-- 代入代数参数后将第 i 个坐标的分子除以公共分母。 -/
def absZero (f : φ) (i : η) : L := sub4 c (homCoords t L) ϑ (𝒜.y f i) / polynomialAlgNumbers c (homCoords t L) 𝒜.D
/-- 计算模型 f 的缩放因子，分母仍用同一个多项式。 -/
def toSubmodAlg (f : φ) : L := sub4 c (homCoords t L) ϑ (𝒜.be f) / polynomialAlgNumbers c (homCoords t L) 𝒜.D
/-- 以参数 ϑ 代入第 i 个辅助多项式得到中间值。 -/
def nodeA (f : φ) (i : ζ) : L := sub4 c (homCoords t L) ϑ (𝒜.polyMvP f i)
/-- 将中间值代入下一多项式，再除以公共分母。 -/
def toSubmodAux (f : φ) (i : ζ) : L := sub4 c (homCoords t L) (𝒜.nodeA c t ϑ f i) (𝒜.zzA f i) / polynomialAlgNumbers c (homCoords t L) 𝒜.D
end AlgA
/-- 合并数域中各素位的整性、复嵌入大小和维特求值条件，规定推回有理点的消失界。 -/
def AlgInfinitePlaceCond : Prop :=
  ∀ (δ n : ℕ), 0 < n → ∃ C : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ) (infPlace k : ℕ), 0 < k → 𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.idealMvPolynomial f i).natDegree ≤ δ) →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J → (∀ g, Q * Arithmetic.intHt (c g) ≤ J) → 𝒜.ValConj c →
      (∀ l, Height.logHeight₁ (t l) ≤ k * J) → polynomialAlgNumbers c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.idealMvPolynomial f i).map (polynomialAlgNumbers c t)).Separable) →
      M ≠ 0 → Arithmetic.intHt M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
        (w : Nat.Primes → PrA L) (τ : L →+* ℂ), Nat.card (L ≃ₐ[ℚ] L) ≤ δ → (𝒜.W.map (polynomialAlgNumbers c (AlgA.homCoords t L))).Splits →
        (∀ f i, ((𝒜.idealMvPolynomial f i).map (polynomialAlgNumbers c (AlgA.homCoords t L))).Splits) → sub4 c (AlgA.homCoords t L) ϑ 𝒜.W = 0 → (∀ f, 𝒜.toSubmodAlg c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.absZero c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.toSubmodAux c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.multiplicityLeMul (cls q) = false → δ < (q : ℕ) ∧ ∀ i, FixedByInertia (w q) (𝒜.nodeA c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.absZero c t ϑ 𝒜.inf i)‖) ≤ J) → (∀ i, Q * Real.log (max 1 ‖τ (𝒜.toSubmodAux c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (pMemIdeal (w q) q (𝒜.toSubmodAlg c t ϑ (cls q)) - 1 - if 𝒜.multiplicityLeMul (cls q) then (C * (infPlace + 1) : ℝ) else 0) *
          Real.log (q : ℕ)) - Real.log ‖τ (𝒜.toSubmodAlg c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n) (R : φ → psIdl (ResGeo.PFC p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ smDep p _ _ 1 k ∧ ∀ f, R f ∈ smDep p _ _ 1 k ∧
              R f ∈ smDep p _ _ (Sum.elim 0 1) infPlace ∧ 𝒜.FpDual c p n f Q₀ (R f)) →
        ValSMon κ m J fun l => t (.inl l)

/-- 用根节点、父节点与秩记录逐次更换一个坐标的过程，同时保存各节点满足的多项式关系。 -/
structure BinGauss (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  primrecGtUnpair2 : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  finrankBound_2 : ∀ β, rk β ≤ s
  finiteDimensionalLePow : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
namespace BinGauss
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (c : γ → ℤ)
/-- 在当前坐标列之外加入父节点上被替换的旧坐标。 -/
def arg {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S := fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)
/-- 要求各次换元满足多项式等式，且新旧变量对应的偏导数在所选点均可逆。 -/
def ValConj : Prop := ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S), IsUnit (polynomialAlgNumbers c T 𝓜.dl) →
  sub4 c T Θ 𝓜.W = 0 → (∀ f, polynomialAlgNumbers c T 𝓜.dl * v f = sub4 c T Θ (𝓜.el f)) →
  IsUnit (sub4 c T Θ (Polynomial.derivative 𝓜.W)) ∧
  (∀ f, v f * v (𝓜.inv f) = 1 ∧ sub4 c T (sub4 c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
  (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.primrecGtUnpair2 𝓜.root) = ∏ i, T i ∧
  ∀ β ≠ 𝓜.root, polynomialAlgNumbers c (𝓜.arg v β) (𝓜.P β) = 0 ∧ v (𝓜.u β) * polynomialAlgNumbers c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
    v (𝓜.u' β) * polynomialAlgNumbers c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
    v (𝓜.primrecGtUnpair2 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) = -(v (𝓜.primrecGtUnpair2 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
variable {L : Type} [Field L] [NumberField L]
/-- 对参数和代数根求值，再除以模型的公共分母。 -/
def val (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  sub4 c (fun i => (t i : L)) ϑ (𝓜.el f) / polynomialAlgNumbers c (fun i => (t i : L)) 𝓜.dl
open Classical in
/-- 在该节点的所有坐标都是局部单位时取零，否则计入一次。 -/
def inlEqOne (t : Fin s → ℚ) (ϑ : L) (w : PrA L) (β : B) : ℝ := if ∀ i, w.valuation L (𝓜.val c t ϑ (𝓜.fr β i)) = 1 then 0 else 1
end BinGauss
/-- 将有限位的阶数贡献扣除非单位出现的次数，再减去无穷位对数，规定由其下界推出的有理点高度约束。 -/
def ModelHeightCond : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (k : ℕ), 0 < s → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J → (∀ g, Q * Arithmetic.intHt (c g) ≤ J) → 𝓜.ValConj c →
      (∀ i, Height.logHeight₁ (t i) ≤ k * J) → polynomialAlgNumbers c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (polynomialAlgNumbers c t)).Separable) →
      E ≠ 0 → Q * Arithmetic.intHt E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → PrA L) (β : Nat.Primes → B)
        (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k → (𝓜.W.map (polynomialAlgNumbers c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (polynomialAlgNumbers c fun i => (t i : L))).Splits) → sub4 c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, FixedByInertia (w q) (𝓜.val c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (pMemIdeal (w q) q (𝓜.val c t ϑ (𝓜.primrecGtUnpair2 (β q))) - 𝓜.inlEqOne c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.val c t ϑ (𝓜.primrecGtUnpair2 βi))‖ →
        ValSMon κ m J t

end Arithmetic.submoduleMatrix.Core
end
end

section -- P.M94055
open scoped BigOperators
namespace Arithmetic.submoduleMatrix.Core

/-- 排除坐标绝对值至多为 B 且与格中所有向量的内积均被 U 整除的非零整向量。 -/
def ArithSubmodMatrixCond_5 {ι : Type} [Fintype ι] (Λ : AddSubgroup (ι → ℤ)) (U B : ℕ) : Prop :=
  ∀ μ : ι → ℤ, (∀ i, |μ i| ≤ B) → (∀ v ∈ Λ, (U : ℤ) ∣ ∑ i, μ i * v i) → μ = 0

/-- 没有上述短关系时，要求格向量能逐坐标逼近 U 倍的任意实向量。 -/
def AddSubgroupCardCond_2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (Λ : AddSubgroup (ι → ℤ)) (U B : ℕ), 0 < U → 0 < B → (∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) →
    ArithSubmodMatrixCond_5 Λ U B → ∀ c : ι → ℝ, ∃ v ∈ Λ, ∀ i, |(v i : ℝ) - U * c i| ≤ U * (√(Fintype.card ι / B) / 2)

/-- 要求在格中找到一组坐标有共同上界且行列式非零的向量。 -/
def AddSubgroupMatrixCond_5 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Λ : AddSubgroup (ι → ℤ)) (U B : ℕ), 0 < U → 0 < B →
    (∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) → ArithSubmodMatrixCond_5 Λ U B →
    ∃ v : ι → ι → ℤ, (∀ b, v b ∈ Λ) ∧ (Matrix.of v).det ≠ 0 ∧
      ∀ b i, |(v b i : ℝ)| ≤ U * ((Fintype.card ι + 1) * √(Fintype.card ι / B))

/-- 对 y 的整数倍逐坐标加上 U 的倍数，要求得到非奇异矩阵并限制改变量。 -/
def NumFieldLogCond_5 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (y : ι → ℤ) (U B : ℕ), 0 < B → B * ∑ i, |y i| < U →
    (∀ μ : ι → ℤ, (∀ i, |μ i| ≤ B) → ∑ i, μ i * y i = 0 → μ = 0) →
    ∃ (t : ι → ℕ) (w : ι → ι → ℤ), (∀ b, t b < U) ∧ (Matrix.of fun b i => t b * y i + U * w b i).det ≠ 0 ∧
      (∀ b i, |((t b * y i + U * w b i : ℤ) : ℝ)| ≤ U * ((Fintype.card ι + 1) * √(Fintype.card ι / B))) ∧
      ∀ b i, |w b i| ≤ |y i| + (Fintype.card ι + 1) ^ 2

/-- 把逐坐标的逼近条件转化为非奇异矩阵的存在性。 -/
def ArithSubmodMatrixCond_16 : Prop := AddSubgroupCardCond_2 → AddSubgroupMatrixCond_5
/-- 把格中的独立向量改写为给定向量的倍数与整向量的模 U 组合。 -/
def ArithSubmodMatrixCond_25 : Prop := AddSubgroupMatrixCond_5 → NumFieldLogCond_5

end Arithmetic.submoduleMatrix.Core
end

section -- P.M34892
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.Core
open APF APF.PPM.WCP MvPolynomial

/-- 整数点满足给定的高度、互素性和方程条件时，要求存在不整除 M 的大素数使指定子模在该点消失。 -/
def NumFieldMvPolyCond_109 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, Arithmetic.intHt (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, CharZeroH k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, CharZeroH k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        Arithmetic.intHt (eval z (u j f)) ≤ k * J) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (Arithmetic.intHt (eval z (u j f)) / J)) →
    M ≠ 0 → Arithmetic.intHt M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ null p (ResGeo.PFC p) n k (fun i => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ i)) τ γ
        (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (ResGeo.PFC p) (fun _ : ι => n) (wittVec2 p (ResGeo.PFC p) z) F = 0

/-- 对层数归纳。放宽次数并将各坐标权与阈值同时除以同一个正数，原消失子模包含在新子模中。 -/
theorem nullBound_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ) {k k' : ℕ} (hk : k ≤ k')
    {c : ℝ} (hc : 0 < c) (r : Pt p κ (psIdl K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → psIdl K fun _ : ι => n)
    (j : ℕ) : null p K n k r τ γ U j ≤ null p K n k' r (fun l => τ l / c) (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, smDep p (fun _ : ν => n) K 1 k ≤ smDep p (fun _ : ν => n) K 1 k' := by
    intro ν Q h
    exact depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ, smDep p (fun _ : ι => n) K τ x ≤ smDep p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine depIffSupp.2 fun a ha => ?_
    have e : idlEqP p (fun l => τ l / c) a = idlEqP p τ a / c := by
      simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (depIffSupp.1 h a ha) hc.le
  have rel : sm15 p K n k r ≤ sm15 p K n k' r := Submodule.map_mono (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left rel _) ih) one))

/-- 在规模 4k² 处应用整数点消失准则，再按正比例调整各层的权界。 -/
theorem oneLeCastCastNonneg_2 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q : ℕ} (hk : 0 < k)
    (h : IntegerPrimeVanishingCriterion ι κ φ n s (4 * k ^ 2) J₀ Q) : NumFieldMvPolyCond_109 ι κ φ n s k J₀ Q := by
  intro J z ρ u g τ γ M hJA hz hρ hu hM hMJ
  have k1A : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hc : (0 : ℝ) < 4 * k := by positivity
  have J0A : 0 ≤ J := (Nat.cast_nonneg J₀).trans hJA
  have hkkImpl : k ≤ 4 * k ^ 2 := by nlinarith
  have hJJ : J ≤ 4 * k * J := by nlinarith
  have castNonnegDivNonneg : ∀ {F : MvPolynomial ι ℤ}, CharZeroH k Q J F → CharZeroH (4 * k ^ 2) Q (4 * k * J) F := fun hF =>
    ⟨hF.1.trans hkkImpl, fun a => (hF.2 a).trans hJJ⟩
  obtain ⟨p, hp, hPDvdM, hkp, hF⟩ := h (4 * k * J) z ρ u g (fun l => τ l / (4 * k)) (fun j => γ j / (4 * k)) M
    (hJA.trans hJJ)
    (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
    (fun i => ⟨castNonnegDivNonneg (hρ i).1, (hρ i).2⟩)
    (fun j hj => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
      refine ⟨fun f => ⟨castNonnegDivNonneg (h₁ f).1, (h₁ f).2.1.trans hkkImpl, (h₁ f).2.2.1, by linarith [(h₁ f).2.2.2]⟩, h₂,
        div_nonneg h₃ hc.le, ?_⟩
      have e₁ : γ j / (4 * k) + 1 / ((4 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (4 * k) := by
        push_cast
        field_simp
      have e₂ : ∑ f, (g j f : ℝ) * (Arithmetic.intHt (eval z (u j f)) / (4 * k * J)) =
          (∑ f, (g j f : ℝ) * (Arithmetic.intHt (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun f _ => by rw [mul_comm (4 * (k : ℝ)) J, ← div_div, mul_div_assoc]
      rw [e₁, e₂]
      exact div_le_div_of_nonneg_right h₄ hc.le)
    hM (hMJ.trans (mul_le_mul (Nat.cast_le.2 hkkImpl) hJJ J0A (Nat.cast_nonneg _)))
  exact ⟨p, hp, hPDvdM, hkkImpl.trans_lt hkp, fun F hF' => hF F (nullBound_2 p _ n hkkImpl hc _ τ γ _ s hF')⟩

end Arithmetic.submoduleMatrix.Core
end
end

section -- P.M99312
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.RationalPointAux
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

/-- 每个变量取 n 个维特分量，以上述分量为变量构成多项式环。 -/
abbrev MatCoeffCarrier (ι : Type) : Type := psIdl K fun _ : ι => n
/-- 将维特系数多项式代入给定的维特向量。 -/
def mvPolyWittVector {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S := eval₂Hom (WittVector.map (algebraMap K S)) x
/-- 沿指标映射代入通用向量，得到坐标环之间的代数同态。 -/
def pull {σ ι : Type} (e : σ → ι) : MatCoeffCarrier K n σ →ₐ[K] MatCoeffCarrier K n ι := ev K _ fun s => aevalId p _ K (e s)
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
/-- 用分母乘以新变量再减去分子，写出有理代换的图像方程。 -/
def rel : Pt p β (MatCoeffCarrier K n (α ⊕ β)) := fun l =>
  mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) den * aevalId p _ K (.inr l) - mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) (num l)
/-- 把分母的第零层提升到 p^(n−1) 次幂。 -/
def aevalEqInl : MatCoeffCarrier K n (α ⊕ β) := (mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) den).coeff 0 ^ p ^ (n - 1)
/-- 只在分母零层非零且满足全部图像方程的点上要求消失。 -/
def EvalCond (A : MatCoeffCarrier K n (α ⊕ β)) : Prop := ∀ (S : Type) [Field S] [Algebra K S] (x : Pt p (α ⊕ β) S),
  (mvPolyWittVector p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, mvPolyWittVector p K (x ∘ .inl) den * x (.inr l) = mvPolyWittVector p K (x ∘ .inl) (num l)) → ev K _ x A = 0
/-- 对同时满足上下权限制的多项式作关系式代入，取所得线性像。 -/
def maxIdealId {ι κ : Type} (t : ℝ) (k : ℕ) (r : Pt p κ (MatCoeffCarrier K n ι)) : Submodule K (MatCoeffCarrier K n ι) :=
  (smDep3 p (fun _ : κ => n) K 1 t ⊓ smDep p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap

/-- 用分母首项的 np^j 次幂清除逆向量第 j 层的分母，要求余下的多项式有明确权界。 -/
def WittVectorCoeffCond : Prop := ∀ {ι : Type} (c : ℕ) (Dv : WittVector p (MatCoeffCarrier K n ι)), 0 < n → Dv.coeff 0 ≠ 0 →
  (∀ j < n, Dv.coeff j ∈ smDep p _ K 1 (c * (p : ℝ) ^ (j + 1) / p ^ n)) →
  ∀ E : WittVector p (FractionRing (MatCoeffCarrier K n ι)), WittVector.map (algebraMap _ _) Dv * E = 1 → ∀ j < n,
    ∃ B ∈ smDep p (fun _ : ι => n) K 1 (n * c * (p : ℝ) ^ (j + 1) / p ^ n),
      algebraMap _ _ (Dv.coeff 0 ^ (n * p ^ j)) * E.coeff j = algebraMap _ _ B
/-- 要求存在线性算子保留原坐标的乘法作用，并使消失条件经清除分母后落入方程子模。 -/
def CharZeroIsAlgClosedCond_16 [Fintype α] [Fintype β] : Prop := ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  aevalEqInl p K n (β := β) den ≠ 0 → ∃ T : MatCoeffCarrier K n (α ⊕ β) →ₗ[K] MatCoeffCarrier K n (α ⊕ β),
    (∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A) ∧ T 1 = aevalEqInl p K n den ^ (n * t) ∧
    (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ smDep p _ K τ γ →
      T A ∈ smDep p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
    ∀ (b : ℕ) A, t ≤ b → A ∈ smDep p _ K 1 b → EvalCond p K n den num A →
      aevalEqInl p K n den ^ (n * (b - t)) * T A ∈ maxIdealId p K n t b (rel p K n den num) * smDep p _ K 1 (b + n * c * b : ℕ)
/-- 求导会降低关系式的最低权，同时允许余因子的次数增加 ck。 -/
def MvPolyWittVectorCond : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
  (I : ProjH fun _ : ι => n) (A : MatCoeffCarrier K n ι), (∀ i, (F i).totalDegree ≤ c) →
  A ∈ maxIdealId p K n t k (fun i => mvPolyWittVector p K (aevalId p _ K) (F i)) * smDep p _ K 1 b →
  D p K I A ∈ maxIdealId p K n (t - idlEqP p 1 I) k (fun i => mvPolyWittVector p K (aevalId p _ K) (F i)) * smDep p _ K 1 (b + c * k)
/-- 用乘积的导数表示带分母幂的导数，并估计高幂求导后剩下的公因子。 -/
def MvPolyWittVectorCond_2 : Prop := ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ) (A : MatCoeffCarrier K n ι)
  (I : ProjH fun _ : ι => n), 0 < n → F.totalDegree ≤ c → idlEqP p 1 I < e →
  let g := (mvPolyWittVector p K (aevalId p _ K) F).coeff 0 ^ p ^ (n - 1)
  g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', idlEqP p 1 I' ≤ idlEqP p 1 I ∧ x = D p K I' (g * A)} * smDep p _ K 1 (c * e : ℕ) ∧
  ∀ (a : ℕ) (b : ℝ), A ∈ smDep p _ K 1 b → D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * smDep p _ K 1 (b + c * e)
/-- 单射改名须保持权界、导数、求值和关系子模。 -/
def InjectiveSubmodDepCond : Prop := ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
  (∀ (τ : ι → ℝ) γ A, A ∈ smDep p _ K (τ ∘ e) γ → pull p K n e A ∈ smDep p _ K τ γ) ∧
  (∀ I, ∃ I', idlEqP p 1 I' = idlEqP p 1 I ∧ ∀ A, pull p K n e (D p K I A) = D p K I' (pull p K n e A)) ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (x : Pt p ι S) A, ev K _ x (pull p K n e A) = ev K _ (x ∘ e) A) ∧
  (∀ h, pull p K n e (grpOver p _ K h) = grpOver p _ K (rename e h)) ∧
  ∀ {κ κ' : Type} (e' : κ → κ') (r : Pt p κ (MatCoeffCarrier K n σ)) (r' : Pt p κ' (MatCoeffCarrier K n ι)) (k : ℕ), Function.Injective e' →
    (∀ i, rowAux n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) →
    (sm15 p K n k r).map (pull p K n e).toLinearMap ≤ sm15 p K n k r'
/-- 添一个新变量作齐次化，要求权恰为 nk，非零性不变，求值仅相差显式的公共幂。 -/
def AvoidsCenters : Prop := ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : MatCoeffCarrier K n ζ), 0 < n → R ∈ smDep p _ K 1 k →
  ∃ R' : MatCoeffCarrier K n (Option ζ), R' ∈ smDep2 p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra K S] (x : Pt p (Option ζ) S) (y : Pt p ζ S), (x none).coeff 0 ≠ 0 →
      (∀ w, x (some w) = x none * y w) → ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
/-- 取原坐标 a 的零层并提升到 p^(n−1) 次幂。 -/
def aevalEqInl_2 (a : α) : MatCoeffCarrier K n (α ⊕ β) := (aevalId p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)
/-- 记录单个多项式的次数、局部整除性和清除分母后的非零齐次关系。 -/
structure DegSubmodDepLocDenData {σ φ : Type} (e : σ → α) (u : φ → α) (k : ℕ) (P : MatCoeffCarrier K n (α ⊕ β)) : Prop where
  deg : P ∈ smDep p _ K 1 k
  loc : ∀ f, ∃ R ∈ smDep p _ K 1 k, EvalCond p K n den num (P - aevalEqInl_2 p K n (u f) * R)
  top : ∃ (Q : MatCoeffCarrier K n σ) (γ : ℝ) (A : MatCoeffCarrier K n α) (j : ℕ), j ≤ k ∧ Q ≠ 0 ∧ Q ∈ smDep2 p _ K 1 γ ∧ γ ≤ k ∧ A ∈ smDep p _ K 1 k ∧
    EvalCond p K n den num (aevalEqInl p K n den ^ j * pull p K n (fun s => .inl (e s)) Q - pull p K n .inl A * P)
/-- 记录整个子模的权界、各处的高阶整除条件及由该子模产生的齐次多项式。 -/
structure SubmodDegSubmodDepDenData {σ φ : Type} (e : σ → α) (u : φ → α) (a t κ E k' : ℕ) (P : MatCoeffCarrier K n (α ⊕ β))
    (𝒳 : Submodule K (MatCoeffCarrier K n (α ⊕ β))) : Prop where
  deg : 𝒳 ≤ smDep p _ K 1 k'
  tau : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ → P ∈ smDep p _ K τ γ → 𝒳 ≤ smDep p _ K τ (a * γ + t₀ * t)
  loc : ∀ f, ∀ X ∈ 𝒳, ∃ B ∈ smDep p _ K 1 k', aevalEqInl_2 p K n (u f) ^ a * B ∈ smDep p _ K 1 k' ∧
    aevalEqInl p K n den ^ E * (X - aevalEqInl_2 p K n (u f) ^ a * B) ∈ sm15 p K n k' (rel p K n den num) * smDep p _ K 1 k'
  top : ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    aevalEqInl p K n den ^ E * grpOver p _ K (rename (fun s => Sum.inl (e s)) h) ∈
      (𝒳 ⊔ sm15 p K n k' (rel p K n den num)) * smDep p _ K 1 k'
end

/-- 在特征足够大时，要求从单个多项式构造满足加强条件的子模。 -/
def PrimeCharPCond_148 : Prop := ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : MatCoeffCarrier K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    aevalEqInl p K n (β := β) den ≠ 0 → DegSubmodDepLocDenData p K n den num e u k P → ∃ 𝒳, SubmodDegSubmodDepDenData p K n den num e u a t κ E k' P 𝒳

/-- 将整系数多项式的系数映到剩余域上的维特向量。 -/
abbrev up (p : ℕ) [Fact p.Prime] {α : Type} (F : MvPolynomial α ℤ) : MvPolynomial α (WittVector p (ResGeo.PFC p)) :=
  MvPolynomial.map (Int.castRingHom _) F
/-- 规定整数点上的有理代换与局部条件如何推出原坐标间的非平凡多项式关系。 -/
def IntegerPointTransfer : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
      (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
      (∀ l, Arithmetic.intHt (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → CharZeroH k Q J den → (∀ l, CharZeroH k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, Arithmetic.intHt (z (.inl (u f))) / J → M ≠ 0 → Arithmetic.intHt M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ smDep p _ (ResGeo.PFC p) τ γ,
        DegSubmodDepLocDenData p (ResGeo.PFC p) n (up p den) (fun l => up p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ CharZeroH κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0

/-- 合并分母、求导、单射改名和齐次化所需的局部条件。 -/
def BallEtaleSizedIteratesData : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
  (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)),
    CharZeroIsAlgClosedCond_16 p K n den num) ∧ MvPolyWittVectorCond p K n ∧ MvPolyWittVectorCond_2 p K n ∧ InjectiveSubmodDepCond p K n ∧ AvoidsCenters p K n
/-- 从局部的维特运算推导大特征下的子模构造。 -/
def CardCondSubmodSubmod : Prop := BallEtaleSizedIteratesData → PrimeCharPCond_148
/-- 合并素数消失准则、整矩阵与维特子模条件，推出整数点转移原理。 -/
def BirationalDataCond : Prop := CardCond_11 → NumFieldLogCond_5 → BallEtaleSizedIteratesData → PrimeCharPCond_148 → IntegerPointTransfer
/-- 从整数点转移和局部维特运算回到有理坐标的消失结论。 -/
def SubmodSubmodCond_5 : Prop := BallEtaleSizedIteratesData → IntegerPointTransfer → submodSubmod_2

end Arithmetic.submoduleMatrix.RationalPointAux
end
end

section -- P.M34589
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux

/-- 以 D 的零层泰希米勒代表元和剩余部分构造 n 项交错几何和。 -/
def teichmullerGeometricSum {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) : WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

/-- 给第 j 层赋权 p^j，计算单项式的总整数权。 -/
def depAux_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : ProjH dep) : ℕ := Finsupp.weight (fun v : inrE dep => p ^ v.1.2) I

/-- 把权有上界的有限指标集写成可求和的有限集。 -/
def boundedWeightIndices (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) : Finset (ProjH dep) :=
  (depBd4 (p := p) (dep := dep) b).toFinset

/-- 从中只保留权严格小于阈值的指标。 -/
def strictWeightIndices (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) : Finset (ProjH dep) :=
  (boundedWeightIndices p dep t).filter fun I => idlEqP p 1 I < t

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

/-- 用新变量构造截断乘子，再逐个单项式补足首项幂次，形成齐次化多项式。 -/
def wittHomogenization {ζ : Type} (k : ℕ) (R : MatCoeffCarrier K n ζ) : MatCoeffCarrier K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((aevalId p (fun _ : Option ζ => n) K none).coeff 0 ^ (n * (p ^ (n - 1) * k - depAux_2 p a)) *
    ev K _ (fun w => aevalId p (fun _ : Option ζ => n) K (some w) * teichmullerGeometricSum n (aevalId p (fun _ : Option ζ => n) K none))
      (monomial a 1))

end

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

/-- 对 T 作用后的高次幂取权至多为 θ−1 的导数，取这些导数的线性张成。 -/
def weightedDerivativeSpan {ι : Type} (T : MatCoeffCarrier K n ι →ₗ[K] MatCoeffCarrier K n ι) (θ a : ℕ) (P : MatCoeffCarrier K n ι) : Submodule K (MatCoeffCarrier K n ι) :=
  Submodule.span K {x | ∃ I : ProjH fun _ : ι => n, idlEqP p 1 I ≤ (θ : ℝ) - 1 ∧ x = D p K I (T (P ^ (a + θ)))}

variable {α β : Type} (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

/-- 规定 T 对原变量的线性、单位元的像、加权次数增长及清除分母后的子模条件。 -/
structure DenominatorClearingMapSpec (T : MatCoeffCarrier K n (α ⊕ β) →ₗ[K] MatCoeffCarrier K n (α ⊕ β)) (c θ : ℕ) : Prop where
  pull : ∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A
  one : T 1 = aevalEqInl p K n (β := β) den ^ (n * θ)
  deg : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ smDep p _ K τ γ →
    T A ∈ smDep p _ K τ (γ + t₀ * ((n * c + c + 1) * θ : ℕ))
  maxIdealId : ∀ (b : ℕ) A, θ ≤ b → A ∈ smDep p _ K 1 b → EvalCond p K n den num A →
    aevalEqInl p K n (β := β) den ^ (n * (b - θ)) * T A ∈ maxIdealId p K n θ b (rel p K n den num) * smDep p _ K 1 (b + n * c * b : ℕ)
end

/-- 以两倍的额外坐标数加一给出截断参数。 -/
def derivativeTruncationOrder (s n : ℕ) : ℕ := 2 * s * (n - 1) + 1

/-- 将 (a+θ)(k+1) 乘以截断长度和参数 θ。 -/
def arithmeticSubmodMatrix_14 (n k θ a : ℕ) : ℕ := n * ((a + θ) * (k + 1)) * θ

/-- 把导数及清除分母产生的各项次数增长相加。 -/
def clearedDerivativeDegreeBound (n k θ a : ℕ) : ℕ :=
  (k + 2) * ((a + θ) * (k + 1) * (n * k + 1)) + a + (a + θ) * k + (n * k + k + 2) * θ

/-- 以 (k+1)² 统一表示规模因子，再乘以 (n+1)θ 和 a+θ。 -/
def arithmeticSubmodMatrix_17 (n k θ a : ℕ) : ℕ := (n + 1) * ((a + θ) * (k * k + 2 * k + 1)) * θ

/-- 以 2nk+2 与 k+2 放大含 (k+1)² 的次数界。 -/
def arithmeticSubmodMatrix_16 (n k θ a : ℕ) : ℕ := (k + 2) * (2 * n * k + 2) * ((a + θ) * (k * k + 2 * k + 1))

/-- 合并 (a+θ)k 与依赖截断长度的附加项。 -/
def transformedPowerDegreeBound (n k θ a : ℕ) : ℕ := (a + θ) * k + (n * k + k + 1) * θ

/-- 对充分大的特征，要求从非零齐次关系的导数理想获得普通齐次式，并限制其次数。 -/
def PrimeCharPCond_46 (S N₁ κ : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : psIdl K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ smDep2 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ grpOver p dep K h ∈ idealDep p (2 * S) Q

end Arithmetic.submoduleMatrix.ConstSaturation
end
end

section -- P.M48956
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux

section Inverse
variable {p : ℕ} [Fact p.Prime]

/-- 将交错几何和乘以 t+y，中间项相消后仅余两个 n 次幂之差。 -/
theorem mulAlternatingGeometricSum {A : Type*} [CommRing A] (t y : A) (n : ℕ) :
    (t + y) * ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i = t ^ n - (-y) ^ n := by
  have h := geom_sum₂_mul (-y) t n
  have e : ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i =
      ∑ i ∈ Finset.range n, (-y) ^ i * t ^ (n - 1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [neg_pow]; ring
  rw [e]
  linear_combination (-1 : A) * h

/-- 将 t 取为零层的泰希米勒代表元，y 取为剩余部分，得到维特向量乘积公式。 -/
theorem mulTeichmullerGeometricSum {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    D * teichmullerGeometricSum n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := mulAlternatingGeometricSum (WittVector.teichmuller p (D.coeff 0))
    (D - WittVector.teichmuller p (D.coeff 0)) n
  have e : WittVector.teichmuller p (D.coeff 0) + (D - WittVector.teichmuller p (D.coeff 0)) = D := by abel
  rw [e] at h
  exact h

/-- 剩余部分的第零层为零，其 n 次幂在前 n 层均为零。 -/
theorem teichmullerRemainderPowCoeffZero {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) {j : ℕ}
    (hj : j < n) : ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n).coeff j = 0 := by
  have h1 : WVD.ToSum.Z 1 (-(D - WittVector.teichmuller p (D.coeff 0))) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    show WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
    rw [map_neg, map_sub]
    show -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]
  have hpowA : ∀ m : ℕ, WVD.ToSum.Z m ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ m) := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih => rw [pow_succ]; exact WVD.ToSum.Z.mul ih h1
  exact hpowA n j hj

/-- 截断后余项消失，乘积只留下泰希米勒代表元的 n 次幂。 -/
theorem truncateMulTeichmullerGeometricSum {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * teichmullerGeometricSum n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) =
      WittVector.truncate n (0 : WittVector p S) :=
    DepVec.wittIffCoeff.2 fun j hj => by
      rw [WittVector.zero_coeff]; exact teichmullerRemainderPowCoeffZero n D hj
  rw [mulTeichmullerGeometricSum, map_sub, hz, map_zero, sub_zero]

/-- 几何和由环运算和泰希米勒映射构成，故与系数变换相容。 -/
theorem mapTeichmullerGeometricSum {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ) (D : WittVector p S) :
    WittVector.map f (teichmullerGeometricSum n D) = teichmullerGeometricSum n (WittVector.map f D) := by
  simp only [teichmullerGeometricSum, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]

/-- 第 m 层以下的截断相同时，几何和的相应截断也相同。 -/
theorem truncateTeichmullerGeometricSumCongr {S : Type} [CommRing S] {m : ℕ} (hm : 0 < m) (n : ℕ) {D D' : WittVector p S}
    (h : WittVector.truncate m D = WittVector.truncate m D') :
    WittVector.truncate m (teichmullerGeometricSum n D) = WittVector.truncate m (teichmullerGeometricSum n D') := by
  have h0 : D.coeff 0 = D'.coeff 0 := DepVec.wittIffCoeff.1 h 0 hm
  simp only [teichmullerGeometricSum, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, h, h0]

/-- 几何和每项一共含 n−1 个因子，因此其分次参数为 n−1。 -/
theorem teichmullerGeometricSumGraded {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : WVD.AnalyticAtH Φ 1 m D) : WVD.AnalyticAtH Φ ((n : ℤ) - 1) m (teichmullerGeometricSum n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : WVD.AnalyticAtH Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := WVD.AnalyticAtH.lamVec h0
  have hs : WVD.AnalyticAtH Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.exAlgClos
  have hneg : WVD.AnalyticAtH Φ 0 m (-1 : WittVector p S) := (WVD.AnalyticAtH.ackMem (Φ := Φ) (m := m)).exAlgClos
  refine WVD.AnalyticAtH.mprA fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).ofeqA (by omega)

end Inverse

section Grading
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

/-- 用整数表示各层的权 p^j。 -/
def wittLayerWeightInt {ι : Type} (dep : ι → ℕ) (v : inrE dep) : ℤ := (p : ℤ) ^ v.1.2

/-- 同一整数权的齐次多项式构成加法子群，乘法使权相加。 -/
def wittWeightGrading {ι : Type} (dep : ι → ℕ) : WVD.MulSubgroups (psIdl K dep) where
  F γ := (weightedHomogeneousSubmodule K (wittLayerWeightInt p dep) γ).toAddSubgroup
  one := show IsWeightedHomogeneous (wittLayerWeightInt p dep) (1 : psIdl K dep) 0 from isWeightedHomogeneous_one K _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from IsWeightedHomogeneous.mul ha hb

/-- 将加法子群的归属改写成加权齐次性。 -/
theorem memWittGradingIffWeightedHomogeneous {ι : Type} (dep : ι → ℕ) {P : psIdl K dep} {γ : ℤ} :
    P ∈ (wittWeightGrading p K dep).F γ ↔ IsWeightedHomogeneous (wittLayerWeightInt p dep) P γ := Iff.rfl

/-- 标量乘法保持给定权的齐次性。 -/
theorem smulMemWittGrading {ι : Type} (dep : ι → ℕ) {γ : ℤ} (c : K) {P : psIdl K dep}
    (h : P ∈ (wittWeightGrading p K dep).F γ) : c • P ∈ (wittWeightGrading p K dep).F γ :=
  Submodule.smul_mem (weightedHomogeneousSubmodule K (wittLayerWeightInt p dep) γ) c h

/-- 将自然数计算的总权转为整数，得到相同的加权和。 -/
theorem wittWeightIntCast {ι : Type} {dep : ι → ℕ} (a : ProjH dep) :
    Finsupp.weight (wittLayerWeightInt p dep) a = (depAux_2 p a : ℤ) := by
  rw [depAux_2, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [wittLayerWeightInt]

/-- 通用变量在每层的权恰好是基础权一乘以该层因子。 -/
theorem depAevalEq {ι : Type} (dep : ι → ℕ) (l : ι) (m : ℕ) :
    WVD.AnalyticAtH (wittWeightGrading p K dep) 1 m (aevalId p dep K l) := fun j _ => by
  by_cases h : j < dep l
  · rw [DepVec.aevalIdL h, one_mul]
    exact (memWittGradingIffWeightedHomogeneous p K dep).2 (isWeightedHomogeneous_X K _ _)
  · have h0 : (aevalId p dep K l).coeff j = 0 := by simp [aevalId, WittVector.coeff_mk, h]
    rw [h0]; exact zero_mem _

end Grading

section ConeClosedBallCondition
variable {S : Type} [CommRing S]

/-- 对指数归纳，幂的分次为原分次的相应倍数。 -/
theorem powMemGradedPiece (Φ : WVD.MulSubgroups S) {x : S} {γ : ℤ} (hx : x ∈ Φ.F γ) (e : ℕ) : x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    have h := Φ.mul ih hx
    rwa [show (e : ℤ) * γ + γ = ((e + 1 : ℕ) : ℤ) * γ by push_cast; ring] at h

/-- 有限个幂相乘时按各自指数累加分次。 -/
theorem prodPowersMemGradedPiece (Φ : WVD.MulSubgroups S) {σ : Type*} (s : Finset σ) (f : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ i ∈ s, f i ∈ Φ.F (γ i)) : ∏ i ∈ s, f i ^ e i ∈ Φ.F (∑ i ∈ s, (e i : ℤ) * γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (powMemGradedPiece Φ (h i (Finset.mem_insert_self _ _)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end ConeClosedBallCondition

section MvPolynomialAlgebraicIndependent
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

/-- 将维特向量代入单项式后，得到各因子分次乘以单项式指数再求和的结果。 -/
theorem depMemFinsupp {κ : Type} {dep : κ → ℕ} {S : Type} [CommRing S] [Algebra K S] (Φ : WVD.MulSubgroups S) {γ : ℤ}
    (z : Pt p κ S) (hz : ∀ l j, (z l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ j)) (a : ProjH dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (γ * depAux_2 p a) := by
  have hprodA := prodPowersMemGradedPiece Φ a.support (fun v : inrE dep => (z v.1.1).coeff v.1.2) a
    (fun v => γ * (p : ℤ) ^ v.1.2) (fun v _ => hz _ _)
  have e : γ * (depAux_2 p a : ℤ) = ∑ v ∈ a.support, (a v : ℤ) * (γ * (p : ℤ) ^ v.1.2) := by
    rw [depAux_2, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [smul_eq_mul, Nat.cast_mul, Nat.cast_pow]; ring
  rw [e]
  show aeval (fun v : inrE dep => (z v.1.1).coeff v.1.2) (monomial a 1) ∈ _
  rw [aeval_monomial, map_one, one_mul]
  exact hprodA

/-- 所有输入同时乘以泰希米勒代表元时，可提出单项式整数权所指定的幂。 -/
theorem monomialEvalTeichmullerScale {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (c : S)
    (y : Pt p ι S) (a : ProjH dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ depAux_2 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WVD.wittEqCoeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [depAux_2, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

variable {n : ℕ}

/-- 在统一截断长度 n 下，将整数权乘以 p/p^n 得到归一化权。 -/
theorem sum14 {ι : Type} (a : ProjH fun _ : ι => n) :
    idlEqP p 1 a = (depAux_2 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [idlEqP, depAux_2, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [natBd, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

/-- 归一化权不超过 k 时，整数权至多为 p^(n−1)k。 -/
theorem integerWeightLeOfNormalizedWeightLe {ι : Type} (hn : 0 < n) {a : ProjH fun _ : ι => n} {k : ℕ} (h : idlEqP p 1 a ≤ k) :
    depAux_2 p a ≤ p ^ (n - 1) * k := by
  rw [sum14] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp0 : (p : ℝ) ≠ 0 := hp.ne'
  simp only [Nat.add_sub_cancel]
  have e : (depAux_2 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) = (depAux_2 p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]; field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (depAux_2 p a : ℝ) ≤ (p : ℝ) ^ m * k)

/-- 从固定整数权推出归一化权下的齐次性。 -/
theorem normalizedHomogeneityOfIntegerWeight {ι : Type} {P : MatCoeffCarrier K n ι} {W : ℕ}
    (hP : P ∈ (wittWeightGrading p K (fun _ : ι => n)).F (W : ℤ)) :
    P ∈ smDep2 p _ K 1 ((W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport K {a | idlEqP p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  have hw : Finsupp.weight (wittLayerWeightInt p _) a = (W : ℤ) := (memWittGradingIffWeightedHomogeneous p K _).1 hP (mem_support_iff.1 ha)
  rw [wittWeightIntCast] at hw
  have hW : depAux_2 p a = W := by exact_mod_cast hw
  show idlEqP p 1 a = _
  rw [sum14, hW]

/-- 归一化后，补足的整数权 np^(n−1)k 恰好变成 nk。 -/
theorem normalizedHomogenizationWeight (hn : 0 < n) (k : ℕ) :
    ((n * (p ^ (n - 1) * k) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = ((n * k : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

end MvPolynomialAlgebraicIndependent

section Clear
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

/-- 对每个单项式补齐相同的整数权，再用分次子群对加法封闭。 -/
theorem wittHomogenizationHomogeneous {ζ : Type} (k : ℕ) (R : MatCoeffCarrier K n ζ) (hn : 0 < n) (hR : R ∈ smDep p _ K 1 k) :
    wittHomogenization p K n k R ∈ (wittWeightGrading p K (fun _ : Option ζ => n)).F ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
  have hR' : R ∈ restrictSupport K {a | idlEqP p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hz : ∀ (w : ζ) (j : ℕ), (aevalId p (fun _ : Option ζ => n) K (some w) *
      teichmullerGeometricSum n (aevalId p (fun _ : Option ζ => n) K none)).coeff j ∈
        (wittWeightGrading p K (fun _ : Option ζ => n)).F ((n : ℤ) * (p : ℤ) ^ j) := by
    intro w j
    have h := ((depAevalEq p K (fun _ : Option ζ => n) (some w) j).mul
      (teichmullerGeometricSumGraded n (depAevalEq p K (fun _ : Option ζ => n) none j))) j le_rfl
    rwa [show (1 : ℤ) + ((n : ℤ) - 1) = n by ring] at h
  have h0 : (aevalId p (fun _ : Option ζ => n) K none).coeff 0 ∈ (wittWeightGrading p K (fun _ : Option ζ => n)).F 1 := by
    simpa using depAevalEq p K (fun _ : Option ζ => n) none 0 0 le_rfl
  refine AddSubgroup.sum_mem _ fun a ha => smulMemWittGrading p K _ _ ?_
  have hL : depAux_2 p a ≤ p ^ (n - 1) * k := integerWeightLeOfNormalizedWeightLe p hn (hR' ha)
  have hm := depMemFinsupp p K (wittWeightGrading p K (fun _ : Option ζ => n))
    (fun w => aevalId p (fun _ : Option ζ => n) K (some w) * teichmullerGeometricSum n (aevalId p (fun _ : Option ζ => n) K none)) hz a
  have h := (wittWeightGrading p K (fun _ : Option ζ => n)).mul (powMemGradedPiece _ h0 (n * (p ^ (n - 1) * k - depAux_2 p a))) hm
  have e : ((n * (p ^ (n - 1) * k - depAux_2 p a) : ℕ) : ℤ) * 1 + (n : ℤ) * (depAux_2 p a : ℤ) =
      ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
    rw [mul_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hL]
  rwa [e] at h

/-- 给原变量同时乘上新增变量后求值，齐次化结果等于原值乘以固定的零层幂次。 -/
theorem evalWittHomogenization {ζ : Type} (k : ℕ) (R : MatCoeffCarrier K n ζ) (hn : 0 < n) (hR : R ∈ smDep p _ K 1 k)
    (S : Type) [CommRing S] [CharP S p] [Algebra K S] (x : Pt p (Option ζ) S) (y : Pt p ζ S)
    (hxy : ∀ w, x (some w) = x none * y w) :
    ev K _ x (wittHomogenization p K n k R) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  have hR' : R ∈ restrictSupport K {a | idlEqP p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hu : ∀ l, WittVector.truncate n (WittVector.map (ev K (fun _ : Option ζ => n) x : MatCoeffCarrier K n (Option ζ) →+* S)
      (aevalId p (fun _ : Option ζ => n) K l)) = WittVector.truncate n (x l) := fun l =>
    wittVecE2 (K := K) (dep := fun _ : Option ζ => n) x l
  have hd0Aux : ev K _ x ((aevalId p (fun _ : Option ζ => n) K none).coeff 0) = (x none).coeff 0 := by
    have h := DepVec.wittIffCoeff.1 (hu none) 0 hn
    simpa only [WittVector.map_coeff, AlgHom.coe_toRingHom, RingHom.coe_coe] using h
  have hz : ∀ w : ζ, WittVector.truncate n (Pt.map (ev K (fun _ : Option ζ => n) x : MatCoeffCarrier K n (Option ζ) →+* S)
      (fun w => aevalId p (fun _ : Option ζ => n) K (some w) * teichmullerGeometricSum n (aevalId p (fun _ : Option ζ => n) K none)) w) =
        WittVector.truncate n (WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) := by
    intro w
    show WittVector.truncate n (WittVector.map _ (_ * _)) = _
    rw [map_mul, mapTeichmullerGeometricSum, map_mul, hu, truncateTeichmullerGeometricSumCongr hn n (hu none), ← map_mul, hxy,
      show x none * y w * teichmullerGeometricSum n (x none) = y w * (x none * teichmullerGeometricSum n (x none)) by ring, map_mul,
      truncateMulTeichmullerGeometricSum, ← map_mul, ← map_pow, mul_comm]
  have hmono : ∀ a : ProjH fun _ : ζ => n, ev K _ x (ev K _ (fun w => aevalId p (fun _ : Option ζ => n) K (some w) *
      teichmullerGeometricSum n (aevalId p (fun _ : Option ζ => n) K none)) (monomial a 1)) =
        (x none).coeff 0 ^ (n * depAux_2 p a) * ev K _ y (monomial a 1) := by
    intro a
    rw [sfE, evalId5L (z := Pt.map (ev K (fun _ : Option ζ => n) x : MatCoeffCarrier K n (Option ζ) →+* S) (fun w => aevalId p (fun _ : Option ζ => n) K
      (some w) * teichmullerGeometricSum n (aevalId p (fun _ : Option ζ => n) K none)))
      (z' := fun w => WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) hz,
      monomialEvalTeichmullerScale, ← pow_mul]
  rw [wittHomogenization, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hL : depAux_2 p a ≤ p ^ (n - 1) * k := integerWeightLeOfNormalizedWeightLe p hn (hR' ha)
  have e : n * (p ^ (n - 1) * k - depAux_2 p a) + n * depAux_2 p a = p ^ (n - 1) * (n * k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hL]; ring
  rw [map_smul, map_mul, map_pow, hd0Aux, hmono a,
    show monomial a (R.coeff a) = R.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm, ← mul_assoc, ← pow_add, e, ← pow_mul]

/-- 在分式域上特化新变量，利用原多项式环嵌入分式域的单射性排除齐次化结果为零。 -/
theorem wittHomogenizationNeZero {ζ : Type} (k : ℕ) (R : MatCoeffCarrier K n ζ) (hn : 0 < n) (hR : R ∈ smDep p _ K 1 k) (h0 : R ≠ 0) :
    wittHomogenization p K n k R ≠ 0 := by
  intro hc
  letI : Algebra K (FractionRing (MatCoeffCarrier K n ζ)) :=
    ((algebraMap (MatCoeffCarrier K n ζ) (FractionRing (MatCoeffCarrier K n ζ))).comp (algebraMap K (MatCoeffCarrier K n ζ))).toAlgebra
  haveI : CharP (FractionRing (MatCoeffCarrier K n ζ)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (MatCoeffCarrier K n ζ))).injective p
  let φ : MatCoeffCarrier K n ζ →ₐ[K] FractionRing (MatCoeffCarrier K n ζ) :=
    { algebraMap (MatCoeffCarrier K n ζ) (FractionRing (MatCoeffCarrier K n ζ)) with commutes' := fun _ => rfl }
  have h := evalWittHomogenization p K n k R hn hR (FractionRing (MatCoeffCarrier K n ζ))
    (fun o => o.elim 1 (Pt.map (φ : MatCoeffCarrier K n ζ →+* FractionRing (MatCoeffCarrier K n ζ)) (aevalId p _ K)))
    (Pt.map (φ : MatCoeffCarrier K n ζ →+* FractionRing (MatCoeffCarrier K n ζ)) (aevalId p _ K)) (fun w => (one_mul _).symm)
  rw [hc, map_zero, ← sfE, depEqQ] at h
  simp only [Option.elim, WittVector.one_coeff_zero, one_pow, one_mul] at h
  have h' : algebraMap (MatCoeffCarrier K n ζ) (FractionRing (MatCoeffCarrier K n ζ)) R =
      algebraMap (MatCoeffCarrier K n ζ) (FractionRing (MatCoeffCarrier K n ζ)) 0 := by
    rw [map_zero]; exact h.symm
  exact h0 (IsFractionRing.injective _ _ h')

end Clear

/-- 合并齐次权、换元求值公式与非零性，完成清除分母所用的齐次化构造。 -/
theorem clear : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), Arithmetic.submoduleMatrix.RationalPointAux.AvoidsCenters p K n := by
  intro p _ K _ _ n
  unfold Arithmetic.submoduleMatrix.RationalPointAux.AvoidsCenters
  intro ζ _ k R hn hR
  refine ⟨wittHomogenization p K n k R, ?_, wittHomogenizationNeZero p K n k R hn hR, ?_⟩
  · have h := normalizedHomogeneityOfIntegerWeight p K (wittHomogenizationHomogeneous p K n k R hn hR)
    rwa [normalizedHomogenizationWeight p hn] at h
  · intro S _ _ x y _ hxy
    haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    exact evalWittHomogenization p K n k R hn hR S x y hxy

end Arithmetic.submoduleMatrix.ConstSaturation
end
end

section -- P.M20604
open Polynomial

namespace Arithmetic.submoduleMatrix.ExplicitInequalities.Loc

/-- 若零层的根处导数可逆，则要求将它提升为使前 n 个维特分量为零的根。 -/
def WittSimpleRootLiftExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (g : (WittVector p S)[X]) (a : S),
    (g.map WittVector.constantCoeff).eval a = 0 → IsUnit ((derivative (g.map WittVector.constantCoeff)).eval a) →
    ∃ Θ : WittVector p S, Θ.coeff 0 = a ∧ ∀ j < n, (g.eval Θ).coeff j = 0

/-- 有相同零层值的两个提升在前 n 层必须逐项相同。 -/
def WittSimpleRootLiftUnique : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (g : (WittVector p S)[X]) (a : S)
    (Θ carrierA : WittVector p S), IsUnit ((derivative (g.map WittVector.constantCoeff)).eval a) →
    Θ.coeff 0 = a → carrierA.coeff 0 = a → (∀ j < n, (g.eval Θ).coeff j = 0) → (∀ j < n, (g.eval carrierA).coeff j = 0) →
    ∀ j < n, Θ.coeff j = carrierA.coeff j

/-- 首一多项式的单根提升可用零层根、导数的逆及系数分量表示。第 j 层的总次数至多为 (2r+2)^(j+1)p^j。 -/
def WittRootLiftPolynomialFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (r n : ℕ), ∃ P : ℕ → MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p),
    (∀ j, (P j).totalDegree ≤ (2 * r + 2) ^ (j + 1) * p ^ j) ∧
    ∀ (S : Type) [CommRing S] [Algebra (ZMod p) S] (g : (WittVector p S)[X]) (a u : S) (Θ : WittVector p S),
      g.Monic → g.natDegree = r → u * (derivative (g.map WittVector.constantCoeff)).eval a = 1 → Θ.coeff 0 = a →
      (∀ j < n, (g.eval Θ).coeff j = 0) →
      ∀ j < n, Θ.coeff j = MvPolynomial.aeval (fun o : Option (Option (Fin r × Fin n)) =>
        o.elim u fun o' => o'.elim a fun li => (g.coeff li.1).coeff li.2) (P j)

end Arithmetic.submoduleMatrix.ExplicitInequalities.Loc
end

section -- P.M79885
open Polynomial

namespace Arithmetic.submoduleMatrix.ExplicitInequalities.Loc

section wittPolyAux

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

/-- 迭代 j 次移位，使前 j 个分量为零，其余分量从原向量顺移而来。 -/
theorem iterateVerschiebungCoeff (c : WittVector p S) (j i : ℕ) :
    ((WittVector.verschiebung)^[j] c).coeff i = if j ≤ i then c.coeff (i - j) else 0 := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => simp [WittVector.verschiebung_coeff_zero]
    | succ i =>
      rw [WittVector.verschiebung_coeff_succ, ih]
      by_cases h : j ≤ i
      · rw [ite_eq_left h, ite_eq_left (by omega), Nat.add_sub_add_right]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- 泰希米勒代表元的零层取给定值，其余各层均为零。 -/
theorem teichmullerCoeffByIndex (t : S) (i : ℕ) :
    (WittVector.teichmuller p t).coeff i = if i = 0 then t else 0 := by
  cases i with
  | zero => simp [WittVector.teichmuller_coeff_zero]
  | succ i => simp [WittVector.teichmuller_coeff_pos p t (i + 1) (Nat.succ_pos i)]

/-- 逐个比较零到 j 层，即可得到截断向量相等。 -/
theorem truncateSuccEqOfCoeffEq {x y : WittVector p S} {j : ℕ} (h : ∀ i ≤ j, x.coeff i = y.coeff i) :
    WittVector.truncate (j + 1) x = WittVector.truncate (j + 1) y := by
  apply TruncatedWittVector.ext
  intro i
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  exact h i (Nat.lt_succ_iff.mp i.2)

/-- 从截断相等读出第 j 层系数相同。 -/
theorem coeffEqOfTruncateSuccEq {x y : WittVector p S} {j : ℕ}
    (h : WittVector.truncate (j + 1) x = WittVector.truncate (j + 1) y) : x.coeff j = y.coeff j := by
  have h' := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) h
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h'

/-- 多项式求值的第 j 层只取决于输入的零到 j 层。 -/
theorem evalCoeffCongrThroughIndex (g : (WittVector p S)[X]) {x y : WittVector p S} {j : ℕ}
    (h : ∀ i ≤ j, x.coeff i = y.coeff i) : (g.eval x).coeff j = (g.eval y).coeff j := by
  apply coeffEqOfTruncateSuccEq
  rw [← eval₂_at_apply, ← eval₂_at_apply, truncateSuccEqOfCoeffEq h]

/-- 给低于 j 层的截断补上第 j 层。两部分支撑不交，可以逐层相加。 -/
theorem coeffAppendTeichmullerDigit (x : WittVector p S) (t : S) (j i : ℕ) :
    (WittVector.mk p (fun k => if k < j then x.coeff k else 0) +
        (WittVector.verschiebung)^[j] (WittVector.teichmuller p t)).coeff i =
      if i < j then x.coeff i else if i = j then t else 0 := by
  rw [WittVector.coeff_add_of_disjoint]
  · rw [iterateVerschiebungCoeff, teichmullerCoeffByIndex, WittVector.coeff_mk]
    by_cases h : i < j
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (by omega), zero_add]
      by_cases h' : i = j
      · rw [ite_eq_left (by omega), ite_eq_left h']
      · rw [ite_eq_right (by omega), ite_eq_right h']
  · intro k
    rw [iterateVerschiebungCoeff, WittVector.coeff_mk]
    by_cases h : k < j
    · exact Or.inr (ite_eq_right (by omega))
    · exact Or.inl (ite_eq_right h)

/-- 加上移位 j 次的向量，第 j 层恰好增加该向量原来的首项。 -/
theorem coeffAddIteratedVerschiebung (x c : WittVector p S) (j : ℕ) :
    (x + (WittVector.verschiebung)^[j] c).coeff j = x.coeff j + c.coeff 0 := by
  set y := WittVector.mk p (fun k => if k < j then x.coeff k else 0)
  set V := (WittVector.verschiebung : WittVector p S →+ WittVector p S)
  have hx : WittVector.truncate (j + 1) x =
      WittVector.truncate (j + 1) (y + V^[j] (WittVector.teichmuller p (x.coeff j))) := by
    apply truncateSuccEqOfCoeffEq
    intro i hi
    rw [coeffAppendTeichmullerDigit]
    by_cases h : i < j
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_left (by omega), show i = j by omega]
  have hV : ∀ c : WittVector p S, WittVector.truncate (j + 1) (V^[j] c) =
      WittVector.truncate (j + 1) (V^[j] (WittVector.teichmuller p (c.coeff 0))) := by
    intro c
    apply truncateSuccEqOfCoeffEq
    intro i hi
    rw [iterateVerschiebungCoeff, iterateVerschiebungCoeff]
    by_cases h : j ≤ i
    · rw [ite_eq_left h, ite_eq_left h, show i - j = 0 by omega, WittVector.teichmuller_coeff_zero]
    · rw [ite_eq_right h, ite_eq_right h]
  have hs : WittVector.truncate (j + 1) (V^[j] (WittVector.teichmuller p (x.coeff j) +
      WittVector.teichmuller p (c.coeff 0))) =
      WittVector.truncate (j + 1) (V^[j] (WittVector.teichmuller p (x.coeff j + c.coeff 0))) := by
    rw [hV, WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  have htrAux : WittVector.truncate (j + 1) (x + V^[j] c) =
      WittVector.truncate (j + 1) (y + V^[j] (WittVector.teichmuller p (x.coeff j + c.coeff 0))) := by
    rw [map_add, hx, hV c, map_add, add_assoc, ← map_add (WittVector.truncate (j + 1)),
      ← iterate_map_add, hs, ← map_add]
  rw [coeffEqOfTruncateSuccEq htrAux, coeffAppendTeichmullerDigit, ite_eq_right (lt_irrefl j), ite_eq_left rfl]

/-- 将乘子移到 j 次移位算子内时，对它作 j 次弗罗贝尼乌斯变换。 -/
theorem mulIteratedVerschiebung (x w : WittVector p S) (j : ℕ) :
    (WittVector.verschiebung)^[j] x * w =
      (WittVector.verschiebung)^[j] (x * (WittVector.frobenius)^[j] w) := by
  induction j generalizing x w with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← WittVector.verschiebung_mul_frobenius, ih,
      ← Function.iterate_succ_apply (⇑WittVector.frobenius), Function.iterate_succ_apply' (⇑WittVector.verschiebung)]

/-- 在首个坐标上迭代 j 次弗罗贝尼乌斯就是取 p^j 次幂。 -/
theorem iterateFrobeniusCoeffZero [CharP S p] (w : WittVector p S) (j : ℕ) :
    ((WittVector.frobenius)^[j] w).coeff 0 = w.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

/-- 第 j 层的新系数在线性项中出现，其乘子是零层导数的 p^j 次幂。因此单根条件允许逐层解出新系数。 -/
theorem evalCoeffViaDerivative [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ} (hj : 0 < j) :
    (g.eval θ).coeff j = (g.eval (WittVector.mk p fun i => if i < j then θ.coeff i else 0)).coeff j +
      θ.coeff j * ((derivative (g.map WittVector.constantCoeff)).eval (θ.coeff 0)) ^ p ^ j := by
  set y := WittVector.mk p fun i => if i < j then θ.coeff i else 0 with hy
  set h := (WittVector.verschiebung)^[j] (WittVector.teichmuller p (θ.coeff j)) with hh
  have h1 : (g.eval θ).coeff j = (g.eval (y + h)).coeff j := by
    apply evalCoeffCongrThroughIndex
    intro i hi
    rw [hy, hh, coeffAppendTeichmullerDigit]
    by_cases hij : i < j
    · rw [ite_eq_left hij]
    · rw [ite_eq_right hij, ite_eq_left (by omega), show i = j by omega]
  obtain ⟨k, hk⟩ := binomExpansion g y h
  have hV : (derivative g).eval y * h + k * h ^ 2 = (WittVector.verschiebung)^[j]
      (WittVector.teichmuller p (θ.coeff j) * (WittVector.frobenius)^[j] ((derivative g).eval y) +
        WittVector.teichmuller p (θ.coeff j) * (WittVector.frobenius)^[j] (h * k)) := by
    rw [iterate_map_add, ← mulIteratedVerschiebung, ← mulIteratedVerschiebung]
    ring
  have listHeightLog : h.coeff 0 = 0 := by
    rw [hh, iterateVerschiebungCoeff, ite_eq_right (by omega)]
  have hd : ((derivative g).eval y).coeff 0 = (derivative (g.map WittVector.constantCoeff)).eval (θ.coeff 0) := by
    rw [← WittVector.constantCoeff_apply, ← eval₂_at_apply, derivative_map, eval_map,
      WittVector.constantCoeff_apply, hy, WittVector.coeff_mk, ite_eq_left hj]
  rw [h1, hk, add_assoc, hV, coeffAddIteratedVerschiebung, WittVector.add_coeff_zero,
    WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero,
    iterateFrobeniusCoeffZero, iterateFrobeniusCoeffZero, WittVector.mul_coeff_zero, listHeightLog, zero_mul, hd,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero, add_zero]

end wittPolyAux

section Weights

open MvPolynomial

variable (p : ℕ) [Fact p.Prime]

/-- 利用维特多项式与前面各层的齐次性，推得第 n 个分量的权为 ep^n。 -/
theorem weightedHomogeneousOfGhostComponents {σ : Type} (w : σ → ℕ) (e : ℕ)
    (F R : ℕ → MvPolynomial σ ℤ) (hF : ∀ n, bind₁ F (wittPolynomial p ℤ n) = R n)
    (hR : ∀ n, IsWeightedHomogeneous w (R n) (e * p ^ n)) (n : ℕ) :
    IsWeightedHomogeneous w (F n) (e * p ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hsum : bind₁ F (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ F), bind₁_X_right]
  rw [hF, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hsum
  have hlowAux : IsWeightedHomogeneous w (∑ i ∈ Finset.range n, MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i)) (e * p ^ n) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul ((ih i hi').pow (p ^ (n - i)))
    convert h using 1
    rw [zero_add, smul_eq_mul, mul_left_comm, ← pow_add, Nat.sub_add_cancel hi'.le]
  have heq : MvPolynomial.C ((p : ℤ) ^ n) * F n = R n - ∑ i ∈ Finset.range n, MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i) := by
    rw [hsum]
    ring
  have htop : MvPolynomial.C ((p : ℤ) ^ n) * F n ∈ weightedHomogeneousSubmodule ℤ w (e * p ^ n) := by
    rw [heq]
    exact Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule ℤ w _ _).mpr (hR n))
      ((mem_weightedHomogeneousSubmodule ℤ w _ _).mpr hlowAux)
  intro m hm
  apply (mem_weightedHomogeneousSubmodule ℤ w _ _).mp htop
  rw [MvPolynomial.coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm

/-- 对两组变量分别选取基础权 δ 与 ε，再按层号乘以 p 的幂。 -/
def arithmeticAllDegreesForm_10 (δ ε : ℕ) : Fin 2 × ℕ → ℕ := fun x => (if x.1 = 0 then δ else ε) * p ^ x.2

omit [Fact p.Prime] in
/-- 把维特多项式的变量放入指定的一组，计算换元后的齐次权。 -/
theorem wittPolynomialBlockHomogeneous (δ ε : ℕ) (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (arithmeticAllDegreesForm_10 p δ ε) (rename (Prod.mk b) (wittPolynomial p ℤ n))
      ((if b = 0 then δ else ε) * p ^ n) := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, rename_C, map_pow (rename (Prod.mk b)), rename_X]
  have h := (isWeightedHomogeneous_C (arithmeticAllDegreesForm_10 p δ ε) ((p : ℤ) ^ i)).mul
    ((isWeightedHomogeneous_X ℤ (arithmeticAllDegreesForm_10 p δ ε) (b, i)).pow (p ^ (n - i)))
  convert h using 1
  simp only [arithmeticAllDegreesForm_10]
  rw [zero_add, smul_eq_mul, mul_left_comm, ← pow_add, Nat.sub_add_cancel hi']

/-- 两个输入取相同基础权 δ 时，加法的第 n 层齐次权为 δp^n。 -/
theorem wittAdditionHomogeneous (δ n : ℕ) :
    IsWeightedHomogeneous (arithmeticAllDegreesForm_10 p δ δ) (WittVector.wittAdd p n) (δ * p ^ n) := by
  refine weightedHomogeneousOfGhostComponents p (arithmeticAllDegreesForm_10 p δ δ) δ (WittVector.wittAdd p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) + rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 + X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_add, bind₁_X_right, bind₁_X_right]
  · have h0 := wittPolynomialBlockHomogeneous p δ δ 0 n
    have h1 := wittPolynomialBlockHomogeneous p δ δ 1 n
    rw [ite_self] at h0 h1
    exact h0.add h1

/-- 乘法的第 n 层齐次权为 (δ+ε)p^n。 -/
theorem wittMultiplicationHomogeneous (δ ε n : ℕ) :
    IsWeightedHomogeneous (arithmeticAllDegreesForm_10 p δ ε) (WittVector.wittMul p n) ((δ + ε) * p ^ n) := by
  refine weightedHomogeneousOfGhostComponents p (arithmeticAllDegreesForm_10 p δ ε) (δ + ε) (WittVector.wittMul p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 * X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_mul, bind₁_X_right, bind₁_X_right]
  · have h0 := wittPolynomialBlockHomogeneous p δ ε 0 n
    have h1 := wittPolynomialBlockHomogeneous p δ ε 1 n
    rw [ite_eq_left rfl] at h0
    rw [ite_eq_right (by decide)] at h1
    rw [add_mul]
    exact h0.mul h1

/-- 逐个支撑单项式代入，再由有限和的总次数界估计整个多项式。 -/
theorem polynomialLeNatDegree {τ σ k : Type} [CommRing k] (F : MvPolynomial τ ℤ) (f : τ → MvPolynomial σ k)
    (w : τ → ℕ) {D : ℕ} (hF : IsWeightedHomogeneous w F D) (hf : ∀ v, (f v).totalDegree ≤ w v) :
    (aeval f F).totalDegree ≤ D := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [eq_intCast, ← map_intCast (C : k →+* MvPolynomial σ k), totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (f i ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i * w i :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))
    _ = D := by
        rw [← hF (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
        simp only [smul_eq_mul]

variable {p} {σ k : Type} [CommRing k]

/-- 用 δp^i 统一限制第 i 层坐标多项式的总次数。 -/
def WittCoeffDegreeBound (δ : ℕ) (x : WittVector p (MvPolynomial σ k)) : Prop := ∀ i, (x.coeff i).totalDegree ≤ δ * p ^ i

omit [Fact p.Prime] in
/-- 逐项放宽基础权 δ 仍满足同一形式的次数限制。 -/
theorem WittCoeffDegreeBound.mono {δ δ' : ℕ} {x : WittVector p (MvPolynomial σ k)} (h : WittCoeffDegreeBound δ x) (hδ : δ ≤ δ') :
    WittCoeffDegreeBound δ' x :=
  fun i => (h i).trans (Nat.mul_le_mul_right _ hδ)

/-- 两个输入满足同一个基础权界时，和仍满足此界。 -/
theorem WittCoeffDegreeBound.add {δ : ℕ} {x y : WittVector p (MvPolynomial σ k)} (hx : WittCoeffDegreeBound δ x) (hy : WittCoeffDegreeBound δ y) :
    WittCoeffDegreeBound δ (x + y) := by
  intro i
  rw [WittVector.add_coeff]
  refine polynomialLeNatDegree _ _ (arithmeticAllDegreesForm_10 p δ δ) (wittAdditionHomogeneous p δ i) ?_
  rintro ⟨b, l⟩
  fin_cases b
  · simpa [arithmeticAllDegreesForm_10] using hx l
  · simpa [arithmeticAllDegreesForm_10] using hy l

/-- 两个输入相乘，所得向量的基础权至多为原基础权之和。 -/
theorem WittCoeffDegreeBound.mul {δ ε : ℕ} {x y : WittVector p (MvPolynomial σ k)} (hx : WittCoeffDegreeBound δ x) (hy : WittCoeffDegreeBound ε y) :
    WittCoeffDegreeBound (δ + ε) (x * y) := by
  intro i
  rw [WittVector.mul_coeff]
  refine polynomialLeNatDegree _ _ (arithmeticAllDegreesForm_10 p δ ε) (wittMultiplicationHomogeneous p δ ε i) ?_
  rintro ⟨b, l⟩
  fin_cases b
  · simpa [arithmeticAllDegreesForm_10] using hx l
  · simpa [arithmeticAllDegreesForm_10] using hy l

/-- 零向量的所有分量都是常数。 -/
theorem zeroWittCoeffDegreeBound : WittCoeffDegreeBound 0 (0 : WittVector p (MvPolynomial σ k)) := by
  intro i
  simp [WittVector.zero_coeff]

/-- 乘法单位元的各分量总次数为零。 -/
theorem oneWittCoeffDegreeBound : WittCoeffDegreeBound 0 (1 : WittVector p (MvPolynomial σ k)) := by
  intro i
  cases i with
  | zero => simp [WittVector.one_coeff_zero]
  | succ i => simp

/-- 归纳使用乘法估计，m 次幂对应 m 倍的基础权界。 -/
theorem WittCoeffDegreeBound.pow {δ : ℕ} {x : WittVector p (MvPolynomial σ k)} (hx : WittCoeffDegreeBound δ x) (m : ℕ) :
    WittCoeffDegreeBound (m * δ) (x ^ m) := by
  induction m with
  | zero => simpa using oneWittCoeffDegreeBound
  | succ m ih =>
    rw [pow_succ, add_mul, one_mul]
    exact ih.mul hx

/-- 利用加法的稳定性处理任意有限和。 -/
theorem sumWittCoeffDegreeBound {ι : Type} (s : Finset ι) (x : ι → WittVector p (MvPolynomial σ k)) {δ : ℕ}
    (hx : ∀ l ∈ s, WittCoeffDegreeBound δ (x l)) : WittCoeffDegreeBound δ (∑ l ∈ s, x l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zeroWittCoeffDegreeBound.mono (Nat.zero_le δ)
  | insert l s hl ih =>
    rw [Finset.sum_insert hl]
    exact (hx l (Finset.mem_insert_self l s)).add (ih fun l' hl' => hx l' (Finset.mem_insert_of_mem hl'))

end Weights

section Universal

variable (p : ℕ) [Fact p.Prime] (r n : ℕ)

/-- 以通用变量表示首一多项式中每个低次系数的前 n 层。 -/
noncomputable def universalWittCoeff (l : ℕ) : WittVector p (MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p)) :=
  WittVector.mk p fun i => if h : l < r ∧ i < n then MvPolynomial.X (some (some (⟨l, h.1⟩, ⟨i, h.2⟩))) else 0

/-- 把这些维特系数与首项 X^r 组合成通用首一多项式。 -/
noncomputable def universalMonicWittPolynomial : (WittVector p (MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p)))[X] :=
  X ^ r + ∑ l ∈ Finset.range r, C (universalWittCoeff p r n l) * X ^ l

/-- 从零层根开始递归。求值的下一层误差乘以导数逆元的相应幂，再取负即为修正项。 -/
noncomputable def rootLiftCoordPolynomial : ℕ → MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p)
  | 0 => MvPolynomial.X (some none)
  | j + 1 => -MvPolynomial.X none ^ p ^ (j + 1) *
      ((universalMonicWittPolynomial p r n).eval (WittVector.mk p fun i => if i < j + 1 then rootLiftCoordPolynomial i else 0)).coeff (j + 1)
termination_by j => j
decreasing_by all_goals assumption

/-- 将已经构造的低层多项式放入同一个维特向量，高层补零。 -/
noncomputable def truncatedUniversalRootLift (j : ℕ) : WittVector p (MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p)) :=
  WittVector.mk p fun i => if i < j then rootLiftCoordPolynomial p r n i else 0

/-- 把递归的下一项写成低层截断代入通用多项式后所得分量的倍数。 -/
theorem rootLiftCoordSucc (j : ℕ) :
    rootLiftCoordPolynomial p r n (j + 1) = -MvPolynomial.X none ^ p ^ (j + 1) *
      ((universalMonicWittPolynomial p r n).eval (truncatedUniversalRootLift p r n (j + 1))).coeff (j + 1) := by
  rw [rootLiftCoordPolynomial, truncatedUniversalRootLift]

/-- 每个通用系数的分量至多一次，故基础权取一即可。 -/
theorem universalWittCoeffDegreeBound (l : ℕ) : WittCoeffDegreeBound 1 (universalWittCoeff p r n l) := by
  intro i
  rw [universalWittCoeff, WittVector.coeff_mk]
  split_ifs
  · rw [MvPolynomial.totalDegree_X, one_mul]
    exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  · simp

/-- 若代入的维特向量具有基础权界 B，则 r 次通用多项式的求值具有界 rB+1。 -/
theorem universalMonicEvalDegreeBound {B : ℕ} {y : WittVector p (MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p))}
    (hy : WittCoeffDegreeBound B y) : WittCoeffDegreeBound (r * B + 1) ((universalMonicWittPolynomial p r n).eval y) := by
  rw [universalMonicWittPolynomial, eval_add, eval_pow, eval_X, eval_finsetSum]
  refine ((hy.pow r).mono (Nat.le_succ _)).add (sumWittCoeffDegreeBound _ _ fun l hl => ?_)
  rw [eval_mul, eval_C, eval_pow, eval_X]
  refine ((universalWittCoeffDegreeBound p r n l).mul (hy.pow l)).mono ?_
  have := Finset.mem_range.mp hl
  have : l * B ≤ r * B := Nat.mul_le_mul_right _ this.le
  omega

/-- 对递归层数归纳，得到总次数界 (2r+2)^(j+1)p^j。 -/
theorem rootLiftCoordDegreeBound (j : ℕ) : (rootLiftCoordPolynomial p r n j).totalDegree ≤ (2 * r + 2) ^ (j + 1) * p ^ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  cases j with
  | zero =>
    rw [rootLiftCoordPolynomial, MvPolynomial.totalDegree_X]
    simp
  | succ j =>
    set B := (2 * r + 2) ^ (j + 1) with hB
    have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
    have hT : WittCoeffDegreeBound B (truncatedUniversalRootLift p r n (j + 1)) := by
      intro i
      rw [truncatedUniversalRootLift, WittVector.coeff_mk]
      split_ifs with hi
      · refine (ih i hi).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
      · simp
    have hc := universalMonicEvalDegreeBound p r n hT (j + 1)
    rw [rootLiftCoordSucc, neg_mul, MvPolynomial.totalDegree_neg]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X_pow]
    have hkeyAux : r * B + 2 ≤ (2 * r + 2) * B := by nlinarith
    calc p ^ (j + 1) + (((universalMonicWittPolynomial p r n).eval (truncatedUniversalRootLift p r n (j + 1))).coeff (j + 1)).totalDegree
        ≤ p ^ (j + 1) + (r * B + 1) * p ^ (j + 1) := Nat.add_le_add_left hc _
      _ = (r * B + 2) * p ^ (j + 1) := by ring
      _ ≤ (2 * r + 2) * B * p ^ (j + 1) := Nat.mul_le_mul_right _ hkeyAux
      _ = (2 * r + 2) ^ (j + 1 + 1) * p ^ (j + 1) := by rw [hB, pow_succ]; ring

end Universal

section Lift

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

/-- 利用单根处导数可逆，逐层验证给定提升的分量等于通用公式的特化值。 -/
theorem rootLiftCoordSpecialization {S : Type} [CommRing S] [Algebra (ZMod p) S] [CharP S p]
    (g : (WittVector p S)[X]) (a u : S) (Θ : WittVector p S) (hg : g.Monic) (hr : g.natDegree = r)
    (hu : u * (derivative (g.map WittVector.constantCoeff)).eval a = 1) (ha : Θ.coeff 0 = a)
    (hvAux : ∀ j < n, (g.eval Θ).coeff j = 0) (j : ℕ) (hj : j < n) :
    Θ.coeff j = MvPolynomial.aeval (fun o : Option (Option (Fin r × Fin n)) =>
        o.elim u fun o' => o'.elim a fun li => (g.coeff li.1).coeff li.2) (rootLiftCoordPolynomial p r n j) := by
  set φ := MvPolynomial.aeval (R := ZMod p) (fun o : Option (Option (Fin r × Fin n)) =>
    o.elim u fun o' => o'.elim a fun li => (g.coeff li.1).coeff li.2) with hφ
  -- 对 j 作归纳，分别处理初始情形与归纳步骤。
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  cases j with
  | zero => simp [hφ, rootLiftCoordPolynomial, ha]
  | succ j =>
    set y := WittVector.mk p fun i => if i < j + 1 then Θ.coeff i else 0 with hy
    have hmapAux : WittVector.map φ.toRingHom (truncatedUniversalRootLift p r n (j + 1)) = y := by
      apply WittVector.ext
      intro i
      rw [WittVector.map_coeff, truncatedUniversalRootLift, WittVector.coeff_mk, hy, WittVector.coeff_mk]
      split_ifs with hi
      · exact (ih i hi (by omega)).symm
      · exact map_zero _
    have mat954 : ∀ l ∈ Finset.range r, WittVector.truncate (j + 2) (WittVector.map φ.toRingHom (universalWittCoeff p r n l)) =
        WittVector.truncate (j + 2) (g.coeff l) := by
      intro l hl
      apply truncateSuccEqOfCoeffEq
      intro i hi
      rw [WittVector.map_coeff, universalWittCoeff, WittVector.coeff_mk, dite_eq_left ⟨Finset.mem_range.mp hl, by omega⟩]
      simp [hφ]
    have hU : (universalMonicWittPolynomial p r n).map (WittVector.map φ.toRingHom) =
        X ^ r + ∑ l ∈ Finset.range r, C (WittVector.map φ.toRingHom (universalWittCoeff p r n l)) * X ^ l := by
      simp [universalMonicWittPolynomial, Polynomial.map_sum]
    have hgs := hg.as_sum
    rw [hr] at hgs
    have htrAux : WittVector.truncate (j + 2) (((universalMonicWittPolynomial p r n).map (WittVector.map φ.toRingHom)).eval y) =
        WittVector.truncate (j + 2) (g.eval y) := by
      rw [hU, hgs]
      simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, map_add, map_pow, map_sum, map_mul]
      congr 1
      exact Finset.sum_congr rfl fun l hl => by rw [mat954 l hl]
    have hG : φ (((universalMonicWittPolynomial p r n).eval (truncatedUniversalRootLift p r n (j + 1))).coeff (j + 1)) = (g.eval y).coeff (j + 1) := by
      change φ.toRingHom _ = _
      rw [← WittVector.map_coeff, ← eval₂_at_apply, hmapAux, ← eval_map]
      exact coeffEqOfTruncateSuccEq htrAux
    have polynomialPadicAlgCl_2 := evalCoeffViaDerivative g Θ (j := j + 1) (Nat.succ_pos j)
    rw [hvAux (j + 1) hj, ha] at polynomialPadicAlgCl_2
    have hq : u ^ p ^ (j + 1) * ((derivative (g.map WittVector.constantCoeff)).eval a) ^ p ^ (j + 1) = 1 := by
      rw [← mul_pow, hu, one_pow]
    rw [rootLiftCoordSucc, map_mul, map_neg, map_pow, hG]
    have hX : φ (MvPolynomial.X none) = u := by simp [hφ]
    rw [hX]
    linear_combination (-u ^ p ^ (j + 1)) * polynomialPadicAlgCl_2 - Θ.coeff (j + 1) * hq

end Lift

/-- 汇集通用表达式和次数界，完成单根提升的多项式表示。 -/
theorem wittRootLiftPolynomialFormula : WittRootLiftPolynomialFormula := by
  intro p _ r n
  refine ⟨rootLiftCoordPolynomial p r n, rootLiftCoordDegreeBound p r n, ?_⟩
  intro S _ _ g a u Θ hg hr hu ha hvAux j hj
  cases subsingleton_or_nontrivial S with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (ZMod p) S).injective p
    exact rootLiftCoordSpecialization g a u Θ hg hr hu ha hvAux j hj

end Arithmetic.submoduleMatrix.ExplicitInequalities.Loc
end

section -- P.M72587
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module
open APF.ResGeo (PFC)

/-- 指定两个权为一的坐标。要求它们在每个无穷位至少有一项足够大，并限制公共理想的范数。 -/
def UniformlyEncardCond.BinaryCoordinates {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ : Type} (c : UniformlyEncardCond F n k ι κ Φ Ψ)
    (x : Fin 2 → ι) : Prop := (∀ i, c.w (x i) = 1) ∧ 8 * logFinrank_4 n F ≤ c.θ ∧
  (∀ v : InfinitePlace F, Real.exp (c.θ - 5) ≤ max (v (c.z (x 0))) (v (c.z (x 1)))) ∧
  4 * Real.log (Ideal.absNorm (Ideal.span {c.z (x 0), c.z (x 1)})) ≤ finrank ℚ F * c.θ
/-- 对每个大素数，若存在次数至多 k 的非零齐次二元型满足消失条件，则 θ 严格小于次数对数的指定幂乘以 C(k)。 -/
def BinaryHeightBound (E n a : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype ι] [Fintype κ] [Fintype Φ] [Fintype Ψ] (k : ℕ)
    (c : UniformlyEncardCond F n k ι κ Φ Ψ) (x : Fin 2 → ι), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card Φ * (Fintype.card Ψ + 1) ≤ a → a ≤ k → c.BinaryCoordinates x →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ∃ (h : MvPolynomial (Fin 2) (PFC p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ k ∧
      grpOver p (fun _ : ι => n) (PFC p) (rename x h) ∈ Submodule.span (PFC p) {P | c.ClassesCond p P} * smDep p _ (PFC p) 1 k) →
    c.θ < C k * (1 + Real.log (finrank ℚ F)) ^ E
/-- 用规模 7a 的原估计导出规模 a 的二元型估计，并记录新系数函数。 -/
def BinaryHeightReduction : Prop := ∀ (E n a : ℕ) (B : ℕ → ℕ), 0 < E → 0 < n → 3 ≤ a → NumFieldCardCond_8 E n (7 * a) B →
  BinaryHeightBound E n a (arithmeticFlat B)

/-- 从直线束 a+jb 中选出各无穷位都足够大的元。取非零 M，使大整数倍 NM 可写成 a+jb 与 b 的线性组合且系数高度受控。 -/
def SmallLinearCombination : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b Δ : 𝓞 F) (θ : ℝ), Δ ≠ 0 → varLocalHeight a ≤ θ → varLocalHeight b ≤ θ →
  32 * (varLocalHeight Δ + Real.log (3 * finrankExp F)) ≤ θ → 320 ≤ θ → (∀ v : InfinitePlace F, Real.exp (θ - 5) ≤ max (v a) (v b)) →
  4 * Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * θ → ∃ (j : ℕ) (M : 𝓞 F), j ≤ 4 * finrank ℚ F ∧ M ≠ 0 ∧
    Δ ∣ M ∧ 3 * varLocalHeight M ≤ θ ∧ (∀ v : InfinitePlace F, Real.exp (θ - 9) ≤ finrank ℚ F * v ((a + j * b : 𝓞 F) : F)) ∧
    ∀ N : ℕ, Real.exp (3 * θ) ≤ N → ∃ s t : 𝓞 F, Δ ∣ s ∧ Δ ∣ t ∧ N * M = s * (a + j * b) + t * b ∧
      varLocalHeight s ≤ Real.log N - θ / 2 ∧ varLocalHeight t ≤ Real.log N - θ / 2
/-- 要求扩充变量时保留多项式关系、维特求值、权界与第一层消失条件。 -/
def ExtensionCompatibility : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k : ℕ) (ι ι' κ κ' : Type) (f : ι → ι') (g : κ → κ')
  (ρ : κ → MvPolynomial ι ℤ) (ρ' : κ' → MvPolynomial ι' ℤ) (u : ι) (u' : ℕ → ι') (e : ℕ → ℕ) (τ' : ι' → ℝ) (γ : ℕ → ℝ),
  (∀ i, ρ' (g i) = rename f (ρ i)) → u' 0 = f u → e 0 = 1 →
  let φ := ev (PFC p) (fun _ : ι => n) fun l => aevalId p (fun _ : ι' => n) (PFC p) (f l)
  (∀ P ∈ submodAux_57 p n k ρ, φ P ∈ submodAux_57 p n k ρ') ∧ (∀ x, φ (mvPolySubfield p n x) = mvPolySubfield p n (rename f x)) ∧
  (∀ (D : ℝ), ∀ P ∈ smDep p (fun _ : ι => n) (PFC p) 1 D, φ P ∈ smDep p (fun _ : ι' => n) (PFC p) 1 D) ∧
  ∀ P ∈ submodSubfield_6 p n k (fun i => map (Int.castRingHom (WittVectorSubfieldCarrier p)) (ρ i)) (fun _ => u) (fun _ => 1) (τ' ∘ f) (fun _ => γ 0) 1,
    φ P ∈ submodSubfield_6 p n k (fun i => map (Int.castRingHom (WittVectorSubfieldCarrier p)) (ρ' i)) u' e τ' γ 1
/-- 利用线性关系和齐次二元型消去两个原变量，把带因子 Ω 的消失关系提升到第二层。 -/
def SecondElimination : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k k₁ k' G j δ : ℕ) (ι κ : Type) (x : Fin 6 → ι) (i₀ i₁ : κ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → ι) (e : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (Ω : MvPolynomial ι ℤ) (W : ℝ)
  (h : MvPolynomial (Fin 2) (PFC p)), 0 < n → h ≠ 0 → h.IsHomogeneous δ → δ ≤ k → k₁ + 3 * (G + 2 * k + 1) ≤ k' →
  ρ i₀ = X (x 2) - X (x 0) - (j : MvPolynomial ι ℤ) * X (x 1) → ρ i₁ = X (x 5) - X (x 3) * X (x 2) - X (x 4) * X (x 1) → u 1 = x 2 → e 1 = G →
  mvPolySubfield p n Ω ∈ smDep p _ (PFC p) 1 k₁ ⊓ smDep p _ (PFC p) τ W → W + k * τ (x 2) + (G + k) * τ (x 5) ≤ γ 1 →
  mvPolySubfield p n Ω * grpOver p (fun _ : ι => n) (PFC p) (rename ![x 0, x 1] h) ∈
    (sm15 p (PFC p) n k' (fun i => symbol p n (ρ i)) ⊔
      submodSubfield_6 p n k' (fun i => map (Int.castRingHom (WittVectorSubfieldCarrier p)) (ρ i)) u e τ γ 1) * smDep p _ (PFC p) 1 k₁ →
  mvPolySubfield p n (Ω * X (x 2) ^ k * X (x 5) ^ (G + k)) ∈ submodSubfield_6 p n k' (fun i => map (Int.castRingHom (WittVectorSubfieldCarrier p)) (ρ i)) u e τ γ 2

/-- 在已有扩张上添加五个坐标，再为每个指标 f 添加一个坐标。 -/
abbrev ExtendedVariables (ι Φ Ψ : Type) : Type := Ext ι Φ Ψ ⊕ Fin 5 ⊕ Φ
open Classical in
/-- 保留原方程，加入直线、线性组合以及各个有效辅助项的乘法关系。 -/
def extendedEquations {ι κ Φ Ψ : Type} [Fintype Φ] (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι) (j : ℕ) :
    (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ → MvPolynomial (ExtendedVariables ι Φ Ψ) ℤ
  | .inl i => rename .inl (mvPolyExt ρ Λ μ use i)
  | .inr (.inl false) => X (.inr (.inl 0)) - X (.inl (.inl (x 0))) - (j : MvPolynomial _ ℤ) * X (.inl (.inl (x 1)))
  | .inr (.inl true) => X (.inr (.inl 3)) - X (.inr (.inl 1)) * X (.inr (.inl 0)) - X (.inr (.inl 2)) * X (.inl (.inl (x 1)))
  | .inr (.inr (f, ψ)) => if ψ ∈ use f then X (.inr (.inl 4)) * X (.inl (.inr (.inr (.inr (f, ψ, false))))) -
      X (.inr (.inr f)) * rename (.inl ∘ .inl) (μ f ψ) else 0
/-- 给每个 Λ 配一个新变量作系数，将所得和再乘以公共坐标，记为 Ω。 -/
def omega {ι Φ Ψ : Type} [Fintype Φ] (Λ : Φ → MvPolynomial ι ℤ) : MvPolynomial (ExtendedVariables ι Φ Ψ) ℤ :=
  X (.inl (.inr (.inl 1))) * ∑ f, X (.inr (.inr f)) * rename (.inl ∘ .inl) (Λ f)

/-- 乘以 Ω 后将二元型的消失转到新坐标，并同时限制 Ω 的总次数与加权次数。 -/
def FirstElimination : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (p : ℕ) [Fact p.Prime]
  (n k k' G W j : ℕ) (c : UniformlyEncardCond F n k ι κ Φ Ψ) (x : Fin 2 → ι) (u : ℕ → ExtendedVariables ι Φ Ψ) (e : ℕ → ℕ) (τ : ExtendedVariables ι Φ Ψ → ℝ)
  (γ : ℕ → ℝ) (t : ℝ) (h : MvPolynomial (Fin 2) (PFC p)), 0 < n → k + 3 ≤ k' → 0 ≤ t → u 0 = .inl (.inr (.inl 0)) → e 0 = 1 →
  γ 0 = (G + 1) * t → (∀ l, τ (.inl (.inl l)) = c.w l * t) → τ (.inl (.inr (.inl 1))) = t →
  (∀ f ψ, τ (.inl (.inr (.inr (.inr (f, ψ, false))))) ≤ ((G : ℝ) - c.E - c.lam f + c.mu f ψ) * t) →
  (∀ f, τ (.inr (.inr f)) ≤ ((W : ℝ) - c.lam f) * t) →
  grpOver p (fun _ : ι => n) (PFC p) (rename x h) ∈ Submodule.span (PFC p) {P | c.ClassesCond p P} * smDep p _ (PFC p) 1 k →
  mvPolySubfield p n (omega c.Λ) ∈ smDep p _ (PFC p) 1 (2 * k + 2 : ℕ) ⊓ smDep p _ (PFC p) τ ((W + 1) * t) ∧
    mvPolySubfield p n (omega c.Λ) * grpOver p (fun _ : ExtendedVariables ι Φ Ψ => n) (PFC p) (rename ![.inl (.inl (x 0)), .inl (.inl (x 1))] h) ∈
      (sm15 p (PFC p) n k' (fun i => symbol p n (extendedEquations c.ρ c.Λ c.μ c.use x j i)) ⊔ submodSubfield_6 p n k'
        (fun i => map (Int.castRingHom (WittVectorSubfieldCarrier p)) (extendedEquations c.ρ c.Λ c.μ c.use x j i)) u e τ γ 1) *
        smDep p _ (PFC p) 1 (2 * k + 2 : ℕ)

/-- 给扩张系统构造整元 Y 和指数 e，使 Y 除以 q 的相应幂后满足全部方程，且归一化高度有统一上界。 -/
def ExtendedIntegralValues : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : UniformlyEncardCond F n k ι κ Φ Ψ) (H : NumFieldAevalFlatUseData c) (x : Fin 2 → ι), 0 < n → 3 ≤ k → Fintype.card Φ ≤ k → c.BinaryCoordinates x →
  ∃ (j : ℕ) (a M β : 𝓞 F), j ≤ 4 * finrank ℚ F ∧ a ≠ 0 ∧ M ≠ 0 ∧ β ≠ 0 ∧ 15 * c.θ ≤ 16 * logNorm a ∧ varLocalHeight a ≤ 2 * c.θ ∧
    varLocalHeight M ≤ c.θ ∧ varLocalHeight β ≤ 13 * k ^ 4 * c.θ ∧ ∀ q i : ℕ, 2 ≤ q → i * Real.log q ≤ c.θ → c.θ ≤ (i + 1) * Real.log q → 0 < i →
    ∃ (Y : ExtendedVariables ι Φ Ψ → 𝓞 F) (e : ExtendedVariables ι Φ Ψ → ℕ), (∀ l, Y (.inl (.inl l)) = c.z l ∧ e (.inl (.inl l)) = c.w l * i) ∧
      Y (.inl (.inr (.inl 0))) = H.U ∧ (Y (.inl (.inr (.inl 1))) = H.M ∧ e (.inl (.inr (.inl 1))) = i) ∧
      (∀ f ψ, e (.inl (.inr (.inr (.inr (f, ψ, false))))) = (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i) ∧
      (Y (.inr (.inl 0)) = a ∧ e (.inr (.inl 0)) = i) ∧ (Y (.inr (.inl 3)) = M ∧ e (.inr (.inl 3)) = i / 2) ∧
      (∀ f, Y (.inr (.inr f)) = β * H.y f ∧ e (.inr (.inr f)) = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i) ∧
      (∀ l, RedBaseCond n (Y l) ∧ e l * Real.log q ≤ 200 * k ^ 4 * c.θ ∧
        varLocalHeight (Y l) - e l * Real.log q ≤ 20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F))) ∧
      ∀ r, aeval (fun l => (Y l : F) / (q : F) ^ e l) (extendedEquations c.ρ c.Λ c.μ c.use x j r) = 0

/-- 利用扩充变量的相容性把原有的消失关系乘上 Ω。 -/
def FirstEliminationStep : Prop := ExtensionCompatibility → FirstElimination
/-- 由整元、绝对值和直线的选取构造扩张系统上的坐标值。 -/
def ExtendedValueConstruction : Prop := ArithAllDegreesFormCond_7 → NumFieldCardCond_33 → NumFieldInfinitePlaceCond_26 → SmallLinearCombination → ExtendedIntegralValues
/-- 从分式理想的逼近和各无穷位的估计推出直线选择引理。 -/
def ChoiceOfLine : Prop := NumFieldFractionalIdealCond → NumFieldInfinitePlaceCond → SmallLinearCombination
/-- 合并坐标值的构造与两步消元，把数域的消失估计应用于齐次二元型。 -/
def BinaryHeightAssembly : Prop := NumFieldCardCond_25 → PrimeMvPolyCond_9 → ExtendedIntegralValues → FirstElimination → SecondElimination → BinaryHeightReduction

end Arithmetic.Flat
end
end

section -- P.M84298
noncomputable section
namespace Arithmetic.BinaryForms.MonicCond
open APF APF.PPM.WCP MvPolynomial

/-- 用行向量分别为 (0,1) 与 (1,θ) 的矩阵表示一次型对应的换元。 -/
def linearFormMatrix {A : Type} [CommRing A] (θ : A) : Matrix (Fin 2) (Fin 2) A := !![0, 1; 1, θ]

/-- 要求对 q 个维特矩阵同时构造符合次数和消失阶约束的多项式。 -/
def SimultaneousVanishing (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P, WVD.elim2 B' m (l * T) ((l + c) * T) T P

/-- 在无限域中要求存在一个非零多项式，使指定代换后的导数支撑满足各个阶数界。 -/
def DerivativeSupportBound (q s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (θ : Fin q → WittVector p K) (r T : ℕ),
    r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ submodAux_78 p K m θ r l T s

/-- 当特征大于 κ 时，要求从非零加权齐次多项式的导数理想提取次数至多 κ 的非零齐次二元型。 -/
def BinaryExtraction (m N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p → ∀ (K : Type) [Field K] [CharP K p] (Q : psIdl K (depA 2 (m + 1))) (γ : ℝ),
    Q ≠ 0 → Q ∈ smDep2 p _ K 1 γ → γ ≤ N₁ → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      grpOver p _ K h ∈ idealDep p (2 * ((2 : ℕ) * m) + 1 + (2 : ℕ)) Q

/-- 第一次幂次估计使用 q+4。 -/
def firstLoss (q : ℕ) : ℕ := q + 4

/-- 第二次幂次估计使用 3q+16。 -/
def secondLoss (q : ℕ) : ℕ := 3 * q + 16

/-- 合并两次幂次估计得到 7q+37。 -/
def combinedLoss (q : ℕ) : ℕ := firstLoss q + 1 + 2 * secondLoss q

/-- 再预留三个单位的损失。取 q=3 时参数恰为 61。 -/
def eliminationLoss (q : ℕ) : ℕ := combinedLoss q + 3

/-- 令截断长度为四的 (l+q+5)/2 向下取整次幂，最后一层的下标比长度小一。 -/
def lastWittIndex (q l : ℕ) : ℕ := 4 ^ ((l + firstLoss q + 1) / 2) - 1

/-- 把所选截断深度代入二元消元的次数公式，得到对特征的显式要求。 -/
def characteristicBound (q l : ℕ) : ℕ :=
  (2 * (8 * (lastWittIndex q l + 1) ^ 2 * (l + (combinedLoss q + 2))) + 1) ^ (4 * lastWittIndex q l + 2)

end Arithmetic.BinaryForms.MonicCond
end
end

section -- P.M21367
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.One
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain
open Arithmetic.BinaryForms Arithmetic.BinaryForms.MonicCond
open APF.ResGeo (PFC)

/-- 下标的第一分量选一次型，第二分量为空时处理无穷位，否则指定有限位的指数。 -/
abbrev FactorIndex (r : ℕ) : Type := Fin 3 × Option (Fin (r ^ 2))
/-- 把原有两个坐标与每种选择的三个辅助坐标组成不交并。 -/
abbrev CoverVariable (r : ℕ) : Type := Fin 2 ⊕ FactorIndex r × Fin 3
/-- 依次取斜率 0、1 和 −1。 -/
def down : Fin 3 → ℤ := ![0, 1, -1]
/-- 在整环上统一写出 b、b−a 和 b+a，便于在不同位选择其中一项。 -/
def linearFormValue {R : Type} [CommRing R] (j : Fin 3) (a b : R) : R := b - down j * a
namespace FactorIndex
variable {r : ℕ} (f : FactorIndex r)
/-- 无穷位取指数 r，有限位取从一到 r² 的正整数。 -/
def e : ℕ := f.2.elim r (· + 1)
/-- 给三个辅助整元分配高度权，使分解等式两边的总权一致。 -/
def heightWeight : Fin 3 → ℕ := f.2.elim ![1, 2, r + 1] fun _ => ![4, 8 * f.e + 9, 12 * f.e + 8]
/-- 令 L 为所选一次型，加入关系 T₂L = T₀^e T₁。 -/
def factorizationRelation : MvPolynomial (CoverVariable r) ℤ :=
  X (.inr (f, 2)) * linearFormValue f.1 (X (.inl 0)) (X (.inl 1)) - X (.inr (f, 0)) ^ f.e * X (.inr (f, 1))
/-- 从分解给出的消失阶扣去求导和截断造成的损失，作为 T₀ 的可提取幂次。 -/
def extractedPower (s l m : ℕ) : ℕ := sm26 m * ((f.e - 1) * l - s * f.e) - (f.e + m + 1)
end FactorIndex
/-- 两个原坐标均赋权一，辅助坐标按各自的高度界赋权。 -/
def heightWeight (r : ℕ) : CoverVariable r → ℕ := Sum.elim (fun _ => 1) fun x => x.1.heightWeight x.2
/-- 表示 x=(b−a)/(2b)。要求三个一次型都非零、a 和 b 都是 Δ 的倍数，并在每个无穷位控制二者的最大值。 -/
structure IntegralCoordinates {F : Type} [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) : Prop where
  eq : 2 * x * b = (b - a : 𝓞 F) ∧ ∀ j, linearFormValue j a b ≠ 0
  mem : Δ ∣ a ∧ Δ ∣ b ∧ Δ ≠ 0 ∧ 32 * (varLocalHeight Δ + Real.log (3 * finrankExp F)) ≤ θ
  le : varLocalHeight a ≤ θ ∧ ∀ j, varLocalHeight (linearFormValue j a b) ≤ θ
  ge : ∀ v : InfinitePlace F, Real.exp (θ - 5) ≤ max (v a) (v b)
/-- 三个辅助整元非零、可被 Δ 整除、高度符合各自的权，并满足所选一次型的分解等式。 -/
def AuxiliaryTriple {F : Type} [Field F] [NumberField F] {r : ℕ} (f : FactorIndex r) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (t : Fin 3 → 𝓞 F) :
    Prop := (∀ i, t i ≠ 0 ∧ Δ ∣ t i ∧ varLocalHeight (t i) ≤ f.heightWeight i * θ) ∧ t 2 * linearFormValue f.1 a b = t 0 ^ f.e * t 1

/-- 把二元多项式代入辅助坐标，乘以 T₂ 的指定幂后，用分解关系和 T₀ 的高次幂表示其像。 -/
def FactorExtraction : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (f : FactorIndex r) (P : psIdl (PFC p) (depA 2 (m + 1))), 1 ≤ r →
  4 * (r ^ 2 + 2) * submodMaxBeta_4 s l m + 1 ≤ k → P ∈ submodAux_78 p (PFC p) m (fun j => (down j : WittVectorSubfieldCarrier p)) (r ^ 2) l (sm26 m) s →
  InfinitePlaceFinitePlaceCond p (m + 1) k FactorIndex.factorizationRelation (heightWeight r) (X (.inr (f, 2)) ^ submodMaxBeta_4 s l m)
    (fun _ : Unit => X (.inr (f, 0)) ^ f.extractedPower s l m) (fun _ => f.extractedPower s l m * f.heightWeight 0) Finset.univ
    (totalDegreeNatDegree s l m + submodMaxBeta_4 s l m * f.heightWeight 2)
    (ev (PFC p) (depA 2 (m + 1)) (fun i => aevalId p (fun _ : CoverVariable r => m + 1) (PFC p) (.inl i)) P)
/-- 高度足够大时，选取表示 x 的两个整元，使公共理想的对数范数至多为域次数乘以 ν+1。 -/
def CoordinateSelection : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (ν : ℝ), x ≠ 0 → x ≠ 1 → Δ ≠ 0 →
  4 * (varLocalHeight Δ + Real.log (3 * finrankExp F)) ≤ ν → 8 * ν ≤ AbcStatement.ht x → ∃ a b, IntegralCoordinates x Δ (AbcStatement.ht x + ν) a b ∧
    Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * (ν + 1)
/-- 在有限素位集合上指定 T₀ 的重数为 y，并使 T₂ 与 Δ 有相同重数。 -/
def FiniteFactorization : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (f : FactorIndex r)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (y : HeightOneSpectrum (𝓞 F) → ℕ), IntegralCoordinates x Δ θ a b → f.2.isSome →
  (∀ v ∈ S, 0 < y v ∧ valIdL v Δ ≤ y v ∧ f.e * y v ≤ valIdL v (linearFormValue f.1 a b)) →
  ∃ t, AuxiliaryTriple f Δ θ a b t ∧ ∀ v ∈ S, valIdL v (t 0) = y v ∧ valIdL v (t 2) = valIdL v Δ
/-- 在各无穷位同时控制 T₀ 的对数大小上界与 T₂ 的对数大小下界。 -/
def InfiniteFactorization : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (j : Fin 3),
  2 ≤ r → 4 * r ≤ θ → IntegralCoordinates x Δ θ a b → ∃ t, AuxiliaryTriple ((j, none) : FactorIndex r) Δ θ a b t ∧ ∀ v : InfinitePlace F,
    r * Real.log (v (t 0)) ≤ (r - 1) * θ + Real.log (v ((linearFormValue j a b : 𝓞 F) : F)) ∧ (r + 1) * θ - 2 * r ≤ Real.log (v (t 2))
/-- 将有限位的加权重数与无穷位的对数差相加。总和至少为域次数乘以 3h−20，有限位支撑的质量由对数根基控制。 -/
def LocalHeightSums : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F), IntegralCoordinates x Δ θ a b →
  ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (j : HeightOneSpectrum (𝓞 F) → Fin 3) (j' : InfinitePlace F → Fin 3),
    let G := ∑ v ∈ S, valIdL v (linearFormValue (j v) a b) * eNNRealLeMetric v +
      ∑ v : InfinitePlace F, v.mult * (θ - Real.log (v ((linearFormValue (j' v) a b : 𝓞 F) : F)))
    finrank ℚ F * (3 * AbcStatement.ht x - 20) ≤ G ∧ G ≤ finrank ℚ F * (3 * θ) ∧
    ∑ v ∈ S, eNNRealLeMetric v ≤ finrank ℚ F * AbcStatement.logarithmicRadical x ∧ ∑ v ∈ S, valIdL v Δ * eNNRealLeMetric v ≤ finrank ℚ F * varLocalHeight Δ

/-- 三个一次型使用同一候选阶数参数 r。 -/
def candidateOrder (t : ℕ) : ℕ := maxCandidateOrder 3 t
/-- 由三个一次型的候选阶数计算消元所用的尺度 l。 -/
def eliminationScale (t : ℕ) : ℕ := cardMaxCandidateOrder (eliminationLoss 3) 3 t
/-- 维特坐标取零到 m 层，所需长度为 m+1。 -/
def truncationLength (t : ℕ) : ℕ := lastWittIndex 3 (eliminationScale t) + 1
/-- 用 10r² 与截断长度的最大值同时控制变量数、关系数和截断长度。 -/
def coverSize (t : ℕ) : ℕ := max (10 * candidateOrder t ^ 2) (truncationLength t)
/-- 将辅助关系引入的次数与二元型消元给出的次数相加。 -/
def coverDegree (t : ℕ) : ℕ :=
  20 * candidateOrder t ^ 2 * submodMaxBeta_4 (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)) + characteristicBound 3 (eliminationScale t)
/-- 以 r(r²+n) 放大局部构造所需的高度门槛，其中 n 是截断长度。 -/
def thresholdMultiplier (t : ℕ) : ℕ := candidateOrder t * (candidateOrder t ^ 2 + truncationLength t)
/-- 当根基足够小而高度足够大时，要求在每个充分大的特征下得到符合指定关系的非零齐次二元型。 -/
def LocalCover : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (t : ℕ), x ≠ 0 → x ≠ 1 →
  thresholdMultiplier t * logFinrank_4 (truncationLength t) F ≤ AbcStatement.ht x → AbcStatement.logarithmicRadical x ≤ (1 - 1 / (t + 1)) * AbcStatement.ht x →
  ∃ c : UniformlyEncardCond F (truncationLength t) (coverDegree t) (CoverVariable (candidateOrder t)) (FactorIndex (candidateOrder t)) (FactorIndex (candidateOrder t)) Unit,
    AbcStatement.ht x ≤ c.θ ∧ c.BinaryCoordinates .inl ∧ ∀ (p : ℕ) [Fact p.Prime], coverDegree t < p →
      ∃ (h : MvPolynomial (Fin 2) (PFC p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ coverDegree t ∧
        grpOver p (fun _ : CoverVariable (candidateOrder t) => truncationLength t) (PFC p) (rename .inl h) ∈
          Submodule.span (PFC p) {P | c.ClassesCond p P} * smDep p _ (PFC p) 1 (coverDegree t)
/-- 判别式项的系数为局部高度门槛中的 40n³r(r²+n)。 -/
def discriminantCoeff (t : ℕ) : ℕ := 40 * truncationLength (t + 1) ^ 3 * thresholdMultiplier (t + 1)

/-- 从分式理想的逼近得到二元坐标的选取条件。 -/
def CoordinateConstruction : Prop := NumFieldFractionalIdealCond → CoordinateSelection
/-- 从理想同余条件构造有限位的辅助三元组。 -/
def FiniteConstruction : Prop := SlopeTwoReduction.NumFieldIdealCond → FiniteFactorization
/-- 由分式理想的逼近控制无穷位的辅助三元组。 -/
def InfiniteConstruction : Prop := NumFieldFractionalIdealCond → InfiniteFactorization
/-- 把整元构造、各处求和、加权消失和二元型消元组合成局部覆盖。 -/
def CoverConstruction : Prop := NumFieldLogCond_31 → CoordinateSelection → FiniteFactorization → InfiniteFactorization → LocalHeightSums → FactorExtraction →
  IhCasesCond 3 (eliminationLoss 3) (lastWittIndex 3) (characteristicBound 3) → LocalCover
/-- 若局部覆盖成立且次数项指数至少为二，利用消失给出的严格上界反证高度不等式。 -/
def SlopeFromCover : Prop := LocalCover → ∀ (E : ℕ → ℕ) (C : ℕ → ℕ → ℕ), (∀ t, 2 ≤ E t) →
  (∀ t, BinaryHeightBound (E t) (truncationLength (t + 1)) (coverSize (t + 1)) (C t)) →
  SlopeOneWith discriminantCoeff (fun t => C t (coverDegree (t + 1)) + discriminantCoeff t) E
/-- 要求判别式系数不超过 2^(8192(t+2))。 -/
def DiscriminantCoeffBound : Prop := ∀ t, discriminantCoeff t ≤ 2 ^ (2 ^ 13 * (t + 2))

end Arithmetic.Flat.One
end
end

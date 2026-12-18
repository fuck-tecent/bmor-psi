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

/-! 在正特征的剩余域上研究局部方程，按维特坐标的截断深度追踪加权次数。 -/

section -- P.M90914
noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.BinaryForms

/-- 每一组坐标都保留零到 m 层。 -/
abbrev arithmeticAux_2 (r m : ℕ) : IhCases r → ℕ := fun _ => m + 1

/-- 取零层系数，再作 m 次弗罗贝尼乌斯映射。 -/
def residualPow (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) : WittVector p K →+* K :=
  (iterateFrobenius K p m).comp (WittVector.constantCoeff)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

/-- 将五个关系式代入通用维特向量。 -/
def aevalAevalEq (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) : Pt p (Fin 5) (psIdl K (arithmeticAux_2 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* psIdl K (arithmeticAux_2 r m))) (aevalId p (arithmeticAux_2 r m) K) (ρ j)

/-- 在单组变量中记录由五个方程产生的次数受控的子模。 -/
def submodAux_76 (k : ℕ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) : Submodule K (psIdl K (arithmeticAux_2 r m)) :=
  sm15 p K (m + 1) k (aevalAevalEq p K r m ρ)

/-- 同时使用 d 组变量和它们各自的五个方程。 -/
def submodAux_128 (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) :
    Submodule K (psIdl K (arithmeticAux_34 d r m)) :=
  sm15 p K (m + 1) k (evalWittVector_4 p K d r m ρ)

/-- 把单组变量的多项式嵌入编号为 i 的那一组。 -/
def boxAux_3 (i : Fin d) : psIdl K (arithmeticAux_2 r m) →ₐ[K] psIdl K (arithmeticAux_34 d r m) :=
  ev (p := p) K (arithmeticAux_2 r m) (fun y => aevalId p (arithmeticAux_34 d r m) K (y, i))

/-- 取一个变量在零层代换下的像。 -/
def grpOver_2 (y : IhCases r) : psIdl K (arithmeticAux_2 r m) := grpOver p (arithmeticAux_2 r m) K (X y)

/-- 选出二元型所用的两个通用维特向量。 -/
def aevalEq_29 : Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m)) :=
  ![aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4, aevalId p (arithmeticAux_2 r m) K IhCases.valuationEqSubring]

end

section SubgroupCoreConditionCondition
variable (K : Type) [Field K] (d r : ℕ)

/-- 把第 i 个二元型放到第 i 组的两个原坐标上。 -/
def mvPolyAux_63 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (IhCases r × Fin d) K :=
  aeval ![X (IhCases.polynomialMvPoly_4, i), X (IhCases.valuationEqSubring, i)] (h i)

/-- 乘上该组第一变量的固定幂次，准备进行逐组消元。 -/
def scaledBlockBinaryForm (zMemO : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (IhCases r × Fin d) K :=
  X (IhCases.polynomialMvPoly_4, i) ^ zMemO * mvPolyAux_63 K d r h i

/-- 将本组与其余各组第一变量的幂次分开，组成消去二元型后的单项式。 -/
def mvPolyAux_82 (zMemO E : ℕ) (δ : Fin d → ℕ) (i : Fin d) : MvPolynomial (IhCases r × Fin d) K :=
  X (IhCases.polynomialMvPoly_4, i) ^ (zMemO + δ i) * (∏ i' ∈ Finset.univ.erase i, X (IhCases.polynomialMvPoly_4, i')) ^ E

/-- 以 j 为分界，分别对尚未消元的二元型和已消元的单项式求积。 -/
def mvPolyAux_43 (zMemO : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) :
    MvPolynomial (IhCases r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), scaledBlockBinaryForm K d r zMemO h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), mvPolyAux_82 K d r zMemO (E ((i : ℕ) + 1)) δ i

/-- 把各步贡献给同一变量的指数相加，得到最后的总幂次。 -/
def totalEliminationExponent (zMemO : ℕ) (E : ℕ → ℕ) (δ : Fin d → ℕ) (i : Fin d) : ℕ :=
  zMemO + δ i + ∑ i' ∈ Finset.univ.erase i, E ((i' : ℕ) + 1)

/-- 线性组合与常数 c 的差给出这一组坐标的附加关系。 -/
def blockLinearRelation (c : K) (i : Fin d) : MvPolynomial (IhCases r × Fin d) K :=
  X (IhCases.inlInr_9, i) * X (IhCases.polynomialMvPoly_4, i) + X (IhCases.inlInr_12, i) * X (IhCases.valuationEqSubring, i) - C c

end SubgroupCoreConditionCondition

end Arithmetic.BinaryForms.AlgA
end
end

section -- P.M43982
noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.BinaryForms

/-- 第 j 层坐标赋予整数权 p^j。 -/
def depAux_2 (p : ℕ) {ι : Type} (dep : ι → ℕ) : inrE dep → ℕ := fun v => p ^ v.1.2

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

/-- 将二元型求值于两个通用维特向量。 -/
def wittVector_16 (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (psIdl K (arithmeticAux_2 r m)) :=
  eval₂ (WittVector.map (C : K →+* psIdl K (arithmeticAux_2 r m))) (aevalEq_29 p K r m) G

/-- 对给定根 v，从乘积中删去它所对应的一次因子。 -/
def wittVector_14 {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (psIdl K (arithmeticAux_2 r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (aevalId p (arithmeticAux_2 r m) K IhCases.valuationEqSubring - WittVector.map C (θ w) * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4)

end

/-- 在增量展开式中保留低权的导数项，按导数指标求和。 -/
def supportFilter (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S] (m : ℕ)
    (P : psIdl K (depA 2 (m + 1))) (x e : Pt p (Fin 2) S) : S :=
  ∑ I ∈ (isRelBind p (depA 2 (m + 1)) K P).support.filter (fun I => idlEqP p 1 I < 1),
    ev K (depA 2 (m + 1)) x (D p K I P) * ev K (depA 2 (m + 1)) e (monomial I 1)

/-- 要求任意加权齐次分量都保留原来的一次型消失条件。 -/
def PrimeWittVectorCond_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (R : ℕ) (l T s : ℝ)
    (P : psIdl K (depA 2 (m + 1))) (N : ℕ), P ∈ submodAux_78 p K m θ R l T s →
    weightedHomogeneousComponent (depAux_2 p (depA 2 (m + 1))) N P ∈ submodAux_78 p K m θ R l T s

/-- 乘以泰希米勒代表元时，齐次式按其整数权作相应缩放。 -/
def WittHomogeneousScaling : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) (S : Type) [CommRing S] [Algebra K S]
    (x : Pt p ι S) (c : S) (N : ℕ) (P : psIdl K dep), P.IsWeightedHomogeneous (depAux_2 p dep) N →
    ev K dep (fun l => WittVector.teichmuller p c * x l) P = c ^ N * ev K dep x P

/-- 求一个截断乘子，要求控制其分量的权且不引入新的变量。 -/
def WittTruncatedMultiplierExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type} (dep : ι → ℕ) (m : ℕ)
    (y : WittVector p (psIdl K dep)), ∃ w : WittVector p (psIdl K dep),
    WittVector.truncate (m + 1) (y * w) = WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
    (∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) →
      (∀ j ≤ m, y.coeff j ∈ smDep p dep K ω (lam * p ^ j / p ^ m)) →
      ∀ j ≤ m, w.coeff j ∈ smDep p dep K ω (m * lam * p ^ j / p ^ m)) ∧
    ∀ u : inrE dep, (∀ j ≤ m, u ∉ (y.coeff j).vars) → ∀ j ≤ m, u ∉ (w.coeff j).vars

/-- 对维特向量的乘法、加减法和基本坐标规定逐层权界。 -/
def WittWeightRules : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ), (∀ l, 0 ≤ ω l) →
    (∀ (x y : WittVector p (psIdl K dep)) (lam mu : ℝ), 0 ≤ lam → 0 ≤ mu →
      (∀ j ≤ m, x.coeff j ∈ smDep p dep K ω (lam * p ^ j / p ^ m)) →
      (∀ j ≤ m, y.coeff j ∈ smDep p dep K ω (mu * p ^ j / p ^ m)) → ∀ j ≤ m,
        (x * y).coeff j ∈ smDep p dep K ω ((lam + mu) * p ^ j / p ^ m) ∧
        (x + y).coeff j ∈ smDep p dep K ω (max lam mu * p ^ j / p ^ m) ∧
        (x - y).coeff j ∈ smDep p dep K ω (max lam mu * p ^ j / p ^ m)) ∧
    (∀ (c : psIdl K dep) (lam : ℝ), 0 ≤ lam → c ∈ smDep p dep K ω (lam / p ^ m) →
      ∀ j ≤ m, (WittVector.teichmuller p c).coeff j ∈ smDep p dep K ω (lam * p ^ j / p ^ m)) ∧
    (∀ (c : WittVector p K) (j : ℕ), (WittVector.map (C : K →+* psIdl K dep) c).coeff j ∈ smDep p dep K ω 0) ∧
    ∀ l, dep l = m + 1 → ∀ j ≤ m, (aevalId p dep K l).coeff j ∈ smDep p dep K ω (ω l * p ^ j / p ^ m)

/-- 若 n 个向量都满足尺度 Λ 的权界，代入后总权界至多放大 Λ 倍。 -/
def WittSubstitutionWeightBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ) (n : ℕ)
    (x : Pt p (Fin n) (psIdl K dep)) (Λ D' : ℝ) (Q : psIdl K (depA n (m + 1))), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ smDep p dep K ω (Λ * p ^ j / p ^ m)) → Q ∈ smDep p _ K 1 D' →
    ev K (depA n (m + 1)) x Q ∈ smDep p dep K ω (Λ * D')

/-- 一次型代换后的导数支撑满足给定阶数时，要求从其求值中提出对应的变量幂。 -/
def PrimeWittVectorCond_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : psIdl K (depA 2 (m + 1))) (I : ProjH (depA 2 (m + 1))) (y : IhCases r) (L U : WittVector p (psIdl K (arithmeticAux_2 r m)))
    (N : ℕ), P ∈ submodAux_85 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * idlEqP p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : inrE (arithmeticAux_2 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : inrE (arithmeticAux_2 r m)) ∉ (U.coeff j).vars) →
    ∃ R : psIdl K (arithmeticAux_2 r m),
      ev K (depA 2 (m + 1)) ![L, WittVector.map C θ * L + aevalId p (arithmeticAux_2 r m) K y ^ e * U] (D p K I P) =
        grpOver_2 p K r m y ^ N * R

/-- 若提取了 y 的 N 次幂，则余项的权界减去 Nω(y)。 -/
def PrimeCond_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r) (N : ℕ) (Q R : psIdl K (arithmeticAux_2 r m))
    (ω : IhCases r → ℝ) (γ : ℝ), Q = grpOver_2 p K r m y ^ N * R → Q ∈ smDep p (arithmeticAux_2 r m) K ω γ →
    R ∈ smDep p (arithmeticAux_2 r m) K ω (γ - N * ω y)

/-- 不同变量的幂两两互素，规定如何合并逐个变量的整除性。 -/
def PrimeInjectiveCond : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → IhCases r) (N : Fin n → ℕ)
    (Q : psIdl K (arithmeticAux_2 r m)), Function.Injective y → (∀ j, ∃ R, Q = grpOver_2 p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, grpOver_2 p K r m (y j) ^ N j) * R

/-- 把含关系式的增量分成低权项和余项，要求余项落在指定的乘积子模中。 -/
def PrimeMvPolyCond_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : psIdl K (depA 2 (m + 1))) (x : Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m)))
    (w : WittVector p (psIdl K (arithmeticAux_2 r m))) (D' Λ Γ : ℝ),
    P ∈ smDep p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ smDep p (arithmeticAux_2 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ smDep p (arithmeticAux_2 r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w]) P -
        supportFilter p K m P x ![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] ∈
      submodAux_76 p K r m k ρ * smDep p (arithmeticAux_2 r m) K 1 ((Λ + Γ) * D')

/-- 乘上略去第 v 个因子的乘积所对应的截断乘子，改写原坐标的一次关系。 -/
def PrimeWittVectorCond_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (psIdl K (arithmeticAux_2 r m))),
    WittVector.truncate (m + 1) (wittVector_14 p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          aevalId p (arithmeticAux_2 r m) K IhCases.valuationEqSubring) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) +
          wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)

/-- 对加权齐次式清除分母，要求与低权展开的差由关系式生成，并约束乘子的权。 -/
def PrimeWittVectorCond_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) (j₀ : Fin 5) (c' : WittVector p K)
    (Y w : WittVector p (psIdl K (arithmeticAux_2 r m))) (P : psIdl K (depA 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (wittVector_14 p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) = WittVector.map C c' * aevalAevalEq p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (depAux_2 p (depA 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4).coeff j ∈ smDep p (arithmeticAux_2 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) + Y * w).coeff j ∈ smDep p (arithmeticAux_2 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ smDep p (arithmeticAux_2 r m) K 1 (Γ * p ^ j / p ^ m)) →
    (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (aevalEq_29 p K r m) P -
        ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          supportFilter p K m P
            ![WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4,
              WittVector.map C (θ v) * (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) + Y * w]
            ![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] ∈
      submodAux_76 p K r m k ρ * smDep p (arithmeticAux_2 r m) K 1 ((Λ + Γ + (m + 1) * q) * D)

/-- 将各低权导数的相同因子从低权部分的和中提出。 -/
def PrimeWittVectorCond_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : psIdl K (depA 2 (m + 1))) (y : IhCases r) (L U : WittVector p (psIdl K (arithmeticAux_2 r m)))
    (E' : Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m))) (N : ℕ), P ∈ submodAux_85 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : inrE (arithmeticAux_2 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : inrE (arithmeticAux_2 r m)) ∉ (U.coeff j).vars) →
    ∃ R, supportFilter p K m P ![L, WittVector.map C θ * L + aevalId p (arithmeticAux_2 r m) K y ^ e * U] E' = grpOver_2 p K r m y ^ N * R

/-- 对给定的二元代入和增量，要求低权展开的加权次数至多为输入尺度乘以原多项式的权界。 -/
def LowWeightExpansionBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ)
    (P : psIdl K (depA 2 (m + 1))) (x e : Pt p (Fin 2) (psIdl K dep)) (Λ D' : ℝ), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ smDep p dep K ω (Λ * p ^ j / p ^ m) ∧
      (e i).coeff j ∈ smDep p dep K ω (Λ * p ^ j / p ^ m)) →
    P ∈ smDep p _ K 1 D' → supportFilter p K m P x e ∈ smDep p dep K ω (Λ * D')

end Arithmetic.BinaryForms.AlgA
end
end

section -- P.M40704
noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial

namespace WittHomogeneousScaling

variable (p : ℕ) [Fact p.Prime]

/-- 在有理系数多项式环上比较各鬼分量，验证泰希米勒代表元乘法的通用坐标公式。 -/
theorem teichmullerMulUniversalRat :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℚ) * WittVector.mk p (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial (Option ℕ) ℚ)).1
  ext1 n
  simp only [WittVector.ghostMap_apply, map_mul, WittVector.ghostComponent_teichmuller]
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, WittVector.coeff_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hinAux : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hinAux]
  ring

/-- 利用整系数多项式环到有理系数多项式环的单射，将通用恒等式降回整数环。 -/
theorem teichmullerMulUniversalInt :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℤ) * WittVector.mk p (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  have hm : ∀ g : ℕ → MvPolynomial (Option ℕ) ℤ, WittVector.map (MvPolynomial.map (Int.castRingHom ℚ))
      (WittVector.mk p g) = WittVector.mk p fun i => MvPolynomial.map (Int.castRingHom ℚ) (g i) := by
    intro g; ext i; simp [WittVector.map_coeff]
  rw [map_mul, WittVector.map_teichmuller, map_X, hm, hm]
  simpa using teichmullerMulUniversalRat p

/-- 向任意交换环代入通用公式。乘以 c 的泰希米勒代表元使第 j 个坐标乘以 c 的 p^j 次幂。 -/
theorem teichmullerMulCoeffFormula {S : Type} [CommRing S] (c : S) (y : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p c * y).coeff j = c ^ p ^ j * y.coeff j := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S := eval₂Hom (Int.castRingHom S) fun o => o.elim c y.coeff
  have hy : WittVector.map f (WittVector.mk p fun i => X (some i)) = y := by
    ext i; simp [f, WittVector.map_coeff]
  have h := congrArg (fun z => (WittVector.map f z).coeff j) (teichmullerMulUniversalInt p)
  simp only [map_mul, WittVector.map_teichmuller, hy] at h
  simpa [f, WittVector.map_coeff] using h

/-- 把加权齐次式按单项式展开，每项均可提出 c 的 N 次幂。 -/
theorem aevalWeightedHomogeneousScale {σ K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (w : σ → ℕ) (g : σ → S) (c : S) {N : ℕ} {P : MvPolynomial σ K} (hP : P.IsWeightedHomogeneous w N) :
    aeval (fun v => c ^ w v * g v) P = c ^ N * aeval g P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = N := hP (mem_support_iff.mp hd)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.sum, smul_eq_mul]
  simp only [mul_comm (w _) (d _)]
  ring

end WittHomogeneousScaling

open WittHomogeneousScaling in
/-- 将逐层缩放公式用于权为 p^j 的变量，得到整个维特求值的缩放律。 -/
theorem wittHomogeneousScaling : WittHomogeneousScaling := by
  intro p _ K _ ι dep S _ _ x c N P hP
  have h := aevalWeightedHomogeneousScale (depAux_2 p dep) (fun v : inrE dep => (x v.1.1).coeff v.1.2) c hP
  simp only [ev, depAux_2] at h ⊢
  have hf : (fun v : inrE dep => (WittVector.teichmuller p c * x v.1.1).coeff v.1.2) =
      fun v => c ^ p ^ v.1.2 * (x v.1.1).coeff v.1.2 :=
    funext fun v => teichmullerMulCoeffFormula p c (x v.1.1) v.1.2
  rw [hf]
  exact h

end Arithmetic.BinaryForms.AlgA
end
end

section -- P.M09082
noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial

namespace LowWeightExpansionBound

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

/-- 对支撑上的每个单项式放宽权界，原子模的元素仍在新子模中。 -/
theorem qMemDep2 {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω γ) : Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans hγ

/-- 第 j 层单一变量的 k 次幂具有归一化权 kp^j/p^m。 -/
theorem normalizedWeightSinglePower (m : ℕ) (v : inrE (depA 2 (m + 1))) (k : ℕ) :
    idlEqP p 1 (Finsupp.single v k) = k * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, natBd]
  congr 1
  simp only [depA, pow_succ]
  field_simp

/-- 把一个单项式写成坐标幂的乘积，代入后各因子的权界相加。 -/
theorem depMemFinsupp (m : ℕ) (x : Pt p (Fin 2) (psIdl K dep)) (Λ : ℝ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ smDep p dep K ω (Λ * p ^ j / p ^ m)) (a : ProjH (depA 2 (m + 1))) :
    ev K (depA 2 (m + 1)) x (monomial a 1) ∈ smDep p dep K ω (Λ * idlEqP p 1 a) := by
  induction a using Finsupp.induction with
  | zero =>
    have h := powDep (Submodule.zero_mem (smDep p dep K ω 0)) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    rw [monomial_zero', C_1, map_one, idlEqP, map_zero, mul_zero]
    exact h
  | single_add v k a _ _ ih =>
    have hvAux : ev K (depA 2 (m + 1)) x (X v) ∈ smDep p dep K ω (Λ * p ^ v.1.2 / p ^ m) := by
      rw [ev, aeval_X]
      exact hx _ _ (Nat.lt_succ_iff.1 v.2)
    have h := mulDep (powDep hvAux k) ih
    rw [← mul_one (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow]
    rw [mLeAdd, normalizedWeightSinglePower]
    refine qMemDep2 (le_of_eq ?_) h
    ring

/-- 由逐项估计得出代入对权界的放大倍数至多为 Λ。 -/
theorem evalWeightBoundOfCoordBounds (m : ℕ) (x : Pt p (Fin 2) (psIdl K dep)) (Λ δ : ℝ) (hΛ : 0 ≤ Λ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ smDep p dep K ω (Λ * p ^ j / p ^ m)) (Q : psIdl K (depA 2 (m + 1)))
    (hQ : Q ∈ smDep p _ K 1 δ) : ev K (depA 2 (m + 1)) x Q ∈ smDep p dep K ω (Λ * δ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _
    (qMemDep2 (mul_le_mul_of_nonneg_left (depIffSupp.1 hQ a ha) hΛ) (depMemFinsupp m x Λ hx a))

end LowWeightExpansionBound

open LowWeightExpansionBound in
/-- 求导降低的权与相应增量单项式增加的权抵消，因此截取部分和时总权界不增加。 -/
theorem lowWeightExpansionBound : LowWeightExpansionBound := by
  intro p _ K _ ι dep m ω P x e Λ D' hΛ _ hxe hP
  refine Submodule.sum_mem _ fun I _ => ?_
  have h := mulDep
    (evalWeightBoundOfCoordBounds m x Λ _ hΛ (fun i j hj => (hxe i j hj).1) _ (depMem I hP))
    (evalWeightBoundOfCoordBounds m e Λ _ hΛ (fun i j hj => (hxe i j hj).2) (monomial I 1)
      (depIffSupp.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]))
  rw [← mul_add, sub_add_cancel] at h
  exact h

end Arithmetic.BinaryForms.AlgA
end
end

section -- P.M85252
noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.BinaryForms

namespace PrimeWittVectorCond_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
/-- 在三个变量族中令中间一族权为零，其余两族按层号 j 赋权 p^j。 -/
private def depAux_41 (v : inrE (depA 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
/-- 计算通用坐标各层的权，允许同时乘以任意整数 σ。 -/
private theorem univGt (σ : ℤ) (t : Fin 3) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) (if t = 1 then 0 else σ) m (aevalId p (depA 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < depA 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : inrE (depA 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (aevalId p (depA 3 (m + 1)) K t).coeff j = X w := by
    rw [aevalId, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * depAux_41 p m w := by
    by_cases ht : t = 1 <;> simp [depAux_41, w, ht]
  rw [hc, hw]
  exact WVD.mvPMem2 (R := K) (fun v => σ * depAux_41 p m v) w

/-- 常系数维特向量在每一层都具有零权。 -/
private theorem wittVectorGt_3 (σ : ℤ) (θ : WittVector p K) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) 0 m (WittVector.map (C : K →+* psIdl K (depA 3 (m + 1))) θ) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WVD.mvPMem _ _

/-- 代入的两个表达式具有同一权，中间变量的任意幂均不改变该权。 -/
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

/-- 分别取 σ 为一和负一，从互反的两个不等式得到代入后单项式权的精确公式。 -/
private theorem finsuppEqSum_8 {θ : WittVector p K} {e : ℕ} {a : ProjH (depA 2 (m + 1))} {c : K}
    {b : ProjH (depA 3 (m + 1))} (hb : b ∈ (ev K _ (finrankEqDep p K m θ e) (monomial a c)).support) :
    Finsupp.weight (depAux_41 p m) b = ∑ i, (domDeg p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (depAux_41 p m) b ≤ σ * ∑ i, (domDeg p a i : ℤ) := by
    intro σ
    have htRank : ev K _ (finrankEqDep p K m θ e) (monomial a c) ∈
        (WVD.mvP14 K fun v => σ * depAux_41 p m v).F (σ * ∑ i, (domDeg p a i : ℤ)) := by
      refine depMem7 (K := K) (dep := depA 2 (m + 1)) (WVD.mvP14 K fun v => σ * depAux_41 p m v) (WVD.monotoneMvP _)
        (fun c => ?_) (z := finrankEqDep p K m θ e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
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

omit [Fact p.Prime] in
/-- 把两组变量的整数权写成按组求和的形式。 -/
private theorem binaryWeightByVariable (a : ProjH (depA 2 (m + 1))) :
    Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a = ∑ i, domDeg p a i := by
  induction a using Finsupp.induction_linear with
  | zero => simp [domDeg]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [domDeg]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [domDeg, depAux_2, Finsupp.weight_single]
    · intro i _ hi
      simp [domDeg, Finsupp.weight_single, Ne.symm hi]
    · simp

/-- 由代入后的单项式和导数指标恢复对应原单项式的整数权。 -/
private theorem recoverWeightAfterSubstitution {θ : WittVector p K} {e : ℕ} {I : ProjH (depA 2 (m + 1))}
    {P : psIdl K (depA 2 (m + 1))} {b : ProjH (depA 3 (m + 1))}
    (hb : b ∈ (ev K _ (finrankEqDep p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support, (Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a : ℤ) =
      Finsupp.weight (depAux_41 p m) b + Finsupp.weight (depAux_2 p (depA 2 (m + 1))) I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, htwAux⟩ := add12 ha'
  refine ⟨a, ha, ?_⟩
  rw [finsuppEqSum_8 hb', binaryWeightByVariable, binaryWeightByVariable, htwAux]
  simp [Finset.sum_add_distrib]

/-- 不同整数权的分量在同阶求导与代换后仍无共同的支撑项。 -/
private theorem pMembership_7 {θ : WittVector p K} {e : ℕ} {g : ℝ} {P P' : psIdl K (depA 2 (m + 1))} {N : ℕ}
    (h : P + P' ∈ submodAux_85 p K m θ e g)
    (hP : ∀ a ∈ P.support, Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a = N)
    (hP' : ∀ a ∈ P'.support, Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a ≠ N) :
    P ∈ submodAux_85 p K m θ e g := by
  simp only [submodAux_85, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (finrankEqDep p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * idlEqP p 1 I ≤ (b (succPos m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (finrankEqDep p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * idlEqP p 1 I ≤ (b (succPos m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (finrankEqDep p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := recoverWeightAfterSubstitution hb
    obtain ⟨a', ha', hd'⟩ := recoverWeightAfterSubstitution hb'
    refine hP' a' ha' ?_
    have := hP a ha
    omega
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end PrimeWittVectorCond_2

open PrimeWittVectorCond_2 in
/-- 任取整数权 N，利用支撑不交性说明对应的齐次分量仍满足全部消失条件。 -/
theorem supportNonemptyWeightedHomog : PrimeWittVectorCond_2 := by
  intro p _ K _ m q θ R l T s P N h
  classical
  set P₁ := weightedHomogeneousComponent (depAux_2 p (depA 2 (m + 1))) N P
  have hc : ∀ a, P₁.coeff a =
      if Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a = N then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a = N ∧ a ∈ P.support :=
    fun a ha => by
      rw [mem_support_iff, hc] at ha
      simpa using ha
  have hrestA : ∀ a ∈ (P - P₁).support, Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a ≠ N := fun a ha hw => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hw, sub_self] at ha
    exact ha rfl
  simp only [submodAux_78, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨depIffSupp.2 fun a ha => depIffSupp.1 h.1 a (hsupp a ha).2, fun v e he torsionPoints_2 => ?_⟩
  refine pMembership_7 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) hrestA
  rw [add_sub_cancel]
  exact h.2 v e he torsionPoints_2

end Arithmetic.BinaryForms.AlgA
end
end

section -- P.M46164
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm

/-- 用十个基本坐标和按分解指数编号的附加坐标构成变量集。 -/
abbrev IhCases (r : ℕ) : Type := ArithAllDegreesFormCarrier r

namespace IhCases
variable {r : ℕ}
/-- 二元型的第一原坐标。 -/
abbrev polynomialMvPoly_4 : IhCases r := .inl 0
/-- 二元型的第二原坐标。 -/
abbrev valuationEqSubring : IhCases r := .inl 1
/-- 第一条分解关系中需要提取幂的坐标 β。 -/
abbrev beta : IhCases r := .inl 2
/-- 第一条分解关系中与 β 的 r 次幂相乘的余因子。 -/
abbrev sEval : IhCases r := .inl 3
/-- 第三条关系中乘以 β 的系数。 -/
abbrev zeta : IhCases r := .inl 4
/-- 第三条关系中乘以辅助乘积的系数。 -/
abbrev inlLead : IhCases r := .inl 5
/-- 第二条关系中各个不同幂次的乘积所乘的余因子。 -/
abbrev sumSm2 : IhCases r := .inl 6
/-- 第四条关系指定的辅助乘积坐标。 -/
abbrev lead : IhCases r := .inl 7
/-- 末条线性组合关系中第一原坐标的系数。 -/
abbrev inlInr_9 : IhCases r := .inl 8
/-- 末条线性组合关系中第二原坐标的系数。 -/
abbrev inlInr_12 : IhCases r := .inl 9
/-- 第二与第四条关系共用的各次幂的底数坐标。 -/
abbrev zRange (j : Fin (r ^ 2 + 1)) : IhCases r := .inr j
end IhCases

/-- 为每个坐标保留相同的 m+1 层。 -/
abbrev arithmeticAux_2 (r m : ℕ) : IhCases r → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

/-- 把五条整式关系代入通用维特向量。 -/
def aevalAevalEq (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) : Pt p (Fin 5) (psIdl K (arithmeticAux_2 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* psIdl K (arithmeticAux_2 r m))) (aevalId p (arithmeticAux_2 r m) K) (ρ j)

/-- 取五条关系在次数限制 k 下生成的子模。 -/
def submodAux_76 (k : ℕ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) : Submodule K (psIdl K (arithmeticAux_2 r m)) :=
  sm15 p K (m + 1) k (aevalAevalEq p K r m ρ)

/-- 将坐标 y 送到其首层的 p^m 次幂。 -/
def grpOver_2 (y : IhCases r) : psIdl K (arithmeticAux_2 r m) := grpOver p (arithmeticAux_2 r m) K (X y)

/-- 从全部坐标中取出代入二元型的两个维特向量。 -/
def aevalEq_29 : Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m)) :=
  ![aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4, aevalId p (arithmeticAux_2 r m) K IhCases.valuationEqSubring]

/-- 将 q 个一次因子的乘积代入五个方程组成的系统。 -/
def mvPolyWittVector_4 (K' : ℕ) {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    Fin 5 → MvPolynomial (IhCases r) (WittVector p K) :=
  mvPolyAux_33 r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

/-- 用原坐标直接对维特系数二元型求值。 -/
def wittVector_16 (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (psIdl K (arithmeticAux_2 r m)) :=
  eval₂ (WittVector.map (C : K →+* psIdl K (arithmeticAux_2 r m))) (aevalEq_29 p K r m) G

/-- 从 q 个一次因子的乘积中删去编号 v 的因子。 -/
def wittVector_14 {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (psIdl K (arithmeticAux_2 r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (aevalId p (arithmeticAux_2 r m) K IhCases.valuationEqSubring - WittVector.map C (θ w) * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4)

end

/-- 取两个原坐标的权和 β^r 所乘项的平均权三者的最大值。 -/
def maxBeta (q r : ℕ) (τ : IhCases r → ℝ) : ℝ :=
  max (τ IhCases.polynomialMvPoly_4) (max (τ IhCases.valuationEqSubring) ((r * τ IhCases.beta + τ IhCases.sEval) / q))

end Arithmetic.AllDegreesForm.FpDual.AlgA
end
end

section -- P.M29530
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (submodAux_85)
open Arithmetic.BinaryForms.AlgA (supportFilter residualPow depAux_2)

/-- 一次型代换后的导数支撑满足给定阶数时，要求从其求值中提出对应的变量幂。 -/
def PrimeWittVectorCond_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : psIdl K (depA 2 (m + 1))) (I : ProjH (depA 2 (m + 1))) (y : IhCases r) (L U : WittVector p (psIdl K (arithmeticAux_2 r m)))
    (N : ℕ), P ∈ submodAux_85 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * idlEqP p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : inrE (arithmeticAux_2 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : inrE (arithmeticAux_2 r m)) ∉ (U.coeff j).vars) →
    ∃ R : psIdl K (arithmeticAux_2 r m),
      ev K (depA 2 (m + 1)) ![L, WittVector.map C θ * L + aevalId p (arithmeticAux_2 r m) K y ^ e * U] (D p K I P) =
        grpOver_2 p K r m y ^ N * R

/-- 若提取了 y 的 N 次幂，则余项的权界减去 Nω(y)。 -/
def PrimeCond_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r) (N : ℕ) (Q R : psIdl K (arithmeticAux_2 r m))
    (ω : IhCases r → ℝ) (γ : ℝ), Q = grpOver_2 p K r m y ^ N * R → Q ∈ smDep p (arithmeticAux_2 r m) K ω γ →
    R ∈ smDep p (arithmeticAux_2 r m) K ω (γ - N * ω y)

/-- 不同变量的幂两两互素，规定如何合并逐个变量的整除性。 -/
def PrimeInjectiveCond : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → IhCases r) (N : Fin n → ℕ)
    (Q : psIdl K (arithmeticAux_2 r m)), Function.Injective y → (∀ j, ∃ R, Q = grpOver_2 p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, grpOver_2 p K r m (y j) ^ N j) * R

/-- 把含关系式的增量分成低权项和余项，要求余项落在指定的乘积子模中。 -/
def PrimeMvPolyCond_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : psIdl K (depA 2 (m + 1))) (x : Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m)))
    (w : WittVector p (psIdl K (arithmeticAux_2 r m))) (D' Λ Γ : ℝ),
    P ∈ smDep p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ smDep p (arithmeticAux_2 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ smDep p (arithmeticAux_2 r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w]) P -
        supportFilter p K m P x ![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] ∈
      submodAux_76 p K r m k ρ * smDep p (arithmeticAux_2 r m) K 1 ((Λ + Γ) * D')

/-- 乘上略去第 v 个因子的乘积所对应的截断乘子，改写原坐标的一次关系。 -/
def PrimeWittVectorCond_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (psIdl K (arithmeticAux_2 r m))),
    WittVector.truncate (m + 1) (wittVector_14 p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          aevalId p (arithmeticAux_2 r m) K IhCases.valuationEqSubring) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) +
          wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)

/-- 对加权齐次式清除分母，要求与低权展开的差由关系式生成，并约束乘子的权。 -/
def PrimeWittVectorCond_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) (j₀ : Fin 5) (c' : WittVector p K)
    (Y w : WittVector p (psIdl K (arithmeticAux_2 r m))) (P : psIdl K (depA 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (wittVector_14 p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) = WittVector.map C c' * aevalAevalEq p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (depAux_2 p (depA 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4).coeff j ∈ smDep p (arithmeticAux_2 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) + Y * w).coeff j ∈ smDep p (arithmeticAux_2 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ smDep p (arithmeticAux_2 r m) K 1 (Γ * p ^ j / p ^ m)) →
    (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (aevalEq_29 p K r m) P -
        ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          supportFilter p K m P
            ![WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4,
              WittVector.map C (θ v) * (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) + Y * w]
            ![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] ∈
      submodAux_76 p K r m k ρ * smDep p (arithmeticAux_2 r m) K 1 ((Λ + Γ + (m + 1) * q) * D)

/-- 将各低权导数的相同因子从低权部分的和中提出。 -/
def PrimeWittVectorCond_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : psIdl K (depA 2 (m + 1))) (y : IhCases r) (L U : WittVector p (psIdl K (arithmeticAux_2 r m)))
    (E' : Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m))) (N : ℕ), P ∈ submodAux_85 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : inrE (arithmeticAux_2 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : inrE (arithmeticAux_2 r m)) ∉ (U.coeff j).vars) →
    ∃ R, supportFilter p K m P ![L, WittVector.map C θ * L + aevalId p (arithmeticAux_2 r m) K y ^ e * U] E' = grpOver_2 p K r m y ^ N * R

/-- 将五个方程中的任一个取零层并迭代弗罗贝尼乌斯，所得多项式的像应属于关系子模。 -/
def PrimeCharPCond_15 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    grpOver p (arithmeticAux_2 r m) K (map (residualPow p K m) (ρ j)) ∈ submodAux_76 p K r m k ρ

end Arithmetic.AllDegreesForm.FpDual.AlgA
end
end

section -- P.M98386
noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.BinaryForms

/-- 将一条维特方程取零层并作弗罗贝尼乌斯迭代，要求其像属于单组关系子模。 -/
def PrimeCharPCond_15 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    grpOver p (arithmeticAux_2 r m) K (map (residualPow p K m) (ρ j)) ∈ submodAux_76 p K r m k ρ

/-- 逐组嵌入时要求同时保留关系子模、零层求值和加权次数界。 -/
def PrimeSubmodCond_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ)
    (ρ : Fin d → Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) (i : Fin d),
    (submodAux_76 p K r m k (ρ i)).map (boxAux_3 p K d r m i).toLinearMap ≤ submodAux_128 p K d r m k ρ ∧
    (∀ f : MvPolynomial (IhCases r) K,
      boxAux_3 p K d r m i (grpOver p (arithmeticAux_2 r m) K f) = grpOver p (arithmeticAux_34 d r m) K (rename (fun y => (y, i)) f)) ∧
    ∀ (τ : IhCases r → ℝ) (x : ℝ) (Q : psIdl K (arithmeticAux_2 r m)), Q ∈ smDep p (arithmeticAux_2 r m) K τ x →
      boxAux_3 p K d r m i Q ∈ smDep p (arithmeticAux_34 d r m) K (fun y => τ y.1) x

/-- 对非零齐次二元型，规定由二元型本身、一个坐标幂和线性关系生成的分解及其次数界。 -/
def MvPolyIsHomogCond_16 : Prop :=
  ∀ (K : Type) [Field K] (d r : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ) (c : K) (i : Fin d),
    h i ≠ 0 → (h i).IsHomogeneous (δ i) → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (IhCases r × Fin d) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ i ∧ Q₃.totalDegree ≤ 2 * G + δ i ∧
      C c ^ G * X (IhCases.polynomialMvPoly_4, i) ^ δ i =
        mvPolyAux_63 K d r h i * Q₁ + X (IhCases.polynomialMvPoly_4, i) ^ G * Q₂ + blockLinearRelation K d r c i * Q₃

/-- 逐组消元完成后，要求所得乘积等于各组第一坐标按总幂次组成的单项式。 -/
def MvPolyMvPolyCond : Prop :=
  ∀ (K : Type) [Field K] (d r zMemO : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ),
    mvPolyAux_43 K d r zMemO E h δ d = ∏ i, X (IhCases.polynomialMvPoly_4, i) ^ totalEliminationExponent d zMemO E δ i

end Arithmetic.BinaryForms.AlgA
end
end

section -- P.M67643
noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial

/-- 从一次因子的乘积中删去第 v 项，保留原来的常系数。 -/
def productOmittingLinearFactor {K : Type} [Field K] {q : ℕ} (g₀ : K) (θ : Fin q → K) (v : Fin q) : MvPolynomial (Fin 2) K :=
  C g₀ * ∏ w ∈ Finset.univ.erase v, (X 1 - C (θ w) * X 0)

/-- 一次因子互异且 N ≥ qC 时，要求将 N 次齐次式表示成各个删项乘积的 C 次幂与齐次系数的乘积之和。 -/
def OmittedFactorPowerDecomposition : Prop :=
  ∀ (K : Type) [Field K] (q C N : ℕ) (g₀ : K) (θ : Fin q → K), 1 ≤ q → g₀ ≠ 0 → Function.Injective θ → q * C ≤ N →
    ∀ P : MvPolynomial (Fin 2) K, P.IsHomogeneous N →
      ∃ h : Fin q → MvPolynomial (Fin 2) K, (∀ v, (h v).IsHomogeneous (N - (q - 1) * C)) ∧
        P = ∑ v, h v * productOmittingLinearFactor g₀ θ v ^ C

end Arithmetic.BinaryForms
end
end

section -- P.M06533
noncomputable section
namespace Arithmetic.BinaryForms.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.BinaryForms

/-- 在一组变量的总次数限制中取十六分之一，作为中间多项式的次数界。 -/
def intermediateDegreeBudget (q r s l m κ : ℕ) : ℕ := cardAux 1 q r s l m κ / 16

/-- 将按根分解的二元型代入五条因子分解关系。 -/
def mvPolyWittVector_4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r K' : ℕ) {q : ℕ} (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) : Fin 5 → MvPolynomial (IhCases r) (WittVector p K) :=
  factorizationRelation (WittVector p K) r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

/-- 乘上第一坐标的公共幂后，要求模去关系子模后提取 β 的幂，并限制商在各组权下的次数。 -/
def PrimeCharPCond_22 : Prop := WittTruncatedMultiplierExists → WittWeightRules → PrimeWittVectorCond_3 → PrimeWittVectorCond_6 → LowWeightExpansionBound → PrimeCond_4 →
  OmittedFactorPowerDecomposition →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardAux 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : psIdl K (depA 2 (m + 1))) (N₀ : ℕ),
    P ∈ submodAux_78 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (depAux_2 p (depA 2 (m + 1))) N₀ →
    ∃ Pt : psIdl K (arithmeticAux_2 r m),
      grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submodMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P -
          grpOver_2 p K r m IhCases.beta ^ submodAux_99 r s l m * Pt ∈
        submodAux_76 p K r m k (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) *
          smDep p (arithmeticAux_2 r m) K 1 (intermediateDegreeBudget q r s l m κ : ℝ) ∧
      Pt ∈ smDep p (arithmeticAux_2 r m) K 1 (intermediateDegreeBudget q r s l m κ : ℝ) ∧
      ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
        Pt ∈ smDep p (arithmeticAux_2 r m) K τ
          ((submodMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submodAux_99 r s l m * τ IhCases.beta)

/-- 规定多项式的像由指定单项式的幂和五条关系式生成。 -/
def PrimeCharPCond_37 : Prop := WittTruncatedMultiplierExists → WittWeightRules → PrimeWittVectorCond_3 → PrimeWittVectorCond_6 → PrimeInjectiveCond → OmittedFactorPowerDecomposition →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardAux 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : psIdl K (depA 2 (m + 1))) (N₀ : ℕ),
    P ∈ submodAux_78 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (depAux_2 p (depA 2 (m + 1))) N₀ →
    ev K _ (aevalEq_29 p K r m) P ∈
      (Submodule.span K {grpOver p (arithmeticAux_2 r m) K (mvPolyAux_93 K r) ^ submodAux_77 s l m} ⊔
          submodAux_76 p K r m k (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M)) *
        smDep p (arithmeticAux_2 r m) K 1 (intermediateDegreeBudget q r s l m κ : ℝ)

/-- 将两个因子提取条件合并，要求齐次二元型的像可写成带公共幂次的有限和。 -/
def PrimeCharPCond_44 : Prop := PrimeWittVectorCond_2 → PrimeCharPCond_22 → PrimeCharPCond_37 → PrimeCharPCond_15 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardAux 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    grpOver p _ K h ∈ submodAux_143 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∃ (n : ℕ) (Pt A : Fin n → psIdl K (arithmeticAux_2 r m)),
      grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submodMaxBeta q s l m *
            grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) -
          ∑ j, grpOver_2 p K r m IhCases.beta ^ submodAux_99 r s l m * Pt j * A j ∈
        submodAux_76 p K r m k (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) *
          smDep p (arithmeticAux_2 r m) K 1 (2 * intermediateDegreeBudget q r s l m κ : ℝ) ∧
      ∀ j, A j ∈ smDep p (arithmeticAux_2 r m) K 1 κ ∧ Pt j ∈ smDep p (arithmeticAux_2 r m) K 1 (2 * intermediateDegreeBudget q r s l m κ : ℝ) ∧
        (∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
          Pt j ∈ smDep p (arithmeticAux_2 r m) K τ
            ((submodMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submodAux_99 r s l m * τ IhCases.beta)) ∧
        Pt j ∈ (Submodule.span K {grpOver_2 p K r m IhCases.lead ^ submodAux_77 s l m} ⊔
            submodAux_76 p K r m k (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M)) *
          smDep p (arithmeticAux_2 r m) K 1 (2 * intermediateDegreeBudget q r s l m κ : ℝ)

/-- 同时代入所有局部根的数据，在 d 组坐标的乘积中验证第一次消元所需的子模归属。 -/
def LocalRootEliminationCriterion : Prop := PrimeCharPCond_44 → PrimeWittVectorCond_2 → PrimeCharPCond_22 → PrimeCharPCond_37 → PrimeCharPCond_15 → PrimeSubmodCond_2 →
  ∀ q s l m κ d r k : ℕ, 1 ≤ d → 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardAux d q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (L : LocalResolutionData p (ResGeo.PFC p) d q)
    (h : Fin d → MvPolynomial (Fin 2) (ResGeo.PFC p)) (δ : Fin d → ℕ),
    (∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ ∧
      grpOver p _ (ResGeo.PFC p) (h i) ∈
        submodAux_143 p (ResGeo.PFC p) m (L.root i) (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s (δ i)) →
    ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
    grpOver p (arithmeticAux_34 d r m) _ (mvPolyAux_43 (ResGeo.PFC p) d r (submodMaxBeta q s l m) (submodMaxBeta_3 d q s l m κ) h δ 0) ∈
      (submodAux_225 p (ResGeo.PFC p) d r m k (L.evalEqZero_4 r (submodMaxBeta_2 q m)) τ (stageDegreeBound d q r s l m κ τ)
          (submodMaxBeta_3 d q s l m κ) 1 ⊔
        submodAux_128 p (ResGeo.PFC p) d r m k (L.evalEqZero_4 r (submodMaxBeta_2 q m))) *
      smDep p (arithmeticAux_34 d r m) _ 1 ((cardAux d q r s l m κ / 2 : ℕ) : ℝ)

end Arithmetic.BinaryForms.AlgA
end
end

section -- P.M43128
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (submodAux_78 submodAux_143 submodMaxBeta submodAux_99 submodAux_77 submodMaxBeta_2 totalDegreeNatDegree cardAux)
open Arithmetic.BinaryForms.AlgA (WittTruncatedMultiplierExists WittWeightRules LowWeightExpansionBound PrimeWittVectorCond_2 depAux_2 intermediateDegreeBudget)
open Arithmetic.BinaryForms (OmittedFactorPowerDecomposition)
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)

/-- 把各个辅助变量的幂相乘，指数取相应分解指数减一。 -/
def mvPolyAux_93 (K : Type) [CommRing K] (r : ℕ) : MvPolynomial (IhCases r) K := ∏ j, X (IhCases.zRange j) ^ (ex r j - 1)

/-- 要求乘上第一坐标的幂后提取 β 的公共幂次，并记录余项的权界。 -/
def PrimeCharPCond_22 : Prop := WittTruncatedMultiplierExists → WittWeightRules → PrimeWittVectorCond_3 → PrimeWittVectorCond_6 → LowWeightExpansionBound → PrimeCond_4 →
  OmittedFactorPowerDecomposition →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardAux 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : psIdl K (depA 2 (m + 1))) (N₀ : ℕ),
    P ∈ submodAux_78 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (depAux_2 p (depA 2 (m + 1))) N₀ →
    ∃ Pt : psIdl K (arithmeticAux_2 r m),
      grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submodMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P -
          grpOver_2 p K r m IhCases.beta ^ submodAux_99 r s l m * Pt ∈
        submodAux_76 p K r m k (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) *
          smDep p (arithmeticAux_2 r m) K 1 (intermediateDegreeBudget q r s l m κ : ℝ) ∧
      Pt ∈ smDep p (arithmeticAux_2 r m) K 1 (intermediateDegreeBudget q r s l m κ : ℝ) ∧
      ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
        Pt ∈ smDep p (arithmeticAux_2 r m) K τ
          ((submodMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submodAux_99 r s l m * τ IhCases.beta)

/-- 要求给定多项式的像由辅助变量乘积的幂和关系式共同生成。 -/
def PrimeCharPCond_37 : Prop := WittTruncatedMultiplierExists → WittWeightRules → PrimeWittVectorCond_3 → PrimeWittVectorCond_6 → PrimeInjectiveCond → OmittedFactorPowerDecomposition →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardAux 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : psIdl K (depA 2 (m + 1))) (N₀ : ℕ),
    P ∈ submodAux_78 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (depAux_2 p (depA 2 (m + 1))) N₀ →
    ev K _ (aevalEq_29 p K r m) P ∈
      (Submodule.span K {grpOver p (arithmeticAux_2 r m) K (mvPolyAux_93 K r) ^ submodAux_77 s l m} ⊔
          submodAux_76 p K r m k (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M)) *
        smDep p (arithmeticAux_2 r m) K 1 (intermediateDegreeBudget q r s l m κ : ℝ)

/-- 合并两种提取条件，将二元型的像写成有界次数的有限和。 -/
def PrimeCharPCond_44 : Prop := PrimeWittVectorCond_2 → PrimeCharPCond_22 → PrimeCharPCond_37 → PrimeCharPCond_15 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardAux 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    grpOver p _ K h ∈ submodAux_143 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∃ (n : ℕ) (Pt A : Fin n → psIdl K (arithmeticAux_2 r m)),
      grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submodMaxBeta q s l m *
            grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) -
          ∑ j, grpOver_2 p K r m IhCases.beta ^ submodAux_99 r s l m * Pt j * A j ∈
        submodAux_76 p K r m k (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) *
          smDep p (arithmeticAux_2 r m) K 1 (2 * intermediateDegreeBudget q r s l m κ : ℝ) ∧
      ∀ j, A j ∈ smDep p (arithmeticAux_2 r m) K 1 κ ∧ Pt j ∈ smDep p (arithmeticAux_2 r m) K 1 (2 * intermediateDegreeBudget q r s l m κ : ℝ) ∧
        (∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
          Pt j ∈ smDep p (arithmeticAux_2 r m) K τ
            ((submodMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submodAux_99 r s l m * τ IhCases.beta)) ∧
        Pt j ∈ (Submodule.span K {grpOver_2 p K r m IhCases.lead ^ submodAux_77 s l m} ⊔
            submodAux_76 p K r m k (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M)) *
          smDep p (arithmeticAux_2 r m) K 1 (4 * intermediateDegreeBudget q r s l m κ : ℝ)

end Arithmetic.AllDegreesForm.FpDual.AlgA
end
end

section -- P.M65678
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (productOmittingLinearFactor)
open Arithmetic.BinaryForms.AlgA (WittTruncatedMultiplierExists WittWeightRules LowWeightExpansionBound supportFilter residualPow)

namespace RootSubPowCharPowTheory

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (p K r m) in
/-- 用一个尺度 λ 同时规定零到 m 层的权界，第 j 层取 λp^j/p^m。 -/
def CoeffSubmodDepCond (ω : IhCases r → ℝ) (lam : ℝ) (x : WittVector p (psIdl K (arithmeticAux_2 r m))) : Prop :=
  ∀ j ≤ m, x.coeff j ∈ smDep p (arithmeticAux_2 r m) K ω (lam * p ^ j / p ^ m)

/-- 放宽单项式的权界得到子模的包含关系。 -/
theorem depBound {ω : IhCases r → ℝ} {γ γ' : ℝ} {Q : psIdl K (arithmeticAux_2 r m)} (h : Q ∈ smDep p (arithmeticAux_2 r m) K ω γ)
    (hγ : γ ≤ γ') : Q ∈ smDep p (arithmeticAux_2 r m) K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hγ

/-- 逐层放宽尺度得到分量条件的单调性。 -/
theorem CoeffSubmodDepCond.mono {ω : IhCases r → ℝ} {lam mvPolyAux_1020 : ℝ} {x : WittVector p (psIdl K (arithmeticAux_2 r m))}
    (h : CoeffSubmodDepCond p K r m ω lam x) (hle : lam ≤ mvPolyAux_1020) : CoeffSubmodDepCond p K r m ω mvPolyAux_1020 x := fun j hj =>
  depBound (h j hj) (by gcongr)

variable {ω : IhCases r → ℝ}

/-- 维特乘积可用两个尺度之和控制。 -/
theorem CoeffSubmodDepCond.mul (hW : WittWeightRules) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (psIdl K (arithmeticAux_2 r m))}
    (hlam : 0 ≤ lam) (hmuImpl : 0 ≤ mu) (hx : CoeffSubmodDepCond p K r m ω lam x) (hy : CoeffSubmodDepCond p K r m ω mu y) :
    CoeffSubmodDepCond p K r m ω (lam + mu) (x * y) := fun j hj =>
  ((hW p K (arithmeticAux_2 r m) m ω hω).1 x y lam mu hlam hmuImpl hx hy j hj).1

/-- 维特和可用两个尺度的最大值控制。 -/
theorem CoeffSubmodDepCond.add (hW : WittWeightRules) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (psIdl K (arithmeticAux_2 r m))}
    (hlam : 0 ≤ lam) (hmuImpl : 0 ≤ mu) (hx : CoeffSubmodDepCond p K r m ω lam x) (hy : CoeffSubmodDepCond p K r m ω mu y) :
    CoeffSubmodDepCond p K r m ω (max lam mu) (x + y) := fun j hj =>
  ((hW p K (arithmeticAux_2 r m) m ω hω).1 x y lam mu hlam hmuImpl hx hy j hj).2.1

/-- 维特差也可用两个尺度的最大值控制。 -/
theorem CoeffSubmodDepCond.midFldGt (hW : WittWeightRules) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (psIdl K (arithmeticAux_2 r m))}
    (hlam : 0 ≤ lam) (hmuImpl : 0 ≤ mu) (hx : CoeffSubmodDepCond p K r m ω lam x) (hy : CoeffSubmodDepCond p K r m ω mu y) :
    CoeffSubmodDepCond p K r m ω (max lam mu) (x - y) := fun j hj =>
  ((hW p K (arithmeticAux_2 r m) m ω hω).1 x y lam mu hlam hmuImpl hx hy j hj).2.2

/-- 常量的每个维特分量均有零权。 -/
theorem CoeffSubmodDepCond.const (hW : WittWeightRules) (hω : ∀ l, 0 ≤ ω l) (c : WittVector p K) :
    CoeffSubmodDepCond p K r m ω 0 (WittVector.map C c) := fun j _ => by
  simpa using (hW p K (arithmeticAux_2 r m) m ω hω).2.2.1 c j

/-- 通用坐标沿用原变量的基础权。 -/
theorem CoeffSubmodDepCond.aevalId (hW : WittWeightRules) (hω : ∀ l, 0 ≤ ω l) (l : IhCases r) :
    CoeffSubmodDepCond p K r m ω (ω l) (aevalId p (arithmeticAux_2 r m) K l) :=
  (hW p K (arithmeticAux_2 r m) m ω hω).2.2.2 l rfl

/-- 从零层的权界得到泰希米勒代表元的所有分量界。 -/
theorem CoeffSubmodDepCond.lamVec (hW : WittWeightRules) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam) {c : psIdl K (arithmeticAux_2 r m)}
    (hc : c ∈ smDep p (arithmeticAux_2 r m) K ω (lam / p ^ m)) : CoeffSubmodDepCond p K r m ω lam (WittVector.teichmuller p c) :=
  (hW p K (arithmeticAux_2 r m) m ω hω).2.1 c lam hlam hc

omit [Fact p.Prime] in
/-- 取 j=0，得到首个系数的权界 λ/p^m。 -/
theorem CoeffSubmodDepCond.hahnEqPS {lam : ℝ} {x : WittVector p (psIdl K (arithmeticAux_2 r m))} (h : CoeffSubmodDepCond p K r m ω lam x) :
    x.coeff 0 ∈ smDep p (arithmeticAux_2 r m) K ω (lam / p ^ m) := by
  simpa using h 0 (Nat.zero_le m)

/-- 用乘积估计归纳得到 n 次幂对应的尺度 nλ。 -/
theorem CoeffSubmodDepCond.pow (hW : WittWeightRules) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam)
    {x : WittVector p (psIdl K (arithmeticAux_2 r m))} (hx : CoeffSubmodDepCond p K r m ω lam x) (n : ℕ) :
    CoeffSubmodDepCond p K r m ω (n * lam) (x ^ n) := by
  induction n with
  | zero =>
    have h1 := CoeffSubmodDepCond.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul hW hω (by positivity) hlam hx

/-- 有限乘积中各因子共同的尺度乘以因子数，给出总尺度。 -/
theorem CoeffSubmodDepCond.inlMemInr (hW : WittWeightRules) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam) {ι : Type}
    (s : Finset ι) (f : ι → WittVector p (psIdl K (arithmeticAux_2 r m))) (hf : ∀ i ∈ s, CoeffSubmodDepCond p K r m ω lam (f i)) :
    CoeffSubmodDepCond p K r m ω (s.card * lam) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := CoeffSubmodDepCond.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_one_mul, add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul hW hω hlam (by positivity)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Degrees

section Free
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (r m) in
/-- 指定要从支撑中排除的 β 的零层变量。 -/
abbrev betaZeroIndex : inrE (arithmeticAux_2 r m) := ⟨(IhCases.beta, 0), Nat.succ_pos m⟩

variable (p K r m) in
/-- 取各层分量都不依赖该变量的维特向量组成的子环。 -/
def betaFreeWittSubring : Subring (WittVector p (psIdl K (arithmeticAux_2 r m))) :=
  (WittVector.map (supported K {v : inrE (arithmeticAux_2 r m) | v ≠ betaZeroIndex r m}).val.toRingHom).range

/-- 将上述子环的归属改写为每个分量多项式的支撑条件。 -/
theorem memBetaFreeWittSubringIff {x : WittVector p (psIdl K (arithmeticAux_2 r m))} :
    x ∈ betaFreeWittSubring p K r m ↔ ∀ j, x.coeff j ∈ supported K {v : inrE (arithmeticAux_2 r m) | v ≠ betaZeroIndex r m} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]

/-- 属于该子环的向量，其任意一个分量都不含所排除的变量。 -/
theorem betaZeroAbsentFromCoeff {x : WittVector p (psIdl K (arithmeticAux_2 r m))} (hx : x ∈ betaFreeWittSubring p K r m) (j : ℕ) :
    betaZeroIndex r m ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (memBetaFreeWittSubringIff.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl

/-- 常数向量的每个分量都不含变量。 -/
theorem constantMemBetaFreeWittSubring (c : WittVector p K) : WittVector.map (C : K →+* psIdl K (arithmeticAux_2 r m)) c ∈ betaFreeWittSubring p K r m :=
  memBetaFreeWittSubringIff.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _

/-- 与 β 不同的通用坐标属于这个子环。 -/
theorem coordMemBetaFreeOfNeBeta {l : IhCases r} (hl : l ≠ IhCases.beta) : aevalId p (arithmeticAux_2 r m) K l ∈ betaFreeWittSubring p K r m :=
  memBetaFreeWittSubringIff.2 fun j => by
    simp only [aevalId, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he => hl (congrArg (fun v : inrE (arithmeticAux_2 r m) => v.1.1) he)
    · exact zero_mem _

/-- 若首项不含指定变量，它的泰希米勒代表元也满足此条件。 -/
theorem teichmullerMemBetaFreeWittSubring {c : psIdl K (arithmeticAux_2 r m)}
    (hc : c ∈ supported K {v : inrE (arithmeticAux_2 r m) | v ≠ betaZeroIndex r m}) :
    WittVector.teichmuller p c ∈ betaFreeWittSubring p K r m :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩

end Free

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

/-- 在不引入新变量的前提下构造截断乘子，用它把给定向量化成首项幂的泰希米勒代表元。 -/
theorem exWittTruncate [CharP K p] (hInv : WittTruncatedMultiplierExists) (y : WittVector p (psIdl K (arithmeticAux_2 r m))) :
    ∃ w : WittVector p (psIdl K (arithmeticAux_2 r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ (ω : IhCases r → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) → CoeffSubmodDepCond p K r m ω lam y →
        CoeffSubmodDepCond p K r m ω (m * lam) w) ∧
      (y ∈ betaFreeWittSubring p K r m → w ∈ betaFreeWittSubring p K r m) := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (arithmeticAux_2 r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1) (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro ω lam hlam hω hy j hj
    simp only [WittVector.coeff_mk, hj, ↓reduceIte]
    exact h2 ω lam hlam hω hy j hj
  · intro hy
    refine memBetaFreeWittSubringIff.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v hvAux => ?_
      rintro rfl
      exact h3 (betaZeroIndex r m) (fun i _ => betaZeroAbsentFromCoeff hy i) j hj hvAux
    · exact zero_mem _

/-- 把二元型的维特求值展开为各一次因子的乘积。 -/
theorem evalBinaryFormAsProduct {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) :
    wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C g₀ * ∏ u, (aevalId p (arithmeticAux_2 r m) K IhCases.valuationEqSubring -
        WittVector.map C (θ u) * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) := by
  simp [wittVector_16, aevalEq_29, eval₂_prod]

/-- 展开第一个方程，比较二元型的求值与 β 的幂乘以辅助坐标。 -/
theorem firstWittRelationFormula {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    aevalAevalEq p K r m (mvPolyWittVector_4 p K r K' g₀ θ s₀ n₀ M) 0 =
      WittVector.map C s₀ ^ r * wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        aevalId p (arithmeticAux_2 r m) K IhCases.beta ^ r * aevalId p (arithmeticAux_2 r m) K IhCases.sEval := by
  rw [evalBinaryFormAsProduct]
  simp [aevalAevalEq, mvPolyWittVector_4, mvPolyAux_33, eval₂_prod]

/-- 将删去第 v 个因子后的乘积取零层，比较它与剩余域上二元型的像。 -/
theorem residueOfOmittedFactorProduct [CharP K p] {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring]
            (productOmittingLinearFactor (residualPow p K m g₀) (fun w => residualPow p K m (θ w)) v)) =
      (wittVector_14 p K r m g₀ θ v).coeff 0 ^ p ^ m := by
  have key : ∀ x : WittVector p (psIdl K (arithmeticAux_2 r m)), x.coeff 0 ^ p ^ m =
      ((iterateFrobenius (psIdl K (arithmeticAux_2 r m)) p m).comp WittVector.constantCoeff) x := fun x => by
    simp [iterateFrobenius_def]
  rw [key, wittVector_14, map_mul, map_prod]
  simp [productOmittingLinearFactor, residualPow, iterateFrobenius_def, grpOver, map_prod]
  left
  refine Finset.prod_congr rfl fun x _ => ?_
  have hsub : ∀ a b : WittVector p (psIdl K (arithmeticAux_2 r m)), (a - b).coeff 0 = a.coeff 0 - b.coeff 0 :=
    fun a b => map_sub WittVector.constantCoeff a b
  rw [hsub, WittVector.mul_coeff_zero, sub_pow_char_pow, mul_pow]
  simp [WittVector.map_coeff]

end Algebra

section Bounds
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : IhCases r → ℝ}

/-- 基础权非负时，用于控制各根的公共权非负。 -/
theorem maxBetaNonneg (hτ : ∀ l, 0 ≤ τ l) : 0 ≤ maxBeta q r τ :=
  (hτ _).trans (le_max_left _ _)

/-- 第一原坐标的权不超过公共权。 -/
theorem firstCoordWeightLeMaxBeta : τ IhCases.polynomialMvPoly_4 ≤ maxBeta q r τ := le_max_left _ _

/-- 第二原坐标的权不超过公共权。 -/
theorem secondCoordWeightLeMaxBeta : τ IhCases.valuationEqSubring ≤ maxBeta q r τ :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- 由公共权定义中的第三项得到 β 的 r 次幂与辅助坐标乘积的权界。 -/
theorem betaLeMaxBeta (hq : 1 ≤ q) :
    r * τ IhCases.beta + τ IhCases.sEval ≤ q * maxBeta q r τ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h : (r * τ IhCases.beta + τ IhCases.sEval) / q ≤ maxBeta q r τ :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [div_le_iff₀ hq'] at h
  linarith

/-- 任意一个一次因子的基础权都不超过公共权。 -/
theorem linearFactorWeightBound (hW : WittWeightRules) (hτ : ∀ l, 0 ≤ τ l) (θ : WittVector p K) :
    CoeffSubmodDepCond p K r m τ (maxBeta q r τ) (aevalId p (arithmeticAux_2 r m) K IhCases.valuationEqSubring -
      WittVector.map C θ * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) := by
  have h := (CoeffSubmodDepCond.aevalId (p := p) (K := K) (m := m) hW hτ IhCases.valuationEqSubring).midFldGt hW hτ (hτ _)
    (by simpa using hτ IhCases.polynomialMvPoly_4) ((CoeffSubmodDepCond.const hW hτ θ).mul hW hτ le_rfl (hτ _) (CoeffSubmodDepCond.aevalId hW hτ IhCases.polynomialMvPoly_4))
  refine h.mono (max_le secondCoordWeightLeMaxBeta ?_)
  simpa using firstCoordWeightLeMaxBeta

/-- 删去一个因子后只剩 q−1 项，逐项应用共同的权界。 -/
theorem omittedFactorProductWeightBound (hW : WittWeightRules) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    CoeffSubmodDepCond p K r m τ (((q : ℝ) - 1) * maxBeta q r τ) (wittVector_14 p K r m g₀ θ v) := by
  have hχ := maxBetaNonneg (q := q) hτ
  have h := (CoeffSubmodDepCond.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (CoeffSubmodDepCond.inlMemInr hW hτ hχ (Finset.univ.erase v) _ fun u _ => linearFactorWeightBound hW hτ (θ u))
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hq, Nat.cast_one, zero_add] at h
  exact h

/-- 全部 q 个因子的乘积至多使用 q 倍公共权。 -/
theorem fullProductWeightBound (hW : WittWeightRules) (hτ : ∀ l, 0 ≤ τ l) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) :
    CoeffSubmodDepCond p K r m τ (q * maxBeta q r τ) (wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
  have hχ := maxBetaNonneg (q := q) hτ
  have h := (CoeffSubmodDepCond.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (CoeffSubmodDepCond.inlMemInr hW hτ hχ Finset.univ _ fun u _ => linearFactorWeightBound hW hτ (θ u))
  rw [Finset.card_univ, Fintype.card_fin, zero_add] at h
  rw [evalBinaryFormAsProduct]
  exact h

/-- 辅助坐标与 β 的 r 次幂的乘积也满足相同上界。 -/
theorem betaPowerCofactorWeightBound (hW : WittWeightRules) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (c : WittVector p K) :
    CoeffSubmodDepCond p K r m τ (q * maxBeta q r τ)
      (WittVector.map C c * aevalId p (arithmeticAux_2 r m) K IhCases.beta ^ r * aevalId p (arithmeticAux_2 r m) K IhCases.sEval) := by
  have hb : 0 ≤ (r : ℝ) * τ IhCases.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  have h := ((CoeffSubmodDepCond.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl hb
    ((CoeffSubmodDepCond.aevalId hW hτ IhCases.beta).pow hW hτ (hτ _) r)).mul hW hτ (by linarith) (hτ _)
      (CoeffSubmodDepCond.aevalId hW hτ IhCases.sEval)
  exact h.mono (by linarith [betaLeMaxBeta (τ := τ) hq])

/-- 由减法取最大值的估计，第一个关系式仍有 q 倍公共权的界。 -/
theorem firstRelationWeightBound (hW : WittWeightRules) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (K' : ℕ) (c : WittVector p K)
    (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    CoeffSubmodDepCond p K r m τ (q * maxBeta q r τ)
      (WittVector.map C c * aevalAevalEq p K r m (mvPolyWittVector_4 p K r K' g₀ θ s₀ n₀ M) 0) := by
  have hχ : 0 ≤ (q : ℝ) * maxBeta q r τ := mul_nonneg (Nat.cast_nonneg _) (maxBetaNonneg hτ)
  have hb : 0 ≤ (r : ℝ) * τ IhCases.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  rw [firstWittRelationFormula, ← map_pow]
  have h1 := (CoeffSubmodDepCond.const (r := r) (m := m) hW hτ (s₀ ^ r)).mul hW hτ le_rfl hχ
    (fullProductWeightBound hW hτ g₀ θ)
  have h2 := ((CoeffSubmodDepCond.aevalId (p := p) (K := K) (m := m) hW hτ IhCases.beta).pow hW hτ (hτ _) r).mul hW hτ
    hb (hτ _) (CoeffSubmodDepCond.aevalId hW hτ IhCases.sEval)
  have h3 := h1.midFldGt hW hτ (by linarith) (by linarith [hτ IhCases.sEval]) h2
  have h4 := (CoeffSubmodDepCond.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl (le_max_of_le_left (by linarith)) h3
  refine h4.mono ?_
  rw [zero_add, zero_add]
  exact max_le le_rfl (betaLeMaxBeta hq)

end Bounds

section Root
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : IhCases r → ℝ}

/-- 同时估计首项幂、经缩放的两个原坐标及增量在每层的权。 -/
theorem scaledCoordinatesAndIncrementBounds (hW : WittWeightRules) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (psIdl K (arithmeticAux_2 r m))} (θ : WittVector p K)
    (hy : CoeffSubmodDepCond p K r m τ (((q : ℝ) - 1) * maxBeta q r τ) y)
    (hw : CoeffSubmodDepCond p K r m τ (m * (((q : ℝ) - 1) * maxBeta q r τ)) w)
    (hY : CoeffSubmodDepCond p K r m τ (q * maxBeta q r τ) Y) (hZImpl : CoeffSubmodDepCond p K r m τ (q * maxBeta q r τ) Z) :
    y.coeff 0 ^ (m + 1) ∈ smDep p (arithmeticAux_2 r m) K τ ((m + 1) * (((q : ℝ) - 1) * maxBeta q r τ) / p ^ m) ∧
    CoeffSubmodDepCond p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) ∧
    CoeffSubmodDepCond p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ)
      (WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) +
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
  have hc : y.coeff 0 ^ (m + 1) ∈ smDep p (arithmeticAux_2 r m) K τ ((m + 1) * (((q : ℝ) - 1) * maxBeta q r τ) / p ^ m) := by
    have := powDep hy.hahnEqPS (m + 1)
    rw [mul_div_assoc]
    push_cast at this
    exact this
  have hL := (CoeffSubmodDepCond.lamVec hW hτ h1 hc).mul hW hτ h1 (hτ _) (CoeffSubmodDepCond.aevalId hW hτ IhCases.polynomialMvPoly_4)
  have hL' : CoeffSubmodDepCond p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) :=
    hL.mono (by nlinarith [firstCoordWeightLeMaxBeta (q := q) (τ := τ)])
  have hMulEqAevalEq := hY.mul hW hτ h3 h2 hw
  have hPointEq := hZImpl.mul hW hτ h3 h2 hw
  have hIsIntegralEq_4 := (CoeffSubmodDepCond.const (r := r) (m := m) hW hτ θ).mul hW hτ le_rfl hΛ hL'
  refine ⟨hc, hL', ?_, hPointEq.mono (le_of_eq (by ring))⟩
  refine (hIsIntegralEq_4.add hW hτ (by linarith) (by linarith) hMulEqAevalEq).mono ?_
  rw [zero_add]
  exact max_le le_rfl (le_of_eq (by ring))

/-- 将缩放因子的剩余幂次补足，结合低权展开的估计得到关于 D 的总权上界。 -/
theorem scaledExpansionWeightBound (hW : WittWeightRules) (betaAux_4 : LowWeightExpansionBound) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (psIdl K (arithmeticAux_2 r m))} (θ : WittVector p K)
    (hy : CoeffSubmodDepCond p K r m τ (((q : ℝ) - 1) * maxBeta q r τ) y)
    (hw : CoeffSubmodDepCond p K r m τ (m * (((q : ℝ) - 1) * maxBeta q r τ)) w)
    (hY : CoeffSubmodDepCond p K r m τ (q * maxBeta q r τ) Y) (hZImpl : CoeffSubmodDepCond p K r m τ (q * maxBeta q r τ) Z)
    (P : psIdl K (depA 2 (m + 1))) (N₀ D : ℕ) (hP : P ∈ smDep p _ K 1 ((N₀ : ℝ) / p ^ m)) (hN : N₀ ≤ p ^ m * D) :
    (y.coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
        supportFilter p K m P
          ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4,
            WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) +
              Y * w]
          ![0, Z * w] ∈
      smDep p (arithmeticAux_2 r m) K τ ((((q : ℝ) - 1) * ((m + 1) * D) + D) * maxBeta q r τ) := by
  obtain ⟨hc, hL, hx1, hPointEq⟩ := scaledCoordinatesAndIncrementBounds hW hτ hq θ hy hw hY hZImpl
  have hχ : 0 ≤ maxBeta q r τ := maxBetaNonneg hτ
  have hq1Aux : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hΛ : 0 ≤ ((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ := mul_nonneg (by nlinarith) hχ
  have hlowAux := betaAux_4 p K (arithmeticAux_2 r m) m τ P
    ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4,
      WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) +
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

section -- P.M73381
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm

namespace PrimeCond_4

/-- 选取变量 y 的第零层指标。 -/
abbrev bottomA (r m : ℕ) (y : IhCases r) : inrE (arithmeticAux_2 r m) := ⟨(y, 0), Nat.succ_pos m⟩

/-- 零层代换把变量送到第零坐标的 p^m 次幂。 -/
theorem residueVariableAsFrobeniusPower (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r) :
    grpOver_2 p K r m y = X (bottomA r m y) ^ p ^ m := by
  simp [grpOver_2, grpOver, aevalId, arithmeticAux_2, bottomA]

/-- 进一步取 N 次幂，得到指数为 Np^m 的单项式。 -/
theorem residueVariablePowerAsMonomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r) (N : ℕ) :
    grpOver_2 p K r m y ^ N = monomial (Finsupp.single (bottomA r m y) (p ^ m * N)) 1 := by
  rw [residueVariableAsFrobeniusPower, ← pow_mul, X_pow_eq_monomial]

/-- 将单项式指数乘以第零层的归一化权，抵消 p^m。 -/
theorem finsuppEqMul_2 (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : IhCases r) (N : ℕ) (ω : IhCases r → ℝ) :
    idlEqP p ω (Finsupp.single (bottomA r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul]
  simp only [natBd, arithmeticAux_2]
  push_cast
  field_simp
  ring

end PrimeCond_4

open PrimeCond_4 in
/-- 把商的支撑平移到乘积的支撑，扣除被提取因子的权 Nω(y)。 -/
theorem weightBoundAfterDividingPower : PrimeCond_4 := by
  intro p _ K _ r m y N Q R ω γ hQ hmem
  rw [smDep, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (bottomA r m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, residueVariablePowerAsMonomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have hdegAux : idlEqP p ω (Finsupp.single (bottomA r m y) (p ^ m * N) + a) ≤ γ := hmem (Finset.mem_coe.mpr hs)
  rw [mLeAdd, finsuppEqMul_2] at hdegAux
  show idlEqP p ω a ≤ γ - N * ω y
  linarith

end Arithmetic.AllDegreesForm.FpDual.AlgA
end
end

section -- P.M15894
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (submodAux_78 submodMaxBeta submodAux_99 submodAux_77 submodMaxBeta_2 totalDegreeNatDegree cardAux submodMaxBeta_4 submodMaxBeta_3 submodAux_85 OmittedFactorPowerDecomposition)
open Arithmetic.BinaryForms.AlgA (WittTruncatedMultiplierExists WittWeightRules LowWeightExpansionBound depAux_2 intermediateDegreeBudget supportFilter residualPow)

namespace PrimeCharPCond_22
open RootSubPowCharPowTheory

section Misc
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

/-- 将按层号给出的整数权除以 p^m，得到归一化权。 -/
theorem sum14 (a : ProjH (depA 2 (m + 1))) :
    idlEqP p 1 a = (Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a : ℝ) / p ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, depAux_2, natBd, Pi.one_apply, one_mul, smul_eq_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [depA]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
  ring

/-- 非零齐次式的支撑非空。由任一支撑项可在整数权 N₀ 与归一化权界 D 之间比较，得到 N₀ ≤ p^m D。 -/
theorem homogeneousWeightComparison {P : psIdl K (depA 2 (m + 1))} {N₀ : ℕ}
    (hP : P.IsWeightedHomogeneous (depAux_2 p (depA 2 (m + 1))) N₀) :
    P ∈ smDep p _ K 1 ((N₀ : ℝ) / p ^ m) ∧
      ∀ D : ℕ, P ≠ 0 → P ∈ smDep p _ K 1 (D : ℝ) → N₀ ≤ p ^ m * D := by
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hdegAux : ∀ a ∈ P.support, idlEqP p 1 a = (N₀ : ℝ) / p ^ m := fun a ha => by
    rw [sum14, hP (mem_support_iff.1 ha)]
  refine ⟨depIffSupp.2 fun a ha => (hdegAux a ha).le, fun D hNeA hD => ?_⟩
  obtain ⟨a, ha⟩ : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hNeA (support_eq_empty.1 h)
  have h := depIffSupp.1 hD a ha
  rw [hdegAux a ha, div_le_iff₀ hp0] at h
  exact_mod_cast (by linarith : (N₀ : ℝ) ≤ (p : ℝ) ^ m * D)

/-- 单个变量在零层代换下保持其基础权。 -/
theorem residueVariableWeightBound (ω : IhCases r → ℝ) (y : IhCases r) : grpOver_2 p K r m y ∈ smDep p (arithmeticAux_2 r m) K ω (ω y) := by
  have h := PrimeCond_4.residueVariablePowerAsMonomial p K r m y 1
  rw [pow_one] at h
  rw [h]
  refine depIffSupp.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), PrimeCond_4.finsuppEqMul_2]
  simp

/-- 次数 n 的齐次二元型代入两个原坐标后，权至多为公共权的 n 倍。 -/
theorem binaryFormResidueWeightBound {q : ℕ} {τ : IhCases r → ℝ} {h : MvPolynomial (Fin 2) K} {n : ℕ} (hh : h.IsHomogeneous n) :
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
  refine depBound (mulDep (powDep (residueVariableWeightBound τ IhCases.polynomialMvPoly_4) (d 0))
    (powDep (residueVariableWeightBound τ IhCases.valuationEqSubring) (d 1))) ?_
  rw [← hw]
  push_cast
  nlinarith [firstCoordWeightLeMaxBeta (q := q) (τ := τ), secondCoordWeightLeMaxBeta (q := q) (τ := τ),
    (Nat.cast_nonneg (d 0) : (0 : ℝ) ≤ d 0), (Nat.cast_nonneg (d 1) : (0 : ℝ) ≤ d 1)]

/-- 把新乘子 H 的权界加入已有的乘子界。 -/
theorem mulMemWeightedSubmoduleProduct {I : Submodule K (psIdl K (arithmeticAux_2 r m))} {a b : ℝ} {x H : psIdl K (arithmeticAux_2 r m)}
    (hx : x ∈ I * smDep p (arithmeticAux_2 r m) K 1 a) (hH : H ∈ smDep p (arithmeticAux_2 r m) K 1 b) :
    H * x ∈ I * smDep p (arithmeticAux_2 r m) K 1 (a + b) := by
  refine Submodule.mul_induction_on hx (fun i hi n hn => ?_) (fun x y hx hy => ?_)
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [add_comm]; exact mulDep hH hn)
  · rw [mul_add]
    exact add_mem hx hy

end Misc

section NumHt

/-- 比较提取因子时用到的两个幂次，较大的至少为较小的 q 倍。 -/
theorem compareExtractionExponents {q s l m : ℕ} (hl : 5 * s + 2 ≤ l) : q * submodMaxBeta_4 s l m ≤ submodMaxBeta q s l m := by
  unfold submodMaxBeta_4 totalDegreeNatDegree submodMaxBeta submodMaxBeta_2 submodAux_77
  have h : 2 * (l + s) ≤ 4 * (l - (2 * s + 1)) := by omega
  calc q * ((m + 1) * (2 * sm26 m * (l + s))) = q * (m + 1) * sm26 m * (2 * (l + s)) := by ring
    _ ≤ q * (m + 1) * sm26 m * (4 * (l - (2 * s + 1))) := Nat.mul_le_mul_left _ h
    _ = 4 * q * (m + 1) * (sm26 m * (l - (2 * s + 1))) := by ring

/-- 若可提取幂次为正，便可按实数减法估计扣除损失后的指数。 -/
theorem extractionExponentAfterLoss {r s l m : ℕ} (hr : 2 ≤ r) (hl : 5 * s + 2 ≤ l) :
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

/-- 所有基础权取一时，公共权至多为 r+1。 -/
theorem maxBetaUnitWeightBound {q r : ℕ} (hq : 1 ≤ q) : maxBeta q r 1 ≤ r + 1 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  unfold maxBeta
  simp only [Pi.one_apply, mul_one]
  refine max_le (by linarith) (max_le (by linarith) ?_)
  exact div_le_self (by linarith) hq'

/-- 将两种公共幂次之和乘以 3q(r+1)，仍在中间次数界内。 -/
theorem combinedPowersWithinDegreeBudget {q r s l m κ : ℕ} (hr : 2 ≤ r) :
    3 * q * (r + 1) * (submodMaxBeta_4 s l m + submodMaxBeta q s l m) ≤ intermediateDegreeBudget q r s l m κ := by
  unfold intermediateDegreeBudget
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 48 * (r + 1) ≤ 100 * r ^ 4 := by nlinarith [pow_le_pow_left₀ (Nat.zero_le 2) hr 3]
  unfold cardAux
  have hle : submodMaxBeta_4 s l m + submodMaxBeta q s l m ≤
      submodMaxBeta_2 q m + submodMaxBeta_4 s l m + submodMaxBeta q s l m + submodMaxBeta_3 1 q s l m κ (1 + 1) := by omega
  calc 3 * q * (r + 1) * (submodMaxBeta_4 s l m + submodMaxBeta q s l m) * 16
      = q * (48 * (r + 1)) * (submodMaxBeta_4 s l m + submodMaxBeta q s l m) := by ring
    _ ≤ q * (100 * r ^ 4) * (submodMaxBeta_2 q m + submodMaxBeta_4 s l m + submodMaxBeta q s l m + submodMaxBeta_3 1 q s l m κ (1 + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) hle
    _ = 100 * 1 * q * r ^ 4 * (submodMaxBeta_2 q m + submodMaxBeta_4 s l m + submodMaxBeta q s l m + submodMaxBeta_3 1 q s l m κ (1 + 1)) := by
      ring

end NumHt

section GenLogCond

/-- 将截断乘子、各根处的换元和剩余单项式的次数分别求和，验证两种表示共用同一个界。 -/
theorem disjointUnionBound {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    (((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r 1 + m * (((q : ℝ) - 1) * maxBeta q r 1) + (m + 1) * q) *
          (totalDegreeNatDegree s l m : ℝ) +
        ((submodMaxBeta q s l m - (q - 1) * submodMaxBeta_4 s l m : ℕ) : ℝ) * maxBeta q r 1 ≤ intermediateDegreeBudget q r s l m κ ∧
      (submodMaxBeta q s l m + totalDegreeNatDegree s l m : ℝ) * maxBeta q r 1 ≤ intermediateDegreeBudget q r s l m κ := by
  have hχ : maxBeta q r 1 ≤ r + 1 := maxBetaUnitWeightBound hq
  have hValueEqZero_20 : 0 ≤ maxBeta q r 1 := maxBetaNonneg fun _ => zero_le_one
  have hcap : ((3 * q * (r + 1) * (submodMaxBeta_4 s l m + submodMaxBeta q s l m) : ℕ) : ℝ) ≤ intermediateDegreeBudget q r s l m κ := by
    exact_mod_cast combinedPowersWithinDegreeBudget hr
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
  have e4 : ((submodMaxBeta q s l m - (q - 1) * submodMaxBeta_4 s l m : ℕ) : ℝ) * maxBeta q r 1 ≤ submodMaxBeta q s l m * (r + 1) :=
    mul_le_mul hK hχ hValueEqZero_20 hK0
  constructor
  · calc _ ≤ (3 * ((m + 1) * q * (r + 1))) * (totalDegreeNatDegree s l m : ℝ) + submodMaxBeta q s l m * (r + 1) :=
          (add_le_add) (mul_le_mul_of_nonneg_right (by linarith) hD0) e4
      _ ≤ 3 * q * (r + 1) * ((m + 1) * totalDegreeNatDegree s l m + submodMaxBeta q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1)) (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ intermediateDegreeBudget q r s l m κ := hcap
  · calc (submodMaxBeta q s l m + totalDegreeNatDegree s l m : ℝ) * maxBeta q r 1 ≤ (submodMaxBeta q s l m + totalDegreeNatDegree s l m) * (r + 1) :=
          mul_le_mul_of_nonneg_left hχ (by positivity)
      _ ≤ 3 * q * (r + 1) * ((m + 1) * totalDegreeNatDegree s l m + submodMaxBeta q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1)) (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0,
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0)
              (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ intermediateDegreeBudget q r s l m κ := hcap

/-- 利用规模假设得到输入多项式所需的总次数界。 -/
theorem kBound {q r s l m κ k : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) (hk : cardAux 1 q r s l m κ ≤ k) :
    totalDegreeNatDegree s l m ≤ k := by
  have h1 := combinedPowersWithinDegreeBudget (q := q) (s := s) (l := l) (m := m) (κ := κ) hr
  have h2 : intermediateDegreeBudget q r s l m κ ≤ cardAux 1 q r s l m κ := Nat.div_le_self _ _
  have h3 : totalDegreeNatDegree s l m ≤ submodMaxBeta_4 s l m := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  have h4 : submodMaxBeta_4 s l m + submodMaxBeta q s l m ≤ 3 * q * (r + 1) * (submodMaxBeta_4 s l m + submodMaxBeta q s l m) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

end GenLogCond

end PrimeCharPCond_22

open PrimeCharPCond_22 RootSubPowCharPowTheory in
/-- 先处理零多项式。其余情形对各根分别清除分母，将二元型按删去一个因子的乘积分解，再提取 β 的公共幂并控制余项。 -/
theorem extractCommonBetaPower : PrimeCharPCond_22 := by
  intro hInv hW hRoot finrankLog_3 betaAux_4 hRootAux_24 overAux_24 q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P N₀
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
  have hframe : ∀ v, P ∈ submodAux_85 p K m (θ v) r (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * l - s * r)) := by
    intro v
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v r (by omega) (by nlinarith)
  obtain ⟨hMvPolyEqZero_2, hdAux⟩ := homogeneousWeightComparison hhom
  have hN : N₀ ≤ p ^ m * totalDegreeNatDegree s l m := hdAux _ hP0 hPdeg
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * s₀ ^ r = 1 :=
    ⟨(↑hs₀.unit⁻¹ : WittVector p K) ^ r, by rw [← mul_pow, IsUnit.val_inv_mul, one_pow]⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (psIdl K (arithmeticAux_2 r m)),
      Y = WittVector.map C c' * aevalId p (arithmeticAux_2 r m) K IhCases.beta ^ r * aevalId p (arithmeticAux_2 r m) K IhCases.sEval := ⟨_, rfl⟩
  have hCardEqBy_4 : ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) → CoeffSubmodDepCond p K r m τ (q * maxBeta q r τ) Y := fun τ hτ => by
    rw [hY]
    exact betaPowerCofactorWeightBound hW hτ hq c'
  have hsplit : wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * aevalAevalEq p K r m (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) 0 + Y := by
    have h1 : WittVector.map (C : K →+* psIdl K (arithmeticAux_2 r m)) c' * WittVector.map C s₀ ^ r = 1 := by
      rw [← map_pow, ← map_mul, hc', map_one]
    rw [firstWittRelationFormula, hY]
    linear_combination (-wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  choose w hw1 hw2Aux hPowEq_11 using fun v => exWittTruncate (r := r) (m := m) hInv (wittVector_14 p K r m g₀ θ v)
  have hWittVectorEq_5 : ∀ v, wittVector_14 p K r m g₀ θ v ∈ betaFreeWittSubring p K r m := fun v =>
    Subring.mul_mem _ (constantMemBetaFreeWittSubring g₀) (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (coordMemBetaFreeOfNeBeta (by simp)) (Subring.mul_mem _ (constantMemBetaFreeWittSubring _) (coordMemBetaFreeOfNeBeta (by simp))))
  have hdivAux : ∀ v, ∃ R, supportFilter p K m P
      ![WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) * aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4,
        WittVector.map C (θ v) * (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) + Y * w v]
      ![0, WittVector.map C c' * aevalAevalEq p K r m (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) 0 * w v] =
        grpOver_2 p K r m IhCases.beta ^ submodAux_99 r s l m * R := by
    intro v
    have hMulEqAevalEq : Y * w v = aevalId p (arithmeticAux_2 r m) K IhCases.beta ^ r *
        (WittVector.map C c' * aevalId p (arithmeticAux_2 r m) K IhCases.sEval * w v) := by
      rw [hY]
      ring
    rw [hMulEqAevalEq]
    have hc : (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : inrE (arithmeticAux_2 r m) | x ≠ betaZeroIndex r m} :=
      Subalgebra.pow_mem _ (memBetaFreeWittSubringIff.1 (hWittVectorEq_5 v) 0) _
    have hL := Subring.mul_mem _ (teichmullerMemBetaFreeWittSubring hc) (coordMemBetaFreeOfNeBeta (p := p) (K := K) (r := r) (m := m)
      (l := IhCases.polynomialMvPoly_4) (by simp))
    have hU := Subring.mul_mem _ (Subring.mul_mem _ (constantMemBetaFreeWittSubring c') (coordMemBetaFreeOfNeBeta (p := p) (K := K)
      (r := r) (m := m) (l := IhCases.sEval) (by simp))) (hPowEq_11 v (hWittVectorEq_5 v))
    exact finrankLog_3 p K r m (θ v) r _ P IhCases.beta _ _ _ (submodAux_99 r s l m) (hframe v) (extractionExponentAfterLoss hr hl)
      fun j _ => ⟨betaZeroAbsentFromCoeff hL j, betaZeroAbsentFromCoeff hU j⟩
  choose R hR using hdivAux
  have hq1Aux : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hDegLeMul : ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) → ∀ v,
      ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R v ∈
        smDep p (arithmeticAux_2 r m) K τ ((((q : ℝ) - 1) * ((m + 1) * (totalDegreeNatDegree s l m : ℝ)) + totalDegreeNatDegree s l m) *
          maxBeta q r τ - submodAux_99 r s l m * τ IhCases.beta) := by
    intro τ hτ v
    have hy := omittedFactorProductWeightBound (m := m) hW hτ hq g₀ θ v
    have hdegAux := scaledExpansionWeightBound hW betaAux_4 hτ hq (θ v) hy
      (hw2Aux v τ _ (mul_nonneg hq1Aux (maxBetaNonneg hτ)) hτ hy)
      (hCardEqBy_4 τ hτ) (firstRelationWeightBound hW hτ hq (submodMaxBeta_2 q m) c' g₀ θ s₀ n₀ M)
      P N₀ (totalDegreeNatDegree s l m) hMvPolyEqZero_2 hN
    refine hRootAux_24 p K r m IhCases.beta (submodAux_99 r s l m) _ _ τ _ ?_ hdegAux
    rw [hR v]
    ring
  have hg' : residualPow p K m g₀ ≠ 0 := (hg₀.map (residualPow p K m)).ne_zero
  have sqLeTheta : Function.Injective fun v => residualPow p K m (θ v) := fun a b h => hθ (iterateFrobenius_inj K p m h)
  obtain ⟨hh, permAux_12, hsum⟩ := overAux_24 K q (submodMaxBeta_4 s l m) (submodMaxBeta q s l m) (residualPow p K m g₀)
    (fun v => residualPow p K m (θ v)) hq hg' sqLeTheta (compareExtractionExponents hl) (X 0 ^ submodMaxBeta q s l m) (isHomogeneous_X_pow _ _)
  have hEq34 : grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submodMaxBeta q s l m = ∑ v, grpOver p (arithmeticAux_2 r m) K
      (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
        (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) := by
    have h := congrArg (fun f => grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] f)) hsum
    simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, residueOfOmittedFactorProduct] at h
    rw [grpOver_2, h]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← pow_mul, submodMaxBeta_4]
  obtain ⟨coeff52, hCardEq_17⟩ := disjointUnionBound (s := s) (l := l) (m := m) (κ := κ) hq hr
  have hKC : (q - 1) * submodMaxBeta_4 s l m ≤ submodMaxBeta q s l m :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (compareExtractionExponents hl)
  have hMulEq_94 : ((submodMaxBeta q s l m - (q - 1) * submodMaxBeta_4 s l m : ℕ) : ℝ) =
      submodMaxBeta q s l m - ((q : ℝ) - 1) * ((m + 1) * totalDegreeNatDegree s l m) := by
    rw [Nat.cast_sub hKC, Nat.cast_mul, Nat.cast_sub hq]
    unfold submodMaxBeta_4
    push_cast
    ring
  have hBeta : ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
      ∑ v, grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
          (((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R v) ∈
        smDep p (arithmeticAux_2 r m) K τ ((submodMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ -
          submodAux_99 r s l m * τ IhCases.beta) := by
    intro τ hτ
    refine Submodule.sum_mem _ fun v _ => depBound (mulDep (binaryFormResidueWeightBound (q := q) (permAux_12 v)) (hDegLeMul τ hτ v)) ?_
    rw [hMulEq_94]
    nlinarith
  refine ⟨_, ?_, depBound (hBeta 1 fun _ => zero_le_one) ?_, hBeta⟩
  · rw [hEq34, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun v _ => ?_
    have hτ1 : ∀ l : IhCases r, (0 : ℝ) ≤ (1 : IhCases r → ℝ) l := fun _ => zero_le_one
    have hy := omittedFactorProductWeightBound (m := m) hW hτ1 hq g₀ θ v
    have hw := hw2Aux v 1 _ (mul_nonneg hq1Aux (maxBetaNonneg hτ1)) hτ1 hy
    obtain ⟨-, hL, hx1, -⟩ := scaledCoordinatesAndIncrementBounds hW hτ1 hq (θ v) hy hw (hCardEqBy_4 1 hτ1)
      (firstRelationWeightBound hW hτ1 hq (submodMaxBeta_2 q m) c' g₀ θ s₀ n₀ M)
    have h1 := hRoot p K r m k q g₀ θ v (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) 0 c' Y (w v) P N₀
      (totalDegreeNatDegree s l m) _ _ (hw1 v) hsplit hhom hN (by exact_mod_cast kBound hq hr hk)
      (mul_nonneg (by nlinarith) (maxBetaNonneg hτ1)) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg hq1Aux (maxBetaNonneg hτ1))) hL hx1 hw
    have h2 := mulMemWeightedSubmoduleProduct h1 (binaryFormResidueWeightBound (q := q) (τ := 1) (permAux_12 v))
    have h3 : grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
        (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) *
          ev K (depA 2 (m + 1)) (aevalEq_29 p K r m) P -
        grpOver_2 p K r m IhCases.beta ^ submodAux_99 r s l m *
          (grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
            (((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R v)) =
        grpOver p (arithmeticAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) *
            ev K (depA 2 (m + 1)) (aevalEq_29 p K r m) P -
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) *
            supportFilter p K m P
              ![WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4,
                WittVector.map C (θ v) * (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  aevalId p (arithmeticAux_2 r m) K IhCases.polynomialMvPoly_4) + Y * w v]
              ![0, WittVector.map C c' * aevalAevalEq p K r m (mvPolyWittVector_4 p K r (submodMaxBeta_2 q m) g₀ θ s₀ n₀ M) 0 *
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

import Conjectures.Goldbach.AlreadSumProduct.BlowupSubstitution
import Conjectures.Goldbach.AlreadSumProduct.CharacteristicPElimination2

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

/-! 控制局部坐标代换产生的次数变化。利用极小多项式描述代数扩张。 -/

/- P.M25699 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open Arithmetic Arithmetic.submoduleMatrix.Core MvPolynomial NumberField IsDedekindDomain
/-- 取值为 ∑ a ∈ P.support, (P.coeff a).natAbs。 -/ def supportCoeff {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 规定 P.totalDegree ≤ b 等条件。 -/ def MatDer (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ supportCoeff P ≤ X ^ b
/-- 规定 q.natDegree ≤ b 等条件。 -/ def NatDegreeCoeffCond (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, MatDer X b (q.coeff k)
/-- 规定 MatDer X b 𝓜.dl 等条件。 -/ def ArithSubmodMatrixCond_8 (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : BinGauss Empty s Φ B) : Prop :=
  MatDer X b 𝓜.dl ∧ NatDegreeCoeffCond X b 𝓜.W ∧ (∀ f, NatDegreeCoeffCond X b (𝓜.el f) ∧ NatDegreeCoeffCond X b (𝓜.mp f)) ∧ ∀ β, MatDer X b (𝓜.P β)
section Symbols
variable {L : Type} [Field L]
/-- 用差定义 arithmeticSubmodMatrix_2。 -/ def arithmeticSubmodMatrix_2 : Fin 3 → L → L := ![fun x => x, fun x => 1 - x, fun x => x⁻¹]
/-- 用幂定义 arithmeticSubmodMatrix_5。 -/ def arithmeticSubmodMatrix_5 : Fin 3 → L → L := ![fun _ => 1, fun _ => -1, fun x => -(x ^ 2)⁻¹]
/-- 汇集 perm、coord 等数据。 -/ structure PermEquivPermData (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  coord : Fin 3
  start : Fin d
  algMap17 : Fin d.factorial
  shift : Bool
deriving DecidableEq, Fintype
variable {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
/-- 规定 (b.algMap17 : ℕ) = 0。 -/ def PermEquivPermData.ShiftCond (b : PermEquivPermData d) : Prop := b.shift = true → (b.algMap17 : ℕ) = 0
/-- 用阶乘定义 algMap。 -/ def PermEquivPermData.algMap (b : PermEquivPermData d) : L :=
  (∑ j ∈ Finset.range d.factorial, ζ ^ (j * (b.algMap17 : ℕ)) * arithmeticSubmodMatrix_2 b.coord (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0
/-- 取值为 b.algMap ζ x ^ d.factorial。 -/ def PermEquivPermData.val (b : PermEquivPermData d) : L := b.algMap ζ x ^ d.factorial
/-- 用有限和定义 evalLeUniv。 -/ def PermEquivPermData.evalLeUniv (b : PermEquivPermData d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.algMap17 : ℕ)) * arithmeticSubmodMatrix_5 b.coord (x ((b.perm ^ j) b.start))) • g ((b.perm ^ j) b.start)
/-- 用阶乘定义 matrixDependent。 -/ def matrixDependent (H : Fin s → PermEquivPermData d) : L :=
  (Matrix.of fun a => ((d.factorial : L) / (H a).algMap ζ x) • (H a).evalLeUniv ζ x g).det
/-- 汇集 prim、ne 等数据。 -/ structure FilterH : Prop where
  prim : IsPrimitiveRoot ζ d.factorial
  ne : ∀ i, x i ≠ 0 ∧ x i ≠ 1
  hValueNeZero_9 : ∀ b : PermEquivPermData d, b.evalLeUniv ζ x g ≠ 0 → b.algMap ζ x ≠ 0
/-- 规定 γ ζ = ζ 等条件。 -/ def SubmodCond_5 [NumberField L] (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) : Prop := γ ζ = ζ ∧ ∀ i, γ (x i) = x (π i)
end Symbols
section primeAlgNumbers
variable {L : Type} [Field L] [NumberField L]
/-- 用赋值定义 valuationAux_6。 -/ def valuationAux_6 {d s : ℕ} (ζ : L) (x : Fin d → L) (w : PrA L) (H : Fin s → PermEquivPermData d) : ℝ := by
  classical exact if ∀ a, w.valuation L ((H a).algMap ζ x) = 1 then 0 else 1
/-- 规定 ValCond_2 w γ 等条件。 -/ def SubgroupZpowersCond (w : PrA L) (γ : L ≃ₐ[ℚ] L) : Prop := ValCond_2 w γ ∧ ∀ h, ValCond_2 w h → h ∈ Subgroup.zpowers γ
/-- 用最大值定义 maxAux_10。 -/ def maxAux_10 (v : L → ℝ) (y : L) : ℝ := max (v y) 0 + max (v (1 - y)) 0 - max (-v y) 0
end primeAlgNumbers
/-- 要求存在 w 等，使所列约束同时成立。 -/ def NumFieldIsGaloisCond_2 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d),
    Module.finrank ℚ F = d → FilterH ζ (fun i => σ i x₀) g → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ (w : Nat.Primes → PrA L) (H : Nat.Primes → Fin s → PermEquivPermData d) (τ : L →+* ℂ) (SmIndepH : Fin s → PermEquivPermData d),
      (∀ q : Nat.Primes, Over (w q) q ∧ matrixDependent ζ (fun i => σ i x₀) g (H q) ≠ 0 ∧ (∀ a, (H q a).ShiftCond) ∧
        ((q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H q a).perm = 1) ∧
        (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, SubgroupZpowersCond (w q) γ ∧ SubmodCond_5 ζ (fun i => σ i x₀) γ π ∧ ∀ a, (H q a).perm = π)) ∧
      matrixDependent ζ (fun i => σ i x₀) g SmIndepH ≠ 0 ∧ (∀ a, (SmIndepH a).perm = 1 ∧ (SmIndepH a).ShiftCond) ∧
      s * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) -
          4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 ≤
        (∑ᶠ q : Nat.Primes, (-pMemIdeal (w q) q (matrixDependent ζ (fun i => σ i x₀) g (H q)) -
          valuationAux_6 ζ (fun i => σ i x₀) (w q) (H q)) * Real.log (q : ℕ)) +
          Real.log ‖τ (matrixDependent ζ (fun i => σ i x₀) g SmIndepH)‖
/-- 规定 γ (b.val ζ x) = b.val ζ x。 -/ def NumFieldIsPrimitiveRootCond : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L) (b : PermEquivPermData d),
    IsPrimitiveRoot ζ d.factorial → b.ShiftCond → SubmodCond_5 ζ x γ b.perm → γ (b.val ζ x) = b.val ζ x
/-- 由 Fin 构造 Frame。 -/ abbrev Frame (d s : ℕ) := Fin s → Option (PermEquivPermData d)
/-- 由 Bool 构造 ArithSubmodMatrixCarrier_2。 -/ abbrev ArithSubmodMatrixCarrier_2 (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ PermEquivPermData d ⊕ PermEquivPermData d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)
/-- 汇集 theoremProved、ne 等数据。 -/ structure ModelEmptyNumFieldPermData {s : ℕ} {Φ B : Type} (𝓜 : BinGauss Empty s Φ B) (b : ℕ) (t : Fin s → ℚ) (L : Type) [Field L]
    [NumberField L] (ϑ : L) : Prop where
  theoremProved : 𝓜.ValConj Empty.elim
  ne : polynomialAlgNumbers Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (polynomialAlgNumbers Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (polynomialAlgNumbers Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (polynomialAlgNumbers Empty.elim fun i => (t i : L))).Splits
  root : sub4 Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0
/-- 规定给定约束下非零消失多项式的存在性。 -/ def MvPolyCardCond_4 (d : ℕ) (zilberHeights : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : BinGauss Empty s (ArithSubmodMatrixCarrier_2 d s S) S) (X b m : ℕ) (J : ℝ) (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → PrA L) (β : Nat.Primes → S)
    (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → ArithSubmodMatrixCond_8 X b 𝓜 → rkBd3 b m * Real.log X ≤ J → ModelEmptyNumFieldPermData 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i, ValSubringIdealCond (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (pMemIdeal (w q) q (𝓜.val Empty.elim t ϑ (𝓜.primrecGtUnpair2 (β q))) -
        𝓜.inlEqOne Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.primrecGtUnpair2 βi))‖ →
    ValSMon (zilberHeights b) m J t
/-- 要求存在 zilberHeights 等，使所列约束同时成立。 -/ def FinrankBoundCond_5 : Prop :=
  ModelHeightCond → ∀ d, ∃ (zilberHeights : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ), ∀ G : ℕ → ℕ, (∀ b, zilberHeights b ≤ G b) → MvPolyCardCond_4 d G rkBd3
/-- 用系数定义 lmulCharpoly。 -/ def lmulCharpoly {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i
/-- 要求存在 H 使 H ≠ 0。 -/ def MvPolyAevalCond_2 (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ MatDer X κ H ∧ aeval t H = 0
/-- 汇集 left、right 等数据。 -/ structure MvPIsLeft (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧ ∀ i j, (right i j).natAbs ≤ X ^ b
  scale : ℤ
  hScaleDistinct : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  eqnMonic : ∀ i, (eqn i).Monic ∧ NatDegreeCoeffCond X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0
/-- 用有限和定义 imEqLm。 -/ def MvPIsLeft.imEqLm {X b s r d : ℕ} {a : Fin d → ℚ} (S : MvPIsLeft X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l
/-- 要求存在满足所列约束的 G₀。 -/ def MonotoneCond_2 (P : (ℕ → ℕ) → Prop) : Prop := ∃ G₀ : ℕ → ℕ, ∀ G : ℕ → ℕ, Monotone G → (∀ b, G₀ b ≤ G b) → P G
/-- 规定非空性。 -/ def ArithSubmodMatrixCond_2 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : MvPIsLeft X b (s + 1) r a), s + 1 + r = d → 2 ≤ X → d ≤ b →
    MvPolyAevalCond_2 X b S.imEqLm → Nonempty (MvPIsLeft X (G b) s (r + 1) a)
/-- 规定 AbcStatement.ht x₀ < G b * Real.log X。 -/ def NumFieldFinrankCond_28 (G : ℕ → ℕ) : Prop :=
  ∀ (X b d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F), Module.finrank ℚ F = d → 2 ≤ X → d ≤ b →
    MvPIsLeft X b 0 d (lmulCharpoly d x₀) → AbcStatement.ht x₀ < G b * Real.log X
/-- 限制 Height.logHeight₁ (S.imEqLm i) 的上界。 -/ def NumFieldLmulCharpolyCond_2 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S : MvPIsLeft X b s r (lmulCharpoly d x₀)),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b → Real.log X ≤ AbcStatement.ht x₀ →
    ∀ i, Height.logHeight₁ (S.imEqLm i) ≤ G b * AbcStatement.ht x₀
/-- 规定所列各项多项式取值条件。 -/ def NumFieldLmulCharpolyCond_3 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S₀ : MvPIsLeft X b s r (lmulCharpoly d x₀)),
    Module.finrank ℚ F = d → s + r = d → x₀ ≠ 0 → x₀ ≠ 1 → 2 ≤ X → d ≤ b → 0 < s →
    MvPolyAevalCond_2 X (G b) S₀.imEqLm ∨
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ : Fin d ≃ (F →ₐ[ℚ] L)) (ζ ϑ : L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (S : Finset (Frame d s)) (𝓜 : BinGauss Empty s (ArithSubmodMatrixCarrier_2 d s S) S),
      ArithSubmodMatrixCond_8 X (G b) 𝓜 ∧ ModelEmptyNumFieldPermData 𝓜 (G b) S₀.imEqLm L ϑ ∧ FilterH ζ (fun i => σ i x₀) g ∧
      (Matrix.of fun a => g (A a)).det ≠ 0 ∧
      ∀ H : Fin s → PermEquivPermData d, matrixDependent ζ (fun i => σ i x₀) g H ≠ 0 → ∃ (β : S) (π : Equiv.Perm (Fin s)),
        (∀ a, 𝓜.val Empty.elim S₀.imEqLm ϑ (𝓜.fr β a) = (H (π a)).val ζ fun i => σ i x₀) ∧
        (𝓜.val Empty.elim S₀.imEqLm ϑ (𝓜.primrecGtUnpair2 β) * matrixDependent ζ (fun i => σ i x₀) g H) ^ 2 = 1
/-- 规定所列各项多项式取值条件。 -/ def ArithSubmodMatrixCond_4 : Prop :=
  (∀ (X X' b b' s r d : ℕ) (a : Fin d → ℚ) (S : MvPIsLeft X b s r a), 2 ≤ X → X ≤ X' → b ≤ b' →
    ∃ S' : MvPIsLeft X' b' s r a, S'.imEqLm = S.imEqLm) ∧
  ∀ (X X' κ κ' s : ℕ) (t : Fin s → ℚ), 2 ≤ X → X ≤ X' → κ ≤ κ' → MvPolyAevalCond_2 X κ t → MvPolyAevalCond_2 X' κ' t
/-- 按构造子分别给出 finrankBound_11 的值。 -/ def finrankBound_11 (G : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => G b
  | s + 1, b => rkBd3 (G b) (2 * finrankBound_11 G rkBd3 s (G^[4] b)) + 4 * finrankBound_11 G rkBd3 s (G^[4] b) +
      2 * G (G b)
/-- 取值为 finrankBound_11 G rkBd3 d (d + 2 * n + 5)。 -/ def finrankBound_6 (G : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := finrankBound_11 G rkBd3 d (d + 2 * n + 5)
/-- 规定 SharpInequalityAt 的适用条件。 -/ def FinrankBoundMonotoneCond : Prop :=
  ∀ (d : ℕ) (G : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ), Monotone G → (∀ b, 100 * (b + 1) ^ 5 ≤ G b) →
    ArithSubmodMatrixCond_2 G → NumFieldFinrankCond_28 G → NumFieldLmulCharpolyCond_2 G → NumFieldLmulCharpolyCond_3 G → MvPolyCardCond_4 d G rkBd3 → NumFieldIsGaloisCond_2 → NumFieldIsPrimitiveRootCond → ArithSubmodMatrixCond_4 →
    ∀ n : ℕ, AbcStatement.SharpInequalityAt d (1 / (n + 1)) (finrankBound_6 G rkBd3 d n)
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

/- P.M62184 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ArithCond_3
open APF APF.PPM.WCP MvPolynomial NumberField IsDedekindDomain Filter
open Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.RationalPointAux
/-- 规定 P.totalDegree ≤ g 等条件。 -/ def BddDegA (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g
/-- 规定 q.natDegree ≤ g 等条件。 -/ def NatDegreeBddDegreeCond (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, BddDegA g (q.coeff k)
/-- 规定 BddDegA g 𝒜.D 等条件。 -/ def BddDegreeModelCond (g : ℕ) {γ ι η ζ φ : Type} (𝒜 : AlgA γ ι η ζ φ) : Prop :=
  BddDegA g 𝒜.D ∧ NatDegreeBddDegreeCond g 𝒜.W ∧ (∀ f, NatDegreeBddDegreeCond g (𝒜.be f)) ∧ (∀ f i, NatDegreeBddDegreeCond g (𝒜.y f i)) ∧
    (∀ f i, NatDegreeBddDegreeCond g (𝒜.polyMvP f i)) ∧ (∀ f i, NatDegreeBddDegreeCond g (𝒜.idealMvPolynomial f i)) ∧ ∀ f i, NatDegreeBddDegreeCond g (𝒜.zzA f i)
/-- 规定 BddDegA g 𝓜.dl 等条件。 -/ def CardBddDegreeCond (g : ℕ) {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) : Prop :=
  BddDegA g 𝓜.dl ∧ NatDegreeBddDegreeCond g 𝓜.W ∧ (∀ f, NatDegreeBddDegreeCond g (𝓜.el f)) ∧ (∀ f, NatDegreeBddDegreeCond g (𝓜.mp f)) ∧
    ∀ β, BddDegA g (𝓜.P β)
/-- 证明 P 满足规模界 g。 -/ theorem atTopBddDegree {σ : Type} (P : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, BddDegA g P := by
  filter_upwards [eventually_ge_atTop P.totalDegree, eventually_ge_atTop (∑ a ∈ P.support, (P.coeff a).natAbs)]
    with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩
/-- 证明外层次数与各系数的规模界。 -/ theorem atTopAux_25 {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : ∀ᶠ g in atTop, NatDegreeBddDegreeCond g q := by
  filter_upwards [eventually_ge_atTop q.natDegree,
    (Filter.eventually_all_finset q.support).2 fun k _ => atTopBddDegree (q.coeff k)] with g h₁ h₂
  refine ⟨h₁, fun k => ?_⟩
  by_cases hk : q.coeff k = 0
  · rw [hk]
    exact ⟨by simp, by simp⟩
  · exact h₂ k (Polynomial.mem_support_iff.2 hk)
/-- 证明条件 BddDegreeModelCond g 𝒜。 -/ theorem atTopAux_31 {γ ι η ζ φ : Type} [Finite η] [Finite ζ] [Finite φ] (𝒜 : AlgA γ ι η ζ φ) :
    ∀ᶠ g in atTop, BddDegreeModelCond g 𝒜 :=
  (atTopBddDegree _).and <| (atTopAux_25 _).and <|
    (eventually_all.2 fun _ => atTopAux_25 _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => atTopAux_25 _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => atTopAux_25 _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => atTopAux_25 _).and
    (eventually_all.2 fun _ => eventually_all.2 fun _ => atTopAux_25 _)
/-- 证明条件 CardBddDegreeCond g 𝓜。 -/ theorem atTopAux_35 {γ Φ B : Type} [Finite Φ] [Finite B] {s : ℕ} (𝓜 : BinGauss γ s Φ B) :
    ∀ᶠ g in atTop, CardBddDegreeCond g 𝓜 :=
  (atTopBddDegree _).and <| (atTopAux_25 _).and <|
    (eventually_all.2 fun _ => atTopAux_25 _).and <|
    (eventually_all.2 fun _ => atTopAux_25 _).and (eventually_all.2 fun _ => atTopBddDegree _)
/-- 要求存在满足所列约束的 𝒳。 -/ def PrimeCharPCond_163 (s n k t a κ E k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : MatCoeffCarrier K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    aevalEqInl p K n (β := β) den ≠ 0 → DegSubmodDepLocDenData p K n den num e u k P → ∃ 𝒳, SubmodDegSubmodDepDenData p K n den num e u a t κ E k' P 𝒳
/-- 要求存在 H 使 H ≠ 0。 -/ def DenMvPolyCond_8 (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
      (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
      (∀ l, intHt (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → CharZeroH k Q J den → (∀ l, CharZeroH k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, intHt (z (.inl (u f))) / J → M ≠ 0 → intHt M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ smDep p _ (ResGeo.PFC p) τ γ,
        DegSubmodDepLocDenData p (ResGeo.PFC p) n (up p den) (fun l => up p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ CharZeroH κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0
/-- 规定给定约束下非零消失多项式的存在性。 -/ def HeightLogHeightCond_5 {γ σ ν η ζ φ : Type} (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ) (δ n C infPlace k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J → (∀ g, Q * intHt (c g) ≤ J) → 𝒜.ValConj c →
      (∀ l, Height.logHeight₁ (t l) ≤ k * J) → polynomialAlgNumbers c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.idealMvPolynomial f i).map (polynomialAlgNumbers c t)).Separable) →
      M ≠ 0 → intHt M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
        (w : Nat.Primes → PrA L) (τ : L →+* ℂ), Nat.card (L ≃ₐ[ℚ] L) ≤ δ → (𝒜.W.map (polynomialAlgNumbers c (AlgA.homCoords t L))).Splits →
        (∀ f i, ((𝒜.idealMvPolynomial f i).map (polynomialAlgNumbers c (AlgA.homCoords t L))).Splits) → sub4 c (AlgA.homCoords t L) ϑ 𝒜.W = 0 → (∀ f, 𝒜.toSubmodAlg c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.eisensteinSeriesUpperHalfPlane c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.toSubmodAux c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.multiplicityLeMul (cls q) = false → δ < (q : ℕ) ∧ ∀ i, ValSubringIdealCond (w q) (𝒜.nodeA c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.eisensteinSeriesUpperHalfPlane c t ϑ 𝒜.inf i)‖) ≤ J) → (∀ i, Q * Real.log (max 1 ‖τ (𝒜.toSubmodAux c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (pMemIdeal (w q) q (𝒜.toSubmodAlg c t ϑ (cls q)) - 1 - if 𝒜.multiplicityLeMul (cls q) then (C * (infPlace + 1) : ℝ) else 0) *
          Real.log (q : ℕ)) - Real.log ‖τ (𝒜.toSubmodAlg c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n) (R : φ → psIdl (ResGeo.PFC p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ smDep p _ _ 1 k ∧ ∀ f, R f ∈ smDep p _ _ 1 k ∧
              R f ∈ smDep p _ _ (Sum.elim 0 1) infPlace ∧ 𝒜.FpDual c p n f Q₀ (R f)) →
        ValSMon κ m J fun l => t (.inl l)
/-- 规定给定约束下非零消失多项式的存在性。 -/ def HeightLogHeightCond_3 {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J → (∀ g, Q * intHt (c g) ≤ J) → 𝓜.ValConj c →
      (∀ i, Height.logHeight₁ (t i) ≤ k * J) → polynomialAlgNumbers c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (polynomialAlgNumbers c t)).Separable) →
      E ≠ 0 → Q * intHt E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → PrA L) (β : Nat.Primes → B)
        (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k → (𝓜.W.map (polynomialAlgNumbers c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (polynomialAlgNumbers c fun i => (t i : L))).Splits) → sub4 c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, ValSubringIdealCond (w q) (𝓜.val c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (pMemIdeal (w q) q (𝓜.val c t ϑ (𝓜.primrecGtUnpair2 (β q))) - 𝓜.inlEqOne c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.val c t ϑ (𝓜.primrecGtUnpair2 βi))‖ →
        ValSMon κ m J t
/-- 规定 DenMvPolyCond_8 的适用条件。 -/ def DenMvPolyCond_6 (zilberHeights : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k g m : ℕ), 0 < n → 0 < k →
    n + k + Fintype.card α + Fintype.card β + Fintype.card σ + Fintype.card φ ≤ g →
    DenMvPolyCond_8 α β σ φ n k (zilberHeights g) m (rkBd3 g m) (rkBd3 g m)
/-- 规定 MvPolyClsCond 的适用条件。 -/ def CardFinrankBoundCond (zilberHeights : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k g m : ℕ), 0 < n → 0 < k →
    n + k + Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ ≤ g →
    MvPolyClsCond σ ν ζ φ n k (zilberHeights g) m (rkBd3 g m) (rkBd3 g m)
/-- 规定 HeightLogHeightCond_5 的适用条件。 -/ def AlgInfinitePlaceCond_4 (logA : ℕ → ℕ → ℕ) (zilberHeights : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (δ n : ℕ) (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ) (infPlace k g m : ℕ), 0 < n → 0 < k → 𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.idealMvPolynomial f i).natDegree ≤ δ) →
    δ + n + infPlace + k + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ +
      Fintype.card φ ≤ g → BddDegreeModelCond g 𝒜 → HeightLogHeightCond_5 𝒜 δ n (logA δ n) infPlace k (zilberHeights g) m (rkBd3 g m) (rkBd3 g m)
/-- 规定 HeightLogHeightCond_3 的适用条件。 -/ def ModelCardCond (zilberHeights : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (k g m : ℕ), 0 < s → 0 < k →
    s + k + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g → CardBddDegreeCond g 𝓜 →
    HeightLogHeightCond_3 𝓜 k (zilberHeights g) m (rkBd3 g m) (rkBd3 g m)
/-- 证明两组条件等价。 -/ theorem iffIff_26 : PrimeCharPCond_148 ↔ ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, PrimeCharPCond_163 s n k t a κ E k' :=
  Iff.rfl
variable {logA : ℕ → ℕ → ℕ} {zilberHeights : ℕ → ℕ} {rkBd3 : ℕ → ℕ → ℕ}
/-- 证明条件 IntegerPointTransfer。 -/ theorem DenMvPolyCond_6.trueGt (h : DenMvPolyCond_6 zilberHeights rkBd3) : IntegerPointTransfer :=
  fun α β σ φ _ _ _ _ _ n k hn hk => ⟨_, fun m => ⟨_, _, h α β σ φ n k _ m hn hk le_rfl⟩⟩
/-- 证明条件 submodSubmod_2。 -/ theorem CardFinrankBoundCond.valBd13 (h : CardFinrankBoundCond zilberHeights rkBd3) : submodSubmod_2 :=
  fun σ ν ζ φ _ _ _ _ n k hn hk => ⟨_, fun m => ⟨_, _, h σ ν ζ φ n k _ m hn hk le_rfl⟩⟩
/-- 证明条件 AlgInfinitePlaceCond。 -/ theorem AlgInfinitePlaceCond_4.logInfinitePlace (h : AlgInfinitePlaceCond_4 logA zilberHeights rkBd3) : AlgInfinitePlaceCond := by
  intro δ n hn
  refine ⟨logA δ n, fun γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 infPlace k hk hW hm => ?_⟩
  obtain ⟨g, hg, hb⟩ := ((eventually_ge_atTop (δ + n + infPlace + k + Fintype.card γ + Fintype.card σ + Fintype.card ν +
    Fintype.card η + Fintype.card ζ + Fintype.card φ)).and (atTopAux_31 𝒜)).exists
  exact ⟨_, fun m => ⟨_, _, h δ n γ σ ν η ζ φ 𝒜 infPlace k g m hn hk hW hm hg hb⟩⟩
/-- 证明条件 ModelHeightCond。 -/ theorem ModelCardCond.mvPolyEqEval_2 (h : ModelCardCond zilberHeights rkBd3) : ModelHeightCond := by
  intro γ Φ B _ _ _ s 𝓜 k hs hk
  obtain ⟨g, hg, hb⟩ := ((eventually_ge_atTop (s + k + Fintype.card γ + Fintype.card Φ + Fintype.card B)).and
    (atTopAux_35 𝓜)).exists
  exact ⟨_, fun m => ⟨_, _, h γ Φ B s 𝓜 k g m hs hk hg hb⟩⟩
/-- 取值为 (rkBd3 (size g) m + 1) * size g。 -/ def finrankBoundSize (size : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ) (g m : ℕ) : ℕ := (rkBd3 (size g) m + 1) * size g
/-- 规定 DenMvPolyCond_6 的适用条件。 -/ def EffectiveFormLiftCond_3 (zilberHeights : ℕ → ℕ) (size : ℕ → ℕ → ℕ) : Prop :=
  ∀ B : ℕ → ℕ, CardCond_5 B → DenMvPolyCond_6 zilberHeights fun g m => (B (size g m) + 1) * size g m
/-- 规定 CardFinrankBoundCond 的适用条件。 -/ def FinrankBoundSizeCond (size : ℕ → ℕ) : Prop :=
  ∀ (zilberHeights : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ), DenMvPolyCond_6 zilberHeights rkBd3 → CardFinrankBoundCond (zilberHeights ∘ size) (finrankBoundSize size rkBd3)
/-- 规定 AlgInfinitePlaceCond_4 的适用条件。 -/ def FinrankBoundLogCond (logA : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : Prop :=
  ∀ (zilberHeights : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ), CardFinrankBoundCond zilberHeights rkBd3 → AlgInfinitePlaceCond_4 logA (zilberHeights ∘ size) (finrankBoundSize size rkBd3)
/-- 规定 ModelCardCond 的适用条件。 -/ def FinrankBoundLogCond_2 (logA : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : Prop :=
  ∀ (zilberHeights : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ), AlgInfinitePlaceCond_4 logA zilberHeights rkBd3 → ModelCardCond (zilberHeights ∘ size) (finrankBoundSize size rkBd3)
/-- 证明条件 ModelCardCond。 -/ theorem sizeGtAdd {B : ℕ → ℕ} {naturalAux_92 : ℕ → ℕ → ℕ} {size₁ size₂ sizeCardCond : ℕ → ℕ} (hB : CardCond_5 B)
    (h₀ : EffectiveFormLiftCond_3 zilberHeights naturalAux_92) (h₁ : FinrankBoundSizeCond size₁) (h₂ : FinrankBoundLogCond logA size₂) (h₃ : FinrankBoundLogCond_2 logA sizeCardCond) :
    ModelCardCond (((zilberHeights ∘ size₁) ∘ size₂) ∘ sizeCardCond) (finrankBoundSize sizeCardCond (finrankBoundSize size₂ (finrankBoundSize size₁
      fun g m => (B (naturalAux_92 g m) + 1) * naturalAux_92 g m))) :=
  h₃ _ _ (h₂ _ _ (h₁ _ _ (h₀ B hB)))
end Arithmetic.submoduleMatrix.ArithCond_3
end
end

/- P.M90486 -/
section
namespace Arithmetic.submoduleMatrix.ArithCond_3
open Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.NumberFieldSide
/-- 规定 MvPolyCardCond_4 的适用条件。 -/ def LiftCond_13 (size : ℕ → ℕ) : Prop :=
  ∀ (zilberHeights : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ), ModelCardCond zilberHeights rkBd3 → ∀ (d : ℕ) (G : ℕ → ℕ), (∀ b, zilberHeights (size b) ≤ G b) →
    MvPolyCardCond_4 d G fun b m => 2 * finrankBoundSize size rkBd3 b m
/-- 证明条件 SharpInequalityAt。 -/ theorem abcStatementGtSize {zilberHeights size G : ℕ → ℕ} {rkBd3 : ℕ → ℕ → ℕ} (hV : ModelCardCond zilberHeights rkBd3) (hF : LiftCond_13 size)
    (hS : FinrankBoundMonotoneCond) (hG : Monotone G) (h₅ : ∀ b, 100 * (b + 1) ^ 5 ≤ G b) (hk : ∀ b, zilberHeights (size b) ≤ G b)
    (hD : ArithSubmodMatrixCond_2 G) (hZImpl : NumFieldFinrankCond_28 G) (hH : NumFieldLmulCharpolyCond_2 G) (hA : NumFieldLmulCharpolyCond_3 G) (hP : NumFieldIsGaloisCond_2)
    (hX : NumFieldIsPrimitiveRootCond) (hM : ArithSubmodMatrixCond_4) (d n : ℕ) :
    AbcStatement.SharpInequalityAt d (1 / (n + 1)) (finrankBound_6 G (fun b m => 2 * finrankBoundSize size rkBd3 b m) d n) :=
  hS d G _ hG h₅ hD hZImpl hH hA (hF zilberHeights rkBd3 hV d G hk) hP hX hM n
end Arithmetic.submoduleMatrix.ArithCond_3
end

/- P.M73460 -/
section
namespace Arithmetic.submoduleMatrix.ExplicitInequalities
/-- 取值为 6 * d * d.factorial ^ 2。 -/ def factorialAux_105 (d : ℕ) : ℕ := 6 * d * d.factorial ^ 2
/-- 取值为 (factorialAux_105 d + 1) ^ d。 -/ def factorialAux_31 (d : ℕ) : ℕ := (factorialAux_105 d + 1) ^ d
/-- 用阶乘定义 factorialAux_170。 -/ def factorialAux_170 (d : ℕ) : ℕ := 2 * (d + 2 * factorialAux_105 d + 2 * d + d * d + 1 + 3 * factorialAux_31 d)
/-- 用阶乘定义 infinitePlaceAux_3。 -/ def infinitePlaceAux_3 (b : ℕ) : ℕ :=
  (b + 2) ^ (b + 2) * (2 + 2 * factorialAux_170 b + factorialAux_31 b) + factorialAux_170 b + factorialAux_31 b + 2 * b
/-- 按构造子分别给出 tower 的值。 -/ def tower : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ tower k
/-- 取值为 tower (b + 16)。 -/ def towerAux_5 (b : ℕ) : ℕ := tower (b + 16)
/-- 用有限和定义 framesPlaceInjectiveAeval。 -/ def framesPlaceInjectiveAeval (zilberHeights : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (zilberHeights (infinitePlaceAux_3 i) + towerAux_5 i + 100 * (i + 1) ^ 5)
/-- 按构造子分别给出 finrankBound_100 的值。 -/ def finrankBound_100 (G : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => G b
  | s + 1, b => rkBd3 (G b) (2 * finrankBound_100 G rkBd3 s (G^[4] b)) + 4 * finrankBound_100 G rkBd3 s (G^[4] b) + 2 * G (G b)
/-- 取值为 finrankBound_100 G rkBd3 d (d + 2 * n + 5)。 -/ def finrankBound_49 (G : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := finrankBound_100 G rkBd3 d (d + 2 * n + 5)
/-- 用高度定义 finrankBoundArith。 -/ def finrankBoundArith (zilberHeights : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  finrankBound_49 (framesPlaceInjectiveAeval zilberHeights) (fun b m => 2 * Arithmetic.submoduleMatrix.ArithCond_3.finrankBoundSize infinitePlaceAux_3 rkBd3 b m) d n
open Arithmetic.submoduleMatrix.NumberFieldSide in
/-- 规定 SharpInequalityAt 的适用条件。 -/ def FinrankBoundMonotoneCond_2 : Prop :=
  ∀ (d : ℕ) (G : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ), Monotone G → (∀ b, 100 * (b + 1) ^ 5 ≤ G b) →
    ArithSubmodMatrixCond_2 G → NumFieldFinrankCond_28 G → NumFieldLmulCharpolyCond_2 G → NumFieldLmulCharpolyCond_3 G → MvPolyCardCond_4 d G rkBd3 → NumFieldIsGaloisCond_2 → NumFieldIsPrimitiveRootCond →
    ∀ n : ℕ, AbcStatement.SharpInequalityAt d (1 / (n + 1)) (finrankBound_49 G rkBd3 d n)
/-- 规定条件 P G。 -/ def HermiteH (G₀ : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G : ℕ → ℕ, Monotone G → (∀ b, G₀ b ≤ G b) → P G
end Arithmetic.submoduleMatrix.ExplicitInequalities
end

/- P.M93393 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.submoduleMatrix.Core
/-- 由 B 构造 icc_4。 -/ abbrev icc_4 (B : Type) (s A : ℕ) := B × Fin 3 × (Fin s → Set.Icc (-(A : ℤ)) A)
variable {γ Φ B : Type} {s A : ℕ}
/-- 取值为 (f.2.2 i).1。 -/ def icc_4.addSubmonoidIffCoeff (f : icc_4 B s A) (i : Fin s) : ℤ := (f.2.2 i).1
/-- 区分条件成立与否，分段定义 icc_4.inlEqOne。 -/ def icc_4.inlEqOne (f : icc_4 B s A) : ℕ := if f.2.1 = 0 then 0 else 1
/-- 区分条件成立与否，分段定义 icc_4.minNatAbsAux。 -/ def icc_4.minNatAbsAux (l c W : ℕ) (f : icc_4 B s A) : ℕ :=
  if f.2.1 = 0 then (if f.addSubmonoidIffCoeff = 0 then 0 else min (l + c + ∑ i, (f.addSubmonoidIffCoeff i).natAbs) W) else W
/-- 由 AlgA 构造 algIcc。 -/ abbrev algIcc (γ Φ B : Type) (s A : ℕ) :=
  AlgA γ (Fin s ⊕ icc_4 B s A × Bool) (Φ ⊕ Unit ⊕ Fin s) (Option (Fin s)) (icc_4 B s A)
/-- 规定所列各项系数条件。 -/ def RenameInlCond (𝓜 : BinGauss γ s Φ B) (l c W D₀ : ℕ) (𝒜 : algIcc γ Φ B s A) : Prop :=
  let suppAlg := (rename (Sum.map id Sum.inl) :
    MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ (Fin s ⊕ icc_4 B s A × Bool)) ℤ).toRingHom
  (∀ f, 𝒜.multiplicityLeMul f = false ↔ f.2.1 = 0) ∧ 𝒜.W = 𝓜.W.map suppAlg ∧ (∀ f, 𝒜.idealMvPolynomial f none = Polynomial.X ∧ 𝒜.polyMvP f none = 0) ∧
  (∀ f i, 𝒜.idealMvPolynomial f (some i) = (𝓜.mp (𝓜.fr f.1 i)).map suppAlg ∧ 𝒜.polyMvP f (some i) = (𝓜.el (𝓜.fr f.1 i)).map suppAlg) ∧
  ∀ (κ : γ → ℤ) (S : Type) [CommRing S] (x : Fin s ⊕ icc_4 B s A × Bool → S) (Θ : S),
    let D := polynomialAlgNumbers κ x 𝒜.D
    let dl := polynomialAlgNumbers κ (fun i => x (.inl i)) 𝓜.dl
    let el := fun a => sub4 κ (fun i => x (.inl i)) Θ (𝓜.el a)
    (IsUnit D ↔ IsUnit dl ∧ ∀ v, IsUnit (x (.inr v))) ∧ ∀ f,
      let u := x (.inr (f, false))
      let ϖ := x (.inr (f, true))
      (∀ a, dl * sub4 κ x Θ (𝒜.y f (.inl a)) = D * ϖ * el a) ∧ sub4 κ x Θ (𝒜.y f (.inr (.inl ()))) = D * ϖ ∧
      (∀ i, dl * u ^ (-(f.addSubmonoidIffCoeff i + f.inlEqOne)).toNat * sub4 κ x Θ (𝒜.y f (.inr (.inr i))) =
        D * u ^ (f.addSubmonoidIffCoeff i + f.inlEqOne).toNat * el (𝓜.inv (𝓜.fr f.1 i))) ∧
      dl ^ l * ϖ ^ D₀ * u ^ f.minNatAbsAux l c W * sub4 κ x Θ (𝒜.be f) = D * el (𝓜.primrecGtUnpair2 f.1) ^ l ∧
      sub4 κ x 0 (𝒜.zzA f none) = D * u ∧
      ∀ i Ξ, dl * u ^ (f.addSubmonoidIffCoeff i).toNat * sub4 κ x Ξ (𝒜.zzA f (some i)) = D * u ^ (-f.addSubmonoidIffCoeff i).toNat * Ξ
/-- 要求存在 𝒜 使 𝒜.inf = singleMembership。 -/ def ModelSingleMembershipCond : Prop := ∀ (γ Φ B : Type) [Fintype B] (s A l c W D₀ : ℕ) (𝓜 : BinGauss γ s Φ B) (singleMembership : icc_4 B s A),
  ∃ 𝒜 : algIcc γ Φ B s A, 𝒜.inf = singleMembership ∧ RenameInlCond 𝓜 l c W D₀ 𝒜
/-- 要求存在 g 使 0 < g。 -/ def ModelNatDegreeCond : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B),
  ∃ g : ℕ, 0 < g ∧ ∀ c : γ → ℤ, 𝓜.ValConj c → ∃ (𝒜 : Type) (_ : CommRing 𝒜) (M : GenFrRootJacData ℤ 𝒜 s g 𝓜.W.natDegree Φ B),
    (∀ β i, M.fr β i = 𝓜.fr β i) ∧ M.root = 𝓜.root ∧ (∀ β, M.exMatTr β = M.gen (𝓜.primrecGtUnpair2 β)) ∧
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p n S)
      (Θ : TruncatedWittVector p n S), IsUnit (polynomialAlgNumbers c T 𝓜.dl) → sub4 c T Θ 𝓜.W = 0 →
      ∃ χ : 𝒜 →+* TruncatedWittVector p n S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
        ∀ f, polynomialAlgNumbers c T 𝓜.dl * χ (M.gen f) = sub4 c T Θ (𝓜.el f)
/-- 要求存在 c 等，使所列约束同时成立。 -/ def ModelAlgIccCond : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B), 0 < s →
  ∃ c D₀ : ℕ, 0 < c ∧ ∀ (l A : ℕ) (𝒜 : algIcc γ Φ B s A), RenameInlCond 𝓜 l c (2 ^ l * s * (l + c) + c) D₀ 𝒜 →
    ∀ κ, 𝓜.ValConj κ → ∀ (p : ℕ) [Fact p.Prime], 2 * 2 ^ l ≤ p → A < p →
      ∃ (Q₀ : psIdl (ResGeo.PFC p) fun _ : Fin s => 2 ^ l + 1)
        (R : icc_4 B s A → psIdl (ResGeo.PFC p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
        Q₀ ≠ 0 ∧ Q₀ ∈ smDep p _ _ 1 (4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
        ∀ f, R f ∈ smDep p _ _ 1 (D₀ + 4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
          R f ∈ smDep p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
          𝒜.FpDual κ p (2 ^ l + 1) f Q₀ (R f)
/-- 规定条件 ModelAlgIccCond。 -/ def PrimeSubfieldCond_41 : Prop := ModelNatDegreeCond → (∀ (p : ℕ) [Fact p.Prime], WittVectorCardCond p (ResGeo.PFC p)) → ModelAlgIccCond
/-- 要求存在 C₁ 等，使所列约束同时成立。 -/ def MvPolyFactorialCond : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (k : ℕ), 0 < k →
  ∃ C₁ J₁ : ℕ, ∀ (J : ℝ) (κ : γ → ℤ) (t : Fin s → ℚ) (L : Type) [Field L] [NumberField L] (ϑ : L), J₁ ≤ J →
    (∀ g, intHt (κ g) ≤ J) → 𝓜.ValConj κ → (∀ i, Height.logHeight₁ (t i) ≤ k * J) → polynomialAlgNumbers κ t 𝓜.dl ≠ 0 →
    sub4 κ (fun i => (t i : L)) ϑ 𝓜.W = 0 →
    ∃ v : ℤ, v ≠ 0 ∧ intHt v ≤ C₁ * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val κ t ϑ a) ∧
      ∀ τ : L →+* ℂ, ‖τ (𝓜.val κ t ϑ a)‖ ≤ Real.exp (C₁ * J)
open Classical in
/-- 要求存在 a 等，使所列约束同时成立。 -/ def ModelNumFieldCond : Prop := ∀ (Φ B : Type) [Fintype B] (s A l c W D₀ Cc δ : ℕ) (L : Type) [Field L] [NumberField L]
  [IsGalois ℚ L] (x : Φ → L) (inv : Φ → Φ) (fr : B → Fin s → Φ) (primrecGtUnpair2 : B → Φ) (w : Nat.Primes → PrA L) (β : Nat.Primes → B)
  (τ : L →+* ℂ) (βi : B) (v E : ℤ) (H : ℝ), 0 < s → 0 < W → W + Cc ≤ A → v ≠ 0 → E ≠ 0 → intHt v ≤ H →
  (∀ a, x a * x (inv a) = 1 ∧ IsIntegral ℤ ((v : L) * x a) ∧ ‖τ (x a)‖ ≤ Real.exp H) →
  (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, ValSubringIdealCond (w q) (x (fr (β q) i)))) →
  ∃ (a : icc_4 B s A × Bool → ℚ) (Ps : Finset Nat.Primes) (cls : Nat.Primes → icc_4 B s A)
    (singleMembership : icc_4 B s A),
    let u := fun f => ((a (f, false) : ℚ) : L)
    let ϖ := fun f => ((a (f, true) : ℚ) : L)
    let b := fun f : icc_4 B s A => x (primrecGtUnpair2 f.1) ^ l / (ϖ f ^ D₀ * u f ^ f.minNatAbsAux l c W)
    let All := fun (f : icc_4 B s A) (P : L → Prop) => (∀ y, P (ϖ f * x y)) ∧ P (ϖ f) ∧ P (u f) ∧
      ∀ i, P (u f ^ (f.addSubmonoidIffCoeff i + f.inlEqOne) * x (inv (fr f.1 i))) ∧ P (x (fr f.1 i) * u f ^ (-f.addSubmonoidIffCoeff i))
    (∀ n, a n ≠ 0 ∧ Height.logHeight₁ (a n) ≤ 2 * H + 1) ∧ (∀ q : Nat.Primes, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    (∀ q ∈ Ps, (cls q).1 = β q ∧ All (cls q) (fun y => (w q).valuation L y ≤ 1) ∧
      ((cls q).2.1 = 0 → δ < (q : ℕ) ∧ ¬ ((q : ℕ) : ℤ) ∣ E)) ∧
    All singleMembership (fun y => ‖τ y‖ ≤ 1) ∧
    l * ((∑ᶠ q : Nat.Primes, (pMemIdeal (w q) q (x (primrecGtUnpair2 (β q))) -
          if ∀ i, (w q).valuation L (x (fr (β q) i)) = 1 then 0 else 1) * Real.log (q : ℕ)) -
        Real.log ‖τ (x (primrecGtUnpair2 βi))‖) - (2 * D₀ + c + s + 3) * H - D₀ - W - A * (intHt E + δ ^ 2) ≤
      (∑ q ∈ Ps, (pMemIdeal (w q) q (b (cls q)) - 1 - if (cls q).2.1 = 0 then 0 else (Cc : ℝ)) * Real.log (q : ℕ)) -
        Real.log ‖τ (b singleMembership)‖
/-- 规定 |pMemIdeal w q y| ≤ padicValInt q v。 -/ def NumFieldOverCond_6 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : PrA L) (q : ℕ) (v : ℤ) (y y' : L), Over w q → v ≠ 0 →
  y * y' = 1 → IsIntegral ℤ ((v : L) * y) → IsIntegral ℤ ((v : L) * y') → |pMemIdeal w q y| ≤ padicValInt q v
/-- 规定所列各项赋值条件。 -/ def NumFieldOverCond_2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : PrA L) (q : ℕ), Over w q →
  (∀ a : ℚ, a ≠ 0 → pMemIdeal w q (a : L) = padicValRat q a) ∧
  (∀ y y' : L, y ≠ 0 → y' ≠ 0 → pMemIdeal w q (y * y') = pMemIdeal w q y + pMemIdeal w q y') ∧
  ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ pMemIdeal w q y) ∧ (w.valuation L y = 1 ↔ pMemIdeal w q y = 0)
/-- 要求存在 e 使 |e| ≤ W。 -/ def LamCond_16 : Prop := ∀ (a lam n : ℝ) (W : ℕ), 0 < W → |a| ≤ n → n < W * lam →
  ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ a - e * lam ∧ a - e * lam < lam
/-- 要求存在 Ps 等，使所列约束同时成立。 -/ def ClsPrimesCond_2 : Prop := ∀ (φ : Type) [DecidableEq φ] (v : ℤ) (cls : Nat.Primes → φ) (matA58 : Nat.Primes → ℕ), v ≠ 0 →
  (∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → matA58 q ≤ 2 * padicValInt q v) →
  ∃ (Ps : Finset Nat.Primes) (u : φ → ℕ), (∀ q, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    ∑ q ∈ Ps, (padicValInt q v : ℝ) * Real.log (q : ℕ) = intHt v ∧
    (∀ f, 0 < u f ∧ Real.log (u f) ≤ 2 * intHt v) ∧ ∀ q ∈ Ps, padicValNat q (u (cls q)) = matA58 q
/-- 限制 ∑ q ∈ Ps, Real.log (q : ℕ) 的上界。 -/ def PrimesPadicValIntCond_2 : Prop := ∀ (v E : ℤ) (A δ : ℕ) (Ps : Finset Nat.Primes), v ≠ 0 → E ≠ 0 → 0 < A →
  (∀ q ∈ Ps, A < padicValInt q v ∨ ((q : ℕ) : ℤ) ∣ E ∨ (q : ℕ) ≤ δ) →
  ∑ q ∈ Ps, Real.log (q : ℕ) ≤ intHt v / A + intHt E + δ ^ 2
/-- 要求存在 u 等，使所列约束同时成立。 -/ def NumFieldExpCond_10 : Prop := ∀ (Φ : Type) (s W D₀ l : ℕ) (L : Type) [Field L] [NumberField L] (x : Φ → L) (inv : Φ → Φ)
  (ξ : Fin s → Φ) (φ : Φ) (τ : L →+* ℂ) (H : ℝ), 0 < W → 0 ≤ H → (∀ a, x a * x (inv a) = 1 ∧ ‖τ (x a)‖ ≤ Real.exp H) →
  ∃ (u ϖ : ℚ) (e : Fin s → ℤ), u ≠ 0 ∧ ϖ ≠ 0 ∧ Height.logHeight₁ u ≤ 2 * H + 1 ∧ Height.logHeight₁ ϖ ≤ 2 * H + 1 ∧
    (∀ i, |e i| ≤ W) ∧ (∀ a, ‖τ ((ϖ : L) * x a)‖ ≤ 1) ∧ ‖τ (ϖ : L)‖ ≤ 1 ∧ ‖τ (u : L)‖ ≤ 1 ∧
    (∀ i, ‖τ ((u : L) ^ (e i + 1) * x (inv (ξ i)))‖ ≤ 1 ∧ ‖τ (x (ξ i) * (u : L) ^ (-e i))‖ ≤ 1) ∧
    -(l * Real.log ‖τ (x φ)‖) - D₀ * (H + 1) - H - W ≤ -Real.log ‖τ (x φ ^ l / ((ϖ : L) ^ D₀ * (u : L) ^ W))‖
/-- 规定条件 NumFieldExpCond_10。 -/ def LamCondCond_13 : Prop := LamCond_16 → NumFieldExpCond_10
/-- 规定条件 ModelNumFieldCond。 -/ def SideCond_2 : Prop := NumFieldIsGaloisCond_11 → NumFieldOverCond_6 → NumFieldOverCond_2 → LamCond_16 → ClsPrimesCond_2 → PrimesPadicValIntCond_2 → NumFieldExpCond_10 → ModelNumFieldCond
/-- 规定条件 ModelHeightCond。 -/ def ArithSubmodMatrixCond_27 : Prop := ModelSingleMembershipCond → ModelAlgIccCond → MvPolyFactorialCond → ModelNumFieldCond → ClsPrimesCond_2 → AlgInfinitePlaceCond → ModelHeightCond
end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
end
end

/- P.M23004 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.HqSubsingletonOrNontrivialTheory
open MvPolynomial WVD Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.WeightSubsingletonOrNontrivialTheory
variable (p : ℕ) [Fact p.Prime]
/-- 取值为 Option (Fin s) × Fin m。 -/ abbrev arithmeticSubmodMatrix_58 (s m : ℕ) := Option (Fin s) × Fin m
/-- 取值为 ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1)。 -/ def arithmeticSubmodMatrix_60 {s m : ℕ} (v : arithmeticSubmodMatrix_58 s m) : ℕ := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1)
/-- 取值为 p ^ ((v.2 : ℕ) + 1)。 -/ def arithmeticSubmodMatrix_52 {s m : ℕ} (v : arithmeticSubmodMatrix_58 s m) : ℕ := p ^ ((v.2 : ℕ) + 1)
/-- 用幂定义 wittVector_95。 -/ def wittVector_95 {A : Type} [CommRing A] {s m : ℕ} (y : arithmeticSubmodMatrix_58 s m → A) (n : ℕ) (i : Fin s) :
    WittVector p A :=
  inlE p 1 (fun j => y (none, j)) ^ n * inlE p 1 (fun j => y (some i, j))
/-- 用维特向量定义 mvPolyAux_628。 -/ def mvPolyAux_628 (R : Type) [CommRing R] {s m : ℕ} (e : Fin s → ℤ) (v : Fin s × Fin m) :
    MvPolynomial (arithmeticSubmodMatrix_58 s m) R :=
  (wittVector_95 p (X : arithmeticSubmodMatrix_58 s m → MvPolynomial (arithmeticSubmodMatrix_58 s m) R) (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff
    ((v.2 : ℕ) + 1)
/-- 按构造子分别给出 mvPolyAux_601 的值。 -/ def mvPolyAux_601 (R : Type) [CommRing R] {s m : ℕ} : arithmeticSubmodMatrix_58 s m → MvPolynomial (jacAux s m) R
  | (none, j) => X (Sum.inl (none, j.succ))
  | (some i, j) => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))
/-- 按构造子分别给出 coeffAux_25 的值。 -/ def coeffAux_25 {A : Type} [CommRing A] {s m : ℕ} (u : WittVector p A) (u' : Fin s → WittVector p A) (a : A)
    (c : Fin s → A) : arithmeticSubmodMatrix_58 s m → A
  | (none, j) => a ^ p ^ ((j : ℕ) + 1) * u.coeff ((j : ℕ) + 1)
  | (some i, j) => c i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1)
/-- 用有限和定义 mvPolyAux_430。 -/ def mvPolyAux_430 (R : Type) [CommRing R] {s m : ℕ} (W : ℕ) (e : Fin s → ℤ) (q : mvPolyWittVector_2 R s m) :
    MvPolynomial (jacAux s m) R :=
  ∑ b ∈ (aeval (mvPolyAux_628 p R e) q).support, C ((aeval (mvPolyAux_628 p R e) q).coeff b) *
    X (Sum.inl (none, 0)) ^ (W - Finsupp.weight (arithmeticSubmodMatrix_52 p) b) * ∏ v ∈ b.support, mvPolyAux_601 p R v ^ b v
/-- 证明 (inlE p x₀ y).coeff 0 = x₀。 -/ theorem inlEqEq_6 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : (inlE p x₀ y).coeff 0 = x₀ := by
  simp [inlE]
/-- 给出 (inlE p x₀ y).coeff (j + 1) 的等价表达式。 -/ theorem inlEqEq_4 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) {j : ℕ} (h : j < m) :
    (inlE p x₀ y).coeff (j + 1) = y ⟨j, h⟩ := by
  simp [inlE, h]
/-- 归纳得 (x ^ n).coeff 0 = x.coeff 0 ^ n。 -/ theorem coeffEq_4 {A : Type} [CommRing A] (x : WittVector p A) (n : ℕ) : (x ^ n).coeff 0 = x.coeff 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]
/-- 给出维特向量映射的等价表达式。 -/ theorem wittVectorEq_110 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ} (y : arithmeticSubmodMatrix_58 s m → A)
    (n : ℕ) (i : Fin s) : WittVector.map g (wittVector_95 p y n i) = wittVector_95 p (fun v => g (y v)) n i := by
  simp [wittVector_95, wittVectorEq_13]
/-- 证明条件 Coeff3。 -/ theorem mvPolyAux_650 {R : Type} [CommRing R] {s m : ℕ} (c : Option (Fin s)) :
    Coeff3 (mvPolyAux_97 (R := R) (arithmeticSubmodMatrix_60 p (s := s) (m := m))) 0 m
      (inlE p (A := MvPolynomial (arithmeticSubmodMatrix_58 s m) R) 1 fun j => X (c, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [inlE] using (mvPolyAux_97 (R := R) (arithmeticSubmodMatrix_60 p (s := s) (m := m))).one
  · simp only [inlE, WittVector.coeff_mk]
    split_ifs with h
    · refine monotoneMvPoly_3 _ (le_of_eq ?_) (mvPolyMembership_12 (R := R) (arithmeticSubmodMatrix_60 p (s := s) (m := m)) (c, ⟨j, h⟩))
      simp only [arithmeticSubmodMatrix_60]
      push_cast
      ring
    · exact zero_mem _
/-- 证明 mvPolyAux_628 p R e v 属于右端集合。 -/ theorem mvPolyMembership_47 {R : Type} [CommRing R] {s m : ℕ} [CharP (MvPolynomial (arithmeticSubmodMatrix_58 s m) R) p]
    (e : Fin s → ℤ) (v : Fin s × Fin m) : mvPolyAux_628 p R e v ∈ addSubgroupMvPolynomial (arithmeticSubmodMatrix_60 p) (analyticAtMatrix p v : ℤ) := by
  have hm := monotoneMvPoly_3 (R := R) (arithmeticSubmodMatrix_60 p (s := s) (m := m))
  have h : Coeff3 (mvPolyAux_97 (R := R) (arithmeticSubmodMatrix_60 p (s := s) (m := m))) 0 m
      (wittVector_95 p (X : arithmeticSubmodMatrix_58 s m → MvPolynomial (arithmeticSubmodMatrix_58 s m) R) (e v.1 % (p : ℤ) ^ m).toNat v.1) := by
    unfold wittVector_95
    simpa only [add_zero] using
      Coeff3.mul hm (Coeff3.pow hm (mvPolyAux_650 p none) _) (mvPolyAux_650 p (some v.1))
  have hvAux := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [analyticAtMatrix]
  push_cast
  ring
/-- 证明条件 PolyH。 -/ theorem aevalMvPoly_13 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : mvPolyWittVector_2 R s m) (hq : PolyH (analyticAtMatrix p) W q) : PolyH (arithmeticSubmodMatrix_60 p) W (aeval (mvPolyAux_628 p R e) q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (MvPolynomial (arithmeticSubmodMatrix_58 s m) R) p :=
      charP_of_injective_algebraMap (algebraMap K (MvPolynomial (arithmeticSubmodMatrix_58 s m) R)).injective p
    rw [← iffSupportIffCastLe] at hq ⊢
    exact aevalMembership_5 _ _ _ (fun v => mvPolyMembership_47 p e v) hq
/-- 估计单项式权重的上界。 -/ theorem finsuppBound_20 {s m : ℕ} (b : arithmeticSubmodMatrix_58 s m →₀ ℕ) :
    Finsupp.weight (arithmeticSubmodMatrix_52 p) b ≤ Finsupp.weight (arithmeticSubmodMatrix_60 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, arithmeticSubmodMatrix_52, arithmeticSubmodMatrix_60]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
/-- 证明 (C r * P).coeff a ∈ V。 -/ theorem algebraMapRange {K R σ : Type} [Field K] [CommRing R] [Algebra K R] (V : Submodule K R) {r : R}
    (hr : r ∈ V) {P : MvPolynomial σ R} (hP : P ∈ (MvPolynomial.map (σ := σ) (algebraMap K R)).range)
    (a : σ →₀ ℕ) : (C r * P).coeff a ∈ V := by
  obtain ⟨P', rfl⟩ := RingHom.mem_range.1 hP
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ hr
/-- 证明左端属于 V。 -/ theorem aevalMemV {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ} (e : Fin s → ℤ)
    (q : mvPolyWittVector_2 R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (b : arithmeticSubmodMatrix_58 s m →₀ ℕ) :
    (aeval (mvPolyAux_628 p R e) q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      mvPolyAux_628 p R e v ∈ (MvPolynomial.map (σ := arithmeticSubmodMatrix_58 s m) (algebraMap K R)).range := fun v =>
    RingHom.mem_range.2 ⟨mvPolyAux_628 p K e v, by
      unfold mvPolyAux_628
      rw [← WittVector.map_coeff, wittVectorEq_110]
      simp [map_X]⟩
  rw [q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  have hprodA : (c.prod fun v k => mvPolyAux_628 p R e v ^ k) ∈
      (MvPolynomial.map (σ := arithmeticSubmodMatrix_58 s m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, mvPolyAux_628 p R e v ^ c v) ∈ _)
  exact algebraMapRange V (hq c) hprodA b
/-- 证明 mvPolyAux_601 p R v 属于右端集合。 -/ theorem mvPolyMemMul {R : Type} [CommRing R] {s m : ℕ} (v : arithmeticSubmodMatrix_58 s m) :
    mvPolyAux_601 p R v ∈ addSubgroupMvPolynomial (smoothTransitionLog p) ((2 * arithmeticSubmodMatrix_52 p v : ℕ) : ℤ) := by
  obtain ⟨_ | i, j⟩ := v
  · refine monotoneMvPoly_3 _ (Nat.cast_le.2 ?_) (mvPolyMembership_12 (R := R) (smoothTransitionLog p) (Sum.inl (none, j.succ)))
    simp only [smoothTransitionLog, arithmeticSubmodMatrix_52, Sum.elim_inl, Fin.val_succ]
    exact Nat.le_mul_of_pos_left _ two_pos
  · have h := (mvPolyAux_97 (R := R) (smoothTransitionLog p (s := s) (m := m))).mul
      (powMemMul_2 (mvPolyAux_97 (R := R) (smoothTransitionLog p (s := s) (m := m)))
        (mvPolyMembership_12 (R := R) (smoothTransitionLog p) (Sum.inr i)) (p ^ ((j : ℕ) + 1)))
      (mvPolyMembership_12 (R := R) (smoothTransitionLog p) (Sum.inl (some i, j.succ)))
    refine monotoneMvPoly_3 _ (le_of_eq ?_) h
    simp only [smoothTransitionLog, arithmeticSubmodMatrix_52, Sum.elim_inl, Sum.elim_inr, Fin.val_succ]
    push_cast
    ring
/-- 证明条件 PolyH。 -/ theorem mvPolyAux_408 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : mvPolyWittVector_2 R s m) (hq : PolyH (analyticAtMatrix p) W q) : PolyH (smoothTransitionLog p) (2 * W) (mvPolyAux_430 p R W e q) := by
  classical
  have hq'' := aevalMvPoly_13 p K e q hq
  rw [← iffSupportIffCastLe]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  have hdb : Finsupp.weight (arithmeticSubmodMatrix_52 p) b ≤ W := (finsuppBound_20 p b).trans (hq'' b hb)
  have hG := prodMemFinsupp (fun v => 2 * arithmeticSubmodMatrix_52 p v) (smoothTransitionLog p) (mvPolyAux_601 p R) (mvPolyMemMul p) b
  rw [Finsupp.prod] at hG
  have h := (mvPolyAux_97 (smoothTransitionLog p)).mul ((mvPolyAux_97 (smoothTransitionLog p)).mul
    (supportIffCApplyMem (smoothTransitionLog p) ((aeval (mvPolyAux_628 p R e) q).coeff b))
    (powMemMul_2 (mvPolyAux_97 (smoothTransitionLog p)) (mvPolyMembership_12 (R := R) (smoothTransitionLog p) (Sum.inl (none, 0) : jacAux s m))
      (W - Finsupp.weight (arithmeticSubmodMatrix_52 p) b))) hG
  refine monotoneMvPoly_3 (smoothTransitionLog p) ?_ h
  have h2 : Finsupp.weight (fun v => 2 * arithmeticSubmodMatrix_52 p v) b = 2 * Finsupp.weight (arithmeticSubmodMatrix_52 p) b := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h1 : smoothTransitionLog p (Sum.inl (none, 0) : jacAux s m) = 1 := by simp [smoothTransitionLog]
  have hFinsuppEqCastLe : (Finsupp.weight (arithmeticSubmodMatrix_52 p) b : ℤ) ≤ W := Nat.cast_le.2 hdb
  rw [h2, h1]
  push_cast [Nat.cast_sub hdb]
  linarith
/-- 证明 (mvPolyAux_430 p R W e q).coeff a ∈ V。 -/ theorem mvPolyMemV_2 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m W : ℕ} (e : Fin s → ℤ)
    (q : mvPolyWittVector_2 R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (a : jacAux s m →₀ ℕ) :
    (mvPolyAux_430 p R W e q).coeff a ∈ V := by
  classical
  have hX : ∀ v : jacAux s m,
      (X v : MvPolynomial (jacAux s m) R) ∈ (MvPolynomial.map (σ := jacAux s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨X v, map_X _ _⟩
  have hG : ∀ v : arithmeticSubmodMatrix_58 s m,
      mvPolyAux_601 p R v ∈ (MvPolynomial.map (σ := jacAux s m) (algebraMap K R)).range := by
    rintro ⟨_ | i, j⟩
    · simp only [mvPolyAux_601]
      exact hX _
    · simp only [mvPolyAux_601]
      exact mul_mem (pow_mem (hX _) _) (hX _)
  rw [mvPolyAux_430, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [mul_assoc]
  exact algebraMapRange V (aevalMemV p e q V hq b)
    (mul_mem (pow_mem (hX _) _) (prod_mem fun v _ => pow_mem (hG v) _)) a
/-- 证明两侧 eval₂ 的值相同。 -/ theorem evalEq_261 {R A : Type} [CommRing R] [CommRing A] {s m : ℕ} (e : Fin s → ℤ) (q : mvPolyWittVector_2 R s m)
    (f : R →+* A) (y : arithmeticSubmodMatrix_58 s m → A) :
    eval₂ f y (aeval (mvPolyAux_628 p R e) q) =
      eval₂ f (fun v => (wittVector_95 p y (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff ((v.2 : ℕ) + 1)) q := by
  have hk : (eval₂Hom f y).comp (algebraMap R (MvPolynomial (arithmeticSubmodMatrix_58 s m) R)) = f :=
    RingHom.ext fun r => by simp
  show eval₂Hom f y (aeval (mvPolyAux_628 p R e) q) = _
  rw [aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, mvPolyAux_628]
  rw [← WittVector.map_coeff, wittVectorEq_110]
  simp
/-- 证明 x' * u₀ ^ k₂ * a ^ k₁ = t * a。 -/ theorem powEqMul_39 {A : Type} [CommRing A] {x₀ x' u₀ wittVector_125 a t : A} {k₁ k₂ : ℕ} (hx : x₀ * x' = 1)
    (ha : u₀ * a = 1) (ht : t * wittVector_125 = u₀ ^ 1) (h0 : x₀ * u₀ ^ k₁ = u₀ ^ k₂ * wittVector_125) :
    x' * u₀ ^ k₂ * a ^ k₁ = t * a := by
  have haux : a ^ k₁ * u₀ ^ k₁ = 1 := by rw [← mul_pow, mul_comm, ha, one_pow]
  linear_combination (-(x' * u₀ ^ k₂ * a ^ k₁)) * ha - x' * u₀ ^ k₂ * a ^ k₁ * a * ht -
    t * a * x' * a ^ k₁ * h0 + t * a * a ^ k₁ * u₀ ^ k₁ * hx + t * a * haux
/-- 化简左端为 x' i ^ p ^ n * (x i).coeff n。 -/ theorem wittVectorCoeff_4 {A : Type} [CommRing A] [CharP A p] (wittVector_115 : CharPWittVectorCond_2 p) {s m : ℕ} (e : Fin s → ℤ)
    (x u' : Fin s → WittVector p A) (u : WittVector p A) (x' t : Fin s → A) (a : A)
    (hx : ∀ i, (x i).coeff 0 * x' i = 1) (ha : u.coeff 0 * a = 1)
    (ht : ∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ 1)
    (hrel : ∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j)
    (i : Fin s) {n : ℕ} (hn : n ≤ m) :
    (wittVector_95 p (coeffAux_25 p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i).coeff n =
      x' i ^ p ^ n * (x i).coeff n := by
  have hα : WittVector.truncate (m + 1) (inlE p 1 fun j => coeffAux_25 p (m := m) u u' a (fun i => t i * a) (none, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p a * u) := by
    rw [WVD.wittIffCoeff]
    intro j hj
    rw [WVD.wittEqCoeff]
    rcases j with _ | j
    · rw [inlEqEq_6, pow_zero, pow_one]
      linear_combination -ha
    · rw [inlEqEq_4 p _ _ (by omega : j < m)]
      rfl
  have hβ : WittVector.truncate (m + 1)
      (inlE p 1 fun j => coeffAux_25 p (m := m) u u' a (fun i => t i * a) (some i, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (t i * a) * u' i) := by
    rw [WVD.wittIffCoeff]
    intro j hj
    rw [WVD.wittEqCoeff]
    rcases j with _ | j
    · rw [inlEqEq_6, pow_zero, pow_one]
      linear_combination -ha - a * ht i
    · rw [inlEqEq_4 p _ _ (by omega : j < m)]
      rfl
  have htrAux : WittVector.truncate (m + 1)
      (wittVector_95 p (coeffAux_25 p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i) =
      WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ (e i % (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (t i * a) * u' i)) := by
    rw [wittVector_95, map_mul, map_pow, hα, hβ, ← map_pow, ← map_mul]
  have h0 : (x i).coeff 0 * u.coeff 0 ^ (-e i).toNat = u.coeff 0 ^ (e i).toNat * (u' i).coeff 0 := by
    have h := hrel i 0 (Nat.zero_le _)
    rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeffEq_4, coeffEq_4] at h
  have hc : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i * a := powEqMul_39 (hx i) ha (ht i) h0
  rw [WVD.wittIffCoeff.1 htrAux n hn, ← hc, ← wittVector_115 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hrel i) n hn,
    WVD.wittEqCoeff]
/-- 给出 elimCoeff 的计算公式。 -/ theorem inlCoeff_4 {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {s m : ℕ} (u : WittVector p A)
    (u' : Fin s → WittVector p A) (t : Fin s → A) (a : A) (ha : u.coeff 0 * a = 1) (v : arithmeticSubmodMatrix_58 s m) :
    elimCoeff p (m := m) u u' t (Sum.inl (none, 0)) ^ arithmeticSubmodMatrix_52 p v * coeffAux_25 p u u' a (fun i => t i * a) v =
      eval₂ f (elimCoeff p u u' t) (mvPolyAux_601 p R v) := by
  obtain ⟨_ | i, j⟩ := v
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [mvPolyAux_601, coeffAux_25, arithmeticSubmodMatrix_52, eval₂_X, elimCoeff, Sum.elim_inl, Option.elim_none, Fin.val_zero,
      Fin.val_succ]
    linear_combination u.coeff ((j : ℕ) + 1) * h
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [mvPolyAux_601, coeffAux_25, arithmeticSubmodMatrix_52, eval₂_mul, eval₂_pow, eval₂_X, elimCoeff, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, Option.elim_some, Fin.val_zero, Fin.val_succ]
    linear_combination t i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1) * h
end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.HqSubsingletonOrNontrivialTheory
open MvPolynomial Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.HqSubsingletonOrNontrivialTheory in
/-- 证明条件 ArithSubmodMatrixCond_7。 -/ theorem Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.primeCharP_4 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.ArithSubmodMatrixCond_7 p K := by
  intro p _ K _ _ wittVector_115 familyAux_3 R _ _ s m W V q hV hW e
  unfold Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.SubalgebraEndMvPolyCond
  refine ⟨mvPolyAux_430 p R W e q, mvPolyMemV_2 p e q V hV, mvPolyAux_408 p K e q hW, ?_⟩
  intro A _ _ f x u' u x' t hx hu ht hrel
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  have hz : Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.elimCoeff p u u' t (Sum.inl (none, 0) : Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.jacAux s m) = u.coeff 0 := by
    simp [Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.elimCoeff]
  have key := familyAux_3 R A (arithmeticSubmodMatrix_58 s m) (Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.jacAux s m) f.toRingHom (arithmeticSubmodMatrix_52 p) W
    (aeval (mvPolyAux_628 p R e) q) (coeffAux_25 p u u' a fun i => t i * a) (mvPolyAux_601 p R) (Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.elimCoeff p u u' t)
    (Sum.inl (none, 0)) (fun b hb => (finsuppBound_20 p b).trans (aevalMvPoly_13 p K e q hW b hb))
    (inlCoeff_4 p f.toRingHom u u' t a ha)
  rw [hz] at key
  rw [mvPolyAux_430]
  refine Eq.trans ?_ key
  rw [evalEq_261]
  congr 2
  funext v
  rw [wittVectorCoeff_4 p wittVector_115 e x u' u x' t a hx ha ht hrel v.1 (Nat.succ_le_of_lt v.2.isLt), mul_comm]
end
end

/- P.M05035 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open MvPolynomial IntermediateField
/-- 取值为 MvPolynomial (Fin s) ℤ。 -/ abbrev mvPolyFractionRing_2 (s : ℕ) := MvPolynomial (Fin s) ℤ
/-- 取值为 FractionRing (mvPolyFractionRing_2 s)。 -/ abbrev fractionRingAlgClosure (s : ℕ) := FractionRing (mvPolyFractionRing_2 s)
/-- 取值为 AlgebraicClosure (fractionRingAlgClosure s)。 -/ abbrev algebraicClosureIntegralClosure (s : ℕ) := AlgebraicClosure (fractionRingAlgClosure s)
/-- 由 integralClosure 构造 integralClosureIntermediateField。 -/ abbrev integralClosureIntermediateField (s : ℕ) := integralClosure (mvPolyFractionRing_2 s) (algebraicClosureIntegralClosure s)
/-- 由 IntermediateField 构造 intermediateFieldAux_17。 -/ abbrev intermediateFieldAux_17 (s : ℕ) := IntermediateField (fractionRingAlgClosure s) (algebraicClosureIntegralClosure s)
/-- 用结构映射的取值定义 derivationAux_4。 -/ abbrev derivationAux_4 {s : ℕ} : mvPolyFractionRing_2 s →+* integralClosureIntermediateField s := algebraMap (mvPolyFractionRing_2 s) (integralClosureIntermediateField s)
/-- 用结构映射的取值定义 algebraMapMvPoly。 -/ def algebraMapMvPoly {s : ℕ} (K : intermediateFieldAux_17 s) (i : Fin s) : K :=
  algebraMap (fractionRingAlgClosure s) K (algebraMap (mvPolyFractionRing_2 s) (fractionRingAlgClosure s) (MvPolynomial.X i))
/-- 规定 ‖χ y‖ ≤ (X * r) ^ b。 -/ def DerivationMvPolyCond (X b : ℕ) {s : ℕ} (y : integralClosureIntermediateField s) : Prop :=
  ∀ (χ : integralClosureIntermediateField s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (derivationAux_4 (MvPolynomial.X i))‖ ≤ r) → ‖χ y‖ ≤ (X * r) ^ b
/-- 要求存在 y 等，使所列约束同时成立。 -/ def ArithSubmodMatrixCond (X b : ℕ) {s : ℕ} {K : intermediateFieldAux_17 s} (f : K) : Prop :=
  ∃ y z : integralClosureIntermediateField s, (y : algebraicClosureIntegralClosure s) ∈ K ∧ (z : algebraicClosureIntegralClosure s) ∈ K ∧ DerivationMvPolyCond X b y ∧ DerivationMvPolyCond X b z ∧ z ≠ 0 ∧
    (f : algebraicClosureIntegralClosure s) * z = y
/-- 汇集 D、coord 等数据。 -/ structure IntermediateFieldDerivationCoordData {s : ℕ} (K : intermediateFieldAux_17 s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (algebraMapMvPoly K j) = if i = j then 1 else 0
/-- 用行列式定义 det。 -/ def IntermediateFieldDerivationCoordData.det {s : ℕ} {K : intermediateFieldAux_17 s} (𝒟 : IntermediateFieldDerivationCoordData K) (v : Fin s → K) : K := (Matrix.of fun a i => 𝒟.D i (v a)).det
/-- 规定所列各项多项式取值条件。 -/ def MvPolyMaxCond : Prop :=
  ∀ (σ : Type) (X a b : ℕ) (P P' : MvPolynomial σ ℤ), 2 ≤ X →
    (MatDer X a P → a ≤ b → MatDer X b P) ∧ (MatDer X b P → MatDer X b (-P)) ∧
    (MatDer X a P → MatDer X b P' → MatDer X (max a b + 1) (P + P')) ∧
    (MatDer X a P → MatDer X b P' → MatDer X (a + b) (P * P')) ∧
    (∀ i, MatDer X b P → MatDer X (2 * b) (pderiv i P)) ∧
    ∀ (τ : Type) (Q : σ → MvPolynomial τ ℤ), MatDer X a P → (∀ i, MatDer X b (Q i)) → MatDer X (a + a * b) (aeval Q P)
/-- 规定所列各项多项式取值条件。 -/ def MaxDerivationCond : Prop :=
  ∀ (s X a b : ℕ) (y y' : integralClosureIntermediateField s), 2 ≤ X →
    (DerivationMvPolyCond X a y → a ≤ b → DerivationMvPolyCond X b y) ∧ (DerivationMvPolyCond X b y → DerivationMvPolyCond X b (-y)) ∧
    (DerivationMvPolyCond X a y → DerivationMvPolyCond X b y' → DerivationMvPolyCond X (max a b + 1) (y + y')) ∧
    (DerivationMvPolyCond X a y → DerivationMvPolyCond X b y' → DerivationMvPolyCond X (a + b) (y * y')) ∧
    (∀ P : mvPolyFractionRing_2 s, MatDer X b P → DerivationMvPolyCond X b (derivationAux_4 P)) ∧
    (∀ (ι : Type) (P : MvPolynomial ι ℤ) (v : ι → integralClosureIntermediateField s), MatDer X a P → (∀ i, DerivationMvPolyCond X b (v i)) →
      DerivationMvPolyCond X (a + a * b) (aeval v P)) ∧
    ∀ (φ : algebraicClosureIntegralClosure s ≃ₐ[fractionRingAlgClosure s] algebraicClosureIntegralClosure s) (hφ : IsIntegral (mvPolyFractionRing_2 s) (φ y)), DerivationMvPolyCond X b y →
      DerivationMvPolyCond X b (⟨φ y, hφ⟩ : integralClosureIntermediateField s)
/-- 要求存在满足所列约束的 χ。 -/ def DerivationMvPolyCond_3 : Prop :=
  ∀ (s : ℕ) (t : Fin s → ℂ), ∃ χ : integralClosureIntermediateField s →+* ℂ, ∀ i, χ (derivationAux_4 (MvPolynomial.X i)) = t i
/-- 规定各复数值环同态下的模长界。 -/ def PolyMonicCond_3 : Prop :=
  ∀ (X b s : ℕ) (q : Polynomial (integralClosureIntermediateField s)) (y : integralClosureIntermediateField s), 2 ≤ X → q.Monic → (∀ k, DerivationMvPolyCond X b (q.coeff k)) →
    q.IsRoot y → DerivationMvPolyCond X (b + 1) y
/-- 要求存在满足所列约束的 y。 -/ def PolyMonicCond_4 : Prop :=
  ∀ (s n : ℕ) (q : Polynomial (integralClosureIntermediateField s)) (χ : integralClosureIntermediateField s →+* ℂ) (c : Fin n → ℂ), q.Monic →
    q.map χ = ∏ i, (Polynomial.X - Polynomial.C (c i)) →
    ∃ y : Fin n → integralClosureIntermediateField s, q = ∏ i, (Polynomial.X - Polynomial.C (y i)) ∧ ∀ i, χ (y i) = c i
/-- 要求存在 y 使 q.IsRoot y。 -/ def PolyMonicCond_2 : Prop :=
  ∀ (s : ℕ) (q : Polynomial (integralClosureIntermediateField s)) (χ : integralClosureIntermediateField s →+* ℂ) (c : ℂ), q.Monic → (q.map χ).IsRoot c →
    ∃ y, q.IsRoot y ∧ χ y = c
/-- 规定 P.totalDegree ≤ b 等条件。 -/ def DerivationTotalDegreeCond : Prop :=
  ∀ (X b s : ℕ) (P : mvPolyFractionRing_2 s), 2 ≤ X → DerivationMvPolyCond X b (derivationAux_4 P) →
    P.totalDegree ≤ b ∧ (∀ a, (P.coeff a).natAbs ≤ X ^ b) ∧ MatDer X (b + s * b) P
/-- 规定条件 DerivationTotalDegreeCond。 -/ def ArithSubmodMatrixCond_19 : Prop := DerivationMvPolyCond_3 → DerivationTotalDegreeCond
/-- 规定所列各项结构映射条件。 -/ def IntermediateFieldFiniteDimensional_5 : Prop :=
  ∀ (X b N s : ℕ) (K : intermediateFieldAux_17 s) [FiniteDimensional (fractionRingAlgClosure s) K] (y : integralClosureIntermediateField s) (hy : (y : algebraicClosureIntegralClosure s) ∈ K),
    2 ≤ X → Module.finrank (fractionRingAlgClosure s) K ≤ N → DerivationMvPolyCond X b y →
    NatDegreeCoeffCond X ((s + 1) * (N * b + N)) (minpoly (mvPolyFractionRing_2 s) y) ∧ (minpoly (mvPolyFractionRing_2 s) y).natDegree ≤ N ∧
    (∃ P : mvPolyFractionRing_2 s, algebraMap (mvPolyFractionRing_2 s) (fractionRingAlgClosure s) P = Algebra.trace (fractionRingAlgClosure s) K ⟨y, hy⟩ ∧ DerivationMvPolyCond X (b + N) (derivationAux_4 P)) ∧
    ∃ (P : mvPolyFractionRing_2 s) (y' : integralClosureIntermediateField s), (y' : algebraicClosureIntegralClosure s) ∈ K ∧ derivationAux_4 P = y * y' ∧ (y ≠ 0 → P ≠ 0) ∧
      DerivationMvPolyCond X (2 * (N * b + N)) (derivationAux_4 P) ∧ DerivationMvPolyCond X (2 * (N * b + N)) y'
/-- 要求存在 ν 使 ν ≠ 0。 -/ def MinpolyNatDegreeCond_3 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : integralClosureIntermediateField s), 2 ≤ X → s ≤ b → DerivationMvPolyCond X b Θ → (minpoly (mvPolyFractionRing_2 s) Θ).natDegree ≤ b →
    ∃ ν : mvPolyFractionRing_2 s, ν ≠ 0 ∧ MatDer X (G b) ν ∧
      (∃ e : Polynomial (mvPolyFractionRing_2 s),
        Polynomial.aeval Θ (minpoly (mvPolyFractionRing_2 s) Θ).derivative * Polynomial.aeval Θ e = derivationAux_4 (ν ^ 2)) ∧
      ∀ y : integralClosureIntermediateField s, (y : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯ → DerivationMvPolyCond X b y →
        ∃ e : Polynomial (mvPolyFractionRing_2 s), NatDegreeCoeffCond X (G b) e ∧ derivationAux_4 ν * y = Polynomial.aeval Θ e
/-- 规定非空性。 -/ def IntermediateFieldFiniteDimensional_7 : Prop :=
  ∀ (s : ℕ) (K : intermediateFieldAux_17 s) [FiniteDimensional (fractionRingAlgClosure s) K], Nonempty (IntermediateFieldDerivationCoordData K)
/-- 给出 D (aeval v P) 的等价表达式。 -/ def DerivationMvPolyCond_2 : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] (D : Derivation ℤ R R) (v : ι → R) (P : MvPolynomial ι ℤ),
    D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o)
/-- 规定所列各项多项式取值条件。 -/ def IntermediateFieldFiniteDimensional_6 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (K : intermediateFieldAux_17 s) [FiniteDimensional (fractionRingAlgClosure s) K] (𝒟 : IntermediateFieldDerivationCoordData K), 2 ≤ X → s ≤ b →
    Module.finrank (fractionRingAlgClosure s) K ≤ b →
    (∀ f : K, ArithSubmodMatrixCond X b f → ArithSubmodMatrixCond X b f⁻¹ ∧ ∀ i, ArithSubmodMatrixCond X (G b) (𝒟.D i f)) ∧
    (∀ v : Fin s → K, (∀ a, ArithSubmodMatrixCond X b (v a)) → ArithSubmodMatrixCond X (G b) (𝒟.det v)) ∧
    ∀ (ι : Type) [Fintype ι] (v : ι → K) (P : MvPolynomial ι ℤ), Fintype.card ι ≤ b → (∀ i, ArithSubmodMatrixCond X b (v i)) →
      MatDer X b P → ArithSubmodMatrixCond X (G b) (aeval v P)
/-- 要求存在 P 使 MatDer X (G b) P。 -/ def MinpolyNatDegreeCond_2 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : integralClosureIntermediateField s) (𝒟 : IntermediateFieldDerivationCoordData (fractionRingAlgClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯) (v : Option (Fin s) → (fractionRingAlgClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯)
    (j : Fin s), 2 ≤ X → s ≤ b → DerivationMvPolyCond X b Θ → (minpoly (mvPolyFractionRing_2 s) Θ).natDegree ≤ b → (∀ o, ArithSubmodMatrixCond X b (v o)) →
    𝒟.det (fun i => v (some i)) ≠ 0 → 𝒟.det (Function.update (fun i => v (some i)) j (v none)) ≠ 0 →
    ∃ P, MatDer X (G b) P ∧ aeval v P = 0 ∧ aeval v (pderiv none P) ≠ 0 ∧ aeval v (pderiv (some j) P) ≠ 0
/-- 规定条件 IntermediateFieldFiniteDimensional_5。 -/ def ArithSubmodMatrixCond_21 : Prop := MaxDerivationCond → DerivationTotalDegreeCond → IntermediateFieldFiniteDimensional_5
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

/- P.M44687 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open Arithmetic.submoduleMatrix.Core MvPolynomial IntermediateField
/-- 汇集 Θ、hΘ 等数据。 -/ structure MinpolyNatDegreeDerivationMinpoly (X b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) where
  Θ : integralClosureIntermediateField s
  hΘ : DerivationMvPolyCond X b Θ ∧ (minpoly (mvPolyFractionRing_2 s) Θ).natDegree ≤ b
  χ : integralClosureIntermediateField s →+* ℂ
  hχ : ∀ i, χ (derivationAux_4 (MvPolynomial.X i)) = t i
  g₀ : ℤ
  hg : g₀ ≠ 0 ∧ g₀.natAbs ≤ X ^ b
  y : Fin d → integralClosureIntermediateField s
  hy : ∀ i, (y i : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯ ∧ DerivationMvPolyCond X b (y i) ∧ χ (y i) = g₀ * c i
  ζ : integralClosureIntermediateField s
  hζ : (ζ : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯ ∧ ζ ^ d.factorial = 1 ∧ IsPrimitiveRoot (χ ζ) d.factorial
  coords : ∀ j, ∃ P : MvPolynomial (Fin d) ℤ,
    aeval (fun i => (y i : algebraicClosureIntegralClosure s) / g₀) P = ((derivationAux_4 (MvPolynomial.X j) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s)
/-- 要求存在 Θ 使 DerivationMvPolyCond X (G b) Θ。 -/ def FinrankAdjoinCond (G : ℕ → ℕ) : Prop :=
  ∀ (X b s n : ℕ) (g : Fin n → integralClosureIntermediateField s), 2 ≤ X → n ≤ b → (∀ k, DerivationMvPolyCond X b (g k)) →
    Module.finrank (fractionRingAlgClosure s) (adjoin (fractionRingAlgClosure s) (Set.range fun k => (g k : algebraicClosureIntegralClosure s))) ≤ b →
    ∃ Θ : integralClosureIntermediateField s, DerivationMvPolyCond X (G b) Θ ∧ (minpoly (mvPolyFractionRing_2 s) Θ).natDegree ≤ b ∧
      ∀ k, (g k : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯
/-- 规定非空性。 -/ def NumFieldLmulCharpolyCond (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S : MvPIsLeft X b s r (lmulCharpoly d x₀))
    (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)), Module.finrank ℚ F = d → s + r = d → 0 < d → 2 ≤ X → d ≤ b →
    Nonempty (MinpolyNatDegreeDerivationMinpoly X (G b) s d S.imEqLm fun i => σ i x₀)
/-- 汇集 dl、δ 等数据。 -/ structure PolySmallMinpolyMinpolyData (X b : ℕ) {s : ℕ} {Φ : Type} (Θ : integralClosureIntermediateField s) (f : Φ → (fractionRingAlgClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯) where
  dl : mvPolyFractionRing_2 s
  δ : mvPolyFractionRing_2 s
  el : Φ → Polynomial (mvPolyFractionRing_2 s)
  small : MatDer X b dl ∧ MatDer X b δ ∧ NatDegreeCoeffCond X b (minpoly (mvPolyFractionRing_2 s) Θ) ∧
    ∀ φ, NatDegreeCoeffCond X b (el φ) ∧ NatDegreeCoeffCond X b (minpoly (mvPolyFractionRing_2 s) (Polynomial.aeval Θ (el φ)))
  ne : δ ≠ 0 ∧ dl ∣ δ
  rel : ∀ φ, ((derivationAux_4 dl : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) * (f φ : algebraicClosureIntegralClosure s) = (Polynomial.aeval Θ (el φ) : integralClosureIntermediateField s)
  A : Type
  [ring : CommRing A]
  ι : A →+* (fractionRingAlgClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯
  inj : Function.Injective ι
  T : Fin s → A
  x : Φ → A
  lift : (∀ i, ι (T i) = algebraMapMvPoly _ i) ∧ ∀ φ, ι (x φ) = f φ
  spec : ∀ (S : Type) [CommRing S] (T' : Fin s → S) (carrierA : S) (v : Φ → S), IsUnit (aeval T' dl) →
    (minpoly (mvPolyFractionRing_2 s) Θ).eval₂ (aeval T').toRingHom carrierA = 0 →
    (∀ φ, aeval T' dl * v φ = (el φ).eval₂ (aeval T').toRingHom carrierA) →
    IsUnit ((minpoly (mvPolyFractionRing_2 s) Θ).derivative.eval₂ (aeval T').toRingHom carrierA) ∧
    (∀ φ, (minpoly (mvPolyFractionRing_2 s) (Polynomial.aeval Θ (el φ))).eval₂ (aeval T').toRingHom
      ((el φ).eval₂ (aeval T').toRingHom carrierA) = 0) ∧
    ∃ ρ : A →+* S, (∀ i, ρ (T i) = T' i) ∧ ∀ φ, ρ (x φ) = v φ
  sep : ∀ χ : integralClosureIntermediateField s →+* ℂ, χ (derivationAux_4 δ) ≠ 0 → ∀ φ,
    ((minpoly (mvPolyFractionRing_2 s) (Polynomial.aeval Θ (el φ))).map (χ.comp derivationAux_4)).Separable ∧
    ∀ c, ((minpoly (mvPolyFractionRing_2 s) (Polynomial.aeval Θ (el φ))).map (χ.comp derivationAux_4)).IsRoot c →
      ∃ ϑ, ((minpoly (mvPolyFractionRing_2 s) Θ).map (χ.comp derivationAux_4)).IsRoot ϑ ∧ c = (el φ).eval₂ (χ.comp derivationAux_4) ϑ
/-- 规定非空性。 -/ def CardMinpolyCond (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Φ : Type) [Fintype Φ] (Θ : integralClosureIntermediateField s) (f : Φ → (fractionRingAlgClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯), 2 ≤ X → s ≤ b →
    Fintype.card Φ ≤ b → DerivationMvPolyCond X b Θ → (minpoly (mvPolyFractionRing_2 s) Θ).natDegree ≤ b → (∀ φ, ArithSubmodMatrixCond X b (f φ)) →
    Nonempty (PolySmallMinpolyMinpolyData X (G b) Θ f)
/-- 取值为 (β i).elim (algebraMapMvPoly K i) v。 -/ def elimAux_37 {s : ℕ} {K : intermediateFieldAux_17 s} {srMvP : Type} (v : srMvP → K) (β : Fin s → Option srMvP) (i : Fin s) : K :=
  (β i).elim (algebraMapMvPoly K i) v
/-- 要求存在 S 等，使所列约束同时成立。 -/ def MinpolyNatDegreeCond (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (srMvP : Type) [Fintype srMvP] [DecidableEq srMvP] (Θ : integralClosureIntermediateField s) (𝒟 : IntermediateFieldDerivationCoordData (fractionRingAlgClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯)
    (v : srMvP → (fractionRingAlgClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯), 2 ≤ X → 0 < s → s ≤ b → DerivationMvPolyCond X b Θ →
    (minpoly (mvPolyFractionRing_2 s) Θ).natDegree ≤ b → (∀ a, ArithSubmodMatrixCond X b (v a)) →
    ∃ (S : Finset (Fin s → Option srMvP)) (root : S) (par : S → S) (pos : S → Fin s)
      (P : S → MvPolynomial (Option (Fin s)) ℤ),
      root.1 = (fun _ => none) ∧ (∀ β : S, 𝒟.det (elimAux_37 v β) ≠ 0 ∧ MatDer X (G b) (P β)) ∧
      (∀ β ≠ root, β.1 (pos β) ≠ none ∧ (par β).1 = Function.update β.1 (pos β) none ∧
        aeval (fun o => o.elim (algebraMapMvPoly _ (pos β)) (elimAux_37 v β)) (P β) = 0 ∧
        aeval (fun o => o.elim (algebraMapMvPoly _ (pos β)) (elimAux_37 v β)) (pderiv none (P β)) ≠ 0 ∧
        aeval (fun o => o.elim (algebraMapMvPoly _ (pos β)) (elimAux_37 v β)) (pderiv (some (pos β)) (P β)) ≠ 0 ∧
        𝒟.det (elimAux_37 v (par β)) * aeval (fun o => o.elim (algebraMapMvPoly _ (pos β)) (elimAux_37 v β)) (pderiv none (P β)) =
          -(aeval (fun o => o.elim (algebraMapMvPoly _ (pos β)) (elimAux_37 v β)) (pderiv (some (pos β)) (P β)) *
            𝒟.det (elimAux_37 v β))) ∧
      ∀ H : Fin s → srMvP, 𝒟.det (fun a => v (H a)) ≠ 0 → ∃ π : Equiv.Perm (Fin s), (fun a => some (H (π a))) ∈ S
/-- 规定所列各项矩阵条件。 -/ def SubringCond_17 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] (Γ : Subring (K × L)) {d s : ℕ} (ζ : K) (ζ' : L) (x : Fin d → K) (x' : Fin d → L)
    (g : Fin d → Fin s → K) (g' : Fin d → Fin s → L), (ζ, ζ') ∈ Γ →
    (∀ i, (x i, x' i) ∈ Γ ∧ ((x i)⁻¹, (x' i)⁻¹) ∈ Γ ∧ ∀ j, (g i j, g' i j) ∈ Γ) →
    (∀ b : PermEquivPermData d, (b.algMap ζ x, b.algMap ζ' x') ∈ Γ ∧ (b.val ζ x, b.val ζ' x') ∈ Γ ∧
      ∀ j, (b.evalLeUniv ζ x g j, b.evalLeUniv ζ' x' g' j) ∈ Γ) ∧
    ∀ H : Fin s → PermEquivPermData d, (∀ a, (((H a).algMap ζ x)⁻¹, ((H a).algMap ζ' x')⁻¹) ∈ Γ) →
      (matrixDependent ζ x g H, matrixDependent ζ' x' g' H) ∈ Γ
/-- 规定所列各项矩阵条件。 -/ def CharZeroDerivationCond_20 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] {d s : ℕ} (D : Fin s → Derivation ℤ K K) (ζ : K) (x : Fin d → K),
    ζ ^ d.factorial = 1 →
    (∀ (b : PermEquivPermData d) j, D j (b.algMap ζ x) = b.evalLeUniv ζ x (fun i j => D j (x i)) j) ∧
    ∀ H : Fin s → PermEquivPermData d, (∀ a, (H a).algMap ζ x ≠ 0) →
      (Matrix.of fun a j => D j ((H a).val ζ x)).det = (∏ a, (H a).val ζ x) * matrixDependent ζ x (fun i j => D j (x i)) H
/-- 要求存在 P 等，使所列约束同时成立。 -/ def MvPolyAevalCond_19 (G : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (b : PermEquivPermData d), ∃ P P' : MvPolynomial (Option (Fin d × Bool)) ℤ, MatDer 2 (G d) P ∧ MatDer 2 (G d) P' ∧
    ∀ (K : Type) [Field K] (ζ : K) (x : Fin d → K),
      aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) P = b.algMap ζ x ∧
      aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) P' = b.val ζ x
/-- 要求存在 L 使 FiniteDimensional ℚ L。 -/ def NumFieldPolyCond_14 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Polynomial ℚ), q ≠ 0 → ∃ L : IntermediateField ℚ ℂ,
    FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Nat.card (L ≃ₐ[ℚ] L) ≤ (q.natDegree + Module.finrank ℚ F).factorial ∧
    (∀ z : ℂ, Polynomial.aeval z q = 0 → z ∈ L) ∧ ∀ (σ : F →ₐ[ℚ] ℂ) y, σ y ∈ L
/-- 要求存在满足所列不等条件的 A。 -/ def SingleMatrixCond : Prop :=
  ∀ (L : Type) [Field L] {d s : ℕ} (g : Fin d → Fin s → L), (∀ j, ∃ c : Fin d → L, ∑ i, c i • g i = Pi.single j 1) →
    ∃ A : Fin s → Fin d, (Matrix.of fun a => g (A a)).det ≠ 0
/-- 规定含结构映射的等式。 -/ def NumFieldFinrankCond_61 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) (x : F), Module.finrank ℚ F = d →
    ((Algebra.lmul ℚ F x).charpoly).map (algebraMap ℚ ℂ) = ∏ i, (Polynomial.X - Polynomial.C (σ i x))
/-- 规定 MonotoneCond_2 的适用条件。 -/ def MonotoneCondCond_10 : Prop := NumFieldFinrankCond_61 → MonotoneCond_2 NumFieldLmulCharpolyCond_2
/-- 规定条件 MonotoneCond_2 NumFieldLmulCharpolyCond。 -/ def MonotoneCondCond_19 : Prop :=
  NumFieldFinrankCond_61 → DerivationMvPolyCond_3 → MaxDerivationCond → PolyMonicCond_3 → PolyMonicCond_4 → MonotoneCond_2 FinrankAdjoinCond →
    MonotoneCond_2 NumFieldLmulCharpolyCond
/-- 规定条件 MonotoneCond_2 MinpolyNatDegreeCond_3。 -/ def MonotoneCondCond_15 : Prop :=
  MaxDerivationCond → DerivationMvPolyCond_3 → DerivationTotalDegreeCond → IntermediateFieldFiniteDimensional_5 → MonotoneCond_2 MinpolyNatDegreeCond_3
/-- 规定 MonotoneCond_2 的适用条件。 -/ def MonotoneCondCond_18 : Prop :=
  MvPolyMaxCond → MaxDerivationCond → IntermediateFieldFiniteDimensional_5 → DerivationMvPolyCond_2 → MonotoneCond_2 IntermediateFieldFiniteDimensional_6
/-- 规定条件 MonotoneCond_2 MinpolyNatDegreeCond_2。 -/ def MonotoneCondCond_7 : Prop :=
  MaxDerivationCond → DerivationMvPolyCond_3 → DerivationTotalDegreeCond → IntermediateFieldFiniteDimensional_5 → DerivationMvPolyCond_2 → MonotoneCond_2 MinpolyNatDegreeCond_2
/-- 规定条件 MonotoneCond_2 MinpolyNatDegreeCond。 -/ def MonotoneCondCond_4 : Prop := DerivationMvPolyCond_2 → MonotoneCond_2 MinpolyNatDegreeCond_2 → MonotoneCond_2 MinpolyNatDegreeCond
/-- 规定条件 MonotoneCond_2 CardMinpolyCond。 -/ def MonotoneCondCond_16 : Prop :=
  MvPolyMaxCond → MaxDerivationCond → DerivationMvPolyCond_3 → PolyMonicCond_3 → PolyMonicCond_4 → PolyMonicCond_2 → DerivationTotalDegreeCond → IntermediateFieldFiniteDimensional_5 →
    MonotoneCond_2 MinpolyNatDegreeCond_3 → MonotoneCond_2 CardMinpolyCond
/-- 规定条件 MonotoneCond_2 ArithSubmodMatrixCond_2。 -/ def MonotoneCondCond_6 : Prop :=
  MvPolyMaxCond → MaxDerivationCond → DerivationMvPolyCond_3 → PolyMonicCond_3 → PolyMonicCond_4 → PolyMonicCond_2 → DerivationTotalDegreeCond → IntermediateFieldFiniteDimensional_5 →
    MonotoneCond_2 ArithSubmodMatrixCond_2
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

/- P.M39201 -/
section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
/-- 证明 X ^ b ≤ X' ^ b'。 -/ theorem powBoundAux_352 {X X' b b' : ℕ} (hX : 1 ≤ X) (ec2 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  (Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left ec2 b')
/-- 证明条件 MatDer X' b' P。 -/ theorem MatDer.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : MatDer X b P) (hX : 1 ≤ X)
    (ec2 : X ≤ X') (hb : b ≤ b') : MatDer X' b' P :=
  ⟨h.1.trans hb, h.2.trans (powBoundAux_352 hX ec2 hb)⟩
/-- 证明条件 NatDegreeCoeffCond X' b' q。 -/ theorem NatDegreeCoeffCond.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : NatDegreeCoeffCond X b q) (hX : 1 ≤ X) (ec2 : X ≤ X') (hb : b ≤ b') : NatDegreeCoeffCond X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX ec2 hb⟩
/-- 用首一多项式定义 mono。 -/ def MvPIsLeft.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : MvPIsLeft X b s r a) (hX : 1 ≤ X) (ec2 : X ≤ X')
    (hb : b ≤ b') : MvPIsLeft X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (powBoundAux_352 hX ec2 hb),
    fun i j => (S.inv.2.2.2 i j).trans (powBoundAux_352 hX ec2 hb)⟩
  scale := S.scale
  hScaleDistinct := ⟨S.hScaleDistinct.1, S.hScaleDistinct.2.trans (powBoundAux_352 hX ec2 hb)⟩
  eqn := S.eqn
  eqnMonic := fun i => ⟨(S.eqnMonic i).1, (S.eqnMonic i).2.1.mono hX ec2 hb, (S.eqnMonic i).2.2⟩
/-- 逐项验证 ArithSubmodMatrixCond_4 所需的条件。 -/ theorem monoAux_8 : ArithSubmodMatrixCond_4 :=
  ⟨fun _ _ _ _ _ _ _ _ S hX ec2 hb => ⟨S.mono (by omega) ec2 hb, rfl⟩,
    fun _ _ _ _ _ _ hX ec2 hκ ⟨H, h0, hs, he⟩ => ⟨H, h0, hs.mono (by omega) ec2 hκ, he⟩⟩
end Arithmetic.submoduleMatrix.NumberFieldSide
end

/- P.M57329 -/
section
namespace Arithmetic.submoduleMatrix.NumberFieldSide.PrimeCharPCond
open MvPolynomial IntermediateField
section Constants
/-- 化简左端为 c.natAbs。 -/ theorem supportCoeffLeNatAbs_4 {σ : Type} (c : ℤ) : supportCoeff (C c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  unfold supportCoeff
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [C_apply, support_monomial, ite_eq_right hc, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]
/-- 证明多项式的次数及系数界。 -/ theorem mvPolyAux_284 {X a : ℕ} {σ : Type} {c : ℤ} (h : c.natAbs ≤ X ^ a) : MatDer X a (C c : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_C]; exact Nat.zero_le _, by rw [supportCoeffLeNatAbs_4]; exact h⟩
/-- 证明 c.natAbs ≤ X ^ a。 -/ theorem natAbsLePow {X a : ℕ} {σ : Type} {c : ℤ} (h : MatDer X a (C c : MvPolynomial σ ℤ)) :
    c.natAbs ≤ X ^ a := by
  rw [← supportCoeffLeNatAbs_4 (σ := σ)]; exact h.2
end Constants
section integersAux
variable (scaleAux_6 : MaxDerivationCond) {X s : ℕ} (hX : 2 ≤ X)
include scaleAux_6 hX
/-- 证明各复数值环同态下的模长界。 -/ theorem lmulAux {a b : ℕ} {y : integralClosureIntermediateField s} (hy : DerivationMvPolyCond X a y) (hab : a ≤ b) : DerivationMvPolyCond X b y :=
  (scaleAux_6 s X a b y y hX).1 hy hab
/-- 证明各复数值环同态下的模长界。 -/ theorem lmulAux_2 {a b : ℕ} {y y' : integralClosureIntermediateField s} (hy : DerivationMvPolyCond X a y) (hy' : DerivationMvPolyCond X b y') : DerivationMvPolyCond X (a + b) (y * y') :=
  (scaleAux_6 s X a b y y' hX).2.2.2.1 hy hy'
/-- 证明各复数值环同态下的模长界。 -/ theorem maxAux_41 {a b : ℕ} {y y' : integralClosureIntermediateField s} (hy : DerivationMvPolyCond X a y) (hy' : DerivationMvPolyCond X b y') :
    DerivationMvPolyCond X (max a b + 1) (y + y') :=
  (scaleAux_6 s X a b y y' hX).2.2.1 hy hy'
/-- 证明各复数值环同态下的模长界。 -/ theorem derivationAux_56 {b : ℕ} {P : mvPolyFractionRing_2 s} (h : MatDer X b P) : DerivationMvPolyCond X b (derivationAux_4 P) :=
  (scaleAux_6 s X b b 0 0 hX).2.2.2.2.1 P h
/-- 证明各复数值环同态下的模长界。 -/ theorem numberFieldEqZero_2 (a : ℕ) : DerivationMvPolyCond X a (0 : integralClosureIntermediateField s) := by
  have h := derivationAux_56 scaleAux_6 hX (mvPolyAux_284 (σ := Fin s) (X := X) (a := a) (c := 0) (by simp))
  rwa [map_zero, map_zero] at h
/-- 证明各复数值环同态下的模长界。 -/ theorem numberFieldEqOne_2 : DerivationMvPolyCond X 0 (1 : integralClosureIntermediateField s) := by
  have h := derivationAux_56 scaleAux_6 hX (mvPolyAux_284 (σ := Fin s) (X := X) (a := 0) (c := 1) (by simp))
  rwa [map_one, map_one] at h
/-- 证明各复数值环同态下的模长界。 -/ theorem powSuccSuccMul {a : ℕ} {y : integralClosureIntermediateField s} (hy : DerivationMvPolyCond X a y) : ∀ n : ℕ, DerivationMvPolyCond X (n * a) (y ^ n)
  | 0 => by simpa using numberFieldEqOne_2 scaleAux_6 hX
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact lmulAux_2 scaleAux_6 hX (powSuccSuccMul hy n) hy
/-- 证明各复数值环同态下的模长界。 -/ theorem sumMemRange_5 {a : ℕ} (f : ℕ → integralClosureIntermediateField s) :
    ∀ n : ℕ, (∀ k < n, DerivationMvPolyCond X a (f k)) → DerivationMvPolyCond X (a + n) (∑ k ∈ Finset.range n, f k)
  | 0, _ => by simpa using numberFieldEqZero_2 scaleAux_6 hX a
  | n + 1, h => by
    rw [Finset.sum_range_succ, ← add_assoc]
    have h1 := sumMemRange_5 f n fun k hk => h k (Nat.lt_succ_of_lt hk)
    have := maxAux_41 scaleAux_6 hX h1 (h n (Nat.lt_succ_self n))
    rwa [max_eq_left (Nat.le_add_right a n)] at this
end integersAux
/-- 证明含导子的等式。 -/ theorem derivationEqAlgebraMap_3 {s : ℕ} (P : mvPolyFractionRing_2 s) :
    ((derivationAux_4 P : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) = algebraMap (fractionRingAlgClosure s) (algebraicClosureIntegralClosure s) (algebraMap (mvPolyFractionRing_2 s) (fractionRingAlgClosure s) P) := by
  rw [← IsScalarTower.algebraMap_apply]; rfl
set_option synthInstance.maxHeartbeats 200000 in
/-- 选取满足所列约束的 z。 -/ theorem evalEq_105 (scaleAux_6 : MaxDerivationCond) {X β n s : ℕ} (hX : 2 ≤ X) (q : Polynomial (mvPolyFractionRing_2 s))
    (hq : NatDegreeCoeffCond X β q) (hn : q.natDegree ≤ n) (h₀ : ℤ) (hh : h₀.natAbs ≤ X ^ β) (τ : integralClosureIntermediateField s)
    (hτ : DerivationMvPolyCond X β τ) :
    ∃ z : integralClosureIntermediateField s, DerivationMvPolyCond X ((n + 1) * β + (n + 1)) z ∧ (z : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgClosure s)⟮(τ : algebraicClosureIntegralClosure s)⟯ ∧
      ∀ (χ : integralClosureIntermediateField s →+* ℂ) (c : ℂ), χ τ = h₀ * c → χ z = h₀ ^ n * q.eval₂ (χ.comp derivationAux_4) c := by
  refine ⟨∑ k ∈ Finset.range (n + 1), derivationAux_4 (q.coeff k) * derivationAux_4 (C h₀) ^ (n - k) * τ ^ k, ?_, ?_, ?_⟩
  · refine sumMemRange_5 scaleAux_6 hX _ (n + 1) fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
    have h1 := derivationAux_56 scaleAux_6 hX (hq.2 k)
    have h2 := powSuccSuccMul scaleAux_6 hX (derivationAux_56 scaleAux_6 hX (mvPolyAux_284 (σ := Fin s) hh)) (n - k)
    have h3 := powSuccSuccMul scaleAux_6 hX hτ k
    refine lmulAux scaleAux_6 hX (lmulAux_2 scaleAux_6 hX (lmulAux_2 scaleAux_6 hX h1 h2) h3) (le_of_eq ?_)
    rw [add_assoc, ← add_mul, Nat.sub_add_cancel hk']; ring
  · have hFixingSubgroupMembership : (τ : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgClosure s)⟮(τ : algebraicClosureIntegralClosure s)⟯ := mem_adjoin_simple_self _ _
    have hP : ∀ P : mvPolyFractionRing_2 s, ((derivationAux_4 P : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgClosure s)⟮(τ : algebraicClosureIntegralClosure s)⟯ := fun P => by
      rw [derivationEqAlgebraMap_3]; exact IntermediateField.algebraMap_mem _ _
    push_cast
    exact sum_mem fun k _ => mul_mem (mul_mem (hP _) (pow_mem (hP _) _)) (pow_mem hFixingSubgroupMembership _)
  · intro χ c hc
    have hC : χ (derivationAux_4 (C h₀)) = h₀ := by simp
    rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hn), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_mul, map_mul, map_pow, map_pow, hC, hc, RingHom.comp_apply, mul_pow, ← pow_sub_mul_pow (h₀ : ℂ) hk']
    ring
/-- 选取 E 使 K ≤ E。 -/ theorem kLeFiniteDimensional {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (K : IntermediateField F Ω)
    [FiniteDimensional F K] (n : ℕ) (y : Ω) (q : Polynomial Ω) (hq : q.Monic) (hn : q.natDegree ≤ n)
    (hK : ∀ j, q.coeff j ∈ K) (hy : q.IsRoot y) :
    ∃ E : IntermediateField F Ω, K ≤ E ∧ y ∈ E ∧ FiniteDimensional F E ∧
      Module.finrank F E ≤ Module.finrank F K * n := by
  have hl : q ∈ Polynomial.lifts (algebraMap K Ω) :=
    (Polynomial.lifts_iff_coeff_lifts q).mpr fun j => ⟨⟨q.coeff j, hK j⟩, rfl⟩
  obtain ⟨p, hpq, hpdeg, hpmAux⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have hp0 : Polynomial.aeval y p = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpq]; exact hy
  have hint : IsIntegral K y := ⟨p, hpmAux, by rw [← Polynomial.aeval_def]; exact hp0⟩
  have hdegAux : (minpoly K y).natDegree ≤ n := by
    have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K y hpmAux.ne_zero hp0)
    omega
  have : FiniteDimensional K (adjoin K {y}) := adjoin.finiteDimensional hint
  have : Module.Free K (adjoin K {y}) := Module.Free.of_divisionRing _ _
  have : Module.Free F K := Module.Free.of_divisionRing _ _
  have : FiniteDimensional F (adjoin K {y}) := Module.Finite.trans K _
  refine ⟨(adjoin K {y}).restrictScalars F, fun x hx => ?_, mem_adjoin_simple_self K y,
    (inferInstance : FiniteDimensional F (adjoin K {y})), ?_⟩
  · exact (adjoin K {y}).algebraMap_mem ⟨x, hx⟩
  · have h1 : Module.finrank F ((adjoin K {y}).restrictScalars F) =
        Module.finrank F K * Module.finrank K (adjoin K {y}) := by
      rw [Module.finrank_mul_finrank F K (adjoin K {y})]; rfl
    rw [h1, adjoin.finrank hint]
    exact Nat.mul_le_mul_left _ hdegAux
section ValFilter
variable {s r : ℕ} (e : Fin s → ℕ)
/-- 用矩阵定义 matrixAux_83。 -/ def matrixAux_83 : Matrix (Fin s ⊕ Fin (r + 1)) (Fin (s + 1) ⊕ Fin r) ℤ :=
  Matrix.of <| Sum.elim (fun i => Pi.single (Sum.inl i.succ) 1 - (e i : ℤ) • Pi.single (Sum.inl 0) 1)
    (fun j => Pi.single ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) 1)
/-- 用矩阵定义 matrixAux_414。 -/ def matrixAux_414 : Matrix (Fin (s + 1) ⊕ Fin r) (Fin s ⊕ Fin (r + 1)) ℤ :=
  Matrix.of <| Sum.elim
    (Fin.cons (Pi.single (Sum.inr 0) 1) fun i => Pi.single (Sum.inl i) 1 + (e i : ℤ) • Pi.single (Sum.inr 0) 1)
    (fun j => Pi.single (Sum.inr j.succ) 1)
/-- 证明含矩阵的等式。 -/ theorem matrixAux_373 {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ) (i : Fin s) (l : n) :
    (matrixAux_83 (r := r) e * M) (Sum.inl i) l = M (Sum.inl i.succ) l - e i * M (Sum.inl 0) l := by
  simp [matrixAux_83, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
/-- 证明含矩阵的等式。 -/ theorem matrixAux_364 {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ) (j : Fin (r + 1))
    (l : n) : (matrixAux_83 (r := r) e * M) (Sum.inr j) l =
      M ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) l := by
  simp [matrixAux_83, Matrix.mul_apply, Pi.single_apply]
/-- 化简左端为 1。 -/ theorem matrixAux_356 : matrixAux_83 (r := r) e * matrixAux_414 (r := r) e = 1 := by
  ext x y
  rcases x with i | j
  · rw [matrixAux_373]
    simp [matrixAux_414, Matrix.one_apply, Pi.single_apply, eq_comm]
  · rw [matrixAux_364]
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [matrixAux_414, Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp [matrixAux_414, Matrix.one_apply, Pi.single_apply, eq_comm]
/-- 用和定义 finSumFinEquivFinCongr。 -/ def finSumFinEquivFinCongr (s r : ℕ) : Fin (s + 1) ⊕ Fin r ≃ Fin s ⊕ Fin (r + 1) :=
  (finSumFinEquiv.trans (finCongr (by omega))).trans finSumFinEquiv.symm
/-- 化简左端为 1。 -/ theorem matrixAux_357 : matrixAux_414 (r := r) e * matrixAux_83 (r := r) e = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (finSumFinEquivFinCongr s r).symm).mp (matrixAux_356 e)
/-- 化简左端为 M l (Sum.inl i.succ)。 -/ theorem matrixAux_365 {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n) (i : Fin s) :
    (M * matrixAux_414 (r := r) e) l (Sum.inl i) = M l (Sum.inl i.succ) := by
  simp [matrixAux_414, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]
/-- 证明含矩阵的等式。 -/ theorem matrixAux_366 {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n) :
    (M * matrixAux_414 (r := r) e) l (Sum.inr 0) = M l (Sum.inl 0) + ∑ i, (e i : ℤ) * M l (Sum.inl i.succ) := by
  simp [matrixAux_414, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, mul_comm]
/-- 化简左端为 M l (Sum.inr j)。 -/ theorem matrixAux_378 {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n)
    (j : Fin r) : (M * matrixAux_414 (r := r) e) l (Sum.inr j.succ) = M l (Sum.inr j) := by
  simp [matrixAux_414, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]
end ValFilter
end Arithmetic.submoduleMatrix.NumberFieldSide.PrimeCharPCond
end

/- P.M28887 -/
section
namespace Arithmetic.submoduleMatrix.ExplicitInequalities
/-- 用幂定义 arithmeticSubmodMatrix_54。 -/ def arithmeticSubmodMatrix_54 (k b : ℕ) : ℕ := (fun x => 2 ^ x)^[k] (b + 1)
/-- 取值为 arithmeticSubmodMatrix_54 3 b。 -/ def framesAux_6 (b : ℕ) : ℕ := arithmeticSubmodMatrix_54 3 b
/-- 取值为 arithmeticSubmodMatrix_54 8 b。 -/ def framesAux_2 (b : ℕ) : ℕ := arithmeticSubmodMatrix_54 8 b
/-- 取值为 arithmeticSubmodMatrix_54 60 b。 -/ def arithmeticSubmodMatrix_27 (b : ℕ) : ℕ := arithmeticSubmodMatrix_54 60 b
/-- 取值为 arithmeticSubmodMatrix_54 4 b。 -/ def arithmeticSubmodMatrix_49 (b : ℕ) : ℕ := arithmeticSubmodMatrix_54 4 b
/-- 用有限和定义 rangeInfinitePlace。 -/ def rangeInfinitePlace (zilberHeights : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (zilberHeights (infinitePlaceAux_3 i) + arithmeticSubmodMatrix_27 i + arithmeticSubmodMatrix_49 i + towerAux_5 i + 100 * (i + 1) ^ 5)
/-- 用高度定义 arithmeticSubmodMatrix_71。 -/ def arithmeticSubmodMatrix_71 (zilberHeights : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  finrankBound_49 (rangeInfinitePlace zilberHeights) (fun b m => 2 * Arithmetic.submoduleMatrix.ArithCond_3.finrankBoundSize infinitePlaceAux_3 rkBd3 b m) d n
end Arithmetic.submoduleMatrix.ExplicitInequalities
end

/- P.M43270 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.ExplicitInequalities
open Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.NumberFieldSide
/-- 规定条件 HermiteH framesAux_6 FinrankAdjoinCond。 -/ def HermiteCondFramesCond_6 : Prop := HermiteH framesAux_6 FinrankAdjoinCond
/-- 规定 HermiteH 的适用条件。 -/ def HermiteCondFramesCond : Prop :=
  DerivationMvPolyCond_3 → MaxDerivationCond → PolyMonicCond_3 → PolyMonicCond_4 → HermiteCondFramesCond_6 → HermiteH framesAux_2 NumFieldLmulCharpolyCond
/-- 规定 HermiteH 的适用条件。 -/ def HermiteCondFramesCond_9 : Prop :=
  MaxDerivationCond → DerivationMvPolyCond_3 → DerivationTotalDegreeCond → IntermediateFieldFiniteDimensional_5 → HermiteH framesAux_6 MinpolyNatDegreeCond_3
/-- 规定 HermiteH 的适用条件。 -/ def HermiteCondFramesCond_8 : Prop :=
  MvPolyMaxCond → MaxDerivationCond → IntermediateFieldFiniteDimensional_5 → DerivationMvPolyCond_2 → HermiteH framesAux_6 IntermediateFieldFiniteDimensional_6
/-- 规定 HermiteH 的适用条件。 -/ def HermiteCondFramesCond_2 : Prop :=
  MaxDerivationCond → DerivationMvPolyCond_3 → DerivationTotalDegreeCond → IntermediateFieldFiniteDimensional_5 → DerivationMvPolyCond_2 → HermiteH framesAux_6 MinpolyNatDegreeCond_2
/-- 规定 HermiteH 的适用条件。 -/ def HermiteCondFramesCond_4 : Prop := DerivationMvPolyCond_2 → HermiteH framesAux_6 MinpolyNatDegreeCond_2 → HermiteH framesAux_2 MinpolyNatDegreeCond
/-- 规定条件 HermiteH framesAux_2 CardMinpolyCond。 -/ def HermiteCondFramesCond_5 : Prop :=
  MvPolyMaxCond → MaxDerivationCond → DerivationMvPolyCond_3 → PolyMonicCond_3 → PolyMonicCond_4 → PolyMonicCond_2 → DerivationTotalDegreeCond → IntermediateFieldFiniteDimensional_5 →
    HermiteH framesAux_6 MinpolyNatDegreeCond_3 → HermiteH framesAux_2 CardMinpolyCond
/-- 规定 HermiteH 的适用条件。 -/ def HermiteCondFramesCond_3 : Prop :=
  MvPolyMaxCond → MaxDerivationCond → DerivationMvPolyCond_3 → PolyMonicCond_3 → PolyMonicCond_4 → PolyMonicCond_2 → DerivationTotalDegreeCond → IntermediateFieldFiniteDimensional_5 →
    HermiteH arithmeticSubmodMatrix_49 ArithSubmodMatrixCond_2
/-- 规定 HermiteH 的适用条件。 -/ def HermiteCondFramesCond_7 : Prop :=
  HermiteH framesAux_2 NumFieldLmulCharpolyCond → IntermediateFieldFiniteDimensional_7 → HermiteH framesAux_6 IntermediateFieldFiniteDimensional_6 → DerivationMvPolyCond_2 → HermiteH framesAux_2 CardMinpolyCond →
    HermiteH framesAux_2 MinpolyNatDegreeCond → HermiteH arithmeticSubmodMatrix_27 NumFieldLmulCharpolyCond_3
end Arithmetic.submoduleMatrix.ExplicitInequalities
end
end

/- P.M18106 -/
section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open Polynomial
/-- 给出 (Matrix.diagonal v).charpoly 的等价表达式。 -/ theorem matrixEqProd_6 {R : Type} [CommRing R] {n : ℕ} (v : Fin n → R) :
    (Matrix.diagonal v).charpoly = ∏ i, (X - C (v i)) := by
  rw [Matrix.charpoly_of_upperTriangular _ (Matrix.blockTriangular_diagonal v)]
  simp
/-- 由外延性得含结构映射的等式。 -/ theorem matrixEq_170 {F : Type} [Field F] [NumberField F] {d : ℕ} (σ : Fin d → (F →ₐ[ℚ] ℂ))
    (e : Module.Basis (Fin d) ℚ F) (x : F) :
    (Matrix.of fun i j => σ i (e j)) * (Algebra.leftMulMatrix e x).map (algebraMap ℚ ℂ) =
      Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j) := by
  ext i j
  have h : σ i (x * e j) = ∑ k, σ i (e k) * algebraMap ℚ ℂ (e.repr (x * e j) k) := by
    conv_lhs => rw [← e.sum_repr (x * e j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.of_apply, ← map_mul, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply] <;> rfl
/-- 证明左端非零。 -/ theorem matrixNeZero_9 {F : Type} [Field F] [NumberField F] {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ))
    (e : Module.Basis (Fin d) ℚ F) : (Matrix.of fun i j => σ i (e j)).det ≠ 0 := by
  have hT : (Matrix.of fun i j => σ i (e j)) = (Algebra.embeddingsMatrixReindex ℚ ℂ e σ).transpose := by
    ext i j
    rfl
  rw [hT, Matrix.det_transpose]
  intro h0
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ e σ
  rw [h0, zero_pow two_ne_zero, ← map_zero (algebraMap ℚ ℂ)] at h
  exact Algebra.discr_not_zero_of_basis ℚ e ((algebraMap ℚ ℂ).injective h)
/-- 证明条件 NumFieldFinrankCond_61。 -/ theorem basisFinBasisOfFinrankEq : NumFieldFinrankCond_61 := by
  intro F _ _ d σ x hd
  let e : Module.Basis (Fin d) ℚ F := Module.finBasisOfFinrankEq ℚ F hd
  have hQ : IsUnit (Matrix.of fun i j => σ i (e j)).det := (matrixNeZero_9 σ e).isUnit
  have hM : (Algebra.leftMulMatrix e x).map (algebraMap ℚ ℂ) =
      (Matrix.of fun i j => σ i (e j))⁻¹ *
        (Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j)) := by
    rw [← matrixEq_170 (fun i => σ i) e x, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul ℚ F x) e, ← Algebra.leftMulMatrix_apply,
    ← Matrix.charpoly_map, hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ,
    Matrix.mul_one, matrixEqProd_6]
end Arithmetic.submoduleMatrix.NumberFieldSide
end

/- P.M86174 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open Polynomial
/-- 证明条件 PolyMonicCond_3。 -/ theorem hcoefOneLePow : PolyMonicCond_3 := by
  intro X b s q y hX hq hcoefA hy χ r hr hT
  have hAlgebraMapEq_10 : (2 : ℝ) ≤ (X : ℝ) * r := by
    have h2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  have hM : (1 : ℝ) ≤ ((X : ℝ) * r) ^ b := one_le_pow₀ (by linarith)
  have hq' : (q.map χ).Monic := hq.map χ
  have hlt := Polynomial.IsRoot.norm_lt_cauchyBound hq'.ne_zero (hy.map (f := χ))
  have hcb : Polynomial.cauchyBound (q.map χ) ≤ ⟨((X : ℝ) * r) ^ b, by positivity⟩ + 1 := by
    rw [Polynomial.cauchyBound, hq'.leadingCoeff, nnnorm_one, div_one]
    refine add_le_add (Finset.sup_le fun k _ => ?_) le_rfl
    simp only [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_mk, Polynomial.coeff_map]
    exact hcoefA k χ r hr hT
  have h1 : ‖χ y‖ < ((X : ℝ) * r) ^ b + 1 := by
    have h := NNReal.coe_lt_coe.2 (hlt.trans_le hcb)
    simp only [NNReal.coe_add, NNReal.coe_mk, NNReal.coe_one, coe_nnnorm] at h
    exact h
  calc ‖χ y‖ ≤ ((X : ℝ) * r) ^ b + 1 := h1.le
    _ ≤ ((X : ℝ) * r) ^ b * ((X : ℝ) * r) := by
      nlinarith [mul_le_mul_of_nonneg_left hAlgebraMapEq_10 (by linarith : (0 : ℝ) ≤ ((X : ℝ) * r) ^ b)]
    _ = ((X : ℝ) * r) ^ (b + 1) := (pow_succ _ _).symm
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

end

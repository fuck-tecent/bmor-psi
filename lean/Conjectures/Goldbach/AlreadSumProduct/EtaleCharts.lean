import Conjectures.Goldbach.AlreadSumProduct.JacobianHeightDescent
import Conjectures.Goldbach.AlreadSumProduct.MinimalPolynomialModels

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

/-! 通过雅可比矩阵构造平展坐标。 -/

/- P.M68735 -/
section
open scoped BigOperators
noncomputable section
/-- 规定 SharpInequalityAt 的适用条件。 -/ def AbcStatement.SharpInequalityAtTowerCond : Prop := ∀ d n : ℕ,
  SharpInequalityAt d (1 / (n + 1)) (tower 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)
namespace Arithmetic.One
open MvPolynomial NumberField Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.NumberFieldSide
/-- 用有限和定义 mvPolyIteratedPreimage。 -/ def mvPolyIteratedPreimage {X b s r d : ℕ} {a : Fin d → ℚ} (S : MvPIsLeft X b s r a) (i : Fin r) : ℚ :=
  S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l
/-- 要求存在 S' 使 S'.imEqLm = S.imEqLm。 -/ def EqnDerivativeCond : Prop := ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : MvPIsLeft X b s r a), 2 ≤ X → r ≤ b →
  ∃ S' : MvPIsLeft X ((b + 2) ^ 3) s r a, S'.imEqLm = S.imEqLm ∧
    ∀ i, (S'.eqn i).derivative.eval₂ (aeval S'.imEqLm).toRingHom (mvPolyIteratedPreimage S' i) ≠ 0
/-- 要求存在 η 使 G.eval η = 0。 -/ def PolyPowerSeriesCond : Prop := ∀ (L : Type) [Field L] (G : Polynomial (PowerSeries L)) (y : L),
  (G.map PowerSeries.constantCoeff).eval y = 0 → (G.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 →
    ∃ η : PowerSeries L, G.eval η = 0 ∧ PowerSeries.constantCoeff η = y
/-- 要求存在 R 使 R.Monic。 -/ def PolyMvPolyCond_13 : Prop := ∀ (X b s r : ℕ) (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
  (P : MvPolynomial (Fin s ⊕ Fin r) ℤ), 2 ≤ X → (∀ i, (G i).Monic ∧ NatDegreeCoeffCond X b (G i)) → MatDer X b P →
    ∃ R : Polynomial (MvPolynomial (Fin s) ℤ), R.Monic ∧ NatDegreeCoeffCond X ((b + 2) ^ 16 ^ (r + 1)) R ∧
      ∀ (A : Type) [CommRing A] (t : Fin s → A) (y : Fin r → A), (∀ i, (G i).eval₂ (aeval t).toRingHom (y i) = 0) →
        R.eval₂ (aeval t).toRingHom (aeval (Sum.elim t y) P) = 0
/-- 估计对数高度的上界。 -/ def NumFieldMvPolyCond_43 : Prop := ∀ (X b e d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (P : MvPolynomial (Fin d) ℤ),
  Module.finrank ℚ F = d → 2 ≤ X → P.totalDegree ≤ e → supportCoeff P ≤ X ^ b →
    Height.logHeight₁ (aeval (lmulCharpoly d x₀) P) ≤ e * d ^ 2 * (AbcStatement.ht x₀ + 1) + b * Real.log X
/-- 规定条件 FinitePlaceInfinitePlaceCond x V G'。 -/ def NumFieldMatrixCond_3 : Prop := ∀ (σ ι ι' : Type) [Fintype σ] [DecidableEq σ] (f : ι → ι') (x : ι' → ℚ) (V : Matrix σ ι' ℚ) (G G' : ℝ),
  G' ≤ G → FinitePlaceInfinitePlaceCond (x ∘ f) (V.submatrix id f) G → FinitePlaceInfinitePlaceCond x V G'
/-- 用有限和定义 inlInr_33。 -/ def inlInr_33 {X b s r d : ℕ} {a : Fin d → ℚ} (S : MvPIsLeft X b s r a) (w : Fin s → Fin r → ℚ) (c : Fin s) (l : Fin d) : ℚ :=
  S.right l (.inl c) + ∑ i, S.right l (.inr i) * (w c i / S.scale)
/-- 规定所列各项多项式取值条件。 -/ def LocLocalTensorTensorData {X b s r d : ℕ} {a : Fin d → ℚ} (S : MvPIsLeft X b s r a) (w : Fin s → Fin r → ℚ) : Prop :=
  ∀ i, (S.eqn i).derivative.eval₂ (aeval S.imEqLm).toRingHom (mvPolyIteratedPreimage S i) ≠ 0 ∧ ∀ c,
    (S.eqn i).derivative.eval₂ (aeval S.imEqLm).toRingHom (mvPolyIteratedPreimage S i) * w c i +
      (S.eqn i).sum (fun k P => aeval S.imEqLm (pderiv c P) * mvPolyIteratedPreimage S i ^ k) = 0
/-- 规定 MvPolyAevalCond_2 的适用条件。 -/ def NumFieldMatrixCond_15 : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : MvPIsLeft X b s r a) (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → LocLocalTensorTensorData S w → (∀ i, MatDer 2 c (ξ i)) →
    MvPolyAevalCond_2 X ((4 * (c + 1) * (b + 1)) ^ 16 ^ (d + 1)) S.imEqLm ∨ PowerSeriesCoeffCond_3 ξ a (Matrix.of (inlInr_33 S w))
/-- 要求存在 r' 等，使所列约束同时成立。 -/ def NumFieldMatrixCond_6 : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : MvPIsLeft X b s r a) (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → LocLocalTensorTensorData S w → (∀ i, MatDer 2 c (ξ i)) →
  (∀ i, S.imEqLm i ≠ 0) → ∃ (r' : ℕ) (ρ : Fin r' → MvPolynomial (Fin s ⊕ Fin r') ℤ) (x : Fin s ⊕ Fin r' → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r') ℚ) (f : {i // aeval a (ξ i) ≠ 0} → Fin s ⊕ Fin r'), 0 < r' ∧ s + r' ≤ d + N + 1 ∧
    (∀ i, MatDer X (4 * (c + 1) * (b + 1)) (ρ i) ∧ aeval x (ρ i) = 0) ∧ aeval x (Arithmetic.V.SubIffFam.matrixDependent ρ) ≠ 0 ∧ (∀ l, x l ≠ 0) ∧
    EqnH ρ x V ∧ (∀ i, x (.inl i) = S.imEqLm i) ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * inlInr_33 S w j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ supportCoeff P ≤ X ^ (c + 3 * b + 1) ∧ x l = aeval a P
/-- 用阶乘定义 factorialAux_18。 -/ def factorialAux_18 (d n L : ℕ) : ℕ := arithmeticOne_2 (factorialAux_3 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3))
/-- 规定给定约束下非零消失多项式的存在性。 -/ def MatIsSymmCases : Prop := ∀ (d n L m X s r : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (S : MvPIsLeft X (2 ^ 2 ^ L) s r (lmulCharpoly d x₀)), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → s + r = d → 0 < s → 2 ≤ X →
  d + n + 2 ≤ L → AbcStatement.ht x₀ / (n + 2) ≤ AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d →
  ((m + 2) ^ 2 ^ 2 ^ factorialAux_18 d n L : ℕ) * Real.log X ≤ AbcStatement.ht x₀ →
  ValSMon (2 ^ 2 ^ factorialAux_18 d n L) m (AbcStatement.ht x₀) S.imEqLm
/-- 规定条件 NumFieldMatrixCond_15。 -/ def ArithRelativeFormCond_6 : Prop := PolyPowerSeriesCond → PolyMvPolyCond_13 → NumFieldMatrixCond_15
/-- 规定条件 MatIsSymmCases。 -/ def LiftCond : Prop := EqnDerivativeCond → NumFieldMatrixCond_15 → NumFieldMatrixCond_6 → NumFieldMvPolyCond_43 → NumFieldMatrixCond_3 → SymbolBound → NumFieldRelativeInequalityAt → MatIsSymmCases
/-- 按构造子分别给出 sizeMvPoly 的值。 -/ def sizeMvPoly (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => arithmeticSubmodMatrix_4 (2 ^ 2 ^ L)
  | s + 1, L => (4 * sizeMvPoly d n s (factorialAux_18 d n L + 6) + 2) ^ 2 ^ 2 ^ factorialAux_18 d n L
/-- 取值为 sizeMvPoly d n d (d + n + 2)。 -/ def abcStatementSharpInequalityAll (d n : ℕ) : ℕ := sizeMvPoly d n d (d + n + 2)
/-- 规定 SharpInequalityAt 的适用条件。 -/ def AbcRelativeFixedDegreeCond : Prop := ArithSubmodMatrixCond_2 PrimeCharPCond.arithmeticSubmodMatrix_3 → NumFieldFinrankCond_28 arithmeticSubmodMatrix_4 → ArithSubmodMatrixCond_4 → MatIsSymmCases →
  ∀ d n : ℕ, AbcStatement.SharpInequalityAt d (1 / (n + 1)) (abcStatementSharpInequalityAll d n)
/-- 限制 abcStatementSharpInequalityAll d n 的上界。 -/ def AbcStatementTowerCond_4 : Prop := ∀ d n : ℕ,
  abcStatementSharpInequalityAll d n ≤ AbcStatement.tower 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))
end Arithmetic.One
end
end

/- P.M62511 -/
section
noncomputable section
namespace Arithmetic.One
open Polynomial Arithmetic.submoduleMatrix.NumberFieldSide
section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]
/-- 用系数定义 matrixNatDegree。 -/ def matrixNatDegree (n : ℕ) (g : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j.1 + 1 = n then -g.coeff i else if i.1 = j.1 + 1 then 1 else 0
/-- 取值为 ((n + 1 : ℚ)⁻¹) • derivative g。 -/ def derivativeAux (n : ℕ) (g : R[X]) : R[X] := ((n + 1 : ℚ)⁻¹) • derivative g
/-- 用特征多项式定义 aevalDerivative。 -/ def aevalDerivative (n k : ℕ) (g : R[X]) : R[X] :=
  (aeval (matrixNatDegree n (derivativeAux n g)) (hasseDeriv k g)).charpoly
/-- 按构造子分别给出 rangeCoeff_2 的值。 -/ def rangeCoeff_2 : ℕ → R[X] → List R
  | 0, _ => []
  | n + 1, g => (List.range (n + 1)).map g.coeff ++ rangeCoeff_2 n (derivativeAux n g) ++
      (List.range (n + 1)).flatMap fun k => rangeCoeff_2 n (aevalDerivative n k g)
/-- 取值为 X ^ d + ∑ i, C (t i) * X ^ (i : ℕ)。 -/ def arithmeticOne_3 {d : ℕ} (t : Fin d → R) : R[X] := X ^ d + ∑ i, C (t i) * X ^ (i : ℕ)
/-- 用系数定义 rangeCoeffSymbols。 -/ def rangeCoeffSymbols {d : ℕ} (t : Fin d → R) : List R :=
  rangeCoeff_2 d (arithmeticOne_3 t) ++ rangeCoeff_2 d ((-1) ^ d * (arithmeticOne_3 t).comp (1 - X))
end Symbols
/-- 规定所列各项总次数条件。 -/ def MvPolyFactorialCond : Prop := (∀ (R S : Type) [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) (d : ℕ)
    (t : Fin d → R), rangeCoeffSymbols (φ ∘ t) = (rangeCoeffSymbols t).map φ) ∧
  ∀ d : ℕ, let 𝒮 := rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
    𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, MatDer 2 (factorialAux_3 d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f
/-- 规定所列各项系数条件。 -/ def CharZeroIsAlgClosedCond_12 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (G : L[X]) (n k : ℕ),
  G.natDegree ≤ n → G.eval 1 = 0 → (∀ b, (derivative G).eval b = 0 → 1 ≤ w (b - 1)) →
    w (G.coeff k) ≤ 4 ^ n * max 1 (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1) ∧
      (IsNonarchimedean w → w (G.coeff k) ≤ (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1))
/-- 用系数定义 powerSeriesCoeff。 -/ def powerSeriesCoeff {L : Type} [Field L] (y : PowerSeries L) : L := PowerSeries.coeff 1 y / PowerSeries.coeff 0 y
/-- 规定左端为 ∏ i, (X - C (h.eval (a i)))。 -/ def IsDomainAevalCond : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] (n : ℕ) (a : Fin n → R) (h : R[X]),
  (aeval (matrixNatDegree n (∏ i, (X - C (a i)))) h).charpoly = ∏ i, (X - C (h.eval (a i)))
/-- 要求存在 a 使 g = ∏ i, (X - C (a i))。 -/ def CharZeroIsAlgClosedCond_24 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ) (g : (PowerSeries L)[X]),
  g.Monic → g.natDegree = n → (∀ s ∈ rangeCoeff_2 n g, PowerSeries.coeff 0 s = 0 → s = 0) →
    ∃ a : Fin n → PowerSeries L, g = ∏ i, (X - C (a i)) ∧ (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧
      ∀ i j, PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j
/-- 规定所列各项系数条件。 -/ def CharZeroIsAlgClosedCond_19 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 → x ≠ 0 →
  (∀ s ∈ rangeCoeff_2 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (powerSeriesCoeff s) ≤ 1) →
    w (powerSeriesCoeff x) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n ∧
    ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w q = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      (∀ s ∈ rangeCoeff_2 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧ w (powerSeriesCoeff s - ρ * e) < 1) →
      ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧ w (powerSeriesCoeff x - ρ * e) < 1
/-- 规定 w (powerSeriesCoeff x) ≤ 1。 -/ def CharZeroIsAlgClosedCond_18 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 →
  IsNonarchimedean w → w (d.factorial : L) = 1 →
  (∀ s ∈ rangeCoeff_2 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (powerSeriesCoeff s) ≤ 1) → w (powerSeriesCoeff x) ≤ 1
/-- 规定条件 CharZeroIsAlgClosedCond_24。 -/ def ArithOneCond : Prop := PolyPowerSeriesCond → IsDomainAevalCond → CharZeroIsAlgClosedCond_24
/-- 规定 CharZeroIsAlgClosedCond_19 的适用条件。 -/ def ArithOneCond_2 : Prop := IsDomainAevalCond → CharZeroIsAlgClosedCond_24 → CharZeroIsAlgClosedCond_12 → CharZeroIsAlgClosedCond_19 ∧ CharZeroIsAlgClosedCond_18
end Arithmetic.One
end
end

/- P.M28893 -/
section
noncomputable section
namespace Arithmetic.One
open Polynomial
namespace XPowCompNatDegreeHasseDerivLeTheory
variable {σ : Type}
/-- 规定 (p.coeff i).totalDegree ≤ e。 -/ def CoeffTotalDegreeCond (e : ℕ) (p : (MvPolynomial σ ℚ)[X]) : Prop := ∀ i, (p.coeff i).totalDegree ≤ e
/-- 证明各系数总次数的共同上界。 -/ theorem CoeffTotalDegreeCond.mono {e e' : ℕ} {p : (MvPolynomial σ ℚ)[X]} (h : CoeffTotalDegreeCond e p) (he : e ≤ e') :
    CoeffTotalDegreeCond e' p := fun i => (h i).trans he
/-- 证明各系数总次数的共同上界。 -/ theorem coeffC {e : ℕ} {a : MvPolynomial σ ℚ} (ha : a.totalDegree ≤ e) : CoeffTotalDegreeCond e (C a) := by
  intro i
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp
/-- 证明各系数总次数的共同上界。 -/ theorem mvPolyAux_427 (k : ℕ) : CoeffTotalDegreeCond 0 ((X : (MvPolynomial σ ℚ)[X]) ^ k) := by
  intro i
  rw [coeff_X_pow]
  split_ifs <;> simp
/-- 证明各系数总次数的共同上界。 -/ theorem CoeffTotalDegreeCond.add {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeCond e p) (hq : CoeffTotalDegreeCond e q) :
    CoeffTotalDegreeCond e (p + q) := fun i => by
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp i) (hq i))
/-- 证明各系数总次数的共同上界。 -/ theorem CoeffTotalDegreeCond.exAlgClos {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeCond e p) : CoeffTotalDegreeCond e (-p) :=
  fun i => by rw [coeff_neg, MvPolynomial.totalDegree_neg]; exact hp i
/-- 证明各系数总次数的共同上界。 -/ theorem CoeffTotalDegreeCond.midFldGt {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeCond e p) (hq : CoeffTotalDegreeCond e q) :
    CoeffTotalDegreeCond e (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.exAlgClos
/-- 证明各系数总次数的共同上界。 -/ theorem CoeffTotalDegreeCond.mul {e f : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeCond e p) (hq : CoeffTotalDegreeCond f q) :
    CoeffTotalDegreeCond (e + f) (p * q) := fun i => by
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp _) (hq _))
/-- 证明有限和满足 CoeffTotalDegreeCond 条件。 -/ theorem sumMembership_29 {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, CoeffTotalDegreeCond e (f i)) : CoeffTotalDegreeCond e (∑ i ∈ s, f i) := fun k => by
  rw [finsetSum_coeff]
  exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => h i hi k)
/-- 归纳得有限积满足 CoeffTotalDegreeCond 条件。 -/ theorem cardMembership_12 {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, CoeffTotalDegreeCond e (f i)) : CoeffTotalDegreeCond (s.card * e) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffC (σ := σ) (a := 1) (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 证明各系数总次数的共同上界。 -/ theorem CoeffTotalDegreeCond.pow {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeCond e p) (k : ℕ) :
    CoeffTotalDegreeCond (k * e) (p ^ k) := by
  simpa using cardMembership_12 (Finset.range k) (fun _ => p) (fun _ _ => hp)
/-- 证明 ((A * B) i j).totalDegree ≤ e + f。 -/ theorem totalDegreeLeAdd {n : ℕ} {e f : ℕ} (A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (hB : ∀ i j, (B i j).totalDegree ≤ f) (i j : Fin n) :
    ((A * B) i j).totalDegree ≤ e + f := by
  rw [Matrix.mul_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hA i l) (hB l j))
/-- 归纳得 ((A ^ m) i j).totalDegree ≤ m * e。 -/ theorem totalDegreeLeMul_2 {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (m : ℕ) (i j : Fin n) : ((A ^ m) i j).totalDegree ≤ m * e := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact totalDegreeLeAdd _ _ ih hA i j
/-- 证明各系数总次数的共同上界。 -/ theorem charpolyAux {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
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
/-- 证明 A.charpoly.natDegree ≤ n。 -/ theorem charpolyLeN {n : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ)) :
    A.charpoly.natDegree ≤ n := by
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
/-- 证明所列各项次数条件。 -/ theorem natDegreeBound_10 {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
    (hc : CoeffTotalDegreeCond δ g) : (derivativeAux n g).natDegree ≤ n ∧ CoeffTotalDegreeCond δ (derivativeAux n g) := by
  refine ⟨(natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans (by omega)), fun i => ?_⟩
  rw [derivativeAux, Polynomial.coeff_smul, coeff_derivative]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((↑i + 1 : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [show (↑i + 1 : MvPolynomial σ ℚ) = MvPolynomial.C ((i : ℚ) + 1) by simp]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.add_zero]
  exact hc _
/-- 估计 (matrixNatDegree n g i j).totalDegree 的上界。 -/ theorem totalDegreeBound_11 {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : CoeffTotalDegreeCond δ g) (i j : Fin n) :
    (matrixNatDegree n g i j).totalDegree ≤ δ := by
  simp only [matrixNatDegree, Matrix.of_apply]
  split_ifs
  · rw [MvPolynomial.totalDegree_neg]; exact hc _
  · simp
  · simp
/-- 证明各系数总次数的共同上界。 -/ theorem hasseDerivAux {δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : CoeffTotalDegreeCond δ g) (k : ℕ) :
    CoeffTotalDegreeCond δ (hasseDeriv k g) := fun i => by
  rw [hasseDeriv_coeff]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((((i + k).choose k : ℕ) : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := ℚ))]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.zero_add]
  exact hc _
/-- 证明所列各项多项式取值条件。 -/ theorem natDegreeLeAdd_3 {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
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
/-- 归纳得 s.totalDegree ≤ n.factorial ^ 2 * δ。 -/ theorem totalDegreeLeFactorial (n δ : ℕ) (g : (MvPolynomial σ ℚ)[X]) (hg : g.natDegree ≤ n)
    (hc : ∀ i, (g.coeff i).totalDegree ≤ δ) : ∀ s ∈ rangeCoeff_2 n g, s.totalDegree ≤ n.factorial ^ 2 * δ := by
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
/-- 证明所列各项次数条件。 -/ theorem mvPolyNatDegree (d : ℕ) :
    (arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).natDegree ≤ d ∧
      CoeffTotalDegreeCond 1 (arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)) := by
  refine ⟨natDegree_add_le_of_degree_le (natDegree_X_pow_le d)
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans i.2.le), ?_⟩
  refine ((mvPolyAux_427 d).mono (Nat.zero_le 1)).add (sumMembership_29 _ _ fun i _ => ?_)
  simpa using (coeffC (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul (mvPolyAux_427 (σ := Fin d) i)
/-- 证明所列各项次数条件。 -/ theorem mvPolyNatDegree_2 (d : ℕ) :
    ((-1) ^ d * (arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X)).natDegree ≤ d ∧
      CoeffTotalDegreeCond 1 ((-1) ^ d * (arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X)) := by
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
    rw [arithmeticOne_3, add_comp, sum_comp, X_pow_comp]
    refine ((hX.pow d).mono (Nat.zero_le 1)).add (sumMembership_29 _ _ fun i _ => ?_)
    rw [mul_comp, C_comp, X_pow_comp]
    simpa using (coeffC (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul (hX.pow i)
/-- 证明 f.totalDegree ≤ d.factorial ^ 2。 -/ theorem mvPolyLeFactorial (d : ℕ) :
    ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), f.totalDegree ≤ d.factorial ^ 2 := by
  intro f hf
  rw [rangeCoeffSymbols, List.mem_append] at hf
  rw [← Nat.mul_one (d.factorial ^ 2)]
  rcases hf with hf | hf
  · exact totalDegreeLeFactorial d 1 _ (mvPolyNatDegree d).1 (mvPolyNatDegree d).2 f hf
  · exact totalDegreeLeFactorial d 1 _ (mvPolyNatDegree_2 d).1 (mvPolyNatDegree_2 d).2 f hf
end XPowCompNatDegreeHasseDerivLeTheory
end Arithmetic.One
end
end

/- P.M25070 -/
section
noncomputable section
namespace Arithmetic.One
namespace CoeCompRingHomApplyNatDegreeHasseTheory
open Polynomial hiding smul_pow
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond
variable {σ : Type}
/-- 要求存在满足条件的多元多项式 F。 -/ def MvPolyCastRingHomCond_2 (D x s : ℕ) (q : MvPolynomial σ ℚ) : Prop :=
  ∃ F : MvPolynomial σ ℤ, F.map (Int.castRingHom ℚ) = MvPolynomial.C ((D : ℚ) ^ x) * q ∧ Arithmetic.V.EffectiveForm.BddDegA s F
/-- 证明 D ^ y ≤ 2 ^ (D * y)。 -/ theorem powBoundAux_329 (D y : ℕ) : D ^ y ≤ 2 ^ (D * y) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le y
/-- 证明总次数与系数绝对值之和的界。 -/ theorem arithmeticEffectiveForm_10 {D y g : ℕ} (h : D * y ≤ g) :
    Arithmetic.V.EffectiveForm.BddDegA g (MvPolynomial.C ((D : ℤ) ^ y) : MvPolynomial σ ℤ) :=
  boundedDegreeMvPoly_4 (by
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (powBoundAux_329 D y).trans (Nat.pow_le_pow_right (by norm_num) h))
/-- 证明条件 MvPolyCastRingHomCond_2 D x s' q。 -/ theorem MvPolyCastRingHomCond_2.mono {D x s s' : ℕ} {q : MvPolynomial σ ℚ} (h : MvPolyCastRingHomCond_2 D x s q) (hs : s ≤ s') :
    MvPolyCastRingHomCond_2 D x s' q := by
  obtain ⟨F, hF, hb⟩ := h
  exact ⟨F, hF, boundedDegree hs hb⟩
/-- 证明条件 MvPolyCastRingHomCond_2。 -/ theorem mvPolyAux_415 (D x s : ℕ) : MvPolyCastRingHomCond_2 D x s (0 : MvPolynomial σ ℚ) :=
  ⟨0, by simp, boundedDegreeMvPoly_3 s⟩
/-- 证明条件 MvPolyCastRingHomCond_2。 -/ theorem MvPolyCastRingHomCond_2.totalDeg {D x s : ℕ} {q : MvPolynomial σ ℚ} (h : MvPolyCastRingHomCond_2 D x s q) (y : ℕ) :
    MvPolyCastRingHomCond_2 D (x + y) (D * y + s) q := by
  obtain ⟨F, hF, hb⟩ := h
  refine ⟨MvPolynomial.C ((D : ℤ) ^ y) * F, ?_, boundedDegree_3 (arithmeticEffectiveForm_10 le_rfl) hb⟩
  rw [map_mul, hF, MvPolynomial.map_C, ← mul_assoc, ← map_mul]
  simp [pow_add, mul_comm]
/-- 证明 ((A * B) i j) 满足规模界 (g + h + n)。 -/ theorem boundedDegreeCard_6 {n g h : ℕ} {A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA g (A i j)) (hB : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA h (B i j)) (i j : Fin n) :
    Arithmetic.V.EffectiveForm.BddDegA (g + h + n) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  simpa using boundedDegreeMembership_2 Finset.univ _ fun l _ => boundedDegree_3 (hA i l) (hB l j)
/-- 归纳得总次数与系数绝对值之和的界。 -/ theorem boundedDegreeCard_8 {n g : ℕ} {A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA g (A i j)) (m : ℕ) (i j : Fin n) :
    Arithmetic.V.EffectiveForm.BddDegA (m * (g + n)) ((A ^ m) i j) := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · rw [zero_mul, ← MvPolynomial.C_1]; exact boundedDegreeMvPoly_4 (by simp)
    · exact boundedDegreeMvPoly_3 _
  | succ m ih =>
    rw [pow_succ]
    exact boundedDegree (le_of_eq (by ring)) (boundedDegreeCard_6 (fun i j => ih i j) hA i j)
/-- 化简左端为 Polynomial.C P。 -/ theorem mvPolyEqPoly_2 (P : MvPolynomial σ ℤ) :
    MvPolynomial.optionEquivLeft ℤ σ (MvPolynomial.rename some P) = Polynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.optionEquivLeft_X_some]
/-- 证明总次数与系数绝对值之和的界。 -/ theorem arithmeticEffectiveForm_17 {n s : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (hA : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA s (A i j)) (k : ℕ) :
    Arithmetic.V.EffectiveForm.BddDegA (n * (s + 2 + n)) (A.charpoly.coeff k) := by
  classical
  let B : Matrix (Fin n) (Fin n) (MvPolynomial (Option σ) ℤ) := fun i j =>
    (if i = j then MvPolynomial.X none else 0) - MvPolynomial.rename some (A i j)
  have hB : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA (s + 2) (B i j) := by
    intro i j
    simp only [B, sub_eq_add_neg]
    split_ifs
    · exact boundedDegree_6 (boundedDegree (by omega) (boundedDegreeMvPoly _))
        (boundedDegree (by omega) (boundedDegree_5 (boundedDegreeRename (hA i j) _)))
    · rw [zero_add]; exact boundedDegree (by omega) (boundedDegree_5 (boundedDegreeRename (hA i j) _))
  have hdetAux := boundedDegreeCard B hB
  have hmapAux : MvPolynomial.optionEquivLeft ℤ σ B.det = A.charpoly := by
    rw [AlgEquiv.map_det, Matrix.charpoly]
    congr 1
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      change MvPolynomial.optionEquivLeft ℤ σ (B i i) = _
      simp [B, Matrix.charmatrix_apply, mvPolyEqPoly_2, MvPolynomial.optionEquivLeft_X_none]
    · change MvPolynomial.optionEquivLeft ℤ σ (B i j) = _
      simp [B, Matrix.charmatrix_apply, hij, mvPolyEqPoly_2]
  have h := (optionEquivLeftAux hdetAux).2 k
  rw [hmapAux] at h
  simpa using h
/-- 给出 (p.comp (C c * X)).coeff i 的等价表达式。 -/ theorem coeffEq_29 {R : Type} [CommRing R] (c : R) (p : R[X]) (i : ℕ) :
    (p.comp (C c * X)).coeff i = c ^ i * p.coeff i := by
  rw [comp, eval₂_eq_sum, Polynomial.sum_def, finsetSum_coeff]
  simp_rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · intro hi; simp [notMem_support_iff.mp hi]
/-- 给出 (c • A).charpoly.comp (C c * X) 的等价表达式。 -/ theorem charpolyEqCard {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (c : R) (A : Matrix n n R) :
    (c • A).charpoly.comp (C c * X) = C (c ^ Fintype.card n) * A.charpoly := by
  have h := RingHom.map_det (Polynomial.compRingHom (C c * X)) (c • A).charmatrix
  rw [Matrix.charpoly, ← coe_compRingHom_apply, h, Matrix.charpoly, C_pow, ← Matrix.det_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.smul_apply, mul_sub, C_mul]
  · simp [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, C_mul]
/-- 分类得条件 MvPolyCastRingHomCond_2。 -/ theorem charpolyCoeff {n D y s : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (matrixAux_960 : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (mvPolyCastRingHom_6 : matrixAux_960.map (MvPolynomial.map (Int.castRingHom ℚ)) = (MvPolynomial.C ((D : ℚ) ^ y) : MvPolynomial σ ℚ) • A)
    (hs : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA s (matrixAux_960 i j)) (k : ℕ) :
    MvPolyCastRingHomCond_2 D (n * y) (D * y * n + n * (s + 2 + n)) (A.charpoly.coeff k) := by
  by_cases hk : n < k
  · rw [coeff_eq_zero_of_natDegree_lt ((XPowCompNatDegreeHasseDerivLeTheory.charpolyLeN A).trans_lt hk)]
    exact mvPolyAux_415 _ _ _
  push Not at hk
  refine ⟨MvPolynomial.C ((D : ℤ) ^ (y * k)) * matrixAux_960.charpoly.coeff k, ?_,
    boundedDegree_3 (arithmeticEffectiveForm_10 (by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hk))
      (arithmeticEffectiveForm_17 matrixAux_960 hs k)⟩
  have h1 := congrArg (fun p => p.coeff k) (charpolyEqCard (MvPolynomial.C ((D : ℚ) ^ y) : MvPolynomial σ ℚ) A)
  simp only [coeffEq_29, coeff_C_mul, Fintype.card_fin] at h1
  rw [← mvPolyCastRingHom_6, Matrix.charpoly_map, coeff_map] at h1
  rw [map_mul, MvPolynomial.map_C]
  simp only [← map_pow, ← pow_mul] at h1
  simpa [mul_comm] using h1
/-- 分类得条件 MvPolyCastRingHomCond_2。 -/ theorem coeffAux_22 {n D x s : ℕ} (hD : (n + 1) ∣ D) {g : (MvPolynomial σ ℚ)[X]}
    (hg : g.natDegree ≤ n + 1) (hc : ∀ i, MvPolyCastRingHomCond_2 D x s (g.coeff i)) (i : ℕ) :
    MvPolyCastRingHomCond_2 D (x + 1) (D + s) ((derivativeAux n g).coeff i) := by
  by_cases hi : n + 1 < i + 1
  · rw [derivativeAux, Polynomial.coeff_smul, coeff_derivative, coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi)]
    simpa using mvPolyAux_415 (σ := σ) D (x + 1) (D + s)
  push Not at hi
  obtain ⟨e, rfl⟩ := hD
  obtain ⟨F, hF, hb⟩ := hc (i + 1)
  refine ⟨MvPolynomial.C ((e * (i + 1) : ℕ) : ℤ) * F, ?_, boundedDegree_3 (boundedDegreeMvPoly_4 ?_) hb⟩
  · rw [map_mul, hF, MvPolynomial.map_C, derivativeAux, Polynomial.coeff_smul, coeff_derivative,
      MvPolynomial.smul_eq_C_mul]
    have h1 : ((i : MvPolynomial σ ℚ) + 1) = MvPolynomial.C ((i : ℚ) + 1) := by simp
    rw [h1]
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    have key : (Int.castRingHom ℚ) ((e * (i + 1) : ℕ) : ℤ) * (((n + 1) * e : ℕ) : ℚ) ^ x =
        (((n + 1) * e : ℕ) : ℚ) ^ (x + 1) * (((n : ℚ) + 1)⁻¹ * ((i : ℚ) + 1)) := by
      simp only [eq_intCast]
      push_cast
      field_simp
      ring
    calc MvPolynomial.C ((Int.castRingHom ℚ) ((e * (i + 1) : ℕ) : ℤ)) *
          (MvPolynomial.C ((((n + 1) * e : ℕ) : ℚ) ^ x) * g.coeff (i + 1))
        = MvPolynomial.C ((((n + 1) * e : ℕ) : ℚ) ^ (x + 1) * (((n : ℚ) + 1)⁻¹ * ((i : ℚ) + 1))) *
            g.coeff (i + 1) := by rw [← key, map_mul, mul_assoc]
      _ = _ := by simp only [map_mul]; ring
  · rw [Int.natAbs_natCast]
    calc e * (i + 1) ≤ (n + 1) * e := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hi
      _ ≤ 2 ^ ((n + 1) * e) := Nat.lt_two_pow_self.le
/-- 给出 x + (n + 1) * (x + 1) 的等价表达式。 -/ theorem finsuppEq_25 {n m x : ℕ} (hm : m ≤ n + 1) :
    x + (n + 1) * (x + 1) = (n + 1 - m) * (x + 1) + x + (x + 1) * m := by
  obtain ⟨r, hr⟩ : ∃ r, n + 1 = m + r := ⟨n + 1 - m, by omega⟩
  rw [hr, show m + r - m = r by omega]
  ring
/-- 证明条件 MvPolyCastRingHomCond_2。 -/ theorem coeffAux_17 {n D x s k : ℕ} (hD : (n + 1) ∣ D) (hk : k ≤ n)
    {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1) (hc : ∀ i, MvPolyCastRingHomCond_2 D x s (g.coeff i))
    (hxs : D * x ≤ s) (i : ℕ) :
    MvPolyCastRingHomCond_2 D (n * (x + (n + 1) * (x + 1)))
      (D * (x + (n + 1) * (x + 1)) * n +
        n * ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n))
      ((aevalDerivative n k g).coeff i) := by
  set ι := MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)
  have hh := coeffAux_22 hD hg hc
  choose H hH boundedDegree_138 using hh
  choose G hG hBaseMembership using hc
  let ElimZero : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ) := Matrix.of fun i j =>
    if j.1 + 1 = n then -H i else if i.1 = j.1 + 1 then MvPolynomial.C ((D : ℤ) ^ (x + 1)) else 0
  have hCz : ElimZero.map ι = (MvPolynomial.C ((D : ℚ) ^ (x + 1)) : MvPolynomial σ ℚ) •
      matrixNatDegree n (derivativeAux n g) := by
    refine Matrix.ext fun i j => ?_
    simp only [ElimZero, matrixNatDegree, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · rw [map_neg, hH, mul_neg]
    · simp [ι]
    · simp
  have sizes6 : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA (D + s) (ElimZero i j) := by
    intro i j
    simp only [ElimZero, Matrix.of_apply]
    split_ifs
    · exact boundedDegree_5 (boundedDegree_138 i)
    · exact arithmeticEffectiveForm_10 (by rw [mul_add, mul_one, add_comm]; exact Nat.add_le_add_left hxs D)
    · exact boundedDegreeMvPoly_3 _
  have hpowA : ∀ m, (ElimZero ^ m).map ι = (MvPolynomial.C ((D : ℚ) ^ (x + 1)) : MvPolynomial σ ℚ) ^ m •
      matrixNatDegree n (derivativeAux n g) ^ m := fun m => by
    rw [Matrix.map_pow, hCz, smul_pow]
  let matrixAux_960 : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ) := ∑ m ∈ Finset.range (n + 2),
    (MvPolynomial.C ((D : ℤ) ^ ((n + 1 - m) * (x + 1)) * ((m + k).choose k : ℤ)) * G (m + k)) • ElimZero ^ m
  have hlt : (hasseDeriv k g).natDegree < n + 2 :=
    (natDegree_hasseDeriv_le _ _).trans_lt (by omega)
  have mvPolyCastRingHom_6 : matrixAux_960.map ι = (MvPolynomial.C ((D : ℚ) ^ (x + (n + 1) * (x + 1))) : MvPolynomial σ ℚ) •
      aeval (matrixNatDegree n (derivativeAux n g)) (hasseDeriv k g) := by
    refine Matrix.ext fun i j => ?_
    simp only [matrixAux_960]
    rw [Matrix.map_apply, Matrix.smul_apply, aeval_eq_sum_range' hlt, Matrix.sum_apply, Matrix.sum_apply,
      map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpmAux := congrFun (congrFun (hpowA m) i) j
    rw [Matrix.map_apply] at hpmAux
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hpmAux, map_mul, hG,
      hasseDeriv_coeff, Matrix.smul_apply, smul_eq_mul, finsuppEq_25 hm', pow_add, pow_add, pow_mul]
    simp only [ι, map_mul, map_pow, eq_intCast, Int.cast_natCast, map_natCast]
    ring
  have hAb : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA
      (D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) (matrixAux_960 i j) := by
    intro i j
    simp only [matrixAux_960, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have := boundedDegreeMembership_2 (Finset.range (n + 2)) _ fun m hm => boundedDegree (g' :=
      D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n)) ?_
      (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (arithmeticEffectiveForm_10 (D := D) (y := (n + 1 - m) * (x + 1)) le_rfl)
        (boundedDegreeMvPoly_4 (g := 2 * n + 1) (m := ((m + k).choose k : ℤ)) ?_)) (hBaseMembership (m + k)))
        (boundedDegreeCard_8 sizes6 m i j))
    · simpa [map_mul, mul_assoc] using this
    · have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have h1 : D * ((n + 1 - m) * (x + 1)) ≤ D * ((n + 1) * (x + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      have h2 : m * (D + s + n) ≤ (n + 1) * (D + s + n) := Nat.mul_le_mul_right _ hm'
      omega
    · have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Int.natAbs_natCast]
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := charpolyCoeff _ matrixAux_960 mvPolyCastRingHom_6 hAb i
  simpa [aevalDerivative] using this
/-- 证明条件 MvPolyCastRingHomCond_2。 -/ theorem coeffAux_21 {n D x s k : ℕ} (hD0 : 0 < D) (hD : (n + 1) ∣ D) (hk : k ≤ n)
    {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1) (hc : ∀ i, MvPolyCastRingHomCond_2 D x s (g.coeff i))
    (hxs : D * x ≤ s) (i : ℕ) :
    MvPolyCastRingHomCond_2 D (n * (x + (n + 1) * (x + 1))) (12 * n * (n + 1) * (s + D)) ((aevalDerivative n k g).coeff i) := by
  refine (coeffAux_17 hD hk hg hc hxs i).mono ?_
  have hnDImpl : n + 1 ≤ D := Nat.le_of_dvd hD0 hD
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h3 : (n + 1) * (D * x) ≤ (n + 1) * s := Nat.mul_le_mul_left _ hxs
  have key : D * (x + (n + 1) * (x + 1)) +
      ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n) ≤
      12 * (n + 1) * (s + D) := by nlinarith
  calc _ = n * (D * (x + (n + 1) * (x + 1)) +
        ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n)) := by ring
    _ ≤ n * (12 * (n + 1) * (s + D)) := Nat.mul_le_mul_left _ key
    _ = _ := by ring
/-- 选取满足所列不等式的 x'。 -/ theorem coeffLeFactorial {D : ℕ} (hD0 : 0 < D) : ∀ (n x s : ℕ) (g : (MvPolynomial σ ℚ)[X]),
    n.factorial ∣ D → g.natDegree ≤ n → D * x ≤ s → (∀ i, MvPolyCastRingHomCond_2 D x s (g.coeff i)) →
    ∀ q ∈ rangeCoeff_2 n g, ∃ x', x' + 1 ≤ n.factorial ^ 2 * (x + 1) ∧
      MvPolyCastRingHomCond_2 D x' (13 ^ n * n.factorial ^ 2 * (s + D)) q
  | 0, _, _, _, _, _, _, _, q, hq => by simp [rangeCoeff_2] at hq
  | n + 1, x, s, g, hfac, hg, hxs, hc, q, hq => by
    simp only [rangeCoeff_2, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hq
    have hdvd : (n + 1) ∣ D := (Nat.dvd_factorial (by omega) le_rfl).trans hfac
    have hMvPolyEval_2 : n.factorial ∣ D := (Nat.factorial_dvd_factorial (by omega)).trans hfac
    have hF : 0 < n.factorial := Nat.factorial_pos n
    have hP : 0 < 13 ^ n := by positivity
    rw [Nat.factorial_succ, pow_succ 13 n]
    rcases hq with (⟨i, -, rfl⟩ | hq) | ⟨k, hk, hq⟩
    · refine ⟨x, ?_, (hc i).mono ?_⟩
      · have : 1 ≤ ((n + 1) * n.factorial) ^ 2 := Nat.one_le_pow _ _ (by positivity)
        nlinarith
      · have : 1 ≤ 13 ^ n * 13 * ((n + 1) * n.factorial) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
        calc s ≤ 1 * (s + D) := by omega
          _ ≤ _ := Nat.mul_le_mul_right _ this
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [rangeCoeff_2] at hq
      obtain ⟨x', hx', h'⟩ := coeffLeFactorial hD0 n (x + 1) (D + s) (derivativeAux n g) hMvPolyEval_2
        ((natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans (by omega)))
        (by rw [mul_add, mul_one, add_comm]; exact Nat.add_le_add_left hxs D)
        (coeffAux_22 hdvd hg hc) q hq
      refine ⟨x', ?_, h'.mono ?_⟩
      · have h5 : 2 ≤ (n + 1) ^ 2 := by nlinarith
        have h4 : x + 1 + 1 ≤ (n + 1) ^ 2 * (x + 1) := by nlinarith [Nat.mul_le_mul_right (x + 1) h5]
        calc x' + 1 ≤ n.factorial ^ 2 * (x + 1 + 1) := hx'
          _ ≤ n.factorial ^ 2 * ((n + 1) ^ 2 * (x + 1)) := Nat.mul_le_mul_left _ h4
          _ = ((n + 1) * n.factorial) ^ 2 * (x + 1) := by ring
      · calc 13 ^ n * n.factorial ^ 2 * (D + s + D) ≤ 13 ^ n * n.factorial ^ 2 * (13 * (n + 1) ^ 2 * (s + D)) :=
            Nat.mul_le_mul_left _ (by
              have h5 : 2 ≤ 13 * (n + 1) ^ 2 := by nlinarith
              nlinarith [Nat.mul_le_mul_right (s + D) h5])
          _ = _ := by ring
    · have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
      have hnDImpl : n + 1 ≤ D := Nat.le_of_dvd hD0 hdvd
      obtain ⟨x', hx', h'⟩ := coeffLeFactorial hD0 n (n * (x + (n + 1) * (x + 1)))
        (12 * n * (n + 1) * (s + D)) (aevalDerivative n k g) hMvPolyEval_2 (XPowCompNatDegreeHasseDerivLeTheory.charpolyLeN _)
        (by
          have h3 : (n + 1) * (D * x) ≤ (n + 1) * s := Nat.mul_le_mul_left _ hxs
          have key : D * (x + (n + 1) * (x + 1)) ≤ 12 * (n + 1) * (s + D) := by nlinarith
          calc D * (n * (x + (n + 1) * (x + 1))) = n * (D * (x + (n + 1) * (x + 1))) := by ring
            _ ≤ n * (12 * (n + 1) * (s + D)) := Nat.mul_le_mul_left _ key
            _ = _ := by ring)
        (coeffAux_21 hD0 hdvd hk' hg hc hxs) q hq
      refine ⟨x', ?_, h'.mono ?_⟩
      · have h4 : n * (x + (n + 1) * (x + 1)) + 1 ≤ (n + 1) ^ 2 * (x + 1) := by nlinarith
        calc x' + 1 ≤ n.factorial ^ 2 * (n * (x + (n + 1) * (x + 1)) + 1) := hx'
          _ ≤ n.factorial ^ 2 * ((n + 1) ^ 2 * (x + 1)) := Nat.mul_le_mul_left _ h4
          _ = ((n + 1) * n.factorial) ^ 2 * (x + 1) := by ring
      · calc 13 ^ n * n.factorial ^ 2 * (12 * n * (n + 1) * (s + D) + D) ≤
              13 ^ n * n.factorial ^ 2 * (13 * (n + 1) ^ 2 * (s + D)) :=
            Nat.mul_le_mul_left _ (by nlinarith)
          _ = _ := by ring
end CoeCompRingHomApplyNatDegreeHasseTheory
end Arithmetic.One
end
end

/- P.M57377 -/
section
noncomputable section
namespace Arithmetic.One
open MvPolynomial Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.NumberFieldSide PderivXSubstitutionTheory
/-- 取值为 {i // aeval a (ξ i) ≠ 0}。 -/ private abbrev AevalCarrier {d N : ℕ} (a : Fin d → ℚ) (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type := {i // aeval a (ξ i) ≠ 0}
/-- 取值为 Fin r ⊕ (Unit ⊕ AevalCarrier a ξ)。 -/ private abbrev InrInlCarrier {d N : ℕ} (r : ℕ) (a : Fin d → ℚ) (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type :=
  Fin r ⊕ (Unit ⊕ AevalCarrier a ξ)
section EquationSystem
variable {Y b s r d N : ℕ} {a : Fin d → ℚ} (S : MvPIsLeft Y b s r a) (ξ : Fin N → MvPolynomial (Fin d) ℤ)
/-- 区分条件成立与否，分段定义 shift。 -/ private def shift (i : Fin r) : ℤ := if mvPolyIteratedPreimage S i = 0 then 1 else 0
/-- 取值为 X (.inr (.inl i)) - C (shift S i)。 -/ private def mvPPoly4 (i : Fin r) : MvPolynomial (Fin s ⊕ InrInlCarrier r a ξ) ℤ := X (.inr (.inl i)) - C (shift S i)
/-- 用幂定义 mvPolyAux_602。 -/ private def mvPolyAux_602 (i : Fin r) : MvPolynomial (Fin s ⊕ InrInlCarrier r a ξ) ℤ :=
  (S.eqn i).sum fun k P => rename Sum.inl P * mvPPoly4 S ξ i ^ k
/-- 用有限和定义 mvPolyAux_343。 -/ private def mvPolyAux_343 (l : Fin d) : MvPolynomial (Fin s ⊕ InrInlCarrier r a ξ) ℤ :=
  ∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) + ∑ i, C (S.right l (.inr i)) * mvPPoly4 S ξ i
/-- 按构造子分别给出 matrixCard 的值。 -/ private def matrixCard (c : ℕ) : InrInlCarrier r a ξ → MvPolynomial (Fin s ⊕ InrInlCarrier r a ξ) ℤ
  | .inl i => mvPolyAux_602 S ξ i
  | .inr (.inl _) => X (.inr (.inr (.inl ()))) - C 2
  | .inr (.inr k) => C (S.scale ^ c) * X (.inr (.inr (.inr k))) - aeval (mvPolyAux_343 S ξ) (PderivXSubstitutionTheory.evalNe2 S.scale c (ξ k.1))
/-- 按构造子分别给出 val4 的值。 -/ private def val4 : Fin s ⊕ InrInlCarrier r a ξ → ℚ
  | .inl j => S.imEqLm j
  | .inr (.inl i) => mvPolyIteratedPreimage S i + shift S i
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr k)) => aeval a (ξ k.1)
/-- 按构造子分别给出 tangent 的值。 -/ private def tangent (w : Fin s → Fin r → ℚ) (j : Fin s) : Fin s ⊕ InrInlCarrier r a ξ → ℚ
  | .inl l => if j = l then 1 else 0
  | .inr (.inl i) => w j i
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr k)) => ∑ l, aeval a (pderiv l (ξ k.1)) * inlInr_33 S w j l
/-- 用多项式取值定义 val5。 -/ private def val5 (i : Fin r) : ℚ := (S.eqn i).sum fun k P => aeval S.imEqLm P * (k * mvPolyIteratedPreimage S i ^ (k - 1))
/-- 给出 val5 S i 的等价表达式。 -/ private theorem valuationEqEqEqn (i : Fin r) :
    val5 S i = (S.eqn i).derivative.eval₂ (aeval S.imEqLm).toRingHom (mvPolyIteratedPreimage S i) := by
  rw [Polynomial.derivative_apply, Polynomial.sum_def, Polynomial.eval₂_finsetSum, val5, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_natCast]
  simp
  ring
/-- 化简左端为 a l。 -/ private theorem sumEq_109 (l : Fin d) :
    ∑ m, (S.right l m : ℚ) * ∑ l', (S.left m l' : ℚ) * a l' = a l := by
  have h1 : ∀ l', ∑ m, (S.right l m : ℚ) * S.left m l' = if l = l' then 1 else 0 := by
    intro l'
    have h := congrFun (congrFun S.inv.2.1 l) l'
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    split_ifs at h ⊢ <;> exact_mod_cast h
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, h1]
  simp
/-- 给出 aeval (val4 S ξ) (mvPPoly4 S ξ i) 的等价表达式。 -/ private theorem aevalEq_298 (i : Fin r) : aeval (val4 S ξ) (mvPPoly4 S ξ i) = mvPolyIteratedPreimage S i := by
  simp [mvPPoly4, val4]
/-- 给出 aeval (val4 S ξ) (rename Sum.inl P) 的等价表达式。 -/ private theorem aevalEq_295 (P : MvPolynomial (Fin s) ℤ) :
    aeval (val4 S ξ) (rename Sum.inl P) = aeval S.imEqLm P := by
  rw [aeval_rename]
  rfl
/-- 化简左端为 S.scale * a l。 -/ private theorem aevalEqScale (l : Fin d) : aeval (val4 S ξ) (mvPolyAux_343 S ξ l) = S.scale * a l := by
  rw [← sumEq_109 S l, Fintype.sum_sum_type]
  simp only [mvPolyAux_343, map_add, map_sum, map_mul, map_intCast, aeval_X, aevalEq_298,
    eq_intCast, val4, MvPIsLeft.imEqLm, mvPolyIteratedPreimage, mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> ring
/-- 化简左端为 0。 -/ private theorem aevalEqZero_65 (i : Fin r) : aeval (val4 S ξ) (mvPolyAux_602 S ξ i) = 0 := by
  have h := (S.eqnMonic i).2.2
  rw [Polynomial.eval₂_eq_sum] at h
  simp only [mvPolyAux_602, Polynomial.sum_def, map_sum, map_mul, map_pow, aevalEq_295, aevalEq_298]
  exact h
/-- 给出 endMvPoly_2 的计算公式。 -/ private theorem valuationEqEqEqn_2 (v : Fin s ⊕ InrInlCarrier r a ξ → ℚ) (i : Fin r) :
    endMvPoly_2 (val4 S ξ) v (mvPolyAux_602 S ξ i) =
      (S.eqn i).sum (fun k P => (∑ l, aeval S.imEqLm (pderiv l P) * v (.inl l)) * mvPolyIteratedPreimage S i ^ k) +
        val5 S i * v (.inr (.inl i)) := by
  have hr : ∀ P : MvPolynomial (Fin s) ℤ,
      endMvPoly_2 (val4 S ξ) v (rename Sum.inl P) = ∑ l, aeval S.imEqLm (pderiv l P) * v (.inl l) := by
    intro P
    have he : rename Sum.inl P = aeval (fun m => (X (Sum.inl m) : MvPolynomial (Fin s ⊕ InrInlCarrier r a ξ) ℤ)) P := by
      induction P using MvPolynomial.induction_on with
      | C z => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p m h => simp only [map_mul, rename_X, aeval_X, h]
    rw [he]
    have hp : (fun m => val4 S ξ (Sum.inl m)) = S.imEqLm := funext fun _ => rfl
    rw [aevalEq_144]
    simp only [aeval_X, mvPolyEq_77, hp]
  have hs : endMvPoly_2 (val4 S ξ) v (mvPPoly4 S ξ i) = v (.inr (.inl i)) := by
    rw [mvPPoly4, subEq_34, mvPolyEq_77, mvPolyEqZero_13, sub_zero]
  simp only [mvPolyAux_602, val5, Polynomial.sum_def, sumEq_144, mulEqAeval, powEqAeval, hr, hs, map_pow,
    aevalEq_295, aevalEq_298, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc]
  ring
/-- 给出 endMvPoly_2 的计算公式。 -/ private theorem valuationEqEqScale_2 (v : Fin s ⊕ InrInlCarrier r a ξ → ℚ) (l : Fin d) :
    endMvPoly_2 (val4 S ξ) v (mvPolyAux_343 S ξ l) =
      ∑ k, (S.scale : ℚ) * S.right l (.inl k) * v (.inl k) + ∑ i, (S.right l (.inr i) : ℚ) * v (.inr (.inl i)) := by
  simp only [mvPolyAux_343, mvPPoly4, addEq_149, sumEq_144, mulEq_291, subEq_34, mvPolyEq_77, mvPolyEqZero_13,
    sub_zero]
  push_cast
  rfl
/-- 证明 aeval (val4 S ξ) (matrixCard S ξ c i) = 0。 -/ private theorem aevalEqZero_44 {c : ℕ} (hξ : ∀ i, (ξ i).totalDegree ≤ c) (i : InrInlCarrier r a ξ) :
    aeval (val4 S ξ) (matrixCard S ξ c i) = 0 := by
  rcases i with i | _ | k
  · exact aevalEqZero_65 S ξ i
  · simp [matrixCard, val4]
  · simp only [matrixCard, map_sub, map_mul, aeval_C, aeval_X, aevalEq_15, aevalEqScale, val4]
    rw [show (fun l => (S.scale : ℚ) * a l) = fun l => algebraMap ℤ ℚ S.scale * a l from rfl,
      aevalEqAlgebraMap_5 _ (hξ k.1)]
    simp
/-- 给出 endMvPoly_2 的计算公式。 -/ private theorem valuationEqEqScale (c : ℕ) (v : Fin s ⊕ InrInlCarrier r a ξ → ℚ) (k : AevalCarrier a ξ) :
    endMvPoly_2 (val4 S ξ) v (matrixCard S ξ c (.inr (.inr k))) =
      (S.scale : ℚ) ^ c * v (.inr (.inr (.inr k))) - ∑ l, aeval (fun m => (S.scale : ℚ) * a m)
        (pderiv l (PderivXSubstitutionTheory.evalNe2 S.scale c (ξ k.1))) * endMvPoly_2 (val4 S ξ) v (mvPolyAux_343 S ξ l) := by
  simp only [matrixCard, subEq_34, mulEq_291, mvPolyEq_77, aevalEq_144, aevalEqScale]
  push_cast
  rfl
/-- 化简左端为 S.scale * inlInr_33 S w j l。 -/ private theorem valuationEqEqScale_3 (w : Fin s → Fin r → ℚ) (hq : S.scale ≠ 0) (j : Fin s) (l : Fin d) :
    endMvPoly_2 (val4 S ξ) (tangent S ξ w j) (mvPolyAux_343 S ξ l) = S.scale * inlInr_33 S w j l := by
  rw [valuationEqEqScale_2]
  simp only [tangent, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, inlInr_33, mul_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  field_simp
/-- 化简左端为 0。 -/ private theorem valuationEqEqZero_20 {c : ℕ} (w : Fin s → Fin r → ℚ) (hS : LocLocalTensorTensorData S w) (hq : S.scale ≠ 0)
    (hξ : ∀ i, (ξ i).totalDegree ≤ c) (j : Fin s) (i : InrInlCarrier r a ξ) :
    endMvPoly_2 (val4 S ξ) (tangent S ξ w j) (matrixCard S ξ c i) = 0 := by
  rcases i with i | _ | k
  · rw [matrixCard, valuationEqEqEqn_2, valuationEqEqEqn]
    simp only [tangent, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [add_comm]
    exact (hS i).2 j
  · rw [matrixCard, subEq_34, mvPolyEq_77, mvPolyEqZero_13]
    simp [tangent]
  · rw [valuationEqEqScale]
    simp only [valuationEqEqScale_3 S ξ w hq]
    rw [aevalEq_120 _ (hξ k.1)]
    simp [tangent]
/-- 给出代入值的等价表达式。 -/ private theorem aevalEqValEq (c : ℕ) (i j : InrInlCarrier r a ξ) :
    aeval (val4 S ξ) (pderiv (.inr j) (matrixCard S ξ c i)) =
      endMvPoly_2 (val4 S ξ) (fun l => if l = .inr j then 1 else 0) (matrixCard S ξ c i) :=
  (aevalEq_148 _ _ _).symm
/-- 证明左端非零。 -/ private theorem aevalNeZero_23 (c : ℕ) (w : Fin s → Fin r → ℚ) (hS : LocLocalTensorTensorData S w) (hq : S.scale ≠ 0) :
    aeval (val4 S ξ) (Arithmetic.V.SubIffFam.matrixDependent (matrixCard S ξ c)) ≠ 0 := by
  rw [Arithmetic.V.SubIffFam.matrixDependent, AlgHom.map_det]
  set M := (aeval (val4 S ξ)).mapMatrix (Matrix.of fun i j => pderiv (.inr j) (matrixCard S ξ c i)) with hMdefA
  have hM : ∀ i j, M i j = endMvPoly_2 (val4 S ξ) (fun l => if l = .inr j then 1 else 0) (matrixCard S ξ c i) := by
    intro i j
    rw [hMdefA, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aevalEqValEq]
  have h12 : M.toBlocks₁₂ = 0 := by
    ext i j
    simp [Matrix.toBlocks₁₂, hM, matrixCard, valuationEqEqEqn_2, Polynomial.sum_def]
  have h11Aux : M.toBlocks₁₁ = Matrix.diagonal (val5 S) := by
    ext i j
    simp [Matrix.toBlocks₁₁, hM, matrixCard, valuationEqEqEqn_2, Polynomial.sum_def, Matrix.diagonal_apply]
  have hToBlocksEq : M.toBlocks₂₂.toBlocks₁₂ = 0 := by
    ext i j
    simp only [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.of_apply, hM, matrixCard, subEq_34, mvPolyEq_77,
      mvPolyEqZero_13]
    simp
  have hToBlocksEq_4 : M.toBlocks₂₂.toBlocks₁₁ = 1 := by
    ext i j
    simp only [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.of_apply, hM, matrixCard, subEq_34, mvPolyEq_77,
      mvPolyEqZero_13]
    simp
  have hValueEqZero_50 : M.toBlocks₂₂.toBlocks₂₂ = Matrix.diagonal fun _ => (S.scale : ℚ) ^ c := by
    ext i j
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, hM, valuationEqEqScale, valuationEqEqScale_2]
    simp [Matrix.diagonal_apply]
  rw [← Matrix.fromBlocks_toBlocks M, h12, Matrix.det_fromBlocks_zero₁₂, h11Aux, Matrix.det_diagonal,
    ← Matrix.fromBlocks_toBlocks M.toBlocks₂₂, hToBlocksEq, Matrix.det_fromBlocks_zero₁₂, hToBlocksEq_4, hValueEqZero_50, Matrix.det_one,
    Matrix.det_diagonal, one_mul]
  have hq' : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_) (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ hq')
  rw [valuationEqEqEqn]
  exact (hS i).1
/-- 证明 (shift S i).natAbs ≤ 1。 -/ private theorem shiftLeOne_2 (i : Fin r) : (shift S i).natAbs ≤ 1 := by
  unfold shift
  split_ifs <;> simp
/-- 证明所列各项总次数条件。 -/ private theorem totalDegreeLeSupportCoeff_5 (i : Fin r) : (mvPPoly4 S ξ i).totalDegree ≤ 1 ∧ supportCoeff (mvPPoly4 S ξ i) ≤ 2 := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (by rw [totalDegree_C]; omega)),
    (subLeAdd_3 _ _).trans ?_⟩
  rw [mvPolyEqNatAbs_2, mvPolyEqOne_4]
  have := shiftLeOne_2 S i
  omega
/-- 证明所列各项总次数条件。 -/ private theorem mvPolyLeSupportCoeff_4 (hY : 2 ≤ Y) (i : Fin r) :
    (mvPolyAux_602 S ξ i).totalDegree ≤ 2 * b ∧ supportCoeff (mvPolyAux_602 S ξ i) ≤ Y ^ (3 * b) := by
  have hspImpl := (S.eqnMonic i).2.1
  have hk : ∀ k ∈ (S.eqn i).support, k ≤ b := fun k hk => (Polynomial.le_natDegree_of_mem_supp k hk).trans hspImpl.1
  have hsh := totalDegreeLeSupportCoeff_5 S ξ i
  rw [mvPolyAux_602, Polynomial.sum_def]
  constructor
  · refine totalDegreeLeB _ _ fun k hk' => (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_rename_le (Sum.inl : Fin s → Fin s ⊕ InrInlCarrier r a ξ) ((S.eqn i).coeff k)).trans (hspImpl.2 k).1
    have h2 := (totalDegree_pow (mvPPoly4 S ξ i) k).trans (Nat.mul_le_mul_left k hsh.1)
    have := hk k hk'
    omega
  · have hcard : (S.eqn i).support.card ≤ b + 1 :=
      (Finset.card_le_card Polynomial.supp_subset_range_natDegree_succ).trans (by simp [hspImpl.1])
    refine (sumLeCard_14 _ _ (B := Y ^ b * Y ^ b) fun k hk' => ?_).trans ?_
    · refine (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul ?_ ?_)
      · rw [renameEq_3 Sum.inl_injective]
        exact (hspImpl.2 k).2
      · exact (supportCoeffBound_7 _ _).trans ((Nat.pow_le_pow_left (hsh.2.trans hY) k).trans
          (Nat.pow_le_pow_right (by omega) (hk k hk')))
    · have hb : b + 1 ≤ Y ^ b := Nat.succ_le_of_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hY b))
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ (hcard.trans hb)
        _ = Y ^ (3 * b) := by ring
/-- 证明所列各项总次数条件。 -/ private theorem mvPolyLeSupportCoeff_5 (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) (l : Fin d) :
    (mvPolyAux_343 S ξ l).totalDegree ≤ 1 ∧ supportCoeff (mvPolyAux_343 S ξ l) ≤ Y ^ (3 * b + 1) := by
  have hq := S.hScaleDistinct.2
  have hR := S.inv.2.2.2
  have hYbEqLam : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  constructor
  · refine (totalDegree_add _ _).trans (max_le (totalDegreeLeB _ _ fun k _ => mvPolyLeOne_5 _ _)
      (totalDegreeLeB _ _ fun i _ => (totalDegree_mul _ _).trans ?_))
    rw [totalDegree_C, zero_add]
    exact (totalDegreeLeSupportCoeff_5 S ξ i).1
  · have h1 : supportCoeff (∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) : MvPolynomial (Fin s ⊕ InrInlCarrier r a ξ) ℤ) ≤
        s * (2 * (Y ^ b * Y ^ b)) := by
      refine (sumLeCard_14 _ _ (B := 2 * (Y ^ b * Y ^ b)) fun k _ => ?_).trans (by simp)
      rw [mvPolyLeNatAbs, Int.natAbs_mul]
      have := hR l (.inl k)
      nlinarith [Nat.mul_le_mul hq this]
    have h2 : supportCoeff (∑ i, C (S.right l (.inr i)) * mvPPoly4 S ξ i) ≤ r * (2 * (Y ^ b * Y ^ b)) := by
      refine (sumLeCard_14 _ _ (B := 2 * (Y ^ b * Y ^ b)) fun i _ => ?_).trans (by simp)
      refine (supportCoeffBound_2 _ _).trans ?_
      rw [mvPolyEqNatAbs_2]
      have h3 := (totalDegreeLeSupportCoeff_5 S ξ i).2
      have h4 := hR l (.inr i)
      nlinarith [Nat.mul_le_mul h4 h3]
    refine (supportCoeffBound_3 _ _).trans ?_
    have hDistBound_10 : d ≤ Y ^ b := hb.trans (bLePow_4 hY b)
    calc _ ≤ s * (2 * (Y ^ b * Y ^ b)) + r * (2 * (Y ^ b * Y ^ b)) := add_le_add h1 h2
      _ = d * (2 * (Y ^ b * Y ^ b)) := by rw [← hd]; ring
      _ ≤ Y ^ b * (Y * (Y ^ b * Y ^ b)) := Nat.mul_le_mul hDistBound_10 (Nat.mul_le_mul_right _ hY)
      _ = Y ^ (3 * b + 1) := by ring
/-- 证明所列各项多项式取值条件。 -/ private theorem aevalLeSupportCoeff_2 (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ} (P : MvPolynomial (Fin d) ℤ)
    (hP : MatDer 2 c P) :
    (aeval (mvPolyAux_343 S ξ) (PderivXSubstitutionTheory.evalNe2 S.scale c P)).totalDegree ≤ c ∧
      supportCoeff (aeval (mvPolyAux_343 S ξ) (PderivXSubstitutionTheory.evalNe2 S.scale c P)) ≤ Y ^ (c + b * c + (3 * b + 1) * c) := by
  have hq := S.hScaleDistinct.2
  have hYbEqLam : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hL : ∀ l, MatDer (Y ^ (3 * b + 1)) 1 (mvPolyAux_343 S ξ l) := fun l => by
    have := mvPolyLeSupportCoeff_5 S ξ hY hd hb l
    exact ⟨this.1, by simpa using this.2⟩
  have hm : ∀ m ∈ P.support, (m.sum fun _ e => e) ≤ c := fun m hm => (le_totalDegree hm).trans hP.1
  simp only [PderivXSubstitutionTheory.evalNe2, map_sum]
  constructor
  · exact totalDegreeLeB _ _ fun m hm' => (aevalLeSum _ hL m _).1.trans (by simpa using hm m hm')
  · refine (supportCoeffBound _ _).trans ?_
    calc _ ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Finset.sum_le_sum fun m hm' => by
            refine (aevalLeSum _ hL m _).2.trans ?_
            rw [Int.natAbs_mul, Int.natAbs_pow, mul_assoc]
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
            · calc S.scale.natAbs ^ (c - m.sum fun _ e => e) ≤ (Y ^ b) ^ (c - m.sum fun _ e => e) :=
                    Nat.pow_le_pow_left hq _
                _ ≤ (Y ^ b) ^ c := Nat.pow_le_pow_right hYbEqLam (Nat.sub_le _ _)
                _ = Y ^ (b * c) := (pow_mul _ _ _).symm
            · rw [one_mul, ← pow_mul]
              exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (hm m hm'))
      _ = supportCoeff P * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) := by rw [supportCoeff, Finset.sum_mul]
      _ ≤ Y ^ c * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Nat.mul_le_mul_right _ (hP.2.trans (Nat.pow_le_pow_left hY c))
      _ = Y ^ (c + b * c + (3 * b + 1) * c) := by ring
/-- 证明多项式的次数及系数界。 -/ private theorem matrixCard_6 (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ} (hξ : ∀ i, MatDer 2 c (ξ i))
    (i : InrInlCarrier r a ξ) : MatDer Y (4 * (c + 1) * (b + 1)) (matrixCard S ξ c i) := by
  have hT : ∀ {e : ℕ}, e ≤ 4 * (c + 1) * (b + 1) → Y ^ e ≤ Y ^ (4 * (c + 1) * (b + 1)) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases i with i | _ | k
  · have h := mvPolyLeSupportCoeff_4 S ξ hY i
    exact ⟨h.1.trans (by nlinarith), h.2.trans (hT (by nlinarith))⟩
  · refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by nlinarith))
      (by rw [totalDegree_C]; omega)), (subLeAdd_3 _ _).trans ?_⟩
    rw [mvPolyEqNatAbs_2, mvPolyEqOne_4]
    refine le_trans ?_ (hT (e := 2) (by nlinarith))
    have : (2 : ℤ).natAbs = 2 := rfl
    rw [this]
    nlinarith
  · have h := aevalLeSupportCoeff_2 S ξ hY hd hb _ (hξ k.1)
    have hq := S.hScaleDistinct.2
    refine ⟨(totalDegree_sub _ _).trans (max_le ((mvPolyLeOne_5 _ _).trans (by nlinarith))
      (h.1.trans (by nlinarith))), (subLeAdd_3 _ _).trans ?_⟩
    rw [mvPolyLeNatAbs, Int.natAbs_pow]
    set E := c + b * c + (3 * b + 1) * c
    have h1 : S.scale.natAbs ^ c ≤ Y ^ E := (Nat.pow_le_pow_left hq c).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by simp only [E]; nlinarith))
    calc _ ≤ Y ^ E + Y ^ E := add_le_add h1 h.2
      _ ≤ Y ^ (E + 1) := by rw [pow_succ]; nlinarith
      _ ≤ _ := hT (by simp only [E]; nlinarith)
/-- 证明 val4 S ξ l 非零。 -/ private theorem valuationEqNeZero (hc : ∀ i, S.imEqLm i ≠ 0) (l : Fin s ⊕ InrInlCarrier r a ξ) : val4 S ξ l ≠ 0 := by
  rcases l with j | i | _ | k
  · exact hc j
  · simp only [val4, shift]
    split_ifs with h <;> simp [h]
  · simp [val4]
  · exact k.2
/-- 选取 P 使 P.totalDegree ≤ c + 1。 -/ private theorem totalDegreeEqAeval_7 (hY : 2 ≤ Y) (hb : d ≤ b) {c : ℕ} (hξ : ∀ i, MatDer 2 c (ξ i)) (l : Fin s ⊕ InrInlCarrier r a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ supportCoeff P ≤ Y ^ (c + 3 * b + 1) ∧
      val4 S ξ l = aeval a P := by
  have hL := S.inv.2.2.1
  have hq := S.hScaleDistinct.2
  have hDistBound_10 : d ≤ Y ^ b := hb.trans (bLePow_4 hY b)
  have hYbEqLam : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hmono : ∀ {e : ℕ}, e ≤ c + 3 * b + 1 → Y ^ e ≤ Y ^ (c + 3 * b + 1) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases l with j | i | _ | k
  · refine ⟨∑ l, C (S.left (.inl j) l) * X l,
      totalDegreeLeB _ _ fun l _ => (mvPolyLeOne_5 _ _).trans (by omega), ?_, ?_⟩
    · refine (sumLeCard_14 _ _ (B := Y ^ b) fun l _ => by rw [mvPolyLeNatAbs]; exact hL _ _).trans ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      calc d * Y ^ b ≤ Y ^ b * Y ^ b := Nat.mul_le_mul_right _ hDistBound_10
        _ = Y ^ (2 * b) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [val4, MvPIsLeft.imEqLm]
  · refine ⟨∑ l, C (S.scale * S.left (.inr i) l) * X l + C (shift S i), ?_, ?_, ?_⟩
    · exact (totalDegree_add _ _).trans (max_le (totalDegreeLeB _ _ fun l _ =>
        (mvPolyLeOne_5 _ _).trans (by omega)) (by rw [totalDegree_C]; omega))
    · refine (supportCoeffBound_3 _ _).trans ?_
      rw [mvPolyEqNatAbs_2]
      have h1 : supportCoeff (∑ l, C (S.scale * S.left (.inr i) l) * X l : MvPolynomial (Fin d) ℤ) ≤
          d * (Y ^ b * Y ^ b) := by
        refine (sumLeCard_14 _ _ (B := Y ^ b * Y ^ b) fun l _ => ?_).trans (by simp)
        rw [mvPolyLeNatAbs, Int.natAbs_mul]
        exact Nat.mul_le_mul hq (hL _ _)
      have h2 := shiftLeOne_2 S i
      have h3 : d * (Y ^ b * Y ^ b) ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ hDistBound_10
      have h4 : 1 ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) + Y ^ b * (Y ^ b * Y ^ b) := by omega
        _ ≤ Y * (Y ^ b * (Y ^ b * Y ^ b)) := by nlinarith
        _ = Y ^ (3 * b + 1) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [val4, mvPolyIteratedPreimage, Finset.mul_sum, mul_assoc]
  · refine ⟨C 2, by rw [totalDegree_C]; omega, ?_, by simp [val4]⟩
    rw [mvPolyEqNatAbs_2]
    calc (2 : ℤ).natAbs = 2 := rfl
      _ ≤ Y := hY
      _ = Y ^ 1 := (pow_one Y).symm
      _ ≤ _ := hmono (by omega)
  · exact ⟨ξ k.1, (hξ k.1).1.trans (by omega),
      (hξ k.1).2.trans ((Nat.pow_le_pow_left hY c).trans (hmono (by omega))), rfl⟩
end EquationSystem
/-- 证明条件 NumFieldMatrixCond_6。 -/ theorem totalDegreeCard : NumFieldMatrixCond_6 := by
  intro Y b c s r d N a S w ξ hY hd hb hS hξ hc
  have hq := S.hScaleDistinct.1
  have hdegAux : ∀ i, (ξ i).totalDegree ≤ c := fun i => (hξ i).1
  let e : InrInlCarrier r a ξ ≃ Fin (Fintype.card (InrInlCarrier r a ξ)) := Fintype.equivFin _
  let σ : Fin s ⊕ InrInlCarrier r a ξ ≃ Fin s ⊕ Fin (Fintype.card (InrInlCarrier r a ξ)) := Equiv.sumCongr (Equiv.refl _) e
  have hσ : (val4 S ξ ∘ σ.symm) ∘ σ = val4 S ξ := funext fun u => by simp
  refine ⟨Fintype.card (InrInlCarrier r a ξ), fun i => rename σ (matrixCard S ξ c (e.symm i)), val4 S ξ ∘ σ.symm,
    Matrix.of fun j u => tangent S ξ w j (σ.symm u), fun k => σ (.inr (.inr (.inr k))),
    Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩, ?_, fun i => ⟨?_, ?_⟩, ?_, fun l => valuationEqNeZero S ξ hc _,
    ⟨fun j u => by simp [σ, tangent], fun j i => ?_⟩, fun i => by simp [σ, val4],
    fun k => ⟨by simp [σ, val4], fun j => by simp [σ, tangent]⟩, fun l => totalDegreeEqAeval_7 S ξ hY hb hξ (σ.symm l)⟩
  · have := Fintype.card_subtype_le (fun i : Fin N => aeval a (ξ i) ≠ 0)
    simp only [InrInlCarrier, AevalCarrier, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at this ⊢
    omega
  · have h := matrixCard_6 S ξ hY hd hb hξ (e.symm i)
    exact ⟨(totalDegree_rename_le _ _).trans h.1, (renameEq_3 σ.injective _).le.trans h.2⟩
  · rw [aeval_rename, hσ]
    exact aevalEqZero_44 S ξ hdegAux (e.symm i)
  · have key : aeval (val4 S ξ ∘ σ.symm) (Arithmetic.V.SubIffFam.matrixDependent fun i => rename σ (matrixCard S ξ c (e.symm i))) =
        aeval (val4 S ξ) (Arithmetic.V.SubIffFam.matrixDependent (matrixCard S ξ c)) := by
      rw [Arithmetic.V.SubIffFam.matrixDependent, Arithmetic.V.SubIffFam.matrixDependent, AlgHom.map_det, AlgHom.map_det,
        ← Matrix.det_submatrix_equiv_self e.symm]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply]
      have : (Sum.inr j : Fin s ⊕ Fin (Fintype.card (InrInlCarrier r a ξ))) = σ (.inr (e.symm j)) := by simp [σ]
      rw [this, pderiv_rename σ.injective, aeval_rename, hσ]
    rw [key]
    exact aevalNeZero_23 S ξ c w hS hq
  · rw [← Equiv.sum_comp σ]
    simp only [pderiv_rename σ.injective, aeval_rename, hσ, Matrix.of_apply, Equiv.symm_apply_apply]
    exact valuationEqEqZero_20 S ξ w hS hq hdegAux j (e.symm i)
end Arithmetic.One
end
end

/- P.M05207 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.One
open MvPolynomial NumberField Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.NumberFieldSide
/-- 证明 6 ≤ factorialAux_3 d。 -/ private lemma unfoldFactorialLe (d : ℕ) : 6 ≤ factorialAux_3 d := by
  unfold factorialAux_3
  have h : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  exact h.trans (Nat.le_self_pow (by norm_num) _)
/-- 证明 16 * d ^ 2 ≤ factorialAux_3 d。 -/ private lemma powBoundAux_191 (d : ℕ) : 16 * d ^ 2 ≤ factorialAux_3 d := by
  unfold factorialAux_3
  have h1 : d ≤ (d + 3).factorial := le_trans (by omega) (Nat.self_le_factorial _)
  have h2 : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have h3 : 16 ≤ (d + 3).factorial ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  calc 16 * d ^ 2 ≤ (d + 3).factorial ^ 4 * (d + 3).factorial ^ 2 :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left h1 2)
    _ = (d + 3).factorial ^ 6 := by ring
/-- 估计 factorialAux_3 d 的上界。 -/ private lemma powBoundAux_334 (d : ℕ) : factorialAux_3 d ≤ 2 ^ (6 * ((d + 3) * (d + 3))) := by
  unfold factorialAux_3
  have h : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) :=
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ ((d + 3) * (d + 3)) := by rw [← pow_mul]
  calc (d + 3).factorial ^ 6 ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul, mul_comm]
/-- 证明给定的阶乘界。 -/ private lemma powBoundAux_799 (d L : ℕ) :
    4 * (factorialAux_3 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1) ≤ 2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) := by
  have hC : factorialAux_3 d + 1 ≤ 2 ^ (6 * ((d + 3) * (d + 3)) + 1) := by
    have := powBoundAux_334 d
    have h1 : 1 ≤ 2 ^ (6 * ((d + 3) * (d + 3))) := Nat.one_le_two_pow
    have h2 : 2 ^ (6 * ((d + 3) * (d + 3)) + 1) = 2 ^ (6 * ((d + 3) * (d + 3))) * 2 := pow_succ _ _
    omega
  have hP : 2 ≤ 2 ^ 2 ^ L := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hb : (2 ^ 2 ^ L + 2) ^ 3 + 1 ≤ 2 ^ (3 * 2 ^ L + 4) := by
    have h1 : 2 ^ 2 ^ L + 2 ≤ 2 ^ (2 ^ L + 1) := by
      have h5 : 2 ^ (2 ^ L + 1) = 2 ^ 2 ^ L * 2 := pow_succ _ _
      omega
    have h2 : (2 ^ 2 ^ L + 2) ^ 3 ≤ 2 ^ (3 * 2 ^ L + 3) := by
      calc (2 ^ 2 ^ L + 2) ^ 3 ≤ (2 ^ (2 ^ L + 1)) ^ 3 := Nat.pow_le_pow_left h1 3
        _ = 2 ^ (3 * 2 ^ L + 3) := by rw [← pow_mul]; ring_nf
    have h3 : 1 ≤ 2 ^ (3 * 2 ^ L + 3) := Nat.one_le_two_pow
    have h4 : 2 ^ (3 * 2 ^ L + 4) = 2 ^ (3 * 2 ^ L + 3) * 2 := pow_succ _ _
    omega
  calc 4 * (factorialAux_3 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)
      ≤ 2 ^ 2 * 2 ^ (6 * ((d + 3) * (d + 3)) + 1) * 2 ^ (3 * 2 ^ L + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hC) hb
    _ = 2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) := by rw [← pow_add, ← pow_add]; ring_nf
/-- 以 2 ^ (L + 8 * (d + 3)) 作为左端的上界。 -/ private lemma powBoundAux_297 (d L : ℕ) : 6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7 ≤ 2 ^ (L + 8 * (d + 3)) := by
  have hu : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul hu.le hu.le
  have h8Aux : 2 ^ (2 * (d + 3) + 4) ≤ 2 ^ (8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have exp148 : 6 * ((d + 3) * (d + 3)) + 10 ≤ 2 ^ (8 * (d + 3)) := by
    have h1 : 1 ≤ 2 ^ (2 * (d + 3)) := Nat.one_le_two_pow
    rw [pow_add] at h8Aux; omega
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [pow_add]; nlinarith
/-- 证明所列各项阶乘条件。 -/ private lemma addBound_61 (d n L : ℕ) :
    L + 8 * (d + 3) + 4 * d + 4 ≤ factorialAux_18 d n L ∧ 4 * (n + 2) * factorialAux_3 d ≤ factorialAux_18 d n L := by
  have hC := unfoldFactorialLe d
  unfold factorialAux_18 arithmeticOne_2
  have hA : factorialAux_3 d ≤ (factorialAux_3 d ^ 3 + 1) ^ 3 :=
    calc factorialAux_3 d ≤ factorialAux_3 d ^ 3 := Nat.le_self_pow (by norm_num) _
      _ ≤ factorialAux_3 d ^ 3 + 1 := Nat.le_succ _
      _ ≤ (factorialAux_3 d ^ 3 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hA1 : 1 ≤ (factorialAux_3 d ^ 3 + 1) ^ 3 := le_trans (by omega) hA
  constructor
  · calc L + 8 * (d + 3) + 4 * d + 4 ≤ 10 ^ 12 * 1 * 1 * (L + 8 * (d + 3) + 1) := by omega
      _ ≤ 10 ^ 12 * (factorialAux_3 d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1)   := by
        gcongr; omega
  · calc 4 * (n + 2) * factorialAux_3 d ≤ 10 ^ 12 * factorialAux_3 d * (2 * (n + 2)) * 1 := by
          nlinarith [Nat.zero_le ((n + 2) * factorialAux_3 d)]
      _ ≤ 10 ^ 12 * (factorialAux_3 d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) := by
        gcongr; omega
/-- 证明 (m + 2) * (j + 1) ≤ (m + 2) ^ (j + 1)。 -/ private lemma addLePow_18 (m j : ℕ) : (m + 2) * (j + 1) ≤ (m + 2) ^ (j + 1) := by
  have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ j ≤ (m + 2) ^ j := Nat.pow_le_pow_left (by omega) j
  calc (m + 2) * (j + 1) ≤ (m + 2) * (m + 2) ^ j := Nat.mul_le_mul_left _ (h1.trans h2)
    _ = (m + 2) ^ (j + 1) := by rw [pow_succ, mul_comm]
/-- 估计 4 * (C + 3 * b + 1) 的上界。 -/ private lemma addBound_308 {C b : ℕ} (hC : 2 ≤ C) : 4 * (C + 3 * b + 1) ≤ 4 * (C + 1) * (b + 1) := by
  have : 2 * b ≤ C * b := Nat.mul_le_mul_right b hC
  nlinarith
/-- 证明 2 * C ≤ C ^ 3。 -/ private lemma mulLePow_51 {C : ℕ} (hC : 2 ≤ C) : 2 * C ≤ C ^ 3 := by
  have : 2 * 1 ≤ C * C := Nat.mul_le_mul hC (by omega)
  nlinarith
/-- 证明多项式的次数及系数界。 -/ private lemma sizeAux_2 {σ : Type} {X b c : ℕ} (hX : 1 ≤ X) (hb : b ≤ c) {P : MvPolynomial σ ℤ}
    (h : MatDer X b P) : MatDer X c P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right hX hb)⟩
/-- 证明 intHt (H.coeff a) ≤ κ * Real.log X。 -/ private lemma coeffLeLog {σ : Type} (H : MvPolynomial σ ℤ) (a : σ →₀ ℕ) {X κ : ℕ} (hX : 1 ≤ X)
    (h : supportCoeff H ≤ X ^ κ) : intHt (H.coeff a) ≤ κ * Real.log X := by
  have h1 : (H.coeff a).natAbs ≤ supportCoeff H := by
    by_cases ha : a ∈ H.support
    · exact Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha
    · simp [notMem_support_iff.mp ha]
  have h2 : |((H.coeff a : ℤ) : ℝ)| ≤ (X : ℝ) ^ κ := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast h1.trans h
  have hX1 : (1 : ℝ) ≤ (X : ℝ) ^ κ := one_le_pow₀ (by exact_mod_cast hX)
  unfold intHt
  rw [← Real.log_pow]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hX1 h2)
/-- 证明 (a : ℝ) * l ≤ J。 -/ private lemma mulLeJ_5 {a T : ℕ} {l J : ℝ} (h : a ≤ T) (hl : 0 ≤ l) (hT : (T : ℝ) * l ≤ J) :
    (a : ℝ) * l ≤ J :=
  le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hl) hT
/-- 以 C ^ 3 * J 作为左端的上界。 -/ private lemma addLePow_38 {C D B J l : ℝ} (hC : 1 ≤ C) (hD0 : 0 ≤ D) (hD : 16 * D ≤ C) (hJA : 1 ≤ J)
    (hB : 4 * B * l ≤ J) : 2 * C * ((C + 1) * D * (J + 1) + B * l) ≤ C ^ 3 * J := by
  have hMulEqMulLeMulOfNonnegRight : (C + 1) * (J + 1) ≤ 4 * C * J := by nlinarith
  have h1 : (C + 1) * D * (J + 1) ≤ C * C * J / 4 :=
    calc (C + 1) * D * (J + 1) = D * ((C + 1) * (J + 1)) := by ring
      _ ≤ D * (4 * C * J) := mul_le_mul_of_nonneg_left hMulEqMulLeMulOfNonnegRight hD0
      _ = (16 * D) * (C * J) / 4 := by ring
      _ ≤ C * (C * J) / 4 := by gcongr
      _ = C * C * J / 4 := by ring
  have h2 : B * l ≤ J / 4 := by linarith
  have hC3 : C * J ≤ C ^ 3 * J := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    nlinarith
  calc 2 * C * ((C + 1) * D * (J + 1) + B * l) ≤ 2 * C * (C * C * J / 4 + J / 4) := by
        gcongr
    _ = C ^ 3 * J / 2 + C * J / 2 := by ring
    _ ≤ C ^ 3 * J := by linarith
/-- 证明 2 * (n + 2) * (C : ℝ) ≤ J ∧ 1 ≤ J。 -/ private lemma addBound_345 {J l : ℝ} {T n C : ℕ} (hC : 6 ≤ C) (hT : 4 * (n + 2) * C ≤ T)
    (hl : Real.log 2 ≤ l) (hJA : (T : ℝ) * l ≤ J) : 2 * (n + 2) * (C : ℝ) ≤ J ∧ 1 ≤ J := by
  have hLog3 := Real.log_two_gt_d9
  have h1 : (4 * (n + 2) * C : ℝ) ≤ T := by exact_mod_cast hT
  have h2 : (T : ℝ) * (1 / 2) ≤ T * l := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have zModCastHom_3 : (2 : ℝ) * 2 * 6 ≤ 2 * (n + 2) * C := mul_le_mul (by linarith) hC' (by norm_num) (by positivity)
  constructor <;> linarith
/-- 估计 J / ((2 * (n + 2) : ℕ) : ℝ) 的上界。 -/ private lemma subBound_2 {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (hJ0Aux : 0 ≤ J) (hvAux : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have hA0Aux : 0 ≤ A := le_trans (div_nonneg hJ0Aux (by positivity)) hvAux
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left hA0Aux hs1
  have hExpBd9 : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have hCLeSetoidSmul : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith
/-- 证明 ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J。 -/ private lemma sumLePow_13 {ι : Type} [Fintype ι] (h : ι → ℝ) {C B T d : ℕ} {J l : ℝ}
    (htermA : ∀ i, h i ≤ ((C + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l)
    (hcard : Fintype.card ι ≤ 2 * C) (hC : 1 ≤ C) (hD : 16 * d ^ 2 ≤ C) (hJA : 1 ≤ J) (hl : 0 ≤ l)
    (hMulLeT_2 : 4 * B ≤ T) (hT : (T : ℝ) * l ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have hM0Aux : 0 ≤ ((C + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have hcardA : (Fintype.card ι : ℝ) ≤ 2 * (C : ℝ) := by exact_mod_cast hcard
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hB : ((4 * B : ℕ) : ℝ) * l ≤ J := mulLeJ_5 hMulLeT_2 hl hT
  push_cast at hB ⊢
  calc ∑ i, h i ≤ ∑ _i : ι, (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) :=
        Finset.sum_le_sum fun i _ => by have := htermA i; push_cast at this; exact this
    _ = (Fintype.card ι : ℝ) * (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) := by
        push_cast at hM0Aux
        exact mul_le_mul_of_nonneg_right hcardA hM0Aux
    _ ≤ (C : ℝ) ^ 3 * J := addLePow_38 hC' (by positivity) hD' hJA (by linarith)
/-- 证明 (m : ℝ) * c ≤ J。 -/ private lemma mulLeJ_4 {m κ T : ℕ} {c l J : ℝ} (h1 : c ≤ κ * l) (hMulLeT : m * κ ≤ T) (hl : 0 ≤ l)
    (hT : (T : ℝ) * l ≤ J) : (m : ℝ) * c ≤ J :=
  calc (m : ℝ) * c ≤ m * (κ * l) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = ((m * κ : ℕ) : ℝ) * l := by push_cast; ring
    _ ≤ J := mulLeJ_5 hMulLeT hl hT
/-- 证明关于有限和的条件。 -/ private lemma sumEq_324 {X b s r d : ℕ} {a : Fin d → ℚ} (S : MvPIsLeft X b s r a) (p q : Fin s ⊕ Fin r) :
    ∑ l, (S.left p l : ℚ) * S.right l q = if p = q then 1 else 0 := by
  have := congrFun (congrFun S.inv.1 p) q
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  split_ifs at this ⊢ <;> exact_mod_cast this
/-- 证明关于有限和的条件。 -/ private lemma inlEq_68 {X b s r d : ℕ} {a : Fin d → ℚ} (S : MvPIsLeft X b s r a)
    (w : Fin s → Fin r → ℚ) (c j : Fin s) :
    ∑ l, inlInr_33 S w c l * (S.left (.inl j) l : ℚ) = if c = j then 1 else 0 := by
  have e : ∀ l, inlInr_33 S w c l * (S.left (.inl j) l : ℚ) =
      (S.left (.inl j) l : ℚ) * S.right l (.inl c) +
        ∑ i, w c i / S.scale * ((S.left (.inl j) l : ℚ) * S.right l (.inr i)) := by
    intro l
    unfold inlInr_33
    rw [add_mul, Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [e, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sumEq_324]
  simp only [reduceCtorEq, ite_false, mul_zero, Finset.sum_const_zero, add_zero, Sum.inl.injEq]
  exact if_congr eq_comm rfl rfl
/-- 证明向量族的线性无关性。 -/ private lemma linearIndependentMatrix {X b s r d : ℕ} {a : Fin d → ℚ} (S : MvPIsLeft X b s r a)
    (w : Fin s → Fin r → ℚ) : LinearIndependent ℚ (Matrix.of (inlInr_33 S w)).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 : ∀ l, ∑ c, g c * inlInr_33 S w c l = 0 := by
    intro l
    have := congrFun hg l
    simpa [Matrix.row, Finset.sum_apply] using this
  calc g j = ∑ c, g c * (if c = j then 1 else 0) := by simp
    _ = ∑ c, g c * ∑ l, inlInr_33 S w c l * (S.left (.inl j) l : ℚ) := by
        simp_rw [inlEq_68]
    _ = ∑ l, (∑ c, g c * inlInr_33 S w c l) * (S.left (.inl j) l : ℚ) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; simp_rw [mul_assoc]
    _ = 0 := by simp [h0]
/-- 证明条件 LiftCond。 -/ theorem subAux_40 : LiftCond := by
  intro ext4 supportCoeff_37 factorialAux_190 hInfLeLeftEq hGLeMul withTopAux_4 htraceAux d n L m X s r F _ _ x₀ S hd hx0 hx1 hsr hs hX hL hContradiction hLogLeAbcStatement
  have toAffineAux_5 := unfoldFactorialLe d
  have carrierAux_16 := powBoundAux_191 d
  have hbase := powBoundAux_799 d L
  have hexpAux := powBoundAux_297 d L
  obtain ⟨hAddBound_54, hHsl⟩ := addBound_61 d n L
  have hX1 : 1 ≤ X := by omega
  have algebraMapAux_150 : d ≤ 2 ^ 2 ^ L :=
    calc d ≤ L := by omega
      _ ≤ 2 ^ L := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ 2 ^ L := Nat.lt_two_pow_self.le
  have hdb : d ≤ (2 ^ 2 ^ L + 2) ^ 3 := algebraMapAux_150.trans (le_trans (Nat.le_add_right _ 2) (Nat.le_self_pow (by norm_num) _))
  have hOneBd3 : 1 ≤ 2 ^ 2 ^ factorialAux_18 d n L := Nat.one_le_two_pow
  have hValueNonneg_22 : (4 * (factorialAux_3 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1) ≤ 2 ^ 2 ^ factorialAux_18 d n L :=
    calc (4 * (factorialAux_3 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1)
        ≤ (2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7)) ^ 16 ^ (d + 1) := Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) * 2 ^ (4 * (d + 1))) := by
        rw [← pow_mul, pow_mul 2 4]; norm_num
      _ ≤ 2 ^ (2 ^ (L + 8 * (d + 3)) * 2 ^ (4 * (d + 1))) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hexpAux)
      _ = 2 ^ 2 ^ (L + 8 * (d + 3) + 4 * (d + 1)) := by rw [← pow_add]
      _ ≤ 2 ^ 2 ^ factorialAux_18 d n L :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hAlgIndependentEqRestrict_2 : (m + 2) * 2 ^ 2 ^ factorialAux_18 d n L ≤ (m + 2) ^ 2 ^ 2 ^ factorialAux_18 d n L := by
    have := addLePow_18 m (2 ^ 2 ^ factorialAux_18 d n L - 1)
    rwa [Nat.sub_add_cancel hOneBd3] at this
  have cofNorm : m * (4 * (factorialAux_3 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1) ≤
      (m + 2) ^ 2 ^ 2 ^ factorialAux_18 d n L :=
    le_trans (Nat.mul_le_mul (Nat.le_add_right m 2) hValueNonneg_22) hAlgIndependentEqRestrict_2
  have hMulLeOne_3 : 2 ^ 2 ^ factorialAux_18 d n L ≤ (m + 2) ^ 2 ^ 2 ^ factorialAux_18 d n L :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega)) hAlgIndependentEqRestrict_2
  have hT2Impl : 4 * (n + 2) * factorialAux_3 d ≤ (m + 2) ^ 2 ^ 2 ^ factorialAux_18 d n L :=
    le_trans (le_trans hHsl (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)) hMulLeOne_3
  have coefficientNormMvPolynomial : 4 * (factorialAux_3 d + 3 * (2 ^ 2 ^ L + 2) ^ 3 + 1) ≤ (m + 2) ^ 2 ^ 2 ^ factorialAux_18 d n L := by
    refine le_trans ?_ (le_trans (Nat.le_self_pow (by positivity) _) (hValueNonneg_22.trans hMulLeOne_3))
    exact addBound_308 (by omega)
  have hSumNeZero : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
  have hLogEqLogLeLog_10 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hJ0Aux : 0 ≤ AbcStatement.ht x₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) hSumNeZero) hLogLeAbcStatement
  obtain ⟨hJC, hJ1⟩ := addBound_345 toAffineAux_5 hT2Impl hLogEqLogLeLog_10 hLogLeAbcStatement
  by_cases hz : ∃ i, S.imEqLm i = 0
  · obtain ⟨i, hi⟩ := hz
    refine ⟨MvPolynomial.X i, X_ne_zero i, ⟨by rw [totalDegree_X]; exact hOneBd3, fun a => ?_⟩, by simp [hi]⟩
    rw [coeff_X]
    split_ifs <;> simp [intHt, hJ0Aux]
  simp only [not_exists] at hz
  obtain ⟨S', hcoords, hAevalGtElim_2⟩ := ext4 X (2 ^ 2 ^ L) s r d (lmulCharpoly d x₀) S hX (by omega)
  set w : Fin s → Fin r → ℚ := fun c i =>
    -((S'.eqn i).sum fun k P => aeval S'.imEqLm (pderiv c P) * mvPolyIteratedPreimage S' i ^ k) /
      (S'.eqn i).derivative.eval₂ (aeval S'.imEqLm).toRingHom (mvPolyIteratedPreimage S' i) with hw
  have pullAux_25 : LocLocalTensorTensorData S' w := fun i => ⟨hAevalGtElim_2 i, fun c => by
    simp only [hw]
    rw [mul_div_assoc', mul_neg, neg_div, mul_div_cancel_left₀ _ (hAevalGtElim_2 i), neg_add_cancel]⟩
  obtain ⟨N, ξ, hN, hξ, hSphereMem⟩ := withTopAux_4 d
  rcases supportCoeff_37 X _ (factorialAux_3 d) s r d N (lmulCharpoly d x₀) S' w ξ hX hsr hdb pullAux_25 hξ with hrel | hHeightOneSpectrumAsIdeal
  ·
    obtain ⟨H, hH0, ⟨coeffAux_60, hOneLeTwoPow⟩, hHt⟩ := hrel
    rw [← hcoords]
    refine ⟨H, hH0, ⟨coeffAux_60.trans hValueNonneg_22, fun a => ?_⟩, hHt⟩
    exact mulLeJ_4 (coeffLeLog H a hX1 hOneLeTwoPow) cofNorm hSumNeZero hLogLeAbcStatement
  ·
    have hG := hSphereMem F x₀ s (Matrix.of (inlInr_33 S' w)) hd hx0 hx1
      (linearIndependentMatrix S' w) hHeightOneSpectrumAsIdeal
    have hnz : ∀ i, S'.imEqLm i ≠ 0 := by rw [hcoords]; exact hz
    obtain ⟨r', ρ, x, V, f, hr', hSqrtEqSqrtNonneg_5, hρ, hjacImpl, hx, htan, hHr_2, hxf, hxP⟩ :=
      factorialAux_190 X _ (factorialAux_3 d) s r d N (lmulCharpoly d x₀) S' w ξ hX hsr hdb pullAux_25 hξ hnz
    have hle : AbcStatement.ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤
        s * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) - factorialAux_3 d :=
      subBound_2 hs hJ0Aux hContradiction hJC
    have hG' : FinitePlaceInfinitePlaceCond x V (AbcStatement.ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
      refine hGLeMul (Fin s) _ (Fin s ⊕ Fin r') f x V _ _ hle ?_
      have e1 : x ∘ f = fun i : {i // aeval (lmulCharpoly d x₀) (ξ i) ≠ 0} => aeval (lmulCharpoly d x₀) (ξ i) :=
        funext fun i => (hxf i).1
      have e2 : V.submatrix id f = Matrix.of fun b (i : {i // aeval (lmulCharpoly d x₀) (ξ i) ≠ 0}) =>
          ∑ l, aeval (lmulCharpoly d x₀) (pderiv l (ξ i)) * Matrix.of (inlInr_33 S' w) b l := by
        ext b i
        simp [Matrix.submatrix_apply, (hxf i).2 b]
      rw [e1, e2]
      exact hG
    have htermA : ∀ l, Height.logHeight₁ (x l) ≤
        ((factorialAux_3 d + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (AbcStatement.ht x₀ + 1) +
          ((factorialAux_3 d + 3 * (2 ^ 2 ^ L + 2) ^ 3 + 1 : ℕ) : ℝ) * Real.log X := by
      intro l
      obtain ⟨P, hNatDegreeLeN, hPl, hPx⟩ := hxP l
      rw [hPx]
      exact hInfLeLeftEq X _ _ d F x₀ P hd hX hNatDegreeLeN hPl
    have hcard : Fintype.card (Fin s ⊕ Fin r') ≤ 2 * factorialAux_3 d := by
      have : 16 * d ≤ 16 * d ^ 2 := Nat.mul_le_mul_left 16 (Nat.le_self_pow two_ne_zero d)
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    have hsum := sumLePow_13 (fun l => Height.logHeight₁ (x l)) htermA hcard (by omega) carrierAux_16 hJ1 hSumNeZero coefficientNormMvPolynomial hLogLeAbcStatement
    have hk : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) :=
      calc 2 * (n + 2) ≤ 2 * 2 ^ (n + 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = 2 ^ (n + 3) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsK : s + r' ≤ factorialAux_3 d ^ 3 := by
      have : 2 * factorialAux_3 d ≤ factorialAux_3 d ^ 3 := mulLePow_51 (by omega)
      have h2 : s + r' ≤ 2 * factorialAux_3 d := by simpa using hcard
      omega
    have hLamBd4 : ∀ i, MatDer X (2 ^ 2 ^ (L + 8 * (d + 3))) (ρ i) ∧ aeval x (ρ i) = 0 := fun i =>
      ⟨sizeAux_2 hX1 (hbase.trans (Nat.pow_le_pow_right (by norm_num) hexpAux)) (hρ i).1, (hρ i).2⟩
    have hrel := htraceAux (factorialAux_3 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) m (by omega) hk s r' X ρ x V
      (AbcStatement.ht x₀) hs hr' hsK hX hLamBd4 hjacImpl hx htan hLogLeAbcStatement hsum hG'
    have e : (fun i => x (.inl i)) = S.imEqLm := funext fun i => (hHr_2 i).trans (congrFun hcoords i)
    rw [e] at hrel
    exact hrel
end Arithmetic.One
end
end

/- P.M73270 -/
section
noncomputable section
namespace Arithmetic.One
open MvPolynomial Arithmetic.submoduleMatrix.NumberFieldSide
open scoped Matrix
namespace PolyMvPolyCond_13
variable {R : Type} [CommRing R]
/-- 按构造子分别给出 polynomialAux_62 的值。 -/ def polynomialAux_62 (G : Polynomial R) : ℕ → Polynomial R
  | 0 => 1
  | m + 1 => Polynomial.X * polynomialAux_62 G m - Polynomial.C ((polynomialAux_62 G m).coeff (G.natDegree - 1)) * G
/-- 归纳得 (polynomialAux_62 G m).eval₂ φ y = y ^ m。 -/ theorem polynomialEqPow_3 {A : Type} [CommRing A] (φ : R →+* A) (G : Polynomial R) (y : A)
    (hy : G.eval₂ φ y = 0) (m : ℕ) : (polynomialAux_62 G m).eval₂ φ y = y ^ m := by
  induction m with
  | zero => simp [polynomialAux_62]
  | succ m ih =>
    simp [polynomialAux_62, Polynomial.eval₂_sub, Polynomial.eval₂_mul, ih, hy, pow_succ, mul_comm]
/-- 估计 (polynomialAux_62 G m).natDegree 的上界。 -/ theorem polynomialLtNatDegree {G : Polynomial R} (hG : G.Monic) (h0 : 0 < G.natDegree) (m : ℕ) :
    (polynomialAux_62 G m).natDegree < G.natDegree := by
  induction m with
  | zero => simpa [polynomialAux_62] using h0
  | succ m ih =>
    have key : ∀ N, G.natDegree - 1 < N → (polynomialAux_62 G (m + 1)).coeff N = 0 := by
      intro N hN
      obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      simp only [polynomialAux_62, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      rcases Nat.lt_or_ge G.natDegree (N + 1) with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt h]
        ring
      · have hN : N = G.natDegree - 1 := by omega
        have hN1 : N + 1 = G.natDegree := by omega
        rw [hN1, hG.coeff_natDegree, hN]
        ring
    have := (Polynomial.natDegree_le_iff_coeff_eq_zero).mpr key
    omega
/-- 归纳得所列各项总次数条件。 -/ theorem polynomialLeSupportCoeff {σ : Type} {X b : ℕ} {G : Polynomial (MvPolynomial σ ℤ)}
    (hG : ∀ k, MatDer X b (G.coeff k)) (m k : ℕ) :
    ((polynomialAux_62 G m).coeff k).totalDegree ≤ m * b ∧ supportCoeff ((polynomialAux_62 G m).coeff k) ≤ (1 + X ^ b) ^ m := by
  induction m generalizing k with
  | zero =>
    rw [polynomialAux_62, Polynomial.coeff_one]
    split_ifs
    · exact ⟨by simp, by simp [supportCoeffEqOne]⟩
    · exact ⟨by simp, by simp [supportCoeffEqZero]⟩
  | succ m ih =>
    set q := polynomialAux_62 G m
    have ha : ((Polynomial.X * q).coeff k).totalDegree ≤ m * b ∧
        supportCoeff ((Polynomial.X * q).coeff k) ≤ (1 + X ^ b) ^ m := by
      cases k with
      | zero => exact ⟨by simp, by simp [supportCoeffEqZero]⟩
      | succ k => rw [Polynomial.coeff_X_mul]; exact ih k
    have hc := ih (G.natDegree - 1)
    simp only [polynomialAux_62, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), ?_⟩
    · exact ha.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · refine (totalDegree_mul _ _).trans ?_
      have := (hG k).1
      nlinarith [hc.1]
    · rw [sub_eq_add_neg]
      refine (supportCoeffBound_3 _ _).trans ?_
      rw [supportCoeffEq]
      refine (Nat.add_le_add ha.2 ((supportCoeffBound_2 _ _).trans (Nat.mul_le_mul hc.2 (hG k).2))).trans ?_
      rw [pow_succ]
      nlinarith
variable {s r : ℕ}
/-- 化简左端为 q.eval₂ φ y。 -/ theorem coeffEqEval_6 {C A : Type} [CommRing C] [CommRing A] (φ : C →+* A) {q : Polynomial C} {n : ℕ}
    (hq : q.natDegree < n) (y : A) : ∑ j : Fin n, φ (q.coeff j) * y ^ (j : ℕ) = q.eval₂ φ y := by
  rw [Polynomial.eval₂_eq_sum_range' φ hq, Fin.sum_univ_eq_sum_range (fun j => φ (q.coeff j) * y ^ j) n]
/-- 用次数定义 Index。 -/ abbrev Index (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)) : Type := (i : Fin r) → Fin (G i).natDegree
/-- 用系数定义 matrixAdjoinRoot。 -/ def matrixAdjoinRoot (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)) (P : MvPolynomial (Fin s ⊕ Fin r) ℤ) :
    Matrix (Index G) (Index G) (MvPolynomial (Fin s) ℤ) := fun k k' =>
  ∑ f ∈ P.support, C (P.coeff f) * (∏ j, X j ^ f (Sum.inl j)) *
    ∏ i, (polynomialAux_62 (G i) (f (Sum.inr i) + k i)).coeff (k' i)
/-- 给出 aeval (Sum.elim t y) P 的等价表达式。 -/ theorem aevalEqSupport_4 {A : Type} [CommRing A] (P : MvPolynomial (Fin s ⊕ Fin r) ℤ) (t : Fin s → A)
    (y : Fin r → A) : aeval (Sum.elim t y) P = ∑ f ∈ P.support,
      aeval t (C (P.coeff f) * ∏ j, X j ^ f (Sum.inl j)) * ∏ i, y i ^ f (Sum.inr i) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp [map_prod, mul_assoc]
/-- 逐点证明含添根扩张的等式。 -/ theorem aevalEq_255 {A : Type} [CommRing A] (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
    (P : MvPolynomial (Fin s ⊕ Fin r) ℤ) (hG : ∀ i, (G i).Monic) (h0 : ∀ i, 0 < (G i).natDegree)
    (t : Fin s → A) (y : Fin r → A) (hy : ∀ i, (G i).eval₂ (aeval t).toRingHom (y i) = 0) :
    (matrixAdjoinRoot G P).map (aeval t).toRingHom *ᵥ (fun k : Index G => ∏ i, y i ^ (k i : ℕ)) =
      aeval (Sum.elim t y) P • (fun k : Index G => ∏ i, y i ^ (k i : ℕ)) := by
  funext k
  have hsum : ∀ (f : Fin s ⊕ Fin r →₀ ℕ) (i : Fin r), ∑ j : Fin (G i).natDegree,
      (aeval t).toRingHom ((polynomialAux_62 (G i) (f (Sum.inr i) + k i)).coeff j) * y i ^ (j : ℕ) =
        y i ^ (f (Sum.inr i) + k i) := fun f i => by
    rw [coeffEqEval_6 _ (polynomialLtNatDegree (hG i) (h0 i) _), polynomialEqPow_3 _ _ _ (hy i)]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, matrixAdjoinRoot]
  rw [aevalEqSupport_4, Finset.sum_mul]
  simp_rw [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  calc ∑ k' : Index G, (aeval t).toRingHom (C (P.coeff f) * (∏ j, X j ^ f (Sum.inl j)) *
          ∏ i, (polynomialAux_62 (G i) (f (Sum.inr i) + k i)).coeff (k' i)) * ∏ i, y i ^ (k' i : ℕ)
      = aeval t (C (P.coeff f) * ∏ j, X j ^ f (Sum.inl j)) * ∑ k' : Index G, ∏ i,
          ((aeval t).toRingHom ((polynomialAux_62 (G i) (f (Sum.inr i) + k i)).coeff (k' i)) * y i ^ (k' i : ℕ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Finset.prod_mul_distrib, map_mul, map_prod]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        ring
    _ = aeval t (C (P.coeff f) * ∏ j, X j ^ f (Sum.inl j)) * ∏ i, y i ^ (f (Sum.inr i) + k i) := by
        simp_rw [← hsum]
        rw [Fintype.prod_sum]
    _ = _ := by simp only [pow_add, Finset.prod_mul_distrib]; ring
/-- 给出 Polynomial.aeval M Q *ᵥ v 的等价表达式。 -/ theorem polynomialEqEval_14 {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] (M : Matrix ι ι A)
    (v : ι → A) (p : A) (h : M *ᵥ v = p • v) (Q : Polynomial A) :
    Polynomial.aeval M Q *ᵥ v = Q.eval p • v := by
  have hpowA : ∀ n : ℕ, (M ^ n) *ᵥ v = p ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  induction Q using Polynomial.induction_on' with
  | add Q Q' hQ hQ' => simp [Matrix.add_mulVec, hQ, hQ', add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, Matrix.smul_mulVec, hpowA, smul_smul]
/-- 化简左端为 0。 -/ theorem charpolyEqZero {A : Type} [CommRing A] (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
    (P : MvPolynomial (Fin s ⊕ Fin r) ℤ) (hG : ∀ i, (G i).Monic) (t : Fin s → A) (y : Fin r → A)
    (hy : ∀ i, (G i).eval₂ (aeval t).toRingHom (y i) = 0) :
    (matrixAdjoinRoot G P).charpoly.eval₂ (aeval t).toRingHom (aeval (Sum.elim t y) P) = 0 := by
  by_cases h0 : ∀ i, 0 < (G i).natDegree
  · have h := polynomialEqEval_14 _ _ _ (aevalEq_255 G P hG h0 t y hy)
      ((matrixAdjoinRoot G P).charpoly.map (aeval t).toRingHom)
    have hc : Polynomial.aeval ((matrixAdjoinRoot G P).map (aeval t).toRingHom)
        ((matrixAdjoinRoot G P).charpoly.map (aeval t).toRingHom) = 0 := by
      rw [← Matrix.charpoly_map]
      exact Matrix.aeval_self_charpoly _
    rw [hc, Matrix.zero_mulVec] at h
    have h' := congrFun h (fun i => ⟨0, h0 i⟩)
    rw [Pi.smul_apply, smul_eq_mul, Polynomial.eval_map] at h'
    simpa using h'.symm
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    have h1 : G i = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hG i) (Nat.le_zero.mp hi)
    have h2 := hy i
    rw [h1, Polynomial.eval₂_one] at h2
    have := subsingleton_of_zero_eq_one h2.symm
    exact Subsingleton.elim _ _
/-- 证明所列各项总次数条件。 -/ theorem totalDegreeEq_7 {σ : Type} (u : ℤˣ) (x : MvPolynomial σ ℤ) :
    (u • x).totalDegree = x.totalDegree ∧ supportCoeff (u • x) = supportCoeff x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [Units.smul_def, totalDegree_neg, supportCoeffEq]
/-- 归纳得所列各项总次数条件。 -/ theorem charmatrixLeCard {σ ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial σ ℤ))
    {D L : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ D ∧ supportCoeff (M i j) ≤ L) (τ : Equiv.Perm ι) (S : Finset ι)
    (k : ℕ) : ((∏ i ∈ S, M.charmatrix (τ i) i).coeff k).totalDegree ≤ S.card * D ∧
      supportCoeff ((∏ i ∈ S, M.charmatrix (τ i) i).coeff k) ≤ (L + 1) ^ S.card := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs
    · exact ⟨by simp, by simp [supportCoeffEqOne]⟩
    · exact ⟨by simp, by simp [supportCoeffEqZero]⟩
  | insert a S ha ih =>
    set q := ∏ i ∈ S, M.charmatrix (τ i) i
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Matrix.charmatrix_apply, sub_mul,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hd : ((Matrix.diagonal (fun _ : ι => (Polynomial.X : Polynomial (MvPolynomial σ ℤ))) (τ a) a * q).coeff
        k).totalDegree ≤ S.card * D ∧
        supportCoeff ((Matrix.diagonal (fun _ : ι => (Polynomial.X : Polynomial (MvPolynomial σ ℤ))) (τ a) a * q).coeff
          k) ≤ (L + 1) ^ S.card := by
      rw [Matrix.diagonal_apply]
      split_ifs
      · cases k with
        | zero => exact ⟨by simp, by simp [supportCoeffEqZero]⟩
        | succ k => rw [Polynomial.coeff_X_mul]; exact ih k
      · exact ⟨by simp, by simp [supportCoeffEqZero]⟩
    refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), ?_⟩
    · exact hd.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · refine (totalDegree_mul _ _).trans ?_
      have := (hM (τ a) a).1
      have := (ih k).1
      nlinarith
    · rw [sub_eq_add_neg]
      refine (supportCoeffBound_3 _ _).trans ?_
      rw [supportCoeffEq]
      refine (Nat.add_le_add hd.2 ((supportCoeffBound_2 _ _).trans
        (Nat.mul_le_mul (hM (τ a) a).2 (ih k).2))).trans ?_
      rw [pow_succ]
      nlinarith
/-- 证明所列各项特征多项式条件。 -/ theorem charpolyLeCard {σ ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial σ ℤ))
    {D L : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ D ∧ supportCoeff (M i j) ≤ L) (k : ℕ) :
    (M.charpoly.coeff k).totalDegree ≤ Fintype.card ι * D ∧
      supportCoeff (M.charpoly.coeff k) ≤ (Fintype.card ι).factorial * (L + 1) ^ Fintype.card ι := by
  rw [Matrix.charpoly, Matrix.det_apply, Polynomial.finsetSum_coeff]
  have h := fun τ : Equiv.Perm ι => charmatrixLeCard M hM τ Finset.univ k
  simp only [Finset.card_univ] at h
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun τ _ => ?_), ?_⟩
  · rw [Polynomial.coeff_smul, (totalDegreeEq_7 _ _).1]
    exact (h τ).1
  · refine (supportCoeffBound _ _).trans ?_
    calc ∑ τ : Equiv.Perm ι, supportCoeff ((Equiv.Perm.sign τ • ∏ i, M.charmatrix (τ i) i).coeff k)
        ≤ ∑ sumLeSum : Equiv.Perm ι, (L + 1) ^ Fintype.card ι := Finset.sum_le_sum fun τ _ => by
          rw [Polynomial.coeff_smul, (totalDegreeEq_7 _ _).2]
          exact (h τ).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]
/-- 以 1 作为系数大小的上界。 -/ theorem supportCoeffLeOne_7 {σ : Type} [Fintype σ] (e : σ → ℕ) :
    supportCoeff (∏ j, (X j : MvPolynomial σ ℤ) ^ e j) ≤ 1 := by
  refine (supportCoeffBound_5 _ _).trans (Finset.prod_le_one fun j _ => ?_)
  rw [X_pow_eq_monomial, supportCoeffLeNatAbs]
  simp
/-- 证明所列各项添根扩张条件。 -/ theorem totalDegreeLeSupportCoeff_3 {N b : ℕ} (hX : 2 ≤ N) (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
    (P : MvPolynomial (Fin s ⊕ Fin r) ℤ) (hG : ∀ i, NatDegreeCoeffCond N b (G i)) (hP : MatDer N b P)
    (k k' : Index G) : (matrixAdjoinRoot G P k k').totalDegree ≤ 2 * (r + 1) * (b + 1) ^ 2 ∧
      supportCoeff (matrixAdjoinRoot G P k k') ≤ N ^ (2 * (r + 1) * (b + 1) ^ 2) := by
  have hdegAux : ∀ f ∈ P.support, ∑ j, f (Sum.inl j) + ∑ i, f (Sum.inr i) ≤ b := by
    intro f hf
    have := le_totalDegree hf
    rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type] at this
    exact this.trans hP.1
  have eqnsAux_3 : 1 + N ^ b ≤ N ^ (b + 1) := by
    have : 1 ≤ N ^ b := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  have hq : ∀ f ∈ P.support, ∀ i, ((polynomialAux_62 (G i) (f (Sum.inr i) + k i)).coeff (k' i)).totalDegree ≤ 2 * b * b ∧
      supportCoeff ((polynomialAux_62 (G i) (f (Sum.inr i) + k i)).coeff (k' i)) ≤ N ^ (2 * b * (b + 1)) := by
    intro f hf i
    have hm : f (Sum.inr i) + k i ≤ 2 * b := by
      have h1 : f (Sum.inr i) ≤ ∑ i, f (Sum.inr i) :=
        Finset.single_le_sum (f := fun i => f (Sum.inr i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 := (k i).isLt
      have h3 := (hG i).1
      have h4 := hdegAux f hf
      omega
    have hb := polynomialLeSupportCoeff (hG i).2 (f (Sum.inr i) + k i) (k' i)
    refine ⟨hb.1.trans (Nat.mul_le_mul_right _ hm), hb.2.trans ?_⟩
    calc (1 + N ^ b) ^ (f (Sum.inr i) + k i) ≤ (N ^ (b + 1)) ^ (2 * b) :=
          (Nat.pow_le_pow_left eqnsAux_3 _).trans (Nat.pow_le_pow_right (by positivity) hm)
      _ = N ^ (2 * b * (b + 1)) := by rw [← pow_mul]; ring_nf
  have htermA : ∀ f ∈ P.support, (C (P.coeff f) * (∏ j, X j ^ f (Sum.inl j)) *
      ∏ i, (polynomialAux_62 (G i) (f (Sum.inr i) + k i)).coeff (k' i)).totalDegree ≤ b + r * (2 * b * b) ∧
      supportCoeff (C (P.coeff f) * (∏ j, X j ^ f (Sum.inl j)) *
      ∏ i, (polynomialAux_62 (G i) (f (Sum.inr i) + k i)).coeff (k' i)) ≤
        (P.coeff f).natAbs * N ^ (r * (2 * b * (b + 1))) := by
    intro f hf
    refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_), ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans ?_
      simp only [totalDegree_X_pow]
      have := hdegAux f hf
      omega
    · refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ i, ((polynomialAux_62 (G i) (f (Sum.inr i) + k i)).coeff (k' i)).totalDegree
          ≤ ∑ _i : Fin r, 2 * b * b := Finset.sum_le_sum fun i _ => (hq f hf i).1
        _ = r * (2 * b * b) := by simp
    · refine (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul ?_ ?_)
      · refine (supportCoeffBound_2 _ _).trans ?_
        rw [C_apply, supportCoeffLeNatAbs]
        simpa using Nat.mul_le_mul_left (P.coeff f).natAbs (supportCoeffLeOne_7 fun j => f (Sum.inl j))
      · refine (supportCoeffBound_5 _ _).trans ?_
        calc ∏ i, supportCoeff ((polynomialAux_62 (G i) (f (Sum.inr i) + k i)).coeff (k' i))
            ≤ ∏ _i : Fin r, N ^ (2 * b * (b + 1)) := Finset.prod_le_prod fun i _ => (hq f hf i).2
          _ = N ^ (r * (2 * b * (b + 1))) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← pow_mul, mul_comm]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun f hf => (htermA f hf).1.trans ?_), ?_⟩
  · nlinarith
  · refine (supportCoeffBound _ _).trans ?_
    calc ∑ f ∈ P.support, supportCoeff (C (P.coeff f) * (∏ j, X j ^ f (Sum.inl j)) *
          ∏ i, (polynomialAux_62 (G i) (f (Sum.inr i) + k i)).coeff (k' i))
        ≤ ∑ f ∈ P.support, (P.coeff f).natAbs * N ^ (r * (2 * b * (b + 1))) :=
          Finset.sum_le_sum fun f hf => (htermA f hf).2
      _ = supportCoeff P * N ^ (r * (2 * b * (b + 1))) := by rw [← Finset.sum_mul]; rfl
      _ ≤ N ^ b * N ^ (r * (2 * b * (b + 1))) := Nat.mul_le_mul_right _ hP.2
      _ ≤ N ^ (2 * (r + 1) * (b + 1) ^ 2) := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by omega) (by nlinarith)
/-- 证明 K ≤ (b + 2) ^ 16 ^ (r + 1) 等条件。 -/ theorem kLeFactorial_2 {N b r K : ℕ} (hN : 2 ≤ N) (hK : K ≤ b ^ r) :
    K ≤ (b + 2) ^ 16 ^ (r + 1) ∧ K * (2 * (r + 1) * (b + 1) ^ 2) ≤ (b + 2) ^ 16 ^ (r + 1) ∧
      K.factorial * (N ^ (2 * (r + 1) * (b + 1) ^ 2) + 1) ^ K ≤ N ^ (b + 2) ^ 16 ^ (r + 1) := by
  set E := 2 * (r + 1) * (b + 1) ^ 2 with hE
  set T := (b + 2) ^ (r + 3) with hT
  have hc : 2 ≤ b + 2 := by omega
  have hOneLeMul_2 : K ≤ T := hK.trans ((Nat.pow_le_pow_left (by omega) r).trans (Nat.pow_le_pow_right (by omega)
    (by omega)))
  have hIndepGt_2 : E ≤ T := by
    have hr : r < 2 ^ r := Nat.lt_two_pow_self
    have h1 : r + 1 ≤ (b + 2) ^ r := hr.trans_le (Nat.pow_le_pow_left hc r)
    have h2 : 2 * (b + 1) ^ 2 ≤ (b + 2) ^ 3 := by nlinarith
    calc E = (r + 1) * (2 * (b + 1) ^ 2) := by rw [hE]; ring
      _ ≤ (b + 2) ^ r * (b + 2) ^ 3 := Nat.mul_le_mul h1 h2
      _ = T := by rw [hT, ← pow_add]
  have h8Aux : 8 ≤ T := (Nat.pow_le_pow_left hc 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hTB : T ^ 3 ≤ (b + 2) ^ 16 ^ (r + 1) := by
    rw [hT, ← pow_mul]
    refine Nat.pow_le_pow_right (by omega) ?_
    have : r < 16 ^ r := Nat.lt_pow_self (by norm_num)
    rw [pow_succ]
    omega
  have coefficientNormMvPolynomial : T * T + (T + 1) * T ≤ T ^ 3 := by nlinarith
  have hN1 : 1 ≤ N := by omega
  refine ⟨hOneLeMul_2.trans (le_trans (by nlinarith) hTB), (Nat.mul_le_mul hOneLeMul_2 hIndepGt_2).trans (le_trans (by nlinarith) hTB), ?_⟩
  have hKN : K ≤ N ^ K := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hN K)
  have intermediateFieldAux_132 : N ^ E + 1 ≤ N ^ (E + 1) := by
    have : 1 ≤ N ^ E := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  calc K.factorial * (N ^ E + 1) ^ K ≤ (N ^ K) ^ K * (N ^ (E + 1)) ^ K :=
        Nat.mul_le_mul ((Nat.factorial_le_pow K).trans (Nat.pow_le_pow_left hKN K)) (Nat.pow_le_pow_left intermediateFieldAux_132 K)
    _ = N ^ (K * K + (E + 1) * K) := by rw [← pow_mul, ← pow_mul, ← pow_add]
    _ ≤ N ^ (b + 2) ^ 16 ^ (r + 1) := by
        refine Nat.pow_le_pow_right hN1 ?_
        have : K * K + (E + 1) * K ≤ T * T + (T + 1) * T :=
          Nat.add_le_add (Nat.mul_le_mul hOneLeMul_2 hOneLeMul_2) (Nat.mul_le_mul (by omega) hOneLeMul_2)
        omega
end PolyMvPolyCond_13
/-- 证明条件 PolyMvPolyCond_13。 -/ theorem charpolyMatrix : PolyMvPolyCond_13 := by
  intro X b s r G P hX hG hP
  refine ⟨(PolyMvPolyCond_13.matrixAdjoinRoot G P).charpoly, Matrix.charpoly_monic _, ?_,
    fun A _ t y hy => PolyMvPolyCond_13.charpolyEqZero G P (fun i => (hG i).1) t y hy⟩
  have hK : Fintype.card (PolyMvPolyCond_13.Index G) ≤ b ^ r := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    calc ∏ i, (G i).natDegree ≤ ∏ _i : Fin r, b := Finset.prod_le_prod fun i _ => (hG i).2.1
      _ = b ^ r := by simp
  obtain ⟨h1, h2, h3⟩ := PolyMvPolyCond_13.kLeFactorial_2 (N := X) hX hK
  have hc := PolyMvPolyCond_13.charpolyLeCard (PolyMvPolyCond_13.matrixAdjoinRoot G P)
    (PolyMvPolyCond_13.totalDegreeLeSupportCoeff_3 hX G P (fun i => (hG i).2) hP)
  refine ⟨?_, fun k => ⟨(hc k).1.trans h2, (hc k).2.trans h3⟩⟩
  rw [Matrix.charpoly_natDegree_eq_dim]
  exact h1
end Arithmetic.One
end
end

end

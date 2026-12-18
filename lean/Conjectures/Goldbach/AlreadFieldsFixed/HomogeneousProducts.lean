import Conjectures.Goldbach.AlreadFieldsFixed.PolynomialSizeBounds
import Conjectures.Goldbach.AlreadFieldsFixed.WittCoefficientsAndRelativeBounds
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.GeneralPosition

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 利用加权齐次性处理乘积与幂，将系数限制传到各个齐次分量。 -/

/- P.M41448 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module modularCard
/-- 取对数定义cfAux_2。 -/
def cfAux_2 (F : Type) [Field F] [NumberField F] : ℝ :=
  1 + Real.log (finrank ℚ F) + logRootDiscr F
/-- 要求所需的m存在。 -/
def NumFieldAbcStatementCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : Finset ι)
    (x : ι → F),
  ∃ (m : 𝓞 F) (y : ι → 𝓞 F), m ≠ 0 ∧ varLocalHeight m ≤ ∑ i ∈ s, AbcStatement.ht (x i) + 2 * cfAux_2 F ∧
    ∀ i ∈ s, (y i : F) = m * x i ∧ varLocalHeight (y i) ≤ ∑ i ∈ s, AbcStatement.ht (x i) + 2 * cfAux_2 F
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_77 : Prop := NumFieldFractionalIdealCond → NumFieldAbcStatementCond
end Arithmetic.AllDegreesForm
end
end

/- P.M71569 -/
/- 估计本原元与范数形式所需的参数。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
/-- 取该量为16 * (d + 1) ^ 3。 -/
def primitiveElementConstant (d : ℕ) : ℕ := 16 * (d + 1) ^ 3
/-- 取normFormConstant为16 * (d + 2) ^ 5。 -/
def normFormConstant (d : ℕ) : ℕ := 16 * (d + 2) ^ 5
/-- 用幂运算定义kappa1。 -/
def kappa1 (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5
/-- 用幂运算定义blockSize。 -/
def blockSize (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k)
end Arithmetic
end
end
end

/- P.M13288 -/
/- 估计本原元与范数形式所需的参数。 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic.modularCard
/-- 要求Computable。 -/
def ComputableBlockSizeCond : Prop := PrimrecCond → PrimcodableComputableCond → Computable blockSize
end Arithmetic.E.PosMatSubD
end

/- P.M58419 -/
/- 估计本原元与范数形式所需的参数。 -/
section
noncomputable section
namespace Arithmetic.D
open NumberField Polynomial APF APF.PPM.WCP
open APF.ResGeo (PFC)
section
variable {R : Type} [CommRing R]
end
/-- 取isReducedIdeal为WittVector.constantCoeff。 -/
def isReducedIdeal {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K :=
  WittVector.constantCoeff
end Arithmetic.D
end
end

/- P.M27513 -/
/- 估计本原元与范数形式所需的参数。 -/
section
noncomputable section
namespace Arithmetic.D
open Polynomial
section
variable {K : Type} [Field K]
/-- 要求系数的上界。 -/
def sm3 (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop :=
  ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n
end
/-- 由比值定义k1A。 -/
def k1A (p N : ℕ) : ℕ := (p + 4 * N - 1) / (4 * N)
end Arithmetic.D
end
noncomputable section
namespace Arithmetic.D
open Polynomial
namespace sm3
variable {K : Type} [Field K] {a : ℕ}
/-- 化简后证明sm3。 -/
theorem aevalIff (n : ℤ) : sm3 a n (0 : K[X][X]) := by
  intro i h
  simp at h
/-- 分情形证明sm3。 -/
theorem mul {n m : ℤ} {u v : K[X][X]} (hu : sm3 a n u) (hvAux : sm3 a m v) :
    sm3 a (n + m) (u * v) := by
  intro k hk
  rw [coeff_mul] at hk ⊢
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hxk : x.1 + x.2 = k := by simpa using hx
  have h1 := hu x.1 (left_ne_zero_of_mul hx0)
  have h2 := hvAux x.2 (right_ne_zero_of_mul hx0)
  have hak : (a : ℤ) * k = a * x.1 + a * x.2 := by rw [← hxk]; push_cast; ring
  have hnn : 0 ≤ n + m - a * k := by
    have : (0 : ℤ) ≤ (u.coeff x.1).natDegree := Nat.cast_nonneg _
    have : (0 : ℤ) ≤ (v.coeff x.2).natDegree := Nat.cast_nonneg _
    linarith
  have hB : ((n + m - a * k).toNat : ℤ) = n + m - a * k := Int.toNat_of_nonneg hnn
  have hle : (∑ y ∈ Finset.HasAntidiagonal.antidiagonal k, u.coeff y.1 * v.coeff y.2).natDegree ≤
      (n + m - a * k).toNat := by
    apply natDegree_sum_le_of_forall_le
    intro y hy
    have hyk : y.1 + y.2 = k := by simpa using hy
    by_cases hy0 : u.coeff y.1 * v.coeff y.2 = 0
    · rw [hy0, natDegree_zero]; exact Nat.zero_le _
    · have g1 := hu y.1 (left_ne_zero_of_mul hy0)
      have g2 := hvAux y.2 (right_ne_zero_of_mul hy0)
      have hRels : (a : ℤ) * k = a * y.1 + a * y.2 := by rw [← hyk]; push_cast; ring
      have hm := natDegree_mul_le (p := u.coeff y.1) (q := v.coeff y.2)
      have hm' : (((u.coeff y.1) * (v.coeff y.2)).natDegree : ℤ) ≤
          (u.coeff y.1).natDegree + (v.coeff y.2).natDegree := by exact_mod_cast hm
      have : (((u.coeff y.1) * (v.coeff y.2)).natDegree : ℤ) ≤ (n + m - a * k).toNat := by
        rw [hB]; linarith
      exact_mod_cast this
  have : ((∑ y ∈ Finset.HasAntidiagonal.antidiagonal k, u.coeff y.1 * v.coeff y.2).natDegree : ℤ) ≤
      (n + m - a * k).toNat := by exact_mod_cast hle
  linarith
/-- 由线性关系推出sm3。 -/
theorem mono {n m : ℤ} {u : K[X][X]} (h : n ≤ m) (hu : sm3 a n u) : sm3 a m u := by
  intro i hi
  have := hu i hi
  linarith
end sm3
end Arithmetic.D
end
noncomputable section
namespace Arithmetic.D
open Polynomial
/-- 由MvPolynomial构造MatDet。 -/
abbrev MatDet (K : Type) [CommRing K] := MvPolynomial (Fin 3 × Fin 2) K
/-- 按条件分段定义wittVec。 -/
def wittVec (p : ℕ) (K : Type) [CommRing K] : Fin 3 → WittVector p (MatDet K) := fun j =>
  WittVector.mk p fun i => if i = 0 then MvPolynomial.X (j, 0) else if i =
      1 then MvPolynomial.X (j, 1) else 0
/-- 逐点定义mvPolyAux_77。 -/
def mvPolyAux_77 (K : Type) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] MatDet K :=
  MvPolynomial.rename fun j => (j, 0)
/-- 取smSym为![1, a, 1]。 -/
def smSym (a : ℕ) : Fin 3 → ℕ := ![1, a, 1]
section
variable {K : Type} [Field K]
end
end Arithmetic.D
end
noncomputable section
namespace Arithmetic.D
open Polynomial NumberField
section Ring
variable {R : Type} [CommRing R]
/-- 要求u.natDegree的上界。 -/
def NatDegreeCoeffCond_4 (A T : ℕ) (u : R[X][X]) : Prop := u.natDegree ≤ A ∧ ∀ i, (u.coeff i).natDegree ≤ T
/-- 取filterRange为(P.coeff e.1).coeff e.2。 -/
def filterRange (P : R[X][X]) (e : ℕ × ℕ) : R := (P.coeff e.1).coeff e.2
end Ring
end Arithmetic.D
end
noncomputable section
namespace Arithmetic.D
open Polynomial NumberField
variable {F : Type} [Field F] [NumberField F]
/-- 由house推出共轭绝对值非负。 -/
private theorem houseNonneg_5 (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _
/-- 改写后证明共轭绝对值为零。 -/
private theorem houseEqZero_4 : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp
/-- 改写后证明共轭绝对值的上界。 -/
private theorem houseBound_37 (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤
    house (x : F) + house (y : F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _
/-- 改写后证明共轭绝对值的上界。 -/
private theorem houseBound_33 (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤
    house (x : F) * house (y : F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _
/-- 用归纳法证明共轭绝对值的上界。 -/
private theorem houseBound_29 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) :
    house (((∑ i ∈ s, f i : 𝓞 F)) : F) ≤ ∑ i ∈ s, house ((f i : 𝓞 F) : F) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [houseEqZero_4]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (houseBound_37 _ _).trans (by linarith)
/-- 要求共轭绝对值的上界。 -/
def HouseFilterRangeCond (P : (𝓞 F)[X][X]) (B : ℝ) : Prop := ∀ e : ℕ × ℕ, house ((filterRange P e : 𝓞 F) : F) ≤ B
/-- 由trans推出HouseFilterRangeCond。 -/
theorem HouseFilterRangeCond.mono {P : (𝓞 F)[X][X]} {B B' : ℝ} (h : HouseFilterRangeCond P B) (hB : B ≤ B') :
    HouseFilterRangeCond P B' :=
  fun e => (h e).trans hB
/-- 由houseNonneg_5推出该量非负。 -/
theorem HouseFilterRangeCond.valNonneg3 {P : (𝓞 F)[X][X]} {B : ℝ} (h : HouseFilterRangeCond P B) : 0 ≤ B :=
  (houseNonneg_5 _).trans (h (0, 0))
/-- 用外延性验证属于antidiagonal。 -/
private theorem hasAntidiagonalLeAdd (i A : ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0) ≤ A + 1 := by
  rw [Finset.sum_boole]
  have h : ((Finset.HasAntidiagonal.antidiagonal i).filter (fun x => x.1 ≤ A)).card ≤
      (Finset.range (A + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_range] at hx ⊢
      omega
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_setOf_eq,
          Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
      exact Prod.ext hxy (by simp only at hxy; omega)
  rw [Finset.card_range] at h
  exact_mod_cast h
/-- 由sum_nonneg推出和式非负。 -/
private theorem hasAntidiagonalNonneg (i A : ℕ) :
    0 ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0) :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num
/-- 分情形证明HouseFilterRangeCond。 -/
theorem HouseFilterRangeCond.mul {P Q : (𝓞 F)[X][X]} {A T : ℕ} {B C : ℝ} (prodMulDistribHprod : NatDegreeCoeffCond_4 A T P)
    (hP : HouseFilterRangeCond P B)
    (hQ : HouseFilterRangeCond Q C) : HouseFilterRangeCond (P * Q) ((A + 1) * (T + 1) * (B * C)) := by
  rintro ⟨i, j⟩
  have hB := hP.valNonneg3
  have hC := hQ.valNonneg3
  have htermA : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i,
      ∀ y ∈ Finset.HasAntidiagonal.antidiagonal j,
      house ((((P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 : 𝓞 F)) : F) ≤
        (if x.1 ≤ A then (1 : ℝ) else 0) * (if y.1 ≤ T then (1 : ℝ) else 0) * (B * C) := by
    intro x _ y _
    by_cases hx : x.1 ≤ A
    · by_cases hy : y.1 ≤ T
      · rw [if_pos hx, if_pos hy, one_mul, one_mul]
        exact (houseBound_33 _ _).trans
          (mul_le_mul (hP (x.1, y.1)) (hQ (x.2, y.2)) (houseNonneg_5 _) hB)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (prodMulDistribHprod.2 x.1) (not_le.1 hy)),
            zero_mul,
          houseEqZero_4, if_neg hy]
        simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt prodMulDistribHprod.1 (not_le.1 hx)),
          Polynomial.coeff_zero,
        zero_mul, houseEqZero_4, if_neg hx]
      simp
  unfold filterRange
  simp only [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  calc _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal j,
        house ((((P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 : 𝓞 F)) : F) :=
        (houseBound_29 _ _).trans (Finset.sum_le_sum fun x _ => houseBound_29 _ _)
    _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal j,
        (if x.1 ≤ A then (1 : ℝ) else 0) * (if y.1 ≤ T then (1 : ℝ) else 0) * (B * C) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => htermA x hx y hy
    _ = (∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0)) *
        (∑ y ∈ Finset.HasAntidiagonal.antidiagonal j, (if y.1 ≤ T then (1 : ℝ) else 0)) *
            (B * C) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul (mul_le_mul (hasAntidiagonalLeAdd i A) (hasAntidiagonalLeAdd j T)
          (hasAntidiagonalNonneg j T) (by positivity)) le_rfl (mul_nonneg hB hC)
              (by positivity)
section Box
variable {R : Type} [CommRing R]
/-- 由h.1.trans推出NatDegreeCoeffCond_4。 -/
theorem NatDegreeCoeffCond_4.mono {A T A' T' : ℕ} {u : R[X][X]} (h : NatDegreeCoeffCond_4 A T u) (hA : A ≤ A') (hT : T ≤ T') :
    NatDegreeCoeffCond_4 A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩
end Box
end Arithmetic.D
end
end

/- P.M48708 -/
/- 估计本原元与范数形式所需的参数。 -/
section
noncomputable section
namespace Arithmetic.D
open MvPolynomial
section Carry
variable (p : ℕ) [hp : Fact p.Prime]
/-- 按条件分段定义mvPolyAux_182。 -/
def mvPolyAux_182 : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0)
      (WittVector.wittAdd p 1)
/-- 改写后证明MvPolynomial非零。 -/
theorem mvPolyNeZero_7 (σ : Type) : (p : MvPolynomial σ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective σ ℤ)).mpr (by exact_mod_cast hp.out.ne_zero)
/-- 改写后证明乘积恒等式。 -/
theorem mvPolyEq_166 :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittAdd p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) + (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (1, 1) +
        (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p + (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p -
        ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 0)) ^ p := by
  have h := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, bind₁_C_right, rename_X,
    rename_C, map_natCast] at h
  have h0 : wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) :=
    WittVector.wittAdd_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 + X 1) 1 = _
  rw [h0] at h
  linear_combination h
/-- 化简后证明乘积恒等式。 -/
theorem mvPolyEq_97 :
    (p : MvPolynomial (Fin 2) ℤ) * mvPolyAux_182 p =
      (X 0 : MvPolynomial (Fin 2) ℤ) ^ p + (X 1 : MvPolynomial (Fin 2) ℤ) ^ p -
        ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p := by
  have h := congrArg (aeval (fun v : Fin 2 × ℕ => if v.2 =
      0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0))
    (mvPolyEq_166 p)
  simpa [mvPolyAux_182] using h
/-- 改写后证明WittVector.wittAdd恒等式。 -/
theorem wittVectorEqMvPoly_2 :
    WittVector.wittAdd p 1 = (X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 1) +
      rename (fun i : Fin 2 => (i, (0 : ℕ))) (mvPolyAux_182 p) := by
  apply mul_left_cancel₀ (mvPolyNeZero_7 p _)
  have h1 := congrArg (rename (fun i : Fin 2 => (i, (0 : ℕ)))) (mvPolyEq_97 p)
  simp only [map_mul, map_natCast, map_add, map_sub, map_pow, rename_X] at h1
  rw [mvPolyEq_166]
  linear_combination -h1
/-- 改写后证明乘积恒等式。 -/
theorem mvPolyEq_68 :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, bind₁_C_right, rename_X,
    rename_C, map_natCast] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  rw [h0] at h
  linear_combination h
/-- 由mvPolyNeZero_7推出WittVector.wittMul恒等式。 -/
theorem wittVectorEqMvPoly :
    WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
  mul_left_cancel₀ (mvPolyNeZero_7 p _) (mvPolyEq_68 p)
/-- 逐点验证系数恒等式。 -/
theorem coeffEq_13 {R : Type} [CommRing R] (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 +
      eval₂Hom (Int.castRingHom R) ![x.coeff 0, y.coeff 0] (mvPolyAux_182 p) := by
  rw [WittVector.add_coeff, wittVectorEqMvPoly_2]
  have hf : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, (0 : ℕ))) =
      ![x.coeff 0, y.coeff 0] := by
    funext i; fin_cases i <;> rfl
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename, hf]
  rfl
/-- 改写后证明系数恒等式。 -/
theorem powerSeriesEq_3 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [WittVector.mul_coeff, wittVectorEqMvPoly]
  simp [WittVector.peval, Function.uncurry]
end Carry
section Chain
/-- 用归纳法证明pderiv恒等式。 -/
theorem pderivEqEval {σ R : Type} [CommRing R] (c : MvPolynomial (Fin 2) ℤ)
    (v : Fin 2 → MvPolynomial σ R) (j : σ) :
    pderiv j (eval₂Hom (Int.castRingHom _) v c) =
      eval₂Hom (Int.castRingHom _) v (pderiv 0 c) * pderiv j (v 0) +
        eval₂Hom (Int.castRingHom _) v (pderiv 1 c) * pderiv j (v 1) := by
  induction c using MvPolynomial.induction_on
  next n =>
    have h : eval₂Hom (Int.castRingHom (MvPolynomial σ R)) v (C n) = C (n : R) := by
      rw [coe_eval₂Hom, eval₂_C, eq_intCast, map_intCast]
    rw [h, pderiv_C]
    simp
  next f g hf hg =>
    simp only [map_add, hf, hg]
    ring
  next f i hf =>
    simp only [map_mul, coe_eval₂Hom, eval₂_X, Derivation.leibniz, smul_eq_mul] at hf ⊢
    rw [hf]
    fin_cases i <;> simp [pderiv_X, Pi.single_apply] <;> ring
/-- 用归纳法证明eval₂Hom恒等式。 -/
theorem evalEq_89 {A B : Type} [CommRing A] [CommRing B] (k : A →+* B)
    (c : MvPolynomial (Fin 2) ℤ) (g h : A) :
    k (eval₂Hom (Int.castRingHom A) ![g, h] c) = eval₂Hom (Int.castRingHom B) ![k g, k h] c := by
  induction c using MvPolynomial.induction_on
  next n => simp [coe_eval₂Hom, eval₂_C]
  next f g hf hg => simp only [map_add, hf, hg]
  next f i hf =>
    simp only [map_mul, hf]
    congr 1
    fin_cases i <;> simp [coe_eval₂Hom, eval₂_X]
/-- 整理多项式得eval₂Hom。 -/
theorem evalCastRingHom {σ R : Type} [CommRing R] {w : σ → ℕ}
    {c : MvPolynomial (Fin 2) ℤ}
    {n : ℕ} (hc : c.IsHomogeneous n) {g h : MvPolynomial σ R} {e : ℕ}
    (hg : g.IsWeightedHomogeneous w e) (hh : h.IsWeightedHomogeneous w e) :
    (eval₂Hom (Int.castRingHom _) ![g, h] c).IsWeightedHomogeneous w (n * e) := by
  rw [c.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro d hd
  have hdegAux : d 0 + d 1 = n := by
    have := hc (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
  have hC : (Int.castRingHom (MvPolynomial σ R) (c.coeff d)).IsWeightedHomogeneous w 0 := by
    rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial σ R)]
    exact isWeightedHomogeneous_C w _
  have key := hC.mul ((hg.pow (d 0)).mul (hh.pow (d 1)))
  have hw : 0 + (d 0 • e + d 1 • e) = n * e := by
    rw [← hdegAux]
    simp only [smul_eq_mul, zero_add]
    ring
  rw [hw] at key
  exact key
end Chain
section wittStructureIntAux
variable (p : ℕ) [hp : Fact p.Prime]
/-- 改写后证明mvPolyAux_182。 -/
theorem mvPolyIsHomog_6 : (mvPolyAux_182 p).IsHomogeneous p := by
  have hR : ((X 0 : MvPolynomial (Fin 2) ℤ) ^ p + (X 1 : MvPolynomial (Fin 2) ℤ) ^ p -
      ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p).IsHomogeneous p := by
    have h1 := (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) p).add
        (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) p)
    have h2 : (((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p).IsHomogeneous p := by
      simpa using ((isHomogeneous_X (R := ℤ) (0 : Fin 2)).add
          (isHomogeneous_X (R := ℤ) (1 : Fin 2))).pow p
    rw [← mem_homogeneousSubmodule] at h1 h2 ⊢
    exact Submodule.sub_mem _ h1 h2
  intro d hd
  apply hR
  rw [← mvPolyEq_97, ← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p, coeff_C_mul]
  exact mul_ne_zero (by exact_mod_cast hp.out.ne_zero) hd
/-- 化简后证明pderiv恒等式。 -/
theorem pderivEqMvPoly_4 :
    pderiv 0 (mvPolyAux_182 p) = (X 0 : MvPolynomial
        (Fin 2) ℤ) ^ (p - 1) - ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ (p - 1) := by
  apply mul_left_cancel₀ (mvPolyNeZero_7 p _)
  have h := congrArg (pderiv (0 : Fin 2)) (mvPolyEq_97 p)
  simp [Derivation.leibniz_pow, pderiv_X, Pi.single_apply, nsmul_eq_mul] at h
  linear_combination h
/-- 化简后证明pderiv恒等式。 -/
theorem pderivEqMvPoly_3 :
    pderiv 1 (mvPolyAux_182 p) = (X 1 : MvPolynomial
        (Fin 2) ℤ) ^ (p - 1) - ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ (p - 1) := by
  apply mul_left_cancel₀ (mvPolyNeZero_7 p _)
  have h := congrArg (pderiv (1 : Fin 2)) (mvPolyEq_97 p)
  simp [Derivation.leibniz_pow, pderiv_X, Pi.single_apply, nsmul_eq_mul] at h
  linear_combination h
end wittStructureIntAux
section Shape
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP K p] {a : ℕ}
/-- 由evalEq_89推出mvPolyAux_77恒等式。 -/
theorem evalEq_165 (c : MvPolynomial (Fin 2) ℤ) (g h : MvPolynomial (Fin 3) K) :
    mvPolyAux_77 K (eval₂Hom (Int.castRingHom _) ![g, h] c) =
            eval₂Hom (Int.castRingHom _) ![mvPolyAux_77 K g, mvPolyAux_77 K h] c :=
  evalEq_89 (mvPolyAux_77 K).toRingHom c g h
/-- 要求MvPolynomial.map等条件同时成立。 -/
def MvPolyIsWeightedHomog_8 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (MvPolynomial.map isReducedIdeal f).IsWeightedHomogeneous (smSym a) e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (smSym a) (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVec p K) f).coeff 0 =
        mvPolyAux_77 K (MvPolynomial.map isReducedIdeal f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVec p K) f).coeff 1 =
      ∑ j, mvPolyAux_77 K (MvPolynomial.pderiv j (MvPolynomial.map isReducedIdeal f) ^ p) * MvPolynomial.X
          (j, 1) + mvPolyAux_77 K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j
        (MvPolynomial.map isReducedIdeal f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map isReducedIdeal f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map isReducedIdeal f)
/-- 改写后证明该结论。 -/
theorem mapCIsWeightedHomogC (c : WittVector p K) : MvPolyIsWeightedHomog_8 p K a 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, ?_, ?_⟩
  · simp only [eval₂_C, WittVector.map_coeff, map_C, mvPolyAux_77, rename_C]
    rfl
  · simp [mvPolyAux_77, hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]
/-- 整理多项式得该结论。 -/
theorem MvPolyIsWeightedHomog_8.add {e : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : MvPolyIsWeightedHomog_8 p K a e g)
    (hh : MvPolyIsWeightedHomog_8 p K a e h) : MvPolyIsWeightedHomog_8 p K a e (g + h) := by
  obtain ⟨hg0, C1, hcomapA, hg1, hg2, hg3⟩ := hg
  obtain ⟨listHeightLog, C2Impl, submodMatrix_8, hh1Impl, hh2Impl, hAevalNeRightNeZeroOfMul_2⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add listHeightLog,
    C1 + C2Impl + eval₂Hom (Int.castRingHom _) ![MvPolynomial.map isReducedIdeal g, MvPolynomial.map isReducedIdeal h]
      (mvPolyAux_182 p), ?_, ?_, ?_, ?_⟩
  · exact (hcomapA.add submodMatrix_8).add (evalCastRingHom
        (mvPolyIsHomog_6 p) hg0 listHeightLog)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, hh1Impl, map_add, map_add]
  · rw [eval₂_add, coeffEq_13, hg1, hh1Impl, hg2, hh2Impl, map_add (MvPolynomial.map isReducedIdeal),
        ← evalEq_165]
    simp only [map_add, add_pow_char, add_mul, Finset.sum_add_distrib]
    ring
  · intro j
    rw [map_add (MvPolynomial.map isReducedIdeal), map_add, map_add, hg3, hAevalNeRightNeZeroOfMul_2, pderivEqEval,
      pderivEqMvPoly_4, pderivEqMvPoly_3]
    simp only [map_sub, map_pow, map_add, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero,
        Matrix.cons_val_one,
      Matrix.head_cons, add_pow_char]
    ring
/-- 整理多项式得e₁。 -/
theorem MvPolyIsWeightedHomog_8.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : MvPolyIsWeightedHomog_8 p K a e₁ g)
    (hh : MvPolyIsWeightedHomog_8 p K a e₂ h) : MvPolyIsWeightedHomog_8 p K a (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, hcomapA, hg1, hg2, hg3⟩ := hg
  obtain ⟨listHeightLog, C2Impl, submodMatrix_8, hh1Impl, hh2Impl, hAevalNeRightNeZeroOfMul_2⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul listHeightLog,
    MvPolynomial.map isReducedIdeal g ^ p * C2Impl + MvPolynomial.map isReducedIdeal h ^ p * C1, ?_, ?_, ?_, ?_⟩
  · have k1A := (hg0.pow p).mul submodMatrix_8
    have k2A := (listHeightLog.pow p).mul hcomapA
    have w1A : p • e₁ + p * e₂ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    have w2A : p • e₂ + p * e₁ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    rw [w1A] at k1A
    rw [w2A] at k2A
    exact k1A.add k2A
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, hh1Impl, map_mul, map_mul]
  · rw [eval₂_mul, powerSeriesEq_3, hg1, hh1Impl, hg2, hh2Impl]
    simp only [map_mul, map_add, map_pow, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow,
      Fin.sum_univ_three]
    ring
  · intro j
    have hz : ∀ q : MvPolynomial (Fin 3) K, pderiv j (q ^ p) = 0 := fun q => by
      rw [Derivation.leibniz_pow]
      simp
    rw [map_mul (MvPolynomial.map isReducedIdeal)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hz, hg3, hAevalNeRightNeZeroOfMul_2, mul_zero, add_zero]
    rw [add_pow_char]
    have hpowA : ∀ x : MvPolynomial (Fin 3) K, x ^ p = x ^ (p - 1) * x := fun x => by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    simp only [hpowA]
    ring
/-- 用归纳法证明该结论。 -/
theorem MvPolyIsWeightedHomog_8.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)} (hg : MvPolyIsWeightedHomog_8 p K a e g)
    (n : ℕ) :
    MvPolyIsWeightedHomog_8 p K a (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using mapCIsWeightedHomogC (p := p) (K := K) (a := a) 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hg
end Shape
end Arithmetic.D
end
end

/- P.M82346 -/
/- 估计本原元与范数形式所需的参数。 -/
section
namespace Arithmetic.AdjoinRootSupportTheory
open NumberField Polynomial
section
variable {F : Type} [Field F]
variable [NumberField F]
/-- 以求和定义hP。 -/
noncomputable def hP (P : MvPolynomial (Fin 2) F) : ℝ := ∑ m ∈ P.support, AbcStatement.ht (P.coeff m)
end
end Arithmetic.AdjoinRootSupportTheory
end

/- P.M19983 -/
/- 估计二元齐次式在给定点处的值。 -/
section
section
noncomputable section
namespace Arithmetic
open modularCard
section Calculus
variable {α : Type} [Primcodable α] {f g : α → ℕ}
/-- 由comp推出Computable。 -/
theorem coeffEq (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg
/-- 由comp推出Computable。 -/
theorem coeffMemW (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg
/-- 由1推出Computable。 -/
theorem computableGtPow (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
/-- 由const推出Computable。 -/
theorem computableGtC (c : ℕ) : Computable fun _ : α => c := Computable.const c
end Calculus
end Arithmetic
end
end
end

/- P.M27776 -/
/- 估计本原元与范数形式所需的参数。 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic Arithmetic.modularCard
/-- 由coeffMemW推出该结论。 -/
theorem coeffEqComputable : ComputableBlockSizeCond := fun _ _ =>
  coeffMemW (coeffMemW (computableGtC 32) (computableGtPow (coeffEq Computable.id (computableGtC 1)) (computableGtC 2)))
    (coeffEq (coeffEq (coeffMemW (coeffMemW (computableGtC 128) (computableGtPow (coeffEq Computable.id (computableGtC 2)) (computableGtC 2)))
      (computableGtPow (coeffEq Computable.id (computableGtC 2)) (computableGtC 5)))
          (coeffMemW (computableGtC 16) (computableGtPow (coeffEq Computable.id (computableGtC 2)) (computableGtC 5))))
      (coeffMemW (computableGtC 16) (computableGtPow (coeffEq Computable.id (computableGtC 1)) (computableGtC 3))))
end Arithmetic.E.PosMatSubD
end

/- P.M00499 -/
/- 估计本原元与范数形式所需的参数。 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic Arithmetic.modularCard
/-- 由1推出PrimrecCond。 -/
theorem primrecUnpaired : PrimrecCond := Primrec₂.unpaired'.1 Nat.Primrec.pow
/-- 由hf推出该结论。 -/
theorem coeffEqPrimrec : PrimcodableComputableCond := fun _ _ _ _ hf hg =>
  ⟨coeffEq hf hg, coeffMemW hf hg, computableGtPow hf hg, Primrec.nat_max.to_comp.comp hf hg,
      Primrec.nat_sub.to_comp.comp hf hg⟩
end Arithmetic.E.PosMatSubD
end

/- P.M10578 -/
/- 估计本原元与范数形式所需的参数。 -/
section
namespace Arithmetic.Variants.MemSingletonMulMulHeightFunProdEqTheory
/-- 要求该结论。 -/
def AllDegreesFormCond : Prop := AllDegreesForm.ArithAllDegreesFormCond_77
end Arithmetic.Variants.MemSingletonMulMulHeightFunProdEqTheory
end

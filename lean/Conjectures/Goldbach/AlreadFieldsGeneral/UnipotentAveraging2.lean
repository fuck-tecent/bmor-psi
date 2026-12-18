import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldAtomBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.RankDimensionComparison2
import Conjectures.Goldbach.AlreadFieldsGeneral.ScaleRegimes2
import Conjectures.Goldbach.AlreadFieldsGeneral.Ultralimits3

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

/- P.M41448 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module modularCard
/-- 取对数定义cfAux_2。 -/
def cfAux_2 (F : Type) [Field F] [NumberField F] : ℝ :=
  1 + Real.log (finrank ℚ F) + logRootDiscriminant F
/-- 要求所需的m存在。 -/
def NumberFieldAbcStatementCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : Finset ι)
    (x : ι → F),
  ∃ (m : 𝓞 F) (y : ι → 𝓞 F), m ≠ 0 ∧ localHeight m ≤ ∑ i ∈ s, AbcStatement.ht (x i) + 2 * cfAux_2 F ∧
    ∀ i ∈ s, (y i : F) = m * x i ∧ localHeight (y i) ≤ ∑ i ∈ s, AbcStatement.ht (x i) + 2 * cfAux_2 F
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_77 : Prop := NumberFieldFractionalIdealCond → NumberFieldAbcStatementCond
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
def primitiveElementConstantCore (d : ℕ) : ℕ := 16 * (d + 1) ^ 3
/-- 取normFormConstantCore为16 * (d + 2) ^ 5。 -/
def normFormConstantCore (d : ℕ) : ℕ := 16 * (d + 2) ^ 5
/-- 用幂运算定义kappa1Core。 -/
def kappa1Core (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5
/-- 用幂运算定义blockSizeCore。 -/
def blockSizeCore (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (kappa1Core k k + normFormConstantCore k + primitiveElementConstantCore k)
end Arithmetic
end
end
end

/- P.M94137 -/
/- 估计本原元与范数形式所需的参数。 -/
section
noncomputable section
namespace Arithmetic.D
open NumberField Polynomial
/-- 取subringAux_4为MvPolynomial (Fin 2) F。 -/
abbrev subringAux_4 (F : Type) [Field F] := MvPolynomial (Fin 2) F
section Defs
variable {F : Type} [Field F]
end Defs
section Ultralimits
variable {F : Type} [Field F] [NumberField F]
/-- 以求和定义hPCore。 -/
def hPCore {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, AbcStatement.ht (P.coeff m)
end Ultralimits
end Arithmetic.D
end
noncomputable section
namespace Arithmetic.D
open Polynomial
section Weight
variable {K : Type} [Field K]
/-- 要求u.coeff。 -/
def CoeffIsWeightedHomogeneousCond_2 (a : ℕ) (n : ℤ) (u : (subringAux_4 K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)
namespace CoeffIsWeightedHomogeneousCond_2
variable {a : ℕ}
/-- 验证属于给定集合。 -/
private theorem rHIffBind (m : ℤ) (p : subringAux_4 K) :
    p ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun _ => (1 : ℤ)) m ↔
      p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) m :=
  MvPolynomial.mem_weightedHomogeneousSubmodule K _ m p
/-- 化简后证明subringAux_4。 -/
theorem aevalIff (n : ℤ) : CoeffIsWeightedHomogeneousCond_2 a n (0 : (subringAux_4 K)[X]) := by
  intro i d hd
  simp at hd
/-- 整理多项式得该结论。 -/
theorem mul {n m : ℤ} {u v : (subringAux_4 K)[X]} (hu : CoeffIsWeightedHomogeneousCond_2 a n u) (hvAux : CoeffIsWeightedHomogeneousCond_2 a m v) :
    CoeffIsWeightedHomogeneousCond_2 a (n + m) (u * v) := by
  intro k
  rw [coeff_mul, ← rHIffBind]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have he : n + m - a * (k : ℤ) = (n - a * (x.1 : ℤ)) + (m - a * (x.2 : ℤ)) := by
    rw [← hxk]; push_cast; ring
  rw [rHIffBind, he]
  exact (hu x.1).mul (hvAux x.2)
end CoeffIsWeightedHomogeneousCond_2
end Weight
end Arithmetic.D
end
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
/-- 由MvPolynomial构造MatrixDetCond。 -/
abbrev MatrixDetCond (K : Type) [CommRing K] := MvPolynomial (Fin 3 × Fin 2) K
/-- 按条件分段定义wittVec。 -/
def wittVec (p : ℕ) (K : Type) [CommRing K] : Fin 3 → WittVector p (MatrixDetCond K) := fun j =>
  WittVector.mk p fun i => if i = 0 then MvPolynomial.X (j, 0) else if i =
      1 then MvPolynomial.X (j, 1) else 0
/-- 逐点定义mvPolyAux_77。 -/
def mvPolyAux_77 (K : Type) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] MatrixDetCond K :=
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
theorem mvPolyHomog_6 : (mvPolyAux_182 p).IsHomogeneous p := by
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
def MvPolyIsWeightedHomogeneous_8 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a e : ℕ)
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
theorem mapCIsWeightedHomogeneousC (c : WittVector p K) : MvPolyIsWeightedHomogeneous_8 p K a 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, ?_, ?_⟩
  · simp only [eval₂_C, WittVector.map_coeff, map_C, mvPolyAux_77, rename_C]
    rfl
  · simp [mvPolyAux_77, hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]
/-- 整理多项式得该结论。 -/
theorem MvPolyIsWeightedHomogeneous_8.add {e : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : MvPolyIsWeightedHomogeneous_8 p K a e g)
    (hh : MvPolyIsWeightedHomogeneous_8 p K a e h) : MvPolyIsWeightedHomogeneous_8 p K a e (g + h) := by
  obtain ⟨hg0, C1, hcomapA, hg1, hg2, hg3⟩ := hg
  obtain ⟨listHeightLog, C2Core, submMatrix_8, hh1Core, hh2Core, hAevalNeRightNeZeroOfMul_2⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add listHeightLog,
    C1 + C2Core + eval₂Hom (Int.castRingHom _) ![MvPolynomial.map isReducedIdeal g, MvPolynomial.map isReducedIdeal h]
      (mvPolyAux_182 p), ?_, ?_, ?_, ?_⟩
  · exact (hcomapA.add submMatrix_8).add (evalCastRingHom
        (mvPolyHomog_6 p) hg0 listHeightLog)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, hh1Core, map_add, map_add]
  · rw [eval₂_add, coeffEq_13, hg1, hh1Core, hg2, hh2Core, map_add (MvPolynomial.map isReducedIdeal),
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
theorem MvPolyIsWeightedHomogeneous_8.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : MvPolyIsWeightedHomogeneous_8 p K a e₁ g)
    (hh : MvPolyIsWeightedHomogeneous_8 p K a e₂ h) : MvPolyIsWeightedHomogeneous_8 p K a (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, hcomapA, hg1, hg2, hg3⟩ := hg
  obtain ⟨listHeightLog, C2Core, submMatrix_8, hh1Core, hh2Core, hAevalNeRightNeZeroOfMul_2⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul listHeightLog,
    MvPolynomial.map isReducedIdeal g ^ p * C2Core + MvPolynomial.map isReducedIdeal h ^ p * C1, ?_, ?_, ?_, ?_⟩
  · have k1A := (hg0.pow p).mul submMatrix_8
    have k2A := (listHeightLog.pow p).mul hcomapA
    have w1A : p • e₁ + p * e₂ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    have w2A : p • e₂ + p * e₁ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    rw [w1A] at k1A
    rw [w2A] at k2A
    exact k1A.add k2A
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, hh1Core, map_mul, map_mul]
  · rw [eval₂_mul, powerSeriesEq_3, hg1, hh1Core, hg2, hh2Core]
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
theorem MvPolyIsWeightedHomogeneous_8.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)} (hg : MvPolyIsWeightedHomogeneous_8 p K a e g)
    (n : ℕ) :
    MvPolyIsWeightedHomogeneous_8 p K a (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using mapCIsWeightedHomogeneousC (p := p) (K := K) (a := a) 1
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
namespace Arithmetic.AdjoinRootSupport
open NumberField Polynomial
section
variable {F : Type} [Field F]
variable [NumberField F]
/-- 以求和定义hPCore。 -/
noncomputable def hPCore (P : MvPolynomial (Fin 2) F) : ℝ := ∑ m ∈ P.support, AbcStatement.ht (P.coeff m)
end
end Arithmetic.AdjoinRootSupport
end

/- P.M11896 -/
/- 估计本原元与范数形式所需的参数。 -/
section
namespace Arithmetic.E.PosMatSubD
/-- 定义towerA的取值规则。 -/
def towerA : ℕ → ℕ → ℕ
  | 0, n => n
  | m + 1, n => 2 ^ towerA m n
end Arithmetic.E.PosMatSubD
end

/- P.M08933 -/
/- 估计本原元与范数形式所需的参数。 -/
section
namespace Arithmetic.E.PosMatSubD
/-- 要求Primrec₂。 -/
def PrimrecCond : Prop := Primrec₂ fun a b : ℕ => a ^ b
/-- 要求Computable等条件同时成立。 -/
def PrimcodableComputableCond : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧
        Computable (fun x => f x ^ g x) ∧
      Computable (fun x => max (f x) (g x)) ∧ Computable (fun x => f x - g x)
end Arithmetic.E.PosMatSubD
end

/- P.M13288 -/
/- 估计本原元与范数形式所需的参数。 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic.modularCard
/-- 要求Computable。 -/
def ComputableBlockSizeCond : Prop := PrimrecCond → PrimcodableComputableCond → Computable blockSizeCore
end Arithmetic.E.PosMatSubD
end

/- P.M27776 -/
/- 估计本原元与范数形式所需的参数。 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic Arithmetic.modularCard
/-- 本原元估计所用的分块大小由常数、恒等函数、加法、乘法和幂运算构成。 -/
theorem coeffEqComputable : ComputableBlockSizeCond := fun _ h =>
  let addComp {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) := (h ℕ f g hf hg).1
  let mulComp {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) := (h ℕ f g hf hg).2.1
  let powComp {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) := (h ℕ f g hf hg).2.2.1
  let constComp (c : ℕ) : Computable fun _ : ℕ => c := Computable.const c
  mulComp (mulComp (constComp 32) (powComp (addComp Computable.id (constComp 1)) (constComp 2)))
    (addComp (addComp (mulComp (mulComp (constComp 128) (powComp (addComp Computable.id (constComp 2)) (constComp 2)))
      (powComp (addComp Computable.id (constComp 2)) (constComp 5)))
          (mulComp (constComp 16) (powComp (addComp Computable.id (constComp 2)) (constComp 5))))
      (mulComp (constComp 16) (powComp (addComp Computable.id (constComp 1)) (constComp 3))))
end Arithmetic.E.PosMatSubD
end

/- P.M00499 -/
/- 估计本原元与范数形式所需的参数。 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic Arithmetic.modularCard
/-- 由自然数幂的原始递归表示取得二元版本。 -/
theorem primrecUnpaired : PrimrecCond := Primrec₂.unpaired'.1 Nat.Primrec.pow
/-- 逐一复合原始递归的算术运算，得到可计算函数的五个封闭性质。 -/
theorem coeffEqPrimrec : PrimcodableComputableCond := fun _ _ _ _ hf hg =>
  ⟨Primrec.nat_add.to_comp.comp hf hg, Primrec.nat_mul.to_comp.comp hf hg,
      (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg, Primrec.nat_max.to_comp.comp hf hg,
      Primrec.nat_sub.to_comp.comp hf hg⟩
end Arithmetic.E.PosMatSubD
end

/- P.M10578 -/
/- 估计本原元与范数形式所需的参数。 -/
section
namespace Arithmetic.VariantsCore.MemSingletonMulMulHeightFunProdEq
/-- 要求该结论。 -/
def AllDegreesFormCond : Prop := AllDegreesForm.ArithAllDegreesFormCond_77
end Arithmetic.VariantsCore.MemSingletonMulMulHeightFunProdEq
end

/- P.M14570 -/
/- 在轨道作用下分拆数据，控制距离和维数。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
section FilterPrimesPrimes
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]
omit [NeZero q] [NeZero q'] in
/-- 逐点验证所需的E存在。 -/
theorem zModEqE {s : Sc} (B : Box q q') {E₀ : MSS → ZMod m} (h₀ : FilterPrimesPrimes s E₀ (lieLeNorm B.Y)) :
    ∃ E : MSS → ZMod m, FilterPrimesPrimes s E (lieLeNorm B.Y) ∧ Indep B.X (pairV B.Y E) ∧ ∀ v, moveVar (B.g v) E = E := by
  classical
  have locA4 : Loc B.Y := ⟨_, dependsCoord _ _⟩
  have unit : Indep E₀ fun _ => () := ⟨h₀.1.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [eventProb]⟩
  obtain ⟨E, U, hd, hE, -, opTgt, evenFm⟩ := disjointBd (V := sm2 m (lieLeNorm B.Y))
    (locA4.rootConjecture fun _ _ e => by simp only [sm2, lieLeNorm, e]) h₀.1 unit B.I
  have hAdjoinEq : DetBy E (pairV B.Y (smSz U)) := fun _ _ e => evenFm _ _ <| by
    simp only [pairV, sm2, lieLeNorm, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  refine ⟨E, ⟨hE, opTgt.trans h₀.2⟩, ?_, fun v => locEqZ hAdjoinEq (funext fun ω => Prod.ext
    (congrFun (B.mvPolynomialInl_2 v) ω) (congrFun (Renaming.zId2 (B.suppAlg v) hd (dependsSz U)) ω))⟩
  refine (indepA (Z' := pairV B.Y (smSz U)) (I' := insert (coordIdx q' B.natural2) U) (dependsCoord _ _)
    (fun ω ω' h => Prod.ext (dependsCoord _ _ fun n hn => h n ?_) (dependsSz U fun n hn => h n ?_)) ?_).mono
    smInjSm (zAux smInj hAdjoinEq)
  · simp [show n = _ by simpa using hn]
  · simp [Finset.mem_coe.1 hn]
  · rw [Finset.disjoint_singleton_left, Finset.mem_insert, not_or]
    exact ⟨B.ne, Finset.disjoint_left.1 hd (by simp)⟩
/-- 由s₂推出eventProb的上界。 -/
theorem addBd5 {A B C : MSS → Prop} (h : ∀ ω, A ω → B ω ∨ C ω) : eventProb A ≤ eventProb B + eventProb C :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | C ω}) h).trans (measureReal_union_le _ _)
omit [NeZero m] in
/-- 用反证法证明乘积的上界。 -/
theorem zModLeSubm_5 {X : MSS → ZMod q} {Y : MSS → ZMod q'} {E : MSS → ZMod m} (hX : LocU X) (hi : Indep X Y) (v : ℕ) :
    eventProb (fun ω => ((X ω).val : ZMod m) + ((v : ℤ) : ZMod m) * E ω ≠ ((mvPPoly2 X (fun ω => v * lieLeNorm Y ω) ω).val : ZMod m)) ≤
      eventProb (fun ω => E ω ≠ sm2 m (lieLeNorm Y) ω) + v * q' / q := by
  have wrap := smLePow (V := fun ω => v * lieLeNorm Y ω) (m := v * q') hX
    (hi.mono smInjSm fun _ _ e => by simp only [lieLeNorm, e]) fun ω => by
      have : ((Y ω).val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt _).le
      simp only [lieLeNorm, Int.cast_mul, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity)]
      gcongr
  refine (addBd5 fun ω h => ?_).trans (add_le_add le_rfl wrap)
  by_contra! e
  have cast := congrArg (Int.cast : ℤ → ZMod m) e.2
  simp only [lieLeNorm, Int.cast_add, Int.cast_mul, Int.cast_natCast] at cast
  exact h (by simp only [e.1, sm2, lieLeNorm, Int.cast_natCast, cast])
end FilterPrimesPrimes
/-- 由线性关系推出所需的E存在。 -/
theorem zModLeFinrankBound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.logLeRk2 n C₀ (k + 1)) (s.logLeRk2 n C₀ k), ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimes s E (lieLeNorm B.Y) ∧
      Indep B.X (pairV B.Y E) ∧ (∀ v, moveVar (B.g v) E = E) ∧ ∀ v ≤ s.boxSubmZMod C₀ + 1,
      eventProb (fun ω => rkBd p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ rkBd p.1 n (mvPPoly2 B.X (fun ω => v * lieLeNorm B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [arSubIff n (C₀ := C₀) (by omega), MatPosBits.hat, addLePow_8 n h₀, cBd 2] with s mulEqCard hat wrap hJA p k hk B
  obtain ⟨hX, hY, hi⟩ := indepIff.1 (B.valE2 (s.leLeftLamLe _ _ _) (s.leLeftLamLe _ _ _))
  obtain ⟨E₀, dist12⟩ := hat (mulEqCard _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, hBddDeg2, inlAux_2⟩ := zModEqE B dist12
  refine ⟨E, hE, hBddDeg2, inlAux_2, fun v hvAux => (zModLeSubm_5 hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.boxSubmZMod C₀ + 1 : ℕ) * (s.logLeRk2 n C₀ k : ℝ)) / s.logLeRk2 n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)
/-- 由多项式不等式推出距离至多为一。 -/
theorem distBound_63 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem), ∀ j < n, ∀ L L', LocU L → LocU L' → eventProb (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [nLeLam 2, logBound_50 n C₀, lamBound_16, cLeLam 8, cBd 2] with s binBd log ⟨_, hi⟩ hl hJA p W _
    T j hj L L' hL hL' h
  have mulReal : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have opTgt := distLeBinEnt (T.hLt2 j hj).eqv (valIffComap.1 (T.diagonalLePow j hj)) hL hL' h mulReal
  have dimA := binBd _ _ (by positivity) le_rfl (log p)
  have small : s.tiA 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at opTgt
  refine opTgt.trans (le_trans ?_ (dimA.trans small))
  gcongr
  nlinarith
/-- 由多项式不等式推出距离的上界。 -/
theorem distBound_64 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, LocU (pairV E₁ E₂) →
    dist (poly2 T j E₁ E₂ c) ((poly2 T j E₁ E₂ c).truncate a) ≤ s.tiA 17 := by
  filter_upwards [distBd23 17, lamBound_16, lamBd2, evalEqDep (1600 * (n + 1))] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := shiftMod hE c
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hL
  have hG : radius (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.hPowEqMul j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : radius (poly2 T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (valNN _) (by linarith)
    linarith [spanLeCard (T.q j (isHomMap E₁ E₂ c)) (hiN s.srMem s.lam • T.G j E₂), val3 (hiN s.srMem s.lam) (T.G j E₂),
      T.hLamBd j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √s.t := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.lam12 j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √s.t * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√s.t * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√s.t * √s.t) := by gcongr; linarith
    _ = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]
/-- 由线性关系推出距离的上界。 -/
theorem lamBound_24 : ∀ᶠ s : Sc in subIff2, ∀ {L : Type} [CRL L] (x : L2F L) (a : ℝ≥0), IntgFac x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * radius x ^ 2 ≤ a ^ 2 → hiN s.srMem s.lam * dist x (x.truncate a) ≤ s.tiA 17 := by
  filter_upwards [distBd23 19, lamBd4 2 1 17, lamBound_16, lamBd2] with s clip tiA ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have opTgt := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi opTgt dist_nonneg (by linarith)).trans (by simpa using tiA)
/-- 由多项式不等式推出所需的err存在。 -/
theorem differentialEqEval {p : ℕ} [Fact p.Prime] [NeZero p] {sm29 : ResGG p} {n : ℕ} {lam η : ℝ} (S : DenseD sm29 n lam η)
    (L : LatticeEvaluation S.W.M S.W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → AlgebraicClosure (ZMod p)} {ϑ : ℝ≥0}
    {r : ℕ} {π R : ℝ} (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) (hR : 0 ≤ R)
    (hr : R + ϑ ≤ r * ϑ) (g : ι → MixRen) {w : S.W.M.F} (hw : StepH w R) {subringAux_19 : sm29.M.F} (hz : StepStep subringAux_19 ϑ (r * ϑ))
    {ξ : L2F L.S} (hξ : L.StepSubSubalgebraEndCond ν ϑ (fun i => g i • w) ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (ϑ : ℝ) ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → dist (injectiveData sm29.mass ν ϑ r (fun i => g i • subringAux_19) σ 0) (S.evalEqZero2 (L.evalEq_14 0 ξ)) ≤
        √(err σ) + dist subringAux_19 (S.evalEqZero2 w) + 9 * √r * ϑ := by
  obtain ⟨L'⟩ := submonoidEndAckMembership sm29.M sm29.mass
  have pos : (0 : ℝ) < ϑ := hValuePos_4
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have width : 2 * (r * ϑ) * π ≤ ϑ := by
    have : r * π ≤ r ^ 3 * π := by gcongr; exact le_self_pow₀ hr₁ (by norm_num)
    nlinarith
  have cellA : ∀ i, StepStep (g i • subringAux_19) ϑ (r * ϑ) := fun i => (stepH3 (g i)).2 hz
  have range : ∀ i, StepH (g i • w) R := fun i => (stepH3 (δ := 0) (g i)).1 hw
  have range' : ∀ i, StepH (S.evalEqZero2 (g i • w)) (r * ϑ) := fun i => StepH.mono (R := R)
    ⟨(congrArg (S.φ.app Unit) (range i).1).trans (map_top _), fun a ha =>
      (congrArg (S.φ.app Unit) ((range i).2 a ha)).trans (map_bot _)⟩ (by linarith)
  obtain ⟨ξ₁, h₁, -⟩ := L'.exMatIsUnit hν pos (by positivity) width _ fun i => (cellA i).2
  obtain ⟨ξ₂, h₂, -⟩ := L'.exMatIsUnit hν pos (by positivity) width _ range'
  obtain ⟨err, e₀, e₁, e₂⟩ := distLeErr sm29.mass L' hValuePos_4 hν hπ cellA h₁
  refine ⟨err, e₀, e₁, fun σ hσ => ?_⟩
  have evalBd : dist ξ₁ ξ₂ ≤ dist subringAux_19 (S.evalEqZero2 w) := (h₁.evalBd h₂).trans <|
    Finset.expect_le Finset.univ_nonempty fun i _ => by rw [S.appTopEq, dist_smul]
  have compare : dist (S.evalEqZero2 (L.evalEq_14 0 ξ)) (L'.evalEq_14 0 ξ₂) ≤ 9 * √r * ϑ :=
    appStepCond S.W.mass sm29.mass S.φ S.logAbs L L' hValuePos_4 hν hπ hR hr range hξ h₂ 0
  linarith [dist_triangle4_right (injectiveData sm29.mass ν ϑ r (fun i => g i • subringAux_19) σ 0) (S.evalEqZero2 (L.evalEq_14 0 ξ)) (L'.evalEq_14 0 ξ₁)
    (L'.evalEq_14 0 ξ₂), Real.le_sqrt_of_sq_le (e₂ σ hσ 0), L'.distBound_40 0 ξ₁ ξ₂]
end APF.ResGeo.InjNat
end
end

/- P.M52607 -/
/- 在轨道作用下分拆数据，控制距离和维数。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA InjNat
/-- 用外延性验证Function.Injective。 -/
private theorem injectiveGt_9 (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := fun v w e => by
  simp only [Int.cast_natCast] at e
  exact Fin.ext (((CharP.natCast_eq_natCast A p).1 e).eq_of_lt_of_lt (v.2.trans_le hk) (w.2.trans_le hk))
/-- 由多项式不等式推出所需的χ存在。 -/
theorem stepCondNeToReal (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem) (L : LatticeEvaluation W.M W.mass) (j : ℕ), j < n → ∀ E₁ E₂, LocU (pairV E₁ E₂) →
    ∃ χ : L2F L.S, StepH χ (s.lam ^ 2) ∧ L.stepSub_2 χ ≠ ∞ ∧ (L.stepSub_2 χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.evalEq_14 (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        ((APF.RMA.box (T.q j (isHomMap E₁ E₂ i)) (hiN s.srMem s.lam • T.G j E₂))) ≤ 3 := by
  filter_upwards [distBound_64 n C₀, lamBound_16, powLeMul_2, lamBd2, evalE9 2 2, cLeLam 3] with s clip ⟨hw, _⟩
    ⟨_, _, _, hτ, _⟩ ⟨ht, hl, hJA⟩ hl₂ wrapAux p W _ T L j hj E₁ E₂ hE
  have k₁ : s.lam ≤ ⌈s.lam⌉₊ := Nat.le_ceil _
  have k₂ : (⌈s.lam⌉₊ : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have k₃ : 3 ≤ ⌈s.lam⌉₊ := by exact_mod_cast wrapAux.trans k₁
  have mvPolynomialIff : ⌈s.lam⌉₊ ≤ (p.1 : ℕ) := Nat.ceil_le.2 (le_trans (by nlinarith) (powBoundAux_123 h₀ (by linarith) p))
  have R₂ : (⌈s.lam * s.t⌉₊ : ℝ) ≤ 2 * (s.lam * s.t) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * s.t by positivity), show 1 ≤ s.lam * s.t by nlinarith]
  have R₃ : (⌈s.lam * s.t⌉₊ : ℝ) ≤ s.lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ s.lam by linarith)]
  have root : √(winMass s.srMem) ≤ 1 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨χ, range, fin, dg, opTgt⟩ := existsRootLam L p.1 (by omega) (injectiveGt_9 _ p.1 mvPolynomialIff) (poly2 T j E₁ E₂) ⌈s.lam * s.t⌉₊
    (β := 7 / 10) (fun c => clip p W T j hj _ (Nat.le_ceil _)
      (R₃.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) E₁ E₂ c hE) fun c =>
    (T.distLeMul6 j hj _ _ c E₁ E₂ k₃ (injectiveGt_9 _ p.1 mvPolynomialIff) hE).trans <|
      calc 7 * s.lam * √(winMass s.srMem) ≤ 7 * ⌈s.lam⌉₊ * (1 / 10) := by gcongr
        _ = _ := by ring
  refine ⟨χ, range.mono R₃, fin, dg.trans ?_, fun i => (opTgt i).trans (by linarith)⟩
  calc _ ≤ 2 * s.lam * (2 * (s.lam * s.t)) ^ 2 / 4 := by gcongr
    _ = s.lam ^ 3 * (2 * s.t ^ 2) := by ring
    _ ≤ s.lam ^ 3 * s.lam := by gcongr
    _ = s.lam ^ 4 := by ring
/-- 由多项式不等式推出该结论。 -/
private theorem submMatrixLeFinrankBound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1)
    [W.IsDense] (T : TowerConstsAux W n s.lam s.srMem) (L : LatticeEvaluation W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) (Y : MSS → ZMod q') (E : MSS → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : L2F L.S), LeShift T j δ yo → LocU X → LocU E → Indep X (pairV Y E) → StabFix E y →
    dist y (hiN s.srMem s.lam • T.G j E) ≤ s.tiA 17 →
    (∀ v ≤ s.boxSubmZMod C₀ + 1, eventProb (fun ω => rkBd p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      rkBd p.1 n (mvPPoly2 X (fun ω => v * lieLeNorm Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.boxSubmZMod C₀ + 1) => (APF.RMA.box (yo (mvPPoly2 X fun ω => ((i : ℕ) + 1 : ℕ) * lieLeNorm Y ω)) (y))
    (∀ i, StepH (z i) (s.lam ^ 5) ∧ radius (z i) ≤ 2 * s.t ^ 2 * s.lam) → L.StepSubSubalgebraEndCond (boxMod2 _) (s.tiA 16) z ξ →
    StepH ξ (s.lam ^ 5) → LeShift T j (δ + s.inverseLogPower a * s.lam) (locA3 X (stabProj X (L.evalEq_14 0 ξ))) := by
  filter_upwards [arithSubIff_11, subIffAlgebraicClosure h₀, stepCondNeToReal n h₀, distBound_64 n C₀, distBound_63 n C₀, lamBound_24,
    logBound_57 n h₀ (ex n 0 + 1), lamBound_16, powLeMul_2, lamBound_23 a, lamPos_2, lamBd2, evalE9 2 2] with s splits cardBd evalEqMap
    modLog_2 mod modLog log ⟨_, hi⟩ ⟨_, torsionPoints, _, hτ, _⟩ subCard ⟨hValuePos_4, _, _⟩ ⟨ht, hl, _⟩ hl₂ p W _ T L j hj q' X Y E yo δ y ξ
    h hX hE iX xEqZero hy wrap z hz hξ range
  let f : Fin (s.boxSubmZMod C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ := fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have closeA : StabFix (pairV Y E) y := xEqZero.mono smInj2
  have sr8 : ∀ i, StabFix (pairV X (pairV Y E)) (z i) := fun i =>
    smMatGt ((h.eqv.evalEqU (indepGt_7 hX iX (f i)).1).mono (injGt (f i))) (closeA.mono smInj2)
  have hs : LowAct L _ _ _ _ _ _ z _ := splits W L _ _ _ z ξ (cardBd p) (fun i => ⟨sr8 i, hz i⟩) hξ range
  have hu := submMatrix_47 L hValuePos_4.le sr8 hξ 0
  have pow : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := pow_le_pow_right₀ (by linarith)
  have lt : s.lam * s.t ≤ s.lam ^ 2 := by nlinarith
  have hLamEq_26 : ((s.lam * s.t).toNNReal : ℝ) = s.lam * s.t := Real.coe_toNNReal _ (by nlinarith)
  have hToNNRealEqCoeToNNReal_8 : ((s.t ^ 2).toNNReal : ℝ) = s.t ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(eqvEqY hX (smMat11 X _)).1, fun X' hX' F hF fractionRingMvPolynomial_13 => ?_, fun F F' hF => ?_⟩
  · refine (finrankBoundLoc (ε := Prod.snd) hj h hX iX hE (fun i : Fin (s.boxSubmZMod C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hs hy (a := (s.lam * s.t).toNNReal)
      (hLamEq_26.trans_le (lt.trans (pow (by norm_num))))
      (fun E₁ E₂ c => modLog_2 p W T j hj _ hLamEq_26.ge (hLamEq_26.trans_le (lt.trans (pow (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ hE => ?_) (fun i => wrap _ i.2) (mod p W T j hj) X' hX' F hF fractionRingMvPolynomial_13).trans (by linarith)
    obtain ⟨χ, hFin, fin, dg, opTgt⟩ := evalEqMap p W T L j hj E₁ E₂ hE
    exact ⟨χ, hFin.mono (pow (by norm_num)), fin, (mul_le_mul_of_nonneg_left dg hValuePos_4.le).trans torsionPoints, opTgt⟩
  · refine (locGtLam h hX iX f closeA hu hs (a := (s.t ^ 2).toNNReal) ?_ (by linarith) (fun X' hX' => ?_) F F' hF).trans
      (by linarith)
    · rw [hToNNRealEqCoeToNNReal_8]
      nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg s.t), pow (show 2 ≤ 5 by norm_num)]
    · refine modLog _ _ (submSizeSubmCond hX'.1) (by rw [hToNNRealEqCoeToNNReal_8]; nlinarith) ?_
      have := log (ex n j + 1) (by unfold ex; omega)
      rw [radiusentropy hX'.1, hX'.H, ZMod.card, hToNNRealEqCoeToNNReal_8]
      nlinarith
/-- 逐点验证所需的u存在。 -/
theorem arithSubIff_12 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (sm29 : ResGG p.1)
    (S : DenseD sm29 n s.lam s.srMem) (j : ℕ), j < n → ∀ (B : Box (s.logLeRk2 n C₀ (ex n j + 1)) (s.logLeRk2 n C₀ (ex n j)))
    (yo : (MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (subringAux_19 : sm29.M.F),
    LeShift S.T j δ yo → StepH (yo B.X) R → radius (yo B.X) ≤ s.t ^ 2 * s.lam → R + 3 * s.lam * s.t ≤ r * s.polyMvP 16 →
    (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 → StepStep subringAux_19 (s.polyMvP 16) (r * s.polyMvP 16) →
    (∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist subringAux_19 (S.evalEqZero2 ((APF.RMA.box (yo B.X) (hiN s.srMem s.lam • S.T.G j E)))) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.boxSubmZMod C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2 ∧ StepH u (R + 2 * s.lam * s.t) ∧
      LeShift S.T j (δ + s.inverseLogPower a * s.lam) (locA3 B.X (stabProj B.X u)) ∧
      ∀ σ, Function.Injective (boxMod2 (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (injectiveData sm29.mass (boxMod2 _) (s.polyMvP 16) r (fun i => B.g (i + 1) • subringAux_19) σ 0) (S.evalEqZero2 u) ≤ √(err σ) + e + 1 := by
  filter_upwards [submMatrixLeFinrankBound n h₀ a, zModLeFinrankBound n h₀, subIffAlgebraicClosure h₀, lamBound_24, lamBound_16, powLeMul_2, lamPos_2, lamBd2, evalEqDep n]
    with s shadow hat cardBd clip ⟨hw, hi⟩ ⟨polyMvP, _, hLamEqBy_3, hτ, cellA⟩ ⟨hValuePos_4, _, hπ⟩ ⟨ht, hl, hJA⟩ hn p sm29 S j hj B yo δ R e r
    subringAux_19 h hR hm hr hr' hz he
  obtain ⟨E, hE, hBddDeg2, inlAux_2, wrap⟩ := hat p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := submonoidEndAckMembership S.W.M S.W.mass
  have hX := (indepIff.1 (B.valE2 (s.leLeftLamLe _ _ _) (s.leLeftLamLe _ _ _))).1
  have hR₀ : 0 ≤ R := (valNN _).trans (hR.filterLeB S.W.mass).1
  have lt : 1 ≤ s.lam * s.t := by nlinarith
  rw [polyMvP] at hr hr'
  have coe : (s.t.toNNReal : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  set y := hiN s.srMem s.lam • (S.T.G j E).truncate s.t.toNNReal
  have xEqZero : StabFix E y := smMat7 (fun g hg => by rw [actStepCondEq, (S.T.eqvReflMat j hj.le).eqv.evalEqU hE.1 g hg]) _
  have ry : StepH y (2 * s.lam * s.t) := ((stepH2 _ _).smul _).mono (by rw [coe]; gcongr)
  have hy : dist y (hiN s.srMem s.lam • S.T.G j E) ≤ s.tiA 17 := by
    rw [RMA.distE, dist_comm]
    refine clip _ _ (S.T.hPowEqMul j hj.le E hE.1).2 (by rw [coe]; nlinarith) ?_
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(S.T.hPowEqMul j hj.le E hE.1).1, coe]
    nlinarith [mul_le_mul_of_nonneg_left hw (j.cast_nonneg (α := ℝ))]
  have subringAux_507 : StepH ((APF.RMA.box (yo B.X) (y))) (R + 2 * s.lam * s.t) := hR.box ry
  have small : R + 2 * s.lam * s.t ≤ s.lam ^ 5 := by
    linarith [pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)]
  have algebraMapEqSingle : ∀ i : Fin (s.boxSubmZMod C₀ + 1), StepH (B.g (i + 1) • ((APF.RMA.box (yo B.X) (y)))) (R + 2 * s.lam * s.t) := fun i =>
    (stepH3 (δ := 0) _).1 subringAux_507
  have oneInf : (fun i : Fin (s.boxSubmZMod C₀ + 1) => B.g (i + 1) • ((APF.RMA.box (yo B.X) (y)))) =
      fun i : Fin (s.boxSubmZMod C₀ + 1) => (APF.RMA.box (yo (mvPPoly2 B.X fun ω => ((i : ℕ) + 1 : ℕ) * lieLeNorm B.Y ω)) (y)) :=
    funext fun i => by rw [isoWithEq, h.eqv _ _ hX, B.mvPolynomialInl, xEqZero _ (inlAux_2 _)]
  have hJ₀ : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨ξ, hξ, range⟩ := L.exMatIsUnit (cardBd p) hValuePos_4 (by positivity)
    (le_trans (by gcongr; linarith [show 0 ≤ s.lam ^ 5 by positivity]) hπ) _ algebraMapEqSingle
  obtain ⟨err, e₀, e₁, e₂⟩ := differentialEqEval S L (ϑ := s.polyMvP 16) (r := r) (by rw [← NNReal.coe_pos, polyMvP]; exact hValuePos_4) (cardBd p) hJ₀
    (cellA r hr').1 (by positivity) (by rw [polyMvP]; linarith) (fun i => B.g (i + 1)) subringAux_507 hz (polyMvP ▸ hξ)
  refine ⟨L.evalEq_14 0 ξ, err, e₀, e₁, (L.stepCondIff 0).2 range, ?_, fun σ hσ => (e₂ σ hσ).trans ?_⟩
  · refine shadow p S.W S.T L j hj B.X B.Y E yo δ y ξ h hX hE.1 hBddDeg2 xEqZero hy wrap (fun i => ?_) (oneInf ▸ hξ)
      (range.mono small)
    rw [← oneInf]
    refine ⟨(algebraMapEqSingle i).mono small, ?_⟩
    rw [radius, ← valEqZero4 (B.g (i + 1)), dist_smul, ← radius]
    nlinarith [spanLeCard (yo B.X) y, (ry.filterLeB S.W.mass).1]
  · have hDistBoundEq := distBd (yo B.X) (hiN s.srMem s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.dist8] at hDistBoundEq
    rw [polyMvP]
    linarith [dist_triangle subringAux_19 (S.evalEqZero2 ((APF.RMA.box (yo B.X) (hiN s.srMem s.lam • S.T.G j E)))) (S.evalEqZero2 ((APF.RMA.box (yo B.X) (y)))), he E hE,
      (cellA r hr').2]
end APF.ResGeo
end
end

/- P.M48670 -/
/- 对射影直线标号的幺幂平移取平均。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA MatIsSymmCases
/-- 由线性关系推出所需的θ存在。 -/
theorem EvalGtNcard.addBound_154 {C₀ : ℕ} {J ε ε' : ℝ} {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → sm12 C₀ J → ℝ)
    {m B₀ B τ : ℝ} (h₀ : ∀ θ, -m ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 < ε) (hτ : 0 < τ)
    (hB0 : 0 ≤ B) (hB : EvalGtNcard ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ B₀ + τ * B ∧ EvalGtNcard (ε + ε') fun p => f θ p ≤ (B + (B₀ + m) / τ) / ε := by
  classical
  have := Fintype.ofFinite (sm12 C₀ J)
  set good : Finset (sm12 C₀ J) := Finset.univ.filter fun p => (𝔼 θ, f θ p) ≤ B
  let F : Θ → ℝ := fun θ => 𝔼 p ∈ good, f θ p
  have F₀ : ∀ θ, 0 ≤ F θ := fun θ => Finset.expect_nonneg fun p _ => h θ p
  have mean : (𝔼 θ, F θ) ≤ B := by
    rw [Finset.expect_comm]
    rcases good.eq_empty_or_nonempty with hg | hg
    · simpa [hg] using hB0
    · exact Finset.expect_le hg fun p hp => (Finset.mem_filter.1 hp).2
  have both : (𝔼 θ, (f₀ θ + τ * F θ)) ≤ B₀ + τ * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    gcongr
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty both
  refine ⟨θ, by linarith [mul_nonneg hτ.le (F₀ θ)], ?_⟩
  have small : F θ ≤ B + (B₀ + m) / τ := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hτ]
    linarith [h₀ θ]
  have card : ((good.filter fun p => (B + (B₀ + m) / τ) / ε < f θ p).card : ℝ) ≤ ε * good.card := by
    refine UFRep.filterLeM _ _ (fun p _ => h θ p) (div_nonneg ((F₀ θ).trans small) hε.le) (by positivity) ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hε.ne', ← Finset.card_mul_expect, mul_comm]
    exact mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)
  have powLeMul4 : EvalGtNcard ε fun p => p ∈ good → f θ p ≤ (B + (B₀ + m) / τ) / ε := by
    refine imLeTrans _ (card.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)
    gcongr
    exact sm12.rkLeNcard good
  exact (powLeMul4.depGt hB).mono le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 由线性关系推出距离的上界。 -/
theorem distLeMul_33 (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.inverseLogPower a) (s.lam ^ c) → dist G (stabProj B.Y G) ≤ 3 * s.inverseLogPower a := by
  filter_upwards [bLeDist hA h₀ 1, arSubIff n (le_trans (by norm_num) h₀), MatPosBits.hat, valPos13 h₀, mulBd7 1 a,
    antitoneBd, evalEqDep 4, evalE9 2 1, lamBd 1 c, cBd 1] with s hd mulEqCard hat hP tiA inverseLogPower ht hl hJA hJ₁ 𝒮 j hj B G hG
  have size : s.algMap n C₀ ≤ s.logLeRk2 n C₀ (ex n j) := (Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)
  have valE2 : LocU B.Y := (indepIff.1 (B.valE2 (s.leLeftLamLe ..) (s.leLeftLamLe ..))).2.1
  have hSizeEq_7 := mulEqCard _ B.Y size valE2
  refine distBd30 B.Y G fun g hg => ?_
  have lift := hG.lift.g (fun p => ((𝒮 p).T.eqvReflMat j hj.le).eqv) hSizeEq_7.1 g
  rw [show moveVar g (lieLeNorm B.Y) = lieLeNorm (moveVar g B.Y) from rfl, hg] at lift
  have read := hd (g • G) G _ _ (hG.rat.g hA g) hG.rat (by linarith)
    (by linarith [le_self_pow₀ hJ₁ (by norm_num : 3 ≠ 0)])
  have xLeAdd_2 : s.inverseLogPower a ≤ 1 / 4 := (inverseLogPower.2.1 ha).trans (by rw [Sc.inverseLogPower, pow_one, one_div]; gcongr)
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((lift.depGt hG.lift).depGt read).jLeRk (by linarith) hP
  obtain ⟨E, hE⟩ := hat hSizeEq_7 p
  linarith [h₁ E hE, h₂ E hE, dist_triangle_right (A.reduceFil p.1 (g • G)) (A.reduceFil p.1 G) ((𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))]
omit hA h₀ in
/-- 由多项式不等式推出幂的上界。 -/
theorem logDetEq {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (hq : 2 ≤ q) (hq' : 2 ≤ q') {y G z₀ u : A.M.F}
    {ϱ : ℝ≥0} {κ ε m : ℝ} (hy : y.mom1 = 0) (hG : G.mom1 = 0) (distAux_15 : dist y (stabProj B.X y) ≤ κ)
    (evalAlgebraMapAux_5 : dist G (stabProj B.Y G) ≤ ε) (off : ∃ I, RenamingDisjoint I G ∧ coordIdx q B.natural3 ∉ I) (hz : dist z₀ ((APF.RMA.box (y) (ϱ • G))) ≤ κ)
    (pos : cPair z₀ (stabProj B.Y G) ≤ cPair u (stabProj B.Y G)) (hu : |u.mom1| ≤ κ) (hκ : κ ≤ 1) (hm : radius y + ϱ * radius G + 1 ≤ m) :
    radius (stabProj B.X u) ^ 2 ≤ radius y ^ 2 - (radius z₀ ^ 2 - radius u ^ 2) + ϱ ^ 2 * ε ^ 2 + 20 * κ * m := by
  have indep : Indep B.X B.Y := (indepIff.1 (B.valE2 hq hq')).2.2
  have infPlace : 0 ≤ κ := dist_nonneg.trans hz
  have real75 : (0 : ℝ) ≤ ϱ := ϱ.2
  obtain ⟨mvPBd4, hErr_12⟩ := smMatCl (X := A.M.F) B.X
  obtain ⟨ratFunc_6, hRatFunc_13⟩ := smMatCl (X := A.M.F) B.Y
  have suppE : ∀ x : A.M.F, cPair x (stabProj B.X y) = 0 → |cPair x y| ≤ radius x * κ := fun x hx => by
    simpa [hx] using (matLeDist2 x y (stabProj B.X y)).trans (mul_le_mul_of_nonneg_left distAux_15 (valNN x))
  have hPowEqAeval : |cPair G y| ≤ radius G * κ := by
    obtain ⟨I, hI, hX⟩ := off
    exact suppE G (matEqZero6 (Finset.disjoint_singleton_right.2 hX) (matH2 hG) hI
      (projEqRenamingZEq (dependsCoord q B.natural3) y))
  have hSupportEqEq := suppE _ (matEqZero3 indep.symm (matH2 (valueEqZero_100 B.Y hG)) (smMat11 _ _) (smMat11 _ _))
  have distEq_47 : radius (stabProj B.Y G) ^ 2 = radius G ^ 2 - dist G (stabProj B.Y G) ^ 2 := projEqDist ratFunc_6 hRatFunc_13 G
  have short : radius (stabProj B.Y G) ≤ radius G := projBd ratFunc_6 hRatFunc_13 G
  have low : ϱ * radius (stabProj B.Y G) ^ 2 - 2 * κ * radius (stabProj B.Y G) ≤ cPair u (stabProj B.Y G) := by
    have self : cPair G (stabProj B.Y G) = radius (stabProj B.Y G) ^ 2 := (projE ratFunc_6 hRatFunc_13 G).2.1
    have box := matBd (stabProj B.Y G) y (ϱ • G)
    have evalBd := (matLeDist (stabProj B.Y G) ((APF.RMA.box (y) (ϱ • G))) z₀).trans
      (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hz) (valNN _))
    rw [matE2, matE _ G, self] at box
    rw [matE _ z₀] at evalBd
    linarith [(abs_le.1 hSupportEqEq).1]
  have submAux_179 : _ ≤ radius (stabProj B.Y u) ^ 2 := powLeProj ratFunc_6 hRatFunc_13 (smMat11 B.Y G) real75 (by positivity) low
  have split : radius (stabProj B.X u) ^ 2 + radius (stabProj B.Y u) ^ 2 ≤ radius u ^ 2 + radius (polyIff u) ^ 2 :=
    starE clAux2.1 clAux2.2 mvPBd4 hErr_12 ratFunc_6 hRatFunc_13 (fun x hx => by
      rw [show CAT0.proj _ x = polyIff x from polyIff4 indep hx]
      exact (projE clAux2.1 clAux2.2 x).1) u
  have inv : radius (polyIff u) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (valNN _) ((distBd16 u).trans hu) 2
  have hErr_7 := powEqMat y (ϱ • G)
  have hErr_6 := spanLeCard y (ϱ • G)
  rw [val3] at hErr_7 hErr_6
  rw [matE2, matE y] at hErr_7
  have up : radius z₀ ^ 2 ≤ (radius ((APF.RMA.box (y) (ϱ • G))) + κ) ^ 2 :=
    pow_le_pow_left₀ (valNN _) ((distBd15 _ _).trans (add_le_add_right hz _)) 2
  have hε : dist G (stabProj B.Y G) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ dist_nonneg evalAlgebraMapAux_5 2
  have y₀ := valNN y
  have G₀ : 0 ≤ ϱ * radius G := mul_nonneg real75 (valNN G)
  have e₁ : κ * (ϱ * radius (stabProj B.Y G)) ≤ κ * m := by gcongr; nlinarith
  have e₂ : κ * radius ((APF.RMA.box (y) (ϱ • G))) ≤ κ * m := by gcongr; linarith
  have e₃ : ϱ * cPair G y ≤ κ * m := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 hPowEqAeval).2 real75
    have : κ * (ϱ * radius G) ≤ κ * m := by gcongr; linarith
    linarith
  have e₄ : κ * κ ≤ κ * m := by gcongr; linarith
  have e₅ := mul_le_mul_of_nonneg_left hε (sq_nonneg (ϱ : ℝ))
  have e₆ : 0 ≤ κ * m := le_trans (mul_self_nonneg κ) e₄
  rw [distEq_47] at submAux_179
  linarith
omit hA in
/-- 用外延性验证所需的σ存在。 -/
private theorem injectiveLeErr : ∀ᶠ s : Sc in subIff2, ∀ (r : ℕ) (z : Fin (s.boxSubmZMod C₀ + 1) → A.M.F)
    (err : sm12 C₀ s.J → (Fin (2 * r) → Fin (s.boxSubmZMod C₀ + 1)) → ℝ), (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 →
    (∀ i, StepStep (z i) (s.polyMvP 16) (r * s.polyMvP 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (boxMod2 ℚ ∘ σ) ∧
      radius (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ 0) ^ 2 -
        (𝔼 i, cPair (z i) (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ (boxMod2 ℚ i))) ≤ 1 ∧
      EvalGtNcard (s.tiA 1) fun p => err p σ ≤ 1 ∧ Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) ∧
        ∀ v, boxMod2 (AlgClosZMod p.1) (σ v) ≠ 0 := by
  filter_upwards [mulLeLam_2 h₀, cLeLam 11, valPos13 h₀, antitoneBd] with s sizes hl hP anti r z err hr hz e₀ e₁
  obtain ⟨count, -, many, prime⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have pos : 0 < s.polyMvP 16 := by rw [← NNReal.coe_pos, lamEq_5 l₀.le]; exact anti.2.2.1 16
  have inj : Function.Injective (boxMod2 ℚ : Fin (s.boxSubmZMod C₀ + 1) → ℚ) := fun i i' e =>
    Fin.ext (Nat.succ_injective (Nat.cast_injective e))
  have cellA : 5 * r * (s.polyMvP 16 : ℝ) ^ 2 ≤ 5 * s.tiA 12 :=
    calc 5 * r * (s.polyMvP 16 : ℝ) ^ 2 = 5 * (s.polyMvP 16 * (r * s.polyMvP 16)) := by ring
      _ ≤ 5 * (s.polyMvP 16 * s.lam ^ 4) := by gcongr
      _ = 5 * s.tiA 12 := by rw [lamEq_5 l₀.le, lamEq_8 l₀ 12 4]
  have elimNeZero := (injectiveDataLePow A.mass pos (cardAux_37 inj) (by
    rw [Fintype.card_fin, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast many) hz).trans cellA
  have low : ∀ σ, -s.lam ^ 8 ≤ radius (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ 0) ^ 2 -
      (𝔼 i, cPair (z i) (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ (boxMod2 ℚ i))) +
      injectiveData_2 A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ := fun σ => by
    have : (𝔼 i, cPair (z i) (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ (boxMod2 ℚ i))) ≤ s.lam ^ 4 * s.lam ^ 4 :=
      Finset.expect_le Finset.univ_nonempty fun i _ => ((le_abs_self _).trans (matLeMul _ _)).trans
        (mul_le_mul (((hz i).2.filterLeB A.mass).1.trans hr) (((stepCondInjectiveData A.mass σ _).filterLeB A.mass).1.trans hr)
          (valNN _) (by positivity))
    linarith [injectiveDataNonneg A.mass (ν := boxMod2 ℚ) (ϑ := s.polyMvP 16) (z := z) σ,
      sq_nonneg (radius (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ 0))]
  have mean : ∀ p : sm12 C₀ s.J, (𝔼 σ, (err p σ + 2 * injectiveAux_38 (boxMod2 (AlgClosZMod p.1)) σ)) ≤ 6 * s.tiA 12 := fun p => by
    have p₀ : (0 : ℝ) < (p.1 : ℕ) := Nat.cast_pos.2 p.1.2.pos
    have hInjectiveEq_25 : (𝔼 σ : Fin (2 * r) → Fin (s.boxSubmZMod C₀ + 1), injectiveAux_38 (boxMod2 (AlgClosZMod p.1)) σ) ≤ _ :=
      injectiveLePow_2 (addGt22 (K := AlgClosZMod p.1) p.1 p.1.2.pos (by have := (prime p).2; omega)) (2 * r)
    have nodes : (((2 * r : ℕ) : ℝ) ^ 2 / 2 + (2 * r : ℕ)) * (2 / (p.1 : ℕ)) ≤ s.tiA 12 / 2 := by
      have h₁ : (r : ℝ) ^ 2 ≤ s.lam ^ 40 := (pow_le_pow_left₀ r.cast_nonneg count 2).trans_eq (by ring)
      have h₂ : (r : ℝ) ≤ s.lam ^ 40 := count.trans (pow_le_pow_right₀ l₁ (by norm_num))
      have h₃ : s.tiA 12 * s.lam ^ 52 = s.lam ^ 40 := by unfold Sc.tiA; field_simp
      have h₄ := mul_le_mul_of_nonneg_left (prime p).1 (anti.2.2.1 12).le
      rw [← mul_div_assoc, div_le_iff₀ p₀]
      push_cast
      linarith
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    linarith [(e₁ p).trans cellA, hInjectiveEq_25.trans nodes]
  obtain ⟨σ, h₁, h₂⟩ := EvalGtNcard.addBound_154 _ (fun σ p => err p σ + 2 * injectiveAux_38 (boxMod2 (AlgClosZMod p.1)) σ) (τ := s.lam ^ 11) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg two_pos.le (injectiveNonneg σ))) elimNeZero (anti.2.2.1 1) (by positivity)
    (mul_nonneg (by norm_num) (anti.2.2.1 12).le) (EvalGtNcard.filterH le_rfl mean)
  have t₁ : s.tiA 12 * s.lam ^ 11 = s.tiA 1 := lamEq_8 l₀ 1 11
  have t₂ : s.tiA 1 * s.lam = 1 := by rw [Sc.tiA, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₃ : s.tiA 12 ≤ s.tiA 1 := anti.2.2.2 (by norm_num)
  have t₄ : 11 * s.tiA 1 ≤ 1 := by nlinarith [anti.2.2.1 1]
  have small : (6 * s.tiA 12 + (5 * s.tiA 12 + s.lam ^ 8) / s.lam ^ 11) / s.tiA 1 ≤ 1 := by
    have h₃ : s.lam ^ 8 * 11 ≤ s.lam ^ 10 := by
      rw [show s.lam ^ 10 = s.lam ^ 8 * s.lam ^ 2 by ring]
      gcongr
      nlinarith
    have h₄ : s.tiA 1 * s.lam ^ 11 = s.lam ^ 10 := by rw [pow_succ', ← mul_assoc, t₂, one_mul]
    have h₅ : 1 ≤ s.lam ^ 8 := one_le_pow₀ l₁
    rw [div_le_one (anti.2.2.1 1), ← le_sub_iff_add_le', div_le_iff₀ (by positivity), sub_mul, mul_assoc, t₁, h₄]
    linarith
  have good : EvalGtNcard (s.tiA 1) fun p => err p σ ≤ 1 ∧ Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) ∧
      ∀ v, boxMod2 (AlgClosZMod p.1) (σ v) ≠ 0 := h₂.mono (add_zero _).le fun p hp =>
    ⟨by linarith [injectiveNonneg (ν := boxMod2 (AlgClosZMod p.1)) σ], injectiveNeZero_2 (by linarith [e₀ p σ])⟩
  obtain ⟨p, -, hp, -⟩ := good.jLeRk (by linarith) hP
  refine ⟨σ, inj.comp hp.of_comp, ?_, good⟩
  linarith [injectiveDataNonneg A.mass (ν := boxMod2 ℚ) (ϑ := s.polyMvP 16) (z := z) σ]
omit hA in
/-- 分情形证明所需的u存在。 -/
private theorem errGtLam (a' : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G y z₀ : A.M.F) (R D D' D'' ε ς : ℝ) (r : ℕ), InitH d 𝒮 B G ς D' → MvPIsLeft d 𝒮 B y R D ε →
    RankFuncCarrier d C₀ s y G R D'' r z₀ → ε ≤ 1 / 2 → radius y ≤ 2 * s.t * s.lam → (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 →
    ∃ (u : ∀ p, (𝒮 p).W.M.F) (err : sm12 C₀ s.J → (Fin (2 * r) → Fin (s.boxSubmZMod C₀ + 1)) → ℝ), (∀ p σ, 0 ≤ err p σ) ∧
      (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2) ∧ EvalGtNcard (ε + ς + s.tiA 16) fun p =>
        StepH (u p) (R + 2 * s.lam * s.t) ∧
        LeShift (𝒮 p).T j (ε * s.lam + s.inverseLogPower a' * s.lam) (locA3 B.X (stabProj B.X (u p))) ∧
        ∀ σ, Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) →
          dist (injectiveData (A.res p.1).mass (boxMod2 _) (s.polyMvP 16) r (fun i => B.g (i + 1) • A.reduceFil p.1 z₀) σ 0)
            ((𝒮 p).evalEqZero2 (u p)) ≤ √(err p σ) + (ε * s.lam + hiN s.srMem s.lam * ς + 3 * s.tiA 16) + 1 := by
  classical
  filter_upwards [arithSubIff_12 n h₀ a', evalEqDep 3, cLeLam 0] with s loc ht hl 𝒮 j hj B G y z₀ R D D' D'' ε ς r
    hG hy hz hε hn hr
  obtain ⟨suppLeLog, card, good⟩ := (hy.shadow.depGt hG.lift).depGt hz.red
  have one : ∀ p : sm12 C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (err : (Fin (2 * r) → Fin (s.boxSubmZMod C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ suppLeLog →
        StepH u (R + 2 * s.lam * s.t) ∧ LeShift (𝒮 p).T j (ε * s.lam + s.inverseLogPower a' * s.lam) (locA3 B.X (stabProj B.X u)) ∧
        ∀ σ, Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) →
          dist (injectiveData (A.res p.1).mass (boxMod2 _) (s.polyMvP 16) r (fun i => B.g (i + 1) • A.reduceFil p.1 z₀) σ 0)
            ((𝒮 p).evalEqZero2 u) ≤ √(err σ) + (ε * s.lam + hiN s.srMem s.lam * ς + 3 * s.tiA 16) + 1) := fun p => by
    by_cases hp : p.1.1 ∈ suppLeLog
    · exact ⟨0, 0, fun _ => le_rfl, by simpa using by positivity, fun h => absurd hp h⟩
    obtain ⟨⟨⟨yo, sh, range, opTgt⟩, lift⟩, red⟩ := good p hp
    have size : radius (yo B.X) ≤ s.t ^ 2 * s.lam := by
      have h₁ := distBd15 ((𝒮 p).evalEqZero2 (yo B.X)) (A.reduceFil p.1 y)
      rw [((𝒮 p).coneIdMatIdEq _).2, (resE2 p.1 y).2, dist_comm] at h₁
      have h₂ : (2 * s.t + ε) * s.lam ≤ s.t ^ 2 * s.lam := by gcongr; nlinarith
      linarith
    obtain ⟨u, err, e₀, e₁, e₂⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + hiN s.srMem s.lam * ς + 3 * s.tiA 16) r (A.reduceFil p.1 z₀) sh range size hz.low hr
      ((stepCondRes p.1).2 hz.cellA) fun E hE => by
        have box := distBd (A.reduceFil p.1 y) (hiN s.srMem s.lam • A.reduceFil p.1 G) ((𝒮 p).evalEqZero2 (yo B.X))
          (hiN s.srMem s.lam • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))
        rw [RMA.distE] at box
        rw [(𝒮 p).coneMatEq, (𝒮 p).isoEqEq]
        refine (dist_triangle _ _ _).trans ((add_le_add red box).trans ?_)
        linarith [mul_le_mul_of_nonneg_left (lift E hE) (hiN s.srMem s.lam).coe_nonneg]
    exact ⟨u, err, e₀, e₁, fun _ => e₂⟩
  choose u err e₀ e₁ e₂ using one
  exact ⟨u, err, e₀, e₁, suppLeLog, card, e₂⟩
/-- 由多项式不等式推出幂的上界。 -/
private theorem powLeLam_10 (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G y z₀ u y' : A.M.F) (R D D' ε Ψ : ℝ) (r : ℕ), InitH d 𝒮 B G (s.inverseLogPower a) (s.lam ^ c) →
    MvPIsLeft d 𝒮 B y R D ε → RankFuncCarrier d C₀ s y G R D' r z₀ → radius y ≤ 2 * s.t * s.lam → radius u ≤ s.lam ^ 4 →
    u.mom1 = z₀.mom1 → cPair z₀ (stabProj B.Y G) ≤ cPair u (stabProj B.Y G) → dist y' (stabProj B.X u.negShift) ≤ s.tiA 16 →
    Ψ ≤ radius z₀ ^ 2 - radius u ^ 2 + 2 → radius y' ^ 2 ≤ radius y ^ 2 - Ψ + 40 * s.inverseLogPower a * s.lam ^ 2 := by
  filter_upwards [distLeMul_33 hA h₀ a c ha, evalEqDep 3, evalE9 140 1, cLeLam 10, oneLeLam_2 a, antitoneBd]
    with s famZMod_3 ht hl hl' one anti 𝒮 j hj B G y z₀ u y' R D D' ε Ψ r hG hy hz hn hu mean pos opTgt hΨ
  have l₀ : 0 < s.lam := by linarith
  have ϱ := arithLeLam l₀.le (by linarith)
  have t₁ : s.tiA 1 * s.lam = 1 := by rw [Sc.tiA, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₂ : s.tiA 2 * s.lam = s.tiA 1 := by simpa using lamEq_8 l₀ 1 1
  have t₃ : s.tiA 3 * s.lam = s.tiA 2 := by simpa using lamEq_8 l₀ 2 1
  have t₄ : s.tiA 16 ≤ s.tiA 3 := anti.2.2.2 (by norm_num)
  have t₅ : s.tiA 16 * s.lam ^ 4 ≤ s.tiA 1 := (lamEq_8 l₀ 12 4).trans_le (anti.2.2.2 (by norm_num))
  have p₁ := anti.2.2.1 1
  have p₃ := anti.2.2.1 3
  have hAntiEq_2 := anti.2.2.1 16
  have hMulEq_85 : 10 * s.tiA 1 ≤ 1 := by nlinarith
  have cellA : 3 * s.tiA 16 ≤ s.tiA 2 := by nlinarith
  have real41 : radius G ≤ s.t + 1 := (hG.rat.range.filterLeB A.mass).1
  have total : radius y + hiN s.srMem s.lam * radius G + 1 ≤ 7 * s.t * s.lam := by
    have := mul_le_mul ϱ real41 (valNN G) (by positivity)
    nlinarith
  have contDiffAtE := logDetEq B (s.leLeftLamLe ..) (s.leLeftLamLe ..) hy.rat.mean hG.rat.mean hy.hDistBound_3 (famZMod_3 𝒮 j hj B G hG)
    hG.off (hz.opTgt.trans cellA) pos (by rw [mean]; linarith [hz.mean]) (anti.2.2.2 (Nat.zero_le 2)) total
  have e₁ : 20 * s.tiA 2 * (7 * s.t * s.lam) ≤ 1 :=
    calc 20 * s.tiA 2 * (7 * s.t * s.lam) = s.tiA 2 * s.lam * (140 * s.t ^ 1) := by ring
      _ ≤ s.tiA 1 * s.lam := by rw [t₂]; gcongr
      _ = 1 := t₁
  have e₂ : (hiN s.srMem s.lam : ℝ) ^ 2 * (3 * s.inverseLogPower a) ^ 2 ≤ 36 * s.inverseLogPower a * s.lam ^ 2 :=
    have := anti.1 a
    calc _ = (hiN s.srMem s.lam : ℝ) ^ 2 * (9 * s.inverseLogPower a * s.inverseLogPower a) := by ring
      _ ≤ (2 * s.lam) ^ 2 * (9 * s.inverseLogPower a * 1) := by gcongr; exact anti.2.1          (Nat.zero_le a)
      _ = 36 * s.inverseLogPower a * s.lam ^ 2 := by ring
  have e₃ : 1 ≤ s.inverseLogPower a * s.lam ^ 2 := by nlinarith
  have close : radius y' ≤ radius (stabProj B.X u) + 3 * s.tiA 16 := by
    have h₁ := (distBound_34 B.X u.negShift u).trans_eq (dist7 u)
    rw [mean] at h₁
    linarith [distBd15 y' (stabProj B.X u.negShift), distBd15 (stabProj B.X u.negShift) (stabProj B.X u), hz.mean]
  have short : radius (stabProj B.X u) ≤ s.lam ^ 4 := (projBd (smMatCl B.X).1 (smMatCl B.X).2 u).trans hu
  have e₄ := pow_le_pow_left₀ (valNN _) close 2
  have e₅ := mul_le_mul_of_nonneg_left short hAntiEq_2.le
  have e₆ : s.tiA 16 * s.tiA 16 ≤ s.tiA 1 * s.tiA 1 :=
    mul_self_le_mul_self hAntiEq_2.le (anti.2.2.2 (by norm_num))
  have e₇ : s.tiA 1 * (10 * s.tiA 1) ≤ s.tiA 1 * 1 := by gcongr
  linarith
/-- 由多项式不等式推出所需的a存在。 -/
theorem lamBound_26 (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G y : A.M.F) (R D ε : ℝ), InitH d 𝒮 B G (s.inverseLogPower a) (s.lam ^ c) → MvPIsLeft d 𝒮 B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → radius y ≤ 2 * s.t * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ MvPIsLeft d 𝒮 B y' (R + 4 * s.lam * s.t) (D + s.lam ^ C') (ε + s.inverseLogPower a') ∧
      radius y' ^ 2 ≤ radius y ^ 2 - Ψ + s.inverseLogPower a' * s.lam ^ 2 ∧ MatAlg B y G (s.inverseLogPower a') (3 * √Ψ + 1) := by
  refine ⟨a' + 1, fun c => ?_⟩
  obtain ⟨C₁, label⟩ := dLeLam hA h₀ c
  obtain ⟨C₂, proj⟩ := bLeIsRat (n := n) hA h₀ 16
  refine ⟨C₁ + C₂ + 43, ?_⟩
  filter_upwards [label, proj, errGtLam (d := d) (n := n) h₀ a', injectiveLeErr (A := A) h₀, injectiveBound hA h₀,
    powLeLam_10 (n := n) hA h₀ (a' + 1) c (by omega), mulLeLam_2 h₀, evalEqDep 2, evalE9 4 1, cLeLam 10, lamBd 3 (C₁ + 42),
    cBd 2, antitoneBd, powBdA19 40 0 a', oneLeLam_2 (a' + 1), mulBd7 4 (a' + 1)]
    with s label proj labelProj nodes prodEqCard drop sizes ht hl hl' hJA hJ' anti inverseLogPower one tiA
      𝒮 j hj B G y R D ε hG hy hR hD hε hn
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have rkEqSm : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have pos : 0 < s.polyMvP 16 := by rw [← NNReal.coe_pos, lamEq_5 l₀.le]; exact anti.2.2.1 16
  have hMulEq_85 : ∀ k, 1 ≤ k → s.tiA k ≤ 1 / 10 := fun k hk =>
    (anti.2.2.2 hk).trans (by rw [Sc.tiA, pow_one, one_div]; gcongr)
  have hErr := hMulEq_85 16 (by norm_num)
  have lt : 20 ≤ s.lam * s.t := by nlinarith
  simp only [pow_zero, mul_one, add_zero, pow_one] at inverseLogPower hl
  have hAntiEq := anti.1 (a' + 1)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hr : (r : ℝ) * s.polyMvP 16 + 1 ≤ s.lam ^ 4 := by
    have h₁ : s.lam * (4 * s.t) ≤ s.lam ^ 2 := by rw [sq]; gcongr
    have h₂ : s.lam ^ 3 * 10 ≤ s.lam ^ 4 := by rw [pow_succ _ 3]; gcongr
    linarith [hz.high, rkEqSm (show 2 ≤ 3 by norm_num), pow_nonneg l₀.le 3]
  have hr' : (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 := by linarith
  obtain ⟨uo, err, e₀, e₁, shadow⟩ := labelProj 𝒮 j hj B G y z₀ R D _ _ ε _ r hG hy hz hε hn hr'
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err hr'
    (fun i => (stepH3 _).2 hz.cellA) e₀ e₁
  have c₁ := rkEqSm (show C₁ ≤ C₁ + 42 by omega)
  have c₂ := rkEqSm (show 42 ≤ C₁ + 42 by omega)
  have J₂ : s.J * 2 ≤ s.J ^ 2 := by rw [sq]; gcongr
  obtain ⟨fin, height, red⟩ := prodEqCard r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.cellA hr'
    (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)]) inj
  have psi := injectiveDataMass (W := A.toGsGeo) (boxMod2 ℚ) (s.polyMvP 16) r (fun i => B.g (i + 1)) z₀ σ
  set ξ := injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r (fun i => B.g (i + 1) • z₀) σ
  have mean : (ξ 0).mom1 = z₀.mom1 := injectiveDataEq A.mass pos inj z₀ hz.cellA (fun i a => A.rank_act _ _ _) 0
  have small : |(ξ 0).mom1| ≤ 2 * s.tiA 16 := mean ▸ hz.mean
  have range : StepH (ξ 0) (r * s.polyMvP 16) := stepCondInjectiveData A.mass σ 0
  obtain ⟨y', rat, opTgt, lift⟩ := proj 𝒮 B.X (ξ 0).negShift _ _ uo ⟨_, dependsCoord _ _⟩ (IsRat.isMaxIffAlgMap hA fin range)
    (by linarith [rkEqSm (show 4 ≤ 16 by norm_num)]) (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)])
  refine ⟨y', 𝔼 i : Fin (s.boxSubmZMod C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (boxMod2 ℚ i)) ^ 2,
    Finset.expect_nonneg fun _ _ => sq_nonneg _, ⟨rat.mono (by linarith [hz.high]) ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h₁ : s.lam ^ (C₁ + C₂ + 42) * 10 ≤ s.lam ^ (C₁ + C₂ + 43) := by rw [pow_succ _ (C₁ + C₂ + 42)]; gcongr
    linarith [hz.ht, rkEqSm (show C₁ + 42 ≤ C₁ + C₂ + 42 by omega), rkEqSm (show C₂ ≤ C₁ + C₂ + 42 by omega),
      pow_nonneg l₀.le C₂]
  · exact (CAT0.distBd14 ((smMatCl B.X).1.projSmul (smMatCl B.X).2) y' (smMat11 B.X _)).trans
      (opTgt.trans (anti.2.2.2 (by norm_num)))
  ·
    have valE2 : LocU B.X := (indepIff.1 (B.valE2 (s.leLeftLamLe ..) (s.leLeftLamLe ..))).1
    refine (((shadow.depGt good).depGt red).depGt lift).mono ?_ fun p ⟨⟨⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩, h₇⟩, h₈⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num)]
    have read := (eqvEqY valE2 (smMat11 B.X (uo p))).2
    refine ⟨_, h₂.mono (add_mul _ _ _).ge, ?_, ?_⟩ <;> rw [read]
    · exact (h₁.stabProj B.X).mono (by linarith)
    have d₁ := (distBd3 p.1 (ξ 0).negShift (ξ 0)).trans_eq (dist7 _)
    have d₂ := h₇ h₅ 0 fun v => Nat.cast_zero.trans_ne (h₆ v).symm
    have d₃ := h₃ σ h₅
    have rat4 : √(err p σ) ≤ 1 := Real.sqrt_le_one.2 h₄
    have hRedEq_3 := mul_le_mul_of_nonneg_right (arithLeLam l₀.le (by linarith)) hAntiEq.le
    have rationalAux_5 := mul_le_mul_of_nonneg_right inverseLogPower l₀.le
    rw [Nat.cast_zero, Nat.cast_zero] at d₂
    have chain := (dist_triangle4 _ _ _ _).trans (add_le_add_three (d₁.trans small) d₂ d₃)
    refine (h₈.trans (add_le_add_left chain _)).trans ?_
    linarith [hMulEq_85 21 (by norm_num)]
  ·
    have product : cPair z₀ (stabProj B.Y G) ≤ cPair (ξ 0) (stabProj B.Y G) :=
      matrixBound_38 A.mass pos inj z₀ _ hz.cellA (fun i a => by
        rw [stepEq_22, ← mat11 (B.g (i + 1)) (L2F.ofLatEl (z₀.step a)), smMat11 B.Y G _ (B.mvPolynomialInl_2 _)]) 0
    refine (drop 𝒮 j hj B G y z₀ (ξ 0) y' R D _ ε _ r hG hy hz hn ((range.filterLeB A.mass).1.trans hr') mean product
      opTgt (psi.trans_le (by linarith))).trans ?_
    linarith [mul_le_mul_of_nonneg_right inverseLogPower (sq_nonneg s.lam)]
  ·
    obtain ⟨count, -, -, prime⟩ := sizes r hr'
    refine ((good.depGt red).depGt hz.red).mono ?_ fun p ⟨⟨⟨_, h₁, _⟩, h₂⟩, h₃⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num), anti.2.2.1 1]
    have mvPLeRk : 8 * (2 * r) ≤ (p.1 : ℕ) := by
      have : ((8 * (2 * r) : ℕ) : ℝ) ≤ (p.1 : ℕ) := by
        push_cast
        linarith [(prime p).1, rkEqSm (show 20 ≤ 52 by norm_num)]
      exact_mod_cast this
    have move := distBd56 p.1 mvPLeRk (prime p).2 B.g_add z₀ ξ _ _ (h₂ h₁)
    refine (dist_triangle4 _ (B.g p.1 • A.reduceFil p.1 z₀) (A.reduceFil p.1 z₀) _).trans ?_
    rw [dist_smul, dist_comm _ (A.reduceFil p.1 z₀)]
    linarith [hMulEq_85 21 (by norm_num)]
end APF.ResGeo
end
end

/- P.M65488 -/
/- 对射影直线标号的幺幂平移取平均。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.L2Pt
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
/-- 由h.rat推出InitH。 -/
theorem arithInitCond {s : Sc} {𝒮 : GradedFam A n C₀ s} {j : ℕ} {B : boxInitCond s n C₀ j} {G : A.M.F} {ε ε' D : ℝ}
    (h : InitH d 𝒮 B G ε D) (hε : ε ≤ ε') : InitH d 𝒮 B G ε' D := ⟨h.rat, h.lift.mono hε hε, h.off⟩
/-- 由hl推出MvPIsLeft。 -/
theorem ratMono {s : Sc} (hs : toAffPt2 s) {𝒮 : GradedFam A n C₀ s} {j : ℕ} {B : boxInitCond s n C₀ j} {y : A.M.F}
    {R R' D D' ε ε' : ℝ} (h : MvPIsLeft d 𝒮 B y R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    MvPIsLeft d 𝒮 B y R' D' ε' :=
  have hl := mul_le_mul_of_nonneg_right hε hs.lamStrictBd.le
  ⟨h.rat.mono hR hD, h.hDistBound_3, h.shadow.mono hε fun _ ⟨yo, sh, range, opTgt⟩ =>
    ⟨yo, sh.mono hl, range.mono hR, opTgt.trans hl⟩⟩
/-- 逐点验证PderivGt。 -/
theorem resLam_3 {s : Sc} {p : Nat.Primes} (S : DenseD (p := p) (A.res p) n s.lam s.srMem) {q q' : ℕ} [NeZero q]
    [NeZero q'] (hq : 2 ≤ q) (hq' : 2 ≤ q') (B : Box q q') {j : ℕ} (hj : j ≤ n) {y G : (A.res p).M.F}
    {yo : (MSS → ZMod q) → S.W.M.F} (eqv : Eqv yo) {δ ε e : ℝ} (opTgt : dist y (S.evalEqZero2 (yo B.X)) ≤ δ)
    (lift : ∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist G (S.evalEqZero2 (S.T.G j E)) ≤ ε)
    (move : dist (B.g p • ((APF.RMA.box (y) (hiN s.srMem s.lam • G)))) ((APF.RMA.box (y) (hiN s.srMem s.lam • G))) ≤ e) :
    PderivGt S.T s j (e + 2 * δ + 2 * (hiN s.srMem s.lam * ε)) q' yo := by
  set ϱ := hiN s.srMem s.lam
  have hX := MvPCases.coord3 hq B.natural3
  have hY := locAux_13 (MvPCases.coord3 hq' B.natural2).1
  have close : ∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist ((APF.RMA.box (y) (ϱ • G))) (S.evalEqZero2 ((APF.RMA.box (yo B.X) (ϱ • S.T.G j E)))) ≤ δ + ϱ * ε := by
    intro E hE
    rw [S.coneMatEq, S.isoEqEq]
    refine (distBd _ _ _ _).trans (add_le_add opTgt ?_)
    rw [RMA.distE]
    exact mul_le_mul_of_nonneg_left (lift E hE) ϱ.2
  have box : ∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist ((APF.RMA.box (yo (moveVar (B.g p) B.X)) (ϱ • S.T.G j E))) ((APF.RMA.box (yo B.X) (ϱ • S.T.G j E))) ≤
      e + 2 * δ + 2 * (ϱ * ε) := by
    intro E hE
    have hEImpl : FilterPrimesPrimes s (moveVar (B.g p)⁻¹ E) (lieLeNorm B.Y) := by
      have := hE.locA hY (B.g p)⁻¹
      rwa [show moveVar (B.g p)⁻¹ (lieLeNorm B.Y) = lieLeNorm B.Y from
        congrArg lieLeNorm ((congrArg (moveVar (B.g p)⁻¹) (B.mvPolynomialInl_2 p).symm).trans (eIdL _ _))] at this
    have exMatFull : (APF.RMA.box (yo (moveVar (B.g p) B.X)) (ϱ • S.T.G j E)) = B.g p • ((APF.RMA.box (yo B.X) (ϱ • S.T.G j (moveVar (B.g p)⁻¹ E)))) := by
      rw [isoWithEq, smul_comm, eqv _ _ hX, (S.T.eqvReflMat j hj).eqv _ _ hEImpl.1, zE4]
    have h₁ := close _ hEImpl
    rw [← dist_smul (B.g p), dist_comm] at h₁
    rw [exMatFull, ← S.dist8, S.appTopEq]
    linarith [close E hE, dist_triangle4 (B.g p • S.evalEqZero2 ((APF.RMA.box (yo B.X) (ϱ • S.T.G j (moveVar (B.g p)⁻¹ E)))))
      (B.g p • ((APF.RMA.box (y) (ϱ • G)))) ((APF.RMA.box (y) (ϱ • G))) (S.evalEqZero2 ((APF.RMA.box (yo B.X) (ϱ • S.T.G j E))))]
  intro X Y E hXY hE
  obtain ⟨g, hg⟩ := conj' (B.valE2 hq hq').1 hXY.1 fun c => ((B.valE2 hq hq').2 c).trans (hXY.2 c).symm
  obtain rfl : X = moveVar g B.X := funext fun ω => (congrArg Prod.fst (congrFun hg ω)).symm
  obtain rfl : Y = moveVar g B.Y := funext fun ω => (congrArg Prod.snd (congrFun hg ω)).symm
  have hEImpl : FilterPrimesPrimes s (moveVar g⁻¹ E) (lieLeNorm B.Y) := eIdL g (lieLeNorm B.Y) ▸ hE.locA (hY.locA g) g⁻¹
  have shift : (mvPPoly2 (moveVar g B.X) fun ω => (p : ℕ) * lieLeNorm (moveVar g B.Y) ω) = moveVar g (moveVar (B.g p) B.X) := by
    rw [B.mvPolynomialInl]
    rfl
  have := box _ hEImpl
  rwa [← dist_smul g, isoWithEq, isoWithEq, smul_comm, eqv _ _ hX, eqv _ _ (hX.locA _), (S.T.eqvReflMat j hj).eqv _ _ hEImpl.1,
    zE4, ← shift] at this
include h₀
/-- 由线性关系推出所需的yo存在。 -/
theorem mapsToE : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) (j : ℕ), j < n → ∀ (B : boxInitCond s n C₀ j) (G y : A.M.F)
    (R D D' ε ε' ς e : ℝ), InitH d 𝒮 B G ε' D' → MvPIsLeft d 𝒮 B y R D ε → MatAlg B y G ς e →
    EvalGtNcard (ε + ε' + ς) fun p => ∃ yo, LeShift (𝒮 p).T j (ε * s.lam) yo ∧
      PderivGt (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.logLeRk2 n C₀ (ex n j)) yo ∧
      dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [subIff6, arithSubIff_4 n h₀] with s hs hat 𝒮 j hj B G y R D D' ε ε' ς e hG hy move
  refine ((hy.shadow.depGt hG.lift).depGt move).mono le_rfl ?_
  rintro p ⟨⟨⟨yo, sh, -, opTgt⟩, lift⟩, move⟩
  obtain ⟨E, hE⟩ := hat _ B.natural2 (oneBound_19 n j) p
  have weight := mul_le_mul_of_nonneg_right hs.arithLeLam (dist_nonneg.trans (lift E hE))
  exact ⟨yo, sh, (resLam_3 (𝒮 p) (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _) B hj.le sh.eqv opTgt lift move).mono
    (by linarith), opTgt⟩
include hA
/-- 由多项式不等式推出所需的a存在。 -/
theorem iterate (b : ℕ) (hb : 0 < b) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) (j : ℕ),
    j < n → ∀ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.inverseLogPower a) (s.lam ^ c) →
    ∃ y, MvPIsLeft d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.inverseLogPower b) ∧ MatAlg B y G (s.inverseLogPower b) (3 * (s.inverseLogPower b * s.lam) + 1) := by
  obtain ⟨a₁, honeA⟩ := ackMem (n := n) hA h₀ (b + (2 * b + 3))
  obtain ⟨a₂, hstepA⟩ := lamBound_26 (n := n) hA h₀ (b + (2 * b + 3))
  refine ⟨a₁ + a₂, fun c => ?_⟩
  obtain ⟨C₁, honeA⟩ := honeA c
  obtain ⟨C₂, hstepA⟩ := hstepA c
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [subIff6, honeA, hstepA, evalE9 1 (2 * b + 3), lamBd 1 (C₁ + C₂ + 2)]
    with s hs honeA hstepA hlam hJA 𝒮 j hj B G hG
  set ε := s.inverseLogPower (b + (2 * b + 3)) with hε
  have hl := hs.lamStrictBd
  have ht := hs.t
  have hε0 : 0 < ε := hs.valPos4 _
  set M := ⌊2 * s.t ^ (2 * b + 2)⌋₊ + 1 with hM
  have hpowA : 1 ≤ s.t ^ (2 * b + 2) := one_le_pow₀ (by linarith)
  have hPowEqLtFloorAddOne : 2 * s.t ^ (2 * b + 2) < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  have hCardLePow : (M : ℝ) ≤ s.t ^ (2 * b + 3) := by
    have := Nat.floor_le (a := 2 * s.t ^ (2 * b + 2)) (by linarith)
    rw [hM, pow_succ s.t (2 * b + 2)]
    push_cast
    nlinarith
  have normLeEval : ∀ i < M, s.lam ^ 2 + i * (4 * s.lam * s.t) ≤ s.lam ^ 3 ∧
      s.lam ^ C₁ + i * s.lam ^ C₂ ≤ s.lam ^ (C₁ + C₂ + 2) ∧ (i + 1) * ε ≤ s.inverseLogPower b := by
    intro i hi
    have hi₁ : (i : ℝ) + 1 ≤ s.t ^ (2 * b + 3) := le_trans (by exact_mod_cast hi) hCardLePow
    have hi₂ : (i : ℝ) ≤ s.lam := by linarith
    refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right hi₁ hε0.le).trans_eq (hs.pow20 _ _)⟩
    · have h₁ : (i : ℝ) * (4 * s.lam * s.t) ≤ s.lam * (4 * s.lam * s.t) := by gcongr
      have h₂ : s.lam ^ 2 * (100 * s.t) ≤ s.lam ^ 2 * s.lam := by gcongr; nlinarith [hs.lam]
      linarith [hs.lamBd7 (show 2 < 3 by omega), hs.oneLeLam 3]
    · have h₁ : (i : ℝ) * s.lam ^ C₂ ≤ s.lam ^ (C₂ + 1) := by rw [pow_succ']; gcongr
      linarith [hs.lamBd8 (show C₁ < C₁ + C₂ + 2 by omega)    (show C₂ + 1 < C₁ + C₂ + 2 by omega)]
  have sq : s.inverseLogPower b ^ 2 = s.inverseLogPower (2 * b) := by rw [Sc.inverseLogPower, Sc.inverseLogPower, ← pow_mul, mul_comm]
  refine (existsValuationCond (M := M) (N := fun y => radius y ^ 2) (N₀ := (s.t * s.lam) ^ 2)
    (κ := s.inverseLogPower (2 * b) * s.lam ^ 2 / 2)
    (St := fun i y => MvPIsLeft d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * s.t)) (s.lam ^ C₁ + i * s.lam ^ C₂) ((i + 1) * ε))
    (ValH := fun y => MatAlg B y G (s.inverseLogPower b) (3 * (s.inverseLogPower b * s.lam) + 1))
    (by have := hs.valPos4 (2 * b); positivity) (fun _ => sq_nonneg _) ?_ ?_ ?_).elim
    fun i ⟨hi, y, hy, move⟩ => ⟨y, ratMono hs hy (normLeEval i hi).1 (normLeEval i hi).2.1 (normLeEval i hi).2.2, move⟩
  · have h₁ : s.t ^ (2 * b + 2) * s.inverseLogPower (2 * b) = s.t ^ 2 := by
      have := hs.pow20 (2 * b) 0
      rw [zero_add, Sc.inverseLogPower, Sc.inverseLogPower, pow_zero] at this
      rw [pow_add, mul_right_comm, Sc.inverseLogPower, this, one_mul]
    have h₂ := mul_lt_mul_of_pos_right hPowEqLtFloorAddOne (half_pos (mul_pos (hs.valPos4 (2 * b)) (pow_pos hl 2)))
    refine lt_of_eq_of_lt ?_ h₂
    rw [mul_pow, ← h₁]
    ring
  · obtain ⟨y, hy, sqrtLog_7⟩ := honeA 𝒮 j hj B G (arithInitCond hG (hs.powLeLeOneInvPosLe (by omega)))
    exact ⟨y, by simpa using hy, pow_le_pow_left₀ (valNN _) sqrtLog_7 2⟩
  · intro i hi y hy sqrtLog_7
    obtain ⟨hR, hD, he⟩ := normLeEval i hi
    have hLamEqAbsLeOfSqLeSq : radius y ≤ s.t * s.lam := (abs_le_of_sq_le_sq' sqrtLog_7 (by positivity)).2
    obtain ⟨y', Ψ, hΨ, hy', sFinA, move⟩ := hstepA 𝒮 j hj B G y _ _ _ (arithInitCond hG (hs.powLeLeOneInvPosLe (by omega))) hy hR
      (by linarith) (by linarith [hs.mulLeOne2 hb]) (by nlinarith)
    rcases le_or_gt Ψ ((s.inverseLogPower b * s.lam) ^ 2) with small | largeAux
    · have : √Ψ ≤ s.inverseLogPower b * s.lam := Real.sqrt_le_iff.2 ⟨(mul_pos (hs.valPos4 b) hl).le, small⟩
      exact .inl (EvalGtNcard.mono move (hs.powLeLeOneInvPosLe (by omega)) fun _ hp => hp.trans (by linarith))
    · refine .inr ⟨y', ratMono hs hy' ?_ ?_ ?_, ?_⟩
      iterate 3 exact le_of_eq (by push_cast; ring)
      rw [mul_pow, sq] at largeAux
      linarith [mul_le_mul_of_nonneg_right (hs.mulBd8 (show 2 * b < b + (2 * b + 3) by omega)) (sq_nonneg s.lam),
        mul_pos hε0 (pow_pos hl 2)]
/-- 由线性关系推出所需的a存在。 -/
theorem starE {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCond_3 d n C₀ j a c → KeepKeep d n C₀ j a' C' := by
  obtain ⟨a, hitAux⟩ := iterate (n := n) hA h₀ (a' + 1) a'.succ_pos
  refine ⟨a + (a' + 1), fun c => ?_⟩
  obtain ⟨C', hitAux⟩ := hitAux c
  refine ⟨C', fun h => ?_⟩
  filter_upwards [subIff6, famZMod_3 h₀ h, hitAux, mapsToE (d := d) (n := n) h₀, oneLeLam_2 (a' + 1)]
    with s hs lamAux_116 hitAux hper one 𝒮
  obtain ⟨B, G, hG⟩ := lamAux_116 𝒮
  obtain ⟨y, hy, move⟩ := hitAux 𝒮 j hj B G (arithInitCond hG (hs.powLeLeOneInvPosLe (by omega)))
  have small := mul_le_mul_of_nonneg_right (hs.addBd26 a') hs.lamStrictBd.le
  refine ⟨B.natural3, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ (arithInitCond hG (hs.powLeLeOneInvPosLe (show a' + 1 ≤ _ by omega)))
    hy move).mono (by linarith [hs.addBd26 a', hs.valPos4 (a' + 1)]) fun p ⟨yo, sh, hp, opTgt⟩ =>
      ⟨yo, sh.mono (by linarith), hp.mono (by linarith), opTgt.trans (by linarith)⟩⟩
end APF.ResGeo.L2Pt
end
end

/- P.M34938 -/
/- 对射影直线标号的幺幂平移取平均。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.L2Pt
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 由线性关系推出所需的a存在。 -/
theorem eval8 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, KeepKeep d n C₀ j a c → SubIffFamCond_2 d n C₀ j a' C' := by
  obtain ⟨r, a₁, hloc⟩ := existsSubIffIsDense n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2 + r, fun c => ?_⟩
  obtain ⟨C', range117⟩ := isRatGtDist_2 (n := n) hA h₀ r 3 c (by omega)
  refine ⟨C', fun h => ?_⟩
  filter_upwards [subIff6, h, hloc, range117, isRelBind (n := n) hA h₀ 4, arithSubIff_13 n h₀, arithBound_2 n h₀, lamBd 1 C',
    oneLeLam_2 (a₁ + a' + 2), mulBd7 3 (a' + 1)] with s hs h hloc range117 hcop hper small hJA one tiA 𝒮
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yo, shadow⟩ := existsEpsilonMono shadow
  have hl := hs.lamStrictBd
  obtain ⟨l', ne⟩ := mDistinct (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) (coordIdx (s.logLeRk2 n C₀ (ex n j + 1)) l)
  obtain ⟨B, rfl, -⟩ := jBd (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _) ne
  have hXY := B.valE2 (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _)
  obtain ⟨hX, hY, ind⟩ := indepIff.1 hXY
  have hW : LocU (mvPPoly2 B.X (lieLeNorm B.Y)) :=
    MvPCases.indepEquiv hX (ind.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (x.val : ℤ)) e)
  obtain ⟨w, hw, hSmall_7⟩ := range117 𝒮 B.Y _ y (fun p => yo p B.X) hY.1 hW (small _ (sumLeCard n j)) hy
  have isRelBind := hcop 𝒮 w _ _ (fun p => stabProj B.Y ((APF.RMA.box (s.stabRenaming r • yo p B.X) (s.lamE • entF (𝒮 p).W (mvPPoly2 B.X (lieLeNorm B.Y)))))) hw le_rfl
    (by linarith [hs.powBoundAux_72])
  refine ⟨B.natural2, w, hw, ((shadow.depGt hSmall_7).depGt isRelBind).mono ?_ ?_⟩
  · linarith [hs.addBd26 a', hs.powLeLeOneInvPosLe (show a' + 1 ≤ a₁ + a' + 2 + r by omega), hs.valPos4 (a' + 1),
      hs.powLeLeOneInvPosLe2 (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨sh, mapsToE, opTgt⟩, hp₁⟩, hp₂⟩
  have weight : s.t ^ r * dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo p B.X)) ≤ s.inverseLogPower (a₁ + a' + 2) * s.lam := by
    rw [← hs.pow20 r, mul_assoc]
    exact mul_le_mul_of_nonneg_left opTgt (pow_pos hs.valPos5 r).le
  have hMulLeMulOfNonnegRightEq_21 := mul_le_mul_of_nonneg_right (hs.powLeLeOneInvPosLe (show a₁ + a' + 2 ≤ a₁ + a' + 2 + r by omega)) hl.le
  have hMulLeNonnegRight4 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hMulLeNonnegRight3 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hMulEqMulNonneg_7 := mul_le_mul_of_nonneg_right (hs.addBd26 a') hl.le
  obtain ⟨yh, mid, hyh⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) B.X B.Y (sh.mono (by linarith))
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ sh mapsToE).mono (by linarith)) hXY (by linarith [hs.oneBd14 4])
  refine ⟨yh, mid.mono (by linarith), fun E hE => (dist_triangle _ _ _).trans (le_trans (add_le_add hp₁ ?_)
    (show _ + s.inverseLogPower (a' + 1) * s.lam ≤ _ by linarith))⟩
  rw [DenseD.dist8]
  exact hyh E hE
/-- 分情形证明所需的a存在。 -/
theorem castEqV {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCond_2 d n C₀ j a c → SubIffFamCond_3 d n C₀ j a c → SubIffFam d n C₀ j a' C' := by
  obtain ⟨a₁, hloc⟩ := polynomialIffLeLam n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2, fun c => ?_⟩
  obtain ⟨C₁, prodMulDistribHprod⟩ := isRatBd hA h₀ 4
  obtain ⟨C₂, hQ⟩ := submMatrixLeLam_2 (n := n) hA h₀ 5 (c + C₁ + 2) (by omega)
  refine ⟨C₂, fun h h' => ?_⟩
  filter_upwards [subIff6, h, h', hloc, prodMulDistribHprod, hQ, arithBound_2 n h₀, coordBd n h₀, arithSubIff_4 n h₀,
    oneBound_58 n (C₀ := C₀) (by omega), lamBd 1 (c + 1), oneLeLam_2 (a₁ + a' + 2), mulBd7 1 (a' + 1)]
    with s hs h h' hloc prodMulDistribHprod hQ small mulEqCard hat base hJA one tiA 𝒮
  set δ := s.inverseLogPower (a₁ + a' + 2) * s.lam
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yh, shadow⟩ := existsEpsilonMono shadow
  have hl := hs.lamStrictBd
  have hq := s.leLeftLamLe n C₀ (ex n (j + 1) + 1)
  obtain ⟨l', ne⟩ := mDistinct (s.logLeRk2 n C₀ 1) (coordIdx (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l)
  obtain ⟨B, rfl, -⟩ := jBd hq (s.leLeftLamLe n C₀ _) ne
  obtain ⟨G, hG, lift⟩ := h' 𝒮 (lieLeNorm B.Y) (mulEqCard 1 B.natural2 le_rfl)
    fun ω => (qBd _ ω).trans (by exact_mod_cast MvPCases.prodLeDeg base (oneBound_19 n j))
  have hPowLeG_3 := hG.smul hA s.lamE
  rw [hs.lamE, ← pow_succ'] at hPowLeG_3
  have range : 4 * (s.lam * (s.t + 1)) ≤ s.lam ^ 4 := by
    have : s.lam * (s.t + 1) ≤ s.lam * s.t ^ 2 := by gcongr; linarith [hs.mulLePow10, hs.t]
    linarith [hs.lamBd10, hs.derivle (show 2 ≤ 4 by omega), hs.oneLeLam 2]
  have hc := hs.derivle (show c ≤ c + 1 by omega)
  obtain ⟨z, hz, -, hRedEqVerts⟩ := prodMulDistribHprod y _ _ _ _ _ hy hPowLeG_3 le_rfl (by linarith [hs.oneLeLam 4])
    (by linarith [hs.powBd52]) (by linarith [hs.powBd52])
  have height : s.lam ^ c + s.lam ^ (c + 1) + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    linarith [hs.lamBd7 (show c + 1 < c + C₁ + 2 by omega), hs.lamBd7 (show C₁ < c + C₁ + 2 by omega),
      hs.oneLeLam (c + C₁ + 2)]
  have hValueNonposSubmMatrix : ∀ p, ∃ valueNonpos : (𝒮 p).W.M.F, StabFix (pairV B.X B.Y) valueNonpos ∧ (SubmSubmCondCond (𝒮 p).T j δ (yh p) →
      (∀ E₁ E₂, FilterPrimesPrimes s E₁ (lieLeNorm B.X) → FilterPrimesPrimes s E₂ (lieLeNorm B.Y) →
        dist valueNonpos ((APF.RMA.box (yh p E₁) (s.lamE • (𝒮 p).T.G j E₂))) ≤ 4 * δ + 1) ∧
      (δ ≤ s.inverseLogPower a₁ * s.lam → radius (polyIff (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B valueNonpos)) ≤ s.inverseLogPower a₁ * s.lam →
        radius (polyIff (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B valueNonpos))) ≤ s.inverseLogPower a₁ * s.lam → ∀ E, FilterPrimesPrimes s E (lieLeNorm B.smZMod5) →
        dist (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B valueNonpos)) ((𝒮 p).T.q j E) ≤ s.inverseLogPower (a' + 1) * s.lam)) := fun p => by
    by_cases mid : SubmSubmCondCond (𝒮 p).T j δ (yh p)
    · exact (hloc p (𝒮 p).W (𝒮 p).T j hj B δ _ mid).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, submMatrix_12 _, fun h => absurd h mid⟩
  choose valueNonpos fix hzo using hValueNonposSubmMatrix
  obtain ⟨w, hw, -, -, hSmall_7⟩ := hQ 𝒮 B z _ valueNonpos hq (s.leLeftLamLe n C₀ _) (small _ (sumLeCard n _)) (small _ (by omega))
    (hz.mono le_rfl height)
    (by linarith [hs.lamBd7 (show 4 < 5 by omega), hs.oneLeLam 4]) fix
  refine ⟨B.natural3, w, hw, EvalGtNcard.mono (((shadow.depGt lift).depGt hRedEqVerts).depGt hSmall_7) ?_ ?_⟩
  · linarith [hs.addBd26 a', hs.powLeLeOneInvPosLe (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.valPos4 (a' + 1),
      hs.powLeLeOneInvPosLe2 (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨⟨mid, opTgt⟩, lift⟩, hp₁⟩, hp₂, hp₃, hp₄⟩ E hE
  obtain ⟨close, last⟩ := hzo p mid
  obtain ⟨E₁, hCoeffMemBd⟩ := hat _ B.natural3 (Nat.le_add_left 1 _) p
  obtain ⟨E₂, monicAux_35⟩ := hat 1 B.natural2 le_rfl p
  have hz₀ : dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) ≤ 8 * δ := by
    have h₁ := close E₁ E₂ hCoeffMemBd monicAux_35
    rw [← (𝒮 p).dist8, DenseD.coneMatEq, DenseD.isoEqEq, dist_comm] at h₁
    have h₂ := distBd (A.reduceFil p.1 y) (A.reduceFil p.1 (s.lamE • G)) ((𝒮 p).evalEqZero2 (yh p E₁))
      (s.lamE • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E₂))
    rw [AGG.resE, RMA.distE, hs.lamE, ← AGG.resE] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (lift E₂ monicAux_35) hl.le
    linarith [opTgt E₁ hCoeffMemBd, hs.oneBd14 4, dist_triangle4 (A.reduceFil p.1 z) ((APF.RMA.box (A.reduceFil p.1 y) (A.reduceFil p.1 (s.lamE • G))))
      ((APF.RMA.box ((𝒮 p).evalEqZero2 (yh p E₁)) (s.lamE • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E₂)))) ((𝒮 p).evalEqZero2 (valueNonpos p))]
  have hMulLeNonnegRight4 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hMulLeNonnegRight3 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hMulEqMulNonneg_7 := mul_le_mul_of_nonneg_right (hs.addBd26 a') hl.le
  have := last (by linarith) (by linarith) (by linarith) _ (hE.locA (locAux_13 (MvPCases.coord3 hq _).1) (B.g 6))
  rw [← ((𝒮 p).T.hLt2 j hj).eqv _ _ hE.1, ← (𝒮 p).dist8, DenseD.appTopEq] at this
  rw [← dist_smul (B.g 6)]
  exact (dist_triangle _ _ _).trans ((add_le_add hp₂ this).trans (by linarith))
/-- 由线性关系推出所需的a存在。 -/
theorem maxIdealId2 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFam d n C₀ j a c → SubIffFamCond_3 d n C₀ (j + 1) a' C' := by
  obtain ⟨r, hloc⟩ := distLeLam_4 n h₀ (a' + 1)
  refine ⟨a' + 1 + r, fun c => ?_⟩
  obtain ⟨C', range117⟩ := isRatGtDist_2 (n := n) hA h₀ r 5 c (by omega)
  refine ⟨C', fun h => ?_⟩
  filter_upwards [subIff6, h, hloc, range117, arSubIff3 (n := n) hA h₀ 1, arithBound_2 n h₀, oneBd15 n,
    oneLeLam_2 (a' + 1), mulBd7 2 (a' + 1)] with s hs h hloc range117 hSupE small hG one tiA 𝒮 V mulEqCard hV
  obtain ⟨l, y, hy, lift⟩ := h 𝒮
  have hl := hs.lamStrictBd
  have hq := s.leLeftLamLe n C₀ (ex n (j + 1) + 1)
  obtain ⟨I, hI⟩ := mulEqCard.1
  obtain ⟨g, l', indepFunGt, move⟩ := locEqCoord (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l I
  have lift' := lift.g (fun p => ((𝒮 p).T.hLt2 j hj).eqv) (locAux_13 (MvPCases.coord3 hq l).1) g
  rw [show moveVar g (lieLeNorm (coordVar _ l)) = lieLeNorm (coordVar _ l') from congrArg lieLeNorm move] at lift'
  have hX := MvPCases.coord3 hq l'
  have ind := indepA (dependsCoord _ l') hI (Finset.disjoint_singleton_left.2 indepFunGt)
  choose E₀ dist12 last using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj _ V hX ind mulEqCard hV
  obtain ⟨w, hw, hSmall_7⟩ := range117 𝒮 V _ _ (fun p => (𝒮 p).T.q j (E₀ p)) mulEqCard.1 (MvPCases.indepEquiv hX ind) (small _ (sumLeCard n _))
    (hy.g hA g)
  have hGLeLam : s.lamE ≠ 0 := fun e => hl.ne' (by rw [← hs.lamE, e, NNReal.coe_zero])
  have leRfl_3 : RedFun 𝒮 (2 * s.inverseLogPower (a' + 1)) (5 * s.inverseLogPower (a' + 1)) (s.lamE⁻¹ • w) (fun p => (𝒮 p).T.G (j + 1)) V := by
    refine EvalGtNcard.mono (EvalGtNcard.depGt lift' hSmall_7) (by linarith [hs.powLeLeOneInvPosLe (show a' + 1 ≤ a' + 1 + r by omega)]) ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have weight : s.t ^ r * dist (A.reduceFil p.1 (g • y)) ((𝒮 p).evalEqZero2 ((𝒮 p).T.q j (E₀ p))) ≤ s.inverseLogPower (a' + 1) * s.lam := by
      rw [← hs.pow20 r, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp₁ _ (dist12 p)) (pow_pos hs.valPos5 r).le
    have h₁ := last p E hE
    rw [← (𝒮 p).dist8, DenseD.isoEqEq] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add hp₂ h₁)
    have h₃ := RMA.distE s.lamE (A.reduceFil p.1 (s.lamE⁻¹ • w)) ((𝒮 p).evalEqZero2 ((𝒮 p).T.G (j + 1) E))
    rw [AGG.resE, smul_smul, mul_inv_cancel₀ hGLeLam, one_smul, hs.lamE, ← AGG.resE] at h₃
    exact le_of_mul_le_mul_left (h₃.ge.trans (by linarith)) hl
  have subfieldEq_2 := hs.mulLeOne2 a'.succ_pos
  obtain ⟨G, hShadow, submExpEq_7⟩ := hSupE 𝒮 _ _ _ _ _ _ V (fun p E hE => ⟨((𝒮 p).T.hPowEqMul _ hj E hE).2,
    hG (𝒮 p).T _ hj E hE, (((𝒮 p).T.eqvReflMat _ hj).isCentered E hE).eNNRealLeBall⟩) mulEqCard (by linarith) (by linarith)
    (hw.smul hA s.lamE⁻¹) leRfl_3
  refine ⟨G, hShadow.mono le_rfl ?_, submExpEq_7.mono ?_ ?_⟩
  · rw [NNReal.coe_inv, hs.lamE]
    exact mul_le_of_le_one_left (pow_pos hl _).le (inv_le_one_of_one_le₀ hs.logBd2)
  all_goals linarith [hs.addBd26 a', hs.valPos4 (a' + 1), hs.valPos21 1]
end APF.ResGeo.L2Pt
end
end

/- P.M70276 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 由L2Pt.starE推出所需的a存在。 -/
theorem existsStarEqAevalEq {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCond_3 d n C₀ j a c → KeepKeep d n C₀ j a' C' :=
  L2Pt.starE hA h₀ hj a'
/-- 由L2Pt.eval8推出所需的a存在。 -/
theorem existsAevalEq {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, KeepKeep d n C₀ j a c → SubIffFamCond_2 d n C₀ j a' C' :=
  L2Pt.eval8 hA h₀ hj a'
/-- 由L2Pt.castEqV推出所需的a存在。 -/
theorem existsUnusedSectionVars {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCond_2 d n C₀ j a c → SubIffFamCond_3 d n C₀ j a c → SubIffFam d n C₀ j a' C' :=
  L2Pt.castEqV hA h₀ hj a'
/-- 由maxIdealId2推出所需的a存在。 -/
theorem existsUnusedSectionVars_2 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFam d n C₀ j a c → SubIffFamCond_3 d n C₀ (j + 1) a' C' :=
  L2Pt.maxIdealId2 hA h₀ hj a'
/-- 由hA推出SubIffFamCond_3。 -/
theorem unusedSectionVarsAux (a : ℕ) : SubIffFamCond_3 d n C₀ 0 a 0 :=
  L2Pt.filterUpwardsIsRat hA a
end APF.ResGeo
end
end

/- P.M38226 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
/-- 由线性关系推出s.inverseLogPower的上界。 -/
private theorem lamBound_58 {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in subIff2,
    s.inverseLogPower a ≤ s.inverseLogPower a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [antitoneBd, lamBd2] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩
/-- 沿滤子验证SubIffFamCond_3。 -/
private theorem SubIffFamCond_3.mono {j a a' c c' : ℕ} (h : SubIffFamCond_3 d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') : SubIffFamCond_3 d n C₀ j a' c' := by
  filter_upwards [h, lamBound_58 ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩
/-- 沿滤子验证SubIffFamCond_2。 -/
private theorem SubIffFamCond_2.mono {j a c c' : ℕ} (h : SubIffFamCond_2 d n C₀ j a c) (hc : c ≤ c') : SubIffFamCond_2 d n C₀ j a c' := by
  filter_upwards [h, lamBound_58 (le_refl a) hc] with s H m 𝒮
  obtain ⟨l, y, hy, hl⟩ := H 𝒮
  exact ⟨l, y, hy.mono le_rfl m.2, hl⟩
/-- 由线性关系推出SubIffFam4。 -/
private theorem SubIffFam4.mono {C₁ : ℝ} {j a c c' : ℕ} (h : SubIffFam4 d n C₀ C₁ j a c) (hc : c ≤ c') : SubIffFam4 d n C₀ C₁ j a c' := by
  filter_upwards [h, lamBound_58 (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩
/-- 用归纳法证明所需的c存在。 -/
private theorem succPosLe (hA : NumMap d C) (h₀ : 10 ≤ C₀) : ∀ j ≤ n, ∀ a, ∃ c, SubIffFamCond_3 d n C₀ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, unusedSectionVarsAux hA h₀ a⟩
  | succ j ih =>
    intro hj a₅
    obtain ⟨a₄, h₅⟩ := existsUnusedSectionVars_2 hA h₀ hj a₅
    obtain ⟨a₃, h₄⟩ := existsUnusedSectionVars hA h₀ hj a₄
    obtain ⟨a₂, h₃⟩ := existsAevalEq hA h₀ hj a₃
    obtain ⟨a₁, h₂⟩ := existsStarEqAevalEq hA h₀ hj a₂
    obtain ⟨c, hc⟩ := ih (Nat.le_of_lt hj) (max a₁ a₃)
    obtain ⟨c₂, k₂⟩ := h₂ c
    obtain ⟨c₃, k₃⟩ := h₃ c₂
    obtain ⟨c₄, k₄⟩ := h₄ (max c c₃)
    obtain ⟨diagonalAux_6, hCBound_3⟩ := h₅ c₄
    exact ⟨diagonalAux_6, hCBound_3 (k₄ ((k₃ (k₂ (hc.mono (le_max_left _ _) le_rfl))).mono (le_max_right _ _))
      (hc.mono (le_max_right _ _) (le_max_left _ _)))⟩
/-- 用归纳法证明所需的c存在。 -/
private theorem monoZeroLeLe (hA : NumMap d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∀ j ≤ n, ∀ a, ∃ c, SubIffFam4 d n C₀ C₁ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, ar30 hA h₀ C₁ a⟩
  | succ j ih =>
    intro hj a'
    obtain ⟨a, h⟩ := fgDefMapSpanGt hA h₀ C₁ hj a'
    obtain ⟨c₁, h₁⟩ := succPosLe hA h₀ (j + 1) hj a
    obtain ⟨c₂, h₂⟩ := ih (Nat.le_of_lt hj) a
    obtain ⟨c, hc⟩ := h (max c₁ c₂)
    exact ⟨c, hc (h₁.mono le_rfl (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩
/-- 由hc推出所需的c存在。 -/
private theorem zLeValuationEq (hA : NumMap d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∃ c : ℕ, ∀ᶠ s : Sc in subIff2, ∀ j : Fin n,
    ∀ (𝒮 : GradedFam A n C₀ s) (z : ℝ), 10 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J →
      IsRatVal d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.inverseLogPower 5) (s.val5 * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  choose c hc using fun j : Fin n => monoZeroLeLe hA h₀ C₁ (j + 1) j.2 5
  exact ⟨Finset.univ.sup c, eventually_all.2 fun j => (hc j).mono (Finset.le_sup (Finset.mem_univ j))⟩
end APF.ResGeo
end
end

/- P.M11504 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
/-- 取sm132为⋃ l ∈ Λ, window η l。 -/
private def sm132 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, window η l
/-- 由isOpen_biUnion推出IsOpen。 -/
private theorem isOpenSubm : IsOpen (sm132 η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo
omit [Fact p.Prime] [NeZero p] in
/-- 由hI推出sm132的包含关系。 -/
private theorem submInclusion (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) : sm132 η Λ ⊆ windowRange p := Set.iUnion₂_subset hI
omit [Fact p.Prime] [NeZero p] in
/-- 由多项式不等式推出zetaA为正。 -/
private theorem valuePos_55 (h : IsDnsHj.ParSpan p η Λ) (hNeA : Λ.Nonempty) : 0 < zetaA η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) hNeA
  obtain ⟨-, eta_pos, eta_lt, two_le_l, -⟩ := h.par l hl
  have valPos9 : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have hLoLtHi : lo η l < hiEnd η l := by rw [lo, hiEnd]; nlinarith
  nlinarith
omit [NeZero p] in
/-- 由filterGam推出SrLam。 -/
private theorem gamSubm (h : IsDnsHj.ParSpan p η Λ) (hNeA : Λ.Nonempty) (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam) : SrLam p (gam (sm132 η Λ)) lam where
  pf := filterGam isOpenSubm.measurableSet (submInclusion hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, hSubmEq_14, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l hSubmEq_14))
  pos := (mesPr4 h hl).1 ▸ valuePos_55 h hNeA
open Classical in
/-- 改写后证明LamSm。 -/
private theorem lamGamSubm [W.IsDense] {D : DigMod W} (S : PrSys D) (h : IsDnsHj.ParSpan p η Λ)
    (L : ∀ l : Λ, GoodTower D η l) (𝒥 : ExpSr W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, LocU E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E) :
    LamSm 𝒥 := by
  intro hNeA hI lam hl
  have ok := gamSubm h hNeA hI hl
  obtain ⟨zilberHeights, srMem3, opTgt⟩ := mesPr4 h hl
  have zeta := S.lam3 (n := n) ok.pf ok.le
  have exact := S.exact isOpenSubm (submInclusion hI) ok n
  rw [sm132, zilberHeights] at zeta exact
  rw [srMem3] at zeta
  refine ⟨_, zeta, exact, fun E a hE => ?_⟩
  have link : ∀ (l : Λ) (j : Fin n) E, LocU E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (winInd η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (PrP3.poly4 j.2 hE)).symm
  have steps : WinWt p (∑ l ∈ Λ, (lo η l).toNNReal • winInd η l) := WinWt.mprA fun l hl => (filterBase (hI l hl)).smul _
  rw [S.toNNRealId5 hI 𝒥 link hE a]
  exact (S.distLeSum ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left opTgt (by positivity))
/-- 改写后证明LamSm。 -/
private theorem LamSm.evalEqZero2 (c : Core W) {𝒥 : ExpSr c.W' n η Λ} (h : LamSm 𝒥) {zeta4 : ExpSr W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → MSS → ZMod (p ^ n)) a, zeta4.comb E a = c.evalEqZero2 (𝒥.comb E a)) :
    LamSm zeta4 := by
  intro hNeA hI lam hl
  obtain ⟨ζ, zeta, exact, opTgt⟩ := h hNeA hI lam hl
  refine ⟨backA c ζ, smulGram c zeta, exact.evalEqZero2 c, fun E a hE => ?_⟩
  have limNe : Ultralimits.limNe zeta4 E a = c.evalEqZero2 (Ultralimits.limNe 𝒥 E a) := e _ _
  rw [limNe]
  exact (congrArg (· ^ 2) (c.isoA.dist_eq _ _)).trans_le (opTgt E a hE)
open Classical in
/-- 改写后证明所需的ExpSr存在。 -/
theorem combEqAdd_3 (W : ResGG p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η) (h4 : η < 1 / 4)
    (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : ExpSr W n η Λ, (𝒥.SmMod2 ∧ LamSm 𝒥) ∧ ∀ l : Λ, ∃ S : DenseD W n l η, ∀ (j : Fin n) E, LocU E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.evalEqZero2 (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := core6 (exAlgClosZMod p) W
  obtain ⟨D⟩ := nonempModel (W := c.W')
  obtain ⟨S⟩ := nonemple D hp
  have h : ∀ l ∈ Λ, ResGeo.WinOK p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, GoodTower D η l := fun l => (strictEqUniv (h l l.2)).some
  choose T hT using fun l : Λ => exZeta (h l l.2) (L l) n
  obtain ⟨𝒥, hK, e⟩ := combEqAdd h hd T hp ⟨h0, h4⟩
  obtain ⟨zeta4, hK', e'⟩ := c.zEqComb 𝒥 hK
  have ex : LamSm 𝒥 := lamGamSubm S ⟨h, hd⟩ L 𝒥 fun l j E hE => by rw [e l j E hE, hT]
  exact ⟨zeta4, ⟨hK', ex.evalEqZero2 c e'⟩, fun l => ⟨⟨c.W', c.φ, c.logAbs Unit, c.g, c.F, APF.ResGeo.towerFromSubRead (T l) (h l l.2)⟩,
    fun j E hE => (e' _ _).trans (congrArg c.evalEqZero2 (e l j E hE))⟩⟩
end Prime
/-- 由多项式不等式推出resAtTop。 -/
theorem andLamBoundGt {A : AGG} (d : ArakDeg A) {C} (h : d.NumMap C) :
    resAtTop d fun p _ _ _ 𝒥 => LamSm (p := p) 𝒥 := by
  intro n C₀ C₁ h₀
  obtain ⟨c, hc⟩ := zLeValuationEq (n := n) h h₀ C₁
  obtain ⟨b₀, hb⟩ := existsAtTopLog (hc.and ((mulLePow2 n (C₀ := C₀) (by omega)).and (lamBd2.and (lamBd 2 1))))
  refine ⟨b₀, fun b hb₀ => ⟨max (b * c) (10 * ((n + 4) * C₀ + 21)), ?_⟩⟩
  filter_upwards [hb b hb₀, eventually_ge_atTop (7 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 3]
    with J H hJA ht Λ hΛ hd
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
  · have h1 : (l : ℝ) ^ c ≤ Real.log J ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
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
    exact this.trans (by simp only [Sc.inverseLogPower, Sc.t]; linarith)
end APF.PPM
end
end

/- P.M06879 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.SideWindows
open Ultralimits Ultralimits.BddDeg ResGeo
section Windows
variable {η x : ℝ} {Λ : Finset ℝ} (hη : 0 < η) (existsCongr : η < 1 / 4)
include hη existsCongr
/-- 改写后证明属于lo。 -/
theorem sumBound_56 (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l * winMass η ≤ zeta2 η Λ ∧ zeta2 η Λ ≤ (1 + η) * ∑ l ∈ Λ, lo η l * winMass η := by
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => mulLeSub2 hη existsCongr (hΛ l hl),
    Finset.sum_le_sum fun l hl => (CombToNNRealThry.subLeAdd4 hη existsCongr (hΛ l hl)).trans_eq (mul_assoc _ _ _)⟩
end Windows
/-- 改写后证明Tendsto。 -/
theorem tendstoGtAtTop_36 {f g l : ℝ → ℝ} {κ : ℝ} (m : ℕ) (hl : ∀ J, 0 ≤ l J)
    (lim : Tendsto (fun J => f J / l J) atTop (𝓝 κ)) (h : ∀ᶠ J in atTop, f J ≤ g J ∧ g J ≤ (1 + srMem J) ^ m * f J) :
    Tendsto (fun J => g J / l J) atTop (𝓝 κ) := by
  have above := ((tendstoSubringMembership.const_add 1).pow m).mul lim
  rw [add_zero, one_pow, one_mul] at above
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim above (h.mono fun J hJA => ?_) (h.mono fun J hJA => ?_)
  · exact div_le_div_of_nonneg_right hJA.1 (hl J)
  · exact (div_le_div_of_nonneg_right hJA.2 (hl J)).trans_eq (mul_div_assoc _ _ _)
section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (existsCongr : η < 1 / 4)
include h0 h1 hη existsCongr
end Side
/-- 逐点验证所需的b存在。 -/
theorem primesRes_3 {A : AGG} {d : ArakDeg A} (hB : resAtTop d fun p _ _ _ 𝒥 => LamSm (p := p) 𝒥) (n : ℕ)
    {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) :
    ∃ (b C : ℕ) (Λ : ℝ → Finset ℝ) (ζ ζ' : ℝ → ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n), 3 ≤ b ∧
      (∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J) ∧ ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        PrNeZeroSide (srMem J) (Λ J) (lePrimes b J) (ζ' J P) (ζ J P)) ∧
      Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 ((1 - θ ^ 2) / 2)) ∧
      Tendsto (fun J => srMem3 J (Λ J) / lePrimes b J) atTop (𝓝 (1 - θ)) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hB n 10 2 le_rfl
  obtain ⟨C, hC⟩ := hb₀ (max b₀ 3) (le_max_left _ _)
  have hb : 3 ≤ max b₀ 3 := le_max_right _ _
  set b := max b₀ 3
  set Λ : ℝ → Finset ℝ := fun J => cardLI θ (srMem J) (Real.log J ^ b)
  have largeAux := Real.tendsto_log_atTop.eventually_ge_atTop 3
  have small : ∀ᶠ J in atTop, 3 * srMem J < 1 - θ :=
    (tendstoSubringMembership.const_mul 3).eventually_lt_const (by linarith)
  have log11 : ∀ᶠ J in atTop, ∃ ζ : (∀ P : Nat.Primes, BotCases (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n, PrimesResErr d b C J (Λ J) ζ.1 ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        PrNeZeroSide (srMem J) (Λ J) (lePrimes b J) (ζ.2 P) (ζ.1 P) := by
    filter_upwards [hC, largeAux, small, logLePow_6 b one_pos, eventually_ge_atTop 2]
      with J matNeZero ht small range hJA
    obtain ⟨hη, existsCongr⟩ := valNonneg19 ht
    have hL : 0 < Real.log J ^ b := by positivity
    have mem := memPosMem h0 h1 hη existsCongr hL
    have pos : ∀ l ∈ Λ J, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
    obtain ⟨𝒥, hKN, lifts⟩ := matNeZero (Λ J) (fun l hl => ⟨(mem l hl).1,
      le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (hlImMem h0 hη existsCongr hL)
    have low : 27 ≤ Real.log J ^ b :=
      le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
    have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
      rw [Real.rpow_one] at range
      nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
    choose ζ' comapSm3 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
      exLam (hKN P h.1 h.2).2 hη.le (nonempIffNeEmptyEmpty h0 h1 hη existsCongr hL small)
        (lowSubset h0 h1 hη existsCongr low (high.trans h.1)) (cardBd21 h0 h1 hη existsCongr) (lam := lePrimes b J)
        fun l hl => (mem l hl).2.trans logBd17
    refine ⟨(fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then limNe (𝒥 P h.1 h.2) else fun _ _ => 0,
      fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0),
      ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (cardBd16 h0 h1 hη existsCongr).trans_eq ?_, 𝒥,
        fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
    · rw [srMem, inv_pow, div_inv_eq_mul]
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · refine (comapSm3 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  have : ∀ _ : ℝ, Nonempty ((∀ P : Nat.Primes, BotCases (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n) := fun _ => ⟨fun _ _ _ _ _ => 0, fun _ _ _ _ _ => 0⟩
  obtain ⟨ζ, hζ⟩ := log11.choice
  refine ⟨b, C, Λ, fun J => (ζ J).1, fun J => (ζ J).2, hb, hζ,
    tendstoGtAtTop_51 (by omega) 2 (largeAux.mono fun J ht => ?_), ?_⟩
  · exact rangeBdNonneg h0 h1 (valNonneg19 ht).1 (valNonneg19 ht).2 (by positivity)
  · simpa only [pow_one] using tendstoGtAtTop_51 (b := b) (by omega) 1 (f := fun J => srMem3 J (Λ J))
      (largeAux.mono fun J ht => by
        simpa only [pow_one] using sumLeMul4 h0 h1 (valNonneg19 ht).1 (valNonneg19 ht).2 (by positivity))
end APF.PPM.SideWindows
end
end

/- P.M75260 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits APF.Ultralimits.BddDeg
/-- 汇集logBd7、powBd9等数据。 -/
structure ContainsSpecialLinearCore (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  logBd7 : Real.log J ≤ t
  powBd9 : 20 ≤ J
  hBBd2 : 20 ≤ b
  hLe_6 : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  hPowLeJ_2 : t ^ C ≤ J
  hPowLeJ_3 : t ^ (10 * (b + 30)) ≤ J
/-- 汇集b、C等数据。 -/
structure PairUpper {A : AGG} (d : ArakDeg A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  hA : d.NumMap c₀
  containsSpecialLinearLog : ContainsSpecialLinearCore n b C c₀ J (Real.log J)
  ζ : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n
  log11 : PrimesResErr d b C J (cardLI (1 / 2) (srMem J) (Real.log J ^ b)) ζ
  comapSm3 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    PPM.SideWindows.PrNeZeroSide (srMem J) (cardLI (1 / 2) (srMem J) (Real.log J ^ b)) (lePrimes b J)
        (ζ' P) (ζ P)
namespace PairUpper
variable {A : AGG} {d : ArakDeg A} {n : ℕ}
/-- 取t为Real.log W.J。 -/
def t (W : PairUpper d n) : ℝ := Real.log W.J
/-- 取对数定义Λ。 -/
def Λ (W : PairUpper d n) : Finset ℝ := cardLI (1 / 2) (srMem W.J) (Real.log W.J ^ W.b)
end PairUpper
/-- 取pSL为10 ^ 30。 -/
def pSL : ℝ := 10 ^ 30
/-- 由Filter.principal构造exists_ne_zero_ne_one。 -/
def exists_ne_zero_ne_one {A : AGG} (d : ArakDeg A) (n : ℕ) : Filter (PairUpper d n) := Filter.principal {W | pSL ≤ W.t}
/-- 汇集le等数据。 -/
class Bd (Q x : ℝ) (w : outParam ℤ) : Prop where
  le : |x| ≤ Q ^ w
end Arithmetic.E
end
end

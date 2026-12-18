import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbcConstants2
import Conjectures.Goldbach.AlreadFieldsGeneral.DenominatorBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives3
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives4
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives5
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives6
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectBasics
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectSums
import Conjectures.Goldbach.AlreadFieldsGeneral.LiftsAndGenerators
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry3
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry4
import Conjectures.Goldbach.AlreadFieldsGeneral.PrimeResidueTransfer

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

/- P.M30064 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.One
namespace MvPolyFactorialCond
open Polynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.PolyBounds CoeCompRingHomApplyNatDegreeHasse
/-- 由整数约束推出arithOne_3。 -/
theorem mvPolyCoeff_4 (D d : ℕ) (i : ℕ) :
    MvPolyCastRingHomCond_2 D 0 (3 * d + 2) ((arithOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).coeff
        i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ :=
    MvPolynomial.X none ^ d + ∑ j : Fin d, MvPolynomial.X (some j) * MvPolynomial.X none ^ (j : ℕ)
  have hQ : Arithmetic.V.EffectiveForm.BddDegA (3 * d + 2) Q := by
    refine boundedDegree (g := 2 * d + 1) (by omega) (boundedDegree_6 (g := 2 * d)
      (boundedDegree (g := d * 1) (by omega) ?_)
      (boundedDegree (g := d + (Finset.univ : Finset (Fin d)).card) (by simp; omega)
        (boundedDegreeMembership_2 _ _ fun j _ => ?_)))
    · exact boundedDegree_4 (boundedDegreeMvPoly (σ := Option (Fin d)) none) d
    · exact boundedDegree (g := 1 + (j : ℕ) * 1) (by have := j.2; omega)
        (boundedDegree_3 (boundedDegreeMvPoly _) (boundedDegree_4 (boundedDegreeMvPoly _) _))
  have hmapAux : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
      arithOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) := by
    simp [Q, arithOne_3, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
        Polynomial.map_sum]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (optionEquivLeftAux hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← hmapAux, coeff_map]
/-- 由整数约束推出arithOne_3。 -/
theorem mvPolyCoeff_5 (D d : ℕ) (i : ℕ) :
    MvPolyCastRingHomCond_2 D 0 (3 * d + 2) (((-1) ^ d *
        (arithOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
      (1 - X)).coeff i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ := MvPolynomial.C ((-1 : ℤ) ^ d) *
    ((1 - MvPolynomial.X none) ^ d + ∑ j : Fin d,
        MvPolynomial.X (some j) * (1 - MvPolynomial.X none) ^ (j : ℕ))
  have h1 : Arithmetic.V.EffectiveForm.BddDegA 2 (1 - MvPolynomial.X none : MvPolynomial (Option (Fin d)) ℤ) := by
    rw [sub_eq_add_neg, ← MvPolynomial.C_1]
    exact boundedDegree_6 (boundedDegreeMvPoly_4 (by norm_num)) (boundedDegree_5 (boundedDegreeMvPoly _))
  have hQ : Arithmetic.V.EffectiveForm.BddDegA (3 * d + 2) Q := by
    refine boundedDegree (g := 0 + (3 * d + 2)) (by omega)
        (boundedDegree_3 (g := 0) (boundedDegreeMvPoly_4 (by simp)) ?_)
    refine boundedDegree_6 (g := 3 * d + 1) (boundedDegree (g := d * 2) (by omega) ?_)
      (boundedDegree (g := 2 * d + 1 + (Finset.univ : Finset (Fin d)).card) (by simp; omega)
        (boundedDegreeMembership_2 _ _ fun j _ => ?_))
    · exact boundedDegree_4 h1 d
    · exact boundedDegree (g := 1 + (j : ℕ) * 2) (by have := j.2; omega)
        (boundedDegree_3 (boundedDegreeMvPoly _) (boundedDegree_4 h1 _))
  have hmapAux : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
      (-1) ^ d * (arithOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X) := by
    simp [Q, arithOne_3, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
      Polynomial.map_sum, Polynomial.sum_comp]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (optionEquivLeftAux hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← hmapAux, coeff_map]
/-- 验证MatDer。 -/
theorem totalDegreeEqDerivation {σ : Type} {b : ℕ} {F : MvPolynomial σ ℤ} (h : Arithmetic.V.EffectiveForm.BddDegA b F) :
    Arithmetic.submoduleMatrix.CoreNatAbs.MatDer 2 b F := h
/-- 用归纳法证明幂的上界。 -/
theorem powLeFactorial (d : ℕ) : 13 ^ d ≤ (d + 3).factorial ^ 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 3) + 1 by ring, Nat.factorial_succ, mul_pow, pow_succ, mul_comm]
    exact Nat.mul_le_mul (le_trans (by norm_num)
        (Nat.pow_le_pow_left (show 4 ≤ d + 3 + 1 by omega) 2)) ih
/-- 由多项式不等式推出幂的上界。 -/
theorem factorialBound_24 (d x' : ℕ) :
    d.factorial * ((d + 1).factorial ^ 2 - x') + 13 ^ d * d.factorial ^ 2 *
        (3 * d + 2 + d.factorial) ≤
      factorialAux_3 d := by
  set G := (d + 3).factorial
  have h1 : d.factorial ≤ G := Nat.factorial_le (by omega)
  have h2 : (d + 1).factorial ≤ G := Nat.factorial_le (by omega)
  have h6Aux : 6 ≤ G := by
    have h := Nat.factorial_le (show 3 ≤ d + 3 by omega)
    have h3 : Nat.factorial 3 = 6 := rfl
    omega
  have h3 : 3 * d + 2 ≤ G := by
    have hf : d + 2 ≤ (d + 2).factorial := Nat.self_le_factorial _
    have hG : G = (d + 3) * (d + 2).factorial := Nat.factorial_succ (d + 2)
    nlinarith
  have hA : d.factorial * ((d + 1).factorial ^ 2 - x') ≤ G * G ^ 2 :=
    Nat.mul_le_mul h1 ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left h2 2))
  have hB : 13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial) ≤ G ^ 2 * G ^ 2 * (G + G) :=
    Nat.mul_le_mul (Nat.mul_le_mul (powLeFactorial d) (Nat.pow_le_pow_left h1 2))
        (Nat.add_le_add h3 h1)
  have hG : G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) ≤ G ^ 6 := by
    have h5 : G ^ 3 ≤ G ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    calc G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) = G ^ 3 + 2 * G ^ 5 := by ring
      _ ≤ 3 * G ^ 5 := by omega
      _ ≤ G * G ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = G ^ 6 := by ring
  exact (Nat.add_le_add hA hB).trans hG
end MvPolyFactorialCond
open MvPolyFactorialCond CoeCompRingHomApplyNatDegreeHasse Arithmetic.V.EffectiveForm.PolyBounds in
/-- 由整数约束推出MvPolyFactorialCond。 -/
theorem factorialBoundFactorial : MvPolyFactorialCond := by
  refine ⟨fun R S _ _ _ _ φ d t => MapFlatMapLengthFlatMap.polynomialMapMulEq φ t, fun d => ?_⟩
  intro 𝒮
  refine ⟨MapFlatMapLengthFlatMap.factorialBound_9 _, fun f hf =>
    ⟨XPowCompNatDegreeHasseDerivLe.mvPolyLeFactorial d f hf, ?_⟩⟩
  have hD0 : 0 < d.factorial := Nat.factorial_pos d
  have key : ∃ x', x' + 1 ≤ d.factorial ^ 2 * (0 + 1) ∧
      MvPolyCastRingHomCond_2 d.factorial x' (13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial)) f := by
    simp only [𝒮, rangeCoeffSymbols, List.mem_append] at hf
    rcases hf with hf | hf
    · exact coeffLeFactorial hD0 d 0 _ _ dvd_rfl (XPowCompNatDegreeHasseDerivLe.mvPolyNatDegree d).1 (by simp)
        (mvPolyCoeff_4 _ d) f hf
    · exact coeffLeFactorial hD0 d 0 _ _ dvd_rfl (XPowCompNatDegreeHasseDerivLe.mvPolyNatDegree_2 d).1 (by simp)
        (mvPolyCoeff_5 _ d) f hf
  obtain ⟨x', hx', hs⟩ := key
  have hE : x' ≤ (d + 1).factorial ^ 2 := by
    have := Nat.pow_le_pow_left (Nat.factorial_le (show d ≤ d + 1 by omega)) 2
    omega
  obtain ⟨F, hF, hb⟩ := hs.totalDeg ((d + 1).factorial ^ 2 - x')
  rw [Nat.add_sub_cancel' hE] at hF
  refine ⟨F, totalDegreeEqDerivation (boundedDegree (factorialBound_24 d x') hb), ?_⟩
  rw [hF, MvPolynomial.smul_eq_C_mul]
end Arithmetic.One
end
end
section
noncomputable section
namespace Arithmetic.One
open Polynomial
variable {R : Type} [CommRing R]
/-- 按条件分段定义arithOne_6。 -/
private def arithOne_6 {n : ℕ} (a : Fin n → R) (i : ℕ) : R := if h : i < n then a ⟨i, h⟩ else 0
/-- 以乘积定义rangeAux_56。 -/
private def rangeAux_56 {n : ℕ} (a : Fin n → R) (k : ℕ) : R[X] :=
  ∏ i ∈ Finset.range k, (X - C (arithOne_6 a i))
/-- 由prod_range_succ推出和式恒等式。 -/
private theorem rangeEq_75 {n : ℕ} (a : Fin n → R) (k : ℕ) :
    rangeAux_56 a (k + 1) = rangeAux_56 a k * (X - C (arithOne_6 a k)) :=
  Finset.prod_range_succ _ _
/-- 由monic_X_sub_C推出rangeAux_56。 -/
private theorem rangeMonic {n : ℕ} (a : Fin n → R) (k : ℕ) : (rangeAux_56 a k).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
/-- 改写后证明rangeAux_56恒等式。 -/
private theorem rangeEqK [Nontrivial R] {n : ℕ} (a : Fin n → R) (k : ℕ) :
    (rangeAux_56 a k).natDegree = k := by
  rw [rangeAux_56, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp
/-- 改写后证明rangeAux_56恒等式。 -/
private theorem rangeEqProd {n : ℕ} (a : Fin n → R) : rangeAux_56 a n = ∏ i,
    (X - C (a i)) := by
  rw [rangeAux_56, ← Fin.prod_univ_eq_prod_range]
  simp [arithOne_6]
/-- 逐点定义matrixAux_430。 -/
private def matrixAux_430 {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k => (rangeAux_56 a k).coeff i
/-- 按条件分段定义matrixAux_458。 -/
private def matrixAux_458 {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j k => if j = k then a k else if (j : ℕ) = k + 1 then 1 else 0
/-- 改写后证明IsUnit。 -/
private theorem isUnitMatrix_5 [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    IsUnit (matrixAux_430 a) := by
  have ht := Matrix.matrixOfPolynomials_isUpperTriangular (fun k : Fin n => rangeAux_56 a k)
    fun k => (rangeEqK a k).le
  rw [Matrix.isUnit_iff_isUnit_det, matrixAux_430, Matrix.det_of_isUpperTriangular ht]
  have hd : ∀ k : Fin n, (rangeAux_56 a k).coeff k = 1 := fun k => by
    have := (rangeMonic a k).coeff_natDegree
    rwa [rangeEqK] at this
  simp [hd]
/-- 用归纳法证明和式恒等式。 -/
private theorem coeffEq_93 {n : ℕ} (g p : R[X]) (i : Fin n) :
    ∑ j, matrixNatDegree n g i j * p.coeff j = (X * p).coeff i - g.coeff i * p.coeff (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [Fin.sum_univ_castSucc]
  simp only [matrixNatDegree, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, add_tsub_cancel_right]
  have hNeA : ∀ j : Fin m, ¬ (j : ℕ) + 1 = m + 1 := fun j => by have := j.isLt; omega
  simp only [hNeA, ite_false, ite_true, ite_mul, one_mul, zero_mul]
  induction i using Fin.cases with
  | zero => simp
  | succ i =>
    rw [Finset.sum_eq_single i]
    · simp [coeff_X_mul]; ring
    · intro j _ hj
      have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
      simp [this]
    · simp
/-- 分情形证明乘积恒等式。 -/
private theorem matrixEq_506 [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    matrixNatDegree n (∏ i, (X - C (a i))) * matrixAux_430 a = matrixAux_430 a * matrixAux_458 a := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [matrixAux_430, Matrix.of_apply]
  rw [coeffEq_93]
  have hsplit : ∀ j : Fin n, (rangeAux_56 a j).coeff i * matrixAux_458 a j k =
      (if j = k then (rangeAux_56 a k).coeff i * a k else 0) +
        (if (j : ℕ) = k + 1 then (rangeAux_56 a j).coeff i else 0) := fun j => by
    simp only [matrixAux_458, Matrix.of_apply]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hk : arithOne_6 a k = a k := by simp [arithOne_6]
  have hsucc := congrArg (fun p => p.coeff (i : ℕ)) (rangeEq_75 a k)
  simp only [hk, mul_sub, coeff_sub, coeff_mul_C] at hsucc
  rw [← rangeEqProd, mul_comm (rangeAux_56 a k) X] at *
  by_cases hlt : (k : ℕ) + 1 < n
  · rw [Finset.sum_eq_single ⟨k + 1, hlt⟩]
    · have h0 : (rangeAux_56 a k).coeff (n - 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [rangeEqK]; omega)
      simp only [ite_true, h0, mul_zero, sub_zero]
      rw [hsucc]; ring
    · intro j _ hj
      have : ¬ (j : ℕ) = k + 1 := fun h => hj (Fin.ext h)
      simp [this]
    · simp
  · have hn : n = (k : ℕ) + 1 := by have := k.isLt; omega
    have h1 : (rangeAux_56 a k).coeff    (n - 1) = 1 := by
      have := (rangeMonic a k).coeff_natDegree
      rw [rangeEqK] at this
      rwa [show n - 1 = (k : ℕ) by omega]
    have hz : ∀ j : Fin n, ¬ (j : ℕ) = k + 1 := fun j => by have := j.isLt; omega
    simp only [hz, ite_false, Finset.sum_const_zero, add_zero, h1, mul_one]
    rw [congrArg (rangeAux_56 a) hn, hsucc]; ring
/-- 改写后证明乘积恒等式。 -/
private theorem mulEq_439 {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (hB : B.IsLowerTriangular) (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hB (show OrderDual.toDual i < OrderDual.toDual j from h), mul_zero]
    · rw [hA (show OrderDual.toDual j < OrderDual.toDual i from h), zero_mul]
  · simp
/-- 对多项式归纳可知，下三角矩阵代入后仍为下三角矩阵，且主对角元逐项代入。 -/
private theorem aevalEqEval_19 {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (h : R[X]) : (aeval A h).IsLowerTriangular ∧ ∀ i, aeval A h i i = h.eval (A i i) := by
  induction h using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, Matrix.algebraMap_eq_diagonal]
    exact ⟨Matrix.blockTriangular_diagonal _, fun i => by simp⟩
  | add p q hp hq =>
    rw [map_add]
    exact ⟨hp.1.add hq.1, fun i => by simp [hp.2, hq.2]⟩
  | monomial k c ih =>
    have he : aeval A (C c * X ^ (k + 1)) = aeval A (C c * X ^ k) * A := by
      simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he]
    exact ⟨ih.1.mul hA, fun i => by
      rw [mulEq_439 ih.1 hA, ih.2]; simp [pow_succ, mul_assoc]⟩
/-- 用归纳法证明求值恒等式。 -/
private theorem aevalEq_186 {n : ℕ} {M P L : Matrix (Fin n) (Fin n) R} (hML : M * P = P * L)
    (h : R[X]) : aeval M h * P = P * aeval L h := by
  induction h using Polynomial.induction_on with
  | C c => simp [Algebra.commutes]
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial k c ih =>
    have he : ∀ A : Matrix (Fin n) (Fin n) R, aeval A (C c * X ^ (k + 1)) =
        aeval A (C c * X ^ k) * A := by
      intro A; simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he, he, mul_assoc, hML, ← mul_assoc, ih, mul_assoc]
/-- 由整数约束推出IsDomainAevalCond。 -/
theorem matrixIsLowerTriangular : IsDomainAevalCond := by
  intro R _ _ _ n a h
  obtain ⟨U, hU⟩ := isUnitMatrix_5 a
  have hL : (matrixAux_458 a).IsLowerTriangular :=
      fun j k (hjk : OrderDual.toDual k < OrderDual.toDual j) => by
    have hEquivEqBy_2 : j < k := hjk
    have h1 : j ≠ k := hEquivEqBy_2.ne
    have h2 : ¬ (j : ℕ) = k + 1 := by have : (j : ℕ) < k := hEquivEqBy_2; omega
    simp [matrixAux_458, h1, h2]
  have hconj : aeval (matrixNatDegree n (∏ i, (X - C (a i)))) h =
      (U : Matrix (Fin n) (Fin n) R) * aeval (matrixAux_458 a) h * (U : Matrix (Fin n) (Fin n) R)⁻¹ := by
    rw [hU, ← aevalEq_186 (matrixEq_506 a) h, ← hU, ← Matrix.coe_units_inv,
        mul_assoc,
      Units.mul_inv, mul_one]
  rw [hconj, Matrix.charpoly_units_conj, ← Matrix.charpoly_transpose]
  have hT : (aeval (matrixAux_458 a) h).transpose.IsUpperTriangular := fun i j (hij : j < i) =>
    (aevalEqEval_19 hL h).1 (show OrderDual.toDual i < OrderDual.toDual j from hij)
  refine (Matrix.charpoly_of_isUpperTriangular _ hT).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [Matrix.transpose_apply, (aevalEqEval_19 hL h).2]
  simp [matrixAux_458]
end Arithmetic.One
end
end
section
noncomputable section
namespace Arithmetic.One
open Polynomial Arithmetic.submoduleMatrix.CoreNatAbs
namespace ArithRelativeFormCond_4
/-- 低阶项的次数严格小于 d，故首项系数仍为一，且次数恰为 d。 -/
theorem monicEqD {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] {d : ℕ} (t : Fin d → R) :
    (arithOne_3 t).Monic ∧ (arithOne_3 t).natDegree = d := by
  have h := degree_sum_fin_lt t
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [arithOne_3, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
/-- 化简后证明arithOne_3恒等式。 -/
theorem polynomialMapSumGt_2 {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (f : R →+* S)
    {d : ℕ} (t : Fin d → R) : (arithOne_3 t).map f = arithOne_3 (fun l => f (t l)) := by
  simp [arithOne_3, Polynomial.map_sum]
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEq_170 {F L : Type} [Field F] [NumberField F] [Field L]
    [CharZero L] {d : ℕ}
    (σ : Fin d → (F →ₐ[ℚ] L)) (e : Module.Basis (Fin d) ℚ F) (x : F) :
    (Matrix.of fun i j => σ i (e j)) * (Algebra.leftMulMatrix e x).map (algebraMap ℚ L) =
      Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j) := by
  ext i j
  have h : σ i (x * e j) = ∑ k, σ i (e k) * algebraMap ℚ L (e.repr (x * e j) k) := by
    conv_lhs => rw [← e.sum_repr (x * e j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.of_apply, ← map_mul, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  rfl
/-- 用外延性验证Matrix.of非零。 -/
theorem matrixNeZero_9 {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (e : Module.Basis (Fin d) ℚ F) :
    (Matrix.of fun i j => σ i (e j)).det ≠ 0 := by
  have hT : (Matrix.of fun i j => σ i (e j)) =
      (Algebra.embeddingsMatrixReindex ℚ L e σ).transpose := by
    ext i j
    rfl
  rw [hT, Matrix.det_transpose]
  intro h0
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ L e σ
  rw [h0, zero_pow two_ne_zero, ← map_zero (algebraMap ℚ L)] at h
  exact Algebra.discr_not_zero_of_basis ℚ e ((algebraMap ℚ L).injective h)
/-- 改写后证明Algebra.lmul恒等式。 -/
theorem lmulEqProd {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x : F) (hd : Module.finrank ℚ F = d) :
    (Algebra.lmul ℚ F x).charpoly.map (algebraMap ℚ L) = ∏ i, (X - C (σ i x)) := by
  let e : Module.Basis (Fin d) ℚ F := Module.finBasisOfFinrankEq ℚ F hd
  have hQ : IsUnit (Matrix.of fun i j => σ i (e j)).det := (matrixNeZero_9 σ e).isUnit
  have hM : (Algebra.leftMulMatrix e x).map (algebraMap ℚ L) =
      (Matrix.of fun i j => σ i (e j))⁻¹ *
        (Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j)) := by
    rw [← matrixEq_170 (fun i => σ i) e x, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul ℚ F x) e, ← Algebra.leftMulMatrix_apply,
    ← Matrix.charpoly_map, hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hQ,
    Matrix.mul_one, Matrix.charpoly_diagonal]
/-- 由Multiset.map推出乘积恒等式。 -/
theorem rootsEqMultiset {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (v : Fin d → R) :
    (∏ i, (X - C (v i))).roots = Multiset.map v Finset.univ.val := by
  have h := roots_multiset_prod_X_sub_C (Multiset.map v Finset.univ.val)
  rwa [Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod] at h
/-- 改写后证明基数恒等式。 -/
theorem univEqMultiset {α : Type} [DecidableEq α] {d : ℕ} (f : Fin d → α) (c : α) :
    (Finset.univ.filter fun j => f j = c).card =
        Multiset.count c (Multiset.map f Finset.univ.val) := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm
/-- 改写后证明所需的e存在。 -/
theorem existsCardCardSubtype {α : Type} [DecidableEq α] {d : ℕ} (f g : Fin d → α)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ e : Fin d ≃ Fin d, ∀ i, g (e i) = f i := by
  have hc : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := fun c => by
    rw [Fintype.card_subtype, Fintype.card_subtype, univEqMultiset, univEqMultiset, h]
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), Equiv.ofFiberEquiv_map _⟩
/-- 由TrivSqZeroExt.inl构造powerSeriesDualNumber。 -/
def powerSeriesDualNumber (L : Type) [CommRing L] : PowerSeries L →+* DualNumber L where
  toFun f := TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr (PowerSeries.coeff 1 f)
  map_one' := by ext <;> simp [PowerSeries.coeff_one]
  map_mul' f g := by
    ext
    · simp
    · simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp
/-- 由定义得系数恒等式。 -/
theorem trivSqZeroExtEq {L : Type} [CommRing L] (f : PowerSeries L) :
    powerSeriesDualNumber L f = TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr
        (PowerSeries.coeff 1 f) :=
  rfl
/-- 整理多项式得求值恒等式。 -/
theorem evalEqDerivative_4 {L : Type} [CommRing L] (P U : L[X]) (y b : L) :
    (eval (TrivSqZeroExt.inl y + TrivSqZeroExt.inr b)
      (P.map (TrivSqZeroExt.inlHom L L) + C DualNumber.eps * U.map
          (TrivSqZeroExt.inlHom L L))).snd =
      (derivative P).eval y * b + U.eval y := by
  have hsq : (TrivSqZeroExt.inr b : DualNumber L) ^ 2 = 0 := by
    rw [sq, TrivSqZeroExt.inr_mul_inr]
  have hinl : ∀ Q : L[X], eval (TrivSqZeroExt.inl y) (Q.map (TrivSqZeroExt.inlHom L L)) =
      TrivSqZeroExt.inl (Q.eval y) := fun Q => eval_map_apply (TrivSqZeroExt.inlHom L L) y
  rw [eval_add_of_sq_eq_zero _ _ _ hsq]
  simp [derivative_map, hinl]
  ring
/-- 用外延性验证TrivSqZeroExt.inr恒等式。 -/
theorem trivSqZeroExtEqDualNumber {L : Type} [CommRing L] (b : L) :
    (TrivSqZeroExt.inr b : DualNumber L) = DualNumber.eps * TrivSqZeroExt.inl b := by
  ext <;> simp
end ArithRelativeFormCond_4
end Arithmetic.One
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
open Polynomial NumberField Arithmetic.One Arithmetic.submoduleMatrix.CoreNatAbs
/-- 要求所需的L存在。 -/
def NumberFieldAbsoluteValueCond_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ),
    IsNonarchimedean w →
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
      (w' : AbsoluteValue L ℝ),
    IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z
end Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
end
end
end

/- P.M21241 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.One
open Polynomial
namespace CharZeroIsAlgClosedCond_12
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ)
/-- 由比值定义multisetAux_2。 -/
def multisetAux_2 (b : L) : L[X] := C (b / (b - 1)) + C (-(b - 1)⁻¹) * X
/-- 整理多项式得系数的上界。 -/
theorem coeffLeMul_3 {P : L[X]} {M : ℝ} (hP : ∀ i, w (P.coeff i) ≤ M) {a c : L}
    (ha : w a ≤ 2)
    (hc : w c ≤ 1) (i : ℕ) : w (((C a + C c * X) * P).coeff i) ≤ 3 * M := by
  have hM : 0 ≤ M := (w.nonneg _).trans (hP 0)
  rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul]
  have h1 : w (a * P.coeff i) ≤ 2 * M := by
    rw [map_mul]; exact mul_le_mul ha (hP i) (w.nonneg _) (by norm_num)
  have h2 : w (c * (X * P).coeff i) ≤ M := by
    rw [map_mul]
    cases i with
    | zero => simp [hM]
    | succ j =>
      rw [coeff_X_mul]
      calc w c * w (P.coeff j) ≤ 1 * M := mul_le_mul hc (hP j) (w.nonneg _) zero_le_one
        _ = M := one_mul M
  calc _ ≤ w (a * P.coeff i) + w (c * (X * P).coeff i) := w.add_le _ _
    _ ≤ 2 * M + M := add_le_add h1 h2
    _ = 3 * M := by ring
/-- 逐步推得系数的上界。 -/
theorem coeffLeM (hw : IsNonarchimedean w) {P : L[X]} {M : ℝ}
    (hP : ∀ i, w (P.coeff i) ≤ M) {a c : L} (ha : w a ≤ 1) (hc : w c ≤ 1) (i : ℕ) :
    w (((C a + C c * X) * P).coeff i) ≤ M := by
  have hM : 0 ≤ M := (w.nonneg _).trans (hP 0)
  rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul]
  have h1 : w (a * P.coeff i) ≤ M := by
    rw [map_mul]
    calc w a * w (P.coeff i) ≤ 1 * M := mul_le_mul ha (hP i) (w.nonneg _) zero_le_one
      _ = M := one_mul M
  have h2 : w (c * (X * P).coeff i) ≤ M := by
    rw [map_mul]
    cases i with
    | zero => simp [hM]
    | succ j =>
      rw [coeff_X_mul]
      calc w c * w (P.coeff j) ≤ 1 * M := mul_le_mul hc (hP j) (w.nonneg _) zero_le_one
        _ = M := one_mul M
  exact (hw _ _).trans (max_le h1 h2)
/-- 改写后证明差至多为一。 -/
theorem subLeOne_3 {b : L} (hb : 1 ≤ w (b - 1)) : w (-(b - 1)⁻¹) ≤ 1 := by
  rw [AbsoluteValue.map_neg, map_inv₀]
  exact inv_le_one_of_one_le₀ hb
/-- 改写后证明差非零。 -/
theorem subNeZero_6 {b : L} (hb : 1 ≤ w (b - 1)) : b - 1 ≠ 0 := by
  intro h
  rw [h, map_zero] at hb
  norm_num at hb
/-- 清分母后证明商恒等式。 -/
theorem subEqAdd_3 {b : L} (hb : b - 1 ≠ 0) : b / (b - 1) = 1 + (b - 1)⁻¹ := by
  field_simp
  ring
/-- 逐步推得商的上界。 -/
theorem subBound_31 {b : L} (hb : 1 ≤ w (b - 1)) : w (b / (b - 1)) ≤ 2 := by
  rw [subEqAdd_3 (subNeZero_6 w hb)]
  have h := subLeOne_3 w hb
  rw [AbsoluteValue.map_neg] at h
  calc _ ≤ w 1 + w (b - 1)⁻¹ := w.add_le _ _
    _ ≤ 1 + 1 := by rw [map_one]; exact add_le_add le_rfl h
    _ = 2 := by norm_num
/-- 改写后证明商至多为一。 -/
theorem subLeOne_2 (hw : IsNonarchimedean w) {b : L} (hb : 1 ≤ w (b - 1)) :
    w (b / (b - 1)) ≤ 1 := by
  rw [subEqAdd_3 (subNeZero_6 w hb)]
  have h := subLeOne_3 w hb
  rw [AbsoluteValue.map_neg] at h
  exact (hw _ _).trans (max_le (map_one w).le h)
/-- 用归纳法证明系数的上界。 -/
theorem prodLeMultiset_3 (s : Multiset L) (hs : ∀ b ∈ s, 1 ≤ w (b - 1)) :
    ∀ i, w ((s.map multisetAux_2).prod.coeff i) ≤ 3 ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty =>
    intro i
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons b s ih =>
    intro i
    have hb := hs b (Multiset.mem_cons_self b s)
    have ih' := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm _ (3 : ℝ)]
    exact coeffLeMul_3 w ih' (subBound_31 w hb) (subLeOne_3 w hb) i
/-- 用归纳法证明系数至多为一。 -/
theorem prodLeOne_3 (hw : IsNonarchimedean w) (s : Multiset L)
    (hs : ∀ b ∈ s, 1 ≤ w (b - 1)) :
    ∀ i, w ((s.map multisetAux_2).prod.coeff i) ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty =>
    intro i
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons b s ih =>
    intro i
    have hb := hs b (Multiset.mem_cons_self b s)
    have ih' := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact coeffLeM w hw ih' (subLeOne_2 w hw hb)
        (subLeOne_3 w hb) i
/-- 清分母后证明差恒等式。 -/
theorem subEqMul_3 {b : L} (hb : b - 1 ≠ 0) : X - C b = C (1 - b) * multisetAux_2 b := by
  have h1 : (1 - b) * (b / (b - 1)) = -b := by field_simp; ring
  have h2 : (1 - b) * (-(b - 1)⁻¹) = 1 := by field_simp; ring
  rw [multisetAux_2, mul_add, ← mul_assoc, ← C_mul, ← C_mul, h1, h2, C_neg, C_1, one_mul]
  ring
/-- 用归纳法证明差恒等式。 -/
theorem prodEq_32 (s : Multiset L) (hs : ∀ b ∈ s, b - 1 ≠ 0) :
    (s.map fun b => X - C b).prod = C ((s.map fun b => 1 - b).prod) *
        (s.map multisetAux_2).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih fun x hx => hs x (Multiset.mem_cons_of_mem hx),
      subEqMul_3 (hs b (Multiset.mem_cons_self b s)), Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.prod_cons, C_mul]
    ring
/-- 清分母后证明求值为一。 -/
theorem evalEqOne_3 {b : L} (hb : b - 1 ≠ 0) : (multisetAux_2 b).eval 1 = 1 := by
  simp only [multisetAux_2, eval_add, eval_C, eval_mul, eval_X, mul_one]
  field_simp
  ring
/-- 改写后证明求值恒等式。 -/
theorem dEqEval [IsAlgClosed L] {D : L[X]} (hD : ∀ b ∈ D.roots, b - 1 ≠ 0) :
    D = C (D.eval 1) * (D.roots.map multisetAux_2).prod := by
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := D))
  rw [prodEq_32 D.roots hD, ← mul_assoc, ← C_mul] at hsplit
  have honeA : ((D.roots.map multisetAux_2).prod).eval 1 = 1 := by
    rw [eval_multiset_prod, Multiset.map_map]
    have hmapAux : D.roots.map (eval 1 ∘ multisetAux_2) = D.roots.map fun _ => (1 : L) :=
      Multiset.map_congr rfl fun b hb => evalEqOne_3 (hD b hb)
    rw [hmapAux]
    simp
  have heval : D.eval 1 = D.leadingCoeff * (D.roots.map fun b => 1 - b).prod := by
    conv_lhs => rw [← hsplit]
    rw [eval_mul, eval_C, honeA, mul_one]
  rw [heval]
  exact hsplit.symm
/-- 由整数约束推出n.factorial的上界。 -/
theorem factorialBound_23 [CharZero L] (hw : ∀ m : ℕ, w (m : L) ≤ 1) {k n : ℕ} (hk : 1 ≤ k)
    (hknAux : k ≤ n) :
    (w (k : L))⁻¹ ≤ (w (n.factorial : L))⁻¹ := by
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hk hknAux
  have hk0Aux : 0 < w (k : L) := w.pos (Nat.cast_ne_zero.mpr (by omega))
  apply inv_anti₀ (w.pos (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
  rw [hm, Nat.cast_mul, map_mul]
  calc w (k : L) * w (m : L) ≤ w (k : L) * 1 := mul_le_mul_of_nonneg_left (hw m) hk0Aux.le
    _ = w (k : L) := mul_one _
/-- 分情形证明max的上界。 -/
theorem maxBound_19 [CharZero L] {k n : ℕ} (hk : 1 ≤ k) (hknAux : k ≤ n) :
    (w (k : L))⁻¹ ≤ max 1 (w (n.factorial : L))⁻¹ := by
  by_cases hb : ∀ m : ℕ, w (m : L) ≤ 1
  · exact (factorialBound_23 w hb hk hknAux).trans (le_max_right _ _)
  · refine le_max_of_le_left (inv_le_one_of_one_le₀ ?_)
    let f : AbsoluteValue ℚ ℝ := w.comp (algebraMap ℚ L).injective
    have hf : ∀ m : ℕ, f m = w (m : L) := fun m => by simp [f]
    have hnb : ¬ ∀ m : ℕ, f m ≤ 1 := by simpa [hf] using hb
    rcases (show k = 1 ∨ 1 < k by omega) with rfl | h1
    · simp
    · rw [← hf]
      exact (Rat.AbsoluteValue.one_lt_of_not_bounded hnb h1).le
/-- 用归纳法证明幂的上界。 -/
theorem powBoundAux_501 (n : ℕ) : ((n : ℝ) + 1) * 3 ^ n ≤ 4 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h3 : (3 : ℝ) ^ (n + 1) ≤ 4 ^ (n + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    push_cast
    calc ((n : ℝ) + 1 + 1) * 3 ^ (n + 1) = 3 * (((n : ℝ) + 1) * 3 ^ n) + 3 ^ (n + 1) := by ring
      _ ≤ 3 * 4 ^ (n + 1) + 4 ^ (n + 1) := by gcongr
      _ = 4 ^ (n + 1 + 1) := by ring
/-- 化简后证明幂的上界。 -/
theorem powBoundAux_427 (n : ℕ) : (n : ℝ) * 3 ^ (n - 1) ≤ 4 ^ n := by
  cases n with
  | zero => simp
  | succ n => simpa using powBoundAux_501 n
/-- 逐步推得幂的上界。 -/
theorem powBoundAux_84 (n : ℕ) : (3 : ℝ) ^ (n - 1) ≤ 4 ^ n :=
  calc (3 : ℝ) ^ (n - 1) ≤ 4 ^ (n - 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)
/-- 由整数约束推出系数恒等式。 -/
theorem coeffEqRange_2 {G : L[X]} {n : ℕ} (hdegAux : G.natDegree ≤ n) (h1 : G.eval 1 = 0) :
    G.coeff 0 = -∑ i ∈ Finset.range n, G.coeff (i + 1) := by
  rw [eval_eq_sum_range' (n := n + 1) (by omega)] at h1
  simp only [one_pow, mul_one] at h1
  rw [Finset.sum_range_succ'] at h1
  linear_combination h1
/-- 清分母后证明系数恒等式。 -/
theorem coeffEqDerivative_4 [CharZero L] (G : L[X]) (j : ℕ) :
    G.coeff (j + 1) = (derivative G).coeff j * (((j + 1 : ℕ) : L))⁻¹ := by
  have hj : ((j + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  rw [coeff_derivative]
  push_cast at hj ⊢
  field_simp
end CharZeroIsAlgClosedCond_12
open CharZeroIsAlgClosedCond_12 in
/-- 在代数闭域中将导数按根分解，并用次数限制根的个数。 -/
theorem hcritDerivative : CharZeroIsAlgClosedCond_12 := by
  intro L _ _ _ w G n k hdegAux h1 hcrit
  set D := derivative G
  have hD0 : D ≠ 0 := by
    intro h
    have h' := hcrit 1 (by rw [h, eval_zero])
    rw [sub_self, map_zero] at h'
    norm_num at h'
  have hroots : ∀ b ∈ D.roots, 1 ≤ w (b - 1) := fun b hb => hcrit b ((mem_roots hD0).1 hb)
  have hfac := dEqEval (D := D) fun b hb => subNeZero_6 w (hroots b hb)
  have hcard : Multiset.card D.roots ≤ n - 1 := by
    rw [IsAlgClosed.card_roots_eq_natDegree]
    exact (natDegree_derivative_le G).trans (Nat.sub_le_sub_right hdegAux 1)
  set c := w (D.eval 1)
  set B := max 1 (w (n.factorial : L))⁻¹
  have hc0 : 0 ≤ c := w.nonneg _
  have hB0 : 0 ≤ B := le_max_of_le_left zero_le_one
  have hF0 : 0 ≤ (w (n.factorial : L))⁻¹ := inv_nonneg.mpr (w.nonneg _)
  have hDrestrict : ∀ j, w (D.coeff j) ≤ c * 3 ^ (n - 1) := by
    intro j
    rw [hfac, coeff_C_mul, map_mul]
    refine mul_le_mul_of_nonneg_left ((prodLeMultiset_3 w _ hroots j).trans ?_) hc0
    exact pow_le_pow_right₀ (by norm_num) hcard
  have hLamEq_13 : IsNonarchimedean w → ∀ j, w (D.coeff j) ≤ c := by
    intro hw j
    rw [hfac, coeff_C_mul, map_mul]
    calc _ ≤ c * 1 := mul_le_mul_of_nonneg_left (prodLeOne_3 w hw _ hroots j) hc0
      _ = c := mul_one c
  have hpos : ∀ j, w (G.coeff (j + 1)) ≤ c * 3 ^ (n - 1) * B := by
    intro j
    by_cases hj : j + 1 ≤ n
    · rw [coeffEqDerivative_4, map_mul, map_inv₀]
      exact mul_le_mul (hDrestrict j) (maxBound_19 w (by omega) hj)
          (inv_nonneg.mpr (w.nonneg _))
        (mul_nonneg hc0 (by positivity))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      positivity
  have injectivePos_2 : IsNonarchimedean w → ∀ j, w (G.coeff (j + 1)) ≤ c * (w (n.factorial : L))⁻¹ := by
    intro hw j
    by_cases hj : j + 1 ≤ n
    · rw [coeffEqDerivative_4, map_mul, map_inv₀]
      have hnatCore : ∀ m : ℕ, w (m : L) ≤ 1 := fun m => hw.apply_natCast_le_one (by simp) (by simp)
      exact mul_le_mul (hLamEq_13 hw j) (factorialBound_23 w hnatCore (by omega) hj)
          (inv_nonneg.mpr (w.nonneg _)) hc0
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      positivity
  constructor
  · cases k with
    | zero =>
      rw [coeffEqRange_2 hdegAux h1, AbsoluteValue.map_neg]
      calc _ ≤ ∑ i ∈ Finset.range n, w (G.coeff (i + 1)) := w.sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range n, c * 3 ^ (n - 1) * B := Finset.sum_le_sum fun i _ => hpos i
        _ = ((n : ℝ) * 3 ^ (n - 1)) * B * c := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ 4 ^ n * B * c := by gcongr; exact powBoundAux_427 n
    | succ j =>
      calc _ ≤ c * 3 ^ (n - 1) * B := hpos j
        _ = 3 ^ (n - 1) * B * c := by ring
        _ ≤ 4 ^ n * B * c := by gcongr; exact powBoundAux_84 n
  · intro hw
    cases k with
    | zero =>
      rw [coeffEqRange_2 hdegAux h1, AbsoluteValue.map_neg, mul_comm]
      refine Finset.sum_induction _ (fun x => w x ≤ c * (w (n.factorial : L))⁻¹) ?_ ?_ ?_
      · exact fun a b ha hb => (hw a b).trans (max_le ha hb)
      · rw [map_zero]; positivity
      · exact fun i _ => injectivePos_2 hw i
    | succ j => rw [mul_comm]; exact injectivePos_2 hw j
end Arithmetic.One
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
namespace NumberFieldAbsoluteValueCond_3
open UniformSpace
/-- 由map_mul'构造absoluteValueAux_2。 -/
def absoluteValueAux_2 {K L : Type*} [NormedField K] [Field L] [Algebra K L]
    (f : MulAlgebraNorm K L) : AbsoluteValue L ℝ := {
  toFun := f
  map_mul' := map_mul f
  nonneg' := apply_nonneg f
  eq_zero' _ := map_eq_zero_iff_eq_zero f, add_le' := map_add_le_add f
}
/-- 分情形证明IsNonarchimedean。 -/
theorem isNonarchimedeanAbsoluteValue {L : Type*} [Field L] [DecidableEq L] :
    IsNonarchimedean (AbsoluteValue.trivial : AbsoluteValue L ℝ) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  · rw [AbsoluteValue.trivial_apply hx]
    by_cases hxy : x + y = 0
    · simp [hxy]
    · rw [AbsoluteValue.trivial_apply hxy]
      exact le_max_left _ _
/-- 分情形证明所需的L存在。 -/
theorem isNonarchimedeanEq_2 {F : Type} [Field F] [CharZero F] (w : AbsoluteValue F ℝ)
    (hw : ¬ w.IsNontrivial) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
        (w' : AbsoluteValue L ℝ),
      IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z := by
  classical
  refine ⟨AlgebraicClosure F, inferInstance,
    (RingHom.charZero_iff (algebraMap F (AlgebraicClosure F)).injective).mp inferInstance,
        inferInstance,
    algebraMap F (AlgebraicClosure F), AbsoluteValue.trivial, isNonarchimedeanAbsoluteValue, fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  · rw [AbsoluteValue.trivial_apply ((map_ne_zero _).mpr hz),
        AbsoluteValue.not_isNontrivial_apply hw hz]
/-- 在稠密子域上验证强三角不等式，通过闭性推广到完备化。 -/
theorem isUltrametricDistCompletion {F : Type} [Field F] (w : AbsoluteValue F ℝ)
    (hw : IsNonarchimedean w) :
    IsUltrametricDist (UniformSpace.Completion (WithAbs w)) := by
  refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y => ?_
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a b =>
    rw [← Completion.coe_add, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe,
      WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
    exact hw a.ofAbs b.ofAbs
/-- 先对给定非平凡绝对值完备化，再用谱范数把绝对值延拓到代数闭包。 -/
theorem isNonarchimedeanEq {F : Type} [Field F] [CharZero F] (w : AbsoluteValue F ℝ)
    (hw : IsNonarchimedean w)
    (hnt : w.IsNontrivial) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
        (w' : AbsoluteValue L ℝ),
      IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z := by
  have : IsUltrametricDist (UniformSpace.Completion (WithAbs w)) := isUltrametricDistCompletion w hw
  obtain ⟨x, hx⟩ := hnt.exists_abv_gt_one
  have hnorm : ‖((WithAbs.toAbs w x : WithAbs w) : (UniformSpace.Completion (WithAbs w)))‖ = w x := by
    rw [Completion.norm_coe, WithAbs.norm_toAbs_eq]
  let _ : NontriviallyNormedField (UniformSpace.Completion (WithAbs w)) := NontriviallyNormedField.ofNormNeOne
    ⟨_, norm_ne_zero_iff.mp (by rw [hnorm]; linarith), by rw [hnorm]; exact hx.ne'⟩
  let ι : F →+* AlgebraicClosure (UniformSpace.Completion (WithAbs w)) := (algebraMap (UniformSpace.Completion (WithAbs w)) _).comp
    (Completion.coeRingHom.comp (WithAbs.equiv w).symm.toRingHom)
  refine ⟨AlgebraicClosure (UniformSpace.Completion (WithAbs w)), inferInstance,
      (RingHom.charZero_iff ι.injective).mp inferInstance,
    inferInstance, ι, absoluteValueAux_2 (spectralMulAlgNorm (UniformSpace.Completion (WithAbs w)) _),
    isNonarchimedean_spectralNorm, fun z => ?_⟩
  change spectralNorm (UniformSpace.Completion (WithAbs w)) _ (algebraMap (UniformSpace.Completion (WithAbs w)) _ _) = w z
  rw [spectralNorm_extends]
  exact (Completion.norm_coe _).trans (WithAbs.norm_toAbs_eq w z)
end NumberFieldAbsoluteValueCond_3
open NumberFieldAbsoluteValueCond_3 in
/-- 按绝对值是否平凡分情形验证非阿基米德性质。 -/
theorem isNontrivialAux : NumberFieldAbsoluteValueCond_3 := by
  intro F _ _ w hw
  by_cases hnt : w.IsNontrivial
  · exact isNonarchimedeanEq w hw hnt
  · exact isNonarchimedeanEq_2 w hnt
end Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
end
end
end

/- P.M33169 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace ArithAllDegreesFormCond_15
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 改写后证明WittField。 -/
theorem powDvdSub_2 {N : ℕ} {x : ZMod (p ^ (m + 1))} (h : (N : ZMod (p ^ (m + 1))) = x) :
    (p : WittField p) ^ (m + 1) ∣ (x.val : WittField p) - N := by
  have e : x.val ≡ N [MOD p ^ (m + 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, h]
  have d := map_dvd (Int.castRingHom (WittField p)) e.symm.dvd
  simpa using d
/-- 分情形证明WittField。 -/
theorem zDivisibility (z : WittField p) (h : z.coeff 0 = 0) : (p : WittField p) ∣ z := by
  by_cases hz : z = 0
  · exact hz ▸ dvd_zero _
  obtain ⟨n, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
  cases n with
  | zero => exact absurd (by simpa using h) hb
  | succ n => exact ⟨(p : WittField p) ^ n * b, by ring⟩
/-- 用归纳法证明所需的L存在。 -/
theorem expBd5 (x : WittField p) (n : ℕ) : ∃ L : List (ℕ × PFC p),
    (p : WittField p) ^ n ∣ x - (L.map fun d =>
        (p : WittField p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨L, z, hz⟩ := ih
    obtain ⟨y, hy⟩ := zDivisibility (z - WittVector.teichmuller p (z.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
          WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    refine ⟨L ++ [(n, z.coeff 0)], y, ?_⟩
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    linear_combination hz + (p : WittField p) ^ n * hy
/-- 化简后证明v.RealZMODCond。 -/
theorem realZMODCond_4 (v : IsUnitRealZMODCondCarrier p) : v.RealZMODCond (m + 1) v := fun l => by simp
/-- 改写后证明v'.RealZMODCond。 -/
theorem realZMODCond {v v' : IsUnitRealZMODCondCarrier p} (h : v.RealZMODCond (m + 1) v') : v'.RealZMODCond (m + 1) v := fun l => by
  rw [← neg_sub]
  exact dvd_neg.2 (h l)
/-- 改写后证明v.RealZMODCond。 -/
theorem realZMODCondV {v v' v'' : IsUnitRealZMODCondCarrier p} (h : v.RealZMODCond (m + 1) v') (h' : v'.RealZMODCond (m + 1) v'') :
    v.RealZMODCond (m + 1) v'' := fun l => by
  rw [← sub_add_sub_cancel _ (v' l)]
  exact dvd_add (h l) (h' l)
/-- 改写后证明RealZMODCond。 -/
theorem realZMODCond_6 {v v' w w' : IsUnitRealZMODCondCarrier p} (h : v.RealZMODCond (m + 1) v') (h' : w.RealZMODCond (m + 1) w') :
    (v + w).RealZMODCond (m + 1) (v' + w') := fun l => by
  rw [Finsupp.add_apply, Finsupp.add_apply, add_sub_add_comm]
  exact dvd_add (h l) (h' l)
/-- 改写后证明RealZMODCond。 -/
theorem realZMODCond_3 (c : WittField p) {v v' : IsUnitRealZMODCondCarrier p} (h : v.RealZMODCond (m + 1) v') :
    (c • v).RealZMODCond (m + 1) (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (h l) c
/-- 由定义得mvPolyAux_30恒等式。 -/
theorem mvPolyEq_54 (a : VecPow p m) (l : ℕ) : mvPolyAux_30 a l = ((a l).val : WittField p) := rfl
/-- 由定义得List为零。 -/
theorem submSubfieldEqZero : wittVectorTeichmuller ([] : List (VecPow p m × PFC p)) = 0 := rfl
/-- 化简后证明和式恒等式。 -/
theorem wittVectorEq_50 (x : VecPow p m × PFC p) (u : List (VecPow p m × PFC p)) :
    wittVectorTeichmuller (x :: u) = WittVector.teichmuller p x.2 • mvPolyAux_30 x.1 + wittVectorTeichmuller u := by
  simp [wittVectorTeichmuller]
/-- 化简后证明u'恒等式。 -/
theorem addEq_118 (u u' : List (VecPow p m × PFC p)) : wittVectorTeichmuller (u ++ u') =
    wittVectorTeichmuller u + wittVectorTeichmuller u' := by
  simp [wittVectorTeichmuller]
/-- 逐点定义submSubfieldSubfield_3。 -/
def submSubfieldSubfield_3 (l : ℕ) (L : List (ℕ × PFC p)) : List (VecPow p m × PFC p) :=
  L.map fun d => ((p : ZMod (p ^ (m + 1))) ^ d.1 • bVec l, d.2)
/-- 用归纳法证明幂恒等式。 -/
theorem finsuppSingle_11 (l : ℕ) (L : List (ℕ × PFC p)) : wittVectorTeichmuller (submSubfieldSubfield_3 (m := m) l L) =
    Finsupp.single l (L.map fun d =>
      WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittField p)).sum := by
  induction L with
  | nil => simp [submSubfieldSubfield_3, submSubfieldEqZero]
  | cons d L ih =>
    rw [submSubfieldSubfield_3, List.map_cons, wittVectorEq_50, ← submSubfieldSubfield_3, ih, List.map_cons, List.sum_cons,
        Finsupp.single_add]
    congr 1
    simp only [mvPolyAux_30, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, mul_one]
/-- 化简后证明y.1为零。 -/
theorem memMapMem {l : ℕ} (hl : l ≠ 0) (L : List (ℕ × PFC p)) : ∀ y ∈ submSubfieldSubfield_3 (m := m) l L,
    y.1 0 = 0 := by
  intro y hy
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
  simp [hl]
/-- 用归纳法证明WittField。 -/
theorem powDvdWittVector (L : List (ℕ × PFC p)) : (p : WittField p) ^ (m + 1) ∣
    (L.map fun d => WittVector.teichmuller p d.2 *
        (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittField p)).sum -
      (L.map fun d => (p : WittField p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := powDvdSub_2 (m := m) (N := p ^ d.1) (x := (p : ZMod (p ^ (m + 1))) ^ d.1)
        (by push_cast; rfl)
    push_cast at h
    have e : ∀ a b c e : WittField p, a + b - (c + e) = (a - c) + (b - e) := fun _ _ _ _ => by ring
    rw [e]
    refine dvd_add ?_ ih
    have e' : WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittField p) -
        (p : WittField p) ^ d.1 * WittVector.teichmuller p d.2 =
        WittVector.teichmuller p d.2 * ((((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittField p) - (p :
            WittField p) ^ d.1) := by
      ring
    rw [e']
    exact dvd_mul_of_dvd_right h _
/-- 分情形证明所需的L存在。 -/
theorem existsSubfield_3 (l : ℕ) (x : WittField p) : ∃ L : List (ℕ × PFC p),
    (wittVectorTeichmuller (submSubfieldSubfield_3 (m := m) l L)).RealZMODCond (m + 1) (Finsupp.single l x) := by
  obtain ⟨L, hL⟩ := expBd5 x (m + 1)
  refine ⟨L, fun l' => ?_⟩
  rw [finsuppSingle_11]
  by_cases e : l' = l
  · subst e
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    have h := dvd_sub (powDvdWittVector (m := m) L) hL
    rwa [sub_sub_sub_cancel_right] at h
  · simp [Ne.symm e]
/-- 用归纳法证明所需的u存在。 -/
theorem pow17 (w : IsUnitRealZMODCondCarrier p) (hw : w 0 = 0) : ∃ u : List (VecPow p m × PFC p),
    (∀ y ∈ u, y.1 0 = 0) ∧
    (wittVectorTeichmuller u).RealZMODCond (m + 1) w := by
  revert hw
  refine Finsupp.induction w (fun _ => ⟨[], by simp, by rw [submSubfieldEqZero]; exact realZMODCond_4 _⟩) ?_
  intro l x f hl hx ih hw
  have rEqZero : f 0 = 0 ∨ l = 0 := by
    by_cases h : l = 0
    · exact .inr h
    · left
      simpa [Finsupp.single_apply, Ne.symm h] using hw
  have hAlgNeZero : l ≠ 0 := by
    rintro rfl
    apply hx
    simpa [Finsupp.notMem_support_iff.1 hl] using hw
  obtain ⟨u, hu, hc⟩ := ih (rEqZero.resolve_right hAlgNeZero)
  obtain ⟨L, hL⟩ := existsSubfield_3 (m := m) l x
  refine ⟨submSubfieldSubfield_3 l L ++ u, fun y hy => ?_, ?_⟩
  · rcases List.mem_append.1 hy with h | h
    · exact memMapMem hAlgNeZero L y h
    · exact hu y h
  · rw [addEq_118]
    exact realZMODCond_6 hL hc
/-- 由sum_add_index'推出和式恒等式。 -/
theorem addEq_318 (g : stabPow p m) (v v' : IsUnitRealZMODCondCarrier p) : sumMvPoly g (v + v') =
    sumMvPoly g v + sumMvPoly g v' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _
/-- 改写后证明sumMvPoly恒等式。 -/
theorem finsuppSumSmulIndexEq (g : stabPow p m) (c : WittField p) (v : IsUnitRealZMODCondCarrier p) : sumMvPoly g (c • v) =
    c • sumMvPoly g v := by
  rw [sumMvPoly, Finsupp.sum_smul_index' fun k => zero_smul (WittField p) (mvPolyAux_30 (g.1 (bVec k))), sumMvPoly,
      Finsupp.smul_sum]
  simp only [smul_eq_mul, mul_smul]
/-- 由sum_sub_index推出差恒等式。 -/
theorem subEq_112 (g : stabPow p m) (v v' : IsUnitRealZMODCondCarrier p) : sumMvPoly g (v - v') =
    sumMvPoly g v - sumMvPoly g v' :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _
/-- 改写后证明sumMvPoly恒等式。 -/
theorem sumEq_209 (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) (l : ℕ) :
    sumMvPoly g v l = v.sum fun k x => x * mvPolyAux_30 (g.1 (bVec k)) l := by
  rw [sumMvPoly, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]
/-- 改写后证明sumMvPoly。 -/
theorem realZMODCond_2 (g : stabPow p m) {v v' : IsUnitRealZMODCondCarrier p} (h : v.RealZMODCond (m + 1) v') :
    (sumMvPoly g v).RealZMODCond (m + 1) (sumMvPoly g v') := fun l => by
  rw [← Finsupp.sub_apply, ← subEq_112, sumEq_209, Finsupp.sum]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (by rw [Finsupp.sub_apply]; exact h k) _
/-- 改写后证明sumMvPoly。 -/
theorem mvPolyRealZMODCond (g : stabPow p m) (a : VecPow p m) :
    (sumMvPoly g (mvPolyAux_30 a)).RealZMODCond (m + 1) (mvPolyAux_30 (g.1 a)) :=
  fun l => by
    have hs : (mvPolyAux_30 a).support ⊆ a.support := Finsupp.support_mapRange
    rw [sumEq_209, Finsupp.sum_of_support_subset _ hs _ fun k _ =>
        zero_mul (mvPolyAux_30 (g.1 (bVec k)) l), mvPolyEq_54]
    simp only [mvPolyEq_54]
    have key : ((∑ k ∈ a.support, (a k).val * (g.1 (bVec k) l).val : ℕ) : ZMod (p ^ (m + 1))) =
        g.1 a l := by
      conv_rhs => rw [← Finsupp.sum_single a]
      rw [map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
      push_cast [ZMod.natCast_zmod_val]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have h := powDvdSub_2 key
    push_cast at h
    rw [← dvd_neg, neg_sub]
    exact h
/-- 用归纳法证明sumMvPoly。 -/
theorem realZMODCondGt (g : stabPow p m) (u : List (VecPow p m × PFC p)) :
    (sumMvPoly g (wittVectorTeichmuller u)).RealZMODCond (m + 1) (wittVectorTeichmuller (u.map fun x => (g.1 x.1, x.2))) := by
  induction u with
  | nil =>
    rw [submSubfieldEqZero, List.map_nil, submSubfieldEqZero, sumMvPoly, Finsupp.sum_zero_index]
    exact realZMODCond_4 _
  | cons x u ih =>
    rw [wittVectorEq_50, addEq_318, finsuppSumSmulIndexEq, List.map_cons, wittVectorEq_50]
    exact realZMODCond_6 (realZMODCond_3 _ (mvPolyRealZMODCond g x.1)) ih
omit [Fact p.Prime] in
/-- 由sgModIff.1推出g.1为零。 -/
theorem valueEqZero_152 {g : stabPow p m} (hH : valStrictBd g (hyp 1 0) = hyp 1 0) {v : VecPow p m}
    (hvAux : v 0 = 0) : g.1 v 0 = 0 :=
  sgModIff.1 (hH.le (Submodule.mem_map_of_mem (sgModIff.2 hvAux)))
omit [Fact p.Prime] in
/-- 改写后证明g.1恒等式。 -/
theorem withZeroMulIntEq {g : stabPow p m} (hg : g.1 (bVec 0) = bVec 0) (v : VecPow p m) : g.1 v =
    v 0 • bVec 0 + g.1 (v.erase 0) := by
  conv_lhs => rw [← Finsupp.single_add_erase 0 v]
  rw [map_add, ← Finsupp.smul_single_one, map_smul, hg]
omit [Fact p.Prime] in
/-- 用外延性验证乘积恒等式。 -/
theorem submEq_93 {g : stabPow p m} (hg : g.1 (bVec 0) = bVec 0) (hH : valStrictBd g (hyp 1 0) = hyp 1 0) (u : VecPow p m) :
    g * sm42 0 u = sm42 0 (g.1 u) * g := by
  have off : ∀ v : VecPow p m, g.1 (v.erase 0) 0 = 0 :=
      fun v => valueEqZero_152 hH Finsupp.erase_same
  have zero : ∀ v : VecPow p m, g.1 v 0 = v 0 := fun v => by
    rw [withZeroMulIntEq hg v, Finsupp.add_apply, off, add_zero, Finsupp.smul_apply, smul_eq_mul]
    simp
  have erase : (g.1 u).erase 0 = g.1 (u.erase 0) := by
    rw [withZeroMulIntEq hg u, Finsupp.erase_add,
        Finsupp.erase_of_notMem_support (f := g.1 (u.erase 0)) (by simpa using off u)]
    simp
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change g.1 ((sm42 0 u).1 v) = (sm42 0 (g.1 u)).1 (g.1 v)
  rw [smEqErase, smEqErase, map_add, map_smul, zero, erase]
section Action
variable {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ) {g : stabPow p m}
/-- 改写后证明乘积恒等式。 -/
theorem gamEq_23 (hg : g.1 (bVec 0) = bVec 0) (hH : valStrictBd g (hyp 1 0) = hyp 1 0) (u : VecPow p m) (D : ℕ)
    (t : PFC p) :
    X.a g * X.gam 0 u D t = X.gam 0 (g.1 u) D t * X.a g := by
  have fix : X.sf8 g (X.nlA 0) = X.nlA 0 := by
    rw [← X.mvP33, X.sfEqMvP2 hH (u := 0) (by simpa using hg) 0]
    simp
  have comm : ∀ s : (PFC p)ˣ, X.a g * sgSub ((X.nlA 0).tor p D s) =
      sgSub ((X.nlA 0).tor p D s) * X.a g :=
    fun s => by rw [X.torEqSF, fix]
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨s, rfl⟩
  · rw [X.gamEqOne, X.gamEqOne, mul_one, one_mul]
  · simp only [SFModules.gam, s.ne_zero, dite_false, Units.mk0_val]
    rw [← map_inv]
    simp only [mul_assoc]
    rw [← mul_assoc (X.a g), comm, mul_assoc, ← mul_assoc (X.a g) (X.a (sm42 0 u)), ← map_mul,
        submEq_93 hg hH,
      map_mul, mul_assoc, comm]
/-- 用归纳法证明乘积恒等式。 -/
theorem mulEq_372 (hg : g.1 (bVec 0) = bVec 0) (hH : valStrictBd g (hyp 1 0) = hyp 1 0) (u : List (VecPow p m × PFC p))
    (D : ℕ) :
    X.a g * X.subA6 D u = X.subA6 D (u.map fun x => (g.1 x.1, x.2)) * X.a g := by
  induction u with
  | nil => simp [SFModules.subA6]
  | cons x u ih =>
    simp only [SFModules.subA6, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, gamEq_23 X hg hH, mul_assoc, ih, mul_assoc]
/-- 改写后证明X.a恒等式。 -/
theorem mulSmulMulEqGt (hg : g.1 (bVec 0) = bVec 0) (hH : valStrictBd g (hyp 1 0) = hyp 1 0) (u : List (VecPow p m × PFC p))
    (D : ℕ) :
    X.a g • X.rkEqSm D u = X.rkEqSm D (u.map fun x => (g.1 x.1, x.2)) := by
  rw [SFModules.rkEqSm, SFModules.rkEqSm, ← mul_smul, mulEq_372 X hg hH, mul_smul,
      X.zModSubfldEq g (.inl (Submodule.fg_span_singleton _))]
  congr 2
  rw [valStrictBd, Submodule.map_span, Set.image_singleton]
  simp [hg]
end Action
/-- 逐点定义submSubfieldSubfield_5。 -/
def submSubfieldSubfield_5 (a : ℕ) (t : PFC p) (u : List (VecPow p m × PFC p)) : List (VecPow p m × PFC p) :=
  u.flatMap fun x => [(x.1 - x.1 a • bVec a, x.2), (x.1 a • bVec a, t * x.2)]
/-- 化简后证明x.1为零。 -/
theorem valueEqZero_391 {a : ℕ} (ha : a ≠ 0) (t : PFC p) {u : List (VecPow p m × PFC p)}
    (hu : ∀ x ∈ u, x.1 0 = 0) :
    ∀ x ∈ submSubfieldSubfield_5 a t u, x.1 0 = 0 := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [hu y hy, Ne.symm ha]
/-- 用归纳法证明乘积恒等式。 -/
theorem wittVectorEq_65 (a : ℕ) (t : PFC p) (u : List (VecPow p m × PFC p)) (l : ℕ) :
    wittVectorTeichmuller (submSubfieldSubfield_5 a t u) l = if l =
        a then WittVector.teichmuller p t * wittVectorTeichmuller u l else wittVectorTeichmuller u l := by
  induction u with
  | nil => simp [submSubfieldSubfield_5, submSubfieldEqZero]
  | cons x u ih =>
    rw [submSubfieldSubfield_5, List.flatMap_cons, ← submSubfieldSubfield_5, addEq_118, wittVectorEq_50, wittVectorEq_50,
        submSubfieldEqZero,
      wittVectorEq_50]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, mvPolyEq_54, ih, map_mul,
        (add_zero)]
    by_cases e : l = a
    · subst e
      simp only [↓reduceIte, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      simp
      ring
    · simp [e]
/-- 改写后证明RealZMODCond。 -/
theorem realZMODCondUpdate {a : ℕ} (t : PFC p) {u : List (VecPow p m × PFC p)} {w : IsUnitRealZMODCondCarrier p}
    (h : (wittVectorTeichmuller u).RealZMODCond (m + 1) w) :
    (wittVectorTeichmuller (submSubfieldSubfield_5 a t u)).RealZMODCond (m + 1) (w.update a (WittVector.teichmuller p t * w a)) :=
        fun l => by
  rw [wittVectorEq_65, Finsupp.update_apply]
  split_ifs with e
  · subst e
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (h l) _
  · exact h l
/-- 逐点定义subfieldAux_42。 -/
def subfieldAux_42 (u : List (VecPow p m × PFC p)) : submSubfldSubfld2 p m ℕ :=
  u.map fun x => (x.1, fun i => subfieldAux_7 i x.2)
/-- 逐点定义subfieldAux_74。 -/
def subfieldAux_74 (a : ℕ) (u : List (VecPow p m × PFC p)) : monCol (ℕ → PFC p) :=
  (u.map fun x => ((x.1 a).val : ℤ) • colId fun i => subfieldAux_7 i x.2).sum
/-- 逐点定义submSubfieldSubfield_4。 -/
def submSubfieldSubfield_4 (a : ℕ) (u : List (VecPow p m × PFC p)) : toAffPt9 p m ℕ :=
  finAdj (u.map fun x => (x.1 - x.1 a • bVec a, fun i => subfieldAux_7 i x.2))
/-- 改写后证明c.val恒等式。 -/
theorem castSmulEqZsmulZModEq (c : ZMod (p ^ (m + 1))) (v : VecPow p m) : ((c.val : ℤ)) • v = c • v := by
  rw [← Int.cast_smul_eq_zsmul (ZMod (p ^ (m + 1))), Int.cast_natCast, ZMod.natCast_zmod_val]
/-- 用归纳法证明finAdj恒等式。 -/
theorem subfieldEq_16 (a : ℕ) (u : List (VecPow p m × PFC p)) :
    finAdj (subfieldAux_42 u) = smA (subfieldAux_74 a u) (bVec a) + submSubfieldSubfield_4 a u := by
  induction u with
  | nil => simp [subfieldAux_42, subfieldAux_74, submSubfieldSubfield_4, finAdj, srMvPS3]
  | cons x u ih =>
    simp only [subfieldAux_42, subfieldAux_74, submSubfieldSubfield_4, List.map_cons, List.sum_cons, finsupp17] at ih ⊢
    rw [ih, add37, colEqFinsupp, castSmulEqZsmulZModEq]
    have e : (Finsupp.single (fun i => subfieldAux_7 i x.2) x.1 : toAffPt9 p m ℕ) =
        Finsupp.single (fun i => subfieldAux_7 i x.2) (x.1 a • bVec a) +
          Finsupp.single (fun i => subfieldAux_7 i x.2) (x.1 - x.1 a • bVec a) := by
      rw [← Finsupp.single_add, add_sub_cancel]
    rw [e]
    abel
/-- 用归纳法证明两项为零。 -/
theorem valueEqZero_393 (a : ℕ) (u : List (VecPow p m × PFC p)) (s : ℕ → PFC p) :
    submSubfieldSubfield_4 a u s a = 0 := by
  classical
  induction u with
  | nil => simp [submSubfieldSubfield_4, finAdj]
  | cons x u ih =>
    simp only [submSubfieldSubfield_4, List.map_cons, finsupp17] at ih ⊢
    rw [Finsupp.add_apply, Finsupp.add_apply, ih, Finsupp.single_apply]
    split_ifs <;> simp
/-- 由map_mul推出乘积恒等式。 -/
theorem mulEq_428 (D : ℕ) (t s : PFC p) : subfieldAux_7 D (t * s) =
    subfieldAux_7 D t * subfieldAux_7 D s :=
  map_mul _ t s
/-- 改写后证明乘积恒等式。 -/
theorem colEqEq_4 (r s : ℕ → PFC p) (z : ℤ) : colId r * (z • colId s) = z • colId (r * s) := by
  rw [mul_smul_comm, colId, colId, colId, MonoidAlgebra.single_mul_single, one_mul]
/-- 用归纳法证明finAdj恒等式。 -/
theorem subfieldEqColEq (a : ℕ) (t : (PFC p)ˣ) (u : List (VecPow p m × PFC p)) :
    finAdj (subfieldAux_42 (submSubfieldSubfield_5 a (t : PFC p) u)) =
      smA ((colId fun i => ((adjoinRoot i t : (PFC p)ˣ) : PFC p)) * subfieldAux_74 a u)
               (bVec a) + submSubfieldSubfield_4 a u := by
  induction u with
  | nil => simp [subfieldAux_42, submSubfieldSubfield_5, subfieldAux_74, submSubfieldSubfield_4, finAdj, srMvPS3]
  | cons x u ih =>
    have e : (fun i => subfieldAux_7 i ((t : PFC p) * x.2)) =
        (fun i => ((adjoinRoot i t : (PFC p)ˣ) : PFC p)) * fun i => subfieldAux_7 i x.2 :=
      funext fun i => mulEq_428 i _ _
    simp only [subfieldAux_42, submSubfieldSubfield_5, subfieldAux_74, submSubfieldSubfield_4, List.flatMap_cons, List.map_append,
        List.map_cons,
      List.map_nil, List.sum_cons, add112, finsupp17] at ih ⊢
    rw [ih, mul_add, add37, colEqEq_4, colEqFinsupp, castSmulEqZsmulZModEq, ← e, show finAdj ([] : submSubfldSubfld2 p m ℕ) =
        0 from rfl]
    abel
section Points
variable {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ)
/-- 由X.rkEqSm构造atomSup_2。 -/
def atomSup_2 (u : List (VecPow p m × PFC p)) (D : ℕ) : Ω.F := X.rkEqSm D (submSubfieldSubfield D u)
/-- 要求所需的u存在。 -/
def SubmSubfieldSubfieldCond_4 (w : IsUnitRealZMODCondCarrier p) (y : Ω.F) : Prop :=
  ∃ u : List (VecPow p m × PFC p), (∀ x ∈ u, x.1 0 = 0) ∧
  (wittVectorTeichmuller u).RealZMODCond (m + 1) w ∧ AtTopCond_2 p (atomSup_2 X u) y
/-- 组合各分量定义epsilonAux_2。 -/
def epsilonAux_2 (w : IsUnitRealZMODCondCarrier p) : Ω.F := @Classical.epsilon _ ⟨X.ζ ⊥⟩ (SubmSubfieldSubfieldCond_4 X w)
omit [Fact p.Prime] in
/-- 由hc推出AtTopCond_2。 -/
theorem hcAnd_2 {L : Type} [CRL L] {x x' : ℕ → L2F L} {y : L2F L}
    (h : ∃ c : ℝ, ∀ᶠ D in atTop, SuccH (x D) (x' D) (c / (p : ℝ) ^ D)) (h' : AtTopCond_2 p x' y) :
        AtTopCond_2 p x y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD => add_div c c' ((p : ℝ) ^ D) ▸ hD.1.trans hD.2⟩
/-- 由hy推出AtTopCond_2。 -/
theorem atomSupEpsilon (lim : PrimeSubfieldCond_2) (hcg : SubmSubfieldSubfieldCond_2 X) (hca : SubmSubfieldSubfieldCond_3 X)
    (u : List (VecPow p m × PFC p)) (w : IsUnitRealZMODCondCarrier p) (hu : ∀ x ∈ u, x.1 0 = 0)
    (hw : (wittVectorTeichmuller u).RealZMODCond (m + 1) w) :
    AtTopCond_2 p (atomSup_2 X u) (epsilonAux_2 X w) := by
  obtain ⟨y, hy⟩ := (lim p Ω (atomSup_2 X u)).1 (hca u)
  obtain ⟨u', hu', hw', hl⟩ := Classical.epsilon_spec (p := SubmSubfieldSubfieldCond_4 X w) ⟨y, u, hu, hw, hy⟩
  exact hcAnd_2 (hcg u u' hu hu' (realZMODCondV hw (realZMODCond hw'))) hl
/-- 改写后证明X.a恒等式。 -/
theorem epsilonEq (lim : PrimeSubfieldCond_2) (hcg : SubmSubfieldSubfieldCond_2 X) (hca : SubmSubfieldSubfieldCond_3 X) (g : stabPow p m)
    (w : IsUnitRealZMODCondCarrier p)
    (hw : w 0 = 0) (hg : g.1 (bVec 0) = bVec 0) (hH : valStrictBd g (hyp 1 0) = hyp 1 0) :
    X.a g • epsilonAux_2 X w = epsilonAux_2 X (sumMvPoly g w) := by
  obtain ⟨u, hu, hc⟩ := pow17 (m := m) w hw
  have hu' : ∀ x ∈ u.map (fun x => (g.1 x.1, x.2)), x.1 0 = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact valueEqZero_152 hH (hu y hy)
  have exMatFull : AtTopCond_2 p (atomSup_2 X (u.map fun x => (g.1 x.1, x.2)))
      (X.a g • epsilonAux_2 X w) := by
    obtain ⟨c, hc'⟩ := atomSupEpsilon X lim hcg hca u w hu hc
    refine ⟨c, hc'.mono fun D hD => ?_⟩
    have e : atomSup_2 X (u.map fun x => (g.1 x.1, x.2)) D = X.a g • atomSup_2 X u D := by
      rw [atomSup_2, atomSup_2, mulSmulMulEqGt X hg hH]
      simp [submSubfieldSubfield, List.map_map, Function.comp_def]
    rw [e]
    exact hD.smul _
  exact (lim p Ω _).2.1 _ _ exMatFull (atomSupEpsilon X lim hcg hca _ _ hu'
    (realZMODCondV (realZMODCond (realZMODCondGt g u)) (realZMODCond_2 g hc)))
/-- 改写后证明所需的c存在。 -/
theorem existsAtTopTor {a : ℕ} (ha : a ≠ 0) (t : (PFC p)ˣ) (u : List (VecPow p m × PFC p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, SuccH (sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • atomSup_2 X u D)
      (atomSup_2 X (submSubfieldSubfield_5 a (t : PFC p) u) D) (c / (p : ℝ) ^ D) := by
  have s₁ := (X.valBd35 (subfieldAux_42 u)).smul fun D i => sgSub ((X.nlA a).tor p D (adjoinRoot i t))
  rw [subfieldEq_16 a u] at s₁
  have s₂ := X.torGt ha (subfieldAux_74 a u) (valueEqZero_393 a u) fun i => adjoinRoot i t
  have s₃ := X.valBd35 (subfieldAux_42 (submSubfieldSubfield_5 a (t : PFC p) u))
  rw [subfieldEqColEq a t u] at s₃
  obtain ⟨c, hc⟩ := s₁.trans (s₂.trans s₃.symm)
  have e : ∀ v : List (VecPow p m × PFC p), ∀ D, X.valBd13 (subfieldAux_42 v) D D = atomSup_2 X v D :=
      fun v D => by
    simp [SFModules.valBd13, submSubfldSubfld2.at, subfieldAux_42, atomSup_2, submSubfieldSubfield, List.map_map, Function.comp_def]
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have h := hD D
  simp only at h
  rwa [e, e] at h
/-- 由hu推出AtTopCond_2。 -/
theorem torGt_2 (lim : PrimeSubfieldCond_2) (hcg : SubmSubfieldSubfieldCond_2 X) (hca : SubmSubfieldSubfieldCond_3 X) {a : ℕ}
    (t : (PFC p)ˣ)
    (w : IsUnitRealZMODCondCarrier p) (ha : a ≠ 0) (hw : w 0 = 0) :
    AtTopCond_2 p (fun D => sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • epsilonAux_2 X w)
      (epsilonAux_2 X (w.update a (WittVector.teichmuller p (t : PFC p) * w a))) := by
  obtain ⟨u, hu, hc⟩ := pow17 (m := m) w hw
  obtain ⟨c₁, h₁⟩ := atomSupEpsilon X lim hcg hca u w hu hc
  obtain ⟨c₂, h₂⟩ := existsAtTopTor X ha t u
  obtain ⟨c₃, h₃⟩ := atomSupEpsilon X lim hcg hca _ _ (valueEqZero_391 ha _ hu)
      (realZMODCondUpdate (t : PFC p) hc)
  refine ⟨c₁ + c₂ + c₃, (h₁.and (h₂.and h₃)).mono fun D hD => ?_⟩
  have h := ((hD.1.smul (sgSub ((X.nlA a).tor p D (adjoinRoot D t)))).symm.trans hD.2.1).trans hD.2.2
  rwa [← add_div, ← add_div] at h
end Points
end ArithAllDegreesFormCond_15
open ArithAllDegreesFormCond_15 in
/-- 由lim推出该结论。 -/
theorem limEpsilon : ArithAllDegreesFormCond_15 := by
  intro lim p _ m Ω κ X _ hcg hca
  exact ⟨{ pt := epsilonAux_2 X
           word := fun u w hu hw => atomSupEpsilon X lim hcg hca u w hu hw
           move := fun g w hw hg hH => epsilonEq X lim hcg hca g w hw hg hH
           smLeSum := fun a t w ha hw => torGt_2 X lim hcg hca t w ha hw }⟩
end Arithmetic.AllDegreesForm
end
end

/- P.M62620 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace PrimeSubfieldCond_10
variable {p m : ℕ}
/-- 改写后证明s.1恒等式。 -/
theorem submSubfieldEq_4 {s : stabPow p m} {i a : ℕ} (hs : EquivSwapCond s i) (ha0 : a ≠ 0) (hai : a ≠ i) : s.1 (bVec a) =
    bVec a := by
  rw [hs, Equiv.swap_apply_of_ne_of_ne ha0 hai]
variable [Fact p.Prime]
/-- 用外延性验证valStrictBd恒等式。 -/
theorem mulEqMulOneEq {s : stabPow p m} {i a : ℕ} (hs : EquivSwapCond s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    valStrictBd s (hyp 1 a) = hyp 1 a := by
  have hsa : Equiv.swap 0 i a = a := Equiv.swap_apply_of_ne_of_ne ha0 hai
  have ne : ∀ l, l ≠ a → Equiv.swap 0 i l ≠ a := fun l hl h =>
    hl ((Equiv.swap 0 i).injective (h.trans hsa.symm))
  rw [mul72, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Equiv.swap 0 i l, ne l hl, (hs l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, ne l hl, ?_⟩
    change s.1 (bVec _) = bVec l
    rw [hs, Equiv.swap_apply_self]
variable {Ω : FMS.{0} (PFC p)} {κ : ℝ}
/-- 用外延性验证X.sf8恒等式。 -/
theorem subfieldEq_13 (X : SFModules m Ω κ) {s : stabPow p m} {i a : ℕ} (hs : EquivSwapCond s i) (ha0 : a ≠ 0)
    (hai : a ≠ i) :
    X.sf8 s (X.nlA a) = X.nlA a := by
  refine MatMod.ext ?_ ?_
  · change X.act.lmIff s (X.nlA a).up = (X.nlA a).up
    rw [X.aevalId2L, X.zMod_5 s _ (.inl (Submodule.fg_span_singleton _)), eval2, span21,
        Set.image_singleton,
      submSubfieldEq_4 hs ha0 hai]
  · change X.act.lmIff s (X.nlA a).degEv = (X.nlA a).degEv
    rw [X.smBdEq, X.zMod_5 s _ (.inr (SupportedFrange.sgZMod11 a)), mulEqMulOneEq hs ha0 hai]
end PrimeSubfieldCond_10
open PrimeSubfieldCond_10 in
/-- 改写后证明PrimeSubfieldCond_10。 -/
theorem commSubgroupSub : PrimeSubfieldCond_10 := by
  intro hNlt p _ m Ω κ X s i a t y y' hs ha0 hai hy hT
  have comm : ∀ D, X.a s • sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y =
      sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y := fun D => by
    rw [smul_smul, X.torEqSF, subfieldEq_13 X hs ha0 hai, mul_smul, hy]
  have hT' : AtTopCond_2 p (fun D => sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y) (X.a s • y') := by
    obtain ⟨c, hc⟩ := hT
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have h := hD.smul (X.a s)
    rwa [comm D] at h
  exact ((hNlt p Ω _).2.1 _ _ hT hT').symm
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 要求X.Over等条件同时成立。 -/
def PrimeSubfieldCond_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ)
    (X : SFModules m Ω κ) (Λ : LineRealZMODCondIntRuleData X) (s : stabPow p m) (i : ℕ)
  (v : IsUnitRealZMODCondCarrier p) (j : ℕ), EquivSwapCond s i → v 0 = 0 → v i = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 →
  X.Over {N | RkH 1 i N} (Λ.line v j) ∧
    (APF.RMA.box (((APF.RMA.box (Λ.line v j) (X.ζ (isHomMap (bVec i) (m + 1 - j)))))) (X.ζ (eval2 (bVec i)))) =
      (APF.RMA.box (X.a s • Λ.pt ((p : WittField p) ^ (m + 1 - j) • v)) (X.ζ (eval2 (bVec i))))
/-- 要求所需的s存在。 -/
def PrimeSubgroupZModCond_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m i : ℕ), ∃ s : stabPow p m, EquivSwapCond s i
/-- 要求sumMvPoly恒等式。 -/
def PrimeSubgroupZModCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) (i : ℕ),
    v 0 = 0 →
  g.1 (bVec 0) = bVec 0 → valStrictBd g (hyp 1 0) = hyp 1 0 → v.IsUnitRealZMODCondCond →
  (sumMvPoly g v) 0 = 0 ∧ (sumMvPoly g v).IsUnitRealZMODCondCond ∧
      ((∀ l, v l ≠ 0 → g.1 (bVec l) i = 0) → (sumMvPoly g v) i = 0) ∧
    ∀ c : WittField p, sumMvPoly g (c • v) = c • sumMvPoly g v
/-- 要求所需的i存在。 -/
def PrimeNeZeroCond_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (m : ℕ) (ι : ℕ ↪ ℕ)
    (h : APF.Ultralimits.sgEquiv) (L : Finset ℕ),
  ∃ i ∉ L, moveVar h (isHomE ι (bVec i : VecPow p m)) = isHomE ι (bVec i) ∧ ∀ x : W.M.F,
      ResGeo.RenamingDisjoint {elimBind p m ι i} x → h • x = x
/-- 要求RenamingDisjoint等条件同时成立。 -/
def PrimeNeZeroCond_17 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) [W.IsDense]
    (D : DigMod W) (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ), k ≤ m + 1 →
    ResGeo.RenamingDisjoint {elimBind p m ι i} (S.wittLow (gam U) lam ι (isHomMap (bVec i : VecPow p m) k)) ∧
      ResGeo.RenamingDisjoint {elimBind p m ι i} (S.wittLow (gam U) lam ι (eval2 (bVec i : VecPow p m)))
/-- 要求S.wittLow恒等式。 -/
def PrimeNeZeroCond_45 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) [W.IsDense]
    (D : DigMod W) (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (h : APF.Ultralimits.sgEquiv) (a a' : VecPow p m) (j : ℕ), SgRk a → SgRk a' → j ≤ m + 1 → moveVar h (isHomE ι a) =
      isHomE ι a' →
    h • S.wittLow (gam U) lam ι (isHomMap a j) = S.wittLow (gam U) lam ι (isHomMap a' j)
/-- 要求所需的u存在。 -/
def PrimeSubmSubfieldCond_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : IsUnitRealZMODCondCarrier p),
  ∃ u : List (VecPow p m × PFC p), (∀ l ∈ u, ∃ k, w k ≠ 0 ∧ ∃ c : ℕ, l.1 =
      (p : ZMod (p ^ (m + 1))) ^ c • bVec k) ∧
    (wittVectorTeichmuller u).RealZMODCond (m + 1) w
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_44 : Prop := PrimeSubfieldCond_4 → PrimeSubmSubfieldCond_3
/-- 要求isHomA恒等式。 -/
def PrimeNeZeroCond_30 : Prop := PrimeNeZeroCond_4 → PrimeNeZeroCond_45 → ∀ (p : ℕ) [Fact p.Prime] [NeZero p]
    (W : ResGG p) [W.IsDense] (D : DigMod W) (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ)
  (φ : Ω.toSMS.Hom W.M.toSMS) (hφ : FMS.SubAppH φ),
      (∀ N, ModulesH N → isHomA hφ (X.ζ N) = S.wittLow (gam U) lam ι N) →
  ∀ (h : APF.Ultralimits.sgEquiv) (g s : stabPow p m) (i E : ℕ) (u : List (VecPow p m × PFC p)), EquivSwapCond s i → i ≠ 0 →
    (∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧ moveVar h (isHomE ι l.1) =
        isHomE ι (g.1 l.1)) →
    moveVar h (isHomE ι (bVec i : VecPow p m)) = isHomE ι (bVec i) →
            (∀ x : W.M.F, ResGeo.RenamingDisjoint {elimBind p m ι i} x → h • x = x) →
    h • isHomA hφ (X.a s • X.rkEqSm E u) = isHomA hφ (X.a s • X.rkEqSm E (u.map fun l => (g.1 l.1, l.2)))
/-- 要求isHomA恒等式。 -/
def PrimeNeZeroCond_21 : Prop :=
  PrimeSubfieldCond_2 → PrimeSubmSubfieldCond_3 → PrimeNeZeroCond_30 → PrimeNeZeroCond_4 → PrimeNeZeroCond_45 → ∀ (p : ℕ) [Fact p.Prime]
      [NeZero p] (W : ResGG p) [W.IsDense] (D : DigMod W) (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ)
  (φ : Ω.toSMS.Hom W.M.toSMS) (hφ : FMS.SubAppH φ),
      (∀ N, ModulesH N → isHomA hφ (X.ζ N) = S.wittLow (gam U) lam ι N) →
  ∀ (O : WordSubmSubfieldSubfieldRule X) (h : APF.Ultralimits.sgEquiv) (g s : stabPow p m) (i : ℕ) (w : IsUnitRealZMODCondCarrier p), EquivSwapCond s i → i ≠ 0 → w 0 =
      0 → w i = 0 →
    g.1 (bVec 0) = bVec 0 → valStrictBd g (hyp 1 0) = hyp 1 0 →
    (∀ l, w l ≠ 0 → g.1 (bVec l) i = 0 ∧ moveVar h (isHomE ι (bVec l : VecPow p m)) = isHomE ι (g.1 (bVec l))) →
    moveVar h (isHomE ι (bVec i : VecPow p m)) = isHomE ι (bVec i) →
            (∀ x : W.M.F, ResGeo.RenamingDisjoint {elimBind p m ι i} x → h • x = x) →
    h • isHomA hφ (X.a s • O.pt w) = isHomA hφ (X.a s • O.pt (sumMvPoly g w))
/-- 要求n.DifferentiableIcc。 -/
def PrimeNeZeroCond_18 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) [W.IsDense]
    (D : DigMod W) (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ)
  (φ : Ω.toSMS.Hom W.M.toSMS) (hφ : FMS.SubAppH φ),
      (∀ N, ModulesH N → isHomA hφ (X.ζ N) = S.wittLow (gam U) lam ι N) →
  ∀ (i : ℕ) (y : Ω.F) (n : MatMod W.M), X.Over {N | RkH 1 i N} y →
      ResGeo.RenamingDisjoint {elimBind p m ι i} n.up →
    ResGeo.RenamingDisjoint {elimBind p m ι i} n.degEv → n.DifferentiableIcc (isHomA hφ y)
/-- 要求W.M.F等条件同时成立。 -/
def PrimeNeZeroCond_29 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (h : sgEquiv),
  (∀ x y : W.M.F, h • ((APF.RMA.box (x) (y))) = (APF.RMA.box (h • x) (h • y))) ∧
    ∀ (n : MatMod W.M) (x : W.M.F), h • n.up = n.up → h • n.degEv = n.degEv → n.DifferentiableIcc x → n.DifferentiableIcc (h • x)
/-- 要求两项恒等式。 -/
def PrimeNeZeroCond_27 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) [W.IsDense]
    (D : DigMod W) (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ) (x y : W.M.F), k ≤ m + 1 →
    (∀ n : MatMod W.M, ResGeo.RenamingDisjoint {elimBind p m ι i} n.up → ResGeo.RenamingDisjoint {elimBind p m ι i} n.degEv →
      n.DifferentiableIcc x ∧ n.DifferentiableIcc y) →
    (APF.RMA.box (((APF.RMA.box (x) (S.wittLow (gam U) lam ι (isHomMap (bVec i : VecPow p m) k))))) (S.wittLow (gam U) lam ι (eval2 (bVec i : VecPow p m)))) =
      (APF.RMA.box (((APF.RMA.box (y) (S.wittLow (gam U) lam ι (isHomMap (bVec i : VecPow p m) k))))) (S.wittLow (gam U) lam ι
          (eval2 (bVec i : VecPow p m)))) → x = y
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 改写后证明两项为零。 -/
private theorem valueEqZero_428 {p : ℕ} [Fact p.Prime] {v : IsUnitRealZMODCondCarrier p} {l : ℕ} (c : WittField p)
    (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, smul_zero]
/-- 由valueEqZero_428推出两项非零。 -/
private theorem valueNeZero_173 {p : ℕ} [Fact p.Prime] {v : IsUnitRealZMODCondCarrier p} {l : ℕ} {c : WittField p}
    (h : (c • v) l ≠ 0) :
    v l ≠ 0 := fun e => h (valueEqZero_428 c e)
/-- 用反证法证明LamSubfieldCond。 -/
theorem limLam (signE : PrimeSubfieldCond_16) (linkAux_10 : PrimeSubgroupZModCond_3) (linkAux_8 : PrimeSubgroupZModCond_2) (fname : PrimeNeZeroCond_16)
    (linkAux_9 : PrimeNeZeroCond_17) (linkAux_6 : PrimeNeZeroCond_45) (unifEqRoot : PrimeSubmSubfieldCond_3) (linkAux_5 : PrimeNeZeroCond_30)
    (linkAux_11 : PrimeNeZeroCond_21)
    (hz : PrimeNeZeroCond_4) (linkAux_7 : PrimeNeZeroCond_18) (linkAux_13 : PrimeNeZeroCond_29) (linkAux_12 : PrimeNeZeroCond_27) :
        LamSubfieldCond := by
  intro lim p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ Λ h g v j link h0 hu hj hg0 hgh algMap147
  obtain ⟨i, hiL, hvar, hfix⟩ := fname p W m ι h
    (insert 0 (v.support ∪ v.support.biUnion fun l => (g.1 (bVec l)).support))
  have hi0Aux : i ≠ 0 := fun e => hiL (e ▸ Finset.mem_insert_self _ _)
  have hviCore : v i = 0 := by
    by_contra hNeA
    exact hiL (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hNeA)))
  have hgi : ∀ l, v l ≠ 0 → g.1 (bVec l) i = 0 := fun l hl => by
    by_contra hNeA
    exact hiL (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨l, Finsupp.mem_support_iff.2 hl, Finsupp.mem_support_iff.2 hNeA⟩)))
  obtain ⟨s, hs⟩ := linkAux_10 p m i
  obtain ⟨h0Aux, hu', hi', hsmulA⟩ := linkAux_8 p m g v i h0 hg0 hgh hu
  obtain ⟨pMemIdeal, e1⟩ := signE p m Ω κ X Λ s i v j hs h0 hviCore hu hj
  obtain ⟨hOverEq, e2⟩ := signE p m Ω κ X Λ s i (sumMvPoly g v) j hs h0Aux (hi' hgi) hu' hj
  have fixedFieldMemIcc := linkAux_11 lim unifEqRoot linkAux_5 hz linkAux_6 p W D S U lam m hU hI ok ι Ω κ X φ hφ link
      Λ.toWordSubmSubfieldSubfieldRule h g s i
    ((p : WittField p) ^ (m + 1 - j) • v) hs hi0Aux (valueEqZero_428 _ h0) (valueEqZero_428 _ hviCore) hg0 hgh
    (fun l hl => ⟨hgi l (valueNeZero_173 hl), algMap147 l (valueNeZero_173 hl)⟩) hvar hfix
  rw [hsmulA] at fixedFieldMemIcc
  have hSubmSubfieldEqInl : ModulesH (isHomMap (bVec i : VecPow p m) (m + 1 - j)) := .inl (smSingleton _ _)
  have hAevalEqEqInl : ModulesH (eval2 (bVec i : VecPow p m)) := .inl (Submodule.fg_span_singleton _)
  have on := linkAux_9 p W D S U lam m hU hI ok ι i (m + 1 - j) (Nat.sub_le _ _)
  replace e1 := congrArg (isHomA hφ) e1
  replace e2 := congrArg (isHomA hφ) e2
  simp only [isHomA, FMS.coneE] at e1 e2
  rw [← isHomA, ← isHomA, ← isHomA, ← isHomA, link _ hSubmSubfieldEqInl, link _ hAevalEqEqInl] at e1 e2
  replace e1 := congrArg (h • ·) e1
  simp only [(linkAux_13 p W h).1, hfix _ on.1, hfix _ on.2] at e1
  rw [fixedFieldMemIcc] at e1
  refine linkAux_12 p W D S U lam m hU hI ok ι i (m + 1 - j) _ _ (Nat.sub_le _ _)
      (fun n hupAux hdn => ⟨?_, ?_⟩)
    (e1.trans e2.symm)
  · exact (linkAux_13 p W h).2 n _ (hfix _ hupAux) (hfix _ hdn)
      (linkAux_7 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n pMemIdeal hupAux hdn)
  · exact linkAux_7 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n hOverEq hupAux hdn
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace PrimeSubfieldCond_16
variable {p : ℕ} {m : ℕ} {s : stabPow p m} {i : ℕ}
/-- 化简后证明ResGeo.column恒等式。 -/
theorem equivEq_20 (hs : EquivSwapCond s i) (l : ℕ) : ResGeo.column s l =
    ResGeo.column 1 (Equiv.swap 0 i l) := by
  simp only [ResGeo.column, hs l]
  rfl
/-- 改写后证明s.1恒等式。 -/
theorem equivSwapApplyLeftEq (hs : EquivSwapCond s i) : s.1 (bVec 0) = bVec i := by
  rw [hs 0, Equiv.swap_apply_left]
/-- 用外延性验证hyp恒等式。 -/
theorem unfoldEquivEq_2 (hs : EquivSwapCond s i) : hyp s 0 = hyp 1 i := by
  unfold hyp
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, (equivEq_20 hs l).symm⟩
    rw [Set.mem_singleton_iff] at h ⊢
    exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at h ⊢
      exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_right 0 i).symm)
    · rw [equivEq_20 hs, Equiv.swap_apply_self]
/-- 改写后证明RkH。 -/
theorem mulOneUnfold [Fact p.Prime] (hs : EquivSwapCond s i) {N : sr5 p m} (h : RkH 1 0 N) :
    RkH 1 i (valStrictBd s N) := by
  have exMatFull := h.valStrictBd s
  rw [mul_one] at exMatFull
  unfold RkH at exMatFull ⊢
  rw [unfoldEquivEq_2 hs, equivEq_20 hs, Equiv.swap_apply_left] at exMatFull
  exact exMatFull
variable [Fact p.Prime] {Ω : FMS.{0} (PFC p)} {κ : ℝ} {X : SFModules m Ω κ}
/-- 逐点验证isHomA恒等式。 -/
theorem actEq_4 (g : stabPow p m) {M : FMS.{0} (PFC p)} {Φ : Ω.toSMS.Hom M.toSMS} (h : FMS.SubAppH Φ)
    (x : Ω.F) :
    isHomA h (X.a g • x) = isHomA ((X.act.coneStep g).comp h) x :=
  L2F.ext (funext fun _ => rfl)
/-- 改写后证明X.Over。 -/
theorem overAux_12 (hs : EquivSwapCond s i) {y : Ω.F} (hy : X.Over {N | RkH 1 0 N} y) :
    X.Over {N | RkH 1 i N} (X.a s • y) := fun M Φ h n hn => by
  rw [actEq_4]
  refine hy M _ _ n fun N hN => ?_
  rw [← actEq_4, X.zModSubfldEq s (RkH.inlInr11 hN)]
  exact hn _ (mulOneUnfold hs hN)
end PrimeSubfieldCond_16
open PrimeSubfieldCond_16 in
/-- 化简后证明PrimeSubfieldCond_16。 -/
theorem fixLine : PrimeSubfieldCond_16 := by
  intro p _ m Ω κ X Λ s i v j hs hv0Aux hviCore hvAux hj
  have fix : X.a s • Λ.line v j = Λ.line v j := Λ.swap s i v j hv0Aux hviCore hvAux hj hs
  refine ⟨fix ▸ overAux_12 hs (Λ.overLine v j hv0Aux hvAux hj), ?_⟩
  have law := congrArg (X.a s • ·) (Λ.val_sup_add_val_inf v j hv0Aux hvAux hj)
  simp only [sg17.boxE] at law
  rwa [fix, X.zModSubfldEq s (.inl (smSingleton (bVec 0) (m + 1 - j))),
    X.zModSubfldEq s (.inl (Submodule.fg_span_singleton (bVec 0 : VecPow p m))), spanSingletonEq, span21,
        Set.image_singleton,
    equivSwapApplyLeftEq hs] at law
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end
section
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.ResGeo
namespace PrimeSubgroupZModCond_3
/-- 由Finsupp.domLCongr构造submSubfieldZMod_5。 -/
def submSubfieldZMod_5 (p m i : ℕ) : VecPow p m ≃ₗ[ZMod (p ^ (m + 1))] VecPow p m :=
  Finsupp.domLCongr (Equiv.swap 0 i)
/-- 化简后证明submSubfieldZMod_5恒等式。 -/
theorem equivEq_19 (p m i l : ℕ) : submSubfieldZMod_5 p m i (bVec l) = bVec (Equiv.swap 0 i l) := by
  simp [submSubfieldZMod_5, bVec]
/-- 由整数约束推出属于stabPow。 -/
theorem subgroupZModMembership_2 (p m i : ℕ) : submSubfieldZMod_5 p m i ∈ stabPow p m := by
  show ∀ᶠ n in atTop, submSubfieldZMod_5 p m i (Finsupp.single n 1) = Finsupp.single n 1
  filter_upwards [eventually_gt_atTop (max 0 i)] with n hn
  have h0 : n ≠ 0 := by omega
  have hi : n ≠ i := by omega
  have := equivEq_19 p m i n
  simpa [bVec, Equiv.swap_apply_of_ne_of_ne h0 hi] using this
end PrimeSubgroupZModCond_3
open PrimeSubgroupZModCond_3 in
/-- 由equivEq_19推出该结论。 -/
theorem equivEq_8 : PrimeSubgroupZModCond_3 := fun p _ m i =>
  ⟨⟨submSubfieldZMod_5 p m i, subgroupZModMembership_2 p m i⟩, fun l => equivEq_19 p m i l⟩
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.PPM APF.ResGeo
namespace PrimeNeZeroCond_16
/-- 化简后证明所需的i存在。 -/
theorem atTopE (p m : ℕ) (ι : ℕ ↪ ℕ) (L : Finset ℕ) (I : Finset MAI) :
    ∃ i ∉ L, elimBind p m ι i ∉ I := by
  have fin : ((L : Set ℕ) ∪ (fun l => elimBind p m ι l) ⁻¹' (I : Set MAI)).Finite :=
    L.finite_toSet.union (I.finite_toSet.preimage fun a _ b _ e =>
        ι.injective (RenamingSubset.iffBoth.1 e))
  obtain ⟨i, hi⟩ := fin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Set.mem_preimage, not_or] at hi
  exact ⟨i, hi.1, hi.2⟩
/-- 逐点验证moveVar恒等式。 -/
theorem locEqZ_3 {Γ : Type} {h : MixRen} {I J : Finset MAI} (hI : Renaming h.1 I)
    (hd : Disjoint J I)
    {Z : MSS → Γ} (hZImpl : DependsOn Z (J : Set MAI)) : moveVar h Z = Z := by
  have symm := (ILeSqLe.iffRenaming.1 (RenamingMemIm.renaming2 hI)).1
  refine funext fun ω => hZImpl fun n hn => symm ω n ?_
  exact Finset.disjoint_left.1 hd hn
end PrimeNeZeroCond_16
open PrimeNeZeroCond_16 in
/-- 由hI推出PrimeNeZeroCond_16。 -/
theorem disjointElimBind_2 : PrimeNeZeroCond_16 := by
  intro p _ _ W m ι h L
  obtain ⟨I, hI⟩ := h.2
  obtain ⟨i, hiL, hRangeEqMemInsertOfMem⟩ := atTopE p m ι L I
  have hd : Disjoint {elimBind p m ι i} I := Finset.disjoint_singleton_left.2 hRangeEqMemInsertOfMem
  refine ⟨i, hiL, locEqZ_3 hI hd (dependsSF (Finset.mem_singleton_self _)),
      fun x hx => ?_⟩
  exact hx h I hI hd
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 改写后证明S.wittLow恒等式。 -/
private theorem gamEq_26 {p : ℕ} [Fact p.Prime] {W : ResGG p} [W.IsDense] {D : DigMod W}
    (S : PrSys D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : SrLam p (gam U) lam) (ι : ℕ ↪ ℕ) (h : APF.Ultralimits.sgEquiv) {a : VecPow p m}
    (ha : SgRk a)
    {j : ℕ} (hj : j ≤ m + 1) :
    h • S.wittLow (gam U) lam ι (isHomMap a j) = S.G (gam U) (m + 1) j (moveVar h (isHomE ι a)) := by
  rw [S.lamEqVec (smSingleton a j), S.wittEqAdd ok.pf ha hj, (S.eqvReflMat ok.pf hj).eqv h _ (lowDepends ha)]
/-- 改写后证明PrimeNeZeroCond_45。 -/
theorem lamHa : PrimeNeZeroCond_45 := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj hvAux
  rw [gamEq_26 S ok ι h ha hj, hvAux]
  exact ((one_smul _ _).symm.trans (gamEq_26 S ok ι 1 ha' hj)).symm
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end
end

/- P.M00731 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
open Matrix
namespace PrimeSubmSubfieldCond
variable {p : ℕ} [Fact p.Prime]
/-- 由Finsupp.mapDomain构造cardBd。 -/
def cardBd {B : Type} [Fintype B] (ν : B → ℕ) (x : B → WittField p) : IsUnitRealZMODCondCarrier p :=
  Finsupp.mapDomain ν (Finsupp.equivFunOnFinite.symm x)
/-- 要求属于给定集合。 -/
def DifferentiableIcc {B : Type} [Fintype B] (ν : B → ℕ) (C : Set (IsUnitRealZMODCondCarrier p))
    (M : Matrix B B (WittField p)) : Prop :=
  ∀ x : B → WittField p, cardBd ν x ∈ C → cardBd ν (M *ᵥ x) ∈ C
variable {B : Type} [Fintype B] {ν : B → ℕ}
/-- 改写后证明cardBd恒等式。 -/
theorem cardBdE (hν : ν.Injective) (x : B → WittField p) (b : B) : cardBd ν x (ν b) = x b := by
  rw [cardBd, Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hν.injOn (Set.mem_univ b)]
  simp
/-- 由hl推出cardBd为零。 -/
theorem cardBoundEqZero (x : B → WittField p) {l : ℕ} (hl : l ∉ Set.range ν) : cardBd ν x l = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ hl
/-- 由定义得cardBd为零。 -/
theorem cardBoundEqZero_2 (x : B → WittField p) {l : ℕ} (hl : ∀ b, ν b ≠ l) : cardBd ν x l = 0 :=
  cardBoundEqZero x (by rintro ⟨b, rfl⟩; exact hl b rfl)
/-- 分情形证明cardBd恒等式。 -/
theorem cardBdE4 (hν : ν.Injective) {w : IsUnitRealZMODCondCarrier p} {x : B → WittField p} (h : ∀ b, w (ν b) = x b)
    (h' : ∀ l ∉ Set.range ν, w l = 0) : w = cardBd ν x := by
  ext l
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨b, rfl⟩ := hl
    rw [h, cardBdE hν]
  · rw [h' l hl, cardBoundEqZero x hl]
/-- 化简后证明mvPolyAux_30恒等式。 -/
theorem mvPolyEq_54 {m : ℕ} (a : VecPow p m) (l : ℕ) : mvPolyAux_30 a l = ((a l).val : WittField p) := by
  simp [mvPolyAux_30]
/-- 分情形证明mvPolyAux_30恒等式。 -/
theorem finsuppEq_52 {m : ℕ} (l : ℕ) (c : ZMod (p ^ (m + 1))) :
    mvPolyAux_30 (Finsupp.single l c) = Finsupp.single l (c.val : WittField p) := by
  ext k
  rw [mvPolyEq_54]
  by_cases h : l = k <;> simp [h]
/-- 改写后证明mvPolyAux_30恒等式。 -/
theorem finsuppEq_55 {m : ℕ} (l : ℕ) : mvPolyAux_30 (bVec l : VecPow p m) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  rw [finsuppEq_52, ZMod.val_one, Nat.cast_one]
/-- 用外延性验证sumMvPoly恒等式。 -/
theorem submEqErase_3 {m : ℕ} (j : ℕ) (u : VecPow p m) (w : IsUnitRealZMODCondCarrier p) :
    sumMvPoly (sm42 j u) w = w + w j • mvPolyAux_30 (u.erase j) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  have key : ∀ l, mvPolyAux_30 ((sm42 j u).1 (bVec l)) =
      Finsupp.single l 1 + if l = j then mvPolyAux_30 (u.erase j) else 0 := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simp only [smEqErase2, ↓reduceIte]
      ext k
      rw [mvPolyEq_54, Finsupp.add_apply, Finsupp.add_apply, mvPolyEq_54]
      rcases eq_or_ne k l with rfl | hk
      · simp [ZMod.val_one]
      · simp [Ne.symm hk]
    · simp only [smId25 u hl, hl, ↓reduceIte, add_zero, finsuppEq_55]
  unfold sumMvPoly
  simp_rw [key, smul_add, smul_ite, smul_zero, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Finsupp.sum_add, Finsupp.sum_single, Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_smul]
/-- 改写后证明WittField。 -/
theorem powDvdZMod {m : ℕ} (c : ℤ) :
    (p : WittField p) ^ (m + 1) ∣ (((c : ZMod (p ^ (m + 1))).val : ℕ) : WittField p) - (c : WittField p) := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((c : ZMod (p ^ (m + 1))).val : ℤ) - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  simpa using (Int.castRingHom (WittField p)).map_dvd h
omit [Fact p.Prime] in
/-- 改写后证明valStrictBd恒等式。 -/
theorem sm31 {m j f : ℕ} {u : VecPow p m} (hu : u f = 0) : valStrictBd (sm42 j u) (hyp 1 f) = hyp 1 f :=
  smEquivEq fun v => by
    rw [sgModIff, sgModIff, smEqErase, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_apply]
    split_ifs <;> simp [hu]
/-- 改写后证明transvection恒等式。 -/
theorem transvectionEqAdd [DecidableEq B] (a b : B) (c : WittField p) (x : B → WittField p) (k : B) :
    (transvection a b c *ᵥ x) k = x k + if k = a then c * x b else 0 := by
  rw [transvection, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec, Function.update_apply,
      Pi.zero_apply]
variable {m : ℕ} {F : Finset ℕ} {C : Set (IsUnitRealZMODCondCarrier p)}
/-- 分情形证明DifferentiableIcc。 -/
theorem hcongRange (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : IsUnitRealZMODCondCarrier p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) →
        v.RealZMODCond (m + 1) v' → v' ∈ C)
    {g h : Matrix B B (WittField p)} (hgh : ∀ a b, (p : WittField p) ^ (m + 1) ∣ g a b - h a b)
    (hg : DifferentiableIcc ν C g) :
    DifferentiableIcc ν C h := by
  intro x hx
  refine hcong _ _ (hg x hx) (fun f hf => cardBoundEqZero_2 _ (hF f hf))
    (fun f hf => cardBoundEqZero_2 _ (hF f hf)) fun l => ?_
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨k, rfl⟩ := hl
    rw [cardBdE hν, cardBdE hν]
    simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
    exact Finset.dvd_sum fun c _ => (hgh k c).mul_right _
  · rw [cardBoundEqZero _ hl, cardBoundEqZero _ hl, sub_zero]
    exact dvd_zero _
/-- 分情形证明DifferentiableIcc。 -/
theorem matrixTransvection [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : IsUnitRealZMODCondCarrier p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) →
        v.RealZMODCond (m + 1) v' → v' ∈ C)
    (homMove : ∀ (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p), v ∈ C → (∀ f ∈ F, v f = 0) →
      (∀ f ∈ F, g.1 (bVec f) = bVec f ∧ valStrictBd g (hyp 1 f) = hyp 1 f) → sumMvPoly g v ∈ C)
    {a b : B} (hab : a ≠ b) (c : ℤ) : DifferentiableIcc ν C (transvection a b (c : WittField p)) := by
  intro x hx
  have hNeA : ν a ≠ ν b := hν.ne hab
  have hvan : ∀ f ∈ F, cardBd ν x f = 0 := fun f hf => cardBoundEqZero_2 _ (hF f hf)
  have hm := homMove (sm42 (ν b) (Finsupp.single (ν a) (c : ZMod (p ^ (m + 1))))) _ hx hvan fun f hf =>
    ⟨smId25 _ (hF f hf b).symm, sm31 (Finsupp.single_eq_of_ne (hF f hf a).symm)⟩
  rw [submEqErase_3, Finsupp.erase_single_ne hNeA.symm, finsuppEq_52, cardBdE hν] at hm
  refine hcong _ _ hm (fun f hf => ?_) (fun f hf => cardBoundEqZero_2 _ (hF f hf))
      fun l => ?_
  · simp [hvan f hf, Finsupp.single_eq_of_ne (hF f hf a).symm]
  · by_cases hl : l ∈ Set.range ν
    · obtain ⟨k, rfl⟩ := hl
      rw [cardBdE hν, transvectionEqAdd, Finsupp.add_apply, cardBdE hν,
          Finsupp.smul_apply]
      by_cases hk : k = a
      · subst hk
        rw [Finsupp.single_eq_same]
        simp only [↓reduceIte]
        rw [smul_eq_mul, add_sub_add_left_eq_sub, mul_comm (c : WittField p),
          ← mul_sub]
        exact (powDvdZMod c).mul_left _
      · simp [Finsupp.single_eq_of_ne (hν.ne hk), hk]
    · have hla : l ≠ ν a := fun h => hl ⟨a, h.symm⟩
      rw [Finsupp.add_apply, cardBoundEqZero _ hl, cardBoundEqZero _ hl,
          Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hla]
      simp
/-- 分情形证明DifferentiableIcc。 -/
theorem diagonalUpdate [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (evalEqNatDegree : ∀ (a : ℕ) (t : (PFC p)ˣ) (v : IsUnitRealZMODCondCarrier p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
      v.update a (WittVector.teichmuller p (t : PFC p) * v a) ∈ C) (a : B) (t : (PFC p)ˣ) :
    DifferentiableIcc ν C (diagonal (Function.update 1 a (WittVector.teichmuller p (t : PFC p)))) := by
  intro x hx
  have hs := evalEqNatDegree (ν a) t _ hx (fun f hf => cardBoundEqZero_2 _ (hF f hf)) fun h =>
      hF _ h a rfl
  convert hs using 1
  symm
  refine cardBdE4 hν (fun k => ?_) fun l hl => ?_
  · rw [Finsupp.update_apply, mulVec_diagonal, cardBdE hν, cardBdE hν]
    by_cases hk : k = a
    · subst hk
      simp
    · simp [hν.ne hk, Function.update_of_ne hk]
  · have hla : l ≠ ν a := by rintro rfl; exact hl ⟨a, rfl⟩
    simp [Finsupp.update_apply, hla, cardBoundEqZero _ hl]
end PrimeSubmSubfieldCond
open PrimeSubmSubfieldCond in
/-- 用反证法证明该结论。 -/
theorem hclosureHcong : PrimeSubmSubfieldCond := by
  intro hIndepGt_3 hclosureCore p _ m F C hint hcong homMove evalEqNatDegree v hvAux hFAux_2
  classical
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (F ∪ v.support)
  have heF : e ∉ F := fun h => he (Finset.mem_union_left _ h)
  have htRank : v e = 0 := Finsupp.notMem_support_iff.1 fun h => he (Finset.mem_union_right _ h)
  let ν : Option v.support → ℕ := fun o => o.elim e Subtype.val
  have hν : ν.Injective := by
    rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) h
    · rfl
    · exact (Finsupp.mem_support_iff.1 hb ((show b = e from h.symm) ▸ htRank)).elim
    · exact (Finsupp.mem_support_iff.1 ha ((show a = e from h) ▸ htRank)).elim
    · exact congrArg some (Subtype.ext h)
  have hF : ∀ f ∈ F, ∀ b, ν b ≠ f := by
    rintro f hf (_ | ⟨a, ha⟩) rfl
    · exact heF hf
    · exact Finsupp.mem_support_iff.1 ha (hFAux_2 _ hf)
  let w : Matrix Unit v.support (WittField p) := fun _ l => v l
  have hw : OrthonormalCond w := by
    obtain ⟨analyticAtA, hAlgNeZero⟩ := hvAux
    rw [OrthonormalCond, linearIndependent_unique_iff]
    intro h
    have h0 := congrFun h ⟨analyticAtA, Finsupp.mem_support_iff.2 hAlgNeZero.ne_zero⟩
    exact (hAlgNeZero.map WittVector.constantCoeff).ne_zero
        (by simpa [WittVector.constantCoeff_apply, w] using h0)
  obtain ⟨i, g, hg, mulLeAdd⟩ := hclosureCore p v.support Unit w hw
  have hQ := (hIndepGt_3 p (m + 1) (Option v.support) (DifferentiableIcc ν C)
    (fun a b c hab => matrixTransvection hν hF hcong homMove hab c)
        (fun a t => diagonalUpdate hν hF evalEqNatDegree a t)
    (fun x hx => by rwa [one_mulVec]) (fun g h hg hh x
        hx => by rw [← mulVec_mulVec]; exact hg _ (hh x hx))
    (fun g h hgh hg => hcongRange hν hF hcong hgh hg)).2 gᵀ (by rw [det_transpose, hg])
  set r : Option v.support := some (i ())
  have hbasis : cardBd ν (Pi.single r 1) ∈ C := by
    have hmem := hint (bVec (ν r)) ⟨finsuppCongr p m 0 (ν r), by simp [ResGeo.column, equivE]⟩
      fun f hf => Finsupp.single_eq_of_ne (hF f hf r).symm
    rw [finsuppEq_55] at hmem
    convert hmem using 1
    symm
    refine cardBdE4 hν (fun k => ?_) fun l hl => ?_
    · by_cases hk : k = r
      · subst hk
        simp
      · rw [Finsupp.single_eq_of_ne (hν.ne hk), Pi.single_eq_of_ne hk]
    · exact Finsupp.single_eq_of_ne fun h => hl ⟨r, h.symm⟩
  convert hQ _ hbasis using 1
  rw [mulVec_single_one]
  refine cardBdE4 hν (fun k => ?_) fun l hl => ?_
  · rcases k with _ | l
    · simp [ν, htRank, r, (mulLeAdd ()).1]
    · simp [ν, r, (mulLeAdd ()).2, w]
  · by_contra h
    exact hl ⟨some ⟨l, Finsupp.mem_support_iff.2 h⟩, rfl⟩
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace PrimeNeZeroCond_30
variable {p m : ℕ} [Fact p.Prime]
open Classical in
/-- 定义该量的取值规则。 -/
def rootSharpMordellConjecture_3 {M : FMS.{0} (PFC p)} (L : VecPow p m → MatMod M) (D : ℕ) : VecPow p m → List (VecPow p m × PFC p) →
    (mvMat M)ˣ
  | _, [] => 1
  | v, l :: u => if h : l.2 = 0 then rootSharpMordellConjecture_3 L D v u else
      ((L v).tor p D (Units.mk0 _ h))⁻¹ * (L (v + l.1)).tor p D (Units.mk0 _ h) * rootSharpMordellConjecture_3 L D
          (v + l.1) u
variable {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ)
/-- 用归纳法证明X.maxLeRange恒等式。 -/
theorem indicatorEq_9 (D : ℕ) (v : VecPow p m) (u : List (VecPow p m × PFC p)) : X.maxLeRange D v u =
    rootSharpMordellConjecture_3 X.mvP3 D v u := by
  induction u generalizing v with
  | nil => rfl
  | cons l u ih => simp only [SFModules.maxLeRange, rootSharpMordellConjecture_3, ih]
/-- 用归纳法证明Units.map恒等式。 -/
theorem unitsEq_7 {M M' : FMS.{0} (PFC p)} {Φ : M.toSMS.Hom M'.toSMS} (hΦ : FMS.SubAppH Φ)
    (L : VecPow p m → MatMod M)
    (D : ℕ) (v : VecPow p m) (u : List (VecPow p m × PFC p)) :
    Units.map (appIdSub Φ).toMonoidHom (rootSharpMordellConjecture_3 L D v u) = rootSharpMordellConjecture_3 (fun w => MatMod.map hΦ (L w)) D v u := by
  induction u generalizing v with
  | nil => exact map_one _
  | cons l u ih =>
    simp only [rootSharpMordellConjecture_3]
    split_ifs
    · exact ih v
    · rw [map_mul, map_mul, map_inv, MatMod.unitsEqTor, MatMod.unitsEqTor, ih]
/-- 用归纳法证明L'恒等式。 -/
theorem nilConsMem {M : FMS.{0} (PFC p)} (L L' : VecPow p m → MatMod M) (g : stabPow p m)
    (P : AddSubmonoid (VecPow p m))
    (hL : ∀ w ∈ P, L w = L' (g.1 w)) (D : ℕ) (u : List (VecPow p m × PFC p)) (hu : ∀ l ∈ u, l.1 ∈ P) :
    ∀ v ∈ P, rootSharpMordellConjecture_3 L D v u = rootSharpMordellConjecture_3 L' D (g.1 v) (u.map fun l => (g.1 l.1, l.2)) := by
  induction u with
  | nil => intro v _; rfl
  | cons l u ih =>
    intro v hvAux
    have ih := ih fun l hl => hu l (List.mem_cons_of_mem _ hl)
    have hl := add_mem hvAux (hu l List.mem_cons_self)
    simp only [List.map_cons, rootSharpMordellConjecture_3]
    split_ifs
    · exact ih v hvAux
    · rw [hL v hvAux, hL _ hl, ih _ hl, map_add]
/-- 分情形证明suppLeUniv恒等式。 -/
theorem mapListSumMapMapGt (g : stabPow p m) (u : List (VecPow p m × PFC p)) : suppLeUniv (u.map fun l => (g.1 l.1, l.2)) =
    g.1 (suppLeUniv u) := by
  rw [suppLeUniv, suppLeUniv, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]
/-- 由定义得属于给定集合。 -/
theorem pMem4 {P : AddSubmonoid (VecPow p m)} {u : List (VecPow p m × PFC p)} (h : ∀ l ∈ u, l.1 ∈ P) :
    suppLeUniv u ∈ P := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]
/-- 由X.smEqSgSub推出X.rkEqSm恒等式。 -/
theorem mvP48 (D : ℕ) (u : List (VecPow p m × PFC p)) : X.rkEqSm D u =
    sgSub (X.maxLeRange D 0 u) • (X.mvP3 (suppLeUniv u)).up := by
  have h := X.smEqSgSub D 0 u
  rwa [smEqZ, map_one, one_smul, zero_add] at h
/-- 改写后证明isHomA恒等式。 -/
theorem isHomogeneousEqMvPoly {M : FMS.{0} (PFC p)} {Φ : Ω.toSMS.Hom M.toSMS} (hΦ : FMS.SubAppH Φ) (D : ℕ)
    (u : List (VecPow p m × PFC p)) :
    isHomA hΦ (X.rkEqSm D u) = sgSub (rootSharpMordellConjecture_3 (fun w => MatMod.map hΦ (X.mvP3 w)) D 0 u) •
        (MatMod.map hΦ (X.mvP3 (suppLeUniv u))).up := by
  rw [mvP48, isHomEqSgSub, indicatorEq_9, unitsEq_7]
  rfl
/-- 逐点验证isHomA恒等式。 -/
theorem actEq_4 {M : FMS.{0} (PFC p)} {Φ : Ω.toSMS.Hom M.toSMS} (hΦ : FMS.SubAppH Φ) (g : stabPow p m)
    (x : Ω.F) :
    isHomA hΦ (X.a g • x) = isHomA ((X.act.coneStep g).comp hΦ) x :=
  L2F.ext (funext fun _ => rfl)
/-- 逐点验证isHomA恒等式。 -/
theorem isHomogeneousEq_2 {M M' M'' : FMS.{0} (PFC p)} {Φ : M.toSMS.Hom M'.toSMS} {Ψ : M'.toSMS.Hom M''.toSMS}
    (hΦ : FMS.SubAppH Φ) (hΨ : FMS.SubAppH Ψ) (x : M.F) : isHomA (hΦ.comp hΨ) x =
        isHomA hΨ (isHomA hΦ x) :=
  L2F.ext (funext fun _ => rfl)
omit [Fact p.Prime] in
/-- 改写后证明s.1恒等式。 -/
theorem wEq_18 {s : stabPow p m} {i : ℕ} (hs : EquivSwapCond s i) {w : VecPow p m} (h0 : w 0 = 0) (hi : w i = 0) :
    s.1 w = w := by
  conv_lhs => rw [← Finsupp.sum_single w]
  conv_rhs => rw [← Finsupp.sum_single w]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hw := Finsupp.mem_support_iff.1 hl
  have hAlgNeZero : l ≠ 0 := by rintro rfl; exact hw h0
  have hli : l ≠ i := by rintro rfl; exact hw hi
  have e := hs l
  rw [Equiv.swap_apply_of_ne_of_ne hAlgNeZero hli] at e
  rw [← Finsupp.smul_single_one, map_smul]
  exact congrArg _ e
/-- 用外延性验证valStrictBd恒等式。 -/
theorem mulEqMulOneEq {s : stabPow p m} {i : ℕ} (hs : EquivSwapCond s i) : valStrictBd s (hyp 1 0) = hyp 1 i := by
  rw [mul72, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, (hs l).symm⟩
    exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_right 0 i)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, ?_⟩
    · exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_left 0 i)
    · change s.1 (bVec _) = bVec l
      rw [hs, Equiv.swap_apply_self]
/-- 改写后证明isHomA恒等式。 -/
theorem isHomogeneousEqAevalEq {M : FMS.{0} (PFC p)} {φ : Ω.toSMS.Hom M.toSMS} (hφ : FMS.SubAppH φ)
    (z : sr5 p m → M.F)
    (hz : ∀ N, ModulesH N → isHomA hφ (X.ζ N) = z N) {s : stabPow p m} {i : ℕ} (hs : EquivSwapCond s i) {w : VecPow p m}
    (h0 : w 0 = 0) (hi : w i = 0) :
    isHomA ((X.act.coneStep s).comp hφ) (X.mvP3 w).up = z (eval2 (bVec i + w)) ∧
      isHomA ((X.act.coneStep s).comp hφ) (X.mvP3 w).degEv = z (hyp 1 i) := by
  constructor
  · change isHomA _ (X.ζ (eval2 (bVec 0 + w.erase 0))) = _
    rw [← actEq_4, X.zModSubfldEq s (.inl (Submodule.fg_span_singleton _)), span21, Set.image_singleton,
        map_add,
      Finsupp.erase_of_notMem_support (by simpa using h0), wEq_18 hs h0 hi, hs,
          Equiv.swap_apply_left]
    exact hz _ (.inl (Submodule.fg_span_singleton _))
  · change isHomA _ (X.ζ (hyp 1 0)) = _
    rw [← actEq_4, X.zModSubfldEq s (.inr (SupportedFrange.sgZMod11 0)), mulEqMulOneEq hs]
    exact hz _ (.inr (SupportedFrange.sgZMod11 i))
omit [Fact p.Prime] in
/-- 逐点验证和式恒等式。 -/
theorem addEq_300 (ι : ℕ ↪ ℕ) (a b : VecPow p m) : isHomE ι (a + b) = isHomE ι a + isHomE ι b := by
  funext ω
  simp [isHomE, ResGeo.linearForm, Finsupp.sum_add_index', add_mul]
/-- 组合各分量定义该量。 -/
def addSubmonoidSubmSubfield (h : APF.Ultralimits.sgEquiv) (g : stabPow p m) (ι : ℕ ↪ ℕ) (i : ℕ) : AddSubmonoid (VecPow p m) := {
  carrier := {w | w 0 = 0 ∧ w i = 0 ∧ g.1 w 0 = 0 ∧ g.1 w i = 0 ∧ moveVar h (isHomE ι w) = isHomE ι (g.1 w)}, add_mem' := by
    rintro a b ⟨a0, algebraicIndependentElim, swapApplyEqIff_4, swapApplyEqIff_3, ha⟩ ⟨b0A, bi, swapApplyEqIff_2, swapApplyEqIff_5, hb⟩
    refine ⟨by simp [a0, b0A], by simp [algebraicIndependentElim, bi], by simp [swapApplyEqIff_4, swapApplyEqIff_2], by simp [swapApplyEqIff_3, swapApplyEqIff_5], ?_⟩
    rw [map_add, addEq_300, addEq_300, ← ha, ← hb]
    rfl
  zero_mem' := by
    refine ⟨rfl, rfl, by simp, by simp, ?_⟩
    simp only [map_zero]
    funext ω
    simp [isHomE, ResGeo.linearForm]
}
end PrimeNeZeroCond_30
open PrimeNeZeroCond_30 in
/-- 逐点验证PrimeNeZeroCond_30。 -/
theorem lamAct : PrimeNeZeroCond_30 := by
  intro hHZ lamAux_118 p _ _ W _ D S U lam m hU hUI epAux_3 ι Ω κ X φ hφ zetaAux_5 h g s i E u hs hi0Aux hu heiCore hfix
  let K := (X.act.coneStep s).comp hφ
  have hu' : ∀ l ∈ u, l.1 ∈ addSubmonoidSubmSubfield h g ι i := hu
  have hL : ∀ w ∈ addSubmonoidSubmSubfield h g ι i, MatMod.map (K.comp (W.rank_act h)) (X.mvP3 w) =
      MatMod.map K (X.mvP3 (g.1 w)) := by
    rintro w ⟨h0, hi, hg0, hgi, hvAux⟩
    obtain ⟨up, degEv⟩ := isHomogeneousEqAevalEq X hφ _ zetaAux_5 hs h0 hi
    obtain ⟨up', hAddEqCastLe⟩ := isHomogeneousEqAevalEq X hφ _ zetaAux_5 hs hg0 hgi
    refine MatMod.ext ?_ ?_
    · change isHomA (K.comp (W.rank_act h)) (X.mvP3 w).up = isHomA K (X.mvP3 (g.1 w)).up
      rw [isHomogeneousEq_2 K (W.rank_act h), up, up']
      have e := lamAux_118 p W D S U lam m hU hUI epAux_3 ι h (bVec i + w) (bVec i + g.1 w) (m + 1)
        (isUnitOneLike (l := i) (by simp [hi])) (isUnitOneLike (l := i) (by simp [hgi])) le_rfl
        (by rw [addEq_300, addEq_300, ← hvAux]; exact congrArg (· + moveVar h (isHomE ι w)) heiCore)
      rwa [addEqSpan, addEqSpan] at e
    · change isHomA (K.comp (W.rank_act h)) (X.mvP3 w).degEv = isHomA K (X.mvP3 (g.1 w)).degEv
      rw [isHomogeneousEq_2 K (W.rank_act h), degEv, hAddEqCastLe]
      exact hfix _ (hHZ p W D S U lam m ι i hU hUI epAux_3).2
  rw [actEq_4, actEq_4, show h • isHomA K (X.rkEqSm E u) = isHomA (K.comp (W.rank_act h)) (X.rkEqSm E u) from
    L2F.ext (funext fun _ => rfl), isHomogeneousEqMvPoly, isHomogeneousEqMvPoly,
        nilConsMem _ (fun w => MatMod.map K (X.mvP3 w)) g _ hL E u hu' 0
    (zero_mem _), map_zero,
    mapListSumMapMapGt, hL _ (pMem4 hu')]
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end
end

/- P.M01397 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace PrimeSubgroupZModCond_2
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 由symm推出sumMvPoly恒等式。 -/
theorem finsuppEq_41 (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) :
    sumMvPoly g v = Finsupp.linearCombination (WittField p) (fun l => mvPolyAux_30 (g.1 (bVec l))) v :=
  (Finsupp.linearCombination_apply _ _).symm
/-- 改写后证明sumMvPoly为零。 -/
theorem valueEqZero_385 (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) (i : ℕ)
    (h : ∀ l, v l ≠ 0 → g.1 (bVec l) i = 0) : sumMvPoly g v i = 0 := by
  unfold sumMvPoly
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  simp [mvPolyAux_30, h l (Finsupp.mem_support_iff.1 hl)]
omit [Fact p.Prime] in
/-- 改写后证明两项为零。 -/
theorem valueEqZero_338 {a : VecPow p m} (ha : a ∈ PPM.hyp (1 : stabPow p m) 0) : a 0 = 0 := by
  have hle : PPM.hyp (1 : stabPow p m) 0 ≤ LinearMap.ker (Finsupp.lapply 0) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    change (Finsupp.single k (1 : ZMod (p ^ (m + 1)))) 0 = 0
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd h (Set.mem_compl_singleton_iff.1 hk)
  simpa using hle ha
/-- 由ZMod.castHom构造zModSubfield。 -/
def zModSubfield (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* PFC p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (PFC p)
/-- 由addMonoidHom构造existsPresheafStalk。 -/
def existsPresheafStalk : IsUnitRealZMODCondCarrier p →+ (ℕ →₀ PFC p) :=
  Finsupp.mapRange.addMonoidHom (WittVector.constantCoeff (p := p) (R := PFC p)).toAddMonoidHom
/-- 逐点定义reduce。 -/
def reduce (g : stabPow p m) : (ℕ →₀ PFC p) →ₗ[PFC p] (ℕ →₀ PFC p) :=
  Finsupp.linearCombination (PFC p) fun l => (g.1 (bVec l)).mapRange (zModSubfield p m) (map_zero _)
/-- 改写后证明constantCoeff恒等式。 -/
theorem wittVectorEq_73 (x : ZMod (p ^ (m + 1))) :
    WittVector.constantCoeff ((x.val : WittField p)) = zModSubfield p m x := by
  rw [map_natCast, zModSubfield, ZMod.castHom_apply, ZMod.natCast_val]
/-- 用外延性验证existsPresheafStalk恒等式。 -/
theorem mvPolyEqWittVector_3 (x : WittField p) (a : VecPow p m) :
    existsPresheafStalk (x • mvPolyAux_30 a) = WittVector.constantCoeff x • a.mapRange (zModSubfield p m)
        (map_zero _) := by
  ext i
  show WittVector.constantCoeff (x * ((a i).val : WittField p)) =
      WittVector.constantCoeff x * zModSubfield p m (a i)
  rw [map_mul, wittVectorEq_73]
/-- 用归纳法证明existsPresheafStalk恒等式。 -/
theorem reduceEq_2 (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) : existsPresheafStalk (sumMvPoly g v) =
    reduce g (existsPresheafStalk v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [finsuppEq_41]
  | add v w hvAux hw =>
    rw [finsuppEq_41, map_add, ← finsuppEq_41,
      ← finsuppEq_41, map_add, hvAux, hw, map_add, map_add]
  | single l x =>
    rw [sumMvPoly, Finsupp.sum_single_index (by rw [zero_smul]), mvPolyEqWittVector_3]
    simp [existsPresheafStalk, reduce, Finsupp.linearCombination_single]
/-- 用归纳法证明reduce恒等式。 -/
theorem reduceEqMapRange (g : stabPow p m) (a : VecPow p m) :
    reduce g (a.mapRange (zModSubfield p m) (map_zero _)) =
        (g.1 a).mapRange (zModSubfield p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapRange_add (map_add _), map_add, ha, hb]
  | single l r =>
    have hsingle : (Finsupp.single l r : VecPow p m) = r • bVec l := by simp
    rw [Finsupp.mapRange_single, reduce, Finsupp.linearCombination_single, hsingle, map_smul]
    ext i
    simp
/-- 改写后证明Function.Injective。 -/
theorem injectiveReduce (g : stabPow p m) : Function.Injective (reduce g) := by
  have hinv : (reduce g⁻¹).comp (reduce g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l b => ?_
    have hback : (g⁻¹).1 (g.1 (bVec l)) = bVec l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    have hsingle : reduce g (Finsupp.single l b) =
        b • (g.1 (bVec l)).mapRange (zModSubfield p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, hsingle, map_smul, reduceEqMapRange, hback, Finsupp.mapRange_single,
        map_one, Finsupp.smul_single_one, LinearMap.id_apply]
  exact Function.LeftInverse.injective (g := reduce g⁻¹) fun w => LinearMap.congr_fun hinv w
/-- 化简后证明IsUnit的等价刻画。 -/
theorem isUnitIffWittVector (x : WittField p) : IsUnit x ↔ WittVector.constantCoeff x ≠ 0 :=
  ⟨fun h => (h.map _).ne_zero, fun h => WittVector.isUnit_of_coeff_zero_ne_zero x
      (by simpa using h)⟩
/-- 改写后证明sumMvPoly。 -/
theorem dFunLikeCongrFun (g : stabPow p m) {v : IsUnitRealZMODCondCarrier p} (hvAux : v.IsUnitRealZMODCondCond) :
    (sumMvPoly g v).IsUnitRealZMODCondCond := by
  obtain ⟨l, hl⟩ := hvAux
  have hNeA : existsPresheafStalk v ≠ 0 := fun h =>
    (isUnitIffWittVector _).1 hl (by simpa [existsPresheafStalk] using DFunLike.congr_fun h l)
  have hne' : existsPresheafStalk (sumMvPoly g v) ≠ 0 := by
    rw [reduceEq_2]
    exact fun h => hNeA (injectiveReduce g (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne'
  exact ⟨i, (isUnitIffWittVector _).2 (by simpa [existsPresheafStalk] using hi)⟩
end PrimeSubgroupZModCond_2
open PrimeSubgroupZModCond_2 in
/-- 改写后证明该结论。 -/
theorem submSubfieldSubgroupZMod : PrimeSubgroupZModCond_2 := by
  intro p _ m g v i hv0Aux _ algMap147 hvAux
  refine ⟨valueEqZero_385 g v 0 fun l hl => ?_, dFunLikeCongrFun g hvAux,
    valueEqZero_385 g v i, fun c => ?_⟩
  · have hAlgNeZero : l ≠ 0 := by
      rintro rfl
      exact hl hv0Aux
    have hmem : bVec l ∈ PPM.hyp (1 : stabPow p m) 0 := Submodule.subset_span ⟨l, hAlgNeZero, rfl⟩
    refine valueEqZero_338 ?_
    rw [← algMap147]
    exact Submodule.mem_map_of_mem hmem
  · simp only [finsuppEq_41, map_smul]
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace PrimeNeZeroCond_17
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} [W.IsDense] {D : DigMod W} (S : PrSys D) {U : Set ℝ}
  {lam : ℝ≥0}
/-- 改写后证明S.wittLow恒等式。 -/
theorem gamEq_27 (ok : SrLam p (gam U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.wittLow (gam U) lam ι (isHomMap (bVec i : VecPow p m) k) = S.G (gam U) (m + 1) k (isHomE ι (bVec i : VecPow p m)) := by
  rw [S.lamEqVec (smSingleton _ k), S.wittEqAdd ok.pf smSF7 hk]
/-- 改写后证明RenamingDisjoint。 -/
theorem elimBindGam (ok : SrLam p (gam U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    ResGeo.RenamingDisjoint {elimBind p m ι i} (S.wittLow (gam U) lam ι (isHomMap (bVec i : VecPow p m) k)) := by
  rw [gamEq_27 S ok ι i hk]
  exact ((S.eqvReflMat ok.pf hk).eqv.evalEqU smSF).renamingZ (dependsSF (Finset.mem_singleton_self _))
end PrimeNeZeroCond_17
/-- 改写后证明PrimeNeZeroCond_17。 -/
theorem lamAevalEq : PrimeNeZeroCond_17 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨PrimeNeZeroCond_17.elimBindGam S ok ι i hk, ?_⟩
  rw [eval2, ← addEqSpan]
  exact PrimeNeZeroCond_17.elimBindGam S ok ι i le_rfl
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.PPM Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.FibreTransport
open APF.ResGeo (PFC VecPow bVec)
namespace ArithAllDegreesFormCond_44
/-- 化简后证明Finsupp.single恒等式。 -/
theorem finsuppEq_51 {p m : ℕ} (k : ℕ) (a : ZMod (p ^ (m + 1))) :
    (Finsupp.single k a : VecPow p m) = a • bVec k := by
  simp [bVec, Finsupp.smul_single]
end ArithAllDegreesFormCond_44
open ArithAllDegreesFormCond_16 ArithAllDegreesFormCond_44 in
/-- 改写后证明该结论。 -/
theorem supportToList : ArithAllDegreesFormCond_44 := by
  intro hD p _ m w
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => submSubfieldSubfield_3 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, submSubfieldSubfield_3,
        List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    exact ⟨l, hl, c, finsuppEq_51 l _⟩
  · intro l
    rw [flatMapEqSum, Finset.sum_map_toList w.support fun i =>
        wittVectorTeichmuller (submSubfieldSubfield_3 (m := m) i (t i) (m + 1))]
    simp only [finsuppSingle_11 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
section
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace PrimeNeZeroCond_21
open ArithAllDegreesFormCond_15
/-- 由isHomIff推出SuccH。 -/
theorem sfGe {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} (h : APF.Ultralimits.sgEquiv) {x y : W.M.F} {c : ℝ}
    (hn : SuccH x y c) : SuccH (h • x) (h • y) c :=
  (isHomIff (W.rank_act h)).2 hn
/-- 逐点验证VecPow。 -/
theorem submSubfield_27 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : ℕ ↪ ℕ} {h : APF.Ultralimits.sgEquiv} {g : stabPow p m} {i k c : ℕ}
    {w : IsUnitRealZMODCondCarrier p}
    (hw0 : w 0 = 0) (hwi : w i = 0) (hk : w k ≠ 0) (hH : valStrictBd g (hyp 1 0) = hyp 1 0)
    (hgi : g.1 (bVec k) i = 0)
    (zMod_270 : moveVar h (isHomE ι (bVec k : VecPow p m)) = isHomE ι (g.1 (bVec k))) :
    let a : VecPow p m := (p : ZMod (p ^ (m + 1))) ^ c • bVec k
    a 0 = 0 ∧ a i = 0 ∧ g.1 a 0 = 0 ∧ g.1 a i = 0 ∧ moveVar h (isHomE ι a) = isHomE ι (g.1 a) := by
  intro a
  have hk0Aux : k ≠ 0 := fun e => hk (e ▸ hw0)
  have hki : k ≠ i := fun e => hk (e ▸ hwi)
  have off : ∀ j, j ≠ k → a j = 0 := fun j hj => by
    simp [a, Ne.symm hj]
  refine ⟨off 0 (Ne.symm hk0Aux), off i (Ne.symm hki), ?_, ?_, ?_⟩
  · exact valueEqZero_152 hH (off 0 (Ne.symm hk0Aux))
  · simp only [a, map_smul, Finsupp.smul_apply, hgi, smul_zero]
  · simp only [a, map_smul, isHomE, ResGeo.mulEqMvP]
    funext ω
    have e := congrFun zMod_270 ω
    simp only [moveVar, Function.comp_apply, isHomE] at e ⊢
    rw [e]
end PrimeNeZeroCond_21
open PrimeNeZeroCond_21 ArithAllDegreesFormCond_15 in
/-- 改写后证明PrimeNeZeroCond_21。 -/
theorem limLam_2 : PrimeNeZeroCond_21 := by
  intro lim unifEqRoot linkAux_5 hz linkAux_6 p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ link O h g s i w hs hi0Aux
      hw0 hwi hg0 hH
    algMap147 hvar hfix
  obtain ⟨u, hu, huw⟩ := unifEqRoot p m w
  have encodeBd : ∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧
      moveVar h (isHomE ι l.1) = isHomE ι (g.1 l.1) := fun l hl => by
    obtain ⟨k, hk, c, hc⟩ := hu l hl
    rw [hc]
    exact submSubfield_27 hw0 hwi hk hH (algMap147 k hk).1 (algMap147 k hk).2
  set u' := u.map fun l => (g.1 l.1, l.2)
  have hCoeffEqHu : ∀ l ∈ u', l.1 0 = 0 := fun l hl => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    exact (encodeBd y hy).2.2.1
  have hc' : (wittVectorTeichmuller u').RealZMODCond (m + 1) (sumMvPoly g w) :=
    realZMODCondV (realZMODCond (realZMODCondGt g u)) (realZMODCond_2 g huw)
  have step : ∀ E, h • isHomA hφ (X.a s • X.rkEqSm E (submSubfieldSubfield E u)) =
      isHomA hφ (X.a s • X.rkEqSm E (submSubfieldSubfield E u')) :=
    fun E => by
      have e := linkAux_5 hz linkAux_6 p W D S U lam m hU hI ok ι Ω κ X φ hφ link h g s i E
          (submSubfieldSubfield E u) hs hi0Aux
        (fun l hl => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
          exact encodeBd y hy) hvar hfix
      rw [e]
      simp [u', submSubfieldSubfield, List.map_map, Function.comp_def]
  obtain ⟨c₁, h₁⟩ := O.word u w (fun l hl => (encodeBd l hl).1) huw
  obtain ⟨c₂, h₂⟩ := O.word u' (sumMvPoly g w) hCoeffEqHu hc'
  have t₁ : AtTopCond_2 p (fun E => isHomA hφ (X.a s • X.rkEqSm E (submSubfieldSubfield E u')))
      (h • isHomA hφ (X.a s • O.pt w)) :=
    ⟨c₁, h₁.mono fun E hE => by
      dsimp only at hE ⊢
      rw [← step E]
      exact sfGe h ((isHomIff hφ).2 (hE.smul _))⟩
  have t₂ : AtTopCond_2 p (fun E => isHomA hφ (X.a s • X.rkEqSm E (submSubfieldSubfield E u')))
      (isHomA hφ (X.a s • O.pt (sumMvPoly g w))) :=
    ⟨c₂, h₂.mono fun E hE => (isHomIff hφ).2 (hE.smul _)⟩
  exact (lim p W.M _).2.1 _ _ t₁ t₂
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace PrimeNeZeroCond_18
open ResGeo
variable {K : Type} [Field K] {W : GsGeo K} [W.IsDense]
/-- 整理多项式得L2F.PairingsAt。 -/
private theorem prodEqStep {I : Finset MAI} {x x' : W.M.F} (h : L2F.IsOpp x x') (hx : RenamingDisjoint I x)
    (hx' : RenamingDisjoint I x') {U : W.M.Sub Unit} (hU : U ∈ sub66 W I) : L2F.PairingsAt x x' U := by
  obtain ⟨I', hd, hU⟩ := hU
  have indep : ∀ {y : W.M.F}, RenamingDisjoint I y → ∀ a, FMS.rank (U ⊓ y.step a) =
      FMS.rank U * FMS.rank (y.step a) := fun hy a => by
    have := stepWord hU (hy.exMvPEval hd.symm a)
    rwa [SMS.Sub.nId, inf_comm, mul_comm] at this
  rw [L2F.PairingsAt, matEqMul18 (indep hx), matEqMul18 (indep hx'), h.eNNRealLeBall]
  ring
/-- 由线性关系推出L2F.PairingsAt。 -/
private theorem smSz5 {I : Finset MAI} {x x' : W.M.F} (h : L2F.IsOpp x x') (hx : RenamingDisjoint I x)
    (hx' : RenamingDisjoint I x') {S : W.M.Sub Unit} (hS : StepIntg2 W I S) : L2F.PairingsAt x x' S := by
  have shift : ∀ {U : W.M.Sub Unit},
      L2F.PairingsAt x x' U ↔ L2F.PairingsAt (x.shift (-x.mom1)) (x'.shift (-(-x.mom1))) U :=
          fun {U} => by
    rw [L2F.PairingsAt, L2F.PairingsAt, L2F.matE26, L2F.matE26]
    constructor <;> intro e <;> linarith
  have mass : totalRank (W.M.Sub Unit) = 1 := W.mass
  refine shift.2 (FMS.subIffSubset (h.natAbsA _) ?_
      (fun U hU => shift.1 (prodEqStep h hx hx' hU)) hS)
  rw [L2F.natAbsEqAdd, mass]
  ring
end PrimeNeZeroCond_18
/-- 改写后证明PrimeNeZeroCond_18。 -/
theorem lamInlInr : PrimeNeZeroCond_18 := by
  intro p _ _ W _ D S U lam m _ _ ok ι Ω κ X φ hφ hζ i y n hy up degEv
  refine hy W.M φ hφ n fun N hN => ?_
  rw [hζ N hN.inlInr11]
  obtain ⟨d, on⟩ := S.exElimInrLam ok hN
  exact fun t => PrimeNeZeroCond_18.smSz5 n.topA up degEv (on.exMvPEval disjointBind t)
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (ResGG)
/-- 由GsGeo.sgAbsEq2推出PrimeNeZeroCond_29。 -/
theorem topAux_14 : PrimeNeZeroCond_29 := by
  intro p _ _ W h
  refine ⟨fun x y => GsGeo.sgAbsEq2 _ h x y, fun n x hu hd hx => ?_⟩
  have comapBd := FMS.cone4 _ (W.rank_act h Unit) n.topA hx
  change L2F.stepCan (h • n.up) (h • n.degEv) (h • x) at comapBd
  rwa [hu, hd] at comapBd
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod)
namespace PrimeNeZeroCond_27
/-- 用外延性验证两项恒等式。 -/
theorem xEqY_2 {L : Type} [CRL L] {x y : L2F L} (h : SuccH x y 0) : x = y := by
  refine L2F.ext (funext fun a => ?_)
  have h₁ := h.1 a
  have h₂ := h.2 a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂
end PrimeNeZeroCond_27
/-- 改写后证明PrimeNeZeroCond_27。 -/
theorem lamComapBound : PrimeNeZeroCond_27 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k x y hk comapBdL h
  obtain ⟨o₁, hValueEqZero_2, -, hBoxE, hLeRefl⟩ := S.submSubfldBd (ι := ι) ok i (le_refl (m + 1))
  obtain ⟨o₂, stepA3, -, hLam9, -⟩ := S.submSubfldBd (ι := ι) ok i hk
  have line : ∀ j ≤ m + 1, S.wittLow (gam U) lam ι (isHomMap (bVec i : VecPow p m) j) =
      S.G (gam U) (m + 1) j (isHomE ι (bVec i : VecPow p m)) :=
    fun j hj => (S.lamEqVec (smSingleton _ _)).trans (S.wittEqAdd ok.pf smSF7 hj)
  have hEqvReflEq : ∀ j ≤ m + 1, ResGeo.RenamingDisjoint {elimBind p m ι i}
      (S.G (gam U) (m + 1) j (isHomE ι (bVec i : VecPow p m))) := by
    intro j hj
    have := ((S.eqvReflMat ok.pf hj).eqv.evalEqU (smSF (ι := ι) (l := i))).on elimSF.ge
    simpa [ResGeo.InrD.sr3, ResGeo.InrD.cardLeMul] using this
  have top : S.wittLow (gam U) lam ι (eval2 (bVec i : VecPow p m)) =
      S.G (gam U) (m + 1) (m + 1) (isHomE ι (bVec i : VecPow p m)) :=
    (congrArg _ (addEqSpan _).symm).trans (line _ le_rfl)
  rw [top, line k hk] at h
  let n₁ : MatMod W.M := ⟨_, o₁, hValueEqZero_2⟩
  let n₂ : MatMod W.M := ⟨_, o₂, stepA3⟩
  obtain ⟨x₁, y₁⟩ := comapBdL n₁ (hEqvReflEq _ le_rfl) hBoxE
  obtain ⟨x₂, y₂⟩ := comapBdL n₂ (hEqvReflEq _ hk) hLam9
  have base : SuccH ((APF.RMA.box ((APF.RMA.box (x) (S.G (gam U) (m + 1) k (isHomE ι (bVec i : VecPow p m))))) (S.G (gam U) (m + 1) (m + 1)
      (isHomE ι (bVec i)))))
      ((APF.RMA.box ((APF.RMA.box (y) (S.G (gam U) (m + 1) k (isHomE ι (bVec i : VecPow p m))))) (S.G (gam U) (m + 1) (m + 1)
          (isHomE ι (bVec i))))) 0 := by
    rw [h]
    exact SuccH.reflA _ le_rfl
  have liftBd := SuccH.equivEqZero hValueEqZero_2 (hValueEqZero_2.stepA x₁ (hLeRefl k hk))
      (hValueEqZero_2.stepA y₁ (hLeRefl k hk)) base
  exact PrimeNeZeroCond_27.xEqY_2 (liftBd.equivEqZero stepA3 x₂ y₂)
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end

/- P.M89426 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndex
namespace SupportMonomialSummableCond
variable {A : SmMask}
/-- 改写后证明relGrpOver_6恒等式。 -/
theorem convEq_3 (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) (hz : BinFm.IntStep z R)
    (i : ℤ) : relGrpOver_6 A ℓ y z R i =
      (convA R (fun j : ℤ => y.step (j : ℝ)) (fun j : ℤ => z.step (j : ℝ)) i).index ℓ := by
  have h := (suppMonomialIff.2 hy).stepEqIcc one_pos (suppMonomialIff.2 hz) i
  simp only [mul_one, div_one, Nat.floor_natCast] at h
  rw [relGrpOver_6, InrInlH3.index, PrimesScalarColumnImageCond.convE, PrimesScalarColumnImageCond.convEqIcc, h, NumRk10.conv]
end SupportMonomialSummableCond
open SupportMonomialSummableCond in
/-- 化简后证明该结论。 -/
theorem goodStep (good : ConvIndex.SubValuationCondCond) : SupportMonomialSummableCond := by
  intro A y z R i xEqZero sr8 hy hz
  have hg := SubPrimesCond.convVal good (r := R) (Y := fun j : ℤ => y.step (j : ℝ))
    (Z := fun j : ℤ => z.step (j : ℝ)) (fun _ => ⟨xEqZero.2 _, sr8.2 _⟩) i
  simp only [convEq_3 _ hy hz]
  exact ⟨hg.fin.comapTop, hg.fin.summGtLog4⟩
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

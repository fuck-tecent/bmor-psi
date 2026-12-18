import Conjectures.Goldbach.AlreadSumProduct.CharacteristicPElimination5
import Conjectures.Goldbach.AlreadSumProduct.MinimalPolynomialModels
import Conjectures.Goldbach.AlreadSumProduct.DegreeOneCharPStep
import Conjectures.Goldbach.AlreadSumProduct.SumProductEstimates10
import Conjectures.Goldbach.AlreadSumProduct.EtaleCoordinateSystems

set_option maxHeartbeats 4000000 in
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

/-! 用增长函数约束多项式的次数和系数。组合标架估计与降阶步骤，得到高度不等式。通过超滤子极限构造局部标架。 -/

/- P.M85713 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveForm
open MvPolynomial
namespace LiftCardCondCond_3
open Arithmetic.submoduleMatrix.NumberFieldSide (supportCoeff supportCoeffBound_2 supportCoeffBound supportCoeffBound_5 supportCoeffEq supportCoeffLeNatAbs supportCoeffEqOne)
section PairComm
variable {σ : Type}
/-- 证明 P 满足规模界 g'。 -/ theorem boundedDegree {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (h : BddDegA g P) : BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
/-- 证明 (0 : MvPolynomial σ ℤ) 满足规模界 g。 -/ theorem boundedDegreeMvPoly_3 (g : ℕ) : BddDegA g (0 : MvPolynomial σ ℤ) := by simp [BddDegA]
/-- 证明 (1 : MvPolynomial σ ℤ) 满足规模界 g。 -/ theorem boundedDegreeMvPoly_2 (g : ℕ) : BddDegA g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change supportCoeff (1 : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [supportCoeffEqOne]
  exact Nat.one_le_two_pow
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeMvPoly (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  change supportCoeff (monomial (Finsupp.single i 1) (1 : ℤ)) ≤ 2 ^ 1
  rw [supportCoeffLeNatAbs]
  norm_num
/-- 证明 (-P) 满足规模界 g。 -/ theorem boundedDegree_5 {g : ℕ} {P : MvPolynomial σ ℤ} (h : BddDegA g P) : BddDegA g (-P) := by
  refine ⟨by rw [totalDegree_neg]; exact h.1, ?_⟩
  change supportCoeff (-P) ≤ 2 ^ g
  rw [supportCoeffEq]
  exact h.2
/-- 证明 (u • P) 满足规模界 g。 -/ theorem boundedDegree_30 {g : ℕ} {P : MvPolynomial σ ℤ} (u : ℤˣ) (h : BddDegA g P) : BddDegA g (u • P) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simpa using boundedDegree_5 h
/-- 证明 (P * Q) 满足规模界 (g + g')。 -/ theorem boundedDegree_3 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA g P) (hQ : BddDegA g' Q) :
    BddDegA (g + g') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (supportCoeffBound_2 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩
/-- 证明 (∏ i ∈ s, f i) 满足规模界 (s.card * g)。 -/ theorem boundedDegreeMembership_3 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {g : ℕ}
    (h : ∀ i ∈ s, BddDegA g (f i)) : BddDegA (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, (supportCoeffBound_5 s f).trans ?_⟩
  · calc ∑ i ∈ s, (f i).totalDegree ≤ ∑ _i ∈ s, g := Finset.sum_le_sum fun i hi => (h i hi).1
      _ = s.card * g := by simp
  · calc ∏ i ∈ s, supportCoeff (f i) ≤ ∏ _i ∈ s, 2 ^ g := Finset.prod_le_prod fun i hi => (h i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]
/-- 证明 (pderiv i P) 满足规模界 (2 * g)。 -/ theorem boundedDegreeMvPoly_5 {g : ℕ} {P : MvPolynomial σ ℤ} (h : BddDegA g P) (i : σ) :
    BddDegA (2 * g) (pderiv i P) := by
  refine ⟨(Arithmetic.submoduleMatrix.NumberFieldSide.SumImageSumLeSumOfSubsetOfNonnegTheory.pderivEqZero i P).trans (h.1.trans (by omega)), ?_⟩
  calc supportCoeff (pderiv i P) ≤ P.totalDegree * supportCoeff P := Arithmetic.submoduleMatrix.NumberFieldSide.SumImageSumLeSumOfSubsetOfNonnegTheory.supportCoeffLeTotalDegree i P
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (h.1.trans Nat.lt_two_pow_self.le) h.2
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeCard {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial σ ℤ)) {g : ℕ}
    (h : ∀ i j, BddDegA g (M i j)) : BddDegA (Fintype.card ι * (g + Fintype.card ι)) M.det := by
  have htermA : ∀ π : Equiv.Perm ι, BddDegA (Fintype.card ι * g) (Equiv.Perm.sign π • ∏ i, M (π i) i) :=
    fun π => boundedDegree_30 _ (by simpa using boundedDegreeMembership_3 Finset.univ _ fun i _ => h (π i) i)
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => (htermA π).1.trans ?_), ?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  calc supportCoeff (∑ π : Equiv.Perm ι, Equiv.Perm.sign π • ∏ i, M (π i) i)
      ≤ ∑ π : Equiv.Perm ι, supportCoeff (Equiv.Perm.sign π • ∏ i, M (π i) i) := supportCoeffBound _ _
    _ ≤ ∑ hMap_292 : Equiv.Perm ι, 2 ^ (Fintype.card ι * g) := Finset.sum_le_sum fun π _ => (htermA π).2
    _ = (Fintype.card ι).factorial * 2 ^ (Fintype.card ι * g) := by simp [Fintype.card_perm]
    _ ≤ 2 ^ (Fintype.card ι * Fintype.card ι) * 2 ^ (Fintype.card ι * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (Fintype.card ι * (g + Fintype.card ι)) := by rw [← pow_add]; ring_nf
end PairComm
section MatrixMvPolyCond_2
open Matrix
variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
/-- 用矩阵定义 matrixDependent。 -/ def matrixDependent (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ) :=
  Matrix.of fun i j => pderiv (.inr j) (ρ i)
/-- 用行列式定义 mvPolyAux_831。 -/ def mvPolyAux_831 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) (j : ν) : MvPolynomial (σ ⊕ ν) ℤ :=
  (Matrix.of fun i k => if k = j then pderiv (.inl s) (ρ i) else pderiv (.inr k) (ρ i)).det
/-- 按构造子分别给出 aevalDistinct_3 的值。 -/ def aevalDistinct_3 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) : σ ⊕ ν → MvPolynomial (σ ⊕ ν) ℤ
  | .inl t => if s = t then (matrixDependent ρ).det else 0
  | .inr j => -mvPolyAux_831 ρ s j
omit [Fintype σ] [DecidableEq σ] in
/-- 给出 aeval x (matrixDependent ρ).det 的等价表达式。 -/ theorem aevalEqMatrix_2 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) :
    aeval x (matrixDependent ρ).det = (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det := by
  rw [AlgHom.map_det]
  congr 1
/-- 化简左端为 aeval x (aevalDistinct_3 ρ s l)。 -/ theorem aevalEq_290 {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hT : Tangent ρ x v) (s : σ) (l : σ ⊕ ν) : aeval x (matrixDependent ρ).det * v s l = aeval x (aevalDistinct_3 ρ s l) := by
  rcases l with t | j
  · rw [hT.2.2.1 s t]
    by_cases hst : s = t <;> simp [aevalDistinct_3, hst]
  · set A : Matrix ν ν F := Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) with hA
    set c : ν → F := fun i => aeval x (pderiv (.inl s) (ρ i)) with hc
    have hw : A *ᵥ (fun j => v s (.inr j)) = -c := by
      funext i
      have h := hT.2.2.2 s i
      rw [Fintype.sum_sum_type] at h
      simp only [hT.2.2.1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
      simp only [Matrix.mulVec, dotProduct, hA, hc, Matrix.of_apply, Pi.neg_apply]
      rw [eq_neg_iff_add_eq_zero, add_comm]
      simpa [mul_comm] using h
    have hcrAux : A.det • (fun j => v s (.inr j)) = -A.cramer c := by
      rw [← map_neg, Matrix.cramer_eq_adjugate_mulVec, ← hw, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have h := congrFun hcrAux j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Matrix.cramer_apply] at h
    rw [aevalEqMatrix_2, h]
    simp only [aevalDistinct_3, mvPolyAux_831, map_neg, AlgHom.map_det]
    congr 2
    ext i k
    by_cases hk : k = j <;> simp [AlgHom.mapMatrix_apply, hk, hA, hc]
end MatrixMvPolyCond_2
section Quotients
open Matrix
variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
omit [Fintype σ] [DecidableEq σ] in
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeCard_18 {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, BddDegA g (ρ i)) :
    BddDegA (Fintype.card ν * (2 * g + Fintype.card ν)) (matrixDependent ρ).det :=
  boundedDegreeCard _ fun i _ => boundedDegreeMvPoly_5 (hρ i) _
omit [Fintype σ] in
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeCard_17 {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, BddDegA g (ρ i)) (s : σ)
    (l : σ ⊕ ν) : BddDegA (Fintype.card ν * (2 * g + Fintype.card ν)) (aevalDistinct_3 ρ s l) := by
  rcases l with t | j
  · by_cases hst : s = t
    · simpa [aevalDistinct_3, hst] using boundedDegreeCard_18 hρ
    · simpa [aevalDistinct_3, hst] using boundedDegreeMvPoly_3 (σ := σ ⊕ ν) (Fintype.card ν * (2 * g + Fintype.card ν))
  · refine boundedDegree_5 (boundedDegreeCard _ fun i k => ?_)
    simp only [Matrix.of_apply]
    split_ifs <;> exact boundedDegreeMvPoly_5 (hρ i) _
/-- 证明两侧 aeval 的值相同。 -/ theorem aevalEq_345 {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hT : Tangent ρ x v) (I : σ → σ ⊕ ν) (hx : ∀ t, x (I t) ≠ 0) :
    aeval x (∏ t, (matrixDependent ρ).det * X (I t)) * matrixDet_3 x v I =
      aeval x (Matrix.of fun s t => aevalDistinct_3 ρ s (I t)).det := by
  have hD : aeval x (matrixDependent ρ).det ≠ 0 := by rw [aevalEqMatrix_2]; exact hT.2.1
  have hmat : (Matrix.of fun s t => v s (I t) / x (I t)) = Matrix.of fun s t =>
      (aeval x (matrixDependent ρ).det * x (I t))⁻¹ * aeval x (aevalDistinct_3 ρ s (I t)) := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, ← aevalEq_290 hT, div_eq_mul_inv, mul_inv]
    field_simp
  have mulLeAdd := Matrix.det_mul_row (fun t => (aeval x (matrixDependent ρ).det * x (I t))⁻¹)
    (Matrix.of fun s t => aeval x (aevalDistinct_3 ρ s (I t)))
  simp only [Matrix.of_apply] at mulLeAdd
  rw [matrixDet_3, hmat, mulLeAdd, map_prod, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [map_mul, aeval_X]
  rw [Finset.prod_eq_one fun t _ => mul_inv_cancel₀ (mul_ne_zero hD (hx t)), one_mul, AlgHom.map_det]
  congr 1
/-- 估计 4 * g ^ 3 + 4 * g ^ 2 + 4 * g 的上界。 -/ theorem powBoundAux_503 (g : ℕ) : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · calc 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ 4 * g ^ 3 + 4 * g ^ 2 + 4 * g + (g ^ 4 + 4 * g ^ 3 + 20 * g ^ 2 + 28 * g + 16) :=
          Nat.le_add_right _ _
      _ = (g + 2) ^ 4 := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
end Quotients
end LiftCardCondCond_3
open LiftCardCondCond_3 in
/-- 证明条件 LiftCardCondCond_3。 -/ theorem hcardAeval : LiftCardCondCond_3 := by
  intro G G' hG g σ ν F _ _ _ _ _ ρ x v hcard hρ hT
  have hD : aeval x (matrixDependent ρ).det ≠ 0 := by rw [aevalEqMatrix_2]; exact hT.2.1
  rw [Fintype.card_sum] at hcard
  have h1 : G g ≤ G^[99] g := by simpa using hG.1.powLeSize (i := 1) (j := 99) (b := g) (by norm_num) le_rfl
  have hB : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := ((powBoundAux_503 g).trans (hG.1.2 g)).trans (h1.trans (hG.2 g))
  have hh : Fintype.card ν * (2 * g + Fintype.card ν) ≤ 3 * g ^ 2 := by
    calc Fintype.card ν * (2 * g + Fintype.card ν) ≤ g * (3 * g) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * g ^ 2 := by ring
  have hCardEqBy_2 : Fintype.card ν * (2 * g + Fintype.card ν) ≤ G' g := by
    refine hh.trans (le_trans ?_ hB)
    calc 3 * g ^ 2 ≤ 3 * g ^ 2 + (4 * g ^ 3 + g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
  refine ⟨fun v' hT' => ?_, fun s l => ⟨_, _, boundedDegree hCardEqBy_2 (boundedDegreeCard_17 hρ s l),
    boundedDegree hCardEqBy_2 (boundedDegreeCard_18 hρ), hD, aevalEq_290 hT s l⟩, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD ((aevalEq_290 hT' s l).trans (aevalEq_290 hT s l).symm)
  by_cases hz : ∃ t, x (I t) = 0
  · obtain ⟨t, ht⟩ := hz
    refine ⟨0, 1, boundedDegreeMvPoly_3 _, boundedDegreeMvPoly_2 _, by simp, ?_⟩
    rw [map_one, map_zero, one_mul, matrixDet_3]
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]
  push Not at hz
  refine ⟨_, _, boundedDegree ?_ (boundedDegreeCard _ fun s t => boundedDegreeCard_17 hρ s (I t)),
    boundedDegree ?_ (boundedDegreeMembership_3 Finset.univ _ fun t _ => boundedDegree_3 (boundedDegreeCard_18 hρ) (boundedDegreeMvPoly (I t))),
    ?_, aevalEq_345 hT I hz⟩
  · calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + Fintype.card σ) ≤ g * (3 * g ^ 2 + g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + g) + (g ^ 3 + 3 * g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · rw [Finset.card_univ]
    calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + 1) ≤ g * (3 * g ^ 2 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + 1) + (g ^ 3 + 4 * g ^ 2 + 3 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · simp only [map_prod, map_mul, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun t _ => mul_ne_zero hD (hz t)
end Arithmetic.V.EffectiveForm
end
end

/- P.M53899 -/
section
noncomputable section
namespace Arithmetic.V.RationalAbc.mvMat.NumFieldFinitePlaceCond_4
open NumberField IsDedekindDomain Arithmetic.V.FinitePlaceCoreTheory.RamificationIdxEqMultiplicityLiesTheory
variable {F : Type} [Field F] [NumberField F]
/-- 证明 w (m : F) = 1。 -/ theorem oneEq_165 (w : FinitePlace F) {m : ℕ} (h : ¬ addCharZMod w ∣ m) : w (m : F) = 1 := by
  have hnot : (m : 𝓞 F) ∉ w.maximalIdeal.asIdeal := by
    rw [maximalIdealIff_11]
    exact h
  have h' := (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := w.maximalIdeal) (m : 𝓞 F)).mpr hnot
  rw [FinitePlace.norm_embedding_eq] at h'
  simpa using h'
/-- 给出 padicNorm p ((p : ℚ) ^ k) 的等价表达式。 -/ theorem padicNormEqPow (p : ℕ) [Fact p.Prime] (k : ℕ) : padicNorm p ((p : ℚ) ^ k) = ((p : ℚ)⁻¹) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, pow_succ]
/-- 给出 w (m : F) 的等价表达式。 -/ theorem padicNormEq (w : FinitePlace F) {f : ℕ} (rEqZero : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = addCharZMod w ^ f) (m : ℕ) :
    w (m : F) = ((padicNorm (addCharZMod w) m : ℚ) : ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have := w.maximalIdeal.isPrime
  have : Fact (addCharZMod w).Prime := ⟨primeAux_9 w⟩
  have he : 0 < w.maximalIdeal.asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos ℤ _
  rcases eq_or_ne m 0 with rfl | hm
  · simp [(Nat.mul_pos he rEqZero).ne']
  obtain ⟨k, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm _ (primeAux_9 w).ne_one
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, oneEq_165 w hm', idealEq_17, hf,
    Nat.cast_mul, padicNorm.mul, Nat.cast_pow (α := ℚ), padicNormEqPow, (padicNorm.nat_eq_one_iff m').mpr hm']
  push_cast
  ring
/-- 给出 w (z : F) 的等价表达式。 -/ theorem padicNormEq_4 (w : FinitePlace F) {f : ℕ} (rEqZero : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = addCharZMod w ^ f) (z : ℤ) :
    w (z : F) = ((padicNorm (addCharZMod w) z : ℚ) : ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have : Fact (addCharZMod w).Prime := ⟨primeAux_9 w⟩
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using padicNormEq w rEqZero hf m
  · simpa [padicNorm.neg] using padicNormEq w rEqZero hf m
/-- 给出 w (x : F) 的等价表达式。 -/ theorem padicNormEq_5 (w : FinitePlace F) {f : ℕ} (rEqZero : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = addCharZMod w ^ f) (x : ℚ) :
    w (x : F) = ((padicNorm (addCharZMod w) x : ℚ) : ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have : Fact (addCharZMod w).Prime := ⟨primeAux_9 w⟩
  conv_rhs => rw [← Rat.num_div_den x, padicNorm.div]
  rw [Rat.cast_def, map_div₀, padicNormEq_4 w rEqZero hf, padicNormEq w rEqZero hf, Rat.cast_div, div_pow]
/-- 估计 w x 的上界。 -/ theorem idealBound_27 (w : FinitePlace F) {x : F} (h : w x < 1) :
    w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
  obtain ⟨h2, hvalAux⟩ := Arithmetic.V.FinitePlaceCoreTheory.numberFieldHeightOneSpectrum_2 F w
  have hN : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by exact_mod_cast (by omega : 1 ≤ _)
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero]
    positivity
  obtain ⟨k, hk⟩ := hvalAux x hx
  rw [hk] at h ⊢
  have hlt : -k < 0 := by
    by_contra hc
    exact (not_le.mpr h) (one_le_zpow₀ hN (not_lt.mp hc))
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ hN (by omega)
end Arithmetic.V.RationalAbc.mvMat.NumFieldFinitePlaceCond_4
namespace Arithmetic.V.RationalAbc.mvMat
open NumberField IsDedekindDomain Arithmetic.V.FinitePlaceCoreTheory.RamificationIdxEqMultiplicityLiesTheory Arithmetic.V.RationalAbc.mvMat.NumFieldFinitePlaceCond_4
/-- 证明条件 NumFieldFinitePlaceCond_4。 -/ theorem finitePlace_2 : NumFieldFinitePlaceCond_4 := by
  intro F _ _
  classical
  have hex : ∀ w : FinitePlace F, ∃ f, 0 < f ∧ Ideal.absNorm w.maximalIdeal.asIdeal = addCharZMod w ^ f := by
    intro w
    have := w.maximalIdeal.isMaximal
    obtain ⟨p, f, hf, hpP, hp, hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.maximalIdeal.asIdeal
    have hpq : addCharZMod w = p :=
      (Nat.prime_dvd_prime_iff_eq (primeAux_9 w) hp).mp ((maximalIdealIff_11 w p).mp hpP)
    exact ⟨f, hf, hpq ▸ hN⟩
  choose f rEqZero hf using hex
  set e : FinitePlace F → ℕ := fun w => w.maximalIdeal.asIdeal.ramificationIdx ℤ
  have he : ∀ w, 0 < e w := fun w => by
    have := w.maximalIdeal.isPrime
    exact Ideal.ramificationIdx_pos ℤ _
  refine ⟨fun w => ⟨addCharZMod w, primeAux_9 w⟩, fun w => e w * f w, fun w => ⟨Nat.mul_pos (he w) (rEqZero w),
    padicNormEq_5 w (rEqZero w) (hf w), ?_, fun x hx => idealBound_27 w hx⟩, fun S => ?_⟩
  · rw [hf w]
    exact Nat.pow_le_pow_right (primeAux_9 w).pos (Nat.le_mul_of_pos_left _ (he w))
  ·
    have hdvd : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ^ (e w - 1) ∣ differentIdeal ℤ (𝓞 F) := by
      intro w
      have hq := primeAux_9 w
      have : (Ideal.span {((addCharZMod w : ℕ) : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
      refine pow_sub_one_dvd_differentIdeal (p := Ideal.span {((addCharZMod w : ℕ) : ℤ)}) ℤ
        w.maximalIdeal.asIdeal _ (by simpa [Ideal.span_singleton_eq_bot] using hq.ne_zero) ?_
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
      have h := pow_multiplicity_dvd w.maximalIdeal.asIdeal (Ideal.span {((addCharZMod w : ℕ) : 𝓞 F)})
      rwa [multiplicityEqMaximalIdeal] at h
    have hsum := Arithmetic.submoduleMatrix.NumberFieldSide.logBound_83 S (fun w => w.maximalIdeal) (fun w => e w - 1)
      (Finset.prod_dvd_of_coprime (fun a _ b _ hab => Arithmetic.submoduleMatrix.NumberFieldSide.isCoprimeAsIdeal
        (fun h => hab (FinitePlace.maximalIdeal_injective h)) _ _) fun w _ => hdvd w)
    refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_) hsum
    have he1 : 1 ≤ e w := he w
    rw [hf w]
    push_cast [Nat.cast_sub he1]
    rw [Real.log_pow]
    ring
end Arithmetic.V.RationalAbc.mvMat
end
end

/- P.M26219 -/
section
end

/- P.M46906 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.V.DegreeOneTransfer Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld
open Arithmetic.V.UniformlyEncardCond
open Arithmetic.modularCard (varLocalHeight logDiscr)
open APF.ResGeo (PFC)
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)
section Rational
open MvPolynomial
/-- 取值为 β.coeff 0 ^ p ^ (n - 1) * ev (PFC p) _ z R。 -/ def mvPolyIteratedPreimage {p : ℕ} [Fact p.Prime] {n : ℕ} {ζ S : Type} [CommRing S] [Algebra (PFC p) S] (β : WittVector p S)
    (R : psIdl (PFC p) fun _ : ζ => n) (z : Pt p ζ S) : S := β.coeff 0 ^ p ^ (n - 1) * ev (PFC p) _ z R
/-- 要求存在 m 等，使所列约束同时成立。 -/ def SubfieldMvPolyCond {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k e : ℕ)
    (c : γ → WittVector p (PFC p)) : Prop :=
  ∃ (m : ℕ) (A : Fin m → psIdl (PFC p) fun _ : σ => n) (R : Fin m → φ → psIdl (PFC p) fun _ : ζ => n)
    (h : MvPolynomial σ (PFC p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ (∀ i, A i ∈ smDep p _ _ 1 k ∧ ∀ f, R i f ∈ smDep p _ _ 1 k) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PFC p) S] (x : Pt p (σ ⊕ ν) S) (Θ : WittVector p S)
      (β : φ → WittVector p S) (Z : φ → Pt p ζ S), let c' := fun g => WittVector.map (algebraMap (PFC p) S) (c g)
      (derivationAux_2 c' x 𝒜.D).coeff 0 ≠ 0 → evalDerivation c' x Θ 𝒜.W = 0 →
      (∀ f i, derivationAux_2 c' x 𝒜.D * Z f i = evalDerivation c' x Θ (𝒜.z f i)) →
      (∀ f, derivationAux_2 c' x 𝒜.D * β f = evalDerivation c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = mvPolyIteratedPreimage (β f) (R i f) (Z f)) ∧
        ev (PFC p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ h) =
          ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) * q i
/-- 要求存在 ρ 使 1 ≤ (Q + 2) ^ G g * ρ。 -/ def IdealMvPolyCond_23 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g Q : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → n + card σ + d ≤ a →
    𝒜.CharZeroMvPolyCond_2 I → (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, AevalCond_2 I c → SubfieldMvPolyCond 𝒜 p n k e c) →
    k + e + card γ + card ν + card ζ + card φ ≤ g → BddDegreeCond_2 g 𝒜 → 1 ≤ g * δ → C ≤ g → 1 ≤ (Q + 1) * r →
      ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧ NumFieldInfinitePlaceCond_3 𝒜 I d e δ C r ρ
/-- 规定 NumFieldFinrankCond_11 的适用条件。 -/ def CardCond_18 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s y k : ℕ),
  d + card ι + card κ + n + s ≤ y → y ≤ k → 0 < n → NumFieldFinrankCond_11 d ι κ n s k ((k + 2) ^ G y) ((k + 2) ^ G y)
/-- 要求存在满足条件的实数 ρ。 -/ def CardNumFieldCond_2 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ (k + 2) ^ G (d + card ι + card κ + n + s) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    logDiscr F ≤ ρ * J → (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, varLocalHeight ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (intHt (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → intHt M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))) ∧
      ∀ Q ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResGeo.PFC p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, grpOver p _ _ (X (u j, i))) ^ g j) s,
        ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0
/-- 要求存在 ρ 使 1 ≤ (Q + 2) ^ G g * ρ。 -/ def DenMvPolyCond : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d b a' κ E g Q : ℕ)
  (r : ℝ), card σ + d ≤ a → 0 < n → n + k + d + b + a' + κ + E + card γ + card α + card β + card σ ≤ g → BddDegA g den →
  (∀ l, BddDegA g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumFieldDenMvPolyCofData den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ b * intHt (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResGeo.PFC p),
      aevalEqInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      SubmodDenCond p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' b a' κ E k) →
    MvPolyIsHomogCond_5 κ (r * J) fun i => z (.inl (e i))
/-- 要求存在 ρ 使 1 ≤ (Q + 2) ^ G g * ρ。 -/ def DenMvPolyCond_2 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d κ g Q : ℕ) (r : ℝ),
  card σ + d ≤ a → 0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g → BddDegA g den →
  (∀ l, BddDegA g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumFieldDenMvPolyCofData den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤ intHt (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResGeo.PFC p),
      MvPDen p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    MvPolyIsHomogCond_5 κ (r * J) fun i => z (.inl (e i))
/-- 规定 MvPDen 的适用条件。 -/ def DenCofCond_2 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [Nonempty φ]
  (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 → XEqGetCond 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → BddDegreeCond_2 g 𝒜 → BddDegA g den → BddDegA g cof →
  (∀ l, BddDegA g (num l)) → ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (ResGeo.PFC p))
    (c : γ → WittVector p (ResGeo.PFC p)), (∀ g, c' (some g) = c' none * c g) → SubfieldMvPolyCond 𝒜 p n k e c →
    ∀ (τ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (LeadInlCarrier.polynomialMvPoly_5 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g, MvPDen p _ n (specialize c' den) (fun l => specialize c' (num l)) LeadInlCarrier.isOfFinOrderEqValEq (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''
/-- 要求存在满足所列约束的 e。 -/ def PrimeCharPCond_28 : Prop := ∀ s n k : ℕ, s + n ≤ a → 0 < n → ∃ e ≤ G k, ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : MatCoeffCarrier K n (Fin s)), Q ≠ 0 → Q ∈ smDep p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → ProjH fun _ : Fin s => n) (A : Fin m → MatCoeffCarrier K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, idlEqP p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ smDep p _ K 1 e
end Rational
section Covers
open Polynomial
/-- 要求存在满足所列约束的 c'。 -/ def PrimeCharPCond_68 : Prop := ∀ N c n : ℕ, n ≤ a → ∃ c' ≤ G (N + c), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, OfEquivEquivCond p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 → OfEquivEquivCond p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    OfEquivEquivCond p K n x c (WittVector.teichmuller p u) → OfEquivEquivCond p K n x c' θ
/-- 要求存在 E 等，使所列约束同时成立。 -/ def PrimeCharPCond_147 : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + k) ∧ 0 < E ∧
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (b : ζ → Fin (M + 1) → η) (R : psIdl K fun _ : ζ => n),
    (∀ i, (expBd ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (b w j) * ε i ^ (M - j)) → R ∈ smDep p _ K 1 k →
    ∑ i, (expBd ε i ^ E).coeff 0 ^ p ^ (n - 1) * ev K _ (Z i) R ∈ submodAux_17 p K n x k'
/-- 要求存在 E 等，使所列约束同时成立。 -/ def IdealMvPolyCond_31 : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + k) ∧ 0 < E ∧ k ≤ k' ∧
  ∀ (γ σ ν ζ φ : Type) [Fintype φ] [Nonempty φ] (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ,
    𝒜.W.natDegree = N → (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.CharZeroMvPolyCond_2 I → MvPolyAevalCond_6 E τ →
    ElimInrH 𝒜 M τ ℬ → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PFC p)) (e : ℕ), AevalCond_2 I c →
      SubfieldMvPolyCond 𝒜 p n k e c → SubfieldMvPolyCond ℬ p n k' e c
end Covers
/-- 规定条件 P G'。 -/ def IntermediateFieldSubmodMatrixData (P : (ℕ → ℕ) → Prop) : Prop := ∀ a G G', MatIsSymmCases a G G' → P G'
/-- 汇集 height、special 等数据。 -/ structure HeightResidueShortCoversData : Prop where
  height : IntermediateFieldSubmodMatrixData NumFieldQuotOfSizeCond
  special : IntermediateFieldSubmodMatrixData MvPolyBddDegreeCond_2
  residue : IntermediateFieldSubmodMatrixData NumFieldFinrankCond_36
  short : IntermediateFieldSubmodMatrixData CardNumFieldCond_4
  algebra : IntermediateFieldSubmodMatrixData PrimeDenCond
  numBoundAux : IntermediateFieldSubmodMatrixData PrimeCharPCond_23
  merge : IntermediateFieldSubmodMatrixData CardNumFieldCond
  matrixCard : IntermediateFieldSubmodMatrixData NatDegreeCardCond
  weights : IntermediateFieldSubmodMatrixData MvPolyBddDegreeCond_5
  base : IntermediateFieldSubmodMatrixData MvPolyNatDegreeCond
  wittVector_9 : IntermediateFieldSubmodMatrixData ModelIdealCond
  input : IntermediateFieldSubmodMatrixData DenCofCond_2
/-- 规定条件 CardNumFieldCond_2 G'。 -/ def ExplicitInequalitiesEffectiveForm_2 : Prop := ∀ a G G', MatIsSymmCases a G G' → CardCond_18 G → CardNumFieldCond_2 G'
/-- 规定条件 DenMvPolyCond a G'。 -/ def ExplicitInequalitiesEffectiveForm_3 : Prop := ∀ a G G', MatIsSymmCases a G G' → (∀ b Q, G (b + Q) ≤ (Q + 2) ^ G b) → CardNumFieldCond_2 G →
  PrimeDenCond G → CardNumFieldCond_4 G → MvPolyBddDegreeCond_2 G → DenMvPolyCond a G'
/-- 规定条件 DenMvPolyCond_2 a G'。 -/ def EffectiveFormExplicitInequalities : Prop := ∀ a G G', MatIsSymmCases a G G' → PrimeCharPCond_23 G → MvPolyBddDegreeCond_2 G → DenMvPolyCond a G →
  DenMvPolyCond_2 a G'
/-- 规定条件 IdealMvPolyCond_23 a G' (· = 1)。 -/ def ExplicitInequalitiesEffectiveForm : Prop := ∀ a G G', MatIsSymmCases a G G' → DenMvPolyCond_2 a G → CardNumFieldCond G → NatDegreeCardCond G →
  DenCofCond_2 G → MvPolyBddDegreeCond_2 G → NumFieldQuotOfSizeCond G → IdealMvPolyCond_23 a G' (· = 1)
/-- 规定条件 PrimeCharPCond_68 a G'。 -/ def ArithCond_26 : Prop := ∀ a G G', MatIsSymmCases a G G' → PrimeCharPCond_68 a G'
/-- 规定条件 PrimeCharPCond_147 a G'。 -/ def ArithCond_31 : Prop := ∀ a G G', MatIsSymmCases a G G' → PrimeCharPCond_68 a G → PrimeCharPCond_147 a G'
/-- 规定条件 IdealMvPolyCond_31 a G'。 -/ def ArithCond_29 : Prop := ∀ a G G', MatIsSymmCases a G G' → PrimeCharPCond_147 a G → IdealMvPolyCond_31 a G'
/-- 规定 IdealMvPolyCond_23 的适用条件。 -/ def ExplicitInequalitiesEffectiveForm_4 : Prop := IdealMvPolyCond_9 → ∀ a G G', MatIsSymmCases a G G' → MvPolyBddDegreeCond_5 G → MvPolyNatDegreeCond G →
  IdealMvPolyCond_31 a G → IdealMvPolyCond_23 a G (· = 1) → IdealMvPolyCond_23 a G' fun _ => True
/-- 限制 (arithmeticAux a)^[i + 1] (b + Q) 的上界。 -/ def ArithCond_16 : Prop := ∀ a i b Q, (arithmeticAux a)^[i + 1] (b + Q) ≤ (Q + 2) ^ (arithmeticAux a)^[i + 1] b
end Arithmetic.V.SubIffFam
end
end

/- P.M44911 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.submoduleMatrix.RationalPointAux
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Arithmetic.V.DegreeOneTransfer Arithmetic.V.DegreeOneTransfer.SubstitutionMonTheory Arithmetic.V.DegreeOneTransfer.IntegersIsHomogMonomTheory
open Arithmetic.V.DegreeOneTransfer.HboundsAbsNormTopTheory Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.EffectiveForm.MatFld.RelationsTotalDegreeMonomTheory
open Fintype (card)
/-- 证明条件 MvPolyIsHomogCond_5 κ R' y。 -/ private theorem arithmeticAux_161 {σ F : Type} [Field F] [NumberField F] {κ : ℕ} {R R' : ℝ}
    {y : σ → 𝓞 F} (h : MvPolyIsHomogCond_5 κ R y) (hR : R ≤ R') : MvPolyIsHomogCond_5 κ R' y := by
  obtain ⟨H, h0, hh, hc, he⟩ := h
  exact ⟨H, h0, hh, fun a => (hc a).trans hR, he⟩
/-- 证明条件 MvPolyIsHomogCond_5。 -/ theorem wittVectorDivisibility (finrankCastPos : NumFieldIdealCond) {G : ℕ → ℕ} (hG : ∀ b, b < G b)
    (wide : CardNumFieldCond_2 G) (algebra : PrimeDenCond G) (short : CardNumFieldCond_4 G)
    (bound : MvPolyBddDegreeCond_2 G) {γ α β σ : Type} [Fintype α] [Fintype β]
    [Finite σ] [DecidableEq σ] (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α)
    (u : α) {n k d a a' κ E g addSubgroupLam W₀ PullBindCond T A K₁ k' : ℕ} {Γ : ℕ → ℕ} {r r₁ ρ : ℝ}
    [Fintype (DegreeCarrier_2 σ κ)] (hn : 0 < n) (hg1 : 1 ≤ g) (haE : a + E ≤ g) (hκ : κ ≤ g)
    (hden : BddDegA g den) (hnum : ∀ l, BddDegA g (num l)) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hrrAux : r ≤ r₁) (short3 : (short d (DegreeCarrier_2 σ κ)).choose ≤ addSubgroupLam) (monic36 : W₀ = κ * k + addSubgroupLam + 2)
    (hSumMemRange : PullBindCond = G g * (k + 1) + 2 * d) (hT : T = k + a * k + (d + 1 + E) * PullBindCond + 2 * W₀)
    (hA : A = (algebra d g n k a a' κ E hn).choose * T + 1 + a' * W₀ + d * a' * W₀)
    (hΓ : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j)
    (hK₁ : K₁ = k + d * (2 * PullBindCond + W₀ + Fintype.card (DegreeCarrier_2 σ κ) * W₀ +
      (Fintype.card (DegreeCarrier_2 σ κ)).factorial))
    (hk' : G (d + g + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j) + k + 2 + T +
      ∑ j ∈ Finset.range d, Γ j + G (g + 1) + K₁ ≤ k') (hValuePos_46 : 0 < k')
    (kAux : 0 < ρ) (algMap148 : ρ ≤ 1) (algebraMapAux_170 : ρ ≤ r / (4 * (addSubgroupLam + 1)))
    (hEqAux_46 : ρ ≤ 1 / (8 * E * d ^ 2 + 1))
    (hWideBound : ρ ≤ (wide d (ArithCarrier_2 α β (DegreeCarrier_2 σ κ))
      (β ⊕ Bool ⊕ (DegreeCarrier_2 σ κ) × (DegreeCarrier_2 σ κ)) n (d + 1) k' hn hValuePos_46).choose /
      (G (g + 1) + 1)) :
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      NumFieldDenMvPolyCofData den num k ρ J c z τ M → 0 ≤ γ' →
      (d * γ' + 1) * J ≤ a * intHt (Algebra.norm ℤ (z (.inl u))) →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∀ s : 𝓞 F →+* WittVector p (ResGeo.PFC p),
        aevalEqInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
        SubmodDenCond p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a
          a' κ E k) →
      MvPolyIsHomogCond_5 κ (r₁ * J) fun i => z (.inl (e i)) := by
  intro F _ _ hd J γ' c z τ M hptAux hγ' hu hK
  have := Fintype.ofFinite σ
  have bGt := finrankFinrankPos
  obtain ⟨hBoundDen, hN₀⟩ := bound γ α den g hden
  have hbq := fun q => bound γ (ArithCarrier_2 α β (DegreeCarrier_2 σ κ))
    (mvPolyAux_71 den num e u a E Subtype.val q) (g + 1)
    (boundedDegreeDen den num e u Subtype.val hg1 haE hκ (fun b => b.2) hden hnum q)
  obtain ⟨-, hc₀⟩ := (algebra d g n k a a' κ E hn).choose_spec
  generalize (algebra d g n k a a' κ E hn).choose = c₀ at hA hc₀
  obtain ⟨-, hC⟩ := (short d (DegreeCarrier_2 σ κ)).choose_spec
  generalize (short d (DegreeCarrier_2 σ κ)).choose = CsA at short3 hC
  obtain ⟨hWideEq, hCardEqBy_6⟩ :=
    (wide d (ArithCarrier_2 α β (DegreeCarrier_2 σ κ))
      (β ⊕ Bool ⊕ (DegreeCarrier_2 σ κ) × (DegreeCarrier_2 σ κ)) n (d + 1) k' hn hValuePos_46).choose_spec
  generalize (wide d (ArithCarrier_2 α β (DegreeCarrier_2 σ κ))
    (β ⊕ Bool ⊕ (DegreeCarrier_2 σ κ) × (DegreeCarrier_2 σ κ)) n (d + 1) k' hn hValuePos_46).choose = ρ'
    at hWideBound hWideEq hCardEqBy_6
  classical
  have hValuePos_38 : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le hWideEq) (by positivity)
  generalize hN₂ : G (g + 1) = N₂ at hbq hk' hWideBound
  have hgk : g + 1 ≤ k' := by have := hG (g + 1); omega
  set m := Fintype.card (DegreeCarrier_2 σ κ) with hm
  by_contra hContradiction_3
  have hOneLeLogDiscr : 1 ≤ logDiscr F := (bGt F).1
  have hAckBoundEqMulLeOfLeOneLeft : 1 ≤ ρ * J := hOneLeLogDiscr.trans hptAux.discr
  have hJ0Aux : 0 < J := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h kAux.le
    linarith
  have hMulEqMulLeOfLeOneLeft_5 : ρ * J ≤ J := mul_le_of_le_one_left hJ0Aux.le algMap148
  have hJ1 : 1 ≤ J := hAckBoundEqMulLeOfLeOneLeft.trans hMulEqMulLeOfLeOneLeft_5
  have hMulLeOfLeOneLeftEq_2 : logDiscr F ≤ J := hptAux.discr.trans hMulEqMulLeOfLeOneLeft_5
  have hform : ¬ MvPolyIsHomogCond_5 κ (r * J) fun i => z (.inl (e i)) := fun h =>
    hContradiction_3 (arithmeticAux_161 h (mul_le_mul_of_nonneg_right hrrAux hJ0Aux.le))
  have hd1Aux : 1 ≤ d := by
    have : 0 < finrank ℚ F := Module.finrank_pos
    omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1Aux
  have hMulEqMulEqOneComm : k ≤ k' := by omega
  have hPowBound_99 : (2 : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 ≤ k')
  have hzkImpl : ∀ l, varLocalHeight (z l) ≤ k * J := fun l =>
    (hptAux.size l).1.trans (mul_le_mul_of_nonneg_right (hptAux.size l).2 hJ0Aux.le)
  have inl57 : ∀ l, 0 ≤ τ l := fun l => le_of_mul_le_mul_right
    (by rw [zero_mul]; exact (valueNonneg_7 bGt (z l)).trans (hptAux.size l).1) hJ0Aux
  set D : 𝓞 F := derivationAux_2 c (z ∘ Sum.inl) den with hD
  have hEvalEqDen : eval (z ∘ Sum.inl) (specialize c den) = D := evalEqDerivation_3 c _ den
  have hD0 : D ≠ 0 := hptAux.denNeZero
  have hAddEq_73 : varLocalHeight D ≤ G g * ((k + 1) * J) :=
    have hKLeJ : (0 : ℝ) ≤ k * J := by positivity
    (hN₀ F c ((k + 1) * J) (by linarith) (fun j => by have := hptAux.small j; linarith)).2
      (z ∘ Sum.inl) (fun l => by have := hzkImpl (.inl l); simp only [Function.comp]; linarith)
  obtain ⟨ζ, hValueNonneg_2, hBGt_2, hBGt⟩ := uNeIdeal bGt finrankCastPos D hD0
  rw [hd] at hBGt_2 hBGt
  set SubringSubtypeCond : 𝓞 F := ζ * D with hEq36
  have hMulNeZeroDistinct_4 : SubringSubtypeCond ≠ 0 := mul_ne_zero hValueNonneg_2 hD0
  set U : 𝓞 F := z (.inl u) ^ a * SubringSubtypeCond ^ E with hU
  set y : (DegreeCarrier_2 σ κ) → 𝓞 F :=
    fun b => eval (fun s => z (.inl (e s))) (monomial b.1 1) with hy
  have hMulEq_51 : ∀ b, varLocalHeight (y b) ≤ κ * k * J := fun b => by
    have := evalLeDegree bGt b.1 (fun s => z (.inl (e s))) (k * J) (fun s => hzkImpl _)
    rw [b.2] at this
    linarith
  obtain ⟨w, hw1, hLogDiscr, hLogDiscr_2⟩ := oneLeLog_12 (r * J + κ * k * J + addSubgroupLam * logDiscr F) (by positivity)
  have hClosureMembership : (addSubgroupLam : ℝ) * logDiscr F ≤ r * J / 4 := by
    have h1 : (addSubgroupLam : ℝ) * logDiscr F ≤ addSubgroupLam * (ρ * J) :=
      mul_le_mul_of_nonneg_left hptAux.discr (Nat.cast_nonneg _)
    have h2 : ρ * (4 * (addSubgroupLam + 1)) ≤ r := (le_div_iff₀ (by positivity)).mp algebraMapAux_170
    have h3 := mul_le_mul_of_nonneg_right h2 hJ0Aux.le
    have h4 : 0 ≤ ρ * J := by positivity
    linarith
  have hind : ∀ cc : (DegreeCarrier_2 σ κ) → 𝓞 F, (∀ i, varLocalHeight (cc i) ≤ r * J) →
      ∑ i, cc i * y i = 0 → cc = 0 :=
    fun cc hc hs => cEqZero_6 bGt κ (r * J) (by positivity) _ hform cc hc hs
  obtain ⟨t, v, hdetAux, htLeRk⟩ := hC F hd y w (r * J) (κ * k * J) (by positivity) hMulEq_51
    (by linarith [mul_le_mul_of_nonneg_right short3 (by linarith : (0 : ℝ) ≤ logDiscr F)]) hind
  set mm : (DegreeCarrier_2 σ κ) → (DegreeCarrier_2 σ κ) → 𝓞 F :=
    fun b i => t b * y i + (w : 𝓞 F) * v b i with wideAux_2
  have hLogEq_76 : varLocalHeight (w : 𝓞 F) = Real.log w := by
    have := arithmeticEqLog bGt (F := F) (w : ℤ)
    rw [Int.cast_natCast] at this
    rw [this, intHt]
    push_cast
    rw [abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hw1)]
  have hmm : ∀ b i, varLocalHeight (mm b i) ≤ Real.log w - r * J / 4 := fun b i => by
    have h1 := (htLeRk b i).1
    have h2 : CsA * logDiscr F ≤ addSubgroupLam * logDiscr F := mul_le_mul_of_nonneg_right short3 (by linarith)
    change varLocalHeight (t b * y i + (w : 𝓞 F) * v b i) ≤ _
    linarith
  have hAddEq_78 : (W₀ : ℝ) = κ * k + addSubgroupLam + 2 := by rw [monic36]; push_cast; ring
  have hAddEqBy_38 : r * J + κ * k * J + addSubgroupLam * J + J ≤ W₀ * J := by
    rw [hAddEq_78]
    have := mul_le_of_le_one_left hJ0Aux.le hr1
    linarith
  have hMulEqMulLeMulOfNonnegRight : (addSubgroupLam : ℝ) * logDiscr F ≤ addSubgroupLam * J := mul_le_mul_of_nonneg_left hMulLeOfLeOneLeftEq_2 (Nat.cast_nonneg _)
  have hLogEqBy_18 : Real.log w ≤ W₀ * J := by linarith
  have hLogEqBy_68 : r * J ≤ Real.log w := by
    have : 0 ≤ κ * k * J + addSubgroupLam * logDiscr F := by positivity
    linarith
  have hAddEq_94 : (PullBindCond : ℝ) = G g * (k + 1) + 2 * d := by rw [hSumMemRange]; push_cast; ring
  have poly117 : varLocalHeight D ≤ PullBindCond * J := by
    have : (0 : ℝ) ≤ 2 * d * J := by positivity
    rw [hAddEq_94]
    linarith
  have hMulEqBy_44 : varLocalHeight SubringSubtypeCond ≤ PullBindCond * J := by
    have : varLocalHeight D + 2 * d * logDiscr F ≤ PullBindCond * J := by
      rw [hAddEq_94]
      linarith [mul_le_mul_of_nonneg_left hMulLeOfLeOneLeftEq_2 (by positivity : (0 : ℝ) ≤ 2 * d)]
    linarith
  have hAevalEq_48 : varLocalHeight ζ ≤ d * PullBindCond * J := by
    have h1 := finrankBound_18 bGt ζ D hD0
    rw [hd] at h1
    have h2 : ((d : ℝ) - 1) * varLocalHeight D ≤ ((d : ℝ) - 1) * (PullBindCond * J) :=
      mul_le_mul_of_nonneg_left poly117 (by linarith)
    linarith
  have hUBound_4 : varLocalHeight U ≤ a * k * J + E * PullBindCond * J := by
    have h1 := mulLeAdd_3 bGt (z (.inl u) ^ a) (SubringSubtypeCond ^ E)
    have h2 := powLeMul bGt (z (.inl u)) a
    have h3 := powLeMul bGt SubringSubtypeCond E
    have h4 : (a : ℝ) * varLocalHeight (z (.inl u)) ≤ a * (k * J) :=
      mul_le_mul_of_nonneg_left (hzkImpl _) (by positivity)
    have h5 : (E : ℝ) * varLocalHeight SubringSubtypeCond ≤ E * (PullBindCond * J) := mul_le_mul_of_nonneg_left hMulEqBy_44 (by positivity)
    linarith
  have hAddEq_22 : ∀ b i, varLocalHeight (mm b i) ≤ W₀ * J := fun b i => by
    have := hmm b i
    linarith [mul_nonneg hr0.le hJ0Aux.le]
  have hTR : (T : ℝ) = k + a * k + (d + 1 + E) * PullBindCond + 2 * W₀ := by rw [hT]; push_cast; ring
  have hIdealEq : (T : ℝ) * J = k * J + a * k * J + (d + 1 + E) * PullBindCond * J + 2 * W₀ * J := by
    rw [hTR]; ring
  have hnn : 0 ≤ k * J ∧ 0 ≤ a * k * J ∧ 0 ≤ PullBindCond * J ∧ 0 ≤ d * PullBindCond * J ∧ 0 ≤ E * PullBindCond * J ∧
      0 ≤ W₀ * J :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩
  set inlEqPow := inlInr_47 z ζ SubringSubtypeCond U (w : 𝓞 F) t v y with hzx
  have hInrEqBy : ∀ x, varLocalHeight (inlEqPow (.inr x)) ≤ T * J := by
    rintro (j | b | ⟨b, i, _ | _⟩)
    · fin_cases j
      · change varLocalHeight ζ ≤ T * J
        linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
      · change varLocalHeight SubringSubtypeCond ≤ T * J
        linarith [hnn.1, hnn.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
      · change varLocalHeight U ≤ T * J
        linarith [hnn.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.2]
      · change varLocalHeight (w : 𝓞 F) ≤ T * J
        rw [hLogEq_76]
        linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
    · change varLocalHeight (t b) ≤ T * J
      have := (htLeRk b b).2.1
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1]
    · change varLocalHeight (v b i) ≤ T * J
      have := (htLeRk b i).2.2
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1]
    · change varLocalHeight (mm b i) ≤ T * J
      have := hAddEq_22 b i
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
  set realAux_74 : ArithCarrier_2 α β (DegreeCarrier_2 σ κ) → ℝ :=
    Sum.elim τ (fun x => varLocalHeight (inlEqPow (.inr x)) / J) with hInlEqBy
  have hInrEqLog : realAux_74 (.inr (.inl 3)) = Real.log w / J := by
    change varLocalHeight (w : 𝓞 F) / J = _
    rw [hLogEq_76]
  have hInrEq_15 : realAux_74 (.inr (.inl 1)) = varLocalHeight SubringSubtypeCond / J := rfl
  have hkT : (k : ℝ) ≤ T := by exact_mod_cast (by rw [hT]; omega : k ≤ T)
  have hByEq_135 : ∀ l, 0 ≤ realAux_74 l ∧ realAux_74 l ≤ T := by
    rintro (l | x)
    · exact ⟨inl57 l, (hptAux.size l).2.trans hkT⟩
    · exact ⟨div_nonneg (valueNonneg_7 bGt _) hJ0Aux.le, (div_le_iff₀ hJ0Aux).mpr (hInrEqBy x)⟩
  set rr := fun q : β ⊕ Bool ⊕ (DegreeCarrier_2 σ κ) × (DegreeCarrier_2 σ κ) =>
    specialize c (mvPolyAux_71 den num e u a E Subtype.val q) with hrrAux
  have hEvalEq_2 : ∀ l, eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) =
      eval (z ∘ Sum.inl) (specialize c (num l)) :=
    fun l => by rw [evalEqDerivation_3, evalEqDerivation_3]; exact hptAux.rel l
  have hDenBound : ∀ q, (rr q).totalDegree ≤ k' ∧ (∀ a₀, varLocalHeight ((rr q).coeff a₀) ≤ ρ' * J) ∧
      eval inlEqPow (rr q) = 0 := by
    intro q
    refine ⟨((hbq q).1 (𝓞 F) c).trans hgk, fun a₀ => ?_, ?_⟩
    · have hb := ((hbq q).2 F c (ρ * J) hAckBoundEqMulLeOfLeOneLeft (fun j => hptAux.small j)).1 a₀
      have h2 : ρ * (N₂ + 1) ≤ ρ' := (le_div_iff₀ (by positivity)).mp hWideBound
      have h3 := mul_le_mul_of_nonneg_right h2 hJ0Aux.le
      linarith
    · have := evalEqZero_37 (specialize c den) (fun l => specialize c (num l)) e u a E
        Subtype.val z ζ (w : 𝓞 F) t v hEvalEq_2 q
      rw [hEvalEqDen] at this
      change eval inlEqPow (specialize c (mvPolyAux_71 den num e u a E Subtype.val q)) = 0
      rw [mvPolyEq_36]
      exact this
  set P : 𝓞 F := SubringSubtypeCond * D * (w : 𝓞 F) * (Matrix.of mm).det with hP
  have cplx7 : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ d := by
    have h := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 F) (w : ℤ)
    rw [RingOfIntegers.rank F, hd] at h
    rw [← h]
    congr 1
    simp
  have hw0 : (w : 𝓞 F) ≠ 0 := by
    intro h
    have := cplx7
    rw [h, Algebra.norm_zero] at this
    exact (pow_ne_zero d (by exact_mod_cast (by omega : w ≠ 0) : (w : ℤ) ≠ 0)) this.symm
  have hP0 : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hMulNeZeroDistinct_4 hD0) hw0) hdetAux
  set M' : ℤ := M * Algebra.norm ℤ P with hM'
  have hValueNonneg_63 : M' ≠ 0 := mul_ne_zero hptAux.modulus.1 (Algebra.norm_ne_zero_iff.mpr hP0)
  have hNormEqBy_4 : intHt M' ≤ k' * J := by
    have h1 := arithmeticBound M (Algebra.norm ℤ P)
    have h2 := normLeFinrank bGt P
    rw [hd] at h2
    have h3 := mulLeAdd_3 bGt (SubringSubtypeCond * D * (w : 𝓞 F)) (Matrix.of mm).det
    have h4 := mulLeAdd_3 bGt (SubringSubtypeCond * D) (w : 𝓞 F)
    have h5 := mulLeAdd_3 bGt SubringSubtypeCond D
    have h6Aux := detLeCard_3 bGt (Matrix.of mm) (W₀ * J) (by positivity) (fun b i => hAddEq_22 b i)
    rw [← hm] at h6Aux
    have h7 : varLocalHeight P ≤ 2 * PullBindCond * J + W₀ * J + m * (W₀ * J) + m.factorial := by
      rw [hLogEq_76] at h4
      simp only [hP]
      linarith
    have h8Aux : (m.factorial : ℝ) ≤ m.factorial * J := le_mul_of_one_le_right (by positivity) hJ1
    have h9Aux : (d : ℝ) * varLocalHeight P ≤ d * (2 * PullBindCond * J + W₀ * J + m * (W₀ * J) + m.factorial * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h10Aux : (K₁ : ℝ) * J ≤ k' * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K₁ ≤ k')) hJ0Aux.le
    have h11Aux : (K₁ : ℝ) * J =
        k * J + d * (2 * PullBindCond * J + W₀ * J + m * (W₀ * J) + m.factorial * J) := by
      rw [hK₁]; push_cast; ring
    have h12 := hptAux.modulus.2
    linarith
  set s : ℝ := Real.log w / J - r / 4 with hs
  have hLogEqDivLeIff : Real.log w / J ≤ W₀ := (div_le_iff₀ hJ0Aux).mpr hLogEqBy_18
  have hLogEqLeDivIff : r ≤ Real.log w / J := (le_div_iff₀ hJ0Aux).mpr hLogEqBy_68
  set inrInl_57 : ℕ → ℝ := fun j => if j = 0 then d * (γ' + E * realAux_74 (.inr (.inl 1))) else
    c₀ * T + ∑ i ∈ Finset.range j, ((a' + Γ i) * s + Γ i * (d - 1) * realAux_74 (.inr (.inl 3)))
    with hMulEqMulLeOfLeOneLeft
  have htermA : ∀ i, 0 ≤ (a' + Γ i) * s + Γ i * (d - 1) * realAux_74 (.inr (.inl 3)) := fun i => by
    rw [hInrEqLog]
    have : 0 ≤ s := by rw [hs]; linarith
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  have hSumBound_3 : ∀ j < d + 1, (fun j => if j = 0 then 1 else Γ (j - 1)) j ≤ k' ∧ 0 ≤ inrInl_57 j ∧
      inrInl_57 j + 1 / k' ≤ (fun j => if j = 0 then 1 else Γ (j - 1)) j *
        (intHt (Algebra.norm ℤ (inlEqPow ((fun j => (Sum.inr (Sum.inl (if j = 0 then 2 else 3)) :
          ArithCarrier_2 α β (DegreeCarrier_2 σ κ))) j))) / J) := by
    intro j hj
    rcases j with _ | j
    · have hG0Aux : 0 ≤ varLocalHeight SubringSubtypeCond / J := div_nonneg (valueNonneg_7 bGt _) hJ0Aux.le
      have hInrEq_26 : inlEqPow (.inr (.inl 2)) = U := rfl
      have hB : 0 ≤ (d : ℝ) * (γ' + E * (varLocalHeight SubringSubtypeCond / J)) := by positivity
      suffices hA' : (d : ℝ) * (γ' + E * (varLocalHeight SubringSubtypeCond / J)) + 1 / k' ≤ intHt (Algebra.norm ℤ U) / J by
        refine ⟨by simp; omega, by simpa [hMulEqMulLeOfLeOneLeft, hInrEq_15] using hB, by simpa [hMulEqMulLeOfLeOneLeft, hInrEq_15, hInrEq_26] using hA'⟩
      have hNormDistinct_2 : Algebra.norm ℤ (z (.inl u)) ≠ 0 := by
        intro h
        rw [h] at hu
        simp only [intHt, Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.log_one,
          mul_zero] at hu
        have : 0 < (d * γ' + 1) * J := by positivity
        linarith
      have hNormNeNormNeZeroIff_2 : Algebra.norm ℤ SubringSubtypeCond ≠ 0 := Algebra.norm_ne_zero_iff.mpr hMulNeZeroDistinct_4
      have hNUImpl : intHt (Algebra.norm ℤ U) =
          a * intHt (Algebra.norm ℤ (z (.inl u))) + E * intHt (Algebra.norm ℤ SubringSubtypeCond) := by
        rw [hU, map_mul, map_pow, map_pow, mulEqAdd_12 (pow_ne_zero _ hNormDistinct_2) (pow_ne_zero _ hNormNeNormNeZeroIff_2),
          powEqMul_7 hNormDistinct_2, powEqMul_7 hNormNeNormNeZeroIff_2]
      rw [hNUImpl, le_div_iff₀ hJ0Aux]
      have hkeyAux : ((d : ℝ) * (γ' + E * (varLocalHeight SubringSubtypeCond / J)) + 1 / k') * J =
          d * γ' * J + d * E * varLocalHeight SubringSubtypeCond + J / k' := by
        field_simp
      rw [hkeyAux]
      have h1 : (d : ℝ) * E * varLocalHeight SubringSubtypeCond ≤ d * E * (varLocalHeight D + 2 * d * logDiscr F) :=
        mul_le_mul_of_nonneg_left hBGt_2 (by positivity)
      have h2 : (E : ℝ) * (d * (varLocalHeight D - 2 * d * logDiscr F)) ≤ E * intHt (Algebra.norm ℤ SubringSubtypeCond) :=
        mul_le_mul_of_nonneg_left hBGt (by positivity)
      have h3 : (d : ℝ) ^ 2 * E * logDiscr F ≤ d ^ 2 * E * (ρ * J) :=
        mul_le_mul_of_nonneg_left hptAux.discr (by positivity)
      have h4 : ρ * (8 * E * d ^ 2 + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hEqAux_46
      have h5 : 8 * E * (d : ℝ) ^ 2 * ρ * J ≤ J := by
        have := mul_le_mul_of_nonneg_right h4 hJ0Aux.le
        linarith [mul_nonneg kAux.le hJ0Aux.le]
      have h6Aux : J / k' ≤ J / 2 := div_le_div_of_nonneg_left hJ0Aux.le (by norm_num) hPowBound_99
      linarith
    · have hjd : j < d := by omega
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, hMulEqMulLeOfLeOneLeft]
      have hGj : Γ j ≤ ∑ i ∈ Finset.range d, Γ i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hjd)
      refine ⟨by omega, by
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range (j + 1)) => htermA i
        have : 0 ≤ (c₀ : ℝ) * T := by positivity
        linarith, ?_⟩
      change _ ≤ (Γ j : ℝ) * (intHt (Algebra.norm ℤ (w : 𝓞 F)) / J)
      have hNormEqLog : intHt (Algebra.norm ℤ (w : 𝓞 F)) = d * Real.log w := by
        rw [cplx7, powEqMul_7 (by exact_mod_cast (by omega : w ≠ 0)), intHt]
        push_cast
        rw [abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hw1)]
      rw [hNormEqLog, Finset.sum_range_succ, hInrEqLog]
      simp only [hInrEqLog] at htermA
      have hsum : ∑ i ∈ Finset.range j, ((a' + Γ i) * s + Γ i * (d - 1) * (Real.log w / J)) ≤
          j * ((a' : ℝ) * W₀) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) := by
        refine (Finset.sum_le_sum (g := fun i => (a' : ℝ) * W₀ + W₀ * d * Γ i)
          fun i _ => ?_).trans_eq (by rw [Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum])
        have h1 : ((a' : ℝ) + Γ i) * s ≤ (a' + Γ i) * W₀ :=
          mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (by positivity)
        have h2 : (Γ i : ℝ) * (d - 1) * (Real.log w / J) ≤ Γ i * (d - 1) * W₀ :=
          mul_le_mul_of_nonneg_left hLogEqDivLeIff (mul_nonneg (by positivity) (by linarith))
        linarith
      have hG' := hΓ j
      have supportCoeff_37 : (A : ℝ) = c₀ * T + 1 + a' * W₀ + d * a' * W₀ := by rw [hA]; push_cast; ring
      rw [supportCoeff_37] at hG'
      have h3 : (j : ℝ) * (a' * W₀) ≤ d * (a' * W₀) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hjd.le) (by positivity)
      have h4 : (a' : ℝ) * s ≤ a' * W₀ :=
        mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (by positivity)
      have h5 : 1 / (k' : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hMulEqLog_3 : (Γ j : ℝ) * s = Γ j * (Real.log w / J) - r / 4 * Γ j := by rw [hs]; ring
      have h6Aux : (Γ j : ℝ) * (d * Real.log w / J) = Γ j * d * (Real.log w / J) := by ring
      linarith only [hsum, hG', h3, h4, h5, hMulEqLog_3, h6Aux]
  obtain ⟨p, hp, adjoinRootRingEquiv, hPDvdM, hkp, hnorm, hvan⟩ := hCardEqBy_6 F hd J inlEqPow rr
    (fun j => .inr (.inl (if j = 0 then 2 else 3))) (fun j => if j = 0 then 1 else Γ (j - 1)) realAux_74
    inrInl_57 M' (hptAux.discr.trans (mul_le_mul_of_nonneg_right (hWideBound.trans (div_le_self hValuePos_38.le
      (by linarith [(Nat.cast_nonneg N₂ : (0 : ℝ) ≤ N₂)]))) hJ0Aux.le))
    (by
      rintro (l | x)
      · exact ⟨(hptAux.size l).1, (hptAux.size l).2.trans (by exact_mod_cast hMulEqMulEqOneComm)⟩
      · refine ⟨le_of_eq (by simp only [hInlEqBy, Sum.elim_inr]; field_simp), ?_⟩
        exact (hByEq_135 (.inr x)).2.trans (by exact_mod_cast (by omega : T ≤ k')))
    hDenBound hSumBound_3 hValueNonneg_63 hNormEqBy_4
  have := hp
  have wittVector_115 : ∀ i, WittVector.constantCoeff (adjoinRootRingEquiv i P) ≠ 0 := by
    intro i h
    apply hPDvdM
    have h1 : WittVector.constantCoeff (∏ j, adjoinRootRingEquiv j P) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h
    rw [hnorm P, map_intCast] at h1
    exact dvd_mul_of_dvd_right ((CharP.intCast_eq_zero_iff (ResGeo.PFC p) p _).mp h1) M
  have hcc : ∀ i, WittVector.constantCoeff (adjoinRootRingEquiv i D) ≠ 0 := fun i => by
    have := wittVector_115 i
    rw [hP, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at this
    exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul this))
  have heval : ∀ i, eval (fun l => adjoinRootRingEquiv i (z (.inl l))) (specialize (adjoinRootRingEquiv i ∘ c) den) = adjoinRootRingEquiv i D :=
    fun i => by
      rw [evalEqDerivation_3, hD, wittVectorEqDerivation]
      rfl
  have hProdEqDerivation : ∀ i, aevalEqInl p (ResGeo.PFC p) n (β := β) (specialize (adjoinRootRingEquiv i ∘ c) den) ≠ 0 := by
    intro i h0
    have h1 := denInlGt (K := ResGeo.PFC p) (S := ResGeo.PFC p) hn
      (specialize (adjoinRootRingEquiv i ∘ c) den) (fun l => adjoinRootRingEquiv i (z l))
    rw [h0, map_zero] at h1
    have h2 : mvPolyWittVector p (ResGeo.PFC p) ((fun l => adjoinRootRingEquiv i (z l)) ∘ Sum.inl)
        (specialize (adjoinRootRingEquiv i ∘ c) den) = adjoinRootRingEquiv i D := by
      rw [← heval i]
      simp only [mvPolyWittVector, coe_eval₂Hom, Algebra.algebraMap_self, WittVector.map_id]
      rfl
    rw [h2] at h1
    exact hcc i (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h1.symm)
  have hAevalEq_25 := hvan
  have hfunAux : (fun q : (β ⊕ Bool ⊕ (DegreeCarrier_2 σ κ) ×
      (DegreeCarrier_2 σ κ)) × Fin d =>
      eval₂ ((WittVector.map C).comp (adjoinRootRingEquiv q.2))
        (fun l => aevalId p (fun _ : ArithCarrier_2 α β (DegreeCarrier_2 σ κ) × Fin d => n)
          (ResGeo.PFC p) (l, q.2)) (rr q.1)) =
      fun q => eval₂ (WittVector.map C)
        (fun l => aevalId p (fun _ : ArithCarrier_2 α β (DegreeCarrier_2 σ κ) × Fin d => n)
          (ResGeo.PFC p) (l, q.2))
        (mvPolyAux_28 (specialize (adjoinRootRingEquiv q.2 ∘ c) den) (fun l => specialize (adjoinRootRingEquiv q.2 ∘ c) (num l))
          e u a E Subtype.val q.1) := by
    funext q
    rw [← eval₂_map, hrrAux, mvPolyInductionOnEq, mvPolyEq_36]
  rw [hfunAux] at hAevalEq_25
  obtain ⟨i, hi⟩ := hc₀ Γ k' (by omega) p (ResGeo.PFC p) α β σ (DegreeCarrier_2 σ κ)
    (fun i => specialize (adjoinRootRingEquiv i ∘ c) den) (fun i l => specialize (adjoinRootRingEquiv i ∘ c) (num l)) e u
    Subtype.val realAux_74 γ' T s inrInl_57 (fun i => hBoundDen _ _) Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩) hByEq_135
    (fun b i => by
      change varLocalHeight (mm b i) / J ≤ s
      rw [div_le_iff₀ hJ0Aux, hs, sub_mul, div_mul_cancel₀ _ hJ0Aux.ne']
      linarith [hmm b i])
    (fun i => hK p (by omega) (fun h => hPDvdM (dvd_mul_of_dvd_left h _)) (adjoinRootRingEquiv i) (hProdEqDerivation i))
    (le_of_eq (by rw [hMulEqMulLeOfLeOneLeft]; simp))
    (fun j hj => le_of_eq (by rw [hMulEqMulLeOfLeOneLeft]; simp))
    (fun q => adjoinRootRingEquiv q.2 (inlEqPow q.1)) hAevalEq_25
  have hdet' : (Matrix.of fun b j => adjoinRootRingEquiv i (inlEqPow (.inr (.inr (.inr (b, j, true)))))).det =
      adjoinRootRingEquiv i (Matrix.of mm).det := by
    rw [RingHom.map_det]
    rfl
  have hprodA : adjoinRootRingEquiv i SubringSubtypeCond * eval (fun l => adjoinRootRingEquiv i (z (.inl l))) (specialize (adjoinRootRingEquiv i ∘ c) den) *
      adjoinRootRingEquiv i (w : 𝓞 F) * (Matrix.of fun b j => adjoinRootRingEquiv i (inlEqPow (.inr (.inr (.inr (b, j, true)))))).det =
      adjoinRootRingEquiv i P := by
    rw [heval, hdet', hP]
    simp only [map_mul]
  exact wittVector_115 i (by rw [← hprodA]; exact hi)
end Arithmetic.V.SubIffFam
end
end

/- P.M17957 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF.PPM.WCP MvPolynomial Finset Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.V.DegreeOneTransfer.PrimeCharPCond
  Arithmetic.V.EffectiveForm.MatFld
/-- 以 (d + a + c + ∑ i, Γ i + 2) ^ 4 作为左端的上界。 -/ private theorem sumBound_126 (d a c : ℕ) (Γ : Fin d → ℕ) :
    (1 + 4 * ∑ i, (a + Γ i + d * Γ i)) * c ≤ (d + a + c + ∑ i, Γ i + 2) ^ 4 := by
  have hS : ∑ i, (a + Γ i + d * Γ i) = d * a + (d + 1) * ∑ i, Γ i := by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
    ring
  rw [hS]
  generalize ∑ i, Γ i = s
  obtain ⟨b, hb⟩ : ∃ b, b = d + a + c + s := ⟨_, rfl⟩
  rw [← hb]
  calc (1 + 4 * (d * a + (d + 1) * s)) * c ≤ (1 + 4 * (b * b + (b + 1) * b)) * b := by
        gcongr <;> omega
    _ ≤ (b + 2) ^ 4 := by
      have h4 : (1 + 4 * (b * b + (b + 1) * b)) * b + (b ^ 4 + 20 * b ^ 2 + 31 * b + 16) =
          (b + 2) ^ 4 := by ring
      omega
/-- 证明条件 PrimeSubmodCond_7。 -/ theorem powGt_21 : PrimeSubmodCond_7 fun b => (b + 2) ^ 4 := by
  intro d a c Γ
  refine ⟨(1 + 4 * ∑ i : Fin d, (a + Γ i + d * Γ i)) * c, sumBound_126 d a c Γ, ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg hallAux F j
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i : Fin d, (a + Γ i + d * Γ i) := ⟨_, rfl⟩
  rw [← hS]
  show F ((j : ℕ) + 1) ∈ _ ∧ F ((j : ℕ) + 1) ∈ _
  have u : ∀ y : MatCoeffCarrier K n ι, y ∈ smDep p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ smDep p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Fin d → MatCoeffCarrier K n ι, B = fun (j' : ℕ) (i : Fin d) =>
      if (i : ℕ) < j' then ℓ i ^ (a + Γ i) * ∏ i' ∈ univ.erase i, w i' ^ Γ i else h i ^ a :=
    ⟨_, rfl⟩
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun j' => by subst hB; rfl
  have hUnivEq_5 : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, Γ i * 1 ≤ d * Γ i := fun i => by
    calc ∑ _i' ∈ univ.erase i, Γ i * 1 ≤ ∑ _i' : Fin d, Γ i * 1 :=
          sum_le_sum_of_subset (erase_subset _ _)
      _ = d * Γ i := by simp
  have hWmem : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ Γ i ∈
      smDep p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, Γ i * 1) * c : ℕ) : ℝ) := fun i =>
    prodMemSubmodDep_4 _ (fun i' => w i' ^ Γ i) (fun _ => Γ i * 1)
      fun i' _ => powMemSubmodDep_3 (u _ (hallAux i').2.2.2.1) (Γ i)
  have hfac : ∀ (j' : ℕ) (i : Fin d),
      B j' i ∈ smDep p (fun _ : ι => n) K 1 (((a + Γ i + d * Γ i) * c : ℕ) : ℝ) := by
    intro j' i
    rw [hB]
    dsimp only
    split_ifs
    · exact qMemSubmodDep_8
        (mulMemSubmodDep_3 (powMemSubmodDep_3 (u _ (hallAux i).2.1) (a + Γ i)) (hWmem i))
        (Nat.add_le_add (Nat.mul_one _).le (hUnivEq_5 i))
    · exact qMemSubmodDep_8 (powMemSubmodDep_3 (u _ (hallAux i).1) a)
        (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.mul_one a).le))
  have he : ∀ i : Fin d, a + Γ i + d * Γ i ≤ S := fun i => by
    rw [hS]
    exact single_le_sum (f := fun i => a + Γ i + d * Γ i) (fun _ _ => Nat.zero_le _)
      (mem_univ i)
  have triMapIntCastEq : ∑ i ∈ univ.erase j, (a + Γ i + d * Γ i) ≤ S := by
    rw [hS]; exact sum_le_sum_of_subset (erase_subset _ _)
  have hSubmodDepEq : ∀ j' : ℕ, F j' ∈ smDep p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) :=
    fun j' => by
    rw [hF, hS]
    exact mulMemSubmodDep_3 (u _ hg) (prodMemSubmodDep_4 univ _ _ fun i _ => hfac j' i)
  refine ⟨qMemSubmodDep_8 (hSubmodDepEq _) (by omega), ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = a + Γ j := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∏ i' ∈ univ.erase j, w i' ^ Γ j := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = g * ∏ i ∈ univ.erase j, B j i := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = t j * h j + w j * v j := ⟨_, rfl⟩
  have hBj : B j j = h j ^ a := by rw [hB]; simp
  have hAddEqPow_4 : B (j + 1) j = ℓ j ^ N * W := by rw [hB, hN, hW]; simp
  have hBDistinct : ∀ i ∈ univ.erase j, B (j + 1) i = B j i := by
    intro i hi
    have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne (ne_of_mem_erase hi)
    rw [hB]
    dsimp only
    split_ifs <;> first | rfl | (exfalso; omega)
  have subfieldAux_128 : F j = R * h j ^ a := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hBj, hR]; ring
  have hAddEqPow_3 : F ((j : ℕ) + 1) = R * (ℓ j ^ N * W) := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hAddEqPow_4, hR, prod_congr rfl hBDistinct]; ring
  have hProdEqPow : (∏ i, w i) ^ Γ j = w j ^ Γ j * W := by
    rw [hW, ← prod_pow, mul_prod_erase univ (fun i => w i ^ Γ j) (mem_univ j)]
  have hNsmulMem : R ∈ smDep p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := by
    rw [hR]
    exact qMemSubmodDep_8
      (mulMemSubmodDep_3 (u _ hg) (prodMemSubmodDep_4 _ _ _ fun i _ => hfac j i)) (by omega)
  have maximalIdealVal_2 : W ∈ smDep p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) := by
    rw [hW]
    exact qMemSubmodDep_8 (hWmem j) ((hUnivEq_5 j).trans (le_trans (Nat.le_add_left _ _) (he j)))
  have hxm : x ∈ smDep p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := by
    rw [hx]
    exact Submodule.add_mem _ (mulMemSubmodDep_3 (u _ (hallAux j).2.2.1) (u _ (hallAux j).1))
      (mulMemSubmodDep_3 (u _ (hallAux j).2.2.2.1) (u _ (hallAux j).2.2.2.2.1))
  have hNS : N ≤ S := by rw [hN]; exact le_trans (Nat.le_add_right _ _) (he j)
  set T := Submodule.span K {(∏ i, w i) ^ Γ j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have hPtSmBd : (∏ i, w i) ^ Γ j ∈ T :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have adicAbvAux : ℓ j - x ∈ T :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (hx ▸ (hallAux j).2.2.2.2.2))
  have eReal_10 : R * h j ^ a ∈ T := by
    rw [← subfieldAux_128]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hgeom := geom_sum₂_mul (ℓ j) x N
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [hAddEqPow_3]; linear_combination (-(R * W)) * hgeom
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul adicAbvAux ?_) ?_
  · have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        smDep p (fun _ : ι => n) K 1 (((2 * N) * c : ℕ) : ℝ) := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have hiN := mem_range.1 hi
      exact qMemSubmodDep_8
        (mulMemSubmodDep_3 (powMemSubmodDep_3 (u _ (hallAux j).2.1) i) (powMemSubmodDep_3 hxm _))
        (by omega)
    exact qMemSubmodDep_8 (mulMemSubmodDep_3 (mulMemSubmodDep_3 hNsmulMem maximalIdealVal_2) hsum) (by omega)
  · rw [hx, add_pow, mul_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [show R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m) *
        ((N.choose m : ℕ) : MatCoeffCarrier K n ι)) =
        N.choose m • (R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m))) by
        rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    have hwv : w j * v j ∈ smDep p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
      mulMemSubmodDep_3 (u _ (hallAux j).2.2.2.1) (u _ (hallAux j).2.2.2.2.1)
    by_cases ham : a ≤ m
    · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
      rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
        (R * h j ^ a) * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
      refine Submodule.mul_mem_mul eReal_10 ?_
      exact qMemSubmodDep_8 (mulMemSubmodDep_3 (mulMemSubmodDep_3 (mulMemSubmodDep_3 maximalIdealVal_2
        (powMemSubmodDep_3 (u _ (hallAux j).2.2.1) _)) (powMemSubmodDep_3 (u _ (hallAux j).1) r))
        (powMemSubmodDep_3 hwv _)) (by omega)
    · obtain ⟨s, hs⟩ : ∃ s, N - m = Γ j + s := ⟨a - m, by omega⟩
      rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (Γ j + s)) =
        (w j ^ Γ j * W) * (R * (t j * h j) ^ m * w j ^ s * v j ^ (Γ j + s)) by ring, ← hProdEqPow]
      refine Submodule.mul_mem_mul hPtSmBd ?_
      have intermediateFieldAdjoin_53 : t j * h j ∈ smDep p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
        mulMemSubmodDep_3 (u _ (hallAux j).2.2.1) (u _ (hallAux j).1)
      exact qMemSubmodDep_8 (mulMemSubmodDep_3 (mulMemSubmodDep_3 (mulMemSubmodDep_3 hNsmulMem
        (powMemSubmodDep_3 intermediateFieldAdjoin_53 m)) (powMemSubmodDep_3 (u _ (hallAux j).2.2.2.1) s))
        (powMemSubmodDep_3 (u _ (hallAux j).2.2.2.2.1) _)) (by omega)
/-- 证明 (b + 2) ^ e ≤ arithmeticAux A b。 -/ private theorem powBoundAux_234 (A b e : ℕ) (he : e ≤ 100) : (b + 2) ^ e ≤ arithmeticAux A b := by
  unfold arithmeticAux
  have hmarkedImpl : 100 ≤ (A + 10) ^ 2 := by
    simpa using Nat.pow_le_pow_left (show 10 ≤ A + 10 by omega) 2
  calc (b + 2) ^ e ≤ (A + b + 2) ^ e := Nat.pow_le_pow_left (by omega) e
    _ ≤ (A + b + 2) ^ (A + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (he.trans hmarkedImpl)
/-- 证明 (b + 2) ^ e ≤ G' b。 -/ private theorem powBoundAux_96 {A : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases A G G') (b e : ℕ) (he : e ≤ 100) :
    (b + 2) ^ e ≤ G' b := by
  obtain ⟨⟨hmono, hcastAux⟩, hitAux⟩ := h
  have hb : b ≤ G b := by
    have := (powBoundAux_234 A b 1 (by norm_num)).trans (hcastAux b)
    rw [pow_one] at this
    omega
  calc (b + 2) ^ e ≤ G^[1] b := (powBoundAux_234 A b e he).trans (hcastAux b)
    _ ≤ G^[9] b := hmono.monotone_iterate_of_le_map hb (by norm_num)
    _ ≤ G' b := hitAux b
/-- 估计 d * (E + E * N + κ * a') 的上界。 -/ theorem addBound_197 {A : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases A G G')
    (d N n k a a' κ E : ℕ) :
    d * (E + E * N + κ * a') ≤ G' (d + N + n + k + a + a' + κ + E) := by
  set S := d + N + n + k + a + a' + κ + E
  refine le_trans ?_ (powBoundAux_96 h S 5 (by norm_num))
  have hd : d ≤ S + 2 := by omega
  have hN : N ≤ S + 2 := by omega
  have hκ : κ ≤ S + 2 := by omega
  have ha' : a' ≤ S + 2 := by omega
  have hE : E ≤ S + 2 := by omega
  calc d * (E + E * N + κ * a')
      ≤ (S + 2) * ((S + 2) + (S + 2) * (S + 2) + (S + 2) * (S + 2)) := by gcongr
    _ ≤ (S + 2) ^ 5 := by ring_nf; omega
/-- 证明给定的维特向量界。 -/ theorem addBound_139 {A : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases A G G')
    (d N n k a a' κ E s primeWittVector : ℕ) (hAddBound_22 : primeWittVector ≤ (d + a' + (d * (E + E * N) + κ + 1) + s + 2) ^ 4) :
    1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
      d * (k + (E * N + κ * a' + k) + E) + primeWittVector ≤ G' (d + N + n + k + a + a' + κ + E + s) := by
  set T := d + N + n + k + a + a' + κ + E + s
  refine le_trans ?_ (powBoundAux_96 h T 21 (by norm_num))
  have hd : d ≤ T + 2 := by omega
  have hN : N ≤ T + 2 := by omega
  have hn : n ≤ T + 2 := by omega
  have hk : k ≤ T + 2 := by omega
  have ha : a ≤ T + 2 := by omega
  have ha' : a' ≤ T + 2 := by omega
  have hκ : κ ≤ T + 2 := by omega
  have hE : E ≤ T + 2 := by omega
  have hs : s ≤ T + 2 := by omega
  have hY : d + a' + (d * (E + E * N) + κ + 1) + s + 2 ≤ 4 * (T + 2) ^ 3 := by
    calc d + a' + (d * (E + E * N) + κ + 1) + s + 2
        ≤ (T + 2) + (T + 2) + ((T + 2) * ((T + 2) + (T + 2) * (T + 2)) + (T + 2) + 1) +
          (T + 2) + 2 := by gcongr
      _ ≤ 4 * (T + 2) ^ 3 := by ring_nf; omega
  have hPowEqPowLePowLeft_5 : primeWittVector ≤ (4 * (T + 2) ^ 3) ^ 4 := hAddBound_22.trans (Nat.pow_le_pow_left hY 4)
  have hrestA : 1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
      d * (k + (E * N + κ * a' + k) + E) ≤ 25 * (T + 2) ^ 3 := by
    calc 1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
          d * (k + (E * N + κ * a' + k) + E)
        ≤ 1 + (T + 2) * ((T + 2) + (T + 2)) + (2 * (T + 2) * ((T + 2) + 1) + (T + 2) + (T + 2) +
          (T + 2) + (T + 2) * ((T + 2) + (T + 2) + 1)) + (T + 2) * ((T + 2) +
          ((T + 2) * (T + 2) + (T + 2) * (T + 2) + (T + 2)) + (T + 2)) := by gcongr
      _ ≤ 25 * (T + 2) ^ 3 := by ring_nf; omega
  obtain ⟨B, hB⟩ : ∃ B, B = T + 2 := ⟨_, rfl⟩
  rw [← hB] at hPowEqPowLePowLeft_5 hrestA ⊢
  have hB2 : 2 ≤ B := by omega
  have h3 : B ^ 3 ≤ B ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h9Aux : 2 ^ 9 ≤ B ^ 9 := Nat.pow_le_pow_left hB2 9
  calc _ ≤ (4 * B ^ 3) ^ 4 + 25 * B ^ 3 := by omega
    _ = 256 * B ^ 12 + 25 * B ^ 3 := by ring
    _ ≤ 2 ^ 9 * B ^ 12 := by norm_num; omega
    _ ≤ B ^ 9 * B ^ 12 := Nat.mul_le_mul_right _ h9Aux
    _ = B ^ 21 := by ring
end Arithmetic.V.SubIffFam
end
end

/- P.M30395 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.V.EffectiveForm.MatFld
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.submoduleMatrix.IntegerPointTransfer Arithmetic.V.DegreeOneTransfer
  Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory Arithmetic.V.EffectiveForm.MatFld.RelationsRenameRenameTheory
/-- 证明条件 PrimeDenCond G。 -/ private theorem hkArith {G : ℕ → ℕ}
    (hc : ∀ d N n k a a' κ E : ℕ, d * (E + E * N + κ * a') ≤ G (d + N + n + k + a + a' + κ + E))
    (hdegAux : ∀ d N n k a a' κ E s primeWittVector : ℕ,
      primeWittVector ≤ (d + a' + (d * (E + E * N) + κ + 1) + s + 2) ^ 4 →
      1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
        d * (k + (E * N + κ * a' + k) + E) + primeWittVector ≤ G (d + N + n + k + a + a' + κ + E + s)) :
    PrimeDenCond G := by
  intro d N n k a a' κ E hn
  refine ⟨d * (E + E * N + κ * a'), hc d N n k a a' κ E, fun Γ k' hk' => ?_⟩
  obtain ⟨primeWittVector, hAddBound_22, hD⟩ :=
    Arithmetic.V.SubIffFam.powGt_21 d a' (d * (E + E * N) + κ + 1) (fun i => Γ i)
  rw [Fin.sum_univ_eq_sum_range (fun j => Γ j) d] at hAddBound_22
  have hk₀ := (hdegAux d N n k a a' κ E _ primeWittVector hAddBound_22).trans hk'
  clear hk'
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro p _ K α β σ μ _ _ _ _ _ _ den num e u mon τ γ' t s γ hden hmonAux hsurj hτ hsmImpl hkill hValueNonneg_24 hγ
    x hx
  obtain ⟨-, -, -, overAux_24, -⟩ := Arithmetic.V.arithmeticSubmodMatrix p K (m + 1)
  have hk1Aux : 1 ≤ k' := by omega
  have hkkImpl : k ≤ k' := by omega
  have hAddBound_22 : (primeWittVector : ℝ) ≤ k' := by exact_mod_cast (show primeWittVector ≤ k' by omega)
  have hA1 : (d : ℝ) * (E + k) ≤ k' := by exact_mod_cast (show d * (E + k) ≤ k' by omega)
  have hA2 : (2 * E * (N + 1) + a + k + E + d * (E + k + 1) : ℝ) ≤ k' := by
    exact_mod_cast (show 2 * E * (N + 1) + a + k + E + d * (E + k + 1) ≤ k' by omega)
  have hA3 : (d * (k + (E * N + κ * a' + k) + E) + primeWittVector : ℝ) ≤ k' := by
    exact_mod_cast (show d * (k + (E * N + κ * a' + k) + E) + primeWittVector ≤ k' by omega)
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hValueNonneg_22 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hSubtypeDistinct : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  have inl57 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  have ht0Aux : 0 ≤ t := (inl57 (.inr (.inl 0))).trans (hτ _).2
  have hs₀ : (0 : ℝ) ≤ d * (k + (E * N + κ * a' + k) + E) := by positivity
  unfold SubmodDenCond at hkill
  choose 𝒳 formHkill depAux_149 hloc form hMatrixEq_20 formHkill_3 formHkill_2 using hkill
  set τ' := fun q : ArithCarrier_2 α β μ × Fin d => τ q.1 with hτ'
  set U : ℕ → Unit → psIdl K (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) := fun j _ =>
    (∏ i, grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K
        (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
      (if j = 0 then 1 else Γ (j - 1)) with hU
  set subringAux_13 := sm15 p K (m + 1) k' (mvPolyAux_153 p K (m + 1) den num e u a E mon) with hLogBound
  set Z := fun j => null p K (m + 1) k' (mvPolyAux_153 p K (m + 1) den num e u a E mon) τ' γ U j with hZImpl
  have hx' : ∀ Q ∈ Z (d + 1), ev K (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) x Q = 0 := hx
  set MatrixAevalIffCond := fun i : Fin d => grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 1), i)) with hBaseMembership
  set subringAux_16 := fun i : Fin d => grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 0), i)) with insertOnePoint
  set IsUltrametricDistFderivEq := fun i : Fin d => grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 2), i)) with hUbImpl
  set sm29 := fun i : Fin d => grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 3), i)) with hsizeAux_2
  set ub := fun i : Fin d => grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K
      (X (.inl (.inl u), i)) with hubAux
  set IsIntegralIsIntegralAlgebraMap := fun i : Fin d => grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K
    (rename (fun l => inlAux_7 (μ := μ) i (Sum.inl l)) (map (wittVector_25 K m) (den i))) with renameInl_12
  set CoeffWeightedHomogComponent := fun i : Fin d => grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K
    (rename (fun s => inlAux_7 (μ := μ) i (Sum.inl (e s))) (form i)) with renameInl_11
  set P := fun i : Fin d => pull p K (m + 1) (inlAux_7 (μ := μ) (α := α) (β := β) i) with hP
  set V := fun i : Fin d => (𝒳 i).map (P i).toLinearMap with hV
  have hU0Aux : U 0 () = ∏ i, IsUltrametricDistFderivEq i := by simp only [hU, hUbImpl, ↓reduceIte, pow_one]
  have hUs : ∀ j, U (j + 1) () = (∏ i, sm29 i) ^ Γ j := fun j => by
    simp only [hU, hsizeAux_2, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hX1 : ∀ (l : ArithCarrier_2 α β μ) (i : Fin d),
      grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K (X (l, i)) ∈ smDep p _ K 1 1 :=
    fun l i => depMembership_4 m 1 (l, i) zero_le_one
  have hArithCarrier : ∀ (l : ArithCarrier_2 α β μ) (i : Fin d),
      grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K (X (l, i)) ∈ smDep p _ K τ' (τ l) :=
    fun l i => depMembership_4 m τ' (l, i) (inl57 l)
  have hSubmodDepEq_5 : ∀ i, IsIntegralIsIntegralAlgebraMap i ∈ smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K 1 N := fun i => by
    refine depBound_5 ?_ (grpOverMemSubmodDep_2 m
      (rename (fun l => inlAux_7 (μ := μ) i (Sum.inl l)) (map (wittVector_25 K m) (den i))) 1 1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le (fun l => inlAux_7 (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((mvPolyLeTotalDegree (wittVector_25 K m) (den i)).trans (hden i))
    rw [one_mul]
    exact_mod_cast h1
  have hSubmodDepEq_4 : ∀ i, IsIntegralIsIntegralAlgebraMap i ∈ smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K τ' (t * N) :=
      fun i => by
    refine depBound_5 ?_ (grpOverMemSubmodDep_2 m
      (rename (fun l => inlAux_7 (μ := μ) i (Sum.inl l)) (map (wittVector_25 K m) (den i))) τ' t ht0Aux fun l
          _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le (fun l => inlAux_7 (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((mvPolyLeTotalDegree (wittVector_25 K m) (den i)).trans (hden i))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) ht0Aux
  have hSubmodDepEq_6 : ∀ i, CoeffWeightedHomogComponent i ∈ smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K 1 κ := fun i => by
    refine depBound_5 ?_ (grpOverMemSubmodDep_2 m
      (rename (fun s => inlAux_7 (μ := μ) i (Sum.inl (e s))) (form i)) 1 1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le (fun s => inlAux_7 (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (formHkill_3 i).totalDegree_le
    rw [one_mul]
    exact_mod_cast h1
  have hSubmodDepEq_8 : ∀ i, CoeffWeightedHomogComponent i ∈ smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K τ' (t * κ) :=
      fun i => by
    refine depBound_5 ?_ (grpOverMemSubmodDep_2 m
      (rename (fun s => inlAux_7 (μ := μ) i (Sum.inl (e s))) (form i)) τ' t ht0Aux fun l _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le (fun s => inlAux_7 (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (formHkill_3 i).totalDegree_le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) ht0Aux
  have hR1 : ∀ i, MatrixAevalIffCond i - subringAux_16 i * IsIntegralIsIntegralAlgebraMap i ∈ subringAux_13 := fun i => grpOverGtInr_2 den num e u a E mon m k' hk1Aux i
  have hR2Impl : ∀ i, IsUltrametricDistFderivEq i - ub i ^ a * MatrixAevalIffCond i ^ E ∈ subringAux_13 :=
    fun i => grpOverMemSubmod_3 den num e u a E mon m k' hk1Aux i
  have hPdeg : ∀ i (ω : ArithCarrier_2 α β μ × Fin d → ℝ) (c : ℝ) A,
      A ∈ smDep p (fun _ : α ⊕ β => m + 1) K (ω ∘ inlAux_7 (μ := μ) i) c →
        P i A ∈ smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K ω c :=
    fun i => (overAux_24 (inlAux_7 i) (injectiveInl i)).1
  have hSubfieldEq_7 : ∀ i,
      (sm15 p K (m + 1) k (rel p K (m + 1) (den i) (num i))).map (P i).toLinearMap ≤ subringAux_13 :=
    fun i => (Submodule.map_mono (Arithmetic.submoduleMatrix.IntegerPointTransfer.unfoldSubmodLe hkkImpl _)).trans
      (submodRel den num e u a E mon (m + 1) k' overAux_24 i)
  have hMvPolyEq_4 : ∀ i (M : Submodule K (psIdl K fun _ : α ⊕ β => m + 1)) (c : ℝ) A,
      A ∈ M * smDep p (fun _ : α ⊕ β => m + 1) K 1 c →
        P i A ∈
          M.map (P i).toLinearMap * smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K 1 c := by
    intro i M c A hA
    have h1 := Submodule.mem_map_of_mem (f := (P i).toLinearMap) hA
    rw [Submodule.map_mul] at h1
    exact mul_le_mul' le_rfl
        (Submodule.map_le_iff_le_comap.2 fun B hB => Submodule.mem_comap.2 (hPdeg i 1 c B hB)) h1
  have hDenEq_6 : ∀ i, P i (aevalEqInl p K (m + 1) (β := β) (den i)) = IsIntegralIsIntegralAlgebraMap i := fun i => by
    rw [denGrpOver]
    exact pullInl_2 (m + 1) overAux_24 i Sum.inl _
  have hAsIdealIff : ∀ i, P i (aevalEqInl_2 p K (m + 1) (β := β) u) = ub i := fun i => by
    rw [grpOverInl, ← rename_X (R := K) (Sum.inl : α → α ⊕ β) u]
    exact (pullInl_2 (m + 1) overAux_24 i Sum.inl (X u)).trans (by rw [rename_X]; try rfl)
  have houseAux_7 : ∀ i, P i (grpOver p _ K (rename (fun s => Sum.inl (e s)) (form i))) = CoeffWeightedHomogComponent i :=
    fun i => pullInl_2 (m + 1) overAux_24 i _ _
  have hVLeK : ∀ i, V i ≤ smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K 1 k :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i 1 k Q (formHkill i hQ))
  have hSubmodDepEq_7 : ∀ i, V i ≤ smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K τ' γ' :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i τ' γ' Q (depAux_149 i hQ))
  have hArithCarrierGtAdd : ∀ q : Fin d → psIdl K (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1), (∀ i, q i ∈ V i) →
      ∏ i, MatrixAevalIffCond i ^ E * q i ∈ Z 1 := by
    intro q hq
    have hEquivEq_2 : ∀ i, q i ∈ smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K 1 k :=
      fun i => hVLeK i (hq i)
    have hrep : ∀ i, ∃ B, B ∈ smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K 1 k ∧
        MatrixAevalIffCond i ^ E * q i - IsUltrametricDistFderivEq i * B ∈ subringAux_13 * smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K 1
          (2 * E * (N + 1) + a + k + E) := by
      intro i
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      have hMulEqHq : P i Q = q i := hQq
      obtain ⟨B, hB, hMon_4⟩ := hloc i Q hQ
      have logHt8 : P i B ∈ smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K 1 k := hPdeg i 1 k B hB
      refine ⟨P i B, logHt8, ?_⟩
      have hrel : IsIntegralIsIntegralAlgebraMap i ^ E * (q i - ub i ^ a * P i B) ∈ subringAux_13 * smDep p
          (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K 1 k := by
        have h1 := hMvPolyEq_4 i _ k _ hMon_4
        simp only [map_mul, map_pow, map_sub] at h1
        rw [hDenEq_6, hAsIdealIff, hMulEqHq] at h1
        exact mul_le_mul' (hSubfieldEq_7 i) le_rfl h1
      have hx1 : MatrixAevalIffCond i ∈ smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K 1 (N + 1) :=
        depBound_5 (by linarith) (hX1 _ i)
      have hy1 : subringAux_16 i * IsIntegralIsIntegralAlgebraMap i ∈ smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K 1 (N + 1) :=
        depBound_5 (by linarith) (mulDep (hX1 _ i) (hSubmodDepEq_5 i))
      have hpowA := powMemDep_3 (M := subringAux_13) (by positivity) hx1 hy1 (hR1 i) E
      have hdiff : q i - ub i ^ a * P i B ∈ smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K 1
          (a + k) := by
        refine sub_mem (depBound_5 (by linarith) (hEquivEq_2 i)) ?_
        exact depBound_5 (le_of_eq (by ring)) (mulDep (powDep (hX1 _ i) a) logHt8)
      have e1 : MatrixAevalIffCond i ^ E * q i - IsUltrametricDistFderivEq i * P i B =
          (MatrixAevalIffCond i ^ E - (subringAux_16 i * IsIntegralIsIntegralAlgebraMap i) ^ E) * (q i - ub i ^ a * P i B) +
            (IsIntegralIsIntegralAlgebraMap i ^ E * (q i - ub i ^ a * P i B)) * subringAux_16 i ^ E -
              (IsUltrametricDistFderivEq i - ub i ^ a * MatrixAevalIffCond i ^ E) * P i B := by ring
      have primesAux_23 : (0 : ℝ) ≤ 2 * E * (N + 1) := by positivity
      rw [e1]
      refine sub_mem (add_mem ?_ ?_) ?_
      · exact xMemDep le_rfl (by linarith) (mulMemDep_2 hpowA hdiff)
      · exact xMemDep le_rfl (by linarith) (mulMemDep_2 hrel (powDep (hX1 _ i) E))
      · exact xMemDep le_rfl
          (by linarith) (mulMemDep_2 (xMemDep_2 le_rfl (hR2Impl i)) logHt8)
    choose B hB hSubmodDepMembership using hrep
    have hc0 : (0 : ℝ) ≤ E + k + 1 := by positivity
    have hdiff := depMembership_11 (M := subringAux_13) Finset.univ (fun i => MatrixAevalIffCond i ^ E * q i)
        (fun i => IsUltrametricDistFderivEq i * B i) hc0
      (fun i _ => depBound_5 (by linarith) (mulDep (powDep (hX1 _ i) E) (hEquivEq_2 i)))
      (fun i _ => depBound_5 (by linarith) (mulDep (hX1 _ i) (hB i))) (fun i _ => hSubmodDepMembership i)
    rw [Finset.card_univ, Fintype.card_fin] at hdiff
    have hProdMembership_2 : ∏ i, IsUltrametricDistFderivEq i * B i ∈
        Submodule.span K {∏ i, IsUltrametricDistFderivEq i} * smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K 1
            (d * k) := by
      rw [Finset.prod_mul_distrib]
      refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
      have h1 := prodMemDep Finset.univ B (fun _ => (k : ℝ)) fun i _ => hB i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    refine xMemArith (j := 0) ?_ ?_ ?_
    · have h1 := prodMemDep Finset.univ (fun i => MatrixAevalIffCond i ^ E * q i) (fun _ => (E + k : ℝ))
        fun i _ =>
        depBound_5 (le_of_eq (by ring)) (mulDep (powDep (hX1 _ i) E) (hEquivEq_2 i))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact depBound_5 hA1 h1
    · have h1 := prodMemDep Finset.univ (fun i => MatrixAevalIffCond i ^ E * q i)
        (fun _ => (γ' + E * τ (.inr (.inl 1)) : ℝ)) fun i _ =>
          depBound_5 (le_of_eq (by ring)) (mulDep (powDep (hArithCarrier _ i) E) (hSubmodDepEq_7 i (hq i)))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact depBound_5 hValueNonneg_24 h1
    · intro f
      cases f
      rw [hU0Aux]
      have e2 : ∏ i, MatrixAevalIffCond i ^ E * q i =
          ∏ i, IsUltrametricDistFderivEq i * B i + (∏ i, MatrixAevalIffCond i ^ E * q i - ∏ i, IsUltrametricDistFderivEq i * B i) := by ring
      rw [e2]
      refine add_mem (xMemDep (le_sup_left.trans le_sup_left) ?_ hProdMembership_2)
        (xMemDep (le_sup_right.trans le_sup_left) ?_ hdiff)
      · have : (d : ℝ) * k ≤ d * (E + k) := mul_le_mul_of_nonneg_left (by linarith) hd0Aux
        linarith
      · linarith
  have hztop : ∀ i, IsIntegralIsIntegralAlgebraMap i ^ E * CoeffWeightedHomogComponent i ^ a' ∈
      (V i ⊔ subringAux_13) * smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K 1 k := fun i => by
    have h1 := hMvPolyEq_4 i _ k _ (formHkill_2 i)
    simp only [map_mul, map_pow] at h1
    rw [hDenEq_6, houseAux_7, Submodule.map_sup] at h1
    exact mul_le_mul' (sup_le_sup le_rfl (hSubfieldEq_7 i)) le_rfl h1
  have hInrNonneg_2 : ∏ i, MatrixAevalIffCond i ^ E * (IsIntegralIsIntegralAlgebraMap i ^ E * CoeffWeightedHomogComponent i ^ a') ∈
      (Z 1 ⊔ subringAux_13) * smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K 1
          (d * (k + (E * N + κ * a' + k) + E)) := by
    have hc₁ : (0 : ℝ) ≤ E * N + κ * a' + k := by positivity
    have h1 := prodMemSubmodDep_3 V subringAux_13 (Z 1) (fun i => MatrixAevalIffCond i ^ E) (fun i => IsIntegralIsIntegralAlgebraMap i ^ E * CoeffWeightedHomogComponent i ^ a')
      (c := (k : ℝ)) (c₁ := (E * N + κ * a' + k : ℝ)) (c₂ := (E : ℝ)) hk0Aux hc₁ hE0
      (fun i => (hVLeK i).trans (depBound_5 (by
        have := mul_nonneg hE0 inlInr
        have := mul_nonneg hValueNonneg_22 hSubtypeDistinct
        linarith)))
      (fun i => depBound_5 (le_of_eq (by ring)) (powDep (hX1 _ i) E))
      hArithCarrierGtAdd hztop
      (fun i => depBound_5 (by linarith) (mulDep (powDep (hSubmodDepEq_5 i) E) (powDep (hSubmodDepEq_6 i) a')))
    rw [Fintype.card_fin] at h1
    exact h1
  set g := ∏ i, MatrixAevalIffCond i ^ E * IsIntegralIsIntegralAlgebraMap i ^ E with hg
  set α' := fun (i : Fin d) (j : μ) => (form i).coeff (mon j) with hα'
  set ℓ := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b i, j, true))), i))
            with hℓ
  set tt := fun (b : Fin d → μ) (i : Fin d) =>
    grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inl (b i))), i)) with httAux
  set morGt := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b i, j, false))), i))
            with hvv
  set F' := fun (b : Fin d → μ) (j : ℕ) => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, sm29 i' ^ Γ i else CoeffWeightedHomogComponent i ^ a'
        with hF'
  have hGrpOverEq_7 : ∀ i, CoeffWeightedHomogComponent i = ∑ j, α' i j • grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K
      (rename (fun s => inlAux_7 (μ := μ) i (Sum.inl (e s))) (monomial (mon j) (1 : K))) :=
      fun i => by
    have h1 := congrArg (fun F => grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K
      (rename (fun s => inlAux_7 (μ := μ) i (Sum.inl (e s))) F))
          (hEqCoeff mon hmonAux hsurj (formHkill_3 i))
    simp only [map_sum, map_smul] at h1
    exact h1
  have hSubmodEq_34 : ∀ b i, ℓ b i - (tt b i * CoeffWeightedHomogComponent i + sm29 i * morGt b i) ∈ subringAux_13 := fun b i => by
    rw [hGrpOverEq_7 i]
    simp only [hℓ, hvv]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_sub]
    exact Submodule.smul_mem _ _ (grpOverGtInr den num e u a E mon m k' hk1Aux i (b i) j)
  have hComputableGt : ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) = d * (E + E * N) + κ + 1 := by push_cast; ring
  have hMulEqMulLeMul_4 : (0 : ℝ) ≤ d * (E + E * N) := by positivity
  have hComapEq : (1 : ℝ) ≤ ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by rw [hComputableGt]; linarith
  have hDiscrEqOne : g ∈ smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K 1
      ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by
    have h1 := prodMemDep Finset.univ (fun i => MatrixAevalIffCond i ^ E * IsIntegralIsIntegralAlgebraMap i ^ E) (fun _ => (E + E * N : ℝ))
        fun i _ =>
      depBound_5 (le_of_eq (by ring)) (mulDep (powDep (hX1 _ i) E) (powDep (hSubmodDepEq_5 i) E))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact depBound_5 (by rw [hComputableGt]; linarith) h1
  have hInrMembership : ∀ (b : Fin d → μ) (i : Fin d) (flag : Bool), ∑ j, α' i j •
      grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b i, j, flag))), i)) ∈
        smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K 1 ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) :=
    fun b i flag => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (depBound_5 hComapEq (hX1 _ i))
  have wittVector_117 : ∀ (b : Fin d → μ) (j : Fin d), F' b (j + 1) ∈ smDep p _ K 1 primeWittVector ∧
      F' b (j + 1) ∈ (Submodule.span K {(∏ i, sm29 i) ^ Γ j} ⊔ subringAux_13 ⊔ Submodule.span K {F' b j}) *
        smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K 1 primeWittVector :=
    fun b => hD p K (ArithCarrier_2 α β μ × Fin d) (m + 1) subringAux_13 g CoeffWeightedHomogComponent (ℓ b) (tt b) sm29 (morGt b) hDiscrEqOne fun i =>
      ⟨depBound_5 (by rw [hComputableGt]; linarith) (hSubmodDepEq_6 i), hInrMembership b i true,
        depBound_5 hComapEq (hX1 _ i), depBound_5 hComapEq (hX1 _ i), hInrMembership b i false, hSubmodEq_34 b i⟩
  have hLamBound_5 : g ∈ smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K τ'
      (d * (E * t + E * (t * N))) := by
    have h1 := prodMemDep Finset.univ (fun i => MatrixAevalIffCond i ^ E * IsIntegralIsIntegralAlgebraMap i ^ E)
      (fun _ => (E * t + E * (t * N) : ℝ)) fun i _ =>
        mulDep (depBound_5 (mul_le_mul_of_nonneg_left (hτ _).2 hE0) (powDep (hArithCarrier _ i) E))
          (powDep (hSubmodDepEq_4 i) E)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1
  have hMon_2 : ∀ (b : Fin d → μ) (j : ℕ), j < d →
      F' b (j + 1) ∈ smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K τ' (γ (j + 1)) := by
    intro b j hjd
    have hd1Aux : 1 ≤ d := by omega
    set Af : ℕ → ℝ := fun i => ((a' + Γ i : ℕ) : ℝ) * s + ((d - 1 : ℕ) : ℝ) *
        ((Γ i : ℝ) * τ (.inr (.inl 3)))
      with argAux_12
    set Cc : ℝ := (a' : ℝ) * (t * κ) with hCc
    have hC0Aux : 0 ≤ Cc := by positivity
    have hfac : ∀ i : Fin d,
        (if (i : ℕ) < j + 1 then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, sm29 i' ^ Γ i
        else CoeffWeightedHomogComponent i ^ a') ∈ smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K τ'
          (if (i : ℕ) < j + 1 then Af i else Cc) := by
      intro i
      by_cases hi : (i : ℕ) < j + 1
      · rw [ite_eq_left hi, ite_eq_left hi]
        have hSubmodDepEq_3 : ℓ b i ∈ smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K τ' s :=
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
              (depBound_5 (hsmImpl (b i) j) (hArithCarrier _ i))
        have h1 := prodMemDep (Finset.univ.erase i) (fun i' => sm29 i' ^ Γ i)
          (fun _ => (Γ i : ℝ) * τ (.inr (.inl 3))) fun i' _ => powDep (hArithCarrier _ i') (Γ i)
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin,
          nsmul_eq_mul] at h1
        exact mulDep (powDep hSubmodDepEq_3 (a' + Γ i)) h1
      · rw [ite_eq_right hi, ite_eq_right hi]
        exact powDep (hSubmodDepEq_8 i) a'
    have hprodA := prodMemDep Finset.univ _ (fun i : Fin d => if (i : ℕ) < j + 1 then Af i else Cc)
      fun i _ => hfac i
    have hsum : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else Cc) ≤
        ∑ i ∈ Finset.range (j + 1), Af i + d * Cc := by
      have h1 : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else Cc) ≤
          ∑ i : Fin d, ((if (i : ℕ) < j + 1 then Af i else 0) + Cc) :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> linarith
      have h2 : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else 0) =
          ∑ i ∈ Finset.range (j + 1), Af i := by
        rw [Fin.sum_univ_eq_sum_range (fun i => if i < j + 1 then Af i else 0) d,
          ← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      rw [Finset.sum_add_distrib, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at h1
      exact h1
    have hMvP6 : ∑ i ∈ Finset.range (j + 1), Af i = ∑ i ∈ Finset.range (j + 1),
        (((a' : ℝ) + (Γ i : ℝ)) * s + (Γ i : ℝ) * ((d : ℝ) - 1) * τ (.inr (.inl 3))) :=
      Finset.sum_congr rfl fun i _ => by
        simp only [argAux_12]
        push_cast [Nat.cast_sub hd1Aux]
        ring
    have hDetEq_8 := hγ j hjd
    push_cast at hDetEq_8
    have hMvPolyEq_5 : (d : ℝ) * Cc = d * a' * t * κ := by rw [hCc]; ring
    refine depBound_5 ?_ (mulDep hLamBound_5 hprodA)
    linarith [hsum, hMvP6, hDetEq_8, hMvPolyEq_5]
  have binLam : ∀ (b : Fin d → μ) (j : ℕ), j ≤ d →
      F' b j ∈ (Z (j + 1) ⊔ subringAux_13) * smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K 1
        (d * (k + (E * N + κ * a' + k) + E)) ∧ (1 ≤ j → F' b j ∈ Z (j + 1)) := by
    intro b j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, fun h => absurd h (by norm_num)⟩
      have e0 : F' b 0 = ∏ i, MatrixAevalIffCond i ^ E * (IsIntegralIsIntegralAlgebraMap i ^ E * CoeffWeightedHomogComponent i ^ a') := by
        simp only [hF', hg, Nat.not_lt_zero, ↓reduceIte]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by ring
      rw [e0]
      exact hInrNonneg_2
    | succ j ih =>
      intro hj
      have hjd : j < d := hj
      have ih1 := (ih hjd.le).1
      obtain ⟨hdegAux, hspanA⟩ := wittVector_117 b ⟨j, hjd⟩
      have hle : (Submodule.span K {(∏ i, sm29 i) ^ Γ j} ⊔ subringAux_13 ⊔ Submodule.span K {F' b j}) *
            smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K 1 primeWittVector ≤
          (Submodule.span K {(∏ i, sm29 i) ^ Γ j} ⊔ subringAux_13 ⊔ Z (j + 1)) *
            smDep p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K 1 k' := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        refine sup_le (sup_le ?_ ?_) ?_
        · exact mul_le_mul' (le_sup_left.trans le_sup_left) (depBound_5 hAddBound_22)
        · exact mul_le_mul' (le_sup_right.trans le_sup_left) (depBound_5 hAddBound_22)
        · exact (submodBound_10 ih1).trans
            (mul_le_mul' (sup_le le_sup_right (le_sup_right.trans le_sup_left))
                (depBound_5 hA3))
      have hmem : F' b (j + 1) ∈ Z (j + 1 + 1) := by
        refine xMemArith (j := j + 1) (depBound_5 hAddBound_22 hdegAux) (hMon_2 b j hjd) ?_
        intro f
        cases f
        rw [hUs j]
        exact hle hspanA
      exact ⟨xMemDep_2 hs₀ (Submodule.mem_sup_left hmem), fun _ => hmem⟩
  have hPowerSeriesEq_6 : ∀ l, ev K (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) x
      (grpOver p (fun _ : ArithCarrier_2 α β μ × Fin d => m + 1) K (X l)) = (x l).coeff 0 ^ p ^ m :=
      fun l => by
    rw [grpOverEqAeval, eval_X]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  rcases Nat.eq_zero_or_pos d with hd0Aux | hd1Aux
  · subst hd0Aux
    exfalso
    have h1 := hx' 1 (xMemArith (j := 0) (depMembership_2 (Nat.cast_nonneg _))
      (depMembership_2 (by simpa using hValueNonneg_24)) fun f => by
        cases f
        rw [hU0Aux, Finset.univ_eq_empty, Finset.prod_empty]
        have h2 : (1 : psIdl K _) ∈ (Submodule.span K {1} ⊔ ⊥ ⊔ subringAux_13) * smDep p _ K 1 (k' : ℝ) :=
          xMemSubmod_2 ⊥ subringAux_13 (depMembership_2 (Nat.cast_nonneg _))
        rw [sup_bot_eq] at h2
        exact xMemDep le_sup_left le_rfl h2)
    rw [map_one] at h1
    exact one_ne_zero h1
  by_contra hcon
  push Not at hcon
  have hnz : ∀ i, (x (.inr (.inl 1), i)).coeff 0 ≠ 0 ∧
      (eval (fun l => x (.inl (.inl l), i)) (den i)).coeff 0 ≠ 0 ∧
      (x (.inr (.inl 3), i)).coeff 0 ≠ 0 ∧
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ≠ 0 := by
    intro i
    have h := hcon i
    have hdetAux : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det =
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det.coeff 0 :=
      (RingHom.map_det (WittVector.constantCoeff (p := p) (R := K))
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i))).symm
    rw [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, ← hdetAux]
      at h
    simp only [ne_eq, mul_eq_zero, not_or] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hα0 : ∀ i, (fun j => α' i j) ≠ 0 := by
    intro i h0
    apply hMatrixEq_20 i
    rw [hEqCoeff mon hmonAux hsurj (formHkill_3 i)]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show (form i).coeff (mon j) = 0 from congrFun h0 j, zero_smul]
  have mulLeAdd : ∀ i, ∃ b,
      ∑ j, α' i j * (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ m ≠ 0 := by
    intro i
    by_contra hallAux
    push Not at hallAux
    have hMatrixEq_13 :
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ m).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun j => α' i j, hα0 i, funext fun b => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← hallAux b]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have isIntegralAux_184 := RingHom.map_det (iterateFrobenius K p m)
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0)
    have h1 :
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ^ p ^ m = 0 := by
      rw [← iterateFrobenius_def, isIntegralAux_184]
      exact hMatrixEq_13
    exact (hnz i).2.2.2 ((pow_eq_zero_iff hp0).1 h1)
  choose b hb using mulLeAdd
  have htRank := hx' _ ((binLam b d le_rfl).2 hd1Aux)
  have iooCarrier : F' b d = g * ∏ i : Fin d,
      (ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, sm29 i' ^ Γ i) := by
    simp only [hF']
    exact congrArg (g * ·) (Finset.prod_congr rfl fun i _ => ite_eq_left i.isLt)
  rw [iooCarrier, hg, map_mul, map_prod, map_prod] at htRank
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      (Finset.prod_ne_zero_iff.2 fun i _ => ?_) htRank
  · rw [map_mul, map_pow, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)
    · simp only [hBaseMembership]
      rw [hPowerSeriesEq_6]
      exact pow_ne_zero _ (hnz i).1
    · simp only [renameInl_12]
      rw [grpOverEqAeval, eval_rename]
      have h2 := pow_ne_zero (p ^ m) (hnz i).2.1
      rw [evalEq_54] at h2
      exact h2
  · rw [map_mul, map_pow, map_prod]
    refine mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.2 fun i' _ => ?_)
    · simp only [hℓ]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, hPowerSeriesEq_6]
      exact hb i
    · rw [map_pow]
      refine pow_ne_zero _ ?_
      simp only [hsizeAux_2]
      rw [hPowerSeriesEq_6]
      exact pow_ne_zero _ (hnz i').2.2.1
end Arithmetic.V.EffectiveForm.MatFld
namespace Arithmetic.V.SubIffFam
open Arithmetic.V.EffectiveForm.MatFld
/-- 证明在放宽增长界后成立的估计。 -/ theorem HeightResidueShortCoversData.hkArithAddBound : IntermediateFieldSubmodMatrixData PrimeDenCond := fun _ _ _ h =>
  hkArith (addBound_197 h) (addBound_139 h)
end Arithmetic.V.SubIffFam
end
end

/- P.M39912 -/
section
namespace Arithmetic.V.SubIffFam
/-- 归纳得 2 * (n + 7) ≤ 2 ^ (n + 6)。 -/ private lemma mulLePow_11 (n : ℕ) : 2 * (n + 7) ≤ 2 ^ (n + 6) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 6 = n + 6 + 1 by omega, pow_succ]
    have : 1 ≤ 2 ^ (n + 6) := Nat.one_le_two_pow
    omega
/-- 证明 2 * c * E ≤ c ^ E。 -/ private lemma mulLePow_38 {c E : ℕ} (hc : 2 ≤ c) (hE : 7 ≤ E) : 2 * c * E ≤ c ^ E := by
  obtain ⟨n, rfl⟩ : ∃ n, E = n + 7 := ⟨E - 7, by omega⟩
  have h1 : 2 ^ (n + 6) ≤ c ^ (n + 6) := Nat.pow_le_pow_left hc _
  have h2 := mulLePow_11 n
  calc 2 * c * (n + 7) = c * (2 * (n + 7)) := by ring
    _ ≤ c * c ^ (n + 6) := Nat.mul_le_mul_left _ (h2.trans h1)
    _ = c ^ (n + 7) := by ring
/-- 证明 (y ^ m * c) ^ E ≤ y ^ c ^ E。 -/ private lemma sizeBound_6 {y c m E : ℕ} (hy : 2 ≤ y) (hc : 2 ≤ c) (hm : m ≤ c) (hE : 7 ≤ E) :
    (y ^ m * c) ^ E ≤ y ^ c ^ E := by
  have hy1 : 1 ≤ y := by omega
  have hcyAux : c ≤ y ^ c := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hy c)
  calc (y ^ m * c) ^ E = y ^ (m * E) * c ^ E := by rw [mul_pow, pow_mul]
    _ ≤ y ^ (c * E) * (y ^ c) ^ E :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hy1 (Nat.mul_le_mul_right _ hm))
          (Nat.pow_le_pow_left hcyAux E)
    _ = y ^ (2 * c * E) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ y ^ c ^ E := Nat.pow_le_pow_right hy1 (mulLePow_38 hc hE)
/-- 证明 (arithmeticAux a) 单调。 -/ private lemma monotoneAux_19 (a : ℕ) : Monotone (arithmeticAux a) := fun _ _ h =>
  Nat.pow_le_pow_left (by omega) _
/-- 证明 7 ≤ (a + 10) ^ 2。 -/ private lemma powBoundAux_438 (a : ℕ) : 7 ≤ (a + 10) ^ 2 :=
  (by norm_num : 7 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
/-- 证明 1 ≤ (arithmeticAux a)^[i + 1] b。 -/ private lemma oneLePow_13 (a i b : ℕ) : 1 ≤ (arithmeticAux a)^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact Nat.one_le_pow _ _ (by omega)
/-- 估计 arithmeticAux a (b + Q) 的上界。 -/ private lemma addLePow_45 (a b Q : ℕ) : arithmeticAux a (b + Q) ≤ (Q + 2) ^ arithmeticAux a b := by
  unfold arithmeticAux
  have hle : a + (b + Q) + 2 ≤ (Q + 2) ^ 1 * (a + b + 2) := by rw [pow_one]; nlinarith
  exact (Nat.pow_le_pow_left hle _).trans
    (sizeBound_6 (by omega) (by omega) (by omega) (powBoundAux_438 a))
/-- 证明 arithmeticAux a x ≤ y ^ arithmeticAux a M。 -/ private lemma powBoundAux_372 (a : ℕ) {x y M : ℕ} (hy : 2 ≤ y) (hM : 1 ≤ M) (hx : x ≤ y ^ M) :
    arithmeticAux a x ≤ y ^ arithmeticAux a M := by
  have toExt19 : 2 ≤ y ^ M := hy.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ y) hM)
  have hle : a + y ^ M + 2 ≤ y ^ M * (a + M + 2) := by nlinarith
  calc arithmeticAux a x ≤ arithmeticAux a (y ^ M) := monotoneAux_19 a hx
    _ = (a + y ^ M + 2) ^ (a + 10) ^ 2 := rfl
    _ ≤ (y ^ M * (a + M + 2)) ^ (a + 10) ^ 2 := Nat.pow_le_pow_left hle _
    _ ≤ y ^ arithmeticAux a M := sizeBound_6 hy (by omega) (by omega) (powBoundAux_438 a)
/-- 证明条件 ArithCond_16。 -/ theorem succIterateSuccApply : ArithCond_16 := by
  intro a i b Q
  induction i with
  | zero => simpa using addLePow_45 a b Q
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (arithmeticAux a) (i + 1) b]
    exact powBoundAux_372 a (by omega) (oneLePow_13 a i b) ih
end Arithmetic.V.SubIffFam
end

end

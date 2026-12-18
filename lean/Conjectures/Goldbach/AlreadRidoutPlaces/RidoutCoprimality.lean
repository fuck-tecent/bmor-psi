import Mathlib
import Conjectures.Goldbach.AlreadRidoutPlaces.RidoutPolynomialStep

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 将两两互素条件与子域估计合并，控制有限素数处的贡献。 -/

/- P.M81816 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.PairwiseGtIsCoprime
   直接导入 P.M04309。-/
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 对整数绝对值的比较取对数，得到高度的单调性。 原名 w439130.v447140.w707049。-/
theorem intLogHeightMono {a b : ℤ} (h : |a| ≤ |b|) : intHt a ≤ intHt b := by
  unfold intHt
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply max_le_max le_rfl
  rw [← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast h
/-- 绝对值的对数不大于整数对数高度。 原名 w439130.v447140.w868298。-/
theorem logAbsLeHeight {c : ℕ} {y : ℤ} (hy : y ≠ 0) (h : c ∣ y.natAbs) : intHt (c : ℤ) ≤ intHt y := by
  apply intLogHeightMono
  rw [Nat.abs_cast, ← Int.natCast_natAbs]
  exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 hy) h
/-- 验证分组后的重数至少为一。 原名 w439130.v447140.w596949。-/
theorem groupedExponentPositive {r v : ℕ} (hr : 1 ≤ r) (hvAux : 1 ≤ v) : 1 ≤ valuationBucket r v := by
  unfold valuationBucket valuationStep
  split_ifs with h
  · simpa using hvAux
  · push_neg at h
    have hrv : r ≤ v := le_trans (Nat.le_self_pow two_ne_zero r) h.le
    have hk : 0 < v / r := by
      rw [Nat.pos_iff_ne_zero, Ne, Nat.div_eq_zero_iff]; omega
    rw [Nat.le_div_iff_mul_le hk, one_mul]
    exact Nat.div_le_self v r
/-- 各个素因子分组的乘积均为正。 原名 w439130.v447140.w928024。-/
theorem positiveGroupProduct (r e : ℕ) (a₀ y m : ℤ) : 0 < bucketBase r e a₀ y m :=
  Finset.prod_pos fun l hl =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hl).1).pos _
/-- 把二元式的取值按横轴例外因子和剩余因子分离。 原名 w439130.v447140.w046876。-/
theorem separateAxisFactor (hM : axisDivisibility) (hS : exceptionalDivisor) {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (hValueNeZero_50 : evalPair F 1 0 ≠ 0) {x y : ℤ} (hy : y ≠ 0) (hxy : IsCoprime x y)
    (hm : evalPair F x y ≠ 0) :
    residualCoordinate (evalPair F 1 0) y (evalPair F x y) * commonValuationPart (evalPair F 1 0) y (evalPair F x y) = y.natAbs ∧
      commonValuationPart (evalPair F 1 0) y (evalPair F x y) ∣ (evalPair F 1 0).natAbs ∧
      separatedValuePart (evalPair F 1 0) y (evalPair F x y) ∣ (evalPair F x y).natAbs ∧
      (evalPair F x y).natAbs / separatedValuePart (evalPair F 1 0) y (evalPair F x y) ∣ (evalPair F 1 0).natAbs ∧
      Nat.Coprime (separatedValuePart (evalPair F 1 0) y (evalPair F x y)) (residualCoordinate (evalPair F 1 0) y (evalPair F x y)) :=
  hS _ _ _ hValueNeZero_50 hy hm fun l k hl h1 h2 => hM d F x y l k hF hxy hl h1 h2
/-- 零重数分组的乘积为一。 原名 w439130.v447140.w837134。-/
theorem zeroGroupTrivial (hM : axisDivisibility) (hS : exceptionalDivisor) {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (hValueNeZero_50 : evalPair F 1 0 ≠ 0) {x y : ℤ} (hy : y ≠ 0) (hxy : IsCoprime x y)
    (hm : evalPair F x y ≠ 0) (hr : 1 ≤ r) : bucketBase r 0 (evalPair F 1 0) y (evalPair F x y) = 1 := by
  have hmSImpl := (separateAxisFactor hM hS hF hValueNeZero_50 hy hxy hm).2.2.1
  unfold bucketBase
  apply Finset.prod_eq_one
  intro l hl
  exfalso
  obtain ⟨hl1Impl, hl2Impl⟩ := Finset.mem_filter.1 hl
  have hlpImpl := Nat.prime_of_mem_primeFactors hl1Impl
  have hLdNonneg : l ∣ (evalPair F x y).natAbs := (Nat.dvd_of_mem_primeFactors hl1Impl).trans hmSImpl
  have hvAux : 1 ≤ (evalPair F x y).natAbs.factorization l :=
    (hlpImpl.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.2 hm)).1 hLdNonneg
  have := groupedExponentPositive hr hvAux
  omega
/-- 将所构造的整数坐标代入关系式得到零。 原名 w439130.v447140.w166259。-/
theorem evaluateRelations (hM : axisDivisibility) (hS : exceptionalDivisor) (hT : truncatedExponentBound) (hE : multiplicityGroups) {d r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) (hValueNeZero_50 : evalPair F 1 0 ≠ 0) {x y : ℤ} (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : evalPair F x y ≠ 0) (hr : 2 ≤ r) (j : RelationIndex (r ^ 2 + 1)) :
    eval (encodedPoint r F x y) (valueRelations F (r ^ 2 + 1) j) = 0 := by
  obtain ⟨hprodImpl, -⟩ := separateAxisFactor hM hS hF hValueNeZero_50 hy.ne' hxy hm
  obtain ⟨hdvd, -⟩ := hE hT r (evalPair F 1 0) y (evalPair F x y) hr hm
  have h2 : encodedPoint r F x y (Sum.inl 2) = evalPair F x y := rfl
  rcases j with j | e
  · fin_cases j
    · show eval (encodedPoint r F x y) (X (Sum.inl 2) - rename (originalIndex (r ^ 2 + 1)) F) = 0
      have hc : encodedPoint r F x y ∘ originalIndex (r ^ 2 + 1) = ![x, y] := by
        funext i; fin_cases i <;> rfl
      rw [map_sub, eval_X, eval_rename, h2, hc, sub_eq_zero]
      rfl
    · show eval (encodedPoint r F x y) (X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)) = 0
      have h : y = (residualCoordinate (evalPair F 1 0) y (evalPair F x y) : ℤ) * (commonValuationPart (evalPair F 1 0) y (evalPair F x y) : ℤ) := by
        rw [← Nat.cast_mul, hprodImpl, Int.natAbs_of_nonneg hy.le]
      rw [map_sub, map_mul, eval_X, eval_X, eval_X, sub_eq_zero]
      exact h
  · have hd : (bucketBase r e (evalPair F 1 0) y (evalPair F x y) : ℤ) ^ (e : ℕ) ∣ evalPair F x y := by
      rw [← Int.natAbs_dvd_natAbs]
      simpa [Int.natAbs_pow] using hdvd e
    have h0 : encodedPoint r F x y (Sum.inr (e, 0)) = (bucketBase r e (evalPair F 1 0) y (evalPair F x y) : ℤ) := by
      simp [encodedPoint]
    have h1 : encodedPoint r F x y (Sum.inr (e, 1)) =
        evalPair F x y / (bucketBase r e (evalPair F 1 0) y (evalPair F x y) : ℤ) ^ (e : ℕ) := by
      simp [encodedPoint]
    show eval (encodedPoint r F x y) (X (Sum.inl 2) - X (Sum.inr (e, 0)) ^ (e : ℕ) * X (Sum.inr (e, 1))) = 0
    rw [map_sub, map_mul, map_pow, eval_X, eval_X, eval_X, h0, h1, h2, Int.mul_ediv_cancel' hd, sub_self]
/-- 用统一常数控制每个分组坐标的高度。 原名 w439130.v447140.w967076。-/
theorem groupedCoordinatesHeight (hM : axisDivisibility) (hS : exceptionalDivisor) (hT : truncatedExponentBound) (hE : multiplicityGroups) {d r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) (hValueNeZero_50 : evalPair F 1 0 ≠ 0) {x y : ℤ} (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : evalPair F x y ≠ 0) (hr : 2 ≤ r) {B : ℝ} (hxB : intHt x ≤ B) (hyBImpl : intHt y ≤ B)
    (hmBImpl : intHt (evalPair F x y) ≤ B) (l : ValueVariables (r ^ 2 + 1)) : intHt (encodedPoint r F x y l) ≤ B := by
  obtain ⟨hprodImpl, -⟩ := separateAxisFactor hM hS hF hValueNeZero_50 hy.ne' hxy hm
  obtain ⟨hdvd, -⟩ := hE hT r (evalPair F 1 0) y (evalPair F x y) hr hm
  have hB0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) hxB
  rcases l with i | ⟨e, b⟩
  · fin_cases i
    · exact hxB
    · exact hyBImpl
    · exact hmBImpl
    · exact (logAbsLeHeight hy.ne' (Dvd.intro _ hprodImpl)).trans hyBImpl
    · exact (logAbsLeHeight hy.ne' (Dvd.intro_left _ hprodImpl)).trans hyBImpl
  · obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · have h0 : encodedPoint r F x y (Sum.inr (e, 0)) = (bucketBase r e (evalPair F 1 0) y (evalPair F x y) : ℤ) := by
        simp [encodedPoint]
      rw [h0]
      rcases Nat.eq_zero_or_pos (e : ℕ) with he | he
      · rw [he, zeroGroupTrivial hM hS hF hValueNeZero_50    hy.ne' hxy hm (by omega)]
        simpa [intHt] using hB0
      · exact (logAbsLeHeight hm ((dvd_pow_self    _ he.ne').trans (hdvd e))).trans hmBImpl
    · have h1 : encodedPoint r F x y (Sum.inr (e, 1)) =
          evalPair F x y / (bucketBase r e (evalPair F 1 0) y (evalPair F x y) : ℤ) ^ (e : ℕ) := by
        simp [encodedPoint]
      rw [h1]
      exact (intLogHeightMono (Int.abs_ediv_le_abs   _ _)).trans hmBImpl
/-- 合并各分组的正性证明指定多项式取值为正。 原名 w439130.v447140.w920521。-/
theorem positiveEvaluation (hM : axisDivisibility) (hS : exceptionalDivisor) {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (hValueNeZero_50 : evalPair F 1 0 ≠ 0) {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (hxy : IsCoprime x y)
    (hm : evalPair F x y ≠ 0) (j : ℕ) (f : GeneratorIndex (r ^ 2 + 1)) :
    0 < eval (encodedPoint r F x y) (groupGenerators (r ^ 2 + 1) j f) := by
  obtain ⟨hprodImpl, -⟩ := separateAxisFactor hM hS hF hValueNeZero_50 hy.ne' hxy hm
  have hu0 : 0 < residualCoordinate (evalPair F 1 0) y (evalPair F x y) := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hprodImpl
    exact (Int.natAbs_pos.2 hy.ne').ne hprodImpl
  rcases j with _ | j <;> rcases f with i | e
  · fin_cases i <;> simp [groupGenerators, encodedPoint, hu0]
  · simp [groupGenerators, encodedPoint, positiveGroupProduct]
  · fin_cases i <;> simp [groupGenerators, encodedPoint, hx, hy]
  · simp [groupGenerators]
/-- 验证不同标签对应的坐标两两互素。 原名 w439130.v447140.w275726。-/
theorem pairwiseCoprimeCoordinates (hS : exceptionalDivisor) (hT : truncatedExponentBound) (hE : multiplicityGroups) {r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} {x y : ℤ} (hxy : IsCoprime x y) (hm : evalPair F x y ≠ 0) (hr : 2 ≤ r) (j : ℕ) :
    Pairwise fun f f' : GeneratorIndex (r ^ 2 + 1) =>
      IsCoprime (eval (encodedPoint r F x y) (groupGenerators (r ^ 2 + 1) j f))
        (eval (encodedPoint r F x y) (groupGenerators (r ^ 2 + 1) j f')) := by
  obtain ⟨-, hEE, hE0⟩ := hE hT r (evalPair F 1 0) y (evalPair F x y) hr hm
  intro f f' hff
  rcases j with _ | j <;> rcases f with i | e <;> rcases f' with i' | e'
  · fin_cases i <;> fin_cases i' <;> simp [groupGenerators, encodedPoint, isCoprime_one_left, isCoprime_one_right] at hff ⊢
  · fin_cases i <;> simp [groupGenerators, encodedPoint, isCoprime_one_left]
    exact (hE0 e').symm
  · fin_cases i' <;> simp [groupGenerators, encodedPoint, isCoprime_one_right]
    exact hE0 e
  · simp [groupGenerators, encodedPoint]
    exact hEE _ _ fun h => hff (congrArg Sum.inr (Fin.ext h))
  · fin_cases i <;> fin_cases i' <;> simp [groupGenerators, encodedPoint] at hff ⊢
    · exact hxy
    · exact hxy.symm
  · simp [groupGenerators, isCoprime_one_right]
  · simp [groupGenerators, isCoprime_one_left]
  · simp [groupGenerators, isCoprime_one_left]
end Arithmetic.Roth
end
end

/- P.M90438 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.Hcpos
   直接导入 P.M04309。-/
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 在包含支集的有限集合上累加系数绝对值不改变范数。 原名 w439130.v447140.w719088。-/
private theorem massEnlargeSupport {Φ : MvPolynomial (Fin 2) ℤ} {s : Finset (Fin 2 →₀ ℕ)}
    (h : Φ.support ⊆ s) : formMass Φ = ∑ m ∈ s, |(Φ.coeff m : ℝ)| := by
  unfold formMass
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff] at hm
  simp [hm]
/-- 用三角不等式控制多项式和的系数范数。 原名 w439130.v447140.w436477。-/
private theorem massAddLe (p q : MvPolynomial (Fin 2) ℤ) : formMass (p + q) ≤ formMass p + formMass q := by
  classical
  rw [massEnlargeSupport (MvPolynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    massEnlargeSupport (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    massEnlargeSupport (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add, Int.cast_add]
  exact abs_add_le _ _
/-- 单位系数单项式的系数范数至多为一。 原名 w439130.v447140.w811030。-/
private theorem unitMonomialMass (s : Fin 2 →₀ ℕ) : formMass (monomial s (1 : ℤ)) ≤ 1 := by
  rw [massEnlargeSupport MvPolynomial.support_monomial_subset]
  simp
/-- 展开三次型为两个单项式并把系数范数控制在二以内。 原名 w439130.v447140.w302079。-/
theorem binaryCubicMass : formMass (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ) ≤ 2 := by
  have hm : ∀ i j k : Fin 2, (X i * X j * X k : MvPolynomial (Fin 2) ℤ) =
      monomial (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) 1 := by
    intro i j k
    simp only [X, monomial_mul, mul_one]
  rw [mul_add, hm, hm]
  refine (massAddLe _ _).trans ?_
  linarith [unitMonomialMass (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 0 1),
    unitMonomialMass (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 1 1)]
/-- 把所有正重数截为一，所得加权和等于根基的对数。 原名 w439130.v447140.w873615。-/
theorem truncationAsLogRadical (n : ℕ) :
    truncatedLogVal (2 - 1) (n : ℤ) = Real.log ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by
  unfold truncatedLogVal
  rw [Int.natAbs_cast, Nat.cast_prod, Real.log_prod (fun l hl => by
    exact_mod_cast (Nat.mem_primeFactors.mp hl).1.ne_zero)]
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp hl
  have hpos : 0 < n.factorization l := hp.factorization_pos_of_dvd hn hd
  rw [show min (2 - 1) (n.factorization l) = 1 by omega]
  simp
/-- 综合三次型的高度与截断赋值公式，推出平方根条件下的比较。 原名 w439130.v447140.w665163。-/
theorem applyCubicEstimate (hX : SquarefreeBinary 3 (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ)) : SqrtToCubic := by
  intro C hC t a b c ha hb hab hc hFieldTermLeMul
  have submoduleMatrix_215 : (c : ℤ) = a + b := by exact_mod_cast hc.symm
  have hcR : (c : ℝ) = a + b := by exact_mod_cast hc.symm
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have finiteIndexInProof_16 : (0 : ℝ) < b := by exact_mod_cast hb
  have hcpos : (0 : ℝ) < c := by rw [hcR]; linarith
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hcop : IsCoprime (a : ℤ) (-(c : ℤ)) := by
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hab
    exact ⟨u - v, -v, by rw [submoduleMatrix_215]; linear_combination huv⟩
  have logHeightLeFinrank : evalPair (X 0 * X 1 * (X 0 + X 1)) (a : ℤ) (-(c : ℤ)) = ((a * b * c : ℕ) : ℤ) := by
    simp [evalPair, submoduleMatrix_215]
    try ring
  have hNeInProof : evalPair (X 0 * X 1 * (X 0 + X 1)) (a : ℤ) (-(c : ℤ)) ≠ 0 := by
    rw [logHeightLeFinrank]; exact_mod_cast (Nat.mul_pos (Nat.mul_pos ha hb) (by omega)).ne'
  have hmax : pairHeight (a : ℤ) (-(c : ℤ)) = c := by
    unfold pairHeight
    push_cast
    rw [abs_neg, abs_of_nonneg haR.le, abs_of_nonneg hcpos.le]
    exact max_eq_right (by rw [hcR]; linarith)
  have hLc : Real.log (formMass (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ)) ≤ 1 := by
    have h0 : 0 ≤ formMass (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ) :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rcases h0.eq_or_lt with h | h
    · rw [← h, Real.log_zero]; norm_num
    · linarith [Real.log_le_sub_one_of_pos h, binaryCubicMass]
  have hC0Impl : (0 : ℝ) ≤ (C 2 3 (40 * t + 39) : ℝ) := Nat.cast_nonneg _
  have hLogBound_75 : (C 2 3 (40 * t + 39) : ℝ) * (1 + Real.log (formMass (X 0 * X 1 * (X 0 + X 1)))) ≤
      Real.log (pairHeight (a : ℤ) (-(c : ℤ))) := by
    rw [hmax]
    have h2 : ((cubicBound C t : ℕ) : ℝ) = 2 * (C 2 3 (40 * t + 39) : ℝ) + 8 * t + 10 := by
      simp [cubicBound]
    have ht0Impl : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (show 1 + Real.log (formMass (X 0 * X 1 * (X 0 + X 1) :
      MvPolynomial (Fin 2) ℤ)) ≤ 2 by linarith) hC0Impl]
  have hk : PowerOrQuadratic 2 3 (Real.sqrt 6) := Or.inr ⟨rfl, by norm_num⟩
  have main := hC 2 3 (40 * t + 39) le_rfl le_rfl (Real.sqrt 6) hk _ hX (a : ℤ) (-(c : ℤ)) hcop hNeInProof hLogBound_75
  rw [hmax, logHeightLeFinrank, truncationAsLogRadical] at main
  have hβ : (1 : ℝ) / (((40 * t + 39 : ℕ) : ℝ) + 1) = 1 / ((t : ℝ) + 1) / 40 := by
    push_cast
    rw [div_div]
    congr 1
    ring
  rw [hβ] at main
  have hradImpl : (0 : ℝ) < ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
      (Nat.mem_primeFactors.mp hp).1.ne_zero)
  rw [← Real.log_lt_log_iff hcpos (Real.rpow_pos_of_pos hradImpl _), Real.log_rpow hradImpl]
  have hL0Impl : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg hc1
  set L := Real.log (c : ℝ)
  set R := Real.log ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ)
  set e := 1 / ((t : ℝ) + 1) with he
  set s := Real.sqrt 6 with hs
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    rw [he, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    linarith
  have hSumUnivSixIdentity : s ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hMain : 2.44 < s := by nlinarith
  have hShapeEqInfinitePlace : s < 2.45 := by nlinarith
  have main' : (3 - s - 2 * (e / 40)) * L < R := by
    have := main
    push_cast at this
    linarith
  have hθ : 0 < 3 - s := by linarith
  have hinImpl : 0 ≤ (3 - s) ^ 2 - 1 / 20 - e * (3 - s) / 20 := by
    nlinarith [mul_le_of_le_one_left hθ.le he1]
  have hMatrixBound : 0 ≤ e * (3 - s) ^ 2 - 2 * (e / 40) - 2 * (e / 40) * e * (3 - s) := by
    have : e * (3 - s) ^ 2 - 2 * (e / 40) - 2 * (e / 40) * e * (3 - s) =
        e * ((3 - s) ^ 2 - 1 / 20 - e * (3 - s) / 20) := by ring
    rw [this]
    exact mul_nonneg he0.le hinImpl
  have lamInProof_79 : 0 < 1 + e * (3 - s) := by positivity
  have key : (3 - s) * L < (1 + e * (3 - s)) * R := by
    nlinarith [mul_lt_mul_of_pos_left main' lamInProof_79, mul_nonneg hMatrixBound hL0Impl]
  rw [div_add' _ _ _ hθ.ne', div_mul_eq_mul_div, lt_div_iff₀ hθ]
  linarith
end Arithmetic.Roth
end
end

/- P.M93850 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.Subfield
   直接导入 P.M64716。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
section Grading
variable (p : ℕ) [Fact p.Prime] (n : ℕ)
omit [Fact p.Prime] in
/-- 第 j 个 Witt 分量的整数权取 p 的 j 次幂。 原名 w439130.v447140.w593802。-/
def wittLevelDegree (v : inrE (commonDepth n)) : ℤ := (p : ℤ) ^ v.1.2
/-- 按整数权次取齐次多项式子模，构造与乘法相容的加法子群族。 原名 w439130.v447140.w423735。-/
def gradedSubgroups : WVD.MulSubgroups (psIdl (ResGeo.PFC p) (commonDepth n)) where
  F N := (weightedHomogeneousSubmodule (ResGeo.PFC p) (wittLevelDegree p n) N).toAddSubgroup
  one := show IsWeightedHomogeneous (wittLevelDegree p n) (1 : psIdl (ResGeo.PFC p) (commonDepth n)) 0 from
    isWeightedHomogeneous_one _ _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from IsWeightedHomogeneous.mul ha hb
/-- 逐次展开分级子群的定义以识别齐次性。 原名 w439130.v447140.w903062。-/
theorem gradedMembership {P : psIdl (ResGeo.PFC p) (commonDepth n)} {N : ℤ} :
    P ∈ (gradedSubgroups p n).F N ↔ IsWeightedHomogeneous (wittLevelDegree p n) P N := Iff.rfl
omit [Fact p.Prime] in
/-- 比较各变量权重的两种归一化。 原名 w439130.v447140.w864651。-/
theorem normalizeWittWeight (a : ProjH (commonDepth n)) :
    idlEqP p 1 a = (Finsupp.weight (wittLevelDegree p n) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [idlEqP, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [natBd, wittLevelDegree, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast, commonDepth]
  ring
/-- 将指定权次的齐次多项式送入相应的分层子模。 原名 w439130.v447140.w907315。-/
theorem includeHomogeneous {P : psIdl (ResGeo.PFC p) (commonDepth n)} {N : ℤ}
    (hP : P ∈ (gradedSubgroups p n).F N) :
    P ∈ smDep2 p (commonDepth n) (ResGeo.PFC p) 1 ((N : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport (ResGeo.PFC p) {a | idlEqP p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  show idlEqP p 1 a = _
  rw [normalizeWittWeight, (gradedMembership p n).1 hP (mem_support_iff.1 ha)]
/-- 基域中的常数映入零次齐次部分。 原名 w439130.v447140.w498456。-/
theorem scalarGraded (c : ResGeo.PFC p) :
    algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (commonDepth n)) c ∈ (gradedSubgroups p n).F 0 := by
  rw [gradedMembership, MvPolynomial.algebraMap_eq]
  exact isWeightedHomogeneous_C _ _
/-- 用分级的变量代换验证解析性要求。 原名 w439130.v447140.w198844。-/
theorem gradedAnalyticCondition (l : Fin 2) (m : ℕ) :
    WVD.AnalyticAtH (gradedSubgroups p n) 1 m (aevalId p (commonDepth n) (ResGeo.PFC p) l) := fun j _ => by
  by_cases h : j < n
  · have e : (aevalId p (commonDepth n) (ResGeo.PFC p) l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [aevalId, WittVector.coeff_mk]; exact dif_pos h
    rw [e, one_mul]
    exact (gradedMembership p n).2 (isWeightedHomogeneous_X _ _ _)
  · have e : (aevalId p (commonDepth n) (ResGeo.PFC p) l).coeff j = 0 := by
      simp only [aevalId, WittVector.coeff_mk]; exact dif_neg h
    rw [e]; exact zero_mem _
end Grading
section Substitution
variable (p : ℕ) [Fact p.Prime] (n : ℕ)
/-- 用 Witt 向量矩阵作用的各分量给变量赋值。 原名 w439130.v447140.w187105。-/
def matrixSubstitution (B : Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p))) :
    psIdl (ResGeo.PFC p) (commonDepth n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC p) (commonDepth n) :=
  aeval fun v => (WVD.arActA B (aevalId p (commonDepth n) (ResGeo.PFC p)) v.1.1).coeff v.1.2
variable {p n}
/-- 在单个变量上计算矩阵代换的值。 原名 w439130.v447140.w300568。-/
theorem matrixSubstitutionX (B : Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p))) (v : inrE (commonDepth n)) :
    matrixSubstitution p n B (X v) = (WVD.arActA B (aevalId p (commonDepth n) (ResGeo.PFC p)) v.1.1).coeff v.1.2 := by
  rw [matrixSubstitution, aeval_X]
/-- 展开代换在通用 Witt 向量上的作用。 原名 w439130.v447140.w835328。-/
theorem substituteGenericWitt (l : Fin 2) {j : ℕ} (h : j < n) :
    (aevalId p (commonDepth n) (ResGeo.PFC p) l).coeff j = X ⟨(l, j), h⟩ := by
  simp only [aevalId, WittVector.coeff_mk]; exact dif_pos h
/-- 依次代入两个矩阵的结果满足复合恒等式。 原名 w439130.v447140.w712462。-/
theorem composeMatrixSubstitution (B C : Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p))) :
    (matrixSubstitution p n B).comp (matrixSubstitution p n C) = matrixSubstitution p n (C * B) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, matrixSubstitutionX, matrixSubstitutionX, ← WVD.arAct4]
  have hmapImpl : matrixSubstitution p n B ((WVD.arActA C (aevalId p (commonDepth n) (ResGeo.PFC p)) v.1.1).coeff v.1.2) =
      (WittVector.map (matrixSubstitution p n B : psIdl (ResGeo.PFC p) (commonDepth n) →+* psIdl (ResGeo.PFC p) (commonDepth n))
        (WVD.arActA C (aevalId p (commonDepth n) (ResGeo.PFC p)) v.1.1)).coeff v.1.2 := by
    rw [WittVector.map_coeff]; rfl
  rw [hmapImpl, WVD.wittEqAct]
  have ht : ∀ i, WittVector.truncate n
      (WittVector.map (matrixSubstitution p n B : psIdl (ResGeo.PFC p) (commonDepth n) →+* psIdl (ResGeo.PFC p) (commonDepth n))
        (aevalId p (commonDepth n) (ResGeo.PFC p) i)) =
      WittVector.truncate n (WVD.arActA B (aevalId p (commonDepth n) (ResGeo.PFC p)) i) := fun i => by
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, substituteGenericWitt i j.2]
    exact matrixSubstitutionX B _
  have h := congrArg (TruncatedWittVector.coeff (⟨v.1.2, v.2⟩ : Fin n)) (WVD.wittVecE7 C ht v.1.1)
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h
/-- 核对相应矩阵代换与恒等同态的关系。 原名 w439130.v447140.w144433。-/
theorem identitySubstitution : matrixSubstitution p n (1 : Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p))) =
    AlgHom.id (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (commonDepth n)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [matrixSubstitutionX, WVD.arEqEval, AlgHom.id_apply, substituteGenericWitt v.1.1 v.2]
  rfl
/-- 由复合恒等式推出变换的单射性。 原名 w439130.v447140.w881403。-/
theorem substitutionInjective {B : Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p))} (hB : IsUnit B.det) :
    Function.Injective (matrixSubstitution p n B) := by
  have h : (matrixSubstitution p n B⁻¹).comp (matrixSubstitution p n B) =
      AlgHom.id (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (commonDepth n)) := by
    rw [composeMatrixSubstitution, Matrix.mul_nonsing_inv _ hB, identitySubstitution]
  exact Function.LeftInverse.injective (g := matrixSubstitution p n B⁻¹) fun Q => by
    simpa using DFunLike.congr_fun h Q
/-- 矩阵作用后的各分量属于指定分级部分。 原名 w439130.v447140.w719662。-/
theorem actionGraded (B : Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p))) (v : inrE (commonDepth n)) :
    (WVD.arActA B (aevalId p (commonDepth n) (ResGeo.PFC p)) v.1.1).coeff v.1.2 ∈
      (gradedSubgroups p n).F (wittLevelDegree p n v) := by
  have h := WVD.AnalyticAtH.arActA (scalarGraded p n) B
    (fun i => gradedAnalyticCondition p n i v.1.2) v.1.1 v.1.2 le_rfl
  rw [one_mul] at h
  exact h
/-- 以分量权次说明变量代换后的齐次性。 原名 w439130.v447140.w233956。-/
theorem substitutionHomogeneous (B : Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p)))
    (a : ProjH (commonDepth n)) (c : ResGeo.PFC p) :
    IsWeightedHomogeneous (wittLevelDegree p n) (matrixSubstitution p n B (monomial a c))
      (Finsupp.weight (wittLevelDegree p n) a) := by
  have hprodImpl := IsWeightedHomogeneous.prod a.support
    (fun v => (WVD.arActA B (aevalId p (commonDepth n) (ResGeo.PFC p)) v.1.1).coeff v.1.2 ^ a v)
    (fun v => a v • wittLevelDegree p n v)
    fun v _ => ((gradedMembership p n).1 (actionGraded B v)).pow (a v)
  have h := (isWeightedHomogeneous_C (wittLevelDegree p n) c).mul hprodImpl
  rw [zero_add] at h
  rw [matrixSubstitution, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.weight_apply]
  exact h
/-- 将矩阵代换的次数界转换成滤过隶属关系。 原名 w439130.v447140.w684922。-/
theorem substitutionFiltered (B : Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p))) {γ : ℝ}
    {Q : psIdl (ResGeo.PFC p) (commonDepth n)} (hQ : Q ∈ smDep2 p (commonDepth n) (ResGeo.PFC p) 1 γ) :
    matrixSubstitution p n B Q ∈ smDep2 p (commonDepth n) (ResGeo.PFC p) 1 γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hdegImpl : idlEqP p 1 a = γ := ((mem_restrictSupport_iff _).1 hQ) ha
  have h := includeHomogeneous p n
    ((gradedMembership p n).2 (substitutionHomogeneous B a (Q.coeff a)))
  rwa [← normalizeWittWeight, hdegImpl] at h
/-- 在第一坐标上比较两种求值同态。 原名 w439130.v447140.w394497。-/
theorem firstCoordinateMap (B : Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p))) :
    (matrixSubstitution p n B).comp (ev (ResGeo.PFC p) (fun _ : Unit => n) (fun _ => aevalId p (commonDepth n) (ResGeo.PFC p) 0)) =
      ev (ResGeo.PFC p) (fun _ : Unit => n) (fun _ => WVD.arActA B (aevalId p (commonDepth n) (ResGeo.PFC p)) 0) := by
  refine MvPolynomial.algHom_ext fun w => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  rw [substituteGenericWitt 0 w.2]
  exact matrixSubstitutionX B _
/-- 核对代入与 Witt 矩阵作用的交换关系。 原名 w439130.v447140.w862430。-/
theorem actionMatchesEvaluation (B : Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p))) :
    WVD.arActA B (aevalId p (commonDepth n) (ResGeo.PFC p)) 0 = wittLinear p n (B 0 0) (B 0 1) := by
  simp only [WVD.arActA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, WVD.coeffEqSupp, wittLinear]
/-- 证明矩阵代换后的多项式属于目标理想。 原名 w439130.v447140.w509082。-/
theorem substitutionInIdeal (B : Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p))) {t : ℝ}
    {Q : psIdl (ResGeo.PFC p) (commonDepth n)}
    (hQ : Q ∈ orderIdeal p (ResGeo.PFC p) (commonDepth n) n (aevalId p (commonDepth n) (ResGeo.PFC p) 0) t) :
    matrixSubstitution p n B Q ∈ orderIdeal p (ResGeo.PFC p) (commonDepth n) n (wittLinear p n (B 0 0) (B 0 1)) t := by
  have hle : orderIdeal p (ResGeo.PFC p) (commonDepth n) n (aevalId p (commonDepth n) (ResGeo.PFC p) 0) t ≤
      (orderIdeal p (ResGeo.PFC p) (commonDepth n) n (wittLinear p n (B 0 0) (B 0 1)) t).comap (matrixSubstitution p n B) := by
    refine Ideal.span_le.2 fun g hg => ?_
    obtain ⟨P, hP, rfl⟩ := hg
    rw [SetLike.mem_coe, Ideal.mem_comap]
    refine Ideal.subset_span (Submodule.mem_map.2 ⟨P, hP, ?_⟩)
    have e := DFunLike.congr_fun (firstCoordinateMap (n := n) B) P
    rw [AlgHom.comp_apply, actionMatchesEvaluation] at e
    simpa using e.symm
  exact hle hQ
end Substitution
/-- 组装矩阵作用与理想隶属关系，验证子域条件。 原名 w439130.v447140.w329666。-/
theorem verifyWittSubfield : wittSubfieldCondition := by
  intro p _ n α β h
  obtain ⟨B, hB, h0, h1⟩ : ∃ B : Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p)),
      IsUnit B.det ∧ B 0 0 = α ∧ B 0 1 = β := by
    rcases h with hα | hβ
    · refine ⟨!![α, β; 0, 1], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
      exact WittVector.isUnit_of_coeff_zero_ne_zero α hα
    · refine ⟨!![α, β; 1, 0], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_zero, mul_one, zero_sub]
      exact (WittVector.isUnit_of_coeff_zero_ne_zero β hβ).neg
  subst h0 h1
  exact ⟨matrixSubstitution p n B, substitutionInjective hB, fun γ Q hQ => substitutionFiltered B hQ,
    fun t Q hQ => substitutionInIdeal B hQ⟩
end Arithmetic.Roth
end
end

/- P.M96165 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.PrimeMvPolynomialCondition
   直接导入 P.M04309。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 连续加入两个坐标并保留原标签。 原名 w439130.v447140.w982302。-/
def extendOriginalIndex (R : ℕ) (i : Fin 3) : ValueVariables R := Sum.inl (Fin.castSucc (Fin.castSucc i))
/-- 分有无原坐标标签两种情形定义多项式代换。 原名 w439130.v447140.w498093。-/
def optionalSubstitution (p : ℕ) [Fact p.Prime] (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    psIdl (ResGeo.PFC p) (fun _ : Option (Fin 3) => n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC p) (fun _ : ValueVariables R => n) :=
  aeval fun v => Option.elim v.1.1 ((specializeCarrier p n R F (Sum.inl 0)).coeff v.1.2)
    fun i => X (⟨(extendOriginalIndex R i, v.1.2), v.2⟩ : inrE (fun _ : ValueVariables R => n))
/-- 给新增坐标与指定旧坐标分配较大权重。 原名 w439130.v447140.w501474。-/
def enlargedCoordinateWeights (d : ℕ) : Option (Fin 3) → ℝ := fun l => if l = some 2 ∨ l = none then (d : ℝ) else 1
/-- 给新坐标赋权一，其余赋权零。 原名 w439130.v447140.w763860。-/
def newCoordinateWeight : Option (Fin 3) → ℝ := fun l => if l = none then 1 else 0
/-- 同时标记新坐标与旧的第三个坐标。 原名 w439130.v447140.w202801。-/
def twoSlotWeight : Option (Fin 3) → ℝ := fun l => if l = some 2 ∨ l = none then 1 else 0
/-- 要求构造代换前的多项式，使其像等于扩张坐标中的目标。 原名 w439130.v447140.w797411。-/
def SubstitutionPreimage : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (A : psIdl (ResGeo.PFC p) (commonDepth n)) (E : ℝ),
    F.IsHomogeneous d → A ∈ smDep2 p (commonDepth n) (ResGeo.PFC p) 1 E →
    A ∈ orderIdeal p (ResGeo.PFC p) (commonDepth n) n (wittBinary p n F) t →
    ∃ Q ∈ smDep2 p (fun _ : Option (Fin 3) => n) (ResGeo.PFC p) (enlargedCoordinateWeights d) E ⊓ smDep3 p (fun _ : Option (Fin 3) => n) (ResGeo.PFC p) twoSlotWeight t,
      optionalSubstitution p n R F Q = liftCarrierVariables p n R A
/-- 比较特定坐标滤过的交与统一滤过上的像。 原名 w439130.v447140.w319296。-/
def IntersectionImageCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (Q : psIdl (ResGeo.PFC p) (fun _ : Option (Fin 3) => n)) (E : ℝ),
    1 ≤ d → F.IsHomogeneous d → E ≤ k →
    Q ∈ smDep2 p (fun _ : Option (Fin 3) => n) (ResGeo.PFC p) (enlargedCoordinateWeights d) E ⊓ smDep3 p (fun _ : Option (Fin 3) => n) (ResGeo.PFC p) newCoordinateWeight 1 →
    optionalSubstitution p n R F Q ∈ sm15 p (ResGeo.PFC p) n k (specializeCarrier p n R F) * smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 k
/-- 以扩张后的坐标权控制多项式的提升。 原名 w439130.v447140.w811716。-/
def LiftedWeightCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (Q : psIdl (ResGeo.PFC p) (fun _ : Option (Fin 3) => n))
    (E lam s M : ℝ) (τ : ValueVariables R → ℝ), 1 ≤ d → F.IsHomogeneous d → 0 ≤ lam → M ≤ d * (1 + s) →
    τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam → τ (Sum.inl 2) ≤ M * lam →
    Q ∈ smDep2 p (fun _ : Option (Fin 3) => n) (ResGeo.PFC p) (enlargedCoordinateWeights d) E ⊓ smDep3 p (fun _ : Option (Fin 3) => n) (ResGeo.PFC p) twoSlotWeight t ⊓ smDep6 p (fun _ : Option (Fin 3) => n) (ResGeo.PFC p) newCoordinateWeight 1 →
    optionalSubstitution p n R F Q ∈ smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 E ⊓
        smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) τ (lam * ((1 + s) * E - ((t : ℝ) - 1) * ((1 + s) * d - M))) ⊓
        smDep3 p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (thirdVariableWeight R) ((t : ℝ) - 1)
end Arithmetic.Roth
end
end

/- P.M96778 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.NatAbsNatAbsNeZero2
   直接导入 P.M04309。-/
section
namespace Arithmetic.Roth
/-- 从完整分解中抽出的例外部分整除取值的绝对值。 原名 w439130.v447140.w915921。-/
theorem exceptionalDividesValue (a₀ y m : ℤ) (hm : m ≠ 0) : separatedValuePart a₀ y m ∣ m.natAbs := by
  unfold separatedValuePart
  exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
    (dvd_of_eq (Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.2 hm)).symm)
/-- 例外因子和剩余因子的素数支集不交。 原名 w439130.v447140.w885641。-/
theorem exceptionalCoprimeRemainder (a₀ y m : ℤ) : Nat.Coprime (separatedValuePart a₀ y m) (residualCoordinate a₀ y m) := by
  unfold separatedValuePart
  refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.pow_left _ ?_
  rw [Finset.mem_filter] at hl
  exact (Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors hl.1)).2 hl.2
/-- 从互素分解和重数分组得到指定的各组因子。 原名 w439130.v447140.w727916。-/
theorem proveMultiplicityGroups : multiplicityGroups := by
  intro _ r a₀ y m _ hm
  have h0 : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
  have hsub : (separatedValuePart a₀ y m).primeFactors ⊆ m.natAbs.primeFactors :=
    Nat.primeFactors_mono (exceptionalDividesValue a₀ y m hm) h0
  refine ⟨fun e => ?_, fun e e' hNeInProof => ?_, fun e => ?_⟩
  · unfold bucketBase
    rw [← Finset.prod_pow]
    refine (Finset.prod_dvd_prod_of_dvd _ (fun l => l ^ m.natAbs.factorization l) fun l hl => ?_).trans ?_
    · rw [Finset.mem_filter] at hl
      rw [← pow_mul, ← hl.2]
      exact pow_dvd_pow l (Nat.mul_div_le (m.natAbs.factorization l) (valuationStep r (m.natAbs.factorization l)))
    · exact (Finset.prod_dvd_prod_of_subset _ _ _ ((Finset.filter_subset _ _).trans hsub)).trans
        (dvd_of_eq (Nat.prod_primeFactors_pow_factorization h0).symm)
  · unfold bucketBase
    refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.prod_right fun l' hl' => ?_
    rw [Finset.mem_filter] at hl hl'
    refine Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hl.1)
      (Nat.prime_of_mem_primeFactors hl'.1)).2 ?_)
    rintro rfl
    exact hNeInProof (hl.2.symm.trans hl'.2)
  · unfold bucketBase
    refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.pow_left _ ?_
    rw [Finset.mem_filter] at hl
    exact Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hl.1) (exceptionalCoprimeRemainder a₀ y m)
end Arithmetic.Roth
end

/- P.M02504 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.HgoodData
   直接导入 P.M25128、P.M36884。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 将齐次无重二元型看作两个权均为一的加权齐次型。 原名 w439130.v447140.w901703。-/
theorem homogeneousAsWeighted {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : SquarefreeBinary d F) (hd : 3 ≤ d) :
    WeightedFormHyp 1 1 d F where
  pos := one_pos
  le := le_rfl
  isRelPrimeBind := Nat.coprime_one_left 1
  factorialBound := by omega
  iso := by
    have h : wt 1 1 = 1 := by
      funext i
      fin_cases i <;> rfl
    rw [h]
    exact hF.1
  squarefreePull := hF.2
  adjoinMembership_2 := Or.inl ⟨rfl, rfl⟩
/-- 核对两个坐标赋权一得到常值权函数。 原名 w439130.v447140.w081281。-/
theorem equalUnitWeights : binaryWeights 1 1 = 1 := by
  funext i
  fin_cases i <;> simp [binaryWeights]
/-- 用权次约束代数映射的像所在的层。 原名 w439130.v447140.w192954。-/
theorem algebraInPrimeLayer (p : ℕ) [Fact p.Prime] (a b E : ℕ) (Q : WittDerivationOperator.AuxPoly p) (hQ : WittDerivationOperator.WeightedCoeffs p a b E Q) :
    WittDerivationOperator.liftAux p a b Q ∈ smDep2 p twoDepths (ResGeo.PFC p) (binaryWeights a b) ((E : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hh : (WittDerivationOperator.liftAux p a b Q).IsWeightedHomogeneous (fun v : inrE twoDepths => binaryWeights a b v.1.1 * natBd p v)
      ((E : ℝ) / p) := by
    rw [WittDerivationOperator.liftAux, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    refine WittDerivationOperator.homogeneousSum _ _ fun j _ => ?_
    by_cases hj : p * (a + b) * j ≤ E
    · have e : ((E - p * (a + b) * j : ℕ) : ℝ) / p + j • ((a : ℝ) + b) = (E : ℝ) / p := by
        rw [Nat.cast_sub hj, nsmul_eq_mul]
        push_cast
        field_simp <;> ring
      rw [← e]
      exact (WittDerivationOperator.homogeneousAfterZeroLevelMap a b _ (hQ j).1).mul ((WittDerivationOperator.homogeneousWeightSum p a b).pow j)
    · rw [(hQ j).2 (not_le.1 hj), map_zero, zero_mul]
      intro m hm
      exact absurd (by simp) hm
  exact depIffSupp2.2 fun m hm => hh (mem_support_iff.1 hm)
/-- 在相等权重下化简分组映射。 原名 w439130.v447140.w649183。-/
theorem groupEqualWeights (p : ℕ) [Fact p.Prime] :
    grpOver p (commonDepth 2) (ResGeo.PFC p) (X 1) = X (WittDerivationOperator.coordIndex 1 0) ^ p := by
  rw [grpOver, aeval_X]
  simp only [aevalId, WittVector.coeff_mk]
  rw [dif_pos (by norm_num), show commonDepth 2 1 - 1 = 1 from rfl, pow_one]
  rfl
/-- 计算分组像并证明它属于规定的子模。 原名 w439130.v447140.w053229。-/
theorem groupedElementInLayer (p : ℕ) [Fact p.Prime] (K : ℕ) :
    grpOver p (commonDepth 2) (ResGeo.PFC p) (X 1) ^ K ∈ smDep2 p (commonDepth 2) (ResGeo.PFC p) 1 (K : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := ((isWeightedHomogeneous_X (ResGeo.PFC p)
    (fun v : inrE (commonDepth 2) => (1 : Fin 2 → ℝ) v.1.1 * natBd p v) (WittDerivationOperator.coordIndex 1 0)).pow p).pow K
  have e : K • (p • ((1 : Fin 2 → ℝ) (WittDerivationOperator.coordIndex 1 0).1.1 * natBd p (WittDerivationOperator.coordIndex 1 0))) = (K : ℝ) := by
    have hd : natBd p (WittDerivationOperator.coordIndex 1 0) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
    rw [hd, nsmul_eq_mul, nsmul_eq_mul, Pi.one_apply, one_mul, zero_add, pow_one]
    field_simp <;> ring
  rw [e] at h
  rw [groupEqualWeights]
  exact depIffSupp2.2 fun m hm => h (mem_support_iff.1 hm)
/-- 对两个低层系数的幂乘积加总权重。 原名 w439130.v447140.w680336。-/
theorem coefficientProductInLayer (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (f : WittVector p (psIdl K dep)) {ν j : ℕ} (hj : j ≤ ν) :
    f.coeff 0 ^ (p * (ν - j)) * f.coeff 1 ^ j ∈ orderIdeal p K dep 2 f ν := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  set v₀ : inrE (fun _ : Unit => 2) := ⟨((), 0), by norm_num⟩ with hv₀
  set v₁ : inrE (fun _ : Unit => 2) := ⟨((), 1), by norm_num⟩ with hv₁
  refine Ideal.subset_span (Submodule.mem_map.2 ⟨X v₀ ^ (p * (ν - j)) * X v₁ ^ j, ?_, ?_⟩)
  · have h := ((isWeightedHomogeneous_X K
      (fun v : inrE (fun _ : Unit => 2) => (1 : Unit → ℝ) v.1.1 * natBd p v) v₀).pow (p * (ν - j))).mul
      ((isWeightedHomogeneous_X K
      (fun v : inrE (fun _ : Unit => 2) => (1 : Unit → ℝ) v.1.1 * natBd p v) v₁).pow j)
    have e : (p * (ν - j)) • ((1 : Unit → ℝ) v₀.1.1 * natBd p v₀) + j • ((1 : Unit → ℝ) v₁.1.1 * natBd p v₁) =
        (ν : ℝ) := by
      have h0 : natBd p v₀ = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
      have h1 : natBd p v₁ = (p : ℝ) ^ (1 + 1) / (p : ℝ) ^ 2 := rfl
      rw [h0, h1, nsmul_eq_mul, nsmul_eq_mul]
      simp only [Pi.one_apply, one_mul]
      rw [Nat.cast_mul, Nat.cast_sub hj]
      field_simp <;> ring
    rw [e] at h
    exact depIffSupp3.2 fun m hm => (h (mem_support_iff.1 hm)).ge
  · rw [AlgHom.toLinearMap_apply, map_mul, map_pow, map_pow, depEqCoeff, depEqCoeff]
/-- 在好素数处验证二阶见证的非零条件。 原名 w439130.v447140.w823300。-/
theorem quadraticGoodWitness (h2 : WittDerivationOperator.AuxiliaryNonzero) (hS : WittDerivationOperator.OrderChangeDirection) (hD : WittDerivationOperator.GoodDirections) (hE : WittDerivationOperator.LiftWeightBound) (h3 : WittDerivationOperator.LiftedExpansion)
    (hZImpl : WittDerivationOperator.EvalConstantLaw) : quadraticNonvanishing := by
  intro p _ d ν F x y hF hd hν hp hgood hxy
  have hΦ : WeightedFormHyp 1 1 d F := homogeneousAsWeighted hF hd
  have hPBound : d + 2 < p := by
    have h1 : d + ν + 2 ≤ (d + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have hx : ¬ (p : ℤ) ∣ (![x, y] : Fin 2 → ℤ) 0 * (![x, y] : Fin 2 → ℤ) 1 * eval ![x, y] F := hxy
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, -, -, hr₁, hd₁, -, -, -, -, -⟩ := hD p 1 1 d F hΦ hgood hPBound
  obtain ⟨Q, E, T, hT, hEqInProof_35, hiso, hEb, hind, hNeInProof⟩ := h2 p 1 1 d ν l₁ m₁ F ![x, y] hΦ hgood hν hp hr₁ hd₁ hx
  obtain ⟨K', A, hK', -, hsum⟩ := h3 p 1 1 d ν E T F Q hΦ hgood hν hp hT hEqInProof_35 hiso
    (fun l m hr hdm => hS p 1 1 d (p * ν) F l₁ m₁ l m Q hΦ hgood hPBound hr₁ hd₁ hr hdm hind) 1
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨(((d + ν + 2) ^ 3 : ℕ) : ℝ) + (E : ℝ) / p, WittDerivationOperator.liftAux p 1 1 Q, ?_, ?_, ?_, ?_, ?_⟩
  · have hEImpl : (E : ℝ) / p ≤ Real.sqrt (2 * d) * (ν + 1 / 2) + 1 := by
      rw [div_le_iff₀ hpos]
      simp only [Nat.cast_one] at hEb
      rw [show (d : ℝ) * (1 + 1) = 2 * d by ring] at hEb
      linarith [mul_comm (p : ℝ) (Real.sqrt (2 * d) * (ν + 1 / 2) + 1)]
    push_cast
    linarith
  · rw [add_sub_cancel_left]
    have h := hE p 1 1 E Q hiso
    rwa [equalUnitWeights] at h
  · have hq := algebraInPrimeLayer p 1 1 E Q hiso
    rw [equalUnitWeights] at hq
    exact mulDep3 (groupedElementInLayer p ((d + ν + 2) ^ 3)) hq
  · rw [← Nat.sub_add_cancel hK', pow_add, mul_assoc]
    have hs : grpOver p (commonDepth 2) (ResGeo.PFC p) (X 1) ^ K' * WittDerivationOperator.liftAux p 1 1 Q =
        ∑ j ∈ Finset.range (ν + 1), (wittBinary p 2 F).coeff 0 ^ (p * (ν - j)) * (wittBinary p 2 F).coeff 1 ^ j * A j :=
      hsum
    rw [hs]
    refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun j hj => Ideal.mul_mem_right _ _ ?_)
    exact coefficientProductInLayer p (wittBinary p 2 F) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  · have hEqInProof_34 : grpOver p (commonDepth 2) (ResGeo.PFC p) (X 1) = WittDerivationOperator.liftAux p 1 1 (Polynomial.C (X 1 ^ p)) := by
      rw [groupEqualWeights, WittDerivationOperator.liftAux, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      show X (WittDerivationOperator.coordIndex 1 0) ^ p = WittDerivationOperator.lo p (X 1 ^ p)
      rw [map_pow, WittDerivationOperator.lo, rename_X]
    have hy : ¬ (p : ℤ) ∣ y := fun h => hxy (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h x) _)
    rw [hEqInProof_34, map_mul, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) hNeInProof
    show WittDerivationOperator.evalAux p 1 1 ![x, y] (Polynomial.C (X 1 ^ p)) ≠ 0
    rw [hZImpl]
    simp only [eval_pow, eval_X, Matrix.cons_val_one, Matrix.head_cons]
    exact pow_ne_zero _ fun h => hy ((CharP.intCast_eq_zero_iff (ResGeo.PFC p) p y).1 h)
end Arithmetic.Roth
end
end

/- P.M04607 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.HpreimageSubSubmodule
   直接导入 P.M84126、P.M69819。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
section elementInProof
variable {p : ℕ} [Fact p.Prime] {ι : Type} {K : Type} [CommRing K]
/-- 展开固定深度的通用坐标取值。 原名 w439130.v447140.w358985。-/
private theorem coordinateAtDepth {n : ℕ} (l : ι) {j : ℕ} (h : j < n) :
    (aevalId p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), h⟩ : inrE fun _ : ι => n) := by
  simp only [aevalId, WittVector.coeff_mk, dif_pos h]
  rfl
/-- 代入以后原变量给出相应 Witt 分量的系数。 原名 w439130.v447140.w908064。-/
private theorem coefficientAfterSpecialization {S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : Pt p ι S) (l : ι) {j : ℕ} (h : j < n) :
    ev K (fun _ : ι => n) z (X (⟨(l, j), h⟩ : inrE fun _ : ι => n)) = (z l).coeff j :=
  aeval_X _ _
/-- 比较两种子模滤过的隶属关系。 原名 w439130.v447140.w143506。-/
private theorem includeIdealLayer {dep : ι → ℕ} (v : inrE dep) : (X v : psIdl K dep) ∈ smDep2 p dep K 1 (natBd p v) := by
  refine depIffSupp2.2 fun a ha => ?_
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), idlEqP, Finsupp.weight_single]
  simp
/-- 有限乘积所在的滤过层由各因子的层数相加控制。 原名 w439130.v447140.w923681。-/
private theorem productInLayer {dep : ι → ℕ} {β : Type} (s : Finset β) (f : β → psIdl K dep) (γ : β → ℝ)
    (h : ∀ i ∈ s, f i ∈ smDep p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ smDep p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine depIffSupp.2 fun a ha => ?_
    rw [mem_support_iff, coeff_one] at ha
    split_ifs at ha with h0
    · subst h0; simp [idlEqP]
    · exact absurd rfl ha
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulDep (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
/-- 把乘积估计应用到第二种坐标子模。 原名 w439130.v447140.w351428。-/
private theorem productInSecondLayer {dep : ι → ℕ} {β : Type} (s : Finset β) (f : β → psIdl K dep) (γ : β → ℝ)
    (h : ∀ i ∈ s, f i ∈ smDep2 p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ smDep2 p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine depIffSupp2.2 fun a ha => ?_
    rw [mem_support_iff, coeff_one] at ha
    split_ifs at ha with h0
    · subst h0; simp [idlEqP]
    · exact absurd rfl ha
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulDep3 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
/-- 放宽层数界保留子模成员资格。 原名 w439130.v447140.w282860。-/
private theorem weakenFilterIndex {dep : ι → ℕ} {Q : psIdl K dep} {γ γ' : ℝ} (h : Q ∈ smDep p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ smDep p dep K 1 γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hγ
/-- 将固定首指标的变量纤维与有限层数建立等价。 原名 w439130.v447140.w833553。-/
private def fiberEquivalence (n : ℕ) (l : ι) : {v : inrE (fun _ : ι => n) // v.1.1 = l} ≃ Fin n where
  toFun v := ⟨v.1.1.2, v.1.2⟩
  invFun j := ⟨⟨(l, j), j.2⟩, rfl⟩
  left_inv v := by
    obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
    dsimp only at hl
    subst hl
    rfl
  right_inv _ := rfl
/-- 将乘积拆成指定坐标的纤维与其补集。 原名 w439130.v447140.w065666。-/
private theorem splitCoordinateProduct [Fintype ι] [DecidableEq ι] {M : Type} [CommMonoid M] (n : ℕ) (l : ι)
    (f : inrE (fun _ : ι => n) → M) :
    ∏ v, f v = (∏ j : Fin n, f ⟨(l, j), j.2⟩) * ∏ v : {v : inrE (fun _ : ι => n) // ¬ v.1.1 = l}, f v.1 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : inrE (fun _ : ι => n) => v.1.1 = l) f]
  congr 1
  refine Fintype.prod_equiv (fiberEquivalence n l) _ _ fun v => ?_
  obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
  dsimp only at hl
  subst hl
  rfl
/-- 按同一纤维拆分求和。 原名 w439130.v447140.w293825。-/
private theorem splitCoordinateSum [Fintype ι] [DecidableEq ι] (n : ℕ) (l : ι) (f : inrE (fun _ : ι => n) → ℝ) :
    ∑ v, f v = (∑ j : Fin n, f ⟨(l, j), j.2⟩) + ∑ v : {v : inrE (fun _ : ι => n) // ¬ v.1.1 = l}, f v.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v : inrE (fun _ : ι => n) => v.1.1 = l) f]
  congr 1
  refine Fintype.sum_equiv (fiberEquivalence n l) _ _ fun v => ?_
  obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
  dsimp only at hl
  subst hl
  rfl
/-- 把单项式权次写成各个变量指数的加权和。 原名 w439130.v447140.w497670。-/
private theorem expandMonomialWeight [Fintype ι] {dep : ι → ℕ} (ω : ι → ℝ) (a : ProjH dep) :
    idlEqP p ω a = ∑ v, (a v : ℝ) * (ω v.1.1 * natBd p v) := by
  rw [idlEqP, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [nsmul_eq_mul]
/-- 把系数为一的单项式写成变量幂的乘积。 原名 w439130.v447140.w854047。-/
private theorem unitMonomialProduct [Fintype ι] {dep : ι → ℕ} (a : ProjH dep) :
    (monomial a (1 : K) : psIdl K dep) = ∏ v, X v ^ a v := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
/-- 依固定首指标分离一组变量幂。 原名 w439130.v447140.w197916。-/
private theorem monomialByFiber [Fintype ι] [DecidableEq ι] (n : ℕ) (l : ι) (a : ProjH fun _ : ι => n) :
    (monomial a (1 : K) : psIdl K fun _ : ι => n) =
      (∏ j : Fin n, (aevalId p (fun _ : ι => n) K l).coeff j ^ a ⟨(l, (j : ℕ)), j.2⟩) *
        ∏ v : {v : inrE (fun _ : ι => n) // ¬ v.1.1 = l}, X v.1 ^ a v.1 := by
  rw [unitMonomialProduct, splitCoordinateProduct n l]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [coordinateAtDepth l j.2]
  exact rfl
/-- 在第 j 个分量上算出归一化权重。 原名 w439130.v447140.w920253。-/
private theorem degreeAtLevel {n : ℕ} (hn : 1 ≤ n) (l : ι) {j : ℕ} (h : j < n) :
    natBd p (dep := fun _ : ι => n) ⟨(l, j), h⟩ = (p : ℝ) ^ j / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [natBd]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, add_comm 1 m, pow_succ, pow_succ]
  field_simp
end elementInProof
/-- 消去分子分母中的一个公因子 p。 原名 w439130.v447140.w996488。-/
private theorem normalizePrimePowers {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n = (p : ℝ) ^ i / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, add_comm 1 m, pow_succ, pow_succ]
  field_simp
/-- 合并各个变量幂的估计，把单项式放入目标子模。 原名 w439130.v447140.w462220。-/
private theorem monomialInLayer (hW : coordinateIdealCondition) {p : ℕ} [Fact p.Prime] {n k R : ℕ}
    (F : MvPolynomial (Fin 2) ℤ) (g : ℕ) (e : Fin R) (E : ℝ) (hn : 1 ≤ n) (naturalInProof_42 : ((e : ℕ) + 1 : ℝ) * E ≤ k)
    (a : ProjH fun _ : ValueVariables R => n) (haE : idlEqP p 1 a ≤ E) (hagImpl : (g : ℝ) + 1 ≤ idlEqP p (thirdVariableWeight R) a) :
    (monomial a (1 : ResGeo.PFC p) : psIdl (ResGeo.PFC p) fun _ : ValueVariables R => n) ∈
      (Submodule.span (ResGeo.PFC p)
          {grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (ValueVariables R) ℤ)) ^
            (((e : ℕ) - (n - 1)) * g)} ⊔
        sm15 p (ResGeo.PFC p) n k (specializeCarrier p n R F)) * smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 k := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs0 : (0 : ℝ) < (p : ℝ) ^ (n - 1) := pow_pos hp0 _
  set W := (aevalId p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (Sum.inr (e, 0))) ^ (e : ℕ) *
    aevalId p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (Sum.inr (e, 1)) with hWdef
  set ρ := aevalId p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (Sum.inl 2) - W with hMaxSqrtEqMax
  have hrel : specializeCarrier p n R F (Sum.inr e) = ρ := by
    rw [hMaxSqrtEqMax, hWdef]
    simp [specializeCarrier, valueRelations]
  have hAevalIdentity_63 : W + ρ = aevalId p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (Sum.inl 2) := by
    rw [hMaxSqrtEqMax]; ring
  set N : ℕ := ∑ j : Fin n, a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ * p ^ (j : ℕ) with hXIdentity_2
  set inrGt : ℝ := ∑ v : {v : inrE (fun _ : ValueVariables R => n) // ¬ v.1.1 = Sum.inl 2}, (a v.1 : ℝ) * natBd p v.1
    with depInProof_169
  have hNsImpl : ∑ j : Fin n, (a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ : ℝ) * natBd p (dep := fun _ : ValueVariables R => n)
      ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ = (N : ℝ) / (p : ℝ) ^ (n - 1) := by
    rw [hXIdentity_2]; push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [degreeAtLevel hn]; ring
  have hdegImpl : idlEqP p 1 a = (N : ℝ) / (p : ℝ) ^ (n - 1) + inrGt := by
    rw [expandMonomialWeight, splitCoordinateSum n (Sum.inl 2), ← hNsImpl, depInProof_169]
    simp
  have hMinpolyIdentity_6 : idlEqP p (thirdVariableWeight R) a = (N : ℝ) / (p : ℝ) ^ (n - 1) := by
    rw [expandMonomialWeight, splitCoordinateSum n (Sum.inl 2), ← hNsImpl]
    have h2 : ∑ v : {v : inrE (fun _ : ValueVariables R => n) // ¬ v.1.1 = Sum.inl 2},
        (a v.1 : ℝ) * (thirdVariableWeight R v.1.1.1 * natBd p v.1) = 0 :=
      Finset.sum_eq_zero fun v _ => by simp [thirdVariableWeight, v.2]
    rw [h2, add_zero]
    simp [thirdVariableWeight]
  have hdR : 0 ≤ inrGt := Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (valPos16 (p := p) v.1).le
  have hDE : (N : ℝ) / (p : ℝ) ^ (n - 1) + inrGt ≤ E := hdegImpl ▸ haE
  have hCoeffLeN : (g : ℝ) + 1 ≤ (N : ℝ) / (p : ℝ) ^ (n - 1) := hMinpolyIdentity_6 ▸ hagImpl
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have he0 : (0 : ℝ) ≤ (e : ℕ) := Nat.cast_nonneg _
  have hE0 : 0 ≤ E := by linarith
  have hAddLeLog : ((e : ℕ) + 1 : ℝ) * ((N : ℝ) / (p : ℝ) ^ (n - 1) + inrGt) ≤ k :=
    (mul_le_mul_of_nonneg_left hDE (by linarith)).trans naturalInProof_42
  have hPowIdentity_360 : E ≤ k := by nlinarith
  have hUnivGtGood_2 : (g + 1) * p ^ (n - 1) ≤ N := by
    have h1 := (le_div_iff₀ hs0).1 hCoeffLeN
    exact_mod_cast h1
  have hAlgebraMapEqMulMem : ∀ b' : Fin n → ℕ, ∏ i : Fin n, W.coeff i ^ b' i ∈ smDep p (fun _ : ValueVariables R => n)
      (ResGeo.PFC p) 1 (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, b' i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1))) := by
    intro b'
    refine weakenFilterIndex (productInLayer Finset.univ _ (fun i : Fin n => (b' i : ℝ) *
      ((((e : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((i : ℕ) + 1) / (p : ℝ) ^ n))
      fun i _ => powDep (coordinateLayerEstimate n _ _ _ i) (b' i)) (le_of_eq ?_)
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_div_assoc, normalizePrimePowers hn]
    ring
  have hCoeffMemSubmoduleDep : ∀ c' : Fin n → ℕ, ∏ i : Fin n, ρ.coeff i ^ c' i ∈ smDep p (fun _ : ValueVariables R => n)
      (ResGeo.PFC p) 1 (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, c' i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1))) := by
    intro c'
    refine weakenFilterIndex (productInLayer Finset.univ _ (fun i : Fin n => (c' i : ℝ) *
      ((((e : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((i : ℕ) + 1) / (p : ℝ) ^ n))
      fun i _ => powDep (coordinateLayerMembership n _ _ _ _ i) (c' i)) (le_of_eq ?_)
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_div_assoc, normalizePrimePowers hn]
    ring
  set submoduleInProof_30 := ∏ v : {v : inrE (fun _ : ValueVariables R => n) // ¬ v.1.1 = Sum.inl 2},
    (X v.1 : psIdl (ResGeo.PFC p) fun _ : ValueVariables R => n) ^ a v.1 with subfieldInProof_133
  have sqrtCard_3 : submoduleInProof_30 ∈ smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 inrGt :=
    productInLayer _ _ _ fun v _ => powDep (depIffSupp.2 fun b hb => (depIffSupp2.1 (includeIdealLayer v.1) b hb).le) (a v.1)
  have hmono : (monomial a (1 : ResGeo.PFC p) : psIdl (ResGeo.PFC p) fun _ : ValueVariables R => n) =
      (∏ j : Fin n, (W + ρ).coeff j ^ a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩) * submoduleInProof_30 := by
    rw [hAevalIdentity_63, subfieldInProof_133]
    exact monomialByFiber n (Sum.inl 2) a
  have hspanImpl := wittExpansionByDigits (K := ResGeo.PFC p) n W ρ
    (fun j : Fin n => a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩)
  have hv0Impl : 0 < n := by omega
  have hEqInProof_34 : grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p)
      (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (ValueVariables R) ℤ)) =
      X (⟨(Sum.inr (e, 0), 0), hv0Impl⟩ : inrE fun _ : ValueVariables R => n) ^ p ^ (n - 1) := by
    simp only [grpOver, map_X, aeval_X]
    rw [coordinateAtDepth (Sum.inr (e, 0)) hv0Impl] <;> exact rfl
  rw [hEqInProof_34, hmono]
  revert hspanImpl
  generalize (∏ j : Fin n, (W + ρ).coeff j ^ a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩) = z
  intro hz
  induction hz using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  | mem z hz =>
    obtain ⟨b, c, hbc, rfl⟩ := hz
    have hsum : (∑ i : Fin n, b i * p ^ (i : ℕ)) + ∑ i : Fin n, c i * p ^ (i : ℕ) = N := by
      rw [hXIdentity_2, ← hbc, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsplit : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * submoduleInProof_30 =
        (∏ i : Fin n, ρ.coeff i ^ c i) * ((∏ i : Fin n, W.coeff i ^ b i) * submoduleInProof_30) := by
      rw [Finset.prod_mul_distrib]; ring
    have hCoeffMembership_2 : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * submoduleInProof_30 ∈
        smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 k := by
      rw [hsplit]
      refine weakenFilterIndex (mulDep (hCoeffMemSubmoduleDep c) (mulDep (hAlgebraMapEqMulMem b) sqrtCard_3)) ?_
      refine le_trans ?_ hAddLeLog
      have hN' : ((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) + ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) = N := by
        exact_mod_cast hsum
      have key : ((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1)) +
          (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1)) + inrGt) =
          ((e : ℕ) + 1 : ℝ) * ((N : ℝ) / (p : ℝ) ^ (n - 1)) + inrGt := by
        rw [← hN', add_div]; ring
      have h3 : inrGt ≤ ((e : ℕ) + 1 : ℝ) * inrGt := by nlinarith
      rw [key]; nlinarith
    by_cases hc : p ^ (n - 1) ≤ ∑ i : Fin n, c i * p ^ (i : ℕ)
    ·
      rw [hsplit]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_right ?_) ?_
      · set finsuppEquivFunOnFinite_3 := ∏ i : Fin n, (X (⟨(Sum.inr e, (i : ℕ)), i.2⟩ : inrE fun _ : RelationIndex R => n) :
          psIdl (ResGeo.PFC p) fun _ : RelationIndex R => n) ^ c i with subfieldInProof_134
        have logHeightLeFinrank : ev (ResGeo.PFC p) (fun _ : RelationIndex R => n) (specializeCarrier p n R F) finsuppEquivFunOnFinite_3 =
            ∏ i : Fin n, ρ.coeff i ^ c i := by
          rw [subfieldInProof_134, map_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [map_pow, coefficientAfterSpecialization, hrel]
        have hrm := productInSecondLayer (p := p) Finset.univ (fun i : Fin n => (X (⟨(Sum.inr e, (i : ℕ)), i.2⟩ :
          inrE fun _ : RelationIndex R => n) : psIdl (ResGeo.PFC p) fun _ : RelationIndex R => n) ^ c i)
          (fun i => (c i : ℝ) * natBd p (dep := fun _ : RelationIndex R => n) ⟨(Sum.inr e, (i : ℕ)), i.2⟩)
          fun i _ => powDep2 (includeIdealLayer _) (c i)
        have hγ : ∑ i : Fin n, (c i : ℝ) * natBd p (dep := fun _ : RelationIndex R => n) ⟨(Sum.inr e, (i : ℕ)), i.2⟩ =
            ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) := by
          push_cast
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [degreeAtLevel hn]; ring
        have hc' : (p : ℝ) ^ (n - 1) ≤ ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast hc
        have cardInProof_126 : ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) ≤ N := by exact_mod_cast (hsum ▸ Nat.le_add_left _ _)
        have hgeImpl : 1 ≤ ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) := (one_le_div hs0).2 hc'
        have hle : ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ k := by
          have := div_le_div_of_nonneg_right cardInProof_126 hs0.le
          linarith
        rw [← logHeightLeFinrank]
        refine Submodule.mem_map_of_mem (f := (ev (ResGeo.PFC p) (fun _ : RelationIndex R => n)
          (specializeCarrier p n R F)).toLinearMap) (Submodule.mem_inf.2 ⟨?_, ?_⟩)
        · exact depIffSupp3.2 fun x hx => by rw [depIffSupp2.1 hrm x hx, hγ]; exact hgeImpl
        · exact depIffSupp.2 fun x hx => by rw [depIffSupp2.1 hrm x hx, hγ]; exact hle
      · refine weakenFilterIndex (mulDep (hAlgebraMapEqMulMem b) sqrtCard_3) ?_
        refine le_trans ?_ hAddLeLog
        have isIntegralAdjoin_72 : ((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) ≤ N := by exact_mod_cast (hsum ▸ Nat.le_add_right _ _)
        have h4 := div_le_div_of_nonneg_right isIntegralAdjoin_72 hs0.le
        have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ (e : ℕ) + 1 by linarith)
        have h3 : inrGt ≤ ((e : ℕ) + 1 : ℝ) * inrGt := by nlinarith
        nlinarith
    ·
      push_neg at hc
      have hwb : g * p ^ (n - 1) ≤ ∑ i : Fin n, b i * p ^ (i : ℕ) := by nlinarith
      set v0 : inrE (fun _ : ValueVariables R => n) := ⟨(Sum.inr (e, 0), 0), hv0Impl⟩ with elimInrInr
      have hdvd : (X v0 : psIdl (ResGeo.PFC p) fun _ : ValueVariables R => n) ^ (p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g)) ∣
          ∏ i : Fin n, W.coeff i ^ b i := by
        by_cases hμ : (e : ℕ) ≤ n - 1
        · rw [Nat.sub_eq_zero_of_le hμ, zero_mul, mul_zero, pow_zero]
          exact one_dvd _
        · push_neg at hμ
          have hdi : ∀ i : Fin n, (X v0 : psIdl (ResGeo.PFC p) fun _ : ValueVariables R => n) ^
              (((e : ℕ) - (n - 1)) * p ^ (i : ℕ)) ∣ W.coeff i := fun i => by
            have h1 := hW p (ValueVariables R) (fun _ => n) (Sum.inr (e, 0)) (Sum.inr (e, 1)) e i i.2 (by omega)
            rw [Ideal.mem_span_singleton] at h1
            exact dvd_trans (pow_dvd_pow _ (Nat.mul_le_mul_right _ (by omega))) h1
          have h2 := Finset.prod_dvd_prod_of_dvd (s := Finset.univ)
            (fun i : Fin n => (X v0 : psIdl (ResGeo.PFC p) fun _ : ValueVariables R => n) ^
              (((e : ℕ) - (n - 1)) * p ^ (i : ℕ) * b i))
            (fun i : Fin n => W.coeff i ^ b i) fun i _ => by rw [pow_mul]; exact pow_dvd_pow_of_dvd (hdi i) _
          rw [Finset.prod_pow_eq_pow_sum] at h2
          refine dvd_trans (pow_dvd_pow _ ?_) h2
          rw [show ∑ i : Fin n, ((e : ℕ) - (n - 1)) * p ^ (i : ℕ) * b i =
              ((e : ℕ) - (n - 1)) * ∑ i : Fin n, b i * p ^ (i : ℕ) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
          calc p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g) = ((e : ℕ) - (n - 1)) * (g * p ^ (n - 1)) := by ring
            _ ≤ ((e : ℕ) - (n - 1)) * ∑ i : Fin n, b i * p ^ (i : ℕ) := Nat.mul_le_mul_left _ hwb
      obtain ⟨t, ht⟩ := hdvd
      have hfac : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * submoduleInProof_30 =
          (X v0 ^ p ^ (n - 1)) ^ (((e : ℕ) - (n - 1)) * g) * (t * (∏ i : Fin n, ρ.coeff i ^ c i) * submoduleInProof_30) := by
        rw [hsplit, ht, ← pow_mul]; ring
      rw [hfac]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine filteredProductMembership (a := Finsupp.single v0 (p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g)))
        (fun _ => zero_le_one) ?_
      rw [← X_pow_eq_monomial, pow_mul, ← hfac]
      exact hCoeffMembership_2
/-- 从单项式的像和子模封闭性验证求值约束。 原名 w439130.v447140.w387498。-/
theorem proveDerivativeImage (hW : coordinateIdealCondition) : derivativeImageCondition := by
  intro p _ n k R F g e E P hn naturalInProof_42 hP
  classical
  obtain ⟨hpreimageSub, boundedDegree_141⟩ := Submodule.mem_inf.1 hP
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : ResGeo.PFC p) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm]
  exact Submodule.smul_mem _ _
    (monomialInLayer hW F g e E hn naturalInProof_42 a (depIffSupp.1 hpreimageSub a ha) (depIffSupp3.1 boundedDegree_141 a ha))
end Arithmetic.Roth
end
end

/- P.M13215 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.ElimInr
   直接导入 P.M96165。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 把给定的层指标嵌入首个原变量。 原名 w439130.v447140.w962950。-/
def embedFirstSlot (R : ℕ) {n : ℕ} (v : inrE fun _ : Option (Fin 3) => n) : inrE fun _ : RelationIndex R => n :=
  ⟨(Sum.inl 0, v.1.2), v.2⟩
/-- 按可选标签指定扩张后的变量坐标。 原名 w439130.v447140.w033935。-/
def embedOptionalSlot (R : ℕ) {n : ℕ} (v : inrE fun _ : Option (Fin 3) => n) : inrE fun _ : ValueVariables R => n :=
  ⟨(Option.elim v.1.1 (extendOriginalIndex R 0) (extendOriginalIndex R), v.1.2), v.2⟩
/-- 将指数沿嵌入推前后比较权重。 原名 w439130.v447140.w772912。-/
private theorem weightUnderEmbedding {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {naturalInProof_37 : ι' → ℕ} (ω : ι → ℝ) (ω' : ι' → ℝ)
    (f : inrE dep → inrE naturalInProof_37) (a : ProjH dep)
    (hf : ∀ v ∈ a.support, ω' (f v).1.1 * natBd p (f v) = ω v.1.1 * natBd p v) :
    idlEqP p ω' (Finsupp.mapDomain f a) = idlEqP p ω a := by
  simp only [idlEqP, Finsupp.weight_apply]
  refine (Finsupp.sum_mapDomain_index
    (h := fun (i : {v : ι' × ℕ // v.2 < naturalInProof_37 v.1}) (c : ℕ) => c • (ω' i.1.1 * natBd p (dep := naturalInProof_37) i))
    (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)).trans ?_
  exact Finsupp.sum_congr fun v hvAux => by rw [hf v hvAux]
/-- 过滤掉指定变量以外的项再计算权。 原名 w439130.v447140.w927584。-/
private theorem filteredWeightIdentity {p : ℕ} [Fact p.Prime] {n : ℕ} (a : ProjH fun _ : Option (Fin 3) => n) :
    idlEqP p newCoordinateWeight (a.filter fun v => v.1.1 = none) = idlEqP p newCoordinateWeight a := by
  classical
  conv_rhs => rw [← Finsupp.filter_add_filter_not a (fun v => v.1.1 = none)]
  rw [mLeAdd]
  suffices h : idlEqP p newCoordinateWeight (a.filter fun v => ¬ v.1.1 = none) = 0 by rw [h, add_zero]
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v hvAux => ?_
  rw [Finsupp.support_filter, Finset.mem_filter] at hvAux
  have h0 : newCoordinateWeight v.1.1 = 0 := by simp [newCoordinateWeight, hvAux.2]
  rw [h0, zero_mul, smul_zero]
/-- 从权重分解推出两个子模相交后的估计。 原名 w439130.v447140.w701706。-/
theorem proveIntersectionImage : IntersectionImageCondition := by
  classical
  intro p _ n d k R F Q E hd _ naturalInProof_42 hQ
  obtain ⟨hE, hg⟩ := Submodule.mem_inf.1 hQ
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hEvalEqZero : ∀ l, newCoordinateWeight l ≤ enlargedCoordinateWeights d l := fun l => by
    unfold newCoordinateWeight enlargedCoordinateWeights; split_ifs <;> linarith
  have hw1 : ∀ l, (1 : Option (Fin 3) → ℝ) l ≤ enlargedCoordinateWeights d l := fun l => by
    unfold enlargedCoordinateWeights; split_ifs <;> simp [hd']
  have hw0 : ∀ l, 0 ≤ enlargedCoordinateWeights d l := fun l => by
    unfold enlargedCoordinateWeights; split_ifs <;> linarith
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hsmImpl : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : ResGeo.PFC p) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hsmImpl, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have haE : idlEqP p (enlargedCoordinateWeights d) a = E := depIffSupp2.1 hE a ha
  have hagImpl : 1 ≤ idlEqP p newCoordinateWeight a := depIffSupp3.1 hg a ha
  set elimMono := a.filter fun v => v.1.1 = none with elimMonoFilter
  set maximalSubsetQ := a.filter fun v => ¬ v.1.1 = none with filterInProof_62
  have hsplit : idlEqP p (enlargedCoordinateWeights d) a = idlEqP p (enlargedCoordinateWeights d) elimMono + idlEqP p (enlargedCoordinateWeights d) maximalSubsetQ := by
    rw [← mLeAdd, elimMonoFilter, filterInProof_62, Finsupp.filter_add_filter_not]
  have hElimMonoEqDegreeNonneg : 0 ≤ idlEqP p (enlargedCoordinateWeights d) elimMono := degNonneg hw0 elimMono
  have hElimMonoEqBy : idlEqP p newCoordinateWeight elimMono ≤ k := by
    rw [filteredWeightIdentity]
    exact (suppLeSumLe hEvalEqZero a).trans (haE.trans_le naturalInProof_42)
  have hByIdentity_813 : idlEqP p 1 maximalSubsetQ ≤ k := by
    refine (suppLeSumLe hw1 maximalSubsetQ).trans ?_
    linarith
  rw [optionalSubstitution, aeval_monomial, map_one, one_mul,
    ← Finsupp.prod_filter_mul_prod_filter_not (fun v => v.1.1 = none)]
  refine Submodule.mul_mem_mul ?_ ?_
  ·
    have hdegImpl : idlEqP p 1 (Finsupp.mapDomain (embedFirstSlot R) elimMono) = idlEqP p newCoordinateWeight elimMono := by
      refine weightUnderEmbedding newCoordinateWeight 1 (embedFirstSlot R (n := n)) elimMono fun v hvAux => ?_
      rw [elimMonoFilter, Finsupp.support_filter, Finset.mem_filter] at hvAux
      have h1 : newCoordinateWeight v.1.1 = 1 := by simp [newCoordinateWeight, hvAux.2]
      rw [h1, Pi.one_apply]
      rfl
    refine Submodule.mem_map.2 ⟨monomial (Finsupp.mapDomain (embedFirstSlot R) elimMono) 1,
      Submodule.mem_inf.2 ⟨depIffSupp3.2 fun b hb => ?_, depIffSupp.2 fun b hb => ?_⟩, ?_⟩
    · rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [hdegImpl, filteredWeightIdentity]
      exact hagImpl
    · rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [hdegImpl]
      exact hElimMonoEqBy
    · rw [AlgHom.toLinearMap_apply, ev, aeval_monomial, map_one, one_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      refine Finsupp.prod_congr fun v hvAux => ?_
      rw [elimMonoFilter, Finsupp.support_filter, Finset.mem_filter] at hvAux
      obtain ⟨⟨l, j⟩, hj⟩ := v
      obtain rfl : l = none := hvAux.2
      rfl
  ·
    have key : monomial (Finsupp.mapDomain (embedOptionalSlot R) maximalSubsetQ) (1 : ResGeo.PFC p) ∈
        smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 k := by
      refine depIffSupp.2 fun b hb => ?_
      rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [weightUnderEmbedding 1 1 (embedOptionalSlot R (n := n)) maximalSubsetQ fun v _ => rfl]
      exact hByIdentity_813
    convert key using 1
    rw [monomial_eq, C_1, one_mul,
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    refine Finsupp.prod_congr fun v hvAux => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at hvAux
    obtain ⟨⟨l, j⟩, hj⟩ := v
    obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 hvAux.2
    rfl
end Arithmetic.Roth
end
end

/- P.M13869 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.SubfieldWittVector
   直接导入 P.M25128、P.M04901。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 计算 Witt 坐标特化后消失的分量。 原名 w439130.v447140.w962227。-/
theorem vanishingWittLayer {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {n : ℕ}
    (z : ι → ℤ) (ρ : MvPolynomial ι ℤ) (hρ : eval z ρ = 0) {i : ℕ} (hi : i < n) :
    ev K (fun _ : ι => n) (wittVec2 p K z) ((aeval (aevalId p (fun _ : ι => n) K) ρ).coeff i) = 0 := by
  set φ : psIdl K (fun _ : ι => n) →+* K := (ev K (fun _ : ι => n) (wittVec2 p K z)).toRingHom with hφ
  set T : WittVector p (psIdl K fun _ : ι => n) →+* TruncatedWittVector p n K :=
    (WittVector.truncate (p := p) n).comp (WittVector.map φ) with hT
  have huni : ∀ l, T (aevalId p (fun _ : ι => n) K l) = WittVector.truncate (p := p) n (wittVec2 p K z l) := by
    intro l
    apply TruncatedWittVector.ext
    intro j
    simp only [hT, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, aevalId,
      WittVector.coeff_mk, dif_pos j.isLt, hφ, ev]
    exact aeval_X _ _
  have key : T (aeval (aevalId p (fun _ : ι => n) K) ρ) = 0 := by
    rw [ArFm.mvP7, funext huni, ← ArFm.mvP7, ArFm.evalEqEval6, hρ, Int.cast_zero,
      map_zero]
  have hc := congrArg (TruncatedWittVector.coeff (⟨i, hi⟩ : Fin n)) key
  simp only [hT, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, hφ,
    AlgHom.coe_toRingHom, TruncatedWittVector.coeff_zero] at hc
  exact hc
/-- 利用同态与求值相容证明多项式像为零。 原名 w439130.v447140.w735246。-/
theorem specializationZero {p : ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S] {ι : Type}
    {dep : ι → ℕ} {A : Type} [CommRing A] [Algebra K A] (φ : A →ₐ[K] S) (f : inrE dep → A) (hf : ∀ v, φ (f v) = 0)
    (Q : psIdl K dep) (hQ : Q ∈ smDep3 p dep K 1 1) : φ (aeval f Q) = 0 := by
  have h0 : Q.coeff 0 = 0 := by
    by_contra h
    have hmem : (0 : ProjH dep) ∈ (Q.support : Set (ProjH dep)) := by simpa [MvPolynomial.mem_support_iff] using h
    have := ((mem_restrictSupport_iff K).1 hQ) hmem
    simp only [Set.mem_setOf_eq, idlEqP, map_zero] at this
    exact absurd this (by norm_num)
  rw [comp_aeval_apply, show (fun v => φ (f v)) = 0 from funext hf, aeval_zero]
  exact (congrArg (algebraMap K S) h0).trans (map_zero _)
/-- 合并逐分量的零值判据证明指定求值消失。 原名 w439130.v447140.w142041。-/
theorem proveWittVanishing : polynomialAtWittZero := by
  intro p _ n k R F z P _ hz hP
  set φ := ev (ResGeo.PFC p) (fun _ : ValueVariables R => n) (wittVec2 p (ResGeo.PFC p) z) with hφ
  have h0 : sm15 p (ResGeo.PFC p) n k (specializeCarrier p n R F) ≤ LinearMap.ker φ.toLinearMap := by
    rintro _ ⟨Q, hQ, rfl⟩
    rw [LinearMap.mem_ker]
    exact specializationZero φ _
      (fun v => vanishingWittLayer z _ (hz v.1.1) v.2) Q (Submodule.mem_inf.1 hQ).1
  have hle : sm15 p (ResGeo.PFC p) n k (specializeCarrier p n R F) *
      smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 k ≤ LinearMap.ker φ.toLinearMap := by
    refine Submodule.mul_le.2 fun a ha b _ => ?_
    have ha' := h0 ha
    rw [LinearMap.mem_ker] at ha' ⊢
    simp only [AlgHom.toLinearMap_apply] at ha' ⊢
    rw [map_mul, ha', zero_mul]
  have := hle hP
  rwa [LinearMap.mem_ker] at this
end Arithmetic.Roth
end
end

/- P.M38481 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.ArithmeticRoth2
   直接导入 P.M48432。-/
section
noncomputable section
namespace Arithmetic.Roth
/-- 取以自然数向量为左端点、各边长为一的半开盒。 原名 w439130.v447140.w848755。-/
private def latticeCell {N : ℕ} (m : Fin N → ℕ) : Set (Fin N → ℝ) :=
  Set.univ.pi fun j => Set.Ico (m j : ℝ) (m j + 1)
/-- 逐坐标展开格点盒的成员条件。 原名 w439130.v447140.w659813。-/
private theorem memLatticeCell {N : ℕ} {m : Fin N → ℕ} {u : Fin N → ℝ} :
    u ∈ latticeCell m ↔ ∀ j, (m j : ℝ) ≤ u j ∧ u j < m j + 1 := by
  simp [latticeCell]
/-- 使用有限维乘积的可测性证明盒可测。 原名 w439130.v447140.w034586。-/
private theorem measurableLatticeCell {N : ℕ} (m : Fin N → ℕ) : MeasurableSet (latticeCell m) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico
/-- 逐坐标计算区间长度，得每个单位盒体积为一。 原名 w439130.v447140.w272460。-/
private theorem latticeCellVolume {N : ℕ} (m : Fin N → ℕ) :
    MeasureTheory.volume (latticeCell m) = 1 := by
  rw [latticeCell, Real.volume_pi_Ico]
  simp
/-- 不同格点的半开盒不交，因此有限并的体积为格点数。 原名 w439130.v447140.w450372。-/
private theorem cellUnionVolume {N : ℕ} (S : Finset (Fin N → ℕ)) :
    MeasureTheory.volume (⋃ m ∈ S, latticeCell m) = S.card := by
  have hdisj : (S : Set (Fin N → ℕ)).PairwiseDisjoint latticeCell := by
    intro a _ b _ hNeInProof
    refine Set.disjoint_left.mpr fun u hu hu' => hNeInProof (funext fun j => ?_)
    obtain ⟨h₁, h₂⟩ := memLatticeCell.mp hu j
    obtain ⟨h₃, h₄⟩ := memLatticeCell.mp hu' j
    have h₅ : a j < b j + 1 := by exact_mod_cast h₁.trans_lt h₄
    have h₆ : b j < a j + 1 := by exact_mod_cast h₃.trans_lt h₂
    omega
  rw [MeasureTheory.measure_biUnion_finset hdisj fun m _ => measurableLatticeCell m]
  simp [latticeCellVolume]
/-- 各加权项非负，单项不超过总和。 原名 w439130.v447140.w428280。-/
private theorem singleWeightLeSum {N : ℕ} {w u : Fin N → ℝ} (hw : ∀ j, 0 < w j) (hu : ∀ j, 0 ≤ u j)
    (j : Fin N) : w j * u j ≤ ∑ k, w k * u k :=
  Finset.single_le_sum (f := fun k => w k * u k) (fun k _ => mul_nonneg (hw k).le (hu k))
    (Finset.mem_univ j)
/-- 以正权重给出各坐标上界，从而确定有限格点集。 原名 w439130.v447140.w981902。-/
private theorem finiteLatticeSlice {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 < w j) (E : ℝ) :
    {m : Fin N → ℕ | ∑ j, w j * m j ≤ E}.Finite := by
  refine (Set.Finite.pi' fun j => Set.finite_Iic ⌈E / w j⌉₊).subset fun m hm j => ?_
  have h : w j * m j ≤ E :=
    (singleWeightLeSum (u := fun k => (m k : ℝ)) hw (fun k => Nat.cast_nonneg _) j).trans hm
  have h' : (m j : ℝ) ≤ E / w j := by
    rw [le_div_iff₀ (hw j)]
    linarith
  exact Nat.cast_le.mp (h'.trans (Nat.le_ceil _))
/-- 正权单纯形有界，故其测度有限。 原名 w439130.v447140.w744946。-/
private theorem finiteSimplexMeasure {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 < w j) (E : ℝ)
    (P : (Fin N → ℝ) → Prop) :
    MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E ∧ P u} ≠ ⊤ := by
  refine ne_top_of_le_ne_top
    (isCompact_univ_pi fun j => isCompact_Icc (a := (0 : ℝ)) (b := E / w j)).measure_lt_top.ne
    (MeasureTheory.measure_mono fun u hu => ?_)
  refine Set.mem_univ_pi.mpr fun j => ⟨hu.1 j, ?_⟩
  rw [le_div_iff₀ (hw j), mul_comm]
  exact (singleWeightLeSum hw hu.1 j).trans hu.2.1
/-- 由逐坐标下整覆盖加权单纯形，以格点数控制体积。 原名 w439130.v447140.w277280。-/
theorem volumeLeLatticeCount (N : ℕ) (w : Fin N → ℝ) (E : ℝ) (hw : ∀ j, 0 < w j) :
    (MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E}).toReal ≤
      ({m : Fin N → ℕ | ∑ j, w j * m j ≤ E}.ncard : ℝ) := by
  have hfin := finiteLatticeSlice hw E
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hle : MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E} ≤
      (hfin.toFinset.card : ENNReal) := by
    rw [← cellUnionVolume]
    refine MeasureTheory.measure_mono fun u hu => ?_
    have hm : ∀ j, ((⌊u j⌋₊ : ℕ) : ℝ) ≤ u j ∧ u j < (⌊u j⌋₊ : ℕ) + 1 := fun j =>
      ⟨Nat.floor_le (hu.1 j), Nat.lt_floor_add_one _⟩
    have hmem : (fun j => ⌊u j⌋₊) ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hm j).1 (hw j).le).trans hu.2
    exact Set.mem_biUnion hmem (memLatticeCell.mpr hm)
  simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hle
/-- 并起格点单位盒，以略增厚的单纯形切片控制计数。 原名 w439130.v447140.w470466。-/
theorem sliceCountLeVolume (N : ℕ) (w : Fin N → ℝ) (X : Finset (Fin N)) (E V : ℝ)
    (hw : ∀ j, 0 < w j) :
    ({m : Fin N → ℕ | ∑ j, w j * m j ≤ E ∧ ∑ j ∈ X, w j * m j < V}.ncard : ℝ) ≤
      (MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E + ∑ j, w j ∧
        ∑ j ∈ X, w j * u j < V + ∑ j ∈ X, w j}).toReal := by
  have hfin : {m : Fin N → ℕ | ∑ j, w j * m j ≤ E ∧ ∑ j ∈ X, w j * m j < V}.Finite :=
    (finiteLatticeSlice hw E).subset fun m hm => hm.1
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hle : (hfin.toFinset.card : ENNReal) ≤ MeasureTheory.volume {u : Fin N → ℝ |
      (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E + ∑ j, w j ∧
        ∑ j ∈ X, w j * u j < V + ∑ j ∈ X, w j} := by
    rw [← cellUnionVolume]
    refine MeasureTheory.measure_mono (Set.iUnion₂_subset fun m hm u hu => ?_)
    rw [Set.Finite.mem_toFinset] at hm
    have hc := memLatticeCell.mp hu
    have hupImpl : ∀ j, w j * u j ≤ w j * m j + w j := fun j => by
      have := mul_le_mul_of_nonneg_left (hc j).2.le (hw j).le
      linarith
    refine ⟨fun j => (Nat.cast_nonneg _).trans (hc j).1, ?_, ?_⟩
    · calc ∑ j, w j * u j ≤ ∑ j, (w j * m j + w j) := Finset.sum_le_sum fun j _ => hupImpl j
        _ = ∑ j, w j * m j + ∑ j, w j := Finset.sum_add_distrib
        _ ≤ E + ∑ j, w j := by linarith [hm.1]
    · calc ∑ j ∈ X, w j * u j ≤ ∑ j ∈ X, (w j * m j + w j) :=
            Finset.sum_le_sum fun j _ => hupImpl j
        _ = ∑ j ∈ X, w j * m j + ∑ j ∈ X, w j := Finset.sum_add_distrib
        _ < V + ∑ j ∈ X, w j := by linarith [hm.2]
  have hSumIdentity_69 := finiteSimplexMeasure hw (E + ∑ j, w j) fun u => ∑ j ∈ X, w j * u j < V + ∑ j ∈ X, w j
  simpa using ENNReal.toReal_mono hSumIdentity_69 hle
/-- 组合覆盖关系与有限测度换算，得到格点计数与体积的比较。 原名 w439130.v447140.w526638。-/
theorem deriveSimplexCover : WeightedSimplexCover := fun N w X E V hw =>
  ⟨volumeLeLatticeCount N w E hw, sliceCountLeVolume N w X E V hw⟩
end Arithmetic.Roth
end
end

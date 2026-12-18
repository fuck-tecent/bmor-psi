import Mathlib
import Conjectures.Goldbach.AlreadRidoutPlaces.PrimeSpecialization

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 检查约化后的系数不消失与无重因子条件。 -/

/- P.M75078 → P.AbcPolynomialMethod.WeightedBinaryForms.HgoodCastNeZero
   直接导入 P.M53251、P.M67784。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open APF APF.PPM.WCP MvPolynomial
section
variable (p : ℕ) [Fact p.Prime]
/-- 两层坐标中底层的归一化权是素数的倒数。 原名 w439130.v447140.w851393.w460898。-/
theorem lowCoordWeight (i : Fin 2) : natBd p (coordIndex i 0) = 1 / (p : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (((0 : Fin 2) : ℕ) + 1) / (p : ℝ) ^ 2 = 1 / p
  rw [Fin.val_zero, zero_add, pow_one, pow_two, div_mul_eq_div_div, div_self hp]
/-- 两层坐标中上层的归一化权等于一。 原名 w439130.v447140.w851393.w031296。-/
theorem highCoordWeight (i : Fin 2) : natBd p (coordIndex i 1) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (((1 : Fin 2) : ℕ) + 1) / (p : ℝ) ^ 2 = 1
  rw [Fin.val_one]
  exact div_self (pow_ne_zero _ hp)
/-- 底层变量的 k 次幂带有 k 倍的归一化列权。 原名 w439130.v447140.w851393.w279411。-/
theorem lowPowerWeight (a b : ℕ) (i : Fin 2) (k : ℕ) :
    (X (coordIndex i 0) ^ k : psIdl (PrimeClosure p) twoDepths) ∈ smDep2 p twoDepths (PrimeClosure p) (binaryWeights a b) (k * (binaryWeights a b i / p)) := by
  have h := powDep2 (SuppWt.variableHomogeneous (p := p) (K := PrimeClosure p) (binaryWeights a b) (coordIndex i 0)) k
  rw [lowCoordWeight, mul_one_div] at h
  exact h
/-- 上层坐标的权就是其所在列的权。 原名 w439130.v447140.w851393.w599096。-/
theorem highVariableWeight (a b : ℕ) (i : Fin 2) :
    (X (coordIndex i 1) : psIdl (PrimeClosure p) twoDepths) ∈ smDep2 p twoDepths (PrimeClosure p) (binaryWeights a b) (binaryWeights a b i) := by
  have h := SuppWt.variableHomogeneous (p := p) (K := PrimeClosure p) (binaryWeights a b) (coordIndex i 1)
  rw [highCoordWeight, mul_one] at h
  exact h
/-- 底层嵌入把二元齐次式的权除以素数。 原名 w439130.v447140.w851393.w899699。-/
theorem lowEmbeddingWeight {a b w : ℕ} {f : BinaryRing p} (hf : f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w) :
    lo p f ∈ smDep2 p twoDepths (PrimeClosure p) (binaryWeights a b) ((w : ℝ) / p) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hw : Finsupp.weight (Arithmetic.Roth.wt a b) m = w := hf (mem_support_iff.1 hm)
  have hw' : ((m 0 * a + m 1 * b : ℕ) : ℝ) = w := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp [Arithmetic.Roth.wt]
  have hmonImpl : lo p (monomial m (f.coeff m)) = f.coeff m • (X (coordIndex 0 0) ^ m 0 * X (coordIndex 1 0) ^ m 1) := by
    rw [smul_eq_C_mul, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [lo]
  rw [hmonImpl]
  refine Submodule.smul_mem _ _ ?_
  have h := mulDep3 (lowPowerWeight p a b 0 (m 0)) (lowPowerWeight p a b 1 (m 1))
  have e0 : binaryWeights a b 0 = (a : ℝ) := rfl
  have e1 : binaryWeights a b 1 = (b : ℝ) := rfl
  have hd : (w : ℝ) / p = (m 0 : ℝ) * (binaryWeights a b 0 / p) + (m 1 : ℝ) * (binaryWeights a b 1 / p) := by
    rw [← hw', e0, e1]
    push_cast
    ring
  rw [hd]
  exact h
/-- 交叉坐标的总权为两列权之和。 原名 w439130.v447140.w851393.w965364。-/
theorem crossWeight (a b : ℕ) : crossCoordinate p a b ∈ smDep2 p twoDepths (PrimeClosure p) (binaryWeights a b) ((a : ℝ) + b) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hx : ∀ i j : Fin 2, (X (coordIndex i 0) ^ p * X (coordIndex j 1) : psIdl (PrimeClosure p) twoDepths) ∈
      smDep2 p twoDepths (PrimeClosure p) (binaryWeights a b) (binaryWeights a b i + binaryWeights a b j) := by
    intro i j
    have h := mulDep3 (lowPowerWeight p a b i p) (highVariableWeight p a b j)
    have hd : binaryWeights a b i + binaryWeights a b j = (p : ℝ) * (binaryWeights a b i / p) + binaryWeights a b j := by
      rw [mul_div_cancel₀ _ hp]
    rw [hd]
    exact h
  have e : ((a : ℝ) + b) = binaryWeights a b 1 + binaryWeights a b 0 := by
    show (a : ℝ) + b = b + a
    ring
  have e' : ((a : ℝ) + b) = binaryWeights a b 0 + binaryWeights a b 1 := rfl
  unfold crossCoordinate
  refine Submodule.sub_mem _ ?_ ?_
  · rw [mul_assoc, C_mul', e]
    exact Submodule.smul_mem _ _ (hx 1 0)
  · rw [mul_assoc, C_mul', e']
    exact Submodule.smul_mem _ _ (hx 0 1)
/-- 辅助常多项式的提升等于对其系数作底层嵌入。 原名 w439130.v447140.w851393.w215322。-/
theorem liftConstant (a b : ℕ) (f : BinaryRing p) : liftAux p a b (Polynomial.C f) = lo p f := by
  show Polynomial.eval₂ (lo p).toRingHom (crossCoordinate p a b) (Polynomial.C f) = lo p f
  rw [Polynomial.eval₂_C]
  rfl
/-- 由系数权及交叉坐标的权控制提升后的总权。 原名 w439130.v447140.w851393.w192954。-/
theorem auxiliaryWeight {a b E : ℕ} {Q : AuxPoly p} (hQ : WeightedCoeffs p a b E Q) :
    liftAux p a b Q ∈ smDep2 p twoDepths (PrimeClosure p) (binaryWeights a b) ((E : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show Polynomial.eval₂ (lo p).toRingHom (crossCoordinate p a b) Q ∈ _
  rw [Polynomial.eval₂_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h0 : Q.coeff i = 0
  · rw [h0, map_zero, zero_mul]
    exact Submodule.zero_mem _
  · have hle : p * (a + b) * i ≤ E := by
      by_contra hlt
      exact h0 ((hQ i).2 (lt_of_not_ge hlt))
    have h1 := mulDep3 (lowEmbeddingWeight p (hQ i).1) (powDep2 (crossWeight p a b) i)
    have hd : (E : ℝ) / p = ((E - p * (a + b) * i : ℕ) : ℝ) / p + i * ((a : ℝ) + b) := by
      rw [Nat.cast_sub hle]
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h1
end
/-- 对二元齐次式逐系数施加环同态后仍有原来的权。 原名 w439130.v447140.w851393.w183140。-/
theorem mapFormWeight {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) : (map f φ).IsWeightedHomogeneous w n := by
  intro m hm
  rw [coeff_map] at hm
  exact h fun h0 => hm (by rw [h0, map_zero])
/-- 计算二元式偏导后的加权次数。 原名 w439130.v447140.w851393.w814287。-/
theorem partialFormWeight {R : Type} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) :
    (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega
/-- 将整系数式中的各指数乘以素数，权也乘以该素数。 原名 w439130.v447140.w851393.w814171。-/
private theorem expandIntegerWeight (p : ℕ) {w : Fin 2 → ℕ} {n : ℕ} {φ : MvPolynomial (Fin 2) ℤ}
    (h : φ.IsWeightedHomogeneous w n) : (expand p φ).IsWeightedHomogeneous w (p * n) := by
  classical
  have hmem : expand p φ ∈ weightedHomogeneousSubmodule ℤ w (p * n) := by
    rw [φ.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [expand_monomial, mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [map_nsmul, h (mem_support_iff.1 hm), smul_eq_mul])
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem
/-- 整除误差项的系数不改变支撑的加权次数约束。 原名 w439130.v447140.w851393.w734164。-/
private theorem errorFormWeight (p : ℕ) {w : Fin 2 → ℕ} {n : ℕ} {φ : MvPolynomial (Fin 2) ℤ}
    (h : φ.IsWeightedHomogeneous w n) : (frobeniusError p φ).IsWeightedHomogeneous w (p * n) := by
  classical
  have hS : (expand p φ - φ ^ p).IsWeightedHomogeneous w (p * n) := by
    have h1 := expandIntegerWeight p h
    have h2 := h.pow p
    rw [smul_eq_mul] at h2
    have hmem : expand p φ - φ ^ p ∈ weightedHomogeneousSubmodule ℤ w (p * n) :=
      Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h1)
        ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h2)
    exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem
  have hmem : frobeniusError p φ ∈ weightedHomogeneousSubmodule ℤ w (p * n) := by
    unfold frobeniusError
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_monomial _ _ _ (hS (mem_support_iff.1 hm))
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem
section
variable (p : ℕ) [Fact p.Prime]
/-- 提升式第一坐标的归一化权为原次数除以 p。 原名 w439130.v447140.w851393.w493605。-/
theorem baseLiftWeight (isWeightedHomogeneous_37 : BaseCoordinateLaw) {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Φ δ) :
    (liftBinaryForm p Φ).coeff 0 ∈ smDep2 p twoDepths (PrimeClosure p) (binaryWeights a b) ((δ : ℝ) / p) := by
  rw [isWeightedHomogeneous_37 p Φ]
  exact lowEmbeddingWeight p (mapFormWeight _ hΦ)
/-- 提升式第二坐标的归一化权为原齐次次数。 原名 w439130.v447140.w851393.w101825。-/
theorem nextLiftWeight (xMulPderivMonomial : NextCoordinateLaw) {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : a ≤ δ) (hb : b ≤ δ)
    (hΦ : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Φ δ) :
    (liftBinaryForm p Φ).coeff 1 ∈ smDep2 p twoDepths (PrimeClosure p) (binaryWeights a b) (δ : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hahnSeries_8 : (reduceForm p Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) δ := mapFormWeight _ hΦ
  have htermImpl : ∀ i : Fin 2, Arithmetic.Roth.wt a b i ≤ δ →
      lo p (pderiv i (reduceForm p Φ)) ^ p * X (coordIndex i 1) ∈ smDep2 p twoDepths (PrimeClosure p) (binaryWeights a b) (δ : ℝ) := by
    intro i hi
    have h := mulDep3 (powDep2 (lowEmbeddingWeight p (partialFormWeight hahnSeries_8 i)) p)
      (highVariableWeight p a b i)
    have hwi : binaryWeights a b i = (Arithmetic.Roth.wt a b i : ℝ) := by
      fin_cases i <;> rfl
    have hd : (δ : ℝ) = (p : ℝ) * (((δ - Arithmetic.Roth.wt a b i : ℕ) : ℝ) / p) + binaryWeights a b i := by
      rw [mul_div_cancel₀ _ hp, hwi, Nat.cast_sub hi]
      ring
    rw [hd]
    exact h
  have hc : lo p (reduceError p Φ) ∈ smDep2 p twoDepths (PrimeClosure p) (binaryWeights a b) (δ : ℝ) := by
    have h := lowEmbeddingWeight p (mapFormWeight (Int.castRingHom (PrimeClosure p)) (errorFormWeight p hΦ))
    have hd : (δ : ℝ) = ((p * δ : ℕ) : ℝ) / p := by
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h
  rw [xMulPderivMonomial p Φ]
  exact Submodule.add_mem _ (Submodule.add_mem _ (htermImpl 0 ha) (htermImpl 1 hb)) hc
/-- 方向辅助式的一次项系数是方向偏导的 p 次幂。 原名 w439130.v447140.w851393.w299110。-/
theorem auxiliarySlope (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    ∃ v : BinaryRing p, directionalLinear p a b l m Ψ = Polynomial.C (directional p l m Ψ ^ p) * Polynomial.X + Polynomial.C v := by
  haveI : CharP (PrimeClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeClosure p)).injective p
  haveI : CharP (BinaryRing p) p := charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin 2) (PrimeClosure p)) p
  refine ⟨C (algebraMap (ZMod p) (PrimeClosure p) l) * (C (b : PrimeClosure p) * X 1 ^ p * reduceError p Ψ) -
    C (algebraMap (ZMod p) (PrimeClosure p) m) * (C (a : PrimeClosure p) * X 0 ^ p * reduceError p Ψ), ?_⟩
  have hc : ∀ c : ZMod p, (C (algebraMap (ZMod p) (PrimeClosure p) c) : BinaryRing p) ^ p = C (algebraMap (ZMod p) (PrimeClosure p) c) := by
    intro c
    rw [← map_pow, ← map_pow, ZMod.pow_card]
  have hfr : directional p l m Ψ ^ p = C (algebraMap (ZMod p) (PrimeClosure p) l) * pderiv 0 (reduceForm p Ψ) ^ p +
      C (algebraMap (ZMod p) (PrimeClosure p) m) * pderiv 1 (reduceForm p Ψ) ^ p := by
    unfold directional
    rw [add_pow_char, mul_pow, mul_pow, hc, hc]
  rw [hfr]
  simp only [directionalLinear, firstLinear, secondLinear, map_add, map_sub, map_mul, map_neg]
  ring
/-- 底层变量的规定提升是首坐标的 p 次幂。 原名 w439130.v447140.w851393.w744804。-/
theorem liftedBaseVariable (i : Fin 2) : grpOver p twoDepths (PrimeClosure p) (X i) = X (coordIndex i 0) ^ p := by
  rw [grpOver, aeval_X]
  show (aevalId p twoDepths (PrimeClosure p) i).coeff 0 ^ p ^ 1 = X (coordIndex i 0) ^ p
  rw [pow_one]
  rfl
/-- 在底层嵌入下，变量对应其所在列的首坐标。 原名 w439130.v447140.w851393.w776824。-/
private theorem embedBaseVariable (i : Fin 2) : lo p (X i) = X (coordIndex i 0) := rename_X _ _
/-- 对提升的整除展开合并同次项，保留头两个坐标的幂。 原名 w439130.v447140.w851393.w183847。-/
theorem collectLiftedTerms (isWeightedHomogeneous_45 : ShiftedCoeffWeights) (isWeightedHomogeneous_46 : ShiftedCoeffFactors) (rangeCondition_10 : CollectPowers) (isWeightedHomogeneous_43 : LiftLinearLaw)
    (isWeightedHomogeneous_37 : BaseCoordinateLaw) {a b δ ν T : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {Q : AuxPoly p} (l m : ZMod p)
    (hΦ : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Φ δ) (hT : Q.natDegree ≤ T)
    (hr : IsRelPrime (directional p l m Φ) (reduceForm p Φ)) (hI : OrderAtLeast p a b (reduceForm p Φ) (directionalLinear p a b l m Φ) (p * ν) Q) :
    ∃ A' : ℕ → psIdl (PrimeClosure p) twoDepths, lo p ((directional p l m Φ ^ p) ^ T) * liftAux p a b Q =
      ∑ j ∈ Finset.range (ν + 1), ((liftBinaryForm p Φ).coeff 0 ^ p) ^ (ν - j) * (liftBinaryForm p Φ).coeff 1 ^ j * A' j := by
  obtain ⟨v, hvAux⟩ := auxiliarySlope p a b l m Φ
  rw [hvAux] at hI
  obtain ⟨c, hc, -⟩ := isWeightedHomogeneous_45 p a b 0 T 0 (directional p l m Φ ^ p) v Q hT
  have hdivImpl := isWeightedHomogeneous_46 p a b (p * ν) T (reduceForm p Φ) (directional p l m Φ ^ p) v c Q (hr.pow_left) hI hT hc
  have hex : ∀ j, ∃ e : BinaryRing p, j ≤ T → c j = reduceForm p Φ ^ (p * ν - p * j) * e := by
    intro j
    by_cases hj : j ≤ T
    · obtain ⟨e, he⟩ := hdivImpl j hj
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose e he using hex
  obtain ⟨hX, hY⟩ := isWeightedHomogeneous_43 p a b δ Φ hΦ
  have hom : liftAux p a b (Polynomial.C (directional p l m Φ ^ p) * Polynomial.X + Polynomial.C v) =
      (C (algebraMap (ZMod p) (PrimeClosure p) l) * C (b : PrimeClosure p) * X (coordIndex 1 0) ^ p -
          C (algebraMap (ZMod p) (PrimeClosure p) m) * C (a : PrimeClosure p) * X (coordIndex 0 0) ^ p) * (liftBinaryForm p Φ).coeff 1 +
        (C (algebraMap (ZMod p) (PrimeClosure p) m) * C (δ : PrimeClosure p) * X (coordIndex 0 1) -
          C (algebraMap (ZMod p) (PrimeClosure p) l) * C (δ : PrimeClosure p) * X (coordIndex 1 1)) * (liftBinaryForm p Φ).coeff 0 ^ p := by
    rw [← hvAux, directionalLinear, map_sub, map_mul, map_mul, hX, hY, liftConstant, liftConstant]
    simp only [lo, rename_C]
    ring
  obtain ⟨A', hA'⟩ := rangeCondition_10 (psIdl (PrimeClosure p) twoDepths) ((liftBinaryForm p Φ).coeff 0 ^ p) ((liftBinaryForm p Φ).coeff 1)
    (C (algebraMap (ZMod p) (PrimeClosure p) l) * C (b : PrimeClosure p) * X (coordIndex 1 0) ^ p -
      C (algebraMap (ZMod p) (PrimeClosure p) m) * C (a : PrimeClosure p) * X (coordIndex 0 0) ^ p)
    (C (algebraMap (ZMod p) (PrimeClosure p) m) * C (δ : PrimeClosure p) * X (coordIndex 0 1) -
      C (algebraMap (ZMod p) (PrimeClosure p) l) * C (δ : PrimeClosure p) * X (coordIndex 1 1)) ν T (fun j => lo p (e j))
  refine ⟨A', ?_⟩
  rw [← hA', ← liftConstant p a b ((directional p l m Φ ^ p) ^ T), ← map_mul (liftAux p a b), hc, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjT : j ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hcj : lo p (c j) = ((liftBinaryForm p Φ).coeff 0 ^ p) ^ (ν - j) * lo p (e j) := by
    rw [he j hjT, map_mul, map_pow, ← isWeightedHomogeneous_37 p Φ, ← pow_mul, mul_tsub]
  rw [map_mul, map_pow, liftConstant, hom, hcj]
end
/-- 利用两个互素方向消元，得到乘坐标幂后的辅助式展开。 原名 w439130.v447140.w851393.w675018。-/
theorem expandLiftedAuxiliary (dvdMulOfDvdRight : WeightProductDvd) (isWeightedHomogeneous_45 : ShiftedCoeffWeights) (isWeightedHomogeneous_46 : ShiftedCoeffFactors) (rangeCondition_10 : CollectPowers) (memWeightedHomogeneousSubmodule : CoprimeElimination) (memWeightedHomogeneousSubmodule_4 : GoodDirections) (isWeightedHomogeneous_43 : LiftLinearLaw) (isWeightedHomogeneous_37 : BaseCoordinateLaw) (xMulPderivMonomial : NextCoordinateLaw) (memWeightedHomogeneousSubmodule_2 : BoundedExpansion) (memWeightedHomogeneousSubmodule_3 : LiftWeightBound) (isWeightedHomogeneous_47 : DirectionAdapted) : LiftedExpansion := by
  intro p _ a b δ ν E T Φ Q hΦ hgood hν sqrtInProof_32 hT hEqInProof_35 hiso hind i
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have integerInProof_21 : δ + 2 < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have ha := hΦ.pos
  have hab := hΦ.le
  have hbig := hΦ.factorialBound
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, hw₁, hw₂, hr₁, hd₁, hG₁, hr₂, hd₂, hG₂, hr₁₂⟩ :=
    memWeightedHomogeneousSubmodule_4 p a b δ Φ hΦ hgood integerInProof_21
  obtain ⟨A₁, h₁⟩ := collectLiftedTerms p isWeightedHomogeneous_45 isWeightedHomogeneous_46 rangeCondition_10 isWeightedHomogeneous_43 isWeightedHomogeneous_37 l₁ m₁ hΦ.iso hT hr₁ (hind l₁ m₁ hr₁ hd₁)
  obtain ⟨A₂, h₂⟩ := collectLiftedTerms p isWeightedHomogeneous_45 isWeightedHomogeneous_46 rangeCondition_10 isWeightedHomogeneous_43 isWeightedHomogeneous_37 l₂ m₂ hΦ.iso hT hr₂ (hind l₂ m₂ hr₂ hd₂)
  have hwi : 1 ≤ Arithmetic.Roth.wt a b i := by
    fin_cases i
    · show 1 ≤ a
      omega
    · show 1 ≤ b
      omega
  have hf₁ := (hG₁.pow p).pow T
  have hf₂ := (hG₂.pow p).pow T
  have hlt : T • p • w₁ + T • p • w₂ < Arithmetic.Roth.wt a b i * (p * (2 * δ * T)) + a + b := by
    simp only [smul_eq_mul]
    have e1 : T * (p * w₁) ≤ T * (p * δ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw₁.le)
    have e2 : T * (p * w₂) ≤ T * (p * δ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw₂.le)
    have e3Impl : p * (2 * δ * T) ≤ Arithmetic.Roth.wt a b i * (p * (2 * δ * T)) := Nat.le_mul_of_pos_left _ hwi
    have e4 : p * (2 * δ * T) = T * (p * δ) + T * (p * δ) := by ring
    omega
  obtain ⟨A, B, hAB⟩ := memWeightedHomogeneousSubmodule p a b _ _ (p * (2 * δ * T)) _ _ i ha (by omega) hΦ.isRelPrimeBind hf₁ hf₂
    hr₁₂.pow_left.pow_left.pow_right.pow_right hlt
  have hF : grpOver p twoDepths (PrimeClosure p) (X i) ^ (2 * δ * T) * liftAux p a b Q = ∑ j ∈ Finset.range (ν + 1),
      ((liftBinaryForm p Φ).coeff 0 ^ (p * (ν - j)) * (liftBinaryForm p Φ).coeff 1 ^ j) * (lo p A * A₁ j + lo p B * A₂ j) := by
    rw [liftedBaseVariable, ← pow_mul, ← embedBaseVariable p i, ← map_pow, hAB, map_add, map_mul, map_mul, add_mul, mul_assoc,
      mul_assoc, h₁, h₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_mul]
    ring
  have mvPowerSeriesConstantCoeff_4 := baseLiftWeight p isWeightedHomogeneous_37 hΦ.iso
  have castAddCard := nextLiftWeight p xMulPderivMonomial (by omega : a ≤ δ) (by omega : b ≤ δ) hΦ.iso
  have finiteDimensionalInProof_43 : grpOver p twoDepths (PrimeClosure p) (X i) ^ (2 * δ * T) * liftAux p a b Q ∈
      smDep2 p twoDepths (PrimeClosure p) (binaryWeights a b) (((2 * δ * T : ℕ) : ℝ) * binaryWeights a b i + (E : ℝ) / p) := by
    refine mulDep3 ?_ (auxiliaryWeight p hiso)
    rw [liftedBaseVariable, ← pow_mul]
    have h := lowPowerWeight p a b i (p * (2 * δ * T))
    have hd : ((2 * δ * T : ℕ) : ℝ) * binaryWeights a b i = ((p * (2 * δ * T) : ℕ) : ℝ) * (binaryWeights a b i / p) := by
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h
  have hG : ∀ j, (liftBinaryForm p Φ).coeff 0 ^ (p * (ν - j)) * (liftBinaryForm p Φ).coeff 1 ^ j ∈
      smDep2 p twoDepths (PrimeClosure p) (binaryWeights a b) (((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) :=
    fun j => mulDep3 (powDep2 mvPowerSeriesConstantCoeff_4 _) (powDep2 castAddCard _)
  obtain ⟨A', hHAArithmeticRoth, hA'⟩ := memWeightedHomogeneousSubmodule_2 p (binaryWeights a b) ν _
    (fun j => (liftBinaryForm p Φ).coeff 0 ^ (p * (ν - j)) * (liftBinaryForm p Φ).coeff 1 ^ j)
    (fun j => lo p A * A₁ j + lo p B * A₂ j) (((2 * δ * T : ℕ) : ℝ) * binaryWeights a b i + (E : ℝ) / p)
    (fun j => ((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) finiteDimensionalInProof_43 hG hF
  refine ⟨2 * δ * T, A', hEqInProof_35, fun j => ?_, hA'⟩
  refine SuppWt.qMemDep2 (fun _ => le_rfl) ?_ (hHAArithmeticRoth j)
  show ((2 * δ * T : ℕ) : ℝ) * binaryWeights a b i + (E : ℝ) / p - (((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) ≤
    (E : ℝ) / p + binaryWeights a b i * ((2 * δ * T : ℕ) : ℝ) - δ * ν
  have h1 : ((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) = ((ν - j : ℕ) : ℝ) * δ := by
    rw [Nat.cast_mul]
    field_simp
    try ring
  have h2 : (ν : ℝ) ≤ ((ν - j : ℕ) : ℝ) + j := by exact_mod_cast (by omega : ν ≤ ν - j + j)
  have h4 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)
  rw [h1]
  nlinarith [h4]
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M82601 → P.AbcPolynomialMethod.WeightedBinaryForms.ArithmeticRoth
   直接导入 P.M53251。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open APF APF.PPM.WCP MvPolynomial
/-- 采用整数的自然环同态给出局部代数结构。 原名 w439130.v447140.w851393.w281766。-/
local instance (priority := 2000) integerAlgebra (R : Type*) [CommRing R] : Algebra ℤ R :=
  (Int.castRingHom R).toAlgebra
/-- 系数环同态可移入整系数二元式的代入点。 原名 w439130.v447140.w851393.w306758。-/
theorem mapBinaryEval {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (s : Fin 2 → A)
    (g : MvPolynomial (Fin 2) ℤ) : φ (aeval s g) = aeval (fun i => φ (s i)) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, aeval_X, aeval_X]
/-- 对二元多项式作一阶展开，余项被步长的平方整除。 原名 w439130.v447140.w851393.w740995。-/
theorem firstOrderTaylor {A : Type*} [CommRing A] (a u : Fin 2 → A) (q : A)
    (g : MvPolynomial (Fin 2) ℤ) :
    q ^ 2 ∣ aeval (a + q • u) g - aeval a g -
      q * (u 0 * aeval a (pderiv 0 g) + u 1 * aeval a (pderiv 1 g)) := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp
  · rename_i f g hf hg
    convert dvd_add hf hg using 1
    simp only [map_add]
    ring
  · rename_i f i hf
    obtain ⟨r, hr⟩ := hf
    have he : u 0 * aeval a (pderiv 0 (X i : MvPolynomial (Fin 2) ℤ)) +
        u 1 * aeval a (pderiv 1 (X i : MvPolynomial (Fin 2) ℤ)) = u i := by
      fin_cases i <;> simp [pderiv_X, Pi.single_apply]
    refine ⟨r * (a i + q * u i) + (u 0 * aeval a (pderiv 0 f) + u 1 * aeval a (pderiv 1 f)) * u i, ?_⟩
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, Pi.add_apply, Pi.smul_apply]
    linear_combination (a i + q * u i) * hr - q * aeval a f * he
/-- 代入扩张多项式等于把点的每个分量升幂后再代入。 原名 w439130.v447140.w851393.w816202。-/
theorem expandedEval {S : Type*} [CommRing S] (p : ℕ) (s : Fin 2 → S) (g : MvPolynomial (Fin 2) ℤ) :
    aeval s (expand p g) = aeval (fun i => s i ^ p) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    rw [expand_C, aeval_C, aeval_C]
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, expand_X, map_pow, aeval_X, aeval_X]
/-- 整系数式在特征 p 下求值的 p 次幂等于在升幂点处求值。 原名 w439130.v447140.w851393.w816442。-/
theorem evalPrimePower {S : Type*} [CommRing S] (p : ℕ) [hp : Fact p.Prime] [CharP S p] (s : Fin 2 → S)
    (g : MvPolynomial (Fin 2) ℤ) : aeval s g ^ p = aeval (fun i => s i ^ p) g := by
  haveI : ExpChar S p := ExpChar.prime hp.out
  induction g using MvPolynomial.induction_on
  · rename_i c
    rw [aeval_C, aeval_C]
    change (Int.castRingHom S c) ^ p = Int.castRingHom S c
    rw [eq_intCast, ← frobenius_def, map_intCast]
  · rename_i f g hf hg
    rw [map_add, map_add, add_pow_char, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, mul_pow, hf, aeval_X, aeval_X]
/-- 变量升幂与全式乘方之差的每个整数系数均被 p 整除。 原名 w439130.v447140.w851393.w639331。-/
theorem errorCoefficientDvd (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ)
    (m : Fin 2 →₀ ℕ) : (p : ℤ) ∣ (expand p Φ - Φ ^ p).coeff m := by
  have h : map (Int.castRingHom (ZMod p)) (expand p Φ - Φ ^ p) = 0 := by
    rw [map_sub, map_pow, map_expand, MvPolynomial.expand_zmod, sub_self]
  have hm : (Int.castRingHom (ZMod p)) ((expand p Φ - Φ ^ p).coeff m) = 0 := by
    rw [← MvPolynomial.coeff_map, h]
    rfl
  exact (CharP.intCast_eq_zero_iff (ZMod p) p _).1 hm
/-- 将逐系数整除关系还原为整系数多项式恒等式。 原名 w439130.v447140.w851393.w624285。-/
theorem integerErrorIdentity (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) :
    C (p : ℤ) * frobeniusError p Φ = expand p Φ - Φ ^ p := by
  conv_rhs => rw [as_sum (expand p Φ - Φ ^ p)]
  rw [frobeniusError, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [C_mul_monomial, Int.mul_ediv_cancel' (errorCoefficientDvd p Φ m)]
/-- 约化后嵌入底层变量等于直接将底层坐标代入原整系数式。 原名 w439130.v447140.w851393.w505240。-/
theorem lowEval (p : ℕ) [Fact p.Prime] (g : MvPolynomial (Fin 2) ℤ) :
    lo p (map (Int.castRingHom (PrimeClosure p)) g) = aeval (fun i => (X (coordIndex i 0) : psIdl (PrimeClosure p) twoDepths)) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp [lo]
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, map_X, aeval_X]
    simp [lo]
/-- 第零个鬼分量就是向量的第零坐标。 原名 w439130.v447140.w851393.w773473。-/
theorem ghostZero (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 0 w = w.coeff 0 := by
  simp [WittVector.ghostComponent_apply, aeval_wittPolynomial]
/-- 第一个鬼分量等于首坐标的 p 次幂加上 p 倍第二坐标。 原名 w439130.v447140.w851393.w099239。-/
theorem ghostOne (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 1 w = w.coeff 0 ^ p + (p : A) * w.coeff 1 := by
  simp [WittVector.ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ] <;> ring
/-- 识别通用向量头两个坐标对应的多项式变量。 原名 w439130.v447140.w851393.w203582。-/
theorem universalCoordinates (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] (i : Fin 2) :
    (aevalId p twoDepths K i).coeff 0 = X (coordIndex i 0) ∧ (aevalId p twoDepths K i).coeff 1 = X (coordIndex i 1) := by
  constructor <;> simp [aevalId, coordIndex, twoDepths]
/-- 坐标环之间的系数映射将通用向量送到对应的通用向量。 原名 w439130.v447140.w851393.w732962。-/
theorem mapUniversal (p : ℕ) [Fact p.Prime] {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) (i : Fin 2) :
    WittVector.map (map φ : psIdl K twoDepths →+* psIdl L twoDepths) (aevalId p twoDepths K i) = aevalId p twoDepths L i := by
  ext j : 1
  rw [WittVector.map_coeff]
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs
  · exact map_X φ _
  · exact map_zero (map φ)
/-- 用鬼分量和一阶展开计算提升式的第二坐标。 原名 w439130.v447140.w851393.w230889。-/
theorem nextCoordinateFormula (p : ℕ) [hp : Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) :
    (liftBinaryForm p Φ).coeff 1 = lo p (pderiv 0 (reduceForm p Φ)) ^ p * X (coordIndex 0 1) +
      lo p (pderiv 1 (reduceForm p Φ)) ^ p * X (coordIndex 1 1) + lo p (reduceError p Φ) := by
  have huni : (fun i => WittVector.map (map (Int.castRingHom (PrimeClosure p)) : psIdl ℤ twoDepths →+* psIdl (PrimeClosure p) twoDepths)
      (aevalId p twoDepths ℤ i)) = aevalId p twoDepths (PrimeClosure p) := by
    funext i
    exact mapUniversal p _ i
  rw [show liftBinaryForm p Φ = aeval (aevalId p twoDepths (PrimeClosure p)) Φ from rfl, ← huni, ← mapBinaryEval (WittVector.map (map (Int.castRingHom (PrimeClosure p)) : psIdl ℤ twoDepths →+* psIdl (PrimeClosure p) twoDepths))
    (aevalId p twoDepths ℤ) Φ, WittVector.map_coeff]
  have hg0 : (aeval (aevalId p twoDepths ℤ) Φ).coeff 0 = aeval (fun i => (X (coordIndex i 0) : psIdl ℤ twoDepths)) Φ := by
    rw [← ghostZero p, mapBinaryEval]
    simp only [ghostZero, (universalCoordinates p _).1]
  have hg1 : (aeval (aevalId p twoDepths ℤ) Φ).coeff 0 ^ p + (p : psIdl ℤ twoDepths) * (aeval (aevalId p twoDepths ℤ) Φ).coeff 1 =
      aeval ((fun i => (X (coordIndex i 0) : psIdl ℤ twoDepths) ^ p) + (p : psIdl ℤ twoDepths) • fun i => X (coordIndex i 1)) Φ := by
    rw [← ghostOne p, mapBinaryEval]
    refine congrArg (fun F => aeval F Φ) ?_
    funext i
    simp only [ghostOne, (universalCoordinates p _).1, (universalCoordinates p _).2, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [hg0] at hg1
  obtain ⟨r, hr⟩ := firstOrderTaylor (fun i => (X (coordIndex i 0) : psIdl ℤ twoDepths) ^ p) (fun i => X (coordIndex i 1))
    (p : psIdl ℤ twoDepths) Φ
  have hexpImpl := expandedEval p (fun i => (X (coordIndex i 0) : psIdl ℤ twoDepths)) Φ
  have hc := congrArg (aeval (fun i => (X (coordIndex i 0) : psIdl ℤ twoDepths))) (integerErrorIdentity p Φ)
  rw [map_mul, aeval_C, map_sub, map_pow] at hc
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast] at hc
  have hq : (p : psIdl ℤ twoDepths) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have key : (aeval (aevalId p twoDepths ℤ) Φ).coeff 1 = aeval (fun i => (X (coordIndex i 0) : psIdl ℤ twoDepths)) (frobeniusError p Φ) +
      (X (coordIndex 0 1) * aeval (fun i => (X (coordIndex i 0) : psIdl ℤ twoDepths) ^ p) (pderiv 0 Φ) +
        X (coordIndex 1 1) * aeval (fun i => (X (coordIndex i 0) : psIdl ℤ twoDepths) ^ p) (pderiv 1 Φ)) + (p : psIdl ℤ twoDepths) * r := by
    refine mul_left_cancel₀ hq ?_
    linear_combination hg1 + hr - hexpImpl - hc
  rw [key]
  simp only [map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero, mapBinaryEval,
    map_X, map_pow]
  rw [reduceError, lowEval, reduceForm, pderiv_map, pderiv_map, lowEval, lowEval, evalPrimePower p,
    evalPrimePower p]
  ring
/-- 第二坐标由两偏导项和整除误差项组成。 原名 w439130.v447140.w851393.w179235。-/
theorem nextCoordinate (isWeightedHomogeneous_37 : BaseCoordinateLaw) : NextCoordinateLaw := by
  intro p _ Φ
  exact nextCoordinateFormula p Φ
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M97866 → P.AbcPolynomialMethod.WeightedBinaryForms.HaveIDecompositionMonoid5
   直接导入 P.M53251。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open MvPolynomial
variable {p : ℕ} [Fact p.Prime]
/-- 乘以常数不改变点二项式计算中的齐次性。 原名 w439130.v447140.w851393.w367424。-/
private theorem scalePointForm {w : Fin 2 → ℕ} {φ : BinaryRing p} {δ : ℕ} (c : PrimeClosure p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)
/-- 证明第一变量在约化二元式环中是素元。 原名 w439130.v447140.w851393.w315569。-/
private theorem pointVariablePrime : Prime (X 0 : BinaryRing p) := by
  have h := Polynomial.prime_X (R := MvPolynomial (Fin 1) (PrimeClosure p))
  rw [← finSuccEquiv_X_zero (R := PrimeClosure p) (n := 1)] at h
  exact (MulEquiv.prime_iff (finSuccEquiv (PrimeClosure p) 1).toMulEquiv).mp h
/-- 结合变量互素性和导数公式验证点二项式的一次式条件。 原名 w439130.v447140.w851393.w900262。-/
theorem adaptPointForm (isWeightedHomogeneous_40 : LinearDerivativeLaw) : PointAdapted := by
  intro p _ a b x ha hb _ hMulEqLtOfLeOfLt hx
  haveI : DecompositionMonoid (BinaryRing p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (BinaryRing p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (BinaryRing p); exact inferInstance)
  have hValueEqZero_18 : (b : PrimeClosure p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (PrimeClosure p) p]
    intro hdvd
    have h1 := Nat.le_of_dvd hb hdvd
    have h2 := Nat.le_mul_of_pos_left b ha
    omega
  have hToNNRealEqBy_5 : ((x 0 : ℤ) : PrimeClosure p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (PrimeClosure p) p]
    exact fun h => hx (h.mul_right (x 1))
  have hIsWeightedHomogeneous : ((x 1 : ℤ) : PrimeClosure p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (PrimeClosure p) p]
    exact fun h => hx (h.mul_left (x 0))
  have hMvPolynomialIdentity_71 : reduceForm p (pointBinomial a b x) =
      C (((x 1 : ℤ) : PrimeClosure p) ^ a) * X 0 ^ b - C (((x 0 : ℤ) : PrimeClosure p) ^ b) * X 1 ^ a := by
    simp [reduceForm, pointBinomial]
  have hpd : pderiv 0 (reduceForm p (pointBinomial a b x)) = C ((b : PrimeClosure p) * ((x 1 : ℤ) : PrimeClosure p) ^ a) * X 0 ^ (b - 1) := by
    rw [hMvPolynomialIdentity_71, map_sub, pderiv_C_mul, pderiv_C_mul, Derivation.leibniz_pow, Derivation.leibniz_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [smul_zero, mul_zero, sub_zero, nsmul_eq_mul, smul_eq_mul, mul_one, map_mul, map_natCast]
    ring
  have hc : (b : PrimeClosure p) * ((x 1 : ℤ) : PrimeClosure p) ^ a ≠ 0 := mul_ne_zero hValueEqZero_18 (pow_ne_zero _ hIsWeightedHomogeneous)
  have hX : ¬ (X 0 : BinaryRing p) ∣ reduceForm p (pointBinomial a b x) := by
    rintro ⟨e, he⟩
    have h := congrArg (eval (![0, 1] : Fin 2 → PrimeClosure p)) he
    rw [hMvPolynomialIdentity_71] at h
    simp [zero_pow hb.ne', hToNNRealEqBy_5] at h
  have hIsRelPrimeEqBy : IsRelPrime (X 0 : BinaryRing p) (reduceForm p (pointBinomial a b x)) := by
    intro d cardInProof_132 hDenLeH
    obtain ⟨e, he⟩ := cardInProof_132
    rcases pointVariablePrime.irreducible.isUnit_or_isUnit he with hd | hu
    · exact hd
    · exact absurd (dvd_trans ⟨↑hu.unit⁻¹, by rw [he, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩ hDenLeH) hX
  have hIsRelPrimeIdentity : IsRelPrime (C ((b : PrimeClosure p) * ((x 1 : ℤ) : PrimeClosure p) ^ a) : BinaryRing p) (reduceForm p (pointBinomial a b x)) :=
    fun d hd _ => isUnit_of_dvd_unit hd ((Ne.isUnit hc).map C)
  refine ⟨(C ((b : PrimeClosure p) * ((x 1 : ℤ) : PrimeClosure p) ^ a) * X 0 ^ (b - 1)) ^ p,
    C (b : PrimeClosure p) * X 1 ^ p * reduceError p (pointBinomial a b x),
    -(C (b : PrimeClosure p) * X 1 ^ p * pderiv 0 (reduceForm p (pointBinomial a b x))), p • ((b - 1) • Arithmetic.Roth.wt a b 0), ?_,
    (scalePointForm _ ((isWeightedHomogeneous_X (PrimeClosure p) (Arithmetic.Roth.wt a b) 0).pow (b - 1))).pow p,
    (hIsRelPrimeIdentity.mul_left hIsRelPrimeEqBy.pow_left).pow_left, ?_⟩
  · rw [firstLinear, hpd]
  · rw [(isWeightedHomogeneous_40 p a b 0 (pointBinomial a b x)).1, ← map_neg]
    congr 1
    ring
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M97888 → P.AbcPolynomialMethod.WeightedBinaryForms.MulPosPosOfNeZero
   直接导入 P.M53251。-/
section
namespace Arithmetic.Roth.WittDerivationOperator
/-- 截断的递减和不超过完整三角和。 原名 w439130.v447140.w851393.w900873。-/
theorem truncatedTriangle (ν T : ℕ) :
    2 * ∑ j ∈ Finset.range (T + 1), (ν - j) ≤ ν * (ν + 1) := by
  have hν : (∑ j ∈ Finset.range (ν + 1), (ν - j)) * 2 = (ν + 1) * ν := by
    have h := Finset.sum_range_reflect (fun j => j) (ν + 1)
    simp only [Nat.add_sub_cancel] at h
    rw [h, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
  have hle : ∑ j ∈ Finset.range (T + 1), (ν - j) ≤ ∑ j ∈ Finset.range (ν + 1), (ν - j) := by
    rcases le_total T ν with h | h
    · exact Finset.sum_le_sum_of_subset (fun j hj => Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega))
    · refine le_of_eq (Finset.sum_subset (fun j hj => Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega)) ?_).symm
      intro j _ hj
      simp only [Finset.mem_range, not_lt] at hj
      omega
  nlinarith
/-- 自然数截断差中的公共乘数在转为整数后仍可提出。 原名 w439130.v447140.w851393.w487562。-/
theorem scaledDifference (p ν j : ℕ) : ((p * ν - p * j : ℕ) : ℤ) = p * ((ν - j : ℕ) : ℤ) := by
  rcases le_total j ν with h | h
  · rw [Nat.cast_sub (Nat.mul_le_mul_left p h), Nat.cast_sub h]
    push_cast
    ring
  · rw [Nat.sub_eq_zero_of_le (Nat.mul_le_mul_left p h), Nat.sub_eq_zero_of_le h]
    simp
set_option maxHeartbeats 1000000 in
/-- 由单项式个数下界和三角和估计推出辅助式参数限制。 原名 w439130.v447140.w851393.w096322。-/
theorem deriveParameterBound (hcposInProof_2 : WeightCountLower) : ParameterEstimate := by
  intro a b δ ν p ha hab hcop hδ hdvd hν hp
  obtain ⟨D, hD⟩ := hdvd
  have hb : 0 < b := by omega
  have hAlgebraMapNeHv : 0 < a * b := Nat.mul_pos ha hb
  have hD0 : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; simp at hD; omega)
  have hMulEqLeMulOfPosRight_5 : a * b ≤ δ := hD ▸ Nat.le_mul_of_pos_right (a * b) hD0
  have hNormLeD : δ / (a * b) = D := by rw [hD, Nat.mul_div_cancel_left _ hAlgebraMapNeHv]
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ, ∀ T, S T = ∑ j ∈ Finset.range (T + 1), (ν - j) := ⟨_, fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℕ, ∀ T, A T = (a + b) * T * (T + 1) + 2 * δ * S T :=
    ⟨_, fun _ => rfl⟩
  have hS2 : ∀ T, 2 * S T ≤ ν * (ν + 1) := fun T => (hS T) ▸ truncatedTriangle ν T
  have hcpos : (0 : ℝ) < (a : ℝ) + b := by positivity
  have hc2Impl : (2 : ℝ) ≤ (a : ℝ) + b := by
    have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have h2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hδr : (0 : ℝ) < δ := by exact_mod_cast (show 0 < δ by omega)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.sqrt (δ * (a + b)) * (2 * ν + 1) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx2 : x ^ 2 = δ * (a + b) * (2 * ν + 1) ^ 2 := by
    rw [hx, mul_pow, Real.sq_sqrt (by positivity)]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈x / (2 * ((a : ℝ) + b))⌉₊ := ⟨_, rfl⟩
  have ht1Impl : x / (2 * ((a : ℝ) + b)) ≤ t := by rw [ht]; exact Nat.le_ceil _
  have ht2Impl : (t : ℝ) < x / (2 * ((a : ℝ) + b)) + 1 := by
    rw [ht]; exact Nat.ceil_lt_add_one (by positivity)
  have htposImpl : 0 < t := by rw [ht]; exact Nat.ceil_pos.2 (by positivity)
  have hLamIdentity_2 : x ≤ 2 * ((a : ℝ) + b) * t := by
    rw [div_le_iff₀ (by positivity)] at ht1Impl; linarith
  have hAddEqBy_135 : 2 * ((a : ℝ) + b) * (t - 1) < x := by
    have h : (t : ℝ) - 1 < x / (2 * ((a : ℝ) + b)) := by linarith
    rw [lt_div_iff₀ (by positivity)] at h; linarith
  obtain ⟨T, hIsDedekindDomainIff, hExistsMinImageRange⟩ := Finset.exists_min_image (Finset.range t)
    (fun T => (A T : ℝ) / (T + 1)) ⟨0, Finset.mem_range.2 htposImpl⟩
  have tendstoFilter_6 : T < t := Finset.mem_range.1 hIsDedekindDomainIff
  have hopt : ∀ T', T' ≤ T → A T * (T' + 1) ≤ A T' * (T + 1) := by
    intro T' hT'
    have h := hExistsMinImageRange T' (Finset.mem_range.2 (by omega))
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
    exact_mod_cast h
  have isIntegralInProof_181 : (A (t - 1) : ℝ) ≤ ((a : ℝ) + b) * (t - 1) * t + δ * (ν * (ν + 1)) := by
    have h2 := Nat.mul_le_mul_left δ (hS2 (t - 1))
    have hn : A (t - 1) ≤ (a + b) * (t - 1) * t + δ * (ν * (ν + 1)) := by
      rw [hA, Nat.sub_add_cancel htposImpl]; nlinarith
    have h := (Nat.cast_le (α := ℝ)).2 hn
    push_cast [Nat.cast_sub htposImpl] at h
    exact h
  have key : ((a : ℝ) + b) * (t - 1) * t + δ * (ν * (ν + 1)) ≤ x * t := by
    have hK : 4 * ((a : ℝ) + b) * (δ * (ν * (ν + 1))) ≤ x ^ 2 := by
      rw [hx2]; nlinarith [mul_pos hδr hcpos]
    have hy2 : (2 * ((a : ℝ) + b) * t - x) ^ 2 ≤ (2 * ((a : ℝ) + b)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have htrImpl : (1 : ℝ) ≤ t := by exact_mod_cast htposImpl
    have h4 : (0 : ℝ) < 4 * ((a : ℝ) + b) := by positivity
    refine le_of_mul_le_mul_left ?_ h4
    nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.2 htrImpl) (sq_nonneg (2 * ((a : ℝ) + b)))]
  have hvalImpl : (A T : ℝ) / (T + 1) ≤ x := by
    have h1 := hExistsMinImageRange (t - 1) (Finset.mem_range.2 (by omega))
    have hcast : ((t - 1 : ℕ) : ℝ) + 1 = t := by rw [Nat.cast_sub htposImpl, Nat.cast_one]; ring
    rw [hcast] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    exact isIntegralInProof_181.trans key
  have hderivPowAt : 8 * T ^ 2 < δ * (2 * ν + 1) ^ 2 := by
    have hTr : (T : ℝ) ≤ t - 1 := by
      have h : ((T + 1 : ℕ) : ℝ) ≤ t := by exact_mod_cast tendstoFilter_6
      push_cast at h; linarith
    have h1 : 2 * ((a : ℝ) + b) * T < x := by
      have := mul_le_mul_of_nonneg_left hTr (by positivity : (0 : ℝ) ≤ 2 * ((a : ℝ) + b))
      linarith
    have h2 : (2 * ((a : ℝ) + b) * T) ^ 2 < x ^ 2 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
    rw [hx2] at h2
    have h4 : 8 * (T : ℝ) ^ 2 * ((a : ℝ) + b) ≤ 4 * ((a : ℝ) + b) ^ 2 * T ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hcpos.le (sub_nonneg.2 hc2Impl)) (sq_nonneg (T : ℝ))]
    have h5 : 8 * (T : ℝ) ^ 2 * ((a : ℝ) + b) < δ * (2 * ν + 1) ^ 2 * ((a : ℝ) + b) := by nlinarith
    have h3 : 8 * (T : ℝ) ^ 2 < δ * (2 * ν + 1) ^ 2 := lt_of_mul_lt_mul_right h5 hcpos.le
    exact_mod_cast h3
  obtain ⟨q, hq⟩ : ∃ q, q = p * A T / (2 * (T + 1)) := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod (p * A T) (2 * (T + 1))
  have hmodImpl := Nat.mod_lt (p * A T) (show 0 < 2 * (T + 1) by omega)
  rw [← hq] at hdm
  have hq1Impl : q * (2 * (T + 1)) ≤ p * A T := by rw [hq]; exact Nat.div_mul_le_self _ _
  have hq2Impl : p * A T < 2 * (T + 1) * (q + 1) := by linarith only [hdm, hmodImpl]
  refine ⟨T, q + a * b + 1, ?_, ?_, ?_⟩
  ·
    by_contra h
    push_neg at h
    have h1 : ((δ + ν + 2) ^ 3) ^ 2 < (2 * δ * T) ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
    have h2 : δ ^ 3 ≤ (δ + ν + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : (2 * ν + 1) ^ 2 ≤ (δ + ν + 2) ^ 3 := by
      have h6Impl : (ν + 2) ^ 3 ≤ (δ + ν + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      nlinarith only [h6Impl, Nat.zero_le (ν ^ 3), Nat.zero_le (ν ^ 2), Nat.zero_le ν]
    have h4 : δ ^ 2 * (8 * T ^ 2) < δ ^ 2 * (δ * (2 * ν + 1) ^ 2) :=
      Nat.mul_lt_mul_of_pos_left hderivPowAt (pow_pos (show 0 < δ by omega) 2)
    generalize (δ + ν + 2) ^ 3 = Y at h1 h2 h3
    have h5 := Nat.mul_le_mul h2 h3
    nlinarith only [h1, h4, h5, Nat.zero_le (Y * Y)]
  ·
    rw [hNormLeD]
    have htermImpl : ∀ j ∈ Finset.range (T + 1), q + 2 ≤ a * b * (if p * (a + b) * j ≤ q + a * b + 1 then
        weightCount a b (q + a * b + 1 - p * (a + b) * j) else 0) + p * (a + b) * j := by
      intro j _
      split_ifs with h
      · have h1 := hcposInProof_2 a b (q + a * b + 1 - p * (a + b) * j) ha hb hcop
        have h2 := Nat.sub_add_cancel h
        linarith only [h1, h2]
      · push_neg at h
        simp only [mul_zero, zero_add]
        omega
    have hsum := Finset.sum_le_sum htermImpl
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hG := Finset.sum_range_id_mul_two (T + 1)
    rw [Nat.add_sub_cancel] at hG
    have hG' := congrArg (fun y => p * (a + b) * y) hG
    have hL : ∑ j ∈ Finset.range (T + 1), p * (ν - j) * D = p * D * S T := by
      rw [hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hL]
    rw [hA, hD] at hq2Impl
    refine lt_of_mul_lt_mul_left (a := a * b) ?_ (Nat.zero_le _)
    linarith only [hsum, hG', hq2Impl]
  · intro T' i hT' hcondImpl
    have hExpEqExpLeExp_6 : 2 * (T' + 1) * q ≤ p * A T' := by
      have h1 : 2 * (T' + 1) * q * (T + 1) ≤ p * A T' * (T + 1) := by
        calc 2 * (T' + 1) * q * (T + 1) = (T' + 1) * (q * (2 * (T + 1))) := by ring
          _ ≤ (T' + 1) * (p * A T) := Nat.mul_le_mul_left _ hq1Impl
          _ = p * (A T * (T' + 1)) := by ring
          _ ≤ p * (A T' * (T + 1)) := Nat.mul_le_mul_left _ (hopt T' hT')
          _ = p * A T' * (T + 1) := by ring
      exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos T)
    rw [Finset.sum_congr rfl (fun j _ => scaledDifference p ν j), ← Finset.mul_sum,
      ← Nat.cast_sum, ← hS] at hcondImpl
    have hi : (i : ℤ) ≤ ∑ j ∈ Finset.range (T' + 1), ((i - p * j : ℕ) : ℤ) := by
      have h := Finset.single_le_sum (f := fun j => ((i - p * j : ℕ) : ℤ)) (fun j _ => by positivity)
        (Finset.mem_range.2 (Nat.succ_pos T'))
      simpa using h
    have hAlgebraMapIdentity_19 : (2 * (T' + 1) * q : ℤ) ≤ p * ((a + b) * T' * (T' + 1) + 2 * δ * S T') := by
      have h := hExpEqExpLeExp_6
      rw [hA] at h
      exact_mod_cast h
    push_cast at hcondImpl
    have hAddEqBy_27 : (2 * (a * b) * i : ℤ) ≤ 2 * (T' + 1) * (a * b + 1) + (δ + a * b) * T' * (T' + 1) := by
      linarith only [hcondImpl, hAlgebraMapIdentity_19, mul_le_mul_of_nonneg_left hi (by positivity : (0 : ℤ) ≤ (a : ℤ) * b)]
    have hiN : 2 * (a * b) * i ≤ 2 * (T' + 1) * (a * b + 1) + (δ + a * b) * T' * (T' + 1) := by
      exact_mod_cast hAddEqBy_27
    have h3 : 2 * (T' + 1) * (a * b + 1) ≤ a * b * (4 * (T' + 1)) := by
      linarith only [Nat.mul_le_mul_right (T' + 1) hAlgebraMapNeHv]
    have h4 : (δ + a * b) * T' * (T' + 1) ≤ a * b * ((δ + 1) * T' * (T' + 1)) := by
      have h : δ + a * b ≤ a * b * (δ + 1) := by
        linarith only [Nat.mul_le_mul_right δ hAlgebraMapNeHv]
      calc (δ + a * b) * T' * (T' + 1) = (δ + a * b) * (T' * (T' + 1)) := by ring
        _ ≤ a * b * (δ + 1) * (T' * (T' + 1)) := Nat.mul_le_mul_right _ h
        _ = _ := by ring
    have h5 : 4 * (T' + 1) + (δ + 1) * T' * (T' + 1) ≤ 4 * (T + 1) + (δ + 1) * T * (T + 1) := by
      have h := Nat.mul_le_mul hT' (Nat.succ_le_succ hT')
      have h' := Nat.mul_le_mul_left (δ + 1) h
      linarith only [h', hT']
    have h6Impl : a * b * (2 * i) ≤ a * b * (4 * (T + 1) + (δ + 1) * T * (T + 1)) := by
      linarith only [hiN, h3, h4, Nat.mul_le_mul_left (a * b) h5]
    have h2i : 2 * i ≤ 4 * (T + 1) + (δ + 1) * T * (T + 1) := Nat.le_of_mul_le_mul_left h6Impl hAlgebraMapNeHv
    have hW : 2 * T ^ 2 ≤ δ * (ν + 1) ^ 2 := by
      have h := Nat.mul_le_mul_left δ (show (2 * ν + 1) ^ 2 ≤ 4 * (ν + 1) ^ 2 by nlinarith only [Nat.zero_le ν])
      linarith only [h, hderivPowAt]
    have hTT : T ≤ T ^ 2 := Nat.le_self_pow (by norm_num) T
    have hmid : δ * (4 * (T + 1) + (δ + 1) * T * (T + 1)) ≤ 4 * δ + 4 * (δ ^ 3 * (ν + 1) ^ 2) := by
      have e1 := Nat.mul_le_mul_left (δ ^ 2 + 5 * δ) hTT
      have e2 := Nat.mul_le_mul_right (T ^ 2) (Nat.le_self_pow (n := 2) (by norm_num) δ)
      have e3Impl := Nat.mul_le_mul_left (δ ^ 2) hW
      linarith only [e1, e2, e3Impl]
    have hZImpl : (δ + (ν + 1)) ^ 5 ≤ (δ + ν + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have hexpImpl : (δ + (ν + 1)) ^ 5 = δ ^ 5 + 5 * δ ^ 4 * (ν + 1) + 10 * (δ ^ 3 * (ν + 1) ^ 2) +
        10 * δ ^ 2 * (ν + 1) ^ 3 + 5 * δ * (ν + 1) ^ 4 + (ν + 1) ^ 5 := by ring
    have hLe_104 : δ ≤ δ ^ 4 * (ν + 1) :=
      (Nat.le_self_pow (by norm_num) δ).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hidAux : i * (δ - a) ≤ i * δ := Nat.mul_le_mul_left i (Nat.sub_le δ a)
    have hAddEqMulLeMulLeft : δ * (2 * i) ≤ δ * (4 * (T + 1) + (δ + 1) * T * (T + 1)) := Nat.mul_le_mul_left δ h2i
    have hpb : a * b + 1 + i * (δ - a) ≤ p := by
      linarith only [hmid, hAddEqMulLeMulLeft, hidAux, hMulEqLeMulOfPosRight_5, hZImpl, hexpImpl, hLe_104, Nat.succ_le_of_lt hp, Nat.zero_le (δ ^ 5),
        Nat.zero_le (δ ^ 3 * (ν + 1) ^ 2),
        Nat.zero_le (10 * δ ^ 2 * (ν + 1) ^ 3), Nat.zero_le (5 * δ * (ν + 1) ^ 4), Nat.zero_le ((ν + 1) ^ 5)]
    have hii : i ≤ i * (δ - a) := Nat.le_mul_of_pos_right _ (by omega)
    refine ⟨by omega, ?_⟩
    have hnatImpl : q + a * b + 1 + i * (δ - a) ≤ q + p := by omega
    have hA' : (A T : ℝ) ≤ x * (T + 1) := by rwa [div_le_iff₀ (by positivity)] at hvalImpl
    have hq' : (q : ℝ) * (2 * (T + 1)) ≤ p * A T := by exact_mod_cast hq1Impl
    have evalDerivative_2 : (q : ℝ) ≤ p * x / 2 := by
      have h := mul_le_mul_of_nonneg_left hA' (by positivity : (0 : ℝ) ≤ p)
      nlinarith only [h, hq', (by positivity : (0 : ℝ) < T + 1)]
    calc ((q + a * b + 1 + i * (δ - a) : ℕ) : ℝ) ≤ ((q + p : ℕ) : ℝ) := by exact_mod_cast hnatImpl
      _ = q + p := by push_cast; ring
      _ ≤ p * x / 2 + p := by linarith
      _ = p * (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1) := by rw [hx]; ring
end Arithmetic.Roth.WittDerivationOperator
end

/- P.M98945 → P.AbcPolynomialMethod.WeightedBinaryForms.SquarefreePullNeZero
   直接导入 P.M53251。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open Polynomial
/-- 计算二元式行列式推导所用的指数权。 原名 w439130.v447140.w851393.w872596。-/
theorem determinantIndexWeight (α β : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (Arithmetic.Roth.wt α β) d = d 0 * α + d 1 * β := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, Arithmetic.Roth.wt]
/-- 一元单项式按整数赋权时，权等于指数乘变量权。 原名 w439130.v447140.w851393.w720023。-/
theorem singleWeightFormula (β : ℤ) (d : Fin 1 →₀ ℕ) : Finsupp.weight (fun _ => β) d = ((d 0 : ℕ) : ℤ) * β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp
/-- 由行列权的仿射表达计算行列式的加权次数。 原名 w439130.v447140.w851393.w998783。-/
theorem determinantHomogeneous {R σ : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (w : σ → ℤ) (c : Fin n → ℤ) (e : ℤ)
    (h : ∀ i j, (M i j).IsWeightedHomogeneous w (c j - e * ((i : ℕ) : ℤ))) :
    M.det.IsWeightedHomogeneous w (∑ j, c j - e * ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
  have hmem : ∀ τ : Equiv.Perm (Fin n), (∏ i, M (τ i) i).IsWeightedHomogeneous w
      (∑ j, c j - e * ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
    intro τ
    have hp := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ (fun i => M (τ i) i)
      (fun i => c i - e * ((τ i : ℕ) : ℤ)) (fun i _ => h (τ i) i)
    have hs : ∑ i : Fin n, (c i - e * ((τ i : ℕ) : ℤ)) = ∑ j, c j - e * ∑ i : Fin n, ((i : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 2
      exact Equiv.sum_comp τ (fun i : Fin n => ((i : ℕ) : ℤ))
    rw [hs] at hp
    exact hp
  rw [Matrix.det_apply]
  have hsum : (∑ τ : Equiv.Perm (Fin n), Equiv.Perm.sign τ • ∏ i, M (τ i) i) ∈
      MvPolynomial.weightedHomogeneousSubmodule R w (∑ j, c j - e * ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
    refine Submodule.sum_mem _ fun τ _ => ?_
    rw [Units.smul_def]
    exact zsmul_mem (hmem τ) _
  exact hsum
/-- 正权下的一元非零齐次式仅有一项，取值一时读出其系数。 原名 w439130.v447140.w851393.w495099。-/
theorem uniqueTermAtOne {R : Type*} [CommRing R] (q : MvPolynomial (Fin 1) R) (β D : ℤ)
    (hβ : β ≠ 0) (hq : q.IsWeightedHomogeneous (fun _ => β) D) :
    ∃ d, MvPolynomial.eval (fun _ => (1 : R)) q = q.coeff d ∧ ∀ d', q.coeff d' ≠ 0 → d' = d := by
  have huniq : ∀ d d', q.coeff d ≠ 0 → q.coeff d' ≠ 0 → d' = d := by
    intro d d' h h'
    have hw : ∀ d : Fin 1 →₀ ℕ, Finsupp.weight (fun _ => β) d = ((d 0 : ℕ) : ℤ) * β :=
      fun d => singleWeightFormula β d
    have e1 := hq h
    have e2 := hq h'
    rw [hw] at e1 e2
    have e3Impl : ((d' 0 : ℕ) : ℤ) = ((d 0 : ℕ) : ℤ) := mul_right_cancel₀ hβ (e2.trans e1.symm)
    exact Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; exact_mod_cast e3Impl
  by_cases hq0Impl : q = 0
  · exact ⟨0, by simp [hq0Impl], fun d' h => by simp [hq0Impl] at h⟩
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hq0Impl
  refine ⟨d, ?_, fun d' h' => huniq d d' hd h'⟩
  rw [MvPolynomial.eval_eq]
  simp only [one_pow, Finset.prod_const_one, mul_one]
  refine Finset.sum_eq_single d (fun d' hd' hNeInProof => ?_) (fun hd' => ?_)
  · exact absurd (huniq d d' hd (MvPolynomial.mem_support_iff.mp hd')) hNeInProof
  · exact absurd (MvPolynomial.mem_support_iff.mpr hd) hd'
/-- 提出第一变量作一元表示的过程与系数映射交换。 原名 w439130.v447140.w851393.w224677。-/
theorem separateMap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.finSuccEquiv S 1 (MvPolynomial.map φ f) =
      (MvPolynomial.finSuccEquiv R 1 f).map (MvPolynomial.map φ) := by
  ext i d
  simp only [MvPolynomial.finSuccEquiv_coeff_coeff, Polynomial.coeff_map, MvPolynomial.coeff_map]
/-- 环同构将无重因子元素送到无重因子元素。 原名 w439130.v447140.w851393.w068419。-/
theorem squarefreeEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) {x : A}
    (hx : Squarefree x) : Squarefree (e x) := by
  intro y hy
  have h1 : e.symm y * e.symm y ∣ x := by
    have := map_dvd e.symm hy
    simpa only [map_mul, RingEquiv.symm_apply_apply] using this
  have h2 := (hx _ h1).map e
  simpa using h2
/-- 每项中指定变量的指数都不小于 k 时，可提出该变量的 k 次幂。 原名 w439130.v447140.w851393.w202514。-/
theorem allExponentsDvd {R : Type*} [CommRing R] (i : Fin 2) (k : ℕ) (f : MvPolynomial (Fin 2) R)
    (h : ∀ d ∈ f.support, k ≤ d i) : MvPolynomial.X i ^ k ∣ f := by
  rw [f.as_sum]
  refine Finset.dvd_sum fun d hd => ⟨MvPolynomial.monomial (d - Finsupp.single i k) (f.coeff d), ?_⟩
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (h d hd))]
/-- 在零特征整环上，一元导数的自然次数等于原次数减一。 原名 w439130.v447140.w851393.w338210。-/
theorem derivativeDegree {B : Type*} [CommRing B] [IsDomain B] [CharZero B] (f : B[X]) :
    (derivative f).natDegree = f.natDegree - 1 := by
  refine le_antisymm (natDegree_derivative_le f) ?_
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  have hf : f ≠ 0 := by rintro rfl; simp at hpos
  apply le_natDegree_of_ne_zero
  rw [coeff_derivative, Nat.sub_add_cancel hpos]
  refine mul_ne_zero (leadingCoeff_ne_zero.mpr hf) ?_
  exact Nat.cast_add_one_ne_zero _
/-- 从结式矩阵各系数的次数规律推出结式齐次。 原名 w439130.v447140.w851393.w666023。-/
theorem resultantWeight {R : Type*} [CommRing R] (f g : Polynomial (MvPolynomial (Fin 1) R))
    (β a differentiableOnGtEval dg : ℤ) (m n : ℕ)
    (hf : ∀ k : ℕ, (f.coeff k).IsWeightedHomogeneous (fun _ => β) (differentiableOnGtEval - a * k))
    (hg : ∀ k : ℕ, (g.coeff k).IsWeightedHomogeneous (fun _ => β) (dg - a * k)) :
    ∃ D, (resultant f g m n).IsWeightedHomogeneous (fun _ => β) D := by
  refine ⟨∑ j, (Fin.addCases (fun j : Fin m => dg + a * ((j : ℕ) : ℤ))
      (fun j : Fin n => differentiableOnGtEval + a * ((j : ℕ) : ℤ)) j : ℤ) - a * ∑ i : Fin (m + n), ((i : ℕ) : ℤ), ?_⟩
  rw [resultant]
  refine determinantHomogeneous (sylvester f g m n) (fun _ => β)
    (Fin.addCases (fun j : Fin m => dg + a * ((j : ℕ) : ℤ)) (fun j : Fin n => differentiableOnGtEval + a * ((j : ℕ) : ℤ))) a ?_
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs with h
    · have hk := hg ((i : ℕ) - (j : ℕ)); rw [Nat.cast_sub h.1] at hk; convert hk using 1; ring
    · exact fun d hd => (hd (by simp)).elim
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs with h
    · have hk := hf ((i : ℕ) - (j : ℕ)); rw [Nat.cast_sub h.1] at hk; convert hk using 1; ring
    · exact fun d hd => (hd (by simp)).elim
/-- 在没有公共正次数素因子时，从乘积等式比较两式的次数。 原名 w439130.v447140.w851393.w129140。-/
theorem compareFactorDegree {B : Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    (f : B[X]) : ∀ g A C' : B[X], g * A = f * C' → A ≠ 0 → f ≠ 0 →
      (∀ h : B[X], Prime h → 0 < h.natDegree → h ∣ f → h ∣ g → False) → f.natDegree ≤ A.natDegree := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro g A C' _ _ hf; exact absurd rfl hf
  | h₂ u hu => intro g A C' _ _ _ _; rw [natDegree_eq_zero_of_isUnit hu]; exact Nat.zero_le _
  | h₃ a q ha hq ih =>
    intro g A C' hgA hA hf hpr
    have hq0Impl : q ≠ 0 := hq.ne_zero
    have hdvd : q ∣ g * A := ⟨a * C', by rw [hgA]; ring⟩
    rcases hq.dvd_or_dvd hdvd with ⟨g1, rfl⟩ | ⟨A1, rfl⟩
    · rcases Nat.eq_zero_or_pos q.natDegree with hq1Impl | hq1Impl
      · have e : g1 * A = a * C' := mul_left_cancel₀ hq0Impl (by linear_combination hgA)
        have := ih g1 A C' e hA ha (fun h hh h1 ha' hg => hpr h hh h1 (dvd_mul_of_dvd_right ha' q)
          (dvd_mul_of_dvd_right hg q))
        rw [natDegree_mul hq0Impl ha, hq1Impl, zero_add]
        exact this
      · exact (hpr q hq hq1Impl (dvd_mul_right q a) (dvd_mul_right q g1)).elim
    · have hA1 : A1 ≠ 0 := by rintro rfl; simp at hA
      have e : g * A1 = a * C' := mul_left_cancel₀ hq0Impl (by linear_combination hgA)
      have := ih g A1 C' e hA1 ha (fun h hh h1 ha' hg => hpr h hh h1 (dvd_mul_of_dvd_right ha' q) hg)
      rw [natDegree_mul hq0Impl ha, natDegree_mul hq0Impl hA1]
      omega
/-- 无重因子式与其导数没有公共的正次数素因子。 原名 w439130.v447140.w851393.w211741。-/
theorem noRepeatedFactor {B : Type*} [CommRing B] [IsDomain B] [CharZero B] (f : B[X])
    (hf : Squarefree f) (h : B[X]) (hh : Prime h) (h1 : 0 < h.natDegree) (hdfImpl : h ∣ f)
    (hdfImpl_2 : h ∣ derivative f) : False := by
  obtain ⟨q, rfl⟩ := hdfImpl
  rw [derivative_mul] at hdfImpl_2
  have h2 : h ∣ derivative h * q := (dvd_add_left (dvd_mul_right h (derivative q))).mp hdfImpl_2
  rcases hh.dvd_or_dvd h2 with h3 | h3
  · have hd0Impl : derivative h ≠ 0 := by
      intro h0
      have := derivativeDegree h
      rw [h0, natDegree_zero] at this
      have hc := congrArg (fun t => t.coeff (h.natDegree - 1)) h0
      simp only [coeff_derivative, coeff_zero, Nat.sub_add_cancel h1] at hc
      rcases mul_eq_zero.mp hc with hc | hc
      · exact hh.ne_zero (leadingCoeff_eq_zero.mp hc)
      · exact Nat.cast_add_one_ne_zero _ hc
    have := natDegree_le_of_dvd h3 hd0Impl
    rw [derivativeDegree] at this
    omega
  · obtain ⟨s, rfl⟩ := h3; exact hh.not_unit (hf h ⟨s, by ring⟩)
/-- 排除共同正次数素因子后证明结式非零。 原名 w439130.v447140.w851393.w741894。-/
theorem nonzeroResultant {B : Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    {f g : B[X]} (hf : f ≠ 0) (hfg : ∀ h : B[X], Prime h → 0 < h.natDegree → h ∣ f → h ∣ g → False) :
    resultant f g ≠ 0 := by
  classical
  intro h0
  set K := FractionRing B
  set ι := algebraMap B K
  have inj : Function.Injective ι := IsFractionRing.injective B K
  have e1 : (f.map ι).natDegree = f.natDegree := natDegree_map_eq_of_injective inj f
  have e2 : (g.map ι).natDegree = g.natDegree := natDegree_map_eq_of_injective inj g
  have h1 : resultant (f.map ι) (g.map ι) = 0 := by
    have := congrArg ι h0
    rw [map_zero, ← resultant_map_map, ← e1, ← e2] at this
    exact this
  rw [resultant_eq_zero_iff, ← isRelPrime_iff_isCoprime] at h1
  obtain ⟨-, h1⟩ := h1
  simp only [IsRelPrime, not_forall] at h1
  obtain ⟨d, ⟨a', ha'⟩, ⟨b', hb'⟩, hdu⟩ := h1
  have hfK : f.map ι ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hf
  have hd0Impl : d ≠ 0 := by rintro rfl; simp at ha'; exact hfK ha'
  have ha0 : a' ≠ 0 := by rintro rfl; simp at ha'; exact hfK ha'
  have hdegImpl : 0 < d.natDegree := by
    by_contra hc
    apply hdu
    rw [eq_C_of_natDegree_eq_zero (by omega : d.natDegree = 0)]
    apply isUnit_C.mpr
    apply Ne.isUnit
    intro hc0
    apply hd0Impl
    rw [eq_C_of_natDegree_eq_zero (by omega : d.natDegree = 0), hc0, map_zero]
  have hNatDegreeEqBy : a'.natDegree < f.natDegree := by
    rw [← e1, ha', natDegree_mul hd0Impl ha0]; omega
  have hrel : g.map ι * a' = f.map ι * b' := by rw [ha', hb']; ring
  obtain ⟨c1, hc1, singleIdentity⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) a'
  obtain ⟨c2, hc2Impl, evalIdentity⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) b'
  set a0 := IsLocalization.integerNormalization (nonZeroDivisors B) a'
  set b0Impl := IsLocalization.integerNormalization (nonZeroDivisors B) b'
  have hOneLeC_3 : c1 ≠ 0 := nonZeroDivisors.ne_zero hc1
  have hC2NeNonZeroDivisors : c2 ≠ 0 := nonZeroDivisors.ne_zero hc2Impl
  have ea' : map ι a0 = C (ι c1) * a' := by
    rw [singleIdentity]; simp [Algebra.smul_def, Polynomial.algebraMap_apply, ι]
  have eb' : map ι b0Impl = C (ι c2) * b' := by
    rw [evalIdentity]; simp [Algebra.smul_def, Polynomial.algebraMap_apply, ι]
  have key : g * (C c2 * a0) = f * (C c1 * b0Impl) := by
    apply map_injective ι inj
    simp only [Polynomial.map_mul, map_C, ea', eb']
    linear_combination (C (ι c1) * C (ι c2)) * hrel
  have hOneLeInvIdentity : ι c1 ≠ 0 := fun h => hOneLeC_3 (inj (h.trans (map_zero ι).symm))
  have hSubringIdentityNeRoot : a0 ≠ 0 := by
    intro h; rw [h, Polynomial.map_zero] at ea'
    exact mul_ne_zero (C_ne_zero.mpr hOneLeInvIdentity) ha0 ea'.symm
  have hα : C c2 * a0 ≠ 0 := mul_ne_zero (C_ne_zero.mpr hC2NeNonZeroDivisors) hSubringIdentityNeRoot
  have hle := compareFactorDegree f g (C c2 * a0) (C c1 * b0Impl) key hα hf hfg
  rw [natDegree_C_mul hC2NeNonZeroDivisors, ← natDegree_map_eq_of_injective inj a0, ea',
    natDegree_C_mul hOneLeInvIdentity] at hle
  omega
/-- 构造大小受控的非零整数，避开它的素因子后重因子与第一变量无关。 原名 w439130.v447140.w851393.w152940。-/
theorem repeatedFactorAxis (α β δ : ℕ) (H : ℤ) (Ψ : MvPolynomial (Fin 2) ℤ) (hα : 0 < α) (hβ : 0 < β)
    (hδ : β < δ) (hiso : Ψ.IsWeightedHomogeneous (Arithmetic.Roth.wt α β) δ)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) Ψ)) (hH : ∀ d, |Ψ.coeff d| ≤ H) :
    ∃ c : ℤ, c ≠ 0 ∧ |c| ≤ (2 * (δ : ℤ) ^ 2 * H) ^ (2 * δ) ∧
      ∀ (K : Type) [Field K] (φ : ℤ →+* K), φ c ≠ 0 →
        MvPolynomial.map φ Ψ ≠ 0 ∧
          ∀ x : MvPolynomial (Fin 2) K, x * x ∣ MvPolynomial.map φ Ψ → x.degreeOf 0 = 0 := by
  classical
  have hXIdentity_4 : Ψ ≠ 0 := by rintro rfl; exact hsq.ne_zero (map_zero _)
  have expInProof_149 : 1 ≤ H := by
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hXIdentity_4; exact le_trans (Int.one_le_abs hd) (hH d)
  set P := MvPolynomial.finSuccEquiv ℤ 1 Ψ with hPdef
  have hMinpolyIdentity_6 : P.natDegree = Ψ.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv Ψ
  have hwt : ∀ d, Ψ.coeff d ≠ 0 → d 0 * α + d 1 * β = δ := by
    intro d hd; have := hiso hd; rwa [determinantIndexWeight] at this
  have hMinEqMinLeLeft : P.natDegree ≤ δ := by
    rw [hMinpolyIdentity_6, MvPolynomial.degreeOf_le_iff]
    intro d hd
    have := hwt d (MvPolynomial.mem_support_iff.mp hd)
    nlinarith
  have hm1 : 1 ≤ P.natDegree := by
    by_contra hlt
    have h0 : Ψ.degreeOf 0 ≤ 0 := by omega
    rw [MvPolynomial.degreeOf_le_iff] at h0
    have h2 : MvPolynomial.X (1 : Fin 2) ^ 2 ∣ Ψ := by
      refine allExponentsDvd 1 2 Ψ fun d hd => ?_
      have e := hwt d (MvPolynomial.mem_support_iff.mp hd)
      have e0 : d 0 = 0 := by have := h0 d hd; omega
      rw [e0, zero_mul, zero_add] at e
      by_contra hc
      have h3 : d 1 ≤ 1 := by omega
      have h4 : d 1 * β ≤ β := by nlinarith
      omega
    have h3 := map_dvd (MvPolynomial.map (Int.castRingHom ℚ)) h2; rw [map_pow, MvPolynomial.map_X, pow_two] at h3
    have hu := (hsq _ h3).map (MvPolynomial.eval fun _ : Fin 2 => (0 : ℚ))
    rw [MvPolynomial.eval_X] at hu; exact not_isUnit_zero hu
  have hPc : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (β : ℤ)) ((δ : ℤ) - α * k) := by
    intro k d hd
    rw [hPdef, MvPolynomial.finSuccEquiv_coeff_coeff] at hd
    have e := hwt _ hd
    have c0 : (Finsupp.cons k d : Fin 2 →₀ ℕ) 0 = k := Finsupp.cons_zero k d
    have c1 : (Finsupp.cons k d : Fin 2 →₀ ℕ) 1 = d 0 := Finsupp.cons_succ 0 k d
    rw [c0, c1] at e
    rw [singleWeightFormula]
    have e' : ((k * α + d 0 * β : ℕ) : ℤ) = δ := by exact_mod_cast e
    push_cast at e'
    linarith
  have hCoeffIdentity_9 : ∀ k : ℕ, ((derivative P).coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (β : ℤ))
      (((δ : ℤ) - α) - α * k) := by
    intro k d hd
    rw [coeff_derivative] at hd
    have hd' : (P.coeff (k + 1)).coeff d ≠ 0 := by
      intro h0; apply hd
      rw [show ((k : MvPolynomial (Fin 1) ℤ) + 1) = MvPolynomial.C ((k : ℤ) + 1) by simp,
        mul_comm, MvPolynomial.coeff_C_mul, h0, mul_zero]
    rw [hPc (k + 1) hd']
    push_cast; ring
  have hm' : (derivative P).natDegree = P.natDegree - 1 := derivativeDegree P
  set m := P.natDegree with hMEqAdd
  set r := resultant P (derivative P) m (m - 1) with maxInProof_116
  obtain ⟨A, B, -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant (m := m) (n := m - 1) P (derivative P)
    le_rfl hm'.le (Or.inl (by omega))
  obtain ⟨KillKillData, hResultantGtDerivative⟩ := resultantWeight P (derivative P) β α δ (δ - α) m (m - 1) hPc hCoeffIdentity_9
  have filterInProof_54 : (β : ℤ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hr0 : r ≠ 0 := by
    have hinj : Function.Injective (MvPolynomial.map (σ := Fin 1) (Int.castRingHom ℚ)) :=
      MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int
    set Q := MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.map (Int.castRingHom ℚ) Ψ)
    have hQP : Q = P.map (MvPolynomial.map (Int.castRingHom ℚ)) := separateMap _ _
    have hSquarefreeEqBy : Squarefree Q := squarefreeEquiv (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv hsq
    have hDegreeEqWithBot : Q.natDegree = m := by rw [hQP]; exact natDegree_map_eq_of_injective hinj P
    have hDerivativeIdentity_9 : (derivative Q).natDegree = m - 1 := by rw [derivativeDegree, hDegreeEqWithBot]
    have hNeInProof := nonzeroResultant hSquarefreeEqBy.ne_zero
      (fun h hh h1 hf hg => noRepeatedFactor Q hSquarefreeEqBy h hh h1 hf hg)
    intro hr; apply hNeInProof
    have e : resultant Q (derivative Q) = MvPolynomial.map (Int.castRingHom ℚ) r := by
      rw [maxInProof_116, ← resultant_map_map, ← Polynomial.derivative_map, ← hQP, hDegreeEqWithBot, hDerivativeIdentity_9]
    rw [e, hr, map_zero]
  obtain ⟨d0, hd0Impl, hMIdentity_7⟩ := uniqueTermAtOne r β KillKillData filterInProof_54 hResultantGtDerivative
  have hc0 : r.coeff d0 ≠ 0 := by
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hr0
    rwa [← hMIdentity_7 d hd]
  refine ⟨MvPolynomial.eval (fun _ : Fin 1 => (1 : ℤ)) r, by rw [hd0Impl]; exact hc0, ?_, ?_⟩
  · have hres : MvPolynomial.eval (fun _ : Fin 1 => (1 : ℤ)) r =
        resultant (P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ)))
          ((derivative P).map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ))) m (m - 1) := by
      rw [maxInProof_116, resultant_map_map]
    have hδ1 : (1 : ℤ) ≤ δ := by exact_mod_cast (hm1.trans hMinEqMinLeLeft)
    have hMvPolynomialEqBy_30 : ∀ k, |(P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ))).coeff k| ≤ H := by
      intro k
      rw [coeff_map]
      obtain ⟨d, hd, -⟩ := uniqueTermAtOne (P.coeff k) β _ filterInProof_54 (hPc k)
      rw [hd, hPdef, MvPolynomial.finSuccEquiv_coeff_coeff]
      exact hH _
    have hDerivativeEqBy_7 : ∀ k, |((derivative P).map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ))).coeff k| ≤ δ * H := by
      intro k
      rw [← Polynomial.derivative_map, coeff_derivative]
      by_cases hk : k + 1 ≤ m
      · rw [abs_mul]
        have h1 := hMvPolynomialEqBy_30 (k + 1)
        have h2 : |((k : ℤ) + 1)| ≤ δ := by
          rw [abs_of_nonneg (by positivity)]
          exact_mod_cast (hk.trans hMinEqMinLeLeft)
        calc _ ≤ H * δ := mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
          _ = δ * H := mul_comm _ _
      · rw [coeff_eq_zero_of_natDegree_lt, zero_mul, abs_zero]
        · positivity
        · calc (P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ))).natDegree ≤ m := natDegree_map_le
            _ < k + 1 := by omega
    have hRestrictDegreeIdentity : H ≤ δ * H := by nlinarith
    have hNormLeX : ∀ i j, AbsoluteValue.abs (sylvester (P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ)))
        ((derivative P).map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ))) m (m - 1) i j) ≤ δ * H := by
      intro i j
      rw [AbsoluteValue.abs_apply]
      induction j using Fin.addCases with
      | left j =>
        simp only [sylvester, Matrix.of_apply, Fin.addCases_left]; split_ifs
        exacts [hDerivativeEqBy_7 _, by rw [abs_zero]; positivity]
      | right j =>
        simp only [sylvester, Matrix.of_apply, Fin.addCases_right]; split_ifs
        exacts [(hMvPolynomialEqBy_30 _).trans hRestrictDegreeIdentity, by rw [abs_zero]; positivity]
    have hdetImpl := Matrix.det_le hNormLeX
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at hdetImpl
    rw [hres, resultant]
    have hN : m + (m - 1) ≤ 2 * δ := by omega
    have hfac : (((m + (m - 1)).factorial : ℕ) : ℤ) ≤ (2 * (δ : ℤ)) ^ (m + (m - 1)) := by
      have h1 := Nat.factorial_le_pow (m + (m - 1))
      have h2 : (m + (m - 1)) ^ (m + (m - 1)) ≤ (2 * δ) ^ (m + (m - 1)) := Nat.pow_le_pow_left hN _
      exact_mod_cast h1.trans h2
    calc _ ≤ (((m + (m - 1)).factorial : ℕ) : ℤ) * ((δ : ℤ) * H) ^ (m + (m - 1)) := hdetImpl
      _ ≤ (2 * (δ : ℤ)) ^ (m + (m - 1)) * ((δ : ℤ) * H) ^ (m + (m - 1)) :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = (2 * (δ : ℤ) ^ 2 * H) ^ (m + (m - 1)) := by rw [← mul_pow]; ring
      _ ≤ (2 * (δ : ℤ) ^ 2 * H) ^ (2 * δ) := pow_le_pow_right₀ (by nlinarith) hN
  · intro K _ φ hφ
    have hNormLeK : MvPolynomial.map φ r ≠ 0 := by
      intro h0
      apply hφ
      have := congrArg (fun t : MvPolynomial (Fin 1) K => t.coeff d0) h0
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
      rw [hd0Impl]; exact this
    have hPK : MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map φ Ψ) = P.map (MvPolynomial.map φ) :=
      separateMap _ _
    have hPolynomialIdentity_65 := congrArg (Polynomial.map (MvPolynomial.map (σ := Fin 1) φ)) hAB
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map, ← hPK] at hPolynomialIdentity_65
    refine ⟨fun h0 => ?_, fun x hx => ?_⟩
    · rw [h0, map_zero, derivative_zero, zero_mul, zero_mul, add_zero] at hPolynomialIdentity_65; exact hNormLeK (Polynomial.C_eq_zero.mp hPolynomialIdentity_65.symm)
    · have hx' : MvPolynomial.finSuccEquiv K 1 x * MvPolynomial.finSuccEquiv K 1 x ∣
          MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map φ Ψ) := by
        have := map_dvd (MvPolynomial.finSuccEquiv K 1) hx
        rwa [map_mul] at this
      obtain ⟨q, hq⟩ := hx'
      have hd1Impl : MvPolynomial.finSuccEquiv K 1 x ∣ MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map φ Ψ) :=
        ⟨MvPolynomial.finSuccEquiv K 1 x * q, by rw [hq]; ring⟩
      have hd2Impl : MvPolynomial.finSuccEquiv K 1 x ∣
          derivative (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map φ Ψ)) := by
        rw [hq, mul_assoc, derivative_mul]
        exact dvd_add ((dvd_mul_right _ q).mul_left _) (dvd_mul_right _ _)
      have hMvPolynomialIdentity_5 : MvPolynomial.finSuccEquiv K 1 x ∣ C (MvPolynomial.map φ r) := by
        rw [← hPolynomialIdentity_65]
        exact dvd_add (hd1Impl.mul_right _) (hd2Impl.mul_right _)
      have := natDegree_le_of_dvd hMvPolynomialIdentity_5 (C_ne_zero.mpr hNormLeK)
      rw [natDegree_C, MvPolynomial.natDegree_finSuccEquiv] at this
      omega
/-- 整数在特征 p 的系数域中映为零则被 p 整除。 原名 w439130.v447140.w851393.w376094。-/
theorem castZeroDvd (p : ℕ) [Fact p.Prime] (z : ℤ) (h : Int.castRingHom (PrimeClosure p) z = 0) :
    (p : ℤ) ∣ z := by
  have h2 : algebraMap (ZMod p) (PrimeClosure p) (z : ZMod p) = 0 := by rw [map_intCast]; simpa using h
  rw [map_eq_zero_iff _ (algebraMap (ZMod p) (PrimeClosure p)).injective] at h2
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h2
/-- 沿两个坐标分别应用结式估计，控制破坏无重因子条件的素数。 原名 w439130.v447140.w851393.w157174。-/
theorem controlBadPrimes (dvdMulOfDvdRight : WeightProductDvd) : BadPrimeBound := by
  intro a b δ Φ hD
  classical
  have mvPowerSeriesConstantCoeff_4 : Φ ≠ 0 := by rintro rfl; exact hD.squarefreePull.ne_zero (map_zero _)
  set Lint : ℤ := ∑ d ∈ Φ.support, |Φ.coeff d| with hIntervalIntegrableEqBy
  have hH : ∀ d, |Φ.coeff d| ≤ Lint := by
    intro d
    by_cases hd : d ∈ Φ.support
    · exact Finset.single_le_sum (f := fun d => |Φ.coeff d|) (fun _ _ => abs_nonneg _) hd
    · rw [show Φ.coeff d = 0 by by_contra h; exact hd (MvPolynomial.mem_support_iff.mpr h), abs_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hLintEqBy : 1 ≤ Lint := by
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp mvPowerSeriesConstantCoeff_4; exact le_trans (Int.one_le_abs hd) (hH d)
  have hLc : formMass Φ = (Lint : ℝ) := by simp [Arithmetic.Roth.formMass, hIntervalIntegrableEqBy, Int.cast_sum, Int.cast_abs]
  have hb0Impl : 0 < b := lt_of_lt_of_le hD.pos hD.le
  set equivPerm : Fin 2 ≃ Fin 2 := Equiv.swap 0 1 with hMulMemAdjoin
  set Ψ := MvPolynomial.rename equivPerm Φ with hΨ
  have hFinsuppIdentity_11 : ∀ d : Fin 2 →₀ ℕ, Finsupp.mapDomain equivPerm (Finsupp.mapDomain equivPerm d) = d := by
    intro d
    rw [← Finsupp.mapDomain_comp]
    have hidAux : (equivPerm ∘ equivPerm : Fin 2 → Fin 2) = id := by funext i; simp [hMulMemAdjoin]
    rw [hidAux, Finsupp.mapDomain_id]
  have hCoeffIdentity_70 : ∀ d, Ψ.coeff d = Φ.coeff (Finsupp.mapDomain equivPerm d) := by
    intro d
    conv_lhs => rw [← hFinsuppIdentity_11 d]
    exact MvPolynomial.coeff_rename_mapDomain _ equivPerm.injective _ _
  have hEquivPermIdentity_12 : equivPerm 1 = 0 := by simp [hMulMemAdjoin]
  have hEquivPermIdentity_9 : equivPerm 0 = 1 := by simp [hMulMemAdjoin]
  have hFinsuppIdentity_9 : ∀ (d : Fin 2 →₀ ℕ) (i : Fin 2), (Finsupp.mapDomain equivPerm d) (equivPerm i) = d i := by
    intro d i
    first
      | exact Finsupp.mapDomain_apply (f := ⇑equivPerm) equivPerm.injective d i
      | exact Finsupp.mapDomain_apply equivPerm.injective d i
      | (rw [Finsupp.mapDomain_equiv_apply]; simp)
  have hFinsuppIdentity_15 : ∀ d : Fin 2 →₀ ℕ, (Finsupp.mapDomain equivPerm d) 0 = d 1 := fun d => by rw [← hEquivPermIdentity_12]; exact hFinsuppIdentity_9 d 1
  have hFinsuppIdentity_10 : ∀ d : Fin 2 →₀ ℕ, (Finsupp.mapDomain equivPerm d) 1 = d 0 := fun d => by rw [← hEquivPermIdentity_9]; exact hFinsuppIdentity_9 d 0
  have hIsWeightedHomogeneousEqBy_2 : Ψ.IsWeightedHomogeneous (Arithmetic.Roth.wt b a) δ := by
    intro d hd
    rw [hCoeffIdentity_70] at hd
    have h1 := hD.iso hd
    rw [determinantIndexWeight, hFinsuppIdentity_15, hFinsuppIdentity_10] at h1
    rw [determinantIndexWeight]
    linarith
  have hCoeffIdentity_94 : ∀ d, |Ψ.coeff d| ≤ Lint := fun d => by rw [hCoeffIdentity_70]; exact hH _
  have hSquarefreeEqBy_4 : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) Ψ) := by
    rw [hΨ, MvPolynomial.map_rename]
    exact squarefreeEquiv (MvPolynomial.renameEquiv ℚ equivPerm).toRingEquiv hD.squarefreePull
  obtain ⟨c1, hc1, hSubalgebraBound_9, hAlgebraMapNeRoot_5⟩ := repeatedFactorAxis a b δ Lint Φ hD.pos hb0Impl (by have := hD.factorialBound; omega)
    hD.iso hD.squarefreePull hH
  obtain ⟨c2, hc2Impl, hSubalgebraEqBy_3, hAddEqBy_69⟩ := repeatedFactorAxis b a δ Lint Ψ hb0Impl hD.pos (by have := hD.factorialBound; omega)
    hIsWeightedHomogeneousEqBy_2 hSquarefreeEqBy_4 hCoeffIdentity_94
  obtain ⟨e, he0, getDInProof_2, hELeK⟩ : ∃ e : ℤ, e ≠ 0 ∧ |e| ≤ Lint ^ 2 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ e →
      ((a = 1 ∧ b = 1) ∨ (¬ (MvPolynomial.X 0 : BinaryRing p) ∣ reduceForm p Φ ∧ ¬ (MvPolynomial.X 1 : BinaryRing p) ∣ reduceForm p Φ)) := by
    by_cases hab : a = 1 ∧ b = 1
    · exact ⟨1, one_ne_zero, by rw [abs_one]; nlinarith, fun p _ _ => Or.inl hab⟩
    · obtain ⟨hClosedBallMembership, hX1⟩ := hD.adjoinMembership_2.resolve_left hab
      have hex : ∀ i : Fin 2, ¬ (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ) ∣ Φ →
          ∃ d, Φ.coeff d ≠ 0 ∧ d i = 0 := by
        intro i hi
        by_contra hc
        push_neg at hc
        apply hi
        have := allExponentsDvd i 1 Φ fun d hd =>
          Nat.one_le_iff_ne_zero.mpr (hc d (MvPolynomial.mem_support_iff.mp hd))
        rwa [pow_one] at this
      have hnd : ∀ (p : ℕ) [Fact p.Prime] (i : Fin 2) (d : Fin 2 →₀ ℕ), d i = 0 → ¬ (p : ℤ) ∣ Φ.coeff d →
          ¬ (MvPolynomial.X i : BinaryRing p) ∣ reduceForm p Φ := by
        intro p _ i d hdi hp hdivImpl
        obtain ⟨q, hq⟩ := hdivImpl
        have h1 := congrArg (fun t : BinaryRing p => t.coeff d) hq
        simp only [MvPolynomial.coeff_X_mul'] at h1
        rw [if_neg (by simpa [Finsupp.mem_support_iff] using hdi)] at h1
        rw [reduceForm, MvPolynomial.coeff_map] at h1
        exact hp (castZeroDvd p _ h1)
      obtain ⟨d0, hd0Impl, hHdet_7⟩ := hex 0 hClosedBallMembership
      obtain ⟨d1, hd1Impl, hLint_7⟩ := hex 1 hX1
      refine ⟨Φ.coeff d0 * Φ.coeff d1, mul_ne_zero hd0Impl hd1Impl, ?_, fun p _ hp => Or.inr ⟨?_, ?_⟩⟩
      · rw [abs_mul, pow_two]
        exact mul_le_mul (hH d0) (hH d1) (abs_nonneg _) (by linarith)
      · exact hnd p 0 d0 hHdet_7 fun h => hp (dvd_mul_of_dvd_left h _)
      · exact hnd p 1 d1 hLint_7 fun h => hp (dvd_mul_of_dvd_right h _)
  refine ⟨c1 * c2 * e, mul_ne_zero (mul_ne_zero hc1 hc2Impl) he0, ?_, ?_⟩
  · have hLe_58 : 3 ≤ δ := by have := hD.pos; have := hD.le; have := hD.factorialBound; omega
    have hDne : c1 * c2 * e  ≠ 0 := mul_ne_zero (mul_ne_zero hc1 hc2Impl) he0
    have hB0 : (0 : ℤ) ≤ 2 *    (δ : ℤ) ^ 2 * Lint := mul_nonneg (by positivity) (by linarith)
    have hDiscrIdentity : |c1 * c2 *   e| ≤ (2 * (δ : ℤ) ^ 2 * Lint) ^ (2 * δ) * (2 * (δ : ℤ) ^ 2 * Lint) ^ (2 * δ) *
        Lint ^ 2 := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hSubalgebraBound_9 hSubalgebraEqBy_3 (abs_nonneg _) (pow_nonneg hB0 _)) getDInProof_2 (abs_nonneg _)
        (mul_nonneg (pow_nonneg hB0 _) (pow_nonneg hB0 _))
    have hD1 : (1 : ℝ) ≤ |((c1  * c2 * e : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hDne
    have hLr : (1 : ℝ) ≤ Lint   := by exact_mod_cast hLintEqBy
    have hδr : (3 : ℝ) ≤ δ :=   by exact_mod_cast hLe_58
    have hValuationEqZeroLtIff : (0 : ℝ) < δ  := by linarith
    have hAbsPosIdentity : (0 : ℝ) < Lint := by linarith
    have hToRealEqENNReal_2 : (0 : ℝ) < 2  * (δ : ℝ) ^ 2 * Lint := mul_pos (mul_pos two_pos (pow_pos hValuationEqZeroLtIff 2)) hAbsPosIdentity
    have hcast : |((c1 * c2     * e : ℤ) : ℝ)| ≤ (2 * (δ : ℝ) ^ 2 * Lint) ^ (2 * δ) *
        (2 * (δ : ℝ) ^ 2 * Lint) ^ (2 * δ) * (Lint : ℝ) ^ 2 := by
      rw [← Int.cast_abs]; exact_mod_cast hDiscrIdentity
    have hLogBound_43 : Real.log (2  * (δ : ℝ) ^ 2 * Lint) = Real.log 2 + 2 * Real.log δ + Real.log Lint := by
      rw [Real.log_mul (mul_pos two_pos (pow_pos hValuationEqZeroLtIff 2)).ne' hAbsPosIdentity.ne',
        Real.log_mul two_ne_zero (pow_pos hValuationEqZeroLtIff 2).ne', Real.log_pow]
      push_cast; ring
    have hLogEqLogLeLog : Real.log ((2 * (δ : ℝ) ^ 2 * Lint) ^ (2 * δ) * (2 * (δ : ℝ) ^ 2 * Lint) ^ (2 * δ) *
        (Lint : ℝ) ^ 2) = 4     * δ * (Real.log 2 + 2 * Real.log δ + Real.log Lint) + 2 * Real.log Lint := by
      rw [Real.log_mul (mul_pos (pow_pos hToRealEqENNReal_2 _) (pow_pos hToRealEqENNReal_2 _)).ne' (pow_pos hAbsPosIdentity 2).ne',
        Real.log_mul (pow_pos   hToRealEqENNReal_2 _).ne' (pow_pos hToRealEqENNReal_2 _).ne', Real.log_pow, Real.log_pow,
        hLogBound_43]
      push_cast; ring
    have hmax : max 1 (formMass Φ) = (Lint : ℝ) := by rw [hLc]; exact max_eq_right hLr
    have hmaxD : max 1 |((c1  * c2 * e : ℤ) : ℝ)| = |((c1 * c2 * e : ℤ) : ℝ)| := max_eq_right hD1
    rw [intHt, hmaxD, hmax]
    have differentiableOnEqExp := Real.log_le_log (by linarith) hcast
    rw [hLogEqLogLeLog] at differentiableOnEqExp
    have hl2Impl : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
    have hLogLePow_21 : Real.log δ ≤ δ - 1 := Real.log_le_sub_one_of_pos hValuationEqZeroLtIff
    have hAlgebraMapEqLL : 0 ≤ Real.log Lint := Real.log_nonneg hLr
    nlinarith [mul_le_mul_of_nonneg_left hl2Impl.le hValuationEqZeroLtIff.le, mul_le_mul_of_nonneg_left hLogLePow_21 hValuationEqZeroLtIff.le,
      mul_nonneg (by linarith   : (0 : ℝ) ≤ δ - 1) hAlgebraMapEqLL]
  · intro p hpF hpD _; haveI := hpF
    have hp1 : ¬ (p : ℤ) ∣ c1 := fun h => hpD (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
    have hp2 : ¬ (p : ℤ) ∣ c2 := fun h => hpD (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
    have hpe : ¬ (p : ℤ) ∣ e := fun h => hpD (dvd_mul_of_dvd_right h _)
    obtain ⟨hNeInProof, hsq1⟩ := hAlgebraMapNeRoot_5 (PrimeClosure p) (Int.castRingHom (PrimeClosure p)) fun h => hp1 (castZeroDvd p _ h)
    obtain ⟨-, hsq2⟩ := hAddEqBy_69 (PrimeClosure p) (Int.castRingHom (PrimeClosure p)) fun h => hp2 (castZeroDvd p _ h)
    refine ⟨?_, hELeK p hpe⟩
    intro x hx
    have hx0 : x * x ∣ MvPolynomial.map (Int.castRingHom (PrimeClosure p)) Φ := hx
    have h0 : x.degreeOf 0 = 0 := hsq1 x hx0
    have h1 : x.degreeOf 1 = 0 := by
      have hx' : MvPolynomial.rename equivPerm x * MvPolynomial.rename equivPerm x ∣
          MvPolynomial.map (Int.castRingHom (PrimeClosure p)) Ψ := by
        rw [hΨ, MvPolynomial.map_rename, ← map_mul]
        exact map_dvd (MvPolynomial.rename equivPerm) hx0
      have h2 := hsq2 _ hx'
      have h3 := MvPolynomial.degreeOf_rename_of_injective (p := x) equivPerm.injective 1
      rw [hEquivPermIdentity_12] at h3; rw [← h3]; exact h2
    have hdegImpl : ∀ i : Fin 2, x.degreeOf i = 0 := by intro i; fin_cases i; exacts [h0, h1]
    have hxC : x = MvPolynomial.C (x.coeff 0) := by
      ext d
      rw [MvPolynomial.coeff_C]
      split_ifs with hd
      · rw [hd]
      · by_contra hne'
        have hmem : d ∈ x.support := MvPolynomial.mem_support_iff.mpr hne'
        apply hd
        refine Finsupp.ext fun i => ?_
        have := MvPolynomial.monomial_le_degreeOf i hmem
        rw [hdegImpl i] at this
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
    have hc : x.coeff 0 ≠ 0 := by
      intro h; rw [h, map_zero] at hxC
      rw [hxC, zero_mul, zero_dvd_iff] at hx0
      exact hNeInProof hx0
    rw [hxC]; exact (Ne.isUnit hc).map MvPolynomial.C
end Arithmetic.Roth.WittDerivationOperator
end
end

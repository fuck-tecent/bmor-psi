import Mathlib
import Conjectures.Goldbach.AlreadRidoutPlaces.FieldHeightData
import Conjectures.Goldbach.AlreadRidoutPlaces.PrimeSpecialization

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 把取值界的计算归结为二元式的系数恒等式。 -/

/- P.M98778 → P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT
   直接导入 P.M59609、P.M19983。-/
section
namespace Arithmetic
open modularCard
/-- 在给定基数与次数限制下，对两项消失参数使用同一函数界。 原名 w439130.w109773。-/
def UniformVanishing (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → IntegerPrimeVanishingCriterion ι κ φ n s k (B k) (B k)
end Arithmetic
end

/- P.M84285 → P.AbcPolynomialMethod.BinaryFormValueBounds.SqrtCondition
   直接导入 P.M05058、P.M98778。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 由整数系数的绝对值和得到其对数非负。 原名 w439130.v447140.w115591。-/
theorem logMassNonnegative (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ Real.log (formMass Φ) := by
  rcases Finset.eq_empty_or_nonempty Φ.support with h | ⟨m, hm⟩
  · simp [formMass, h]
  · apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ |(Φ.coeff m : ℝ)| := by
      have h0 : Φ.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h0
    unfold formMass
    exact h1.trans (Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun i _ => abs_nonneg _) hm)
end Arithmetic.Roth
end
end

/- P.M41319 → P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableCondition2
   直接导入 P.M77217、P.M84285、P.M98778。-/
section
noncomputable section
namespace Arithmetic.Roth
/-- 从参数公式读出整数预算对层数和分组规模的下界。 原名 w439130.v447140.w302071。-/
theorem budgetLower (n d t : ℕ) :
    n ≤ integerBudget n d t ∧ 3 ≤ integerBudget n d t ∧ 2 * groupingScale n d t ^ 2 + 7 ≤ integerBudget n d t := by
  have h : n ≤ enlargedScale n d t := by
    unfold enlargedScale combinedScale
    generalize squaredScale (2 * (n - 1)) (baseDegree n d t) = a
    generalize degreeCorrection n d t = b
    generalize baseDegree n d t = c
    omega
  unfold integerBudget
  generalize groupingScale n d t ^ 2 = a
  generalize enlargedScale n d t = b at h ⊢
  generalize (d + 2 * rothSize d t + 2) ^ 8 = c
  refine ⟨?_, by omega, by omega⟩
  nlinarith
/-- 验证主变量、关系和生成元三个有限集合的基数都不超过整数预算。 原名 w439130.v447140.w506586。-/
theorem carrierSizes (n d t : ℕ) :
    Fintype.card (ValueVariables (groupingScale n d t ^ 2 + 1)) ≤ integerBudget n d t ∧
      Fintype.card (RelationIndex (groupingScale n d t ^ 2 + 1)) ≤ integerBudget n d t ∧
      Fintype.card (GeneratorIndex (groupingScale n d t ^ 2 + 1)) ≤ integerBudget n d t := by
  have hk := (budgetLower n d t).2.2
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  generalize groupingScale n d t ^ 2 = a at hk ⊢
  omega
/-- 目标指数为负时，用高度非负性直接得到所需估计。 原名 w439130.v447140.w997174。-/
theorem negativeExponentCase {n d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 1 ≤ C)
    (hneg : (d : ℝ) - κ - 2 * β < 0) : TruncatedFormBound n d κ β C F := by
  intro x y _ _ hH
  have hL := logMassNonnegative F
  have h0 : 0 < Real.log (pairHeight x y) := by nlinarith
  have hN : 0 ≤ truncatedLogVal (n - 1) (evalPair F x y) := Finset.sum_nonneg fun l hl =>
    mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hl).one_lt.le))
  nlinarith [mul_neg_of_neg_of_pos hneg h0]
/-- 将判据参数代入二元式的高度常数公式。 原名 w439130.v447140.w851469。-/
theorem admissibleHeightBound {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      IntegerPrimeVanishingCriterion (ValueVariables (groupingScale n d t ^ 2 + 1)) (RelationIndex (groupingScale n d t ^ 2 + 1)) (GeneratorIndex (groupingScale n d t ^ 2 + 1))
        n 2 (integerBudget n d t) (J₀ n d t) (Q n d t))
    (hP : AdmissibleBudget adm) (hL : LocalToPositive) (hS : RemoveAxisRestriction) :
    TruncatedFor adm fun n d t => degreeBudget (quadraticBudget (J₀ n d t) (Q n d t) (integerBudget n d t)) d := by
  intro n d t hn hd κ hκ F hF
  by_cases hβ : 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ
  swap
  · exact negativeExponentCase (by unfold degreeBudget; exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity))
      (by linarith)
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact hS n d _ κ _ hd
    (fun F' hF' ha => hL n d _ _ K h e t₀ _ _ κ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF
/-- 按允许指数条件之间的蕴含关系限制二元式估计。 原名 w439130.v447140.w639077。-/
theorem restrictAdmissible {adm hMulVecLinIdentity : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hA : ∀ n d κ, hMulVecLinIdentity n d κ → adm n d κ)
    (h : TruncatedFor adm C) : TruncatedFor hMulVecLinIdentity C :=
  fun n d t hn hd κ hκ F hF => h n d t hn hd κ (hA n d κ hκ) F hF
/-- 对另一种高度估计沿允许条件的蕴含关系传递结论。 原名 w439130.v447140.w405308。-/
theorem restrictHeight {adm hMulVecLinIdentity : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hA : ∀ n d κ, hMulVecLinIdentity n d κ → adm n d κ)
    (h : OutsideFor adm C) : OutsideFor hMulVecLinIdentity C :=
  fun n d t hn hd κ hκ F hF => h n d t hn hd κ (hA n d κ hκ) F hF
/-- 从统一消失判据和辅助参数估计推出多项式界与多处逼近结论。 原名 w439130.v447140.w128601。-/
theorem ridoutWith {B : ℕ → ℕ} (hB : UniformVanishing B) (hP : TailBudget) (hL : LocalToPositive)
    (hS : RemoveAxisRestriction) (hCS : TransferAdmissible) (symplecticGroupInProof_18 : TransferToPolynomial) (hR : SqrtToRidout) (hA : SqrtToCubic) (hK : SqrtToTail) :
    TruncatedFamily (binaryHeightBudget B) ∧ OutsideFamily (binaryHeightBudget B) ∧ SupportedFamily (binaryHeightBudget B) ∧ RidoutWith (ridoutBound (binaryHeightBudget B)) ∧
      RadicalForPrecision (cubicBound (binaryHeightBudget B)) := by
  have h : TruncatedFamily (binaryHeightBudget B) := admissibleHeightBound (J₀ := fun n d t => B (integerBudget n d t))
    (Q := fun n d t => B (integerBudget n d t))
    (fun n d t hn _ => hB _ _ _ n 2 (integerBudget n d t) (carrierSizes n d t).1 (carrierSizes n d t).2.1
      (carrierSizes n d t).2.2 (by omega) (budgetLower n d t).1 (by have := (budgetLower n d t).2.1; omega))
    hP hL hS
  have hs := hCS _ _ h
  exact ⟨h, hs, symplecticGroupInProof_18 _ _ hs, hR _ (restrictHeight hK hs), hA _ (restrictAdmissible hK h)⟩
end Arithmetic.Roth
end
end

/- P.M36884 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.CastNeZeroOut
   直接导入 P.M53251、P.M28137。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open APF APF.PPM.WCP MvPolynomial
/-- 对有限和逐项应用加权齐次条件。 原名 w439130.v447140.w851393.w482896。-/
theorem homogeneousSum {σ R ι : Type} [CommSemiring R] {w : σ → ℝ} {m : ℝ} (s : Finset ι)
    (φ : ι → MvPolynomial σ R) (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w m) :
    (∑ i ∈ s, φ i).IsWeightedHomogeneous w m := by
  classical
  intro d hd
  rw [MvPolynomial.coeff_sum] at hd
  obtain ⟨i, hi, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  exact h i hi hNeInProof
/-- 同权次多项式之差保持加权齐次性。 原名 w439130.v447140.w851393.w069832。-/
theorem homogeneousSub {σ R : Type} [CommRing R] {w : σ → ℝ} {m : ℝ} {φ ψ : MvPolynomial σ R}
    (hφ : φ.IsWeightedHomogeneous w m) (hψ : ψ.IsWeightedHomogeneous w m) :
    (φ - ψ).IsWeightedHomogeneous w m := by
  intro d hd
  rw [MvPolynomial.coeff_sub] at hd
  by_cases h : φ.coeff d = 0
  · rw [h, zero_sub, neg_ne_zero] at hd
    exact hψ hd
  · exact hφ h
/-- 以相等的权次改写加权齐次条件。 原名 w439130.v447140.w851393.w690449。-/
theorem homogeneousCongr {σ R : Type} [CommSemiring R] {w : σ → ℝ} {m m' : ℝ}
    {φ : MvPolynomial σ R} (h : φ.IsWeightedHomogeneous w m) (e : m = m') : φ.IsWeightedHomogeneous w m' :=
  e ▸ h
/-- 逐个坐标核对二元自然数权与实数权。 原名 w439130.v447140.w851393.w543194。-/
theorem binaryWeightCast (a b : ℕ) (i : Fin 2) : binaryWeights a b i = (Arithmetic.Roth.wt a b i : ℝ) := by
  fin_cases i <;> simp [binaryWeights, Arithmetic.Roth.wt]
/-- 第零层的权等于原权除以 p。 原名 w439130.v447140.w851393.w502380。-/
theorem firstLevelWeight (p : ℕ) [Fact p.Prime] (a b : ℕ) (i : Fin 2) :
    binaryWeights a b i * natBd p (coordIndex i 0) = (Arithmetic.Roth.wt a b i : ℝ) / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : natBd p (coordIndex i 0) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
  rw [hd, zero_add, pow_one, binaryWeightCast]
  field_simp <;> ring
/-- 第一层的权恰为原权。 原名 w439130.v447140.w851393.w813153。-/
theorem secondLevelWeight (p : ℕ) [Fact p.Prime] (a b : ℕ) (i : Fin 2) :
    binaryWeights a b i * natBd p (coordIndex i 1) = (Arithmetic.Roth.wt a b i : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : natBd p (coordIndex i 1) = (p : ℝ) ^ 2 / (p : ℝ) ^ 2 := rfl
  rw [hd, div_self (pow_ne_zero 2 hp), mul_one, binaryWeightCast]
/-- 将指数推到第零层后，总权等于原权的 p 分之一。 原名 w439130.v447140.w851393.w329497。-/
theorem weightAfterZeroLevelMap (p : ℕ) [Fact p.Prime] (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (fun v : inrE twoDepths => binaryWeights a b v.1.1 * natBd p v) (m.mapDomain fun i => coordIndex i 0) =
      (Finsupp.weight (Arithmetic.Roth.wt a b) m : ℝ) / p := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · simp
  · intro f g hf hg
    rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg, Nat.cast_add, add_div]
  · intro i k
    rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]
    have h : binaryWeights a b (coordIndex i 0).1.1 * natBd p (coordIndex i 0) = (Arithmetic.Roth.wt a b i : ℝ) / p :=
      firstLevelWeight p a b i
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
    rw [h]
    ring
/-- 通过指数推前公式证明改变量后的加权齐次性。 原名 w439130.v447140.w851393.w107957。-/
theorem homogeneousAfterZeroLevelMap {p : ℕ} [Fact p.Prime] (a b e : ℕ) {f : BinaryRing p}
    (hf : f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) e) :
    (lo p f).IsWeightedHomogeneous (fun v : inrE twoDepths => binaryWeights a b v.1.1 * natBd p v) ((e : ℝ) / p) := by
  classical
  rw [f.as_sum, map_sum]
  refine homogeneousSum _ _ fun m hm => ?_
  rw [lo, rename_monomial]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [weightAfterZeroLevelMap, hf (mem_support_iff.1 hm)]
/-- 合并两个坐标的权重得到权次 a 加 b。 原名 w439130.v447140.w851393.w625972。-/
theorem homogeneousWeightSum (p : ℕ) [Fact p.Prime] (a b : ℕ) :
    (crossCoordinate p a b).IsWeightedHomogeneous (fun v : inrE twoDepths => binaryWeights a b v.1.1 * natBd p v) ((a : ℝ) + b) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have t1 := ((isWeightedHomogeneous_C (fun v : inrE twoDepths => binaryWeights a b v.1.1 * natBd p v) (b : PrimeClosure p)).mul
    ((isWeightedHomogeneous_X (PrimeClosure p) (fun v : inrE twoDepths => binaryWeights a b v.1.1 * natBd p v) (coordIndex 1 0)).pow p)).mul
    (isWeightedHomogeneous_X (PrimeClosure p) (fun v : inrE twoDepths => binaryWeights a b v.1.1 * natBd p v) (coordIndex 0 1))
  have t2 := ((isWeightedHomogeneous_C (fun v : inrE twoDepths => binaryWeights a b v.1.1 * natBd p v) (a : PrimeClosure p)).mul
    ((isWeightedHomogeneous_X (PrimeClosure p) (fun v : inrE twoDepths => binaryWeights a b v.1.1 * natBd p v) (coordIndex 0 0)).pow p)).mul
    (isWeightedHomogeneous_X (PrimeClosure p) (fun v : inrE twoDepths => binaryWeights a b v.1.1 * natBd p v) (coordIndex 1 1))
  have h0 : (Arithmetic.Roth.wt a b 0 : ℝ) = a := by simp [Arithmetic.Roth.wt]
  have h1 : (Arithmetic.Roth.wt a b 1 : ℝ) = b := by simp [Arithmetic.Roth.wt]
  have e1 : (0 : ℝ) + p • (binaryWeights a b 1 * natBd p (coordIndex 1 0)) + binaryWeights a b 0 * natBd p (coordIndex 0 1) = a + b := by
    rw [firstLevelWeight, secondLevelWeight, nsmul_eq_mul, h0, h1]
    field_simp <;> ring
  have e2 : (0 : ℝ) + p • (binaryWeights a b 0 * natBd p (coordIndex 0 0)) + binaryWeights a b 1 * natBd p (coordIndex 1 1) = a + b := by
    rw [firstLevelWeight, secondLevelWeight, nsmul_eq_mul, h0, h1]
    field_simp <;> ring
  unfold crossCoordinate
  exact homogeneousSub (homogeneousCongr t1 e1) (homogeneousCongr t2 e2)
/-- 将同次各项合并，证明素特征下的权次恒等条件。 原名 w439130.v447140.w851393.w963248。-/
theorem provePrimeSupIdentity : LiftWeightBound := by
  intro p _ a b E Q hQ
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hh : (liftAux p a b Q).IsWeightedHomogeneous (fun v : inrE twoDepths => binaryWeights a b v.1.1 * natBd p v) ((E : ℝ) / p) := by
    rw [liftAux, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    refine homogeneousSum _ _ fun j _ => ?_
    by_cases hj : p * (a + b) * j ≤ E
    · have e : ((E - p * (a + b) * j : ℕ) : ℝ) / p + j • ((a : ℝ) + b) = (E : ℝ) / p := by
        rw [Nat.cast_sub hj, nsmul_eq_mul]
        push_cast
        field_simp <;> ring
      rw [← e]
      exact (homogeneousAfterZeroLevelMap a b _ (hQ j).1).mul ((homogeneousWeightSum p a b).pow j)
    · rw [(hQ j).2 (not_le.1 hj), map_zero, zero_mul]
      intro d hd
      exact absurd (by simp) hd
  exact depIffSupp.2 fun m hm => (hh (mem_support_iff.1 hm)).le
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M02278 → P.AbcPolynomialMethod.NullSpaceVanishing.PowBoundLeTrans
   直接导入 P.M38318。-/
section
namespace Arithmetic.ConstTuple
/-- 展开元组规模界的递推式，下一层参数按平方增长。 原名 w439130.w949381.w445221。-/
theorem tupleStep (l M : ℕ) : arTuple4 (l + 1) M = 2 * M + arTuple4 l (8 * (2 * M + 1) ^ 2) := rfl
/-- 固定层数时，规模界随初始参数单调增加。 原名 w439130.w949381.w299698。-/
theorem tupleMonoSize : ∀ (l M M' : ℕ), M ≤ M' → arTuple4 l M ≤ arTuple4 l M'
  | 0, M, M', _ => by simp [arTuple4]
  | l + 1, M, M', h => by
    rw [tupleStep, tupleStep]
    have h1 : 8 * (2 * M + 1) ^ 2 ≤ 8 * (2 * M' + 1) ^ 2 := by
      have : 2 * M + 1 ≤ 2 * M' + 1 := by omega
      have := Nat.pow_le_pow_left this 2
      omega
    have h2 := tupleMonoSize l _ _ h1
    omega
/-- 增加一层不会减小规模界。 原名 w439130.w949381.w349565。-/
theorem tupleLeNext (l M : ℕ) : arTuple4 l M ≤ arTuple4 (l + 1) M := by
  rw [tupleStep]
  have h1 : M ≤ 8 * (2 * M + 1) ^ 2 := by nlinarith
  have h2 := tupleMonoSize l _ _ h1
  omega
/-- 逐层比较得到规模界关于层数的单调性。 原名 w439130.w949381.w351762。-/
theorem tupleMonoDepth (M l l' : ℕ) (h : l ≤ l') : arTuple4 l M ≤ arTuple4 l' M := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (tupleLeNext _ M)
/-- 指数至少为一时，幂外的自然数加项可以并入底数。 原名 w439130.w949381.w797645。-/
theorem absorbIntoPower (a b : ℕ) : ∀ k : ℕ, 1 ≤ k → a ^ k + b ≤ (a + b) ^ k
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := absorbIntoPower a b (k + 1) (by omega)
    have e1 : a ^ (k + 2) = a ^ (k + 1) * a := pow_succ a (k + 1)
    have e2 : (a + b) ^ (k + 2) = (a + b) ^ (k + 1) * (a + b) := pow_succ (a + b) (k + 1)
    have h3 : (a ^ (k + 1) + b) * (a + b) ≤ (a + b) ^ (k + 1) * (a + b) :=
      Nat.mul_le_mul_right _ ih
    have h4 : b ≤ b * b := Nat.le_mul_self b
    rw [e1, e2]
    nlinarith [Nat.zero_le (a ^ (k + 1) * b), Nat.zero_le (b * a)]
/-- 用三次幂统一控制参数的平方更新及额外加项。 原名 w439130.w949381.w443754。-/
theorem tupleCubicStep (M : ℕ) : 8 * (8 * (2 * M + 1) ^ 2) + 8 + 2 * M ≤ (8 * M + 8) ^ 3 := by
  nlinarith [Nat.zero_le (M * M * M), Nat.zero_le (M * M), Nat.zero_le M]
/-- 递归估计规模界，指数为三的层数次幂。 原名 w439130.w949381.w698497。-/
theorem tuplePowerBound : ∀ (l M : ℕ), arTuple4 l M ≤ (8 * M + 8) ^ (3 ^ l)
  | 0, M => by simp [arTuple4]
  | l + 1, M => by
    rw [tupleStep]
    set X := 8 * (2 * M + 1) ^ 2 with hX
    have ih := tuplePowerBound l X
    have hk : 1 ≤ 3 ^ l := Nat.one_le_pow _ _ (by norm_num)
    have h1 : (8 * X + 8) ^ (3 ^ l) + 2 * M ≤ (8 * X + 8 + 2 * M) ^ (3 ^ l) :=
      absorbIntoPower _ _ _ hk
    have h2 : (8 * X + 8 + 2 * M) ^ (3 ^ l) ≤ ((8 * M + 8) ^ 3) ^ (3 ^ l) :=
      Nat.pow_le_pow_left (by rw [hX]; exact tupleCubicStep M) _
    have h3 : ((8 * M + 8) ^ 3) ^ (3 ^ l) = (8 * M + 8) ^ (3 ^ (l + 1)) := by
      rw [← pow_mul, pow_succ 3 l, Nat.mul_comm (3 ^ l) 3]
    omega
/-- 合并两种单调性和显式上界，得到元组参数估计。 原名 w439130.w949381.w258432。-/
theorem tupleBounds : TupleSizeBounds := by
  refine ⟨fun l l' M M' hl hM => ?_, tuplePowerBound⟩
  exact le_trans (tupleMonoSize l M M' hM) (tupleMonoDepth M' l l' hl)
end Arithmetic.ConstTuple
end

/- P.M56307 → P.AbcPolynomialMethod.NullSpaceVanishing.CoeffIdentity
   直接导入 P.M38318、Q.M77866、P.M19792、P.M04901。-/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
section hsInProof_3
open WVD MvPolynomial
open scoped Polynomial
/-- 构造权受控的非零辅助式，使指定代入后的常数项为零。 原名 w439130.w949381.w348625。-/
theorem constantTermWitness (l M : ℕ) : ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, LocSm2 w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → PolyH w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ PolyH w (arTuple4 l M) H ∧
        ∀ τ, ConstSaturation rk τ → TopConst T τ → SuppFinsupp w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    refine ⟨1, one_ne_zero, ?_, ?_⟩
    · simpa [arTuple4] using PolyH.C (w := w) 0 (1 : k)
    · intro τ _ _ h
      exfalso
      have h0 : ({v | rk v < 0} : Set σ) = ∅ := by simp
      rw [h0, supported_empty, Algebra.mem_bot] at hl
      obtain ⟨c, rfl⟩ := hl
      rw [AlgHom.commutes] at h
      have hc : c ≠ 0 := by rintro rfl; simp at hP
      have := h 0 (by simp [mem_support_iff, hc])
      simp at this
      omega
  | succ l ih =>
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    obtain ⟨H, U, P₁, r, hH, hAevalEqAlgebraMap_4, hPU, hSphereMembership_3, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [hPU, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at hPU; exact hP hPU
    have hN₁ := hN.actA hP hd
    have hl₁ := qMemSupp hl hP hd
    obtain ⟨Q, hPQ, polynomialCondition_12, hQl, hQ⟩ := evalEqZero13 (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, lastInProof_6, commuteInProof_56, hs'', latticeConditionM, castInProof_96⟩ :=
      elim hT.hValuePos_10 hT.iEqJ hP₁ hPQ hl₁ hQl hN₁ polynomialCondition_12 hs' hM'
    obtain ⟨H', hHImpl, hMulVecMulVecIdentity, hHHHs⟩ := ih (8 * (2 * M + 1) ^ 2) hT R N' s' hR lastInProof_6 commuteInProof_56 hs'' latticeConditionM
    refine ⟨H * H', mul_ne_zero hH hHImpl, ?_, fun τ ht hc h => ?_⟩
    · show PolyH w (2 * M + arTuple4 l (8 * (2 * M + 1) ^ 2)) (H * H')
      exact hAevalEqAlgebraMap_4.mul hMulVecMulVecIdentity
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := hSphereMembership_3
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [hPU, map_mul] at h
      have h₁ := h.aAux hU
      rw [hHHHs τ ht hc (castInProof_96 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]
end hsInProof_3
section hsInProof_4
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
/-- 利用有限整数格点上的高阶消失条件推出有界权坐标式恒为零。 原名 w439130.w949381.w700799。-/
theorem boxVanishing (d n M : ℕ) : ∀ (p : ℕ) [Fact p.Prime], arTuple2 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : psIdl K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ smDep p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arTuple2 d n M) → Q ∈ smDep4 _ K (wittVec2 p K ω) 1 θ) → Q = 0 := by
  intro p _ hAdjoinMembership K _ _ _ N θ Q hθ hN hQ hω
  have hMulIdentity_149 : arTuple4 (n * d) M < p := hAdjoinMembership
  by_contra hAevalGtElim
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have hNsImpl : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, hAevalEqAlgebraMap_4, hPeriodicIdentity_2⟩ := constantTermWitness (n * d) M (WVD.dep37 (p := p) (n := d) (k := K)) (rename ArFm.polyMvP3 Q) _ _
    (fun h => hAevalGtElim (rename_injective ArFm.polyMvP3 ArFm.injInr3 (by simpa using h)))
    (ArFm.renameMemSupp Q) (ArFm.renameA hQ) (Nat.succ_pos _) hNsImpl
  obtain ⟨H₀, rfl, hdegImpl⟩ := WVD.LeNeZeroRenameEq.renameEqDeg hMulIdentity_149 hAevalEqAlgebraMap_4
  refine hH ?_
  rw [ArFm.gEqZero3 hMulIdentity_149 hdegImpl fun ω h => ?_, map_zero]
  have h2 := hPeriodicIdentity_2 (WVD.trans (wittVec2 p K ω)) (WVD.suppToSubr _) (WVD.shiftGt4 _) (by
    rw [ArFm.rename4]
    exact ArFm.rename2 hθ (hω ω h))
  rw [WVD.constCoeff3, WVD.ev, aeval_rename] at h2
  simpa [Function.comp_def, wittVecE8, aeval_eq_eval] using h2
/-- 从格点消失引理导出一般多项式元组的推广条件。 原名 w439130.w949381.v799816。-/
theorem extendTupleConditions : TupleExtension := by
  unfold TupleExtension
  intro d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn powerSeriesCoeff_13 hθ hN hQ hω z
  refine depEqZero2.2 fun I hI => ?_
  have hdegImpl : D p K I Q ∈ smDep p dep K 1 N := depIffSupp.2 fun a ha =>
    (depIffSupp.1 (depMem I hQ) a ha).trans (sub_le_self _ (degNonneg (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arTuple2 d n M) →
      D p K I Q ∈ smDep4 dep K (wittVec2 p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => depIffSupp5.2 fun a ha => by
    have h1 := depIffSupp5.1 (depMem14 I (hω ω h)) a ha
    have h2 : idlEqP p (valLtOne2 T) a ≤ idlEqP p 1 a := suppLeSumLe (fun l => by unfold valLtOne2; split_ifs <;> simp) a
    linarith
  have h0 := boxVanishing d n M p hp K _ θ _ hθ hN (ArFm.depMemMul hn powerSeriesCoeff_13 hdegImpl)
    fun ω h => ArFm.depMem17 hn ω (hind ω h)
  rw [← ArFm.evalE45 hn z, h0, map_zero]
end hsInProof_4
end Arithmetic.ConstTuple
end
end

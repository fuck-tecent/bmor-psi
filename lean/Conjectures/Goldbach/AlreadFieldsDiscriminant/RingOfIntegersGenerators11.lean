import Conjectures.Goldbach.AlreadFieldsDiscriminant.RingOfIntegersGenerators
import Conjectures.Goldbach.AlreadFieldsDiscriminant.RandomIntegerVariables
import Conjectures.Goldbach.AlreadFieldsDiscriminant.PrimeWeightedDegrees
import Conjectures.Goldbach.AlreadFieldsDiscriminant.WittCellGeometry
import Conjectures.Goldbach.AlreadFieldsDiscriminant.RingOfIntegersGenerators3
import Conjectures.Goldbach.AlreadFieldsDiscriminant.RingOfIntegersGenerators4
import Conjectures.Goldbach.AlreadFieldsDiscriminant.RingOfIntegersGenerators5
import Conjectures.Goldbach.AlreadFieldsDiscriminant.RingOfIntegersGenerators6
import Conjectures.Goldbach.AlreadFieldsDiscriminant.RingOfIntegersGenerators7
import Conjectures.Goldbach.AlreadFieldsDiscriminant.RingOfIntegersGenerators8
import Conjectures.Goldbach.AlreadFieldsDiscriminant.RingOfIntegersGenerators9

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- P.M29457 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 化简后证明共轭绝对值为零。 -/
private lemma houseEqZero_3 : house (0 : F) = 0 := by
  simpa using house_intCast (K := F) 0
/-- 化简后证明共轭绝对值为一。 -/
private lemma houseEqOne_2 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1
/-- 以求和定义supportHouse_2。 -/
private def supportHouse_2 (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) : ℝ :=
  ∑ μ ∈ η.support, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree)
/-- 改写后证明supportHouse_2恒等式。 -/
private lemma supportHouseEqHouse_6 (ℓ : ℝ) {η : MvPolynomial (Fin r) (𝓞 F)}
    {S : Finset (Fin r →₀ ℕ)} (h : η.support ⊆ S) :
    supportHouse_2 ℓ η = ∑ μ ∈ S, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ]
  simp [houseEqZero_3]
/-- 由sum_nonneg推出supportHouse_2非负。 -/
private lemma supportHouseNonneg_3 (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) :
    0 ≤ supportHouse_2 ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le
/-- 分情形证明指数的上界。 -/
private lemma houseLeSupportHouse_5 (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F))
    (ν : Fin r →₀ ℕ) :
    house ((η.coeff ν : 𝓞 F) : F) * Real.exp (ℓ * ν.degree) ≤ supportHouse_2 ℓ η := by
  by_cases hν : ν ∈ η.support
  · exact Finset.single_le_sum
      (f := fun μ => house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree))
      (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le) hν
  · rw [notMem_support_iff.mp hν]
    simpa [houseEqZero_3] using supportHouseNonneg_3 ℓ η
/-- 化简后证明supportHouse_2为零。 -/
private lemma supportHouseEqZero_3 (ℓ : ℝ) : supportHouse_2 ℓ (0 : MvPolynomial (Fin r) (𝓞 F)) = 0 := by
  simp [supportHouse_2]
/-- 借助单调性证明和式的上界。 -/
private lemma supportHouseBound_14 (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    supportHouse_2 ℓ (p + q) ≤ supportHouse_2 ℓ p + supportHouse_2 ℓ q := by
  classical
  rw [supportHouseEqHouse_6 ℓ (S := p.support ∪ q.support) support_add,
    supportHouseEqHouse_6 ℓ (S := p.support ∪ q.support) Finset.subset_union_left,
    supportHouseEqHouse_6 ℓ (S := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  have hc : (((p + q).coeff μ : 𝓞 F) : F) = (p.coeff μ : F) + (q.coeff μ : F) := by simp
  rw [← add_mul, hc]
  gcongr
  exact house_add_le _ _
/-- 由supportHouse_2推出和式的上界。 -/
private lemma supportHouseBound_5 (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin r) (𝓞 F)) :
    supportHouse_2 ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportHouse_2 ℓ (f i) :=
  Finset.le_sum_of_subadditive (supportHouse_2 ℓ) (supportHouseEqZero_3 ℓ).le (supportHouseBound_14 ℓ) s f
/-- 改写后证明supportHouse_2的上界。 -/
private lemma supportHouseLeHouse_3 (ℓ : ℝ) (ν : Fin r →₀ ℕ) (a : 𝓞 F) :
    supportHouse_2 ℓ (monomial ν a) ≤ house (a : F) * Real.exp (ℓ * ν.degree) := by
  classical
  rw [supportHouseEqHouse_6 ℓ support_monomial_subset]
  simp
/-- 借助单调性证明乘积的上界。 -/
private lemma supportHouseBound_11 (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    supportHouse_2 ℓ (p * q) ≤ supportHouse_2 ℓ p * supportHouse_2 ℓ q := by
  classical
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  refine (supportHouseBound_5 ℓ _ _).trans ?_
  rw [supportHouse_2, supportHouse_2, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun μ _ =>
    (supportHouseBound_5 ℓ _ _).trans (Finset.sum_le_sum fun μ' _ => ?_)
  rw [monomial_mul_monomial]
  refine (supportHouseLeHouse_3 ℓ _ _).trans ?_
  rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
  push_cast
  calc house ((p.coeff μ : F) * (q.coeff μ' : F)) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree))
      ≤ house (p.coeff μ : F) * house (q.coeff μ' : F) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree)) := by
        gcongr
        exact house_mul_le _ _
    _ = _ := by ring
/-- 改写后证明supportHouse_2为一。 -/
private lemma supportHouseEqOne (ℓ : ℝ) : supportHouse_2 ℓ (1 : MvPolynomial (Fin r) (𝓞 F)) = 1 := by
  classical
  rw [← C_1, C_apply, supportHouseEqHouse_6 ℓ support_monomial_subset]
  simp [houseEqOne_2]
/-- 用归纳法证明乘积的上界。 -/
private lemma supportHouseBound_34 (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (g : ι → MvPolynomial (Fin r) (𝓞 F)) :
    supportHouse_2 ℓ (∏ i ∈ s, g i) ≤ ∏ i ∈ s, supportHouse_2 ℓ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportHouseEqOne]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (supportHouseBound_11 ℓ _ _).trans
      (mul_le_mul_of_nonneg_left ih (supportHouseNonneg_3 ℓ _))
/-- 用归纳法证明幂的上界。 -/
private lemma supportHouseBound_12 (ℓ : ℝ) (p : MvPolynomial (Fin r) (𝓞 F)) (n : ℕ) :
    supportHouse_2 ℓ (p ^ n) ≤ supportHouse_2 ℓ p ^ n := by
  induction n with
  | zero => simp [supportHouseEqOne]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (supportHouseBound_11 ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (supportHouseNonneg_3 ℓ _))
/-- 改写后证明supportHouse_2的上界。 -/
private lemma supportHouseLeHouse_2 (ℓ : ℝ) (a : 𝓞 F) :
    supportHouse_2 ℓ (C a : MvPolynomial (Fin r) (𝓞 F)) ≤ house (a : F) := by
  rw [C_apply]
  refine (supportHouseLeHouse_3 ℓ _ _).trans ?_
  simp
/-- 化简后证明supportHouse_2的上界。 -/
private lemma supportHouseLeExp_8 (ℓ : ℝ) (i : Fin r) :
    supportHouse_2 ℓ (X i : MvPolynomial (Fin r) (𝓞 F)) ≤ Real.exp ℓ := by
  refine (supportHouseLeHouse_3 ℓ (Finsupp.single i 1) (1 : 𝓞 F)).trans ?_
  simp [houseEqOne_2]
/-- 由hμ推出大小关系。 -/
private lemma addLeTotalDegree {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) (i : Fin r) : μ i ≤ k :=
  (monomial_le_degreeOf i hμ).trans (h i)
/-- 逐步推得μ.degree的上界。 -/
private lemma degreeLeE {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) : μ.degree ≤ k * r := by
  rw [Finsupp.degree_eq_sum]
  calc ∑ i, μ i ≤ ∑ _i : Fin r, k := Finset.sum_le_sum fun i _ => addLeTotalDegree h hμ i
    _ = k * r := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
/-- 逐步推得基数的上界。 -/
private lemma supportLeTotalDegree {P : MvPolynomial (Fin r) ℤ} {k : ℕ} (h : ∀ i, P.degreeOf i ≤ k) :
    P.support.card ≤ (k + 1) ^ r := by
  classical
  have hmaps : ∀ μ ∈ P.support,
      (⇑μ : Fin r → ℕ) ∈ Fintype.piFinset fun _ : Fin r => Finset.range (k + 1) := by
    intro μ hμ
    simp only [Fintype.mem_piFinset, Finset.mem_range]
    exact fun i => Nat.lt_succ_of_le (addLeTotalDegree h hμ i)
  calc P.support.card ≤ (Fintype.piFinset fun _ : Fin r => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun μ : Fin r →₀ ℕ => (⇑μ : Fin r → ℕ))
        · intro μ hμ
          exact hmaps μ hμ
        · intro μ _ ν _ hμν
          exact DFunLike.coe_injective hμν
    _ = (k + 1) ^ r := by simp
/-- 由线性关系推出幂的上界。 -/
private lemma powLeExp_21 (k r : ℕ) : ((k : ℝ) + 1) ^ r ≤ Real.exp (k * r) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k : ℝ)]) r
/-- 由线性关系推出幂的上界。 -/
private lemma powLeExp_4 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n
/-- 由线性关系推出supportHouse_2的上界。 -/
private lemma supportHouseLeSupport {s : Fin r → 𝓞 F} {ℓ : ℝ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (P : MvPolynomial (Fin r) ℤ) :
    supportHouse_2 ℓ (mvPolyAux_25 s P) ≤
      ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree := by
  have hlinAux : ∀ i, supportHouse_2 ℓ (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ≤
      2 * Real.exp ℓ := fun i => by
    have h1 := supportHouseLeHouse_2 (r := r) ℓ (s i)
    have h2 := supportHouseLeExp_8 (F := F) ℓ i
    linarith [supportHouseBound_14 ℓ (C (s i)) (X i), hs i]
  rw [mvPolyAux_25, aeval_def, eval₂_eq']
  refine (supportHouseBound_5 ℓ _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  refine (supportHouseBound_11 ℓ _ _).trans ?_
  have hconst : supportHouse_2 ℓ (algebraMap ℤ (MvPolynomial (Fin r) (𝓞 F)) (P.coeff μ)) ≤
      |((P.coeff μ : ℤ) : ℝ)| := by
    rw [eq_intCast, ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F))]
    refine (supportHouseLeHouse_2 ℓ _).trans ?_
    simp
  have hprodA : supportHouse_2 ℓ (∏ i, (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) ≤
      ∏ i, (2 * Real.exp ℓ) ^ μ i :=
    (supportHouseBound_34 ℓ _ _).trans (Finset.prod_le_prod₀
      (fun i _ => supportHouseNonneg_3 ℓ _)
      (fun i _ => (supportHouseBound_12 ℓ _ _).trans
        (pow_le_pow_left₀ (supportHouseNonneg_3 ℓ _) (hlinAux i) _)))
  calc _ ≤ |((P.coeff μ : ℤ) : ℝ)| * ∏ i, (2 * Real.exp ℓ) ^ μ i :=
        mul_le_mul hconst hprodA (supportHouseNonneg_3 ℓ _) (abs_nonneg _)
    _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, mul_pow, mul_comm ℓ,
          Real.exp_nat_mul]
        ring
/-- 借助单调性证明DegreeHouseCond。 -/
private lemma expAux_78 {s : Fin r → 𝓞 F} {ℓ B : ℝ} {k m : ℕ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) {P : MvPolynomial (Fin r) ℤ}
    (hP : DegreeOfCoeffCond ℓ k P B) : DegreeHouseCond ℓ m (mvPolyAux_25 s P) (Real.exp (2 * k * r) * B) := by
  obtain ⟨hdegAux, hcoefCore⟩ := hP
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hcoefCore 0)
  intro ν _
  refine (houseLeSupportHouse_5 ℓ _ ν).trans ((supportHouseLeSupport hs P).trans ?_)
  have hcard : (P.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ r := by
    exact_mod_cast supportLeTotalDegree hdegAux
  have htwo : (2 : ℝ) ^ (k * r) ≤ Real.exp (k * r) := by
    have := powLeExp_4 (k * r)
    push_cast at this
    exact this
  calc ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree
      ≤ ∑ _μ ∈ P.support, B * 2 ^ (k * r) := Finset.sum_le_sum fun μ hμ =>
        mul_le_mul (hcoefCore μ) (pow_le_pow_right₀ one_le_two (degreeLeE hdegAux hμ))
          (by positivity) hB
    _ = P.support.card * (B * 2 ^ (k * r)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * 2 ^ (k * r)) := by gcongr
    _ ≤ Real.exp (k * r) * (B * Real.exp (k * r)) := by
        gcongr
        exact powLeExp_21 k r
    _ = Real.exp (2 * k * r) * B := by
        rw [show (2 : ℝ) * k * r = k * r + k * r by ring, Real.exp_add]
        ring
open Finset.HasAntidiagonal in
/-- 用外延性验证DegreeOfCoeffCond。 -/
private lemma expAux_103 {ℓ B B' : ℝ} {k k' : ℕ} {P P' : MvPolynomial (Fin r) ℤ}
    (hP : DegreeOfCoeffCond ℓ k P B) (hP' : DegreeOfCoeffCond ℓ k' P' B') :
    DegreeOfCoeffCond ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) := by
  classical
  obtain ⟨hdegAux, hcoefCore⟩ := hP
  obtain ⟨coeffAux_54, hPointSubmEqBy⟩ := hP'
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hcoefCore 0)
  have hB' : 0 ≤ B' := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hPointSubmEqBy 0)
  refine ⟨fun i => (degreeOf_mul_le i P P').trans (add_le_add (hdegAux i) (coeffAux_54 i)), fun ν => ?_⟩
  have htermA : ∀ x ∈ antidiagonal ν,
      |((P.coeff x.1 : ℤ) : ℝ) * (P'.coeff x.2 : ℝ)| * Real.exp (ℓ * ν.degree) ≤
        if x.1 ∈ P.support then B * B' else 0 := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    split_ifs with h
    · rw [← hx, map_add, Nat.cast_add, mul_add, Real.exp_add, abs_mul]
      calc _ = (|(P.coeff x.1 : ℝ)| * Real.exp (ℓ * x.1.degree)) *
            (|(P'.coeff x.2 : ℝ)| * Real.exp (ℓ * x.2.degree)) := by ring
        _ ≤ B * B' := mul_le_mul (hcoefCore _) (hPointSubmEqBy _) (by positivity) hB
    · rw [notMem_support_iff.mp h]
      simp
  have hcard : ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card ≤
      P.support.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx y hy hxy
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
      refine Prod.ext hxy ?_
      rw [← h2, ← hxy] at h1
      exact add_left_cancel h1
  have hcardCore : (((antidiagonal ν).filter fun x => x.1 ∈ P.support).card : ℝ) ≤
      ((k : ℝ) + 1) ^ r := by
    exact_mod_cast hcard.trans (supportLeTotalDegree hdegAux)
  rw [coeff_mul]
  push_cast
  calc |∑ x ∈ antidiagonal ν, (P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree)
      ≤ ∑ x ∈ antidiagonal ν,
          |(P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
    _ ≤ ∑ x ∈ antidiagonal ν, if x.1 ∈ P.support then B * B' else 0 :=
        Finset.sum_le_sum htermA
    _ = ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card * (B * B') := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * B') := by gcongr
    _ ≤ Real.exp (k * r) * (B * B') := by
        gcongr
        exact powLeExp_21 k r
/-- 按条件分段定义该量。 -/
private def finsuppEquivFunOnFinite_10 (J : Finset (Fin r)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 1 else 0
/-- 化简后证明两项恒等式。 -/
private lemma arithAllDegreesFormMem (J : Finset (Fin r)) (i : Fin r) :
    finsuppEquivFunOnFinite_10 J i = if i ∈ J then 1 else 0 := by
  simp [finsuppEquivFunOnFinite_10]
/-- 用外延性验证Function.Injective。 -/
private lemma injectiveAux_102 :
    Function.Injective (finsuppEquivFunOnFinite_10 (r := r)) := by
  intro J J' h
  ext i
  have := DFunLike.congr_fun h i
  simp only [arithAllDegreesFormMem] at this
  split_ifs at this <;> simp_all
/-- 改写后证明degree恒等式。 -/
private lemma degreeEqCard_2 (J : Finset (Fin r)) :
    (finsuppEquivFunOnFinite_10 J).degree = J.card := by
  rw [Finsupp.degree_eq_sum]
  simp [arithAllDegreesFormMem]
omit [NumberField F] in
/-- 改写后证明求值恒等式。 -/
private lemma aevalEqPhase (s : Fin r → 𝓞 F) (J : Finset (Fin r)) (a : ℤ) :
    aeval s (monomial (finsuppEquivFunOnFinite_10 J) a) = (a : 𝓞 F) * phaseAux s ∅ J := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [phaseAux, arithAllDegreesFormMem, pow_ite, Finset.prod_ite_mem]
/-- 分情形证明J'等条件至少一项成立。 -/
private lemma monomialEqZero (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ) :
    (∃ J, finsuppEquivFunOnFinite_10 J = μ ∧
        (∑ J', monomial (finsuppEquivFunOnFinite_10 J') (c J')).coeff μ = c J) ∨
      (∑ J', monomial (finsuppEquivFunOnFinite_10 J') (c J') : MvPolynomial (Fin r) ℤ).coeff μ = 0 := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases h : ∃ J, finsuppEquivFunOnFinite_10 J = μ
  · obtain ⟨J, rfl⟩ := h
    left
    refine ⟨J, rfl, ?_⟩
    simp [injectiveAux_102.eq_iff]
  · right
    exact Finset.sum_eq_zero fun J _ => by
      simp [show finsuppEquivFunOnFinite_10 J ≠ μ from fun h' => h ⟨J, h'⟩]
omit [NumberField F] in
/-- 改写后证明所需的P存在。 -/
private lemma aevalEqValue_2 (s : Fin r → 𝓞 F) {ℓ B : ℝ} {c : Finset (Fin r) → ℤ}
    (hc : ExpCard ℓ c B) : ∃ P, DegreeOfCoeffCond ℓ 1 P B ∧ aeval s P = valueAux s c := by
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hc ∅)
  refine ⟨∑ J, monomial (finsuppEquivFunOnFinite_10 J) (c J), ⟨fun i => ?_, fun μ => ?_⟩, ?_⟩
  · refine degreeOf_le_iff.mpr fun μ hμ => ?_
    rcases monomialEqZero c μ with ⟨J, rfl, -⟩ | h
    · rw [arithAllDegreesFormMem]
      split_ifs <;> simp
    · exact absurd h (mem_support_iff.mp hμ)
  · rcases monomialEqZero c μ with ⟨J, rfl, h⟩ | h
    · rw [h, degreeEqCard_2]
      exact hc J
    · rw [h]
      simpa using hB
  · rw [map_sum, valueAux]
    exact Finset.sum_congr rfl fun J _ => aevalEqPhase s J (c J)
/-- 由k'推出NumberFieldHouseCond。 -/
theorem expHP_2 : NumberFieldHouseCond := by
  intro F _ _ r k k' m s ℓ B B' hs
  exact ⟨fun P hP => expAux_78 hs hP, fun P P' hP hP' => expAux_103 hP hP',
    fun c hc => aevalEqValue_2 s hc⟩
/-- 由expHP_2推出NumberFieldHouseCond。 -/
theorem expHP : NumberFieldHouseCond := expHP_2
end Arithmetic.AllDegreesForm
end
end

/- P.M94317 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.ILeSqLe
open UFTopUnif IdxDiscrete
variable {R : UFTopUnif} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 逐点定义indepFunAux_2。 -/
def indepFunAux_2 (Q : ℕ → ℕ) (T X : smVarieties) : smVarieties := fun i ω => Q i * (T i ω / Q i) + X i ω % Q i
/-- 由locAux_64推出Loc。 -/
theorem locAux_45 (Q : ℕ → ℕ) {T X : smVarieties} (locAux_64 : ∀ i, Loc (T i)) (natural3 : ∀ i, Loc (X i)) (i : ℕ) :
    Loc (indepFunAux_2 Q T X i) :=
  ((locAux_64 i).evalEqZero (natural3 i)).comp fun c => (Q i : ℤ) * (c.1 / Q i) + c.2 % Q i
/-- 化简后证明indepFunAux_2。 -/
theorem zMOD (Q : ℕ → ℕ) (T X : smVarieties) (i ω) : X i ω ≡ indepFunAux_2 Q T X i ω [ZMOD Q i] := by
  simp [indepFunAux_2, Int.ModEq]
/-- 由mono推出R.RealZMODCond。 -/
theorem realZMODCond_8 {Q : ℕ → ℕ} {X X₂ : smVarieties} (h : R.RealZMODCond Q X₂ X) (T : smVarieties) : R.RealZMODCond Q X₂ (indepFunAux_2 Q T X) :=
  FilterRealCond.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (hc.trans (zMOD Q T X i ω))
/-- 由mono推出R.RealCond_2。 -/
theorem realCond_3 {Q : ℕ → ℕ} {X X₂ : smVarieties} (h : R.RealZMODCond Q X₂ X) (T : smVarieties) :
    R.RealCond_2 (indepFunAux_2 Q T X₂) (indepFunAux_2 Q T X) :=
  FilterRealCond.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (Q i * (T i ω / Q i) + ·) hc)
/-- 化简后证明R.RealZMODCond。 -/
theorem realZMODCond_4 (Q : ℕ → ℕ) (X : smVarieties) : R.RealZMODCond Q X X := by
  simpa [RealZMODCond] using zeroGt
/-- 由mono推出R.RealZMODCond。 -/
theorem realZMODCond {Q : ℕ → ℕ} {X X₂ : smVarieties} (h : R.RealZMODCond Q X X₂) : R.RealZMODCond Q X₂ X :=
  FilterRealCond.mono h (fun _ => measureReal_nonneg) fun _ => measureReal_mono fun _ hω hc => hω hc.symm
/-- 用反证法证明R.RealZMODCond。 -/
theorem realZMODCondV {Q : ℕ → ℕ} {X Y Z : smVarieties} (h : R.RealZMODCond Q X Y) (h' : R.RealZMODCond Q Y Z) : R.RealZMODCond Q X Z := by
  refine (FilterRealCond.add h h').mono (fun _ => measureReal_nonneg) fun i => ?_
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  exact hω (hc.1.trans hc.2)
/-- 逐点验证IndepFun。 -/
theorem indepFunAux_3 {ι γ : Type} [Fintype ι] [MeasurableSpace γ] {f : MSS → ℤ} {g : MSS → ι → ℤ} {g' : MSS → γ}
    (h : IndepFun f g prodMes) (F : (ι → ℤ) → γ) (e : ∀ ω, g' ω = F (g ω)) : IndepFun f g' prodMes := by
  rw [show g' = F ∘ g from funext e]
  exact h.comp measurable_id Measurable.of_discrete
/-- 由locAux_64推出R.MesUnif等条件同时成立。 -/
theorem locExpGt {τ : Type} [Fintype τ] {X T : smVarieties} {x} {V : τ → smVarieties} (hX : R.MesUnif X x) (hT : R.MesUnif T x)
    (l : ∀ β i, Loc (V β i)) (indepAux_41 : R.ProdRealCond X V) (hi : ∀ i, IndepFun (T i) (fun ω => (X i ω, fun β => V β i ω)) prodMes)
    {Q : ℕ → ℕ} (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) :
    R.MesUnif (indepFunAux_2 Q T X) x ∧ R.ProdRealCond (indepFunAux_2 Q T X) V := by
  have locAux_64 : ∀ i, Loc (T i) := hT.1 ()
  have natural3 : ∀ i, Loc (X i) := hX.1 ()
  have hj : MesProd R X x V := fEqLocIff hX indepAux_41
  have hn := expGt_6 (hQ.mono fun _ h => h.2)
  exact measureFEqFEq (Z₁ := fun i ω => T i ω / Q i) (Z₀ := fun i ω => X i ω % Q i) (V := V)
    (fun i => (locAux_64 i).comp (· / (Q i : ℤ))) (fun i => (natural3 i).comp (· % (Q i : ℤ))) l (hX.2.1 ()) Q hQ
    (FilterRealCond.mono' ((hT.measureGt.add hn).add (FilterRealCond.add hj hn)) (Eventually.of_forall fun _ => valNonneg27 _ _)
      (hQ.mono fun i hQ => prodLeMeasure (locAux_64 i) (natural3 i) (ResGeo.Loc.prodSubms fun β => l β i) (x i) hQ.1 (hi i)))
/-- 分情形证明R.LocMeasureCond_2。 -/
theorem updateAux_9 {A : σ → smVarieties} {z} (h : R.LocMeasureCond_2 A z) (α : σ) {X : smVarieties} (hX : R.MesUnif X (z α))
    (hi : R.ProdRealCond X fun β : {β // β ≠ α} => A β) : R.LocMeasureCond_2 (Function.update A α X) z := by
  have h₂ := ((h.comp (Function.Embedding.subtype (· ≠ α))).option hX hi).comp
    (Equiv.optionSubtypeNe α).symm.toEmbedding
  convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α <;> simp [hβ]
/-- 由定义得R.LocMeasureCond_2。 -/
theorem updateAux_10 {A : σ → smVarieties} {z} (h : R.LocMeasureCond_2 A z) (α : σ) {T : smVarieties} (hT : R.MesUnif T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => A β i ω) prodMes) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) :
    R.LocMeasureCond_2 (Function.update A α (indepFunAux_2 Q T (A α))) z := by
  have h₃ := locExpGt (V := fun β : {β // β ≠ α} => A β) (h.addGtLog α) hT (fun β => h.1 β)
    (h.measureGtMono α Subtype.val fun β => β.2)
    (fun i => indepFunAux_3 (hi i) (fun v => (v α, fun β : {β // β ≠ α} => v β)) fun _ => rfl) hQ
  exact updateAux_9 h α h₃.1 h₃.2
/-- 分情形证明R.LocMeasureCond_2。 -/
theorem updateAux_11 {A : σ → smVarieties} {z} {α : σ} {X X' : smVarieties} (h : R.LocMeasureCond_2 (Function.update A α X) z)
    (l : ∀ i, Loc (X' i)) (e : R.RealCond_2 X X') : R.LocMeasureCond_2 (Function.update A α X') z := by
  have l' : ∀ β i, Loc (Function.update A α X' β i) := fun β => by
    by_cases hβ : β = α
    · rwa [hβ, Function.update_self]
    · simpa only [Function.update_of_ne hβ] using h.1 β
  refine h.monoValueNonneg_2 l' (monoValueNonneg_3 h.1 l' fun β => ?_)
  by_cases hβ : β = α
  · rwa [hβ, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hβ, Function.update_of_ne hβ]
    exact RealCond_2.reflA _
omit [Fintype σ] in
/-- 由定义得s.piecewise恒等式。 -/
theorem piecewiseEq {s : Finset σ} {α : σ} (hα : α ∉ s) (C A : σ → smVarieties) (X : smVarieties) :
    s.piecewise (Function.update C α X) A = s.piecewise C A :=
  s.piecewise_congr (fun _ hβ => Function.update_of_ne (ne_of_mem_of_not_mem hβ hα) _ _) fun _ _ => rfl
/-- 分情形证明R.LocMeasureCond_2。 -/
theorem insertPiecewise {A C : σ → smVarieties} {z} {t : Finset σ} {α : σ}
    (h : ∀ s ⊆ t, R.LocMeasureCond_2 (s.piecewise C A) z) {T : smVarieties} (hT : R.MesUnif T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => Sum.elim C A β i ω) prodMes) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) {X : smVarieties} (natural3 : ∀ i, Loc (X i))
    (hX : R.RealZMODCond Q (A α) X) :
    ∀ s ⊆ insert α t, R.LocMeasureCond_2 (s.piecewise (Function.update C α (indepFunAux_2 Q T X)) A) z := by
  intro s hs
  have hs' : s.erase α ⊆ t := Finset.subset_insert_iff.1 hs
  by_cases hAddEq_19 : α ∈ s
  · have out : α ∉ s.erase α := s.notMem_erase α
    have ind : ∀ i, IndepFun (T i) (fun ω β => (s.erase α).piecewise C A β i ω) prodMes := fun i => by
      refine indepFunAux_3 (hi i) (fun v => (s.erase α).piecewise (v ∘ .inl) (v ∘ .inr)) fun ω => funext fun β => ?_
      by_cases hβ : β ∈ s.erase α
      · simp only [Finset.piecewise_eq_of_mem _ _ _ hβ, Function.comp_apply, Sum.elim_inl]
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hβ, Function.comp_apply, Sum.elim_inr]
    have one := updateAux_10 (h _ hs') α hT ind hQ
    rw [Finset.piecewise_eq_of_notMem _ _ _ out] at one
    rw [← Finset.insert_erase hAddEq_19, Finset.piecewise_insert, Function.update_self, piecewiseEq out]
    exact updateAux_11 one (locAux_45 Q (hT.1 ()) natural3) (realCond_3 hX T)
  · rw [piecewiseEq hAddEq_19]
    exact h s (Finset.erase_eq_of_notMem hAddEq_19 ▸ hs')
/-- 用归纳法证明所需的C存在。 -/
theorem locSubsetPiecewise {Z Z₂ : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (h₂ : R.LocMeasureCond_2 Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.RealZMODCond (Q α) (Z α) (Z₂ α)) (t : Finset σ) :
    ∃ C : σ → smVarieties, (∀ α i, Loc (C α i)) ∧ (∀ α, R.RealZMODCond (Q α) (Z α) (C α)) ∧
      (∀ s ⊆ t, R.LocMeasureCond_2 (s.piecewise C Z) z) ∧ ∀ s ⊆ t, R.LocMeasureCond_2 (s.piecewise C Z₂) z := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Z, h.1, fun α => realZMODCond_4 _ _, fun s hs => ?_, fun s hs => ?_⟩ <;>
      rwa [Finset.subset_empty.1 hs, Finset.piecewise_empty]
  | insert α t hα ih =>
    obtain ⟨C, hLinearMapEqInfLeLeft, mvPolyBound, hZImpl, hZNotMemLattice⟩ := ih
    have l : ∀ β i, Loc (Sum.elim C (Sum.elim Z Z₂) β i) := by
      rintro (β | β | β)
      exacts [hLinearMapEqInfLeLeft β, h.1 β, h₂.1 β]
    obtain ⟨T, hT, hi⟩ := indepFunGt l (h.2.1 α)
    have ind : ∀ (e : σ → σ ⊕ σ) (i : ℕ), IndepFun (T i) (fun ω β => Sum.elim C (Sum.elim Z Z₂ ∘ e) β i ω) prodMes :=
      fun e i => indepFunAux_3 (hi i) (fun v β => v (β.map id e)) fun ω => funext fun β => by cases β <;> rfl
    refine ⟨Function.update C α (indepFunAux_2 (Q α) T (Z α)), fun β => ?_, fun β => ?_,
      insertPiecewise hZImpl hT (ind .inl) (hQ α) (h.1 α) (realZMODCond_4 _ _),
      insertPiecewise hZNotMemLattice hT (ind .inr) (hQ α) (h.1 α) (realZMODCond (hc α))⟩ <;> by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact locAux_45 _ (hT.1 ()) (h.1 α)
    · rw [Function.update_of_ne hβ]
      exact hLinearMapEqInfLeLeft β
    · rw [hβ, Function.update_self]
      exact realZMODCond_8 (realZMODCond_4 _ _) T
    · rw [Function.update_of_ne hβ]
      exact mvPolyBound β
end APF.Ultralimits.ILeSqLe
end

/- P.M24403 -/
/- 估计曲线消元中出现的系数和范数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamilyCore
/-- 取cVCore为(2 * (b : ℝ)) ^ b。 -/
def cVCore (b : ℕ) : ℝ := (2 * (b : ℝ)) ^ b
/-- 取coeffEqF为5 * (13 * (b : ℝ) + 1)。 -/
def coeffEqF (b : ℕ) : ℝ := 5 * (13 * (b : ℝ) + 1)
/-- 取isAdicCompleteIdeal_2为cVCore b * b。 -/
def isAdicCompleteIdeal_2 (b : ℕ) : ℝ := cVCore b * b
/-- 取maxAux_40为cVCore b * (8 * b)。 -/
def maxAux_40 (b : ℕ) : ℝ := cVCore b * (8 * b)
/-- 取maxAux_26为8 * b * cVCore b。 -/
def maxAux_26 (b : ℕ) : ℝ := 8 * b * cVCore b
/-- 由maxAux_26构造maxAux_35。 -/
def maxAux_35 (b : ℕ) (C₀ : ℝ) : ℝ := maxAux_26 b + |C₀| * (2 + maxAux_26 b)
/-- 由C₀构造maxAux_30。 -/
def maxAux_30 (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (isAdicCompleteIdeal_2 b + (1 + isAdicCompleteIdeal_2 b) * |C₀| + 10 * b)
/-- 由maxAux_40构造maxAux_45。 -/
def maxAux_45 (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (maxAux_40 b + 2 * |C₀| + 10 * b) + 2
/-- 由maxAux_30构造maxAux_28。 -/
def maxAux_28 (b : ℕ) (C₀ : ℝ) : ℝ := maxAux_30 b C₀ + maxAux_45 b C₀ + 2
/-- 由maxAux_28构造maxAux_22。 -/
def maxAux_22 (b : ℕ) (C₀ : ℝ) : ℝ := maxAux_28 b C₀ + 20 * b + maxAux_26 b + maxAux_35 b C₀ + 4 * |C₀|
/-- 由maxAux_28构造maxAux_37。 -/
def maxAux_37 (b : ℕ) (C₀ : ℝ) : ℝ := maxAux_28 b C₀ + 20 * b + maxAux_30 b C₀ + maxAux_35 b C₀
/-- 由max构造maxAux_15。 -/
def maxAux_15 (b : ℕ) : ℝ :=
  6 * max (max (max (maxAux_22 b (coeffEqF b)) (maxAux_37 b (coeffEqF b))) (maxAux_28 b (coeffEqF b))) (maxAux_30 b (coeffEqF b))
/-- 由比值定义minMax_2。 -/
def minMax_2 (b k : ℕ) : ℝ := min 1 (min (1 / (100 * ((b : ℝ) + 1))) ((1 / (k : ℝ)) / (maxAux_15 b * k + 1)))
/-- 取对数定义maxSqrt。 -/
def maxSqrt (b n : ℕ) (ε : ℝ) : ℝ :=
  4 * n * max 5 (Real.sqrt ((b + 2) * Real.log (1 / ε) + b * Real.log 3))
/-- 由比值定义maxSqrtExp。 -/
def maxSqrtExp (b n : ℕ) (ε : ℝ) : ℝ := ε / maxSqrt b n ε
/-- 用指数函数定义expMaxSqrt。 -/
def expMaxSqrt (b n : ℕ) (ε : ℝ) : ℝ :=
  (Real.exp (-(maxSqrt b n ε) ^ 2 / 2) / (2 * Real.pi * n)) ^ b * (ε * maxSqrtExp b n ε) ^ b
/-- 用幂运算定义maxSqrt_2。 -/
def maxSqrt_2 (b n : ℕ) (ε : ℝ) : ℝ :=
  max (5 * maxSqrtExp b n ε) (Real.sqrt ((b * n : ℝ) / (ε ^ 2 * (expMaxSqrt b n ε * (ε * maxSqrtExp b n ε) ^ b))))
/-- 用幂运算定义maxMaxSqrt。 -/
def maxMaxSqrt (b n : ℕ) (ε : ℝ) : ℝ := expMaxSqrt b n ε * (maxSqrtExp b n ε / b) ^ b
/-- 由比值定义maxMaxSqrt_2。 -/
def maxMaxSqrt_2 (b n : ℕ) (ε : ℝ) : ℝ := max 3 (8 / (ε * (ε * maxSqrtExp b n ε)))
/-- 由比值定义maxMaxSqrt_3。 -/
def maxMaxSqrt_3 (b n : ℕ) (ε : ℝ) : ℝ := max 2 (|maxSqrt_2 b n ε + ε * (ε / maxSqrt b n ε)| + 2)
/-- 用幂运算定义comparisonConstantCore。 -/
def comparisonConstantCore (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100
/-- 用幂运算定义该量。 -/
def comparisonConstantDiagonalCore (k : ℕ) : ℕ := comparisonConstantCore (k ^ 2) k k
end Arithmetic.E.ConstantFamilyCore
end
end

/- P.M66291 -/
/- 将算术次数与按素数对数加权的局部秩比较。 -/
section
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace CastSeparable
/-- 清分母后证明幂的上界。 -/
private theorem powBoundAux_274 {β B a ϱ ε t : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (hLamBd3 : 0 < ϱ) (hε : 0 ≤ ε) {Λ : ℝ} (hΛ : Λ = 2 * β * a / ϱ)
    (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have hValuePos_27 : 0 < β := one_pos.trans_le hβ
  have hValueNonneg_39 : 0 < Λ := by rw [hΛ]; positivity
  have hs : √(ε / Λ) ^ 2 = ε / Λ := Real.sq_sqrt (by positivity)
  have s0 := Real.sqrt_nonneg (ε / Λ)
  set s := √(ε / Λ)
  have mvP4 : B * a * t ≤ β ^ 2 * a * (2 * a / Λ + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * a * t) ^ 2 = B ^ 2 * a ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * a ^ 2 * (B * (2 * a / Λ + 8 * s) ^ 2) := by gcongr
      _ = B ^ 3 * (a * (2 * a / Λ + 8 * s)) ^ 2 := by ring
      _ = _ := by rw [← hB]; ring
  have first : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by rw [hΛ]; field_simp
  have second : β ^ 2 * a * (2 * a / Λ) = β * a * ϱ := by rw [hΛ]; field_simp
  have analyticAtEqEval : β ^ 2 * a * (8 * s) ≤ β * a * ϱ + 8 * (β ^ 2 * ε) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : (β ^ 2 * a * (8 * s)) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, mul_pow 8, hs, hΛ]; field_simp; ring
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have : ε ≤ β ^ 2 * ε := le_mul_of_one_le_left hε (one_le_pow₀ hβ)
  linarith
/-- 由多项式不等式推出对数的上界。 -/
private theorem logBound_98 {R B a : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) (ha : 1 ≤ a) :
    Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ 4 * Real.log (2 + R * B * a) := by
  have one : 1 ≤ B * a ^ 2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ ha)
  have low : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have high : (⌈2 * B * a ^ 2⌉₊ : ℝ) ≤ 3 * (B * a ^ 2) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * B * a ^ 2 by positivity)]
  have t0 : 0 ≤ R * B * a := by positivity
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
  refine Real.log_le_log (mul_pos (by positivity) (by linarith)) ?_
  calc 2 * R * ⌈2 * B * a ^ 2⌉₊ ≤ 2 * R * (3 * (B * a ^ 2)) := by gcongr
    _ = 6 * (R * B * a ^ 2) * 1 := by ring
    _ ≤ 6 * (R * B * a ^ 2) * (R * B) := by gcongr; exact one_le_mul_of_one_le_of_one_le hR hB
    _ = 6 * (R * B * a) ^ 2 := by ring
    _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [pow_nonneg t0 2, pow_nonneg t0 3, pow_nonneg t0 4]
/-- 改写后证明StepLog。 -/
private theorem inlInrCastPos {K : Type} [Field K] {M : FMS.{0} K} {y : M.F} {R N : ℕ}
    (hN : 0 < N)
    (h : BinFm.IntStep y R) : StepLog y (N : ℝ)⁻¹ R := by
  refine ⟨fun a => ?_, (suppMonomialIff.2 h).2⟩
  have inlInr_2 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have statement_eq_proof_type : ⌈(⌈a * N⌉ : ℝ) / N⌉ = ⌈a⌉ := eq_of_forall_ge_iff fun k => by
    rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ inlInr_2, ← Int.cast_natCast, ← Int.cast_mul, Int.cast_le,
        Int.ceil_le,
      Int.cast_mul, Int.cast_natCast, mul_le_mul_iff_left₀ inlInr_2]
  rw [h.1 a, h.1 (_ * _), div_inv_eq_mul, inv_mul_eq_div, statement_eq_proof_type]
variable {A : AGG} (d : ArakDeg A) (ν : A.CharZeroInj) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ}
  {y : A.M.F}
/-- 清分母后证明d.suppLog的上界。 -/
private theorem logBound_112 [NeZero B] {I : Fin B → Finset MAI}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjLeSm (coordPart (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (size_le : ∀ i, size ν c i ≤ a)
    {C β : ℝ} (hC : d.LogLog C) (C0 : 0 ≤ C) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (hBBound_13 : β ≤ B)
    (ha : 1 ≤ a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (xEqZero : A.IsFinGenerated y) (hy : BinFm.IntStep y R) :
    -d.suppLog ν y ≤ 3 * β * a * radius y.negShift + (18 * C + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have B1A : (1 : ℝ) ≤ B := hβ.trans hBBound_13
  have hLogBoundEq := logBound_98 hR B1A ha
  have mulReal : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9])
        (Real.log_le_log two_pos (le_add_of_nonneg_right (by positivity)))
  have hPowEqLeCeil_4 : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have hN : 0 < ⌈2 * B * a ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2 * B * a ^ 2⌉₊
  set L := Real.log (2 + R * B * a)
  have submoduleMatrix : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have range : ((R * N : ℕ) : ℝ) * (N : ℝ)⁻¹ = R := by push_cast; field_simp
  have y0A := valNN y.negShift
  set ϱ := radius y.negShift + a⁻¹ with hLamBd3
  have hMulEqFieldSimp_5 : a * ϱ = a * radius y.negShift + 1 := by rw [hLamBd3]; field_simp
  have hSizeLe : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have hValueNonneg_39 : 0 < Λ := by positivity
  have hMulEqBy_6 : Λ * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity), hΛ, div_le_iff₀ hSizeLe]
    calc 2 * β * a = 2 * β * a * 1 := by ring
      _ ≤ 2 * B * a * (a * ϱ) := by gcongr; rw [hMulEqFieldSimp_5]; exact le_add_of_nonneg_left (by positivity)
      _ = 2 * B * a ^ 2 * ϱ := by ring
      _ ≤ N * ϱ := by gcongr
  obtain ⟨t, ht, le⟩ := ptsLeEval d ν c hI fixed size_le (z := y) (ε := (2 * C + 3) * R * L)
      (r := R * N) hC
    (δ := (N : ℝ)⁻¹) (by positivity) hValueNonneg_39 (by positivity)
        (by rw [range]; exact (inv_le_one_of_one_le₀ submoduleMatrix).trans hR)
    (by
      rw [range, div_inv_eq_mul]
      have := mul_le_mul_of_nonneg_left hLogBoundEq (show 0 ≤ C * R by positivity)
      have := mul_le_mul_of_nonneg_left hMulEqBy_6 (show (0 : ℝ) ≤ R by positivity)
      have := mul_le_mul_of_nonneg_left mulReal (show (0 : ℝ) ≤ R by positivity)
      linarith)
    ⟨xEqZero, by rw [range]; exact inlInrCastPos hN hy⟩
  have total := powBoundAux_274 hβ hB (by positivity) hSizeLe (by positivity) hΛ ht
  have penalty : Λ / 2 * radius y.negShift ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr; exact le_add_of_nonneg_right (by positivity)
  have sumSm2 : β * 1 * 1 * (1 / 2) ≤ β * β * R * L := by gcongr
  have split : β * (a * ϱ) = β * (a * radius y.negShift + 1) := by rw [hMulEqFieldSimp_5]
  linarith
/-- 借助单调性证明d.suppLog的上界。 -/
private theorem mulBoundAux_70 [NeZero B] (size_le : ∀ i, size ν c i ≤ a) {R : ℕ}
    (small : a ≤ 1 ∨ R = 0)
    (xEqZero : A.IsFinGenerated y) (hy : BinFm.IntStep y R) : -d.suppLog ν y ≤ B * R := by
  have a0 : 0 ≤ a := (szNonneg ν c 0).trans (size_le 0)
  have le := suppLeMul d ν c size_le .univ xEqZero
  have range := rBd7 (matE7 A) R.cast_nonneg (suppMonomialIff.2 hy)
  rw [univEqRk] at le
  refine le.trans ((mul_le_mul_of_nonneg_left range (by positivity)).trans ?_)
  rcases small with h | rfl
  · calc B * a * R ≤ B * 1 * R := by gcongr
      _ = B * R := by ring
  · simp
/-- 分情形证明d.suppLog的上界。 -/
private theorem bound [NeZero B] {I : Fin B → Finset MAI}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjLeSm (coordPart (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (size_le : ∀ i, size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.LogLog C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (xEqZero : A.IsFinGenerated y)
    (hy : BinFm.IntStep y R) : -d.suppLog ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * radius y.negShift + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log
          (2 + R * B * a) := by
  have a0 : 0 ≤ a := (szNonneg ν c 0).trans (size_le 0)
  have B1A : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.one_le
  have hβ : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow B1A (by norm_num)
  have hBBound_13 : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le B1A (by norm_num : 3 / 4 ≤ (1 : ℝ))
  have hPowEqBy_3 : B ≤ (B : ℝ) ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le B1A (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have two : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg]; norm_num
  have four : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = B ^ 3 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg, ← Real.rpow_natCast]; norm_num
  have mulReal : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9])
        (Real.log_le_log two_pos (le_add_of_nonneg_right (by positivity)))
  have y0A := valNN y.negShift
  have C2Core : 2 ≤ C := by linarith
  rw [two] at hPowEqBy_3 ⊢
  set β := (B : ℝ) ^ (3 / 4 : ℝ)
  by_cases small : a ≤ 1 ∨ R = 0
  · calc -d.suppLog ν y ≤ B * R := mulBoundAux_70 d ν c size_le small xEqZero hy
      _ = 2 * B * R * (1 / 2) := by ring
      _ ≤ C * β ^ 2 * R * Real.log (2 + R * B * a) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · push Not at small
    refine (logBound_112 d ν c hI fixed size_le hC₀ C0 hβ four hBBound_13 small.1.le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 small.2) xEqZero hy).trans ?_
    gcongr
    norm_num
end CastSeparable
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)
/-- 改写后证明d.SgPrimes。 -/
theorem fixedSizeLe {C₀ C : ℝ} (box : d.LogLog C₀) (C0 : 0 ≤ C₀)
    (hC : 18 * C₀ + 33 ≤ C) : d.SgPrimes C := by
  intro B I g ν c a hI fixed size_le y R xEqZero hy
  have : NeZero B := ⟨(c ⟨2, Nat.prime_two⟩).pos.ne'⟩
  rw [← CastSeparable.suppLogE d ν g⁻¹ xEqZero, ← CastSeparable.isoEqEq3 g⁻¹ y]
  refine CastSeparable.bound d _ c hI (fun ℓ hℓ h hh => ?_)
      (fun i => (CastSeparable.sz4 ν c g⁻¹ i).trans_le (size_le i)) box C0 hC
    (xEqZero.valStrictBd g⁻¹) (suppMonomialIff.1 (CastSeparable.actApp2 g⁻¹ (suppMonomialIff.2 hy)))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul, fixed ℓ hℓ h hh]
/-- 由fixedSizeLe推出d.SgPrimes。 -/
theorem arithBox {C : ℝ} (hC : 18 * 96 + 33 ≤ C) : d.SgPrimes C :=
  fixedSizeLe d (box := Arithmetic.E.DoubleFactorialPiLeFour.degLog_3 d (le_refl (96 : ℝ)))
      (C0 := by norm_num) hC
end ArakDeg
end APF
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (fixedSizeLe)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (arithBox)
end Arithmetic.E.DoubleFactorialPiLeFour
end
end
end

/- P.M63992 -/
/- 将算术次数与按素数对数加权的局部秩比较。 -/
section
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)
/-- 由hp推出d.IsCoprimeMass。 -/
theorem massFin {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (gam : d.LogDeg C₀)
    (hC : 16 * C₀ + 416 ≤ C) : d.IsCoprimeMass C := by
  intro k E p hp
  exact ⟨AGG.massA E.toData E.fin (ResTriv.zNeZero3 ℚ hp),
      ResTriv.errBd d E h₀ gam hC hp⟩
/-- 由massFin推出d.IsCoprimeMass。 -/
theorem arithMassFin {C : ℝ} (hC : 16 * 90 + 416 ≤ C) : d.IsCoprimeMass C :=
  massFin d (h₀ := by norm_num)
      (gam := Arithmetic.E.DoubleFactorialPiLeFour.eNNRealToRealNonneg d (le_refl (90 : ℝ))) hC
/-- 由h₀推出d.PrimesLog3。 -/
theorem finAux_7 {C₀ C : ℝ} (hC₀ : d.LogDeg C₀) (hC : C₀ + 96 ≤ C) :
    d.PrimesLog3 C := by
  intro k E h₀
  exact ⟨PadicPure.rangeA2 E, PadicPure.rangeNonneg2 E, PadicPure.rangeLeLog d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => PadicPure.padicValBd2 d E ℓ h₀ hu hoff fin hz⟩
/-- 由finAux_7推出d.PrimesLog3。 -/
theorem arithFin {C : ℝ} (hC : 90 + 96 ≤ C) : d.PrimesLog3 C :=
  finAux_7 d (hC₀ := Arithmetic.E.DoubleFactorialPiLeFour.eNNRealToRealNonneg d (le_refl (90 : ℝ))) hC
/-- 由多项式不等式推出d.SuppMonomialH。 -/
theorem finRangeAux {C₁ C₂ C₃ C : ℝ} (star : d.PrimesIsCoprime C₁)
    (hC₁ : 0 ≤ C₁) (gam : d.Log6 C₂) (hC₂ : 0 ≤ C₂) (hValuePos_31 : 0 ≤ C₃)
    (sections2 : ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.IsFinGenerated z → BinFm.IntStep z R → 1 ≤ |x| →
      d.ratDefect (AGG.sub37 z R) (mat110 x R) ≤ z.mom1 * Real.log |(x : ℝ)| + C₃ * R ^ 2 *
          Real.log (2 * R)) (hC : C₁ + 8 * C₂ + 2 * C₃ + 329 ≤ C) : d.SuppMonomialH C := by
  intro a b c E R₀ R₁ ν ha hab add isRelBind hR₀ hR₁
    fin range mvPIffEval off
  have h : FromColsSubTh.SubIffFam a b c E R₀ R₁ ν := ⟨ha, hab, add, isRelBind, hR₀, hR₁, fin, range, mvPIffEval, off⟩
  have dEqAdd := h.dEqAdd
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2
      (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have towerA := sections2 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at towerA
  have above := h.evalEqZero3 d star
  have below := h.finEqRk d towerA
  have sections := gam h.eval8 ν (2 * E.sumR) (by rw [h.evalEqMul]; omega)
  simp only [FromColsSubTh.SubIffFam.eval8, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.degSupp ν (h.eval8.sections (2 * E.sumR)) at sections
  have m₁ := FromColsSubTh.logBd25 (m := 2 * E.sumR + 2 * R₁) (n := E.sumR) (by omega) (by nlinarith)
  have m₂ := FromColsSubTh.logBd25 (m := 4 * R₀ + 3) (n := E.sumR) (by omega) (by nlinarith)
  have m₃ := FromColsSubTh.logBd25 (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.sumR + 2 * R₁)) (n := E.sumR)
      (by omega) (by nlinarith)
  have n₀ : (R₀ : ℝ) ≤ E.sumR := by exact_mod_cast (by omega : R₀ ≤ E.sumR)
  have n₁ : (R₁ : ℝ) ≤ E.sumR := by exact_mod_cast (by omega : R₁ ≤ E.sumR)
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have r₁ : (0 : ℝ) ≤ R₁ := R₁.cast_nonneg
  generalize (E.sumR : ℝ) = n at *
  have hn : 1 ≤ n := r₀.trans n₀
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have l₀ : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log two_pos (by linarith)
  have l₁ : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have l₂ : Real.log (2 * (2 * n)) ≤ 2 * Real.log (2 * n) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith
  have l₃ : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  generalize Real.log (2 * n) = L at *
  have hL : 0 ≤ L := two.trans l₀
  have expE : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁ : Real.log 2 * (R₁ * n) ≤ L * (n * n) := by gcongr
  have e₂ : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ L * (4 * n * (n + n)) := by gcongr
  have e₃ : 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * lamBinEnt (4 * R₀ + 3)) ≤
      2 * n * (C₃ * n ^ 2 * L + 3 * (32 * n ^ 2 * L)) := by
    have := valNonneg22 (4 * R₀ + 3)
    gcongr
  have e₄ : C₂ * (2 * n) ^ 2 * Real.log (2 * (2 * n)) ≤ C₂ * (2 * n) ^ 2 * (2 * L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left expE hC₁
  have e₆ := mul_le_mul_of_nonneg_left expE hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n ^ 3 * L)
  have e₈ : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith
/-- 由finRangeAux推出d.SuppMonomialH。 -/
theorem arithFinRange {C : ℝ} (hC : 200 + 8 * 90 + 2 * 160 + 329 ≤ C) :
    d.SuppMonomialH C :=
  finRangeAux d (star := Arithmetic.E.DoubleFactorialPiLeFour.mulLeMulOfNonnegRightMulNonneg d (le_refl (200 : ℝ)))
      (hC₁ := by norm_num) (gam := Arithmetic.E.DoubleFactorialPiLeFour.logBound_58 d (le_refl (90 : ℝ)))
          (hC₂ := by norm_num) (hValuePos_31 := by norm_num)
    (sections2 := fun _ _ _ hfin hz hx => FromSum.oneLeLog4 d hfin hz hx) hC
end ArakDeg
end APF
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (massFin)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (arithMassFin)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (finAux_7)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (arithFin)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (finRangeAux)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (arithFinRange)
end Arithmetic.E.DoubleFactorialPiLeFour
end
end
end

/- P.M62081 -/
/- 通过有界滤过及其积分估计几何量。 -/
section
section
noncomputable section
namespace Arithmetic.E.DoubleFactorialPiLeFour
open APF
/-- 由线性关系推出d.NumMap。 -/
theorem degLog_4 {A : AGG} (d : ArakDeg A) {C : ℝ} (hP : (3 + 4 * √gsRealA) * Real.pi ≤ C)
    (hC : 16 * 90 + 416 ≤ C) : d.NumMap C :=
  ⟨by linarith, finInlBound d hP, degLog_3 d (by linarith), arithBox d (by linarith),
    arithLowGam d (by linarith), arithDataShare d (by linarith),
        hpSumLeSum d (by linarith),
    arithMassFin d hC, arithFin d (by linarith), arithFinRange d (by linarith)⟩
end Arithmetic.E.DoubleFactorialPiLeFour
end
end
end

/- P.M41443 -/
/- 通过有界滤过及其积分估计几何量。 -/
section
section
noncomputable section
namespace Arithmetic.E.DoubleFactorialPiLeFour
open APF
/-- 化简后证明gsRealA恒等式。 -/
theorem gaussianRealEq_8 : gsRealA = 3 := by
  have h := APF.gsEqFac 2
  norm_num [Nat.doubleFactorial] at h
  simpa [APF.gsRealA] using h
/-- 由多项式不等式推出乘积的上界。 -/
theorem gaussianRealBound : (3 + 4 * √gsRealA) * Real.pi ≤ 2000 := by
  rw [gaussianRealEq_8]
  have s0 : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg 3
  have s2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s : √(3 : ℝ) ≤ 2 := by nlinarith
  have h := mul_le_mul (by linarith : 3 + 4 * √(3 : ℝ) ≤ 11) Real.pi_le_four Real.pi_pos.le
      (by norm_num)
  linarith
/-- 由degLog_4推出d.NumMap。 -/
theorem degLog_2 {A : AGG} (d : ArakDeg A) : d.NumMap 2000 :=
  degLog_4 d gaussianRealBound (by norm_num)
end Arithmetic.E.DoubleFactorialPiLeFour
end
end
end

/- P.M90945 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module GenerationCharNeOne
/-- 逐点定义detGtBlocks。 -/
private def detGtBlocks {R : Type} {D : ℕ} (s : Fin 3 → Fin D → R) : Fin (3 * D) → R :=
  fun i => s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
section Combinatorics
variable {R : Type} [CommRing R]
/-- 分情形证明所需的e存在。 -/
private lemma sumEq_309 (D : ℕ) :
    ∃ e : Finset (Fin D) ≃ Fin (2 ^ D), ∀ B, (e B : ℕ) = ∑ j ∈ B, 2 ^ (j : ℕ) := by
  let ind : Finset (Fin D) ≃ (Fin D → Fin 2) :=
    { toFun := fun B i => if i ∈ B then 1 else 0
      invFun := fun f => Finset.univ.filter fun i => f i = 1
      left_inv := fun B => by ext i; by_cases h : i ∈ B <;> simp [h]
      right_inv := fun f => by
        funext i
        by_cases h : f i = 1
        · simp [h]
        · have h0 : f i = 0 := by omega
          simp [h0] }
  refine ⟨ind.trans finFunctionFinEquiv, fun B => ?_⟩
  rw [Equiv.trans_apply, finFunctionFinEquiv_apply]
  simp only [ind, Equiv.coe_fn_mk]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ B)), add_zero]
  · exact Finset.sum_congr rfl fun i hi => by simp [hi]
  · intro i hi
    simp only [Finset.mem_filter] at hi
    simp [hi.2]
/-- 逐点验证所需的c存在。 -/
private lemma valueEqSum_3 {D : ℕ} (s : Fin 3 → Fin D → R)
    (C : (Fin 3 → Finset (Fin D)) → ℤ) :
    ∃ c : Finset (Fin (3 * D)) → ℤ, (∀ J, ∃ f, c J = C f) ∧
      valueAux (detGtBlocks s) c = ∑ f, (C f : R) * ∏ b, ∏ j ∈ f b, s b j := by
  let ψ : (Fin 3 → Finset (Fin D)) ≃ Finset (Fin (3 * D)) :=
    { toFun := fun f => Finset.univ.filter fun i =>
        (finProdFinEquiv.symm i).2 ∈ f (finProdFinEquiv.symm i).1
      invFun := fun J b => Finset.univ.filter fun j => finProdFinEquiv (b, j) ∈ J
      left_inv := fun f => by
        funext b; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      right_inv := fun J => by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Prod.mk.eta, Equiv.apply_symm_apply] }
  refine ⟨fun J => C (ψ.symm J), fun J => ⟨_, rfl⟩, ?_⟩
  unfold valueAux
  rw [← ψ.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Equiv.symm_apply_apply]
  congr 1
  simp only [phaseAux, Finset.empty_subset, ite_true, Finset.sdiff_empty]
  calc ∏ x ∈ ψ f, detGtBlocks s x = ∏ x, if x ∈ ψ f then detGtBlocks s x else 1 := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]
    _ = ∏ p : Fin 3 × Fin D, if p.2 ∈ f p.1 then s p.1 p.2 else 1 :=
        (Fintype.prod_equiv finProdFinEquiv _ _ fun p => by
          simp only [ψ, detGtBlocks, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.symm_apply_apply]).symm
    _ = ∏ b, ∏ j, if j ∈ f b then s b j else 1 := Fintype.prod_prod_type _
    _ = ∏ b, ∏ j ∈ f b, s b j := by
        refine Finset.prod_congr rfl fun b _ => ?_
        rw [Finset.prod_ite_mem, Finset.univ_inter]
/-- 由p.1构造toFunInvFun_15。 -/
private def toFunInvFun_15 (α : Type) : α × α × α ≃ (Fin 3 → α) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl
/-- 整理多项式得oneLeVal恒等式。 -/
private lemma univEq_54 {D : ℕ} (u : Fin D → R) (g : Finset (Fin D)) :
    oneLeVal u g = ∑ L ∈ Finset.univ.filter (g ⊆ ·), (-1 : R) ^ (L \ g).card * ∏ i ∈ L, u i := by
  have h1 : ∏ i ∈ gᶜ, (1 - u i) = ∑ t ∈ gᶜ.powerset, (-1 : R) ^ t.card * ∏ i ∈ t, u i := by
    have := Finset.prod_add (fun i => -u i) (fun _ => (1 : R)) gᶜ
    simp only [Finset.prod_const_one, mul_one] at this
    rw [show (∏ i ∈ gᶜ, (1 - u i)) = ∏ i ∈ gᶜ, (-u i + 1) from
      Finset.prod_congr rfl fun i _ => by ring, this]
    exact Finset.sum_congr rfl fun t _ => by rw [Finset.prod_neg]
  rw [oneLeVal, h1, Finset.mul_sum]
  refine Finset.sum_nbij' (fun t => g ∪ t) (fun L => L \ g) ?_ ?_ ?_ ?_ ?_
  · intro t _
    simp
  · intro L _
    simp [Finset.subset_compl_iff_disjoint_right, Finset.sdiff_disjoint]
  · intro t ht
    have hd : Disjoint g t :=
      (Finset.subset_compl_iff_disjoint_right.mp (Finset.mem_powerset.mp ht)).symm
    exact Finset.union_sdiff_cancel_left hd
  · intro L hL
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hL).2
  · intro t ht
    have hd : Disjoint g t :=
      (Finset.subset_compl_iff_disjoint_right.mp (Finset.mem_powerset.mp ht)).symm
    rw [Finset.union_sdiff_cancel_left hd, Finset.prod_union hd]
    ring
/-- 整理多项式得和式恒等式。 -/
private lemma powersetEqSum_2 {D : ℕ} (e : Finset (Fin D) ≃ Fin (2 ^ D))
    (u : Fin D → R) (θ h : R) (N : Finset (Fin D) → Fin (2 ^ D) → Fin (2 ^ D) → ℤ)
    (he : ∀ B, (e B : ℕ) = ∑ j ∈ B, 2 ^ (j : ℕ)) :
    ∑ f : Fin 3 → Finset (Fin D),
      ((∑ g ∈ (f 0).powerset, (-1) ^ (f 0 \ g).card * N g (e (f 1)) (e (f 2)) : ℤ) : R) *
        ((∏ j ∈ f 0, u j) * (∏ j ∈ f 1, θ ^ 2 ^ (j : ℕ)) * ∏ j ∈ f 2, h ^ 2 ^ (j : ℕ)) =
      ∑ g, oneLeVal u g * ∑ k : Fin (2 ^ D), ∑ l : Fin (2 ^ D),
        (N g k l : R) * θ ^ (k : ℕ) * h ^ (l : ℕ) := by
  have hpowA : ∀ (x : R) (B : Finset (Fin D)), ∏ j ∈ B, x ^ 2 ^ (j : ℕ) = x ^ (e B : ℕ) := by
    intro x B
    rw [Finset.prod_pow_eq_pow_sum, he]
  have hS : ∀ g, ∑ k : Fin (2 ^ D), ∑ l : Fin (2 ^ D), (N g k l : R) * θ ^ (k : ℕ) * h ^ (l : ℕ) =
      ∑ B, ∑ C, (N g (e B) (e C) : R) * θ ^ (e B : ℕ) * h ^ (e C : ℕ) := by
    intro g
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun B _ => (e.sum_comp _).symm
  simp_rw [hS, univEq_54, Finset.sum_mul]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun L => L.powerset) (fun g L => by simp)]
  rw [← (toFunInvFun_15 (Finset (Fin D))).sum_comp]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [hpowA]
  push_cast
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := A.powerset)]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.sum_comm (s := A.powerset)]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun g _ => ?_
  have h0 : toFunInvFun_15 (Finset (Fin D)) (A, B, C) 0 = A := rfl
  have h1 : toFunInvFun_15 (Finset (Fin D)) (A, B, C) 1 = B := rfl
  have h2 : toFunInvFun_15 (Finset (Fin D)) (A, B, C) 2 = C := rfl
  rw [h0, h1, h2]
  ring
/-- 改写后证明和式恒等式。 -/
private lemma sumEqN_2 (H K n : ℕ) (hn : n < H ^ K) :
    ∑ l : Fin K, n / H ^ (l : ℕ) % H * H ^ (l : ℕ) = n := by
  have h := finFunctionFinEquiv_apply (finFunctionFinEquiv.symm (⟨n, hn⟩ : Fin (H ^ K)))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm
/-- 整理多项式得和式恒等式。 -/
private lemma powersetEqSum {R : Type} [CommRing R] {D H : ℕ} (e : Finset (Fin D) ≃ Fin (2 ^ D))
    (he : ∀ B, (e B : ℕ) = ∑ j ∈ B, 2 ^ (j : ℕ)) (u : Fin D → R) (θ : R)
    (P' : Finset (Fin D) → ℕ → ℕ) (hlt : ∀ g k, P' g k < H ^ 2 ^ D) :
    ∑ f : Fin 3 → Finset (Fin D), ((∑ g ∈ (f 0).powerset, (-1) ^ (f 0 \ g).card *
        ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℤ) : ℤ) : R) *
        ((∏ j ∈ f 0, u j) * (∏ j ∈ f 1, θ ^ 2 ^ (j : ℕ)) * ∏ j ∈ f 2, (H : R) ^ 2 ^ (j : ℕ)) =
      ∑ g, oneLeVal u g * ∑ k : Fin (2 ^ D), (P' g k : R) * θ ^ (k : ℕ) := by
  rw [powersetEqSum_2 e u θ (H : R) (fun g k l => ((P' g k / H ^ (l : ℕ) % H : ℕ) : ℤ)) he]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h' : ((∑ l : Fin (2 ^ D), P' g k / H ^ (l : ℕ) % H * H ^ (l : ℕ) : ℕ) : R) =
      (P' g k : R) := by
    rw [sumEqN_2 H (2 ^ D) _ (hlt g k)]
  rw [← h', Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
  ring
end Combinatorics
/-- 由多项式不等式推出该结论。 -/
theorem housePosSumEq : NumberFieldHouseCond_2 := by
  intro F _ _ a A ha hA
  obtain ⟨u, θ, hgen⟩ := sumMemRange a ha
  obtain ⟨M, hM0Aux, haM, hMle⟩ := housePos a ha
  obtain ⟨e, he⟩ := sumEq_309 (indicator2 F)
  set H : ℕ := ⌊Real.exp A⌋₊ + 1 with hH
  have zeroRe_2 : Real.exp A < H := by rw [hH]; push_cast; exact Nat.lt_floor_add_one _
  have realAux_55 : (H : ℝ) - 1 ≤ Real.exp A := by
    rw [hH]; push_cast; simpa using Nat.floor_le (Real.exp_pos A).le
  have hd2Core : (finrank ℚ F) ≤ 2 ^ (indicator2 F) := finrankLeIndicatorEq
  have hd0Aux : (finrank ℚ F) ≠ 0 := (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have infinitePlaceAux_45 : M < H ^ 2 ^ (indicator2 F) := by
    have h1 : (M : ℝ) < (H : ℝ) ^ (finrank ℚ F) := by
      refine hMle.trans_lt ?_
      have h0 : 0 ≤ house (a : F) := house_nonneg _
      exact (pow_le_pow_left₀ h0 hA (finrank ℚ F)).trans_lt
        (pow_lt_pow_left₀ zeroRe_2 (Real.exp_pos A).le hd0Aux)
    have h2 : (H : ℝ) ^ (finrank ℚ F) ≤ (H : ℝ) ^ 2 ^ (indicator2 F) :=
      pow_le_pow_right₀
        (by rw [hH]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊Real.exp A⌋₊]) hd2Core
    exact_mod_cast h1.trans_le h2
  let s' : Fin 3 → Fin (indicator2 F) → 𝓞 F :=
    ![u, fun j => θ ^ 2 ^ (j : ℕ), fun j => (H : 𝓞 F) ^ 2 ^ (j : ℕ)]
  have finsuppSingle_53 : ∀ b j, ∃ z : 𝓞 F, a ∣ s' b j - z ∧
      house (z : F) ≤ finrankExp F * house (a : F) :=
    fun b j => houseBound_9 a (s' b j) ha
  choose s powersetAux_2 powersetAux using finsuppSingle_53
  have hμ : 0 ≤ finrankExp F := by unfold finrankExp; positivity
  refine ⟨detGtBlocks s, fun i => (powersetAux _ _).trans (mul_le_mul_of_nonneg_left hA hμ), ?_⟩
  intro x
  obtain ⟨P, hP⟩ := hgen x
  let MatrixRootCond : Finset (Fin (indicator2 F)) → ℕ → ℤ := fun g k => if k < (finrank ℚ F) then P g k else 0
  let P' : Finset (Fin (indicator2 F)) → ℕ → ℕ := fun g k => (MatrixRootCond g k % (M : ℤ)).toNat
  have hIndicatorEqEqBy_4 : ∀ g k, P' g k < H ^ 2 ^ (indicator2 F) := by
    intro g k
    have h1 : MatrixRootCond g k % (M : ℤ) < M := Int.emod_lt_of_pos _ (by exact_mod_cast hM0Aux)
    have h2 : 0 ≤ MatrixRootCond g k % (M : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hM0Aux.ne')
    refine lt_trans ?_ infinitePlaceAux_45
    simp only [P']
    omega
  let C : (Fin 3 → Finset (Fin (indicator2 F))) → ℤ := fun f =>
    ∑ g ∈ (f 0).powerset, (-1) ^ (f 0 \ g).card *
      ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℤ)
  obtain ⟨c, hcCCore, hvalAux⟩ := valueEqSum_3 s C
  refine ⟨c, ?_, ?_⟩
  · have hq : ∀ y z : 𝓞 F, a ∣ y - z ↔
        Ideal.Quotient.mk (Ideal.span {a}) y = Ideal.Quotient.mk (Ideal.span {a}) z := by
      intro y z; rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hP' : ∀ g k, Ideal.Quotient.mk (Ideal.span {a}) (P' g k : 𝓞 F) =
        Ideal.Quotient.mk (Ideal.span {a}) (MatrixRootCond g k : 𝓞 F) := by
      intro g k
      rw [← hq]
      have h2 : 0 ≤ MatrixRootCond g k % (M : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hM0Aux.ne')
      have h3 : ((P' g k : ℕ) : ℤ) = MatrixRootCond g k % (M : ℤ) := Int.toNat_of_nonneg h2
      have h5 : ((P' g k : ℕ) : 𝓞 F) = ((MatrixRootCond g k % (M : ℤ) : ℤ) : 𝓞 F) := by
        rw [← h3]; push_cast; rfl
      have h4 : (P' g k : 𝓞 F) - (MatrixRootCond g k : 𝓞 F) =
          (M : 𝓞 F) * ((-(MatrixRootCond g k / (M : ℤ)) : ℤ) : 𝓞 F) := by
        rw [h5, Int.emod_def]; push_cast; ring
      rw [h4]; exact Dvd.dvd.mul_right haM _
    have hs' : ∀ b j, Ideal.Quotient.mk (Ideal.span {a}) (s b j) =
        Ideal.Quotient.mk (Ideal.span {a}) (s' b j) :=
      fun b j => ((hq _ _).mp (powersetAux_2 b j)).symm
    have h2 : ∀ f : Fin 3 → Finset (Fin (indicator2 F)), ∏ b, ∏ j ∈ f b, s' b j =
        (∏ j ∈ f 0, u j) * (∏ j ∈ f 1, θ ^ 2 ^ (j : ℕ)) *
          ∏ j ∈ f 2, (H : 𝓞 F) ^ 2 ^ (j : ℕ) := by
      intro f; rw [Fin.prod_univ_three]; rfl
    have h4 : ∀ g, ∑ k : Fin (2 ^ (indicator2 F)), (MatrixRootCond g k : 𝓞 F) * θ ^ (k : ℕ) =
        ∑ k ∈ Finset.range (finrank ℚ F), (P g k : 𝓞 F) * θ ^ k := by
      intro g
      rw [Fin.sum_univ_eq_sum_range (fun k => (MatrixRootCond g k : 𝓞 F) * θ ^ k) (2 ^ (indicator2 F))]
      rw [← Finset.sum_subset (Finset.range_subset_range.mpr hd2Core)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        simp [MatrixRootCond, Finset.mem_range.mp hk]
      · intro k _ hk
        have : ¬ k < (finrank ℚ F) := fun h => hk (Finset.mem_range.mpr h)
        simp [MatrixRootCond, this]
    have hsum := powersetEqSum e he u θ P' hIndicatorEqEqBy_4
    have h6Aux : Ideal.Quotient.mk (Ideal.span {a})
        (∑ f : Fin 3 → Finset (Fin (indicator2 F)), (C f : 𝓞 F) * ∏ b, ∏ j ∈ f b, s b j) =
        Ideal.Quotient.mk (Ideal.span {a})
          (∑ g, oneLeVal u g * ∑ k ∈ Finset.range (finrank ℚ F), (P g k : 𝓞 F) * θ ^ k) := by
      have h7 : Ideal.Quotient.mk (Ideal.span {a})
          (∑ f : Fin 3 → Finset (Fin (indicator2 F)), (C f : 𝓞 F) * ∏ b, ∏ j ∈ f b, s b j) =
          Ideal.Quotient.mk (Ideal.span {a})
            (∑ f : Fin 3 → Finset (Fin (indicator2 F)), (C f : 𝓞 F) * ∏ b, ∏ j ∈ f b, s' b j) := by
        simp only [map_sum, map_mul, map_prod, hs']
      rw [h7]
      simp only [h2]
      rw [hsum]
      simp only [← h4]
      simp only [map_sum, map_mul, map_pow, hP']
    rw [hq, hvalAux, h6Aux]
    exact (Ideal.Quotient.eq.mpr hP)
  · intro J
    obtain ⟨f, hf⟩ := hcCCore J
    rw [hf]
    have hH0 : 0 < H := by rw [hH]; omega
    have htermA : ∀ g ∈ (f 0).powerset,
        |(((-1) ^ (f 0 \ g).card * ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℤ) : ℤ) : ℝ)|
          ≤ Real.exp A := by
      intro g _
      have hlt : P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H + 1 ≤ H := Nat.mod_lt _ hH0
      have h' : ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℝ) + 1 ≤ H := by
        exact_mod_cast hlt
      rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, Int.cast_natCast, Nat.abs_cast]
      linarith
    have hsum : |((C f : ℤ) : ℝ)| ≤ 2 ^ (indicator2 F) * Real.exp A := by
      simp only [C]; push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ (fun g hg => by
        have := htermA g hg; push_cast at this; exact this)).trans ?_
      rw [Finset.card_powerset, nsmul_eq_mul]; push_cast
      have hc : (f 0).card ≤ (indicator2 F) := (Finset.card_le_univ _).trans (by simp)
      have : (2 : ℝ) ^ (f 0).card ≤ 2 ^ (indicator2 F) := pow_le_pow_right₀ (by norm_num) hc
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos A).le
    have h2 : (0 : ℝ) ≤ 2 ^ (indicator2 F) := by positivity
    calc |((C f : ℤ) : ℝ)| ≤ 2 ^ (indicator2 F) * Real.exp A := hsum
      _ ≤ 2 ^ (indicator2 F) * (Real.exp A + 2) := by nlinarith
/-- 由housePosSumEq推出该结论。 -/
theorem arithAllDegreesForm_24 : NumberFieldHouseCond_2 := housePosSumEq
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped nonZeroDivisors ComplexConjugate
section Dual
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
/-- 由ℤ⁰构造basisFinrank_6。 -/
private def basisFinrank_6 : Basis (Fin (finrank ℚ F)) ℚ F :=
  Basis.localizationLocalization ℚ ℤ⁰ F ω
/-- 由Algebra.traceForm构造basisFinrank。 -/
private def basisFinrank : Basis (Fin (finrank ℚ F)) ℚ F :=
  (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) (basisFinrank_6 ω)
/-- 由ℤ⁰推出basisFinrank_6恒等式。 -/
private theorem basisFinrankEq (j : Fin (finrank ℚ F)) : basisFinrank_6 ω j = ((ω j : 𝓞 F) : F) :=
  Basis.localizationLocalization_apply ℚ ℤ⁰ F ω j
/-- 改写后证明秩恒等式。 -/
private theorem traceEq_29 (k j : Fin (finrank ℚ F)) :
    Algebra.trace ℚ F (basisFinrank ω k * basisFinrank_6 ω j) = if j = k then 1 else 0 := by
  rw [← Algebra.traceForm_apply]
  exact LinearMap.BilinForm.apply_dualBasis_left _ _ _ _
/-- 用外延性验证秩恒等式。 -/
private theorem traceEqBasisFinrank (k : Fin (finrank ℚ F)) (z : F) :
    Algebra.trace ℚ F (basisFinrank ω k * z) = (basisFinrank_6 ω).repr z k := by
  have h : (Algebra.traceForm ℚ F) (basisFinrank ω k) = (basisFinrank_6 ω).coord k := by
    refine (basisFinrank_6 ω).ext fun i => ?_
    rw [Algebra.traceForm_apply, traceEq_29, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply]
  have h' := LinearMap.congr_fun h z
  rwa [Algebra.traceForm_apply, Basis.coord_apply] at h'
/-- 改写后证明秩恒等式。 -/
private theorem traceEqRepr_2 (k : Fin (finrank ℚ F)) (a : 𝓞 F) :
    Algebra.trace ℚ F (basisFinrank ω k * (a : F)) = (ω.repr a k : ℚ) := by
  rw [traceEqBasisFinrank]
  simp [basisFinrank_6]
/-- 改写后证明和式恒等式。 -/
private theorem yEqTrace (y : F) :
    y = ∑ j, Algebra.trace ℚ F (y * basisFinrank_6 ω j) • basisFinrank ω j := by
  conv_lhs => rw [← (basisFinrank ω).sum_repr y]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [basisFinrank, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]
/-- 整理多项式得和式为一。 -/
private theorem basisFinrankEqOne : ∑ j, ((ω j : 𝓞 F) : F) * basisFinrank ω j = 1 := by
  classical
  rw [(basisFinrank ω).ext_elem_iff]
  intro i
  rw [basisFinrank, LinearMap.BilinForm.dualBasis_repr_apply, LinearMap.BilinForm.dualBasis_repr_apply,
    Algebra.traceForm_apply, Algebra.traceForm_apply, one_mul, Finset.sum_mul, map_sum,
    Algebra.trace_eq_matrix_trace (basisFinrank_6 ω), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, ← traceEqBasisFinrank]
  simp only [basisFinrankEq, basisFinrank]
  congr 1
  ring
/-- 整理多项式得秩恒等式。 -/
private theorem basisFinrankEqRepr (x : 𝓞 F) (k : Fin (finrank ℚ F)) :
    (x : F) * basisFinrank ω k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * basisFinrank ω j := by
  conv_lhs => rw [yEqTrace ω ((x : F) * basisFinrank ω k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : Algebra.trace ℚ F ((x : F) * basisFinrank ω k * basisFinrank_6 ω j) =
      (ω.repr (x * ω j) k : ℚ) := by
    rw [← traceEqRepr_2, basisFinrankEq]
    congr 1
    push_cast
    ring
  rw [h, Rat.smul_def, Rat.cast_intCast]
/-- 改写后证明属于FractionalIdeal.dual。 -/
private theorem basisFinrankMemFractionalIdeal (k : Fin (finrank ℚ F)) :
    basisFinrank ω k ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hz
  refine ⟨ω.repr a k, ?_⟩
  rw [Algebra.traceForm_apply]
  have h := traceEqRepr_2 ω k a
  simpa using h.symm
/-- 改写后证明所需的z存在。 -/
private theorem basisFinrankEq_2 (δ : 𝓞 F) (hδ : δ ∈ differentIdeal ℤ (𝓞 F))
    (k : Fin (finrank ℚ F)) : ∃ z : 𝓞 F, (z : F) = (δ : F) * basisFinrank ω k := by
  have h1 : ((δ : 𝓞 F) : F) ∈
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :=
    (FractionalIdeal.mem_coeIdeal _).mpr ⟨δ, hδ, rfl⟩
  rw [coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)] at h1
  have h2 := FractionalIdeal.mul_mem_mul h1 (basisFinrankMemFractionalIdeal ω k)
  rw [inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)] at h2
  exact (FractionalIdeal.mem_one_iff _).mp h2
end Dual
section House
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明Algebra.trace恒等式。 -/
private theorem traceEqInfinitePlace (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (w.embedding x).re := by
  classical
  have h : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ x := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ x) (fun σ => σ x)
      fun _ => rfl]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F)
  have h' : ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ φ : F →+* ℂ, (φ x).re := by
    rw [← Complex.re_sum, ← h, Complex.ratCast_re]
  rw [h', ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (w.embedding x).re), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  rw [← (Finset.mem_filter.mp hφ).2]
  rcases InfinitePlace.embedding_mk_eq φ with h | h <;> simp [h, ComplexEmbedding.conjugate_coe_eq]
/-- 改写后证明共轭绝对值的上界。 -/
private theorem houseLeB (y : F) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w y ≤ B) : house y ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _
/-- 分情形证明共轭绝对值的上界。 -/
private theorem houseLeMul_2 (y : F) (S : ℝ) (hS : 0 ≤ S)
    (h : ∀ a : 𝓞 F, |((Algebra.trace ℚ F (y * a) : ℚ) : ℝ)| ≤ S * house (a : F)) :
    house y ≤ 2 * S := by
  classical
  obtain ⟨w₀, -, hw₀⟩ :=
    Finset.exists_max_image Finset.univ (fun w : InfinitePlace F => w y) Finset.univ_nonempty
  set g := w₀ y with hg
  have hg0 : 0 ≤ g := apply_nonneg _ _
  have hy : house y ≤ g := houseLeB y g hg0 fun w => hw₀ w (Finset.mem_univ _)
  rcases hg0.eq_or_lt with hDivNeZeroDistinct | hGPos
  · linarith
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have hd1Core : 1 ≤ d := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  set μ := finrankExp F with hμ
  have hμ0 : 0 < μ := by
    rw [hμ, finrankExp]; positivity
  set R : ℝ := 3 * d * μ with hR
  set e : ℂ := w₀.embedding y with he
  have hNeA : ‖e‖ = g := InfinitePlace.norm_embedding_eq w₀ y
  set t : InfinitePlace F → ℂ := fun w => if w = w₀ then ((R / g : ℝ) : ℂ) * conj e else 0
    with ht
  have htle : ∀ w, ‖t w‖ ≤ R := by
    intro w
    simp only [ht]
    split_ifs
    · rw [norm_mul, Complex.norm_real, Complex.norm_conj, hNeA, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), div_mul_cancel₀ _ hGPos.ne']
    · rw [norm_zero]; positivity
  set x : mixedSpace F := (fun w => (t w.1).re, fun w => t w.1) with hx
  obtain ⟨u, hu, aevalAux_80⟩ := hnormUnits F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos)
    (by simp) x
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hu
  have valuationAlgebraMap_5 : ∀ w : InfinitePlace F, ‖w.embedding (a : F) - t w‖ ≤ μ := by
    intro w
    have hc := aevalAux_80 w
    rw [mul_one] at hc
    by_cases hw : w.IsReal
    · rw [normAtPlace_apply_of_isReal hw] at hc
      have hr : ∀ z : F, w.embedding z = ((InfinitePlace.embedding_of_isReal hw z : ℝ) : ℂ) :=
        fun z => (InfinitePlace.embedding_of_isReal_apply hw z).symm
      have htwAux : t w = (((t w).re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · simp only [ht, Complex.ofReal_im]
          split_ifs with h0
          · subst h0
            rw [he, hr y, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]
          · simp
      conv_lhs => rw [hr (a : F), htwAux]
      rw [← Complex.ofReal_sub, Complex.norm_real, norm_sub_rev]
      simpa [hx, mixedEmbedding_apply_isReal] using hc
    · have hw' : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
      rw [normAtPlace_apply_of_isComplex hw'] at hc
      rw [norm_sub_rev]
      simpa [hx, mixedEmbedding_apply_isComplex] using hc
  have ha : house ((a : 𝓞 F) : F) ≤ R + μ := by
    refine houseLeB _ _ (by positivity) fun w => ?_
    rw [← InfinitePlace.norm_embedding_eq]
    calc ‖w.embedding (a : F)‖ = ‖t w + (w.embedding (a : F) - t w)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖t w‖ + ‖w.embedding (a : F) - t w‖ := norm_add_le _ _
      _ ≤ R + μ := add_le_add (htle w) (valuationAlgebraMap_5 w)
  have pair27 : ∀ w, (w.embedding y * t w).re = if w = w₀ then R * g else 0 := by
    intro w
    simp only [ht]
    split_ifs with h0
    · rw [h0, ← he, mul_left_comm, Complex.mul_conj', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re, hNeA, pow_two, ← mul_assoc,
        div_mul_cancel₀ _ hGPos.ne']
    · simp
  have hlowAux : ∀ w : InfinitePlace F,
      (w.embedding y * t w).re - g * μ ≤ (w.embedding (y * a)).re := by
    intro w
    have h1 : w.embedding (y * a) =
        w.embedding y * t w + w.embedding y * (w.embedding (a : F) - t w) := by
      rw [map_mul]; ring
    have h2 : ‖w.embedding y * (w.embedding (a : F) - t w)‖ ≤ g * μ := by
      rw [norm_mul, InfinitePlace.norm_embedding_eq]
      exact mul_le_mul (hw₀ w (Finset.mem_univ _)) (valuationAlgebraMap_5 w) (norm_nonneg _) hg0
    have h3 := Complex.abs_re_le_norm (w.embedding y * (w.embedding (a : F) - t w))
    rw [h1, Complex.add_re]
    linarith [neg_abs_le (w.embedding y * (w.embedding (a : F) - t w)).re]
  have htrAux : R * g - d * (g * μ) ≤ ((Algebra.trace ℚ F (y * a) : ℚ) : ℝ) := by
    rw [traceEqInfinitePlace]
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * ((w.embedding y * t w).re - g * μ) =
        (w₀.mult : ℝ) * (R * g) - d * (g * μ) := by
      simp only [mul_sub, Finset.sum_sub_distrib, pair27, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [← Finset.sum_mul, hd, ← InfinitePlace.sum_mult_eq]
      push_cast
      ring
    have hm : (1 : ℝ) ≤ w₀.mult := InfinitePlace.one_le_mult
    have hRLeG : 0 ≤ R * g := by positivity
    calc R * g - d * (g * μ) ≤ (w₀.mult : ℝ) * (R * g) - d * (g * μ) := by nlinarith
      _ = _ := hsum.symm
      _ ≤ _ := Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hlowAux w) (by positivity)
  have hupAux := (le_abs_self _).trans (h a)
  have hS' : S * house ((a : 𝓞 F) : F) ≤ S * (R + μ) := mul_le_mul_of_nonneg_left ha hS
  have key : 2 * d * μ * g ≤ 2 * d * μ * (2 * S) := by
    rw [hR] at htrAux hS'
    have h1 : S * μ * 1 ≤ S * μ * d := mul_le_mul_of_nonneg_left hd1Core (mul_nonneg hS hμ0.le)
    linarith
  have := le_of_mul_le_mul_left key (by positivity)
  linarith
end House
/-- 改写后证明该结论。 -/
theorem basisFinrankTraceEq : NumberFieldBasisCond_4 := by
  intro F _ _ ω hω
  refine ⟨fun k => basisFinrank ω k, fun j k => ?_, basisFinrankEqOne ω, basisFinrankEqRepr ω, fun k => ?_,
    fun δ hδ k => basisFinrankEq_2 ω δ hδ k⟩
  · rw [← basisFinrankEq]
    exact traceEq_29 ω k j
  · refine houseLeMul_2 _ _ (Real.exp_pos _).le fun a => ?_
    rw [traceEqRepr_2]
    have h := hω.hReprLeExpLog a k
    push_cast
    exact h
end Arithmetic.AllDegreesForm
end
end

/- P.M96868 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial
/-- 用反证法证明所需的f存在。 -/
private theorem idealNotMem {R : Type*} [CommRing R] [IsNoetherianRing R] {r : ℕ}
    {I M : Ideal R} [hI : I.IsPrime] (hM : M.IsMaximal) (hIM : I ≤ M) (hNeA : I ≠ M)
    (g : Fin (r + 1) → R) (hg : Ideal.span (Set.range g) = M) (π t : R) (hπ : π ∈ M)
    (ht : t ∉ M) (hloc : ∀ x ∈ M, ∃ c, t * x - c * π ∈ I) :
    ∃ f : Fin r → R, (∀ i, f i ∈ I) ∧ ∃ t' ∉ M, ∀ P ∈ I, t' * P ∈ Ideal.span (Set.range f) := by
  classical
  have hspanA : ∀ x ∈ M, ∃ a : Fin (r + 1) → R, ∑ i, a i * g i = x := by
    intro x hx
    rw [← hg] at hx
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
    exact ⟨a, by simpa [smul_eq_mul] using ha⟩
  have indicatorAux_20 : t ∉ I := fun h ↦ ht (hIM h)
  have hMulEq_30 : π ∉ I := by
    intro h
    refine hNeA (le_antisymm hIM fun x hx ↦ ?_)
    obtain ⟨c, hc⟩ := hloc x hx
    have htx : t * x ∈ I := by simpa using I.add_mem hc (I.mul_mem_left c h)
    exact (hI.mem_or_mem htx).resolve_left indicatorAux_20
  have hGLeM : ∀ i, g i ∈ M := fun i ↦ hg ▸ Ideal.subset_span ⟨i, rfl⟩
  choose c hc using fun i ↦ hloc (g i) (hGLeM i)
  set h : Fin (r + 1) → R := fun i ↦ t * g i - c i * π with hh
  obtain ⟨b, hb⟩ := hspanA π hπ
  have key : (t - ∑ i, b i * c i) * π = ∑ i, b i * h i := by
    have hMulEqSum : t * π = ∑ i, b i * (t * g i) := by
      rw [← hb, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [sub_mul, hMulEqSum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [hh]; ring
  have hSumEq_7 : (t - ∑ i, b i * c i) ∈ I := by
    have : (t - ∑ i, b i * c i) * π ∈ I := key ▸ I.sum_mem fun i _ ↦ I.mul_mem_left _ (hc i)
    exact (hI.mem_or_mem this).resolve_right hMulEq_30
  obtain ⟨j, hj⟩ : ∃ j, c j ∉ M := by
    by_contra! hallAux
    have hs : ∑ i, b i * c i ∈ M := M.sum_mem fun i _ ↦ M.mul_mem_left _ (hallAux i)
    exact ht (by simpa using M.add_mem (hIM hSumEq_7) hs)
  have hgjAux : g j ∉ I := by
    intro hgICore
    have : c j * π ∈ I := by
      have : c j * π = t * g j - h j := by simp only [hh]; ring
      rw [this]
      exact I.sub_mem (I.mul_mem_left _ hgICore) (hc j)
    rcases hI.mem_or_mem this with h' | h'
    · exact hj (hIM h')
    · exact hMulEq_30 h'
  set e : Fin (r + 1) → R := fun i ↦ c j * h i - c i * h j with he
  set f : Fin r → R := fun k ↦ e (j.succAbove k) with hf
  set J := Ideal.span (Set.range f) with hJA
  have hSubEq_4 : ∀ i, e i ∈ J := by
    intro i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · have : e i = 0 := by simp only [he]; ring
      rw [this]
      exact J.zero_mem
    · exact Ideal.subset_span ⟨k, rfl⟩
  have hJI : J ≤ I := by
    rw [hJA, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact I.sub_mem (I.mul_mem_left _ (hc _)) (I.mul_mem_left _ (hc j))
  have ht2Aux : c j * t ∉ M := fun h' ↦ (hM.isPrime.mem_or_mem h').elim hj ht
  have hsplit : ∀ P ∈ I, ∃ q ∈ J, ∃ w ∈ I, c j * t * P = q + w * g j := by
    intro P hP
    obtain ⟨a, ha⟩ := hspanA P (hIM hP)
    refine ⟨∑ i, a i * e i, J.sum_mem fun i _ ↦ J.mul_mem_left _ (hSubEq_4 i),
      ∑ i, a i * c i * t, ?_, ?_⟩
    · have hidAux : (∑ i, a i * c i * t) * g j = c j * t * P - ∑ i, a i * e i := by
        rw [← ha, Finset.mul_sum, Finset.sum_mul, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [he, hh]; ring
      have : (∑ i, a i * c i * t) * g j ∈ I := by
        rw [hidAux]
        exact I.sub_mem (I.mul_mem_left _ hP) (hJI (J.sum_mem fun i _ ↦ J.mul_mem_left _ (hSubEq_4 i)))
      exact (hI.mem_or_mem this).resolve_right hgjAux
    · rw [← ha, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [he, hh]; ring
  set N : Submodule R (R ⧸ J) := Submodule.map J.mkQ I with hN
  have hSubmEq_24 : N.FG := (IsNoetherian.noetherian I).map _
  have hle : N ≤ M • N := by
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨q, hq, w, hw, hHsplit_3⟩ := hsplit P hP
    obtain ⟨y, z, hz, hyz⟩ := hM.exists_inv ht2Aux
    have hrepr : J.mkQ P = g j • J.mkQ (y * w) + z • J.mkQ P := by
      rw [← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq]
      have : P - (g j • (y * w) + z • P) = y * q := by
        simp only [smul_eq_mul]
        linear_combination y * hHsplit_3 - P * hyz
      rw [this]
      exact J.mul_mem_left _ hq
    rw [hrepr]
    exact add_mem (Submodule.smul_mem_smul (hGLeM j) ⟨y * w, I.mul_mem_left _ hw, rfl⟩)
      (Submodule.smul_mem_smul hz ⟨P, hP, rfl⟩)
  obtain ⟨t', hByEq_33, ht'⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul M N hSubmEq_24 hle
  refine ⟨f, fun k ↦ hJI (Ideal.subset_span ⟨k, rfl⟩), t', fun h' ↦ hM.ne_top ?_, fun P hP ↦ ?_⟩
  · rw [Ideal.eq_top_iff_one]
    simpa using M.sub_mem h' hByEq_33
  · have h0 := ht' _ ⟨P, hP, rfl⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    simpa [smul_eq_mul] using h0
/-- 改写后证明所需的π存在。 -/
private theorem mulEq_796 {O : Type*} [CommRing O] [IsDedekindDomain O]
    {p : Ideal O} [hp : p.IsPrime] (hbot : p ≠ ⊥) :
    ∃ π ∈ p, ∃ a ∉ p, ∀ x ∈ p, ∃ c, a * x = c * π := by
  obtain ⟨π, hπ, hAsIdealNotMem⟩ := SetLike.exists_of_lt (by simpa using Ideal.pow_succ_lt_pow hbot 1)
  have hdvd : p ∣ Ideal.span {π} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hπ)
  obtain ⟨q, hq⟩ := hdvd
  have hqp : ¬ q ≤ p := by
    intro hle
    apply hAsIdealNotMem
    have : Ideal.span {π} ≤ p ^ 2 := by
      rw [hq, pow_two]
      exact Ideal.mul_mono_right hle
    exact this (Ideal.mem_span_singleton_self π)
  obtain ⟨a, haq, hap⟩ := SetLike.not_le_iff_exists.1 hqp
  refine ⟨π, hπ, a, hap, fun x hx ↦ ?_⟩
  have : a * x ∈ Ideal.span {π} := by
    rw [hq, mul_comm a x]
    exact Ideal.mul_mem_mul hx haq
  exact Ideal.mem_span_singleton'.1 this |>.imp fun c hc ↦ hc.symm
/-- 化简后证明valueAux恒等式。 -/
private theorem valueEqAeval_2 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R)
    (c : Finset (Fin r) → ℤ) :
    valueAux s c = aeval s (∑ J, C (c J) * ∏ i ∈ J, X i : MvPolynomial (Fin r) ℤ) := by
  simp [valueAux, phaseAux, map_sum, map_prod]
/-- 改写后证明该结论。 -/
theorem hsurjMvPoly : ArithAllDegreesFormCond_22 := by
  intro hmax F _ _ r s M hsurj hM hle
  set φ : MvPolynomial (Fin r) ℤ →+* 𝓞 F := (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F).toRingHom
    with hDerivativeEq_4
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨c, hc⟩ := hsurj y
    exact ⟨_, (valueEqAeval_2 s c).symm.trans hc⟩
  have hrel : evalEqZero_4 s = RingHom.ker φ := rfl
  rw [hrel] at hle ⊢
  have hcomap : (M.map φ).comap φ = M := by
    rw [Ideal.comap_map_of_surjective _ hφ, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.2 hle
  have hIsMaxEqIdeal : (M.map φ).IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective φ hφ hM).resolve_left fun htop ↦ ?_
    exact hM.ne_top (by rw [← hcomap, htop, Ideal.comap_top])
  have hbot : M.map φ ≠ ⊥ := by
    intro h
    rw [h] at hIsMaxEqIdeal
    exact RingOfIntegers.not_isField F (Ring.isField_iff_maximal_bot.2 hIsMaxEqIdeal)
  have hNeA : RingHom.ker φ ≠ M := by
    intro h
    exact hbot (by rw [Ideal.map_eq_bot_iff_le_ker, h])
  have hkerAux : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨q, hq, hMStrictBound⟩ : ∃ q : ℕ, q.Prime ∧ (q : MvPolynomial (Fin r) ℤ) ∈ M := by
    refine ⟨ringChar (𝓞 F ⧸ M.map φ), CharP.char_is_prime (𝓞 F ⧸ M.map φ) _, ?_⟩
    have h1 : ((ringChar (𝓞 F ⧸ M.map φ) : ℕ) : 𝓞 F) ∈ M.map φ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
      exact ringChar.Nat.cast_ringChar (R := 𝓞 F ⧸ M.map φ)
    exact hcomap.le (by rw [Ideal.mem_comap, map_natCast]; exact h1)
  obtain ⟨g, hg⟩ := hmax r M q hM hq hMStrictBound
  obtain ⟨π, hπ, a, ha, hloc⟩ := mulEq_796 hbot
  obtain ⟨π', rfl⟩ := hφ π
  obtain ⟨a', rfl⟩ := hφ a
  have hπ' : π' ∈ M := by rw [← hcomap]; exact hπ
  have ha' : a' ∉ M := by rw [← hcomap]; exact ha
  refine idealNotMem hM hle hNeA g hg π' a' hπ' ha' fun x hx ↦ ?_
  obtain ⟨c, hc⟩ := hloc (φ x) (Ideal.mem_map_of_mem φ hx)
  obtain ⟨c', rfl⟩ := hφ c
  exact ⟨c', by rw [RingHom.mem_ker, map_sub, map_mul, map_mul, hc, sub_self]⟩
end Arithmetic.AllDegreesForm
end
namespace Arithmetic.AllDegreesForm
open Finset
/-- 改写后证明属于addSubmonoidIffCoeff。 -/
private lemma degreeIff_3 {r m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ addSubmonoidIffCoeff r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [addSubmonoidIffCoeff, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨k, hk, hμ⟩
    have hd : μ.degree = k := (Finsupp.degree_eq_sum μ).trans hμ
    rw [hd]
    exact hk
  · intro h
    exact ⟨μ.degree, h, (Finsupp.degree_eq_sum μ).symm⟩
/-- 改写后证明μ.degree的上界。 -/
private lemma degreeBoundAux {r : ℕ} (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact single_le_sum (fun j _ => Nat.zero_le (μ j)) (mem_univ i)
/-- 由整数约束推出乘积的上界。 -/
private lemma addStrictBound_7 {x x' c c' B : ℕ} (hx : x < x') (hc : c < B) :
    x * B + c < x' * B + c' :=
  calc x * B + c < x * B + B := by omega
    _ = (x + 1) * B := by ring
    _ ≤ x' * B := Nat.mul_le_mul_right B hx
    _ ≤ x' * B + c' := Nat.le_add_right _ _
/-- 由μ.degree构造degreeAux_4。 -/
private def degreeAux_4 {r : ℕ} (m : ℕ) (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ℕ :=
  ((m - (μ.degree - μ i₁)) * (m + 1) + (m - μ i₂)) * (m + 1) + μ i₁
/-- 由整数约束推出degreeAux_4的上界。 -/
private lemma degreeStrictBound_3 {r m : ℕ} {i₁ i₂ : Fin r} {μ ν : Fin r →₀ ℕ} (hμ : μ ∈ addSubmonoidIffCoeff r m)
    (hν : ν ∈ addSubmonoidIffCoeff r m) (h : DegreeMvPolyCond i₁ i₂ ν μ) : degreeAux_4 m i₁ i₂ ν < degreeAux_4 m i₁ i₂ μ := by
  have hμm := (degreeIff_3.1 hμ).2
  have hSubmChartEq_3 := (degreeIff_3.1 hν).2
  have hμ₁ := degreeBoundAux μ i₁
  have hμ₂ := degreeBoundAux μ i₂
  have hν₁ := degreeBoundAux ν i₁
  have hν₂ := degreeBoundAux ν i₂
  unfold degreeAux_4
  rcases h with (h | ⟨h₁, h₂⟩) | ⟨h₁, h₂, h₃⟩
  · exact addStrictBound_7 (addStrictBound_7 (by omega) (by omega)) (by omega)
  · rw [h₁]
    exact addStrictBound_7 (by omega) (by omega)
  · rw [h₁, h₂]
    omega
/-- 由equivMapDomain构造finsuppEquivMapDomain。 -/
private def finsuppEquivMapDomain {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivMapDomain (Equiv.swap i₁ i₂) μ
/-- 化简后证明i₁恒等式。 -/
private lemma equivEq_21 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) (j : Fin r) :
    finsuppEquivMapDomain i₁ i₂ μ j = μ (Equiv.swap i₁ i₂ j) := by
  simp [finsuppEquivMapDomain, Finsupp.equivMapDomain_apply]
/-- 化简后证明i₁恒等式。 -/
private lemma degreeEq_8 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    (finsuppEquivMapDomain i₁ i₂ μ).degree = μ.degree := by
  simp only [Finsupp.degree_eq_sum, equivEq_21]
  exact Equiv.sum_comp (Equiv.swap i₁ i₂) (fun j => μ j)
/-- 用外延性验证i₁恒等式。 -/
private lemma equivEqEq {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    finsuppEquivMapDomain i₁ i₂ (finsuppEquivMapDomain i₁ i₂ μ) = μ := by
  ext j
  simp [equivEq_21]
/-- 逐点定义rangeBiUnion_2。 -/
private def rangeBiUnion_2 (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  (range (k + 1)).biUnion fun j => finsuppAntidiag univ j
/-- 由整数约束推出属于rangeBiUnion_2。 -/
private lemma degreeIff_6 {r k : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ rangeBiUnion_2 r k ↔ μ.degree ≤ k := by
  simp only [rangeBiUnion_2, mem_biUnion, mem_range, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨j, hj, hμ⟩
    have hd : μ.degree = j := (Finsupp.degree_eq_sum μ).trans hμ
    omega
  · intro h
    exact ⟨μ.degree, by omega, (Finsupp.degree_eq_sum μ).symm⟩
/-- 用归纳法证明基数的上界。 -/
private lemma cardLePow_53 (r k : ℕ) : (rangeBiUnion_2 r k).card ≤ (r + 1) ^ k := by
  induction k with
  | zero =>
    have hsub : rangeBiUnion_2 r 0 ⊆ {0} := by
      intro μ hμ
      rw [degreeIff_6, Finsupp.degree_eq_sum, Nat.le_zero, sum_eq_zero_iff] at hμ
      rw [mem_singleton]
      ext j
      simpa using hμ j (mem_univ j)
    simpa using card_le_card hsub
  | succ k ih =>
    have hsub : rangeBiUnion_2 r (k + 1) ⊆ ((univ : Finset (Option (Fin r))) ×ˢ rangeBiUnion_2 r k).image
        fun p => p.2 + p.1.elim 0 fun i => Finsupp.single i 1 := by
      intro μ hμ
      rw [degreeIff_6] at hμ
      rw [mem_image]
      by_cases hk : μ.degree ≤ k
      · exact ⟨(none, μ), mem_product.2 ⟨mem_univ _, degreeIff_6.2 hk⟩, by simp⟩
      · have hNeA : ∃ i, μ i ≠ 0 := by
          by_contra hallAux
          simp only [not_exists, not_not] at hallAux
          rw [Finsupp.degree_eq_sum, sum_eq_zero fun i _ => hallAux i] at hk
          omega
        obtain ⟨i, hi⟩ := hNeA
        have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
        have haddAux : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := tsub_add_cancel_of_le hle
        have hdegAux : (μ - Finsupp.single i 1).degree + 1 = μ.degree := by
          conv_rhs => rw [← haddAux]
          rw [map_add, Finsupp.degree_single]
        have hν : μ - Finsupp.single i 1 ∈ rangeBiUnion_2 r k := degreeIff_6.2 (by omega)
        refine ⟨(some i, μ - Finsupp.single i 1), mem_product.2 ⟨mem_univ _, hν⟩, ?_⟩
        simpa using haddAux
    calc (rangeBiUnion_2 r (k + 1)).card ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
      _ = (r + 1) * (rangeBiUnion_2 r k).card := by simp [card_product]
      _ ≤ (r + 1) * (r + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ = (r + 1) ^ (k + 1) := by ring
/-- 分情形证明Finsupp.single恒等式。 -/
private lemma finsuppEq_69 {r : ℕ} {i₁ : Fin r} {μ : Fin r →₀ ℕ}
    (h : μ.degree = μ i₁) : μ = Finsupp.single i₁ (μ i₁) := by
  rw [Finsupp.degree_eq_sum, ← add_sum_erase _ _ (mem_univ i₁)] at h
  have hz := sum_eq_zero_iff.1 (show ∑ j ∈ univ.erase i₁, μ j = 0 by omega)
  ext j
  by_cases hj : j = i₁
  · subst hj
    simp
  · rw [Finsupp.single_eq_of_ne hj]
    exact hz j (mem_erase.2 ⟨hj, mem_univ j⟩)
/-- 用外延性验证RankInjOnCond。 -/
theorem codeEquivFin : RankInjOnCond := by
  intro r m i₁ i₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · classical
    let E := addSubmonoidIffCoeff r m
    let code : (Fin r →₀ ℕ) → ℕ := fun μ => if h : μ ∈ E then (E.equivFin ⟨μ, h⟩ : ℕ) else 0
    have hcode : ∀ μ ∈ E, code μ < E.card := by
      intro μ hμ
      simp only [code, hμ, ↓reduceDIte]
      exact (E.equivFin ⟨μ, hμ⟩).isLt
    refine ⟨fun μ => degreeAux_4 m i₁ i₂ μ * E.card + code μ, ?_, ?_⟩
    · intro μ hμ ν hν h
      have hkeyAux : degreeAux_4 m i₁ i₂ μ = degreeAux_4 m i₁ i₂ ν := by
        rcases lt_trichotomy (degreeAux_4 m i₁ i₂ μ) (degreeAux_4 m i₁ i₂ ν) with hlt | heq | hgt
        · exact absurd h (ne_of_lt (addStrictBound_7 hlt (hcode μ hμ)))
        · exact heq
        · exact absurd h (ne_of_gt (addStrictBound_7 hgt (hcode ν hν)))
      have hc : code μ = code ν := by
        simp only [hkeyAux] at h
        omega
      simp only [code, show μ ∈ E from hμ, show ν ∈ E from hν, ↓reduceDIte] at hc
      have := E.equivFin.injective (Fin.ext hc)
      exact congrArg Subtype.val this
    · intro μ hμ ν hν h
      exact addStrictBound_7 (degreeStrictBound_3 hμ hν h) (hcode ν hν)
  · simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
    refine sum_nbij' (finsuppEquivMapDomain i₁ i₂) (finsuppEquivMapDomain i₁ i₂) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [degreeIff_3, degreeEq_8]
      exact degreeIff_3.1 hμ
    · intro μ hμ
      rw [degreeIff_3, degreeEq_8]
      exact degreeIff_3.1 hμ
    · intro μ _
      exact equivEqEq i₁ i₂ μ
    · intro μ _
      exact equivEqEq i₁ i₂ μ
    · intro μ _
      rw [degreeEq_8, equivEq_21, Equiv.swap_apply_right]
  · calc (addSubmonoidIffCoeff r m).card ≤ (rangeBiUnion_2 r m).card := by
          refine card_le_card fun μ hμ => degreeIff_6.2 ?_
          exact (degreeIff_3.1 hμ).2.le
      _ ≤ (r + 1) ^ m := cardLePow_53 r m
  · have hsub : (addSubmonoidIffCoeff r m).filter (fun μ => μ.degree = μ i₁) ⊆
        (Ico 1 m).image fun k => Finsupp.single i₁ k := by
      intro μ hμ
      rw [mem_filter] at hμ
      obtain ⟨hSingleEqFinsupp, hdegAux⟩ := hμ
      rw [mem_image]
      refine ⟨μ i₁, ?_, (finsuppEq_69 hdegAux).symm⟩
      rw [mem_Ico, ← hdegAux]
      exact degreeIff_3.1 hSingleEqFinsupp
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (Ico 1 m).card := card_image_le
      _ ≤ m := by simp
/-- 由codeEquivFin推出RankInjOnCond。 -/
theorem arithAllDegreesForm_45 : RankInjOnCond := codeEquivFin
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
/-- 由inlDerivative推出code。 -/
theorem codeInlDerivative : CodeDenominatorFiniteCodeData where
  code := finrankFinrankPos_11
  inlDerivative := valueNonnegFinrank arithAllDegreesForm_25 finrankFinrankPos_10 arithAllDegreesForm_20
      houseKey (houseAux finrankFinrankPos_8)
  denominator := mvPolyAux_241
  finite := arithAllDegreesForm_24
  infinite := hsizeFinrankBound
  kernel := singleHkMatrixCast
  matrixCard := indicatorEqFinrank
  dualAux_3 := expHP
  extend := hsHr
  value := hbFrame
  generators := liftFinsuppAux
  mvPolyNorm := hdiffPos basisFinrankTraceEq arithAllDegreesForm_21
      mvPolyAux_293
  conductor := eqZeroOrPosAbsurd
  maximal := arithAllDegreesForm_26
  codeAux := hsurjMvPoly
  power := hsurjHdiff
  symbol := sizeLog
  codeAux_2 := eqZeroOrPosAbsurd_3
  suppIdeal := arithAllDegreesForm_23
  codeAux_3 := arithAllDegreesForm_39
  normal := arithAllDegreesForm_33
  inverse := mvPolySubIff
  parameter := arithAllDegreesForm_36
  small := eqZeroOrPosLow
  monomial := hleadMonomialCond
  shift := arithAllDegreesForm_31
  order := arithAllDegreesForm_45
  flag := hcondHlift
  hkConstantCoeff := germAux_2
  presentation := arithAllDegreesForm_22
  data := unfoldOneBound
/-- 由dualValue_2推出该结论。 -/
theorem dualValue : NumberFieldIndicatorEq := dualValue_2 codeInlDerivative
end Arithmetic.AllDegreesForm
end

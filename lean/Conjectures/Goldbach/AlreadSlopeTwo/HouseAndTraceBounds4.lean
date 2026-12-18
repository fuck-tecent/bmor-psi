import Conjectures.Goldbach.AlreadSlopeTwo.FieldInequality
import Conjectures.Goldbach.AlreadSlopeTwo.WittExponentials

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 由各个共轭绝对值的上界估计代数整数的迹，并控制整系数关系中的变量。 在无穷位同时逼近坐标向量，利用迹配对控制对偶基的共轭绝对值。 -/

section -- P.M28033
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
variable {F : Type} [Field F] {r : ℕ}
/-- 以 ∑ i ∈ J, Finsupp.single i 1 定义此量。 -/ private def finsuppSingle_29 (J : Finset (Fin r)) : Fin r →₀ ℕ := ∑ i ∈ J, Finsupp.single i 1
/-- 以 monomial (finsuppSingle_29 J) 1 定义此量。 -/ private def mvPolyAux_646 (J : Finset (Fin r)) : MvPolynomial (Fin r) ℤ := monomial (finsuppSingle_29 J) 1
/-- 用linearCombination定义 mvPolyAux_618。 -/ private def mvPolyAux_618 : (Finset (Fin r) → ℤ) →ₗ[ℤ] MvPolynomial (Fin r) ℤ :=
  Fintype.linearCombination ℤ mvPolyAux_646
/-- 化简后得到finsuppSingle_29的归属条件。 -/ private theorem finsuppSingleEq_4 (J : Finset (Fin r)) (i : Fin r) :
    finsuppSingle_29 J i = if i ∈ J then 1 else 0 := by
  simp [finsuppSingle_29, Finsupp.finsetSum_apply, Finsupp.single_apply]
/-- 分情况证明Function.Injective的等式。 -/ private theorem injectiveFinsuppSingle : Function.Injective (finsuppSingle_29 (r := r)) := by
  intro J J' h
  ext i
  have := congrArg (· i) h
  simp only [finsuppSingleEq_4] at this
  by_cases hi : i ∈ J <;> by_cases hi' : i ∈ J' <;> simp_all
/-- 化简后得到 (finsuppSingle_29 J).degree = J.card。 -/ private theorem finsuppSingleEqCard (J : Finset (Fin r)) : (finsuppSingle_29 J).degree = J.card := by
  simp [finsuppSingle_29, map_sum, Finsupp.degree_single]
/-- 化简后得到 mvPolyAux_646 {i} = X i。 -/ private theorem mvPolyEq_308 (i : Fin r) : mvPolyAux_646 {i} = X i := by
  simp [mvPolyAux_646, finsuppSingle_29, X]
/-- 改写后证明 aeval s (mvPolyAux_646 J) = ∏ i ∈ J, s i。 -/ private theorem aevalEqProd_4 (s : Fin r → 𝓞 F) (J : Finset (Fin r)) :
    aeval s (mvPolyAux_646 J) = ∏ i ∈ J, s i := by
  rw [mvPolyAux_646, finsuppSingle_29, monomial_sum_one, map_prod]
  simp [aeval_monomial]
/-- 求出 aeval s (mvPolyAux_618 c) 的等价表达式。 -/ private theorem aevalEqSum_9 (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    aeval s (mvPolyAux_618 c) = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [mvPolyAux_618, Fintype.linearCombination_apply, map_sum, aevalEqProd_4]
/-- 求出 valueAux s c 的等价表达式。 -/ private theorem intgEqExp (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    valueAux s c = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [valueAux, phaseAux, zsmul_eq_mul]
/-- 求出 (mvPolyAux_618 c).coeff (finsuppSingle_29 J) 的等价表达式。 -/ private theorem monomialEqZero (c : Finset (Fin r) → ℤ) (J : Finset (Fin r)) :
    (mvPolyAux_618 c).coeff (finsuppSingle_29 J) = c J := by
  rw [mvPolyAux_618, Fintype.linearCombination_apply, coeff_sum]
  simp only [mvPolyAux_646, coeff_smul, coeff_monomial, smul_eq_mul, injectiveFinsuppSingle.eq_iff, mul_ite, mul_one, mul_zero]
  simp
/-- 改写后证明 (mvPolyAux_618 c).coeff μ = 0。 -/ private theorem mvPolyEqZero_40 (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ)
    (hμ : ∀ J, finsuppSingle_29 J ≠ μ) : (mvPolyAux_618 c).coeff μ = 0 := by
  rw [mvPolyAux_618, Fintype.linearCombination_apply, coeff_sum]
  refine Finset.sum_eq_zero fun J _ => ?_
  simp only [mvPolyAux_646, coeff_smul, coeff_monomial, smul_eq_mul, hμ J, ↓reduceIte, mul_zero]
/-- 以 B 为上界。 -/ private theorem mvPolyCoeff_10 {ℓ B : ℝ} {c : Finset (Fin r) → ℤ} (hc : ExpCard ℓ c B)
    (hB : 0 ≤ B) (μ : Fin r →₀ ℕ) :
    |(((mvPolyAux_618 c).coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B := by
  by_cases h : ∃ J, finsuppSingle_29 J = μ
  · obtain ⟨J, rfl⟩ := h
    rw [monomialEqZero, finsuppSingleEqCard]
    exact hc J
  · push Not at h
    simp [mvPolyEqZero_40 c μ h, hB]
/-- 用连乘积定义 fieldEqRange。 -/ private def fieldEqRange (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (p : Finset (Fin r) × Finset (Fin r)) : MvPolynomial (Fin r) ℤ :=
  mvPolyAux_646 p.1 * mvPolyAux_646 p.2 - mvPolyAux_618 (σ ((∏ i ∈ p.1, s i) * ∏ i ∈ p.2, s i))
/-- 改写后证明左端元素属于 Ideal.span (Set.range (fieldEqRange s σ))。 -/ private theorem idealMembership_13 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (n : ℤ) (p : Finset (Fin r) × Finset (Fin r)) : n • fieldEqRange s σ p ∈ Ideal.span (Set.range (fieldEqRange s σ)) := by
  rw [zsmul_eq_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self p))
/-- 改写后证明 fieldEqRange s σ p ∈ evalEqZero_4 s。 -/ private theorem ringHomMemKerMem [NumberField F] (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (mvPolyAux_618 (σ x)) = x) (p : Finset (Fin r) × Finset (Fin r)) : fieldEqRange s σ p ∈ evalEqZero_4 s := by
  rw [evalEqZero_4, RingHom.mem_ker]
  simp [fieldEqRange, hσ, aevalEqProd_4]
/-- 构造满足理想条件的 c。 -/ private theorem mvPolyMemIdeal_9 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (P : MvPolynomial (Fin r) ℤ) : ∃ c, P - mvPolyAux_618 c ∈ Ideal.span (Set.range (fieldEqRange s σ)) := by
  -- 对 P 作归纳，分别处理初始情形与归纳步骤。
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Pi.single ∅ a, ?_⟩
    have : mvPolyAux_618 (r := r) (Pi.single ∅ a) = C a := by
      simp [mvPolyAux_618, Fintype.linearCombination_apply_single, mvPolyAux_646, finsuppSingle_29, smul_eq_C_mul]
    rw [this, sub_self]
    exact zero_mem _
  | add P Q hP hQ =>
    obtain ⟨c, hc⟩ := hP
    obtain ⟨c', hc'⟩ := hQ
    refine ⟨c + c', ?_⟩
    rw [map_add]
    convert add_mem hc hc' using 1
    ring
  | mul_X P i hP =>
    obtain ⟨c, hc⟩ := hP
    refine ⟨σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k)), ?_⟩
    have key : mvPolyAux_618 c * X i - mvPolyAux_618 (σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        ∑ J, c J • fieldEqRange s σ (J, {i}) := by
      simp only [fieldEqRange, smul_sub, Finset.sum_sub_distrib, map_sum, map_zsmul,
        ← mvPolyEq_308, mvPolyAux_618, Fintype.linearCombination_apply, Finset.sum_mul, smul_mul_assoc]
    have : P * X i - mvPolyAux_618 (σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        (P - mvPolyAux_618 c) * X i + ∑ J, c J • fieldEqRange s σ (J, {i}) := by
      rw [← key]; ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ hc)
      (Ideal.sum_mem _ fun J _ => idealMembership_13 s σ _ _)
/-- 改写后证明左端元素属于 Ideal.span (Set.range (fieldEqRange s σ))。 -/ private theorem mvPolyMemIdeal_3 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (c : Finset (Fin r) → ℤ) (hc : aeval s (mvPolyAux_618 c) = 0) : mvPolyAux_618 c ∈ Ideal.span (Set.range (fieldEqRange s σ)) := by
  have key : mvPolyAux_618 c = ∑ J, c J • fieldEqRange s σ (∅, J) := by
    have h0 : σ (∑ J, c J • ∏ i ∈ J, s i) = 0 := by
      rw [← aevalEqSum_9, hc, map_zero]
    have h1 : ∑ J, c J • mvPolyAux_618 (σ (∏ i ∈ J, s i)) = mvPolyAux_618 (σ (∑ J, c J • ∏ i ∈ J, s i)) := by
      simp only [map_sum, map_zsmul]
    have h2 : mvPolyAux_646 (r := r) ∅ = 1 := by simp [mvPolyAux_646, finsuppSingle_29]
    simp only [fieldEqRange, smul_sub, Finset.sum_sub_distrib, Finset.prod_empty, one_mul]
    rw [h1, h0, map_zero, sub_zero]
    simp only [h2, one_mul, mvPolyAux_618, Fintype.linearCombination_apply]
  rw [key]
  exact Ideal.sum_mem _ fun J _ => idealMembership_13 s σ _ _
/-- 求出 Ideal.span (Set.range (fieldEqRange s σ)) 的等价表达式。 -/ private theorem idealEq_39 [NumberField F] (s : Fin r → 𝓞 F)
    (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (mvPolyAux_618 (σ x)) = x) : Ideal.span (Set.range (fieldEqRange s σ)) = evalEqZero_4 s := by
  refine le_antisymm (Ideal.span_le.2 ?_) fun P hP => ?_
  · rintro _ ⟨p, rfl⟩
    exact ringHomMemKerMem s σ hσ p
  · obtain ⟨c, hc⟩ := mvPolyMemIdeal_9 s σ P
    have hrel : ∀ Q ∈ Ideal.span (Set.range (fieldEqRange s σ)), aeval s Q = 0 := fun Q hQ => by
      have := Ideal.span_le.2 (by rintro _ ⟨p, rfl⟩; exact ringHomMemKerMem s σ hσ p) hQ
      rwa [evalEqZero_4, RingHom.mem_ker] at this
    have hP' : aeval s P = 0 := by rwa [evalEqZero_4, RingHom.mem_ker] at hP
    have hmcImpl : aeval s (mvPolyAux_618 c) = 0 := by
      have := hrel _ hc
      rw [map_sub, hP', zero_sub, neg_eq_zero] at this
      exact this
    have := add_mem hc (mvPolyMemIdeal_3 s σ c hmcImpl)
    rwa [sub_add_cancel] at this
/-- 分情况证明关于指数函数的断言。 -/ private theorem mvPolyExp {ℓ B : ℝ} (hℓ : 0 ≤ ℓ) (hB : 0 ≤ B) (J J' : Finset (Fin r))
    {c : Finset (Fin r) → ℤ} (hc : ExpCard ℓ c B) : DegreeOfCoeffCond ℓ 2 (mvPolyAux_646 J * mvPolyAux_646 J' - mvPolyAux_618 c) (Real.exp (2 * ℓ * r) + B) := by
  have hprodA : mvPolyAux_646 J * mvPolyAux_646 J' = monomial (finsuppSingle_29 J + finsuppSingle_29 J') 1 := by
    simp [mvPolyAux_646]
  refine ⟨fun i => ?_, fun μ => ?_⟩
  · rw [degreeOf_le_iff]
    intro μ hμ
    rw [MvPolynomial.mem_support_iff, coeff_sub, hprodA, coeff_monomial] at hμ
    by_cases h : finsuppSingle_29 J + finsuppSingle_29 J' = μ
    · subst h
      simp only [Finsupp.add_apply, finsuppSingleEq_4]
      split_ifs <;> omega
    · simp only [h, ↓reduceIte, zero_sub, neg_ne_zero] at hμ
      by_cases h' : ∃ K, finsuppSingle_29 K = μ
      · obtain ⟨K, rfl⟩ := h'
        rw [finsuppSingleEq_4]
        split_ifs <;> omega
      · push Not at h'
        exact absurd (mvPolyEqZero_40 c μ h') hμ
  · have hcard : ∀ K : Finset (Fin r), (K.card : ℝ) ≤ r := fun K => by
      exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
    have h1 : |(((monomial (finsuppSingle_29 J + finsuppSingle_29 J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ Real.exp (2 * ℓ * r) := by
      rw [coeff_monomial]
      split_ifs with h
      · subst h
        rw [map_add, finsuppSingleEqCard, finsuppSingleEqCard]
        simp only [Int.cast_one, abs_one, one_mul, Real.exp_le_exp]
        push_cast
        nlinarith [hcard J, hcard J']
      · simp [Real.exp_pos, le_of_lt]
    rw [coeff_sub, hprodA, Int.cast_sub]
    calc _ ≤ (|(((monomial (finsuppSingle_29 J + finsuppSingle_29 J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| +
          |(((mvPolyAux_618 c).coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) := by
          gcongr
          exact abs_sub _ _
      _ = _ := add_mul _ _ _
      _ ≤ _ := add_le_add h1 (mvPolyCoeff_10 hc hB μ)
/-- 利用单调性证明 ExpCard ℓ (∑ i, a i • L i) (d * (A * B))。 -/ private theorem sumApply {ℓ A B : ℝ} {d : ℕ} (a : Fin d → ℤ) (L : Fin d → Finset (Fin r) → ℤ)
    (ha : ∀ i, |(a i : ℝ)| ≤ A) (hL : ∀ i, ExpCard ℓ (L i) B) (hA : 0 ≤ A) : ExpCard ℓ (∑ i, a i • L i) (d * (A * B)) := by
  intro J
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  calc _ ≤ (∑ i, |(a i : ℝ)| * |(L i J : ℝ)|) * Real.exp (ℓ * J.card) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
    _ = ∑ i, |(a i : ℝ)| * (|(L i J : ℝ)| * Real.exp (ℓ * J.card)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ _i : Fin d, A * B := Finset.sum_le_sum fun i _ => mul_le_mul (ha i) (hL i J) (by positivity) hA
    _ = _ := by simp
/-- 给出 house (((∏ i ∈ J, s i : 𝓞 F)) : F) 的上界。 -/ private theorem houseLeExp_5 [NumberField F] {ℓ : ℝ} (s : Fin r → 𝓞 F)
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ)
    (J : Finset (Fin r)) : house (((∏ i ∈ J, s i : 𝓞 F)) : F) ≤ Real.exp (ℓ * J.card) := by
  induction J using Finset.induction_on with
  | empty => simpa using (house_intCast (K := F) 1).le
  | insert a J ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    calc _ ≤ house ((s a : 𝓞 F) : F) * house (((∏ i ∈ J, s i : 𝓞 F)) : F) := by
          push_cast
          exact house_mul_le _ _
      _ ≤ Real.exp ℓ * Real.exp (ℓ * J.card) := mul_le_mul (hs a) ih (house_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
/-- 改写后证明 logRootDiscr F 非负。 -/ private theorem valueNonneg_48 [NumberField F] : 0 ≤ logRootDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)
/-- 以 E ^ 8 为上界。 -/ private theorem sqrtBound_3 {d S R E H X : ℝ} (hd : 1 ≤ d) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hE : 6 * d ^ 2 * R ^ 2 * S ≤ E) (hH : H ≤ E ^ 2) (hClBallMem : 0 ≤ X) (hX : X ≤ E ^ 2) : H + d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E ^ 8 := by
  have hd2Impl : d ≤ d ^ 2 := by nlinarith
  have hR2Impl : R ≤ R ^ 2 := by nlinarith
  have hdSImpl : 0 ≤ d * S := by positivity
  have hM : 1 ≤ d ^ 2 * R ^ 2 * S := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)) hS
  have hModularFormEqBy : 6 ≤ E := by nlinarith
  have h1 : d * S ≤ E / 6 := by
    have : d * S ≤ d ^ 2 * R ^ 2 * S := by
      have : d ≤ d ^ 2 * R ^ 2 := by nlinarith
      nlinarith
    linarith
  have h2 : 8 * d ^ 2 * (S * R) ≤ 2 * E := by
    have : d ^ 2 * S * R ≤ d ^ 2 * R ^ 2 * S := by
      have : 0 ≤ d ^ 2 * S := by positivity
      nlinarith
    nlinarith
  have h3 : d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E / 6 * E ^ 2 * (2 * E + E ^ 2) := by
    rw [← mul_assoc]
    gcongr
  have hE1 : 1 ≤ E := by linarith
  have memComplSingletonIff_5 : E ^ 2 ≤ E ^ 5 := pow_le_pow_right₀ hE1 (by norm_num)
  have hPowEqPowLePowRight_2 : E ^ 4 ≤ E ^ 5 := pow_le_pow_right₀ hE1 (by norm_num)
  have hPowEqPowLePowRight_12 : 2 * E ^ 5 ≤ E ^ 8 := by
    have : (2 : ℝ) ≤ E ^ 3 := by nlinarith
    calc 2 * E ^ 5 ≤ E ^ 3 * E ^ 5 := by gcongr
      _ = E ^ 8 := by ring
  nlinarith
/-- 逐点验证条件 ArithAllDegreesFormCond_25。 -/ theorem liftFinsuppAux_2 : ArithAllDegreesFormCond_25 := by
  intro _ lift F _ _ r s ℓ Λ hP
  obtain ⟨ω, hω⟩ := finrankFinrankPos_4 F
  choose L basisAux_18 primeFactorsAux_7 using fun i => lift F r s ℓ Λ hP (ω i)
  let σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ) := Finsupp.linearCombination ℤ L ∘ₗ ω.repr.toLinearMap
  have hσ : ∀ x, aeval s (mvPolyAux_618 (σ x)) = x := by
    intro x
    have h1 : ∀ i, aeval s (mvPolyAux_618 (L i)) = ω i := fun i => by
      rw [aevalEqSum_9, ← intgEqExp, basisAux_18]
    calc aeval s (mvPolyAux_618 (σ x)) = ((aeval s).toLinearMap ∘ₗ mvPolyAux_618)
          (Finsupp.linearCombination ℤ L (ω.repr x)) := rfl
      _ = Finsupp.linearCombination ℤ (((aeval s).toLinearMap ∘ₗ mvPolyAux_618) ∘ L) (ω.repr x) := Finsupp.apply_linearCombination _ _ _ _
      _ = Finsupp.linearCombination ℤ ω (ω.repr x) := by
          congr 2
          funext i
          exact h1 i
      _ = x := ω.linearCombination_repr x
  have hcard : Fintype.card (Finset (Fin r) × Finset (Fin r)) = 4 ^ r := by
    simp [Fintype.card_prod, Fintype.card_finset, ← mul_pow]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fieldEqRange s σ ∘ e.symm, ?_, fun j => ?_⟩
  · rw [e.symm.surjective.range_comp]
    exact idealEq_39 s σ hσ
  obtain ⟨hℓ, hMulBound_27, hsize⟩ := hP.size
  set d : ℝ := (finrank ℚ F : ℝ)
  set S := expLog F
  set R := Real.exp (logRootDiscr F)
  set E := Real.exp Λ
  have hd : 1 ≤ d := Nat.one_le_cast.2 Module.finrank_pos
  have hS : 1 ≤ S := Real.one_le_exp (by positivity)
  have hR : 1 ≤ R := Real.one_le_exp valueNonneg_48
  have hE2Aux : Real.exp (2 * Λ) = E ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hPowEq_16 : Real.exp (8 * Λ) = E ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hE : 6 * d ^ 2 * R ^ 2 * S ≤ E := by
    have h3 : Real.exp (logAux_4 F) = 6 * d ^ 2 * R ^ 2 := by
      rw [logAux_4, Real.exp_add, Real.exp_log (by unfold finrankExp; positivity), finrankExp]
      ring
    have := Real.exp_le_exp.2 hsize
    rw [Real.exp_add, Real.exp_add, h3, Real.exp_log (by positivity)] at this
    have hr : 1 ≤ Real.exp (r : ℝ) := Real.one_le_exp (by positivity)
    have : 0 ≤ 6 * d ^ 2 * R ^ 2 * S := by positivity
    nlinarith
  change DegreeOfCoeffCond ℓ 2 (fieldEqRange s σ (e.symm j)) _
  -- 用 p 代表上式，随后只需处理这个新变量。
  generalize e.symm j = p
  obtain ⟨J, J'⟩ := p
  set x : 𝓞 F := (∏ i ∈ J, s i) * ∏ i ∈ J', s i
  have hx : house ((x : 𝓞 F) : F) ≤ E ^ 2 := by
    have hcardA : ∀ K : Finset (Fin r), ℓ * K.card ≤ Λ := fun K => by
      have : (K.card : ℝ) ≤ r := by exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
      nlinarith
    calc house ((x : 𝓞 F) : F) ≤ house (((∏ i ∈ J, s i : 𝓞 F)) : F) * house (((∏ i ∈ J', s i : 𝓞 F)) : F) := by
          simp only [x]
          push_cast
          exact house_mul_le _ _
      _ ≤ E * E := mul_le_mul ((houseLeExp_5 s hP.normLeHeight J).trans (Real.exp_le_exp.2 (hcardA J)))
          ((houseLeExp_5 s hP.normLeHeight J').trans (Real.exp_le_exp.2 (hcardA J')))
          (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 2 := by ring
  have hOneLeAlgebraMap : σ x = ∑ i, ω.repr x i • L i := by
    simp [σ, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  have hw : ExpCard ℓ (σ x) (d * ((S * house ((x : 𝓞 F) : F)) * (8 * d ^ 2 * (S * R) + E ^ 2))) := by
    rw [hOneLeAlgebraMap]
    refine sumApply _ _ (fun i => hω.hReprLeExpLog x i) (fun i K => (primeFactorsAux_7 i K).trans ?_)
      (mul_nonneg (by linarith) (house_nonneg _))
    rw [hE2Aux]
    gcongr
    exact hω.normLeHeight i
  have hB0 : 0 ≤ 8 * d ^ 2 * (S * R) + E ^ 2 := (add_nonneg) (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))) (sq_nonneg _)
  have aevalEqEvalEval := mvPolyExp hℓ (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (by linarith) (house_nonneg _)) hB0)) J J' hw
  change DegreeOfCoeffCond ℓ 2 (mvPolyAux_646 J * mvPolyAux_646 J' - mvPolyAux_618 (σ x)) _
  refine ⟨aevalEqEvalEval.1, fun μ => (aevalEqEvalEval.2 μ).trans ?_⟩
  rw [hPowEq_16]
  have hH : Real.exp (2 * ℓ * r) ≤ E ^ 2 := by
    rw [← hE2Aux, Real.exp_le_exp]
    linarith
  have := sqrtBound_3 hd hS hR hE hH (house_nonneg _) hx
  simpa [mul_assoc] using this
/-- 由 liftFinsuppAux_2 推出 ArithAllDegreesFormCond_25。 -/ theorem liftFinsuppAux : ArithAllDegreesFormCond_25 := liftFinsuppAux_2
end Arithmetic.AllDegreesForm
end
end

section -- P.M43090
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 化简后得到 house (0 : F) = 0。 -/ private lemma houseEqZero_3 : house (0 : F) = 0 := by
  simpa using house_intCast (K := F) 0
/-- 化简后得到 house (1 : F) = 1。 -/ private lemma houseEqOne_2 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1
/-- 用共轭绝对值定义 supportHouse_2。 -/ private def supportHouse_2 (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) : ℝ :=
  ∑ μ ∈ η.support, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree)
/-- 求出 supportHouse_2 ℓ η 的等价表达式。 -/ private lemma supportHouseEqHouse_6 (ℓ : ℝ) {η : MvPolynomial (Fin r) (𝓞 F)}
    {S : Finset (Fin r →₀ ℕ)} (h : η.support ⊆ S) : supportHouse_2 ℓ η = ∑ μ ∈ S, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ]
  simp [houseEqZero_3]
/-- 证明 supportHouse_2 ℓ η 非负。 -/ private lemma supportHouseNonneg_3 (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) :
    0 ≤ supportHouse_2 ℓ η := Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le
/-- 以 supportHouse_2 ℓ η 为上界。 -/ private lemma houseLeSupportHouse_5 (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F))
    (ν : Fin r →₀ ℕ) : house ((η.coeff ν : 𝓞 F) : F) * Real.exp (ℓ * ν.degree) ≤ supportHouse_2 ℓ η := by
  by_cases hν : ν ∈ η.support
  · exact Finset.single_le_sum
      (f := fun μ => house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree))
      (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le) hν
  · rw [notMem_support_iff.mp hν]
    simpa [houseEqZero_3] using supportHouseNonneg_3 ℓ η
/-- 化简后得到多元多项式的等式。 -/ private lemma supportHouseEqZero_3 (ℓ : ℝ) : supportHouse_2 ℓ (0 : MvPolynomial (Fin r) (𝓞 F)) = 0 := by
  simp [supportHouse_2]
/-- 给出 supportHouse_2 ℓ (p + q) 的上界。 -/ private lemma supportHouseBound_14 (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    supportHouse_2 ℓ (p + q) ≤ supportHouse_2 ℓ p + supportHouse_2 ℓ q := by
  classical
  rw [supportHouseEqHouse_6 ℓ (S := p.support ∪ q.support) support_add, supportHouseEqHouse_6 ℓ (S := p.support ∪ q.support) Finset.subset_union_left,
    supportHouseEqHouse_6 ℓ (S := p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  have hc : (((p + q).coeff μ : 𝓞 F) : F) = (p.coeff μ : F) + (q.coeff μ : F) := by simp
  rw [← add_mul, hc]
  gcongr
  exact house_add_le _ _
/-- 给出 supportHouse_2 ℓ (∑ i ∈ s, f i) 的上界。 -/ private lemma supportHouseBound_5 (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin r) (𝓞 F)) : supportHouse_2 ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportHouse_2 ℓ (f i) :=
  Finset.le_sum_of_subadditive (supportHouse_2 ℓ) (supportHouseEqZero_3 ℓ).le (supportHouseBound_14 ℓ) s f
/-- 给出 supportHouse_2 ℓ (monomial ν a) 的上界。 -/ private lemma supportHouseLeHouse_3 (ℓ : ℝ) (ν : Fin r →₀ ℕ) (a : 𝓞 F) :
    supportHouse_2 ℓ (monomial ν a) ≤ house (a : F) * Real.exp (ℓ * ν.degree) := by
  classical
  rw [supportHouseEqHouse_6 ℓ support_monomial_subset]
  simp
/-- 给出 supportHouse_2 ℓ (p * q) 的上界。 -/ private lemma supportHouseBound_11 (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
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
  calc house ((p.coeff μ : F) * (q.coeff μ' : F)) * (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree))
      ≤ house (p.coeff μ : F) * house (q.coeff μ' : F) * (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree)) := by
        gcongr
        exact house_mul_le _ _
    _ = _ := by ring
/-- 改写后证明多元多项式的等式。 -/ private lemma supportHouseEqOne (ℓ : ℝ) : supportHouse_2 ℓ (1 : MvPolynomial (Fin r) (𝓞 F)) = 1 := by
  classical
  rw [← C_1, C_apply, supportHouseEqHouse_6 ℓ support_monomial_subset]
  simp [houseEqOne_2]
/-- 给出 supportHouse_2 ℓ (∏ i ∈ s, g i) 的上界。 -/ private lemma supportHouseBound_34 (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (g : ι → MvPolynomial (Fin r) (𝓞 F)) : supportHouse_2 ℓ (∏ i ∈ s, g i) ≤ ∏ i ∈ s, supportHouse_2 ℓ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportHouseEqOne]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (supportHouseBound_11 ℓ _ _).trans
      (mul_le_mul_of_nonneg_left ih (supportHouseNonneg_3 ℓ _))
/-- 给出 supportHouse_2 ℓ (p ^ n) 的上界。 -/ private lemma supportHouseBound_12 (ℓ : ℝ) (p : MvPolynomial (Fin r) (𝓞 F)) (n : ℕ) :
    supportHouse_2 ℓ (p ^ n) ≤ supportHouse_2 ℓ p ^ n := by
  induction n with
  | zero => simp [supportHouseEqOne]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (supportHouseBound_11 ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (supportHouseNonneg_3 ℓ _))
/-- 以 house (a : F) 为上界。 -/ private lemma supportHouseLeHouse_2 (ℓ : ℝ) (a : 𝓞 F) :
    supportHouse_2 ℓ (C a : MvPolynomial (Fin r) (𝓞 F)) ≤ house (a : F) := by
  rw [C_apply]
  refine (supportHouseLeHouse_3 ℓ _ _).trans ?_
  simp
/-- 以 Real.exp ℓ 为上界。 -/ private lemma supportHouseLeExp_8 (ℓ : ℝ) (i : Fin r) :
    supportHouse_2 ℓ (X i : MvPolynomial (Fin r) (𝓞 F)) ≤ Real.exp ℓ := by
  refine (supportHouseLeHouse_3 ℓ (Finsupp.single i 1) (1 : 𝓞 F)).trans ?_
  simp [houseEqOne_2]
/-- 逐步推得 μ i ≤ k。 -/ private lemma addLeTotalDegree {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) (i : Fin r) : μ i ≤ k := (monomial_le_degreeOf i hμ).trans (h i)
/-- 逐步推得 μ.degree ≤ k * r。 -/ private lemma degreeLeE {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) : μ.degree ≤ k * r := by
  rw [Finsupp.degree_eq_sum]
  calc ∑ i, μ i ≤ ∑ _i : Fin r, k := Finset.sum_le_sum fun i _ => addLeTotalDegree h hμ i
    _ = k * r := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
/-- 逐步推得 P.support.card ≤ (k + 1) ^ r。 -/ private lemma supportLeTotalDegree {P : MvPolynomial (Fin r) ℤ} {k : ℕ} (h : ∀ i, P.degreeOf i ≤ k) :
    P.support.card ≤ (k + 1) ^ r := by
  classical
  have hmaps : ∀ μ ∈ P.support, (⇑μ : Fin r → ℕ) ∈ Fintype.piFinset fun _ : Fin r => Finset.range (k + 1) := by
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
/-- 用线性估计证明 ((k : ℝ) + 1) ^ r ≤ Real.exp (k * r)。 -/ private lemma powLeExp_21 (k r : ℕ) : ((k : ℝ) + 1) ^ r ≤ Real.exp (k * r) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k : ℝ)]) r
/-- 用线性估计证明 (2 : ℝ) ^ n ≤ Real.exp n。 -/ private lemma powLeExp_4 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n
/-- 给出 supportHouse_2 ℓ (mvPolyAux_25 s P) 的上界。 -/ private lemma supportHouseLeSupport {s : Fin r → 𝓞 F} {ℓ : ℝ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (P : MvPolynomial (Fin r) ℤ) : supportHouse_2 ℓ (mvPolyAux_25 s P) ≤
      ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree := by
  have hlinAux : ∀ i, supportHouse_2 ℓ (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ≤ 2 * Real.exp ℓ := fun i => by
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
  have hprodA : supportHouse_2 ℓ (∏ i, (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) ≤ ∏ i, (2 * Real.exp ℓ) ^ μ i :=
    (supportHouseBound_34 ℓ _ _).trans (Finset.prod_le_prod₀
      (fun i _ => supportHouseNonneg_3 ℓ _)
      (fun i _ => (supportHouseBound_12 ℓ _ _).trans
        (pow_le_pow_left₀ (supportHouseNonneg_3 ℓ _) (hlinAux i) _)))
  calc _ ≤ |((P.coeff μ : ℤ) : ℝ)| * ∏ i, (2 * Real.exp ℓ) ^ μ i := mul_le_mul hconst hprodA (supportHouseNonneg_3 ℓ _) (abs_nonneg _)
    _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, mul_pow, mul_comm ℓ, Real.exp_nat_mul]
        ring
/-- 利用单调性证明关于指数函数的断言。 -/ private lemma expAux_78 {s : Fin r → 𝓞 F} {ℓ B : ℝ} {k m : ℕ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) {P : MvPolynomial (Fin r) ℤ}
    (hP : DegreeOfCoeffCond ℓ k P B) : DegreeHouseCond ℓ m (mvPolyAux_25 s P) (Real.exp (2 * k * r) * B) := by
  obtain ⟨hdegAux, hcoefA⟩ := hP
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hcoefA 0)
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
        mul_le_mul (hcoefA μ) (pow_le_pow_right₀ one_le_two (degreeLeE hdegAux hμ))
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
/-- 分情况证明关于指数函数的断言。 -/ private lemma expAux_103 {ℓ B B' : ℝ} {k k' : ℕ} {P P' : MvPolynomial (Fin r) ℤ}
    (hP : DegreeOfCoeffCond ℓ k P B) (hP' : DegreeOfCoeffCond ℓ k' P' B') : DegreeOfCoeffCond ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) := by
  classical
  obtain ⟨hdegAux, hcoefA⟩ := hP
  obtain ⟨coeffAux_54, hPointSubmodEqBy⟩ := hP'
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hcoefA 0)
  have hB' : 0 ≤ B' := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hPointSubmodEqBy 0)
  refine ⟨fun i => (degreeOf_mul_le i P P').trans (add_le_add (hdegAux i) (coeffAux_54 i)), fun ν => ?_⟩
  have htermA : ∀ x ∈ antidiagonal ν,
      |((P.coeff x.1 : ℤ) : ℝ) * (P'.coeff x.2 : ℝ)| * Real.exp (ℓ * ν.degree) ≤
        if x.1 ∈ P.support then B * B' else 0 := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    split_ifs with h
    · rw [← hx, map_add, Nat.cast_add, mul_add, Real.exp_add, abs_mul]
      calc _ = (|(P.coeff x.1 : ℝ)| * Real.exp (ℓ * x.1.degree)) * (|(P'.coeff x.2 : ℝ)| * Real.exp (ℓ * x.2.degree)) := by ring
        _ ≤ B * B' := mul_le_mul (hcoefA _) (hPointSubmodEqBy _) (by positivity) hB
    · rw [notMem_support_iff.mp h]
      simp
  have hcard : ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card ≤ P.support.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx y hy hxy
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
      refine Prod.ext hxy ?_
      rw [← h2, ← hxy] at h1
      exact add_left_cancel h1
  have hcardA : (((antidiagonal ν).filter fun x => x.1 ∈ P.support).card : ℝ) ≤ ((k : ℝ) + 1) ^ r := by
    exact_mod_cast hcard.trans (supportLeTotalDegree hdegAux)
  rw [coeff_mul]
  push_cast
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc |∑ x ∈ antidiagonal ν, (P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree)
      ≤ ∑ x ∈ antidiagonal ν,
          |(P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
    _ ≤ ∑ x ∈ antidiagonal ν, if x.1 ∈ P.support then B * B' else 0 := Finset.sum_le_sum htermA
    _ = ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card * (B * B') := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * B') := by gcongr
    _ ≤ Real.exp (k * r) * (B * B') := by
        gcongr
        exact powLeExp_21 k r
/-- 根据条件分段定义 finsuppEquivFunOnFinite_10。 -/ private def finsuppEquivFunOnFinite_10 (J : Finset (Fin r)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 1 else 0
/-- 化简后得到J的归属条件。 -/ private lemma arithmeticAllDegreesFormMem (J : Finset (Fin r)) (i : Fin r) :
    finsuppEquivFunOnFinite_10 J i = if i ∈ J then 1 else 0 := by
  simp [finsuppEquivFunOnFinite_10]
/-- 分情况证明Function.Injective的等式。 -/ private lemma injectiveAux_102 :
    Function.Injective (finsuppEquivFunOnFinite_10 (r := r)) := by
  intro J J' h
  ext i
  have := DFunLike.congr_fun h i
  simp only [arithmeticAllDegreesFormMem] at this
  split_ifs at this <;> simp_all
/-- 求出 (finsuppEquivFunOnFinite_10 J).degree 的等价表达式。 -/ private lemma degreeEqCard_2 (J : Finset (Fin r)) :
    (finsuppEquivFunOnFinite_10 J).degree = J.card := by
  rw [Finsupp.degree_eq_sum]
  simp [arithmeticAllDegreesFormMem]
omit [NumberField F] in
/-- 改写后证明左端表达式等于 (a : 𝓞 F) * phaseAux s ∅ J。 -/ private lemma aevalEqPhase (s : Fin r → 𝓞 F) (J : Finset (Fin r)) (a : ℤ) :
    aeval s (monomial (finsuppEquivFunOnFinite_10 J) a) = (a : 𝓞 F) * phaseAux s ∅ J := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [phaseAux, arithmeticAllDegreesFormMem, pow_ite, Finset.prod_ite_mem]
/-- 分情况证明与多元多项式有关的存在性结论。 -/ private lemma monomialEqZeroOfSupport (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ) :
    (∃ J, finsuppEquivFunOnFinite_10 J = μ ∧ (∑ J', monomial (finsuppEquivFunOnFinite_10 J') (c J')).coeff μ = c J) ∨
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
/-- 选取 P 使 DegreeOfCoeffCond ℓ 1 P B。 -/ private lemma aevalEqValue_2 (s : Fin r → 𝓞 F) {ℓ B : ℝ} {c : Finset (Fin r) → ℤ}
    (hc : ExpCard ℓ c B) : ∃ P, DegreeOfCoeffCond ℓ 1 P B ∧ aeval s P = valueAux s c := by
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hc ∅)
  refine ⟨∑ J, monomial (finsuppEquivFunOnFinite_10 J) (c J), ⟨fun i => ?_, fun μ => ?_⟩, ?_⟩
  · refine degreeOf_le_iff.mpr fun μ hμ => ?_
    rcases monomialEqZeroOfSupport c μ with ⟨J, rfl, -⟩ | h
    · rw [arithmeticAllDegreesFormMem]
      split_ifs <;> simp
    · exact absurd h (mem_support_iff.mp hμ)
  · rcases monomialEqZeroOfSupport c μ with ⟨J, rfl, h⟩ | h
    · rw [h, degreeEqCard_2]
      exact hc J
    · rw [h]
      simpa using hB
  · rw [map_sum, valueAux]
    exact Finset.sum_congr rfl fun J _ => aevalEqPhase s J (c J)
/-- 由 F 推出 NumFieldHouseCond。 -/ theorem expHP_2 : NumFieldHouseCond := by
  intro F _ _ r k k' m s ℓ B B' hs
  exact ⟨fun P hP => expAux_78 hs hP, fun P P' hP hP' => expAux_103 hP hP', fun c hc => aevalEqValue_2 s hc⟩
/-- 由 expHP_2 推出 NumFieldHouseCond。 -/ theorem expHP : NumFieldHouseCond := expHP_2
end Arithmetic.AllDegreesForm
end
end

section -- P.M28774
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
/-- 改写后证明 w x ≤ house x。 -/ private theorem houseBound {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    (x : F) : w x ≤ house x := by
  rw [← w.norm_embedding_eq x]
  exact norm_embedding_le_house x w.embedding
/-- 改写后证明 house x ≤ B。 -/ private theorem houseLeX {F : Type} [Field F] [NumberField F] {x : F}
    {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  rw [house, canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h _
/-- 改写后证明 logRootDiscr F 非负。 -/ private theorem rootDiscrNonnegForHouse (F : Type) [Field F] [NumberField F] :
    0 ≤ logRootDiscr F := by
  unfold logRootDiscr
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h
/-- 用多项式估计证明 2 ≤ finrankExp F。 -/ private theorem unfoldFinrankLe (F : Type) [Field F] [NumberField F] :
    2 ≤ finrankExp F := by
  unfold finrankExp
  have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h2 : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp (rootDiscrNonnegForHouse F)
  have h3 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ h1
  nlinarith
/-- 用反证法证明 {x : 𝓞 F | house (x : F) ≤ R}.Finite。 -/ private theorem houseBound_24 (hb : NumFieldFinrankExpCond) (F : Type) [Field F] [NumberField F]
    {R : ℝ} (hR : 0 < R) : {x : 𝓞 F | house (x : F) ≤ R}.Finite := by
  by_contra h
  have hc := hb F R hR.le
  rw [Set.Infinite.ncard h, Nat.cast_zero] at hc
  have hμ := unfoldFinrankLe F
  have : 0 < (R / (4 * finrankExp F)) ^ finrank ℚ F := by positivity
  linarith
/-- 以 2 * R * Real.exp (-Real.posLog (R * r / ε)) 为上界。 -/ private theorem aLeExp {a r R ε : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (hε : 0 < ε)
    (h1 : a ≤ R) (h2 : a * r ≤ 2 * ε) : a ≤ 2 * R * Real.exp (-Real.posLog (R * r / ε)) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  rcases le_or_gt (R * r / ε) 1 with h | h
  · rw [(Real.posLog_eq_zero_iff _).mpr (by rw [abs_of_nonneg (by positivity)]; exact h), Real.exp_zero]
    linarith
  · rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact h.le), Real.exp_log (by linarith), mul_div_assoc', div_le_iff₀ hε]
    nlinarith [mul_le_mul_of_nonneg_left h2 hR]
/-- 用多项式估计证明 8 * Real.exp (7 * D) * ε < Real.exp (-L)。 -/ private theorem expStrictBound_13 {L D ε : ℝ} (hL : 0 ≤ L) (hD : 2 * L + 5 ≤ D)
    (hε : ε ≤ Real.exp (-9 * D)) : 8 * Real.exp (7 * D) * ε < Real.exp (-L) := by
  have h1 : Real.exp (10 + 7 * D + -9 * D) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_add, Real.exp_add] at h1
  have h2 : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp 10]
  have h3 : 0 < Real.exp (7 * D) * Real.exp (-9 * D) := by positivity
  have h4 : Real.exp (7 * D) * ε ≤ Real.exp (7 * D) * Real.exp (-9 * D) := mul_le_mul_of_nonneg_left hε (Real.exp_pos _).le
  nlinarith
/-- 给出 A ^ 2 * (1 + 8 * Real.exp (6 * D)) 的上界。 -/ private theorem expStrictBound_2 {A μ L D : ℝ} (hA : 2 ≤ A) (hμ : 2 ≤ μ) (hL : 0 ≤ L)
    (hD : 2 * Real.log A + 2 * (Real.log (3 * μ) + L) + 5 ≤ D) : A ^ 2 * (1 + 8 * Real.exp (6 * D)) < Real.exp (7 * D) / 2 / (4 * μ) := by
  have hA0Aux : 0 < A := by linarith
  have h3μ : 0 < 3 * μ := by linarith
  have hExpEqBy_37 : A * A * (3 * μ * (3 * μ)) * Real.exp 5 ≤ Real.exp D := by
    have h := Real.exp_le_exp.mpr (show (Real.log A + Real.log A) + (Real.log (3 * μ) + Real.log (3 * μ)) + 5 ≤ D by linarith)
    simp only [Real.exp_add, Real.exp_log hA0Aux, Real.exp_log h3μ] at h
    linarith
  have h5 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp 5]
  have hμA : 0 < μ * A ^ 2 := by positivity
  have s1 : A * A * (3 * μ * (3 * μ)) * 6 ≤ A * A * (3 * μ * (3 * μ)) * Real.exp 5 := mul_le_mul_of_nonneg_left h5 (by positivity)
  have s2 : 72 * μ * A ^ 2 < A * A * (3 * μ * (3 * μ)) * 6 := by
    nlinarith [mul_le_mul_of_nonneg_left hμ hμA.le]
  have hlAImpl := Real.log_nonneg (show (1 : ℝ) ≤ A by linarith)
  have realAux_36 := Real.log_nonneg (show (1 : ℝ) ≤ 3 * μ by linarith)
  have hE : 1 ≤ Real.exp (6 * D) := Real.one_le_exp (by linarith)
  have s3A : A ^ 2 * (1 + 8 * Real.exp (6 * D)) * (2 * (4 * μ)) ≤ 72 * μ * A ^ 2 * Real.exp (6 * D) := by
    nlinarith [mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 8 * μ * A ^ 2)]
  have s4A : 72 * μ * A ^ 2 * Real.exp (6 * D) < Real.exp D * Real.exp (6 * D) := mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
  rw [div_div, lt_div_iff₀ (by positivity), show 7 * D = D + 6 * D by ring, Real.exp_add]
  linarith
section Dual
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明 TraceHouseCond b ((x : F) * z)。 -/ private theorem arithmeticAllDegreesForm_56 {ι : Type} (b : ι → 𝓞 F) (x : 𝓞 F) {z : F}
    (hz : TraceHouseCond (id : 𝓞 F → 𝓞 F) z) : TraceHouseCond b ((x : F) * z) := fun i => by
  obtain ⟨m, hm⟩ := hz (x * b i)
  exact ⟨m, by rw [← hm]; congr 1; simp only [id]; push_cast; ring⟩
/-- 改写后证明 TraceHouseCond b (x + y)。 -/ private theorem addMulMapAddMap {ι : Type} {b : ι → 𝓞 F} {x y : F} (hx : TraceHouseCond b x)
    (hy : TraceHouseCond b y) : TraceHouseCond b (x + y) := fun i => by
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩
/-- 改写后证明 TraceHouseCond b (x - y)。 -/ private theorem subMulMapSubMap {ι : Type} {b : ι → 𝓞 F} {x y : F} (hx : TraceHouseCond b x)
    (hy : TraceHouseCond b y) : TraceHouseCond b (x - y) := fun i => by
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩
end Dual
/-- 用反证法证明共轭绝对值的比较关系。 -/ private theorem houseLeCard_3 (hb : NumFieldFinrankExpCond) (hi : NumFieldIdealCond_7) (hn : NumFieldHouseCond_4)
    (hm : NumFieldExpCond_6) {F : Type} [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (T : Finset F) (hT : ∀ l, TraceHouseCond b l → ∃ t ∈ T, TraceHouseCond (id : 𝓞 F → 𝓞 F) (l - t))
    (t : F) {D ε : ℝ} (hε : 0 < ε)
    (finsuppSingle_53 : 8 * Real.exp (7 * D) * ε < Real.exp (-logRootDiscr F))
    (hUnivGtGood : ¬ IdealLogCond t (Real.exp (7 * D)) ε D) : (({s : 𝓞 F | house (s : F) ≤ Real.exp (7 * D) / 2 ∧
      HouseFinrankCond b ((s : F) * t) ε}.ncard : ℕ) : ℝ) ≤ T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F := by
  have hR0Aux : 0 < Real.exp (7 * D) := Real.exp_pos _
  have h1 := hn F b T t (Real.exp (7 * D) / 2) ε hT
  rw [show 2 * (Real.exp (7 * D) / 2) = Real.exp (7 * D) by ring] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  obtain ⟨y, I, hI, hmem, hLogBd36⟩ :=
    hm F t (Real.exp (7 * D)) (2 * ε) hR0Aux.le (by positivity) (by linarith)
  set ρ : InfinitePlace F → ℝ := fun w =>
    2 * Real.exp (7 * D) * Real.exp (-Real.posLog (Real.exp (7 * D) * w (t - y) / ε)) with hρ
  have kAux : ∀ w, 0 ≤ ρ w := fun w => by positivity
  have hExpEqMinLeRight : ∀ w, ρ w ≤ 2 * Real.exp (7 * D) := fun w =>
    mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr Real.posLog_nonneg))
  have hsub : {s : 𝓞 F | house (s : F) ≤ Real.exp (7 * D) ∧ ∃ η, TraceHouseCond (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * t - η) ≤ 2 * ε} ⊆
      {s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w} := by
    rintro s ⟨hs, hη⟩
    obtain ⟨hsIImpl, hst⟩ := hLogBd36 s hs hη
    refine ⟨hsIImpl, fun w => aLeExp (by positivity) hR0Aux.le hε
      ((houseBound w _).trans hs) ?_⟩
    rw [← map_mul]
    exact (houseBound w _).trans hst
  have hfin : {s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.Finite :=
    (houseBound_24 hb F (R := 2 * Real.exp (7 * D)) (by positivity)).subset fun s hs =>
      houseLeX fun w => (hs.2 w).trans (hExpEqMinLeRight w)
  have hN : (0 : ℝ) < Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  have hFinrankLtLog : (finrank ℚ F : ℝ) * D < Real.log (Ideal.absNorm I) + ∑ w : InfinitePlace F, w.mult * Real.posLog (Real.exp (7 * D) * w (t - y) / ε) := by
    by_contra hle
    exact hUnivGtGood ⟨y, I, hI, hmem, not_lt.mp hle⟩
  have hprodA : ∏ w, ρ w ^ w.mult = (2 * Real.exp (7 * D)) ^ finrank ℚ F * Real.exp (-∑ w : InfinitePlace F,
        w.mult * Real.posLog (Real.exp (7 * D) * w (t - y) / ε)) := by
    rw [hρ, Finset.prod_congr rfl (fun w _ => mul_pow _ _ _), Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      Finset.prod_congr rfl (fun w _ => (Real.exp_nat_mul _ _).symm), ← Real.exp_sum, ← Finset.sum_neg_distrib]
    simp only [mul_neg]
  have hkeyAux : (∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ) ≤ (2 * Real.exp (6 * D)) ^ finrank ℚ F := by
    have e1 : (2 * Real.exp (6 * D)) ^ finrank ℚ F = (2 * Real.exp (7 * D)) ^ finrank ℚ F * Real.exp (-((finrank ℚ F : ℝ) * D)) := by
      rw [show -((finrank ℚ F : ℝ) * D) = (finrank ℚ F : ℝ) * (-D) by ring, Real.exp_nat_mul, ← mul_pow, mul_assoc, ← Real.exp_add]
      ring_nf
    rw [hprodA, div_le_iff₀ hN, e1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.exp_log hN, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hd0Aux : finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  have hClBallMem : 0 ≤ (∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ) := div_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (kAux w) _) (Nat.cast_nonneg _)
  have oneLeExpExp : ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹) ≤ 2 * Real.exp (6 * D) := by
    calc _ ≤ ((2 * Real.exp (6 * D)) ^ finrank ℚ F) ^ ((finrank ℚ F : ℝ)⁻¹) := Real.rpow_le_rpow hClBallMem hkeyAux (by positivity)
      _ = _ := Real.pow_rpow_inv_natCast (by positivity) hd0Aux
  refine (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)).trans
    ((hi F I ρ hI kAux).trans (pow_le_pow_left₀ (by positivity) ?_ _))
  linarith
/-- 用反证法证明条件 ArithAllDegreesFormCond_64。 -/ theorem valueNonnegFinrank : ArithAllDegreesFormCond_64 := by
  intro hb hc hi hn hm F _ _ b G D ε hG hbG hD hε hPowEqMulLeMulOfNonnegLeft_6
  classical
  obtain ⟨T, isPreconnected12, hEqAux_35, hT⟩ := hc F b G hbG
  have hL := rootDiscrNonnegForHouse F
  have hμ := unfoldFinrankLe F
  have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hd0Aux : finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  have hA : 2 ≤ 2 * (finrank ℚ F : ℝ) * G := by nlinarith
  have hLogLeAdd_3 := Real.log_nonneg (show (1 : ℝ) ≤ 2 * finrank ℚ F * G by linarith)
  have hLogEq_5 := Real.log_nonneg (show (1 : ℝ) ≤ 3 * finrankExp F by linarith)
  unfold logAux_4 at hD
  have finsuppSingle_53 : 8 * Real.exp (7 * D) * ε < Real.exp (-logRootDiscr F) := expStrictBound_13 hL (by linarith) hPowEqMulLeMulOfNonnegLeft_6
  set suppLeLog := T.filter (fun t => ¬ IdealLogCond t (Real.exp (7 * D)) ε D) with hUnivGtGood
  have hex : ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) / 2 ∧ ∀ t ∈ suppLeLog, ¬ HouseFinrankCond b ((s : F) * t) ε := by
    by_contra hcon
    push Not at hcon
    have hfin := houseBound_24 hb F (R := Real.exp (7 * D) / 2) (by positivity)
    set S : F → Set (𝓞 F) := fun t =>
      {s : 𝓞 F | house (s : F) ≤ Real.exp (7 * D) / 2 ∧ HouseFinrankCond b ((s : F) * t) ε} with hS
    have hFilterEqBy_2 : hfin.toFinset ⊆ suppLeLog.biUnion (fun t => hfin.toFinset.filter (· ∈ S t)) := by
      intro s hs
      obtain ⟨t, ht, hst⟩ := hcon s (hfin.mem_toFinset.mp hs)
      exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hs, hfin.mem_toFinset.mp hs, hst⟩⟩
    have hcardS : ∀ t ∈ suppLeLog, ((hfin.toFinset.filter (· ∈ S t)).card : ℝ) ≤ T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F := by
      intro t ht
      have heq : ((hfin.toFinset.filter (· ∈ S t) : Finset (𝓞 F)) : Set (𝓞 F)) = S t := by
        ext s
        rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
      rw [← Set.ncard_coe_finset, heq]
      exact houseLeCard_3 hb hi hn hm b T hT t hε finsuppSingle_53 (Finset.mem_filter.mp ht).2
    have hball := hb F (Real.exp (7 * D) / 2) (by positivity)
    rw [Set.ncard_eq_toFinset_card _ hfin] at hball
    have hupAux : (hfin.toFinset.card : ℝ) ≤ suppLeLog.card * (T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) := by
      calc (hfin.toFinset.card : ℝ)
          ≤ ((suppLeLog.biUnion (fun t => hfin.toFinset.filter (· ∈ S t))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hFilterEqBy_2
        _ ≤ ∑ t ∈ suppLeLog, ((hfin.toFinset.filter (· ∈ S t)).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ suppLeLog, (T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) := Finset.sum_le_sum hcardS
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hCardEqCardFilterLe_3 : (suppLeLog.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_filter_le _ _
    have hY : (0 : ℝ) ≤ (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F := by positivity
    have hlowAux : (suppLeLog.card : ℝ) * (T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) ≤
        ((2 * finrank ℚ F * G) ^ 2 * (1 + 8 * Real.exp (6 * D))) ^ finrank ℚ F := by
      calc _ ≤ (2 * (finrank ℚ F : ℝ) * G) ^ finrank ℚ F * ((2 * finrank ℚ F * G) ^ finrank ℚ F * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) :=
            mul_le_mul (hCardEqCardFilterLe_3.trans isPreconnected12) (mul_le_mul_of_nonneg_right isPreconnected12 hY)
              (by positivity) (by positivity)
        _ = _ := by
            have e : ∀ (a y : ℝ) (n : ℕ), a ^ n * (a ^ n * y ^ n) = (a ^ 2 * y) ^ n := by
              intro a y n
              rw [mul_pow, ← pow_mul, mul_comm 2 n, pow_mul]
              ring
            exact e _ _ _
    have hlt := pow_lt_pow_left₀ (expStrictBound_2 hA hμ hL hD) (by positivity) hd0Aux
    linarith
  obtain ⟨s, hs, hPosLog_14⟩ := hex
  refine ⟨s, hs.trans (by linarith [Real.exp_pos (7 * D)]), fun g hg valuationAlgebraMap_5 => ?_⟩
  obtain ⟨t, htT, hgt⟩ := hT g hg
  have hnt : HouseFinrankCond b ((s : F) * t) ε := by
    obtain ⟨h, hh, hhs⟩ := valuationAlgebraMap_5
    refine ⟨h - (s : F) * (g - t), subMulMapSubMap hh (arithmeticAllDegreesForm_56 b s hgt), ?_⟩
    rw [show (s : F) * t - (h - (s : F) * (g - t)) = (s : F) * g - h by ring]
    exact hhs
  have hden : IdealLogCond t (Real.exp (7 * D)) ε D := by
    by_contra hno
    exact hPosLog_14 t (Finset.mem_filter.mpr ⟨htT, hno⟩) hnt
  obtain ⟨y, I, hI, hmem, hsum⟩ := hden
  refine ⟨y + (g - t), I, hI, fun x => ?_, ?_⟩
  · rw [hmem x]
    constructor
    · intro h
      rw [mul_add]
      exact addMulMapAddMap h (arithmeticAllDegreesForm_56 id x hgt)
    · intro h
      have h' := subMulMapSubMap h (arithmeticAllDegreesForm_56 id x hgt)
      rwa [mul_add, add_sub_cancel_right] at h'
  · rw [show g - (y + (g - t)) = t - y by ring]
    exact hsum
end Arithmetic.AllDegreesForm
end
end

section -- P.M01889
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial
section taylorAux_2
variable {R : Type} [CommRing R] {r : ℕ}
/-- 给出 idealMvPoly_27 的逐点定义。 -/ private def idealMvPoly_27 (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) :=
  { carrier := {η | ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = 0}
  , add_mem' := by
      intro a b ha hb μ hμ
      simp [ha μ hμ, hb μ hμ]
    zero_mem' := by
      intro μ _
      simp
    smul_mem' := by
      classical
      intro c η hη μ hμ
      rw [smul_eq_mul, coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h := congrArg Finsupp.degree hp
      rw [map_add] at h
      have h2 : p.2.degree < m := by omega
      simp [hη _ h2] }
/-- 证明系数的等价条件。 -/ private theorem coeffEqZero_12 {m : ℕ} {η : MvPolynomial (Fin r) R} :
    η ∈ idealMvPoly_27 R r m ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = 0 := Iff.rfl
/-- 证明 η ∈ idealMvPoly_27 R r 0。 -/ private theorem absurdNotLtZeroMem (η : MvPolynomial (Fin r) R) : η ∈ idealMvPoly_27 R r 0 :=
  coeffEqZero_12.2 fun _ h => absurd h (Nat.not_lt_zero _)
/-- 给出 idealMvPoly_27 R r b 的上界。 -/ private theorem ltOfLtOfLeLe {a b : ℕ} (h : a ≤ b) : idealMvPoly_27 R r b ≤ idealMvPoly_27 R r a :=
  fun _ hη => coeffEqZero_12.2 fun μ hμ => coeffEqZero_12.1 hη μ (lt_of_lt_of_le hμ h)
/-- 借助整数运算证明 x * y ∈ idealMvPoly_27 R r (a + b)。 -/ private theorem mulMemAdd_7 {a b : ℕ} {x y : MvPolynomial (Fin r) R}
    (hx : x ∈ idealMvPoly_27 R r a) (hy : y ∈ idealMvPoly_27 R r b) : x * y ∈ idealMvPoly_27 R r (a + b) := by
  classical
  refine coeffEqZero_12.2 fun μ hμ => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h := congrArg Finsupp.degree hp
  rw [map_add] at h
  rcases lt_or_ge p.1.degree a with h1 | h1
  · simp [coeffEqZero_12.1 hx _ h1]
  · have h2 : p.2.degree < b := by omega
    simp [coeffEqZero_12.1 hy _ h2]
/-- 借助整数运算证明左端元素属于 idealMvPoly_27 R r 1。 -/ private theorem mvPolyMembership_24 (i : Fin r) :
    (X i : MvPolynomial (Fin r) R) ∈ idealMvPoly_27 R r 1 := by
  refine coeffEqZero_12.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp
/-- 分情况证明左端元素属于 idealMvPoly_27 R r ν.degree。 -/ private theorem monomialMemDegree (ν : Fin r →₀ ℕ) (c : R) :
    monomial ν c ∈ idealMvPoly_27 R r ν.degree := by
  classical
  refine coeffEqZero_12.2 fun μ hμ => ?_
  rw [coeff_monomial]
  split_ifs with h
  · subst h
    exact absurd hμ (lt_irrefl _)
  · rfl
/-- 借助整数运算证明 η - C a ∈ idealMvPoly_27 R r 1。 -/ private theorem subMembership_21 {η : MvPolynomial (Fin r) R} {a : R} (h : η.coeff 0 = a) :
    η - C a ∈ idealMvPoly_27 R r 1 := by
  refine coeffEqZero_12.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp [h]
/-- 化简后得到差的等价条件。 -/ private theorem subIff_26 {m : ℕ} {η η' : MvPolynomial (Fin r) R} :
    DegreeCoeffCond m η η' ↔ η - η' ∈ idealMvPoly_27 R r m := by
  simp only [DegreeCoeffCond, coeffEqZero_12, coeff_sub, sub_eq_zero]
/-- 用归纳法证明和式的归属条件。 -/ private theorem depMembership_11 {ι : Type} (S : Finset ι) (a : ι → ℕ)
    (x y : ι → MvPolynomial (Fin r) R) (hx : ∀ k ∈ S, x k ∈ idealMvPoly_27 R r (a k))
    (hxy : ∀ k ∈ S, x k - y k ∈ idealMvPoly_27 R r (a k + 1)) : ∏ k ∈ S, x k ∈ idealMvPoly_27 R r (∑ k ∈ S, a k) ∧
      ∏ k ∈ S, x k - ∏ k ∈ S, y k ∈ idealMvPoly_27 R r (∑ k ∈ S, a k + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨absurdNotLtZeroMem _, by simp⟩
  | insert k S hk ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      (fun j hj => hxy j (Finset.mem_insert_of_mem hj))
    have hk1Aux := hx k (Finset.mem_insert_self k S)
    have hk2Aux := hxy k (Finset.mem_insert_self k S)
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk]
    refine ⟨mulMemAdd_7 hk1Aux h1, ?_⟩
    have e : x k * ∏ j ∈ S, x j - y k * ∏ j ∈ S, y j = (x k - y k) * ∏ j ∈ S, x j + y k * (∏ j ∈ S, x j - ∏ j ∈ S, y j) := by ring
    rw [e]
    refine Ideal.add_mem _ ?_ ?_
    · have h3 := mulMemAdd_7 hk2Aux h1
      rwa [show a k + 1 + ∑ j ∈ S, a j = a k + ∑ j ∈ S, a j + 1 by ring] at h3
    · have hyk : y k ∈ idealMvPoly_27 R r (a k) := by
        have h4 := Ideal.sub_mem _ hk1Aux (ltOfLtOfLeLe (Nat.le_succ _) hk2Aux)
        simpa using h4
      have h5 := mulMemAdd_7 hyk h2
      rwa [← add_assoc] at h5
/-- 化简后得到 x ^ n ∈ idealMvPoly_27 R r (n * a) 等条件。 -/ private theorem powMemDep_3 {a : ℕ} {x y : MvPolynomial (Fin r) R}
    (hx : x ∈ idealMvPoly_27 R r a) (hxy : x - y ∈ idealMvPoly_27 R r (a + 1)) (n : ℕ) :
    x ^ n ∈ idealMvPoly_27 R r (n * a) ∧ x ^ n - y ^ n ∈ idealMvPoly_27 R r (n * a + 1) := by
  have h := depMembership_11 (Finset.range n) (fun _ => a) (fun _ => x) (fun _ => y)
    (fun _ _ => hx) (fun _ _ => hxy)
  simpa [Finset.prod_const, Finset.sum_const, Finset.card_range] using h
end taylorAux_2
section Taylor
variable {F : Type} [Field F] {r : ℕ}
/-- 求出 mvPolyAux_25 s (P + Q) 的等价表达式。 -/ private theorem addEq_76 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    mvPolyAux_25 s (P + Q) = mvPolyAux_25 s P + mvPolyAux_25 s Q := map_add (aeval fun i => C (s i) + X i) P Q
/-- 求出 mvPolyAux_25 s (P * Q) 的等价表达式。 -/ private theorem mulEq_143 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    mvPolyAux_25 s (P * Q) = mvPolyAux_25 s P * mvPolyAux_25 s Q := map_mul (aeval fun i => C (s i) + X i) P Q
/-- 求出 mvPolyAux_25 s (P ^ n) 的等价表达式。 -/ private theorem powEq_151 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    mvPolyAux_25 s (P ^ n) = mvPolyAux_25 s P ^ n := map_pow (aeval fun i => C (s i) + X i) P n
/-- 求出 mvPolyAux_25 s (∏ k ∈ S, P k) 的等价表达式。 -/ private theorem prodEq_11 {ι : Type} (s : Fin r → 𝓞 F) (S : Finset ι)
    (P : ι → MvPolynomial (Fin r) ℤ) : mvPolyAux_25 s (∏ k ∈ S, P k) = ∏ k ∈ S, mvPolyAux_25 s (P k) := map_prod (aeval fun i => C (s i) + X i) P S
/-- 证明 mvPolyAux_25 s 0 = 0。 -/ private theorem valueEqZero_409 (s : Fin r → 𝓞 F) : mvPolyAux_25 s 0 = 0 :=
  map_zero (aeval fun i => C (s i) + X i)
/-- 化简后得到 (mvPolyAux_25 s P).coeff 0 = aeval s P。 -/ private theorem coeffEqAeval_4 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    (mvPolyAux_25 s P).coeff 0 = aeval s P := by
  have h : (constantCoeff : MvPolynomial (Fin r) (𝓞 F) →+* 𝓞 F).toIntAlgHom.comp
      (aeval fun i => C (s i) + X i) = aeval s := MvPolynomial.algHom_ext fun i => by simp
  exact DFunLike.congr_fun h P
/-- 选取 P 使 aeval s P = a。 -/
private theorem totalDegreeEqAeval_3 (s : Fin r → 𝓞 F) (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) (a : 𝓞 F) :
    ∃ P : MvPolynomial (Fin r) ℤ, aeval s P = a := hs a
/-- 用存在条件刻画与差有关的性质。 -/ private def MvPolyCond_31 (s : Fin r → 𝓞 F) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) : Prop :=
  ∃ P, η - mvPolyAux_25 s P ∈ idealMvPoly_27 (𝓞 F) r m
/-- 改写后证明 MvPolyCond_31 s m η。 -/ private theorem subZero (s : Fin r → 𝓞 F) {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : η ∈ idealMvPoly_27 (𝓞 F) r m) : MvPolyCond_31 s m η := ⟨0, by rwa [valueEqZero_409, sub_zero]⟩
/-- 改写后证明 MvPolyCond_31 s m (η + η')。 -/ private theorem MvPolyCond_31.add {s : Fin r → 𝓞 F} {m : ℕ} {η η' : MvPolynomial (Fin r) (𝓞 F)}
    (h : MvPolyCond_31 s m η) (h' : MvPolyCond_31 s m η') : MvPolyCond_31 s m (η + η') := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨P', hP'⟩ := h'
  refine ⟨P + P', ?_⟩
  rw [addEq_76, show η + η' - (mvPolyAux_25 s P + mvPolyAux_25 s P') = (η - mvPolyAux_25 s P) + (η' - mvPolyAux_25 s P') by ring]
  exact Ideal.add_mem _ hP hP'
/-- 用归纳法证明 MvPolyCond_31 s m (∑ k ∈ S, η k)。 -/ private theorem sumMembership_32 {ι : Type} {s : Fin r → 𝓞 F} {m : ℕ} (S : Finset ι)
    (η : ι → MvPolynomial (Fin r) (𝓞 F)) (h : ∀ k ∈ S, MvPolyCond_31 s m (η k)) : MvPolyCond_31 s m (∑ k ∈ S, η k) :=
  Finset.sum_induction η (MvPolyCond_31 s m) (fun _ _ => MvPolyCond_31.add)
    (subZero s (Submodule.zero_mem _)) h
/-- 改写后证明 MvPolyCond_31 s m (mvPolyAux_25 s Q * η)。 -/ private theorem MvPolyCond_31.mulEq_143 {s : Fin r → 𝓞 F} {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : MvPolyCond_31 s m η) (Q : MvPolynomial (Fin r) ℤ) : MvPolyCond_31 s m (mvPolyAux_25 s Q * η) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨Q * P, ?_⟩
  rw [Arithmetic.AllDegreesForm.mulEq_143, ← mul_sub]
  exact Ideal.mul_mem_left _ _ hP
/-- 逐步推得关于乘方的断言。 -/ private theorem degreeMonom {s : Fin r → 𝓞 F} (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P))
    {d : MvPolynomial (Fin r) (𝓞 F)} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, d * X i - mvPolyAux_25 s (Q i) ∈ idealMvPoly_27 (𝓞 F) r 2) (μ : Fin r →₀ ℕ) (a : 𝓞 F) :
    MvPolyCond_31 s (μ.degree + 1) (d ^ μ.degree * monomial μ a) := by
  obtain ⟨AlgebraicFunctionFields, hPa⟩ := totalDegreeEqAeval_3 s hs a
  have hDerivativeEq_3 : ∀ i, d * X i ∈ idealMvPoly_27 (𝓞 F) r 1 := fun i =>
    Ideal.mul_mem_left _ _ (mvPolyMembership_24 i)
  have hpowA : ∀ i, (d * X i) ^ μ i ∈ idealMvPoly_27 (𝓞 F) r (μ i) ∧
      (d * X i) ^ μ i - mvPolyAux_25 s (Q i) ^ μ i ∈ idealMvPoly_27 (𝓞 F) r (μ i + 1) := fun i => by
    simpa using powMemDep_3 (hDerivativeEq_3 i) (hQ i) (μ i)
  have hprodA := depMembership_11 μ.support μ (fun i => (d * X i) ^ μ i)
    (fun i => mvPolyAux_25 s (Q i) ^ μ i) (fun i _ => (hpowA i).1) (fun i _ => (hpowA i).2)
  rw [← Finsupp.degree_apply] at hprodA
  have arithmeticSubmodMatrix_87 : C a - mvPolyAux_25 s AlgebraicFunctionFields ∈ idealMvPoly_27 (𝓞 F) r 1 := by
    have h := subMembership_21 (R := 𝓞 F) (r := r) (a := a) (η := C a) (by simp)
    have h' := subMembership_21 (R := 𝓞 F) (η := mvPolyAux_25 s AlgebraicFunctionFields)
      ((coeffEqAeval_4 s AlgebraicFunctionFields).trans hPa)
    simpa using Ideal.sub_mem _ h h'
  refine ⟨AlgebraicFunctionFields * ∏ i ∈ μ.support, Q i ^ μ i, ?_⟩
  have e1 : d ^ μ.degree * monomial μ a = C a * ∏ i ∈ μ.support, (d * X i) ^ μ i := by
    rw [monomial_eq, Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    simp only [mul_pow, Finset.prod_mul_distrib]
    ring
  rw [e1, Arithmetic.AllDegreesForm.mulEq_143, prodEq_11]
  simp only [powEq_151]
  rw [show C a * ∏ i ∈ μ.support, (d * X i) ^ μ i - mvPolyAux_25 s AlgebraicFunctionFields * ∏ i ∈ μ.support, mvPolyAux_25 s (Q i) ^ μ i =
      (C a - mvPolyAux_25 s AlgebraicFunctionFields) * ∏ i ∈ μ.support, (d * X i) ^ μ i +
        mvPolyAux_25 s AlgebraicFunctionFields * (∏ i ∈ μ.support, (d * X i) ^ μ i - ∏ i ∈ μ.support, mvPolyAux_25 s (Q i) ^ μ i) by ring]
  refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ hprodA.2)
  have h := mulMemAdd_7 arithmeticSubmodMatrix_87 hprodA.1
  rwa [add_comm 1] at h
/-- 借助整数运算证明 MvPolyCond_31 s (j + 1) (d ^ j * η)。 -/
private theorem asSumMulSum {s : Fin r → 𝓞 F} (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P))
    {d : MvPolynomial (Fin r) (𝓞 F)} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, d * X i - mvPolyAux_25 s (Q i) ∈ idealMvPoly_27 (𝓞 F) r 2) (j : ℕ)
    {η : MvPolynomial (Fin r) (𝓞 F)} (hη : η ∈ idealMvPoly_27 (𝓞 F) r j) : MvPolyCond_31 s (j + 1) (d ^ j * η) := by
  rw [η.as_sum, Finset.mul_sum]
  refine sumMembership_32 _ _ fun ν _ => ?_
  rcases lt_trichotomy ν.degree j with h | h | h
  · rw [coeffEqZero_12.1 hη ν h, monomial_zero, mul_zero]
    exact subZero s (Submodule.zero_mem _)
  · subst h
    exact degreeMonom hs hQ ν _
  · exact subZero s (Ideal.mul_mem_left _ _
      (ltOfLtOfLeLe (by omega) (monomialMemDegree ν _)))
/-- 用归纳法证明关于乘方的断言。 -/ private theorem subZeroSucc {s : Fin r → 𝓞 F} (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P))
    {mvPolyAux_1033 : MvPolynomial (Fin r) ℤ} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, mvPolyAux_25 s mvPolyAux_1033 * X i - mvPolyAux_25 s (Q i) ∈ idealMvPoly_27 (𝓞 F) r 2) (k : ℕ)
    (η : MvPolynomial (Fin r) (𝓞 F)) : MvPolyCond_31 s k (mvPolyAux_25 s mvPolyAux_1033 ^ (k ^ 2) * η) := by
  induction k with
  | zero => exact subZero s (absurdNotLtZeroMem _)
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q', hQ'⟩ := asSumMulSum hs hQ k hP
    refine ⟨mvPolyAux_1033 ^ (2 * k + 1) * P + mvPolyAux_1033 ^ (k + 1) * Q', ?_⟩
    rw [addEq_76, Arithmetic.AllDegreesForm.mulEq_143, Arithmetic.AllDegreesForm.mulEq_143, powEq_151, powEq_151]
    rw [show mvPolyAux_25 s mvPolyAux_1033 ^ ((k + 1) ^ 2) * η -
        (mvPolyAux_25 s mvPolyAux_1033 ^ (2 * k + 1) * mvPolyAux_25 s P + mvPolyAux_25 s mvPolyAux_1033 ^ (k + 1) * mvPolyAux_25 s Q') =
        mvPolyAux_25 s mvPolyAux_1033 ^ (k + 1) * (mvPolyAux_25 s mvPolyAux_1033 ^ k * (mvPolyAux_25 s mvPolyAux_1033 ^ (k ^ 2) * η -
          mvPolyAux_25 s P) - mvPolyAux_25 s Q') by ring]
    exact Ideal.mul_mem_left _ _ hQ'
/-- 借助整数运算证明 m ^ 2 ≤ k。 -/ private theorem powLeK {m k : ℕ} (hm : 1 ≤ m) (h : m ^ 3 < k + m) : m ^ 2 ≤ k := by
  rcases Nat.lt_or_ge m 2 with h1 | h1
  · obtain rfl : m = 1 := by omega
    omega
  · have h2 : m ^ 2 * 2 ≤ m ^ 3 := by
      rw [show m ^ 3 = m ^ 2 * m by ring]
      exact Nat.mul_le_mul_left _ h1
    have h3 : 2 * m ≤ m ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ h1
    omega
end Taylor
/-- 分情况证明条件 NumFieldSurjectiveCond。 -/ theorem eqZeroOrPosAbsurd : NumFieldSurjectiveCond := by
  intro F _ _ r m s δ hs hδ η
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, fun μ hμ => absurd hμ (Nat.not_lt_zero _)⟩
  choose Q hQ using hδ
  obtain ⟨mvPolyAux_1033, hNatDegreeEq_4⟩ := totalDegreeEqAeval_3 s hs δ
  set d := mvPolyAux_25 s mvPolyAux_1033 with hd
  have hε : C δ - d ∈ idealMvPoly_27 (𝓞 F) r 1 := by
    have h := subMembership_21 (R := 𝓞 F) (r := r) (a := δ) (η := C δ) (by simp)
    have h' := subMembership_21 (R := 𝓞 F) (η := d) ((coeffEqAeval_4 s mvPolyAux_1033).trans hNatDegreeEq_4)
    simpa using Ideal.sub_mem _ h h'
  have cardAux_132 : ∀ i, d * X i - mvPolyAux_25 s (Q i) ∈ idealMvPoly_27 (𝓞 F) r 2 := fun i => by
    have h1 := mulMemAdd_7 hε (mvPolyMembership_24 (R := 𝓞 F) i)
    have h2 := (subIff_26 (R := 𝓞 F)).1 (hQ i)
    rw [show d * X i - mvPolyAux_25 s (Q i) = -((C δ - d) * X i) - (mvPolyAux_25 s (Q i) - C δ * X i) by ring]
    exact Ideal.sub_mem _ ((Ideal.neg_mem_iff _).2 h1) h2
  have hmainA : MvPolyCond_31 s m (C (δ ^ m ^ 3) * η) := by
    rw [map_pow, show C δ = d + (C δ - d) by ring, add_pow, Finset.sum_mul]
    refine sumMembership_32 _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    by_cases injRingHom : m ≤ m ^ 3 - k
    · refine subZero s ?_
      have h := (powMemDep_3 (y := C δ - d) hε
        (by rw [sub_self]; exact Submodule.zero_mem _) (m ^ 3 - k)).1
      rw [mul_one] at h
      set c : MvPolynomial (Fin r) (𝓞 F) := ((m ^ 3).choose k : MvPolynomial (Fin r) (𝓞 F))
      rw [show d ^ k * (C δ - d) ^ (m ^ 3 - k) * c * η = (C δ - d) ^ (m ^ 3 - k) * (d ^ k * c * η) by ring]
      exact Ideal.mul_mem_right _ _ (ltOfLtOfLeLe injRingHom h)
    · have hk2Aux : m ^ 2 ≤ k := powLeK hm (by omega)
      set c : MvPolynomial (Fin r) (𝓞 F) := ((m ^ 3).choose k : MvPolynomial (Fin r) (𝓞 F))
      have h := (subZeroSucc hs cardAux_132 m ((C δ - d) ^ (m ^ 3 - k) * c * η)).mulEq_143
        (mvPolyAux_1033 ^ (k - m ^ 2))
      rw [powEq_151, ← hd] at h
      convert h using 1
      rw [← Nat.sub_add_cancel hk2Aux, pow_add, Nat.add_sub_cancel]
      ring
  obtain ⟨P, hP⟩ := hmainA
  exact ⟨P, (subIff_26 (R := 𝓞 F)).2 (by rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 hP)⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M32018
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
/-- 改写后证明 house (x - y) ≤ house x + house y。 -/ private theorem houseBound_34 {F : Type} [Field F] [NumberField F] (x y : F) :
    house (x - y) ≤ house x + house y := by
  unfold house
  rw [map_sub]
  exact norm_sub_le _ _
/-- 用多项式估计证明 1 ≤ Λ 等条件。 -/ private theorem oneLeMax {F : Type} [Field F] [NumberField F] {r : ℕ} {s : Fin r → 𝓞 F}
    {ℓ Λ : ℝ} (hs : IsPresentation s ℓ Λ) : 1 ≤ Λ ∧ (r : ℝ) ≤ Λ := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hdisc : 0 ≤ logRootDiscr F := by
    unfold logRootDiscr
    refine div_nonneg (Real.log_nonneg ?_) (by positivity)
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    have h' : ((1 : ℤ) : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := by exact_mod_cast h
    simpa using h'
  have hdiff : 0 ≤ logAux_4 F := by
    unfold logAux_4 finrankExp
    have he := Real.one_le_exp hdisc
    have hd2Impl : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h1 : (1 : ℝ) ≤ 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)) := by
      nlinarith
    linarith [Real.log_nonneg h1]
  have hPowLeJ_5 : 4 ≤ Real.log (expLog F) := by
    unfold expLog
    rw [Real.log_exp]
    nlinarith [Real.log_nonneg hd]
  have h := hs.size.2.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  constructor <;> linarith
/-- 求出 mvPolyAux_25 s (P - Q) 的等价表达式。 -/ private theorem subEq_161 {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)
    (P Q : MvPolynomial (Fin r) ℤ) : mvPolyAux_25 s (P - Q) = mvPolyAux_25 s P - mvPolyAux_25 s Q := by
  simp only [mvPolyAux_25, map_sub]
/-- 求出 mvPolyAux_25 s (P + Q) 的等价表达式。 -/ private theorem addEvalAuxiliary {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)
    (P Q : MvPolynomial (Fin r) ℤ) : mvPolyAux_25 s (P + Q) = mvPolyAux_25 s P + mvPolyAux_25 s Q := by
  simp only [mvPolyAux_25, map_add]
/-- 逐步推得 DegreeHouseCond ℓ a η B'。 -/ private theorem ltOfLtOfLe_3 {F : Type} [Field F] [NumberField F] {r : ℕ} {ℓ B B' : ℝ} {a m : ℕ}
    {η : MvPolynomial (Fin r) (𝓞 F)} (ha : a ≤ m) (hB : B ≤ B') (h : DegreeHouseCond ℓ m η B) : DegreeHouseCond ℓ a η B' :=
  fun μ hμ => (h μ (lt_of_lt_of_le hμ ha)).trans hB
/-- 利用单调性证明 DegreeHouseCond ℓ m (η - η') (B + B')。 -/ private theorem coeffSubCoeff {F : Type} [Field F] [NumberField F] {r : ℕ} {ℓ B B' : ℝ} {m : ℕ}
    {η η' : MvPolynomial (Fin r) (𝓞 F)} (h : DegreeHouseCond ℓ m η B) (h' : DegreeHouseCond ℓ m η' B') : DegreeHouseCond ℓ m (η - η') (B + B') := by
  intro μ hμ
  rw [coeff_sub]
  have hsub : (((η.coeff μ - η'.coeff μ : 𝓞 F)) : F) = (η.coeff μ : F) - (η'.coeff μ : F) := by
    push_cast; rfl
  rw [hsub]
  calc house ((η.coeff μ : F) - (η'.coeff μ : F)) * Real.exp (ℓ * μ.degree)
      ≤ (house (η.coeff μ : F) + house (η'.coeff μ : F)) * Real.exp (ℓ * μ.degree) := by
        gcongr
        exact houseBound_34 _ _
    _ = house (η.coeff μ : F) * Real.exp (ℓ * μ.degree)
        + house (η'.coeff μ : F) * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (h μ hμ) (h' μ hμ)
/-- 化简后得到关于多元多项式的断言。 -/ private theorem mvPolyAux_334 {r : ℕ} {ℓ B : ℝ} (k : ℕ) (hB : 0 ≤ B) :
    DegreeOfCoeffCond ℓ k (0 : MvPolynomial (Fin r) ℤ) B := ⟨fun i => by simp [degreeOf_zero], fun μ => by simpa using hB⟩
/-- 利用单调性证明 DegreeOfCoeffCond ℓ n (P + P') B''。 -/ private theorem bAux {r : ℕ} {ℓ B B' B'' : ℝ} {k k' n : ℕ}
    {P P' : MvPolynomial (Fin r) ℤ} (h : DegreeOfCoeffCond ℓ k P B) (h' : DegreeOfCoeffCond ℓ k' P' B') (hk : k ≤ n)
    (hk' : k' ≤ n) (hB : B + B' ≤ B'') : DegreeOfCoeffCond ℓ n (P + P') B'' := by
  refine ⟨fun i => (degreeOf_add_le i P P').trans
    (max_le ((h.1 i).trans hk) ((h'.1 i).trans hk')), fun μ => ?_⟩
  have hc : (P + P').coeff μ = P.coeff μ + P'.coeff μ := by simp
  rw [hc, Int.cast_add]
  calc |((P.coeff μ : ℤ) : ℝ) + ((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|((P.coeff μ : ℤ) : ℝ)| + |((P'.coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) := by
        gcongr
        exact abs_add_le _ _
    _ = |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
        + |((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (h.2 μ) (h'.2 μ)
    _ ≤ B'' := hB
/-- 以 Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C 为上界。 -/ private theorem expBound_33 {m a r : ℕ} {Λ C : ℝ} (ham : a + 1 ≤ m) (hr : (r : ℝ) ≤ Λ)
    (hΛ : 1 ≤ Λ) (hC : 1 ≤ C) : C + Real.exp (2 * ((4 * a + 1 : ℕ) : ℝ) * r) * (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C) ≤
      Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C := by
  have hENNRealEq_10 : (a : ℝ) + 1 ≤ m := by exact_mod_cast ham
  have hm1 : (1 : ℝ) ≤ m := by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set X := 2 * ((4 * a + 1 : ℕ) : ℝ) * r + 70 * ((a : ℝ) + 1) ^ 2 * Λ with hX
  clear_value X
  have hClBallMem : 0 ≤ X := by rw [hX]; push_cast; positivity
  have hmul : Real.exp (2 * ((4 * a + 1 : ℕ) : ℝ) * r) * (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C)
      = Real.exp X * C := by rw [hX, Real.exp_add]; ring
  rw [hmul]
  have h2 : (2 : ℝ) ≤ Real.exp Λ := by linarith [Real.add_one_le_exp 1, Real.exp_le_exp.mpr hΛ]
  have hXLeMax : X + Λ ≤ 80 * (m : ℝ) ^ 2 * Λ := by
    rw [hX]; push_cast
    have h1 : 2 * (4 * (a : ℝ) + 1) * r ≤ 8 * m * Λ := by
      have : 2 * (4 * (a : ℝ) + 1) ≤ 8 * m := by linarith
      calc 2 * (4 * (a : ℝ) + 1) * r ≤ 8 * m * r := by gcongr
        _ ≤ 8 * m * Λ := by gcongr
    have h2' : 70 * ((a : ℝ) + 1) ^ 2 * Λ ≤ 70 * (m : ℝ) ^ 2 * Λ := by
      have : ((a : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
      have hValueNonneg_23 : 0 ≤ Λ := by linarith
      nlinarith
    have h3 : 8 * (m : ℝ) * Λ + Λ ≤ 9 * (m : ℝ) ^ 2 * Λ := by
      have : 8 * (m : ℝ) + 1 ≤ 9 * (m : ℝ) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hC0Aux : 0 ≤ C := by linarith
  have he1 : 1 ≤ Real.exp X := Real.one_le_exp hClBallMem
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc C + Real.exp X * C ≤ 2 * Real.exp X * C := by nlinarith
    _ ≤ Real.exp Λ * Real.exp X * C := by gcongr
    _ = Real.exp (X + Λ) * C := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C := by gcongr
/-- 构造满足指数函数条件的 R。 -/ private theorem mvPolyExp_2 (hN : NumFieldHouseCond) (hS : NumFieldMvPolyCond_30) {F : Type} [Field F]
    [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ Λ : ℝ} (hs : IsPresentation s ℓ Λ) : ∀ n a : ℕ, a + n = m → ∀ (Q : MvPolynomial (Fin r) ℤ) (C : ℝ), 1 ≤ C →
      DegreeCoeffCond a (mvPolyAux_25 s Q) 0 → DegreeHouseCond ℓ m (mvPolyAux_25 s Q) C → ∃ R, DegreeCoeffCond m (mvPolyAux_25 s R) (mvPolyAux_25 s Q) ∧
        DegreeOfCoeffCond ℓ (4 * m) R (n * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n * C) := by
  obtain ⟨hΛ, hr⟩ := oneLeMax hs
  have hD : 1 ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) := Real.one_le_exp (by positivity)
  intro n
  -- 对 n 作归纳，分别处理初始情形与归纳步骤。
  induction n with
  | zero =>
    intro a ha Q C hC hQ _
    simp only [add_zero] at ha
    subst ha
    refine ⟨0, fun μ hμ => ?_, mvPolyAux_334 _ (by simp)⟩
    rw [hQ μ hμ]
    simp [mvPolyAux_25]
  | succ n ih =>
    intro a ha Q C hC hQ hqcImpl
    have ham : a + 1 ≤ m := by omega
    obtain ⟨P', hFoldrCoeffEq, hValEqBy_10⟩ := hS F r a s ℓ Λ C hs hC Q hQ (ltOfLtOfLe_3 ham le_rfl hqcImpl)
    have mat954 := (hN F r (4 * a + 1) 0 m s ℓ (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C) 0
      hs.normLeHeight).1 P' hValEqBy_10
    have hQ' : DegreeHouseCond ℓ m (mvPolyAux_25 s (Q - P')) (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C) := by
      rw [subEq_161]
      exact ltOfLtOfLe_3 le_rfl (expBound_33 ham hr hΛ hC) (coeffSubCoeff hqcImpl mat954)
    have hMvPolyEqBy_13 : DegreeCoeffCond (a + 1) (mvPolyAux_25 s (Q - P')) 0 := by
      intro μ hμ
      rw [subEq_161, coeff_sub, hFoldrCoeffEq μ hμ, sub_self]
      simp
    obtain ⟨R, hREqLeAntisymm, fac189⟩ := ih (a + 1) (by omega) (Q - P') _
      (one_le_mul_of_one_le_of_one_le hD hC) hMvPolyEqBy_13 hQ'
    refine ⟨R + P', fun μ hμ => ?_, bAux fac189 hValEqBy_10 le_rfl (by omega) ?_⟩
    · have hc : (mvPolyAux_25 s R + mvPolyAux_25 s P').coeff μ
          = (mvPolyAux_25 s R).coeff μ + (mvPolyAux_25 s P').coeff μ := by simp
      rw [addEvalAuxiliary, hc, hREqLeAntisymm μ hμ, subEq_161, coeff_sub, sub_add_cancel]
    · have hE : Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) := by
        have hENNRealEq_10 : (a : ℝ) + 1 ≤ m := by exact_mod_cast ham
        have : ((a : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
        gcongr
        norm_num
      have hDn : Real.exp (80 * (m : ℝ) ^ 2 * Λ) ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) := le_self_pow₀ hD (by omega)
      have hC0Aux : 0 ≤ C := by linarith
      have hECImpl := mul_le_mul_of_nonneg_right (hE.trans hDn) hC0Aux
      calc (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n * (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C)
            + Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C
          ≤ (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C
            + Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by
            have hp : (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n
                * (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C)
                = (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by ring
            linarith
        _ = ((n + 1 : ℕ) : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by
            push_cast; ring
/-- 以 Real.exp (200 * (m : ℝ) ^ 3 * Λ) 为上界。 -/ private theorem expBd8 {m : ℕ} {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    Real.exp (3 * m * Λ) + m * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ) ≤ Real.exp (200 * (m : ℝ) ^ 3 * Λ) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hValueNonneg_23 : 0 ≤ Λ := by linarith
  have hpowA : Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m = Real.exp (80 * (m : ℝ) ^ 3 * Λ) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hAlgebraMapBound_7 : (m : ℝ) ≤ Real.exp (m * Λ) := by
    have := Real.add_one_le_exp (m * Λ)
    nlinarith
  have h2 : (2 : ℝ) ≤ Real.exp (m * Λ) := by
    have := Real.add_one_le_exp (m * Λ)
    nlinarith
  set Y := 80 * (m : ℝ) ^ 3 * Λ + 11 * m * Λ with hY
  clear_value Y
  have hA : Real.exp (3 * m * Λ) ≤ Real.exp Y := by
    rw [hY]; gcongr; nlinarith [pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) 3]
  have hB : (m : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ) ≤ Real.exp Y := by
    rw [hpowA, hY, show 80 * (m : ℝ) ^ 3 * Λ + 11 * m * Λ
      = m * Λ + 80 * (m : ℝ) ^ 3 * Λ + 10 * m * Λ by ring, Real.exp_add, Real.exp_add]
    gcongr
  have hC : Y + m * Λ ≤ 200 * (m : ℝ) ^ 3 * Λ := by
    rw [hY]
    have : 12 * (m : ℝ) ≤ 120 * (m : ℝ) ^ 3 := by nlinarith
    nlinarith
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc Real.exp (3 * m * Λ) + m * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ)
      ≤ 2 * Real.exp Y := by linarith
    _ ≤ Real.exp (m * Λ) * Real.exp Y := by gcongr
    _ = Real.exp (Y + m * Λ) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (200 * (m : ℝ) ^ 3 * Λ) := by gcongr
/-- 用线性估计证明条件 ArithAllDegreesFormCond_23。 -/ theorem expSubEq : ArithAllDegreesFormCond_23 := by
  intro hN hS hNS F _ _ r m s ℓ Λ B hs hB P hP
  obtain ⟨hΛ, -⟩ := oneLeMax hs
  obtain ⟨P₀, hMvPoly_42, hMvPoly_35⟩ := hNS F r m s ℓ Λ B hs hB (mvPolyAux_25 s P) hP
  have hQ : DegreeHouseCond ℓ m (mvPolyAux_25 s (P - P₀)) (Real.exp (10 * m * Λ)) := by
    rw [subEq_161]; exact hMvPoly_42
  have h10Aux : 1 ≤ Real.exp (10 * m * Λ) := Real.one_le_exp (by positivity)
  obtain ⟨R, hREqLeAntisymm, fac189⟩ := mvPolyExp_2 hN hS hs m 0 (zero_add m) (P - P₀) _ h10Aux
    (fun μ hμ => absurd hμ (Nat.not_lt_zero _)) hQ
  refine ⟨P₀ + R, fun μ hμ => ?_, bAux hMvPoly_35 fac189 (by omega) le_rfl ?_⟩
  · have hc : (mvPolyAux_25 s P₀ + mvPolyAux_25 s R).coeff μ
        = (mvPolyAux_25 s P₀).coeff μ + (mvPolyAux_25 s R).coeff μ := by simp
    rw [addEvalAuxiliary, hc, hREqLeAntisymm μ hμ, subEq_161, coeff_sub, add_sub_cancel]
  · linarith [expBd8 (m := m) hΛ]
/-- 由 expSubEq 推出 ArithAllDegreesFormCond_23。 -/ theorem arithmeticAllDegreesForm_23 : ArithAllDegreesFormCond_23 := expSubEq
end Arithmetic.AllDegreesForm
end
end

section -- P.M65762
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明 ℚ v 的线性无关性。 -/ private theorem linearIndependentAux_14 {v w : Fin (finrank ℚ F) → F}
    (h : ∀ i j, Algebra.trace ℚ F (v i * w j) = if i = j then 1 else 0) : LinearIndependent ℚ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have := congrArg (fun x => Algebra.trace ℚ F (x * w j)) hc
  simpa [Finset.sum_mul, map_sum, smul_mul_assoc, h] using this
/-- 改写后证明 v.repr x i = Algebra.trace ℚ F (x * w i)。 -/ private theorem reprEqTrace (v : Basis (Fin (finrank ℚ F)) ℚ F)
    (w : Fin (finrank ℚ F) → F)
    (h : ∀ i j, Algebra.trace ℚ F (v i * w j) = if i = j then 1 else 0)
    (x : F) (i : Fin (finrank ℚ F)) : v.repr x i = Algebra.trace ℚ F (x * w i) := by
  have key : Algebra.trace ℚ F ((∑ j, v.repr x j • v j) * w i) = v.repr x i := by
    simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, h, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [v.sum_repr] at key
  exact key.symm
/-- 用归纳法证明 TraceHouseCond c g。 -/ private theorem unfoldAddSubgroup {ι : Type} (c : ι → 𝓞 F) {S : Set F}
    (hS : ∀ x ∈ S, TraceHouseCond c x) {g : F} (hg : g ∈ AddSubgroup.closure S) : TraceHouseCond c g := by
  unfold TraceHouseCond at hS ⊢
  induction hg using AddSubgroup.closure_induction with
  | mem x hx => exact hS x hx
  | zero =>
    intro i
    exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    intro i
    obtain ⟨m, hm⟩ := hx i
    obtain ⟨n, hn⟩ := hy i
    exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩
  | neg x _ hx =>
    intro i
    obtain ⟨m, hm⟩ := hx i
    exact ⟨-m, by rw [neg_mul, map_neg, hm]; push_cast; ring⟩
/-- 改写后证明 g ∈ AddSubgroup.closure (Set.range v)。 -/ private theorem gMemAddSubgroup_2 (v : Basis (Fin (finrank ℚ F)) ℚ F)
    (w : Fin (finrank ℚ F) → 𝓞 F)
    (h : ∀ i j, Algebra.trace ℚ F (v i * (w j : F)) = if i = j then 1 else 0) {g : F}
    (hg : TraceHouseCond w g) : g ∈ AddSubgroup.closure (Set.range v) := by
  rw [← v.sum_repr g]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  obtain ⟨m, hm⟩ := hg i
  rw [reprEqTrace v (fun j => (w j : F)) h g i, hm, Int.cast_smul_eq_zsmul]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) m
/-- 给出 |((Algebra.trace ℚ F x : ℚ) : ℝ)| 的上界。 -/ private theorem traceLeFinrank (x : F) :
    |((Algebra.trace ℚ F x : ℚ) : ℝ)| ≤ finrank ℚ F * house x := by
  classical
  have h2 : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ σ : F →ₐ[ℚ] ℂ, σ x := by
    rw [← trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ), eq_ratCast]
  calc |((Algebra.trace ℚ F x : ℚ) : ℝ)| = ‖((Algebra.trace ℚ F x : ℚ) : ℂ)‖ := (Complex.norm_ratCast _).symm
    _ = ‖∑ σ : F →ₐ[ℚ] ℂ, σ x‖ := by rw [h2]
    _ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ x‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house x := Finset.sum_le_sum fun σ _ => norm_embedding_le_house x σ.toRingHom
    _ = finrank ℚ F * house x := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]
/-- 利用单调性证明判别式的比较关系。 -/ private theorem discrFinrank (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ)
    (hb : ∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) (hG : 0 ≤ G) :
    |((Algebra.discr ℚ (fun i => (b i : F)) : ℚ) : ℝ)| ≤
      (finrank ℚ F).factorial * (finrank ℚ F * (2 * G) ^ 2) ^ finrank ℚ F := by
  have hentry : ∀ i j, |((Algebra.traceMatrix ℚ (fun i => (b i : F))).map
      (Rat.castHom ℝ) i j)| ≤ finrank ℚ F * (2 * G) ^ 2 := by
    intro i j
    rw [Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply, Rat.coe_castHom]
    refine (traceLeFinrank _).trans ?_
    gcongr
    calc house ((b i : F) * b j) ≤ house (b i : F) * house (b j : F) := house_mul_le _ _
      _ ≤ (2 * G) * (2 * G) := mul_le_mul (hb i) (hb j) (house_nonneg _) (by linarith)
      _ = (2 * G) ^ 2 := (sq _).symm
  have hdetAux := Matrix.det_le (abv := AbsoluteValue.abs) hentry
  rw [Fintype.card_fin, nsmul_eq_mul] at hdetAux
  rw [Algebra.discr_def, ← Rat.coe_castHom, RingHom.map_det]
  exact hdetAux
/-- 分情况证明条件 NumFieldFinrankCond_158。 -/ theorem finrankFinrankPos_10 : NumFieldFinrankCond_158 := by
  classical
  intro F _ _ b G hb
  obtain ⟨logMax_18, b', hSpanGtWithLp, -⟩ := hb
  have hd : 0 < finrank ℚ F := finrank_pos
  have : Nonempty (Fin (finrank ℚ F)) := ⟨⟨0, hd⟩⟩
  have hG : 0 ≤ G := by
    have := logMax_18 ⟨0, hd⟩
    linarith [house_nonneg ((b ⟨0, hd⟩ : 𝓞 F) : F)]
  have hcard : Fintype.card (Fin (finrank ℚ F)) = finrank ℚ F := Fintype.card_fin _
  have hTraceEq_4 : ∀ i j, Algebra.trace ℚ F ((b i : F) * b' j) = if i = j then 1 else 0 := by
    intro i j
    rw [mul_comm, hSpanGtWithLp j i]
    simp [eq_comm]
  let bbA : Basis (Fin (finrank ℚ F)) ℚ F := basisOfLinearIndependentOfCardEqFinrank (linearIndependentAux_14 hSpanGtWithLp) hcard
  let coeffEqSign : Basis (Fin (finrank ℚ F)) ℚ F := basisOfLinearIndependentOfCardEqFinrank (linearIndependentAux_14 hTraceEq_4) hcard
  have hbbImpl : ∀ i, bbA i = b' i := fun i => by simp [bbA]
  have hbf : ⇑coeffEqSign = fun i => (b i : F) := by ext i; simp [coeffEqSign]
  have hTraceEq_10 : ∀ i j, Algebra.trace ℚ F (bbA i * (b j : F)) = if i = j then 1 else 0 := by
    intro i j
    rw [hbbImpl]
    exact hSpanGtWithLp i j
  let rulesImpl : Basis (Fin (finrank ℚ F)) ℚ F := (integralBasis F).reindex ((integralBasis F).indexEquiv bbA)
  let Bd : Basis (Fin (finrank ℚ F)) ℚ F := (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) rulesImpl
  have hBd : ∀ i j, Algebra.trace ℚ F (rulesImpl i * Bd j) = if i = j then 1 else 0 := by
    intro i j
    have := LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate ℚ F) rulesImpl j i
    rw [Algebra.traceForm_apply, mul_comm] at this
    exact this
  have hByEq_329 : ∀ j, TraceHouseCond (id : 𝓞 F → 𝓞 F) (Bd j) := by
    intro j y
    refine ⟨(RingOfIntegers.basis F).repr y (((integralBasis F).indexEquiv bbA).symm j), ?_⟩
    change Algebra.trace ℚ F (Bd j * (y : F)) = _
    rw [mul_comm, ← reprEqTrace rulesImpl Bd hBd]
    simp [rulesImpl]
  set L₁ : AddSubgroup F := AddSubgroup.closure (Set.range Bd) with addSubgroupClosure_2
  set L₂ : AddSubgroup F := AddSubgroup.closure (Set.range bbA) with addSubgroupClosure
  have hmem : ∀ g, TraceHouseCond b g → g ∈ L₂ := fun g hg =>
    gMemAddSubgroup_2 bbA b hTraceEq_10 hg
  have hinAux : ∀ g ∈ L₂, TraceHouseCond b g := fun g hg => unfoldAddSubgroup b (by
    rintro _ ⟨i, rfl⟩ j
    exact ⟨if i = j then 1 else 0, by rw [hTraceEq_10]; split_ifs <;> simp⟩) hg
  have hToMatrix : ∀ g ∈ L₁, TraceHouseCond (id : 𝓞 F → 𝓞 F) g := fun g hg =>
    unfoldAddSubgroup id (by rintro _ ⟨j, rfl⟩; exact hByEq_329 j) hg
  have hL : L₁ ≤ L₂ := (AddSubgroup.closure_le _).2 (by
    rintro _ ⟨j, rfl⟩
    exact hmem _ fun i => hByEq_329 j (b i))
  have hidx := AddSubgroup.relIndex_eq_abs_det L₁ L₂ hL Bd bbA rfl rfl
  have hA : Matrix.mulVec ((bbA.toMatrix Bd).map (algebraMap ℚ F)) ⇑rulesImpl = fun i => (b i : F) := by
    funext i
    conv_rhs => rw [← rulesImpl.sum_repr (b i : F)]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Basis.toMatrix_apply, Algebra.smul_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [reprEqTrace bbA (fun j => (b j : F)) hTraceEq_10, reprEqTrace rulesImpl Bd hBd, mul_comm (Bd k)]
  have hdisc : Algebra.discr ℚ (fun i => (b i : F)) = (bbA.toMatrix Bd).det ^ 2 * (discr F : ℚ) := by
    rw [← hA, Algebra.discr_of_matrix_mulVec, coe_discr, Basis.coe_reindex, Algebra.discr_reindex]
  have hNeA : Algebra.discr ℚ (fun i => (b i : F)) ≠ 0 := by
    rw [← hbf]
    exact Algebra.discr_not_zero_of_basis ℚ coeffEqSign
  have hD : (bbA.toMatrix Bd).det ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_mul] at hdisc
    exact hNeA hdisc
  have hD' : |((bbA.toMatrix Bd).det : ℝ)| ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have h2 := discrFinrank b G logMax_18 hG
    rw [hdisc, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow] at h2
    have h3 : |((bbA.toMatrix Bd).det : ℝ)| ^ 2 ≤ ((2 * finrank ℚ F * G) ^ finrank ℚ F) ^ 2 := by
      have hf : ((finrank ℚ F).factorial : ℝ) ≤ (finrank ℚ F : ℝ) ^ finrank ℚ F := by
        exact_mod_cast Nat.factorial_le_pow _
      calc |((bbA.toMatrix Bd).det : ℝ)| ^ 2
          ≤ |((bbA.toMatrix Bd).det : ℝ)| ^ 2 * |(discr F : ℝ)| := le_mul_of_one_le_right (by positivity) h1
        _ ≤ (finrank ℚ F).factorial * (finrank ℚ F * (2 * G) ^ 2) ^ finrank ℚ F := h2
        _ ≤ (finrank ℚ F : ℝ) ^ finrank ℚ F * (finrank ℚ F * (2 * G) ^ 2) ^ finrank ℚ F := mul_le_mul_of_nonneg_right hf (by positivity)
        _ = ((finrank ℚ F * (2 * G)) ^ finrank ℚ F) ^ 2 := by
            generalize 2 * G = a
            ring
        _ = ((2 * finrank ℚ F * G) ^ finrank ℚ F) ^ 2 := by ring_nf
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 h3
  have hrel : L₁.relIndex L₂ ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, eq_comm, abs_eq_zero, Basis.det_apply] at hidx
    exact hD hidx
  have : Finite (↥L₂ ⧸ L₁.addSubgroupOf L₂) := Nat.finite_of_card_ne_zero hrel
  let _ : Fintype (↥L₂ ⧸ L₁.addSubgroupOf L₂) := Fintype.ofFinite _
  refine ⟨Finset.univ.image
    (fun q : ↥L₂ ⧸ L₁.addSubgroupOf L₂ => ((Quotient.out q : ↥L₂) : F)), ?_, ?_, ?_⟩
  · have h1 : (Finset.univ.image
        (fun q : ↥L₂ ⧸ L₁.addSubgroupOf L₂ => ((Quotient.out q : ↥L₂) : F))).card ≤ L₁.relIndex L₂ :=
      Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_eq_nat_card]; rfl)
    have h2 : (L₁.relIndex L₂ : ℝ) = |((bbA.toMatrix Bd).det : ℝ)| := by
      rw [← Basis.det_apply, ← Rat.cast_abs, ← hidx, Rat.cast_natCast]
    calc _ ≤ (L₁.relIndex L₂ : ℝ) := by exact_mod_cast h1
      _ = |((bbA.toMatrix Bd).det : ℝ)| := h2
      _ ≤ _ := hD'
  · intro t ht
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ht
    exact hinAux _ (Quotient.out q).2
  · intro g hg
    set q : ↥L₂ ⧸ L₁.addSubgroupOf L₂ := QuotientAddGroup.mk ⟨g, hmem g hg⟩
    refine ⟨((Quotient.out q : ↥L₂) : F), Finset.mem_image_of_mem _ (Finset.mem_univ q), ?_⟩
    have hq : (QuotientAddGroup.mk (Quotient.out q) : ↥L₂ ⧸ L₁.addSubgroupOf L₂) = QuotientAddGroup.mk ⟨g, hmem g hg⟩ := QuotientAddGroup.out_eq' q
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hq
    apply hToMatrix
    convert hq using 1
    push_cast
    abel
end Arithmetic.AllDegreesForm
end
end

section -- P.M62017
namespace Arithmetic.AllDegreesForm
open Polynomial
/-- 由双向不等式得到 A[X], Ideal.span (Set.range g) = N。 -/ private theorem idealEqN {A : Type} [CommRing A] [IsJacobsonRing A] {n : ℕ}
    (h : ∀ M : Ideal A, M.IsMaximal → ∃ g : Fin (n + 1) → A, Ideal.span (Set.range g) = M)
    (N : Ideal A[X]) (hN : N.IsMaximal) : ∃ g : Fin (n + 2) → A[X], Ideal.span (Set.range g) = N := by
  have hM : (N.comap (C : A →+* A[X])).IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing N
  obtain ⟨g, hg⟩ := h _ hM
  let _ : Field (A ⧸ N.comap (C : A →+* A[X])) := Ideal.Quotient.field _
  let φ : A[X] →+* (A ⧸ N.comap (C : A →+* A[X]))[X] := mapRingHom (Ideal.Quotient.mk _)
  have hφ : Function.Surjective φ := map_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨q, hq⟩ := (IsPrincipalIdealRing.principal (N.map φ)).principal
  obtain ⟨f, rfl⟩ := hφ q
  have hkerAux : RingHom.ker φ ≤ Ideal.span (Set.range (C ∘ g)) := by
    intro x hx
    rw [Set.range_comp, ← Ideal.map_span, hg]
    refine Ideal.mem_map_C_iff.2 fun k => ?_
    rw [RingHom.mem_ker] at hx
    have hk := congrArg (fun y => y.coeff k) hx
    simpa [φ, Ideal.Quotient.eq_zero_iff_mem] using hk
  have hCNImpl : Ideal.span (Set.range (C ∘ g)) ≤ N := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : g i ∈ N.comap (C : A →+* A[X]) := hg ▸ Ideal.subset_span ⟨i, rfl⟩
    exact hi
  have hfN : f ∈ N := by
    have hf : φ f ∈ N.map φ := by rw [hq]; exact Submodule.mem_span_singleton_self _
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ hφ] at hf
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
    exact N.add_mem hy (hCNImpl (hkerAux hz))
  refine ⟨Fin.cons f (C ∘ g), ?_⟩
  rw [Fin.range_cons, Ideal.span_insert]
  apply le_antisymm
  · refine sup_le ?_ hCNImpl
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hfN
  · intro x hx
    have sumSubtypeAddSumSubtype_2 : φ x ∈ N.map φ := Ideal.mem_map_of_mem φ hx
    rw [hq] at sumSubtypeAddSumSubtype_2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 sumSubtypeAddSumSubtype_2
    obtain ⟨c', rfl⟩ := hφ c
    have hdiff : x - c' * f ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sub, map_mul, ← smul_eq_mul, hc, sub_self]
    rw [show x = c' * f + (x - c' * f) by ring]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f))
      (hkerAux hdiff)
/-- 分情况证明 IsJacobsonRing ℤ。 -/ private theorem isJacobsonRingAux : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.2 fun P hP => ?_
  by_cases h : P = ⊥
  · subst h
    refine le_antisymm (fun x hx => ?_) bot_le
    have hu := Ideal.mem_jacobson_bot.1 hx x
    rw [Ideal.mem_bot]
    rcases Int.isUnit_iff.1 hu with h1 | h1 <;> nlinarith
  · have : P.IsMaximal := IsPrime.to_maximal_ideal h
    exact Ideal.jacobson_eq_self_of_isMaximal
/-- 用归纳法证明与多元多项式有关的存在性结论。 -/ private theorem mvPolyEqM (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ))
    (hM : M.IsMaximal) : ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range g) = M := by
  induction r with
  | zero =>
    have : IsPrincipalIdealRing (MvPolynomial (Fin 0) ℤ) := IsPrincipalIdealRing.of_surjective (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 0) ℤ)
        (MvPolynomial.C_surjective (Fin 0))
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal M).principal
    exact ⟨fun _ => a, by rw [Set.range_const, ha]⟩
  | succ n ih =>
    have := isJacobsonRingAux
    let e := (MvPolynomial.finSuccEquiv ℤ n).toRingEquiv
    have hN : (M.comap e.symm).IsMaximal := Ideal.comap_isMaximal_of_surjective _ e.symm.surjective
    obtain ⟨g, hg⟩ := idealEqN ih _ hN
    refine ⟨fun i => e.symm (g i), ?_⟩
    rw [show Set.range (fun i => e.symm (g i)) = e.symm '' Set.range g from Set.range_comp _ _,
      ← Ideal.map_span, hg, Ideal.map_comap_of_surjective _ e.symm.surjective]
/-- 由 r 推出 IdealMvPolyCond_19。 -/ theorem arithmeticAllDegreesForm_26 : IdealMvPolyCond_19 :=
  fun r M _ hM _ _ => mvPolyEqM r M hM
end Arithmetic.AllDegreesForm
end

section -- P.M15296
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding Finset
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 各无穷位处的绝对值有共同上界时，典范嵌入的上确界范数也有此界。 -/ private lemma houseLeB (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  change ‖canonicalEmbedding F x‖ ≤ B
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _
/-- 将所有复嵌入按无穷位分组，得到按实、复重数加权的迹公式。 -/ private lemma traceEqInfinitePlace (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ w : InfinitePlace F, (mult w : ℝ) * (w.embedding x).re := by
  classical
  have h := congr_arg Complex.re (trace_eq_sum_embeddings (E := ℂ) (K := ℚ) (L := F) (x := x))
  rw [eq_ratCast, Complex.ratCast_re] at h
  rw [h, Complex.re_sum, ← Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun f => (f x).re)
      (fun φ => (φ x).re) fun _ => by simp [RingHom.equivRatAlgHom_apply]]
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ => (φ x).re)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have key : ∀ φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset (F →+* ℂ)), (φ x).re = (w.embedding x).re := by
    intro φ hφ
    rw [← (Finset.mem_filter.mp hφ).2]
    rcases embedding_mk_eq φ with h | h <;> rw [h]
    simp [NumberField.ComplexEmbedding.conjugate_coe_eq]
  rw [Finset.sum_congr rfl key, Finset.sum_const, card_filter_mk_eq, nsmul_eq_mul]
omit [NumberField F] in
/-- 实位对应的嵌入取值的虚部为零。 -/ private lemma embeddingEqZero_2 {w : InfinitePlace F} (hw : IsReal w) (x : F) :
    (w.embedding x).im = 0 := by
  rw [← embedding_of_isReal_apply hw x, Complex.ofReal_im]
open Classical in
/-- 实位取一个实方向，复位取实、虚两个方向，组成混合嵌入空间的坐标向量。 -/ private def arithmeticAllDegreesForm_44 (k : Σ w : InfinitePlace F, Fin (mult w)) (v : InfinitePlace F) : ℂ :=
  if v = k.1 then (if (k.2 : ℕ) = 0 then 1 else Complex.I) else 0
/-- 将迹分成坐标主项和逼近误差。误差不超过主尺度的四分之三，故迹的绝对值之和控制各无穷位的加权和。 -/ private lemma infinitePlaceLeTrace (b : (Σ w : InfinitePlace F, Fin (mult w)) → F) {G : ℝ} (hG : 0 < G)
    (hErrBd : ∀ v : InfinitePlace F, ∑ k, ‖v.embedding (b k) - G * arithmeticAllDegreesForm_44 k v‖ ≤ 3 / 4 * G) (x : F) :
    G / 4 * ∑ w : InfinitePlace F, (mult w : ℝ) * w x ≤ ∑ k, |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| := by
  set S := ∑ w : InfinitePlace F, (mult w : ℝ) * w x with hSdef
  set M : (Σ w : InfinitePlace F, Fin (mult w)) → ℝ := fun k => (mult k.1 : ℝ) * (k.1.embedding x * arithmeticAllDegreesForm_44 k k.1).re with hMdefA
  set R : (Σ w : InfinitePlace F, Fin (mult w)) → ℝ := fun k => ∑ v, (mult v : ℝ) *
    (v.embedding x * (v.embedding (b k) - G * arithmeticAllDegreesForm_44 k v)).re with hSmEqMaxSm
  have htrAux : ∀ k, ((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ) = G * M k + R k := by
    intro k
    rw [traceEqInfinitePlace]
    have hGLeMul : G * M k = ∑ v, (mult v : ℝ) * (v.embedding x * (G * arithmeticAllDegreesForm_44 k v)).re := by
      rw [Finset.sum_eq_single k.1]
      · simp only [hMdefA]
        rw [mul_left_comm _ (G : ℂ), Complex.re_ofReal_mul]; ring
      · intro v _ hvAux; simp [arithmeticAllDegreesForm_44, hvAux]
      · simp
    rw [hGLeMul, hSmEqMaxSm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, show v.embedding x * v.embedding (b k) = v.embedding x * (G * arithmeticAllDegreesForm_44 k v) +
      v.embedding x * (v.embedding (b k) - G * arithmeticAllDegreesForm_44 k v) by ring, Complex.add_re]
    ring
  have hmainA : S ≤ ∑ k, |M k| := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun w _ => ?_
    have hM : ∀ t : Fin (mult w), |M ⟨w, t⟩| = (fun n : ℕ => |(mult w : ℝ) * (w.embedding x * (if n = 0 then 1 else Complex.I)).re|) t := fun t => by
      simp only [hMdefA, arithmeticAllDegreesForm_44, ite_true]
    rw [Finset.sum_congr rfl fun t _ => hM t, Fin.sum_univ_eq_sum_range (fun n : ℕ =>
        |(mult w : ℝ) * (w.embedding x * (if n = 0 then 1 else Complex.I)).re|) (mult w),
      ← norm_embedding_eq]
    by_cases hw : IsReal w
    · have hm : mult w = 1 := mult_isReal ⟨w, hw⟩
      rw [hm]
      simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, mul_one, Nat.cast_one, one_mul]
      exact le_of_eq (Complex.abs_re_eq_norm.2 (embeddingEqZero_2 hw x)).symm
    · have hm : mult w = 2 := mult_isComplex ⟨w, not_isReal_iff_isComplex.mp hw⟩
      rw [hm]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ↓reduceIte, mul_one,
        one_ne_zero, zero_add, Complex.mul_I_re, Nat.cast_ofNat, abs_mul, abs_neg]
      have := Complex.norm_le_abs_re_add_abs_im (w.embedding x)
      norm_num
      linarith
  have hR : ∀ k, |R k| ≤ ∑ v, (mult v : ℝ) * (v x * ‖v.embedding (b k) - G * arithmeticAllDegreesForm_44 k v‖) := by
    intro k
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul, Nat.abs_cast, ← norm_embedding_eq v x, ← norm_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)
  have hErrLePow : ∑ k, |R k| ≤ 3 / 4 * G * S := by
    refine (Finset.sum_le_sum fun k _ => hR k).trans ?_
    rw [Finset.sum_comm, hSdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    simp_rw [← mul_assoc, ← Finset.mul_sum]
    have h0 : (0 : ℝ) ≤ (mult v : ℝ) * v x := by positivity
    calc (mult v : ℝ) * v x * ∑ k, ‖v.embedding (b k) - G * arithmeticAllDegreesForm_44 k v‖
        ≤ (mult v : ℝ) * v x * (3 / 4 * G) := mul_le_mul_of_nonneg_left (hErrBd v) h0
      _ = 3 / 4 * G * (mult v : ℝ) * v x := by ring
  have hk : ∀ k, G * |M k| - |R k| ≤ |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| := by
    intro k
    rw [htrAux, ← abs_of_pos hG, ← abs_mul, abs_of_pos hG]
    have := abs_sub (G * M k + R k) (R k)
    rw [add_sub_cancel_right] at this
    linarith
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc G / 4 * S = G * S - 3 / 4 * G * S := by ring
    _ ≤ G * ∑ k, |M k| - ∑ k, |R k| := by
        have := mul_le_mul_of_nonneg_left hmainA hG.le
        linarith
    _ = ∑ k, (G * |M k| - |R k|) := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun k _ => hk k
/-- 每个无穷位的重数至少为一，故加权和控制所有共轭绝对值的最大值。 -/ private lemma houseLeInfinitePlace (x : F) : house x ≤ ∑ w : InfinitePlace F, (mult w : ℝ) * w x :=
  houseLeB x (Finset.sum_nonneg fun w _ => by positivity) fun w =>
    calc w x ≤ (mult w : ℝ) * w x := le_mul_of_one_le_left (apply_nonneg w x) one_le_mult
      _ ≤ _ := Finset.single_le_sum (f := fun w => (mult w : ℝ) * w x)
          (fun w _ => by positivity) (Finset.mem_univ w)
/-- 迹的下界给出坐标映射的单射性。由维数相等得到同构，将标准基逆映回去即可控制迹对偶基。 -/ private lemma finrankToFunGt (b : (Σ w : InfinitePlace F, Fin (mult w)) → 𝓞 F) {G : ℝ}
    (hG : 0 < G) (logMax_18 : ∀ k, house ((b k : 𝓞 F) : F) ≤ 2 * G)
    (hErrBd : ∀ v : InfinitePlace F, ∑ k, ‖v.embedding (b k : F) - G * arithmeticAllDegreesForm_44 k v‖ ≤ 3 / 4 * G)
    (κ : Fin (finrank ℚ F) ≃ (Σ w : InfinitePlace F, Fin (mult w))) : HouseFinrankCond_2 (fun i => b (κ i)) G := by
  refine ⟨fun i => logMax_18 _, ?_⟩
  have hlowAux := infinitePlaceLeTrace (fun k => (b k : F)) hG hErrBd
  let Φ : F →ₗ[ℚ] (Fin (finrank ℚ F) → ℚ) :=
    { toFun := fun x i => Algebra.trace ℚ F (x * b (κ i))
      map_add' := fun x y => by ext i; simp [add_mul]
      map_smul' := fun c x => by ext i; simp }
  have hsum : ∀ x : F, ∑ k, |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| = ∑ i, |((Φ x i : ℚ) : ℝ)| := fun x =>
    (Fintype.sum_equiv κ _ _ fun i => rfl).symm
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 := hlowAux x
    rw [hsum, hx] at h0
    simp only [Pi.zero_apply, Rat.cast_zero, abs_zero, Finset.sum_const_zero] at h0
    have hS : ∑ w : InfinitePlace F, (mult w : ℝ) * w x ≤ 0 := by
      by_contra hneg
      have : 0 < G / 4 * ∑ w : InfinitePlace F, (mult w : ℝ) * w x := by
        have := not_le.1 hneg; positivity
      linarith
    obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    have hw : InfinitePlace.mk φ x ≤ 0 := (le_mul_of_one_le_left (apply_nonneg _ x) one_le_mult).trans
        ((Finset.single_le_sum (f := fun w => (mult w : ℝ) * w x) (fun w _ => by positivity)
          (Finset.mem_univ (InfinitePlace.mk φ))).trans hS)
    rw [InfinitePlace.apply] at hw
    exact (map_eq_zero φ).1 (norm_le_zero_iff.1 hw)
  have hdim : finrank ℚ F = finrank ℚ (Fin (finrank ℚ F) → ℚ) := by simp
  let e := LinearMap.linearEquivOfInjective Φ hinj hdim
  have he : ∀ y, Φ (e.symm y) = y := fun y => e.apply_symm_apply y
  refine ⟨fun i => e.symm (Pi.single i 1), fun i j => ?_, fun i => ?_⟩
  · have := congr_fun (he (Pi.single i 1)) j
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this, Pi.single_apply]
    simp [eq_comm]
  · have h := hlowAux (e.symm (Pi.single i 1))
    rw [hsum, he] at h
    have h1 : ∑ j, |(((Pi.single i (1 : ℚ) : Fin (finrank ℚ F) → ℚ) j : ℚ) : ℝ)| = 1 := by
      simp only [Pi.single_apply, apply_ite (fun q : ℚ => |(q : ℝ)|), Rat.cast_one, abs_one,
        Rat.cast_zero, abs_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1] at h
    calc house (e.symm (Pi.single i 1)) * G ≤ (∑ w : InfinitePlace F, (mult w : ℝ) * w (e.symm (Pi.single i 1))) * G :=
          mul_le_mul_of_nonneg_right (houseLeInfinitePlace _) hG.le
      _ ≤ 4 := by nlinarith
/-- 在 Δ 生成的主分式理想中逼近给定的实、复坐标，所得代数整数是 Δ 的倍数。 -/ private lemma infinitePlaceLeFinrankExp (Δ : 𝓞 F) (hΔ : Δ ≠ 0) (τ : InfinitePlace F → ℂ)
    (hτ : ∀ w, IsReal w → (τ w).im = 0) : ∃ a : 𝓞 F, Δ ∣ a ∧ ∀ w : InfinitePlace F, ‖w.embedding (a : F) - τ w‖ ≤ finrankExp F * house (Δ : F) := by
  have hAlgebraMapEq_24 : (Δ : F) ≠ 0 := by exact_mod_cast hΔ
  have hh : 0 < house (Δ : F) := lt_of_lt_of_le one_pos (one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe Δ) hAlgebraMapEq_24)
  have hI : FractionalIdeal.spanSingleton (𝓞 F)⁰ (Δ : F) ≠ 0 := fun h => hAlgebraMapEq_24 (FractionalIdeal.spanSingleton_eq_zero_iff.mp h)
  have hnorm : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (Δ : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, (fun _ => house (Δ : F)) w ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton, ← prod_eq_abs_norm]
    gcongr with w
    rw [← norm_embedding_eq]
    exact norm_embedding_le_house _ _
  obtain ⟨u, hu, aevalAux_80⟩ := hnormUnits F _ (fun _ => house (Δ : F)) hI (fun _ => hh) hnorm
    (((fun w => (τ w.1).re), fun w => τ w.1) : mixedSpace F)
  obtain ⟨z, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).1 hu
  have e : z • (Δ : F) = ((z * Δ : 𝓞 F) : F) := by
    rw [Algebra.smul_def]; push_cast; rfl
  refine ⟨z * Δ, dvd_mul_left Δ z, fun w => ?_⟩
  have h := aevalAux_80 w
  rw [e] at h
  -- 按条件 hw 是否成立分支。
  by_cases hw : IsReal w
  · rw [normAtPlace_apply_of_isReal hw] at h
    have e1 : τ w = ((τ w).re : ℂ) := Complex.ext (by simp) (by simp [hτ w hw])
    rw [e1, ← embedding_of_isReal_apply hw, ← Complex.ofReal_sub, Complex.norm_real, norm_sub_rev]
    simpa [mixedEmbedding_apply_isReal] using h
  · have hc := not_isReal_iff_isComplex.mp hw
    rw [normAtPlace_apply_of_isComplex hc] at h
    rw [norm_sub_rev]
    simpa [mixedEmbedding_apply_isComplex] using h
/-- 对每个坐标方向应用理想逼近。将误差按域次数求和后，得到可整除且对偶大小受控的标架。 -/ theorem finrankFinrankPos_18 : NumFieldFinrankCond_75 := by
  intro F _ _ Δ G hΔ hG
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hAlgebraMapEq_24 : (Δ : F) ≠ 0 := by exact_mod_cast hΔ
  have hh : 1 ≤ house (Δ : F) := one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe Δ) hAlgebraMapEq_24
  have hμ : 0 < finrankExp F := by unfold finrankExp; positivity
  set ε := finrankExp F * house (Δ : F) with univErase_21
  have hε0 : 0 < ε := by positivity
  have hε : 16 * finrank ℚ F * ε ≤ G := by rw [univErase_21, ← mul_assoc]; exact hG
  have hG0Aux : 0 < G := lt_of_lt_of_le (by positivity) hε
  have hex : ∀ k : (Σ w : InfinitePlace F, Fin (mult w)), ∃ a : 𝓞 F, Δ ∣ a ∧
      ∀ v : InfinitePlace F, ‖v.embedding (a : F) - (G : ℂ) * arithmeticAllDegreesForm_44 k v‖ ≤ ε := by
    intro k
    refine infinitePlaceLeFinrankExp Δ hΔ (fun v => (G : ℂ) * arithmeticAllDegreesForm_44 k v) fun w hw => ?_
    unfold arithmeticAllDegreesForm_44
    split_ifs with h1 h2
    · simp
    · exfalso
      have hm : mult k.1 = 1 := by rw [← h1]; exact mult_isReal ⟨w, hw⟩
      have hk := k.2.isLt
      omega
    · simp
  choose b hb valuationAlgebraMap_5 using hex
  have hcard : Fintype.card (Σ w : InfinitePlace F, Fin (mult w)) = finrank ℚ F := by
    simp [Fintype.card_sigma, sum_mult_eq]
  let κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => b (κ i), finrankToFunGt b hG0Aux (fun k => ?_) (fun v => ?_) κ, fun i => hb _⟩
  · refine houseLeB _ (by positivity) fun v => ?_
    rw [← norm_embedding_eq]
    have h1 := valuationAlgebraMap_5 k v
    have h2 : ‖arithmeticAllDegreesForm_44 k v‖ ≤ 1 := by unfold arithmeticAllDegreesForm_44; split_ifs <;> simp
    have h3 := norm_sub_norm_le (v.embedding (b k : F)) ((G : ℂ) * arithmeticAllDegreesForm_44 k v)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hG0Aux.le] at h3
    have h4 : ε ≤ G := by nlinarith
    nlinarith
  · calc ∑ k, ‖v.embedding (b k : F) - (G : ℂ) * arithmeticAllDegreesForm_44 k v‖
        ≤ ∑ _k : (Σ w : InfinitePlace F, Fin (mult w)), ε := Finset.sum_le_sum fun k _ => valuationAlgebraMap_5 k v
      _ = finrank ℚ F * ε := by rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      _ ≤ 3 / 4 * G := by nlinarith
end Arithmetic.AllDegreesForm
end
end

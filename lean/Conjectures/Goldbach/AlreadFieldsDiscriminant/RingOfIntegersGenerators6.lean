import Conjectures.Goldbach.AlreadFieldsDiscriminant.RingOfIntegersGenerators
import Conjectures.Goldbach.AlreadFieldsDiscriminant.RingOfIntegersGenerators2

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

/- P.M38549 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial IdealsHouseEqSup
/-- 用反证法证明该结论。 -/
theorem eqZeroOrPosLow : ArithAllDegreesFormCond_50 := by
  intro hPolyMembership F _ _ r m s i₁ i₂ ℓ β A N h12 hℓ hβ hA
  obtain ⟨x, hx, hx12, hxh⟩ := hPolyMembership F r m s i₁ i₂ ℓ β A N h12 hℓ hβ hA
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hL0Aux : low F r 0 = ⊤ := by simp [low]
    refine ⟨0, ⟨by simp [hL0Aux], by simp [hL0Aux], fun i _ => by simp [hL0Aux]⟩, ?_, ?_, fun i _ => ?_⟩ <;>
      simp only [Pi.zero_apply, supportHouseEqZero] <;> positivity
  have hr : 1 ≤ r := by have := i₁.isLt; omega
  obtain ⟨a, hai⟩ : ∃ a : Fin r → F, ∀ j, a j = ((N.a j : 𝓞 F) : F) := ⟨_, fun j => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Fin r → MvPolynomial (Fin r) F,
      ∀ i, H i = map (algebraMap (𝓞 F) F) (N.h i) := ⟨_, fun i => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Ideal (MvPolynomial (Fin r) F), I = Ideal.span (N.suppIdeal '' {i₁}ᶜ) :=
    ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Ideal (MvPolynomial (Fin r) F), L = low F r m := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin r → MvPolynomial (Fin r) F,
      ∀ j, δ j = X j - C (a j) * X i₁ - x j := ⟨_, fun j => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin r → Fin r → MvPolynomial (Fin r) F,
      ∀ i j, e i j = aeval x (pderiv j (H i)) := ⟨_, fun i j => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin r → MvPolynomial (Fin r) F,
      ∀ j, k j = X j - x j - C (a j) * x i₁ := ⟨_, fun j => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : MvPolynomial (Fin r) F, w = X i₁ - x i₁ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin r → MvPolynomial (Fin r) F,
      ∀ i, T i = δ i + ∑ j, e i j * δ j := ⟨_, fun i => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin r → MvPolynomial (Fin r) F,
      ∀ i, S i = C (a i) + ∑ j, e i j * C (a j) := ⟨_, fun i => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : MvPolynomial (Fin r) F, ε = ∑ j, e i₂ j * C (a j * (a i₂)⁻¹) :=
    ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : MvPolynomial (Fin r) F,
      u = C (a i₂)⁻¹ * ∑ n ∈ Finset.range m, (-ε) ^ n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin r → MvPolynomial (Fin r) F, ∀ i, q i = S i * u := ⟨_, fun i => rfl⟩
  have matrixAux_954 : ∀ i, N.suppIdeal i = (X i - C (a i) * X i₁) +
      aeval (fun j => X j - C (a j) * X i₁) (H i) := by
    intro i; rw [elimE2 N i, hH i]; simp only [hai]
  have hByEq_23 : ∀ j, δ j ∈ I ⊔ L := by
    intro j; rw [hδ j, hI, hL, hai]; exact (hx j).2.2
  have hk2Aux : k i₂ = 0 := by
    rw [hk i₂, hai]; linear_combination (-1 : MvPolynomial (Fin r) F) * hx12
  have hcomapAux_2 : ∀ j, δ j = k j - C (a j) * w := by
    intro j; rw [hδ j, hk j, hw]; ring
  have exp149 : H i₁ = 0 := by rw [hH i₁, N.first.2, map_zero]
  have hptAux : (fun j => X j - C (a j) * X i₁) = x + δ := by
    funext j; rw [Pi.add_apply, hδ j]; ring
  have hGT : ∀ i, i ≠ i₁ → N.suppIdeal i - T i ∈ I ^ 2 ⊔ L := by
    intro i hi
    have h1 : x i + aeval x (H i) ∈ L := by rw [hL, hH i]; exact hxh i hi
    have h2 : aeval (x + δ) (H i) - aeval x (H i) - ∑ j, e i j * δ j ∈
        Ideal.span (Set.range δ) ^ 2 := by
      simp only [he]; exact aevalMemIdeal_2 (H i) x δ
    have h3 : Ideal.span (Set.range δ) ^ 2 ≤ I ^ 2 ⊔ L :=
      (Ideal.pow_right_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr hByEq_23)) 2).trans
        (powBoundAux_250 I L)
    have h4 : N.suppIdeal i - T i = (x i + aeval x (H i)) +
        (aeval (x + δ) (H i) - aeval x (H i) - ∑ j, e i j * δ j) := by
      rw [matrixAux_954 i, hptAux, hT i, hδ i]; ring
    rw [h4]
    exact Ideal.add_mem _ (Ideal.mem_sup_right h1) (h3 h2)
  have hAddLeX : ∀ j, x j ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) :=
    fun j => idealSpan_13 _ (hx j).2.1
  have hH2 : ∀ i (μ : Fin r →₀ ℕ), μ.degree < 2 → (H i).coeff μ = 0 := by
    intro i μ hμ; rw [hH i, coeff_map, (N.hTotalDegreeLtM i).1 μ hμ]; simp
  have hCoeffEqZero : ∀ i (μ : Fin r →₀ ℕ), m ≤ μ.degree → (H i).coeff μ = 0 := by
    intro i μ hμ
    rw [hH i, coeff_map]
    by_contra hNeA
    have hmem : μ ∈ (N.h i).support := mem_support_iff.mpr (fun h0 => hNeA (by rw [h0, map_zero]))
    have h5 := le_totalDegree hmem
    have h6Aux := (N.hTotalDegreeLtM i).2
    have h7 : μ.degree = μ.sum fun _ e => e := rfl
    omega
  have hHc : ∀ i μ, house ((H i).coeff μ) ≤ Real.exp β := by
    intro i μ; rw [hH i, coeff_map]; exact N.h_le i μ
  have heX : ∀ i j, e i j ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) := by
    intro i j; rw [he i j]; exact aevalIdeal x hAddLeX _ (pderivIdeal _ (hH2 i) j)
  have hMvPolyEqBy_3 : ε ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) := by
    rw [hε]; exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (heX i₂ j)
  have hPowEq_32 : (-ε) ^ m ∈ L := by
    rw [hL]; exact Ideal.pow_mem_pow (neg_mem hMvPolyEqBy_3) m
  have ha2Aux : a i₂ ≠ 0 := by
    rw [hai]; exact zNeZero _ (Real.exp A) (Real.exp_pos A) fun w => (N.hExpBound_3 w).1
  have hS2 : S i₂ = C (a i₂) * (1 + ε) := by
    rw [hS i₂, hε, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← C_mul]
    congr 2
    rw [mul_left_comm, mul_inv_cancel₀ ha2Aux, mul_one]
  have factAux_2 : S i₂ * u = 1 - (-ε) ^ m := by
    rw [hS2, hu]
    have hC : C (a i₂) * C (a i₂)⁻¹ = (1 : MvPolynomial (Fin r) F) := by
      rw [← C_mul, mul_inv_cancel₀ ha2Aux, C_1]
    have hg := geom_sum_mul (-ε) m
    linear_combination ((1 + ε) * ∑ n ∈ Finset.range m, (-ε) ^ n) * hC - hg
  have ncardAux_5 : ∀ i, T i = k i + ∑ j, e i j * k j - S i * w := by
    intro i
    have hsum : ∑ j, e i j * δ j = ∑ j, e i j * k j - (∑ j, e i j * C (a j)) * w := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hcomapAux_2 j]; ring
    rw [hT i, hsum, hS i, hcomapAux_2 i]; ring
  have hsum2 : ∀ i, ∑ j, (e i j - q i * e i₂ j) * k j =
      ∑ j, e i j * k j - q i * ∑ j, e i₂ j * k j := by
    intro i; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨Γ, hOneBound_42, hAddEqAddBound_2, hΓ⟩ : ∃ Γ : Fin r → MvPolynomial (Fin r) F, Γ i₁ = x i₁ ∧ Γ i₂ = T i₂ ∧
      ∀ i, i ≠ i₁ → i ≠ i₂ → Γ i = k i + ∑ j, (e i j - q i * e i₂ j) * k j :=
    ⟨fun i => if i = i₁ then x i₁ else if i = i₂ then T i₂ else
      k i + ∑ j, (e i j - q i * e i₂ j) * k j, by simp, by simp [h12.symm],
      fun i h1 h2 => by simp [h1, h2]⟩
  have hJA : I ^ 2 ⊔ L ≤ I ^ 2 ⊔ Ideal.span {N.suppIdeal i₂} ⊔ L :=
    sup_le (le_sup_left.trans le_sup_left) le_sup_right
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * Real.exp (ℓ - A) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (m : ℝ) ^ (r + 1) * Real.exp β * t := ⟨_, rfl⟩
  obtain ⟨ht1Aux, hEMembership_3, hBGtEq, hRStrictBound_2, hSubringMembership_2, frameAux_4, hFrameExpBound⟩ := expBound_51 m r ℓ β A hm hr hℓ hβ hA
  rw [← ht] at ht1Aux hEMembership_3 hBGtEq hRStrictBound_2
  rw [← hρ] at hRStrictBound_2
  have ht0Aux : 0 ≤ t := by rw [ht]; positivity
  have kAux : 0 ≤ ρ := by rw [hρ]; positivity
  have hE0 : 0 ≤ Real.exp ℓ := (Real.exp_pos ℓ).le
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hIntegrableGtMul_2 : Real.exp A * Real.exp (-A) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have isInt181 : Real.exp A * t = 2 * Real.exp ℓ := by
    rw [ht, mul_left_comm, ← Real.exp_add, add_sub_cancel]
  have hxn : ∀ j, supportHouse_3 ℓ (x j) ≤ t := fun j => by rw [ht]; exact (hx j).1
  have isPrimeMemOrMem : ∀ j, house (a j) ≤ 3 * Real.exp A := by
    intro j
    by_cases hj : j = i₂
    · rw [hj, hai]; exact houseLeR _ _ fun w => (N.hExpBound_3 w).2
    · rw [hai]; exact (N.leSupMemUnivLe j hj).trans (by linarith [Real.exp_pos A])
  have hHouseEq_4 : ∀ j, j ≠ i₂ → house (a j) ≤ Real.exp β := fun j hj => by
    rw [hai]; exact N.leSupMemUnivLe j hj
  have hinv : house (a i₂)⁻¹ ≤ Real.exp (-A) := by
    rw [hai, Real.exp_neg]
    exact houseBound_12 _ _ (Real.exp_pos A) fun w => (N.hExpBound_3 w).1
  have residueEqZero_2 : ∀ i j, supportHouse_3 ℓ (e i j) ≤ ρ := by
    intro i j; rw [he i j, hρ]
    exact supportHouseLeExp_5 ℓ β t m x (H i) j ht0Aux ht1Aux hxn (hH2 i) (hCoeffEqZero i) (hHc i)
  have hSupportHouseEqBy : ∀ j, supportHouse_3 ℓ (δ j) ≤ Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t := by
    intro j; rw [hδ j]
    have h1 := subLeAdd_2 ℓ (X j - C (a j) * X i₁) (x j)
    have h2 := subLeAdd_2 ℓ (X j) (C (a j) * X i₁)
    have h3 := mulBoundAux_10 ℓ (C (a j)) (X i₁)
    rw [supportHouseEqExp] at h2; rw [supportHouseEqHouse, supportHouseEqExp] at h3
    have h4 := mul_le_mul_of_nonneg_right (isPrimeMemOrMem j) hE0
    linarith [hxn j]
  have hknAux : ∀ j, supportHouse_3 ℓ (k j) ≤ Real.exp ℓ + t + house (a j) * t := by
    intro j; rw [hk j]
    have h1 := subLeAdd_2 ℓ (X j - x j) (C (a j) * x i₁)
    have h2 := subLeAdd_2 ℓ (X j) (x j)
    have h3 := mulBoundAux_10 ℓ (C (a j)) (x i₁)
    rw [supportHouseEqExp] at h2; rw [supportHouseEqHouse] at h3
    have h4 := mul_le_mul_of_nonneg_left (hxn i₁) (house_nonneg (a j))
    linarith [hxn j]
  have hSupportHouseEqBy_2 : ∀ j, supportHouse_3 ℓ (k j) ≤ 8 * Real.exp ℓ := by
    intro j
    have h1 := mul_le_mul_of_nonneg_right (isPrimeMemOrMem j) ht0Aux
    have h2 : 3 * Real.exp A * t = 6 * Real.exp ℓ := by rw [mul_assoc, isInt181]; ring
    linarith [hknAux j]
  have isNilpotentAux_21 : supportHouse_3 ℓ ε ≤ 3 * r * ρ := by
    rw [hε]
    have h : ∀ j, supportHouse_3 ℓ (e i₂ j * C (a j * (a i₂)⁻¹)) ≤ ρ * 3 := by
      intro j
      refine (mulBoundAux_10 ℓ _ _).trans ?_
      rw [supportHouseEqHouse]
      have h1 : house (a j * (a i₂)⁻¹) ≤ 3 := by
        refine (house_mul_le _ _).trans ?_
        calc house (a j) * house (a i₂)⁻¹ ≤ (3 * Real.exp A) * Real.exp (-A) :=
              mul_le_mul (isPrimeMemOrMem j) hinv (house_nonneg _) (by positivity)
          _ = 3 := by rw [mul_assoc, hIntegrableGtMul_2, mul_one]
      exact mul_le_mul (residueEqZero_2 i₂ j) h1 (house_nonneg _) kAux
    calc _ ≤ ∑ j : Fin r, ρ * 3 := (sumBound_13 ℓ _ _).trans (Finset.sum_le_sum fun j _ => h j)
      _ = 3 * r * ρ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hunCore : supportHouse_3 ℓ u ≤ 2 * Real.exp (-A) := by
    rw [hu]
    have hz0Aux : 0 ≤ supportHouse_3 ℓ ε := valueNonneg_41 ℓ ε
    have hz1Aux : supportHouse_3 ℓ ε ≤ 1 / 2 := by linarith
    have hg : ∑ n ∈ Finset.range m, supportHouse_3 ℓ ε ^ n ≤ 2 := by
      have h := geom_sum_mul (supportHouse_3 ℓ ε) m
      have hs : 0 ≤ ∑ n ∈ Finset.range m, supportHouse_3 ℓ ε ^ n :=
        Finset.sum_nonneg fun n _ => pow_nonneg hz0Aux n
      have hp : 0 ≤ supportHouse_3 ℓ ε ^ m := pow_nonneg hz0Aux m
      nlinarith
    calc supportHouse_3 ℓ (C (a i₂)⁻¹ * ∑ n ∈ Finset.range m, (-ε) ^ n)
        ≤ supportHouse_3 ℓ (C (a i₂)⁻¹) * supportHouse_3 ℓ (∑ n ∈ Finset.range m, (-ε) ^ n) :=
          mulBoundAux_10 ℓ _ _
      _ ≤ Real.exp (-A) * 2 := by
          rw [supportHouseEqHouse]
          refine mul_le_mul hinv ?_ (valueNonneg_41 ℓ _) (by positivity)
          refine (sumBound_13 ℓ _ _).trans (le_trans (Finset.sum_le_sum fun n _ => ?_) hg)
          rw [← unfoldSupportNegEq ℓ ε]
          exact powBoundAux_62 ℓ _ n
      _ = 2 * Real.exp (-A) := by ring
  have hSn : ∀ i, i ≠ i₂ → supportHouse_3 ℓ (S i) ≤ Real.exp β + r * ρ * (3 * Real.exp A) := by
    intro i hi; rw [hS i]
    have h1 := addBound_36 ℓ (C (a i)) (∑ j, e i j * C (a j))
    rw [supportHouseEqHouse] at h1
    have h2 : supportHouse_3 ℓ (∑ j, e i j * C (a j)) ≤ ∑ j : Fin r, ρ * (3 * Real.exp A) :=
      (sumBound_13 ℓ _ _).trans (Finset.sum_le_sum fun j _ => (mulBoundAux_10 ℓ _ _).trans
        (by rw [supportHouseEqHouse]; exact mul_le_mul (residueEqZero_2 i j) (isPrimeMemOrMem j) (house_nonneg _) kAux))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have := hHouseEq_4 i hi
    linarith
  have hqnCore : ∀ i, i ≠ i₂ → supportHouse_3 ℓ (q i) ≤ 1 := by
    intro i hi; rw [hq i]
    have h1 := mulBoundAux_10 ℓ (S i) u
    have h2 := mul_le_mul (hSn i hi) hunCore (valueNonneg_41 ℓ _) (by positivity)
    have h3 : (Real.exp β + r * ρ * (3 * Real.exp A)) * (2 * Real.exp (-A)) =
        2 * (Real.exp β * Real.exp (-A)) + 6 * (r * ρ) * (Real.exp A * Real.exp (-A)) := by ring
    rw [h3, hIntegrableGtMul_2] at h2
    linarith
  have hTn : supportHouse_3 ℓ (T i₂) ≤ 8 * Real.exp (ℓ + A) := by
    rw [hT i₂]
    have h1 := addBound_36 ℓ (δ i₂) (∑ j, e i₂ j * δ j)
    have h2 : supportHouse_3 ℓ (∑ j, e i₂ j * δ j) ≤
        ∑ j : Fin r, ρ * (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t) :=
      (sumBound_13 ℓ _ _).trans (Finset.sum_le_sum fun j _ => (mulBoundAux_10 ℓ _ _).trans
        (mul_le_mul (residueEqZero_2 i₂ j) (hSupportHouseEqBy j) (valueNonneg_41 ℓ _) kAux))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have hD : Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t ≤ 4 * (Real.exp A * Real.exp ℓ) := by
      nlinarith [mul_le_mul_of_nonneg_right frameAux_4 hE0]
    have hD0 : 0 ≤ Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t := by positivity
    have h3 : (r : ℝ) * (ρ * (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t)) ≤
        (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t) := by
      have := mul_le_mul_of_nonneg_right hRStrictBound_2 hD0
      nlinarith
    rw [Real.exp_add]
    linarith [hSupportHouseEqBy i₂]
  have hSupportHouseEqBy_3 : ∀ i, i ≠ i₁ → i ≠ i₂ → supportHouse_3 ℓ (Γ i) ≤ 8 * Real.exp ℓ := by
    intro i hi1 hi2Core
    rw [hΓ i hi1 hi2Core]
    have h1 := addBound_36 ℓ (k i) (∑ j, (e i j - q i * e i₂ j) * k j)
    have hc : ∀ j, supportHouse_3 ℓ (e i j - q i * e i₂ j) ≤ 2 * ρ := by
      intro j
      have h4 := subLeAdd_2 ℓ (e i j) (q i * e i₂ j)
      have h5 := mulBoundAux_10 ℓ (q i) (e i₂ j)
      have h6Aux := mul_le_mul (hqnCore i hi2Core) (residueEqZero_2 i₂ j) (valueNonneg_41 ℓ _) zero_le_one
      linarith [residueEqZero_2 i j]
    have h2 : supportHouse_3 ℓ (∑ j, (e i j - q i * e i₂ j) * k j) ≤
        ∑ j : Fin r, 2 * ρ * (8 * Real.exp ℓ) :=
      (sumBound_13 ℓ _ _).trans (Finset.sum_le_sum fun j _ => (mulBoundAux_10 ℓ _ _).trans
        (mul_le_mul (hc j) (hSupportHouseEqBy_2 j) (valueNonneg_41 ℓ _) (by positivity)))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 := hknAux i
    have h4 := mul_le_mul_of_nonneg_right (hHouseEq_4 i hi2Core) ht0Aux
    have h5 : (r : ℝ) * (2 * ρ * (8 * Real.exp ℓ)) ≤ Real.exp ℓ := by
      have := mul_le_mul_of_nonneg_right hRStrictBound_2 hE0
      nlinarith
    linarith
  refine ⟨Γ, ?_, ?_, ?_, ?_⟩
  · change _ ∧ _ ∧ _
    rw [← hI, ← hL]
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · have h : Γ i₁ - N.suppIdeal i₁ = -δ i₁ := by
        rw [hOneBound_42, matrixAux_954 i₁, exp149, map_zero, add_zero, hδ i₁]; ring
      rw [h]; exact neg_mem (hByEq_23 i₁)
    · rw [hAddEqAddBound_2, ← neg_sub]; exact neg_mem (hGT i₂ h12.symm)
    · by_cases hi2Core : i = i₂
      · rw [hi2Core, hAddEqAddBound_2, ← neg_sub]; exact hJA (neg_mem (hGT i₂ h12.symm))
      · have hq' : S i - q i * S i₂ = S i * (-ε) ^ m := by
          rw [hq i, mul_assoc, mul_comm u, factAux_2]; ring
        have hidAux : Γ i - N.suppIdeal i = -(N.suppIdeal i - T i) + q i * (N.suppIdeal i₂ - T i₂) - q i * N.suppIdeal i₂ +
            (S i * (-ε) ^ m) * w := by
          rw [hΓ i hi hi2Core, hsum2 i]
          linear_combination (-1 : MvPolynomial (Fin r) F) * ncardAux_5 i + q i * ncardAux_5 i₂ + q i * hk2Aux +
            w * hq'
        rw [hidAux]
        refine Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ (hJA (neg_mem (hGT i hi)))
          (hJA (Ideal.mul_mem_left _ _ (hGT i₂ h12.symm)))) (Ideal.mem_sup_left
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))))
          (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hPowEq_32)))
  · rw [hOneBound_42]; linarith [hxn i₁]
  · rw [hAddEqAddBound_2]; exact hTn
  · intro i hi
    by_cases hi1 : i = i₁
    · rw [hi1, hOneBound_42]; linarith [hxn i₁]
    · exact hSupportHouseEqBy_3 i hi1 hi
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm.ProdFinsetSumIndexSdiffEmpty
open NumberField Module MvPolynomial Finset
variable {r k : ℕ}
/-- 取blockSizeAddLeAdd为(finProdFinEquiv.symm j).1。 -/
abbrev blockSizeAddLeAdd (j : Fin (r * k)) : Fin r := (finProdFinEquiv.symm j).1
/-- 以求和定义finProdEquiv。 -/
def finProdEquiv (J : Finset (Fin (r * k))) : Fin r →₀ ℕ := ∑ j ∈ J, Finsupp.single (blockSizeAddLeAdd j) 1
/-- 逐点定义univFilter_14。 -/
def univFilter_14 (μ : Fin r →₀ ℕ) : Finset (Fin (r * k)) :=
  univ.filter fun j => ((finProdFinEquiv.symm j).2 : ℕ) < μ (finProdFinEquiv.symm j).1
/-- 化简后证明finProdEquiv恒等式。 -/
theorem filterEq_16 (J : Finset (Fin (r * k))) (i : Fin r) :
    finProdEquiv J i = (J.filter fun j => blockSizeAddLeAdd j = i).card := by
  simp [finProdEquiv, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]
/-- 化简后证明finProdEquiv恒等式。 -/
theorem degreeEqCard (J : Finset (Fin (r * k))) : (finProdEquiv J).degree = J.card := by
  simp [finProdEquiv, map_sum]
/-- 改写后证明幂恒等式。 -/
theorem prodEq_38 {M : Type} [CommMonoid M] (J : Finset (Fin (r * k))) (f : Fin r → M) :
    (finProdEquiv J).prod (fun i n => f i ^ n) = ∏ j ∈ J, f (blockSizeAddLeAdd j) := by
  rw [finProdEquiv, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Finsupp.prod_single_index]
/-- 用外延性验证finProdEquiv恒等式。 -/
theorem univFilter_13 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    finProdEquiv (univFilter_14 (k := k) μ) = μ := by
  ext i
  rw [filterEq_16]
  have : ((univFilter_14 (k := k) μ).filter fun j => blockSizeAddLeAdd j = i) =
      (univ.filter fun t : Fin k => (t : ℕ) < μ i).map
        ⟨fun t => finProdFinEquiv (i, t), fun a b h => by simpa using h⟩ := by
    ext j
    simp only [univFilter_14, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(finProdFinEquiv.symm j).2, by rw [← h2]; exact h1, ?_⟩
      rw [← h2]
      exact finProdFinEquiv.apply_symm_apply j
    · rintro ⟨t, ht, rfl⟩
      change ((finProdFinEquiv.symm (finProdFinEquiv (i, t))).2 : ℕ) <
          μ (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 ∧
        (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 = i
      rw [Equiv.symm_apply_apply]
      exact ⟨ht, rfl⟩
  rw [this, card_map]
  have h := Fin.card_filter_val_lt (n := k) (m := μ i)
  have := hμ i
  rw [h]
  omega
/-- 化简后证明属于addSubmonoidIffCoeff。 -/
theorem degreeIff_2 {m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ addSubmonoidIffCoeff r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [addSubmonoidIffCoeff, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact hn
  · intro h
    exact ⟨_, h, rfl⟩
/-- 改写后证明属于addSubmonoidIffCoeff。 -/
theorem degreeIffMem {m : ℕ} (I : CardCarrier_2 m (r * k)) : finProdEquiv I.1 ∈ addSubmonoidIffCoeff r m := by
  rw [degreeIff_2, degreeEqCard]
  exact I.2
/-- 要求系数为零。 -/
def DegreeCoeffCond_2 {R : Type} [CommRing R] (d : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < d → p.coeff μ = 0
/-- 分情形证明DegreeCoeffCond_2。 -/
theorem DegreeCoeffCond_2.mul {R : Type} [CommRing R] {a b : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : DegreeCoeffCond_2 a p) (hq : DegreeCoeffCond_2 b q) : DegreeCoeffCond_2 (a + b) (p * q) := by
  classical
  intro μ hμ
  rw [coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]
/-- 由absurd推出DegreeCoeffCond_2。 -/
theorem absurdNotLtZero_5 {R : Type} [CommRing R] (p : MvPolynomial (Fin r) R) : DegreeCoeffCond_2 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)
/-- 由整数约束推出DegreeCoeffCond_2。 -/
theorem finsuppDegreeEqZeroIff {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : constantCoeff p = 0) : DegreeCoeffCond_2 1 p := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  rwa [← constantCoeff_eq]
/-- 用归纳法证明DegreeCoeffCond_2。 -/
theorem succPowSucc_11 {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : DegreeCoeffCond_2 1 p) (n : ℕ) : DegreeCoeffCond_2 n (p ^ n) := by
  induction n with
  | zero => exact absurdNotLtZero_5 _
  | succ n ih => rw [pow_succ]; exact ih.mul hp
/-- 由aeval构造aevalMonomial。 -/
def aevalMonomial {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) : R :=
  (aeval Φ (monomial ν (1 : R))).coeff μ
/-- 用归纳法证明DegreeCoeffCond_2。 -/
theorem degreeAeval {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) (ν : Fin r →₀ ℕ) :
    DegreeCoeffCond_2 ν.degree (aeval Φ (monomial ν (1 : R))) := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.degree_apply]
  generalize ν.support = S
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    exact absurdNotLtZero_5 _
  | insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (succPowSucc_11 (finsuppDegreeEqZeroIff (hΦ i)) _).mul ih
/-- 由degreeAeval推出aevalMonomial为零。 -/
theorem aevalMonomialEqZero {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {μ ν : Fin r →₀ ℕ} (h : μ.degree < ν.degree) :
    aevalMonomial Φ μ ν = 0 :=
  degreeAeval hΦ ν μ h
/-- 改写后证明monomial恒等式。 -/
theorem monomialEq_15 {R : Type} [CommRing R] (ν : Fin r →₀ ℕ) (a : R) :
    monomial ν a = C a * monomial ν 1 := by
  rw [C_mul_monomial, mul_one]
/-- 改写后证明系数恒等式。 -/
theorem aevalEqAevalMonomial_2 {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) (a : R) :
    (aeval Φ (monomial ν a)).coeff μ = a * aevalMonomial Φ μ ν := by
  rw [monomialEq_15, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, aevalMonomial]
/-- 由整数约束推出系数恒等式。 -/
theorem aevalEqCoeff_6 {R : Type} [CommRing R] {m : ℕ}
    {Φ : Fin r → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    {T : MvPolynomial (Fin r) R} (hT : constantCoeff T = 0) {μ : Fin r →₀ ℕ}
    (hμ : μ.degree < m) :
    (aeval Φ T).coeff μ = ∑ ν ∈ addSubmonoidIffCoeff r m, T.coeff ν * aevalMonomial Φ μ ν := by
  classical
  conv_lhs => rw [← support_sum_monomial_coeff T]
  rw [map_sum, coeff_sum]
  simp_rw [aevalEqAevalMonomial_2]
  refine (sum_subset subset_union_left fun ν _ hν => ?_).trans
    (sum_subset subset_union_right fun ν _ hν => ?_).symm
  · rw [notMem_support_iff.1 hν, zero_mul]
  · rw [degreeIff_2, not_and_or, not_le, not_lt] at hν
    rcases hν with h | h
    · have : ν = 0 := (Finsupp.degree_eq_zero_iff ν).1 (by omega)
      rw [this, ← constantCoeff_eq, hT, zero_mul]
    · rw [aevalMonomialEqZero hΦ (by omega), mul_zero]
section ExpSr
variable {F : Type} [Field F]
/-- 以求和定义mvPolyAux_106。 -/
def mvPolyAux_106 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) (I : Finset (Fin (r * k))) :
    𝓞 F :=
  ∑ J, (c J : 𝓞 F) * phaseAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I J
/-- 以求和定义mvPolyAux_114。 -/
def mvPolyAux_114 (c : Finset (Fin (r * k)) → ℤ) : MvPolynomial (Fin r) ℤ :=
  ∑ J, monomial (finProdEquiv J) (c J)
/-- 改写后证明mvPolyAux_25恒等式。 -/
theorem monomialEqPowerset (s : Fin r → 𝓞 F) (J : Finset (Fin (r * k))) (a : ℤ) :
    mvPolyAux_25 s (monomial (finProdEquiv J) a) =
      ∑ I ∈ J.powerset, monomial (finProdEquiv I) ((a : 𝓞 F) * ∏ j ∈ J \ I, s (blockSizeAddLeAdd j)) := by
  rw [mvPolyAux_25, aeval_monomial, prodEq_38]
  have haddAux : ∀ j : Fin (r * k),
      (C (s (blockSizeAddLeAdd j)) + X (blockSizeAddLeAdd j) : MvPolynomial (Fin r) (𝓞 F)) =
        X (blockSizeAddLeAdd j) + C (s (blockSizeAddLeAdd j)) := fun _ => add_comm _ _
  simp only [haddAux]
  rw [prod_add, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hX :
      ∏ j ∈ I, (X (blockSizeAddLeAdd j) : MvPolynomial (Fin r) (𝓞 F)) = monomial (finProdEquiv I) 1 := by
    rw [finProdEquiv, monomial_sum_one]
    rfl
  rw [hX, ← map_prod C, eq_intCast,
    ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F)) a, mul_comm (monomial _ _),
    ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]
/-- 用外延性验证mvPolyAux_25恒等式。 -/
theorem mvPolyEqMonomial (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    mvPolyAux_25 s (mvPolyAux_114 c) = ∑ I, monomial (finProdEquiv I) (mvPolyAux_106 s c I) := by
  have h1 : mvPolyAux_25 s (mvPolyAux_114 c) = ∑ J, mvPolyAux_25 s (monomial (finProdEquiv J) (c J)) :=
    map_sum (aeval _) _ _
  rw [h1]
  simp_rw [monomialEqPowerset, mvPolyAux_106, map_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have hpowA : J.powerset = univ.filter (· ⊆ J) := by
    ext
    simp
  rw [hpowA, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  unfold phaseAux
  split_ifs
  · rfl
  · simp
/-- 改写后证明乘积恒等式。 -/
theorem valueEqAeval_2 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    valueAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = aeval s (mvPolyAux_114 c) := by
  rw [valueAux, mvPolyAux_114, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, prodEq_38, phaseAux, ite_eq_left (empty_subset J), sdiff_empty, eq_intCast]
/-- 由整数约束推出系数恒等式。 -/
theorem aevalEqAevalMonomial {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : valueAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {μ : Fin r →₀ ℕ} (hμ : μ.degree < m) :
    (aeval Φ (mvPolyAux_25 s (mvPolyAux_114 c))).coeff μ =
      ∑ I : CardCarrier_2 m (r * k), aevalMonomial Φ μ (finProdEquiv I.1) * mvPolyAux_106 s c I.1 := by
  rw [mvPolyEqMonomial, map_sum, coeff_sum]
  simp_rw [aevalEqAevalMonomial_2, mul_comm (mvPolyAux_106 s c _)]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun I : Finset (Fin (r * k)) => 1 ≤ I.card ∧ I.card < m), add_eq_left]
  refine sum_eq_zero fun I _ => ?_
  rcases not_and_or.1 I.2 with h | h
  · have hI : I.1 = ∅ := card_eq_zero.1 (by omega)
    rw [hI]
    have : mvPolyAux_106 s c ∅ = 0 := hc
    rw [this, mul_zero]
  · rw [aevalMonomialEqZero hΦ (by rw [degreeEqCard]; omega), zero_mul]
end ExpSr
end Arithmetic.AllDegreesForm.ProdFinsetSumIndexSdiffEmpty
end
end

/- P.M10909 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial Finset ProdFinsetSumIndexSdiffEmpty
variable {r k : ℕ}
/-- 要求univFilter_14恒等式。 -/
private def UnivFilter4 (I : Finset (Fin (r * k))) : Prop := univFilter_14 (k := k) (finProdEquiv I) = I
/-- 给出DecidablePred的实例。 -/
private instance : DecidablePred (UnivFilter4 (r := r) (k := k)) := fun _ => decEq _ _
/-- 由le_degree推出大小关系。 -/
private theorem kBound_12 {m : ℕ} (hm : m ≤ k) {μ : Fin r →₀ ℕ} (h : μ ∈ addSubmonoidIffCoeff r m)
    (i : Fin r) : μ i ≤ k :=
  ((Finsupp.le_degree i μ).trans_lt (degreeIff_2.1 h).2).le.trans hm
/-- 改写后证明基数恒等式。 -/
private theorem cardDegree {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    (univFilter_14 (k := k) μ).card = μ.degree := by
  rw [← degreeEqCard, univFilter_13 hμ]
/-- 改写后证明UnivFilter4。 -/
private theorem unfoldAux_21 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    UnivFilter4 (univFilter_14 (k := k) μ) := by
  unfold UnivFilter4
  rw [univFilter_13 hμ]
/-- 组合各分量定义toFunInvFun_13。 -/
private def toFunInvFun_13 {m : ℕ} (hm : m ≤ k) :
    {I : CardCarrier_2 m (r * k) // UnivFilter4 I.1} ≃ {μ // μ ∈ addSubmonoidIffCoeff r m} where
  toFun I := ⟨finProdEquiv I.1.1, degreeIffMem I.1⟩
  invFun μ := ⟨⟨univFilter_14 μ.1, by
    rw [cardDegree (kBound_12 hm μ.2)]
    exact degreeIff_2.1 μ.2⟩, unfoldAux_21 (kBound_12 hm μ.2)⟩
  left_inv I := Subtype.ext (Subtype.ext I.2)
  right_inv μ := Subtype.ext (univFilter_13 (kBound_12 hm μ.2))
/-- 按条件分段定义matrixAux_436。 -/
private def matrixAux_436 {R : Type} [CommRing R] (m : ℕ) (Φ : Fin r → MvPolynomial (Fin r) R) :
    Matrix (CardCarrier_2 m (r * k)) (CardCarrier_2 m (r * k)) R := fun I I' =>
  if UnivFilter4 I.1 then aevalMonomial Φ (finProdEquiv I.1) (finProdEquiv I'.1) else if I' = I then 1 else 0
/-- 分情形证明IsUnit。 -/
private theorem isUnitMatrix_10 {R : Type} [CommRing R] {m : ℕ} (hm : m ≤ k)
    {Φ G : Fin r → MvPolynomial (Fin r) R} (h : ConstantCoeffMvPolyCond m Φ G) :
    IsUnit (matrixAux_436 (k := k) m Φ).det := by
  have hΦ : ∀ i, constantCoeff (Φ i) = 0 := fun i => (h.1 i).1
  have hG : ∀ i, constantCoeff (G i) = 0 := fun i => (h.1 i).2
  rw [Matrix.twoBlockTriangular_det _ (fun I => UnivFilter4 I.1) (fun I hI I' hI' => by
    simp only [matrixAux_436, ite_eq_right hI]
    rw [ite_eq_right]
    rintro rfl
    exact hI hI')]
  have hoff :
      Matrix.toSquareBlockProp (matrixAux_436 (k := k) m Φ) (fun I => ¬UnivFilter4 I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold matrixAux_436
    rw [ite_eq_right I.2]
    by_cases hIooEq : I = I'
    · subst hIooEq
      simp
    · rw [ite_eq_right hIooEq, ite_eq_right (fun h => hIooEq (Subtype.ext h.symm))]
  let A : Matrix {μ // μ ∈ addSubmonoidIffCoeff r m} {μ // μ ∈ addSubmonoidIffCoeff r m} R := fun μ ν =>
    aevalMonomial Φ μ.1 ν.1
  let B : Matrix {μ // μ ∈ addSubmonoidIffCoeff r m} {μ // μ ∈ addSubmonoidIffCoeff r m} R := fun μ ν =>
    aevalMonomial G μ.1 ν.1
  have hOneBound_24 : Matrix.toSquareBlockProp (matrixAux_436 (k := k) m Φ) (fun I => UnivFilter4 I.1) =
      A.submatrix (toFunInvFun_13 hm) (toFunInvFun_13 hm) := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply]
    unfold matrixAux_436
    rw [ite_eq_left I.2]
    rfl
  have hAB : A * B = 1 := by
    ext μ ν
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hT : constantCoeff (aeval G (monomial ν.1 (1 : R))) = 0 := by
      rw [constantCoeff_eq]
      exact degreeAeval hG ν.1 0 (by
        rw [map_zero]
        exact (degreeIff_2.1 ν.2).1)
    have hcoeff := (h.2 (monomial ν.1 1)).1 μ.1 (degreeIff_2.1 μ.2).2
    rw [aevalEqCoeff_6 hΦ hT (degreeIff_2.1 μ.2).2, coeff_monomial, ← sum_coe_sort (addSubmonoidIffCoeff r m)]
      at hcoeff
    have hsum : ∑ x, A μ x * B x ν =
        ∑ x : {x // x ∈ addSubmonoidIffCoeff r m},
          (aeval G (monomial ν.1 (1 : R))).coeff x.1 * aevalMonomial Φ μ.1 x.1 :=
      sum_congr rfl fun x _ => mul_comm _ _
    rw [hsum, hcoeff]
    simp only [Subtype.ext_iff, eq_comm]
  rw [hoff, Matrix.det_one, mul_one, hOneBound_24, Matrix.det_submatrix_equiv_self]
  exact Matrix.isUnit_det_of_right_inverse hAB
/-- 按条件分段定义cardEquivFin。 -/
private def cardEquivFin {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) (I : CardCarrier_2 m (r * k)) : ℕ :=
  if UnivFilter4 I.1 then m * Fintype.card (CardCarrier_2 m (r * k)) + ρ (finProdEquiv I.1)
  else
    (Fintype.equivFin (CardCarrier_2 m (r * k)) I : ℕ) + Fintype.card (CardCarrier_2 m (r * k)) * I.1.card
/-- 由整数约束推出cardEquivFin的上界。 -/
private theorem cardStrictBound_9 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) {I : CardCarrier_2 m (r * k)}
    (hI : ¬UnivFilter4 I.1) : cardEquivFin ρ I < m * Fintype.card (CardCarrier_2 m (r * k)) := by
  simp only [cardEquivFin, ite_eq_right hI]
  have h1 := (Fintype.equivFin (CardCarrier_2 m (r * k)) I).2
  have h2 : Fintype.card (CardCarrier_2 m (r * k)) * (I.1.card + 1) ≤
      Fintype.card (CardCarrier_2 m (r * k)) * m := Nat.mul_le_mul_left _ I.2.2
  rw [mul_add, mul_one] at h2
  rw [mul_comm m]
  omega
/-- 由整数约束推出基数的上界。 -/
private theorem cardBound_154 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) {I : CardCarrier_2 m (r * k)}
    (hI : UnivFilter4 I.1) : m * Fintype.card (CardCarrier_2 m (r * k)) ≤ cardEquivFin ρ I := by
  simp only [cardEquivFin, ite_eq_left hI]
  omega
/-- 由整数约束推出cardEquivFin的上界。 -/
private theorem iteEqRightHILt {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ)
    {I I' : CardCarrier_2 m (r * k)} (hI : ¬UnivFilter4 I.1) (hI' : ¬UnivFilter4 I'.1)
    (h : I.1.card < I'.1.card) :
    cardEquivFin ρ I < cardEquivFin ρ I' := by
  simp only [cardEquivFin, ite_eq_right hI, ite_eq_right hI']
  have h1 := (Fintype.equivFin (CardCarrier_2 m (r * k)) I).2
  have h2 := Nat.mul_le_mul_left (Fintype.card (CardCarrier_2 m (r * k))) (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at h2
  omega
/-- 由not_lt.1推出基数的上界。 -/
private theorem cardBound_131 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ)
    {I I' : CardCarrier_2 m (r * k)} (hI : ¬UnivFilter4 I.1) (hI' : ¬UnivFilter4 I'.1)
    (h : cardEquivFin ρ I < cardEquivFin ρ I') :
    I.1.card ≤ I'.1.card :=
  not_lt.1 fun hc => absurd h (not_lt.2 (iteEqRightHILt ρ hI' hI hc).le)
/-- 分情形证明Function.Injective。 -/
private theorem injectiveAux_71 {m : ℕ} {ρ : (Fin r →₀ ℕ) → ℕ}
    (hρ : Set.InjOn ρ (addSubmonoidIffCoeff r m)) :
    Function.Injective (cardEquivFin (k := k) (m := m) ρ) := by
  intro I I' h
  by_cases hI : UnivFilter4 I.1 <;> by_cases hI' : UnivFilter4 I'.1
  · simp only [cardEquivFin, ite_eq_left hI, ite_eq_left hI'] at h
    have := hρ (degreeIffMem I) (degreeIffMem I') (by omega)
    exact Subtype.ext (hI.symm.trans ((congrArg univFilter_14 this).trans hI'))
  · have := cardStrictBound_9 ρ hI'
    have := cardBound_154 ρ hI
    omega
  · have := cardStrictBound_9 ρ hI
    have := cardBound_154 ρ hI'
    omega
  · rcases lt_trichotomy I.1.card I'.1.card with hc | hc | hc
    · exact absurd h (iteEqRightHILt ρ hI hI' hc).ne
    · simp only [cardEquivFin, ite_eq_right hI, ite_eq_right hI', hc] at h
      exact (Fintype.equivFin _).injective (Fin.ext (by omega))
    · exact absurd h (iteEqRightHILt ρ hI' hI hc).ne'
/-- 改写后证明monomial恒等式。 -/
private theorem monomialEq_9 (J a : Finset (Fin (r * k))) (x : ℤ) :
    monomial (finProdEquiv J) (if J = a then x else 0) = if J = a then monomial (finProdEquiv a) x else 0 := by
  split_ifs with h
  · rw [h]
  · exact map_zero _
/-- 按条件分段定义arithAllDegreesForm_46。 -/
private def arithAllDegreesForm_46 (N : ℤ) (I I₀ : Finset (Fin (r * k))) : Finset (Fin (r * k)) → ℤ :=
  fun J => (if J = I then N else 0) - (if J = I₀ then N else 0)
/-- 化简后证明mvPolyAux_114为零。 -/
private theorem valueEqZero_406 (N : ℤ) {I I₀ : Finset (Fin (r * k))}
    (h : finProdEquiv I₀ = finProdEquiv I) :
    mvPolyAux_114 (arithAllDegreesForm_46 N I I₀) = 0 := by
  simp only [mvPolyAux_114, arithAllDegreesForm_46, map_sub, sum_sub_distrib, monomialEq_9, sum_ite_eq',
    mem_univ, ite_true, h, sub_self]
/-- 化简后证明mvPolyAux_106恒等式。 -/
private theorem phaseEq {F : Type} [Field F] (s : Fin r → 𝓞 F) (N : ℤ)
    (I I₀ I' : Finset (Fin (r * k))) :
    mvPolyAux_106 s (arithAllDegreesForm_46 N I I₀) I' =
      N * phaseAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I -
        N * phaseAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I₀ := by
  simp only [mvPolyAux_106, arithAllDegreesForm_46, Int.cast_sub, sub_mul, sum_sub_distrib]
  congr 1 <;> simp [apply_ite (Int.cast : ℤ → 𝓞 F)]
/-- 化简后证明phaseAux为一。 -/
private theorem phaseEqOne_3 {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (I : Finset (Fin n)) :
    phaseAux x I I = 1 := by
  simp [phaseAux]
/-- 化简后证明phaseAux为零。 -/
private theorem phaseEqZero {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    {I J : Finset (Fin n)} (h : ¬I ⊆ J) : phaseAux x I J = 0 := by
  simp [phaseAux, h]
/-- 按条件分段定义supportCoeff_20。 -/
private def supportCoeff_20 (P : MvPolynomial (Fin r) ℤ) : Finset (Fin (r * k)) → ℤ :=
  fun J => ∑ α ∈ P.support, if J = univFilter_14 α then P.coeff α else 0
/-- 改写后证明mvPolyAux_114恒等式。 -/
private theorem supportCoeff_14 {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) :
    mvPolyAux_114 (supportCoeff_20 (k := k) P) = P := by
  simp only [mvPolyAux_114, supportCoeff_20, map_sum, monomialEq_9]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  conv_rhs => rw [← support_sum_monomial_coeff P]
  exact sum_congr rfl fun α hα => by rw [univFilter_13 (hP α hα)]
/-- 分情形证明ExpCard。 -/
private theorem supportCoeff_18 {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) {ℓ B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B) :
    ExpCard ℓ (supportCoeff_20 (k := k) P) B := by
  intro J
  by_cases h : ∃ α ∈ P.support, J = univFilter_14 α
  · obtain ⟨α, hα, rfl⟩ := h
    have hvalAux : supportCoeff_20 (k := k) P (univFilter_14 α) = P.coeff α := by
      rw [supportCoeff_20, sum_eq_single α]
      · simp
      · intro β hβ hNeA
        rw [ite_eq_right]
        intro heq
        apply hNeA
        rw [← univFilter_13 (k := k) (hP β hβ), ← heq, univFilter_13 (hP α hα)]
      · intro hα'
        exact absurd hα hα'
    rw [hvalAux, cardDegree (hP α hα)]
    exact hle α
  · have hvalAux : supportCoeff_20 (k := k) P J = 0 :=
      sum_eq_zero fun α hα => ite_eq_right fun h' => h ⟨α, hα, h'⟩
    rw [hvalAux, Int.cast_zero, abs_zero, zero_mul]
    exact hB
section SubgroupCoreCondCond
variable {F : Type} [Field F]
/-- 改写后证明乘积恒等式。 -/
private theorem finProdFinEquivEqAeval {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : valueAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {I : CardCarrier_2 m (r * k)} (hI : UnivFilter4 I.1) :
    phaseAux_6 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixAux_436 m Φ) I c =
      (aeval Φ (mvPolyAux_25 s (mvPolyAux_114 c))).coeff (finProdEquiv I.1) := by
  rw [aevalEqAevalMonomial s hΦ c hc (by rw [degreeEqCard]; exact I.2.2)]
  unfold phaseAux_6 matrixAux_436
  simp only [hI, ite_true]
  rfl
/-- 化简后证明乘积恒等式。 -/
private theorem finProdFinEquivEq_3 {m : ℕ} (s : Fin r → 𝓞 F)
    (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (c : Finset (Fin (r * k)) → ℤ)
    {I : CardCarrier_2 m (r * k)} (hI : ¬UnivFilter4 I.1) :
    phaseAux_6 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixAux_436 m Φ) I c =
      mvPolyAux_106 s c I.1 := by
  unfold phaseAux_6 matrixAux_436
  simp only [hI, ite_false, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl
end SubgroupCoreCondCond
/-- 用反证法证明该结论。 -/
theorem hkConstantCoeff : NumberFieldFinProdFinEquivCond := by
  intro F _ _ r m k k' s ℓ H E hm hk' hℓ hH ⟨submSubm_2⟩
  obtain ⟨G, hG⟩ := submSubm_2.inv
  have hΦ : ∀ i, constantCoeff (submSubm_2.Φ i) = 0 := fun i => (hG.1 i).1
  have hH0 : 0 ≤ H := (mul_nonneg hℓ (Nat.cast_nonneg m)).trans hH
  have hbound : ∀ I : CardCarrier_2 m (r * k), ∀ i, finProdEquiv I.1 i ≤ k :=
    fun I => kBound_12 hm (degreeIffMem I)
  have hwt : ∀ I : CardCarrier_2 m (r * k), ℓ * I.1.card ≤ H := fun I =>
    (mul_le_mul_of_nonneg_left (by exact_mod_cast I.2.2.le) hℓ).trans hH
  refine ⟨{
    g := matrixAux_436 m submSubm_2.Φ
    unit := isUnitMatrix_10 hm hG
    adapted := ?_
    rank := cardEquivFin submSubm_2.rank
    rank_inj := injectiveAux_71 submSubm_2.rank_inj
    step := fun I => if UnivFilter4 I.1 then submSubm_2.step (finProdEquiv I.1) else 1
    finsuppDistinct := ?_
    wt := fun I => if UnivFilter4 I.1 then submSubm_2.wt (finProdEquiv I.1) else ℓ * I.1.card
    eNNRealLeMul := ?_
    shift := ?_
    total := ?_ }⟩
  · intro I I' h
    unfold matrixAux_436 at h
    split_ifs at h with hI h'
    · by_contra hc
      push Not at hc
      exact h (aevalMonomialEqZero hΦ (by rw [degreeEqCard, degreeEqCard]; exact hc))
    · rw [h']
    · exact absurd rfl h
  · intro I
    split_ifs
    · exact submSubm_2.finsuppDistinct _
    · refine ⟨one_ne_zero, ?_⟩
      have : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
      rw [this]
      exact Real.one_le_exp hH0
  · intro I
    split_ifs
    · exact submSubm_2.eNNRealLeMul _ (degreeIffMem I)
    · rw [abs_of_nonneg (mul_nonneg hℓ (Nat.cast_nonneg _))]
      exact hwt I
  · intro I N
    by_cases hI : UnivFilter4 I.1
    · obtain ⟨P, hP, hcoAux, hzeroA, hle⟩ := submSubm_2.shift (finProdEquiv I.1) (degreeIffMem I) N
      have coneAux_46 : ∀ α ∈ P.support, ∀ i, α i ≤ k := fun α hα i =>
        (degreeOf_le_iff.1 (hle.1 i) α hα).trans hk'
      have hdiag := supportCoeff_14 coneAux_46
      have hvalAux : valueAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (supportCoeff_20 P) = 0 := by
        rw [valueEqAeval_2, hdiag]
        exact RingHom.mem_ker.1 hP
      refine ⟨supportCoeff_20 P, hvalAux, ?_, ?_, ?_⟩
      · rw [finProdFinEquivEqAeval s hΦ _ hvalAux hI, hdiag, hcoAux]
        simp only [hI, ite_true]
      · intro I' hlt
        by_cases hI' : UnivFilter4 I'.1
        · rw [finProdFinEquivEqAeval s hΦ _ hvalAux hI', hdiag]
          refine hzeroA _ (degreeIffMem I') ?_
          simp only [cardEquivFin, hI, hI', ite_true] at hlt
          omega
        · exact absurd hlt (not_lt.2 ((cardStrictBound_9 _ hI').le.trans (cardBound_154 _ hI)))
      · refine supportCoeff_18 coneAux_46 (by positivity) fun μ => ?_
        simp only [hI, ite_true]
        exact hle.2 μ
    · have placeAux_30 : finProdEquiv (univFilter_14 (k := k) (finProdEquiv I.1)) = finProdEquiv I.1 :=
        univFilter_13 (hbound I)
      have hNeA : I.1 ≠ univFilter_14 (finProdEquiv I.1) := fun h => hI h.symm
      have hcard : (univFilter_14 (k := k) (finProdEquiv I.1)).card = I.1.card := by
        rw [← degreeEqCard, placeAux_30, degreeEqCard]
      have hUnivFilterEqBy : UnivFilter4 (univFilter_14 (k := k) (finProdEquiv I.1)) := by
        unfold UnivFilter4
        rw [placeAux_30]
      have hvalAux : valueAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1)
          (arithAllDegreesForm_46 N I.1 (univFilter_14 (finProdEquiv I.1))) = 0 := by
        rw [valueEqAeval_2, valueEqZero_406 N placeAux_30, map_zero]
      refine ⟨arithAllDegreesForm_46 N I.1 (univFilter_14 (finProdEquiv I.1)), hvalAux, ?_, ?_, ?_⟩
      · rw [finProdFinEquivEq_3 s submSubm_2.Φ _ hI, phaseEq, phaseEqOne_3,
          phaseEqZero _ (fun hs => hNeA (eq_of_subset_of_card_le hs hcard.le))]
        simp [hI]
      · intro I' hlt
        by_cases hI' : UnivFilter4 I'.1
        · rw [finProdFinEquivEqAeval s hΦ _ hvalAux hI', valueEqZero_406 N placeAux_30]
          simp [mvPolyAux_25]
        · have hc := cardBound_131 submSubm_2.rank hI hI' hlt
          rw [finProdFinEquivEq_3 s submSubm_2.Φ _ hI', phaseEq, phaseEqZero,
            phaseEqZero, mul_zero, sub_zero]
          · intro hs
            exact hI' ((eq_of_subset_of_card_le hs (hcard.le.trans hc)) ▸ hUnivFilterEqBy)
          · intro hs
            have : I' = I := Subtype.ext (eq_of_subset_of_card_le hs hc)
            subst this
            exact lt_irrefl _ hlt
      · intro J
        simp only [arithAllDegreesForm_46, hI, ite_false]
        have hB : 0 ≤ |(N : ℝ)| * Real.exp (ℓ * I.1.card) := by positivity
        by_cases h1 : J = I.1
        · subst h1
          rw [ite_eq_left rfl, ite_eq_right hNeA, sub_zero]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · by_cases h2 : J = univFilter_14 (finProdEquiv I.1)
          · subst h2
            rw [ite_eq_right h1, ite_eq_left rfl, zero_sub, Int.cast_neg, abs_neg, hcard]
            exact le_add_of_nonneg_right (Real.exp_pos _).le
          · rw [ite_eq_right h1, ite_eq_right h2, sub_zero, Int.cast_zero, abs_zero, zero_mul]
            positivity
  · rw [← Fintype.sum_subtype_add_sum_subtype (fun I : CardCarrier_2 m (r * k) => UnivFilter4 I.1)]
    have hoff : ∑ I : {I : CardCarrier_2 m (r * k) // ¬UnivFilter4 I.1},
        ((m : ℝ) - I.1.1.card) *
          ((if UnivFilter4 I.1.1 then submSubm_2.wt (finProdEquiv I.1.1) else ℓ * I.1.1.card) -
            ℓ * I.1.1.card) = 0 :=
      sum_eq_zero fun I _ => by simp [I.2]
    rw [hoff, add_zero, ← (toFunInvFun_13 hm).symm.sum_comp]
    refine le_of_eq_of_le ?_ submSubm_2.total
    rw [← sum_coe_sort (addSubmonoidIffCoeff r m)]
    refine sum_congr rfl fun μ _ => ?_
    have hμ := kBound_12 hm μ.2
    simp [toFunInvFun_13, unfoldAux_21 hμ, univFilter_13 hμ, cardDegree hμ]
/-- 由hkConstantCoeff推出该结论。 -/
theorem germAux_2 : NumberFieldFinProdFinEquivCond := hkConstantCoeff
end Arithmetic.AllDegreesForm
end
end

/- P.M64582 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.LeDualIffMonotoneOnPosLog
open NumberField Module
variable {F : Type} [Field F] [NumberField F]
/-- 组合各分量定义idealAux_23。 -/
def idealAux_23 (x : F) : Ideal (𝓞 F) :=
  { carrier := {s | TraceHouseCond (id : 𝓞 F → 𝓞 F) ((s : F) * x)}, add_mem' := by
      intro a b ha hb
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      intro i
      obtain ⟨m, hm⟩ := ha i
      obtain ⟨n, hn⟩ := hb i
      refine ⟨m + n, ?_⟩
      simp only [id] at hm hn ⊢
      push_cast
      rw [add_mul, add_mul, map_add, hm, hn]
    zero_mem' := by
      simp only [Set.mem_ofPred_eq]
      intro i
      exact ⟨0, by simp⟩
    smul_mem' := by
      intro c s hs
      simp only [Set.mem_ofPred_eq] at hs ⊢
      intro i
      obtain ⟨m, hm⟩ := hs (c * i)
      refine ⟨m, ?_⟩
      simp only [id, smul_eq_mul] at hm ⊢
      push_cast at hm ⊢
      rw [← hm]
      congr 1
      ring }
/-- 由定义得属于idealAux_23。 -/
lemma iffIdeal {x : F} {s : 𝓞 F} :
    s ∈ idealAux_23 x ↔ TraceHouseCond (id : 𝓞 F → 𝓞 F) ((s : F) * x) := Iff.rfl
/-- 整理多项式得TraceHouseCond。 -/
lemma subMulMapSubMap {x y : F} (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x)
    (hy : TraceHouseCond (id : 𝓞 F → 𝓞 F) y) : TraceHouseCond (id : 𝓞 F → 𝓞 F) (x - y) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩
/-- 整理多项式得乘积的上界。 -/
lemma idealBound_20 (x y : F) : idealAux_23 x * idealAux_23 (x + y) ≤ idealAux_23 y := by
  rw [Ideal.mul_le]
  intro r hr s hs
  have h1 : r * s ∈ idealAux_23 x := Ideal.mul_mem_right s _ hr
  have h2 : r * s ∈ idealAux_23 (x + y) := Ideal.mul_mem_left _ r hs
  rw [iffIdeal] at h1 h2 ⊢
  have h3 := subMulMapSubMap h2 h1
  rwa [show ((r * s : 𝓞 F) : F) * (x + y) - ((r * s : 𝓞 F) : F) * x =
    ((r * s : 𝓞 F) : F) * y by ring] at h3
/-- 借助单调性证明判别式至少为一。 -/
lemma oneLeNorm_5 {z : F} (hz : z ≠ 0) {J : Ideal (𝓞 F)} (hJA : J ≠ ⊥)
    (hle : J ≤ idealAux_23 z) :
    1 ≤ |(Algebra.norm ℚ z : ℝ)| * (Ideal.absNorm J : ℝ) * |(discr F : ℝ)| := by
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) with hIdef
  have hI : I ≠ 0 := by
    rw [hIdef, ne_eq, FractionalIdeal.coeIdeal_eq_zero]
    exact hJA
  have ht : ∀ a ∈ I, Algebra.trace ℚ F (z * a) ∈ (algebraMap ℤ ℚ).range := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 ha
    obtain ⟨m, hm⟩ := (hle hs) 1
    refine ⟨m, ?_⟩
    rw [eq_intCast, ← hm]
    change Algebra.trace ℚ F ((s : F) * z * ((1 : 𝓞 F) : F)) = Algebra.trace ℚ F (z * (s : F))
    congr 1
    rw [show ((1 : 𝓞 F) : F) = 1 from rfl, mul_one, mul_comm]
  have hmem : z ∈ FractionalIdeal.dual ℤ ℚ I :=
    (FractionalIdeal.mem_dual hI).2 (by simpa [Algebra.traceForm_apply] using ht)
  have h1 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z * I ≤
      FractionalIdeal.dual ℤ ℚ 1 :=
    (FractionalIdeal.le_dual_iff ℤ ℚ hI).1 (FractionalIdeal.spanSingleton_le_iff_mem.2 hmem)
  have hd := coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)
  have hNeA : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hX : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z * I *
      ↑(differentIdeal ℤ (𝓞 F)) ≤ 1 := by
    calc _ ≤ FractionalIdeal.dual ℤ ℚ 1 * ↑(differentIdeal ℤ (𝓞 F)) := by gcongr
      _ = 1 := by rw [hd, mul_inv_cancel₀ hNeA]
  obtain ⟨P, hP⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hX
  have hClosedBallMembership : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z * I *
      ↑(differentIdeal ℤ (𝓞 F)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ hI) ?_
    · rwa [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
    · rw [hd]
      exact inv_ne_zero hNeA
  have hP0 : P ≠ ⊥ := by
    rintro rfl
    exact hClosedBallMembership (by rw [← hP]; simp)
  have h4 : (1 : ℚ) ≤ Ideal.absNorm P :=
    by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 hP0)
  rw [← FractionalIdeal.coeIdeal_absNorm (K := F), hP, map_mul, map_mul,
    FractionalIdeal.absNorm_span_singleton, hIdef, FractionalIdeal.coeIdeal_absNorm,
    FractionalIdeal.coeIdeal_absNorm, NumberField.absNorm_differentIdeal F (𝓞 F)] at h4
  have h5 : ((1 : ℚ) : ℝ) ≤ ((|Algebra.norm ℚ z| * (Ideal.absNorm J : ℚ) *
      ((discr F).natAbs : ℚ) : ℚ) : ℝ) := by exact_mod_cast h4
  simpa [Nat.cast_natAbs] using h5
/-- 要求idealAux_23不等。 -/
def FlatH (R ε D : ℝ) (g y : F) : Prop := idealAux_23 y ≠ ⊥ ∧
  Real.log (Ideal.absNorm (idealAux_23 y)) +
    ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤ finrank ℚ F * D
/-- 用外延性验证所需的y存在。 -/
lemma existsIdealIdeal {g : F} {R ε D : ℝ} (h : IdealLogCond g R ε D) :
    ∃ y, FlatH R ε D g y := by
  obtain ⟨y, I, hI, hmem, hle⟩ := h
  have toExtAux_21 : I = idealAux_23 y := Ideal.ext fun s => (hmem s).trans iffIdeal.symm
  subst toExtAux_21
  exact ⟨y, hI, hle⟩
/-- 逐步推得指数的上界。 -/
lemma xLeExp_8 (x : ℝ) : x ≤ Real.exp (Real.posLog x) := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (Real.exp_pos _).le
  · calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
      _ ≤ Real.exp (Real.posLog x) := by
        rw [Real.exp_le_exp, Real.posLog_def]
        exact le_max_right _ _
/-- 清分母后证明指数的上界。 -/
lemma tLeExp {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    t ≤ ε / R * Real.exp (Real.posLog (R * t / ε)) := by
  have h := xLeExp_8 (R * t / ε)
  calc t = ε / R * (R * t / ε) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
/-- 整理多项式得TraceHouseCond。 -/
lemma subMulMapSubMap_2 {x y : F} (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x)
    (hy : TraceHouseCond (id : 𝓞 F → 𝓞 F) y) : TraceHouseCond (id : 𝓞 F → 𝓞 F) (x - y) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩
/-- 由多项式不等式推出对数非负。 -/
lemma finrankBound_10 {D : ℝ} (hD : 2 * logAux_4 F + 5 ≤ D) :
    0 ≤ logRootDiscriminant F ∧ 0 ≤ Real.log (3 * finrankExp F) ∧ 2 * logRootDiscriminant F + 5 ≤ D ∧
      2 * Real.log (3 * finrankExp F) + 5 ≤ D := by
  have h1 : 0 ≤ logRootDiscriminant F := by
    unfold logRootDiscriminant
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    have h := NumberField.discr_ne_zero F
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h
  have h2 : 0 ≤ Real.log (3 * finrankExp F) := by
    apply Real.log_nonneg
    unfold finrankExp
    have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr Module.finrank_pos
    have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp h1
    have hd2Core : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    nlinarith [mul_le_mul hd2Core he zero_le_one (by positivity)]
  have hds : logAux_4 F = Real.log (3 * finrankExp F) + logRootDiscriminant F := rfl
  exact ⟨h1, h2, by linarith, by linarith⟩
/-- 用反证法证明y₃恒等式。 -/
lemma addEq_197 {D ε : ℝ} (hD : 2 * logAux_4 F + 5 ≤ D) (hε : 0 < ε) (hSubMemPow : ε ≤ 1)
    {g₁ g₂ y₁ y₂ y₃ : F} (h₁ : FlatH (Real.exp (7 * D)) ε D g₁ y₁)
    (h₂ : FlatH (Real.exp (7 * D)) ε D g₂ y₂) (h₃ : FlatH (Real.exp (7 * D)) ε D (g₁ + g₂) y₃) :
    y₃ = y₁ + y₂ := by
  obtain ⟨hf₁, hf₂, hPowBd73, hPowBd75⟩ := finrankBound_10 hD
  obtain ⟨hI₁, hb₁⟩ := h₁
  obtain ⟨hI₂, hb₂⟩ := h₂
  obtain ⟨hI₃, hMul15⟩ := h₃
  set R := Real.exp (7 * D) with hSubmCondEqMaxSubm
  have hR : 0 < R := Real.exp_pos _
  by_contra hNeA
  set z := y₃ - y₁ - y₂ with hz
  have hz0Aux : z ≠ 0 := fun h => hNeA (by rw [hz] at h; linear_combination h)
  have hJ0Aux : idealAux_23 y₁ * idealAux_23 y₂ * idealAux_23 y₃ ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot, Ideal.mul_eq_bot]
    tauto
  have hle : idealAux_23 y₁ * idealAux_23 y₂ * idealAux_23 y₃ ≤ idealAux_23 z := by
    intro s hs
    have hUnionEq : s ∈ idealAux_23 y₁ * idealAux_23 y₂ :=
      Ideal.mul_le_left (I := idealAux_23 y₁ * idealAux_23 y₂) (J := idealAux_23 y₃) hs
    have e1 : s ∈ idealAux_23 y₁ := Ideal.mul_le_left (I := idealAux_23 y₁) (J := idealAux_23 y₂) hUnionEq
    have e2 : s ∈ idealAux_23 y₂ := Ideal.mul_le_right (I := idealAux_23 y₁) (J := idealAux_23 y₂) hUnionEq
    have e3A : s ∈ idealAux_23 y₃ :=
      Ideal.mul_le_right (I := idealAux_23 y₁ * idealAux_23 y₂) (J := idealAux_23 y₃) hs
    rw [iffIdeal] at e1 e2 e3A ⊢
    rw [hz, mul_sub, mul_sub]
    exact subMulMapSubMap_2 (subMulMapSubMap_2 e3A e1) e2
  have hlowAux := oneLeNorm_5 hz0Aux hJ0Aux hle
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hw : ∀ w : InfinitePlace F, Real.log (w z) ≤ Real.log 3 + Real.log ε - 7 * D +
      (Real.posLog (R * w (g₁ - y₁) / ε) + Real.posLog (R * w (g₂ - y₂) / ε) +
        Real.posLog (R * w (g₁ + g₂ - y₃) / ε)) := by
    intro w
    have hwz : 0 < w z := InfinitePlace.pos_iff.mpr hz0Aux
    have e : z = (g₁ - y₁) + (g₂ - y₂) - (g₁ + g₂ - y₃) := by rw [hz]; ring
    have htriAux : w z ≤ w (g₁ - y₁) + w (g₂ - y₂) + w (g₁ + g₂ - y₃) := by
      rw [← InfinitePlace.norm_embedding_eq w z, ← InfinitePlace.norm_embedding_eq w (g₁ - y₁),
        ← InfinitePlace.norm_embedding_eq w (g₂ - y₂),
        ← InfinitePlace.norm_embedding_eq w (g₁ + g₂ - y₃), e,
        map_sub w.embedding ((g₁ - y₁) + (g₂ - y₂)), map_add]
      exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    set p₁ := Real.posLog (R * w (g₁ - y₁) / ε)
    set p₂ := Real.posLog (R * w (g₂ - y₂) / ε)
    set p₃ := Real.posLog (R * w (g₁ + g₂ - y₃) / ε)
    have q₁ : 0 ≤ p₁ := Real.posLog_nonneg
    have q₂ : 0 ≤ p₂ := Real.posLog_nonneg
    have q₃ : 0 ≤ p₃ := Real.posLog_nonneg
    have k₁ : Real.exp p₁ ≤ Real.exp (p₁ + p₂ + p₃) := Real.exp_le_exp.mpr (by linarith)
    have k₂ : Real.exp p₂ ≤ Real.exp (p₁ + p₂ + p₃) := Real.exp_le_exp.mpr (by linarith)
    have k₃ : Real.exp p₃ ≤ Real.exp (p₁ + p₂ + p₃) := Real.exp_le_exp.mpr (by linarith)
    have hNNRealEq_7 : 0 ≤ ε / R := by positivity
    have hupAux : w z ≤ 3 * (ε / R) * Real.exp (p₁ + p₂ + p₃) := by
      have a₁ := tLeExp (t := w (g₁ - y₁)) hR hε
      have a₂ := tLeExp (t := w (g₂ - y₂)) hR hε
      have a₃ := tLeExp (t := w (g₁ + g₂ - y₃)) hR hε
      have b₁ := mul_le_mul_of_nonneg_left k₁ hNNRealEq_7
      have b₂ := mul_le_mul_of_nonneg_left k₂ hNNRealEq_7
      have b₃ := mul_le_mul_of_nonneg_left k₃ hNNRealEq_7
      linarith
    calc Real.log (w z) ≤ Real.log (3 * (ε / R) * Real.exp (p₁ + p₂ + p₃)) :=
          Real.log_le_log hwz hupAux
      _ = Real.log 3 + Real.log ε - 7 * D + (p₁ + p₂ + p₃) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
            Real.log_mul (by norm_num) (by positivity), Real.log_div hε.ne' hR.ne', hSubmCondEqMaxSubm,
            Real.log_exp]
          ring
  have hnorm : Real.log |(Algebra.norm ℚ z : ℝ)| =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w z) := by
    have hp : ∏ w : InfinitePlace F, w z ^ w.mult = |(Algebra.norm ℚ z : ℝ)| := by
      rw [InfinitePlace.prod_eq_abs_norm]
      push_cast
      rfl
    rw [← hp, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hz0Aux).ne')]
    simp only [Real.log_pow]
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w z) ≤
      (finrank ℚ F : ℝ) * (Real.log 3 + Real.log ε - 7 * D) +
        ((∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (R * w (g₁ - y₁) / ε)) +
        (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (R * w (g₂ - y₂) / ε)) +
        (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (R * w (g₁ + g₂ - y₃) / ε))) := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w z) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log 3 + Real.log ε - 7 * D +
          (Real.posLog (R * w (g₁ - y₁) / ε) + Real.posLog (R * w (g₂ - y₂) / ε) +
            Real.posLog (R * w (g₁ + g₂ - y₃) / ε))) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hw w) (Nat.cast_nonneg _)
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmult]
  have inlInr : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → (0 : ℝ) < Ideal.absNorm I := fun I hI =>
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]))
  have hLog9 : Real.log (Ideal.absNorm (idealAux_23 y₁ * idealAux_23 y₂ * idealAux_23 y₃)) =
      Real.log (Ideal.absNorm (idealAux_23 y₁)) +
      Real.log (Ideal.absNorm (idealAux_23 y₂)) + Real.log (Ideal.absNorm (idealAux_23 y₃)) := by
    rw [map_mul, map_mul, Nat.cast_mul, Nat.cast_mul,
      Real.log_mul (mul_pos (inlInr _ hI₁) (inlInr _ hI₂)).ne' (inlInr _ hI₃).ne',
      Real.log_mul (inlInr _ hI₁).ne' (inlInr _ hI₂).ne']
  have hDiscrDistinct : (0 : ℝ) < |(discr F : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))
  have hLogEqLogNonneg_3 : Real.log |(discr F : ℝ)| = (finrank ℚ F : ℝ) * logRootDiscriminant F := by
    unfold logRootDiscriminant
    field_simp
  have hz' : (0 : ℝ) < |(Algebra.norm ℚ z : ℝ)| := by
    apply abs_pos.mpr
    exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hz0Aux)
  have hLogNonneg : 0 ≤ Real.log |(Algebra.norm ℚ z : ℝ)| +
      Real.log (Ideal.absNorm (idealAux_23 y₁ * idealAux_23 y₂ * idealAux_23 y₃)) +
      Real.log |(discr F : ℝ)| := by
    rw [← Real.log_mul hz'.ne' (inlInr _ hJ0Aux).ne',
      ← Real.log_mul (mul_pos hz' (inlInr _ hJ0Aux)).ne' hDiscrDistinct.ne']
    exact Real.log_nonneg hlowAux
  have realAux_36 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hLogBound_69 : Real.log ε ≤ 0 := Real.log_nonpos hε.le hSubMemPow
  have hK : Real.log 3 + Real.log ε - 7 * D + 3 * D + logRootDiscriminant F < 0 := by linarith
  have hFinrankLeFactorial := mul_neg_of_pos_of_neg hd hK
  have hexpAux : (finrank ℚ F : ℝ) * (Real.log 3 + Real.log ε - 7 * D + 3 * D + logRootDiscriminant F) =
      (finrank ℚ F : ℝ) * (Real.log 3 + Real.log ε - 7 * D) + 3 * ((finrank ℚ F : ℝ) * D) +
        (finrank ℚ F : ℝ) * logRootDiscriminant F := by ring
  linarith
/-- 分情形证明交的上界。 -/
lemma powBoundAux_514 (P Q : Ideal (𝓞 F)) (n : ℕ) : P ^ n ⊓ Q ^ n ≤ (P ⊓ Q) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  by_cases hG : P ⊔ Q = ⊥
  · have hP : P = ⊥ := le_bot_iff.mp (hG ▸ le_sup_left)
    exact (inf_le_left.trans ((Ideal.pow_le_self hn.ne').trans (le_of_eq hP))).trans bot_le
  have hG0Aux : P ⊔ Q ≠ 0 := by rwa [Ideal.zero_eq_bot]
  obtain ⟨P', hP'⟩ := Ideal.dvd_iff_le.mpr (le_sup_left : P ≤ P ⊔ Q)
  obtain ⟨Q', hQ'⟩ := Ideal.dvd_iff_le.mpr (le_sup_right : Q ≤ P ⊔ Q)
  have hcop : P' ⊔ Q' = ⊤ := by
    have h1 : (P ⊔ Q) * (P' ⊔ Q') = (P ⊔ Q) * ⊤ := by
      rw [Ideal.mul_sup, ← hP', ← hQ', Ideal.mul_top]
    exact mul_left_cancel₀ hG0Aux h1
  have hX : P ^ n ⊓ Q ^ n ≤ (P ⊔ Q) ^ n := inf_le_left.trans (Ideal.pow_right_mono le_sup_left n)
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.mpr hX
  have hPolyDvdG : (P ⊔ Q) ^ n ≠ 0 := pow_ne_zero _ hG0Aux
  have scaleAux_5 : C ≤ P' ^ n := by
    have h2 : (P ⊔ Q) ^ n * P' ^ n ∣ (P ⊔ Q) ^ n * C := by
      rw [← hC, ← mul_pow, ← hP']
      exact Ideal.dvd_iff_le.mpr inf_le_left
    exact Ideal.dvd_iff_le.mp ((mul_dvd_mul_iff_left hPolyDvdG).mp h2)
  have placeAux_29 : C ≤ Q' ^ n := by
    have h2 : (P ⊔ Q) ^ n * Q' ^ n ∣ (P ⊔ Q) ^ n * C := by
      rw [← hC, ← mul_pow, ← hQ']
      exact Ideal.dvd_iff_le.mpr inf_le_right
    exact Ideal.dvd_iff_le.mp ((mul_dvd_mul_iff_left hPolyDvdG).mp h2)
  have hPowEqBy_201 : C ≤ P' ^ n * Q' ^ n := by
    rw [Ideal.mul_eq_inf_of_isCoprime
      (Ideal.isCoprime_iff_sup_eq.mpr (Ideal.pow_sup_pow_eq_top hcop))]
    exact le_inf scaleAux_5 placeAux_29
  have hle : (P ⊔ Q) * P' * Q' ≤ P ⊓ Q := by
    refine le_inf ?_ ?_
    · rw [← hP']
      exact Ideal.mul_le_left
    · rw [mul_right_comm, ← hQ']
      exact Ideal.mul_le_left
  calc P ^ n ⊓ Q ^ n = (P ⊔ Q) ^ n * C := hC
    _ ≤ (P ⊔ Q) ^ n * (P' ^ n * Q' ^ n) := Ideal.mul_mono_right hPowEqBy_201
    _ = ((P ⊔ Q) * P' * Q') ^ n := by rw [mul_pow, mul_pow, mul_assoc]
    _ ≤ (P ⊓ Q) ^ n := Ideal.pow_right_mono hle n
/-- 用归纳法证明属于给定集合。 -/
lemma prodBound_15 {R ι : Type} [CommSemiring R] (s : Finset ι) (f g : ι → Ideal R)
    (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Ideal.mul_mono (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 用归纳法证明属于s.powerset。 -/
lemma powersetLeInf (s : Finset F) (y : F → F) (b : F) :
    ∏ t ∈ s.powerset, idealAux_23 (b + ∑ g ∈ t, y g) ^ 2 ≤
      (s.inf fun g => idealAux_23 (y g)) ^ (2 ^ s.card) := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_powerset_insert ha, Finset.inf_insert, Finset.card_insert_of_notMem ha]
    have hinsCore : ∀ t ∈ s.powerset, idealAux_23 (b + ∑ g ∈ insert a t, y g) ^ 2 =
        idealAux_23 ((b + y a) + ∑ g ∈ t, y g) ^ 2 := by
      intro t ht
      have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
      rw [Finset.sum_insert hat, add_assoc]
    rw [Finset.prod_congr rfl hinsCore]
    refine le_trans (le_inf ?_ ?_) (powBoundAux_514 _ _ _)
    · rw [← Finset.prod_mul_distrib]
      have pair27 : ∀ t ∈ s.powerset, idealAux_23 (b + ∑ g ∈ t, y g) ^ 2 *
          idealAux_23 ((b + y a) + ∑ g ∈ t, y g) ^ 2 ≤ idealAux_23 (y a) ^ 2 := by
        intro t _
        rw [← mul_pow]
        refine Ideal.pow_right_mono ?_ 2
        have h3 : (b + y a) + ∑ g ∈ t, y g = (b + ∑ g ∈ t, y g) + y a := by ring
        rw [h3]
        exact idealBound_20 _ _
      refine (prodBound_15 _ _ _ pair27).trans (le_of_eq ?_)
      rw [Finset.prod_const, Finset.card_powerset, ← pow_mul, pow_succ']
    · rw [pow_succ, mul_two, pow_add]
      exact Ideal.mul_mono (ih b) (ih (b + y a))
omit [NumberField F] in
/-- 由多项式不等式推出基数的上界。 -/
lemma cardLePowerset (s : Finset F) (ζ : F → F) (b : F) (w : InfinitePlace F)
    {c : ℝ} (hc : 0 ≤ c) {g : F} (hg : g ∈ s) :
    2 ^ s.card * Real.posLog (c * w (ζ g) / 2) ≤
      2 * ∑ t ∈ s.powerset, Real.posLog (c * w (b + ∑ h ∈ t, ζ h)) := by
  classical
  have hg0 : g ∉ s.erase g := Finset.notMem_erase g s
  have hs : s = insert g (s.erase g) := (Finset.insert_erase hg).symm
  rw [hs, Finset.sum_powerset_insert hg0, Finset.card_insert_of_notMem hg0,
    ← Finset.sum_add_distrib]
  have key : ∀ t ∈ (s.erase g).powerset, Real.posLog (c * w (ζ g) / 2) ≤
      Real.posLog (c * w (b + ∑ h ∈ t, ζ h)) +
        Real.posLog (c * w (b + ∑ h ∈ insert g t, ζ h)) := by
    intro t ht
    have hgt : g ∉ t := fun h => hg0 (Finset.mem_powerset.1 ht h)
    rw [Finset.sum_insert hgt]
    set x := b + ∑ h ∈ t, ζ h with hx
    set x' := b + (ζ g + ∑ h ∈ t, ζ h) with hx'
    have heq : ζ g = x' + -x := by rw [hx, hx']; ring
    have htriAux : w (ζ g) ≤ w x' + w x := by
      have h1 := w.1.add_le x' (-x)
      rw [AbsoluteValue.map_neg] at h1
      rw [heq]
      exact h1
    have hw0 : 0 ≤ w (ζ g) := by positivity
    have hl : -1 ≤ c * w (ζ g) / 2 := by
      have : 0 ≤ c * w (ζ g) / 2 := by positivity
      linarith
    have hp0 := Real.posLog_nonneg (x := c * w x)
    have hConstantCoeffEqZero_3 := Real.posLog_nonneg (x := c * w x')
    rcases le_total (w (ζ g) / 2) (w x) with h | h
    · have : c * w (ζ g) / 2 ≤ c * w x := by nlinarith
      have := Real.monotoneOn_posLog hl (by simp only [Set.mem_Ici]; linarith) this
      linarith
    · have h2 : w (ζ g) / 2 ≤ w x' := by linarith
      have : c * w (ζ g) / 2 ≤ c * w x' := by nlinarith
      have := Real.monotoneOn_posLog hl (by simp only [Set.mem_Ici]; linarith) this
      linarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul] at hsum
  push_cast at hsum ⊢
  rw [pow_succ]
  nlinarith [Real.posLog_nonneg (x := c * w (ζ g) / 2)]
omit [NumberField F] in
/-- 用归纳法证明t.inf不等。 -/
lemma infNeBot (I : F → Ideal (𝓞 F)) (hI : ∀ g, I g ≠ ⊥) (t : Finset F) :
    t.inf I ≠ ⊥ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert g t _ ih =>
    rw [Finset.inf_insert]
    intro h
    have hle : I g * t.inf I ≤ I g ⊓ t.inf I := Ideal.mul_le_inf
    rw [h, le_bot_iff, Ideal.mul_eq_bot] at hle
    rcases hle with h' | h'
    · exact hI g h'
    · exact ih h'
/-- 由整数约束推出绝对范数的上界。 -/
lemma idealBound_22 {A B : Ideal (𝓞 F)} (hB : B ≠ ⊥) (hle : B ≤ A) (hNeA : B ≠ A) :
    2 * Ideal.absNorm A ≤ Ideal.absNorm B := by
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.2 hle
  have hCtop : C ≠ ⊤ := by
    rintro rfl
    exact hNeA (by rw [hC, Ideal.mul_top])
  have hC0Aux : C ≠ ⊥ := by
    rintro rfl
    exact hB (by rw [hC, Ideal.mul_bot])
  have h1 : Ideal.absNorm C ≠ 1 := fun h => hCtop (Ideal.absNorm_eq_one_iff.1 h)
  have h0 : Ideal.absNorm C ≠ 0 := fun h => hC0Aux (Ideal.absNorm_eq_zero_iff.1 h)
  have h2 : 2 ≤ Ideal.absNorm C := by omega
  rw [hC, map_mul, mul_comm 2]
  exact Nat.mul_le_mul_left _ h2
/-- 用归纳法证明所需的t存在。 -/
lemma cardLeInf (S : Set F) (I : F → Ideal (𝓞 F)) (hI : ∀ g, I g ≠ ⊥) (B : ℝ)
    (k : ℕ) (hk : B < 2 ^ k)
    (hbound : ∀ t : Finset F, (t : Set F) ⊆ S → t.card ≤ k → (Ideal.absNorm (t.inf I) : ℝ) ≤ B) :
    ∃ t : Finset F, (t : Set F) ⊆ S ∧ t.card ≤ k ∧ ∀ g ∈ S, t.inf I ≤ I g := by
  classical
  have step : ∀ j ≤ k, ∃ t : Finset F, (t : Set F) ⊆ S ∧ t.card ≤ j ∧
      (2 ^ j ≤ Ideal.absNorm (t.inf I) ∨ ∀ g ∈ S, t.inf I ≤ I g) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨∅, by simp, by simp, Or.inl (by simp)⟩
    | succ j ih =>
      intro hj
      obtain ⟨t, htS, htc, ht⟩ := ih (by omega)
      by_cases hallAux : ∀ g ∈ S, t.inf I ≤ I g
      · exact ⟨t, htS, by omega, Or.inr hallAux⟩
      rcases ht with ht | ht
      · simp only [not_forall, exists_prop] at hallAux
        obtain ⟨g, hgSCore, hg⟩ := hallAux
        refine ⟨insert g t, ?_, ?_, Or.inl ?_⟩
        · rw [Finset.coe_insert]
          exact Set.insert_subset hgSCore htS
        · exact (Finset.card_insert_le g t).trans (by omega)
        · rw [Finset.inf_insert]
          have hB : I g ⊓ t.inf I ≠ ⊥ := by
            have := infNeBot I hI (insert g t)
            rwa [Finset.inf_insert] at this
          have hNeA : I g ⊓ t.inf I ≠ t.inf I := by
            intro h
            exact hg (h ▸ inf_le_left)
          have := idealBound_22 hB inf_le_right hNeA
          rw [pow_succ]
          omega
      · exact absurd ht hallAux
  obtain ⟨t, htS, htc, ht⟩ := step k le_rfl
  refine ⟨t, htS, htc, ?_⟩
  rcases ht with ht | ht
  · have h1 := hbound t htS htc
    have h2 : ((2 : ℕ) ^ k : ℝ) ≤ (Ideal.absNorm (t.inf I) : ℝ) := by exact_mod_cast ht
    push_cast at h2
    linarith
  · exact ht
end Arithmetic.AllDegreesForm.LeDualIffMonotoneOnPosLog
end
end

/- P.M49718 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module LeDualIffMonotoneOnPosLog
section Lemmas
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明共轭绝对值的上界。 -/
private lemma houseLeR {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have hB : 0 ≤ B := by
    have h0 := h (InfinitePlace.mk φ)
    rw [InfinitePlace.apply] at h0
    exact (norm_nonneg _).trans h0
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun ψ => ?_
  rw [canonicalEmbedding.apply_at]
  have h1 := h (InfinitePlace.mk ψ)
  rwa [InfinitePlace.apply] at h1
/-- 逐步推得指数的上界。 -/
private lemma xLeExp_4 (x : ℝ) : x ≤ Real.exp (Real.posLog x) := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (Real.exp_pos _).le
  · calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
      _ ≤ Real.exp (Real.posLog x) := Real.exp_le_exp.mpr (le_max_right _ _)
/-- 清分母后证明所需的a存在。 -/
private lemma aNeInfinitePlace_2 {D ε : ℝ} (hD : 2 * logAux_4 F + 5 ≤ D) (hε : 0 < ε)
    (J : Ideal (𝓞 F)) (hJA : J ≠ ⊥) (Z : InfinitePlace F → ℝ) (hZImpl : ∀ w, 0 ≤ Z w)
    (hsum : Real.log (Ideal.absNorm J) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (Real.exp (7 * D) * Z w / (4 * ε)) ≤
        2 * finrank ℚ F * D) :
    ∃ a ∈ J, a ≠ 0 ∧ ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp (4 * D) ∧ w (a : F) * Z w ≤ ε := by
  obtain ⟨-, hLogEq_5, -, frameAux_9⟩ := finrankBound_10 hD
  have hμ : 0 < finrankExp F := by
    unfold finrankExp
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    positivity
  obtain ⟨p, hp⟩ : ∃ p : InfinitePlace F → ℝ,
      p = fun w => Real.posLog (Real.exp (4 * D) * Z w / ε) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : InfinitePlace F → ℝ,
      N = fun w => Real.exp (4 * D - p w - Real.log (3 * finrankExp F)) := ⟨_, rfl⟩
  have hNpos : ∀ w, 0 < N w := fun w => by rw [hN]; exact Real.exp_pos _
  have hPowEqExp : ∀ w, 3 * finrankExp F * N w = Real.exp (4 * D - p w) := by
    intro w
    rw [hN]
    dsimp only
    rw [Real.exp_sub (4 * D - p w), Real.exp_log (by positivity)]
    field_simp
  have hp0 : ∀ w, 0 ≤ p w := fun w => by rw [hp]; exact Real.posLog_nonneg
  have hJ0Aux : (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 := by
    simpa [FractionalIdeal.coeIdeal_eq_zero] using hJA
  have hInfinitePlaceEqFinrank_3 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have frameAux_25 : 5 ≤ D := by linarith
  have h4 : 4 * Real.exp (4 * D) ≤ Real.exp (7 * D) := by
    have he : Real.exp (7 * D) = Real.exp (3 * D) * Real.exp (4 * D) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : (4 : ℝ) ≤ Real.exp (3 * D) := by
      have := Real.add_one_le_exp (3 * D); linarith
    rw [he]
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  have hAevalEqPow : ∀ w, p w ≤ Real.posLog (Real.exp (7 * D) * Z w / (4 * ε)) := by
    intro w
    rw [hp]
    have hPointEq := hZImpl w
    apply Real.posLog_le_posLog
    · have : 0 ≤ Real.exp (4 * D) * Z w / ε := by positivity
      linarith
    · rw [div_le_div_iff₀ hε (by positivity)]
      have := mul_le_mul_of_nonneg_right h4 (mul_nonneg hPointEq hε.le)
      nlinarith
  have hnorm : ((FractionalIdeal.absNorm (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℚ) : ℝ) ≤
      ∏ w, N w ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm]
    have hNLeJ : (0 : ℝ) < Ideal.absNorm J := by
      exact_mod_cast Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hJA)
    have hprodA : ∏ w, N w ^ w.mult = Real.exp (∑ w : InfinitePlace F,
        (w.mult : ℝ) * (4 * D - p w - Real.log (3 * finrankExp F))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [hN]
      dsimp only
      rw [← Real.exp_nat_mul]
    rw [hprodA]
    push_cast
    have hexpAux : ∑ w : InfinitePlace F, (w.mult : ℝ) * (4 * D - p w - Real.log (3 * finrankExp F)) =
        finrank ℚ F * (4 * D - Real.log (3 * finrankExp F)) - ∑ w : InfinitePlace F,
          (w.mult : ℝ) * p w := by
      rw [← hInfinitePlaceEqFinrank_3, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * p w ≤ ∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.posLog (Real.exp (7 * D) * Z w / (4 * ε)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hAevalEqPow w) (Nat.cast_nonneg _)
    have hd0Aux : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    have hkeyAux : 0 ≤ (finrank ℚ F : ℝ) * (2 * D - Real.log (3 * finrankExp F)) :=
      mul_nonneg hd0Aux (by linarith)
    calc (Ideal.absNorm J : ℝ) = Real.exp (Real.log (Ideal.absNorm J)) := (Real.exp_log hNLeJ).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by rw [hexpAux]; nlinarith)
  obtain ⟨u, hu, hbal_2⟩ :=
    hnormValuePos F (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) N hJ0Aux hNpos hnorm
  obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu
  have hwa : ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp (4 * D - p w) := fun w => by
    rw [← hPowEqExp]; exact (hbal_2 w).2
  refine ⟨a, ha, ?_, fun w => ⟨?_, ?_⟩⟩
  · intro h0
    have finsuppStrictBd : InfinitePlace F := Classical.arbitrary _
    have h1 := (hbal_2 finsuppStrictBd).1
    rw [h0] at h1
    simp only [map_zero] at h1
    have := mul_pos hμ (hNpos finsuppStrictBd)
    linarith
  · exact (hwa w).trans (Real.exp_le_exp.mpr (by linarith [hp0 w]))
  · have hx' : p w = Real.posLog (Real.exp (4 * D) * Z w / ε) := by rw [hp]
    have h1 : w (a : F) * Z w ≤ Real.exp (4 * D - p w) * Z w :=
      mul_le_mul_of_nonneg_right (hwa w) (hZImpl w)
    have h2 : Real.exp (4 * D - p w) * Z w =
        (Real.exp (4 * D) * Z w / ε) * ε * Real.exp (- p w) := by
      rw [sub_eq_add_neg, Real.exp_add]; field_simp
    have h3 : (Real.exp (4 * D) * Z w / ε) * ε * Real.exp (- p w) ≤
        Real.exp (p w) * ε * Real.exp (- p w) := by
      rw [hx']
      gcongr
      exact xLeExp_4 _
    have h5 : Real.exp (p w) * ε * Real.exp (- p w) = ε := by
      rw [mul_comm (Real.exp (p w)), mul_assoc, ← Real.exp_add]; simp
    linarith
/-- 改写后证明idealAux_23恒等式。 -/
private lemma topEq_58 : idealAux_23 (0 : F) = ⊤ := by
  refine (Ideal.eq_top_iff_one _).2 ?_
  rw [iffIdeal]
  intro i
  exact ⟨0, by simp⟩
/-- 由多项式不等式推出差的上界。 -/
private lemma subLeExp_4 {R ε D : ℝ} (hR : 0 < R) (hε : 0 < ε) {g y : F}
    (h : FlatH R ε D g y) (w : InfinitePlace F) :
    w (g - y) ≤ ε / R * Real.exp (finrank ℚ F * D) := by
  obtain ⟨-, hb⟩ := h
  have hN : 0 ≤ Real.log (Ideal.absNorm (idealAux_23 y)) := Real.log_natCast_nonneg _
  have htermA : (w.mult : ℝ) * Real.posLog (R * w (g - y) / ε) ≤
      ∑ v : InfinitePlace F, v.mult * Real.posLog (R * v (g - y) / ε) :=
    Finset.single_le_sum
      (f := fun v : InfinitePlace F => (v.mult : ℝ) * Real.posLog (R * v (g - y) / ε))
      (fun v _ => mul_nonneg (by positivity) Real.posLog_nonneg) (Finset.mem_univ w)
  have hplAux : Real.posLog (R * w (g - y) / ε) ≤ finrank ℚ F * D := by
    have h1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    have h0 := Real.posLog_nonneg (x := R * w (g - y) / ε)
    nlinarith
  have hx0 : 0 ≤ w (g - y) := apply_nonneg w _
  rcases hx0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have hq : 0 < R * w (g - y) / ε := by positivity
    have diffExp : Real.log (R * w (g - y) / ε) ≤ finrank ℚ F * D := by
      rw [Real.posLog_apply] at hplAux
      exact le_trans (le_max_right _ _) hplAux
    have hexpAux : R * w (g - y) / ε ≤ Real.exp (finrank ℚ F * D) := by
      rw [← Real.exp_log hq]; exact Real.exp_le_exp.2 diffExp
    rw [div_le_iff₀ hε] at hexpAux
    rw [div_mul_eq_mul_div, le_div_iff₀ hR]
    nlinarith
/-- 由线性关系推出对数的上界。 -/
private lemma logLeFinrank_8 {R ε D : ℝ} (hR : 0 < R) (hε : 0 < ε) (t : Finset F) (y : F → F)
    (ht : ∀ u ∈ t.powerset, FlatH R ε D (∑ g ∈ u, g) (∑ g ∈ u, y g))
    (V : InfinitePlace F → ℝ) (hV : ∀ w, V w = 0 ∨ ∃ g ∈ t, 0 ≤ V w ∧ V w ≤ w (g - y g)) :
    Real.log (Ideal.absNorm (t.inf fun g => idealAux_23 (y g))) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (R * V w / (2 * ε)) ≤ 2 * finrank ℚ F * D := by
  have hN : (0 : ℝ) < 2 ^ t.card := by positivity
  have hideal_2 : (2 : ℝ) ^ t.card * Real.log (Ideal.absNorm (t.inf fun g => idealAux_23 (y g))) ≤
      2 * ∑ u ∈ t.powerset, Real.log (Ideal.absNorm (idealAux_23 (∑ g ∈ u, y g))) := by
    have hle := powersetLeInf t y 0
    simp only [zero_add] at hle
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
    simp only [map_pow, map_prod] at hdvd
    have hprodA : (∏ u ∈ t.powerset, Ideal.absNorm (idealAux_23 (∑ g ∈ u, y g)) ^ 2) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro u hu
      exact pow_ne_zero _ fun h => (ht u hu).1 (Ideal.absNorm_eq_zero_iff.1 h)
    have hpos := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hprodA hdvd)
    have hle' := Nat.le_of_dvd (Nat.pos_of_ne_zero hprodA) hdvd
    have hIdealBound_2 : ((Ideal.absNorm (t.inf fun g => idealAux_23 (y g)) ^ 2 ^ t.card : ℕ) : ℝ) ≤
        ((∏ u ∈ t.powerset, Ideal.absNorm (idealAux_23 (∑ g ∈ u, y g)) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hle'
    have diffExp := Real.log_le_log (by exact_mod_cast hpos) hIdealBound_2
    push_cast at diffExp
    rw [Real.log_pow, Real.log_prod] at diffExp
    · simp only [Real.log_pow] at diffExp
      rw [Finset.mul_sum]
      push_cast at diffExp
      exact diffExp
    · intro u hu
      exact pow_ne_zero _ (by exact_mod_cast fun h => (ht u hu).1 (Ideal.absNorm_eq_zero_iff.1 h))
  have hOverBd : ∀ w : InfinitePlace F, (2 : ℝ) ^ t.card * Real.posLog (R * V w / (2 * ε)) ≤
      2 * ∑ u ∈ t.powerset, Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε) := by
    intro w
    rcases hV w with h0 | ⟨g, hg, hV0, hVg⟩
    · rw [h0]
      simp only [mul_zero, zero_div, Real.posLog_zero]
      exact mul_nonneg zero_le_two (Finset.sum_nonneg fun u _ => Real.posLog_nonneg)
    · have hc : 0 ≤ R / ε := by positivity
      have key := cardLePowerset        t (fun h => h - y h) 0 w hc hg
      have h1 : Real.posLog (R * V w / (2 * ε)) ≤ Real.posLog (R / ε * w (g - y g) / 2) := by
        apply Real.posLog_le_posLog
        · have : 0 ≤ R * V w / (2 * ε) := by positivity
          linarith
        · rw [show R * V w / (2 * ε) = R / ε * V w / 2 by ring]
          gcongr
      have h2 : ∀ u ∈ t.powerset, Real.posLog (R / ε * w (0 + ∑ h ∈ u, (h - y h))) =
          Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε) := by
        intro u _
        rw [zero_add, Finset.sum_sub_distrib]
        ring_nf
      rw [Finset.sum_congr rfl h2] at key
      calc (2 : ℝ) ^ t.card * Real.posLog (R * V w / (2 * ε))
          ≤ 2 ^ t.card * Real.posLog (R / ε * w (g - y g) / 2) := by gcongr
        _ ≤ _ := key
  have hSumMemPowerset : ∑ u ∈ t.powerset, (Real.log (Ideal.absNorm (idealAux_23 (∑ g ∈ u, y g))) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) *
        Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε)) ≤
      2 ^ t.card * (finrank ℚ F * D) := by
    calc _ ≤ ∑ u ∈ t.powerset, ((finrank ℚ F : ℝ) * D) :=
          Finset.sum_le_sum fun u hu => (ht u hu).2
      _ = _ := by rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; ring
  have hmainA : (2 : ℝ) ^ t.card * (Real.log (Ideal.absNorm (t.inf fun g => idealAux_23 (y g))) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (R * V w / (2 * ε))) ≤
      2 ^ t.card * (2 * finrank ℚ F * D) := by
    rw [mul_add, Finset.mul_sum]
    calc _ ≤ 2 * ∑ u ∈ t.powerset, Real.log (Ideal.absNorm (idealAux_23 (∑ g ∈ u, y g))) +
          ∑ w : InfinitePlace F, (w.mult : ℝ) *
            (2 * ∑ u ∈ t.powerset, Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε)) := by
          refine add_le_add hideal_2 (Finset.sum_le_sum fun w _ => ?_)
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hOverBd w) (by positivity)
      _ = 2 * ∑ u ∈ t.powerset, (Real.log (Ideal.absNorm (idealAux_23 (∑ g ∈ u, y g))) +
          ∑ w : InfinitePlace F, (w.mult : ℝ) *
            Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε)) := by
          rw [Finset.sum_add_distrib, mul_add]
          congr 1
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * (2 ^ t.card * (finrank ℚ F * D)) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left hmainA hN
/-- 用归纳法证明FlatH。 -/
private lemma expMemSum {S : Set F} {D ε : ℝ} (hD : 2 * logAux_4 F + 5 ≤ D) (hε : 0 < ε)
    (hSubMemPow : ε ≤ 1) (y : F → F) (hy : ∀ g ∈ S, FlatH (Real.exp (7 * D)) ε D g (y g))
    (hB : ∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
      ∃ z, FlatH (Real.exp (7 * D)) ε D (∑ g ∈ t, g) z)
    (t : Finset F) (ht : (t : Set F) ⊆ S) (hc : (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1) :
    FlatH (Real.exp (7 * D)) ε D (∑ g ∈ t, g) (∑ g ∈ t, y g) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h5 : (5 : ℝ) ≤ D := by obtain ⟨h1, -, h2, -⟩ := finrankBound_10 hD; linarith
    have hd0Aux : (0 : ℝ) ≤ finrank ℚ F := by positivity
    obtain ⟨z, hz⟩ := hB ∅ (by simp) (by simp; nlinarith)
    have h0 : FlatH (Real.exp (7 * D)) ε D ((0 : F) + 0) z := by simpa using hz
    have := addEq_197 hD hε hSubMemPow hz hz h0
    have hz0Aux : z = 0 := by simpa using this
    simpa [hz0Aux] using hz
  | insert a t ha ih =>
    have htsAux : (t : Set F) ⊆ S := fun x hx => ht (by simp [hx])
    have hct : (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 := by
      refine le_trans ?_ hc
      exact_mod_cast Finset.card_le_card (Finset.subset_insert a t)
    obtain ⟨z, hz⟩ := hB (insert a t) ht hc
    rw [Finset.sum_insert ha] at hz ⊢
    have hz' := addEq_197 hD hε hSubMemPow (hy a (ht (by simp))) (ih htsAux hct) hz
    rw [Finset.sum_insert ha, ← hz']
    exact hz
end Lemmas
/-- 分情形证明NumberFieldLogCond_2。 -/
theorem mvPolyAux_128 : NumberFieldLogCond_2 := by
  intro F _ _ S D ε hD hε hSubMemPow hS
  classical
  obtain ⟨hdisc, hcov, hD1, hD2Core⟩ := finrankBound_10 hD
  set R := Real.exp (7 * D) with hSubmCondEqMaxSubm
  have hR : 0 < R := Real.exp_pos _
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hB : ∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
      ∃ z, FlatH R ε D (∑ g ∈ t, g) z := fun t ht hc => existsIdealIdeal (hS t ht hc)
  have hsingle : ∀ g ∈ S, ∃ z, FlatH R ε D g z := by
    intro g hg
    obtain ⟨z, hz⟩ := hB {g} (by simpa using hg) (by simp; nlinarith)
    exact ⟨z, by simpa using hz⟩
  set y : F → F := fun g => if h : g ∈ S then Classical.choose (hsingle g h) else 0 with hydef
  have hy : ∀ g ∈ S, FlatH R ε D g (y g) := by
    intro g hg
    simp only [hydef, hg, ↓reduceDIte]
    exact Classical.choose_spec (hsingle g hg)
  have hI : ∀ g, idealAux_23 (y g) ≠ ⊥ := by
    intro g
    by_cases hg : g ∈ S
    · exact (hy g hg).1
    · simp [hydef, hg, topEq_58]
  have hsum := expMemSum hD hε hSubMemPow y hy hB
  rcases S.eq_empty_or_nonempty with hSe | hNeA
  · refine ⟨1, one_ne_zero, houseLeR fun w => ?_, by simp [hSe]⟩
    simpa using Real.one_le_exp (by linarith)
  have hbdd : ∀ w : InfinitePlace F, BddAbove ((fun g => w (g - y g)) '' S) := by
    intro w
    refine ⟨ε / R * Real.exp (finrank ℚ F * D), ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact subLeExp_4 hR hε (hy g hg) w
  set Z : InfinitePlace F → ℝ := fun w => sSup ((fun g => w (g - y g)) '' S) with spaceAux_38
  have hSubEq_21 : ∀ w, ∀ g ∈ S, w (g - y g) ≤ Z w :=
    fun w g hg => le_csSup (hbdd w) ⟨g, hg, rfl⟩
  have hZ0 : ∀ w, 0 ≤ Z w := by
    intro w
    obtain ⟨g, hg⟩ := hNeA
    exact le_trans (by positivity) (hSubEq_21 w g hg)
  have hEvalEqZero : ∀ w : InfinitePlace F, ∃ g ∈ S, Z w / 2 ≤ w (g - y g) := by
    intro w
    rcases (hZ0 w).eq_or_lt with h0 | hpos
    · obtain ⟨g, hg⟩ := hNeA
      exact ⟨g, hg, by rw [← h0]; simp⟩
    · obtain ⟨_, ⟨g, hg, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup (hNeA.image _) (show Z w / 2 < Z w by linarith)
      exact ⟨g, hg, hlt.le⟩
  choose subA6 posLogAux_4 hEvalEqZero using hEvalEqZero
  set k₀ : ℕ := ⌈3 * finrank ℚ F * D⌉₊ with hk₀
  have hFinrankEq_29 : (k₀ : ℝ) ≤ 3 * finrank ℚ F * D + 1 :=
    (Nat.ceil_lt_add_one (by nlinarith)).le
  have hCardLeFinrank : ∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
      Real.log (Ideal.absNorm (t.inf fun g => idealAux_23 (y g))) ≤ 2 * finrank ℚ F * D := by
    intro t ht hc
    have := logLeFinrank_8 hR hε t y
      (fun u hu => hsum u (fun x hx => ht (Finset.mem_powerset.1 hu hx))
        (le_trans (by exact_mod_cast Finset.card_le_card (Finset.mem_powerset.1 hu)) hc))
      (fun _ => 0) (fun _ => Or.inl rfl)
    simpa using this
  obtain ⟨t₀, hIdeal_7, hToNNRealEqCoeToNNReal_6, ht₀⟩ := cardLeInf S (fun g => idealAux_23 (y g)) hI
    (Real.exp (2 * finrank ℚ F * D)) k₀ (by
      have hDBound : 0 < (finrank ℚ F : ℝ) * D := by nlinarith
      have hl : (2 : ℝ) / 3 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hk : 3 * (finrank ℚ F : ℝ) * D ≤ k₀ := Nat.le_ceil _
      calc Real.exp (2 * finrank ℚ F * D) < Real.exp (Real.log 2 * k₀) :=
            Real.exp_lt_exp.2 (by nlinarith)
        _ = 2 ^ k₀ := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]) (by
      intro t ht hc
      have hpos : 0 < (Ideal.absNorm (t.inf fun g => idealAux_23 (y g)) : ℝ) :=
        Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h =>
          infNeBot _ hI _ (Ideal.absNorm_eq_zero_iff.1 h))
      have := hCardLeFinrank t ht (by
        have : (t.card : ℝ) ≤ k₀ := by exact_mod_cast hc
        nlinarith)
      calc (Ideal.absNorm (t.inf fun g => idealAux_23 (y g)) : ℝ)
          = Real.exp (Real.log (Ideal.absNorm (t.inf fun g => idealAux_23 (y g)))) :=
            (Real.exp_log hpos).symm
        _ ≤ Real.exp (2 * finrank ℚ F * D) := Real.exp_le_exp.2 this)
  set t := t₀ ∪ Finset.univ.image subA6 with htdef
  have htS : (t : Set F) ⊆ S := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact hIdeal_7 h
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 h
      exact posLogAux_4 w
  have hCardEqBy_40 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
  have htc : (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 := by
    have h1 : t.card ≤ t₀.card + (Finset.univ.image subA6).card := Finset.card_union_le _ _
    have h2 : (Finset.univ.image subA6).card ≤ Fintype.card (InfinitePlace F) :=
      Finset.card_image_le.trans (by simp)
    have : (t.card : ℝ) ≤ k₀ + finrank ℚ F := by
      exact_mod_cast h1.trans (add_le_add hToNNRealEqCoeToNNReal_6 (h2.trans hCardEqBy_40))
    nlinarith
  have spanUniv_33 := logLeFinrank_8 hR hε t y
    (fun u hu => hsum u (fun x hx => htS (Finset.mem_powerset.1 hu hx))
      (le_trans (by exact_mod_cast Finset.card_le_card (Finset.mem_powerset.1 hu)) htc))
    (fun w => Z w / 2) (fun w => Or.inr ⟨subA6 w, by simp [htdef], by linarith [hZ0 w], hEvalEqZero w⟩)
  set J := t.inf fun g => idealAux_23 (y g) with hJdef
  have hJA : J ≠ ⊥ := infNeBot _ hI _
  have hIdealEqBy_2 : ∀ g ∈ S, J ≤ idealAux_23 (y g) := fun g hg =>
    le_trans (Finset.inf_mono Finset.subset_union_left) (ht₀ g hg)
  obtain ⟨a, haJ, ha0, ha⟩ := aNeInfinitePlace_2 hD hε J hJA Z hZ0 (by
    convert spanUniv_33 using 4 with w
    rw [hSubmCondEqMaxSubm]
    ring_nf)
  refine ⟨a, ha0, houseLeR fun w => (ha w).1, fun g hg => ?_⟩
  refine ⟨(a : F) * y g, (iffIdeal).1 (hIdealEqBy_2 g hg haJ), houseLeR fun w => ?_⟩
  have : (a : F) * g - (a : F) * y g = (a : F) * (g - y g) := by ring
  rw [this, map_mul]
  calc w (a : F) * w (g - y g) ≤ w (a : F) * Z w :=
        mul_le_mul_of_nonneg_left (hSubEq_21 w g hg) (by positivity)
    _ ≤ ε := (ha w).2
/-- 由mvPolyAux_128推出NumberFieldLogCond_2。 -/
theorem mvPolyAux_241 : NumberFieldLogCond_2 := mvPolyAux_128
end Arithmetic.AllDegreesForm
end
end

/- P.M70031 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open MvPolynomial
variable {R : Type} [CommRing R] {r : ℕ}
/-- 组合各分量定义idealMvPoly_43。 -/
private def idealMvPoly_43 (f : (Fin r →₀ ℕ) →+ ℕ) (m t : ℕ) : Ideal (MvPolynomial (Fin r) R) :=
  { carrier := {p | ∀ ν ∈ p.support, ν.degree < m → t ≤ f ν}, add_mem' {p q} hp hq ν hν hdegAux := by
      classical
      rcases Finset.mem_union.1 (support_add hν) with h | h
      exacts [hp ν h hdegAux, hq ν h hdegAux]
    zero_mem' ν hν := by simp at hν
    smul_mem' c p hp ν hν hdegAux := by
      classical
      rw [smul_eq_mul] at hν
      obtain ⟨a, -, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul c p hν)
      rw [map_add] at hdegAux ⊢
      exact le_add_left (hp b hb (by omega)) }
/-- 由整数约束推出乘积的上界。 -/
private theorem idealMulLe (f : (Fin r →₀ ℕ) →+ ℕ) (m s t : ℕ) :
    idealMvPoly_43 (R := R) f m s * idealMvPoly_43 f m t ≤ idealMvPoly_43 f m (s + t) := by
  classical
  refine Ideal.mul_le.2 fun p hp q hq ν hν hdegAux => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul p q hν)
  rw [map_add] at hdegAux ⊢
  exact add_le_add (hp a ha (by omega)) (hq b hb (by omega))
/-- 由hp推出idealMvPoly_43的上界。 -/
private theorem arithAllDegreesForm_58 (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) {s t : ℕ} (h : s ≤ t) :
    idealMvPoly_43 (R := R) f m t ≤ idealMvPoly_43 f m s :=
  fun _ hp ν hν hdegAux => h.trans (hp ν hν hdegAux)
/-- 验证幂的上界。 -/
private theorem powSuccSuccMul_2 (f : (Fin r →₀ ℕ) →+ ℕ) (m s : ℕ) :
    ∀ n : ℕ, idealMvPoly_43 (R := R) f m s ^ n ≤ idealMvPoly_43 f m (n * s)
  | 0 => fun _ _ _ _ _ => by simp
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (Ideal.mul_mono_left (powSuccSuccMul_2 f m s n)).trans (idealMulLe f m _ _)
/-- 由整数约束推出idealMvPoly_43的上界。 -/
private theorem finsuppDegree (f : (Fin r →₀ ℕ) →+ ℕ) (m t : ℕ) :
    idealMvPoly_43 (R := R) Finsupp.degree m m ≤ idealMvPoly_43 f m t :=
  fun _ hp ν hν hdegAux => absurd (hp ν hν hdegAux) (by omega)
/-- 改写后证明属于idealMvPoly_43。 -/
private theorem monomialMembership_3 (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) (α : Fin r →₀ ℕ) :
    monomial α (1 : R) ∈ idealMvPoly_43 f m (f α) := fun ν hν _ => by
  rw [Finset.mem_singleton.1 (support_monomial_subset hν)]
/-- 改写后证明属于idealMvPoly_43。 -/
private theorem subMemFinsupp {m : ℕ} {a b : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m a b) :
    a - b ∈ idealMvPoly_43 Finsupp.degree m m :=
  fun ν hν hdegAux => absurd (by rw [coeff_sub, h ν hdegAux, sub_self]) (mem_support_iff.1 hν)
/-- 用反证法证明属于idealMvPoly_43。 -/
private theorem pMemFinsupp {m : ℕ} {p : MvPolynomial (Fin r) R} (h : constantCoeff p = 0) :
    p ∈ idealMvPoly_43 Finsupp.degree m 1 := fun ν hν _ => by
  by_contra h0
  have real32 : ν = 0 := (Finsupp.degree_eq_zero_iff ν).1 (by omega)
  subst real32
  exact mem_support_iff.1 hν h
/-- 改写后证明low的上界。 -/
private theorem lowLeIdeal {m : ℕ} {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) :
    low R r m ≤ Ideal.comap (aeval Φ) (idealMvPoly_43 Finsupp.degree m m) := by
  have h1 : Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R)) ≤
      Ideal.comap (aeval Φ) (idealMvPoly_43 (R := R) Finsupp.degree m 1) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Ideal.mem_comap.2 ?_
    rw [aeval_X]
    exact pMemFinsupp (hΦ i)
  refine (Ideal.pow_right_mono h1 m).trans ((Ideal.le_comap_pow _ m).trans (Ideal.comap_mono ?_))
  simpa using powSuccSuccMul_2 (R := R) Finsupp.degree m 1 m
/-- 要求属于idealMvPoly_43。 -/
private def MonomialCond (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) (α : Fin r →₀ ℕ)
    (a : MvPolynomial (Fin r) R) : Prop :=
  a - monomial α 1 ∈ idealMvPoly_43 f m (f α + 1)
/-- 由add_mem推出属于idealMvPoly_43。 -/
private theorem MonomialCond.zModIff {f : (Fin r →₀ ℕ) →+ ℕ} {m : ℕ} {α : Fin r →₀ ℕ}
    {a : MvPolynomial (Fin r) R} (h : MonomialCond f m α a) : a ∈ idealMvPoly_43 f m (f α) := by
  have := add_mem (arithAllDegreesForm_58 f m (Nat.le_succ _) h) (monomialMembership_3 f m α)
  rwa [sub_add_cancel] at this
/-- 由整数约束推出MonomialCond。 -/
private theorem MonomialCond.mul {f : (Fin r →₀ ℕ) →+ ℕ} {m : ℕ} {α β : Fin r →₀ ℕ}
    {a b : MvPolynomial (Fin r) R} (ha : MonomialCond f m α a) (hb : MonomialCond f m β b) :
    MonomialCond f m (α + β) (a * b) := by
  have e : a * b - monomial (α + β) (1 : R) =
      (a - monomial α 1) * b + monomial α 1 * (b - monomial β 1) := by
    rw [show monomial (α + β) (1 : R) = monomial α 1 * monomial β 1 by
      rw [monomial_mul_monomial, one_mul]]
    ring
  unfold MonomialCond
  rw [e, map_add]
  exact add_mem
    (arithAllDegreesForm_58 f m (by omega) (idealMulLe f m _ _ (Ideal.mul_mem_mul ha hb.zModIff)))
    (arithAllDegreesForm_58 f m (by omega)
      (idealMulLe f m _ _ (Ideal.mul_mem_mul (monomialMembership_3 f m α) hb)))
/-- 改写后证明MonomialCond。 -/
private theorem monomialCond (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) :
    MonomialCond (R := R) f m 0 1 := by
  unfold MonomialCond
  rw [← C_apply, C_1, sub_self]
  exact zero_mem _
/-- 用归纳法证明MonomialCond。 -/
private theorem monomialCondMemProd {ι : Type} (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) (s : Finset ι)
    (α : ι → Fin r →₀ ℕ) (a : ι → MvPolynomial (Fin r) R) (h : ∀ i ∈ s, MonomialCond f m (α i) (a i)) :
    MonomialCond f m (∑ i ∈ s, α i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using monomialCond f m
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 化简后证明MonomialCond。 -/
private theorem MonomialCond.pow {f : (Fin r →₀ ℕ) →+ ℕ} {m : ℕ} {α : Fin r →₀ ℕ}
    {a : MvPolynomial (Fin r) R} (h : MonomialCond f m α a) (n : ℕ) :
    MonomialCond f m (n • α) (a ^ n) := by
  simpa [Finset.sum_const, Finset.prod_const] using
    monomialCondMemProd f m (Finset.range n) (fun _ => α) (fun _ => a) fun _ _ => h
/-- 按条件分段定义mapDomainAux_2。 -/
private def mapDomainAux_2 (i₁ : Fin r) : (Fin r →₀ ℕ) →+ ℕ :=
  Finsupp.weight fun i => if i = i₁ then 0 else 1
/-- 改写后证明和式恒等式。 -/
private theorem addEqDegree (i₁ : Fin r) (ν : Fin r →₀ ℕ) :
    mapDomainAux_2 i₁ ν + ν i₁ = ν.degree := by
  classical
  rw [mapDomainAux_2, Finsupp.weight_eq_sum, Finsupp.degree_eq_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    Finset.sum_congr rfl (g := fun i => ν i) fun i hi => by
      simp [Finset.ne_of_mem_erase hi]]
  simp [add_comm]
/-- 由mapDomainAux_2构造finsuppApplyAddHom。 -/
private def finsuppApplyAddHom (K : ℕ) (i₁ i₂ : Fin r) : (Fin r →₀ ℕ) →+ ℕ :=
  K • mapDomainAux_2 i₁ + Finsupp.applyAddHom i₂
/-- 化简后证明finsuppApplyAddHom恒等式。 -/
private theorem mapDomainEq_6 (K : ℕ) (i₁ i₂ : Fin r) (ν : Fin r →₀ ℕ) :
    finsuppApplyAddHom K i₁ i₂ ν = K * mapDomainAux_2 i₁ ν + ν i₂ := by
  simp [finsuppApplyAddHom]
/-- 改写后证明finsuppApplyAddHom恒等式。 -/
private theorem finsuppEqAdd_10 (K : ℕ) (i₁ i₂ i : Fin r) :
    finsuppApplyAddHom K i₁ i₂ (Finsupp.single i 1) =
      K * (if i = i₁ then 0 else 1) + if i = i₂ then 1 else 0 := by
  classical
  rw [mapDomainEq_6, mapDomainAux_2, Finsupp.weight_single, one_smul, Finsupp.single_apply]
/-- 由整数约束推出和式的上界。 -/
private theorem addBound_439 {m : ℕ} {i₁ i₂ : Fin r} {ν μ : Fin r →₀ ℕ} (hν : ν.degree < m)
    (h : ¬ DegreeMvPoCond i₁ i₂ ν μ) : finsuppApplyAddHom (m + 2) i₁ i₂ ν ≤ finsuppApplyAddHom (m + 2) i₁ i₂ μ := by
  rw [mapDomainEq_6, mapDomainEq_6]
  have hν' := addEqDegree i₁ ν
  have hμ' := addEqDegree i₁ μ
  have h2 := Finsupp.le_degree i₂ ν
  unfold DegreeMvPoCond at h
  rcases Nat.lt_or_ge (mapDomainAux_2 i₁ ν) (mapDomainAux_2 i₁ μ) with hlt | hgeAux
  · have := Nat.mul_le_mul_left (m + 2) (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at this
    omega
  · have he : mapDomainAux_2 i₁ ν = mapDomainAux_2 i₁ μ := by omega
    rw [he]
    omega
/-- 分情形证明MonomialCond。 -/
private theorem monomialCondFinsupp {m : ℕ} {i₁ i₂ : Fin r}
    {Φ G Γ : Fin r → MvPolynomial (Fin r) R}
    (h12 : i₁ ≠ i₂) (hinv : ConstantCoeffMvPolyCond m Φ G) (hrep : IdealSpanCond m i₁ i₂ G Γ) (i : Fin r) :
    MonomialCond (finsuppApplyAddHom (m + 2) i₁ i₂) m (Finsupp.single i 1) (aeval Φ (Γ i)) := by
  set f := finsuppApplyAddHom (m + 2) i₁ i₂ with hf
  have hX : ∀ j, X j ∈ idealMvPoly_43 (R := R) f m (f (Finsupp.single j 1)) := fun j =>
    monomialMembership_3 f m _
  have hG : ∀ j, aeval Φ (G j) - X j ∈ idealMvPoly_43 (R := R) Finsupp.degree m m := fun j => by
    have := (hinv.2 (X j)).1
    rw [aeval_X] at this
    exact subMemFinsupp this
  have submAux_679 : ∀ j t, f (Finsupp.single j 1) ≥ t → aeval Φ (G j) ∈ idealMvPoly_43 (R := R) f m t :=
    fun j t ht => by
      have := add_mem (finsuppDegree f m t (hG j)) (arithAllDegreesForm_58 f m ht (hX j))
      rwa [sub_add_cancel] at this
  have hS : Ideal.span (G '' {i₁}ᶜ) ≤ Ideal.comap (aeval Φ) (idealMvPoly_43 f m (m + 2)) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    refine submAux_679 j _ ?_
    have hj' : j ≠ i₁ := hj
    rw [hf, finsuppEqAdd_10]
    split_ifs <;> omega
  have hS2 : Ideal.span (G '' {i₁}ᶜ) ^ 2 ≤
      Ideal.comap (aeval Φ) (idealMvPoly_43 f m (2 * (m + 2))) :=
    (Ideal.pow_right_mono hS 2).trans ((Ideal.le_comap_pow _ 2).trans
      (Ideal.comap_mono (powSuccSuccMul_2 f m _ 2)))
  have hT : Ideal.span {G i₂} ≤ Ideal.comap (aeval Φ) (idealMvPoly_43 f m (m + 3)) := by
    refine Ideal.span_le.2 ?_
    rintro _ rfl
    refine submAux_679 i₂ _ ?_
    rw [hf, finsuppEqAdd_10]
    split_ifs <;> omega
  have hL : ∀ t, low R r m ≤ Ideal.comap (aeval Φ) (idealMvPoly_43 f m t) := fun t =>
    (lowLeIdeal fun j => (hinv.1 j).1).trans (Ideal.comap_mono (finsuppDegree f m t))
  have hmainA : Γ i - G i ∈
      Ideal.comap (aeval Φ) (idealMvPoly_43 f m (f (Finsupp.single i 1) + 1)) := by
    by_cases h1 : i = i₁
    · subst h1
      have hw : f (Finsupp.single i 1) + 1 = 1 := by
        rw [hf, finsuppEqAdd_10]
        split_ifs <;> omega
      rw [hw]
      refine (sup_le (hS.trans (Ideal.comap_mono (arithAllDegreesForm_58 f m (by omega)))) (hL _))
        hrep.1
    · by_cases h2 : i = i₂
      · subst h2
        have hw : f (Finsupp.single i 1) + 1 = m + 4 := by
          rw [hf, finsuppEqAdd_10]
          split_ifs <;> omega
        rw [hw]
        refine (sup_le (hS2.trans (Ideal.comap_mono (arithAllDegreesForm_58 f m (by omega)))) (hL _))
          hrep.2.1
      · have hw : f (Finsupp.single i 1) + 1 = m + 3 := by
          rw [hf, finsuppEqAdd_10]
          split_ifs
          omega
        rw [hw]
        refine (sup_le (sup_le (hS2.trans (Ideal.comap_mono (arithAllDegreesForm_58 f m (by omega))))
          (hT.trans (Ideal.comap_mono (arithAllDegreesForm_58 f m (by omega))))) (hL _)) (hrep.2.2 i h1)
  have e : aeval Φ (Γ i) - monomial (Finsupp.single i 1) 1 =
      aeval Φ (Γ i - G i) + (aeval Φ (G i) - X i) := by
    rw [map_sub, X]
    ring
  unfold MonomialCond
  rw [e]
  exact add_mem hmainA (finsuppDegree f m _ (hG i))
/-- 用反证法证明MvPolyDegreeCond。 -/
theorem hleadMonomialCond : MvPolyDegreeCond := by
  intro R _ r m i₁ i₂ Φ G Γ h12 hinv hrep μ ν hν algebraMapAux_156
  classical
  set f := finsuppApplyAddHom (m + 2) i₁ i₂
  have hlead : MonomialCond f m μ (aeval Φ (∏ i, Γ i ^ μ i)) := by
    rw [map_prod]
    have := monomialCondMemProd f m Finset.univ (fun i => μ i • Finsupp.single i 1)
      (fun i => aeval Φ (Γ i ^ μ i)) fun i _ => by
        rw [map_pow]
        exact (monomialCondFinsupp h12 hinv hrep i).pow (μ i)
    simpa [Finsupp.smul_single_one] using this
  have hw : f ν ≤ f μ := addBound_439 hν algebraMapAux_156
  have hc : (aeval Φ (∏ i, Γ i ^ μ i) - monomial μ 1).coeff ν = 0 := by
    by_contra h
    have := hlead ν (mem_support_iff.2 h) hν
    omega
  rw [coeff_sub, sub_eq_zero, coeff_monomial] at hc
  rw [hc]
  by_cases h : ν = μ
  · simp [h]
  · simp [h, Ne.symm h]
end Arithmetic.AllDegreesForm
end
end

import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.IntegralGenerators

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 用迹、整方程和共轭绝对值估计整环生成元及其表示中的系数。 -/

/- P.M38549 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial IdealsHouseEqSupTheory

/-- 用反证法证明条件 ArithAllDegreesFormCond_50。 -/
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
  have mat954 : ∀ i, N.suppIdeal i = (X i - C (a i) * X i₁) +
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
      rw [mat954 i, hptAux, hT i, hδ i]; ring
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
  obtain ⟨ht1Aux, hEMem3, hBGtEq, hRStrictBound_2, hSubringMembership_2, frameAux_4, hFrameExpBound⟩ := expBound_51 m r ℓ β A hm hr hℓ hβ hA
  rw [← ht] at ht1Aux hEMem3 hBGtEq hRStrictBound_2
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
  have hSuppHouseEqBy2 : ∀ j, supportHouse_3 ℓ (k j) ≤ 8 * Real.exp ℓ := by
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
  have hunImpl : supportHouse_3 ℓ u ≤ 2 * Real.exp (-A) := by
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
  have hqnAux : ∀ i, i ≠ i₂ → supportHouse_3 ℓ (q i) ≤ 1 := by
    intro i hi; rw [hq i]
    have h1 := mulBoundAux_10 ℓ (S i) u
    have h2 := mul_le_mul (hSn i hi) hunImpl (valueNonneg_41 ℓ _) (by positivity)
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
    intro i hi1 hi2Aux
    rw [hΓ i hi1 hi2Aux]
    have h1 := addBound_36 ℓ (k i) (∑ j, (e i j - q i * e i₂ j) * k j)
    have hc : ∀ j, supportHouse_3 ℓ (e i j - q i * e i₂ j) ≤ 2 * ρ := by
      intro j
      have h4 := subLeAdd_2 ℓ (e i j) (q i * e i₂ j)
      have h5 := mulBoundAux_10 ℓ (q i) (e i₂ j)
      have h6Aux := mul_le_mul (hqnAux i hi2Aux) (residueEqZero_2 i₂ j) (valueNonneg_41 ℓ _) zero_le_one
      linarith [residueEqZero_2 i j]
    have h2 : supportHouse_3 ℓ (∑ j, (e i j - q i * e i₂ j) * k j) ≤
        ∑ j : Fin r, 2 * ρ * (8 * Real.exp ℓ) :=
      (sumBound_13 ℓ _ _).trans (Finset.sum_le_sum fun j _ => (mulBoundAux_10 ℓ _ _).trans
        (mul_le_mul (hc j) (hSuppHouseEqBy2 j) (valueNonneg_41 ℓ _) (by positivity)))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 := hknAux i
    have h4 := mul_le_mul_of_nonneg_right (hHouseEq_4 i hi2Aux) ht0Aux
    have h5 : (r : ℝ) * (2 * ρ * (8 * Real.exp ℓ)) ≤ Real.exp ℓ := by
      have := mul_le_mul_of_nonneg_right hRStrictBound_2 hE0
      nlinarith
    linarith
  refine ⟨Γ, ?_, ?_, ?_, ?_⟩
  · change _ ∧ _ ∧ _
    rw [← hI, ← hL]
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · have h : Γ i₁ - N.suppIdeal i₁ = -δ i₁ := by
        rw [hOneBound_42, mat954 i₁, exp149, map_zero, add_zero, hδ i₁]; ring
      rw [h]; exact neg_mem (hByEq_23 i₁)
    · rw [hAddEqAddBound_2, ← neg_sub]; exact neg_mem (hGT i₂ h12.symm)
    · by_cases hi2Aux : i = i₂
      · rw [hi2Aux, hAddEqAddBound_2, ← neg_sub]; exact hJA (neg_mem (hGT i₂ h12.symm))
      · have hq' : S i - q i * S i₂ = S i * (-ε) ^ m := by
          rw [hq i, mul_assoc, mul_comm u, factAux_2]; ring
        have hidAux : Γ i - N.suppIdeal i = -(N.suppIdeal i - T i) + q i * (N.suppIdeal i₂ - T i₂) - q i * N.suppIdeal i₂ +
            (S i * (-ε) ^ m) * w := by
          rw [hΓ i hi hi2Aux, hsum2 i]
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
namespace Arithmetic.AllDegreesForm.ProdFinsetSumIndexSdiffEmptyTheory
open NumberField Module MvPolynomial Finset

variable {r k : ℕ}

abbrev blockSizeAddLeAdd (j : Fin (r * k)) : Fin r := (finProdFinEquiv.symm j).1

def finProdEquiv (J : Finset (Fin (r * k))) : Fin r →₀ ℕ := ∑ j ∈ J, Finsupp.single (blockSizeAddLeAdd j) 1

def univFilter_14 (μ : Fin r →₀ ℕ) : Finset (Fin (r * k)) :=
  univ.filter fun j => ((finProdFinEquiv.symm j).2 : ℕ) < μ (finProdFinEquiv.symm j).1

theorem filterEq_16 (J : Finset (Fin (r * k))) (i : Fin r) :
    finProdEquiv J i = (J.filter fun j => blockSizeAddLeAdd j = i).card := by
  simp [finProdEquiv, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem degreeEqCard (J : Finset (Fin (r * k))) : (finProdEquiv J).degree = J.card := by
  simp [finProdEquiv, map_sum]

theorem prodEq_38 {M : Type} [CommMonoid M] (J : Finset (Fin (r * k))) (f : Fin r → M) :
    (finProdEquiv J).prod (fun i n => f i ^ n) = ∏ j ∈ J, f (blockSizeAddLeAdd j) := by
  rw [finProdEquiv, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Finsupp.prod_single_index]

/-- 利用外延性证明finProdEquiv的等式。 -/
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

theorem degreeIff_2 {m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ addSubmonoidIffCoeff r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [addSubmonoidIffCoeff, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact hn
  · intro h
    exact ⟨_, h, rfl⟩

theorem degreeIffMem {m : ℕ} (I : CardCarrier_2 m (r * k)) : finProdEquiv I.1 ∈ addSubmonoidIffCoeff r m := by
  rw [degreeIff_2, degreeEqCard]
  exact I.2

def DegreeCoeffCond_2 {R : Type} [CommRing R] (d : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < d → p.coeff μ = 0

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

theorem absurdNotLtZero_5 {R : Type} [CommRing R] (p : MvPolynomial (Fin r) R) : DegreeCoeffCond_2 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem finsuppDegreeEqZeroIff {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : constantCoeff p = 0) : DegreeCoeffCond_2 1 p := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  rwa [← constantCoeff_eq]

theorem succPowSucc_11 {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : DegreeCoeffCond_2 1 p) (n : ℕ) : DegreeCoeffCond_2 n (p ^ n) := by
  induction n with
  | zero => exact absurdNotLtZero_5 _
  | succ n ih => rw [pow_succ]; exact ih.mul hp

def aevalMonom {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) : R :=
  (aeval Φ (monomial ν (1 : R))).coeff μ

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

theorem aevalMonomEqZero {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {μ ν : Fin r →₀ ℕ} (h : μ.degree < ν.degree) :
    aevalMonom Φ μ ν = 0 :=
  degreeAeval hΦ ν μ h

theorem monomialEq_15 {R : Type} [CommRing R] (ν : Fin r →₀ ℕ) (a : R) :
    monomial ν a = C a * monomial ν 1 := by
  rw [C_mul_monomial, mul_one]

theorem aevalEqAevalMonom_2 {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) (a : R) :
    (aeval Φ (monomial ν a)).coeff μ = a * aevalMonom Φ μ ν := by
  rw [monomialEq_15, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, aevalMonom]

/-- 求出 (aeval Φ T).coeff μ 的等价表达式。 -/
theorem aevalEqCoeff_6 {R : Type} [CommRing R] {m : ℕ}
    {Φ : Fin r → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    {T : MvPolynomial (Fin r) R} (hT : constantCoeff T = 0) {μ : Fin r →₀ ℕ}
    (hμ : μ.degree < m) :
    (aeval Φ T).coeff μ = ∑ ν ∈ addSubmonoidIffCoeff r m, T.coeff ν * aevalMonom Φ μ ν := by
  classical
  conv_lhs => rw [← support_sum_monomial_coeff T]
  rw [map_sum, coeff_sum]
  simp_rw [aevalEqAevalMonom_2]
  refine (sum_subset subset_union_left fun ν _ hν => ?_).trans
    (sum_subset subset_union_right fun ν _ hν => ?_).symm
  · rw [notMem_support_iff.1 hν, zero_mul]
  · rw [degreeIff_2, not_and_or, not_le, not_lt] at hν
    rcases hν with h | h
    · have : ν = 0 := (Finsupp.degree_eq_zero_iff ν).1 (by omega)
      rw [this, ← constantCoeff_eq, hT, zero_mul]
    · rw [aevalMonomEqZero hΦ (by omega), mul_zero]

section ExpSr
variable {F : Type} [Field F]

def mvPolyAux_106 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) (I : Finset (Fin (r * k))) :
    𝓞 F :=
  ∑ J, (c J : 𝓞 F) * phaseAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I J

def mvPolyAux_114 (c : Finset (Fin (r * k)) → ℤ) : MvPolynomial (Fin r) ℤ :=
  ∑ J, monomial (finProdEquiv J) (c J)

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

theorem mvPolyEqMonom (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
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

theorem valueEqAeval_2 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    valueAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = aeval s (mvPolyAux_114 c) := by
  rw [valueAux, mvPolyAux_114, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, prodEq_38, phaseAux, ite_eq_left (empty_subset J), sdiff_empty, eq_intCast]

/-- 借助整数运算证明代入值的等式。 -/
theorem aevalEqAevalMonom {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : valueAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {μ : Fin r →₀ ℕ} (hμ : μ.degree < m) :
    (aeval Φ (mvPolyAux_25 s (mvPolyAux_114 c))).coeff μ =
      ∑ I : CardCarrier_2 m (r * k), aevalMonom Φ μ (finProdEquiv I.1) * mvPolyAux_106 s c I.1 := by
  rw [mvPolyEqMonom, map_sum, coeff_sum]
  simp_rw [aevalEqAevalMonom_2, mul_comm (mvPolyAux_106 s c _)]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun I : Finset (Fin (r * k)) => 1 ≤ I.card ∧ I.card < m), add_eq_left]
  refine sum_eq_zero fun I _ => ?_
  rcases not_and_or.1 I.2 with h | h
  · have hI : I.1 = ∅ := card_eq_zero.1 (by omega)
    rw [hI]
    have : mvPolyAux_106 s c ∅ = 0 := hc
    rw [this, mul_zero]
  · rw [aevalMonomEqZero hΦ (by rw [degreeEqCard]; omega), zero_mul]

end ExpSr

end Arithmetic.AllDegreesForm.ProdFinsetSumIndexSdiffEmptyTheory

end
end

/- P.M10909 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial Finset ProdFinsetSumIndexSdiffEmptyTheory

variable {r k : ℕ}

private def UnivFilter4 (I : Finset (Fin (r * k))) : Prop := univFilter_14 (k := k) (finProdEquiv I) = I

private instance : DecidablePred (UnivFilter4 (r := r) (k := k)) := fun _ => decEq _ _

private theorem kBound_12 {m : ℕ} (hm : m ≤ k) {μ : Fin r →₀ ℕ} (h : μ ∈ addSubmonoidIffCoeff r m)
    (i : Fin r) : μ i ≤ k :=
  ((Finsupp.le_degree i μ).trans_lt (degreeIff_2.1 h).2).le.trans hm

private theorem cardDegree {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    (univFilter_14 (k := k) μ).card = μ.degree := by
  rw [← degreeEqCard, univFilter_13 hμ]

private theorem unfoldAux_21 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    UnivFilter4 (univFilter_14 (k := k) μ) := by
  unfold UnivFilter4
  rw [univFilter_13 hμ]

private def toFunInvFun_13 {m : ℕ} (hm : m ≤ k) :
    {I : CardCarrier_2 m (r * k) // UnivFilter4 I.1} ≃ {μ // μ ∈ addSubmonoidIffCoeff r m} where
  toFun I := ⟨finProdEquiv I.1.1, degreeIffMem I.1⟩
  invFun μ := ⟨⟨univFilter_14 μ.1, by
    rw [cardDegree (kBound_12 hm μ.2)]
    exact degreeIff_2.1 μ.2⟩, unfoldAux_21 (kBound_12 hm μ.2)⟩
  left_inv I := Subtype.ext (Subtype.ext I.2)
  right_inv μ := Subtype.ext (univFilter_13 (kBound_12 hm μ.2))

private def matrixAux_436 {R : Type} [CommRing R] (m : ℕ) (Φ : Fin r → MvPolynomial (Fin r) R) :
    Matrix (CardCarrier_2 m (r * k)) (CardCarrier_2 m (r * k)) R := fun I I' =>
  if UnivFilter4 I.1 then aevalMonom Φ (finProdEquiv I.1) (finProdEquiv I'.1) else if I' = I then 1 else 0

/-- 分情况证明 IsUnit (matrixAux_436 (k := k) m Φ).det。 -/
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
    aevalMonom Φ μ.1 ν.1
  let B : Matrix {μ // μ ∈ addSubmonoidIffCoeff r m} {μ // μ ∈ addSubmonoidIffCoeff r m} R := fun μ ν =>
    aevalMonom G μ.1 ν.1
  have hOneBd24 : Matrix.toSquareBlockProp (matrixAux_436 (k := k) m Φ) (fun I => UnivFilter4 I.1) =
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
          (aeval G (monomial ν.1 (1 : R))).coeff x.1 * aevalMonom Φ μ.1 x.1 :=
      sum_congr rfl fun x _ => mul_comm _ _
    rw [hsum, hcoeff]
    simp only [Subtype.ext_iff, eq_comm]
  rw [hoff, Matrix.det_one, mul_one, hOneBd24, Matrix.det_submatrix_equiv_self]
  exact Matrix.isUnit_det_of_right_inverse hAB

private def cardEquivFin {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) (I : CardCarrier_2 m (r * k)) : ℕ :=
  if UnivFilter4 I.1 then m * Fintype.card (CardCarrier_2 m (r * k)) + ρ (finProdEquiv I.1)
  else
    (Fintype.equivFin (CardCarrier_2 m (r * k)) I : ℕ) + Fintype.card (CardCarrier_2 m (r * k)) * I.1.card

private theorem cardStrictBound_9 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) {I : CardCarrier_2 m (r * k)}
    (hI : ¬UnivFilter4 I.1) : cardEquivFin ρ I < m * Fintype.card (CardCarrier_2 m (r * k)) := by
  simp only [cardEquivFin, ite_eq_right hI]
  have h1 := (Fintype.equivFin (CardCarrier_2 m (r * k)) I).2
  have h2 : Fintype.card (CardCarrier_2 m (r * k)) * (I.1.card + 1) ≤
      Fintype.card (CardCarrier_2 m (r * k)) * m := Nat.mul_le_mul_left _ I.2.2
  rw [mul_add, mul_one] at h2
  rw [mul_comm m]
  omega

private theorem cardBound_154 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) {I : CardCarrier_2 m (r * k)}
    (hI : UnivFilter4 I.1) : m * Fintype.card (CardCarrier_2 m (r * k)) ≤ cardEquivFin ρ I := by
  simp only [cardEquivFin, ite_eq_left hI]
  omega

private theorem iteEqRightHILt {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ)
    {I I' : CardCarrier_2 m (r * k)} (hI : ¬UnivFilter4 I.1) (hI' : ¬UnivFilter4 I'.1)
    (h : I.1.card < I'.1.card) :
    cardEquivFin ρ I < cardEquivFin ρ I' := by
  simp only [cardEquivFin, ite_eq_right hI, ite_eq_right hI']
  have h1 := (Fintype.equivFin (CardCarrier_2 m (r * k)) I).2
  have h2 := Nat.mul_le_mul_left (Fintype.card (CardCarrier_2 m (r * k))) (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at h2
  omega

private theorem cardBound_131 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ)
    {I I' : CardCarrier_2 m (r * k)} (hI : ¬UnivFilter4 I.1) (hI' : ¬UnivFilter4 I'.1)
    (h : cardEquivFin ρ I < cardEquivFin ρ I') :
    I.1.card ≤ I'.1.card :=
  not_lt.1 fun hc => absurd h (not_lt.2 (iteEqRightHILt ρ hI' hI hc).le)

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

private theorem monomialEq_9 (J a : Finset (Fin (r * k))) (x : ℤ) :
    monomial (finProdEquiv J) (if J = a then x else 0) = if J = a then monomial (finProdEquiv a) x else 0 := by
  split_ifs with h
  · rw [h]
  · exact map_zero _

private def arithmeticAllDegreesForm_46 (N : ℤ) (I I₀ : Finset (Fin (r * k))) : Finset (Fin (r * k)) → ℤ :=
  fun J => (if J = I then N else 0) - (if J = I₀ then N else 0)

private theorem valueEqZero_406 (N : ℤ) {I I₀ : Finset (Fin (r * k))}
    (h : finProdEquiv I₀ = finProdEquiv I) :
    mvPolyAux_114 (arithmeticAllDegreesForm_46 N I I₀) = 0 := by
  simp only [mvPolyAux_114, arithmeticAllDegreesForm_46, map_sub, sum_sub_distrib, monomialEq_9, sum_ite_eq',
    mem_univ, ite_true, h, sub_self]

private theorem phaseEq {F : Type} [Field F] (s : Fin r → 𝓞 F) (N : ℤ)
    (I I₀ I' : Finset (Fin (r * k))) :
    mvPolyAux_106 s (arithmeticAllDegreesForm_46 N I I₀) I' =
      N * phaseAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I -
        N * phaseAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I₀ := by
  simp only [mvPolyAux_106, arithmeticAllDegreesForm_46, Int.cast_sub, sub_mul, sum_sub_distrib]
  congr 1 <;> simp [apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem phaseEqOne_3 {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (I : Finset (Fin n)) :
    phaseAux x I I = 1 := by
  simp [phaseAux]

private theorem phaseEqZero {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    {I J : Finset (Fin n)} (h : ¬I ⊆ J) : phaseAux x I J = 0 := by
  simp [phaseAux, h]

private def supportCoeff_20 (P : MvPolynomial (Fin r) ℤ) : Finset (Fin (r * k)) → ℤ :=
  fun J => ∑ α ∈ P.support, if J = univFilter_14 α then P.coeff α else 0

private theorem supportCoeff_14 {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) :
    mvPolyAux_114 (supportCoeff_20 (k := k) P) = P := by
  simp only [mvPolyAux_114, supportCoeff_20, map_sum, monomialEq_9]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  conv_rhs => rw [← support_sum_monomial_coeff P]
  exact sum_congr rfl fun α hα => by rw [univFilter_13 (hP α hα)]

/-- 分情况证明 ExpCard ℓ (supportCoeff_20 (k := k) P) B。 -/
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

section SubgroupCoreConditionCondition
variable {F : Type} [Field F]

private theorem finProdFinEquivEqAeval {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : valueAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {I : CardCarrier_2 m (r * k)} (hI : UnivFilter4 I.1) :
    phaseAux_6 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixAux_436 m Φ) I c =
      (aeval Φ (mvPolyAux_25 s (mvPolyAux_114 c))).coeff (finProdEquiv I.1) := by
  rw [aevalEqAevalMonom s hΦ c hc (by rw [degreeEqCard]; exact I.2.2)]
  unfold phaseAux_6 matrixAux_436
  simp only [hI, ite_true]
  rfl

private theorem finProdFinEquivEq_3 {m : ℕ} (s : Fin r → 𝓞 F)
    (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (c : Finset (Fin (r * k)) → ℤ)
    {I : CardCarrier_2 m (r * k)} (hI : ¬UnivFilter4 I.1) :
    phaseAux_6 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixAux_436 m Φ) I c =
      mvPolyAux_106 s c I.1 := by
  unfold phaseAux_6 matrixAux_436
  simp only [hI, ite_false, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

end SubgroupCoreConditionCondition

/-- 用反证法证明条件 NumFieldFinProdFinEquivCond。 -/
theorem hkConstantCoeff : NumFieldFinProdFinEquivCond := by
  intro F _ _ r m k k' s ℓ H E hm hk' hℓ hH ⟨submodSubmod_2⟩
  obtain ⟨G, hG⟩ := submodSubmod_2.inv
  have hΦ : ∀ i, constantCoeff (submodSubmod_2.Φ i) = 0 := fun i => (hG.1 i).1
  have hH0 : 0 ≤ H := (mul_nonneg hℓ (Nat.cast_nonneg m)).trans hH
  have hbound : ∀ I : CardCarrier_2 m (r * k), ∀ i, finProdEquiv I.1 i ≤ k :=
    fun I => kBound_12 hm (degreeIffMem I)
  have hwt : ∀ I : CardCarrier_2 m (r * k), ℓ * I.1.card ≤ H := fun I =>
    (mul_le_mul_of_nonneg_left (by exact_mod_cast I.2.2.le) hℓ).trans hH
  refine ⟨{
    g := matrixAux_436 m submodSubmod_2.Φ
    unit := isUnitMatrix_10 hm hG
    adapted := ?_
    rank := cardEquivFin submodSubmod_2.rank
    rank_inj := injectiveAux_71 submodSubmod_2.rank_inj
    step := fun I => if UnivFilter4 I.1 then submodSubmod_2.step (finProdEquiv I.1) else 1
    finsuppDistinct := ?_
    wt := fun I => if UnivFilter4 I.1 then submodSubmod_2.wt (finProdEquiv I.1) else ℓ * I.1.card
    eNNRealLeMul := ?_
    shift := ?_
    total := ?_ }⟩
  · intro I I' h
    unfold matrixAux_436 at h
    split_ifs at h with hI h'
    · by_contra hc
      push Not at hc
      exact h (aevalMonomEqZero hΦ (by rw [degreeEqCard, degreeEqCard]; exact hc))
    · rw [h']
    · exact absurd rfl h
  · intro I
    split_ifs
    · exact submodSubmod_2.finsuppDistinct _
    · refine ⟨one_ne_zero, ?_⟩
      have : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
      rw [this]
      exact Real.one_le_exp hH0
  · intro I
    split_ifs
    · exact submodSubmod_2.eNNRealLeMul _ (degreeIffMem I)
    · rw [abs_of_nonneg (mul_nonneg hℓ (Nat.cast_nonneg _))]
      exact hwt I
  · intro I N
    by_cases hI : UnivFilter4 I.1
    · obtain ⟨P, hP, hcoAux, hzeroA, hle⟩ := submodSubmod_2.shift (finProdEquiv I.1) (degreeIffMem I) N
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
    · have place30 : finProdEquiv (univFilter_14 (k := k) (finProdEquiv I.1)) = finProdEquiv I.1 :=
        univFilter_13 (hbound I)
      have hNeA : I.1 ≠ univFilter_14 (finProdEquiv I.1) := fun h => hI h.symm
      have hcard : (univFilter_14 (k := k) (finProdEquiv I.1)).card = I.1.card := by
        rw [← degreeEqCard, place30, degreeEqCard]
      have hUnivFilterEqBy : UnivFilter4 (univFilter_14 (k := k) (finProdEquiv I.1)) := by
        unfold UnivFilter4
        rw [place30]
      have hvalAux : valueAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1)
          (arithmeticAllDegreesForm_46 N I.1 (univFilter_14 (finProdEquiv I.1))) = 0 := by
        rw [valueEqAeval_2, valueEqZero_406 N place30, map_zero]
      refine ⟨arithmeticAllDegreesForm_46 N I.1 (univFilter_14 (finProdEquiv I.1)), hvalAux, ?_, ?_, ?_⟩
      · rw [finProdFinEquivEq_3 s submodSubmod_2.Φ _ hI, phaseEq, phaseEqOne_3,
          phaseEqZero _ (fun hs => hNeA (eq_of_subset_of_card_le hs hcard.le))]
        simp [hI]
      · intro I' hlt
        by_cases hI' : UnivFilter4 I'.1
        · rw [finProdFinEquivEqAeval s hΦ _ hvalAux hI', valueEqZero_406 N place30]
          simp [mvPolyAux_25]
        · have hc := cardBound_131 submodSubmod_2.rank hI hI' hlt
          rw [finProdFinEquivEq_3 s submodSubmod_2.Φ _ hI', phaseEq, phaseEqZero,
            phaseEqZero, mul_zero, sub_zero]
          · intro hs
            exact hI' ((eq_of_subset_of_card_le hs (hcard.le.trans hc)) ▸ hUnivFilterEqBy)
          · intro hs
            have : I' = I := Subtype.ext (eq_of_subset_of_card_le hs hc)
            subst this
            exact lt_irrefl _ hlt
      · intro J
        simp only [arithmeticAllDegreesForm_46, hI, ite_false]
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
          ((if UnivFilter4 I.1.1 then submodSubmod_2.wt (finProdEquiv I.1.1) else ℓ * I.1.1.card) -
            ℓ * I.1.1.card) = 0 :=
      sum_eq_zero fun I _ => by simp [I.2]
    rw [hoff, add_zero, ← (toFunInvFun_13 hm).symm.sum_comp]
    refine le_of_eq_of_le ?_ submodSubmod_2.total
    rw [← sum_coe_sort (addSubmonoidIffCoeff r m)]
    refine sum_congr rfl fun μ _ => ?_
    have hμ := kBound_12 hm μ.2
    simp [toFunInvFun_13, unfoldAux_21 hμ, univFilter_13 hμ, cardDegree hμ]

theorem germAux_2 : NumFieldFinProdFinEquivCond := hkConstantCoeff

end Arithmetic.AllDegreesForm
end
end

/- P.M03798 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial

section taylorAux_2
variable {R : Type} [CommRing R] {r : ℕ}

private def idealMvPoly_27 (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) :=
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

private theorem coeffEqZero_12 {m : ℕ} {η : MvPolynomial (Fin r) R} :
    η ∈ idealMvPoly_27 R r m ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = 0 :=
  Iff.rfl

private theorem absurdNotLtZeroMem (η : MvPolynomial (Fin r) R) : η ∈ idealMvPoly_27 R r 0 :=
  coeffEqZero_12.2 fun _ h => absurd h (Nat.not_lt_zero _)

private theorem ltOfLtOfLeLe {a b : ℕ} (h : a ≤ b) : idealMvPoly_27 R r b ≤ idealMvPoly_27 R r a :=
  fun _ hη => coeffEqZero_12.2 fun μ hμ => coeffEqZero_12.1 hη μ (lt_of_lt_of_le hμ h)

private theorem mulMemAdd_7 {a b : ℕ} {x y : MvPolynomial (Fin r) R}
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

private theorem mvPolyMembership_24 (i : Fin r) :
    (X i : MvPolynomial (Fin r) R) ∈ idealMvPoly_27 R r 1 := by
  refine coeffEqZero_12.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp

private theorem monomialMemDegree (ν : Fin r →₀ ℕ) (c : R) :
    monomial ν c ∈ idealMvPoly_27 R r ν.degree := by
  classical
  refine coeffEqZero_12.2 fun μ hμ => ?_
  rw [coeff_monomial]
  split_ifs with h
  · subst h
    exact absurd hμ (lt_irrefl _)
  · rfl

private theorem subMembership_21 {η : MvPolynomial (Fin r) R} {a : R} (h : η.coeff 0 = a) :
    η - C a ∈ idealMvPoly_27 R r 1 := by
  refine coeffEqZero_12.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp [h]

private theorem subIff_26 {m : ℕ} {η η' : MvPolynomial (Fin r) R} :
    DegreeCoeffCond m η η' ↔ η - η' ∈ idealMvPoly_27 R r m := by
  simp only [DegreeCoeffCond, coeffEqZero_12, coeff_sub, sub_eq_zero]

/-- 用归纳法证明和式的归属条件。 -/
private theorem depMembership_11 {ι : Type} (S : Finset ι) (a : ι → ℕ)
    (x y : ι → MvPolynomial (Fin r) R) (hx : ∀ k ∈ S, x k ∈ idealMvPoly_27 R r (a k))
    (hxy : ∀ k ∈ S, x k - y k ∈ idealMvPoly_27 R r (a k + 1)) :
    ∏ k ∈ S, x k ∈ idealMvPoly_27 R r (∑ k ∈ S, a k) ∧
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
    have e : x k * ∏ j ∈ S, x j - y k * ∏ j ∈ S, y j =
        (x k - y k) * ∏ j ∈ S, x j + y k * (∏ j ∈ S, x j - ∏ j ∈ S, y j) := by ring
    rw [e]
    refine Ideal.add_mem _ ?_ ?_
    · have h3 := mulMemAdd_7 hk2Aux h1
      rwa [show a k + 1 + ∑ j ∈ S, a j = a k + ∑ j ∈ S, a j + 1 by ring] at h3
    · have hyk : y k ∈ idealMvPoly_27 R r (a k) := by
        have h4 := Ideal.sub_mem _ hk1Aux (ltOfLtOfLeLe (Nat.le_succ _) hk2Aux)
        simpa using h4
      have h5 := mulMemAdd_7 hyk h2
      rwa [← add_assoc] at h5

private theorem powMemDep_3 {a : ℕ} {x y : MvPolynomial (Fin r) R}
    (hx : x ∈ idealMvPoly_27 R r a) (hxy : x - y ∈ idealMvPoly_27 R r (a + 1)) (n : ℕ) :
    x ^ n ∈ idealMvPoly_27 R r (n * a) ∧ x ^ n - y ^ n ∈ idealMvPoly_27 R r (n * a + 1) := by
  have h := depMembership_11 (Finset.range n) (fun _ => a) (fun _ => x) (fun _ => y)
    (fun _ _ => hx) (fun _ _ => hxy)
  simpa [Finset.prod_const, Finset.sum_const, Finset.card_range] using h

end taylorAux_2

section Taylor
variable {F : Type} [Field F] {r : ℕ}

private theorem addEq_76 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    mvPolyAux_25 s (P + Q) = mvPolyAux_25 s P + mvPolyAux_25 s Q :=
  map_add (aeval fun i => C (s i) + X i) P Q

private theorem mulEq_143 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    mvPolyAux_25 s (P * Q) = mvPolyAux_25 s P * mvPolyAux_25 s Q :=
  map_mul (aeval fun i => C (s i) + X i) P Q

private theorem powEq_151 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    mvPolyAux_25 s (P ^ n) = mvPolyAux_25 s P ^ n :=
  map_pow (aeval fun i => C (s i) + X i) P n

private theorem prodEq_11 {ι : Type} (s : Fin r → 𝓞 F) (S : Finset ι)
    (P : ι → MvPolynomial (Fin r) ℤ) : mvPolyAux_25 s (∏ k ∈ S, P k) = ∏ k ∈ S, mvPolyAux_25 s (P k) :=
  map_prod (aeval fun i => C (s i) + X i) P S

private theorem valueEqZero_409 (s : Fin r → 𝓞 F) : mvPolyAux_25 s 0 = 0 :=
  map_zero (aeval fun i => C (s i) + X i)

private theorem coeffEqAeval_4 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    (mvPolyAux_25 s P).coeff 0 = aeval s P := by
  have h : (constantCoeff : MvPolynomial (Fin r) (𝓞 F) →+* 𝓞 F).toIntAlgHom.comp
      (aeval fun i => C (s i) + X i) = aeval s :=
    MvPolynomial.algHom_ext fun i => by simp
  exact DFunLike.congr_fun h P

private theorem totalDegreeEqAeval_3 (s : Fin r → 𝓞 F) (hs : Function.Surjective (valueAux s)) (a : 𝓞 F) :
    ∃ P : MvPolynomial (Fin r) ℤ, aeval s P = a := by
  obtain ⟨c, rfl⟩ := hs a
  refine ⟨∑ J, C (c J) * ∏ i ∈ J, X i, ?_⟩
  simp [valueAux, phaseAux]

private def MvPolyCond_31 (s : Fin r → 𝓞 F) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) : Prop :=
  ∃ P, η - mvPolyAux_25 s P ∈ idealMvPoly_27 (𝓞 F) r m

private theorem subZero (s : Fin r → 𝓞 F) {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : η ∈ idealMvPoly_27 (𝓞 F) r m) : MvPolyCond_31 s m η :=
  ⟨0, by rwa [valueEqZero_409, sub_zero]⟩

private theorem MvPolyCond_31.add {s : Fin r → 𝓞 F} {m : ℕ} {η η' : MvPolynomial (Fin r) (𝓞 F)}
    (h : MvPolyCond_31 s m η) (h' : MvPolyCond_31 s m η') : MvPolyCond_31 s m (η + η') := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨P', hP'⟩ := h'
  refine ⟨P + P', ?_⟩
  rw [addEq_76, show η + η' - (mvPolyAux_25 s P + mvPolyAux_25 s P') =
    (η - mvPolyAux_25 s P) + (η' - mvPolyAux_25 s P') by ring]
  exact Ideal.add_mem _ hP hP'

private theorem sumMembership_32 {ι : Type} {s : Fin r → 𝓞 F} {m : ℕ} (S : Finset ι)
    (η : ι → MvPolynomial (Fin r) (𝓞 F)) (h : ∀ k ∈ S, MvPolyCond_31 s m (η k)) :
    MvPolyCond_31 s m (∑ k ∈ S, η k) :=
  Finset.sum_induction η (MvPolyCond_31 s m) (fun _ _ => MvPolyCond_31.add)
    (subZero s (Submodule.zero_mem _)) h

private theorem MvPolyCond_31.mulEq_143 {s : Fin r → 𝓞 F} {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : MvPolyCond_31 s m η) (Q : MvPolynomial (Fin r) ℤ) : MvPolyCond_31 s m (mvPolyAux_25 s Q * η) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨Q * P, ?_⟩
  rw [Arithmetic.AllDegreesForm.mulEq_143, ← mul_sub]
  exact Ideal.mul_mem_left _ _ hP

/-- 逐步推得关于乘方的断言。 -/
private theorem degreeMonom {s : Fin r → 𝓞 F} (hs : Function.Surjective (valueAux s))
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
  rw [show C a * ∏ i ∈ μ.support, (d * X i) ^ μ i -
      mvPolyAux_25 s AlgebraicFunctionFields * ∏ i ∈ μ.support, mvPolyAux_25 s (Q i) ^ μ i =
      (C a - mvPolyAux_25 s AlgebraicFunctionFields) * ∏ i ∈ μ.support, (d * X i) ^ μ i +
        mvPolyAux_25 s AlgebraicFunctionFields * (∏ i ∈ μ.support, (d * X i) ^ μ i -
          ∏ i ∈ μ.support, mvPolyAux_25 s (Q i) ^ μ i) by ring]
  refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ hprodA.2)
  have h := mulMemAdd_7 arithmeticSubmodMatrix_87 hprodA.1
  rwa [add_comm 1] at h

private theorem asSumMulSum {s : Fin r → 𝓞 F} (hs : Function.Surjective (valueAux s))
    {d : MvPolynomial (Fin r) (𝓞 F)} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, d * X i - mvPolyAux_25 s (Q i) ∈ idealMvPoly_27 (𝓞 F) r 2) (j : ℕ)
    {η : MvPolynomial (Fin r) (𝓞 F)} (hη : η ∈ idealMvPoly_27 (𝓞 F) r j) :
    MvPolyCond_31 s (j + 1) (d ^ j * η) := by
  rw [η.as_sum, Finset.mul_sum]
  refine sumMembership_32 _ _ fun ν _ => ?_
  rcases lt_trichotomy ν.degree j with h | h | h
  · rw [coeffEqZero_12.1 hη ν h, monomial_zero, mul_zero]
    exact subZero s (Submodule.zero_mem _)
  · subst h
    exact degreeMonom hs hQ ν _
  · exact subZero s (Ideal.mul_mem_left _ _
      (ltOfLtOfLeLe (by omega) (monomialMemDegree ν _)))

private theorem subZeroSucc {s : Fin r → 𝓞 F} (hs : Function.Surjective (valueAux s))
    {mvPolyAux_1033 : MvPolynomial (Fin r) ℤ} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, mvPolyAux_25 s mvPolyAux_1033 * X i - mvPolyAux_25 s (Q i) ∈ idealMvPoly_27 (𝓞 F) r 2) (k : ℕ)
    (η : MvPolynomial (Fin r) (𝓞 F)) : MvPolyCond_31 s k (mvPolyAux_25 s mvPolyAux_1033 ^ (k ^ 2) * η) := by
  induction k with
  | zero => exact subZero s (absurdNotLtZeroMem _)
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q', hQ'⟩ := asSumMulSum hs hQ k hP
    refine ⟨mvPolyAux_1033 ^ (2 * k + 1) * P + mvPolyAux_1033 ^ (k + 1) * Q', ?_⟩
    rw [addEq_76, Arithmetic.AllDegreesForm.mulEq_143, Arithmetic.AllDegreesForm.mulEq_143, powEq_151,
      powEq_151]
    rw [show mvPolyAux_25 s mvPolyAux_1033 ^ ((k + 1) ^ 2) * η -
        (mvPolyAux_25 s mvPolyAux_1033 ^ (2 * k + 1) * mvPolyAux_25 s P + mvPolyAux_25 s mvPolyAux_1033 ^ (k + 1) * mvPolyAux_25 s Q') =
        mvPolyAux_25 s mvPolyAux_1033 ^ (k + 1) * (mvPolyAux_25 s mvPolyAux_1033 ^ k * (mvPolyAux_25 s mvPolyAux_1033 ^ (k ^ 2) * η -
          mvPolyAux_25 s P) - mvPolyAux_25 s Q') by ring]
    exact Ideal.mul_mem_left _ _ hQ'

private theorem powLeK {m k : ℕ} (hm : 1 ≤ m) (h : m ^ 3 < k + m) : m ^ 2 ≤ k := by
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

/-- 分情况证明条件 NumFieldSurjectiveCond。 -/
theorem eqZeroOrPosAbsurd : NumFieldSurjectiveCond := by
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
    rw [show d * X i - mvPolyAux_25 s (Q i) =
      -((C δ - d) * X i) - (mvPolyAux_25 s (Q i) - C δ * X i) by ring]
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
      rw [show d ^ k * (C δ - d) ^ (m ^ 3 - k) * c * η =
        (C δ - d) ^ (m ^ 3 - k) * (d ^ k * c * η) by ring]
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

/- P.M70324 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial TraceMulEqOneCommOfEquivTheory

section Main
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private lemma shiftEqAlgebraMap {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (p : Fin r → A)
    (f : MvPolynomial (Fin r) A) :
    map φ (aeval (fun i => C (p i) + X i) f) = aeval (fun i => C (φ (p i)) + X i) (map φ f) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  · ext x : 1; simp [algebraMap_eq]
  · funext i; simp

omit [NumberField F] in
private lemma algebraMapEqAeval_17 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    map (algebraMap (𝓞 F) F) (mvPolyAux_25 s P) =
      aeval (fun i => C ((s i : 𝓞 F) : F) + X i) (map (Int.castRingHom F) P) := by
  rw [mvPolyAux_25, aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp

private lemma houseLeN_2 (n : ℕ) : house (n : F) ≤ n := by
  have := house_intCast (K := F) (n : ℤ)
  simp only [Int.cast_natCast] at this
  rw [this]; simp

end Main

section ProjectiveVarietiesMeasurableSet
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private lemma toRingHomEq_6 (σ : F →ₐ[ℚ] ℂ) (Ψ : MvPolynomial (Fin r) F) (Q : MvPolynomial (Fin
    r) ℚ)
    (hQc : ∀ ν, Q.coeff ν = Algebra.trace ℚ F (Ψ.coeff ν)) :
    map σ.toRingHom (map (algebraMap ℚ F) Q) = ∑ τ : F →ₐ[ℚ] ℂ, map τ.toRingHom Ψ := by
  ext ν
  rw [coeff_map, coeff_map, coeff_sum, hQc]
  simp only [coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, eq_ratCast, linearMapEqFinBasis]
  rfl

private lemma evalEqAeval_26 (σ τ : F →ₐ[ℚ] ℂ) (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r)
    ℤ) :
    eval₂ (τ.toRingHom.comp (Int.castRingHom F)) (fun j => σ ((s j : 𝓞 F) : F)) P =
      σ ((aeval s P : 𝓞 F) : F) := by
  have h := eval₂_comp_left (σ.toRingHom.comp (algebraMap (𝓞 F) F)) (algebraMap ℤ (𝓞 F)) s P
  rw [aeval_def]
  have h2 : (σ.toRingHom.comp (algebraMap (𝓞 F) F)).comp (algebraMap ℤ (𝓞 F)) =
      τ.toRingHom.comp (Int.castRingHom F) := RingHom.ext_int _ _
  rw [h2] at h
  exact h.symm

open Classical in
private lemma constantCoeffEq_17 (σ τ : F →ₐ[ℚ] ℂ) (s : Fin r → 𝓞 F)
    (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (b' : Fin (finrank ℚ F) → F)
    (hSpanGtWithLp : ∀ i j, Algebra.trace ℚ F (b' i * ((valueAux s (c j) : 𝓞 F) : F)) = if i = j then 1 else
        0)
    (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ) (aevalAux_95 : ∀ i, aeval s (Pi i) = valueAux s (c
        i)) :
    constantCoeff (aeval (fun i => C (σ ((s i : 𝓞 F) : F)) + X i)
      (map τ.toRingHom (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)))) = if τ = σ then 1 else 0
          := by
  classical
  rw [powerSeriesEqEval, eval_map,
    ← sumEq_113 (fun i => ((valueAux s (c i) : 𝓞 F) : F)) b' hSpanGtWithLp σ τ]
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalEqAeval_26, aevalAux_95]
  rfl

omit [NumberField F] in
private lemma aevalEqMonom_3 (σ : F →+* ℂ) (p : Fin r → F) (a : (Fin r →₀ ℕ) → F) (S : Finset (Fin
    r →₀ ℕ)) :
    aeval (fun i => C (σ (p i)) + X i) (map σ (∑ μ ∈ S, C (a μ) * ∏ i, (X i - C (p i)) ^ μ i)) =
      ∑ μ ∈ S, monomial μ (σ (a μ)) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [map_mul, map_prod, map_pow, map_sub, map_X, map_C, aeval_X, aeval_C, algebraMap_eq,
    (add_sub_cancel_left)]
  rw [monomial_eq, Finsupp.prod_fintype]
  intro i; simp

/-- 用反证法证明左端表达式等于 ((η.coeff μ : 𝓞 F) : F)。 -/
private lemma aevalEqCoeff_8 (m : ℕ) (hm : 1 ≤ m) (s : Fin r → 𝓞 F)
    (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (b' : Fin (finrank ℚ F) → F)
    (hSpanGtWithLp : ∀ i j, Algebra.trace ℚ F (b' i * ((valueAux s (c j) : 𝓞 F) : F)) = if i = j then 1 else
        0)
    (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ) (aevalAux_95 : ∀ i, aeval s (Pi i) = valueAux s (c i))
    (η : MvPolynomial (Fin r) (𝓞 F)) (Ψ : MvPolynomial (Fin r) F)
    (hΨ : Ψ = icoAux_7 m (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) *
      ∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
        C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i)
    (Q : MvPolynomial (Fin r) ℚ) (hQc : ∀ ν, Q.coeff ν = Algebra.trace ℚ F (Ψ.coeff ν))
    (μ : Fin r →₀ ℕ) (hμ : μ.degree < m) :
    (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) (map (algebraMap ℚ F) Q)).coeff μ =
      ((η.coeff μ : 𝓞 F) : F) := by
  classical
  let σ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  apply σ.toRingHom.injective
  obtain ⟨T, hT⟩ : ∃ T : MvPolynomial (Fin r) ℂ →+* MvPolynomial (Fin r) ℂ,
      T = (aeval (fun i => C (σ ((s i : 𝓞 F) : F)) + X i) :
        MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ).toRingHom := ⟨_, rfl⟩
  have h1 : σ.toRingHom ((aeval (fun i => C ((s i : 𝓞 F) : F) + X i)
      (map (algebraMap ℚ F) Q)).coeff μ) = (T (∑ τ : F →ₐ[ℚ] ℂ, map τ.toRingHom Ψ)).coeff μ := by
    rw [← coeff_map, shiftEqAlgebraMap, toRingHomEq_6 σ Ψ Q hQc, hT]
    rfl
  have h2 : T (∑ τ : F →ₐ[ℚ] ℂ, map τ.toRingHom Ψ) = ∑ τ : F →ₐ[ℚ] ℂ,
      icoAux_7 m (T (map τ.toRingHom (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)))) *
        T (map τ.toRingHom (∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
          C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hΨ, map_mul, map_mul, icoEq, icoEq]
  have hcc : ∀ τ : F →ₐ[ℚ] ℂ, constantCoeff (T (map τ.toRingHom
      (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)))) = if τ = σ then 1 else 0 := by
    intro τ
    rw [hT]
    exact constantCoeffEq_17 σ τ s c b' hSpanGtWithLp Pi aevalAux_95
  rw [h1, h2, coeff_sum, Finset.sum_eq_single σ]
  · rw [icoAux_8 m hm (by rw [hcc]; simp) _ μ hμ, hT]
    erw [aevalEqMonom_3 σ.toRingHom (fun i => ((s i : 𝓞 F) : F)) (fun μ => ((η.coeff μ : 𝓞 F) :
        F))]
    rw [coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · have h0 : η.coeff μ = 0 := by
        by_contra h'
        exact h (Finset.mem_filter.mpr ⟨mem_support_iff.mpr h', hμ⟩)
      simp [h0]
  · intro τ _ hτ
    rw [icoAux_5 m (by rw [hcc]; simp [hτ]) _ μ hμ]
    simp
  · intro h; exact absurd (Finset.mem_univ σ) h
end ProjectiveVarietiesMeasurableSet

section PairComm
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

/-- 分情况证明 ν i ≤ 3 * m。 -/
private lemma mulBoundAux_198 (m : ℕ) (s : Fin r → 𝓞 F) (b' : Fin (finrank ℚ F) → F)
    (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ) (hPi : ∀ i j, (Pi i).degreeOf j ≤ 1)
    (η : MvPolynomial (Fin r) (𝓞 F)) (Ψ : MvPolynomial (Fin r) F)
    (hΨ : Ψ = icoAux_7 m (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) *
      ∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
        C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) :
    ∀ ν ∈ Ψ.support, ∀ i, ν i ≤ 3 * m := by
  have hCastRingHomEqBy : ∀ i, (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)).degreeOf i ≤ 1 := by
    intro i
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (degreeOf_C_mul_le _ _ _).trans ?_
    rw [degreeOf_le_iff]
    intro ν hν
    exact (monomial_le_degreeOf i (support_map_subset _ _ hν)).trans (hPi j i)
  have hCardEqBy_39 : ∀ i, (∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
      C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i).degreeOf i ≤ m - 1 := by
    intro i
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun μ hμ => ?_)
    refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
    have h1 : ∀ j, ((X j - C ((s j : 𝓞 F) : F)) ^ μ j : MvPolynomial (Fin r) F).degreeOf i ≤ μ j
        := by
      intro j
      refine (degreeOf_pow_le _ _ _).trans ?_
      have : (X j - C ((s j : 𝓞 F) : F) : MvPolynomial (Fin r) F).degreeOf i ≤ 1 := by
        refine (degreeOf_sub_le _ _ _).trans (max_le ?_ (by rw [degreeOf_C]; omega))
        rw [degreeOf_X]; split_ifs <;> omega
      calc μ j * _ ≤ μ j * 1 := Nat.mul_le_mul_left _ this
        _ = μ j := mul_one _
    calc ∑ j, _ ≤ ∑ j, μ j := Finset.sum_le_sum fun j _ => h1 j
      _ = μ.degree := (finsuppEqSum_3 μ).symm
      _ ≤ m - 1 := by have := (Finset.mem_filter.mp hμ).2; omega
  intro ν hν i
  rw [hΨ] at hν
  have h1 := (monomial_le_degreeOf i hν).trans (degreeOf_mul_le i _ _)
  have := icoLeMul m i (hCastRingHomEqBy i)
  have := hCardEqBy_39 i
  omega

private lemma supportHouseLeFinrank (ℓ G : ℝ) (hG : 0 < G) (b' : Fin (finrank ℚ F) → F)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ)
    (hPi : ∀ i, DegreeOfCoeffCond ℓ 1 (Pi i) (2 * G)) :
    supportHouse_3 ℓ (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) ≤ 8 * finrank ℚ F * 2 ^ r := by
  refine (sumBound_13 _ _ _).trans ?_
  calc ∑ i, supportHouse_3 ℓ (C (b' i) * map (Int.castRingHom F) (Pi i))
      ≤ ∑ _i : Fin (finrank ℚ F), (4 / G) * (2 ^ r * (2 * G)) := by
        refine Finset.sum_le_sum fun i _ => (supportHouseLeHouse _ _ _).trans ?_
        have h1 := supportHouseLePow_2 (F := F) ℓ 1 (Pi i) (2 * G) (hPi i)
        have h2 : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
        norm_num at h1
        exact mul_le_mul h2 h1 (valueNonneg_41 _ _) (div_nonneg (by norm_num) hG.le)
    _ = 8 * finrank ℚ F * 2 ^ r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp; ring

/-- 给出 supportHouse_3 ℓ (icoAux_7 m L) 的上界。 -/
private lemma supportHouseBound_30 (ℓ : ℝ) (m : ℕ) (hm : 1 ≤ m) (L : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (icoAux_7 m L) ≤ (1 + 2 * supportHouse_3 ℓ L) ^ (2 * m - 1) := by
  have hIdealDistinct_7 := valueNonneg_41 ℓ L
  have hSupportHouseEq : supportHouse_3 ℓ (1 - L) ≤ 1 + supportHouse_3 ℓ L :=
    (subLeAdd_2 _ _ _).trans (by linarith [mvPolyLeOne_3 (F := F) (r := r) ℓ])
  have hValueNonnegEq_12 := valueNonneg_41 ℓ (1 - L)
  have htermA : ∀ k, supportHouse_3 ℓ (L ^ k * (1 - L) ^ (2 * m - 1 - k) *
      ((2 * m - 1).choose k : MvPolynomial (Fin r) F)) ≤
      supportHouse_3 ℓ L ^ k * supportHouse_3 ℓ (1 - L) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : ℝ) := by
    intro k
    rw [← map_natCast (C : F →+* MvPolynomial (Fin r) F), mul_comm]
    refine (supportHouseLeHouse _ _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul ?_ (houseLeN_2 _) (house_nonneg _) (by positivity)
    refine (mulBoundAux_10 _ _ _).trans ?_
    exact mul_le_mul (powBoundAux_62 _ _ _) (powBoundAux_62 _ _ _) (valueNonneg_41 _ _)
      (pow_nonneg (valueNonneg_41 _ _) _)
  rw [icoAux_7]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc _ ≤ ∑ k ∈ Finset.Ico m (2 * m), supportHouse_3 ℓ (L ^ k * (1 - L) ^ (2 * m - 1 - k) *
        ((2 * m - 1).choose k : MvPolynomial (Fin r) F)) := sumBound_13 _ _ _
    _ ≤ ∑ k ∈ Finset.Ico m (2 * m),
        supportHouse_3 ℓ L ^ k * supportHouse_3 ℓ (1 - L) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : ℝ) :=
        Finset.sum_le_sum fun k _ => htermA k
    _ ≤ ∑ k ∈ Finset.range (2 * m - 1 + 1),
        supportHouse_3 ℓ L ^ k * supportHouse_3 ℓ (1 - L) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
        · intro k _ _; positivity
    _ = (supportHouse_3 ℓ L + supportHouse_3 ℓ (1 - L)) ^ (2 * m - 1) := (add_pow _ _ _).symm
    _ ≤ (1 + 2 * supportHouse_3 ℓ L) ^ (2 * m - 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _

/-- 以 m ^ r * (2 ^ m * B) 为上界。 -/
private lemma supportHouseLePow (ℓ B : ℝ) (hB : 0 ≤ B) (m : ℕ) (hm : 1 ≤ m) (s : Fin r → 𝓞 F)
    (hsF : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (η : MvPolynomial (Fin r) (𝓞 F))
    (hη : DegreeHouseCond ℓ m η B) :
    supportHouse_3 ℓ (∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
      C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) ≤ m ^ r * (2 ^ m * B)
          := by
  refine (sumBound_13 _ _ _).trans ?_
  have hXs : ∀ i, supportHouse_3 ℓ (X i - C ((s i : 𝓞 F) : F) : MvPolynomial (Fin r) F) ≤
      2 * Real.exp ℓ := by
    intro i
    refine (subLeAdd_2 _ _ _).trans ?_
    linarith [supportHouseLeExp_2 (F := F) ℓ i, mvPolyLeHouse (F := F) (r := r) ℓ ((s i : 𝓞 F) : F), hsF i]
  have htermA : ∀ μ ∈ η.support.filter (fun μ => μ.degree < m),
      supportHouse_3 ℓ (C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) ≤
        2 ^ m * B := by
    intro μ hμ
    have hμm := (Finset.mem_filter.mp hμ).2
    refine (supportHouseLeHouse _ _ _).trans ?_
    have hprodA : supportHouse_3 ℓ (∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) ≤
        (2 * Real.exp ℓ) ^ μ.degree := by
      rw [finsuppEqSum_3, ← Finset.prod_pow_eq_pow_sum]
      refine (prodBound_2 _ _ _).trans ?_
      exact Finset.prod_le_prod₀ (fun i _ => valueNonneg_41 _ _) fun i _ =>
        (powBoundAux_62 _ _ _).trans (pow_le_pow_left₀ (valueNonneg_41 _ _) (hXs i) _)
    calc house ((η.coeff μ : 𝓞 F) : F) * supportHouse_3 ℓ _
        ≤ house ((η.coeff μ : 𝓞 F) : F) * (2 * Real.exp ℓ) ^ μ.degree :=
          mul_le_mul_of_nonneg_left hprodA (house_nonneg _)
      _ = 2 ^ μ.degree * (house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree)) := by
          rw [mul_pow, mul_comm ℓ, Real.exp_nat_mul]; ring
      _ ≤ 2 ^ m * B :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) hμm.le) (hη μ hμm)
            (mul_nonneg (house_nonneg _) (Real.exp_pos _).le) (by positivity)
  have hsub : η.support.filter (fun μ => μ.degree < m) ⊆ univImage_2 r (m - 1) := by
    intro μ hμ
    have hμm := (Finset.mem_filter.mp hμ).2
    refine univImageMembership fun i => ?_
    have : μ i ≤ μ.degree := by
      rw [finsuppEqSum_3]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hcard := (Finset.card_le_card hsub).trans (univImageLePow (r := r) (m - 1))
  rw [Nat.sub_add_cancel hm] at hcard
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc _ ≤ ∑ _μ ∈ η.support.filter (fun μ => μ.degree < m), 2 ^ m * B := Finset.sum_le_sum htermA
    _ = (η.support.filter (fun μ => μ.degree < m)).card * (2 ^ m * B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ m ^ r * (2 ^ m * B) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) hB)
        exact_mod_cast hcard

private lemma powLeExp_4 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n

/-- 以 Real.exp (10 * m * Λ) 为上界。 -/
private lemma supportHouseLeExp_10 (m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ)
    (hsF : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (hℓ : 0 ≤ ℓ) (hMulBound_27 : ℓ * r ≤ Λ)
    (hr : (r : ℝ) ≤ Λ) (R : MvPolynomial (Fin r) F) (hR : R.support ⊆ univImage_2 r (3 * m))
    (hDegLeMul : ∀ ν ∈ R.support, ν.degree ≤ r * (3 * m)) (houseCoeff : ∀ ν, house (R.coeff ν) ≤ 1 / 2) :
    supportHouse_3 ℓ (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) R) ≤ Real.exp (10 * m * Λ) := by
  refine (aevalLeSupport_2 _ _ _).trans ?_
  have hg : ∀ i, supportHouse_3 ℓ (C ((s i : 𝓞 F) : F) + X i : MvPolynomial (Fin r) F) ≤
      2 * Real.exp ℓ := fun i => (addBound_36 _ _ _).trans
    (by linarith [supportHouseLeExp_2 (F := F) ℓ i, mvPolyLeHouse (F := F) (r := r) ℓ ((s i : 𝓞 F) : F),
        hsF i])
  have lamAux_79 : 1 ≤ 2 * Real.exp ℓ := by linarith [Real.one_le_exp hℓ]
  have htermA : ∀ ν ∈ R.support, house (R.coeff ν) *
      ∏ i, supportHouse_3 ℓ (C ((s i : 𝓞 F) : F) + X i) ^ ν i ≤ 1 / 2 * (2 * Real.exp ℓ) ^ (r * (3 * m))
          := by
    intro ν hν
    refine mul_le_mul (houseCoeff ν) ?_ (Finset.prod_nonneg fun i _ => pow_nonneg (valueNonneg_41 _ _) _)
      (by norm_num)
    calc ∏ i, supportHouse_3 ℓ (C ((s i : 𝓞 F) : F) + X i) ^ ν i ≤ ∏ i, (2 * Real.exp ℓ) ^ ν i :=
          Finset.prod_le_prod₀ (fun i _ => pow_nonneg (valueNonneg_41 _ _) _) fun i _ =>
            pow_le_pow_left₀ (valueNonneg_41 _ _) (hg i) _
      _ = (2 * Real.exp ℓ) ^ ν.degree := by rw [finsuppEqSum_3, Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := pow_le_pow_right₀ lamAux_79 (hDegLeMul ν hν)
  have hcard : (R.support.card : ℝ) ≤ (3 * m + 1) ^ r := by
    exact_mod_cast (Finset.card_le_card hR).trans (univImageLePow _)
  have hA : ((3 * m + 1 : ℝ)) ^ r ≤ Real.exp (3 * m * r) := by
    rw [show (3 * m * r : ℝ) = r * (3 * m) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (3 * m : ℝ)]) r
  have hB2 : (2 * Real.exp ℓ) ^ (r * (3 * m)) ≤ Real.exp (3 * m * r + 3 * m * Λ) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have := powLeExp_4 (r * (3 * m))
    calc (2 : ℝ) ^ (r * (3 * m)) * Real.exp (((r * (3 * m) : ℕ) : ℝ) * ℓ)
        ≤ Real.exp ((r * (3 * m) : ℕ)) * Real.exp (((r * (3 * m) : ℕ) : ℝ) * ℓ) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = Real.exp (3 * m * r + 3 * m * (ℓ * r)) := by rw [← Real.exp_add]; push_cast; ring_nf
      _ ≤ Real.exp (3 * m * r + 3 * m * Λ) := by
          gcongr
  have hΛ : 0 ≤ Λ := le_trans (Nat.cast_nonneg r) hr
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∑ ν ∈ R.support, house (R.coeff ν) * ∏ i, supportHouse_3 ℓ (C ((s i : 𝓞 F) : F) + X i) ^ ν i
      ≤ ∑ realAux_124 ∈ R.support, 1 / 2 * (2 * Real.exp ℓ) ^ (r * (3 * m)) := Finset.sum_le_sum htermA
    _ = R.support.card * (1 / 2 * (2 * Real.exp ℓ) ^ (r * (3 * m))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (3 * m * r) * (1 / 2 * Real.exp (3 * m * r + 3 * m * Λ)) := by
        gcongr
        exact hcard.trans hA
    _ ≤ Real.exp (3 * m * r) * Real.exp (3 * m * r + 3 * m * Λ) := by
        gcongr; linarith [(Real.exp_pos (3 * m * r + 3 * m * Λ)).le]
    _ = Real.exp (6 * m * r + 3 * m * Λ) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (10 * m * Λ) := by
        gcongr
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith

/-- 以 Real.exp (30 * m ^ 3 * (r + indicator2 F)) 为上界。 -/
private lemma finrankLeExp_2 (m : ℕ) (hm : 1 ≤ m) :
    (finrank ℚ F : ℝ) * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * 2 ^ m)) ≤
      Real.exp (30 * m ^ 3 * (r + indicator2 F)) := by
  have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hDBound := finrankLeExp (F := F)
  have hD2Aux : (2 : ℝ) ≤ indicator2 F := by exact_mod_cast indicatorEqBound (F := F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hAddNeZero := powLeExp_4 r
  have hMulLtN := powLeExp_4 m
  have h32 := powLeExp_4 5
  have ha : 1 + 16 * (finrank ℚ F : ℝ) * 2 ^ r ≤ Real.exp (5 + r + indicator2 F) := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F * 2 ^ r := by
      have : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
      nlinarith
    calc 1 + 16 * (finrank ℚ F : ℝ) * 2 ^ r ≤ 2 ^ 5 * (2 ^ r * finrank ℚ F) := by nlinarith
      _ ≤ Real.exp 5 * (Real.exp r * Real.exp (indicator2 F)) := by
          gcongr
          · simpa using h32
      _ = Real.exp (5 + r + indicator2 F) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hPowEqSubfield : (1 + 16 * (finrank ℚ F : ℝ) * 2 ^ r) ^ (2 * m - 1) ≤
      Real.exp (2 * m * (5 + r + indicator2 F)) := by
    calc _ ≤ Real.exp (5 + r + indicator2 F) ^ (2 * m - 1) := pow_le_pow_left₀ (by positivity) ha _
      _ = Real.exp (((2 * m - 1 : ℕ) : ℝ) * (5 + r + indicator2 F)) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (2 * m * (5 + r + indicator2 F)) := by
          gcongr
          rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have hMLeR_2 : (m : ℝ) ^ r ≤ Real.exp (m * r) := by
    rw [show (m * r : ℝ) = r * m by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc (finrank ℚ F : ℝ) * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * 2 ^ m))
      ≤ Real.exp (indicator2 F) * (Real.exp (2 * m * (5 + r + indicator2 F)) *
          (Real.exp (m * r) * Real.exp m)) := by
        gcongr
    _ = Real.exp (indicator2 F + 2 * m * (5 + r + indicator2 F) + m * r + m) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (30 * m ^ 3 * (r + indicator2 F)) := by
        gcongr
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        have hm2Aux : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ hm1
        have hmm : (m : ℝ) ≤ m ^ 3 := by nlinarith
        nlinarith
end PairComm

/-- 用反证法证明条件 ArithAllDegreesFormCond_30。 -/
theorem eqZeroOrPosAbsurd_3 : ArithAllDegreesFormCond_30 := by
  intro hNF F _ _ r m s ℓ Λ B hP hB η hη
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, fun μ h => absurd h (Nat.not_lt_zero _), fun i => by simp, fun μ => ?_⟩
    have h0 : (0 : MvPolynomial (Fin r) ℤ).coeff μ = 0 := rfl
    rw [h0, Int.cast_zero, abs_zero, zero_mul]
    positivity
  obtain ⟨c, G, hG, ⟨-, b', hSpanGtWithLp, hb'⟩, hw⟩ := hP.frame
  have hsF : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ := hP.normLeHeight
  have hlift := (hNF F r 1 1 m s ℓ (2 * G) (2 * G) hsF).2.2
  choose Pi hliftAux aevalAux_95 using fun i => hlift (c i) (hw i)
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : MvPolynomial (Fin r) F,
      Ψ = icoAux_7 m (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) *
        ∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
          C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (Fin r) ℚ,
    Q = ∑ ν ∈ Ψ.support, monomial ν (Algebra.trace ℚ F (Ψ.coeff ν)) := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : MvPolynomial (Fin r) ℤ,
    P = ∑ ν ∈ Ψ.support, monomial ν (round (Algebra.trace ℚ F (Ψ.coeff ν))) := ⟨_, rfl⟩
  have hQc : ∀ ν, Q.coeff ν = Algebra.trace ℚ F (Ψ.coeff ν) := by
    intro ν
    rw [hQ, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.mp h, map_zero]
  have hPc : ∀ ν, P.coeff ν = round (Algebra.trace ℚ F (Ψ.coeff ν)) := by
    intro ν
    rw [hPdef, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.mp h, map_zero, round_zero]
  have hMulBoundEq_13 := mulBoundAux_198 m s b' Pi (fun i => (hliftAux i).1) η Ψ hΨ
  have hDegreeEqBy : ∀ ν ∈ Ψ.support, ν.degree ≤ r * (3 * m) := by
    intro ν hν
    rw [finsuppEqSum_3]
    calc ∑ i, ν i ≤ ∑ _i : Fin r, 3 * m := Finset.sum_le_sum fun i _ => hMulBoundEq_13 ν hν i
      _ = r * (3 * m) := by simp
  have hValueNonneg_25 := hP.size.1
  have hMulBound_27 := hP.size.2.1
  have hr : (r : ℝ) ≤ Λ := by
    linarith [hP.size.2.2, valueNonneg_71 (F := F), logNonneg_12 (F := F)]
  have hSupportHouseBound : supportHouse_3 ℓ Ψ ≤
      (1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * (2 ^ m * B)) := by
    rw [hΨ]
    refine (mulBoundAux_10 _ _ _).trans (mul_le_mul ?_ (supportHouseLePow ℓ B hB m hm s hsF η hη)
      (valueNonneg_41 _ _) (by positivity))
    refine (supportHouseBound_30 ℓ m hm _).trans (pow_le_pow_left₀ (by
      have := valueNonneg_41 ℓ (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)); positivity) ?_ _)
    linarith [supportHouseLeFinrank (F := F) (r := r) ℓ G hG b' hb' Pi hliftAux]
  obtain ⟨R, hR⟩ : ∃ R : MvPolynomial (Fin r) F,
    R = map (algebraMap ℚ F) Q - map (Int.castRingHom F) P := ⟨_, rfl⟩
  have houseCoeff : ∀ ν, R.coeff ν = ((Q.coeff ν - P.coeff ν : ℚ) : F) := by
    intro ν
    rw [hR, coeff_sub, coeff_map, coeff_map]
    push_cast
    rfl
  have hSupportEqBy_10 : R.support ⊆ Ψ.support := by
    intro ν hν
    by_contra h
    apply mem_support_iff.mp hν
    rw [houseCoeff, hQc, hPc, notMem_support_iff.mp h]
    simp
  have hHouseEqBy_7 : ∀ ν, house (R.coeff ν) ≤ 1 / 2 := by
    intro ν
    rw [houseCoeff]
    refine (houseBound_6 _).trans ?_
    rw [hPc, ← hQc]
    have := abs_sub_round (Q.coeff ν)
    have h' := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at h' ⊢
    exact h'
  have hTR := supportHouseLeExp_10 m s ℓ Λ hsF hValueNonneg_25 hMulBound_27 hr R
    (fun ν hν => univImageMembership (hMulBoundEq_13 ν (hSupportEqBy_10 hν))) (fun ν hν => hDegreeEqBy ν (hSupportEqBy_10 hν)) hHouseEqBy_7
  refine ⟨P, fun μ hμ => ?_, ⟨fun i => ?_, fun ν => ?_⟩⟩
  · have hcoe : (((η - mvPolyAux_25 s P).coeff μ : 𝓞 F) : F) =
        (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) R).coeff μ := by
      rw [coeff_sub, hR, map_sub, coeff_sub,
        aevalEqCoeff_8 m hm s c b' hSpanGtWithLp Pi aevalAux_95 η Ψ hΨ Q hQc μ hμ, ← algebraMapEqAeval_17, coeff_map]
      push_cast
      rfl
    rw [hcoe]
    exact (houseBound_5 _ _ _).trans hTR
  · rw [degreeOf_le_iff]
    intro ν hν
    refine (hMulBoundEq_13 ν ?_ i).trans (by omega)
    by_contra h
    apply mem_support_iff.mp hν
    rw [hPc, notMem_support_iff.mp h, map_zero, round_zero]
  · by_cases hν : ν ∈ Ψ.support
    · rw [hPc]
      have hq := traceLeFinrank (Ψ.coeff ν)
      have weierstrassCurve_31 : |((round (Algebra.trace ℚ F (Ψ.coeff ν)) : ℤ) : ℝ)| ≤
          |((Algebra.trace ℚ F (Ψ.coeff ν) : ℚ) : ℝ)| + 1 / 2 := by
        have h1 := abs_sub_round (Algebra.trace ℚ F (Ψ.coeff ν))
        have h2 : |((Algebra.trace ℚ F (Ψ.coeff ν) : ℚ) : ℝ) -
            ((round (Algebra.trace ℚ F (Ψ.coeff ν)) : ℤ) : ℝ)| ≤ 1 / 2 := by
          have h1Impl := (Rat.cast_le (K := ℝ)).mpr h1
          push_cast at h1Impl
          exact h1Impl
        have h3 := abs_sub_abs_le_abs_sub ((round (Algebra.trace ℚ F (Ψ.coeff ν)) : ℤ) : ℝ)
          ((Algebra.trace ℚ F (Ψ.coeff ν) : ℚ) : ℝ)
        rw [abs_sub_comm] at h3
        linarith
      have hN := (houseBound_5 ℓ Ψ ν).trans hSupportHouseBound
      have hexpAux : Real.exp (ℓ * ν.degree) ≤ Real.exp (3 * m * Λ) := by
        apply Real.exp_le_exp.mpr
        have h1 : (ν.degree : ℝ) ≤ r * (3 * m) := by exact_mod_cast hDegreeEqBy ν hν
        calc ℓ * ν.degree ≤ ℓ * (r * (3 * m)) := mul_le_mul_of_nonneg_left h1 hValueNonneg_25
          _ = 3 * m * (ℓ * r) := by ring
          _ ≤ 3 * m * Λ := by gcongr
      have hK := finrankLeExp_2 (F := F) (r := r) m hm
      have hE0 := Real.exp_pos (ℓ * ν.degree)
      have hH0 := house_nonneg (Ψ.coeff ν)
      calc |((round (Algebra.trace ℚ F (Ψ.coeff ν)) : ℤ) : ℝ)| * Real.exp (ℓ * ν.degree)
          ≤ (finrank ℚ F * house (Ψ.coeff ν) + 1 / 2) * Real.exp (ℓ * ν.degree) :=
            mul_le_mul_of_nonneg_right (by linarith) hE0.le
        _ = finrank ℚ F * (house (Ψ.coeff ν) * Real.exp (ℓ * ν.degree)) +
            1 / 2 * Real.exp (ℓ * ν.degree) := by ring
        _ ≤ finrank ℚ F * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * (2 ^ m * B))) +
            1 / 2 * Real.exp (3 * m * Λ) := by gcongr
        _ = (finrank ℚ F * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * 2 ^ m))) * B +
            1 / 2 * Real.exp (3 * m * Λ) := by ring
        _ ≤ Real.exp (30 * m ^ 3 * (r + indicator2 F)) * B + Real.exp (3 * m * Λ) := by
            gcongr
            linarith [Real.exp_pos (3 * m * Λ)]
    · rw [hPc, notMem_support_iff.mp hν, map_zero, round_zero, Int.cast_zero, abs_zero, zero_mul]
      positivity

end Arithmetic.AllDegreesForm
end
end

/- P.M63793 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module

private theorem houseBoundLocal63793 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    (x : F) : w x ≤ house x := by
  rw [← w.norm_embedding_eq x]
  exact norm_embedding_le_house x w.embedding

private theorem houseLeX {F : Type} [Field F] [NumberField F] {x : F}
    {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  rw [house, canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h _

private theorem valueNonneg_11 (F : Type) [Field F] [NumberField F] :
    0 ≤ logRootDiscr F := by
  unfold logRootDiscr
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

private theorem unfoldFinrankLe (F : Type) [Field F] [NumberField F] :
    2 ≤ finrankExp F := by
  unfold finrankExp
  have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h2 : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp (valueNonneg_11 F)
  have h3 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ h1
  nlinarith

private theorem houseBound_24 (hb : NumFieldFinrankExpCond) (F : Type) [Field F] [NumberField F]
    {R : ℝ} (hR : 0 < R) : {x : 𝓞 F | house (x : F) ≤ R}.Finite := by
  by_contra h
  have hc := hb F R hR.le
  rw [Set.Infinite.ncard h, Nat.cast_zero] at hc
  have hμ := unfoldFinrankLe F
  have : 0 < (R / (4 * finrankExp F)) ^ finrank ℚ F := by positivity
  linarith

private theorem aLeExp {a r R ε : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (hε : 0 < ε)
    (h1 : a ≤ R) (h2 : a * r ≤ 2 * ε) :
    a ≤ 2 * R * Real.exp (-Real.posLog (R * r / ε)) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  rcases le_or_gt (R * r / ε) 1 with h | h
  · rw [(Real.posLog_eq_zero_iff _).mpr (by rw [abs_of_nonneg (by positivity)]; exact h),
      Real.exp_zero]
    linarith
  · rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact h.le),
      Real.exp_log (by linarith), mul_div_assoc', div_le_iff₀ hε]
    nlinarith [mul_le_mul_of_nonneg_left h2 hR]

private theorem expStrictBound_13 {L D ε : ℝ} (hL : 0 ≤ L) (hD : 2 * L + 5 ≤ D)
    (hε : ε ≤ Real.exp (-9 * D)) : 8 * Real.exp (7 * D) * ε < Real.exp (-L) := by
  have h1 : Real.exp (10 + 7 * D + -9 * D) ≤ Real.exp (-L) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_add, Real.exp_add] at h1
  have h2 : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp 10]
  have h3 : 0 < Real.exp (7 * D) * Real.exp (-9 * D) := by positivity
  have h4 : Real.exp (7 * D) * ε ≤ Real.exp (7 * D) * Real.exp (-9 * D) :=
    mul_le_mul_of_nonneg_left hε (Real.exp_pos _).le
  nlinarith

/-- 给出 A ^ 2 * (1 + 8 * Real.exp (6 * D)) 的上界。 -/
private theorem expStrictBound_2 {A μ L D : ℝ} (hA : 2 ≤ A) (hμ : 2 ≤ μ) (hL : 0 ≤ L)
    (hD : 2 * Real.log A + 2 * (Real.log (3 * μ) + L) + 5 ≤ D) :
    A ^ 2 * (1 + 8 * Real.exp (6 * D)) < Real.exp (7 * D) / 2 / (4 * μ) := by
  have hA0Aux : 0 < A := by linarith
  have h3μ : 0 < 3 * μ := by linarith
  have hExpEqBy_37 : A * A * (3 * μ * (3 * μ)) * Real.exp 5 ≤ Real.exp D := by
    have h := Real.exp_le_exp.mpr (show (Real.log A + Real.log A) +
      (Real.log (3 * μ) + Real.log (3 * μ)) + 5 ≤ D by linarith)
    simp only [Real.exp_add, Real.exp_log hA0Aux, Real.exp_log h3μ] at h
    linarith
  have h5 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp 5]
  have hμA : 0 < μ * A ^ 2 := by positivity
  have s1 : A * A * (3 * μ * (3 * μ)) * 6 ≤ A * A * (3 * μ * (3 * μ)) * Real.exp 5 :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  have s2 : 72 * μ * A ^ 2 < A * A * (3 * μ * (3 * μ)) * 6 := by
    nlinarith [mul_le_mul_of_nonneg_left hμ hμA.le]
  have hlAImpl := Real.log_nonneg (show (1 : ℝ) ≤ A by linarith)
  have realAux_36 := Real.log_nonneg (show (1 : ℝ) ≤ 3 * μ by linarith)
  have hE : 1 ≤ Real.exp (6 * D) := Real.one_le_exp (by linarith)
  have s3A : A ^ 2 * (1 + 8 * Real.exp (6 * D)) * (2 * (4 * μ)) ≤
      72 * μ * A ^ 2 * Real.exp (6 * D) := by
    nlinarith [mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 8 * μ * A ^ 2)]
  have s4A : 72 * μ * A ^ 2 * Real.exp (6 * D) < Real.exp D * Real.exp (6 * D) :=
    mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
  rw [div_div, lt_div_iff₀ (by positivity), show 7 * D = D + 6 * D by ring, Real.exp_add]
  linarith

section Dual
variable {F : Type} [Field F] [NumberField F]

private theorem arithmeticAllDegreesForm_56 {ι : Type} (b : ι → 𝓞 F) (x : 𝓞 F) {z : F}
    (hz : TraceHouseCond (id : 𝓞 F → 𝓞 F) z) : TraceHouseCond b ((x : F) * z) := fun i => by
  obtain ⟨m, hm⟩ := hz (x * b i)
  exact ⟨m, by rw [← hm]; congr 1; simp only [id]; push_cast; ring⟩

private theorem addMulMapAddMap {ι : Type} {b : ι → 𝓞 F} {x y : F} (hx : TraceHouseCond b x)
    (hy : TraceHouseCond b y) : TraceHouseCond b (x + y) := fun i => by
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩

private theorem subMulMapSubMap {ι : Type} {b : ι → 𝓞 F} {x y : F} (hx : TraceHouseCond b x)
    (hy : TraceHouseCond b y) : TraceHouseCond b (x - y) := fun i => by
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

end Dual

/-- 用反证法证明共轭绝对值的比较关系。 -/
private theorem houseLeCard_3 (hb : NumFieldFinrankExpCond) (hi : NumFieldIdealCond_7) (hn : NumFieldHouseCond_4)
    (hm : NumFieldExpCond_6) {F : Type} [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (T : Finset F) (hT : ∀ l, TraceHouseCond b l → ∃ t ∈ T, TraceHouseCond (id : 𝓞 F → 𝓞 F) (l - t))
    (t : F) {D ε : ℝ} (hε : 0 < ε)
    (finsuppSingle_53 : 8 * Real.exp (7 * D) * ε < Real.exp (-logRootDiscr F))
    (hUnivGtGood : ¬ IdealLogCond t (Real.exp (7 * D)) ε D) :
    (({s : 𝓞 F | house (s : F) ≤ Real.exp (7 * D) / 2 ∧
      HouseFinrankCond b ((s : F) * t) ε}.ncard : ℕ) : ℝ) ≤
      T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F := by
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
  have hsub : {s : 𝓞 F | house (s : F) ≤ Real.exp (7 * D) ∧ ∃ η,
      TraceHouseCond (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * t - η) ≤ 2 * ε} ⊆
      {s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w} := by
    rintro s ⟨hs, hη⟩
    obtain ⟨hsIImpl, hst⟩ := hLogBd36 s hs hη
    refine ⟨hsIImpl, fun w => aLeExp (by positivity) hR0Aux.le hε
      ((houseBoundLocal63793 w _).trans hs) ?_⟩
    rw [← map_mul]
    exact (houseBoundLocal63793 w _).trans hst
  have hfin : {s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.Finite :=
    (houseBound_24 hb F (R := 2 * Real.exp (7 * D)) (by positivity)).subset fun s hs =>
      houseLeX fun w => (hs.2 w).trans (hExpEqMinLeRight w)
  have hN : (0 : ℝ) < Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  have hFinrankLtLog : (finrank ℚ F : ℝ) * D < Real.log (Ideal.absNorm I) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (Real.exp (7 * D) * w (t - y) / ε) := by
    by_contra hle
    exact hUnivGtGood ⟨y, I, hI, hmem, not_lt.mp hle⟩
  have hprodA : ∏ w, ρ w ^ w.mult = (2 * Real.exp (7 * D)) ^ finrank ℚ F *
      Real.exp (-∑ w : InfinitePlace F,
        w.mult * Real.posLog (Real.exp (7 * D) * w (t - y) / ε)) := by
    rw [hρ, Finset.prod_congr rfl (fun w _ => mul_pow _ _ _), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      Finset.prod_congr rfl (fun w _ => (Real.exp_nat_mul _ _).symm), ← Real.exp_sum,
      ← Finset.sum_neg_distrib]
    simp only [mul_neg]
  have hkeyAux : (∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ) ≤
      (2 * Real.exp (6 * D)) ^ finrank ℚ F := by
    have e1 : (2 * Real.exp (6 * D)) ^ finrank ℚ F = (2 * Real.exp (7 * D)) ^ finrank ℚ F *
        Real.exp (-((finrank ℚ F : ℝ) * D)) := by
      rw [show -((finrank ℚ F : ℝ) * D) = (finrank ℚ F : ℝ) * (-D) by ring, Real.exp_nat_mul,
        ← mul_pow, mul_assoc, ← Real.exp_add]
      ring_nf
    rw [hprodA, div_le_iff₀ hN, e1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.exp_log hN, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hd0Aux : finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  have hClBallMem : 0 ≤ (∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ) :=
    div_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (kAux w) _) (Nat.cast_nonneg _)
  have oneLeExpExp : ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹) ≤
      2 * Real.exp (6 * D) := by
    calc _ ≤ ((2 * Real.exp (6 * D)) ^ finrank ℚ F) ^ ((finrank ℚ F : ℝ)⁻¹) :=
          Real.rpow_le_rpow hClBallMem hkeyAux (by positivity)
      _ = _ := Real.pow_rpow_inv_natCast (by positivity) hd0Aux
  refine (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)).trans
    ((hi F I ρ hI kAux).trans (pow_le_pow_left₀ (by positivity) ?_ _))
  linarith

/-- 用反证法证明条件 ArithAllDegreesFormCond_64。 -/
theorem valueNonnegFinrank : ArithAllDegreesFormCond_64 := by
  intro hb hc hi hn hm F _ _ b G D ε hG hbG hD hε hPowEqMulLeMulOfNonnegLeft_6
  classical
  obtain ⟨T, isPreconnected12, hEqAux_35, hT⟩ := hc F b G hbG
  have hL := valueNonneg_11 F
  have hμ := unfoldFinrankLe F
  have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hd0Aux : finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  have hA : 2 ≤ 2 * (finrank ℚ F : ℝ) * G := by nlinarith
  have hLogLeAdd_3 := Real.log_nonneg (show (1 : ℝ) ≤ 2 * finrank ℚ F * G by linarith)
  have hLogEq_5 := Real.log_nonneg (show (1 : ℝ) ≤ 3 * finrankExp F by linarith)
  unfold logAux_4 at hD
  have finsuppSingle_53 : 8 * Real.exp (7 * D) * ε < Real.exp (-logRootDiscr F) :=
    expStrictBound_13 hL (by linarith) hPowEqMulLeMulOfNonnegLeft_6
  set suppLeLog := T.filter (fun t => ¬ IdealLogCond t (Real.exp (7 * D)) ε D) with hUnivGtGood
  have hex : ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) / 2 ∧
      ∀ t ∈ suppLeLog, ¬ HouseFinrankCond b ((s : F) * t) ε := by
    by_contra hcon
    push Not at hcon
    have hfin := houseBound_24 hb F (R := Real.exp (7 * D) / 2) (by positivity)
    set S : F → Set (𝓞 F) := fun t =>
      {s : 𝓞 F | house (s : F) ≤ Real.exp (7 * D) / 2 ∧ HouseFinrankCond b ((s : F) * t) ε} with hS
    have hFilterEqBy_2 : hfin.toFinset ⊆ suppLeLog.biUnion (fun t => hfin.toFinset.filter (· ∈ S t)) := by
      intro s hs
      obtain ⟨t, ht, hst⟩ := hcon s (hfin.mem_toFinset.mp hs)
      exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hs, hfin.mem_toFinset.mp hs, hst⟩⟩
    have hcardS : ∀ t ∈ suppLeLog, ((hfin.toFinset.filter (· ∈ S t)).card : ℝ) ≤
        T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F := by
      intro t ht
      have heq : ((hfin.toFinset.filter (· ∈ S t) : Finset (𝓞 F)) : Set (𝓞 F)) = S t := by
        ext s
        rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
      rw [← Set.ncard_coe_finset, heq]
      exact houseLeCard_3 hb hi hn hm b T hT t hε finsuppSingle_53 (Finset.mem_filter.mp ht).2
    have hball := hb F (Real.exp (7 * D) / 2) (by positivity)
    rw [Set.ncard_eq_toFinset_card _ hfin] at hball
    have hupAux : (hfin.toFinset.card : ℝ) ≤
        suppLeLog.card * (T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) := by
      calc (hfin.toFinset.card : ℝ)
          ≤ ((suppLeLog.biUnion (fun t => hfin.toFinset.filter (· ∈ S t))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hFilterEqBy_2
        _ ≤ ∑ t ∈ suppLeLog, ((hfin.toFinset.filter (· ∈ S t)).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ suppLeLog, (T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) :=
            Finset.sum_le_sum hcardS
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hCardEqCardFilterLe_3 : (suppLeLog.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_filter_le _ _
    have hY : (0 : ℝ) ≤ (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F := by positivity
    have hlowAux : (suppLeLog.card : ℝ) * (T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) ≤
        ((2 * finrank ℚ F * G) ^ 2 * (1 + 8 * Real.exp (6 * D))) ^ finrank ℚ F := by
      calc _ ≤ (2 * (finrank ℚ F : ℝ) * G) ^ finrank ℚ F *
            ((2 * finrank ℚ F * G) ^ finrank ℚ F * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) :=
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

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem linearIndependentAux_14 {v w : Fin (finrank ℚ F) → F}
    (h : ∀ i j, Algebra.trace ℚ F (v i * w j) = if i = j then 1 else 0) :
    LinearIndependent ℚ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have := congrArg (fun x => Algebra.trace ℚ F (x * w j)) hc
  simpa [Finset.sum_mul, map_sum, smul_mul_assoc, h] using this

private theorem reprEqTrace (v : Basis (Fin (finrank ℚ F)) ℚ F)
    (w : Fin (finrank ℚ F) → F)
    (h : ∀ i j, Algebra.trace ℚ F (v i * w j) = if i = j then 1 else 0)
    (x : F) (i : Fin (finrank ℚ F)) : v.repr x i = Algebra.trace ℚ F (x * w i) := by
  have key : Algebra.trace ℚ F ((∑ j, v.repr x j • v j) * w i) = v.repr x i := by
    simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, h, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [v.sum_repr] at key
  exact key.symm

private theorem unfoldAddSubgroup {ι : Type} (c : ι → 𝓞 F) {S : Set F}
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

private theorem gMemAddSubgroup_2 (v : Basis (Fin (finrank ℚ F)) ℚ F)
    (w : Fin (finrank ℚ F) → 𝓞 F)
    (h : ∀ i j, Algebra.trace ℚ F (v i * (w j : F)) = if i = j then 1 else 0) {g : F}
    (hg : TraceHouseCond w g) : g ∈ AddSubgroup.closure (Set.range v) := by
  rw [← v.sum_repr g]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  obtain ⟨m, hm⟩ := hg i
  rw [reprEqTrace v (fun j => (w j : F)) h g i, hm, Int.cast_smul_eq_zsmul]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) m

private theorem traceLeFinrank (x : F) :
    |((Algebra.trace ℚ F x : ℚ) : ℝ)| ≤ finrank ℚ F * house x := by
  classical
  have h2 : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ σ : F →ₐ[ℚ] ℂ, σ x := by
    rw [← trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ), eq_ratCast]
  calc |((Algebra.trace ℚ F x : ℚ) : ℝ)| = ‖((Algebra.trace ℚ F x : ℚ) : ℂ)‖ :=
        (Complex.norm_ratCast _).symm
    _ = ‖∑ σ : F →ₐ[ℚ] ℂ, σ x‖ := by rw [h2]
    _ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ x‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house x :=
        Finset.sum_le_sum fun σ _ => norm_embedding_le_house x σ.toRingHom
    _ = finrank ℚ F * house x := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]

private theorem discrFinrank (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ)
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

/-- 分情况证明条件 NumFieldFinrankCond_158。 -/
theorem finrankFinrankPos_10 : NumFieldFinrankCond_158 := by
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
  let bbA : Basis (Fin (finrank ℚ F)) ℚ F :=
    basisOfLinearIndependentOfCardEqFinrank (linearIndependentAux_14 hSpanGtWithLp) hcard
  let coeffEqSign : Basis (Fin (finrank ℚ F)) ℚ F :=
    basisOfLinearIndependentOfCardEqFinrank (linearIndependentAux_14 hTraceEq_4) hcard
  have hbbImpl : ∀ i, bbA i = b' i := fun i => by simp [bbA]
  have hbf : ⇑coeffEqSign = fun i => (b i : F) := by ext i; simp [coeffEqSign]
  have hTraceEq_10 : ∀ i j, Algebra.trace ℚ F (bbA i * (b j : F)) = if i = j then 1 else 0 := by
    intro i j
    rw [hbbImpl]
    exact hSpanGtWithLp i j
  let rulesImpl : Basis (Fin (finrank ℚ F)) ℚ F :=
    (integralBasis F).reindex ((integralBasis F).indexEquiv bbA)
  let Bd : Basis (Fin (finrank ℚ F)) ℚ F :=
    (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) rulesImpl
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
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Basis.toMatrix_apply,
      Algebra.smul_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [reprEqTrace bbA (fun j => (b j : F)) hTraceEq_10, reprEqTrace rulesImpl Bd hBd,
      mul_comm (Bd k)]
  have hdisc : Algebra.discr ℚ (fun i => (b i : F)) =
      (bbA.toMatrix Bd).det ^ 2 * (discr F : ℚ) := by
    rw [← hA, Algebra.discr_of_matrix_mulVec, coe_discr, Basis.coe_reindex,
      Algebra.discr_reindex]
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
    have h3 : |((bbA.toMatrix Bd).det : ℝ)| ^ 2 ≤
        ((2 * finrank ℚ F * G) ^ finrank ℚ F) ^ 2 := by
      have hf : ((finrank ℚ F).factorial : ℝ) ≤ (finrank ℚ F : ℝ) ^ finrank ℚ F := by
        exact_mod_cast Nat.factorial_le_pow _
      calc |((bbA.toMatrix Bd).det : ℝ)| ^ 2
          ≤ |((bbA.toMatrix Bd).det : ℝ)| ^ 2 * |(discr F : ℝ)| :=
            le_mul_of_one_le_right (by positivity) h1
        _ ≤ (finrank ℚ F).factorial * (finrank ℚ F * (2 * G) ^ 2) ^ finrank ℚ F := h2
        _ ≤ (finrank ℚ F : ℝ) ^ finrank ℚ F *
              (finrank ℚ F * (2 * G) ^ 2) ^ finrank ℚ F :=
            mul_le_mul_of_nonneg_right hf (by positivity)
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
        (fun q : ↥L₂ ⧸ L₁.addSubgroupOf L₂ => ((Quotient.out q : ↥L₂) : F))).card ≤
        L₁.relIndex L₂ :=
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
    have hq : (QuotientAddGroup.mk (Quotient.out q) : ↥L₂ ⧸ L₁.addSubgroupOf L₂) =
        QuotientAddGroup.mk ⟨g, hmem g hg⟩ := QuotientAddGroup.out_eq' q
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hq
    apply hToMatrix
    convert hq using 1
    push_cast
    abel

end Arithmetic.AllDegreesForm

end
end

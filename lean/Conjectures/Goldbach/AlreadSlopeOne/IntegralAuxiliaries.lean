import Conjectures.Goldbach.AlreadSlopeOne.WittWeights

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

/-! 选取整环上的线性组合并控制无穷位误差。对扩充坐标后的多项式，验证赋值与变量代换相容。 -/

section -- P.M57465
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.modularCard Arithmetic.AllDegreesForm
open scoped nonZeroDivisors

namespace NumFieldInfinitePlaceCond_14
variable {F : Type} [Field F] [NumberField F]

/-- 从所有无穷位的非负共同上界得到共轭绝对值最大值的上界。 -/
theorem houseLeR (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

/-- 将每个无穷位看作复嵌入的范数，比较它与典范嵌入的范数。 -/
theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _

/-- 用三角不等式和乘法性估计线性组合 a−bc。 -/
theorem placeSubMulLe (w : InfinitePlace F) (a b c : F) : w (a - b * c) ≤ w a + w b * w c := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub, map_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_mul])

/-- 对绝对值的上界取对数，控制整元的高度。 -/
theorem heightLeLogOfHouseLe (x : 𝓞 F) {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : varLocalHeight x ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB h)

/-- 将共轭绝对值的乘法上界改写为整元高度的加法上界。 -/
theorem heightLeLogAddOfHouseLeMul (x y : 𝓞 F) {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B * max 1 (house (y : F))) :
    varLocalHeight x ≤ Real.log B + varLocalHeight y := by
  have hy : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  calc varLocalHeight x ≤ Real.log (B * max 1 (house (y : F))) :=
        heightLeLogOfHouseLe x (one_le_mul_of_one_le_of_one_le hB hy) h
    _ = Real.log B + varLocalHeight y := Real.log_mul (by linarith) (by linarith)

/-- 把二元生成理想视为分式理想，利用 x 非零与对数范数界验证理想逼近的前提。 -/
theorem pairIdealApproximationBounds (x y : 𝓞 F) (hx : x ≠ 0) (hμ : 0 < finrankExp F)
    (hN : Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logAux_25 F) :
    ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 ∧
      ((FractionalIdeal.absNorm ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤
        ∏ w : InfinitePlace F, (3 * finrankExp F) ^ w.mult := by
  refine ⟨?_, ?_⟩
  · rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
    intro h
    have hmem : x ∈ (Ideal.span {x, y} : Ideal (𝓞 F)) := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hmem
    exact hx hmem
  · rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    push_cast
    rcases (Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (Ideal.span {x, y}))).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · calc ((Ideal.absNorm (Ideal.span {x, y}) : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * logAux_25 F) :=
            (Real.log_le_iff_le_exp hpos).1 hN
        _ = (3 * finrankExp F) ^ finrank ℚ F := by
            rw [logAux_25, ← Real.log_pow, Real.exp_log (by positivity)]

end NumFieldInfinitePlaceCond_14

open NumFieldInfinitePlaceCond_14 in
/-- 在 x、y 生成的理想中取小元素 M=sx+ty，再对 t 模 x 作逼近，调整系数而保持 M 不变。 -/
theorem existsSmallIdealCombination (hB : NumFieldFractionalIdealCond) (hR : NumFieldInfinitePlaceCond) (hC : NumFieldLogCond_3) : NumFieldInfinitePlaceCond_14 := by
  intro F _ _ x y hx hx1 hN
  have hμ : 2 ≤ finrankExp F := (hC F).2.1
  obtain ⟨hI0, hnorm⟩ := pairIdealApproximationBounds x y hx (by linarith) hN
  obtain ⟨u, hIntegerEq_2, hu⟩ := hB F _ (fun _ => 3 * finrankExp F) hI0 (fun _ => by positivity) hnorm
  obtain ⟨M, hMI, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hIntegerEq_2
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.1 hMI
  obtain ⟨c, hc⟩ := hR F t x hx
  set μ := finrankExp F with fractionalIdeal_5
  have hM : ∀ w : InfinitePlace F, 3 * μ ^ 2 ≤ w (M : F) ∧ w (M : F) ≤ 9 * μ ^ 2 := fun w => by
    have := hu w
    exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
  have hℓ : logAux_25 F = Real.log (3 * μ) := rfl
  refine ⟨s + c * y, t - c * x, M, by rw [← hst]; ring, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
    rintro rfl
    have := (hM w₀).1
    simp only [map_zero] at this
    nlinarith
  · have h9Aux : house (M : F) ≤ (3 * μ) ^ 2 :=
      houseLeR _ (by positivity) fun w => (hM w).2.trans (by nlinarith)
    calc varLocalHeight M ≤ Real.log ((3 * μ) ^ 2) := heightLeLogOfHouseLe M (one_le_pow₀ (by linarith)) h9Aux
      _ = 2 * logAux_25 F := by rw [Real.log_pow, hℓ]; norm_num
  · have ht : house (((t - c * x : 𝓞 F)) : F) ≤ (3 * μ) * max 1 (house (x : F)) :=
      houseLeR _ (by positivity) fun w => (hc w).trans (by
        have h1 : w (x : F) ≤ max 1 (house (x : F)) := (houseBound w _).trans (le_max_right _ _)
        have h2 : (1 : ℝ) ≤ max 1 (house (x : F)) := le_max_left _ _
        nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)])
    have := heightLeLogAddOfHouseLeMul (t - c * x) x (by linarith) ht
    rw [hℓ]; linarith
  · have key : ∀ w : InfinitePlace F, w ((s + c * y : 𝓞 F) : F) ≤ 9 * μ ^ 2 + μ * w (y : F) := fun w => by
      have e : ((s + c * y : 𝓞 F) : F) * (x : F) = (M : F) - ((t - c * x : 𝓞 F) : F) * (y : F) := by
        rw [← hst]; push_cast; ring
      have hmul : w (((s + c * y : 𝓞 F) : F) * (x : F)) =
          w ((s + c * y : 𝓞 F) : F) * w (x : F) := by
        simp only [← InfinitePlace.norm_embedding_eq, map_mul]
      have hy0 : 0 ≤ w (y : F) := (norm_nonneg _).trans_eq (InfinitePlace.norm_embedding_eq w _)
      have h1 : w ((s + c * y : 𝓞 F) : F) * w (x : F) ≤ 9 * μ ^ 2 + μ * w (x : F) * w (y : F) := by
        rw [← hmul, e]
        refine (placeSubMulLe w _ _ _).trans ?_
        nlinarith [(hM w).2, mul_le_mul_of_nonneg_right (hc w) hy0]
      have hHouse_8 := hx1 w
      rcases le_or_gt (w ((s + c * y : 𝓞 F) : F) - μ * w (y : F)) 0 with h | h
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left hHouse_8 h.le]
    have hs : house (((s + c * y : 𝓞 F)) : F) ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) := by
      refine houseLeR _ (by positivity) fun w => (key w).trans ?_
      have h1 : w (y : F) ≤ max 1 (house (y : F)) := (houseBound w _).trans (le_max_right _ _)
      have h2 : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
      calc 9 * μ ^ 2 + μ * w (y : F) ≤ (9 * μ ^ 2 + μ) * max 1 (house (y : F)) := by
            nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)]
        _ ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have := heightLeLogAddOfHouseLeMul (s + c * y) y (one_le_pow₀ (by linarith)) hs
    rw [Real.log_pow, ← hℓ] at this
    push_cast at this
    linarith

end Arithmetic.AllDegreesForm.FpDual.Data
end
end

section -- P.M20287
noncomputable section
namespace Arithmetic.Flat
open NumberField Module Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.AllDegreesForm.FpDual.Data.NumFieldInfinitePlaceCond_14 (houseLeR houseBound heightLeLogOfHouseLe)
open scoped nonZeroDivisors

namespace ChoiceOfLine
variable {F : Type} [Field F] [NumberField F]

/-- 无穷位下两数之差的绝对值至多为两项绝对值之和。 -/
theorem subLeMax (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

/-- 把无穷位下的和式估计归约到复数范数的三角不等式。 -/
theorem addBound_88 (w : InfinitePlace F) (x y : F) : w (x + y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_add]
  exact norm_add_le _ _

/-- 无穷位限制在自然数上是通常的绝对值，故自然数倍可直接提出。 -/
theorem placeNatCastMul (w : InfinitePlace F) (n : ℕ) (x : F) : w ((n : F) * x) = n * w x := by
  rw [map_mul, InfinitePlace.map_natCast]

/-- 对整元的对数大小取指数，得到共轭绝对值的共同上界。 -/
theorem houseLeExpHeight (x : 𝓞 F) : house (x : F) ≤ Real.exp (varLocalHeight x) := by
  unfold varLocalHeight
  rw [Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

/-- 将共同上界用于任一指定的无穷位。 -/
theorem expBound_26 (w : InfinitePlace F) (x : 𝓞 F) : w (x : F) ≤ Real.exp (varLocalHeight x) :=
  (houseBound w _).trans (houseLeExpHeight x)

/-- 逐个嵌入估计共轭乘积，以最大绝对值的 d 次幂控制范数，其中 d 为域次数。 -/
theorem absNormLeHousePowDegree (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

/-- 若 b 在此位足够大，两个不同的整数斜率不可能同时使 a+jb 过小，否则相减便与 b 的下界矛盾。 -/
theorem notTwoSmallSlopes (w : InfinitePlace F) (a b : F) (θ : ℝ)
    (hb : Real.exp (θ - 5) ≤ 8 * finrank ℚ F * w b) {j₁ j₂ : ℕ} (h12 : j₁ < j₂)
    (b₁ : (finrank ℚ F : ℝ) * w (a + j₁ * b) < Real.exp (θ - 9))
    (b₂ : (finrank ℚ F : ℝ) * w (a + j₂ * b) < Real.exp (θ - 9)) : False := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨k, rfl⟩ : ∃ k, j₂ = j₁ + (k + 1) := ⟨j₂ - j₁ - 1, by omega⟩
  have e : ((k + 1 : ℕ) : F) * b = (a + ((j₁ + (k + 1) : ℕ) : F) * b) - (a + (j₁ : F) * b) := by
    push_cast; ring
  have h1 : ((k + 1 : ℕ) : ℝ) * w b ≤ w (a + ((j₁ + (k + 1) : ℕ) : F) * b) + w (a + (j₁ : F) * b) := by
    rw [← placeNatCastMul, e]; exact subLeMax w _ _
  have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hb0Aux : 0 ≤ w b := apply_nonneg w b
  have hwb : w b ≤ w (a + ((j₁ + (k + 1) : ℕ) : F) * b) + w (a + (j₁ : F) * b) := by nlinarith
  have he : Real.exp (θ - 5) = Real.exp 4 * Real.exp (θ - 9) := by
    rw [← Real.exp_add]; ring_nf
  have exp148 : (16 : ℝ) < Real.exp 4 := by
    have memComplSingletonIff_3 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have e4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) memComplSingletonIff_3 4
    rw [e4]; norm_num at hp; linarith
  have hE : 0 < Real.exp (θ - 9) := Real.exp_pos _
  nlinarith [mul_le_mul_of_nonneg_left hwb (by linarith : (0 : ℝ) ≤ finrank ℚ F)]

/-- 若某个 j ≤ 4d 使 a+jb 过小，则 b 不能过小。由相减的估计知该位最多排除一个候选斜率。 -/
theorem smallSlopeUnique (w : InfinitePlace F) (a b : F) (θ : ℝ) (hab : Real.exp (θ - 5) ≤ max (w a) (w b))
    {j₁ j₂ : ℕ} (h₁ : j₁ ≤ 4 * finrank ℚ F)
    (b₁ : (finrank ℚ F : ℝ) * w (a + j₁ * b) < Real.exp (θ - 9))
    (b₂ : (finrank ℚ F : ℝ) * w (a + j₂ * b) < Real.exp (θ - 9)) : j₁ = j₂ := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hb0Aux : 0 ≤ w b := apply_nonneg w b
  have hE : 0 < Real.exp (θ - 9) := Real.exp_pos _
  have hExpEqBy_104 : Real.exp (θ - 9) ≤ Real.exp (θ - 5) / 2 := by
    have he : Real.exp (θ - 5) = Real.exp 4 * Real.exp (θ - 9) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : (2 : ℝ) ≤ Real.exp 4 := by
      have := Real.add_one_le_exp (4 : ℝ); linarith
    rw [he]; nlinarith
  rcases lt_or_ge (8 * finrank ℚ F * w b) (w a) with finsuppSingle_53 | hbig
  ·
    exfalso
    have hmax : max (w a) (w b) = w a := max_eq_left (by nlinarith)
    rw [hmax] at hab
    have hj : ((j₁ : ℕ) : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast h₁
    have e : a = (a + (j₁ : F) * b) - (j₁ : F) * b := by ring
    have h1 : w a ≤ w (a + (j₁ : F) * b) + j₁ * w b := by
      rw [← placeNatCastMul]; conv_lhs => rw [e]
      exact subLeMax w _ _
    have h2 : (j₁ : ℝ) * w b ≤ w a / 2 := by nlinarith
    have h3 : w a / 2 ≤ w (a + (j₁ : F) * b) := by linarith
    have h4 : w (a + (j₁ : F) * b) ≤ finrank ℚ F * w (a + (j₁ : F) * b) :=
      le_mul_of_one_le_left (apply_nonneg _ _) hd
    linarith
  · have hb : Real.exp (θ - 5) ≤ 8 * finrank ℚ F * w b :=
      hab.trans (max_le hbig (le_mul_of_one_le_left hb0Aux (by linarith)))
    rcases lt_trichotomy j₁ j₂ with h | h | h
    · exact (notTwoSmallSlopes w a b θ hb h b₁ b₂).elim
    · exact h
    · exact (notTwoSmallSlopes w a b θ hb h b₂ b₁).elim

/-- 无穷位的重数均为正且和为 d，故无穷位至多有 d 个。 -/
theorem cardInfinitePlacesLeDegree : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  have h1 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := F)
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank F
  omega

/-- 每个无穷位最多排除一个整数，故从零到 4d 中必能选出一个斜率，使每个无穷位都满足下界。 -/
theorem jLeRk (a b : F) (θ : ℝ) (hab : ∀ w : InfinitePlace F, Real.exp (θ - 5) ≤ max (w a) (w b)) :
    ∃ j : ℕ, j ≤ 4 * finrank ℚ F ∧ ∀ w : InfinitePlace F, Real.exp (θ - 9) ≤ finrank ℚ F * w (a + j * b) := by
  by_contra h
  push Not at h
  have h' : ∀ i : Fin (4 * finrank ℚ F + 1), ∃ w : InfinitePlace F,
      (finrank ℚ F : ℝ) * w (a + ((i : ℕ) : F) * b) < Real.exp (θ - 9) :=
    fun i => h i (Nat.lt_succ_iff.1 i.2)
  choose f hf using h'
  have hc : Fintype.card (InfinitePlace F) < Fintype.card (Fin (4 * finrank ℚ F + 1)) := by
    rw [Fintype.card_fin]; have := cardInfinitePlacesLeDegree (F := F); omega
  obtain ⟨i, i', hNeA, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  have h2 := hf i'
  rw [← heq] at h2
  exact hNeA (Fin.ext (smallSlopeUnique (f i) a b θ (hab (f i)) (Nat.lt_succ_iff.1 i.2) (hf i) h2))

/-- 在 a、b 生成的理想内应用同时逼近，选 x、y 使 Δ(xa+yb) 在每个无穷位都落在三倍范围内。 -/
theorem existsCombinationInArchimedeanRange (hB : NumFieldFractionalIdealCond) (a b Δ : 𝓞 F) (θ : ℝ) (hΔ : Δ ≠ 0) (hab : a ≠ 0 ∨ b ≠ 0)
    (hN : 4 * Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * θ) :
    ∃ x y : 𝓞 F, ∀ w : InfinitePlace F,
      finrankExp F * Real.exp (varLocalHeight Δ + θ / 4) ≤ w ((Δ * (x * a + y * b) : 𝓞 F) : F) ∧
      w ((Δ * (x * a + y * b) : 𝓞 F) : F) ≤ 3 * finrankExp F * Real.exp (varLocalHeight Δ + θ / 4) := by
  have hIdealNeBot_5 : Ideal.span ({a, b} : Set (𝓞 F)) ≠ ⊥ := by
    intro h
    have ha : a ∈ Ideal.span ({a, b} : Set (𝓞 F)) := Ideal.subset_span (by simp)
    have hb : b ∈ Ideal.span ({a, b} : Set (𝓞 F)) := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at ha hb
    rcases hab with h' | h'
    · exact h' ha
    · exact h' hb
  have hIneImpl : Ideal.span {Δ} * Ideal.span ({a, b} : Set (𝓞 F)) ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot, not_or]
    exact ⟨by rw [Ideal.span_singleton_eq_bot]; exact hΔ, hIdealNeBot_5⟩
  have hI0 : ((Ideal.span {Δ} * Ideal.span ({a, b} : Set (𝓞 F)) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    intro h
    exact hIneImpl (FractionalIdeal.coeIdeal_eq_zero.1 h)
  have hPowBound_105 : ((Algebra.norm ℤ Δ).natAbs : ℝ) ≤ Real.exp (varLocalHeight Δ) ^ finrank ℚ F := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact (absNormLeHousePowDegree Δ).trans (pow_le_pow_left₀ (house_nonneg _) (houseLeExpHeight Δ) _)
  have hab' : ((Ideal.absNorm (Ideal.span ({a, b} : Set (𝓞 F))) : ℕ) : ℝ) ≤ Real.exp (θ / 4) ^ finrank ℚ F := by
    rcases (Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (Ideal.span ({a, b} : Set (𝓞 F))))).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · rw [← Real.exp_nat_mul]
      exact (Real.log_le_iff_le_exp hpos).1 (by linarith)
  have key : ((Algebra.norm ℤ Δ).natAbs : ℝ) * ((Ideal.absNorm (Ideal.span ({a, b} : Set (𝓞 F))) : ℕ) : ℝ) ≤
      Real.exp (varLocalHeight Δ + θ / 4) ^ finrank ℚ F := by
    rw [Real.exp_add, mul_pow]
    exact mul_le_mul hPowBound_105 hab' (Nat.cast_nonneg _) (by positivity)
  have hnorm : ((FractionalIdeal.absNorm ((Ideal.span {Δ} * Ideal.span ({a, b} : Set (𝓞 F)) : Ideal (𝓞 F)) :
      FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (varLocalHeight Δ + θ / 4) ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, map_mul,
      Ideal.absNorm_span_singleton]
    exact_mod_cast key
  obtain ⟨u, hIntegerEq_2, hu⟩ := hB F _ (fun _ => Real.exp (varLocalHeight Δ + θ / 4)) hI0 (fun _ => Real.exp_pos _) hnorm
  obtain ⟨M, hMI, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hIntegerEq_2
  obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 hMI
  obtain ⟨x, y, rfl⟩ := Ideal.mem_span_pair.1 hz
  exact ⟨x, y, hu⟩

end ChoiceOfLine

open ChoiceOfLine in
/-- 合并斜率的选择与理想逼近，得到非零倍数 M，并对足够大的 N 构造 NM=s(a+jb)+tb 所需的小系数。 -/
theorem chooseLineAndSmallCoefficients : ChoiceOfLine := by
  intro hB hR F _ _ a b Δ θ hΔ ha hb hLogEq_200 hθ hab hN
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hC := FpDual.Data.finrankBoundValueNonneg F
  have hL0Aux : 0 ≤ varLocalHeight Δ := modularCard.valueNonneg_7 Δ
  have hValuePos_26 : 0 ≤ θ := by linarith
  have hFinrankEqRpowInvNatCastPow : 2 * (finrank ℚ F : ℝ) ≤ finrankExp F := by
    have h1 : (1 : ℝ) ≤ Real.exp (logRootDiscr F) := Real.one_le_exp hC.1
    unfold finrankExp; nlinarith
  have hK : 3 * finrankExp F * Real.exp (varLocalHeight Δ) ≤ Real.exp (θ / 32) := by
    have h3 : 0 < 3 * finrankExp F := by linarith
    calc 3 * finrankExp F * Real.exp (varLocalHeight Δ) = Real.exp (Real.log (3 * finrankExp F) + varLocalHeight Δ) := by
          rw [Real.exp_add, Real.exp_log h3]
      _ ≤ Real.exp (θ / 32) := Real.exp_le_exp.2 (by linarith)
  have hELeL : (1 : ℝ) ≤ Real.exp (varLocalHeight Δ) := Real.one_le_exp hL0Aux
  have hSubmodEq_3 : (finrank ℚ F : ℝ) ≤ Real.exp (θ / 32) / 6 := by nlinarith
  have hAlgebraMapNeHv : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have := hab w
    simp [h.1, h.2] at this <;> linarith [Real.exp_pos (θ - 5)]
  obtain ⟨x, y, hM⟩ := existsCombinationInArchimedeanRange hB a b Δ θ hΔ hAlgebraMapNeHv hN
  obtain ⟨j, hj, hgood⟩ := jLeRk (a : F) (b : F) θ hab
  obtain ⟨M, infinitePlaceMult_12⟩ : ∃ M : 𝓞 F, M = Δ * (x * a + y * b) := ⟨_, rfl⟩
  rw [← infinitePlaceMult_12] at hM
  have hExpEqBy_12 : ∀ w : InfinitePlace F, w (M : F) ≤ Real.exp (θ / 32) * Real.exp (θ / 4) := by
    intro w
    refine (hM w).2.trans ?_
    have e : 3 * finrankExp F * Real.exp (varLocalHeight Δ + θ / 4) = 3 * finrankExp F * Real.exp (varLocalHeight Δ) * Real.exp (θ / 4) := by
      rw [Real.exp_add]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
  have hM0Aux : M ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    intro h0
    have h1 := (hM w).1
    rw [h0] at h1
    have h2 : 0 < finrankExp F * Real.exp (varLocalHeight Δ + θ / 4) := mul_pos (by linarith) (Real.exp_pos _)
    simp at h1
    linarith
  refine ⟨j, M, hj, hM0Aux, Dvd.intro _ infinitePlaceMult_12.symm, ?_, ?_, ?_⟩
  · have h1 : varLocalHeight M ≤ Real.log (Real.exp (θ / 32) * Real.exp (θ / 4)) :=
      heightLeLogOfHouseLe M (by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith))
        (houseLeR _ (by positivity) hExpEqBy_12)
    rw [← Real.exp_add, Real.log_exp] at h1
    linarith
  · intro w
    have := hgood w
    push_cast
    exact this
  · intro N hPowBd4
    have hT : ∀ z : ℝ, z ≤ 3 * θ + -(θ / 2) → Real.exp z ≤ N * Real.exp (-(θ / 2)) := fun z hz =>
      calc Real.exp z ≤ Real.exp (3 * θ + -(θ / 2)) := Real.exp_le_exp.2 hz
        _ = Real.exp (3 * θ) * Real.exp (-(θ / 2)) := Real.exp_add _ _
        _ ≤ N * Real.exp (-(θ / 2)) := mul_le_mul_of_nonneg_right hPowBd4 (Real.exp_pos _).le
    have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have cofNorm : (1 : ℝ) ≤ N * Real.exp (-(θ / 2)) := by
      have := hT 0 (by linarith); rwa [Real.exp_zero] at this
    have hLogBound_37 : Real.log (N * Real.exp (-(θ / 2))) = Real.log N - θ / 2 := by
      have hNLeP : (0 : ℝ) < N := by nlinarith [Real.exp_pos (-(θ / 2))]
      rw [Real.log_mul hNLeP.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    obtain ⟨g, hg⟩ : ∃ g : 𝓞 F, g = a + j * b := ⟨_, rfl⟩
    rw [← hg]
    have hEvalEqZero : ∀ w : InfinitePlace F, Real.exp (θ - 9) ≤ finrank ℚ F * w (g : F) := by
      intro w; have := hgood w; rw [hg]; push_cast; exact this
    have hg0 : g ≠ 0 := by
      obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
      intro h0
      have := hEvalEqZero w
      rw [h0] at this
      simp at this
      linarith [Real.exp_pos (θ - 9)]
    have hwa : ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp θ := fun w =>
      (expBound_26 w a).trans (Real.exp_le_exp.2 ha)
    have hwb : ∀ w : InfinitePlace F, w (b : F) ≤ Real.exp θ := fun w =>
      (expBound_26 w b).trans (Real.exp_le_exp.2 hb)
    have hFinrankEqBy_15 : ∀ w : InfinitePlace F, w (g : F) ≤ 5 * finrank ℚ F * Real.exp θ := by
      intro w
      rw [hg]
      push_cast
      have h1 := addBound_88 w (a : F) ((j : F) * b)
      rw [placeNatCastMul] at h1
      have hj' : (j : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast hj
      nlinarith [hwa w, hwb w, apply_nonneg w (b : F), Real.exp_pos θ]
    obtain ⟨c₀, hc₀⟩ := hR F ((N : 𝓞 F) * Δ * (y - x * j)) (Δ * g) (mul_ne_zero hΔ hg0)
    obtain ⟨t, ht⟩ : ∃ t : 𝓞 F, t = (N : 𝓞 F) * Δ * (y - x * j) - c₀ * (Δ * g) := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : 𝓞 F, s = Δ * ((N : 𝓞 F) * x + c₀ * b) := ⟨_, rfl⟩
    rw [← ht] at hc₀
    have hidAux : (N : 𝓞 F) * M = s * g + t * b := by rw [hs, ht, infinitePlaceMult_12, hg]; ring
    have htwAux : ∀ w : InfinitePlace F, w (t : F) ≤ Real.exp (θ / 32) ^ 2 * Real.exp θ := by
      intro w
      have h1 := hc₀ w
      have h2 : w ((Δ * g : 𝓞 F) : F) = w (Δ : F) * w (g : F) := by push_cast; exact map_mul w _ _
      rw [h2] at h1
      have hP : finrankExp F * Real.exp (varLocalHeight Δ) ≤ Real.exp (θ / 32) / 3 := by linarith
      have tableAux_17 : w (Δ : F) ≤ Real.exp (varLocalHeight Δ) := expBound_26 w Δ
      have hg' := hFinrankEqBy_15 w
      have hμ0 : 0 ≤ finrankExp F := by linarith
      calc w (t : F) ≤ finrankExp F * (w (Δ : F) * w (g : F)) := h1
        _ ≤ finrankExp F * (Real.exp (varLocalHeight Δ) * (5 * finrank ℚ F * Real.exp θ)) := by
            gcongr
        _ = (finrankExp F * Real.exp (varLocalHeight Δ)) * (5 * finrank ℚ F) * Real.exp θ := by ring
        _ ≤ (Real.exp (θ / 32) / 3) * (5 * (Real.exp (θ / 32) / 6)) * Real.exp θ := by
            gcongr
        _ ≤ Real.exp (θ / 32) ^ 2 * Real.exp θ := by nlinarith [Real.exp_pos θ, sq_nonneg (Real.exp (θ / 32))]
    have hE2Aux : Real.exp (θ / 32) ^ 2 * Real.exp θ = Real.exp (θ / 16 + θ) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have htT : ∀ w : InfinitePlace F, w (t : F) ≤ N * Real.exp (-(θ / 2)) := fun w =>
      (htwAux w).trans (by rw [hE2Aux]; exact hT _ (by linarith))
    have e : ((s : 𝓞 F) : F) * (g : F) = (N : F) * (M : F) - (t : F) * (b : F) := by
      have := congrArg (fun z : 𝓞 F => (z : F)) hidAux
      push_cast at this
      linear_combination -this
    have hMulMemAdjoin : ∀ w : InfinitePlace F, w (s : F) ≤ N * Real.exp (-(θ / 2)) := by
      intro w
      obtain ⟨X, hX⟩ : ∃ X : ℝ,
          X = (N : ℝ) * (Real.exp (θ / 32) * Real.exp (θ / 4)) + Real.exp (θ / 32) ^ 2 * Real.exp θ * Real.exp θ :=
        ⟨_, rfl⟩
      have hsg : w (s : F) * w (g : F) ≤ X := by
        rw [hX, ← map_mul, e]
        refine (subLeMax w _ _).trans ?_
        rw [map_mul, map_mul, InfinitePlace.map_natCast]
        exact add_le_add (mul_le_mul_of_nonneg_left (hExpEqBy_12 w) inlInr)
          (mul_le_mul (htwAux w) (hwb w) (apply_nonneg _ _) (by positivity))
      have hSquareNonneg : 0 ≤ X := by rw [hX]; positivity
      have h2Aux_5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hX1 : Real.exp (θ / 32) * Real.exp (θ / 4) * Real.exp (θ / 32) ≤ Real.exp (θ / 2 - 9) / 2 := by
        rw [← Real.exp_add, ← Real.exp_add]
        have : Real.exp (θ / 32 + θ / 4 + θ / 32) * Real.exp 1 ≤ Real.exp (θ / 2 - 9) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        nlinarith [Real.exp_pos (θ / 32 + θ / 4 + θ / 32)]
      have hX2 : Real.exp (θ / 32) ^ 2 * Real.exp θ * Real.exp θ * Real.exp (θ / 32) ≤
          N * Real.exp (θ / 2 - 9) / 2 := by
        have e3A : Real.exp (θ / 32) ^ 2 * Real.exp θ * Real.exp θ * Real.exp (θ / 32) =
            Real.exp (3 * θ / 32 + 2 * θ) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [e3A]
        have h1 : Real.exp (3 * θ / 32 + 2 * θ) * Real.exp 1 ≤ Real.exp (3 * θ) * Real.exp (θ / 2 - 9) := by
          rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        have h2 : Real.exp (3 * θ) * Real.exp (θ / 2 - 9) ≤ N * Real.exp (θ / 2 - 9) :=
          mul_le_mul_of_nonneg_right hPowBd4 (Real.exp_pos _).le
        nlinarith [Real.exp_pos (3 * θ / 32 + 2 * θ)]
      have hTe : N * Real.exp (-(θ / 2)) * Real.exp (θ - 9) = N * Real.exp (θ / 2 - 9) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
      have hXE : X * Real.exp (θ / 32) ≤ N * Real.exp (-(θ / 2)) * Real.exp (θ - 9) := by
        rw [hTe, hX]
        calc ((N : ℝ) * (Real.exp (θ / 32) * Real.exp (θ / 4)) + Real.exp (θ / 32) ^ 2 * Real.exp θ * Real.exp θ) *
              Real.exp (θ / 32)
            = N * (Real.exp (θ / 32) * Real.exp (θ / 4) * Real.exp (θ / 32)) +
                Real.exp (θ / 32) ^ 2 * Real.exp θ * Real.exp θ * Real.exp (θ / 32) := by ring
          _ ≤ N * (Real.exp (θ / 2 - 9) / 2) + N * Real.exp (θ / 2 - 9) / 2 :=
              (add_le_add) (mul_le_mul_of_nonneg_left hX1 inlInr) hX2
          _ = N * Real.exp (θ / 2 - 9) := by ring
      have hDerivativeEq_3 : X * finrank ℚ F ≤ X * Real.exp (θ / 32) :=
        mul_le_mul_of_nonneg_left (by linarith [hSubmodEq_3, Real.exp_pos (θ / 32)]) hSquareNonneg
      have torsionPoints : 0 < (finrank ℚ F : ℝ) * w (g : F) := lt_of_lt_of_le (Real.exp_pos _) (hEvalEqZero w)
      have hExp3 : N * Real.exp (-(θ / 2)) * Real.exp (θ - 9) ≤ N * Real.exp (-(θ / 2)) * (finrank ℚ F * w (g : F)) :=
        mul_le_mul_of_nonneg_left (hEvalEqZero w) (by positivity)
      by_contra hlt
      push Not at hlt
      have h3 := mul_lt_mul_of_pos_right hlt torsionPoints
      have h4 : w (s : F) * w (g : F) * finrank ℚ F ≤ X * finrank ℚ F :=
        mul_le_mul_of_nonneg_right hsg (by linarith)
      have h5 : w (s : F) * ((finrank ℚ F : ℝ) * w (g : F)) = w (s : F) * w (g : F) * finrank ℚ F := by ring
      linarith
    refine ⟨s, t, Dvd.intro _ hs.symm, Dvd.intro ((N : 𝓞 F) * (y - x * j) - c₀ * g) (by rw [ht]; ring), hidAux, ?_, ?_⟩
    · rw [← hLogBound_37]
      exact heightLeLogOfHouseLe s cofNorm (houseLeR _ (by linarith) hMulMemAdjoin)
    · rw [← hLogBound_37]
      exact heightLeLogOfHouseLe t cofNorm (houseLeR _ (by linarith) htT)

end Arithmetic.Flat
end
end

section -- P.M80795
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open APF APF.PPM.WCP MvPolynomial
open APF.PPM.WCP.SigDep (elimInrDep2 evalEqRename wittEqEval renameSmDep)

namespace ExtensionCompatibility

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι ι' κ κ' : Type} {K : Type} [Field K]

/-- 变量指标按 f 改名，截断层号保持不变。 -/
abbrev renameWittIndex (n : ℕ) (f : ι → ι') : inrE (fun _ : ι => n) → inrE (fun _ : ι' => n) :=
  elimInrDep2 (natural37 := fun _ : ι => n) (dep := fun _ : ι' => n) f fun _ => rfl

/-- 比较各个坐标，证明整系数关系式在维特向量上的求值与变量改名相容。 -/
theorem mapSymbolRename (f : ι → ι') (ρ₀ : MvPolynomial ι ℤ) :
    WittVector.map (rename (renameWittIndex n f) : ExpSr p n ι →ₐ[ResGeo.PFC p] ExpSr p n ι').toRingHom (symbol p n ρ₀) =
      symbol p n (rename f ρ₀) := by
  rw [symbol, symbol, eval₂_comp_left, eval₂_rename]
  congr 1
  · exact RingHom.ext_int _ _
  · funext l
    exact wittEqEval (p := p) (K := ResGeo.PFC p) (natural37 := fun _ : ι => n) (dep := fun _ : ι' => n) (φ := f)
      (fun _ => rfl) l

/-- 在生成元上比较两种复合同态，证明零层代入与变量改名可交换。 -/
theorem renameEqGrpOver (f : ι → ι') (x : MvPolynomial ι K) :
    rename (renameWittIndex n f) (grpOver p (fun _ : ι => n) K x) = grpOver p (fun _ : ι' => n) K (rename f x) := by
  have h : (rename (renameWittIndex n f)).comp (grpOver p (fun _ : ι => n) K) = (grpOver p (fun _ : ι' => n) K).comp (rename f) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, grpOver, grpOver, aeval_X, aeval_X, map_pow]
    congr 1
    have := congrArg (fun w => WittVector.coeff w 0) (wittEqEval (p := p) (K := K) (natural37 := fun _ : ι => n)
      (dep := fun _ : ι' => n) (φ := f) (fun _ => rfl) l)
    simpa [WittVector.map_coeff] using this
  exact DFunLike.congr_fun h x

/-- 关系式各层系数在新旧变量间相容时，先代入再改名等于先改名再代入。 -/
theorem renameWittEvaluation (f : ι → ι') (g : κ → κ') (r : κ → WittVector p (ExpSr p n ι)) (r' : κ' → WittVector p (ExpSr p n ι'))
    (hr : ∀ i j, rename (renameWittIndex n f) ((r i).coeff j) = (r' (g i)).coeff j) (Q : psIdl (ResGeo.PFC p) fun _ : κ => n) :
    rename (renameWittIndex n f) (ev (ResGeo.PFC p) (fun _ : κ => n) r Q) =
      ev (ResGeo.PFC p) (fun _ : κ' => n) r' (rename (renameWittIndex n g) Q) := by
  have h : (rename (renameWittIndex n f)).comp (ev (ResGeo.PFC p) (fun _ : κ => n) r) =
      (ev (ResGeo.PFC p) (fun _ : κ' => n) r').comp (rename (renameWittIndex n g)) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, depEqCoeff, rename_X, depEqCoeff]
    exact hr v.1.1 v.1.2
  exact DFunLike.congr_fun h Q

/-- 将表示关系式的多项式一并改名，得到新关系子模中的元素。 -/
theorem renameMemRelationSubmodule (k : ℕ) (f : ι → ι') (g : κ → κ') (r : κ → WittVector p (ExpSr p n ι))
    (r' : κ' → WittVector p (ExpSr p n ι')) (hr : ∀ i j, rename (renameWittIndex n f) ((r i).coeff j) = (r' (g i)).coeff j)
    (P : ExpSr p n ι) (hP : P ∈ sm15 p (ResGeo.PFC p) n k r) :
    rename (renameWittIndex n f) P ∈ sm15 p (ResGeo.PFC p) n k r' := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hP
  refine Submodule.mem_map.2 ⟨rename (renameWittIndex n g) Q, Submodule.mem_inf.2 ⟨?_, ?_⟩, (renameWittEvaluation f g r r' hr Q).symm⟩
  · exact Arithmetic.A.renameMemDep_2 g (fun _ => rfl) (Submodule.mem_inf.1 hQ).1
  · exact renameSmDep (φ := g) (fun _ => rfl) (Submodule.mem_inf.1 hQ).2

/-- 代数同态若逐个保持两个子模的归属，也保持乘积子模的归属。 -/
theorem mapMemSubmoduleProduct {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B)
    {M N : Submodule K A} {M' N' : Submodule K B} (hM : ∀ x ∈ M, φ x ∈ M') (hN : ∀ x ∈ N, φ x ∈ N')
    {x : A} (hx : x ∈ M * N) : φ x ∈ M' * N' := by
  have h := Submodule.mem_map_of_mem (f := φ.toLinearMap) hx
  rw [Submodule.map_mul] at h
  exact mul_le_mul' ((Submodule.map_le_iff_le_comap (f := φ.toLinearMap)).2 fun y hy => hM y hy)
    ((Submodule.map_le_iff_le_comap (f := φ.toLinearMap)).2 fun y hy => hN y hy) h

/-- 系数先映入维特向量再代入，所得正是原整系数关系式的维特求值。 -/
theorem evalMappedPolynomialEqSymbol (ρ₀ : MvPolynomial ι ℤ) :
    eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (map (Int.castRingHom (AllDegreesForm.WittVectorSubfieldCarrier p)) ρ₀) =
      symbol p n ρ₀ := by
  rw [eval₂_map, symbol]
  congr 1
  exact RingHom.ext_int _ _

end ExtensionCompatibility

open ExtensionCompatibility in
/-- 用坐标改名统一表示扩充变量的映射，依次验证关系式、零层代入、加权次数与第一层条件。 -/
theorem extendWittRelationsByRenaming : ExtensionCompatibility := by
  intro p _ n k ι ι' κ κ' f g ρ ρ' u u' e τ' γ hρ hu he φ
  have hφ : φ = rename (renameWittIndex n f) := by
    have h := evalEqRename (p := p) (K := ResGeo.PFC p) (natural37 := fun _ : ι => n) (dep := fun _ : ι' => n) (φ := f)
      (fun _ => rfl)
    exact h
  have hr : ∀ i j, rename (renameWittIndex n f) ((symbol p n (ρ i)).coeff j) = (symbol p n (ρ' (g i))).coeff j := by
    intro i j
    rw [hρ, ← mapSymbolRename f (ρ i), WittVector.map_coeff]
    rfl
  have hrel : ∀ P ∈ submodAux_57 p n k ρ, φ P ∈ submodAux_57 p n k ρ' := by
    intro P hP
    rw [hφ]
    exact mapMemSubmoduleProduct _ (renameMemRelationSubmodule k f g _ _ hr) (fun x hx => renameSmDep (φ := f) (fun _ => rfl) hx) hP
  refine ⟨hrel, fun x => ?_, fun D P hP => ?_, fun P hP => ?_⟩
  · rw [hφ, mvPolySubfield, mvPolySubfield, renameEqGrpOver, map_rename]
  · rw [hφ]
    exact renameSmDep (φ := f) (fun _ => rfl) hP
  · rw [hφ]
    have hr' : ∀ i j, rename (renameWittIndex n f) ((eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (ResGeo.PFC p))
        (map (Int.castRingHom (AllDegreesForm.WittVectorSubfieldCarrier p)) (ρ i))).coeff j) =
        (eval₂ (WittVector.map C) (aevalId p (fun _ : ι' => n) (ResGeo.PFC p))
          (map (Int.castRingHom (AllDegreesForm.WittVectorSubfieldCarrier p)) (ρ' (g i)))).coeff j := by
      intro i j
      rw [evalMappedPolynomialEqSymbol, evalMappedPolynomialEqSymbol]
      exact hr i j
    have hU : rename (renameWittIndex n f) (grpOver p (fun _ : ι => n) (ResGeo.PFC p) (X u)) =
        grpOver p (fun _ : ι' => n) (ResGeo.PFC p) (X (f u)) := by
      rw [renameEqGrpOver, rename_X]
    simp only [AllDegreesForm.submodSubfield_6, null, bot_sup_eq, sup_bot_eq, Submodule.mem_inf, Submodule.mem_iInf, hu, he,
      pow_one] at hP ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hP
    refine ⟨⟨renameSmDep (φ := f) (fun _ => rfl) h1, renameSmDep (φ := f) (fun _ => rfl) h2⟩, fun _ => ?_⟩
    refine mapMemSubmoduleProduct _ (fun x hx => ?_) (fun x hx => renameSmDep (φ := f) (fun _ => rfl) hx) (h3 ())
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    refine Submodule.add_mem_sup ?_ (renameMemRelationSubmodule k f g _ _ hr' z hz)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [map_smul, hU]
    exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)

end Arithmetic.Flat
end
end

section -- P.M05541
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond

namespace FirstElimination

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- 在通用维特向量中代入改名后的变量，作用等同于直接改名。 -/
theorem evalRenamedVariables {ι ι' : Type} (f : ι → ι') :
    ev (ResGeo.PFC p) (fun _ : ι => n) (fun l => aevalId p (fun _ : ι' => n) (ResGeo.PFC p) (f l)) =
      renameElimInr (ResGeo.PFC p) n f := by
  refine AlgHom.ext fun G => ?_
  rw [← aevalRename p (ResGeo.PFC p) _ ι ι' n f (aevalId p (fun _ : ι' => n) (ResGeo.PFC p)) G, depEqQ]

/-- 将改名与零层上的幂次代换交换次序。 -/
theorem renameZeroLayerSubstitution {ι ι' : Type} (f : ι → ι') (h : MvPolynomial ι (ResGeo.PFC p)) :
    renameElimInr (ResGeo.PFC p) n f (grpOver p (fun _ : ι => n) (ResGeo.PFC p) h) =
      grpOver p (fun _ : ι' => n) (ResGeo.PFC p) (rename f h) := by
  have e : (renameElimInr (ResGeo.PFC p) n f).comp (grpOver p (fun _ : ι => n) (ResGeo.PFC p)) =
      (grpOver p (fun _ : ι' => n) (ResGeo.PFC p)).comp (rename f) :=
    algHom_ext fun l => by
      simp only [AlgHom.comp_apply, rename_X]
      exact grpOverAevalX p _ _ _ n f l
  exact DFunLike.congr_fun e h

/-- 对整系数多项式先变换系数，再使用改名与代换的相容性。 -/
theorem renameResiduePolynomial {ι ι' : Type} (f : ι → ι') (g : MvPolynomial ι ℤ) :
    renameElimInr (ResGeo.PFC p) n f (mvPolySubfield p n g) = mvPolySubfield p n (rename f g) := by
  rw [mvPolySubfield, mvPolySubfield, renameZeroLayerSubstitution, map_rename]

/-- 连续两次改名等于按指标映射的复合改名一次。 -/
theorem composeWittRenamings {ι ι' ι'' : Type} (f : ι → ι') (g : ι' → ι'') (Q : ExpSr p n ι) :
    renameElimInr (ResGeo.PFC p) n g (renameElimInr (ResGeo.PFC p) n f Q) = renameElimInr (ResGeo.PFC p) n (g ∘ f) Q := by
  simp only [renameElimInr]
  exact rename_rename _ _ Q

/-- 整系数多项式的像保持乘法。 -/
theorem residuePolynomialMul {ι : Type} (a b : MvPolynomial ι ℤ) : mvPolySubfield p n (a * b) = mvPolySubfield p n a * mvPolySubfield p n b := by
  simp only [mvPolySubfield, map_mul]

/-- 整系数多项式的像保持减法。 -/
theorem residuePolynomialSub {ι : Type} (a b : MvPolynomial ι ℤ) : mvPolySubfield p n (a - b) = mvPolySubfield p n a - mvPolySubfield p n b := by
  simp only [mvPolySubfield, map_sub]

/-- 把有限和逐项映到新坐标中。 -/
theorem residuePolynomialSum {ι α : Type} (s : Finset α) (a : α → MvPolynomial ι ℤ) :
    mvPolySubfield p n (∑ i ∈ s, a i) = ∑ i ∈ s, mvPolySubfield p n (a i) := by
  simp only [mvPolySubfield, map_sum]

/-- 常数一属于权界为零的子模。 -/
theorem depMembership_2 {ι : Type} (ω : ι → ℝ) :
    (1 : ExpSr p n ι) ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) ω 0 := by
  simpa using powDep (p := p) (Submodule.zero_mem (smDep p (fun _ : ι => n) (ResGeo.PFC p) ω 0)) 0

/-- 用有限集归纳将各因子的权界相加，得到乘积的权界。 -/
theorem productMemWeightSum {ι α : Type} (ω : ι → ℝ) (s : Finset α) (Q : α → ExpSr p n ι) (γ : α → ℝ)
    (h : ∀ i ∈ s, Q i ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) ω (γ i)) :
    ∏ i ∈ s, Q i ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_2 (p := p) (n := n) ω
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact mulDep (h b (Finset.mem_insert_self b s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- 按单项式展开，把支撑上每个指数向量的权界转移到代换后的多项式。 -/
theorem substitutionMemWeightBound (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (γ : ℝ) (g : MvPolynomial ι (ResGeo.PFC p))
    (h : ∀ a ∈ g.support, (a.sum fun l m => (m : ℝ) * ω l) ≤ γ) :
    grpOver p (fun _ : ι => n) (ResGeo.PFC p) g ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) ω γ := by
  classical
  rw [g.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [grpOver, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (PrimeMvPolyCond_35.depBound (h a ha) ?_)
  refine productMemWeightSum ω a.support _ _ fun l _ => ?_
  have hX := PrimeMvPolyCond_35.depMembership_4 (p := p) hn ω l
  rw [grpOver, aeval_X] at hX
  exact powDep hX (a l)

/-- 把新乘上的因子的次数计入第二个子模的次数限制。 -/
theorem mulMemDep_2 {ι : Type} (A : Submodule (ResGeo.PFC p) (ExpSr p n ι)) {a b c : ℝ} {x y : ExpSr p n ι}
    (hx : x ∈ A * smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 a) (hy : y ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 b)
    (hab : a + b ≤ c) : x * y ∈ A * smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 c := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact Submodule.mul_le.2 (fun u hu v hvAux => Submodule.mul_mem_mul hu
    (Submodule.mul_le.2 (fun u' hu' v' hv' => PrimeMvPolyCond_35.depBound hab (mulDep hu' hv')) hvAux)) h

/-- 放宽次数界只会扩大由给定关系式得到的子模。 -/
theorem relationSubmoduleMono {ι κ : Type} {k k' : ℕ} (hk : k ≤ k') (r : Pt p κ (ExpSr p n ι)) :
    sm15 p (ResGeo.PFC p) n k r ≤ sm15 p (ResGeo.PFC p) n k' r :=
  Submodule.map_mono (inf_le_inf_left _ fun _ hQ => PrimeMvPolyCond_35.depBound (by exact_mod_cast hk) hQ)

/-- 展开辅助因子与 P 的乘积，按原关系、新增关系和 β 的倍数三类重新求和。 -/
theorem expandAuxiliaryRelations {A Φ Ψ : Type} [CommRing A] [Fintype Φ] (use : Φ → Finset Ψ) (M β P : A) (B L D : Φ → A)
    (μ Y R r : Φ → Ψ → A) (hD : ∀ f, D f = L f * P - ∑ ψ ∈ use f, μ f ψ * R f ψ)
    (hr : ∀ f, ∀ ψ ∈ use f, r f ψ = β * Y f ψ - B f * μ f ψ) :
    M * (∑ f, B f * L f) * P = M * ∑ f, B f * D f - ∑ f, ∑ ψ ∈ use f, r f ψ * (M * R f ψ) +
      β * (M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ) := by
  have hf : ∀ f, M * (B f * L f) * P = M * (B f * D f) - ∑ ψ ∈ use f, r f ψ * (M * R f ψ) +
      β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ) := by
    intro f
    have hs : ∑ ψ ∈ use f, r f ψ * (M * R f ψ) =
        β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ) - M * (B f * ∑ ψ ∈ use f, μ f ψ * R f ψ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ψ hψ => by rw [hr f ψ hψ]; ring
    rw [hs, hD]
    ring
  calc M * (∑ f, B f * L f) * P = ∑ f, M * (B f * L f) * P := by rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ f, (M * (B f * D f) - ∑ ψ ∈ use f, r f ψ * (M * R f ψ) + β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ)) :=
      Finset.sum_congr rfl fun f _ => hf f
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

end FirstElimination

open FirstElimination in
/-- 将原变量和第一次扩充的变量映入最终系统。用乘积展开式逐项证明 Ω 乘以二元型的像属于第一层消失子模。 -/
theorem firstStageVanishing : FirstEliminationStep := by
  intro intermediateFieldAux_132 F _ _ ι κ Φ Ψ _ p _ n k k' G W j c x u e τ γ t h hn hk ht hu0 he0 hValueNonneg_24 inlAux_60 inrInl_55 inrAux_39 hBBound_12 hh
  classical
  have hk1Aux : 1 ≤ k' := by omega
  have h0 := intermediateFieldAux_132 p n k ι (ExtendedVariables ι Φ Ψ) κ _ (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl) c.ρ
    (extendedEquations c.ρ c.Λ c.μ c.use x j) (x 0) (fun _ => Sum.inl (Sum.inl (x 0))) (fun _ => 1) τ γ
    (fun i => by simp only [Function.comp_apply, extendedEquations, mvPolyExt, rename_rename]) rfl rfl
  have h1 := intermediateFieldAux_132 p n k' (Ext ι Φ Ψ) (ExtendedVariables ι Φ Ψ) (κ ⊕ Unit ⊕ Φ × Ψ × Bool) _ Sum.inl Sum.inl
    (mvPolyExt c.ρ c.Λ c.μ c.use) (extendedEquations c.ρ c.Λ c.μ c.use x j) (Sum.inr (Sum.inl 0)) u e τ γ
    (fun i => rfl) hu0 he0
  dsimp only at h0 h1
  rw [evalRenamedVariables (Sum.inl ∘ Sum.inl)] at h0
  rw [evalRenamedVariables Sum.inl] at h1
  obtain ⟨hrel0, -, hDegreeOfEq, -⟩ := h0
  obtain ⟨-, -, -, hUse_8⟩ := h1
  rw [hValueNonneg_24] at hUse_8
  have hb1 : ∀ a : ExtendedVariables ι Φ Ψ, mvPolySubfield p n (X a) ∈ smDep p (fun _ : ExtendedVariables ι Φ Ψ => n) (ResGeo.PFC p) 1 1 :=
    fun a => by rw [mvPolySubfield, map_X]; exact PrimeMvPolyCond_35.depMembership_4 hn 1 a
  have hSubmodDepEq_2 : ∀ a : ExtendedVariables ι Φ Ψ, mvPolySubfield p n (X a) ∈ smDep p (fun _ : ExtendedVariables ι Φ Ψ => n) (ResGeo.PFC p) τ (τ a) :=
    fun a => by rw [mvPolySubfield, map_X]; exact PrimeMvPolyCond_35.depMembership_4 hn τ a
  have hΛ : ∀ f, mvPolySubfield p n (c.Λ f) ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k ⊓
      smDep p (fun _ : ι => n) (ResGeo.PFC p) (fun l => (c.w l : ℝ)) (c.lam f) := by
    intro f
    obtain ⟨⟨hdegAux, -, hw, -⟩, -, -⟩ := c.lead f
    refine Submodule.mem_inf.2 ⟨substitutionMemWeightBound hn _ _ _ fun a ha => ?_, substitutionMemWeightBound hn _ _ _ fun a ha => ?_⟩
    · have ha' := support_map_subset _ _ ha
      have e : (a.sum fun l m => (m : ℝ) * (1 : ι → ℝ) l) = ((a.sum fun _ m => m : ℕ) : ℝ) := by
        simp [Finsupp.sum]
      rw [e]
      exact_mod_cast (le_totalDegree ha').trans hdegAux
    · have ha' := support_map_subset _ _ ha
      have hwa := hw (mem_support_iff.1 ha')
      have e : (a.sum fun l m => (m : ℝ) * (c.w l : ℝ)) = ((Finsupp.weight c.w a : ℕ) : ℝ) := by
        simp [Finsupp.weight_apply, Finsupp.sum]
      rw [e, hwa]
  have hL1Aux : ∀ f, mvPolySubfield p n (rename (Sum.inl ∘ Sum.inl : ι → ExtendedVariables ι Φ Ψ) (c.Λ f)) ∈
      smDep p (fun _ : ExtendedVariables ι Φ Ψ => n) (ResGeo.PFC p) 1 k := fun f => by
    rw [← renameResiduePolynomial]
    exact hDegreeOfEq _ _ (Submodule.mem_inf.1 (hΛ f)).1
  have hRenameInl_3 : ∀ f, mvPolySubfield p n (rename (Sum.inl ∘ Sum.inl : ι → ExtendedVariables ι Φ Ψ) (c.Λ f)) ∈
      smDep p (fun _ : ExtendedVariables ι Φ Ψ => n) (ResGeo.PFC p) τ (t * c.lam f) := fun f => by
    rw [← renameResiduePolynomial]
    exact (memRestrictSupportIffFinsupp p (ResGeo.PFC p) ι (ExtendedVariables ι Φ Ψ) n (Sum.inl ∘ Sum.inl) (fun l => (c.w l : ℝ)) τ t (c.lam f) ht
      (fun l => by rw [Function.comp_apply, inlAux_60, mul_comm])).1
      (Submodule.mem_map_of_mem (Submodule.mem_inf.1 (hΛ f)).2)
  have mvPowerSeriesPderiv : mvPolySubfield p n (omega (Ψ := Ψ) c.Λ) = mvPolySubfield p n (X (.inl (.inr (.inl 1)))) *
      ∑ f, mvPolySubfield p n (X (.inr (.inr f))) * mvPolySubfield p n (rename (Sum.inl ∘ Sum.inl : ι → ExtendedVariables ι Φ Ψ) (c.Λ f)) := by
    rw [omega, residuePolynomialMul, residuePolynomialSum]
    simp only [residuePolynomialMul]
  have hOneBound_33 : mvPolySubfield p n (omega (Ψ := Ψ) c.Λ) ∈ smDep p (fun _ : ExtendedVariables ι Φ Ψ => n) (ResGeo.PFC p) 1 (2 * k + 2 : ℕ) := by
    rw [mvPowerSeriesPderiv]
    refine PrimeMvPolyCond_35.depBound ?_ (mulDep (hb1 _) (Submodule.sum_mem _ fun f _ => mulDep (hb1 _) (hL1Aux f)))
    push_cast
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have hSubmodDepEqBy_13 : mvPolySubfield p n (omega (Ψ := Ψ) c.Λ) ∈ smDep p (fun _ : ExtendedVariables ι Φ Ψ => n) (ResGeo.PFC p) τ ((W + 1) * t) := by
    rw [mvPowerSeriesPderiv]
    have htermA : ∀ f, mvPolySubfield p n (X (.inr (.inr f))) * mvPolySubfield p n (rename (Sum.inl ∘ Sum.inl : ι → ExtendedVariables ι Φ Ψ) (c.Λ f)) ∈
        smDep p (fun _ : ExtendedVariables ι Φ Ψ => n) (ResGeo.PFC p) τ (W * t) := fun f =>
      PrimeMvPolyCond_35.depBound (le_of_eq (by ring)) (mulDep (PrimeMvPolyCond_35.depBound (hBBound_12 f) (hSubmodDepEq_2 _)) (hRenameInl_3 f))
    refine PrimeMvPolyCond_35.depBound (le_of_eq ?_) (mulDep (hSubmodDepEq_2 _) (Submodule.sum_mem _ fun f _ => htermA f))
    rw [inrInl_55]
    ring
  refine ⟨Submodule.mem_inf.2 ⟨hOneBound_33, hSubmodDepEqBy_13⟩, ?_⟩
  set T := sm15 p (ResGeo.PFC p) n k' (fun i => symbol p n (extendedEquations c.ρ c.Λ c.μ c.use x j i)) ⊔
    submodSubfield_6 p n k' (fun i => map (Int.castRingHom (WittVectorSubfieldCarrier p)) (extendedEquations c.ρ c.Λ c.μ c.use x j i)) u e τ γ 1
  have hkeyAux : ∀ P, c.ClassesCond p P → mvPolySubfield p n (omega (Ψ := Ψ) c.Λ) * renameElimInr (ResGeo.PFC p) n
      (Sum.inl ∘ Sum.inl : ι → ExtendedVariables ι Φ Ψ) P ∈ T * smDep p (fun _ : ExtendedVariables ι Φ Ψ => n) (ResGeo.PFC p) 1 ((k : ℝ) + 2) := by
    intro P hP
    obtain ⟨R, hN, relAux_22, hDegLeMul⟩ := inrMemUse p n k k' G c.E ι κ Φ Ψ c.w c.ρ c.Λ c.lam c.μ c.mu c.use
      (τ ∘ Sum.inl) t P hn hk ht (fun l => inlAux_60 l) inrInl_55 (fun f ψ => inrAux_39 f ψ) hP.1 hP.2
    have hN1 := hUse_8 _ hN
    have hSubfieldInl : renameElimInr (ResGeo.PFC p) n (Sum.inl : Ext ι Φ Ψ → ExtendedVariables ι Φ Ψ)
        (mvPolySubfield p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ c.use f, mvPolySubfield p n (X (.inr (.inr (.inr (f, ψ, false))))) *
          castEqLast p n (R f ψ)) =
        mvPolySubfield p n (X (.inl (.inr (.inl 1)))) * ∑ f, ∑ ψ ∈ c.use f,
          mvPolySubfield p n (X (.inl (.inr (.inr (.inr (f, ψ, false)))))) *
            renameElimInr (ResGeo.PFC p) n (Sum.inl ∘ Sum.inl : ι → ExtendedVariables ι Φ Ψ) (R f ψ) := by
      simp only [map_mul, map_sum, renameResiduePolynomial, rename_X, PrimeMvPolyCond_35.subfieldInl_2, composeWittRenamings]
    have hD : ∀ f, renameElimInr (ResGeo.PFC p) n (Sum.inl ∘ Sum.inl : ι → ExtendedVariables ι Φ Ψ)
        (mvPolySubfield p n (c.Λ f) * P - ∑ ψ ∈ c.use f, mvPolySubfield p n (c.μ f ψ) * R f ψ) =
        mvPolySubfield p n (rename (Sum.inl ∘ Sum.inl : ι → ExtendedVariables ι Φ Ψ) (c.Λ f)) *
          renameElimInr (ResGeo.PFC p) n (Sum.inl ∘ Sum.inl : ι → ExtendedVariables ι Φ Ψ) P -
        ∑ ψ ∈ c.use f, mvPolySubfield p n (rename (Sum.inl ∘ Sum.inl : ι → ExtendedVariables ι Φ Ψ) (c.μ f ψ)) *
          renameElimInr (ResGeo.PFC p) n (Sum.inl ∘ Sum.inl : ι → ExtendedVariables ι Φ Ψ) (R f ψ) := by
      intro f
      simp only [map_sub, map_mul, map_sum, renameResiduePolynomial]
    have hr : ∀ f, ∀ ψ ∈ c.use f, mvPolySubfield p n (extendedEquations c.ρ c.Λ c.μ c.use x j (.inr (.inr (f, ψ)))) =
        mvPolySubfield p n (X (.inr (.inl 4))) * mvPolySubfield p n (X (.inl (.inr (.inr (.inr (f, ψ, false)))))) -
          mvPolySubfield p n (X (.inr (.inr f))) * mvPolySubfield p n (rename (Sum.inl ∘ Sum.inl : ι → ExtendedVariables ι Φ Ψ) (c.μ f ψ)) := by
      intro f ψ hψ
      simp only [extendedEquations, ite_eq_left hψ, residuePolynomialSub, residuePolynomialMul]
    rw [mvPowerSeriesPderiv, expandAuxiliaryRelations (c.use) _ _ _ _ _ _ _ _ _ (fun f ψ => mvPolySubfield p n (extendedEquations c.ρ c.Λ c.μ c.use x j (.inr (.inr (f, ψ)))))
      hD hr, ← hSubfieldInl]
    have hSubmodEq_108 : sm15 p (ResGeo.PFC p) n k (fun i => symbol p n (extendedEquations c.ρ c.Λ c.μ c.use x j i)) ≤ T :=
      (relationSubmoduleMono (by omega) _).trans le_sup_left
    refine add_mem (sub_mem ?_ ?_) ?_
    · rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun f _ => ?_
      have hx := hrel0 _ (relAux_22 f)
      have hx' : _ ∈ T * smDep p (fun _ : ExtendedVariables ι Φ Ψ => n) (ResGeo.PFC p) 1 k :=
        Submodule.mul_le.2 (fun a ha b hb => Submodule.mul_mem_mul (hSubmodEq_108 ha) hb) hx
      rw [show ∀ a b d : ExpSr p n (ExtendedVariables ι Φ Ψ), a * (b * d) = d * (a * b) from fun a b d => by ring]
      exact mulMemDep_2 T hx' (mulDep (hb1 _) (hb1 _)) (by norm_num)
    · refine Submodule.sum_mem _ fun f _ => Submodule.sum_mem _ fun ψ hψ => ?_
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (PrimeMvPolyCond_35.submodMembership_70 hn k' hk1Aux _ _)) ?_
      exact PrimeMvPolyCond_35.depBound (by linarith) (mulDep (hb1 _) (hDegreeOfEq _ _ (hDegLeMul f ψ hψ)))
    · rw [mul_comm (mvPolySubfield p n (X (Sum.inr (Sum.inl 4)) : MvPolynomial (ExtendedVariables ι Φ Ψ) ℤ))]
      exact Submodule.mul_mem_mul (Submodule.mem_sup_right hN1) (PrimeMvPolyCond_35.depBound (by
        have : (0 : ℝ) ≤ k := k.cast_nonneg
        linarith) (hb1 _))
  have hEq34 : grpOver p (fun _ : ExtendedVariables ι Φ Ψ => n) (ResGeo.PFC p) (rename ![.inl (.inl (x 0)), .inl (.inl (x 1))] h) =
      renameElimInr (ResGeo.PFC p) n (Sum.inl ∘ Sum.inl : ι → ExtendedVariables ι Φ Ψ) (grpOver p (fun _ : ι => n) (ResGeo.PFC p) (rename x h)) := by
    have hx : (![.inl (.inl (x 0)), .inl (.inl (x 1))] : Fin 2 → ExtendedVariables ι Φ Ψ) = (Sum.inl ∘ Sum.inl) ∘ x := by
      funext i
      fin_cases i <;> rfl
    rw [renameZeroLayerSubstitution, rename_rename, hx]
  rw [hEq34]
  suffices hS : ∀ y ∈ Submodule.span (ResGeo.PFC p) {P | c.ClassesCond p P} * smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k,
      mvPolySubfield p n (omega (Ψ := Ψ) c.Λ) * renameElimInr (ResGeo.PFC p) n (Sum.inl ∘ Sum.inl : ι → ExtendedVariables ι Φ Ψ) y ∈
        T * smDep p (fun _ : ExtendedVariables ι Φ Ψ => n) (ResGeo.PFC p) 1 (2 * k + 2 : ℕ) from hS _ hh
  intro y hy
  refine Submodule.mul_induction_on hy (fun m hm q hq => ?_) (fun a b ha hb => by rw [map_add, mul_add]; exact add_mem ha hb)
  refine Submodule.span_induction (p := fun m _ => mvPolySubfield p n (omega (Ψ := Ψ) c.Λ) *
      renameElimInr (ResGeo.PFC p) n (Sum.inl ∘ Sum.inl : ι → ExtendedVariables ι Φ Ψ) (m * q) ∈
        T * smDep p (fun _ : ExtendedVariables ι Φ Ψ => n) (ResGeo.PFC p) 1 (2 * k + 2 : ℕ))
    (fun P hP => ?_) (by simp) (fun a b _ _ ha hb => by rw [add_mul, map_add, mul_add]; exact add_mem ha hb)
    (fun r a _ ha => by rw [smul_mul_assoc, map_smul, mul_smul_comm]; exact Submodule.smul_mem _ r ha) hm
  rw [map_mul, ← mul_assoc]
  exact mulMemDep_2 T (hkeyAux P hP) (hDegreeOfEq _ _ hq) (by push_cast; linarith)

end Arithmetic.Flat
end
end

section -- P.M91768
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open APF APF.PPM.WCP MvPolynomial Arithmetic.AllDegreesForm
open APF.PPM.WCP.SuppWt (isHomEqPow)

namespace SecondElimination

section SubgroupCoreConditionCondition
variable {K : Type} [Field K]

/-- 乘以一个自然数常量不会增加多项式的总次数。 -/
theorem totalDegreeNatCastMulLe {σ : Type} (j : ℕ) (x : MvPolynomial σ K) :
    ((j : MvPolynomial σ K) * x).totalDegree ≤ x.totalDegree := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) j]
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])

/-- 将 x^N−y^N 写成差与几何和的乘积，商的总次数至多为 Nd。 -/
theorem existsPowerDifferenceQuotient {σ : Type} (x y : MvPolynomial σ K) (N d : ℕ) (hx : x.totalDegree ≤ d)
    (hy : y.totalDegree ≤ d) : ∃ Q : MvPolynomial σ K, Q.totalDegree ≤ N * d ∧ x ^ N = y ^ N + (x - y) * Q := by
  refine ⟨∑ i ∈ Finset.range N, x ^ i * y ^ (N - 1 - i), ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    refine (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_pow x i).trans (Nat.mul_le_mul_left i hx)
    have h2 := (totalDegree_pow y (N - 1 - i)).trans (Nat.mul_le_mul_left (N - 1 - i) hy)
    have h3 : i * d + (N - 1 - i) * d ≤ N * d := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · have := geom_sum₂_mul x y N
    linear_combination (-1 : MvPolynomial σ K) * this

/-- 固定第二变量，在第一变量中作差。逐个单项式应用幂差公式，得到带次数界的商。 -/
theorem totalDegreeEqAeval_3 {σ : Type} (f : MvPolynomial (Fin 2) K) (u w y : MvPolynomial σ K) (hu : u.totalDegree ≤ 1)
    (hw : w.totalDegree ≤ 1) (hy : y.totalDegree ≤ 1) : ∃ Q : MvPolynomial σ K, Q.totalDegree ≤ f.totalDegree ∧
      aeval ![u, y] f = aeval ![w, y] f + (u - w) * Q := by
  classical
  have key : ∀ (m : Fin 2 →₀ ℕ) (c : K), ∃ Q : MvPolynomial σ K, Q.totalDegree ≤ m 0 + m 1 ∧
      aeval ![u, y] (monomial m c) = aeval ![w, y] (monomial m c) + (u - w) * Q := by
    intro m c
    obtain ⟨Q, hQ, e⟩ := existsPowerDifferenceQuotient u w (m 0) 1 hu hw
    refine ⟨C c * Q * y ^ m 1, ?_, ?_⟩
    · have h1 := (totalDegree_pow y (m 1)).trans (Nat.mul_le_mul_left (m 1) hy)
      have h2 := totalDegree_mul (C c * Q) (y ^ m 1)
      have h3 := totalDegree_mul (C c) Q
      rw [totalDegree_C] at h3
      omega
    · simp only [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, algebraMap_eq]
      rw [e]
      ring
  choose Q hQ e using key
  have hdegAux : ∀ m ∈ f.support, m 0 + m 1 ≤ f.totalDegree := fun m hm => by
    have := le_totalDegree hm
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this
  refine ⟨∑ m ∈ f.support, Q m (f.coeff m), (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun m hm => (hQ m _).trans (hdegAux m hm)), ?_⟩
  have hs : ∀ v : Fin 2 → MvPolynomial σ K, aeval v f = ∑ m ∈ f.support, aeval v (monomial m (f.coeff m)) := by
    intro v
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [hs, hs, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => e m _

/-- 以 (Y−jX,X) 代入二元型，改用所选直线的坐标。 -/
def mvPDvdEval (j : ℕ) (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := aeval ![X 1 - C (j : K) * X 0, X 0] h

/-- 利用逆代换恢复原多项式，故非零性在换元后保留。 -/
theorem lineSubstitutionNeZero (j : ℕ) {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : mvPDvdEval j h ≠ 0 := by
  intro e
  apply h0
  have hc : (aeval ![X 1, X 0 + C (j : K) * X 1]).comp (aeval ![X 1 - C (j : K) * X 0, X 0]) =
      AlgHom.id K (MvPolynomial (Fin 2) K) := by
    refine algHom_ext fun i => ?_
    fin_cases i <;> simp
  have := DFunLike.congr_fun hc h
  rw [AlgHom.comp_apply, AlgHom.id_apply] at this
  unfold mvPDvdEval at e
  rw [e, map_zero] at this
  exact this.symm

/-- 所代入的两个一次型均齐次，故换元保持齐次次数。 -/
theorem lineSubstitutionHomogeneous (j : ℕ) {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (mvPDvdEval j h).IsHomogeneous δ := by
  have h1 : (X 1 - C (j : K) * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
    have hc := (isHomogeneous_C (Fin 2) (j : K)).mul (isHomogeneous_X K (0 : Fin 2))
    rw [zero_add] at hc
    exact (isHomogeneous_X K (1 : Fin 2)).sub hc
  have hg : ∀ i, (![X 1 - C (j : K) * X 0, X 0] i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact h1
    · exact isHomogeneous_X K (0 : Fin 2)
  have := hh.eval₂ (algebraMap K (MvPolynomial (Fin 2) K)) ![X 1 - C (j : K) * X 0, X 0]
    (fun r => isHomogeneous_C _ r) hg
  rw [one_mul] at this
  unfold mvPDvdEval
  rw [aeval_def]
  exact this

end SubgroupCoreConditionCondition

section Identity
variable {K : Type} [Field K]

/-- 齐次式的总次数至多为给定齐次次数，此处也包括零多项式。 -/
theorem totalDegreeLeOfHomogeneous {σ : Type} {φ : MvPolynomial σ K} {n : ℕ} (hφ : φ.IsHomogeneous n) :
    φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (hφ.totalDegree h0).le

/-- 展开线性组合的 N 次幂，对每项使用齐次除法，分成换元后二元型的倍数与指定变量 G 次幂的倍数。 -/
theorem decomposePowerByBinaryForm (j δ G N : ℕ) {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hG : G ≤ N) : ∃ A₁ A₂ : MvPolynomial (Fin 6) K, A₁.totalDegree ≤ 2 * N ∧ A₂.totalDegree ≤ 2 * N + δ - G ∧
      X 2 ^ δ * (X 3 * X 2 + X 4 * X 1) ^ N =
        aeval ![X 2 - C (j : K) * X 1, X 1] h * A₁ + X 2 ^ G * A₂ := by
  have key : ∀ r : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous N ∧ q₂.IsHomogeneous (N + δ - G) ∧
      (r ≤ N → X 1 ^ δ * (X 1 ^ r * X 0 ^ (N - r)) = mvPDvdEval j h * q₁ + X 1 ^ G * q₂) := by
    intro r
    by_cases hr : r ≤ N
    · have hF : (X 1 ^ r * X 0 ^ (N - r) : MvPolynomial (Fin 2) K).IsHomogeneous N := by
        have := (isHomogeneous_X_pow (R := K) (1 : Fin 2) r).mul (isHomogeneous_X_pow (R := K) (0 : Fin 2) (N - r))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := isHomEqPow (lineSubstitutionNeZero j h0) (lineSubstitutionHomogeneous j hh) hF hG
      exact ⟨q₁, q₂, h₁, h₂, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hr⟩
  choose q₁ q₂ h₁ h₂ e using key
  set ψ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 6) K := rename ![(1 : Fin 6), 2] with hψ
  have hsh : ψ (mvPDvdEval j h) = aeval ![X 2 - C (j : K) * X 1, X 1] h := by
    have hc : ψ.comp (aeval ![X 1 - C (j : K) * X 0, X 0]) = aeval ![X 2 - C (j : K) * X 1, X 1] := by
      refine algHom_ext fun i => ?_
      fin_cases i <;> simp [hψ]
    exact DFunLike.congr_fun hc h
  have hwt : ∀ r ≤ N, ((N.choose r : MvPolynomial (Fin 6) K) * (X 3 ^ r * X 4 ^ (N - r))).totalDegree ≤ N := by
    intro r hr
    refine (totalDegreeNatCastMulLe _ _).trans ((totalDegree_mul _ _).trans ?_)
    rw [totalDegree_X_pow, totalDegree_X_pow]
    omega
  refine ⟨∑ r ∈ Finset.range (N + 1), (N.choose r : MvPolynomial (Fin 6) K) * (X 3 ^ r * X 4 ^ (N - r)) * ψ (q₁ r),
    ∑ r ∈ Finset.range (N + 1), (N.choose r : MvPolynomial (Fin 6) K) * (X 3 ^ r * X 4 ^ (N - r)) * ψ (q₂ r),
    ?_, ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun r hr => ?_)
    have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have : (ψ (q₁ r)).totalDegree ≤ N := by
      rw [hψ]
      exact (totalDegree_rename_le _ _).trans (totalDegreeLeOfHomogeneous (h₁ r))
    exact (totalDegree_mul _ _).trans ((add_le_add (hwt r hr') this).trans (by omega))
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun r hr => ?_)
    have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have : (ψ (q₂ r)).totalDegree ≤ N + δ - G := by
      rw [hψ]
      exact (totalDegree_rename_le _ _).trans (totalDegreeLeOfHomogeneous (h₂ r))
    exact (totalDegree_mul _ _).trans ((add_le_add (hwt r hr') this).trans (by omega))
  · rw [← hsh, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have erA := congrArg ψ (e r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
    simp only [map_mul, map_add, map_pow, hψ, rename_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at erA
    rw [← hψ] at erA
    simp only [mul_pow]
    linear_combination ((N.choose r : MvPolynomial (Fin 6) K) * (X 3 ^ r * X 4 ^ (N - r))) * erA

/-- 将两个辅助关系的误差项补回，得到用二元型、一个 G 次幂和两个关系式表示目标单项式的恒等式。各乘子次数至多为 2G+3k。 -/
theorem fourTermPolynomialIdentity (j δ k G : ℕ) {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ k) : ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (Fin 6) K, Q₁.totalDegree ≤ 2 * G + 3 * k ∧
      Q₂.totalDegree ≤ 2 * G + 3 * k ∧ Q₃.totalDegree ≤ 2 * G + 3 * k ∧ Q₄.totalDegree ≤ 2 * G + 3 * k ∧
      X 2 ^ k * X 5 ^ (G + k) = rename ![(0 : Fin 6), 1] h * Q₁ + X 2 ^ G * Q₂ +
        (X 2 - X 0 - (j : MvPolynomial (Fin 6) K) * X 1) * Q₃ + (X 5 - X 3 * X 2 - X 4 * X 1) * Q₄ := by
  set N := G + k with hN
  have hL : (X 3 * X 2 + X 4 * X 1 : MvPolynomial (Fin 6) K).totalDegree ≤ 2 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])
  have hMvPolyEqTotalDegreeX : (X 5 : MvPolynomial (Fin 6) K).totalDegree ≤ 2 := by rw [totalDegree_X]; omega
  obtain ⟨sa8, monicAux_33, eA⟩ := existsPowerDifferenceQuotient (X 5) (X 3 * X 2 + X 4 * X 1) N 2 hMvPolyEqTotalDegreeX hL
  obtain ⟨A₁, A₂, hA₁, hA₂, eB⟩ := decomposePowerByBinaryForm (K := K) j δ G N h0 hh (by omega)
  have hu : (X 2 - C (j : K) * X 1 : MvPolynomial (Fin 6) K).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]) ?_)
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  obtain ⟨D, hD, eD⟩ := totalDegreeEqAeval_3 h (X 2 - C (j : K) * X 1) (X 0) (X 1) hu (by rw [totalDegree_X])
    (by rw [totalDegree_X])
  have hEval4 : (rename ![(0 : Fin 6), 1] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 6) K) =
      aeval ![X 0, X 1] := by
    refine algHom_ext fun i => ?_
    fin_cases i <;> simp
  have hj : (C (j : K) : MvPolynomial (Fin 6) K) = (j : MvPolynomial (Fin 6) K) := map_natCast C j
  have algMap6 : (X 2 : MvPolynomial (Fin 6) K) ^ k = X 2 ^ (k - δ) * X 2 ^ δ := by
    rw [← pow_add]
    congr 1
    omega
  have isHomogTotalDegree_4 : D.totalDegree ≤ δ := hD.trans (totalDegreeLeOfHomogeneous hh)
  refine ⟨X 2 ^ (k - δ) * A₁, X 2 ^ (k - δ) * A₂, X 2 ^ (k - δ) * D * A₁, X 2 ^ k * sa8, ?_, ?_, ?_, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    omega
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    omega
  · refine (totalDegree_mul _ _).trans ?_
    have := totalDegree_mul (X 2 ^ (k - δ) : MvPolynomial (Fin 6) K) D
    rw [totalDegree_X_pow] at this
    omega
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    omega
  · rw [DFunLike.congr_fun hEval4 h]
    rw [hj] at eB eD
    linear_combination (X 2 ^ k : MvPolynomial (Fin 6) K) * eA + X 2 ^ (k - δ) * eB +
      (X 2 ^ (k - δ) * A₁) * eD + (X 3 * X 2 + X 4 * X 1) ^ N * algMap6

end Identity

section ExpSr
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
open APF.ResGeo (PFC)

/-- 按支撑比较，放宽加权次数上界不影响子模归属。 -/
theorem memOfLargerWeightBound {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : ExpSr p n ι}
    (hQ : Q ∈ smDep p (fun _ : ι => n) (PFC p) ω γ) : Q ∈ smDep p (fun _ : ι => n) (PFC p) ω γ' :=
  (depIffSupp (p := p)).2 fun a ha => ((depIffSupp (p := p)).1 hQ a ha).trans h

/-- 单个变量的像为对应零层变量的 p^(n−1) 次幂。 -/
theorem depEq_4 (hn : 0 < n) {ι : Type} (l : ι) :
    grpOver p (fun _ : ι => n) (PFC p) (X l) = X (σ := inrE (fun _ : ι => n)) ⟨(l, 0), hn⟩ ^ p ^ (n - 1) := by
  rw [grpOver, aeval_X]
  simp only [aevalId, WittVector.coeff_mk, dite_eq_left hn]

/-- 该幂次恰好抵消零层变量的归一化因子，恢复原权。 -/
theorem finsuppEqMul_2 (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (v : inrE (fun _ : ι => n)) (hvAux : v.1.2 = 0) :
    idlEqP p ω (Finsupp.single v (p ^ (n - 1))) = ω v.1.1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [idlEqP, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [natBd, nsmul_eq_mul, Nat.cast_pow, hvAux, zero_add, Nat.add_sub_cancel]
  field_simp
  ring

/-- 每个变量的像属于由自身权指定的子模。 -/
theorem depMembership_4 (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (l : ι) :
    grpOver p (fun _ : ι => n) (PFC p) (X l) ∈ smDep p (fun _ : ι => n) (PFC p) ω (ω l) := by
  classical
  let v : inrE (fun _ : ι => n) := ⟨(l, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : psIdl (PFC p) (fun _ : ι => n)).support = {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  rw [depEq_4 hn]
  refine (depIffSupp (p := p)).2 fun a ha => ?_
  change a ∈ (X v ^ p ^ (n - 1) : psIdl (PFC p) (fun _ : ι => n)).support at ha
  rw [hsupp, Finset.mem_singleton] at ha
  subst ha
  exact (finsuppEqMul_2 hn ω _ rfl).le

/-- 把整系数多项式的维特求值写成系数映射和变量代入的复合。 -/
theorem symbolEqWittEvaluation {ι : Type} (f : MvPolynomial ι ℤ) :
    symbol p n f = eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (PFC p)) (map (Int.castRingHom (WittVectorSubfieldCarrier p)) f) := by
  rw [symbol, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

/-- 整系数多项式环上的两个环同态只需在每个变量上一致。 -/
theorem intPolynomialHomExt {σ S : Type} [CommRing S] {f g : MvPolynomial σ ℤ →+* S} (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun a => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) a) h

/-- 取维特求值的第零系数并作弗罗贝尼乌斯迭代，得到原多项式在剩余域上的像。 -/
theorem residuePolynomialEqFrobenius {ι : Type} (f : MvPolynomial ι ℤ) : mvPolySubfield p n f = (symbol p n f).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (PFC p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  haveI : CharP (ExpSr p n ι) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (ExpSr p n ι) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (grpOver p (fun _ : ι => n) (PFC p)).toRingHom.comp (map (Int.castRingHom _)) =
      (iterateFrobenius (ExpSr p n ι) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (eval₂Hom (Int.castRingHom _) (aevalId p (fun _ : ι => n) (PFC p)))) := by
    refine intPolynomialHomExt fun l => ?_
    simp [grpOver, iterateFrobenius_def, WittVector.constantCoeff_apply]
  have := RingHom.congr_fun h f
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_eval₂Hom, iterateFrobenius_def,
    WittVector.constantCoeff_apply] at this
  rw [mvPolySubfield, symbol]
  exact this

/-- 由第零系数的幂次公式，将每个关系式的像放入相应关系子模。 -/
theorem submodMembership_70 (hn : 0 < n) {ι κ : Type} (k : ℕ) (hk : 1 ≤ k) (r : κ → MvPolynomial ι ℤ) (j : κ) :
    mvPolySubfield p n (r j) ∈ sm15 p (PFC p) n k (fun i => symbol p n (r i)) := by
  classical
  let v : inrE (fun _ : κ => n) := ⟨(j, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : psIdl (PFC p) (fun _ : κ => n)).support = {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdegAux : idlEqP p (1 : κ → ℝ) (Finsupp.single v (p ^ (n - 1))) = 1 := finsuppEqMul_2 hn 1 v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (depIffSupp3 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hdegAux.ge
  · refine (depIffSupp (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hdegAux]
    exact_mod_cast hk
  · rw [residuePolynomialEqFrobenius]
    simp only [AlgHom.toLinearMap_apply, map_pow, depEqCoeff]
    rfl

/-- 若各代入值的权至多为一，则求值所得的权至多为原多项式总次数。 -/
theorem aevalMemDep {ι σ : Type} (g : σ → ExpSr p n ι) (hg : ∀ i, g i ∈ smDep p (fun _ : ι => n) (PFC p) 1 1)
    (f : MvPolynomial σ (PFC p)) {d : ℕ} (hf : f.totalDegree ≤ d) :
    aeval g f ∈ smDep p (fun _ : ι => n) (PFC p) 1 d := by
  classical
  have hprodA : ∀ (m : σ →₀ ℕ) (s : Finset σ),
      ∏ i ∈ s, g i ^ m i ∈ smDep p (fun _ : ι => n) (PFC p) 1 (∑ i ∈ s, (m i : ℝ)) := by
    intro m s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      refine (depIffSupp (p := p)).2 fun a ha => ?_
      have ha0 : a = 0 := by
        by_contra h'
        exact (mem_support_iff.1 ha) (by simp [coeff_one, Ne.symm h'])
      subst ha0
      simp [idlEqP]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have := powDep (hg a) (m a)
      rw [mul_one] at this
      exact mulDep this ih
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (memOfLargerWeightBound ?_ (hprodA m m.support))
  have := (le_totalDegree hm).trans hf
  have e : (∑ i ∈ m.support, (m i : ℝ)) = ((m.sum fun _ e => e : ℕ) : ℝ) := by
    rw [Finsupp.sum, Nat.cast_sum]
  rw [e]
  exact_mod_cast this

end ExpSr

end SecondElimination

open SecondElimination in
/-- 将四项恒等式代入维特坐标并乘以 Ω。用第一层消失假设处理二元型项，用新增关系处理两项误差，得到第二层的单项式条件。 -/
theorem secondStageVanishing : SecondElimination := by
  intro p _ n k k₁ k' G j δ ι κ x i₀ i₁ ρ u e τ γ Ω W h hn h0 hh hδ hk' hOneBound_25 hSizeLePow hu he mvPowerSeriesPderiv hγ hyp
  classical
  obtain ⟨Q₁, Q₂, Q₃, Q₄, hQ₁, hQ₂, hLeMaxRightEq_6, hSubfield_7, eq⟩ := fourTermPolynomialIdentity (K := ResGeo.PFC p) j δ k G h0 hh hδ
  obtain ⟨g, hg⟩ : ∃ g : Fin 6 → ExpSr p n ι, g = fun i => grpOver p (fun _ : ι => n) (ResGeo.PFC p) (X (x i)) :=
    ⟨_, rfl⟩
  have hg1 : ∀ i, g i ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 1 := fun i => by
    rw [hg]
    simpa using depMembership_4 (p := p) hn 1 (x i)
  have hX : mvPolySubfield p n (Ω * X (x 2) ^ k * X (x 5) ^ (G + k)) =
      mvPolySubfield p n Ω * aeval g (X 2 ^ k * X 5 ^ (G + k) : MvPolynomial (Fin 6) (ResGeo.PFC p)) := by
    simp [mvPolySubfield, hg, mul_assoc]
  have hH : aeval g (rename ![(0 : Fin 6), 1] h) =
      grpOver p (fun _ : ι => n) (ResGeo.PFC p) (rename ![x 0, x 1] h) := by
    rw [aeval_rename]
    have hc : (grpOver p (fun _ : ι => n) (ResGeo.PFC p)).comp (rename ![x 0, x 1]) =
        aeval (g ∘ ![(0 : Fin 6), 1]) := by
      refine algHom_ext fun i => ?_
      fin_cases i <;> simp [hg]
    exact (DFunLike.congr_fun hc h).symm
  have hR₀ : aeval g (X 2 - X 0 - (j : MvPolynomial (Fin 6) (ResGeo.PFC p)) * X 1) = mvPolySubfield p n (ρ i₀) := by
    rw [hOneBound_25]
    simp [mvPolySubfield, hg]
  have hR₁ : aeval g (X 5 - X 3 * X 2 - X 4 * X 1 : MvPolynomial (Fin 6) (ResGeo.PFC p)) = mvPolySubfield p n (ρ i₁) := by
    rw [hSizeLePow]
    simp [mvPolySubfield, hg]
  have hsplit : mvPolySubfield p n (Ω * X (x 2) ^ k * X (x 5) ^ (G + k)) =
      mvPolySubfield p n Ω * grpOver p (fun _ : ι => n) (ResGeo.PFC p) (rename ![x 0, x 1] h) * aeval g Q₁ +
        g 2 ^ G * (mvPolySubfield p n Ω * aeval g Q₂) + mvPolySubfield p n (ρ i₀) * (mvPolySubfield p n Ω * aeval g Q₃) +
        mvPolySubfield p n (ρ i₁) * (mvPolySubfield p n Ω * aeval g Q₄) := by
    rw [hX, eq]
    simp only [map_add, map_mul, map_pow, aeval_X]
    rw [hH, hR₀, hR₁]
    ring
  unfold submodSubfield_6 at hyp ⊢
  simp only [← symbolEqWittEvaluation] at hyp ⊢
  set N₀ := sm15 p (ResGeo.PFC p) n k' (fun i => symbol p n (ρ i))
  set N₁ := null (φ := Unit) p (ResGeo.PFC p) n k' (fun i => symbol p n (ρ i)) τ γ
    (fun j _ => grpOver p (fun _ : ι => n) (ResGeo.PFC p) (X (u j)) ^ e j) 1
  have hk1Aux : (1 : ℕ) ≤ k' := by omega
  have hTotalDegreeLeAdd : ∀ Q : MvPolynomial (Fin 6) (ResGeo.PFC p), Q.totalDegree ≤ 2 * G + 3 * k →
      mvPolySubfield p n Ω * aeval g Q ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k' := fun Q hQ =>
    memOfLargerWeightBound (by push_cast; exact_mod_cast (show k₁ + (2 * G + 3 * k) ≤ k' by omega))
      (mulDep mvPowerSeriesPderiv.1 (aevalMemDep g hg1 Q hQ))
  have hstepA : ∀ P, P ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k' →
      P ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) τ (γ 1) →
      P ∈ (Submodule.span (ResGeo.PFC p) {g 2 ^ G} ⊔ N₀ ⊔ N₁) * smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k' →
      P ∈ null (φ := Unit) p (ResGeo.PFC p) n k' (fun i => symbol p n (ρ i)) τ γ
        (fun j _ => grpOver p (fun _ : ι => n) (ResGeo.PFC p) (X (u j)) ^ e j) 2 := by
    intro P h1 h2 h3
    have hU : grpOver p (fun _ : ι => n) (ResGeo.PFC p) (X (u 1)) ^ e 1 = g 2 ^ G := by rw [hu, he, hg]
    refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩,
      (Submodule.mem_iInf _).2 fun _ => ?_⟩)
    simpa only [hU] using h3
  refine hstepA _ ?_ ?_ ?_
  · rw [hX]
    have := aevalMemDep g hg1 (X 2 ^ k * X 5 ^ (G + k) : MvPolynomial (Fin 6) (ResGeo.PFC p))
      (d := k + (G + k)) ((totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow]))
    exact memOfLargerWeightBound (by push_cast; exact_mod_cast (show k₁ + (k + (G + k)) ≤ k' by omega)) (mulDep mvPowerSeriesPderiv.1 this)
  · have ha := powDep (depMembership_4 (p := p) hn τ (x 2)) k
    have hM := powDep (depMembership_4 (p := p) hn τ (x 5)) (G + k)
    have := mulDep (mulDep mvPowerSeriesPderiv.2 ha) hM
    simp only [mvPolySubfield, map_mul, map_pow, map_X] at this ⊢
    refine memOfLargerWeightBound ?_ this
    push_cast
    linarith
  · rw [hsplit]
    have hCard4 : N₀ ≤ Submodule.span (ResGeo.PFC p) {g 2 ^ G} ⊔ N₀ ⊔ N₁ := le_sup_right.trans le_sup_left
    have hS₁ : N₁ ≤ Submodule.span (ResGeo.PFC p) {g 2 ^ G} ⊔ N₀ ⊔ N₁ := le_sup_right
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · have hmul : smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k₁ *
          smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 ((2 * G + 3 * k : ℕ) : ℝ) ≤
          smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k' :=
        Submodule.mul_le.2 fun a ha b hb =>
          memOfLargerWeightBound (by push_cast; exact_mod_cast (show k₁ + (2 * G + 3 * k) ≤ k' by omega)) (mulDep ha hb)
      have := Submodule.mul_mem_mul hyp (aevalMemDep g hg1 Q₁ hQ₁)
      rw [mul_assoc] at this
      exact (Submodule.mul_le.2 fun a ha b hb => Submodule.mul_mem_mul (sup_le hCard4 hS₁ ha) (hmul hb)) this
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_span_singleton_self _))) (hTotalDegreeLeAdd Q₂ hQ₂)
    · exact Submodule.mul_mem_mul (hCard4 (submodMembership_70 hn k' hk1Aux ρ i₀)) (hTotalDegreeLeAdd Q₃ hLeMaxRightEq_6)
    · exact Submodule.mul_mem_mul (hCard4 (submodMembership_70 hn k' hk1Aux ρ i₁)) (hTotalDegreeLeAdd Q₄ hSubfield_7)

end Arithmetic.Flat
end
end

section -- P.M58836
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module

namespace ExtendedValueConstruction

variable {F : Type} [Field F] [NumberField F]

/-- 由判别式为非零整数推出对数根判别式非负。 -/
theorem logRootDiscrNonnegOfIntCast : 0 ≤ logRootDiscr F := by
  unfold logRootDiscr
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

/-- 二在数域整数环中不是单位。 -/
theorem twoNotUnitInIntegers : ¬ IsUnit ((2 : ℤ) : 𝓞 F) := by
  intro hu
  have h := hu.map (Algebra.norm ℤ (S := 𝓞 F))
  rw [← eq_intCast (algebraMap ℤ (𝓞 F)) 2, Algebra.norm_algebraMap] at h
  have hr : 0 < Module.finrank ℤ (𝓞 F) := Module.finrank_pos
  rw [isUnit_pow_iff hr.ne', Int.isUnit_iff] at h
  omega

/-- 利用各共轭下的三角不等式估计 z+jw 的共轭绝对值。 -/
theorem houseAddNatMulLe (z w : 𝓞 F) (j : ℕ) :
    house (((z + (j : 𝓞 F) * w : 𝓞 F)) : F) ≤ house (z : F) + j * house (w : F) := by
  have e : (((z + (j : 𝓞 F) * w : 𝓞 F)) : F) = (z : F) + j • (w : F) := by
    push_cast
    rw [nsmul_eq_mul]
  rw [e]
  unfold house
  rw [map_add, map_nsmul]
  exact (norm_add_le _ _).trans (add_le_add le_rfl norm_nsmul_le)

end ExtendedValueConstruction

open ExtendedValueConstruction ArithFlatCond_3 in
/-- 选择直线和整元倍数，再按 i 与各坐标权指定分母指数。代入原方程和新增方程，逐项核对归一化后的等式及高度。 -/
theorem constructNormalizedCoordinates : ExtendedValueConstruction := by
  intro hFlatEqBy sumElimAux_5 argument2 isWeightedHomog_33 F _ _ ι κ Φ Ψ _ n k c H x hn hk hΦ hx
  classical
  obtain ⟨hw, hfsImpl, hinf, hnorm⟩ := hx
  obtain ⟨-, hE, hwl⟩ := c.size
  obtain ⟨hSupportedEqSubalgebra, hSizeEq_6, -, -, -⟩ := H.small
  obtain ⟨hahnSeriesSingle_10, -, -, hy'⟩ := H.flat
  have hValueNonneg_26 : H.Δ ≠ 0 := H.ne.1
  have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hd0Aux : (0 : ℝ) < finrank ℚ F := by linarith
  have hLogEqBy : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd1Aux
  have hRD : 0 ≤ logRootDiscr F := logRootDiscrNonnegOfIntCast
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn)
  have hLogEqBy_345 : 40 * (1 + Real.log (finrank ℚ F)) ≤ logFinrank_4 n F := by
    unfold logFinrank_4
    have h1 : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 := by nlinarith
    have h2 : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscr F := by linarith
    have h3 : (1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscr F ≤
        (n : ℝ) ^ 3 * ((1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscr F) := by
      have := mul_le_mul_of_nonneg_right hn3 (by positivity : (0 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscr F)
      linarith
    linarith
  have hθ : 320 * (1 + Real.log (finrank ℚ F)) ≤ c.θ := by linarith
  have hValuePos_26 : 0 ≤ c.θ := by linarith
  have hLogEq_200 : 32 * (varLocalHeight H.Δ + Real.log (3 * finrankExp F)) ≤ c.θ := by linarith
  have hK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have extAux_14 : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hK 4
    norm_num at this
    linarith
  have hPowEqPowLePowRight_111 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hPowEqMulLeMulOfNonnegRight_16 : 81 * c.θ ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_right extAux_14 hValuePos_26
  have hLog3 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hLogEq_35 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  have hlam : ∀ f, c.lam f ≤ k ^ 2 := fun f => (c.lead f).1.2.2.2
  have hPowEqPowLePowRight_84 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqOneLePow_66 : k ≤ k ^ 3 := by
    have := Nat.pow_le_pow_right (show 0 < k by omega) (show 1 ≤ 3 by norm_num)
    simpa using this
  have hNormLeMul : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by have := hlam f; omega
  have hz : ∀ m : Fin 2, varLocalHeight (c.z (x m)) ≤ c.θ := fun m => by
    have := (hwl (x m)).2.2.2
    rw [hw m] at this
    simpa using this
  obtain ⟨j, M, hj, hM0Aux, hIdealEq_13, hM3, hOneBound_32, hst⟩ := isWeightedHomog_33 F (c.z (x 0)) (c.z (x 1)) H.Δ c.θ hValueNonneg_26 (hz 0) (hz 1)
    hLogEq_200 (by linarith) hinf hnorm
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 F, a = c.z (x 0) + (j : 𝓞 F) * c.z (x 1) := ⟨_, rfl⟩
  rw [← ha] at hOneBound_32 hst
  have hj' : (j : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast hj
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 := hOneBound_32 (InfinitePlace.mk σ)
    have h2 : (InfinitePlace.mk σ) (((0 : 𝓞 F)) : F) = 0 := by simp
    rw [h0, h2, mul_zero] at h1
    linarith [Real.exp_pos (c.θ - 9)]
  have hLogEqLogNatCastNonneg : ∀ v : InfinitePlace F, c.θ - 9 - Real.log (finrank ℚ F) ≤ Real.log (v (a : F)) := by
    intro v
    have hpos : 0 < v (a : F) := InfinitePlace.pos_iff.mpr (by exact_mod_cast ha0)
    have h1 := Real.log_le_log (Real.exp_pos _) (hOneBound_32 v)
    rw [Real.log_exp, Real.log_mul hd0Aux.ne' hpos.ne'] at h1
    linarith
  have hLogBound_38 : c.θ - 9 - Real.log (finrank ℚ F) ≤ logNorm a := by
    have hs := ArithFlatCond_4.finrankEqInfinitePlace a ha0
    have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * (c.θ - 9 - Real.log (finrank ℚ F)) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hLogEqLogNatCastNonneg w) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, hm, ← hs] at hle
    exact le_of_mul_le_mul_left hle hd0Aux
  have logMax_18 : house ((a : 𝓞 F) : F) ≤ (1 + 4 * finrank ℚ F) * Real.exp c.θ := by
    rw [ha]
    refine (houseAddNatMulLe _ _ j).trans ?_
    have h0 := (houseLeExp (c.z (x 0))).trans (Real.exp_le_exp.mpr (hz 0))
    have h1 := (houseLeExp (c.z (x 1))).trans (Real.exp_le_exp.mpr (hz 1))
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
      mul_le_mul_of_nonneg_right hj' (Real.exp_pos c.θ).le]
  have hLogEqBy_76 : varLocalHeight a ≤ c.θ + (Real.log 5 + Real.log (finrank ℚ F)) := by
    have hB : (1 : ℝ) ≤ (1 + 4 * finrank ℚ F) * Real.exp c.θ :=
      one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp hValuePos_26)
    refine (logBound_76 hB logMax_18).trans ?_
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    have : Real.log (1 + 4 * finrank ℚ F) ≤ Real.log 5 + Real.log (finrank ℚ F) := by
      rw [← Real.log_mul (by norm_num) hd0Aux.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    linarith
  have hu0 : ((2 : ℤ) : 𝓞 F) * H.Δ ≠ 0 := mul_ne_zero (by exact_mod_cast (two_ne_zero : (2 : ℤ) ≠ 0)) hValueNonneg_26
  obtain ⟨m, hAddBd15, hBBound_7⟩ := argument2 F Φ H.y (((2 : ℤ) : 𝓞 F) * H.Δ) 1 (12 * k ^ 3 * c.θ) hu0 H.mean
  obtain ⟨β, hβ⟩ : ∃ β : 𝓞 F, β = ((1 : ℤ) : 𝓞 F) + m * (((2 : ℤ) : 𝓞 F) * H.Δ) := ⟨_, rfl⟩
  rw [← hβ] at hAddBd15 hBBound_7
  have filter54 : β ≠ 0 := by
    intro h0
    apply twoNotUnitInIntegers (F := F)
    refine isUnit_iff_exists_inv.mpr ⟨-(m * H.Δ), ?_⟩
    rw [hβ] at h0
    push_cast at h0 ⊢
    linear_combination -h0
  have hLogEqLogBound_4 : varLocalHeight (((2 : ℤ) : 𝓞 F)) ≤ Real.log 2 := logBound_76 (by norm_num) (by
    have e2 : ((((2 : ℤ) : 𝓞 F)) : F) = ((2 : ℤ) : F) := by norm_cast
    rw [e2, house_intCast]
    norm_num)
  have hcard : (Fintype.card Φ : ℝ) * (12 * k ^ 3 * c.θ) ≤ 12 * ((k : ℝ) ^ 4 * c.θ) := by
    have := mul_le_mul_of_nonneg_right (show (Fintype.card Φ : ℝ) ≤ k by exact_mod_cast hΦ)
      (by positivity : (0 : ℝ) ≤ 12 * k ^ 3 * c.θ)
    calc _ ≤ (k : ℝ) * (12 * k ^ 3 * c.θ) := this
      _ = 12 * ((k : ℝ) ^ 4 * c.θ) := by ring
  have hbig : varLocalHeight (((2 : ℤ) : 𝓞 F) * H.Δ) + Fintype.card Φ * (12 * k ^ 3 * c.θ) + Real.log (3 * finrankExp F) ≤
      Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) := by
    have b1A := mulLeAdd_3 (((2 : ℤ) : 𝓞 F)) H.Δ
    have b2A : varLocalHeight H.Δ + Real.log (3 * finrankExp F) ≤ c.θ / 32 := by linarith
    have b3A : varLocalHeight (((2 : ℤ) : 𝓞 F) * H.Δ) ≤ Real.log 2 + varLocalHeight H.Δ := by linarith
    refine le_trans (add_le_add (add_le_add b3A hcard) le_rfl) ?_
    linarith
  have hLogEq_175 : varLocalHeight β ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) := hAddBd15.trans hbig
  have hLogEq_325 : ∀ f, varLocalHeight (β * H.y f) ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) :=
    fun f => (hBBound_7 f).trans hbig
  have hByEq_668 : RedBaseCond n β := by
    have hF := hFlatEqBy (𝓞 F) n
    have e1 : β = ((1 : ℤ) : 𝓞 F) + H.Δ * (m * ((2 : ℤ) : 𝓞 F)) := by rw [hβ]; ring
    rw [e1]
    exact (hF.2.1 _ _ (hF.1 1) (hahnSeriesSingle_10 _)).1
  have hByEq_861 : RedBaseCond n a := by
    have hF := hFlatEqBy (𝓞 F) n
    have hz0Aux := (hwl (x 0)).2.2.1
    have hz1Aux := (hwl (x 1)).2.2.1
    have hj1 : RedBaseCond n ((j : ℤ) : 𝓞 F) := hF.1 j
    rw [Int.cast_natCast] at hj1
    rw [ha]
    exact (hF.2.1 _ _ hz0Aux (hF.2.1 _ _ hj1 hz1Aux).2.2).1
  refine ⟨j, a, M, β, hj, ha0, hM0Aux, filter54, by linarith, by linarith, by linarith [modularCard.valueNonneg_7 M], by linarith, ?_⟩
  intro q i hq hi1 hi2Aux hi0Aux
  obtain ⟨Y', e', hMap_293, hU, hMLeY, hOneLeMul_6, matroidIsBaseIff, hYAux_11, hEvalEq_2⟩ := sumElimAux_5 F ι κ Φ Ψ n k c H q i hk hΦ hq hi1 hi2Aux hi0Aux
  have hInlEq_74 : ∀ l, Y' (.inl l) = c.z l := fun l => (hMap_293 l).1
  have hInlEqMul_2 : ∀ l, e' (.inl l) = c.w l * i := fun l => (hMap_293 l).2
  set L : ℝ := Real.log q with hLdef
  have hq1Aux : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hq1Aux
  have hLogEqLogNonneg_9 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hL : 0 < L := by linarith
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast hi0Aux
  have hiL : L ≤ i * L := by
    have := mul_le_mul_of_nonneg_right hi hL.le; linarith
  have hIsIntegralEq_4 : c.θ ≤ i * L + L := by linarith
  have hPowEqMulLeMulOfNonnegRight_22 : 81 * L ≤ (k : ℝ) ^ 4 * L := mul_le_mul_of_nonneg_right extAux_14 hL.le
  have hPowEqMulLeMulOfNonnegRight_24 : (k : ℝ) ^ 3 * L ≤ (k : ℝ) ^ 4 * L := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_111 hL.le
  have hPowEqBy_354 : (k : ℝ) ^ 4 * c.θ ≤ (k : ℝ) ^ 4 * (i * L) + (k : ℝ) ^ 4 * L := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hIsIntegralEq_4 (by positivity)
  have hPowEqMulLeMulOfNonnegLeft_26 : (k : ℝ) ^ 4 * (i * L) ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
  have hPowEqBy_337 : (i : ℝ) * L ≤ (k : ℝ) ^ 4 * (i * L) := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (k : ℝ) ^ 4 by linarith) (by positivity : (0 : ℝ) ≤ i * L)
    linarith
  have hPowEq_857 : 0 ≤ (k : ℝ) ^ 4 * c.θ := by positivity
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = i / 2 := ⟨_, rfl⟩
  have hh1Impl : 2 * h ≤ i := by rw [hh]; exact Nat.mul_div_le i 2
  have hh2Impl : i ≤ 2 * h + 1 := by omega
  have hNe : h ≤ 7 * i := by omega
  have hMulEq_332 : 2 * (h : ℝ) ≤ i := by exact_mod_cast hh1Impl
  have hAddEq_277 : (i : ℝ) ≤ 2 * h + 1 := by exact_mod_cast hh2Impl
  have hMulEqBy_191 : 2 * ((h : ℝ) * L) ≤ i * L := by
    have := mul_le_mul_of_nonneg_right hMulEq_332 hL.le; linarith
  have hAddEqBy_58 : (i : ℝ) * L ≤ 2 * ((h : ℝ) * L) + L := by
    have := mul_le_mul_of_nonneg_right hAddEq_277 hL.le; linarith
  have hMulEq_283 : 0 ≤ (h : ℝ) * L := by positivity
  have hcs : ((7 * i - h : ℕ) : ℝ) = 7 * (i : ℝ) - h := by rw [Nat.cast_sub hNe]; push_cast; ring
  have hLogBound_38 : Real.log (((q ^ (7 * i - h) : ℕ)) : ℝ) = (7 * (i : ℝ) - h) * L := by
    rw [Nat.cast_pow, Real.log_pow, hcs]
  have hNpos : (0 : ℝ) < (((q ^ (7 * i - h) : ℕ)) : ℝ) := by
    rw [Nat.cast_pow]; exact pow_pos (by linarith) _
  have hPowBd4 : Real.exp (3 * c.θ) ≤ (((q ^ (7 * i - h) : ℕ)) : ℝ) :=
    (Real.exp_le_exp.mpr (by rw [hLogBound_38]; linarith)).trans_eq (Real.exp_log hNpos)
  obtain ⟨s, t, hYAux_9, hAevalNeDiscr, hNM, hls, hlt⟩ := hst _ hPowBd4
  rw [hLogBound_38] at hls hlt
  obtain ⟨Y, hY⟩ : ∃ Y : ExtendedVariables ι Φ Ψ → 𝓞 F, Y = Sum.elim Y' (Sum.elim ![a, s, t, M, β] fun f => β * H.y f) :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ExtendedVariables ι Φ Ψ → ℕ, e = Sum.elim e' (Sum.elim ![i, 6 * i, 6 * i, h, 13 * k ^ 4 * i]
      fun f => (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i) := ⟨_, rfl⟩
  have existsAnalyticAtMulPos : ∀ l, Y (.inl l) = Y' l := fun l => by rw [hY]; rfl
  have va : Y (.inr (.inl 0)) = a := by rw [hY]; rfl
  have sumLeIsNonarchimedean : Y (.inr (.inl 1)) = s := by rw [hY]; rfl
  have wittVec6 : Y (.inr (.inl 2)) = t := by rw [hY]; rfl
  have valuationAux_88 : Y (.inr (.inl 3)) = M := by rw [hY]; rfl
  have hMapNeZeroEq_2 : Y (.inr (.inl 4)) = β := by rw [hY]; rfl
  have valuationLePow_5 : ∀ f, Y (.inr (.inr f)) = β * H.y f := fun f => by rw [hY]; rfl
  have zMod_11 : ∀ l, e (.inl l) = e' l := fun l => by rw [he]; rfl
  have singleIdentity : e (.inr (.inl 0)) = i := by rw [he]; rfl
  have mvPolySubring : e (.inr (.inl 1)) = 6 * i := by rw [he]; rfl
  have etaleLam : e (.inr (.inl 2)) = 6 * i := by rw [he]; rfl
  have mulBoundAux_3 : e (.inr (.inl 3)) = h := by rw [he]; rfl
  have eβ : e (.inr (.inl 4)) = 13 * k ^ 4 * i := by rw [he]; rfl
  have eyA : ∀ f, e (.inr (.inr f)) = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i := fun f => by rw [he]; rfl
  have hAlgOfSizeEqBy_2 : ∀ (X : 𝓞 F) (E' : ℕ), 13 * k ^ 4 * i ≤ E' → E' ≤ 23 * k ^ 4 * i →
      varLocalHeight X ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) →
      (E' : ℝ) * Real.log q ≤ 200 * k ^ 4 * c.θ ∧
        varLocalHeight X - E' * Real.log q ≤ 20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F)) := by
    intro X E' h1 h2 hX
    have c1 : (13 : ℝ) * k ^ 4 * i ≤ E' := by exact_mod_cast h1
    have c2 : (E' : ℝ) ≤ 23 * k ^ 4 * i := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right c1 hL.le
    have prodEqMul := mul_le_mul_of_nonneg_right c2 hL.le
    rw [← hLdef]
    constructor <;> linarith
  have hef : ∀ f, 13 * k ^ 4 * i ≤ (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i ∧
      (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i ≤ 23 * k ^ 4 * i := fun f => by
    have h1 := hNormLeMul f
    have h3 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    constructor
    · exact Nat.mul_le_mul_right i (by omega)
    · exact Nat.mul_le_mul_right i (by omega)
  have hexpAux : ∀ f ψ, (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i + c.mu f ψ * i =
      13 * k ^ 4 * i + (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * i := fun f ψ => by
    rw [← add_mul, ← add_mul]
    congr 1
    have := hNormLeMul f
    omega
  refine ⟨Y, e, fun l => ⟨by rw [existsAnalyticAtMulPos]; exact hInlEq_74 l, by rw [zMod_11]; exact hInlEqMul_2 l⟩, by rw [existsAnalyticAtMulPos]; exact hU,
    ⟨by rw [existsAnalyticAtMulPos]; exact hMLeY, by rw [zMod_11]; exact hOneLeMul_6⟩, fun f ψ => by rw [zMod_11]; exact (matroidIsBaseIff f ψ).1, ⟨va, singleIdentity⟩,
    ⟨valuationAux_88, by rw [mulBoundAux_3, hh]⟩, fun f => ⟨valuationLePow_5 f, eyA f⟩, ?_, ?_⟩
  ·
    intro l
    rcases l with l | r | f
    · rw [existsAnalyticAtMulPos, zMod_11]
      obtain ⟨h1, h2, h3⟩ := hYAux_11 l
      exact ⟨h1, h2, by linarith⟩
    · obtain rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
        fin_cases r <;> simp
      ·
        rw [va, singleIdentity]
        refine ⟨hByEq_861, by linarith, by linarith⟩
      ·
        rw [sumLeIsNonarchimedean, mvPolySubring]
        obtain ⟨s', hs'⟩ := hYAux_9
        refine ⟨by rw [hs']; exact hahnSeriesSingle_10 s', by push_cast; linarith, by push_cast; linarith⟩
      ·
        rw [wittVec6, etaleLam]
        obtain ⟨t', ht'⟩ := hAevalNeDiscr
        refine ⟨by rw [ht']; exact hahnSeriesSingle_10 t', by push_cast; linarith, by push_cast; linarith⟩
      ·
        rw [valuationAux_88, mulBoundAux_3]
        obtain ⟨M', hM'⟩ := hIdealEq_13
        refine ⟨by rw [hM']; exact hahnSeriesSingle_10 M', by linarith, by linarith⟩
      ·
        rw [hMapNeZeroEq_2, eβ]
        exact ⟨hByEq_668, hAlgOfSizeEqBy_2 β _ le_rfl (Nat.mul_le_mul_right i (by omega)) hLogEq_175⟩
    ·
      rw [valuationLePow_5, eyA]
      obtain ⟨y'', hBaseChangeEqAdd⟩ := hy' f
      refine ⟨by rw [hBaseChangeEqAdd, show β * (H.Δ * y'') = H.Δ * (β * y'') by ring]; exact hahnSeriesSingle_10 _,
        hAlgOfSizeEqBy_2 _ _ (hef f).1 (hef f).2 (hLogEq_325 f)⟩
  ·
    have hq0Aux : (q : F) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have primrecGtEncode : (fun l => (Y l : F) / (q : F) ^ e l) ∘ Sum.inl = fun l => (Y' l : F) / (q : F) ^ e' l := by
      funext l; simp only [Function.comp_apply, existsAnalyticAtMulPos, zMod_11]
    have hInlEq_42 : (fun l => (Y l : F) / (q : F) ^ e l) ∘ (Sum.inl ∘ Sum.inl) =
        fun l => (c.z l : F) / (q : F) ^ (c.w l * i) := by
      funext l; simp only [Function.comp_apply, existsAnalyticAtMulPos, zMod_11, hInlEq_74, hInlEqMul_2]
    intro r
    rcases r with r | (_ | _) | ⟨f, ψ⟩
    · simp only [extendedEquations]
      rw [aeval_rename, primrecGtEncode]
      exact hEvalEq_2 r
    ·
      simp only [extendedEquations, map_sub, map_mul, map_natCast, aeval_X]
      simp only [va, singleIdentity, existsAnalyticAtMulPos, zMod_11, hInlEq_74, hInlEqMul_2, hw 0, hw 1, one_mul]
      rw [ha]
      push_cast
      ring
    ·
      simp only [extendedEquations, map_sub, map_mul, aeval_X]
      simp only [valuationAux_88, mulBoundAux_3, sumLeIsNonarchimedean, mvPolySubring, va, singleIdentity, wittVec6, etaleLam, existsAnalyticAtMulPos, zMod_11, hInlEq_74, hInlEqMul_2, hw 1, one_mul]
      rw [powEq_193 _ _ (show 6 * i + i = 7 * i by ring),
        powEq_193 _ _ (show 6 * i + i = 7 * i by ring)]
      have hpowA : (q : F) ^ (7 * i) = (q : F) ^ (7 * i - h) * (q : F) ^ h := by
        rw [← pow_add, Nat.sub_add_cancel hNe]
      have hMq : (M : F) / (q : F) ^ h = ((((q ^ (7 * i - h) : ℕ) : 𝓞 F) * M : 𝓞 F) : F) / (q : F) ^ (7 * i) := by
        rw [hpowA]
        push_cast
        rw [mul_div_mul_left _ _ (pow_ne_zero _ hq0Aux)]
      rw [hMq, ← sub_div, ← sub_div, div_eq_zero_iff]
      left
      rw [hNM]
      push_cast
      ring
    ·
      simp only [extendedEquations]
      split_ifs with hψ
      · have hμ := (c.term f ψ hψ).1
        have hmuImpl : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, aeval_X, aeval_rename, hInlEq_42, aevalEq_85 c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [hMapNeZeroEq_2, eβ, existsAnalyticAtMulPos, zMod_11, (matroidIsBaseIff f ψ).2 hψ, (matroidIsBaseIff f ψ).1, valuationLePow_5, eyA, min_eq_left hmuImpl]
        rw [powEq_193 _ _ rfl, powEq_193 _ _ (hexpAux f ψ)]
        push_cast
        ring
      · simp

end Arithmetic.Flat
end
end

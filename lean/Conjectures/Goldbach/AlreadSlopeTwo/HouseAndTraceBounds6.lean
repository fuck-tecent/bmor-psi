import Conjectures.Goldbach.AlreadSlopeTwo.HouseAndTraceBounds
import Conjectures.Goldbach.AlreadSlopeTwo.HouseAndTraceBounds2
import Conjectures.Goldbach.AlreadSlopeTwo.MatrixLimits2
import Conjectures.Goldbach.AlreadSlopeTwo.WeightedDegrees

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

/-! 由各个共轭绝对值的上界估计代数整数的迹，并控制整系数关系中的变量。 以矩阵记录子模系的复合运算，考察秩的序关系与极限。 以域的次数和理想的包含关系比较矩阵及饱和格的界。 -/

section -- P.M89998
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial DegreeOfOneDegreeOfZeroTheory
section Field
variable (F : Type) [Field F] [NumberField F]
/-- 证明 logRootDiscr F 非负。 -/ private theorem valueNonneg_250 : 0 ≤ logRootDiscr F := by
  unfold logRootDiscr
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _)
/-- 用多项式估计证明 2 ≤ finrankExp F。 -/ private theorem unfoldFinrankLe : 2 ≤ finrankExp F := by
  unfold finrankExp
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp (valueNonneg_250 F)
  have hd2Impl : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith
/-- 用线性估计证明 1 ≤ logAux_4 F。 -/ private theorem oneBound_57 : 1 ≤ logAux_4 F := by
  unfold logAux_4
  have h6Aux : (1 : ℝ) ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h3 : Real.log 6 ≤ Real.log (3 * finrankExp F) := Real.log_le_log (by norm_num) (by linarith [unfoldFinrankLe F])
  linarith [valueNonneg_250 F]
/-- 逐步推得 8 * (finrank ℚ F : ℝ) ^ 2 ≤ expLog F。 -/ private theorem finrankLeExpLog : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ expLog F := by
  unfold expLog
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  set L := Real.log (finrank ℚ F) with hL
  have hL0Aux : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
  have h8Aux : (8 : ℝ) ≤ Real.exp 4 := by
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hsq : (finrank ℚ F : ℝ) ^ 2 = Real.exp (2 * L) := by
    rw [show 2 * L = (2 : ℕ) * L by norm_num, Real.exp_nat_mul, hL, Real.exp_log hd]
  calc 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp 4 * Real.exp (2 * L) := by
        rw [hsq]; exact mul_le_mul_of_nonneg_right h8Aux (Real.exp_pos _).le
    _ = Real.exp (4 + 2 * L) := by rw [Real.exp_add]
    _ ≤ Real.exp (4 * (1 + L) ^ 2) := Real.exp_le_exp.2 (by nlinarith)
variable {F}
/-- 改写后证明 w x ≤ house x。 -/ private theorem houseBound_31 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding
/-- 逐步推得 house x ≤ B。 -/ private theorem numberFieldLeR {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _
variable (F)
/-- 选取 δ 使 δ ∈ differentIdeal ℤ (𝓞 F)。 -/ private theorem differentIdealNeHouse_2 : ∃ δ : 𝓞 F, δ ∈ differentIdeal ℤ (𝓞 F) ∧ δ ≠ 0 ∧
    house (δ : F) ≤ Real.exp (logAux_4 F) ∧ house ((δ : F)⁻¹) ≤ 1 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (0 : ℝ) < |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast this
    linarith
  have hNeA : ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 differentIdeal_ne_bot
  have hnorm : ((FractionalIdeal.absNorm
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (logRootDiscr F) ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F), Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]
    unfold logRootDiscr
    rw [mul_div_cancel₀ _ hd.ne', Real.exp_log hD]
    exact le_of_eq (by simp [Nat.cast_natAbs])
  obtain ⟨u, hu, hbal_2⟩ := hnormValuePos F _ (fun _ => Real.exp (logRootDiscr F)) hNeA
    (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, hδ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hμ := unfoldFinrankLe F
  have he : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp (valueNonneg_250 F)
  have hlowAux : ∀ w : InfinitePlace F, 1 ≤ w (δ : F) := fun w => by
    have := (hbal_2 w).1
    have h2 : 1 ≤ finrankExp F * Real.exp (logRootDiscr F) := by nlinarith
    exact h2.trans this
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · rintro rfl
    have := hlowAux (InfinitePlace.mk σ)
    simp only [map_zero] at this
    norm_num at this
  · refine numberFieldLeR fun w => (hbal_2 w).2.trans (le_of_eq ?_)
    unfold logAux_4
    rw [Real.exp_add, Real.exp_log (by linarith)]
  · refine numberFieldLeR fun w => ?_
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (hlowAux w)
end Field
section ExpHalfOneLeFloorIffTheory
/-- 以 ((a : ℝ) + 1) ^ r 为上界。 -/ private theorem finsuppAntidiagLeCard (r a : ℕ) :
    ((Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card : ℝ) ≤ ((a : ℝ) + 1) ^ r := by
  classical
  have hle : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a, ∀ i, μ i < a + 1 := by
    intro μ hμ i
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := Finset.single_le_sum (f := (μ : Fin r → ℕ)) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [hμ.1] at h
    omega
  have hcard : (Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card ≤ (a + 1) ^ r := by
    calc _ ≤ (Finset.univ : Finset (Fin r → Fin (a + 1))).card := by
          refine Finset.card_le_card_of_injOn
            (fun μ i => if h : μ i < a + 1 then (⟨μ i, h⟩ : Fin (a + 1)) else 0) (by intro _ _; simp) ?_
          intro μ hμ ν hν hμν
          ext i
          have h := congrFun hμν i
          simpa [hle μ hμ i, hle ν hν i] using h
      _ = (a + 1) ^ r := by simp
  exact_mod_cast hcard
/-- 以 Real.exp (70 * (a + 1) ^ 2 * Λ) * B 为上界。 -/ private theorem expBound_113 (a r : ℕ) (Λ B D N : ℝ) (hΛ : 1 ≤ Λ) (hr : (r : ℝ) ≤ Λ) (hB : 1 ≤ B) (hD0 : 0 ≤ D)
    (hD : D ≤ Real.exp Λ) (hN : N ≤ ((a : ℝ) + 1) ^ r) : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) + N * (Real.exp r * ((D * (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) + Real.exp (2 * Λ)) *
        (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) ≤ Real.exp (70 * (a + 1) ^ 2 * Λ) * B := by
  have hL0Aux : 0 ≤ Λ := by linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hB0 : 0 ≤ B := by linarith
  have hPowEqPowLePowRight_3 : 2 ≤ Real.exp Λ := by linarith [Real.add_one_le_exp Λ]
  have hExpEqBy_14 : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.add_one_le_exp 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h4 : (4 : ℝ) ^ (r * a) ≤ Real.exp (2 * a * Λ) := by
    calc (4 : ℝ) ^ (r * a) ≤ Real.exp 2 ^ (r * a) := pow_le_pow_left₀ (by norm_num) hExpEqBy_14 _
      _ = Real.exp (((r * a : ℕ) : ℝ) * 2) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (2 * a * Λ) := Real.exp_le_exp.2 (by push_cast; nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hN' : N ≤ Real.exp (a * Λ) := by
    calc N ≤ ((a : ℝ) + 1) ^ r := hN
      _ ≤ Real.exp a ^ r := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (a : ℝ)]) _
      _ = Real.exp (r * a) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (a * Λ) := Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hr' : Real.exp r ≤ Real.exp Λ := Real.exp_le_exp.2 hr
  have h8Aux : Real.exp (8 * Λ) ^ a = Real.exp (a * (8 * Λ)) := (Real.exp_nat_mul _ _).symm
  have hOrderBd : Real.exp (40 * Λ) ^ a = Real.exp (a * (40 * Λ)) := (Real.exp_nat_mul _ _).symm
  have hExpEq_58 : Real.exp (2 * r * a ^ 2) ≤ Real.exp (2 * a ^ 2 * Λ) := Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have hExpEq_59 : Real.exp (2 * (a * 2) * r) ≤ Real.exp (4 * a * Λ) := Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hExpEq_77 : Real.exp (4 * r * a ^ 2) ≤ Real.exp (4 * a ^ 2 * Λ) := Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have two : ∀ E x y : ℝ, x ≤ B * Real.exp E → y ≤ B * Real.exp E → x + y ≤ B * Real.exp (E + Λ) := by
    intro E x y hx hy
    have := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_3 (mul_nonneg hB0 (Real.exp_pos E).le)
    rw [Real.exp_add]
    nlinarith only [this, hx, hy]
  have one_le : ∀ E : ℝ, 0 ≤ E → ∀ x : ℝ, x ≤ Real.exp E → x ≤ B * Real.exp E := by
    intro E _ x hx
    nlinarith only [Real.exp_pos E, hx, hB]
  rw [h8Aux, hOrderBd]
  have hinAux : D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ) ≤ Real.exp ((a + 3) * Λ) := by
    have e1 : Real.exp Λ * Real.exp ((a + 1) * Λ) = Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (2 * Λ) ≤ Real.exp ((a + 2) * Λ) := Real.exp_le_exp.2 (by nlinarith only [mul_nonneg ha hL0Aux, mul_nonneg (sq_nonneg (a : ℝ)) hL0Aux, hL0Aux])
    have e3A : Real.exp ((a + 3) * Λ) = Real.exp Λ * Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have e4 := mul_le_mul_of_nonneg_right hD (Real.exp_pos ((a + 1) * Λ)).le
    have e5 := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_3 (Real.exp_pos ((a + 2) * Λ)).le
    nlinarith only [e1, e2, e3A, e4, e5]
  have cofNorm : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul hr' (mul_le_mul hinAux (mul_le_mul_of_nonneg_left hExpEq_58 (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) = Real.exp ((2 * a ^ 2 + 11 * a + 4) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    refine one_le _ (by positivity) _ (hle.trans (heq.le.trans (Real.exp_le_exp.2 ?_)))
    nlinarith only [mul_nonneg ha hL0Aux, mul_nonneg (sq_nonneg (a : ℝ)) hL0Aux, hL0Aux]
  have hEb : B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) * (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) * (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) * (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul_of_nonneg_left (mul_le_mul hExpEq_59
        (mul_le_mul_of_nonneg_left hExpEq_58 (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
        (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) * (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
        Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    have hE : 0 ≤ (2 * a ^ 2 + 15 * a + 1) * Λ := by positivity
    refine two _ _ _ ?_ (one_le _ hE _ (hle.trans heq.le))
    exact le_mul_of_one_le_right hB0 (Real.one_le_exp hE)
  set MatrixMulApplyCond := B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) with expAux_165
  have hFinsuppAntidiag : 0 ≤ MatrixMulApplyCond := by positivity
  have dirAux_12 : D * MatrixMulApplyCond + Real.exp (2 * Λ) ≤ B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) := by
    have hMap_3 : Real.exp Λ * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) = Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← Real.exp_add]; ring_nf
    refine two _ _ _ ?_ (one_le _ (by positivity) _ (Real.exp_le_exp.2 (by nlinarith only [mul_nonneg ha hL0Aux, mul_nonneg (sq_nonneg (a : ℝ)) hL0Aux, hL0Aux])))
    calc D * MatrixMulApplyCond ≤ Real.exp Λ * (B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ)) := mul_le_mul hD hEb hFinsuppAntidiag (Real.exp_pos _).le
      _ = B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← hMap_3]; ring
  have hT2Aux : N * (Real.exp r * ((D * MatrixMulApplyCond + Real.exp (2 * Λ)) *
      (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤ B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : N * (Real.exp r * ((D * MatrixMulApplyCond + Real.exp (2 * Λ)) * (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
        Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) * (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
      refine mul_le_mul hN' (mul_le_mul hr' (mul_le_mul dirAux_12 (mul_le_mul_of_nonneg_left hExpEq_77 (Real.exp_pos _).le)
        (by positivity) (by positivity)) (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    have heq : Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) = B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
      have : Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) = Real.exp (a * Λ) * (Real.exp Λ *
          (Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) * (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
        simp only [← Real.exp_add]; ring_nf
      rw [this]; ring
    exact hle.trans heq.le
  have hsum := two _ _ _ cofNorm hT2Aux
  refine hsum.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hB0
  nlinarith only [mul_nonneg ha hL0Aux, mul_nonneg (sq_nonneg (a : ℝ)) hL0Aux, hL0Aux]
end ExpHalfOneLeFloorIffTheory
/-- 利用单调性证明条件 ArithAllDegreesFormCond_31。 -/ theorem sizeLog : ArithAllDegreesFormCond_31 := by
  intro hN hV hK hD hPow F _ _ r a s ℓ Λ B hP hB P mat954 hle
  classical
  obtain ⟨hValueNonneg_25, hMulBound_27, hΛ⟩ := hP.size
  have hs := hP.normLeHeight
  have diffExp : 0 ≤ Real.log (expLog F) := by unfold expLog; rw [Real.log_exp]; positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hLogEqBy_23 : logAux_4 F ≤ Λ := by linarith
  have realAux_47 : 1 ≤ Λ := (oneBound_57 F).trans hLogEqBy_23
  have hDegree : (r : ℝ) ≤ Λ := by linarith [oneBound_57 F]
  have hbl : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ := by
    refine (finrankLeExpLog F).trans ?_
    calc expLog F = Real.exp (Real.log (expLog F)) := (Real.exp_log (by unfold expLog; positivity)).symm
      _ ≤ Real.exp Λ := Real.exp_le_exp.2 (by linarith [oneBound_57 F])
  obtain ⟨δ, hByEq_23, hMvPolyDistinct_6, hMinLeRightEq, hAlgOfSizeEq_3⟩ := differentIdealNeHouse_2 F
  have hHouseEqExpLeExp_2 : house (δ : F) ≤ Real.exp Λ := hMinLeRightEq.trans (Real.exp_le_exp.2 hLogEqBy_23)
  choose RangeIsAlgClosedCond finsuppAntidiagAux_2 finsuppAntidiagAux using hD F r s ℓ Λ δ hP hByEq_23 hHouseEqExpLeExp_2
  have hsurj : Function.Surjective (valueAux s) := fun x => (hP.matrixCard.lift x).imp fun c hc => hc.1
  have hmem := hPow F r a s δ hMvPolyDistinct_6 hsurj (fun i => ⟨RangeIsAlgClosedCond i, finsuppAntidiagAux_2 i⟩) P mat954
  obtain ⟨κ, hFinsuppAntidiag_2, hLogFactorial⟩ := hK F r s ℓ Λ hP
  have hValueNonneg_22 : ∀ j, aeval s (κ j) = 0 := fun j => by
    have h : κ j ∈ evalEqZero_4 s := hFinsuppAntidiag_2 ▸ Ideal.subset_span ⟨j, rfl⟩
    exact RingHom.mem_ker.1 h
  rw [← hFinsuppAntidiag_2] at hmem
  obtain ⟨q, hq⟩ := existsMvPoly_3 s κ hValueNonneg_22 a P hmem
  have hAddStrictBound_2 : δ ^ a ≠ 0 := pow_ne_zero _ hMvPolyDistinct_6
  choose c hc using fun f => huFractionalIdeal F (q f) (δ ^ a) hAddStrictBound_2
  obtain ⟨ofRealMulVec, hxr⟩ : ∃ ofRealMulVec : (Fin a → Fin (4 ^ r)) → 𝓞 F, ∀ f, ofRealMulVec f = q f - c f * δ ^ a := ⟨_, fun _ => rfl⟩
  have hFinrankExpEqBy : finrankExp F ≤ Real.exp Λ := by
    refine le_trans ?_ (Real.exp_le_exp.2 hLogEqBy_23)
    unfold logAux_4
    rw [Real.exp_add, Real.exp_log (by linarith [unfoldFinrankLe F])]
    have := Real.one_le_exp (valueNonneg_250 F)
    nlinarith [unfoldFinrankLe F]
  have hHouseEqBy_11 : ∀ f, house ((ofRealMulVec f : 𝓞 F) : F) ≤ Real.exp ((a + 1) * Λ) := by
    intro f
    have hHouseEqBy_10 : house (((δ ^ a : 𝓞 F)) : F) ≤ Real.exp (a * Λ) := by
      push_cast
      calc house ((δ : F) ^ a) ≤ house (δ : F) ^ a := (house_pow _ _).le
        _ ≤ Real.exp Λ ^ a := pow_le_pow_left₀ (house_nonneg _) hHouseEqExpLeExp_2 a
        _ = Real.exp (a * Λ) := (Real.exp_nat_mul Λ a).symm
    apply numberFieldLeR
    intro w
    rw [hxr f]
    calc w ((q f - c f * δ ^ a : 𝓞 F) : F) ≤ finrankExp F * w ((δ ^ a : 𝓞 F) : F) := hc f w
      _ ≤ Real.exp Λ * Real.exp (a * Λ) := mul_le_mul hFinrankExpEqBy ((houseBound_31 w _).trans hHouseEqBy_10) (by positivity) (by positivity)
      _ = Real.exp ((a + 1) * Λ) := by rw [← Real.exp_add]; ring_nf
  have hMulLeOne_3 : ∀ j, DegreeCoeffCond 1 (mvPolyAux_25 s (κ j)) 0 := fun j => by
    simpa [hValueNonneg_22 j] using mvPolyAeval_19 s (κ j)
  have hOneLeMul_2 : ∀ f : Fin a → Fin (4 ^ r), DegreeCoeffCond a (mvPolyAux_25 s (∏ k, κ (f k))) 0 := fun f => by
    have h := (DegreeCoeffCond.prodMemCard_2 Finset.univ (α := fun k => mvPolyAux_25 s (κ (f k)))
      (β := fun k => mvPolyAux_25 s (κ (f k))) (fun _ => 1) (fun k _ => fun _ _ => rfl) (fun k _ => hMulLeOne_3 (f k))).2
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
    rwa [prodEq_11]
  obtain ⟨specCommRingCat_9, hValueNonneg_4⟩ : ∃ η : MvPolynomial (Fin r) (𝓞 F), η = ∑ f, C (c f) * mvPolyAux_25 s (∏ k, κ (f k)) :=
    ⟨_, rfl⟩
  have hValueNonneg_21 : DegreeCoeffCond a specCommRingCat_9 0 := by
    have h := DegreeCoeffCond.mprA Finset.univ (fun f _ => DegreeCoeffCond.polyAbs (c f) (hOneLeMul_2 f))
    simpa [← hValueNonneg_4] using h
  have hsplit : (∑ f, C (q f) * mvPolyAux_25 s (∏ k, κ (f k))) = ∑ f, C (ofRealMulVec f) * mvPolyAux_25 s (∏ k, κ (f k)) + C (δ ^ a) * specCommRingCat_9 := by
    rw [hValueNonneg_4, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hxr f]
    simp only [map_sub, map_mul]
    ring
  have hmainA : DegreeCoeffCond (a + 1) (mvPolyAux_25 s P) (∑ f, C (ofRealMulVec f) * mvPolyAux_25 s (∏ k, κ (f k)) + C (δ ^ a) * specCommRingCat_9) :=
    hsplit ▸ hq
  have hhom := sumMemFinsuppAntidiag hValueNonneg_21
  have hMvPolyEq_67 : ∀ i, DegreeCoeffCond 1 (mvPolyAux_25 s (RangeIsAlgClosedCond i)) 0 := fun i => by
    refine DegreeCoeffCond.trans' (DegreeCoeffCond.mono (finsuppAntidiagAux_2 i) (by norm_num)) ?_
    intro μ hμ
    have : μ = 0 := by rwa [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hμ
    subst this
    simp [coeff_C_mul, coeff_X]
  have hPi : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
      DegreeCoeffCond (a + 1) (mvPolyAux_25 s (∏ i, RangeIsAlgClosedCond i ^ μ i)) (C (δ ^ a) * monomial μ 1) ∧
      DegreeCoeffCond a (mvPolyAux_25 s (∏ i, RangeIsAlgClosedCond i ^ μ i)) 0 := by
    intro μ hμ
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := DegreeCoeffCond.prodMemCard_2 Finset.univ (α := fun i => mvPolyAux_25 s (RangeIsAlgClosedCond i)) (β := fun i => C δ * X i)
      (fun i => μ i) (fun i _ => finsuppAntidiagAux_2 i) (fun i _ => hMvPolyEq_67 i)
    simp only [hμ.1] at h
    have e2 : (∏ i, (C δ * X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) = C (δ ^ a) * monomial μ 1 := by
      have hm : (monomial μ (1 : 𝓞 F)) = ∏ i, (X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i := by
        rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype]
        intro i; simp
      rw [hm, ← hμ.1, ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, map_pow]
    rw [mvPolyEq_92, ← e2]
    exact h
  have hlift : ∀ x : 𝓞 F, ∃ Q : MvPolynomial (Fin r) ℤ,
      DegreeOfCoeffCond ℓ 1 Q (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧ aeval s Q = x := by
    intro x
    obtain ⟨ofRealIdentity, hcx, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨Q, hQ, hQs⟩ := (hN F r 1 1 1 s ℓ _ 0 hs).2.2 ofRealIdentity hw
    exact ⟨Q, hQ, hQs.trans hcx⟩
  choose Lx hOneLeLog hliftAux_3 using fun f => hlift (ofRealMulVec f)
  choose Le hLe hliftCoeff using fun μ : Fin r →₀ ℕ => hlift (specCommRingCat_9.coeff μ)
  have hmulN : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), DegreeOfCoeffCond ℓ k P B → DegreeOfCoeffCond ℓ k' P' B' →
      DegreeOfCoeffCond ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) := fun k k' P P' B B' => (hN F r k k' 0 s ℓ B B' hs).2.1 P P'
  have hKle : ∀ f : Fin a → Fin (4 ^ r), DegreeOfCoeffCond ℓ (a * 2) (∏ k, κ (f k))
      (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := fun f => by
    have h := DegreeOfCoeffCond.prodMemCard_2 hmulN Finset.univ (fun k => κ (f k)) (fun _ => 1) (k := 2)
      (Real.exp_pos _).le (fun k _ => hLogFactorial (f k))
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
    convert h using 2
  refine ⟨∑ f, Lx f * ∏ k, κ (f k) + ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i, RangeIsAlgClosedCond i ^ μ i, ?_, ?_⟩
  · have h1 : DegreeCoeffCond (a + 1) (mvPolyAux_25 s (∑ f, Lx f * ∏ k, κ (f k)))
        (∑ f, C (ofRealMulVec f) * mvPolyAux_25 s (∏ k, κ (f k))) := by
      rw [mvPolyEq_104]
      refine DegreeCoeffCond.mprA _ fun f _ => ?_
      rw [mulEq_143]
      have h := DegreeCoeffCond.mul (m := 0) (k := a) (α := mvPolyAux_25 s (Lx f)) (β := C (ofRealMulVec f))
        (by simpa [hliftAux_3 f] using mvPolyAeval_19 s (Lx f)) (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (fun _ _ => rfl) (hOneLeMul_2 f)
      rwa [zero_add] at h
    have h2 : DegreeCoeffCond (a + 1) (mvPolyAux_25 s (∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i, RangeIsAlgClosedCond i ^ μ i))
        (C (δ ^ a) * ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, monomial μ (specCommRingCat_9.coeff μ)) := by
      rw [mvPolyEq_104, Finset.mul_sum]
      refine DegreeCoeffCond.mprA _ fun μ hμ => ?_
      rw [mulEq_143]
      have h := DegreeCoeffCond.mul (m := 0) (k := a) (α := mvPolyAux_25 s (Le μ)) (β := C (specCommRingCat_9.coeff μ))
        (by simpa [hliftCoeff μ] using mvPolyAeval_19 s (Le μ)) (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (hPi μ hμ).1 (hPi μ hμ).2
      rw [zero_add] at h
      convert h using 1
      rw [C_mul_monomial, C_mul_monomial, C_mul_monomial, mul_one, mul_comm]
    have h3 := DegreeCoeffCond.polyAbs (δ ^ a) (DegreeCoeffCond.symm' hhom)
    have h4 := DegreeCoeffCond.add h1 (DegreeCoeffCond.trans' h2 h3)
    rw [← addEq_76] at h4
    exact DegreeCoeffCond.trans' h4 (DegreeCoeffCond.symm' hmainA)
  · have cofNorm : ∀ f : Fin a → Fin (4 ^ r), DegreeOfCoeffCond ℓ (4 * a + 1) (Lx f * ∏ k, κ (f k))
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
          (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := fun f => by
      have h := hmulN 1 (a * 2) _ _ _ _ (hOneLeLog f) (hKle f)
      refine DegreeOfCoeffCond.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact hHouseEqBy_11 f
    have hS1 := DegreeOfCoeffCond.mprA Finset.univ (fun f _ => cofNorm f)
    have hcoefA : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        house ((specCommRingCat_9.coeff μ : 𝓞 F) : F) ≤ B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
      intro μ hμ
      have hdegAux : μ.degree = a := by
        rw [Finset.mem_finsuppAntidiag] at hμ; rw [Finsupp.degree_eq_sum]; exact hμ.1
      have hc := hmainA μ (by omega)
      have hc' : (mvPolyAux_25 s P).coeff μ = ∑ f, ofRealMulVec f * (mvPolyAux_25 s (∏ k, κ (f k))).coeff μ + δ ^ a * specCommRingCat_9.coeff μ := by
        rw [hc, show ∀ p q : MvPolynomial (Fin r) (𝓞 F), (p + q).coeff μ = p.coeff μ + q.coeff μ from
          fun p q => by simp, coeff_sum, coeff_C_mul]
        simp only [coeff_C_mul]
      have hMvPolyEq_17 : (δ : F) ≠ 0 := by exact_mod_cast hMvPolyDistinct_6
      have he : ((specCommRingCat_9.coeff μ : 𝓞 F) : F) = ((δ : F)⁻¹) ^ a * (((mvPolyAux_25 s P).coeff μ : F) + (-1 : ℤ) * ∑ f, ((ofRealMulVec f : 𝓞 F) : F) *
            (((mvPolyAux_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) := by
        have hinv : (δ : F) ^ a * ((δ : F)⁻¹) ^ a = 1 := by rw [← mul_pow, mul_inv_cancel₀ hMvPolyEq_17, one_pow]
        rw [hc']; push_cast; linear_combination (-((specCommRingCat_9.coeff μ : 𝓞 F) : F)) * hinv
      have hA : house (((mvPolyAux_25 s P).coeff μ : 𝓞 F) : F) ≤ B := by
        have h := hle μ (by omega)
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hKc : ∀ f : Fin a → Fin (4 ^ r), house ((((mvPolyAux_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F)) : F) ≤
          Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := by
        intro f
        have h := (hN F r (a * 2) 0 (a + 1) s ℓ _ 0 hs).1 _ (hKle f) μ (by omega)
        push_cast at h
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hS : house (∑ f, ((ofRealMulVec f : 𝓞 F) : F) * (((mvPolyAux_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) ≤ (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
        refine (house_sum_le_sum_house _ _).trans ?_
        refine (Finset.sum_le_sum fun f _ => (house_mul_le _ _).trans
          (mul_le_mul (hHouseEqBy_11 f) (hKc f) (house_nonneg _) (by positivity))).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [← pow_mul]
      rw [he]
      calc house (((δ : F)⁻¹) ^ a * (((mvPolyAux_25 s P).coeff μ : F) + (-1 : ℤ) * ∑ f, ((ofRealMulVec f : 𝓞 F) : F) *
            (((mvPolyAux_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)))
          ≤ house ((δ : F)⁻¹) ^ a * (house (((mvPolyAux_25 s P).coeff μ : 𝓞 F) : F) + house (((-1 : ℤ) : F)) *
            house (∑ f, ((ofRealMulVec f : 𝓞 F) : F) * (((mvPolyAux_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F))) := by
            refine (house_mul_le _ _).trans ?_
            rw [← house_pow]
            exact mul_le_mul_of_nonneg_left ((house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _)))
              (house_nonneg _)
        _ ≤ 1 ^ a * (B + 1 * ((4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))))) := by
            simp only [house_intCast, abs_neg, abs_one, Int.cast_one, one_mul]
            exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) hAlgOfSizeEq_3 a) (by linarith [hA, hS])
              (add_nonneg (house_nonneg _) (house_nonneg _)) (by positivity)
        _ = _ := by ring
    have hT2Aux : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a, DegreeOfCoeffCond ℓ (4 * a + 1) (Le μ * ∏ i, RangeIsAlgClosedCond i ^ μ i)
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 * (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
          Real.exp (2 * Λ)) * (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) := fun μ hμ => by
      have hsum : ∑ i, μ i = a := (Finset.mem_finsuppAntidiag.1 hμ).1
      have hHmulNEq := DegreeOfCoeffCond.prodMemCard_2 hmulN Finset.univ RangeIsAlgClosedCond (fun i => μ i) (k := 4) (Real.exp_pos _).le
        (fun i _ => finsuppAntidiagAux i)
      simp only [hsum, Nat.cast_ofNat] at hHmulNEq
      have h := hmulN 1 (a * 4) _ _ _ _ (hLe μ) hHmulNEq
      refine DegreeOfCoeffCond.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact hcoefA μ hμ
    have coeff52 := DegreeOfCoeffCond.add hS1 (DegreeOfCoeffCond.mprA _ hT2Aux)
    refine DegreeOfCoeffCond.mono coeff52 le_rfl ?_
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    rw [← pow_mul]
    exact expBound_113 a r Λ B _ _ realAux_47 hDegree hB (by positivity) hbl (finsuppAntidiagLeCard r a)
end Arithmetic.AllDegreesForm
end
end

section -- P.M57980
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module Arithmetic.AllDegreesForm.DerivationCharZeroCond
variable {F : Type} [Field F] [NumberField F]
/-- 构造满足共轭绝对值条件的 c。 -/ private lemma mulEqValue {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G)
    (hb : HouseFinrankCond_2 b G) (a : 𝓞 F) (ha : a ≠ 0) (D g : ℕ) (hg : 1 ≤ g) (t : Fin (D + 1) → 𝓞 F)
    (selA : ℕ → Fin (D + 1) → Bool) (M : ℕ → 𝓞 F) (hM0Aux : ∀ k, M k ≠ 0) (hdvd : ∀ k, a ∣ M k)
    (hUnivEq_11 : ∀ k, k < 2 ^ D → M k = (∏ j ∈ Finset.univ.filter (fun j => selA k j = true), t j) *
      (g : 𝓞 F) ^ (Finset.univ.filter (fun j => ¬ selA k j = true)).card)
    (R X : ℝ) (infPlace41 : ∀ k (w : InfinitePlace F), w (M k : F) ≤ R * w (M (k + 1) : F))
    (hOneBd24 : ∀ w : InfinitePlace F, 1 ≤ w (M 0 : F))
    (hlast : ∀ w : InfinitePlace F, 2 * finrank ℚ F * G * w (M (2 ^ D - 1) : F) ≤ X * w (a : F)) (x : 𝓞 F) :
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (D + 1)) → ℤ) (x₁ : 𝓞 F), a * x = ∑ i, valueAux t (c i) * b i + a * x₁ ∧ house (x₁ : F) ≤ X ∧
      ∀ i J, |(c i J : ℝ)| ≤ 2 ^ D * ((4 * finrank ℚ F * max (house ((a * x : 𝓞 F) : F))
        (2 * finrank ℚ F * G * R) + 1) * (g : ℝ) ^ (D + 1)) := by
  classical
  have hH0 : 0 ≤ house ((a * x : 𝓞 F) : F) := house_nonneg _
  have hy : ∀ w : InfinitePlace F, w ((a * x : 𝓞 F) : F) ≤ house ((a * x : 𝓞 F) : F) * w (M 0 : F) := by
    intro w
    have h1 := hOneBd24 w
    have h3 := houseBound w ((a * x : 𝓞 F) : F)
    nlinarith
  obtain ⟨n, ρ, hSubmodEqBy, hρ, hn⟩ :=
    rangeEq_32 hG hb M hM0Aux R _ infPlace41 (a * x) hy (2 ^ D - 1)
  rw [Nat.sub_add_cancel Nat.one_le_two_pow] at hSubmodEqBy
  have hByEq_249 : a ∣ ρ := by
    have : ρ = a * x - ∑ k ∈ Finset.range (2 ^ D), M k * ∑ i, (n k i : 𝓞 F) * b i := by
      rw [hSubmodEqBy]; ring
    rw [this]
    exact dvd_sub (dvd_mul_right a x) (Finset.dvd_sum fun k _ => (hdvd k).mul_right _)
  obtain ⟨x₁, hx₁⟩ := hByEq_249
  refine ⟨fun i J => ∑ k ∈ Finset.range (2 ^ D), if J = Finset.univ.filter (fun j => selA k j = true) then
      n k i * (g : ℤ) ^ (Finset.univ.filter (fun j => ¬ selA k j = true)).card else 0, x₁, ?_, ?_, fun i J => ?_⟩
  · have hvalAux : ∀ i, valueAux t (fun J => ∑ k ∈ Finset.range (2 ^ D), if J = Finset.univ.filter (fun j => selA k j = true) then
          n k i * (g : ℤ) ^ (Finset.univ.filter (fun j => ¬ selA k j = true)).card else 0) = ∑ k ∈ Finset.range (2 ^ D), (n k i : 𝓞 F) * M k := by
      intro i
      simp only [valueAux, phaseAux, Finset.empty_subset, ite_true, Finset.sdiff_empty]
      push_cast
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hUnivEq_11 k (Finset.mem_range.mp hk)]
      ring
    simp_rw [hvalAux]
    rw [← hx₁]
    nth_rw 1 [hSubmodEqBy]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  · apply houseLeR
    intro w
    have hwa : 0 < w (a : F) := by
      rw [InfinitePlace.pos_iff]; exact_mod_cast ha
    have h1 := hρ w
    have h2 := hlast w
    have aevalAux_83 : w (ρ : F) = w (a : F) * w (x₁ : F) := by
      rw [hx₁]; push_cast; exact map_mul w _ _
    rw [aevalAux_83] at h1
    exact le_of_mul_le_mul_left (by nlinarith) hwa
  · have hcard : ∀ k, (Finset.univ.filter (fun j : Fin (D + 1) => ¬ selA k j = true)).card ≤ D + 1 := fun k => (Finset.card_filter_le _ _).trans (by simp)
    have hg0 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k ∈ Finset.range (2 ^ D), (4 * finrank ℚ F * max (house ((a * x : 𝓞 F) : F))
          (2 * finrank ℚ F * G * R) + 1) * (g : ℝ) ^ (D + 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · rw [abs_mul, abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ g) _)]
            have h1 := pow_le_pow_right₀ hg0 (hcard k)
            have h3 := hn k i
            have : 0 ≤ (g : ℝ) ^ (Finset.univ.filter (fun j => ¬ selA k j = true)).card := by
              positivity
            calc _ ≤ (4 * finrank ℚ F * max (house ((a * x : 𝓞 F) : F))
                  (2 * finrank ℚ F * G * R) + 1) * (g : ℝ) ^ (Finset.univ.filter (fun j => ¬ selA k j = true)).card := by gcongr
              _ ≤ _ := by gcongr
          · simp only [abs_zero]
            have : 0 ≤ 4 * (finrank ℚ F : ℝ) * max (house ((a * x : 𝓞 F) : F))
                (2 * finrank ℚ F * G * R) + 1 := by
              have := le_max_left (house ((a * x : 𝓞 F) : F)) (2 * finrank ℚ F * G * R)
              positivity
            positivity
      _ = _ := by simp
/-- 用多项式估计证明 (1 : ℝ) ≤ finrank ℚ F 等条件。 -/ private lemma finrankBound_10 (G A : ℝ) (hG : 1 ≤ G)
    (hsize : logAux_4 F + Real.log (2 * G) ≤ A) : (1 : ℝ) ≤ finrank ℚ F ∧ 2 * (finrank ℚ F : ℝ) ^ 2 ≤ finrankExp F ∧
      6 * finrankExp F * G ≤ Real.exp A ∧ 0 ≤ A := by
  have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hByEq_16 : 0 ≤ logRootDiscr F := by
    unfold logRootDiscr
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    have := NumberField.discr_ne_zero F
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs this
  have hFinrankEqRpowInvNatCastPow : 2 * (finrank ℚ F : ℝ) ^ 2 ≤ finrankExp F := by
    rw [finrankExp]
    have := Real.one_le_exp_iff.mpr hByEq_16
    nlinarith [sq_nonneg (finrank ℚ F : ℝ)]
  have coeffFinsupp_4 : 2 ≤ finrankExp F := by nlinarith
  have hValueNonneg_40 : 6 * finrankExp F * G ≤ Real.exp A := by
    have h1 : Real.log (3 * finrankExp F) + Real.log (2 * G) ≤ A := by
      have : Real.log (3 * finrankExp F) ≤ logAux_4 F := by
        rw [logAux_4]; linarith
      linarith
    rw [← Real.log_mul (by positivity) (by positivity)] at h1
    have := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (by positivity)] at this
    linarith
  refine ⟨hd1Aux, hFinrankEqRpowInvNatCastPow, hValueNonneg_40, Real.one_le_exp_iff.mp (by nlinarith)⟩
/-- 利用单调性证明乘方的比较关系。 -/ private lemma powLeMax_2 (d G μ e H g : ℝ) (D : ℕ) (hd : 1 ≤ d) (hG : 1 ≤ G)
    (hμ : 2 * d ^ 2 ≤ μ) (he : 6 * μ * G ≤ e) (hD : 2 ≤ D) (hg : g ≤ μ * e + 1) (hg1 : 1 ≤ g)
    (hH : 0 ≤ H) : 2 * d * G * (4 * (μ * e)) ^ (D + 1) ≤ e ^ (10 * D) ∧ 2 ^ D * ((4 * d * max H (2 * d * G * (4 ^ (D + 1) * e)) + 1) * g ^ (D + 1)) ≤
        e ^ (10 * D) * (1 + H) := by
  have coeffFinsupp_4 : 2 ≤ μ := by nlinarith
  have he1 : 1 ≤ e := by nlinarith
  have hExpEqBy_14 : 4 ≤ e := by nlinarith
  have h8Aux : 4 * (μ * e) ≤ e ^ 2 := by nlinarith
  have hDLeCard : 2 * d * G ≤ e := by nlinarith
  constructor
  · calc 2 * d * G * (4 * (μ * e)) ^ (D + 1) ≤ e * (e ^ 2) ^ (D + 1) := by gcongr
      _ = e ^ (2 * D + 3) := by ring
      _ ≤ e ^ (10 * D) := pow_le_pow_right₀ he1 (by omega)
  · set R := (4 : ℝ) ^ (D + 1) * e with maxAux_118
    have idealAux_67 : (1 : ℝ) ≤ 4 ^ (D + 1) := one_le_pow₀ (by norm_num)
    have hR1 : 1 ≤ R := by nlinarith
    have hc0 : 1 ≤ 2 * d * G * R := by
      have : 1 ≤ 2 * d * G := by nlinarith
      nlinarith
    have hmax : 4 * d * max H (2 * d * G * R) + 1 ≤ (4 * d * (2 * d * G * R) + 1) * (1 + H) := by
      rcases le_total H (2 * d * G * R) with h | h
      · have hp : 0 ≤ 4 * d * (2 * d * G * R) := by positivity
        rw [max_eq_right h]; nlinarith [mul_nonneg hp hH]
      · have hp : 0 ≤ 4 * d * H := by positivity
        rw [max_eq_left h]; nlinarith [mul_le_mul_of_nonneg_left hc0 hp]
    have h4 : 4 * d * (2 * d * G * R) + 1 ≤ e ^ (D + 3) := by
      have hLogEq_13 : (4 : ℝ) ^ (D + 1) ≤ e ^ (D + 1) := pow_le_pow_left₀ (by norm_num) hExpEqBy_14 _
      have h10Aux : 10 * d ^ 2 * G ≤ e := by nlinarith
      have hd2Impl : (1 : ℝ) ≤ d ^ 2 := one_le_pow₀ hd
      have h1 : 1 ≤ 2 * d ^ 2 * G * 4 ^ (D + 1) * e := by
        have : 1 ≤ 2 * d ^ 2 * G := by nlinarith
        have : 1 ≤ 2 * d ^ 2 * G * 4 ^ (D + 1) := by nlinarith
        nlinarith
      calc 4 * d * (2 * d * G * R) + 1 = 8 * d ^ 2 * G * 4 ^ (D + 1) * e + 1 := by
            rw [maxAux_118]; ring
        _ ≤ 10 * d ^ 2 * G * 4 ^ (D + 1) * e := by nlinarith
        _ ≤ e * e ^ (D + 1) * e := by gcongr
        _ = e ^ (D + 3) := by ring
    have h2Aux_5 : (2 : ℝ) ^ D ≤ e ^ D := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have hgEImpl : g ≤ e ^ 2 := by nlinarith
    calc (2 : ℝ) ^ D * ((4 * d * max H (2 * d * G * R) + 1) * g ^ (D + 1))
        ≤ e ^ D * ((e ^ (D + 3) * (1 + H)) * (e ^ 2) ^ (D + 1)) := by
          gcongr
          exact hmax.trans (by gcongr)
      _ = e ^ (4 * D + 5) * (1 + H) := by ring
      _ ≤ e ^ (10 * D) * (1 + H) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ he1 (by omega)) (by linarith)
omit [NumberField F] in
/-- 清除分母后证明指数函数的比较关系。 -/ private lemma infinitePlaceLePow_2 (a : 𝓞 F) (M : ℕ → 𝓞 F) (D : ℕ) (E A : ℝ) (hE : 1 ≤ E)
    (lam : InfinitePlace F → ℝ) (hlam : ∀ w, lam w = A - Real.log (w (a : F)))
    (hpos : ∀ w : InfinitePlace F, 0 < w (a : F)) (hLamNonneg_2 : ∀ w, 0 ≤ lam w)
    (hLamLeA : ∀ w, lam w / 2 ^ D ≤ A) (cut : ℕ → ℕ) (hCutEqMin : ∀ k, cut k = min k (2 ^ D - 1))
    (hMb : ∀ k (w : InfinitePlace F), E ^ (D + 1) * Real.exp (-(lam w * cut k / 2 ^ D)) ≤ w (M k : F) ∧
        w (M k : F) ≤ (4 * E) ^ (D + 1) * Real.exp (-(lam w * cut k / 2 ^ D))) :
    (∀ k (w : InfinitePlace F), w (M k : F) ≤ 4 ^ (D + 1) * Real.exp A * w (M (k + 1) : F)) ∧ (∀ w : InfinitePlace F, 1 ≤ w (M 0 : F)) ∧
      ∀ w : InfinitePlace F, w (M (2 ^ D - 1) : F) ≤ (4 * E) ^ (D + 1) * w (a : F) := by
  have h2D : (0 : ℝ) < 2 ^ D := by positivity
  refine ⟨fun k w => ?_, fun w => ?_, fun w => ?_⟩
  · have hc : (cut (k + 1) : ℝ) ≤ cut k + 1 := by
      exact_mod_cast (show cut (k + 1) ≤ cut k + 1 by rw [hCutEqMin, hCutEqMin]; omega)
    have hl := hLamNonneg_2 w
    have h1 := (hMb k w).2
    have h2 := (hMb (k + 1) w).1
    have h3 : E ^ (D + 1) * Real.exp (-(lam w * (cut k + 1) / 2 ^ D)) ≤ E ^ (D + 1) * Real.exp (-(lam w * cut (k + 1) / 2 ^ D)) := by
      gcongr
    have h4 : Real.exp (-(lam w * cut k / 2 ^ D)) = Real.exp (lam w / 2 ^ D) * Real.exp (-(lam w * (cut k + 1) / 2 ^ D)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h5 : Real.exp (lam w / 2 ^ D) ≤ Real.exp A := Real.exp_le_exp.mpr (hLamLeA w)
    calc w (M k : F) ≤ (4 * E) ^ (D + 1) * Real.exp (-(lam w * cut k / 2 ^ D)) := h1
      _ = 4 ^ (D + 1) * Real.exp (lam w / 2 ^ D) * (E ^ (D + 1) * Real.exp (-(lam w * (cut k + 1) / 2 ^ D))) := by rw [h4, mul_pow]; ring
      _ ≤ 4 ^ (D + 1) * Real.exp A * w (M (k + 1) : F) := by gcongr; linarith
  · have h1 := (hMb 0 w).1
    have hc0 : cut 0 = 0 := by rw [hCutEqMin]; simp
    rw [hc0] at h1
    simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at h1
    have h2 : 1 ≤ E ^ (D + 1) := one_le_pow₀ hE
    linarith
  · have hwa := hpos w
    have h2 := (hMb (2 ^ D - 1) w).2
    have hc : (cut (2 ^ D - 1) : ℝ) = 2 ^ D - 1 := by
      have h1 : cut (2 ^ D - 1) = 2 ^ D - 1 := by rw [hCutEqMin]; simp
      rw [h1, Nat.cast_sub Nat.one_le_two_pow]
      push_cast; ring
    rw [hc] at h2
    have h3 : Real.exp (-(lam w * (2 ^ D - 1) / 2 ^ D)) ≤ w (a : F) := by
      have h4 : -(lam w * (2 ^ D - 1) / 2 ^ D) = (Real.log (w (a : F)) - A) + lam w / 2 ^ D := by
        rw [hlam]; field_simp; ring
      rw [h4, Real.exp_add, Real.exp_sub, Real.exp_log hwa]
      have h5 : Real.exp (lam w / 2 ^ D) ≤ Real.exp A := Real.exp_le_exp.mpr (hLamLeA w)
      rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos A)]
      gcongr
    calc w (M (2 ^ D - 1) : F)
        ≤ (4 * E) ^ (D + 1) * Real.exp (-(lam w * (2 ^ D - 1) / 2 ^ D)) := h2
      _ ≤ (4 * E) ^ (D + 1) * w (a : F) := by gcongr
/-- 分情况证明条件 NumFieldFinrankCond_50。 -/ theorem hsizeFinrankBound : NumFieldFinrankCond_50 := by
  intro F _ _ b G a A hG hb ha hA hsize
  classical
  obtain ⟨hd1Aux, hFinrankEqRpowInvNatCastPow, hValueNonneg_40, hA0Aux⟩ := finrankBound_10 G A hG hsize
  have hD2Aux : 2 ≤ indicator2 F := by unfold indicator2; omega
  have hDBound : (finrank ℚ F : ℝ) ≤ 2 ^ indicator2 F := by
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (finrank ℚ F)
    have h2 : 2 ^ Nat.clog 2 (finrank ℚ F) ≤ 2 ^ indicator2 F := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ 2)
    exact_mod_cast h1.trans h2
  obtain ⟨hpos, hsum⟩ := infinitePlaceLeFinrank_2 a ha A hA
  obtain ⟨lam, hlam⟩ : ∃ lam : InfinitePlace F → ℝ, lam = fun w => A - Real.log (w (a : F)) :=
    ⟨_, rfl⟩
  have hLamNonneg_2 : ∀ w, 0 ≤ lam w := fun w => by rw [hlam]; exact (hpos w).2
  have hsum' : ∑ w : InfinitePlace F, (w.mult : ℝ) * lam w ≤ finrank ℚ F * A := by
    rw [hlam]; exact hsum
  have h2D : (0 : ℝ) < 2 ^ indicator2 F := by positivity
  have hLamLeA : ∀ w, lam w / 2 ^ indicator2 F ≤ A := by
    intro w
    have hm : (1 : ℝ) ≤ w.mult := by exact_mod_cast w.one_le_mult
    have := Finset.single_le_sum (f := fun w : InfinitePlace F => (w.mult : ℝ) * lam w)
      (fun w _ => mul_nonneg (Nat.cast_nonneg _) (hLamNonneg_2 w)) (Finset.mem_univ w)
    rw [div_le_iff₀ h2D]
    nlinarith [hLamNonneg_2 w]
  obtain ⟨z, hz⟩ := coeffNe a ha A hA
  have hcongAux_3 : ∀ i : Fin (indicator2 F), ∃ u : 𝓞 F, ∀ w : InfinitePlace F, finrankExp F * Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F) ≤ w (u : F) ∧
      w (u : F) ≤ 3 * finrankExp F * Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F) := by
    intro i
    apply infinitePlaceLeExp
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) hsum'
    have hq : (2 : ℝ) ^ (i : ℕ) / 2 ^ indicator2 F ≤ 1 := by
      rw [div_le_one h2D]
      exact pow_le_pow_right₀ (by norm_num) i.2.le
    have := hLamNonneg_2 w
    have hm : (0 : ℝ) ≤ w.mult := Nat.cast_nonneg _
    calc (w.mult : ℝ) * (lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F)
        = (w.mult : ℝ) * lam w * (2 ^ (i : ℕ) / 2 ^ indicator2 F) := by ring
      _ ≤ (w.mult : ℝ) * lam w * 1 := by gcongr
      _ = _ := by ring
  choose u hu using hcongAux_3
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = finrankExp F * Real.exp A := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; nlinarith [Real.add_one_le_exp A]
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = ⌈E⌉₊ := ⟨_, rfl⟩
  have hg1 : E ≤ g := hg ▸ Nat.le_ceil E
  have hg2 : (g : ℝ) ≤ E + 1 := hg ▸ (Nat.ceil_lt_add_one (by linarith)).le
  obtain ⟨t, ht⟩ : ∃ t : Fin (indicator2 F + 1) → 𝓞 F, t = Fin.lastCases (a * z) u := ⟨_, rfl⟩
  obtain ⟨selA, hInrE⟩ : ∃ selA : ℕ → Fin (indicator2 F + 1) → Bool,
      selA = fun k => Fin.lastCases true (fun i => k.testBit i) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Fin (indicator2 F + 1) → 𝓞 F,
      f = fun k j => if selA k j then t j else (g : 𝓞 F) := ⟨_, rfl⟩
  obtain ⟨cut, hCutEqMin⟩ : ∃ cut : ℕ → ℕ, cut = fun k => min k (2 ^ indicator2 F - 1) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ → 𝓞 F, M = fun k => ∏ j, f (cut k) j := ⟨_, rfl⟩
  obtain ⟨cardSm, hxw⟩ : ∃ cardSm : InfinitePlace F → ℕ → Fin (indicator2 F + 1) → ℝ, cardSm = fun w k =>
      Fin.lastCases 0
        (fun i => if k.testBit i then lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F else 0) := ⟨_, rfl⟩
  have hfac : ∀ k w j, E * Real.exp (-cardSm w k j) ≤ w (f k j : F) ∧ w (f k j : F) ≤ 4 * E * Real.exp (-cardSm w k j) := by
    intro k w j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [hf, hInrE, hxw, ht, Fin.lastCases_last, ite_true, neg_zero, Real.exp_zero, mul_one]
      obtain ⟨h1, h2⟩ := hz w
      rw [hE]
      constructor <;> nlinarith [Real.exp_pos A]
    · by_cases hb' : k.testBit i
      · simp only [hf, hInrE, hxw, ht, Fin.lastCases_castSucc, hb', ite_true]
        obtain ⟨h1, h2⟩ := hu i w
        have hx : Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F) = Real.exp A * Real.exp (-(lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F)) := by
          rw [← Real.exp_add]; ring_nf
        rw [hx] at h1 h2
        have := Real.exp_pos (-(lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F))
        rw [hE]
        constructor <;> nlinarith [Real.exp_pos A]
      · simp only [hf, hInrE, hxw, ht, Fin.lastCases_castSucc, hb', Bool.false_eq_true, ite_false, neg_zero, Real.exp_zero, mul_one]
        have hw : w (((g : 𝓞 F)) : F) = g := by
          rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]; simp
        rw [hw]
        constructor <;> linarith
  have hxsum : ∀ w k, k < 2 ^ indicator2 F → ∑ j, cardSm w k j = lam w * k / 2 ^ indicator2 F := by
    intro w k hk
    rw [Fin.sum_univ_castSucc]
    simp only [hxw, Fin.lastCases_last, Fin.lastCases_castSucc, add_zero]
    have h' := congrArg (Nat.cast (R := ℝ)) (testBitEqK (indicator2 F) k hk)
    push_cast at h'
    rw [← h', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hCutEqBy : ∀ k, cut k < 2 ^ indicator2 F := by
    intro k; rw [hCutEqMin]; have : 0 < 2 ^ indicator2 F := by positivity
    simp only; omega
  have hMb : ∀ k (w : InfinitePlace F), E ^ (indicator2 F + 1) * Real.exp (-(lam w * cut k / 2 ^ indicator2 F)) ≤ w (M k : F) ∧
      w (M k : F) ≤ (4 * E) ^ (indicator2 F + 1) * Real.exp (-(lam w * cut k / 2 ^ indicator2 F)) := by
    intro k w
    have := expBound_54 (f (cut k)) w E (cardSm w (cut k)) (by linarith) (hfac (cut k) w)
    rw [hxsum w _ (hCutEqBy k)] at this
    rw [hM]
    exact this
  have hM0Aux : ∀ k, M k ≠ 0 := by
    intro k hk
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have h1 := (hMb k w).1
    rw [hk] at h1
    have : 0 < E ^ (indicator2 F + 1) * Real.exp (-(lam w * cut k / 2 ^ indicator2 F)) := by positivity
    simp at h1
    linarith
  obtain ⟨infPlace41, hOneBd24, hlast⟩ := infinitePlaceLePow_2 a M (indicator2 F) E A hE1 lam
    (fun w => by rw [hlam]) (fun w => (hpos w).1) hLamNonneg_2 hLamLeA cut (fun k => by rw [hCutEqMin]) hMb
  have hByEq_174 : ∀ k, a ∣ M k := by
    intro k
    have h : f (cut k) (Fin.last (indicator2 F)) = a * z := by simp [hf, hInrE, ht]
    rw [hM]
    exact (dvd_mul_right a z).trans (h ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
  have hUnivEq_11 : ∀ k, k < 2 ^ indicator2 F → M k = (∏ j ∈ Finset.univ.filter (fun j => selA k j = true), t j) *
        (g : 𝓞 F) ^ (Finset.univ.filter (fun j => ¬ selA k j = true)).card := by
    intro k hk
    have hTotalLePow : cut k = k := by rw [hCutEqMin]; simp only; omega
    rw [hM]
    simp only [hTotalLePow, hf]
    rw [Finset.prod_ite, Finset.prod_const]
  have hCardEqBy_11 : 1 ≤ g := by exact_mod_cast hE1.trans hg1
  have hlast' : ∀ w : InfinitePlace F, 2 * finrank ℚ F * G * w (M (2 ^ indicator2 F - 1) : F) ≤
      2 * finrank ℚ F * G * (4 * E) ^ (indicator2 F + 1) * w (a : F) := by
    intro w
    have : (0 : ℝ) ≤ 2 * finrank ℚ F * G := by positivity
    calc 2 * finrank ℚ F * G * w (M (2 ^ indicator2 F - 1) : F)
        ≤ 2 * finrank ℚ F * G * ((4 * E) ^ (indicator2 F + 1) * w (a : F)) := by
          gcongr; exact hlast w
      _ = _ := by ring
  have h9Aux : Real.exp (10 * indicator2 F * A) = Real.exp A ^ (10 * indicator2 F) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hLe_109 : 3 * finrankExp F ≤ Real.exp A := by nlinarith
  refine ⟨t, fun i => ?_, fun x => ?_⟩
  · apply houseLeR
    intro w
    have h3 : Real.exp (3 * A) = Real.exp A ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have he1 : 1 ≤ Real.exp A := Real.one_le_exp_iff.mpr hA0Aux
    have hee : Real.exp A * Real.exp A ≤ Real.exp A ^ 3 := by nlinarith
    rw [h3]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [ht, Fin.lastCases_last]
      have h1 := (hz w).2
      have : 3 * finrankExp F * Real.exp A ≤ Real.exp A * Real.exp A := by
        gcongr
      linarith
    · simp only [ht, Fin.lastCases_castSucc]
      have h1 := (hu i w).2
      have hx : Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F) ≤ Real.exp A := by
        apply Real.exp_le_exp.mpr
        have := hLamNonneg_2 w
        have : 0 ≤ lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F := by positivity
        linarith
      have : 3 * finrankExp F * Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F) ≤ Real.exp A * Real.exp A := by
        gcongr
      linarith
  obtain ⟨c, x₁, heq, hx₁, hc⟩ := mulEqValue hG hb a ha (indicator2 F) g hCardEqBy_11 t selA M hM0Aux hByEq_174
    hUnivEq_11 _ _ infPlace41 hOneBd24 hlast' x
  obtain ⟨hFinrankEqSubmod, hfin2⟩ := powLeMax_2 (finrank ℚ F) G (finrankExp F) (Real.exp A)
    (house ((a * x : 𝓞 F) : F)) g (indicator2 F) hd1Aux hG hFinrankEqRpowInvNatCastPow hValueNonneg_40 hD2Aux (by rw [← hE]; linarith)
    (by exact_mod_cast hCardEqBy_11) (house_nonneg _)
  refine ⟨c, x₁, heq, hx₁.trans ?_, fun i J => (hc i J).trans ?_⟩
  · rw [h9Aux, hE]; exact hFinrankEqSubmod
  · rw [h9Aux]; exact hfin2
end Arithmetic.AllDegreesForm
end
end

section -- P.M29076
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial Finset ProdFinsetSumIndexSdiffEmptyTheory
variable {r k : ℕ}
/-- 记录与univFilter_14有关的约束。 -/ private def UnivFilter4 (I : Finset (Fin (r * k))) : Prop := univFilter_14 (k := k) (finProdEquiv I) = I
/-- 为类型推断提供 DecidablePred 实例。 -/ private instance : DecidablePred (UnivFilter4 (r := r) (k := k)) := fun _ => decEq _ _
/-- 逐步推得 I = I'。 -/ private theorem UnivFilter4.eq {I I' : Finset (Fin (r * k))} (hI : UnivFilter4 I) (hI' : UnivFilter4 I')
    (h : finProdEquiv I = finProdEquiv I') : I = I' := hI.symm.trans ((congrArg (univFilter_14 (k := k)) h).trans hI')
/-- 借助整数运算证明 finProdEquiv I.1 i ≤ k。 -/ private theorem kBound_21 {m : ℕ} (hm : m ≤ k) (I : CardCarrier_2 m (r * k)) (i : Fin r) :
    finProdEquiv I.1 i ≤ k := by
  have h1 := Finsupp.le_degree i (finProdEquiv I.1)
  rw [degreeEqCard] at h1
  have := I.2.2
  omega
/-- 改写后证明基数的等式。 -/ private theorem cardDegree {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    (univFilter_14 (k := k) μ).card = μ.degree := by
  rw [← degreeEqCard, univFilter_13 hμ]
/-- 根据条件分段定义 matrixAux_436。 -/ private def matrixAux_436 {R : Type} [CommRing R] (m : ℕ) :
    Matrix (CardCarrier_2 m (r * k)) (CardCarrier_2 m (r * k)) R := fun I I' =>
  if UnivFilter4 I.1 then (if finProdEquiv I'.1 = finProdEquiv I.1 then 1 else 0) else if I' = I then 1 else 0
/-- 分情况证明行列式的等式。 -/ private theorem matrixAux_899 {R : Type} [CommRing R] (m : ℕ) :
    (matrixAux_436 (R := R) (r := r) (k := k) m).det = 1 := by
  have hz : ∀ I : CardCarrier_2 m (r * k), ¬UnivFilter4 I.1 → ∀ I' : CardCarrier_2 m (r * k), UnivFilter4 I'.1 → matrixAux_436 (R := R) m I I' = 0 := by
    intro I hI I' hI'
    unfold matrixAux_436
    rw [if_neg hI, if_neg]
    rintro rfl
    exact hI hI'
  rw [Matrix.twoBlockTriangular_det _ (fun I => UnivFilter4 I.1) hz]
  have h1 : Matrix.toSquareBlockProp (matrixAux_436 (R := R) (r := r) (k := k) m)
      (fun I => UnivFilter4 I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold matrixAux_436
    rw [if_pos I.2]
    by_cases h : I = I'
    · subst h
      simp
    · rw [if_neg h, if_neg]
      intro ht
      exact h (Subtype.ext (Subtype.ext (UnivFilter4.eq I.2 I'.2 ht.symm)))
  have h2 : Matrix.toSquareBlockProp (matrixAux_436 (R := R) (r := r) (k := k) m)
      (fun I => ¬UnivFilter4 I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold matrixAux_436
    rw [if_neg I.2]
    by_cases h : I = I'
    · subst h
      simp
    · rw [if_neg h, if_neg fun h' => h (Subtype.ext h'.symm)]
  rw [h1, h2, Matrix.det_one, Matrix.det_one, mul_one]
/-- 根据条件分段定义 cardAux_113。 -/ private def cardAux_113 (m : ℕ) (I : CardCarrier_2 m (r * k)) : ℕ :=
  (if UnivFilter4 I.1 then m else 0) + I.1.card
/-- 用有限类型的基数定义 cardEquivFin。 -/ private def cardEquivFin (m : ℕ) (I : CardCarrier_2 m (r * k)) : ℕ :=
  (Fintype.equivFin (CardCarrier_2 m (r * k)) I : ℕ) + Fintype.card (CardCarrier_2 m (r * k)) * cardAux_113 m I
/-- 借助整数运算证明 cardEquivFin m I < cardEquivFin m I'。 -/ private theorem equivFinCardCarrierLt {m : ℕ} {I I' : CardCarrier_2 m (r * k)}
    (h : cardAux_113 m I < cardAux_113 m I') : cardEquivFin m I < cardEquivFin m I' := by
  have h1 := (Fintype.equivFin (CardCarrier_2 m (r * k)) I).2
  have h2 := Nat.mul_le_mul_left (Fintype.card (CardCarrier_2 m (r * k))) (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at h2
  unfold cardEquivFin
  omega
/-- 证明 cardAux_113 m I ≤ cardAux_113 m I'。 -/ private theorem cardBound_233 {m : ℕ} {I I' : CardCarrier_2 m (r * k)}
    (h : cardEquivFin m I < cardEquivFin m I') : cardAux_113 m I ≤ cardAux_113 m I' := not_lt.1 fun hc => absurd h (not_lt.2 (equivFinCardCarrierLt hc).le)
/-- 利用外延性证明Function.Injective的等式。 -/ private theorem injectiveAux_71 {m : ℕ} :
    Function.Injective (cardEquivFin (r := r) (k := k) m) := by
  have hN : ∀ I : CardCarrier_2 m (r * k), cardEquivFin m I % Fintype.card (CardCarrier_2 m (r * k)) =
      (Fintype.equivFin (CardCarrier_2 m (r * k)) I : ℕ) := fun I => by
    rw [cardEquivFin, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fintype.equivFin _ I).2]
  intro I I' h
  exact (Fintype.equivFin _).injective (Fin.ext (by rw [← hN, ← hN, h]))
/-- 给出 cardEquivFin m I 的上界。 -/ private theorem cardStrictBound_16 {m : ℕ} {I : CardCarrier_2 m (r * k)} (hI : ¬UnivFilter4 I.1) :
    cardEquivFin m I < Fintype.card (CardCarrier_2 m (r * k)) * m := by
  have h1 := (Fintype.equivFin (CardCarrier_2 m (r * k)) I).2
  have h2 : Fintype.card (CardCarrier_2 m (r * k)) * (I.1.card + 1) ≤ Fintype.card (CardCarrier_2 m (r * k)) * m := Nat.mul_le_mul_left _ I.2.2
  rw [mul_add, mul_one] at h2
  unfold cardEquivFin cardAux_113
  rw [if_neg hI, zero_add]
  omega
/-- 给出 Fintype.card (CardCarrier_2 m (r * k)) * m 的上界。 -/ private theorem cardBound_295 {m : ℕ} {I : CardCarrier_2 m (r * k)} (hI : UnivFilter4 I.1) :
    Fintype.card (CardCarrier_2 m (r * k)) * m ≤ cardEquivFin m I := by
  have h := Nat.mul_le_mul_left (Fintype.card (CardCarrier_2 m (r * k))) (Nat.le_add_right m I.1.card)
  unfold cardEquivFin cardAux_113
  rw [if_pos hI]
  omega
/-- 分情况证明 UnivFilter4 I'.1 等条件。 -/ private theorem cardBound_307 {m : ℕ} {I I' : CardCarrier_2 m (r * k)} (hI : UnivFilter4 I.1)
    (h : cardEquivFin m I < cardEquivFin m I') : UnivFilter4 I'.1 ∧ I.1.card ≤ I'.1.card := by
  have hl := cardBound_233 h
  unfold cardAux_113 at hl
  rw [if_pos hI] at hl
  by_cases hI' : UnivFilter4 I'.1
  · rw [if_pos hI'] at hl
    exact ⟨hI', by omega⟩
  · rw [if_neg hI'] at hl
    have := I'.2.2
    omega
/-- 改写后证明 I.1.card ≤ I'.1.card。 -/ private theorem cardBound_131 {m : ℕ} {I I' : CardCarrier_2 m (r * k)} (hI : ¬UnivFilter4 I.1)
    (hI' : ¬UnivFilter4 I'.1) (h : cardEquivFin m I < cardEquivFin m I') : I.1.card ≤ I'.1.card := by
  have hl := cardBound_233 h
  unfold cardAux_113 at hl
  rwa [if_neg hI, if_neg hI', zero_add, zero_add] at hl
/-- 分情况证明monomial的等式。 -/ private theorem monomialEq_9 (J a : Finset (Fin (r * k))) (x : ℤ) :
    monomial (finProdEquiv J) (if J = a then x else 0) = if J = a then monomial (finProdEquiv a) x else 0 := by
  split_ifs with h
  · rw [h]
  · exact map_zero _
/-- 根据条件分段定义 arithmeticAllDegreesForm_46。 -/ private def arithmeticAllDegreesForm_46 (I I₀ : Finset (Fin (r * k))) : Finset (Fin (r * k)) → ℤ :=
  fun J => (if J = I then 1 else 0) - (if J = I₀ then 1 else 0)
/-- 化简后得到mvPolyAux_114的等式。 -/ private theorem valueEqZero_406 {I I₀ : Finset (Fin (r * k))} (h : finProdEquiv I₀ = finProdEquiv I) :
    mvPolyAux_114 (arithmeticAllDegreesForm_46 I I₀) = 0 := by
  simp only [mvPolyAux_114, arithmeticAllDegreesForm_46, map_sub, sum_sub_distrib, monomialEq_9, sum_ite_eq', mem_univ, ite_true, h, sub_self]
/-- 化简后得到积的等式。 -/ private theorem phaseEq {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (I I₀ I' : Finset (Fin (r * k))) : mvPolyAux_106 s (arithmeticAllDegreesForm_46 I I₀) I' =
      phaseAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I - phaseAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I₀ := by
  simp only [mvPolyAux_106, arithmeticAllDegreesForm_46, Int.cast_sub, sub_mul, sum_sub_distrib]
  congr 1 <;> simp [apply_ite (Int.cast : ℤ → 𝓞 F)]
/-- 化简后得到积的等式。 -/ private theorem mvPolyEqPhase {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (I I' : Finset (Fin (r * k))) : mvPolyAux_106 s (fun J => if J = I then 1 else 0) I' =
      phaseAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I := by
  simp [mvPolyAux_106, apply_ite (Int.cast : ℤ → 𝓞 F)]
/-- 化简后得到 phaseAux x I I = 1。 -/ private theorem phaseEqOne_3 {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (I : Finset (Fin n)) : phaseAux x I I = 1 := by
  simp [phaseAux]
/-- 化简后得到 phaseAux x I J = 0。 -/ private theorem phaseEqZero {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    {I J : Finset (Fin n)} (h : ¬I ⊆ J) : phaseAux x I J = 0 := by
  simp [phaseAux, h]
/-- 根据条件分段定义 supportCoeff_20。 -/ private def supportCoeff_20 (P : MvPolynomial (Fin r) ℤ) : Finset (Fin (r * k)) → ℤ :=
  fun J => ∑ α ∈ P.support, if J = univFilter_14 α then P.coeff α else 0
/-- 改写后证明支撑的等式。 -/ private theorem supportCoeff_14 {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) : mvPolyAux_114 (supportCoeff_20 (k := k) P) = P := by
  simp only [mvPolyAux_114, supportCoeff_20, map_sum, monomialEq_9]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  conv_rhs => rw [← support_sum_monomial_coeff P]
  exact sum_congr rfl fun α hα => by rw [univFilter_13 (hP α hα)]
/-- 分情况证明 ExpCard ℓ (supportCoeff_20 (k := k) P) B。 -/ private theorem supportCoeff_18 {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) {ℓ B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B) : ExpCard ℓ (supportCoeff_20 (k := k) P) B := by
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
  · have hvalAux : supportCoeff_20 (k := k) P J = 0 := sum_eq_zero fun α hα => ite_eq_right fun h' => h ⟨α, hα, h'⟩
    rw [hvalAux, Int.cast_zero, abs_zero, zero_mul]
    exact hB
/-- 用归纳法证明 constantCoeff (mvPolyAux_25 s P) = aeval s P。 -/ private theorem constantCoeffEqAeval {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (P : MvPolynomial (Fin r) ℤ) : constantCoeff (mvPolyAux_25 s P) = aeval s P := by
  unfold mvPolyAux_25
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp]; simp
section SubgroupCoreConditionCondition
variable {F : Type} [Field F]
/-- 化简后得到和式的等式。 -/ private theorem phaseEqCardCarrier {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : CardCarrier_2 m (r * k)} (hI : UnivFilter4 I.1) : phaseAux_6 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixAux_436 m) I c =
      ∑ I' : CardCarrier_2 m (r * k), if finProdEquiv I'.1 = finProdEquiv I.1 then mvPolyAux_106 s c I'.1 else 0 := by
  unfold phaseAux_6 matrixAux_436
  simp only [hI, ite_true, ite_mul, one_mul, zero_mul]
  rfl
/-- 改写后证明系数的等式。 -/ private theorem finProdFinEquivEqAeval {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : CardCarrier_2 m (r * k)} (hI : UnivFilter4 I.1) : phaseAux_6 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixAux_436 m) I c =
      (mvPolyAux_25 s (mvPolyAux_114 c)).coeff (finProdEquiv I.1) := by
  rw [phaseEqCardCarrier s c hI, mvPolyEqMonom, coeff_sum]
  simp only [coeff_monomial]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun I' : Finset (Fin (r * k)) => 1 ≤ I'.card ∧ I'.card < m)]
  have hz : ∑ I' : {I' : Finset (Fin (r * k)) // ¬(1 ≤ I'.card ∧ I'.card < m)},
      (if finProdEquiv I'.1 = finProdEquiv I.1 then mvPolyAux_106 s c I'.1 else 0) = 0 := by
    refine sum_eq_zero fun I' _ => if_neg fun h => I'.2 ?_
    have h1 := degreeEqCard (k := k) I'.1
    rw [h, degreeEqCard] at h1
    rw [← h1]
    exact I.2
  rw [hz, add_zero]
/-- 化简后得到左端表达式等于 mvPolyAux_106 s c I.1。 -/ private theorem finProdFinEquivEq_3 {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : CardCarrier_2 m (r * k)} (hI : ¬UnivFilter4 I.1) : phaseAux_6 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixAux_436 m) I c =
      mvPolyAux_106 s c I.1 := by
  unfold phaseAux_6 matrixAux_436
  simp only [hI, ite_false, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl
/-- 分情况证明积的等式。 -/ private theorem phaseEq_5 {m : ℕ} (s : Fin r → 𝓞 F) {I I' : CardCarrier_2 m (r * k)}
    (hI : UnivFilter4 I.1) (hI' : UnivFilter4 I'.1) (hc : I.1.card ≤ I'.1.card) :
    phaseAux_6 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixAux_436 m) I'
      (fun J => if J = I.1 then 1 else 0) = if I' = I then 1 else 0 := by
  rw [phaseEqCardCarrier s _ hI', sum_eq_single I]
  · simp only [mvPolyEqPhase, phaseEqOne_3]
    by_cases h : I' = I
    · rw [if_pos h, if_pos (congrArg (fun I : CardCarrier_2 m (r * k) => finProdEquiv I.1) h).symm]
    · rw [if_neg h, if_neg]
      intro ht
      exact h (Subtype.ext (UnivFilter4.eq hI' hI ht.symm))
  · intro b _ hb
    by_cases ht : finProdEquiv b.1 = finProdEquiv I'.1
    swap
    · rw [if_neg ht]
    rw [if_pos ht, mvPolyEqPhase, phaseEqZero]
    intro hs
    have h1 := degreeEqCard (k := k) b.1
    rw [ht, degreeEqCard] at h1
    exact hb (Subtype.ext (eq_of_subset_of_card_le hs (hc.trans h1.le)))
  · intro h
    exact absurd (mem_univ I) h
end SubgroupCoreConditionCondition
/-- 用反证法证明条件 NumFieldFinProdFinEquivCond。 -/ theorem hkConstantCoeff : NumFieldFinProdFinEquivCond := by
  intro F _ _ r m k s ℓ H T hm hmkAux hflatA
  refine ⟨{
    g := matrixAux_436 m
    unit := by rw [matrixAux_899]; exact isUnit_one
    adapted := ?_
    rank := cardEquivFin m
    rank_inj := injectiveAux_71
    cut := Fintype.card (CardCarrier_2 m (r * k)) * m
    shift := ?_
    flat := ?_ }⟩
  · intro I I' h
    unfold matrixAux_436 at h
    by_cases hI : UnivFilter4 I.1
    · rw [if_pos hI] at h
      by_cases ht : finProdEquiv I'.1 = finProdEquiv I.1
      · rw [← degreeEqCard (k := k) I'.1, ht, degreeEqCard]
      · exact absurd (if_neg ht) h
    · rw [if_neg hI] at h
      by_cases he : I' = I
      · rw [he]
      · exact absurd (if_neg he) h
  · intro I
    by_cases hI : UnivFilter4 I.1
    · refine ⟨fun J => if J = I.1 then 1 else 0, fun h => absurd h (not_lt.2 (cardBound_295 hI)), ?_, ?_, ?_⟩
      · rw [phaseEq_5 s hI hI le_rfl, if_pos rfl]
      · intro I' hlt
        obtain ⟨hI', hc⟩ := cardBound_307 hI hlt
        rw [phaseEq_5 s hI hI' hc, if_neg]
        rintro rfl
        exact lt_irrefl _ hlt
      · intro J
        dsimp only
        by_cases hJA : J = I.1
        · rw [if_pos hJA, if_pos (congrArg Finset.card hJA)]
          simp
        · rw [if_neg hJA, abs_zero]
          split_ifs <;> norm_num
    · have place30 : finProdEquiv (univFilter_14 (k := k) (finProdEquiv I.1)) = finProdEquiv I.1 := univFilter_13 (kBound_21 hmkAux I)
      have hNeA : I.1 ≠ univFilter_14 (finProdEquiv I.1) := fun h => hI h.symm
      have hcard : (univFilter_14 (k := k) (finProdEquiv I.1)).card = I.1.card := by
        rw [← degreeEqCard, place30, degreeEqCard]
      have hUnivFilterEqBy : UnivFilter4 (univFilter_14 (k := k) (finProdEquiv I.1)) := by
        unfold UnivFilter4
        rw [place30]
      have hvalAux : valueAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1)
          (arithmeticAllDegreesForm_46 I.1 (univFilter_14 (finProdEquiv I.1))) = 0 := by
        rw [valueEqAeval_2, valueEqZero_406 place30, map_zero]
      refine ⟨arithmeticAllDegreesForm_46 I.1 (univFilter_14 (finProdEquiv I.1)), fun _ => hvalAux, ?_, ?_, ?_⟩
      · rw [finProdFinEquivEq_3 s _ hI, phaseEq, phaseEqOne_3, phaseEqZero _ (fun hs => hNeA (eq_of_subset_of_card_le hs hcard.le)), sub_zero]
      · intro I' hlt
        by_cases hI' : UnivFilter4 I'.1
        · rw [finProdFinEquivEqAeval s _ hI', valueEqZero_406 place30]
          simp [mvPolyAux_25]
        · have hc := cardBound_131 hI hI' hlt
          rw [finProdFinEquivEq_3 s _ hI', phaseEq, phaseEqZero, phaseEqZero, sub_zero]
          · intro hs
            exact hI' ((eq_of_subset_of_card_le hs (hcard.le.trans hc)) ▸ hUnivFilterEqBy)
          · intro hs
            have : I' = I := Subtype.ext (eq_of_subset_of_card_le hs hc)
            subst this
            exact lt_irrefl _ hlt
      · intro J
        by_cases h1 : J = I.1
        · subst h1
          rw [arithmeticAllDegreesForm_46, if_pos rfl, if_neg hNeA, if_pos rfl]
          norm_num
        · by_cases h2 : J = univFilter_14 (finProdEquiv I.1)
          · subst h2
            rw [arithmeticAllDegreesForm_46, if_neg h1, if_pos rfl, if_pos hcard]
            norm_num
          · rw [arithmeticAllDegreesForm_46, if_neg h1, if_neg h2, sub_self, abs_zero]
            split_ifs <;> norm_num
  · intro x hx
    obtain ⟨P, hP, hle⟩ := hflatA x hx
    have coneAux_46 : ∀ α ∈ P.support, ∀ i, α i ≤ k := fun α hα i => degreeOf_le_iff.1 (hle.1 i) α hα
    have hdiag := supportCoeff_14 coneAux_46
    have hB : 0 ≤ Real.exp T * house (x : F) + Real.exp H := (add_nonneg) (mul_nonneg (Real.exp_pos _).le (house_nonneg _)) (Real.exp_pos _).le
    refine ⟨supportCoeff_20 P, ?_, ?_, supportCoeff_18 coneAux_46 hB hle.2⟩
    · rw [valueEqAeval_2, hdiag, ← constantCoeffEqAeval, constantCoeff_eq, hP 0 (by rw [(Finsupp.degree_eq_zero_iff 0).2 rfl]; exact hm), coeff_zero_C]
    · intro I hCutEqMin
      have hI : UnivFilter4 I.1 := by
        by_contra h
        exact absurd hCutEqMin (not_le.2 (cardStrictBound_16 h))
      rw [finProdFinEquivEqAeval s _ hI, hdiag, hP _ (by rw [degreeEqCard]; exact I.2.2), coeff_C, if_neg]
      intro h
      have h2 := degreeEqCard (k := k) I.1
      rw [← h, (Finsupp.degree_eq_zero_iff 0).2 rfl] at h2
      have := I.2.1
      omega
/-- 由 hkConstantCoeff 推出 NumFieldFinProdFinEquivCond。 -/ theorem germAux_2 : NumFieldFinProdFinEquivCond := hkConstantCoeff
end Arithmetic.AllDegreesForm
end
end

section -- P.M60125
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData}
/-- 求出 |((x ^ i : ℚ) : ℝ)| 的等价表达式。 -/ theorem expLog_9 {x : ℚ} (hx : x ≠ 0) (i : ℤ) :
    |((x ^ i : ℚ) : ℝ)| = Real.exp (i * Real.log |(x : ℝ)|) := by
  rw [← Real.log_zpow, Real.exp_log (zpow_pos (by positivity) i), Rat.cast_zpow, abs_zpow]
/-- 根据条件分段定义 matrixAux_626。 -/ def matrixAux_626 (x : ℚ) (r : ℕ) (a : ℝ) (N : ℚ) : Matrix (Fin (2 * r + 1)) Unit ℚ :=
  .of fun i _ => if ((i : ℕ) : ℤ) - r = max ⌈a⌉ (-r) then N * x ^ (-(((i : ℕ) : ℤ) - r)) else 0
/-- 分情况证明关于对数的断言。 -/ theorem matrixExp_2 {x : ℚ} (hx : 1 ≤ |x|) (r : ℕ) (a : ℝ) {N : ℚ} (hN : 0 < N) :
    StepLog2 (matrixAux_626 x r a N) (Real.exp (Real.log N - a * Real.log |(x : ℝ)|)) := fun i _ => by
  have hx' : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [matrixAux_626, Matrix.of_apply]
  split_ifs with h
  · rw [Rat.cast_mul, abs_mul, expLog_9 (abs_pos.1 (one_pos.trans_le hx)), abs_of_pos hN', sub_eq_add_neg (Real.log N), Real.exp_add, Real.exp_log hN', ← neg_mul]
    gcongr
    · exact Real.log_nonneg hx'
    · rw [h, Int.cast_neg, neg_le_neg_iff]
      exact (Int.le_ceil a).trans (Int.cast_le.2 (le_max_left _ _))
  · simpa using (Real.exp_pos _).le
/-- 分情况证明关于NullH的断言。 -/ theorem nullCondMatrix_4 {z : A.M.F} {r : ℕ} (hz : BinFm.IntStep z r) {x : ℚ} (hx : x ≠ 0) (a : ℝ) (N : ℚ)
    {S : A.M.Sub Unit} (hS : S ≤ z.step a) : NullH (matrixAux_626 x r a N) S (N • 1) (sub37 z r) (mat110 x r) := fun w hw => by
  have col : ∀ i, arAct A.M.W (matrixAux_626 x r a N) w i = matrixAux_626 x r a N i () • w () := fun i => by simp [arEqSum]
  constructor
  · refine AnalyticKronecker.iffEquiv.2 fun i => ?_
    rw [col, matrixAux_626, Matrix.of_apply]
    split_ifs with h
    · have le : z.step a ≤ z.step (((i : ℕ) : ℝ) - r) := by
        have e : ((i : ℕ) : ℝ) - r = (max ⌈a⌉ (-r) : ℤ) := by exact_mod_cast h
        rcases max_choice ⌈a⌉ (-r) with h' | h' <;> rw [e, h']
        · exact (hz.1 a).le
        · exact_mod_cast hz.2.1.ge.trans' le_top
      exact Submodule.smul_mem _ _ (le (hS hw))
    · rw [zero_smul]
      exact Submodule.zero_mem _
  · rcases le_or_gt a r with h | h
    · have h' : ⌈a⌉ ≤ r := Int.ceil_le.2 (by exact_mod_cast h)
      let j : Fin (2 * r + 1) := ⟨(max ⌈a⌉ (-r) + r).toNat, by omega⟩
      have hj : ((j : ℕ) : ℤ) - r = max ⌈a⌉ (-r) := by simp only [j]; omega
      funext u
      rw [actE, arEqEval, arEqSum, Finset.sum_eq_single j (fun i _ hi => ?_) (by simp), col, smul_smul, matrixAux_626,
        Matrix.of_apply, ite_eq_left hj, mat110, mul_left_comm, ← zpow_add₀ hx, add_neg_cancel, zpow_zero, mul_one]
      · rfl
      · rw [col, matrixAux_626, Matrix.of_apply, ite_eq_right fun e => hi (Fin.ext (by omega)), zero_smul, smul_zero]
    · rw [AnalyticKronecker.subIff3.1 ((hz.exComputableCase.high a h).le (hS hw)), map_zero, map_zero, map_zero]
variable {lam r : ℕ → ℕ} {c : ℕ} {z : ℕ → A.M.F} {x : ℕ → ℚ} {ξ : ℝ}
/-- 证明 σ.FilterCond_3 fun J => 2 * r J + 1。 -/
theorem filterCondGtAdd (hl : σ.FilterCond_3 lam) (hr : ∀ J, r J ≤ c * lam J) : σ.FilterCond_3 fun J => 2 * r J + 1 :=
  (((hl.algMapA6 c).mono hr).algMapA6 2).add σ.filterCondGtOne
/-- 构造满足指数函数条件的 C。 -/ theorem existsFilterExp_2 (hr : ∀ J, r J ≤ c * lam J) (h₁ : ∀ J, 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ C : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (mat110 (x J) (r J)) (Real.exp (C * σ.u J)) := by
  refine ⟨c * (ξ + 1), ?_⟩
  filter_upwards [hx.eventually_le_const (lt_add_one ξ), σ.atTopA] with J hJA hu k i
  have log : 0 ≤ Real.log |(x J : ℝ)| := Real.log_nonneg (by exact_mod_cast h₁ J)
  have le : ((((i : ℕ) : ℤ) - r J : ℤ) : ℝ) ≤ c * lam J := by
    have := i.2
    have := hr J
    exact_mod_cast (by omega : ((i : ℕ) : ℤ) - r J ≤ (c * lam J : ℕ))
  rw [mat110, expLog_9 (abs_pos.1 (one_pos.trans_le (h₁ J))), Real.exp_le_exp]
  rw [div_le_iff₀ hu] at hJA
  refine (mul_le_mul_of_nonneg_right le log).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hJA c.cast_nonneg
/-- 将 ellipticAffinePoints、fin 等组织成一组数据。 -/
structure LamFilterCondFinOneLeData (σ : UltrafilterFilterAtTopExpNonnegData) (lam : ℕ → ℕ) (c : ℕ) (z : ℕ → A.M.F) (r : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ) : Prop where
  ellipticAffinePoints : σ.FilterCond_3 lam
  fin : ∀ J, A.IsFinGenerated (z J)
  int : ∀ J, BinFm.IntStep (z J) (r J)
  range : ∀ J, r J ≤ c * lam J
  one_le : ∀ J, 1 ≤ |x J|
  lim : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)
namespace LamFilterCondFinOneLeData
variable (h : LamFilterCondFinOneLeData σ lam c z r x ξ)
/-- 给出 sub69 的逐点定义。 -/ def sub69 : SubMatrixWordWordData A σ :=
  ⟨fun J => 2 * r J + 1, fun J => sub37 (z J) (r J), fun J => mat110 (x J) (r J),
    fun J => rootSub (h.fin J) _, filterCondGtAdd h.ellipticAffinePoints h.range, existsFilterExp_2 h.range h.one_le h.lim⟩
/-- 给出 mvPPoly2 (ξ * b) (midFldGt S hS) 的上界。 -/ theorem mulBoundAux_81 (b : ℝ) {S : ℕ → A.M.Sub Unit} (hS : ∀ J, A.StepGen (S J))
    (le : ∀ J, S J ≤ (z J).step (b * lam J)) : mvPPoly2 (ξ * b) (midFldGt S hS) ≤ h.sub69 := by
  refine belowIff_8.2 ⟨fun J => matrixAux_626 (x J) (r J) (b * lam J) (expAux_19 (σ.u J) (ξ * b)), fun ε hε => ?_,
    .of_forall fun J => nullCondMatrix_4 (h.int J) (abs_pos.1 (one_pos.trans_le (h.one_le J))) _ _ (le J)⟩
  have lim := (σ.tendstoGtLog_10 (ξ * b)).sub (h.lim.const_mul b)
  rw [mul_comm b ξ, sub_self] at lim
  filter_upwards [lim.eventually_le_const hε, σ.atTopA] with J hJA hu k i
  refine (matrixExp_2 (h.one_le J) _ _ (valuePos_42 _ _) k i).trans (Real.exp_le_exp.2 ?_)
  rwa [← mul_div_assoc, ← sub_div, div_le_iff₀ hu, ← mul_assoc] at hJA
/-- 改写后证明 mvPPoly2 (ξ * -c) o ≤ h.sub69。 -/ theorem mulBoundAux_185 : mvPPoly2 (ξ * -c) o ≤ h.sub69 :=
  h.mulBoundAux_81 (-c) _ fun J => ((h.int J).exComputableCase.low _ (by
    rw [neg_mul, neg_le_neg_iff]
    exact_mod_cast h.range J)).ge
/-- 化简后得到条件 h.sub69.WordCond。 -/ theorem mulNegMulBound : h.sub69.WordCond := ⟨ξ * c, by simpa only [mul_neg] using h.mulBoundAux_185⟩
/-- 利用单调性证明 R.C.toLatSys.logIdx (R.U h.sub69) ≤ μ。 -/ theorem intLeEvalNe {d : ArakDeg A} (R : (liEqInl d σ).Real) {μ : ℝ}
    (hμ : Tendsto (fun J => (z J).mom1 * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 μ)) : R.C.toLatSys.logIdx (R.U h.sub69) ≤ μ := by
  obtain ⟨C, hC, sections2⟩ := d.oneLeLog4
  have err : Tendsto (fun J => C * (r J : ℝ) ^ 2 * Real.log (2 * r J) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine ((h.ellipticAffinePoints.algMapA6 c).mono h.range).tendstoGt_6 (C := C) (.of_forall fun J => le_of_eq ?_)
    rw [show C * (r J : ℝ) ^ 2 * Real.log (2 * r J) = C * (r J * lamBinEnt (r J)) by rw [lamBinEnt]; ring]
    exact abs_of_nonneg (mul_nonneg hC (mul_nonneg (r J).cast_nonneg (valNonneg22 _)))
  refine le_of_tendsto_of_tendsto (h.mulNegMulBound.U R).2.2 (add_zero μ ▸ hμ.add err) ?_
  filter_upwards [σ.atTopA] with J hu
  rw [← add_div]
  gcongr
  exact sections2 _ _ _ (h.fin J) (h.int J) (h.one_le J)
end LamFilterCondFinOneLeData
end SubMatrixWordWordData
end APF
end
end

section -- P.M31322
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {d : ArakDeg A} (R : (liEqInl d σ).Real)
  {𝔏 : Type} [CRL 𝔏] (𝔘 : CRL.UFProd σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
/-- 证明 totalRank (A.M.Sub Unit) ≤ 1。 -/ theorem rangeLeAdd (A : AGG) (_J : ℕ) : totalRank (A.M.Sub Unit) ≤ 1 := A.mass.le
/-- 给出 idlInc 的逐点定义。 -/ def idlInc (lam : ℕ → ℕ) (y : ℕ → A.M.F) : L2F 𝔏 :=
  (𝔘.filterEqLim 1 (rangeLeAdd A)).choose fun J => (lam J : ℝ≥0)⁻¹ • y J
/-- 将 tendstoGtHyperfilter、le组织成一组数据。 -/ structure SignVec (σ : UltrafilterFilterAtTopExpNonnegData) (lam : ℕ → ℕ) : Prop where
  tendstoGtHyperfilter : Tendsto lam σ.𝒰 atTop
  le : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (lam J : ℝ) ^ 3 ≤ c * σ.u J
variable {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}
/-- 证明 lam J 非零。 -/ theorem SignVec.lamNeZero (hl : SignVec σ lam) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lam J ≠ 0 := hl.tendstoGtHyperfilter.eventually_ne_atTop 0
/-- 改写后证明极化配对的归属条件。 -/ private theorem matrixEq_209 (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) :
    cPair (idlInc 𝔘 lam y) (idlInc 𝔘 lam z) = ultralimit σ.𝒰 (fun J => cPair ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)) ∧
      (𝔘.filterEqLim 1 (rangeLeAdd A)).choose (fun J => (APF.RMA.box ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J))) =
        (APF.RMA.box (idlInc 𝔘 lam y) (idlInc 𝔘 lam z)) ∧ ∀ a, (idlInc 𝔘 lam y).step a = ⨅ b ∈ Set.Iio a, 𝔘.cls fun J => ((lam J : ℝ≥0)⁻¹ • y J).step b :=
  (𝔘.filterEqLim 1 (rangeLeAdd A)).choose_spec _ _ fun ε hε => ⟨c, .of_forall fun J => by
    rw [L2F.LowS.lamE2 (hy.exComputableCase J), L2F.LowS.lamE2 (hz.exComputableCase J), dist_self, dist_self]
    exact ⟨hε.le, hε.le⟩⟩
/-- 改写后证明下确界的归属条件。 -/ theorem idealEqIio (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (β : ℝ) :
    (idlInc 𝔘 lam y).step β = ⨅ b ∈ Set.Iio β, 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [(matrixEq_209 𝔘 hy hy).2.2]
  exact iInf_congr fun b => iInf_congr fun _ =>
    𝔘.clsE (hl.lamNeZero.mono fun J hJA => L2F.stepEq_33 hJA _ _)
/-- 逐步推得积的比较关系。 -/ theorem idealInclusionLeCls (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) {b β : ℝ} (h : b < β) :
    (idlInc 𝔘 lam y).step β ≤ 𝔘.cls fun J => (y J).step (b * lam J) := (idealEqIio 𝔘 hl hy β).le.trans (iInf₂_le b h)
/-- 给出 (𝔘.cls fun J => (y J).step (β * lam J)) 的上界。 -/ theorem clsLeIdealInclusion (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (β : ℝ) :
    (𝔘.cls fun J => (y J).step (β * lam J)) ≤ (idlInc 𝔘 lam y).step β := by
  rw [idealEqIio 𝔘 hl hy]
  exact le_iInf₂ fun _ hb => OrderHomClass.mono 𝔘.cls fun J =>
    (y J).anti (mul_le_mul_of_nonneg_right (le_of_lt hb) (lam J).cast_nonneg)
/-- 逐步推得 (idlInc 𝔘 lam y).LowS c。 -/ theorem idealInclusionLam (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) : (idlInc 𝔘 lam y).LowS c where
  low a ha := by
    refine top_le_iff.1 (𝔘.idealIncEqTop.ge.trans (le_trans (𝔘.clsE ?_).le (clsLeIdealInclusion 𝔘 hl hy a)))
    filter_upwards [hl.lamNeZero] with J hJA
    rw [← L2F.stepEq_33 hJA, (hy.exComputableCase J).low a ha, Pi.top_apply]
  high a ha := by
    obtain ⟨b, h₁, h₂⟩ := exists_between ha
    refine le_bot_iff.1 ((idealInclusionLeCls 𝔘 hl hy h₂).trans ((𝔘.clsE ?_).trans 𝔘.clsEqBot).le)
    filter_upwards [hl.lamNeZero] with J hJA
    rw [← L2F.stepEq_33 hJA, (hy.exComputableCase J).high b h₁, Pi.bot_apply]
/-- 逐步推得极限的等式。 -/ theorem tendstoGtMatrix_4 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) :
    Tendsto (fun J => cPair (y J) (z J) / (lam J : ℝ) ^ 2) σ.𝒰 (𝓝 (cPair (idlInc 𝔘 lam y) (idlInc 𝔘 lam z))) := by
  have bound : ∀ J, |cPair ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)| ≤ c * c := fun J =>
    (matLeMul _ _).trans (mul_le_mul ((hy.exComputableCase J).filterLeB c.cast_nonneg (rangeLeAdd A J))
      ((hz.exComputableCase J).filterLeB c.cast_nonneg (rangeLeAdd A J)) (valNN _) c.cast_nonneg)
  rw [(matrixEq_209 𝔘 hy hz).1]
  refine (tendstoTendstoGt σ.𝒰 (.of_forall bound)).congr' (hl.lamNeZero.mono fun J _ => ?_)
  simp only [mat9, NNReal.coe_inv, NNReal.coe_natCast]
  ring
/-- 逐点验证左端表达式等于 L2F.const 1。 -/
private theorem idealInclusionEqConst (hl : SignVec σ lam) : (idlInc 𝔘 lam fun J => (L2F.const (lam J) : A.M.F)) = L2F.const 1 := by
  have hy := SmSmH2.const A lam
  refine L2F.ext (funext fun β => ?_)
  rcases le_or_gt β 1 with h | h
  · rw [L2F.constEqTop2 h]
    refine top_le_iff.1 (𝔘.idealIncEqTop.ge.trans (le_trans (congrArg _ (funext fun J => ?_)).ge (clsLeIdealInclusion 𝔘 hl hy β)))
    exact L2F.constEqTop2 (mul_le_of_le_one_left (lam J).cast_nonneg h)
  · rw [L2F.constEqBot3 h, (idealInclusionLam 𝔘 hl hy).high β (by simpa using h)]
/-- 清除分母后证明极限的等式。 -/ theorem tendstoGtLam_10 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) :
    Tendsto (fun J => (y J).mom1 / lam J) σ.𝒰 (𝓝 (idlInc 𝔘 lam y).mom1) := by
  have lim := tendstoGtMatrix_4 𝔘 hl ((SmSmH2.const A lam).lam2 (Nat.le_add_left 1 c)) (hy.lam2 (Nat.le_add_right c 1))
  rw [idealInclusionEqConst 𝔘 hl, L2F.matEqMul, one_mul] at lim
  refine lim.congr' (hl.lamNeZero.mono fun J hJA => ?_)
  simp only [L2F.matEqMul]
  field_simp
/-- 改写后证明idlInc的等式。 -/ theorem idealInclusionEq_7 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) :
    idlInc 𝔘 lam (fun J => (APF.RMA.box (y J) (z J))) = (APF.RMA.box (idlInc 𝔘 lam y) (idlInc 𝔘 lam z)) := by
  have _ := hl
  rw [← (matrixEq_209 𝔘 hy hz).2.1, idlInc]
  simp only [boxE]
/-- 改写后证明极限的等式。 -/ theorem tendstoGtDist_4 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) (ξ : ℝ≥0) :
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) σ.𝒰 (𝓝 (dist (ξ • idlInc 𝔘 lam y) (idlInc 𝔘 lam z))) := by
  have expand : ∀ {L : Type} [CRL L] (a b : L2F L), dist (ξ • a) b ^ 2 = ξ ^ 2 * cPair a a + cPair b b - 2 * ξ * cPair a b :=
    fun a b => by rw [intIoi, val3, mat4, matEqPow, matEqPow]; ring
  have lim := ((((tendstoGtMatrix_4 𝔘 hl hy hy).const_mul ((ξ : ℝ) ^ 2)).add (tendstoGtMatrix_4 𝔘 hl hz hz)).sub
    ((tendstoGtMatrix_4 𝔘 hl hy hz).const_mul (2 * (ξ : ℝ)))).sqrt
  rw [← expand, Real.sqrt_sq dist_nonneg] at lim
  refine lim.congr fun J => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (lam J).cast_nonneg), div_pow, expand]
  congr 1
  ring
/-- 逐点验证左端表达式等于 γ₀ ((idlInc 𝔘 lam y).step β)。 -/ theorem idealInclusionEq_18 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (g : ℕ → renamingGroup MAI) {γ₀ : 𝔏 → 𝔏}
    (h : ∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) (β : ℝ) :
    (idlInc 𝔘 lam fun J => A.toGsGeo.actFil (g J) (y J)).step β = γ₀ ((idlInc 𝔘 lam y).step β) := by
  obtain ⟨γ, hγ, evalBd⟩ := 𝔘.injEqIsPushout 𝔘 (fun J => (A.act.hom (g J)).app Unit) 1 (.of_forall fun J =>
    ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by simp only [FMS.subCardEq, A.rank_act, one_mul, le_refl]⟩)
  obtain rfl : γ₀ = γ := funext fun S => by
    obtain ⟨S, rfl⟩ := 𝔘.surj S
    rw [h, hγ]
  have anti : Antitone fun b : Set.Iio β => 𝔘.cls fun J => (y J).step (b * lam J) := fun _ _ hb =>
    OrderHomClass.mono 𝔘.cls fun J => (y J).anti (mul_le_mul_of_nonneg_right hb (lam J).cast_nonneg)
  rw [idealEqIio 𝔘 hl hy, idealEqIio 𝔘 hl (hy.valStrictBd g), iInf_subtype', iInf_subtype', CRL.directedSupEq γ.mono evalBd anti.directed_ge]
  exact iInf_congr fun b => (hγ _).symm
/-- 证明 A.SmSmH2 lam c y。 -/ theorem lamAux_36 {r : ℕ → ℕ} (hy : ∀ J, A.IsFinGenerated (y J) ∧ BinFm.IntStep (y J) (r J) ∧ r J ≤ c * lam J) :
    A.SmSmH2 lam c y := fun J => ⟨(hy J).1, (hy J).2.1.lam2 (hy J).2.2⟩
/-- 清除分母后证明对数的等式。 -/ theorem tendstoGtLog_13 (hl : SignVec σ lam) (hz : A.SmSmH2 lam c z) {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => (z J).mom1 * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 (ξ • idlInc 𝔘 lam z).mom1) := by
  rw [L2F.mul2]
  refine (hx.mul (tendstoGtLam_10 𝔘 hl hz)).congr' (hl.lamNeZero.mono fun J hJA => ?_)
  field_simp
/-- 选取 l 使 l.WordCond。 -/ theorem exWittTruncate (hl : SignVec σ lam) {r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hz : ∀ J, A.IsFinGenerated (z J) ∧ BinFm.IntStep (z J) (r J) ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ l : SubMatrixWordWordData A σ, l.WordCond ∧ R.U l = ((surjIffVal R 𝔘).realizeFiltration (ξ • idlInc 𝔘 lam z)).pt.1 ∧ ∀ J U, A.StepGen U →
        d.suppGtLog (l.S J) (l.t J) U = d.suppGtLog (sub37 (z J) (r J)) (mat110 (x J) (r J)) U := by
  have T : LamFilterCondFinOneLeData σ lam c z r x ξ := ⟨hl.le, fun J => (hz J).1, fun J => (hz J).2.1, fun J => (hz J).2.2.1, fun J => (hz J).2.2.2, hx⟩
  have hs : A.SmSmH2 lam c z := lamAux_36 fun J => ⟨T.fin J, T.int J, T.range J⟩
  refine ⟨T.sub69, T.mulNegMulBound, ?_, fun _ _ _ => rfl⟩
  have mem := (T.mulNegMulBound.U R).1
  have subAux_140 := fun S => ((surjIffVal R 𝔘).pure S).1
  have low : ∀ b b', b' < b → R.C.scale (-(ξ * b')) ((surjIffVal R 𝔘).realize ((idlInc 𝔘 lam z).step b)) ≤ R.U T.sub69 := fun b b' hb => by
    have word := fun J => (T.fin J).2 (b' * lam J)
    refine ((CSys.monotoneA _ (subAux_140 _) (subAux_140 _)).2 ((surjIffVal R 𝔘).realize.mono (idealInclusionLeCls 𝔘 hl hs hb))).trans ?_
    rw [grpOverEq_16 R 𝔘 _ word]
    exact (R.hEq6 _ _).ge.trans (R.mono (T.mulBoundAux_81 b' word fun _ => le_rfl))
  have le : ((surjIffVal R 𝔘).realizeFiltration (ξ • idlInc 𝔘 lam z)).pt.1 ≤ R.U T.sub69 := by
    refine (surjIffVal R 𝔘).grpOverBound_3 ((idealInclusionLam 𝔘 hl hs).smul ξ) mem fun β => ?_
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [RMA.valEqZero3, L2F.stepEqBot]
      split_ifs with hβ
      · have := low (-c) (-c - 1) (sub_one_lt _)
        rw [(idealInclusionLam 𝔘 hl hs).low _ le_rfl] at this
        exact (CSys.subNonnegLe (by simpa using hβ) (subAux_140 _)).trans this
      · rw [GeoPlace.subEqBot, CSys.subEqBot4]
        exact bot_le
    · have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
      refine CSys.aLeN mem fun ε hε => ?_
      have := low (β / ξ) ((β - ε) / ξ) (by gcongr; linarith)
      rw [mul_div_cancel₀ _ pos.ne'] at this
      rw [L2F.stepBd hξ, show -β = -ε + -(β - ε) by ring, CSys.singleEqMul _ _ (subAux_140 _)]
      exact (CSys.monotoneA _ (R.C.scaleC _ _ (subAux_140 _)) (R.mem _)).2 this
  refine (CSys.aEqB_25 ((surjIffVal R 𝔘).realizeFiltration _).pt.2 mem le ?_).symm
  exact (T.intLeEvalNe R (tendstoGtLog_13 𝔘 hl hs hx)).trans ((surjIffVal R 𝔘).intE8 _).ge
/-- 利用单调性证明极限的等式。 -/ theorem tendstoGt_30 {l : SubMatrixWordWordData A σ} (h : l.WordCond) (U : ℕ → A.M.Sub Unit) (hU : ∀ J, A.StepGen (U J)) :
    Tendsto (fun J => d.suppGtLog (l.S J) (l.t J) (U J) / σ.u J) σ.𝒰 (𝓝 (R.C.limTop2 (R.U (midFldGt U hU)) (R.U l))) := by
  obtain ⟨mem, ⟨φ₀, hφ₀⟩, intE⟩ := h.U R
  obtain ⟨pure, rk⟩ := tendstoGt_14 R U hU
  obtain ⟨C, hC⟩ := l.norm
  obtain ⟨φ, h₀, h₁, h₂⟩ : ∃ φ, 0 ≤ φ ∧ φ₀ ≤ φ ∧ C ≤ φ := ⟨max 0 (max φ₀ C), by simp, by simp, by simp⟩
  have value := (CSys.comapNeEqInt2 pure mem φ).2
  rw [← CSys.comapNeE pure mem (CSys.BddDegA.mono hφ₀ h₁).2, CSys.nId, mul_comm] at value
  have lim := (intE.sub (tendstoGtMatrix_13 R h hU φ)).add (rk.mul (σ.tendstoGtLog_10 φ))
  have err := (((UltrafilterFilterAtTopExpNonnegData.FilterCond_3.algMapA6 l.rank 2).add σ.filterCondGtOne).tendstoGtMul).const_mul 3
  rw [mul_zero] at err
  rw [value]
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err)
  filter_upwards [hC, h.subEqTop_9, σ.atTopA] with J hJA top hu
  have norm : StepLog2 (l.t J) (expAux_19 (σ.u J) φ) := fun k i => (hJA k i).trans <| by
    rw [expAux_19, ite_eq_left h₀, Rat.cast_intCast]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h₂ hu.le)).trans (Int.le_ceil _)
  have hWordEq := d.matLeCard2 (l.word J) top (hU J) (valuePos_42 (σ.u J) φ) norm
  rw [Fintype.card_fin] at hWordEq
  rw [Real.dist_eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, ← sub_div, abs_div, abs_of_pos hu, abs_sub_comm]
  gcongr
section Sum
variable {v : GeoPlace 𝔏} {n : v.T.toLatSys.X} {φ : ℝ} {χ : ℕ → A.M.Sub Unit → ℝ} (lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.StepGen (U J)) →
    Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (v.T.limTop2 (v.realize (𝔘.cls U)) n.pt.1)))
include lim
/-- 给出 |χ J ((y J).step a) - χ J ((y J).step b)| 的上界。 -/
theorem stepBoundAux_54 (hy : ∀ J, A.IsFinGenerated (y J)) (hb : v.T.BddDegA n.pt.1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ a b, a ≤ b → |χ J ((y J).step a) - χ J ((y J).step b)| ≤ φ * (val ((y J).step a) - val ((y J).step b)) + ε := by
  have matrixInr : ∀ J, ∃ a b, a ≤ b ∧ (|χ J ((y J).step a) - χ J ((y J).step b)| ≤ φ * (val ((y J).step a) - val ((y J).step b)) + ε → ∀ a b, a ≤ b →
        |χ J ((y J).step a) - χ J ((y J).step b)| ≤ φ * (val ((y J).step a) - val ((y J).step b)) + ε) := fun J => by
    by_contra! h
    obtain ⟨-, a, b, hab, suppLeLog⟩ := h 0 0 le_rfl
    exact suppLeLog.not_ge (h a b hab).1
  choose a b hab matrixInr using matrixInr
  have left := ((lim _ fun J => (hy J).2 (a J)).sub (lim _ fun J => (hy J).2 (b J))).abs
  have right := (((𝔘.tendstoGtTop8 fun J => (y J).step (a J)).sub
    (𝔘.tendstoGtTop8 fun J => (y J).step (b J))).const_mul φ).add_const ε
  have lt := (v.grpOverClosed hb
    (OrderHomClass.mono 𝔘.cls fun J => (y J).anti (hab J))).trans_lt (lt_add_of_pos_right _ hε)
  exact (left.eventually_lt right lt).mono fun J hJA => matrixInr J hJA.le
/-- 清除分母后证明极限的比较关系。 -/ theorem tendstoGtLam8 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hφ : 0 ≤ φ) (hb : v.T.BddDegA n.pt.1 φ)
    (h0 : v.intE n = 0) (bot : ∀ J, χ J ⊥ = 0) (top : ∀ J, χ J ⊤ = 0) :
    Tendsto (fun J => ∫ a, χ J (((lam J : ℝ≥0)⁻¹ • y J).step a)) σ.𝒰 (𝓝 (v.b (idlInc 𝔘 lam y) n)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, hK, small⟩ := ((eventually_ge_atTop (c + 1)).and ((tendsto_const_div_atTop_nhds_zero_nat
    ((c + 1) * (2 * dist n L2Pt.o + 2 * φ))).eventually_lt_const (show 0 < ε / 3 by positivity))).exists
  have hK' : (c : ℝ) + 1 ≤ K := by exact_mod_cast hK
  have hLtOfLtOfLeEq_26 : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK'
  obtain ⟨δ, hδ, hFieldSimp⟩ : ∃ δ : ℝ, 0 < δ ∧ K * δ = c + 1 := ⟨(c + 1) / K, by positivity, by field_simp⟩
  have δ₁ : δ ≤ 1 := le_of_mul_le_mul_left (by rw [hFieldSimp, mul_one]; exact hK') hLtOfLtOfLeEq_26
  rw [← hFieldSimp, mul_assoc, mul_div_cancel_left₀ _ hLtOfLtOfLeEq_26.ne'] at small
  have opTgt := v.iocGrpOver (idealInclusionLam 𝔘 hl hy) hδ hφ h0 hb
    (C := fun i => 𝔘.cls fun J => (y J).step (i * δ * lam J))
    (fun i => idealInclusionLeCls 𝔘 hl hy (by push_cast; linarith)) (fun i => clsLeIdealInclusion 𝔘 hl hy _) (K := K) (by linarith)
  have sumsA := (tendsto_finsetSum (Finset.Ioc (-(K : ℤ)) K) fun i _ =>
    lim _ fun J => (hy J).1.2 (i * δ * lam J)).const_mul δ
  have hη : 0 < ε / 3 / (2 * (c + 1)) := by positivity
  filter_upwards [Metric.tendsto_nhds.1 sumsA (ε / 3) (by positivity), hl.lamNeZero,
    stepBoundAux_54 𝔘 lim (fun J => (hy J).1.smul (lam J : ℝ≥0)⁻¹) hb hη] with J h₁ ne evalBd
  have h₂ := (hy.exComputableCase J).stepIoc ((hy J).1.smul _).1 hδ hφ (χ J) (bot J) (top J) evalBd (K := K)
    (by linarith)
  have e : δ * (2 * K * (ε / 3 / (2 * (c + 1)))) = ε / 3 := by rw [← hFieldSimp]; field_simp
  have m : totalRank (A.M.Sub Unit) = 1 := A.mass
  simp only [L2F.stepEq_33 ne _ (_ * δ), m, mul_add δ, e] at h₂
  rw [Real.dist_eq, abs_lt] at h₁ ⊢
  rw [abs_le] at h₂ opTgt
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, opTgt.1, opTgt.2]
end Sum
/-- 逐步推得极限的归属条件。 -/ theorem tendstoGtIoc_3 (hl : SignVec σ lam) {r : ℕ → ℕ} (hr : ∀ J, r J ≤ c * lam J) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 0)) : Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), FMS.rank ((y J).step i) * a J) / (lam J * σ.u J)) σ.𝒰 (𝓝 0) := by
  have lim := ha.abs.const_mul (2 * c : ℝ)
  rw [abs_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hl.lamNeZero] with J hJA
  have pos : (0 : ℝ) < lam J := by positivity
  have bound : ∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), FMS.rank ((y J).step i) ≤ 2 * c * lam J := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => (CRL.leTopNonnegLe _).trans (rangeLeAdd A J)).trans ?_
    have := hr J
    rw [nsmul_eq_mul, mul_one, Int.card_Ioc, mul_assoc]
    exact_mod_cast (by omega : ((r J : ℤ) - -(r J : ℤ)).toNat ≤ 2 * (c * lam J))
  rw [← Finset.sum_mul, mul_div_mul_comm, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun i _ => FMS.valNonneg5 _) pos.le)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 bound) (abs_nonneg _)
/-- 改写后证明极限的归属条件。 -/ theorem tendstoGtIoc_2 (hl : SignVec σ lam) {l : SubMatrixWordWordData A σ} (h : l.WordCond) {r : ℕ → ℕ}
    (hy : ∀ J, A.IsFinGenerated (y J) ∧ BinFm.IntStep (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.scale (R.C.toLatSys.logIdx (R.U l)) (R.U l)) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 (R.C.toLatSys.logIdx (R.U l)))) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.suppGtLog (l.S J) (l.t J) ((y J).step i) -
      FMS.rank ((y J).step i) * a J)) / (lam J * σ.u J)) σ.𝒰 (𝓝 ((surjIffVal R 𝔘).b (idlInc 𝔘 lam y) n)) := by
  obtain ⟨mem, ⟨φ, hφ⟩, intE⟩ := h.U R
  let χ : ℕ → A.M.Sub Unit → ℝ := fun J U =>
    (d.suppGtLog (l.S J) (l.t J) U - FMS.rank U * d.ratDefect (l.S J) (l.t J)) / σ.u J
  have bot : ∀ J, χ J ⊥ = 0 := fun J => by simp [χ, d.suppGtLog_bot (l.word J), FMS.rank_bot]
  have top : ∀ J, χ J ⊤ = 0 := fun J => by simp [χ, d.topEq_25, show FMS.rank (⊤ : A.M.Sub Unit) = 1 from A.mass]
  have lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.StepGen (U J)) →
      Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (R.C.limTop2 ((surjIffVal R 𝔘).realize (𝔘.cls U)) n.pt.1)) := fun U hU => by
    obtain ⟨pure, rk⟩ := tendstoGt_14 R U hU
    rw [grpOverEq_16 R 𝔘 U hU, hn, ← neg_neg (R.C.toLatSys.logIdx _), CSys.add30 pure mem, neg_mul, mul_comm]
    exact ((tendstoGt_30 R h U hU).sub (rk.mul intE)).congr fun J => by simp only [χ]; ring
  have hb : R.C.BddDegA n.pt.1 (|φ| + |R.C.toLatSys.logIdx (R.U l)|) := hn ▸ (CSys.BddDegA.mono hφ (le_abs_self φ)).rkEqSm (R.mem l) _
  have h0 : (surjIffVal R 𝔘).intE n = 0 := by
    change R.C.toLatSys.logIdx n.pt.1 = 0
    rw [hn, CSys.intE6 _ mem]
    simp
  have main := tendstoGtLam8 𝔘 (v := surjIffVal R 𝔘) lim hl (lamAux_36 hy) (by positivity) hb h0 bot top
  have diff : Tendsto (fun J => (d.ratDefect (l.S J) (l.t J) - a J) / σ.u J) σ.𝒰 (𝓝 0) := by
    simpa only [sub_div, sub_self] using intE.sub ha
  have sum := main.add (tendstoGtIoc_3 (y := y) hl (fun J => (hy J).2.2) diff)
  rw [add_zero] at sum
  refine sum.congr' (hl.lamNeZero.mono fun J hJA => ?_)
  simp only [L2F.stepEq_33 hJA]
  rw [Measure.integral_comp_mul_right (fun a => χ J ((y J).step a)), (hy J).2.1.stepEqIoc _ (bot J) (top J),
    abs_of_nonneg (by positivity), smul_eq_mul, ← Finset.sum_div, ← div_eq_inv_mul, div_div, mul_comm (σ.u J), ← add_div, ← Finset.sum_add_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => by ring)
/-- 证明极限的归属条件。 -/ theorem tendstoGtIoc (hl : SignVec σ lam) {l : SubMatrixWordWordData A σ} (h : l.WordCond) {r : ℕ → ℕ}
    (hy : ∀ J, A.IsFinGenerated (y J) ∧ BinFm.IntStep (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.scale (R.C.toLatSys.logIdx (R.U l)) (R.U l)) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.suppGtLog (l.S J) (l.t J) ((y J).step i) -
      FMS.rank ((y J).step i) * (R.C.toLatSys.logIdx (R.U l) * σ.u J))) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((surjIffVal R 𝔘).b (idlInc 𝔘 lam y) n)) := tendstoGtIoc_2 R 𝔘 hl h hy n hn <| tendsto_const_nhds.congr' <|
    σ.atTopA.mono fun _ hu => (mul_div_cancel_right₀ _ hu.ne').symm
end SubMatrixWordWordData
end APF
end
end

section -- P.M33273
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {d : ArakDeg A} (R : (liEqInl d σ).Real)
  {𝔏 : Type} [CRL 𝔏] (𝔘 : CRL.UFProd σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
  {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}
/-- 改写后证明极限的等式。 -/ theorem tendstoGtLam_13 (hl : SignVec σ lam) {r' r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (h : ∀ J, A.IsFinGenerated (y J) ∧ A.IsFinGenerated (z J) ∧ BinFm.IntStep (y J) (r' J) ∧ BinFm.IntStep (z J) (r J) ∧
      r' J ≤ c * lam J ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) : Tendsto (fun J => d.logBd16 (y J) (z J) (r' J) (r J) (x J) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((surjIffVal R 𝔘).b (idlInc 𝔘 lam y) ((surjIffVal R 𝔘).isUnitIffEval (ξ • idlInc 𝔘 lam z)))) := by
  obtain ⟨l, mulNegMulBound, hU, hb⟩ := exWittTruncate (d := d) R 𝔘 hl (c := c)
    (fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2⟩) hx
  have intE : R.C.toLatSys.logIdx (R.U l) = (ξ • idlInc 𝔘 lam z).mom1 := hU ▸ (surjIffVal R 𝔘).intE8 _
  have hz : A.SmSmH2 lam c z := lamAux_36 fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1⟩
  refine (tendstoGtIoc_2 R 𝔘 hl mulNegMulBound (c := c) (fun J => ⟨(h J).1, (h J).2.2.1, (h J).2.2.2.2.1⟩) _
    (by rw [intE, hU]; exact (surjIffVal R 𝔘).negNegStepEq _) (intE ▸ tendstoGtLog_13 𝔘 hl hz hx)).congr fun J => ?_
  simp only [hb J _ ((h J).1.2 _), ArakDeg.logBd16]
/-- 用线性估计证明有限类型的基数的比较关系。 -/ theorem iocBound_10 {ι : Type} [Fintype ι] {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} (h₀ : A.StepGen S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {y z : A.M.F} {r : ℕ} (hr : 1 ≤ r) (xEqZero : A.IsFinGenerated y) (sr8 : A.IsFinGenerated z)
    (hy : BinFm.IntStep y r) (hz : BinFm.IntStep z r) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.suppGtLog S₀ t (y.step i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.suppGtLog S₀ t (z.step i) -
        d.primesLog y z - 24 * lamBinEnt r * (4 * Fintype.card ι) ≤
      ∑ i ∈ Finset.Ioc (-((r + r : ℕ) : ℤ)) (r + r : ℕ), d.suppGtLog S₀ t ((APF.RMA.box y z).step i) := by
  have merge := d.toRHEqRank one_pos (Nat.one_le_cast.2 hr) xEqZero sr8 (suppMonomialIff.2 hy) (suppMonomialIff.2 hz)
    (fun U => d.suppGtLog S₀ t U + d.deg U) (by rw [d.suppGtLog_bot h₀, d.degEqZero, add_zero]) (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) (4 * Fintype.card ι) (by positivity)
    fun _ _ => d.degBoundAux_3 h₀ ht
  have D : ∀ {w : A.M.F} {r : ℕ}, BinFm.IntStep w r → d.D w = -∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.deg (w.step i) :=
    fun hw => by rw [ArakDeg.D, hw.stepEqIoc _ d.degEqZero d.degEqZero2]
  simp only [div_one, Nat.floor_natCast, one_mul, mul_one, Finset.sum_add_distrib] at merge
  rw [ArakDeg.primesLog, D hy, D hz, D (hy.castBox hz), lamBinEnt, Nat.cast_add, ← two_mul]
  linarith
/-- 清除分母后证明和的比较关系。 -/ theorem idealInclusionBound_7 (hl : SignVec σ lam) (hc : 1 ≤ c) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.primesLog (y J) (z J) ≤ κ * (lam J * σ.u J))
    {n : R.C.X} (hn : n ∈ points R) (h0 : R.C.toLatSys.logIdx n.pt.1 = 0) : (surjIffVal R 𝔘).b (idlInc 𝔘 lam y) n + (surjIffVal R 𝔘).b (idlInc 𝔘 lam z) n - κ ≤
      (surjIffVal R 𝔘).b (APF.RMA.box (idlInc 𝔘 lam y) (idlInc 𝔘 lam z)) n := by
  obtain ⟨l, mulNegMulBound, hU⟩ := hn
  rw [hU] at h0
  have lim : ∀ {c : ℕ} {w : ℕ → A.M.F} {r : ℕ → ℕ}, (∀ J, r J = c * lam J) → A.SmSmH2 lam c w → Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), d.suppGtLog (l.S J) (l.t J) ((w J).step i)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((surjIffVal R 𝔘).b (idlInc 𝔘 lam w) n)) := fun hr hw => by
    simpa only [h0, zero_mul, mul_zero, sub_zero] using tendstoGtIoc R 𝔘 hl mulNegMulBound
      (fun J => ⟨(hw J).1, hr J ▸ (hw J).2, (hr J).le⟩) n (by rw [h0, CSys.sId (R.mem l), hU])
  have err : Tendsto (fun J => 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine (UltrafilterFilterAtTopExpNonnegData.FilterCond_3.add l.rank (UltrafilterFilterAtTopExpNonnegData.FilterCond_3.algMapA6 hl.le c)).tendstoGt_6 (C := 96 * c) ?_
    filter_upwards [hl.lamNeZero] with J hJA
    have one : (1 : ℝ) ≤ (c * lam J : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos hc (Nat.pos_of_ne_zero hJA))
    have m₀ : (0 : ℝ) ≤ l.m J := Nat.cast_nonneg _
    have log : 0 ≤ Real.log (2 * (c * lam J : ℕ)) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg (by positivity), lamBinEnt, Nat.cast_add, ← one_mul (Real.log _)]
    gcongr <;> linarith
  have left := (((lim (fun _ => rfl) hy).add (lim (fun _ => rfl) hz)).sub_const κ).sub err
  rw [sub_zero] at left
  rw [← idealInclusionEq_7 𝔘 hl hy hz]
  refine le_of_tendsto_of_tendsto left (lim (r := fun J => c * lam J + c * lam J) (fun _ => (add_mul ..).symm)
    (hy.box hz)) ?_
  filter_upwards [h, hl.lamNeZero, mulNegMulBound.subEqTop_9, σ.atTopA] with J hκ hJA top hu
  have pos : (0 : ℝ) < lam J := by positivity
  have step := iocBound_10 (d := d) (l.word J) top (Nat.mul_pos hc (Nat.pos_of_ne_zero hJA)) (hy J).1 (hz J).1
    (hy J).2 (hz J).2
  have e : 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J = 24 * lamBinEnt (c * lam J) * (4 * Fintype.card (Fin (l.m J))) / (lam J * σ.u J) := by
    rw [lamBinEnt, Fintype.card_fin, Nat.cast_mul]
    field_simp
    ring
  rw [e, ← mul_div_cancel_right₀ κ (mul_pos pos hu).ne', ← add_div, ← sub_div, ← sub_div]
  gcongr
  linarith
/-- 改写后证明和的比较关系。 -/ theorem idealInclusionBound (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.primesLog (y J) (z J) ≤ κ * (lam J * σ.u J))
    (n) (hn : n ∈ (surjIffVal R 𝔘).B) (h0 : (surjIffVal R 𝔘).intE n = 0) : (surjIffVal R 𝔘).b (idlInc 𝔘 lam y) n + (surjIffVal R 𝔘).b (idlInc 𝔘 lam z) n - κ ≤
      (surjIffVal R 𝔘).b (APF.RMA.box (idlInc 𝔘 lam y) (idlInc 𝔘 lam z)) n := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 (xMemClosure R hn h0)
  have cont : ∀ w, Tendsto (fun i => (surjIffVal R 𝔘).b w (a i)) atTop (𝓝 ((surjIffVal R 𝔘).b w n)) := fun w => by
    have opTgt := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul (2 * radius w)
    rw [mul_zero] at opTgt
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (surjIffVal R 𝔘).distH0 w (ha i).2 h0) opTgt)
  exact le_of_tendsto_of_tendsto' (((cont _).add (cont _)).sub_const κ) (cont _) fun i => idealInclusionBound_7 R 𝔘 hl
    (Nat.le_add_left 1 c) (hy.lam2 (Nat.le_add_right c 1)) (hz.lam2 (Nat.le_add_right c 1)) h (ha i).1 (ha i).2
end SubMatrixWordWordData
end APF
end
end

section -- P.M03955
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)
/-- 用多项式估计证明 (fun J => lam J * Real.log (u J)) 𝒰 atTop 的沿滤子的收敛性。 -/ theorem tendstoGtLam20 {𝒰 : Filter ℕ} {u lam : ℕ → ℕ} (hlam : Tendsto lam 𝒰 atTop)
    (hu : ∃ c : ℝ, ∀ᶠ J in 𝒰, (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) : Tendsto (fun J => lam J * Real.log (u J)) 𝒰 atTop := by
  obtain ⟨c, hc⟩ := hu
  have h₁ : Tendsto (fun J => (lam J : ℝ) * (1 / (|c| + 1))) 𝒰 atTop := (tendsto_natCast_atTop_atTop.comp hlam).atTop_mul_const (by positivity)
  refine tendsto_atTop_mono' _ ?_ h₁
  filter_upwards [hc, hlam.eventually_ge_atTop 1] with J hJA h1
  have h1Impl : (1 : ℝ) ≤ lam J := by exact_mod_cast h1
  have hl : 0 ≤ Real.log (u J) := Real.log_natCast_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self c]
/-- 逐点验证 (d.UltrafilterLamPlaceClsData 𝒰 u lam) 的非空性。 -/ theorem lamAux_34 (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u lam : ℕ → ℕ)
    (hlam : Tendsto lam 𝒰 atTop) (hu : ∃ c : ℝ, ∀ᶠ J in (𝒰 : Filter ℕ), (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Nonempty (d.UltrafilterLamPlaceClsData 𝒰 u lam) := by
  let σ : UltrafilterFilterAtTopExpNonnegData := ⟨𝒰, h𝒰, fun J => lam J * Real.log (u J), tendstoGtLam20 hlam hu⟩
  have hl : SubMatrixWordWordData.SignVec σ lam := ⟨hlam, hu.imp fun c hc => hc.mono fun J hJA => by
    have := mul_le_mul_of_nonneg_left hJA (Nat.cast_nonneg (α := ℝ) (lam J))
    change (lam J : ℝ) ^ 3 ≤ c * (lam J * Real.log (u J))
    nlinarith⟩
  have e : ∀ J, (lam J : ℝ) ^ 2 * Real.log (u J) = lam J * σ.u J := fun J => by simp only [σ]; ring
  obtain ⟨R⟩ := (SubMatrixWordWordData.liEqInl d σ).localNeZero2
  obtain ⟨𝔏, _, ⟨𝔘⟩⟩ := CRL.subGt σ.𝒰 (fun _ => A.M.Sub Unit) 1 (SubMatrixWordWordData.rangeLeAdd A)
  obtain ⟨a, ha⟩ := SubMatrixWordWordData.subEqApp R
  obtain ⟨mv, algMap147⟩ := a.existsToFunInvFun
  have zMod_5 : ∀ c y (g : ℕ → renamingGroup MAI), A.SmSmH2 lam c y → ∀ n,
      (SubMatrixWordWordData.surjIffVal R 𝔘).isUnitIffEval (SubMatrixWordWordData.idlInc 𝔘 lam fun J => A.toGsGeo.actFil (g J) (y J)) =
        a.shiftBdSubty g ((SubMatrixWordWordData.surjIffVal R 𝔘).isUnitIffEval (SubMatrixWordWordData.idlInc 𝔘 lam y)) ∧
      (SubMatrixWordWordData.surjIffVal R 𝔘).b (SubMatrixWordWordData.idlInc 𝔘 lam fun J => A.toGsGeo.actFil (g J) (y J)) (a.shiftBdSubty g n) =
        (SubMatrixWordWordData.surjIffVal R 𝔘).b (SubMatrixWordWordData.idlInc 𝔘 lam y) n := fun c y g hy n => by
    obtain ⟨γ₀, γ, h₀, h₁, -, h₂⟩ := SubMatrixWordWordData.clsEq_4 R 𝔘 a ha g
    have : (SubMatrixWordWordData.idlInc 𝔘 lam fun J => A.toGsGeo.actFil (g J) (y J)) = γ (SubMatrixWordWordData.idlInc 𝔘 lam y) :=
      L2F.ext (funext fun β => by rw [h₁, SubMatrixWordWordData.idealInclusionEq_18 𝔘 hl hy g h₀])
    rw [this]
    exact h₂ _ n
  refine ⟨{ 𝔏 := 𝔏, v := SubMatrixWordWordData.surjIffVal R 𝔘, cls := SubMatrixWordWordData.idlInc 𝔘 lam, mv := mv
            subsemiringDepMemOfEqOfMemMem := fun g n hn => (algMap147 g n).symm ▸ SubMatrixWordWordData.closureMembership R a ha g hn
            hIntegralEqEq := fun g n => (algMap147 g n).symm ▸ a.intE g n.pt.2
            oEq := fun g => (algMap147 g _).trans (a.baseActEq g)
            tendstoGtMatrix_4 := fun c y z => SubMatrixWordWordData.tendstoGtMatrix_4 𝔘 hl
            tendstoGtLam_10 := fun c y => SubMatrixWordWordData.tendstoGtLam_10 𝔘 hl
            idealInclusionEq_7 := fun c y z => SubMatrixWordWordData.idealInclusionEq_7 𝔘 hl
            tendstoGtDist_4 := fun c y z ξ hy hz => SubMatrixWordWordData.tendstoGtDist_4 𝔘 hl hy hz ξ
            artinLSeriesEq := fun c y g hy => (zMod_5 c y g hy L2Pt.o).1.trans (algMap147 g _).symm
            sumCongrEq := fun c y g n hy => (algMap147 g n).symm ▸ (zMod_5 c y g hy n).2
            naturalAux_18 := fun c y z r' r x ξ h hx => ?_
            lamAux_30 := fun c y z κ hy hz h => SubMatrixWordWordData.idealInclusionBound R 𝔘 hl hy hz (by simpa only [e] using h) }⟩
  simp only [e]
  refine SubMatrixWordWordData.tendstoGtLam_13 R 𝔘 hl h (hx.congr' ?_)
  filter_upwards [hlam.eventually_ge_atTop 1] with J h1
  have : (lam J : ℝ) ≠ 0 := by positivity
  simp only [σ]
  rw [mul_div_mul_left _ _ this]
end ArakDeg
end APF
end
end

section -- P.M90345
open Filter
namespace APF.ArakDeg
variable {A : AGG} (d : ArakDeg A)
/-- 选取 C 使 d.NumMap C。 -/ theorem existsAtTopFilterUpwards : ∃ C, d.NumMap C := by
  have h : ∀ᶠ C in atTop, d.NumMap C := by
    filter_upwards [eventually_ge_atTop 0, d.atTopAux_17, d.mes4, d.atTopAux_11, d.atTopAux_9, d.atTopAux_14, d.atTopAux_10, d.atTopAux_15,
      d.atTopAux_19, d.atTopAux_7] with C h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    exact ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  exact h.exists
end APF.ArakDeg
end

section -- P.M77016
end

section -- P.M74467
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal
namespace APF.Ultralimits
section General
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
end General
section Box
/-- 证明 ⌊Real.exp z⌋ 非负。 -/ private theorem expNonneg6 (z : ℝ) : 0 ≤ ⌊Real.exp z⌋ := Int.floor_nonneg.2 (Real.exp_pos z).le
/-- 给出 Real.exp z 的上界。 -/ private theorem expLeIcc (z : ℝ) : Real.exp z ≤ (Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).ncard := by
  have h0 := expNonneg6 z
  have h1 := Int.lt_floor_add_one (Real.exp z)
  have h2 : (((Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).ncard : ℤ) : ℝ) = ((2 * ⌊Real.exp z⌋ + 1 : ℤ) : ℝ) := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc_of_le _ _ (by omega)]
    congr 1
    ring
  have h3 : (0 : ℝ) ≤ ⌊Real.exp z⌋ := by exact_mod_cast h0
  push_cast at h2
  linarith
/-- 借助整数运算证明 (S.ncard : ℝ) ≤ d。 -/ private theorem ncardLe {S : Set ℤ} {a d : ℤ} (hd : 0 ≤ d) (h : S ⊆ Set.Ico a (a + d)) :
    (S.ncard : ℝ) ≤ d := by
  have h1 := Set.ncard_le_ncard h (Set.finite_Ico _ _)
  have h2 : ((Set.Ico a (a + d)).ncard : ℤ) = d := by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico_of_le _ _ (by omega)]
    ring
  have : (S.ncard : ℤ) ≤ d := by omega
  exact_mod_cast this
/-- 给出 fderivEqAdd (mes4 z) (uniformOn B) 的上界。 -/ private theorem mesLeExp10 {z : ℝ} {B : Set ℤ} (hB : B.Finite) (hB' : B.Nonempty) {d : ℝ}
    (h₁ : ((Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋ \ B).ncard : ℝ) ≤ d)
    (h₂ : ((B \ Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).ncard : ℝ) ≤ d) : fderivEqAdd (mes4 z) (uniformOn B) ≤ 2 * d / Real.exp z := by
  have h0 := expNonneg6 z
  have hd : 0 ≤ d := le_trans (Nat.cast_nonneg _) h₁
  refine (unifLeNcard (Set.finite_Icc _ _) hB ⟨0, by simp [h0]⟩ hB' h₁ h₂).trans ?_
  gcongr
  exact expLeIcc z
/-- 证明 IsProbabilityMeasure (mesAux10 z u)。 -/ theorem isProbabilityMeasureMeasure_2 (z : ℝ) {u : ℕ} (hu : 1 ≤ u) : IsProbabilityMeasure (mesAux10 z u) := by
  have := isProbMeasMeas (u := u) (by exact_mod_cast hu)
  infer_instance
/-- 选取 ρ 使 IsProbabilityMeasure ρ。 -/ private theorem isProbMeasEqMeas (z : ℝ) {u : ℕ} (hu : 1 ≤ u) : ∃ ρ : Measure ℤ, IsProbabilityMeasure ρ ∧
    ρ.map (fun x => (x / (u : ℤ), x % (u : ℤ))) = mesAux10 z u ∧ fderivEqAdd (mes4 z) ρ ≤ 2 * u / Real.exp z := by
  have h0 := expNonneg6 z
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have hM : ⌊Real.exp (z - Real.log u)⌋ = ⌊Real.exp z⌋ / u := by
    rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hu), Int.floor_div_natCast]
  set M := ⌊Real.exp z⌋ with hMdefA
  have hq : 0 ≤ M / u := Int.ediv_nonneg h0 hu'.le
  have hdivAux := Int.mul_ediv_add_emod M u
  have hr0 := Int.emod_nonneg M hu'.ne'
  have hr1 := Int.emod_lt_of_pos M hu'
  have hNeA : (Set.Ico (-(u * (M / u))) (u * (M / u) + u) : Set ℤ).Nonempty := ⟨0, by constructor <;> nlinarith [mul_nonneg hu'.le hq]⟩
  refine ⟨uniformOn (Set.Ico (-(u * (M / u))) (u * (M / u) + u)), isProbabilityMeasure_uniformOn (Set.finite_Ico _ _) hNeA, ?_, ?_⟩
  · have hinj : Function.Injective fun x : ℤ => (x / (u : ℤ), x % (u : ℤ)) := fun x y hxy => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
      rw [← Int.mul_ediv_add_emod x u, ← Int.mul_ediv_add_emod y u, h1, h2]
    rw [unifOn2 (Set.finite_Ico _ _) hinj, mesAux10, mes4, hM, unifOn3 (Set.finite_Icc _ _) (Set.finite_Ico _ _)]
    congr 1
    ext ⟨a, b⟩
    simp only [Set.mem_image, Set.mem_Ico, Set.mem_prod, Set.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl, rfl⟩
      refine ⟨⟨?_, ?_⟩, Int.emod_nonneg x hu'.ne', Int.emod_lt_of_pos x hu'⟩
      · rw [Int.le_ediv_iff_mul_le hu']
        linarith
      · rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hu']
        linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨b + u * a, ⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
      · rw [Int.add_mul_ediv_left _ _ hu'.ne', Int.ediv_eq_zero_of_lt h3 h4, zero_add]
      · rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h3 h4]
  · rw [← Int.cast_natCast u]
    refine mesLeExp10 (Set.finite_Ico _ _) hNeA ?_ ?_
    · refine ncardLe (a := -M) hu'.le fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, ← hMdefA] at hx ⊢
      omega
    · refine ncardLe (a := M + 1) hu'.le fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, ← hMdefA] at hx ⊢
      omega
/-- 以 2 * u / Real.exp z 为上界。 -/ theorem recombinedLawBound (z : ℝ) {u : ℕ} (hu : 1 ≤ u) :
    fderivEqAdd ((mesAux10 z u).map fun c => (u : ℤ) * c.1 + c.2) (mes4 z) ≤ 2 * u / Real.exp z := by
  obtain ⟨ρ, _, h₁, h₂⟩ := isProbMeasEqMeas z hu
  rw [← h₁, Measure.map_map Measurable.of_discrete Measurable.of_discrete, absMesEq]
  have : ((fun c : ℤ × ℤ => (u : ℤ) * c.1 + c.2) ∘ fun x => (x / (u : ℤ), x % (u : ℤ))) = id := funext fun x => Int.mul_ediv_add_emod x u
  rwa [this, Measure.map_id]
/-- 以 2 * u / Real.exp z 为上界。 -/ theorem measureLeExp_6 (z : ℝ) {u : ℕ} (hu : 1 ≤ u) :
    fderivEqAdd ((mes4 z).map fun x => x / (u : ℤ)) (mes4 (z - Real.log u)) ≤ 2 * u / Real.exp z := by
  have := isProbMeasMeas (u := u) (by exact_mod_cast hu)
  have h := (ciSupLeApplyLe _ _ Prod.fst).trans (mesLeExp4 z hu)
  rwa [Measure.map_map Measurable.of_discrete Measurable.of_discrete, Measure.map_fst_prod, measure_univ, one_smul] at h
end Box
end APF.Ultralimits
end

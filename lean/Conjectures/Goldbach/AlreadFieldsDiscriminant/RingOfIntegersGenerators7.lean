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

/- P.M36104 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module Arithmetic.AllDegreesForm.AbsLtOneIffHouseSumLeSumHouse
/-- 由多项式不等式推出指数的上界。 -/
private theorem indicatorEqBound_2 (F : Type) [Field F] [NumberField F] :
    (2 : ℝ) ≤ indicator2 F ∧ 1 ≤ logAux_4 F ∧ (finrank ℚ F : ℝ) ≤ Real.exp (logAux_4 F) ∧
      finrankExp F ≤ Real.exp (logAux_4 F) ∧ (1 : ℝ) ≤
          ⌈8 * indicator2 F * finrank ℚ F * finrankExp F⌉₊ ∧
      2 * (⌈8 * indicator2 F * finrank ℚ F * finrankExp F⌉₊ : ℝ) ≤ Real.exp (3 * logAux_4 F) := by
  have hd1Core : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hcongAux_3 : (indicator2 F : ℝ) = Nat.clog 2 (finrank ℚ F) + 2 := by simp [indicator2]
  have logAux_162 : (Nat.clog 2 (finrank ℚ F) : ℝ) ≤ finrank ℚ F := by
    exact_mod_cast Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hl2Aux : (2 : ℝ) ≤ indicator2 F := by rw [hcongAux_3]; linarith
                                             [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F))]
  have realAux_36 : (indicator2 F : ℝ) ≤ 3 * finrank ℚ F := by rw [hcongAux_3]; linarith
  have hdisc : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]; exact_mod_cast h
  have hByEq_16 : 0 ≤ logRootDiscriminant F := by
    unfold logRootDiscriminant
    exact div_nonneg (Real.log_nonneg hdisc) (Nat.cast_nonneg _)
  have hμ : finrankExp F = 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) := rfl
  have hOneEq_13 : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp hByEq_16
  have hFinrankEqRpowInvNatCastPow : 2 * (finrank ℚ F : ℝ) ^ 2 ≤ finrankExp F := by
    rw [hμ]; nlinarith [sq_nonneg (finrank ℚ F : ℝ)]
  have coeffFinsupp_4 : 2 ≤ finrankExp F := by nlinarith
  have hExpEq_17 : Real.exp (logAux_4 F) = 3 * finrankExp F * Real.exp (logRootDiscriminant F) := by
    unfold logAux_4
    rw [Real.exp_add, Real.exp_log (by linarith)]
  have h3μ : 3 * finrankExp F ≤ Real.exp (logAux_4 F) := by
    rw [hExpEq_17]; nlinarith
  have hX1 : 1 ≤ logAux_4 F := by
    unfold logAux_4
    have h6Aux : 1 ≤ Real.log (3 * finrankExp F) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    linarith
  have cardAux_132 : (finrank ℚ F : ℝ) ≤ Real.exp (logAux_4 F) := by nlinarith
  set x : ℝ := 8 * indicator2 F * finrank ℚ F * finrankExp F with hx
  have hx0 : 0 < x := by rw [hx]; positivity
  have hg1 : (1 : ℝ) ≤ ⌈x⌉₊ := by
    have : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hx0
    exact_mod_cast this
  have hgx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  refine ⟨hl2Aux, hX1, cardAux_132, by linarith, hg1, ?_⟩
  have toIntegerAux : (3 * finrankExp F) ^ 3 ≤ Real.exp (3 * logAux_4 F) := by
    rw [show 3 * logAux_4 F = (3 : ℕ) * logAux_4 F by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) h3μ 3
  have hxb : x ≤ 24 * (finrank ℚ F : ℝ) ^ 2 * finrankExp F := by
    rw [hx]
    have hμ0 : 0 ≤ finrankExp F := by linarith
    have h1 : (indicator2 F : ℝ) * finrank ℚ F ≤ 3 * (finrank ℚ F : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hFinrankExpEq : x ≤ 12 * finrankExp F ^ 2 := by nlinarith
  nlinarith
/-- 由多项式不等式推出对数的上界。 -/
private theorem logBound_404 (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (hd1Core : 1 ≤ d)
    (hd : d ≤ Real.exp X) (hg1 : 1 ≤ g) (hg : 2 * g ≤ Real.exp (3 * X)) :
    2 * Real.log (2 * d * ((2 * g) ^ l * g)) + 2 * X + 5 ≤ 16 * l * X ∧
      X + Real.log (2 * ((2 * g) ^ l * g)) ≤ 4 * (16 * l * X) := by
  have hg0 : 0 < g := by linarith
  have hd0Aux : 0 < d := by linarith
  have h2g : Real.log (2 * g) ≤ 3 * X := (Real.log_le_iff_le_exp (by linarith)).2 hg
  have hlg : Real.log g ≤ 3 * X := (Real.log_le_iff_le_exp hg0).2 (by linarith)
  have hLdNonneg : Real.log d ≤ X := (Real.log_le_iff_le_exp hd0Aux).2 hd
  have hl2Aux : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlr : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hpowA : Real.log ((2 * g) ^ l) ≤ l * (3 * X) := by
    rw [Real.log_pow]; exact mul_le_mul_of_nonneg_left h2g (Nat.cast_nonneg _)
  have hG : Real.log ((2 * g) ^ l * g) ≤ l * (3 * X) + 3 * X := by
    rw [Real.log_mul (by positivity) hg0.ne']; linarith
  have h1 : Real.log (2 * d * ((2 * g) ^ l * g)) ≤ 1 + X + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hd0Aux.ne']
    linarith
  have h2 : Real.log (2 * ((2 * g) ^ l * g)) ≤ 1 + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hSumNeZero : 2 * X ≤ l * X := mul_le_mul_of_nonneg_right hlr (by linarith)
  constructor <;> nlinarith
/-- 由线性关系推出幂的上界。 -/
private theorem powLeExp_4 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]
/-- 由多项式不等式推出指数的上界。 -/
private theorem expBound_93 (l : ℕ) (X d : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (hd1Core : 1 ≤ d)
    (hd : d ≤ Real.exp X) :
    Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) ≤ Real.exp (-9 * (16 * l * X)) ∧
      Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))) < 1 ∧
      ((2 : ℝ) ^ (l + 1 + 1 + 3 * l + (l + 1))) ^ 2 / Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) ≤
        Real.exp (10 ^ 5 * l ^ 2 * X) ∧
      8 * d ^ 2 ≤ Real.exp (10 ^ 5 * l ^ 2 * X) ∧
      Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (7 * (16 * l * X)))) ≤
        Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) / (5 * d * (16 * l * X) + 1) := by
  have hL : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hClosedBallMembership : 0 < X := by linarith
  have hltAux : (4 : ℝ) ≤ l ^ 2 := by nlinarith
  have logAux_160 : (l : ℝ) * X ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by positivity : (0 : ℝ) ≤ l * X)]
  have hCoeffEqConstantCoeff : X ≤ l ^ 2 * X / 4 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) hClosedBallMembership.le]
  have toConeAux : (l : ℝ) ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (sq_nonneg (l : ℝ)) (by linarith : (0 : ℝ) ≤ X - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by linarith : (0 : ℝ) ≤ l)]
  have hMapSubLeEq : (4 : ℝ) ≤ l ^ 2 * X := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) (by linarith : (0 : ℝ) ≤ X - 1)]
  have hd0Aux : 0 ≤ d := by linarith
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * l + 3 := by push_cast; ring
  have hd2Core : d ^ 2 ≤ Real.exp (2 * X) := by
    calc d ^ 2 ≤ Real.exp X ^ 2 := pow_le_pow_left₀ hd0Aux hd 2
      _ = Real.exp (2 * X) := by rw [← Real.exp_nat_mul]; norm_num
  have isUnitAux_123 : (2 : ℝ) ^ (l + 1) ≤ Real.exp (l + 1) := by exact_mod_cast powLeExp_4 (l + 1)
  have h8Aux : (8 : ℝ) ≤ Real.exp 3 := by
    have := powLeExp_4 3
    norm_num at this ⊢; exact this
  have hC : d ^ 2 * 2 ^ (l + 1) * 8 ≤ Real.exp (2 * X + (l + 1) + 3) := by
    rw [Real.exp_add, Real.exp_add]
    exact mul_le_mul (mul_le_mul hd2Core isUnitAux_123 (by positivity) (Real.exp_pos _).le) h8Aux (by norm_num)
      (by positivity)
  have housePhase : Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) =
      Real.exp ((5 * l + 3) * (200 * l * X)) := by
    rw [← Real.exp_nat_mul, hr]
  have hExp_2 : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))
      ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1) := by
    rw [housePhase]
    have h1 : d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp ((5 * l + 3) * (200 * l * X)) ≤
        Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X)) := by
      rw [Real.exp_add (2 * X + (l + 1) + 3)]
      exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    have h2 : (1 : ℝ) ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X)) :=
      Real.one_le_exp (by positivity)
    rw [Real.exp_add _ 1]
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans h2)
    linarith
  refine ⟨Real.exp_le_exp.2 (by nlinarith), ?_, ?_, ?_, ?_⟩
  · calc Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))
        ≤ Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
          Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1) :=
          mul_le_mul_of_nonneg_left hExp_2 (Real.exp_pos _).le
      _ = Real.exp (-(10 ^ 5 * l ^ 2 * X / 2) + (2 * X + (l + 1) + 3 +
          (5 * l + 3) * (200 * l * X) + 1)) := (Real.exp_add _ _).symm
      _ < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
      _ = 1 := Real.exp_zero
  · rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    have h := powLeExp_4 (l + 1 + 1 + 3 * l + (l + 1))
    calc ((2 : ℝ) ^ (l + 1 + 1 + 3 * l + (l + 1))) ^ 2
        ≤ Real.exp ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h 2
      _ = Real.exp (2 * (5 * l + 3)) := by rw [← Real.exp_nat_mul, hr]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · calc 8 * d ^ 2 ≤ Real.exp 3 * Real.exp (2 * X) :=
          mul_le_mul h8Aux hd2Core (by positivity) (by positivity)
      _ = Real.exp (3 + 2 * X) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · have hD : 5 * d * (16 * l * X) + 1 ≤ Real.exp (6 + X + l * X) := by
      have h1 : (l : ℝ) * X + 1 ≤ Real.exp (l * X) := Real.add_one_le_exp _
      have h5 : (80 : ℝ) ≤ Real.exp 5 := by
        have he := Real.exp_one_gt_d9
        have hExpEq_32 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hExpEq_32]
        calc (80 : ℝ) ≤ 2.7 ^ 5 := by norm_num
          _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
      have hE : Real.exp (6 + X + l * X) =
          Real.exp 1 * (Real.exp 5 * Real.exp X * Real.exp (l * X)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hprodA : 80 * d * (l * X) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        have hLogLeLx : (l : ℝ) * X ≤ Real.exp (l * X) := by linarith
        exact mul_le_mul (mul_le_mul h5 hd (by positivity) (by positivity)) hLogLeLx (by positivity)
          (by positivity)
      have honeA : (1 : ℝ) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.one_le_exp (by positivity)
      rw [hE]
      nlinarith
    have hnum : 8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X))) ≤
        Real.exp (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) := by
      have h1 : 2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)) ≤
          Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1) := by
        have ha : (2 : ℝ) ^ (l + 1) ≤ Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X)) :=
          isUnitAux_123.trans (Real.exp_le_exp.2 (by nlinarith))
        have hb : d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)) ≤
            Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X)) := by
          rw [Real.exp_add (2 * X + (l + 1) + 3)]
          exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
        rw [Real.exp_add _ 1]
        have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4 := mul_le_mul_of_nonneg_left h3
            (Real.exp_pos (2 * X + (l + 1) + 3 + 7 * (16 * l * X))).le
        linarith
      rw [Real.exp_add (3 + X), Real.exp_add 3 X]
      exact mul_le_mul (mul_le_mul h8Aux hd hd0Aux (by positivity)) h1 (by positivity) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (7 * (16 * l * X)))) * (5 * d * (16 * l * X) + 1)
        ≤ Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
          Real.exp (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) * Real.exp
              (6 + X + l * X) := by
          gcongr
      _ = Real.exp (-(10 ^ 5 * l ^ 2 * X / 2) +
          (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) +
          (6 + X + l * X)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
/-- 由多项式不等式推出和式的上界。 -/
private theorem addLeExp_5 {y E : ℝ} (hy : y ≤ Real.exp E) (hE : 0 ≤ E) :
    1 + y ≤ Real.exp (1 + E) := by
  have h1 : 1 ≤ Real.exp E := Real.one_le_exp hE
  have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith
/-- 由多项式不等式推出指数的上界。 -/
private theorem expAux_102 (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (hd1Core : 1 ≤ d)
    (hd : d ≤ Real.exp X) (hg1 : 1 ≤ g) (hg : 2 * g ≤ Real.exp (3 * X)) :
    2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * l * X)) + 2)) *
        (Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) +
      d * 2 ^ (l + 1) * (Real.exp (10 * l * (4 * (16 * l * X))) *
          (1 + (d * (2 * ((2 * g) ^ l * g)) +
        2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * l * X)) + 2)) *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))))) * 2 ^ (l + 1) *
        (2 * ((2 * g) ^ l * g)) * (Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
            (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) +
      d * Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) * Real.exp (10 * l * (4 * (16 * l * X))) ≤
          1 / 4 := by
  set L : ℝ := (l : ℝ) with hLdef
  have hL : (2 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast hl
  set Q : ℝ := L ^ 2 * X with hQ
  have hL0Aux : (0 : ℝ) ≤ L := by linarith
  have hClosedBallMembership : (0 : ℝ) ≤ X := by linarith
  have hL2 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
  have logAux_160 : L * X ≤ Q / 2 := by
    have := mul_nonneg (mul_nonneg hL0Aux hClosedBallMembership) (by linarith : (0 : ℝ) ≤ L - 2)
    rw [hQ]; nlinarith
  have hCoeffEqConstantCoeff : X ≤ Q / 4 := by
    have := mul_nonneg hClosedBallMembership (by linarith : (0 : ℝ) ≤ L ^ 2 - 4)
    rw [hQ]; nlinarith
  have toConeAux : L ≤ L * X := by nlinarith
  have hMapSubLeEq : 4 ≤ Q := by rw [hQ]; nlinarith
  have he2Core : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * L + 3 := by push_cast; ring
  have housePhase : Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) =
      Real.exp (1000 * Q + 600 * (L * X)) := by
    rw [← Real.exp_nat_mul, hr]; congr 1; ring
  have h2p : ∀ n : ℕ, (2 : ℝ) ^ n ≤ Real.exp n := powLeExp_4
  have hd2Core : d ^ 2 ≤ Real.exp (2 * X) := by
    rw [show 2 * X = X + X by ring, Real.exp_add, sq]
    exact mul_le_mul hd hd (by linarith) (Real.exp_pos _).le
  have h8Aux : (8 : ℝ) ≤ Real.exp 3 := by
    have := h2p 3; norm_num at this; exact this
  have hB1 : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤
      Real.exp (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))) := by
    refine addLeExp_5 ?_ (by positivity)
    rw [housePhase]
    have h3 := h2p (l + 1)
    push_cast at h3
    calc d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (1000 * Q + 600 * (L * X))
        ≤ Real.exp (2 * X) * Real.exp (L + 1) * Real.exp 3 * Real.exp
            (1000 * Q + 600 * (L * X)) := by
          gcongr
      _ = _ := by simp only [← Real.exp_add]
  have hA2 : Real.exp (4 * (16 * L * X)) + 2 ≤ Real.exp (2 + 64 * (L * X)) := by
    have h1 : 1 ≤ Real.exp (64 * (L * X)) := Real.one_le_exp (by positivity)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (64 * (L * X))).le
    rw [Real.exp_add, show 4 * (16 * L * X) = 64 * (L * X) by ring]
    linarith
  have hg' : g ≤ Real.exp (3 * X) := by linarith
  have hG : 2 * ((2 * g) ^ l * g) ≤ Real.exp (1 + 3 * X * (L + 1)) := by
    have h1 : (2 * g) ^ l ≤ Real.exp (3 * X) ^ l := by gcongr
    rw [← Real.exp_nat_mul] at h1
    calc 2 * ((2 * g) ^ l * g) ≤ Real.exp 1 * (Real.exp (L * (3 * X)) * Real.exp (3 * X)) := by
          gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hLtOfLeOfNeEq : (2 : ℝ) ^ (3 * l) ≤ Real.exp (3 * L) := by
    have := h2p (3 * l); push_cast at this; exact this
  have hll : (2 : ℝ) ^ l ≤ Real.exp L := h2p l
  have hl1Aux : (2 : ℝ) ^ (l + 1) ≤ Real.exp (L + 1) := by
    have := h2p (l + 1); push_cast at this; exact this
  have hExpEq_53 : Real.exp (10 * L * (4 * (16 * L * X))) = Real.exp (640 * Q) := by congr 1; ring
  have hinAux : 1 + (d * (2 * ((2 * g) ^ l * g)) + 2 ^ (3 * l) *
      (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
      Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1))) ≤ Real.exp (2 + 2000 * Q) := by
    have hE : Real.exp (1335 * Q + 2) ≤ Real.exp (2000 * Q) := Real.exp_le_exp.2 (by linarith)
    have hu : d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp (2000 * Q) := by
      calc d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp X * Real.exp (1 + 3 * X * (L + 1)) := by gcongr
        _ = Real.exp (X + (1 + 3 * X * (L + 1))) := by simp only [Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have hvAux : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤ Real.exp (2000 * Q) := by
      rw [housePhase]
      calc _ ≤ Real.exp (3 * L) * (Real.exp L * Real.exp (2 + 64 * (L * X))) *
            Real.exp (1000 * Q + 600 * (L * X)) := by gcongr
        _ = Real.exp (3 * L + (L + (2 + 64 * (L * X))) + (1000 * Q + 600 * (L * X))) := by
            simp only [← Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have h1 : 1 ≤ Real.exp (2000 * Q) := Real.one_le_exp (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (2000 * Q)).le
    rw [Real.exp_add]
    linarith
  have cardBaseChange : Real.exp (-4) ≤ 1 / 16 := by
    rw [Real.exp_neg, show (1 : ℝ) / 16 = (16)⁻¹ by norm_num]
    gcongr
    have := h2p 4; norm_num at this; linarith
  have hQ2Aux : Real.exp (-(10 ^ 5 * L ^ 2 * X / 2)) = Real.exp (-(50000 * Q)) := by congr 1; ring
  have hExpEq_26 : Real.exp (-(10 ^ 5 * L ^ 2 * X / 4)) = Real.exp (-(25000 * Q)) := by congr 1; ring
  rw [hQ2Aux, hExpEq_26, hExpEq_53]
  have coefficientNormAux : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
      (Real.exp (-(50000 * Q)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) ≤ 1 / 16 := by
    calc _ ≤ Real.exp (3 * L) * (Real.exp L * Real.exp (2 + 64 * (L * X))) *
          (Real.exp (-(50000 * Q)) * Real.exp
              (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X))))) := by
          gcongr
      _ = Real.exp (3 * L + (L + (2 + 64 * (L * X))) +
          (-(50000 * Q) + (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))))) := by
          simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := cardBaseChange
  have hT2Core : d * 2 ^ (l + 1) * (Real.exp (640 * Q) * (1 + (d * (2 * ((2 * g) ^ l * g)) +
      2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1))))) * 2 ^ (l + 1) *
      (2 * ((2 * g) ^ l * g)) * (Real.exp (-(50000 * Q)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) ≤ 1 / 16 := by
    calc _ ≤ Real.exp X * Real.exp (L + 1) * (Real.exp (640 * Q) * Real.exp (2 + 2000 * Q)) *
          Real.exp (L + 1) * Real.exp (1 + 3 * X * (L + 1)) *
          (Real.exp (-(50000 * Q)) * Real.exp
              (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X))))) := by
          gcongr
      _ = Real.exp (X + (L + 1) + (640 * Q + (2 + 2000 * Q)) + (L + 1) + (1 + 3 * X * (L + 1)) +
          (-(50000 * Q) + (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))))) := by
          simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := cardBaseChange
  have coefficientNormMvPoly : d * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) ≤ 1 / 16 := by
    calc _ ≤ Real.exp X * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) := by gcongr
      _ = Real.exp (X + -(25000 * Q) + 640 * Q) := by simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := cardBaseChange
  linarith
/-- 由多项式不等式推出该结论。 -/
theorem indicatorEqFinrank : ArithAllDegreesFormCond_26 := by
  intro castAddEmbAux primeCond_23 hCD onePtD frobLim hKC F _ _
  classical
  obtain ⟨hl2Aux, hX1, cardAux_132, hSmulNeZeroDistinct, hg1, hg3⟩ := indicatorEqBound_2 F
  set l := indicator2 F with hl
  set X := logAux_4 F with hX
  set d := finrank ℚ F with hd
  set g : ℕ := ⌈8 * indicator2 F * finrank ℚ F * finrankExp F⌉₊ with hg
  obtain ⟨sc, c, hscAux, hfr, hwt⟩ := castAddEmbAux F g (Nat.le_ceil _)
  set G : ℝ := (2 * (g : ℝ)) ^ l * g with hG
  have hG1Core : 1 ≤ G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hg1
  have hG0Aux : 0 < G := by linarith
  obtain ⟨tendstoAux_16, b', hb, hb'⟩ := hfr
  have hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G := by
    intro i J
    have h1 := hwt i J
    have h2 : 1 ≤ Real.exp (Real.log (2 * g) * J.card) :=
      Real.one_le_exp (mul_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _))
    nlinarith [abs_nonneg (c i J : ℝ)]
  set D : ℝ := 16 * l * X with hD
  set A : ℝ := 4 * D with hA
  set Λ : ℝ := 10 ^ 5 * l ^ 2 * X with hΛ
  set expAux_163 : ℝ := Real.exp (-(Λ / 2)) with hValuePos_40
  set hFinSuccEquivCEq : ℝ := Real.exp (-(Λ / 4)) with polynomialAux_120
  set hIntegralBoundEq : ℝ := hFinSuccEquivCEq / (5 * d * D + 1) with hAddBound_32
  have hD0 : 0 < D := by positivity
  have hLogEqBy_35 : 2 ≤ l := by exact_mod_cast hl2Aux
  have hd1Core : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  obtain ⟨hLogBound_121, hActEq_2⟩ := logBound_404 l X d g hLogEqBy_35 hX1 hd1Core cardAux_132 hg1 hg3
  obtain ⟨hExpBound_25, finsuppSingle_53, realAux_47, finrankAux_24, keyAux_7⟩ := expBound_93 l X d hLogEqBy_35 hX1 hd1Core cardAux_132
  have hAddLePow := expAux_102 l X d g hLogEqBy_35 hX1 hd1Core cardAux_132 hg1 hg3
  obtain ⟨s', hLogHeightEqBy_6, hs'⟩ := primeCond_23 F (fun i => valueAux sc (c i)) G D hFinSuccEquivCEq hG1Core ⟨tendstoAux_16, b', hb, hb'⟩ hLogBound_121
    (Real.exp_pos _) hExpBound_25
  let S : Set F := {h | TraceHouseCond (fun i => valueAux sc (c i)) h ∧
    HouseFinrankCond (fun i => valueAux sc (c i)) ((s' : F) * h) hIntegralBoundEq}
  have hCastAddEmb : 0 < hIntegralBoundEq := by positivity
  obtain ⟨a, ha0, integerAux_19, haS⟩ := hCD F S D hFinSuccEquivCEq
      (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * d * G by
      nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)])])
    (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith [show (0 : ℝ) ≤ Λ from by positivity])) (by
    intro t ht hcard
    obtain ⟨h1, h2⟩ := sumMemCard (s' : F) hIntegralBoundEq t fun x hx => ht hx
    refine hs' _ h1 (arithAllDegreesForm_37 h2 ?_)
    rw [hAddBound_32, mul_div_assoc']
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hcard (Real.exp_pos _).le)
  have hHouseEqExpLeExp : house ((a : 𝓞 F) : F) ≤ Real.exp A := integerAux_19.trans (Real.exp_le_exp.2 (by linarith))
  obtain ⟨aevalMemSubm_2, htf, hCastAddEmb_2⟩ := onePtD F a A ha0 hHouseEqExpLeExp
  have modAux : logAux_4 F + Real.log (2 * G) ≤ A := hActEq_2
  obtain ⟨tiA, hti, hValueHb⟩ := frobLim F (fun i => valueAux sc (c i)) G a A hG1Core
      ⟨tendstoAux_16, b', hb, hb'⟩ ha0 hHouseEqExpLeExp modAux
  let s : Fin (l + 1 + 1 + 3 * l + (l + 1)) → 𝓞 F :=
    Fin.append (Fin.append (Fin.append sc (fun _ : Fin 1 => s')) aevalMemSubm_2) tiA
  let e₁ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    ((Fin.castAddEmb 1).trans (Fin.castAddEmb (3 * l))).trans (Fin.castAddEmb (l + 1))
  let k₂ : Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    Fin.castAdd (l + 1) (Fin.castAdd (3 * l) (Fin.natAdd (l + 1) (0 : Fin 1)))
  let e₃ : Fin (3 * l) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    (Fin.natAddEmb (l + 1 + 1) (m := 3 * l)).trans (Fin.castAddEmb (l + 1))
  let e₄ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) := Fin.natAddEmb (l + 1 + 1 + 3 * l)
  have chooseBasisIndex_2 : ∀ j, s (e₁ j) = sc j := fun j => by simp [s, e₁]
  have hsk : s k₂ = s' := by simp [s, k₂]
  have chooseBasisIndex_3 : ∀ j, s (e₃ j) = aevalMemSubm_2 j := fun j => by simp [s, e₃]
  have chooseBasisIndex : ∀ j, s (e₄ j) = tiA j := fun j => by simp [s, e₄]
  have hk₂ : ∀ j, e₁ j ≠ k₂ := fun j h => by
    have := congrArg Fin.val h; simp [e₁, k₂] at this; omega
  have hdisj : ∀ i j, e₁ i ≠ e₄ j := fun i j h => by
    have := congrArg Fin.val h; simp [e₁, e₄] at this; omega
  set AffineHeightSubfieldCond : ℝ := Real.exp (200 * l * X) with independentAux_2
  have hOneLeExpEq : 1 ≤ AffineHeightSubfieldCond := Real.one_le_exp (by positivity)
  have hsh : ∀ i, house ((s i : 𝓞 F) : F) ≤ AffineHeightSubfieldCond := by
    have hSumNeZero : 0 ≤ (l : ℝ) * X := by positivity
    have hLogEqLogLeLog_10 : 2 * X ≤ (l : ℝ) * X := mul_le_mul_of_nonneg_right hl2Aux (by linarith only [hX1])
    have singleIdentity : 3 * X ≤ 200 * (l : ℝ) * X :=
      mul_le_mul_of_nonneg_right (by linarith only [hl2Aux]) (by linarith only [hX1])
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp only [s, Fin.append_left]
          exact (hscAux i).1.trans (hg3.trans (Real.exp_le_exp.2 singleIdentity))
        · simp only [s, Fin.append_left, Fin.append_right]
          exact hLogHeightEqBy_6.trans (Real.exp_le_exp.2 (by simp only [hD]; linarith only [hSumNeZero]))
      · simp only [s, Fin.append_left, Fin.append_right]
        refine (htf j).trans ?_
        calc finrankExp F * Real.exp A ≤ Real.exp X * Real.exp A :=
              mul_le_mul_of_nonneg_right hSmulNeZeroDistinct (Real.exp_pos _).le
          _ = Real.exp (X + A) := by rw [Real.exp_add]
          _ ≤ AffineHeightSubfieldCond := Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [hLogEqLogLeLog_10, hX1])
    · simp only [s, Fin.append_right]
      exact (hti j).trans (Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [hSumNeZero]))
  set C : ℝ := (d : ℝ) ^ 2 * 2 ^ (l + 1) * 8 with hC
  set ProjectiveVarietiesCond_4 : ℝ := AffineHeightSubfieldCond ^ (l + 1 + 1 + 3 * l + (l + 1)) with housePhase
  refine ⟨l + 1 + 1 + 3 * l + (l + 1), s, by omega, hsh, ?_⟩
  have hC0Aux : 0 ≤ C := by positivity
  refine ringOfIntegersBasis s sc e₁ chooseBasisIndex_2 c G hG0Aux hc b' hb hb' expAux_163 C ProjectiveVarietiesCond_4 Λ (Real.exp_pos _) hC0Aux
    (houseLePow s AffineHeightSubfieldCond hOneLeExpEq hsh) ?_ finsuppSingle_53 hKC realAux_47 finrankAux_24
  intro Y ξ η hValueNonneg_21 hKBound_6 hξ
  obtain ⟨h, coneAux_47, hLogEqBy_16⟩ := valueLeFinrank s sc e₁ chooseBasisIndex_2 c G hG0Aux hc b' hb hb' Y ξ η hValueNonneg_21 hξ
  have hnd := valueGt_2 s sc e₁ chooseBasisIndex_2 k₂ hk₂ c G hG0Aux hc b' hb hb' tendstoAux_16 Y ξ η C hValueNonneg_21 hC0Aux hξ h hLogEqBy_16
  rw [hsk] at hnd
  have hS : h ∈ S := ⟨coneAux_47, arithAllDegreesForm_37 hnd (by
    refine le_trans ?_ keyAux_7
    have hs0 := house_nonneg ((s' : 𝓞 F) : F)
    exact mul_le_mul hKBound_6 (by gcongr)
      (mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg hC0Aux hs0)))
      (Real.exp_pos _).le)⟩
  have hδ := haS h hS
  have hAevalIffEval : ∀ J, |((Algebra.trace ℚ F (h * (phaseAux s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤
      η * (1 + C * ProjectiveVarietiesCond_4) := by
    intro J
    have h1 := hLogEqBy_16 ((phaseAux s ∅ J : 𝓞 F) : F)
    have h2 := hξ J
    have h3 := houseLePow s AffineHeightSubfieldCond hOneLeExpEq hsh J
    calc _ ≤ |((Algebra.trace ℚ F (h * (phaseAux s ∅ J : 𝓞 F)) : ℚ) : ℝ) - Y
          ((phaseAux s ∅ J : 𝓞 F) : F)| +
          |Y ((phaseAux s ∅ J : 𝓞 F) : F) - ξ J| := abs_sub_le _ _ _
      _ ≤ η * C * ProjectiveVarietiesCond_4 + η := by
          exact add_le_add ((abs_sub_comm _ _).le.trans
            (h1.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hValueNonneg_21 hC0Aux))))
                ((abs_sub_comm _ _).le.trans h2)
      _ = η * (1 + C * ProjectiveVarietiesCond_4) := by ring
  refine ⟨h, traceRoundMap h fun x => ?_, hLogEqBy_16⟩
  obtain ⟨m, hm⟩ := traceLeFinrank_2 s sc e₁ chooseBasisIndex_2 aevalMemSubm_2 e₃ chooseBasisIndex_3 tiA e₄ chooseBasisIndex hdisj c G hG0Aux hc b'
    hb tendstoAux_16 h coneAux_47 ξ (η * (1 + C * ProjectiveVarietiesCond_4)) hAevalIffEval a hFinSuccEquivCEq hδ (2 ^ l * (Real.exp A + 2)) ProjectiveVarietiesCond_4
    (Real.exp (10 * l * A)) hCastAddEmb_2 (fun J =>
        (houseLePow aevalMemSubm_2 AffineHeightSubfieldCond hOneLeExpEq (fun j => chooseBasisIndex_3 j ▸ hsh (e₃ j)) J).trans
      (pow_le_pow_right₀ hOneLeExpEq (by omega)))
    hValueHb x
  refine ⟨m, hm.trans (le_trans ?_ hAddLePow)⟩
  have hAddEq_168 : η * (1 + C * ProjectiveVarietiesCond_4) ≤ expAux_163 * (1 + C * ProjectiveVarietiesCond_4) :=
    mul_le_mul_of_nonneg_right hKBound_6 (by positivity)
  have hA0Core : 0 ≤ Real.exp A := (Real.exp_pos _).le
  gcongr
end Arithmetic.AllDegreesForm
end
end

/- P.M29504 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding Finset
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明共轭绝对值的上界。 -/
private lemma houseLeB (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  change ‖canonicalEmbedding F x‖ ≤ B
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _
/-- 改写后证明Algebra.trace恒等式。 -/
private lemma traceEqInfinitePlace (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) =
      ∑ w : InfinitePlace F, (mult w : ℝ) * (w.embedding x).re := by
  classical
  have h := congr_arg Complex.re (trace_eq_sum_embeddings (E := ℂ) (K := ℚ) (L := F) (x := x))
  rw [eq_ratCast, Complex.ratCast_re] at h
  rw [h, Complex.re_sum, ← Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun f => (f x).re)
      (fun φ => (φ x).re) fun _ => by simp [RingHom.equivRatAlgHom_apply]]
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ => (φ x).re)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have key : ∀ φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset (F →+* ℂ)),
      (φ x).re = (w.embedding x).re := by
    intro φ hφ
    rw [← (Finset.mem_filter.mp hφ).2]
    rcases embedding_mk_eq φ with h | h <;> rw [h]
    simp [NumberField.ComplexEmbedding.conjugate_coe_eq]
  rw [Finset.sum_congr rfl key, Finset.sum_const, card_filter_mk_eq, nsmul_eq_mul]
omit [NumberField F] in
/-- 改写后证明w.embedding为零。 -/
private lemma embeddingEqZero_2 {w : InfinitePlace F} (hw : IsReal w) (x : F) :
    (w.embedding x).im = 0 := by
  rw [← embedding_of_isReal_apply hw x, Complex.ofReal_im]
/-- 分情形证明所需的a存在。 -/
private lemma genEqEval (τ : InfinitePlace F → ℂ) (hτ : ∀ w, IsReal w → (τ w).im = 0) :
    ∃ a : 𝓞 F, ∀ w : InfinitePlace F, ‖w.embedding (a : F) - τ w‖ ≤ finrankExp F := by
  obtain ⟨u, hu, aevalAux_80⟩ := hnormUnits F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos)
    (by simp) (((fun w => (τ w.1).re), fun w => τ w.1) : mixedSpace F)
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hu
  refine ⟨a, fun w => ?_⟩
  have h := aevalAux_80 w
  rw [mul_one] at h
  by_cases hw : IsReal w
  · rw [normAtPlace_apply_of_isReal hw] at h
    have e1 : τ w = ((τ w).re : ℂ) := Complex.ext (by simp) (by simp [hτ w hw])
    rw [e1, ← embedding_of_isReal_apply hw, ← Complex.ofReal_sub, Complex.norm_real,
      norm_sub_rev]
    simpa [mixedEmbedding_apply_isReal] using h
  · have hc := not_isReal_iff_isComplex.mp hw
    rw [normAtPlace_apply_of_isComplex hc] at h
    rw [norm_sub_rev]
    simpa [mixedEmbedding_apply_isComplex] using h
/-- 按条件分段定义该量。 -/
private def equivFinInfinitePlace_2 (w : InfinitePlace F) (j : ℕ) : ℤ :=
  if ((Fintype.equivFin (InfinitePlace F)) w : ℕ).testBit j then -1 else 1
/-- 由split_ifs推出乘积为一。 -/
private lemma mulEqOne_84 (w : InfinitePlace F) (j : ℕ) :
    equivFinInfinitePlace_2 w j * equivFinInfinitePlace_2 w j = 1 := by
  unfold equivFinInfinitePlace_2; split_ifs <;> norm_num
/-- 化简后证明范数为一。 -/
private lemma normEqOne_18 (w : InfinitePlace F) (j : ℕ) : ‖((equivFinInfinitePlace_2 w j : ℤ) : ℂ)‖ = 1 := by
  unfold equivFinInfinitePlace_2; split_ifs <;> simp
/-- 由整数约束推出基数的上界。 -/
private lemma cardLtIndicatorEq : Fintype.card (InfinitePlace F) < 2 ^ indicator2 F := by
  have h1 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
    rw [← sum_mult_eq]
    calc Fintype.card (InfinitePlace F) = ∑ _w : InfinitePlace F, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun w _ => mult_pos
  have h2 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  calc _ ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := h1.trans h2
    _ < 2 ^ indicator2 F := Nat.pow_lt_pow_right (by norm_num) (by unfold indicator2; omega)
/-- 用反证法证明所需的i存在。 -/
private lemma existsIndicatorEq {w v : InfinitePlace F} (h : w ≠ v) :
    ∃ i : Fin (indicator2 F), equivFinInfinitePlace_2 w i ≠ equivFinInfinitePlace_2 v i := by
  by_contra hNeA
  simp only [not_exists, not_not] at hNeA
  apply h
  apply (Fintype.equivFin (InfinitePlace F)).injective
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < indicator2 F
  · have := hNeA ⟨i, hi⟩
    simp only [equivFinInfinitePlace_2] at this
    rcases Bool.eq_false_or_eq_true (((Fintype.equivFin (InfinitePlace F)) w : ℕ).testBit i)
      with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (((Fintype.equivFin (InfinitePlace F)) v : ℕ).testBit i)
      with h2 | h2 <;> simp_all
  · have h2 : 2 ^ indicator2 F ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le
        (((Fintype.equivFin _) w).2.trans cardLtIndicatorEq) h2),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le
        (((Fintype.equivFin _) v).2.trans cardLtIndicatorEq) h2)]
/-- 由线性关系推出幂的上界。 -/
private lemma sizeBound_8 {t : ℝ} (n : ℕ) (ht : 0 ≤ t) (hnt : n * t ≤ 1) :
    (1 + t) ^ n ≤ 1 + 2 * n * t := by
  have h1 : (1 + t) ^ n ≤ Real.exp (n * t) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) n
  have h0 : (0 : ℝ) ≤ n * t := by positivity
  have h2 := Real.abs_exp_sub_one_le (x := n * t) (by rw [abs_of_nonneg h0]; exact hnt)
  rw [abs_of_nonneg h0] at h2
  linarith [le_abs_self (Real.exp (n * t) - 1)]
/-- 用归纳法证明乘积的上界。 -/
private lemma prodLeCard6 {n : ℕ} (z c : Fin n → ℂ) {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ j, ‖c j‖ ≤ 1) (hz : ∀ j, ‖z j - c j‖ ≤ a) :
    ‖∏ j, z j - ∏ j, c j‖ ≤ (1 + a) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h1 := ih (fun j => z j.succ) (fun j => c j.succ) (fun j => hc _) (fun j => hz _)
    have hc1 : ‖∏ j : Fin n, c j.succ‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hc _)
    have h2 : ‖∏ j : Fin n, z j.succ‖ ≤ (1 + a) ^ n := by
      have := norm_sub_norm_le (∏ j : Fin n, z j.succ) (∏ j : Fin n, c j.succ)
      linarith
    have e : z 0 * ∏ j : Fin n, z j.succ - c 0 * ∏ j : Fin n, c j.succ =
        (z 0 - c 0) * ∏ j : Fin n, z j.succ +
          c 0 * (∏ j : Fin n, z j.succ - ∏ j : Fin n, c j.succ) := by ring
    rw [e]
    calc _ ≤ ‖z 0 - c 0‖ * ‖∏ j : Fin n, z j.succ‖ +
          ‖c 0‖ * ‖∏ j : Fin n, z j.succ - ∏ j : Fin n, c j.succ‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ a * (1 + a) ^ n + 1 * ((1 + a) ^ n - 1) :=
          (add_le_add) (mul_le_mul (hz 0) h2 (norm_nonneg _) ha)
            (mul_le_mul (hc 0) h1 (norm_nonneg _) zero_le_one)
      _ = (1 + a) ^ (n + 1) - 1 := by ring
/-- 整理多项式得乘积恒等式。 -/
private lemma valueEqProd_2 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (a b : Fin r → ℤ) :
    valueAux s (fun J => (∏ j ∈ J, a j) * ∏ j ∈ Jᶜ, b j) = ∏ j, ((a j : R) * s j + b j) := by
  unfold valueAux phaseAux
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [Finset.empty_subset, ↓reduceIte, Finset.sdiff_empty, Finset.compl_eq_univ_sdiff]
  push_cast
  rw [Finset.prod_mul_distrib]
  ring
open Classical in
/-- 按条件分段定义arithAllDegreesForm_44。 -/
private def arithAllDegreesForm_44 (k : Σ w : InfinitePlace F, Fin (mult w)) (v : InfinitePlace F) : ℂ :=
  if v = k.1 then (if (k.2 : ℕ) = 0 then 1 else Complex.I) else 0
/-- 分情形证明和式的上界。 -/
private lemma infinitePlaceLeTrace (b : (Σ w : InfinitePlace F, Fin (mult w)) → F) {G : ℝ} (hG : 0 < G)
    (hErrBd : ∀ v : InfinitePlace F,
      ∑ k, ‖v.embedding (b k) - G * arithAllDegreesForm_44 k v‖ ≤ 3 / 4 * G) (x : F) :
    G / 4 * ∑ w : InfinitePlace F, (mult w : ℝ) * w x ≤
      ∑ k, |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| := by
  set S := ∑ w : InfinitePlace F, (mult w : ℝ) * w x with hSdef
  set M : (Σ w : InfinitePlace F, Fin (mult w)) → ℝ :=
    fun k => (mult k.1 : ℝ) * (k.1.embedding x * arithAllDegreesForm_44 k k.1).re with hMdefA
  set R : (Σ w : InfinitePlace F, Fin (mult w)) → ℝ := fun k => ∑ v, (mult v : ℝ) *
    (v.embedding x * (v.embedding (b k) - G * arithAllDegreesForm_44 k v)).re with hSubmCondEqMaxSubm
  have htrAux : ∀ k, ((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ) = G * M k + R k := by
    intro k
    rw [traceEqInfinitePlace]
    have hGLeMul : G * M k = ∑ v, (mult v : ℝ) * (v.embedding x * (G * arithAllDegreesForm_44 k v)).re := by
      rw [Finset.sum_eq_single k.1]
      · simp only [hMdefA]
        rw [mul_left_comm _ (G : ℂ), Complex.re_ofReal_mul]; ring
      · intro v _ hvAux; simp [arithAllDegreesForm_44, hvAux]
      · simp
    rw [hGLeMul, hSubmCondEqMaxSubm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, show v.embedding x * v.embedding (b k) = v.embedding x * (G * arithAllDegreesForm_44 k v) +
      v.embedding x * (v.embedding (b k) - G * arithAllDegreesForm_44 k v) by ring, Complex.add_re]
    ring
  have hmainA : S ≤ ∑ k, |M k| := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun w _ => ?_
    have hM : ∀ t : Fin (mult w), |M ⟨w, t⟩| = (fun n : ℕ => |(mult w : ℝ) *
        (w.embedding x * (if n = 0 then 1 else Complex.I)).re|) t := fun t => by
      simp only [hMdefA, arithAllDegreesForm_44, ite_true]
    rw [Finset.sum_congr rfl fun t _ => hM t, Fin.sum_univ_eq_sum_range (fun n : ℕ =>
        |(mult w : ℝ) * (w.embedding x * (if n = 0 then 1 else Complex.I)).re|) (mult w),
      ← norm_embedding_eq]
    by_cases hw : IsReal w
    · have hm : mult w = 1 := mult_isReal ⟨w, hw⟩
      rw [hm]
      simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, mul_one, Nat.cast_one,
        one_mul]
      exact le_of_eq (Complex.abs_re_eq_norm.2 (embeddingEqZero_2 hw x)).symm
    · have hm : mult w = 2 := mult_isComplex ⟨w, not_isReal_iff_isComplex.mp hw⟩
      rw [hm]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ↓reduceIte, mul_one,
        one_ne_zero, zero_add, Complex.mul_I_re, Nat.cast_ofNat, abs_mul, abs_neg]
      have := Complex.norm_le_abs_re_add_abs_im (w.embedding x)
      norm_num
      linarith
  have hR : ∀ k, |R k| ≤ ∑ v, (mult v : ℝ) * (v x * ‖v.embedding (b k) - G * arithAllDegreesForm_44 k v‖) := by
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
    calc (mult v : ℝ) * v x * ∑ k, ‖v.embedding (b k) - G * arithAllDegreesForm_44 k v‖
        ≤ (mult v : ℝ) * v x * (3 / 4 * G) := mul_le_mul_of_nonneg_left (hErrBd v) h0
      _ = 3 / 4 * G * (mult v : ℝ) * v x := by ring
  have hk : ∀ k, G * |M k| - |R k| ≤ |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| := by
    intro k
    rw [htrAux, ← abs_of_pos hG, ← abs_mul, abs_of_pos hG]
    have := abs_sub (G * M k + R k) (R k)
    rw [add_sub_cancel_right] at this
    linarith
  calc G / 4 * S = G * S - 3 / 4 * G * S := by ring
    _ ≤ G * ∑ k, |M k| - ∑ k, |R k| := by
        have := mul_le_mul_of_nonneg_left hmainA hG.le
        linarith
    _ = ∑ k, (G * |M k| - |R k|) := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun k _ => hk k
/-- 逐步推得共轭绝对值的上界。 -/
private lemma houseLeInfinitePlace (x : F) : house x ≤ ∑ w : InfinitePlace F, (mult w : ℝ) * w x :=
  houseLeB x (Finset.sum_nonneg fun w _ => by positivity) fun w =>
    calc w x ≤ (mult w : ℝ) * w x := le_mul_of_one_le_left (apply_nonneg w x) one_le_mult
      _ ≤ _ := Finset.single_le_sum (f := fun w => (mult w : ℝ) * w x)
          (fun w _ => by positivity) (Finset.mem_univ w)
/-- 用反证法证明HouseFinrankCond_2。 -/
private lemma finrankToFunGt (b : (Σ w : InfinitePlace F, Fin (mult w)) → 𝓞 F) {G : ℝ}
    (hG : 0 < G) (logMax_18 : ∀ k, house ((b k : 𝓞 F) : F) ≤ 2 * G)
    (hErrBd : ∀ v : InfinitePlace F,
      ∑ k, ‖v.embedding (b k : F) - G * arithAllDegreesForm_44 k v‖ ≤ 3 / 4 * G)
    (κ : Fin (finrank ℚ F) ≃ (Σ w : InfinitePlace F, Fin (mult w))) :
    HouseFinrankCond_2 (fun i => b (κ i)) G := by
  refine ⟨fun i => logMax_18 _, ?_⟩
  have hlowAux := infinitePlaceLeTrace (fun k => (b k : F)) hG hErrBd
  let Φ : F →ₗ[ℚ] (Fin (finrank ℚ F) → ℚ) :=
    { toFun := fun x i => Algebra.trace ℚ F (x * b (κ i))
      map_add' := fun x y => by ext i; simp [add_mul]
      map_smul' := fun c x => by ext i; simp }
  have hsum : ∀ x : F, ∑ k, |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| =
      ∑ i, |((Φ x i : ℚ) : ℝ)| := fun x =>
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
    have hw : InfinitePlace.mk φ x ≤ 0 :=
      (le_mul_of_one_le_left (apply_nonneg _ x) one_le_mult).trans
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
    calc house (e.symm (Pi.single i 1)) * G ≤
        (∑ w : InfinitePlace F, (mult w : ℝ) * w (e.symm (Pi.single i 1))) * G :=
          mul_le_mul_of_nonneg_right (houseLeInfinitePlace _) hG.le
      _ ≤ 4 := by nlinarith
/-- 由split_ifs推出乘积恒等式。 -/
private lemma mulEq_525 {w v : InfinitePlace F} {j : ℕ}
    (h : equivFinInfinitePlace_2 w j ≠ equivFinInfinitePlace_2 v j) : equivFinInfinitePlace_2 w j * equivFinInfinitePlace_2 v j = -1 := by
  unfold equivFinInfinitePlace_2 at *; split_ifs at * <;> simp_all
/-- 由split_ifs推出范数至多为一。 -/
private lemma normLeOneAux_17 (w v : InfinitePlace F) (j : ℕ) :
    ‖(((equivFinInfinitePlace_2 w j * equivFinInfinitePlace_2 v j : ℤ) : ℂ) + 1) / 2‖ ≤ 1 := by
  unfold equivFinInfinitePlace_2; split_ifs <;> norm_num
/-- 按条件分段定义indicatorEq_17。 -/
private def indicatorEq_17 (k : Σ w : InfinitePlace F, Fin (mult w)) : Fin (indicator2 F + 1) → ℤ :=
  Fin.lastCases (if (k.2 : ℕ) = 0 then 0 else 1) (fun j => equivFinInfinitePlace_2 k.1 j)
/-- 按条件分段定义indicatorEq_15。 -/
private def indicatorEq_15 (g : ℕ) (k : Σ w : InfinitePlace F, Fin (mult w)) :
    Fin (indicator2 F + 1) → ℤ :=
  Fin.lastCases (if (k.2 : ℕ) = 0 then (g : ℤ) else 0) (fun _ => (g : ℤ))
/-- 以乘积定义indicatorEq_24。 -/
private def indicatorEq_24 (g : ℕ) (k : Σ w : InfinitePlace F, Fin (mult w)) :
    Finset (Fin (indicator2 F + 1)) → ℤ :=
  fun J => (∏ j ∈ J, indicatorEq_17 k j) * ∏ j ∈ Jᶜ, indicatorEq_15 g k j
open Classical in
/-- 按条件分段定义lastCasesMotive_2。 -/
private def lastCasesMotive_2 (g : ℕ) (j : Fin (indicator2 F + 1)) (v : InfinitePlace F) : ℂ :=
  Fin.lastCases (motive := fun _ => ℂ) (if IsReal v then (g : ℂ) else g * Complex.I)
    (fun i => (equivFinInfinitePlace_2 v i : ℂ) * g) j
/-- 用归纳法证明范数恒等式。 -/
private lemma normEqG (g : ℕ) (j : Fin (indicator2 F + 1)) (v : InfinitePlace F) :
    ‖lastCasesMotive_2 g j v‖ = g := by
  induction j using Fin.lastCases with
  | last => simp only [lastCasesMotive_2, Fin.lastCases_last]; split_ifs <;> simp
  | cast i =>
    have : |((equivFinInfinitePlace_2 v i : ℤ) : ℝ)| = 1 := by unfold equivFinInfinitePlace_2; split_ifs <;> simp
    simp [lastCasesMotive_2, this]
/-- 改写后证明乘积恒等式。 -/
private lemma valueEqProd {r : ℕ} (s : Fin r → 𝓞 F) (a b : Fin r → ℤ) (φ : F →+* ℂ) :
    φ ((valueAux s (fun J => (∏ j ∈ J, a j) * ∏ j ∈ Jᶜ, b j) : 𝓞 F) : F) =
      ∏ j, ((a j : ℂ) * φ (s j) + b j) := by
  rw [valueEqProd_2]; simp [map_prod]
/-- 用归纳法证明范数的上界。 -/
private lemma valuationEq_55 {g : ℕ} (hg : 0 < g) (s : Fin (indicator2 F + 1) → 𝓞 F)
    (hs : ∀ j v, ‖v.embedding (s j : F) - lastCasesMotive_2 g j v‖ ≤ finrankExp F)
    (k : Σ w : InfinitePlace F, Fin (mult w)) (v : InfinitePlace F) :
    ‖v.embedding ((valueAux s (indicatorEq_24 g k) : 𝓞 F) : F) -
        (((2 * g) ^ indicator2 F * g : ℝ) : ℂ) * arithAllDegreesForm_44 k v‖ ≤
      ((2 * g) ^ indicator2 F * g : ℝ) * ((1 + finrankExp F / g) ^ (indicator2 F + 1) - 1) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hgcCore : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hμ : 0 ≤ finrankExp F := (norm_nonneg _).trans (hs 0 v)
  let sc : Fin (indicator2 F + 1) → ℂ := Fin.lastCases (motive := fun _ => ℂ) (g : ℂ)
    (fun _ => 2 * (g : ℂ))
  have hscAux : ∀ j, sc j ≠ 0 := by
    intro j; induction j using Fin.lastCases with
    | last => simpa [sc] using hgcCore
    | cast i => simpa [sc] using hgcCore
  let Z : Fin (indicator2 F + 1) → ℂ := fun j =>
    ((indicatorEq_17 k j : ℂ) * v.embedding (s j) + indicatorEq_15 g k j) / sc j
  let C : Fin (indicator2 F + 1) → ℂ := Fin.lastCases (motive := fun _ => ℂ)
    (if (k.2 : ℕ) = 0 then 1 else lastCasesMotive_2 g (Fin.last _) v / g)
    (fun i => (((equivFinInfinitePlace_2 k.1 i * equivFinInfinitePlace_2 v i : ℤ) : ℂ) + 1) / 2)
  have hembAux : v.embedding ((valueAux s (indicatorEq_24 g k) : 𝓞 F) : F) =
      (((2 * g) ^ indicator2 F * g : ℝ) : ℂ) * ∏ j, Z j := by
    unfold indicatorEq_24
    rw [valueEqProd]
    have h1 : ∀ j, (indicatorEq_17 k j : ℂ) * v.embedding (s j) + indicatorEq_15 g k j = sc j * Z j :=
      fun j => (mul_div_cancel₀ _ (hscAux j)).symm
    rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib, Fin.prod_univ_castSucc]
    simp [sc]
  have hT : arithAllDegreesForm_44 k v = ∏ j, C j := by
    by_cases hvAux : v = k.1
    · rw [arithAllDegreesForm_44, Fin.prod_univ_castSucc]
      simp only [hvAux, ↓reduceIte]
      have h1 : ∀ i : Fin (indicator2 F), C i.castSucc = 1 := by
        intro i
        simp only [C, Fin.lastCases_castSucc, hvAux, mulEqOne_84]
        norm_num
      simp only [h1, Finset.prod_const_one, one_mul, C, Fin.lastCases_last]
      split_ifs with ht
      · rfl
      · have hnr : ¬ IsReal v := by
          intro hr
          have hm : mult k.1 = 1 := mult_isReal ⟨k.1, hvAux ▸ hr⟩
          have := k.2.2
          omega
        simp only [lastCasesMotive_2, Fin.lastCases_last, hnr, ↓reduceIte]
        field_simp
    · obtain ⟨i, hi⟩ := existsIndicatorEq (Ne.symm hvAux)
      rw [arithAllDegreesForm_44]
      simp only [hvAux, ↓reduceIte]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i.castSucc)
      have h' : ((equivFinInfinitePlace_2 k.1 i : ℂ) * equivFinInfinitePlace_2 v i) = -1 := by
        exact_mod_cast mulEq_525 hi
      simp only [C, Fin.lastCases_castSucc, Int.cast_mul, h']
      ring
  have hC : ∀ j, ‖C j‖ ≤ 1 := by
    intro j; induction j using Fin.lastCases with
    | last =>
      simp only [C, Fin.lastCases_last]
      split_ifs with ht
      · simp
      · rw [norm_div, normEqG, Complex.norm_natCast, div_self hg'.ne']
    | cast i =>
      simp only [C, Fin.lastCases_castSucc]
      exact normLeOneAux_17 _ _ _
  have hZImpl : ∀ j, ‖Z j - C j‖ ≤ finrankExp F / g := by
    intro j; induction j using Fin.lastCases with
    | last =>
      have h := hs (Fin.last _) v
      simp only [Z, C, sc, indicatorEq_17, indicatorEq_15, Fin.lastCases_last]
      split_ifs with ht
      · simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_natCast, div_self hgcCore, sub_self,
          norm_zero]
        positivity
      · simp only [Int.cast_one, one_mul, Int.cast_zero, add_zero]
        rw [← sub_div, norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right h hg'.le
    | cast i =>
      have h := hs i.castSucc v
      simp only [lastCasesMotive_2, Fin.lastCases_castSucc] at h
      simp only [Z, C, sc, indicatorEq_17, indicatorEq_15, Fin.lastCases_castSucc]
      have e : ((equivFinInfinitePlace_2 k.1 i : ℂ) * v.embedding (s i.castSucc) + ((g : ℤ) : ℂ)) / (2 * g) -
          (((equivFinInfinitePlace_2 k.1 i * equivFinInfinitePlace_2 v i : ℤ) : ℂ) + 1) / 2 = (equivFinInfinitePlace_2 k.1 i : ℂ) *
            (v.embedding (s i.castSucc) - (equivFinInfinitePlace_2 v i : ℂ) * g) / (2 * g) := by
        field_simp; push_cast; ring
      rw [e, norm_div, norm_mul, normEqOne_18, one_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_ofNat]
      calc _ ≤ finrankExp F / (2 * g) := div_le_div_of_nonneg_right h (by positivity)
        _ ≤ finrankExp F / g := div_le_div_of_nonneg_left hμ hg' (by linarith)
  rw [hembAux, hT, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (prodLeCard6 Z C (by positivity) hC hZImpl)
    (by positivity)
/-- 用归纳法证明indicatorEq_17至多为一。 -/
private lemma indicatorEqLastCases (k : Σ w : InfinitePlace F, Fin (mult w)) (j : Fin (indicator2 F + 1)) :
    |(indicatorEq_17 k j : ℝ)| ≤ 1 := by
  induction j using Fin.lastCases with
  | last => simp only [indicatorEq_17, Fin.lastCases_last]; split_ifs <;> simp
  | cast i => simp only [indicatorEq_17, Fin.lastCases_castSucc]; unfold equivFinInfinitePlace_2; split_ifs <;> simp
/-- 用归纳法证明indicatorEq_15的上界。 -/
private lemma indicatorEqLeG (g : ℕ) (k : Σ w : InfinitePlace F, Fin (mult w))
    (j : Fin (indicator2 F + 1)) : |(indicatorEq_15 g k j : ℝ)| ≤ g := by
  induction j using Fin.lastCases with
  | last => simp only [indicatorEq_15, Fin.lastCases_last]; split_ifs <;> simp
  | cast i => simp [indicatorEq_15]
/-- 用归纳法证明该结论。 -/
theorem finrankFinrankPos_11 : NumberFieldIndicatorEq_2 := by
  intro F _ _ g hg
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (2 : ℝ) ≤ indicator2 F := by
    have : 2 ≤ indicator2 F := by unfold indicator2; omega
    exact_mod_cast this
  have hμ : 0 < finrankExp F := by unfold finrankExp; positivity
  have hg0 : (0 : ℝ) < g := lt_of_lt_of_le (by positivity) hg
  have hCoeffLeN : 0 < g := by exact_mod_cast hg0
  have hDd : 2 ≤ (indicator2 F : ℝ) * finrank ℚ F := by nlinarith
  have hμg : 16 * finrankExp F ≤ g := by nlinarith [mul_le_mul_of_nonneg_right hDd hμ.le]
  set t := finrankExp F / g with ht
  have ht0Aux : 0 ≤ t := by positivity
  have eqnCutSubIff : 8 * indicator2 F * finrank ℚ F * t ≤ 1 := by
    have : 8 * (indicator2 F : ℝ) * finrank ℚ F * t =
        8 * indicator2 F * finrank ℚ F * finrankExp F / g := by
      rw [ht]; ring
    rw [this, div_le_one hg0]
    exact hg
  have hpowA : (1 + t) ^ (indicator2 F + 1) - 1 ≤ 3 / (8 * finrank ℚ F) := by
    have hdt : 0 ≤ (finrank ℚ F : ℝ) * t := by positivity
    have h1 := sizeBound_8 (indicator2 F + 1) ht0Aux (by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hD) hdt, mul_nonneg (sub_nonneg.2 hd) ht0Aux])
    push_cast at h1
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hD) hdt]
  have hex : ∀ j, ∃ a : 𝓞 F, ∀ v : InfinitePlace F,
      ‖v.embedding (a : F) - lastCasesMotive_2 g j v‖ ≤ finrankExp F := by
    intro j
    apply genEqEval
    intro w hw
    induction j using Fin.lastCases with
    | last => simp [lastCasesMotive_2, hw]
    | cast i => simp [lastCasesMotive_2]
  choose s hs using hex
  have hcard : Fintype.card (Σ w : InfinitePlace F, Fin (mult w)) = finrank ℚ F := by
    simp [Fintype.card_sigma, sum_mult_eq]
  let κ := (Fintype.equivFinOfCardEq hcard).symm
  have valuationAlgebraMap_5 := valuationEq_55 hCoeffLeN s hs
  set G : ℝ := (2 * g) ^ indicator2 F * g with hG
  have hG0Aux : 0 < G := by positivity
  have hX : G * ((1 + t) ^ (indicator2 F + 1) - 1) ≤ 3 / 8 * G / finrank ℚ F := by
    rw [mul_comm, div_eq_mul_inv]
    calc ((1 + t) ^ (indicator2 F + 1) - 1) * G ≤ 3 / (8 * finrank ℚ F) * G :=
          mul_le_mul_of_nonneg_right hpowA hG0Aux.le
      _ = 3 / 8 * G * (finrank ℚ F : ℝ)⁻¹ := by field_simp
  have hX1 : G * ((1 + t) ^ (indicator2 F + 1) - 1) ≤ G := by
    refine hX.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨s, fun i => indicatorEq_24 g (κ i), fun i => ⟨?_, fun w => ?_⟩, ?_, fun i J => ?_⟩
  · refine houseLeB _ (by positivity) fun w => ?_
    rw [← norm_embedding_eq]
    have h1 := norm_sub_norm_le (w.embedding (s i : F)) (lastCasesMotive_2 g i w)
    rw [normEqG] at h1
    linarith [hs i w]
  · rw [← norm_embedding_eq]
    have h1 := norm_sub_norm_le (lastCasesMotive_2 g i w) (w.embedding (s i : F))
    rw [norm_sub_rev, normEqG] at h1
    linarith [hs i w]
  · apply finrankToFunGt (fun k => valueAux s (indicatorEq_24 g k)) hG0Aux _ _ κ
    · intro k
      refine houseLeB _ (by positivity) fun v => ?_
      rw [← norm_embedding_eq]
      have h1 := valuationAlgebraMap_5 k v
      have h2 : ‖arithAllDegreesForm_44 k v‖ ≤ 1 := by unfold arithAllDegreesForm_44; split_ifs <;> simp
      have h3 := norm_sub_norm_le (v.embedding ((valueAux s (indicatorEq_24 g k) : 𝓞 F) : F))
        ((G : ℂ) * arithAllDegreesForm_44 k v)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hG0Aux.le] at h3
      nlinarith
    · intro v
      calc ∑ k, ‖v.embedding ((valueAux s (indicatorEq_24 g k) : 𝓞 F) : F) - (G : ℂ) * arithAllDegreesForm_44 k v‖
          ≤ ∑ _k : (Σ w : InfinitePlace F, Fin (mult w)), G * ((1 + t) ^ (indicator2 F + 1) - 1) :=
            Finset.sum_le_sum fun k _ => valuationAlgebraMap_5 k v
        _ = finrank ℚ F * (G * ((1 + t) ^ (indicator2 F + 1) - 1)) := by
            rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        _ ≤ finrank ℚ F * (3 / 8 * G / finrank ℚ F) :=
            mul_le_mul_of_nonneg_left hX (by positivity)
        _ ≤ 3 / 4 * G := by
            rw [mul_div_cancel₀ _ (by positivity)]
            linarith
  · have e1 : Real.exp (Real.log (2 * g) * J.card) = (2 * g) ^ J.card := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
    have e2 : (2 * (g : ℝ)) ^ J.card = ∏ _j ∈ J, (2 * (g : ℝ)) := (Finset.prod_const _).symm
    rw [e1]
    simp only [indicatorEq_24]
    push_cast
    rw [e2, abs_mul, Finset.abs_prod, Finset.abs_prod]
    calc (∏ j ∈ J, |(indicatorEq_17 (κ i) j : ℝ)|) * (∏ j ∈ Jᶜ, |(indicatorEq_15 g (κ i) j : ℝ)|) *
          ∏ _j ∈ J, (2 * (g : ℝ))
        = (∏ j ∈ J, (|(indicatorEq_17 (κ i) j : ℝ)| * (2 * g))) *
            ∏ j ∈ Jᶜ, |(indicatorEq_15 g (κ i) j : ℝ)| := by
          rw [Finset.prod_mul_distrib (s := J) (f := fun j => |(indicatorEq_17 (κ i) j : ℝ)|)
            (g := fun _ => 2 * (g : ℝ))]
          ring
      _ ≤ (∏ _j ∈ J, (2 * (g : ℝ))) * ∏ _j ∈ Jᶜ, (2 * (g : ℝ)) := by
          refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_)
            (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_)
            (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
          · nlinarith [indicatorEqLastCases (κ i) j]
          · linarith [indicatorEqLeG g (κ i) j]
      _ = 2 * ((2 * g) ^ indicator2 F * g) := by
          rw [Finset.prod_mul_prod_compl, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring
end Arithmetic.AllDegreesForm
end
end

/- P.M63793 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
/-- 改写后证明共轭绝对值的上界。 -/
private theorem houseBound {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    (x : F) : w x ≤ house x := by
  rw [← w.norm_embedding_eq x]
  exact norm_embedding_le_house x w.embedding
/-- 改写后证明共轭绝对值的上界。 -/
private theorem houseLeX {F : Type} [Field F] [NumberField F] {x : F}
    {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  rw [house, canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h _
/-- 改写后证明logRootDiscriminant非负。 -/
private theorem valueNonneg_11 (F : Type) [Field F] [NumberField F] :
    0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h
/-- 由多项式不等式推出维数的上界。 -/
private theorem unfoldFinrankLe (F : Type) [Field F] [NumberField F] :
    2 ≤ finrankExp F := by
  unfold finrankExp
  have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h2 : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp (valueNonneg_11 F)
  have h3 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ h1
  nlinarith
/-- 用反证法证明house。 -/
private theorem houseBound_24 (hb : NumberFieldFinrankExpCond) (F : Type) [Field F] [NumberField F]
    {R : ℝ} (hR : 0 < R) : {x : 𝓞 F | house (x : F) ≤ R}.Finite := by
  by_contra h
  have hc := hb F R hR.le
  rw [Set.Infinite.ncard h, Nat.cast_zero] at hc
  have hμ := unfoldFinrankLe F
  have : 0 < (R / (4 * finrankExp F)) ^ finrank ℚ F := by positivity
  linarith
/-- 由多项式不等式推出指数的上界。 -/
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
/-- 由多项式不等式推出指数的上界。 -/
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
/-- 由多项式不等式推出指数的上界。 -/
private theorem expStrictBound_2 {A μ L D : ℝ} (hA : 2 ≤ A) (hμ : 2 ≤ μ) (hL : 0 ≤ L)
    (hD : 2 * Real.log A + 2 * (Real.log (3 * μ) + L) + 5 ≤ D) :
    A ^ 2 * (1 + 8 * Real.exp (6 * D)) < Real.exp (7 * D) / 2 / (4 * μ) := by
  have hA0Core : 0 < A := by linarith
  have h3μ : 0 < 3 * μ := by linarith
  have hExpEqBy_37 : A * A * (3 * μ * (3 * μ)) * Real.exp 5 ≤ Real.exp D := by
    have h := Real.exp_le_exp.mpr (show (Real.log A + Real.log A) +
      (Real.log (3 * μ) + Real.log (3 * μ)) + 5 ≤ D by linarith)
    simp only [Real.exp_add, Real.exp_log hA0Core, Real.exp_log h3μ] at h
    linarith
  have h5 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp 5]
  have hμA : 0 < μ * A ^ 2 := by positivity
  have s1 : A * A * (3 * μ * (3 * μ)) * 6 ≤ A * A * (3 * μ * (3 * μ)) * Real.exp 5 :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  have s2 : 72 * μ * A ^ 2 < A * A * (3 * μ * (3 * μ)) * 6 := by
    nlinarith [mul_le_mul_of_nonneg_left hμ hμA.le]
  have hlACore := Real.log_nonneg (show (1 : ℝ) ≤ A by linarith)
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
/-- 整理多项式得TraceHouseCond。 -/
private theorem arithAllDegreesForm_56 {ι : Type} (b : ι → 𝓞 F) (x : 𝓞 F) {z : F}
    (hz : TraceHouseCond (id : 𝓞 F → 𝓞 F) z) : TraceHouseCond b ((x : F) * z) := fun i => by
  obtain ⟨m, hm⟩ := hz (x * b i)
  exact ⟨m, by rw [← hm]; congr 1; simp only [id]; push_cast; ring⟩
/-- 整理多项式得TraceHouseCond。 -/
private theorem addMulMapAddMap {ι : Type} {b : ι → 𝓞 F} {x y : F} (hx : TraceHouseCond b x)
    (hy : TraceHouseCond b y) : TraceHouseCond b (x + y) := fun i => by
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩
/-- 整理多项式得TraceHouseCond。 -/
private theorem subMulMapSubMap {ι : Type} {b : ι → 𝓞 F} {x y : F} (hx : TraceHouseCond b x)
    (hy : TraceHouseCond b y) : TraceHouseCond b (x - y) := fun i => by
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩
end Dual
/-- 用反证法证明指数的上界。 -/
private theorem houseLeCard_3 (hb : NumberFieldFinrankExpCond) (hi : NumberFieldIdealCond_7) (hn : NumberFieldHouseCond_4)
    (hm : NumberFieldExpCond_6) {F : Type} [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (T : Finset F) (hT : ∀ l, TraceHouseCond b l → ∃ t ∈ T, TraceHouseCond (id : 𝓞 F → 𝓞 F) (l - t))
    (t : F) {D ε : ℝ} (hε : 0 < ε)
    (finsuppSingle_53 : 8 * Real.exp (7 * D) * ε < Real.exp (-logRootDiscriminant F))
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
    obtain ⟨hsICore, hst⟩ := hLogBd36 s hs hη
    refine ⟨hsICore, fun w => aLeExp (by positivity) hR0Aux.le hε
      ((houseBound w _).trans hs) ?_⟩
    rw [← map_mul]
    exact (houseBound w _).trans hst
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
  have hClosedBallMembership : 0 ≤ (∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ) :=
    div_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (kAux w) _) (Nat.cast_nonneg _)
  have oneLeExpExp : ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹) ≤
      2 * Real.exp (6 * D) := by
    calc _ ≤ ((2 * Real.exp (6 * D)) ^ finrank ℚ F) ^ ((finrank ℚ F : ℝ)⁻¹) :=
          Real.rpow_le_rpow hClosedBallMembership hkeyAux (by positivity)
      _ = _ := Real.pow_rpow_inv_natCast (by positivity) hd0Aux
  refine (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)).trans
    ((hi F I ρ hI kAux).trans (pow_le_pow_left₀ (by positivity) ?_ _))
  linarith
/-- 用反证法证明该结论。 -/
theorem valueNonnegFinrank : ArithAllDegreesFormCond_64 := by
  intro hb hc hi hn hm F _ _ b G D ε hG hbG hD hε hPowEqMulLeMulOfNonnegLeft_6
  classical
  obtain ⟨T, isPreconnected12, hEqAux_35, hT⟩ := hc F b G hbG
  have hL := valueNonneg_11 F
  have hμ := unfoldFinrankLe F
  have hd1Core : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hd0Aux : finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  have hA : 2 ≤ 2 * (finrank ℚ F : ℝ) * G := by nlinarith
  have hLogLeAdd_3 := Real.log_nonneg (show (1 : ℝ) ≤ 2 * finrank ℚ F * G by linarith)
  have hLogEq_5 := Real.log_nonneg (show (1 : ℝ) ≤ 3 * finrankExp F by linarith)
  unfold logAux_4 at hD
  have finsuppSingle_53 : 8 * Real.exp (7 * D) * ε < Real.exp (-logRootDiscriminant F) :=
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
    refine ⟨h - (s : F) * (g - t), subMulMapSubMap hh (arithAllDegreesForm_56 b s hgt), ?_⟩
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
      exact addMulMapAddMap h (arithAllDegreesForm_56 id x hgt)
    · intro h
      have h' := subMulMapSubMap h (arithAllDegreesForm_56 id x hgt)
      rwa [mul_add, add_sub_cancel_right] at h'
  · rw [show g - (y + (g - t)) = t - y by ring]
    exact hsum
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明LinearIndependent。 -/
private theorem linearIndependentAux_14 {v w : Fin (finrank ℚ F) → F}
    (h : ∀ i j, Algebra.trace ℚ F (v i * w j) = if i = j then 1 else 0) :
    LinearIndependent ℚ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have := congrArg (fun x => Algebra.trace ℚ F (x * w j)) hc
  simpa [Finset.sum_mul, map_sum, smul_mul_assoc, h] using this
/-- 改写后证明v.repr恒等式。 -/
private theorem reprEqTrace (v : Basis (Fin (finrank ℚ F)) ℚ F)
    (w : Fin (finrank ℚ F) → F)
    (h : ∀ i j, Algebra.trace ℚ F (v i * w j) = if i = j then 1 else 0)
    (x : F) (i : Fin (finrank ℚ F)) : v.repr x i = Algebra.trace ℚ F (x * w i) := by
  have key : Algebra.trace ℚ F ((∑ j, v.repr x j • v j) * w i) = v.repr x i := by
    simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, h, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [v.sum_repr] at key
  exact key.symm
/-- 用归纳法证明TraceHouseCond。 -/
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
/-- 改写后证明属于AddSubgroup.closure。 -/
private theorem gMemAddSubgroup_2 (v : Basis (Fin (finrank ℚ F)) ℚ F)
    (w : Fin (finrank ℚ F) → 𝓞 F)
    (h : ∀ i j, Algebra.trace ℚ F (v i * (w j : F)) = if i = j then 1 else 0) {g : F}
    (hg : TraceHouseCond w g) : g ∈ AddSubgroup.closure (Set.range v) := by
  rw [← v.sum_repr g]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  obtain ⟨m, hm⟩ := hg i
  rw [reprEqTrace v (fun j => (w j : F)) h g i, hm, Int.cast_smul_eq_zsmul]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) m
/-- 逐步推得Algebra.trace的上界。 -/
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
/-- 由线性关系推出判别式的上界。 -/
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
/-- 逐点验证该结论。 -/
theorem finrankFinrankPos_10 : NumberFieldFinrankCond_158 := by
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
  have hbbCore : ∀ i, bbA i = b' i := fun i => by simp [bbA]
  have hbf : ⇑coeffEqSign = fun i => (b i : F) := by ext i; simp [coeffEqSign]
  have hTraceEq_10 : ∀ i j, Algebra.trace ℚ F (bbA i * (b j : F)) = if i = j then 1 else 0 := by
    intro i j
    rw [hbbCore]
    exact hSpanGtWithLp i j
  let rulesCore : Basis (Fin (finrank ℚ F)) ℚ F :=
    (integralBasis F).reindex ((integralBasis F).indexEquiv bbA)
  let Bd : Basis (Fin (finrank ℚ F)) ℚ F :=
    (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) rulesCore
  have hBd : ∀ i j, Algebra.trace ℚ F (rulesCore i * Bd j) = if i = j then 1 else 0 := by
    intro i j
    have := LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate ℚ F) rulesCore j i
    rw [Algebra.traceForm_apply, mul_comm] at this
    exact this
  have hByEq_329 : ∀ j, TraceHouseCond (id : 𝓞 F → 𝓞 F) (Bd j) := by
    intro j y
    refine ⟨(RingOfIntegers.basis F).repr y (((integralBasis F).indexEquiv bbA).symm j), ?_⟩
    change Algebra.trace ℚ F (Bd j * (y : F)) = _
    rw [mul_comm, ← reprEqTrace rulesCore Bd hBd]
    simp [rulesCore]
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
  have hA : Matrix.mulVec ((bbA.toMatrix Bd).map (algebraMap ℚ F)) ⇑rulesCore = fun i => (b i : F) := by
    funext i
    conv_rhs => rw [← rulesCore.sum_repr (b i : F)]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Basis.toMatrix_apply,
      Algebra.smul_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [reprEqTrace bbA (fun j => (b j : F)) hTraceEq_10, reprEqTrace rulesCore Bd hBd,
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

/- P.M09889 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
/-- 化简后证明phaseAux恒等式。 -/
private lemma phaseEqProd_2 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    phaseAux s ∅ J = ∏ i ∈ J, s i := by
  simp [phaseAux]
/-- 按条件分段定义preimageInjective_2。 -/
private def preimageInjective_2 {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) : ℤ :=
  if (J.preimage f f.injective.injOn).map f = J then c (J.preimage f f.injective.injOn) else 0
/-- 化简后证明preimageInjective_2恒等式。 -/
private lemma preimageInjectiveEq {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin a)) : preimageInjective_2 f c (J.map f) = c J := by
  simp [preimageInjective_2, Finset.preimage_map]
/-- 由定义得preimageInjective_2为零。 -/
private lemma preimageInjectiveEqZero {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) (hJA : ¬ ∃ J₀ : Finset (Fin a), J₀.map f = J) : preimageInjective_2 f c J = 0 := by
  unfold preimageInjective_2
  split_ifs with h
  · exact absurd ⟨_, h⟩ hJA
  · rfl
/-- 改写后证明valueAux恒等式。 -/
private lemma valueEq_29 {R : Type} [CommRing R] {a b : ℕ} (f : Fin a ↪ Fin b)
    (s : Fin b → R) (c : Finset (Fin a) → ℤ) : valueAux s (preimageInjective_2 f c) = valueAux (s ∘ f) c := by
  unfold valueAux
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.map (Finset.mapEmbedding f).toEmbedding))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, preimageInjectiveEq,
      phaseEqProd_2, Finset.prod_map, Function.comp_apply]
  · intro J _ hJA
    rw [preimageInjectiveEqZero f c J, Int.cast_zero, zero_mul]
    rintro ⟨J₀, rfl⟩
    exact hJA (Finset.mem_map_of_mem _ (Finset.mem_univ J₀))
/-- 分情形证明ExpCard。 -/
private lemma preimageInjective {a b : ℕ} (f : Fin a ↪ Fin b) {c : Finset (Fin a) → ℤ}
    {ℓ B : ℝ} (hB : 0 ≤ B) (h : ExpCard ℓ c B) : ExpCard ℓ (preimageInjective_2 f c) B := by
  intro J
  by_cases hJA : ∃ J₀ : Finset (Fin a), J₀.map f = J
  · obtain ⟨J₀, rfl⟩ := hJA
    rw [preimageInjectiveEq, Finset.card_map]
    exact h J₀
  · rw [preimageInjectiveEqZero f c J hJA]
    simpa using hB
/-- 由线性关系推出Λ'。 -/
private lemma expExpLeExp_2 {F : Type} [Field F] [NumberField F] {r : ℕ}
    {s : Fin r → 𝓞 F} {Λ Λ' : ℝ} (h : NumberFieldLiftValueHouseData s Λ) (hΛ : Λ ≤ Λ') :
    NumberFieldLiftValueHouseData s Λ' := by
  have he : Real.exp Λ ≤ Real.exp Λ' := Real.exp_le_exp.mpr hΛ
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨c, hc, hle⟩ := h.lift x
    refine ⟨c, hc, fun J => (hle J).trans ?_⟩
    have : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
    gcongr
  · obtain ⟨c, hc, hle⟩ := h.opTgt x hx
    exact ⟨c, hc, fun J => (hle J).trans he⟩
/-- 改写后证明两项恒等式。 -/
private lemma ringOfIntegersCoeEqAlgebraMapEq {F : Type} [Field F] (u : ℤ) :
    ((u : 𝓞 F) : F) = (u : F) := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_intCast]
/-- 改写后证明和式恒等式。 -/
private lemma addEq_577 {F : Type} [Field F] (x : 𝓞 F) (u : ℤ) :
    ((x + u : 𝓞 F) : F) = (x : F) + u := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_intCast]
/-- 取houseAux_2为K + 1 + ⌈house (x : F)⌉。 -/
private def houseAux_2 {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) : ℤ :=
  K + 1 + ⌈house (x : F)⌉
/-- 由线性关系推出和式不等。 -/
private lemma houseNeU {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) (u : ℤ)
    (hu : |u| ≤ K) : x + (houseAux_2 K x : 𝓞 F) ≠ u := by
  intro h
  have hF : (x : F) = ((u - houseAux_2 K x : ℤ) : F) := by
    have := congrArg (fun y : 𝓞 F => (y : F)) h
    rw [addEq_577, ringOfIntegersCoeEqAlgebraMapEq] at this
    push_cast
    linear_combination this
  have hh := congrArg house hF
  rw [house_intCast] at hh
  have hc : house (x : F) ≤ (⌈house (x : F)⌉ : ℝ) := Int.le_ceil _
  have hu' : (u : ℝ) ≤ K := by
    have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
    linarith [le_abs_self (u : ℝ)]
  have habs : ((houseAux_2 K x : ℤ) : ℝ) - u ≤ |(u : ℝ) - houseAux_2 K x| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  push_cast at hh
  simp only [houseAux_2] at habs hh
  push_cast at habs hh
  linarith
/-- 由线性关系推出houseAux_2的上界。 -/
private lemma houseHouseNonneg {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    |(houseAux_2 K x : ℝ)| ≤ house (x : F) + K + 2 := by
  have h0 : 0 ≤ house (x : F) := house_nonneg _
  have hc0 : (0 : ℝ) ≤ ⌈house (x : F)⌉ := by exact_mod_cast Int.ceil_nonneg h0
  have hc1 : (⌈house (x : F)⌉ : ℝ) < house (x : F) + 1 := Int.ceil_lt_add_one _
  unfold houseAux_2
  push_cast
  rw [abs_of_nonneg (by positivity)]
  linarith
/-- 由线性关系推出共轭绝对值的上界。 -/
private lemma houseBound_22 {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    house (((x + (houseAux_2 K x : 𝓞 F) : 𝓞 F)) : F) ≤ 2 * house (x : F) + K + 2 := by
  have h := house_add_le (x : F) ((houseAux_2 K x : ℤ) : F)
  rw [house_intCast] at h
  have := houseHouseNonneg K x
  rw [addEq_577]
  push_cast at h
  linarith
/-- 由多项式不等式推出乘积的上界。 -/
private lemma addLeMul_30 {H X Y g : ℝ} (hH : H ≤ X) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hg : Real.exp 1 * X * Y ≤ g) : 2 * H + Y + 1 ≤ 2 * g := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY),
    mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ X * Y)]
/-- 由div_nonneg推出logRootDiscriminant非负。 -/
private lemma rootDiscriminantNonneg (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)
/-- 由finrank_pos推出维数的上界。 -/
private lemma finrankBound_31 (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
/-- 由多项式不等式推出logAux_4至少为一。 -/
private lemma oneBound_57 (F : Type) [Field F] [NumberField F] :
    1 ≤ logAux_4 F := by
  have hl := rootDiscriminantNonneg F
  have hn := finrankBound_31 F
  have h6Aux : (6 : ℝ) ≤ 3 * finrankExp F := by
    unfold finrankExp
    nlinarith [Real.one_le_exp hl, mul_le_mul hn hn zero_le_one (by linarith)]
  have h1 : (1 : ℝ) < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  unfold logAux_4
  linarith [Real.log_le_log (by norm_num) h6Aux]
/-- 由多项式不等式推出维数的上界。 -/
private lemma finrankLeExp_6 (F : Type) [Field F] [NumberField F] :
    (finrank ℚ F : ℝ) ≤ Real.exp (logAux_4 F) ∧
      finrankExp F ≤ Real.exp (logAux_4 F) := by
  have hl := rootDiscriminantNonneg F
  have hn := finrankBound_31 F
  have hc : 0 < finrankExp F := by unfold finrankExp; positivity
  have he : Real.exp (logAux_4 F) = 3 * finrankExp F * Real.exp (logRootDiscriminant F) := by
    unfold logAux_4
    rw [Real.exp_add, Real.exp_log (by positivity)]
  have h1 := Real.one_le_exp hl
  have hcnAux : (finrank ℚ F : ℝ) ≤ finrankExp F := by
    unfold finrankExp
    nlinarith [mul_le_mul hn hn zero_le_one (by linarith)]
  constructor <;> nlinarith
/-- 由多项式不等式推出对数的上界。 -/
private lemma logLeIndicatorEq (F : Type) [Field F] [NumberField F] :
    1 + Real.log (finrank ℚ F) ≤ indicator2 F := by
  have hn := finrankBound_31 F
  have hp : (finrank ℚ F : ℝ) ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) (finrank ℚ F)
  have hl : Real.log (finrank ℚ F) ≤ Nat.clog 2 (finrank ℚ F) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hp
  have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h0 : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F) := Nat.cast_nonneg _
  unfold indicator2
  push_cast
  nlinarith
/-- 由多项式不等式推出维数的上界。 -/
private lemma indicatorEqLeExp (F : Type) [Field F] [NumberField F] :
    8 * indicator2 F * finrank ℚ F * finrankExp F ≤
      Real.exp (10 * indicator2 F * logAux_4 F) := by
  obtain ⟨hn, hc⟩ := finrankLeExp_6 F
  have hD := oneBound_57 F
  have hd : (2 : ℝ) ≤ indicator2 F := by
    have : 2 ≤ indicator2 F := Nat.le_add_left 2 _
    exact_mod_cast this
  have h8Aux : (8 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
  have hdd : (indicator2 F : ℝ) ≤ Real.exp (indicator2 F * logAux_4 F) := by
    have := Real.add_one_le_exp ((indicator2 F : ℝ) * logAux_4 F)
    nlinarith
  calc 8 * (indicator2 F : ℝ) * finrank ℚ F * finrankExp F
      ≤ Real.exp 7 * Real.exp (indicator2 F * logAux_4 F) * Real.exp (logAux_4 F) *
          Real.exp (logAux_4 F) := by
        gcongr
        unfold finrankExp
        have := rootDiscriminantNonneg F
        positivity
    _ = Real.exp (7 + indicator2 F * logAux_4 F + logAux_4 F + logAux_4 F) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (10 * indicator2 F * logAux_4 F) := by
        apply Real.exp_le_exp.mpr
        nlinarith
/-- 由多项式不等式推出乘积的上界。 -/
private lemma addLeLam_2 {d D L : ℝ} (hd : 2 ≤ d) (hD : 1 ≤ D) (hDL : D ≤ L) :
    1 + 200 * d * D + (L - D) ≤ 300 * d * L ∧ 10 * d * D ≤ 300 * d * L ∧
      3 * D ≤ 200 * d * D ∧ 1 ≤ 300 * d * L ∧
      (300 * d * L + 2) * (9 * d) ≤ 10 ^ 5 * d ^ 2 * L ∧ 10 ^ 5 * d ^ 2 * D ≤ 10 ^ 5 * d ^ 2 * L ∧
      10 * (10 ^ 5 * d ^ 2 * L) + 5 ≤ 2 * 10 ^ 6 * d ^ 2 * L ∧
      D + 4 * d ^ 2 + 9 * d ≤ 2 * 10 ^ 6 * d ^ 2 * L := by
  have h1 : 2 ≤ d * D := by nlinarith
  have h3 : d * D ≤ d * L := mul_le_mul_of_nonneg_left hDL (by linarith)
  have h4 : 4 ≤ d ^ 2 := by nlinarith
  have h5 : d ≤ d ^ 2 := by nlinarith
  have h6Aux : d ^ 2 ≤ d ^ 2 * L := le_mul_of_one_le_right (by positivity) (by linarith)
  have h7 : d ^ 2 * D ≤ d ^ 2 * L := mul_le_mul_of_nonneg_left hDL (by positivity)
  have h8Aux : d ≤ d * L := le_mul_of_one_le_right (by linarith) (by linarith)
  have h9Aux : d ^ 2 * L = d * (d * L) := by ring
  have h10Aux : d * L ≤ d * (d * L) := le_mul_of_one_le_left (by linarith) (by linarith)
  have h11Core : L ≤ d * L := le_mul_of_one_le_left (by linarith) (by linarith)
  have h12 : D ≤ d * D := le_mul_of_one_le_left (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, by linarith, by linarith,
    by linarith⟩
  nlinarith
/-- 逐点验证该结论。 -/
theorem indicatorEqLeAddLeft : ArithAllDegreesFormCond_24 := by
  intro hNS hCF hSE F _ _ K θ hθ
  obtain ⟨r₀, s₀, hr₀, hs₀, hHouse_21⟩ := hNS F
  have hd2Core : 2 ≤ indicator2 F := Nat.le_add_left 2 _
  have hd : (2 : ℝ) ≤ indicator2 F := by exact_mod_cast hd2Core
  have hD := oneBound_57 F
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hK : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg hK1
  set L : ℝ := logAux_4 F + Real.log ((K : ℝ) + 1) with hL
  have hL1Aux : 1 ≤ L := by linarith
  obtain ⟨oneLeNorm, hTuple, hHouse_14, hHouse_19, hHouse_20, hHouse_22, hHouse_24, hHouse_18⟩ :=
    addLeLam_2 (d := (indicator2 F : ℝ)) (D := logAux_4 F) (L := L) hd hD (by linarith)
  set A : ℝ := 300 * indicator2 F * L with hA
  set g : ℕ := ⌈Real.exp A⌉₊ with hg
  have hgA : Real.exp A ≤ g := Nat.le_ceil _
  have hExpEqCeilLtAddOne_3 : (g : ℝ) < Real.exp A + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hbig : Real.exp 1 * Real.exp (200 * indicator2 F * logAux_4 F) * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ hgA
    rw [← Real.exp_log (by linarith : (0 : ℝ) < (K : ℝ) + 1), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hX1 : 1 ≤ Real.exp (200 * indicator2 F * logAux_4 F) := Real.one_le_exp (by positivity)
  have he2Core : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hXY : 1 ≤ Real.exp (200 * indicator2 F * logAux_4 F) * ((K : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le hX1 hK1
  have he1 : Real.exp 1 ≤ g := by
    refine le_trans ?_ hbig
    rw [mul_assoc]
    exact le_mul_of_one_le_right (Real.exp_pos 1).le hXY
  have h2K : 2 * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ hbig
    have hZModEqLinearCombination : 2 ≤ Real.exp 1 * Real.exp (200 * indicator2 F * logAux_4 F) := by
      have := mul_le_mul he2Core hX1 zero_le_one (Real.exp_pos 1).le
      linarith
    exact mul_le_mul_of_nonneg_right hZModEqLinearCombination (by linarith)
  have hToNatEq : 2 * (K : ℝ) < g := by linarith
  have hg1 : (1 : ℝ) ≤ g := by linarith
  have hFieldTermLeMul : 8 * indicator2 F * finrank ℚ F * finrankExp F ≤ (g : ℝ) := by
    refine (indicatorEqLeExp F).trans (le_trans ?_ hgA)
    apply Real.exp_le_exp.mpr
    linarith
  obtain ⟨t, c, ht, hframe, finrankAux_23⟩ := hCF F g hFieldTermLeMul
  set ℓ : ℝ := Real.log (2 * (g : ℝ)) with hℓ
  have hExpEqExpLog_3 : Real.exp ℓ = 2 * g := Real.exp_log (by positivity)
  have hLogEqLeTrans : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hExpEqExpLeExp_3 : ℓ ≤ A + 2 := by
    rw [hℓ, Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hA2 : (2 : ℝ) ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
    have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos A).le
    linarith
  let v₀ : Fin r₀ → ℤ := fun i => houseAux_2 K (s₀ i)
  let s' : Fin (r₀ + (indicator2 F + 1) + 1) → 𝓞 F :=
    Fin.append (Fin.append (fun i => s₀ i + (v₀ i : 𝓞 F)) t)
      (fun _ : Fin 1 => θ + (houseAux_2 K θ : 𝓞 F))
  let e₀ : Fin r₀ ↪ Fin (r₀ + (indicator2 F + 1) + 1) :=
    ⟨fun i => Fin.castAdd 1 (Fin.castAdd (indicator2 F + 1) i), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  let e₁ : Fin (indicator2 F + 1) ↪ Fin (r₀ + (indicator2 F + 1) + 1) :=
    ⟨fun j => Fin.castAdd 1 (Fin.natAdd r₀ j), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  have hs'₀ : ∀ i, s' (Fin.castAdd 1 (Fin.castAdd (indicator2 F + 1) i)) = s₀ i + (v₀ i : 𝓞 F) :=
    fun i => by simp only [s', Fin.append_left]
  have hCastAddEq : ∀ j, s' (Fin.castAdd 1 (Fin.natAdd r₀ j)) = t j := fun j => by
    simp only [s', Fin.append_left, Fin.append_right]
  have hNatAddEqHouse : s' (Fin.natAdd (r₀ + (indicator2 F + 1)) 0) = θ + (houseAux_2 K θ : 𝓞 F) := by
    simp [s', Fin.append_right]
  have hIcoMem : house ((θ : 𝓞 F) : F) ≤ Real.exp (200 * indicator2 F * logAux_4 F) :=
    hθ.trans (Real.exp_le_exp.mpr (by linarith))
  have hAddLeFoldl : ∀ x : 𝓞 F, house (x : F) ≤ Real.exp (200 * indicator2 F * logAux_4 F) →
      2 * house (x : F) + K + 2 ≤ 2 * g := fun x hx => by
    have := addLeMul_30 hx hX1 hK1 hbig
    linarith
  have logMax_18 : ∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ := by
    intro i
    rw [hExpEqExpLog_3]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact (houseBound_22 K (s₀ i)).trans (hAddLeFoldl _ (hs₀ i))
      · rw [hCastAddEq j]
        exact (ht j).1
    · rw [Subsingleton.elim j 0, hNatAddEqHouse]
      exact (houseBound_22 K θ).trans (hAddLeFoldl _ hIcoMem)
  set Λ₁ : ℝ := 10 ^ 5 * (indicator2 F : ℝ) ^ 2 * L with cardAux_133
  have hr' : ((r₀ + (indicator2 F + 1) + 1 : ℕ) : ℝ) ≤ 9 * indicator2 F := by
    have : r₀ + (indicator2 F + 1) + 1 ≤ 9 * indicator2 F := by omega
    exact_mod_cast this
  have hMulBound_27 : ℓ * ((r₀ + (indicator2 F + 1) + 1 : ℕ) : ℝ) ≤ Λ₁ := by
    have h0 : (0 : ℝ) ≤ ((r₀ + (indicator2 F + 1) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ℓ * ((r₀ + (indicator2 F + 1) + 1 : ℕ) : ℝ) ≤ (A + 2) * (9 * indicator2 F) := by
          gcongr
      _ ≤ Λ₁ := by rw [hA, cardAux_133]; exact hHouse_20
  have hHouse_9 : NumberFieldLiftValueHouseData s₀ Λ₁ := expExpLeExp_2 hHouse_21 (by rw [cardAux_133]; exact hHouse_22)
  have hSysEq : NumberFieldLiftValueHouseData s' (10 * Λ₁ + 5) :=
    hSE F r₀ _ s₀ s' e₀ v₀ Λ₁ ℓ hHouse_9 (fun i => hs'₀ i) hLogEqLeTrans hMulBound_27
      (fun i => by
        rw [hExpEqExpLog_3]
        have := houseHouseNonneg K (s₀ i)
        have := hAddLeFoldl _ (hs₀ i)
        have := house_nonneg ((s₀ i : 𝓞 F) : F)
        simp only [v₀]
        linarith)
      logMax_18
  have hΛ : 10 * Λ₁ + 5 ≤ 2 * 10 ^ 6 * (indicator2 F : ℝ) ^ 2 * L := by rw [cardAux_133]; exact hHouse_24
  have hG : (0 : ℝ) < (2 * g) ^ indicator2 F * g := by positivity
  refine ⟨r₀ + (indicator2 F + 1) + 1, s', Fin.natAdd (r₀ + (indicator2 F + 1)) 0,
    Fin.castAdd 1 (Fin.natAdd r₀ 0), houseAux_2 K θ, ℓ, ?_, ?_, hNatAddEqHouse, ?_, ?_⟩
  · omega
  · intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at h'
    omega
  · intro i u hu
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact houseNeU K (s₀ i) u hu
      · rw [hCastAddEq j]
        intro h
        obtain w : InfinitePlace F := Classical.arbitrary _
        have hw := (ht j).2 w
        have hu' : w ((t j : 𝓞 F) : F) = |(u : ℝ)| := by
          rw [h, ← InfinitePlace.norm_embedding_eq]
          simp
        have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
        rw [hu'] at hw
        linarith
    · rw [Subsingleton.elim j 0, hNatAddEqHouse]
      exact houseNeU K θ u hu
  · refine ⟨expExpLeExp_2 hSysEq hΛ, logMax_18, ⟨by linarith, ?_, ?_⟩, ?_⟩
    · linarith
    · have hb := logLeIndicatorEq F
      have hb0Aux : 0 ≤ 1 + Real.log (finrank ℚ F) := by
        linarith [Real.log_natCast_nonneg (finrank ℚ F)]
      have hsq : (1 + Real.log (finrank ℚ F)) ^ 2 ≤ (indicator2 F : ℝ) ^ 2 := by gcongr
      unfold expLog
      rw [Real.log_exp]
      linarith
    · refine ⟨fun i => preimageInjective_2 e₁ (c i), (2 * g) ^ indicator2 F * g, hG, ?_, fun i => ?_⟩
      · have : (fun i => valueAux s' (preimageInjective_2 e₁ (c i))) = fun i => valueAux t (c i) :=
          funext fun i => by rw [valueEq_29, show s' ∘ e₁ = t from funext hCastAddEq]
        rw [this]
        exact hframe
      · exact preimageInjective e₁ (by positivity) (finrankAux_23 i)
/-- 验证该结论。 -/
theorem arithAllDegreesForm_22 : ArithAllDegreesFormCond_24 := indicatorEqLeAddLeft
end Arithmetic.AllDegreesForm
end
end

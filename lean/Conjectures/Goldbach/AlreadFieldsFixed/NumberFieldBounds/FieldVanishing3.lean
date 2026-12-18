import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.BinaryForms
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.DegreeUniformity
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.RankComparison2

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

/-! 把整数环上点的消失条件写成格表达式，估计相对维数和系数大小。 在闵可夫斯基空间中控制分母，并把数域次数和判别式的贡献分开估计。 用维特坐标记录方程的消失条件，考察弗罗贝尼乌斯作用下的零空间。 -/

/- P.M90441 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open NumberField Module
open Arithmetic.E.ConstStmt (trEqMul mvPolySupport_2 mvPolySupport_3)

namespace LogDivLogPosTheory

theorem logBound_261 (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    Real.log y ≤ Real.log c + y / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hc)
  rw [Real.log_div hy.ne' hc.ne'] at h
  linarith

theorem pId8 (a X : ℝ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) : a * Real.log X ≤ X - 2 * a := by
  have ha0 : 0 < a := by linarith
  have hClBallMem : 0 < X := by nlinarith
  have h1 := logBound_261 X (2 * a) hClBallMem (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 * a by linarith)
  have h3 : a * (X / (2 * a)) = X / 2 := by field_simp
  calc a * Real.log X ≤ a * (Real.log (2 * a) + X / (2 * a) - 1) :=
        mul_le_mul_of_nonneg_left h1 ha0.le
    _ = a * Real.log (2 * a) + X / 2 - a := by rw [mul_sub, mul_add, h3, mul_one]
    _ ≤ a * (2 * a - 1) + X / 2 - a := by nlinarith [mul_le_mul_of_nonneg_left h2 ha0.le]
    _ ≤ X - 2 * a := by nlinarith

theorem logLeX_2 (a X : ℝ) (q : ℕ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) (hq : q.Prime)
    (hqX : (q : ℝ) ≤ 2 * X ^ 10) : a / 10 * Real.log q ≤ X := by
  have hClBallMem : 0 < X := by nlinarith
  have hq0Aux : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hl : Real.log q ≤ Real.log 2 + 10 * Real.log X := by
    calc Real.log q ≤ Real.log (2 * X ^ 10) := Real.log_le_log hq0Aux hqX
      _ = Real.log 2 + 10 * Real.log X := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hm := pId8 a X ha hX
  calc a / 10 * Real.log q ≤ a / 10 * (1 + 10 * Real.log X) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ = a / 10 + a * Real.log X := by ring
    _ ≤ X := by linarith

/-- 给出 Real.log (3 + rkExp2 F) 的上界。 -/
theorem logBound_141 (F : Type) [Field F] [NumberField F] (h0 : 0 ≤ logRootDiscr F) :
    Real.log (3 + rkExp2 F) ≤ 4 * (1 + Real.log (finrank ℚ F) + logRootDiscr F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp h0
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) he
  have hpos : 0 < (finrank ℚ F : ℝ) := by linarith
  have hle : 3 + rkExp2 F ≤ 5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F) := by
    unfold rkExp2
    nlinarith
  have h5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    linarith
  have diffExp : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  calc Real.log (3 + rkExp2 F)
        ≤ Real.log (5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)) :=
        Real.log_le_log (by unfold rkExp2; positivity) hle
    _ = Real.log 5 + 2 * Real.log (finrank ℚ F) + logRootDiscr F := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
            Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_exp]
        push_cast
        ring
    _ ≤ 4 * (1 + Real.log (finrank ℚ F) + logRootDiscr F) := by linarith

end LogDivLogPosTheory

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open NumberField
open Arithmetic.modularCard (varLocalHeight)
open Arithmetic.E.ConstStmt (mvPolySupport mvPolySupport_3 mvPolySupport_2 zilberHeights subgroupAux_14 logMvPoly)

private theorem unfoldLt_3 {n k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < mvPolySupport n k := by
  unfold mvPolySupport
  have : 0 < 4 * (n + 1) * k ^ 2 := by positivity
  exact_mod_cast this

private theorem subgroupEqAdd_2 {n k : ℕ} (hk : 1 ≤ k) (J : ℝ) :
    subgroupAux_14 n k * (mvPolySupport_2 k * J) = (1 / (mvPolySupport n k : ℝ) + mvPolySupport_3 k) * J := by
  have hs : (mvPolySupport_2 k : ℝ) ≠ 0 := by
    unfold mvPolySupport_2
    have : 0 < 4 * k := by omega
    exact_mod_cast this.ne'
  unfold subgroupAux_14
  field_simp

private theorem logBound_374 {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (J : ℝ) :
    J / (mvPolySupport n k : ℝ) ≤ logMvPoly n k q J * Real.log q := by
  have hr := unfoldLt_3 (n := n) hk
  have h := Nat.le_ceil (J / ((mvPolySupport n k : ℝ) * Real.log q))
  unfold logMvPoly
  rw [div_le_iff₀ hr]
  rw [div_le_iff₀ (mul_pos hr hL)] at h
  nlinarith

private theorem logLeAdd_12 {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) {J : ℝ} (hJA : 0 < J)
    (hq : Real.log q ≤ mvPolySupport_3 k * J) : logMvPoly n k q J * Real.log q ≤ (1 / (mvPolySupport n k : ℝ) + mvPolySupport_3 k) * J := by
  have hr := unfoldLt_3 (n := n) hk
  have h := Nat.ceil_lt_add_one (div_nonneg hJA.le (mul_pos hr hL).le)
  unfold logMvPoly
  have e : J / ((mvPolySupport n k : ℝ) * Real.log q) * Real.log q = 1 / (mvPolySupport n k : ℝ) * J := by
    field_simp
  nlinarith

private theorem endAux_5 {F : Type} [Field F] [NumberField F] : varLocalHeight (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_pow (1 : F) 0
  simp [varLocalHeight, h]

/-- 用多项式估计证明条件 NumFieldPrimeCond_11。 -/
theorem logLogPos_2 : NumFieldPrimeCond_11 := by
  intro F _ _ ι n s k hn hnk Q' J z u τ q c hJA hqp hq hz
  have hk : 1 ≤ k := by omega
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hqp.one_lt)
  have hr := unfoldLt_3 (n := n) hk
  have hupAux := logLeAdd_12 (n := n) hk hL hJA hq
  have hlowAux := logBound_374 (n := n) hk hL J
  have hscAux : (0 : ℝ) ≤ mvPolySupport_2 k * J := by positivity
  have hT := subgroupEqAdd_2 (n := n) hk J
  refine ⟨fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · show (logMvPoly n k q J * zilberHeights n k τ l : ℕ) * Real.log q ≤ (zilberHeights n k τ l * subgroupAux_14 n k) * (mvPolySupport_2 k * J)
    push_cast
    rw [mul_assoc (zilberHeights n k τ l : ℝ) (subgroupAux_14 n k), hT]
    have : (0 : ℝ) ≤ zilberHeights n k τ l := Nat.cast_nonneg _
    nlinarith
  · show (Q' : ℝ) * (varLocalHeight (z l) - ((logMvPoly n k q J * zilberHeights n k τ l : ℕ) : ℝ) * Real.log q) ≤ mvPolySupport_2 k * J
    have real51 : (mvPolySupport n k : ℝ) * τ l ≤ zilberHeights n k τ l := Nat.le_ceil _
    have h1 : τ l * J ≤ zilberHeights n k τ l * (J / (mvPolySupport n k : ℝ)) := by
      rw [mul_div_assoc']
      rw [le_div_iff₀ hr]
      nlinarith
    have h2 : (zilberHeights n k τ l : ℝ) * (J / (mvPolySupport n k : ℝ)) ≤ zilberHeights n k τ l * (logMvPoly n k q J * Real.log q) :=
      mul_le_mul_of_nonneg_left hlowAux (Nat.cast_nonneg _)
    have hneg : varLocalHeight (z l) - ((logMvPoly n k q J * zilberHeights n k τ l : ℕ) : ℝ) * Real.log q ≤ 0 := by
      push_cast
      nlinarith [(hz l).1]
    have : (Q' : ℝ) * (varLocalHeight (z l) - ((logMvPoly n k q J * zilberHeights n k τ l : ℕ) : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
    linarith
  · show (logMvPoly n k q J : ℝ) * Real.log q ≤ subgroupAux_14 n k * (mvPolySupport_2 k * J)
    rw [hT]
    exact hupAux
  · show (Q' : ℝ) * (varLocalHeight (1 : 𝓞 F) - (logMvPoly n k q J : ℝ) * Real.log q) ≤ mvPolySupport_2 k * J
    rw [endAux_5]
    have : 0 ≤ (logMvPoly n k q J : ℝ) * Real.log q := by positivity
    have : (Q' : ℝ) * (0 - (logMvPoly n k q J : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    linarith

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open MvPolynomial NumberField
open Arithmetic.modularCard (varLocalHeight)
open Arithmetic.E.ConstStmt (inrA mvPolySupport_3 zilberHeights mvPolySupport_2 subgroupAux_14 inlSubgroup logMvPoly mvPolySupport supportSup)

private lemma powLeHouse (hH : NumFieldMaxCond) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ eeA q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (eeA q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have h0 : ⌊house (x : F)⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  unfold eeA
  refine ⟨?_, ?_⟩
  · calc (q : ℝ) ^ Nat.log q ⌊house (x : F)⌋₊ = ((q ^ Nat.log q ⌊house (x : F)⌋₊ : ℕ) : ℝ) := by
          push_cast; rfl
      _ ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self q h0
      _ ≤ house (x : F) := Nat.floor_le (by linarith)
  · calc house (x : F) < (⌊house (x : F)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((q ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self hq.one_lt _)
      _ = (q : ℝ) ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) := by push_cast; rfl

private lemma powEqLog_5 (hH : NumFieldMaxCond) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : 1 ≤ q) (i : ℕ) :
    varLocalHeight ((q : 𝓞 F) ^ i) = i * Real.log q := by
  obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ i) 0).2.2.1
  have hc : (((q : 𝓞 F) ^ i : 𝓞 F) : F) = ((q ^ i : ℕ) : F) := by push_cast; rfl
  have hh : house (((q : 𝓞 F) ^ i : 𝓞 F) : F) = (q : ℝ) ^ i := by
    rw [hw, hc, InfinitePlace.map_natCast]; push_cast; rfl
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  rw [varLocalHeight, hh, max_eq_right h1, Real.log_pow]

private lemma mvPolyEq_279 {ι : Type} (w : ι → ℕ) (l : ι) : supportSup w (X l : MvPolynomial ι ℤ) = w l := by
  simp [supportSup, MvPolynomial.support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

/-- 清除分母后证明条件 NumFieldPrimeCond_14。 -/
theorem logLogPos_3 : NumFieldPrimeCond_14 := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c hJA hq hη hQ hz hu j a ha
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hs : (0 : ℝ) < mvPolySupport_2 k := by simp only [mvPolySupport_2]; push_cast; linarith
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  obtain ⟨hlo, hhi⟩ := powLeHouse hH hq (hu j)
  have h1 : 1 ≤ house (z (u j) : F) := (hH F (z (u j)) (z (u j))).1 (hu j)
  have hLogEq_144 : varLocalHeight (z (u j)) = Real.log (house (z (u j) : F)) := by rw [varLocalHeight, max_eq_right h1]
  have hLogEqBy_125 : (eeA q (z (u j)) : ℝ) * Real.log q ≤ varLocalHeight (z (u j)) := by
    rw [hLogEq_144, ← Real.log_pow]; exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) hlo
  have hlt : varLocalHeight (z (u j)) - eeA q (z (u j)) * Real.log q < Real.log q := by
    rw [hLogEq_144]
    have h2 := Real.log_lt_log (by linarith) hhi
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  obtain ⟨hzlImpl, inl57, hLe_55⟩ := hz (u j)
  rcases ha with rfl | rfl
  · simp only [inlInr_20, mvPolyAux_70, inlSubgroup, inlInr_19, inrA, mvPolyAux_138, Matrix.cons_val_zero]
    refine ⟨?_, ?_⟩
    · have he : 1 / (4 * (mvPolySupport_2 k : ℝ)) * (mvPolySupport_2 k * J) = J / 4 := by field_simp
      rw [he]; nlinarith
    · calc (Q' : ℝ) * (varLocalHeight (z (u j)) - eeA q (z (u j)) * Real.log q) ≤ Q' * Real.log q :=
            mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)
        _ ≤ mvPolySupport_2 k * J := hQ
  · simp only [inlInr_20, mvPolyAux_70, inlSubgroup, inlInr_19, inrA, mvPolyAux_138, Matrix.cons_val_one,
        Matrix.cons_val_zero, mvPolyEq_279]
    have hR : (0 : ℝ) < mvPolySupport n k := by simp only [mvPolySupport]; push_cast; positivity
    have hCircleIntegrableEqContinuousOn : J / (mvPolySupport n k * Real.log q) ≤ logMvPoly n k q J := Nat.le_ceil _
    have hLogEqCeilLtAddOne_2 : (logMvPoly n k q J : ℝ) < J / (mvPolySupport n k * Real.log q) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
    have real51 : (mvPolySupport n k : ℝ) * τ (u j) ≤ zilberHeights n k τ (u j) := Nat.le_ceil _
    have hdivAux : J / (mvPolySupport n k * Real.log q) * Real.log q = J / mvPolySupport n k := by field_simp
    refine ⟨?_, ?_⟩
    · have key : (zilberHeights n k τ (u j) : ℝ) * subgroupAux_14 n k * (mvPolySupport_2 k * J) =
          zilberHeights n k τ (u j) * (J / mvPolySupport n k + mvPolySupport_3 k * J) := by
        unfold subgroupAux_14; field_simp
      have hb : (logMvPoly n k q J : ℝ) * Real.log q ≤ J / mvPolySupport n k + mvPolySupport_3 k * J := by
        have := mul_lt_mul_of_pos_right hLogEqCeilLtAddOne_2 hlq
        rw [add_mul, hdivAux, one_mul] at this; linarith
      rw [key]; push_cast
      rw [mul_comm (logMvPoly n k q J : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    · rw [powEqLog_5 hH hq.one_lt.le]
      have hMulEqDivMulCancel : τ (u j) * J ≤ zilberHeights n k τ (u j) * (logMvPoly n k q J * Real.log q) := by
        have h3 : J / mvPolySupport n k ≤ logMvPoly n k q J * Real.log q := by
          rw [← hdivAux]; exact mul_le_mul_of_nonneg_right hCircleIntegrableEqContinuousOn hlq.le
        have h4 : τ (u j) * J = (mvPolySupport n k * τ (u j)) * (J / mvPolySupport n k) := by field_simp
        rw [h4]
        exact mul_le_mul real51 h3 (by positivity) (Nat.cast_nonneg _)
      have hneg : (eeA q (z (u j)) : ℝ) * Real.log q - ((logMvPoly n k q J * zilberHeights n k τ (u j) : ℕ) : ℝ) *
          Real.log q ≤ 0 := by
        push_cast; nlinarith
      calc (Q' : ℝ) * ((eeA q (z (u j)) : ℝ) * Real.log
            q - ((logMvPoly n k q J * zilberHeights n k τ (u j) : ℕ) : ℝ) * Real.log q)
          ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
        _ ≤ mvPolySupport_2 k * J := by positivity

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial NumberField
open Arithmetic.modularCard (varLocalHeight)
open Arithmetic.E.ConstStmt (ArithCarrier ArithCarrier_3 evalIff5 inrA mvPolySupport mvPolySupport_3 zilberHeights trEqMul mvPolySupport_2 subgroupAux_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPoly)

private theorem valueNonneg_207 (F : Type) [Field F] [NumberField F] : 0 ≤ rkExp2 F := by
  unfold rkExp2; positivity

private theorem powLeHouse_2 (hH : NumFieldMaxCond) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ eeA q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (eeA q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have hfl : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
  constructor
  · have h2 := Nat.pow_log_le_self q (Nat.one_le_iff_ne_zero.mp hfl)
    have h3 : ((q ^ eeA q x : ℕ) : ℝ) ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast h2
    push_cast at h3
    exact h3.trans (Nat.floor_le (by linarith))
  · have h2 := Nat.lt_pow_succ_log_self hq.one_lt ⌊house (x : F)⌋₊
    have h3 : ((⌊house (x : F)⌋₊ : ℕ) : ℝ) + 1 ≤ ((q ^ (eeA q x + 1) : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h3
    have h4 := Nat.lt_floor_add_one (house (x : F))
    linarith

private theorem logBound_89 {F : Type} [Field F] [NumberField F] {y : 𝓞 F} {B : ℝ} {q m : ℕ}
    (hq : 1 ≤ q)
    (hB : 1 ≤ B) (h : house (y : F) ≤ B * (q : ℝ) ^ m) : varLocalHeight y - m * Real.log q ≤ Real.log B := by
  have hqm : (1 : ℝ) ≤ (q : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hq)
  have hmax : max 1 (house (y : F)) ≤ B * (q : ℝ) ^ m := max_le (by nlinarith) h
  have h2 := Real.log_le_log (lt_max_of_lt_left one_pos) hmax
  rw [Real.log_mul (by linarith) (by linarith), Real.log_pow] at h2
  simp only [Arithmetic.modularCard.varLocalHeight]
  linarith

private theorem mulBd15 {Q' : ℕ} {x L J : ℝ} (hx : x ≤ L) (hL : Q' * L ≤ J) : Q' * x ≤ J :=
  (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans hL

/-- 清除分母后证明条件 NumFieldPrimeCond_10。 -/
theorem ltOfLtOfLeUnfold_3 : NumFieldPrimeCond_10 := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c hJA hq houseAux_16 _ negYAux hz hbal_2 hrem j a ha
  set x := z (u j)
  set i := eeA q x
  have hx : x ≠ 0 := (hbal_2 j).1
  have hk : (0 : ℝ) < mvPolySupport_2 k := by
    have : 0 < k := lt_of_lt_of_le hn hnk
    unfold mvPolySupport_2; push_cast; positivity
  have logAux_150 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hr0 := valueNonneg_207 F
  have hB : (1 : ℝ) ≤ 3 + rkExp2 F := by linarith
  obtain ⟨hDegreeOfNeZero, hSqrtEq_6⟩ := powLeHouse_2 hH hq hx
  rcases ha with rfl | rfl
  ·
    have hden : (inlInr_20 (s := s) n k q J τ z u (inrA j () 2) : ℝ) = i + 1 := by
      show ((eeA q (z (u j)) + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have hUnfoldE : mvPolyAux_70 (s := s) n k τ u (inrA j () 2) * (mvPolySupport_2 k * J) = (1 / 4 + mvPolySupport_3 k) * J := by
      show (1 / 4 + mvPolySupport_3 k) / (mvPolySupport_2 k : ℝ) * (mvPolySupport_2 k * J) = _
      field_simp
    rw [hden, hUnfoldE]
    constructor
    · have h1 : (i : ℝ) * Real.log q ≤ varLocalHeight x := by
        rw [← Real.log_pow]
        simp only [Arithmetic.modularCard.varLocalHeight]
        exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) (hDegreeOfNeZero.trans (le_max_right _ _))
      obtain ⟨hl, -, hτ⟩ := hz (u j)
      have : τ (u j) * J ≤ 1 / 4 * J := mul_le_mul_of_nonneg_right hτ hJA.le
      nlinarith
    · refine mulBd15 ?_ negYAux
      have hnum : inlInr_19 (s := s) n k q J z u c (inrA j () 2) =
          (q : 𝓞 F) ^ (logMvPoly n k q J + i + 1) - c j * x := rfl
      rw [hnum]
      have hcast : ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine logBound_89 hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ (logMvPoly n k q J + i + 1) - c j * x) 1).2.2.1
      rw [hw]
      calc w (((q : 𝓞 F) ^ (logMvPoly n k q J + i + 1) - c j * x : 𝓞 F) : F) ≤ rkExp2 F * w (x : F) :=
            hrem j w
        _ ≤ rkExp2 F * house (x : F) := mul_le_mul_of_nonneg_left ((hH F x x).2.1 w) hr0
        _ ≤ rkExp2 F * (q : ℝ) ^ (i + 1) := mul_le_mul_of_nonneg_left hSqrtEq_6.le hr0
        _ ≤ (3 + rkExp2 F) * (q : ℝ) ^ (i + 1) := by
          have : (0 : ℝ) ≤ (q : ℝ) ^ (i + 1) := by positivity
          nlinarith
  ·
    have hden : (inlInr_20 (s := s) n k q J τ z u (inrA j () 3) : ℝ) = logMvPoly n k q J + 1 := by
      show ((logMvPoly n k q J + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have hUnfoldE : mvPolyAux_70 (s := s) n k τ u (inrA j () 3) * (mvPolySupport_2 k * J) =
        (1 / (mvPolySupport n k : ℝ) + 2 * mvPolySupport_3 k) * J := by
      show (1 / (mvPolySupport n k : ℝ) + 2 * mvPolySupport_3 k) / (mvPolySupport_2 k : ℝ) * (mvPolySupport_2 k * J) = _
      field_simp
    rw [hden, hUnfoldE]
    constructor
    · have hr : (0 : ℝ) < mvPolySupport n k := by
        have : 0 < k := lt_of_lt_of_le hn hnk
        unfold mvPolySupport; push_cast; positivity
      have hc := Nat.ceil_lt_add_one (div_nonneg hJA.le (mul_pos hr logAux_150).le)
      have h1 : (logMvPoly n k q J : ℝ) * Real.log q < J / mvPolySupport n k + Real.log q := by
        have h2 := mul_lt_mul_of_pos_right hc logAux_150
        have h3 : J / ((mvPolySupport n k : ℝ) * Real.log q) * Real.log q = J / mvPolySupport n k := by
          field_simp
        unfold logMvPoly; nlinarith
      have h4 : J / (mvPolySupport n k : ℝ) = 1 / mvPolySupport n k * J := by ring
      nlinarith
    · refine mulBd15 ?_ negYAux
      have hnum : inlInr_19 (s := s) n k q J z u c (inrA j () 3) = c j := rfl
      rw [hnum]
      have hcast : ((logMvPoly n k q J : ℝ) + 1) = ((logMvPoly n k q J + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine logBound_89 hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F (c j) 1).2.2.1
      rw [hw, ← w.norm_embedding_eq]
      set e := w.embedding
      have hU : 0 < ‖e (x : F)‖ := by
        rw [norm_pos_iff, map_ne_zero]
        exact_mod_cast hx
      have hbx : house (x : F) ≤ 3 * ‖e (x : F)‖ := (hbal_2 j).2 e
      have hsx : ‖e ((((q : 𝓞 F) ^ (logMvPoly n k q J + i + 1) - c j * x : 𝓞 F) : F))‖ ≤
          rkExp2 F * ‖e (x : F)‖ := by
        rw [w.norm_embedding_eq, w.norm_embedding_eq]; exact hrem j w
      have hidAux : e ((c j : 𝓞 F) : F) * e (x : F) =
          (q : ℂ) ^ (logMvPoly n k q J + i + 1) - e
              ((((q : 𝓞 F) ^ (logMvPoly n k q J + i + 1) - c j * x : 𝓞 F) : F)) := by
        push_cast; simp only [map_sub, map_mul, map_pow, map_natCast]; ring
      have hprodA : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
          (q : ℝ) ^ (logMvPoly n k q J + 1) * (3 * ‖e (x : F)‖) + rkExp2 F * ‖e (x : F)‖ := by
        rw [← norm_mul, hidAux]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, Complex.norm_natCast]
        have hN : (q : ℝ) ^ (logMvPoly n k q J + i + 1) =
            (q : ℝ) ^ (logMvPoly n k q J + 1) * (q : ℝ) ^ i := by ring
        have hq0Aux : (0 : ℝ) ≤ (q : ℝ) ^ (logMvPoly n k q J + 1) := by positivity
        have := mul_le_mul_of_nonneg_left (hDegreeOfNeZero.trans hbx) hq0Aux
        rw [hN]
        linarith
      have hcU : ‖e ((c j : 𝓞 F) : F)‖ ≤ (q : ℝ) ^ (logMvPoly n k q J + 1) * 3 + rkExp2 F := by
        have : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
            ((q : ℝ) ^ (logMvPoly n k q J + 1) * 3 + rkExp2 F) * ‖e (x : F)‖ := by
          nlinarith
        exact le_of_mul_le_mul_right this hU
      have hq1Aux : (1 : ℝ) ≤ (q : ℝ) ^ (logMvPoly n k q J + 1) :=
          one_le_pow₀ (by exact_mod_cast hq.one_lt.le)
      nlinarith

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

end
end

/- P.M19547 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial NumberField
open Arithmetic.modularCard (varLocalHeight)
open Arithmetic.E.ConstStmt (ArithCarrier ArithCarrier_3 evalIff5 inrA mvPolySupport zilberHeights trEqMul mvPolySupport_2)

namespace SlowSmallTheory

section integersAux
variable {F : Type} [Field F] [NumberField F]

theorem valueEqZero_485 {x : 𝓞 F} (hx : house (x : F) ≤ 1) : varLocalHeight x = 0 := by
  simp [varLocalHeight, max_eq_left hx]

theorem valueEqZero_458 {x : 𝓞 F} (hx : x = 0 ∨ x = 1 ∨ x = -1) : varLocalHeight x = 0 := by
  apply valueEqZero_485
  rcases hx with rfl | rfl | rfl
  · have h := house_intCast (K := F) 0
    simp at h
    simp [h]
  · have h := house_intCast (K := F) 1
    simp at h
    simp [h]
  · have h := house_intCast (K := F) (-1)
    simp at h
    simp [h]

theorem valueNonneg_84 (x : 𝓞 F) : 0 ≤ varLocalHeight x := Real.log_nonneg (le_max_left _ _)

end integersAux

section Weights
variable {ι : Type}

theorem powLeRightLeTransLe (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) : zilberHeights n k τ l ≤
    (n + 1) * k ^ 2 := by
  unfold zilberHeights mvPolySupport
  apply Nat.ceil_le.mpr
  push_cast
  have h1 := (hτ l).2
  have h2 : (0 : ℝ) ≤ (n + 1) * k ^ 2 := by positivity
  nlinarith

theorem finsuppLeSum_3 (w : ι → ℕ) (K : ℕ) (hw : ∀ l, w l ≤ K) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ K * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm K]
  exact Nat.mul_le_mul_left _ (hw l)

end Weights

section MvPolynomialAlgebraicIndependent
variable {ι : Type} {s : ℕ}

def finsuppMapDomain (a : ι →₀ ℕ) (e : ℕ) : ArithCarrier ι Unit s →₀ ℕ :=
  Finsupp.mapDomain Sum.inl a + Finsupp.single (evalIff5 : ArithCarrier ι Unit s) e

theorem inlEq_30 (a : ι →₀ ℕ) (e : ℕ) (l : ι) : finsuppMapDomain (s := s) a e (Sum.inl l) = a l := by
  simp [finsuppMapDomain, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, evalIff5]

theorem sumUnfold (a : ι →₀ ℕ) (e : ℕ) :
    ((finsuppMapDomain (s := s) a e).sum fun _ e => e) = (a.sum fun _ e => e) + e := by
  unfold finsuppMapDomain
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem injectiveAux_50 (w : ι → ℕ) (E : ℕ) {a b : ι →₀ ℕ}
    (h : finsuppMapDomain (s := s) a (E - Finsupp.weight w a) = finsuppMapDomain (s := s) b (E - Finsupp.weight w b)) :
        a = b := by
  ext l
  rw [← inlEq_30 (s := s) a (E - Finsupp.weight w a) l, h, inlEq_30]

/-- 分情况证明与系数有关的存在性结论。 -/
theorem mvPolyAux_472 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R)
    (b : ArithCarrier ι Unit s →₀ ℕ) :
    (mvPolyAux_76 (s := s) w E U).coeff b = 0 ∨ ∃ a, (mvPolyAux_76 (s := s) w E U).coeff b = U.coeff a := by
  classical
  have hsum : (mvPolyAux_76 (s := s) w E U).coeff b =
      ∑ a ∈ U.support, if finsuppMapDomain (s := s) a (E - Finsupp.weight w a) = b then U.coeff a else 0 := by
    unfold mvPolyAux_76
    rw [coeff_sum]
    simp only [coeff_monomial, finsuppMapDomain]
    exact Finset.sum_congr rfl fun a _ => by congr
  rw [hsum]
  by_cases h : ∃ a ∈ U.support, finsuppMapDomain (s := s) a (E - Finsupp.weight w a) = b
  · obtain ⟨a, ha, hab⟩ := h
    right
    refine ⟨a, ?_⟩
    rw [Finset.sum_eq_single_of_mem a ha (fun a' _ hNeA => by
      rw [ite_eq_right_iff]
      intro h'
      exact (hNeA (injectiveAux_50 w E (h'.trans hab.symm))).elim),
      ite_eq_left_iff.mpr fun h' => (h' hab).elim]
  · left
    refine Finset.sum_eq_zero fun a ha => by
      rw [ite_eq_right_iff]
      intro h'
      exact (h ⟨a, ha, h'⟩).elim

theorem mvPolyAux_497 {R : Type} [CommSemiring R] (w : ι → ℕ) (E D : ℕ) (U : MvPolynomial ι R)
    (hU : U.totalDegree ≤ D) : (mvPolyAux_76 (s := s) w E U).totalDegree ≤ D + E := by
  unfold mvPolyAux_76
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  change ((finsuppMapDomain (s := s) a (E - Finsupp.weight w a)).sum fun _ e => e) ≤ D + E
  rw [sumUnfold]
  exact Nat.add_le_add ((le_totalDegree ha).trans hU) (Nat.sub_le _ _)

end MvPolynomialAlgebraicIndependent

section Small
variable {σ R : Type} [CommRing R]

theorem mvPolyLeOne_2 (v : σ) : (X v : MvPolynomial σ R).totalDegree ≤ 1 := by
  refine (totalDegree_monomial_le _ _).trans ?_
  simp [Finsupp.sum_single_index]

theorem mvPolyBound_6 (a b : σ) : (X a * X b : MvPolynomial σ R).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (mvPolyLeOne_2 a) (mvPolyLeOne_2 b))

theorem mvPolyEqMonom_9 (a b : σ) :
    (X a * X b : MvPolynomial σ R) = monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
  rw [X, X, monomial_mul_monomial, one_mul]

theorem mvPolyEq_315 (v a b : σ) (hva : v ≠ a) (hvb : v ≠ b) (m : σ →₀ ℕ) :
    (X v - X a * X b : MvPolynomial σ R).coeff m = 0 ∨
        (X v - X a * X b : MvPolynomial σ R).coeff m = 1 ∨
      (X v - X a * X b : MvPolynomial σ R).coeff m = -1 := by
  classical
  have hNeA : Finsupp.single v 1 ≠ Finsupp.single a 1 + Finsupp.single b 1 := by
    intro h
    have := congrArg (fun f => f v) h
    simp [Ne.symm hva, Ne.symm hvb] at this
  rw [mvPolyEqMonom_9, MvPolynomial.coeff_sub, coeff_X, coeff_monomial]
  split_ifs with h1 h2 h2
  · exact absurd (h1.trans h2.symm) hNeA
  · simp
  · simp
  · simp

/-- 分情况证明多元多项式的等式。 -/
theorem mvPolyEq_231 (c t d a : σ) (hcd : c ≠ d) (hca : c ≠ a) (m : σ →₀ ℕ) :
    (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = 0 ∨
      (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = 1 ∨
      (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = -1 := by
  classical
  have h12 : Finsupp.single c 1 + Finsupp.single t 1 ≠ Finsupp.single d 1 + Finsupp.single a 1 := by
    intro h
    have := congrArg (fun f => f c) h
    simp [Finsupp.single_apply, Ne.symm hcd, Ne.symm hca] at this
  have h1 : Finsupp.single c 1 + Finsupp.single t 1 ≠ 0 := by
    intro h
    have := congrArg (fun f => f c) h
    simp at this
  have h2 : Finsupp.single d 1 + Finsupp.single a 1 ≠ 0 := by
    intro h
    have := congrArg (fun f => f d) h
    simp at this
  rw [mvPolyEqMonom_9, mvPolyEqMonom_9, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, coeff_monomial,
      coeff_monomial,
    MvPolynomial.coeff_one]
  split_ifs with e1 e2 e3A e3A e2 e3A e3A
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans e3A.symm) h1
  · simp
  · exact absurd (e2.trans e3A.symm) h2
  · simp
  · simp
  · simp

end Small

section Slow
variable {F : Type} [Field F] [NumberField F] {σ : Type}

theorem mulZeroAux (K Q : ℕ) (J : ℝ) (P : MvPolynomial σ (𝓞 F)) (hK : 2 ≤ K) (hJA : 0 ≤ J)
    (hP : P.totalDegree ≤ 2) (hc : ∀ m, P.coeff m = 0 ∨ P.coeff m = 1 ∨ P.coeff m = -1) :
        TotalDegreeCoeffCond K Q J P := by
  refine ⟨hP.trans hK, fun m => ?_⟩
  rw [valueEqZero_458 (hc m), mul_zero]
  exact hJA

end Slow

theorem powBoundAux_170 (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) : k + (n + 1) * k ^ 2 * k ≤ trEqMul k := by
  unfold trEqMul
  have h1 : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) k
  have h2 : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 8 :=
    calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
      _ = 2 * k ^ 4 := by ring
      _ ≤ 2 * k ^ 8 := by gcongr; omega
  omega

end SlowSmallTheory

open SlowSmallTheory in
/-- 逐步推得条件 NumFieldMvPolyCond_73。 -/
theorem leTransUnfold : NumFieldMvPolyCond_73 := by
  intro F _ _ ι κ n s k hn hnk AevalEqSubmodSystem Q' J ρ u τ hJA hQ hτ hρ i
  have hk : 1 ≤ k := le_trans hn hnk
  have hscAux : (1 : ℝ) ≤ (mvPolySupport_2 k : ℝ) := by
    unfold mvPolySupport_2
    exact_mod_cast (by omega : 1 ≤ 4 * k)
  have hJ' : 0 ≤ (mvPolySupport_2 k : ℝ) * J := mul_nonneg (Nat.cast_nonneg _) hJA.le
  have hK : 2 ≤ trEqMul k := by
    unfold trEqMul
    have : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
    omega
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · show TotalDegreeCoeffCond (trEqMul k) Q' (mvPolySupport_2 k * J) (mvPolyAux_76 (s := s) (zilberHeights n k τ) (supportSup_2 n k τ ρ i) (ρ i))
    have hE : supportSup_2 n k τ ρ i ≤ (n + 1) * k ^ 2 * k := by
      unfold supportSup_2
      refine Finset.sup_le fun b hb => ?_
      exact (finsuppLeSum_3 _ _ (powLeRightLeTransLe n k τ hτ) b).trans
        (Nat.mul_le_mul_left _ ((le_totalDegree hb).trans (hρ i).1))
    refine ⟨(mvPolyAux_497 _ _ k _ (hρ i).1).trans ?_, fun b => ?_⟩
    · exact (Nat.add_le_add_left hE k).trans (powBoundAux_170 n k hk hnk)
    · rcases mvPolyAux_472 (s := s) (zilberHeights n k τ) (supportSup_2 n k τ ρ i) (ρ i) b with h | ⟨c, h⟩
      · rw [h, valueEqZero_458 (Or.inl rfl), mul_zero]
        exact hJ'
      · rw [h]
        have hQc : (Q' : ℝ) ≤ AevalEqSubmodSystem := by exact_mod_cast (by omega : Q' ≤ AevalEqSubmodSystem)
        calc (Q' : ℝ) * varLocalHeight ((ρ i).coeff c) ≤ AevalEqSubmodSystem * varLocalHeight ((ρ i).coeff c) :=
              mul_le_mul_of_nonneg_right hQc (valueNonneg_84 _)
          _ ≤ J := (hρ i).2 c
          _ ≤ mvPolySupport_2 k * J := le_mul_of_one_le_left hJA.le hscAux
  · fin_cases a
    · show TotalDegreeCoeffCond (trEqMul k) Q' (mvPolySupport_2 k * J) (X (Sum.inl (u j)) - X (inrA j f 0) * X (inrA j f 1))
      refine mulZeroAux _ _ _ _ hK hJ' ?_
          (mvPolyEq_315 _ _ _ (by simp [inrA]) (by simp [inrA]))
      exact (totalDegree_sub _ _).trans (max_le ((mvPolyLeOne_2 _).trans (by norm_num))
        (mvPolyBound_6 _ _))
    · show TotalDegreeCoeffCond (trEqMul k) Q' (mvPolySupport_2 k * J) (X (inrA j f 2) * X evalIff5 + X (inrA j f 3) * X (inrA j f 0) - 1)
      refine mulZeroAux _ _ _ _ hK hJ' ?_
        (mvPolyEq_231 _ _ _ _ (by simp [inrA]) (by simp [inrA]))
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le (mvPolyBound_6 _ _) (mvPolyBound_6 _ _))) ?_)
      rw [totalDegree_one]
      norm_num

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial NumberField
open Arithmetic.E.ConstStmt (ArithCarrier ArithCarrier_3 evalIff5 inrA mvPolySupport mvPolySupport_3 zilberHeights trEqMul mvPolySupport_2 subgroupAux_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPoly)

namespace RenameMonomCoeAevalEqEvalTheory

section Hom
variable {ι : Type} {s : ℕ}

theorem aevalEq_135 {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (x : ι → A) (T : A)
    (w : ι → ℕ) (a : ι →₀ ℕ) (c : R) :
    aeval (fun i => x i * T ^ w i) (monomial a c) =
        aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem mvPolyAux_478 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    mvPolyAux_76 (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X
          (evalIff5 : ArithCarrier ι Unit s) ^ (E - Finsupp.weight w a) := by
  unfold mvPolyAux_76
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem aevalMvPoly_8 {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (x : ArithCarrier ι Unit s → A) (y : ι → A)
    (hx : ∀ i, x (Sum.inl i) = y i * x evalIff5 ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (mvPolyAux_76 (s := s) w E U) = x evalIff5 ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x evalIff5 ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [mvPolyAux_478, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, aevalEq_135, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Hom

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

omit [NumberField F] in
theorem aevalEq_159 (z : ι → 𝓞 F) (U : MvPolynomial ι (𝓞 F)) :
    aeval (fun i => (z i : F)) U = ((eval z U : 𝓞 F) : F) := by
  have h := aeval_algebraMap_apply F z U
  rw [← coe_aeval_eq_eval]
  exact h

def val4 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    ArithCarrier ι Unit s → F :=
  fun l => (inlInr_19 n k q J z u c l : F) / (q : F) ^ inlInr_20 n k q J τ z u l

theorem valuationEq_70 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    val4 (s := s) n k q J τ z u c evalIff5 = 1 / (q : F) ^ logMvPoly n k q J := by
  simp [val4, inlInr_19, inlInr_20, evalIff5]

theorem valuationEq_96 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) (l : ι) :
    val4 (s := s) n k q J τ z u c (Sum.inl l) =
      (z l : F) * val4 (s := s) n k q J τ z u c evalIff5 ^ zilberHeights n k τ l := by
  rw [valuationEq_70, div_pow, one_pow, mul_one_div, ← pow_mul]
  rfl

theorem aevalValEq {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    {ρ : κ → MvPolynomial ι (𝓞 F)} (hρ : ∀ i, eval z (ρ i) = 0) (i : κ) :
    aeval (val4 (s := s) n k q J τ z u c)
        (mvPolyAux_76 (s := s) (zilberHeights n k τ) (supportSup_2 n k τ ρ i) (ρ i)) = 0 := by
  have hE : ∀ a ∈ (ρ i).support, Finsupp.weight (zilberHeights n k τ) a ≤ supportSup_2 n k τ ρ i := fun a ha =>
    Finset.le_sup (f := fun a => Finsupp.weight (zilberHeights n k τ) a) ha
  rw [aevalMvPoly_8 (zilberHeights n k τ) (supportSup_2 n k τ ρ i) (ρ i) _ (fun l => (z l : F))
      (valuationEq_96 n k q J τ z u c) hE,
    aevalEq_159, hρ i]
  simp

theorem aevalValEq_2 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (val4 (s := s) n k q J τ z u c)
      (X (Sum.inl (u j)) - X (inrA j () 0) * X (inrA j () 1) :
          MvPolynomial (ArithCarrier ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_mul, aeval_X, aeval_X, aeval_X]
  simp [val4, inlInr_19, inlInr_20, inrA]
  field_simp
  ring

theorem aevalValEq_3 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (val4 (s := s) n k q J τ z u c)
      (X (inrA j () 2) * X evalIff5 + X (inrA j () 3) * X (inrA j () 0) - 1 :
          MvPolynomial (ArithCarrier ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one, valuationEq_70]
  simp [val4, inlInr_19, inlInr_20, inrA]
  field_simp
  ring

end Field

end RenameMonomCoeAevalEqEvalTheory

open RenameMonomCoeAevalEqEvalTheory in
/-- 化简后得到条件 NumFieldMvPolyCond_50。 -/
theorem castNeZeroNeZero_3 : NumFieldMvPolyCond_50 := by
  intro F _ _ ι κ n s k J z ρ u τ q c hq hρ
  have hq0Aux : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun i => ?_, fun j hj => ?_⟩
  · change aeval (val4 n k q J τ z u c) (relativeLogHeight n k τ (supportSup_2 n k τ ρ) ρ u i) = 0
    rcases i with i | ⟨⟨j, f⟩, a⟩
    · exact aevalValEq hρ i
    · cases f
      fin_cases a
      · exact aevalValEq_2 hq0Aux j
      · exact aevalValEq_3 hq0Aux j
  · simp only [arithmeticAllDegreesForm_6, inrAevalIff, hj, ↓reduceDIte]
    rfl

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial NumberField
open Arithmetic.E.ConstStmt (mvPolySupport zilberHeights)

namespace SupportMapSubsetCeilLeTheory

theorem powLeRightLeTransLe {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) :
    zilberHeights n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold zilberHeights mvPolySupport
  rw [Nat.ceil_le]
  have h := (hτ l).2
  push_cast
  nlinarith [(hτ l).1, show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

theorem finsuppLeSum_2 {ι : Type} (w : ι → ℕ) (C : ℕ) (hw : ∀ l, w l ≤ C) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ C * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm C]
  exact Nat.mul_le_mul_left _ (hw l)

end SupportMapSubsetCeilLeTheory

open SupportMapSubsetCeilLeTheory in
theorem supportMapSubsetSupLe : NumFieldMvPolyCond_70 := by
  intro F _ _ ι κ n k τ ρ R _ σ hτ hdegAux i
  have hsub := support_map_subset σ (ρ i)
  refine ⟨?_, fun a ha => ?_, ?_⟩
  · exact Finset.sup_le fun a ha => (le_totalDegree (hsub ha)).trans (hdegAux i)
  · exact Finset.le_sup (f := fun a => Finsupp.weight (zilberHeights n k τ) a) (hsub ha)
  · refine Finset.sup_le fun a ha => ?_
    calc Finsupp.weight (zilberHeights n k τ) a ≤ (n + 1) * k ^ 2 * a.sum fun _ e => e :=
          finsuppLeSum_2 _ _ (powLeRightLeTransLe n k τ hτ) a
      _ ≤ (n + 1) * k ^ 2 * k := Nat.mul_le_mul_left _ ((le_totalDegree ha).trans (hdegAux i))
      _ = (n + 1) * k ^ 3 := by ring

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

end

namespace Arithmetic.AllDegreesForm.IsPoslyHomog

theorem logNonneg_4 : CardMvPolyCond_3 := logNonneg_27 finrankFinrankPos subgroupNonnegValuePos ltOfLtOfLeOneDivPos

theorem arithmeticAllDegreesForm : NumFieldCardCond_6 := arithmeticAllDegreesForm_28 leTransUnfold castNeZeroNeZero_3

theorem tagAux_3 : NumFieldMvPolyCond_33 := supportSupFinCases tagA supportMapSubsetSupLe

end Arithmetic.AllDegreesForm.IsPoslyHomog
end

/- P.M19802 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF.PPM (sm6 UFRep)
variable [CardAbs]

namespace CardPrimeCond_4

section lists

theorem sumEq_80 {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, c f = D) :
    (L.map fun f => w f * c f).sum = (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun f hf => h f (List.mem_cons_of_mem a hf)), h a (by simp), add_mul]

theorem filterEqSum {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]

theorem univEq_6 {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [filterEqSum, Finset.sum_filter]
  exact Finset.sum_map_toList _ _

end lists

section specIdentity
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → WittVectorSubfieldCarrier p}

theorem depNonneg_3 (h1 : PrimeDepCond_7) (x x' : sm6 (IhCases ι V)) : 0 ≤ evalSubmodSubfield p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1

theorem depEqZero_11 (h1 : PrimeDepCond_7) {x x' : sm6 (IhCases ι V)}
    (h : submodDep_8 p dep N y x' ≤ submodDep_8 p dep N y x) :
    evalSubmodSubfield p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h

theorem depBound_19 (h1 : PrimeDepCond_7) (x x' x'' : sm6 (IhCases ι V)) :
    evalSubmodSubfield p dep N y x x'' ≤ evalSubmodSubfield p dep N y x x' + evalSubmodSubfield p dep N y x' x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.1

theorem depBound_18 (h1 : PrimeDepCond_7) (x x' x'' : sm6 (IhCases ι V)) :
    evalSubmodSubfield p dep N y x (x' ⊓ x'') ≤ evalSubmodSubfield p dep N y x x' + evalSubmodSubfield p dep N y x x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.2.1

theorem submodDepBound_9 (hloc : PrimeDepCond_4) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l = y w l) :
    submodDep_8 p dep N y (.atom (.t v T θ)) ≤ submodDep_8 p dep N y (.atom (.t w T' θ)) := by
  show (smDep4 dep _ (y v) (valLtOne2 T) (θ * N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype ≤
    (smDep4 dep _ (y w) (valLtOne2 T') (θ * N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype
  exact Submodule.comap_mono (hloc p dep (y v) (y w) T T' (θ * N)
      (fun l hl _ _ => by rw [hc l hl]) hT)

omit [Fintype ι] in
theorem submodDepBound_11 {x₀ b : sm6 (IhCases ι V)} {l : List (sm6 (IhCases ι V))} (hb : b ∈ l) :
    submodDep_8 p dep N y (sm6.sm45 x₀ l) ≤ submodDep_8 p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change submodDep_8 p dep N y a ⊓ submodDep_8 p dep N y (sm6.sm45 x₀ t) ≤ submodDep_8 p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)

end specIdentity

/-- 改写后证明和的比较关系。 -/
theorem sumLeRel {ι V : Type} {len : sm6 (IhCases ι V) → sm6 (IhCases ι V) → ℝ} {r : SmRules ι V} {o : V}
    {dp : V → ι → ℝ} {e D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g *
          (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e)
    (hP : ∀ f ∈ r.pl, len r.S f.P = D) (hz : ∀ f ∈ r.pl, len r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + e := by
  have h : (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    sumEq_80 r.pl (fun f => dp r.z f.ϖ * f.g)
        (fun f => len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [h] at hR
  exact hR

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem addBound_32 (hn : 0 < n) (l : sgA ι κ φ s) : subgroupAux_11 ι κ φ n s l ≤ n := by
  rcases l with m | c | castGt | matrixMvPoly | u <;> simp [subgroupAux_11]; omega

theorem inrMemSubgroup (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : sgA ι κ φ s) ∈ (subgroupAux_10 κ i : Finset (sgA ι κ φ s)) := by
  simp [subgroupAux_10]

theorem subgroupInclusion {i j : Fin s} (h : j ≤ i) : (subgroupAux_10 κ j : Finset (sgA ι κ φ s)) ⊆ subgroupAux_10 κ i := by
  intro l hl
  rcases l with m | c | castGt | ⟨j', m⟩ | u <;> simp [subgroupAux_10] at hl ⊢
  exact hl.trans h

theorem subgroupInclusion_2 (i : Fin s) : (subgroupAux_29 κ : Finset (sgA ι κ φ s)) ⊆ subgroupAux_10 κ i := by
  intro l hl
  rcases l with m | c | castGt | ⟨j', m⟩ | u <;> simp [subgroupAux_10, subgroupAux_29] at hl ⊢

end spec

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype κ] in
theorem valuesValBound {z : ι → WittVectorSubfieldCarrier p} {ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)} {pl : ℕ → ι}
    {v w : elim6 ι s (trEnd ι n s k)} {l : sgA ι κ Unit s}
    (h : elimTraceEnd_2 (s := s) (k := k) n z ρ pl v l = elimTraceEnd_2 (s := s) (k := k) n z ρ pl w l) :
    valuesAux (s := s) (k := k) n z ρ pl v l = valuesAux (s := s) (k := k) n z ρ pl w l := by
  simp only [valuesAux, Pt.valBd3, h]

theorem inrInl_29 (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    {i j : Fin s}
    (h : j ≤ i) (l : sgA ι κ Unit s) (hl : l ∈ (subgroupAux_10 κ j : Finset (sgA ι κ Unit s))) :
    elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl j)) l =
        elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u
  all_goals first
    | rfl
    | (simp [subgroupAux_10] at hl; simp [elimTraceEnd_2, hl, hl.trans h])

theorem inlInr_67 (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (i : Fin s)
    (l : sgA ι κ Unit s) (hl : l ∈ (subgroupAux_29 κ : Finset (sgA ι κ Unit s))) :
    elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inl ()) l =
        elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u <;> simp [subgroupAux_29] at hl <;> rfl

def subgroupMvPoly_2 {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (i : Fin s) :
    sgA ι κ Unit s → MvPolynomial (Fin d) (WittVectorSubfieldCarrier p)
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, _))) => X (e (pl j))
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

omit [Fintype κ] in
theorem evalEq_162 {d : ℕ} (e : ι ≃ Fin d) (z : ι → WittVectorSubfieldCarrier p)
    (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (trEnd ι n s k + 1)) (l : sgA ι κ Unit s) :
    eval (fun a => ((g (e.symm a) : ℕ) : WittVectorSubfieldCarrier p)) (subgroupMvPoly_2 e ρ pl i l) =
      elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [subgroupMvPoly_2, elimTraceEnd_2] <;>
      (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

omit [Fintype κ] in
theorem evalEq_160 {d : ℕ} (e : ι ≃ Fin d) {z : ι → WittVectorSubfieldCarrier p}
    {ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)}
    (pl : ℕ → ι) (i : Fin s) (hρ : ∀ c, eval z (ρ c) = 0) (l : sgA ι κ Unit s) :
    eval (fun a => z (e.symm a)) (subgroupMvPoly_2 e ρ pl i l) =
      elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [subgroupMvPoly_2, elimTraceEnd_2] <;>
      (try split_ifs) <;>
    simp [eval_rename, Function.comp_def, hρ]

end values

section main
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem submodDepValues_2 (hloc : PrimeDepCond_4) (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (pl : ℕ → ι) (N : ℝ)
    (i : Fin s) :
    submodDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
        (natAddZeta (ι := ι) (φ := Unit) (s := s) (k := k) κ n) ≤
      submodDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
          (submodSubgroup_2 (ι := ι) (φ := Unit) (k := k) κ n i) :=
  submodDepBound_9 hloc (subgroupInclusion_2 i) (fun l hl => valuesValBound (inlInr_67 z ρ pl i l hl))

theorem submodDepValues_3 (hloc : PrimeDepCond_4) (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (pl : ℕ → ι) (N : ℝ)
    {i j : Fin s} (h : j ≤ i) :
    submodDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
        (submodSubgroup_2 (ι := ι) (φ := Unit) (k := k) κ n j) ≤
      submodDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
          (submodSubgroup_2 (ι := ι) (φ := Unit) (k := k) κ n i) :=
  submodDepBound_9 hloc (subgroupInclusion h) (fun l hl => valuesValBound (inrInl_29 z ρ pl h l hl))

/-- 分情况证明submodDep_8的比较关系。 -/
theorem submodDepValues (hspanA : PrimeDepCond_8 CardAbs.normLePow) (hL : toAffPt2 ι κ Unit n s k) (hk : 1 ≤ k)
    (hn : 0 < n) {z : ι → WittVectorSubfieldCarrier p} {ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)} (pl : ℕ → ι)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) (hp : CardAbs.sz k < p) {N : ℝ}
    (hN : (CardAbs.sz k : ℝ) ≤ N)
    (i : Fin s) :
    submodDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
        (singleLe (ι := ι) (φ := Unit) (k := k) κ n i) ≤
      submodDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
          (submodSubgroup_2 (ι := ι) (φ := Unit) (k := k) κ n i) := by
  have hθ := hL.pos
  have hR : (0 : ℝ) < CardAbs.sz k := by exact_mod_cast
                                           (show 0 < CardAbs.sz k by have := CardAbs.facBd k; omega)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have hspecA : CardAbs.normLePow (Fintype.card ι) n (intermediateFieldAux_7 k s) < p := lt_trans hL.normLePow hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((intermediateFieldAux_7 k s : ℕ) : ℝ) * (intermediateFieldAux_2 k s * N) := by
    have h0 : (k : ℝ) / intermediateFieldAux_2 k s ≤ intermediateFieldAux_7 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
  set e := Fintype.equivFin ι
  have hdegAux : ∀ l, (subgroupMvPoly_2 e ρ pl i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
    · simp only [subgroupMvPoly_2, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · simp only [subgroupMvPoly_2, totalDegree_X]; exact hk
    · simp only [subgroupMvPoly_2]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [subgroupMvPoly_2]
  intro q hq
  change (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) ∈ smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p)
    (valuesAux (s := s) (k := k) n z ρ pl (.inr (.inl i))) (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldAux_2 k s * N)
  have hQ : (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) ∈ smDep p (subgroupAux_11 ι κ Unit n s)
      (ResGeo.PFC p) 1 N :=
    depIffSupp.2 fun a ha => (depIffSupp4.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ,
      (∀ a, 0 ≤ ω a ∧ ω a ≤ CardAbs.normLePow (Fintype.card ι) n (intermediateFieldAux_7 k s)) →
      (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) ∈ smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p)
        (Pt.valBd3 (fun l => n - subgroupAux_11 ι κ Unit n s l) fun l =>
            eval (fun a => ((ω a : ℤ) : WittVectorSubfieldCarrier p)) (subgroupMvPoly_2 e ρ pl i l))
        (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldAux_2 k s * N + intermediateFieldAux_2 k s * N) := by
    intro ω hω
    let g₀ : ι → Fin (resultantIffRoots ι n s k + 1) := fun m =>
      ⟨(ω (e m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (trEnd ι n s k + 1) := traceEnd_2 g₀
    have hg : ∀ a, ((ω a : ℤ) : WittVectorSubfieldCarrier p) = ((g (e.symm a) : ℕ) : WittVectorSubfieldCarrier p) := by
      intro a
      have h0 : ((g (e.symm a) : ℕ) : ℤ) = ω a := by
        conv_rhs => rw [← e.apply_symm_apply a]
        exact Int.toNat_of_nonneg (hω _).1
      rw [← h0, Int.cast_natCast]
    have htRank : (fun l => eval (fun a => ((ω a : ℤ) : WittVectorSubfieldCarrier p)) (subgroupMvPoly_2 e ρ pl i l)) =
        elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) := by
      funext l
      simp only [hg]
      exact evalEq_162 e z ρ pl i g l
    rw [htRank]
    unfold singleLe at hq
    have hmem := submodDepBound_11 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (N := N)
      (y := valuesAux (s := s) (k := k) n z ρ pl) (List.mem_map.2 ⟨g₀, by simp, rfl⟩) hq
    change (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) ∈ smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p)
      (valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))) (valLtOne2 (subgroupAux_10 κ i))
          (2 * intermediateFieldAux_2 k s * N) at hmem
    rwa [show 2 * intermediateFieldAux_2 k s * N = intermediateFieldAux_2 k s * N + intermediateFieldAux_2 k s * N by ring] at hmem
  have key := hspanA (Fintype.card ι) n (intermediateFieldAux_7 k s) p hspecA (sgA ι κ Unit s) (subgroupAux_11 ι κ Unit n s)
    (subgroupMvPoly_2 e ρ pl i) k (subgroupAux_10 κ i) N (intermediateFieldAux_2 k s * N) (intermediateFieldAux_2 k s * N) q (addBound_32 hn) hdegAux
    (mul_pos hθ hNpos) hM hQ hgr (fun a => z (e.symm a))
  have hEvalEq_14 : (fun l => eval (fun a => z (e.symm a)) (subgroupMvPoly_2 e ρ pl i l)) =
      elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) :=
    funext (evalEq_160 e pl i fun c => (hρ c).2)
  rw [hEvalEq_14] at key
  exact key

end main

section valEqZero23

def mvPolyAux_82 (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * eCImpl k)

def lenAux_5 (k s : ℕ) : ℝ := 1 / ((CardAbs.sz k : ℝ) * (mvPolyBound k s 1 * eCImpl k))

theorem valuePos_28 {k : ℕ} (hk : 1 ≤ k) : 0 < eCImpl k := by
  have hk0Aux : (0 : ℝ) < k := by exact_mod_cast hk
  unfold eCImpl
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos hk0Aux 2))

theorem powLeOne {k : ℕ} (hk : 1 ≤ k) : eCImpl k / (k : ℝ) ^ 2 ≤ 1 := by
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1Aux
  rw [div_le_one (by linarith)]
  unfold eCImpl
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

theorem valuePos_24 {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < mvPolyBound k s j := by
  have hk0Aux : (0 : ℝ) < k := by exact_mod_cast hk
  unfold mvPolyBound
  simp only [hj, ↓reduceIte]
  apply mul_pos
  · unfold mvPolyGt
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) hk0Aux))
  · exact pow_pos (div_pos (valuePos_28 hk) (pow_pos hk0Aux 2)) _

theorem unfoldIfNegLe {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : mvPolyBound k s 1 ≤ mvPolyBound k s j := by
  unfold mvPolyBound
  simp only [one_ne_zero, show j ≠ 0 by omega, ↓reduceIte]
  apply mul_le_mul_of_nonneg_left _ (by unfold mvPolyGt; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (valuePos_28 hk).le (sq_nonneg _)) (powLeOne hk) (by omega)

end valEqZero23

end CardPrimeCond_4

open CardPrimeCond_4 in
/-- 用归纳法证明条件 CardPrimeCond_4。 -/
theorem hspanValuePos : CardPrimeCond_4 := by
  intro h1 hloc hspanA ι κ _ _ n s k hι hκ hn hnk hL p _ z ρ pl x N dp dq hρ hp hN hPowBd4 hdpImpl hMatBd hR
  have hsk := hL.le
  have hk : 1 ≤ k := by omega
  have he := valuePos_28 hk
  have hc1 : 0 < mvPolyBound k s 1 := valuePos_24 hk one_ne_zero
  have hR0Aux : (0 : ℝ) < CardAbs.sz k := by exact_mod_cast
                                                (show 0 < CardAbs.sz k by have := CardAbs.facBd k; omega)
  have hA : 0 ≤ mvPolyAux_82 k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ lenAux_5 k s := (one_div_pos.2 (mul_pos hR0Aux (mul_pos hc1 he))).le
  set Y := valuesAux (s := s) (k := k) n z ρ pl
  have hInrEq_19 : ∀ (i : Fin s) (f : Unit), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) =
      dq i f := by
    intro i f
    cases f
    exact hdpImpl i
  let r : ℕ → ℝ := fun j =>
    if h : j < s then evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n ⟨j, h⟩) (sgElim κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n i) (sgElim κ n x i) :=
    fun i => by simp only [r, i.2, ↓reduceDIte]
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact depNonneg_3 h1 _ _
    · exact le_rfl
  have hSYImpl : ∀ i : Fin s, evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n i) (natAddZeta κ n) = 0 :=
    fun i => depEqZero_11 h1 (submodDepValues_2 hloc z ρ pl N i)
  have ext4 : ∀ i j : Fin s, j ≤ i → evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n i) (submodSubgroup_2 κ n j) = 0 :=
    fun i j h => depEqZero_11 h1 (submodDepValues_3 hloc z ρ pl N h)
  have hSLeSubmodCompletion : ∀ i : Fin s, evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n i) (singleLe κ n i) = 0 :=
    fun i => depEqZero_11 h1 (submodDepValues hspanA hL hk hn pl hρ hp hN i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero]
      exact (hSYImpl i).le
    | succ j ih =>
      intro hj
      have hi := i.2
      have hjs : j < s := by omega
      have hji : (⟨j, hjs⟩ : Fin s) ≤ i := show j ≤ (i : ℕ) by omega
      rw [subgroupElim_3]
      simp only [hjs, ↓reduceDIte]
      rw [Finset.sum_range_succ]
      refine (depBound_18 h1 _ _ _).trans ?_
      have h2' := depBound_19 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (N := N) (y := Y) h1
          (submodSubgroup_2 κ n i)
        (submodSubgroup_2 κ n ⟨j, hjs⟩) (sgElim κ n x ⟨j, hjs⟩)
      rw [ext4 i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have hstepA : ∀ i : Fin s, r i ≤ mvPolyAux_82 k * ∑ j ∈ Finset.range i, r j + lenAux_5 k s := by
    intro i
    rw [hrj i]
    have hD : evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (depBound_18 h1 _ _ _).trans ?_
      rw [hSYImpl i, add_zero]
      refine (depBound_18 h1 _ _ _).trans ?_
      rw [hSLeSubmodCompletion i, add_zero]
      exact hpre i i le_rfl
    have hD0 := depNonneg_3 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (N := N) (y := Y) h1 (submodSubgroup_2 κ n i)
      (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n)
    have hClBallMem := depNonneg_3 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (N := N) (y := Y) h1 (submodSubgroup_2 κ n i)
        (sgElim κ n x i)
    have hmem : subgroupElim_4 κ n x i (subgroupElim_3 κ n x i) ∈ (subgroupElim_2 ι κ Unit n s k x).rules :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).pl.map fun f =>
        dp (subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) := by
      simp only [subgroupElim_4, List.map_map, Function.comp_def, hInrEq_19]
      exact univEq_6 _ _
    have hrule : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) - intermediateFieldAux_14 k s (i + 1) (subEvalEq x i)) *
          evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n i) (sgElim κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) *
          evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n) + 1 /
              (CardAbs.sz k : ℝ) := by
      have h := sumLeRel (len := evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y)
          (o := (.inl () : elim6 ι s (trEnd ι n s k)))
        (dp := dp) (e := 1 / (CardAbs.sz k : ℝ))
        (D := evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n))
            (hR _ hmem)
        (fun f hf => by obtain ⟨pairIdentity, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨pairIdentity, -, rfl⟩ := List.mem_map.1 hf
          exact depEqZero_11 h1 (submodDepBound_9 hloc
              (Finset.singleton_subset_iff.2 (inrMemSubgroup i i pairIdentity))
            (fun l _ => rfl)))
      rw [hsum] at h
      exact h
    have hXAux_2 := hMatBd.2.2 i
    have hc : mvPolyBound k s 1 ≤ mvPolyBound k s (i + 1) := unfoldIfNegLe hk (by omega)
    have hcpos : 0 < mvPolyBound k s (i + 1) := valuePos_24 hk (by omega)
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)
    set X := evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n i) (sgElim κ n x i)
    set D := evalSubmodSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n)
    set sr5 := ∑ j ∈ Finset.range i, r j
    set c := mvPolyBound k s (i + 1)
    have h3 : c * eCImpl k * X ≤ c * (k : ℝ) ^ 2 / 3 * sr5 + 1 / (CardAbs.sz k : ℝ) := by
      have h4 : c * eCImpl k * X ≤ (S0 - intermediateFieldAux_14 k s (i + 1) (subEvalEq x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith [hMatBd.2.1 i]) hClBallMem
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * sr5 :=
          mul_le_mul hXAux_2 hD hD0 (div_nonneg (mul_nonneg hcpos.le (sq_nonneg _)) (by norm_num))
      linarith
    have hce : 0 < c * eCImpl k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * eCImpl k * (mvPolyAux_82 k * sr5 + lenAux_5 k s) =
        c * (k : ℝ) ^ 2 / 3 * sr5 + c / ((CardAbs.sz k : ℝ) * mvPolyBound k s 1) := by
      have heAux : eCImpl k ≠ 0 := he.ne'
      have hOneLeC_3 : mvPolyBound k s 1 ≠ 0 := hc1.ne'
      have hR' : (CardAbs.sz k : ℝ) ≠ 0 := hR0Aux.ne'
      unfold mvPolyAux_82 lenAux_5
      field_simp
    have e2 : 1 / (CardAbs.sz k : ℝ) ≤ c / ((CardAbs.sz k : ℝ) * mvPolyBound k s 1) := by
      rw [div_le_div_iff₀ hR0Aux (mul_pos hR0Aux hc1)]
      nlinarith
    rw [e1]
    linarith
  have hExp4 : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + lenAux_5 k s ≤
      (mvPolyAux_82 k + 2) ^ j * lenAux_5 k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ mvPolyAux_82 k * ∑ j' ∈ Finset.range j, r j' + lenAux_5 k s := hstepA ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega))
          (by linarith : (0 : ℝ) ≤ mvPolyAux_82 k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := hstepA i
  have h6Aux := hExp4 i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left h6Aux (by linarith : (0 : ℝ) ≤ mvPolyAux_82 k + 2)
  have bAux_3 : arTuple k s i / (CardAbs.sz k : ℝ) = (mvPolyAux_82 k + 2) ^ ((i : ℕ) + 1) * lenAux_5 k s := by
    unfold arTuple mvPolyAux_82 lenAux_5
    rw [mul_one_div, div_div]
    ring
  rw [bAux_3, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]

end Arithmetic.ConstTuple.RuleSystem.Over
end
end

/- P.M95121 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
  ConstTuple.ContainsSpecialLinearNumField
open APF.PPM (sm6 UFRep)
variable [CardAbs]

namespace ArithAllDegreesFormCond_40

theorem zMembership_9 {K σ A : Type} [Field K] [CommRing A] [Algebra K A]
    (ψ : MvPolynomial σ K →ₐ[K] A)
    {Z : Submodule K A} {B : MvPolynomial σ K} (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) :
        ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  have e : (monomial a (B.coeff a) : MvPolynomial σ K) = B.coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact Z.smul_mem _ (h a ha)

section CMProps
variable {L V : Type} [Fintype L] [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → WittVectorSubfieldCarrier p}

def submodSubfield_18 (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ) (y : V → L → WittVectorSubfieldCarrier p)
    (w : sm6 (IhCases L V)) :
    Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) dep) :=
  (submodDep_8 p dep N y w).map (smDep5 p dep (ResGeo.PFC p) N).subtype

omit [Fintype L] in
theorem submodSubfieldIffDep_2 {w : sm6 (IhCases L V)} {Q : psIdl (ResGeo.PFC p) dep} :
    Q ∈ submodSubfield_18 p dep N y w ↔ DepSubmodDepCond p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

omit [Fintype L] in
theorem submodSubfieldEq_3 (w w' : sm6 (IhCases L V)) :
    submodSubfield_18 p dep N y (w ⊓ w') = submodSubfield_18 p dep N y w ⊔ submodSubfield_18 p dep N y w' :=
  Submodule.map_sup _ _ _

omit [Fintype L] in
theorem qMemSubmodSubfield {w : sm6 (IhCases L V)} {l : List (sm6 (IhCases L V))}
    {Q : psIdl (ResGeo.PFC p) dep}
    (h : Q ∈ submodSubfield_18 p dep N y w) (hl : ∀ x ∈ l, Q ∈ submodSubfield_18 p dep N y x) :
    Q ∈ submodSubfield_18 p dep N y (.sm45 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := submodSubfieldIffDep_2.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := submodSubfieldIffDep_2.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact submodSubfieldIffDep_2.2 ⟨h1, h2, h3⟩
end CMProps

/-- 用归纳法证明子域的比较关系。 -/
theorem submodSubfieldBound_3 {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ}
    [Fact p.Prime] {N : ℝ}
    {y : elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → WittVectorSubfieldCarrier p} (x : CardZModCond ι Unit s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) :
    submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y (sgElim κ n x j) ≤
        submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y (subgroupElim_3 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [subgroupElim_3]
    split_ifs with h'
    · rw [submodSubfieldEq_3]
      exact le_sup_right
    · exact absurd j.2 h'
  | succ i _ ih =>
    rw [subgroupElim_3]
    split_ifs
    · rw [submodSubfieldEq_3]
      exact le_sup_of_le_left ih
    · exact ih

end ArithAllDegreesFormCond_40

open ArithAllDegreesFormCond_40

/-- 用归纳法证明条件 ArithAllDegreesFormCond_40。 -/
theorem cardHk : ArithAllDegreesFormCond_40 := by
  intro cAux_3 mulNegOfNegOfPos_3 mulNegOfNegOfPos_2 mulNegOfNegOfPos_4 mulNegOfNegOfPos_5 mulNegOfNegOfPos_6 ι κ _ _ n s k c1 c2 ofNatH ofNat2 hAddLeL p _ z ρ pl g τ γ x N hA hρ _ hN _
  have dvdRflAlg := hAddLeL.le
  have hk : 1 ≤ k := by omega
  have c3A : Fintype.card Unit ≤ k := by simpa using hk
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := intermediateFieldPos (s := s) hk
  have hNBound_7 : 3 ≤ intermediateFieldAux_2 k s * N := hAddLeL.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have inlInr : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : mvPolyGt k = k * k + k := by rw [mvPolyGt]; ring
  have hkkImpl : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨logDetGt, derivationAddSubmonoid⟩ := mulNegOfNegOfPos_2 ι κ n s k p ρ pl ofNatH hk hρ
  obtain ⟨r, hr⟩ : ∃ r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n), r = evalWittVector p n ρ := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Unit → psIdl (ResGeo.PFC p) fun _ : ι => n,
    U = fun j (_ : Unit) => grpOver p _ _ (X (pl j)) ^ g j := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → WittVectorSubfieldCarrier p,
    y' = valuesAux (s := s) (k := k) n z ρ pl := ⟨_, rfl⟩
  have hY := mulNegOfNegOfPos_4 cAux_3 ι κ n s k c1 c2 ofNatH ofNat2 dvdRflAlg p z ρ pl N hρ
  have hπ := mulNegOfNegOfPos_5 cAux_3 ι κ n s k c1 c2 ofNatH ofNat2 dvdRflAlg p z ρ pl N
  have hcp := mulNegOfNegOfPos_6 cAux_3 ι κ n s k c1 c2 ofNatH ofNat2 dvdRflAlg p z ρ pl N
  have hCutEqMin := mulNegOfNegOfPos_3 ι κ Unit n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg (fun j _ => g j) τ γ x p N hA hN
  rw [← hr] at derivationAddSubmonoid hY ⊢
  rw [← hy'] at hY hπ hcp ⊢
  rw [← hU]
  have hm : ∀ j, (max6 k s (j + 1) N : ℝ) ≤ mvPolyBound k s (j + 1) * N := fun j =>
    Nat.floor_le (mul_pos (valuePos_24 hk j) inlInr).le
  have hprodA : ∀ (j : ℕ) (P : Fin (max6 k s (j + 1) N) → psIdl (ResGeo.PFC p) fun _ : ι => n),
      (∀ a, P a ∈ submodSubfield_8 p n k r τ γ U j) →
      ∏ a, supId (κ := κ) (φ := Unit) (s := s) p n (P a) ∈ smDep p (subgroupAux_11 ι κ Unit n s) _ 1 (N / 4) :=
          fun j P hP => by
    rw [← map_prod, supEq_3]
    refine depBound_3 ?_ (powLeDep (infLeLeftNullLe j) _ (prodMemPow hP))
    have h1 := mul_le_mul_of_nonneg_right (mulBoundAux_25 (s := s) hk (j + 1)) inlInr.le
    have h2 := mul_le_mul (hm j) (show (k : ℝ) ≤ mvPolyGt k by linarith) (by linarith)
        (mul_pos (valuePos_24 hk j) inlInr).le
    linarith
  have hI : sm15 p (ResGeo.PFC p) n k r ≤ smDep p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine zMembership_9 (ev (ResGeo.PFC p) (fun _ : κ => n) r) fun a ha =>
        depBound_3 ?_ (supEq_3.1 (derivationAddSubmonoid a))
    exact mul_le_mul_of_nonneg_left (depIffSupp.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (max6 k s (i + 1) N) → psIdl (ResGeo.PFC p) fun _ : ι => n,
          (∀ a, P a ∈ submodSubfield_8 p n k r τ γ U i) →
      ∀ R : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s),
          R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
        R ∈ smDep p _ _ 1 (intermediateFieldIoc_2 k s (i + 1) * N) →
        (∏ a, supId (κ := κ) (φ := Unit) (s := s) p n (P a)) * R ∈
          submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (sgElim κ n x i) from
    fun i P hP R h1 h2 => submodSubfieldIffDep_2.1 (H _ i rfl P hP R h1 h2)
  intro j
  -- 对 j 作归纳，分别处理初始情形与归纳步骤。
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 hR2Impl
  subst hij
  have hs : 0 < s := i.pos
  have hNe2 := mul_le_mul_of_nonneg_right (sqrtBound_5 hk hs (show (i : ℕ) + 1 ≤ s from i.2)) inlInr.le
  have hValuePos_28 := mul_le_mul_of_nonneg_right (sqrtBound_5 hk hs i.2.le) inlInr.le
  have hqm : mvPolyGt k * max6 k s (i + 1) N + intermediateFieldIoc_2 k s (i + 1) * N ≤ intermediateFieldIoc_2 k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (valuePos_40 hk).le
    rw [addEq_93 i.2]
    linarith
  have hOT : (∏ a, supId (κ := κ) (φ := Unit) (s := s) p n (P a)) * R ∈ smDep5 p (subgroupAux_11 ι κ Unit n s)
      (ResGeo.PFC p) N :=
    SigDep.qDep3 (mulDep (hprodA i P hP) hR2Impl) (by linarith)
  refine qMemSubmodSubfield (submodSubfieldIffDep_2.2 ⟨hOT, hCutEqMin i _ P (hm i) (fun a => (hP a).1) R hR1⟩)
      fun w hw => ?_
  obtain ⟨inrAevalIff, hplAux, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hplAux
  obtain ⟨hDLeG, submonoidAux⟩ := hA.1 i f (List.mem_filter.1 hf).2
  replace hDLeG : (x.2.2.1 i f : ℕ) = g i := hDLeG
  have matrixAux_61 : g i ≤ k := hDLeG ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have hOneLeCastEq : (1 : ℝ) ≤ g i := Nat.one_le_cast.2 submonoidAux
  have hCastLeEq : (g i : ℝ) ≤ k := Nat.cast_le.2 matrixAux_61
  show _ ∈ submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (((subgroupElim_3 κ n x i ⊓ singleLe κ n i) ⊓ natAddZeta κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (maxIntermediateField k s (i + 1) (x.2.2.1 i f) + intermediateFieldAux_2 k s)))
  rw [submodSubfieldEq_3, submodSubfieldEq_3, submodSubfieldEq_3, hDLeG]
  obtain ⟨Z₀, dependsOnAux_13⟩ : ∃ Z₀, Z₀ = submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (subgroupElim_3 κ n x i) ⊔
    submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (singleLe κ n i) ⊔ submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y'
        (natAddZeta κ n) ⊔
    submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (maxIntermediateField k s (i + 1) (g i) + intermediateFieldAux_2 k s))) :=
          ⟨_, rfl⟩
  have aevalEqAeval : submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (subgroupElim_3 κ n x i) ≤ Z₀ :=
    dependsOnAux_13 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have hLeSupOfLeLeftEq_2 : submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (singleLe κ n i) ≤ Z₀ :=
    dependsOnAux_13 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have hLeSupOfLeLeftEq : submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (natAddZeta κ n) ≤ Z₀ :=
      dependsOnAux_13 ▸ le_sup_of_le_left le_sup_right
  have valueNonpos : submodSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (maxIntermediateField k s (i + 1) (g i) + intermediateFieldAux_2 k s))) ≤ Z₀ :=
    dependsOnAux_13 ▸ le_sup_right
  rw [← dependsOnAux_13]
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ supId (κ := κ) (φ := Unit) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (supId (κ := κ) (φ := Unit) (s := s) p n).toLinearMap),
        fun _ => Iff.rfl⟩
  rw [← map_prod, ← hZImpl]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * intermediateFieldAux_2 k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, max6 k s (a + 1) N := ⟨_, rfl⟩
  have b1A : 3 * intermediateFieldAux_2 k s * N < b := by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have b2A : (b : ℝ) ≤ 3 * intermediateFieldAux_2 k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * intermediateFieldAux_2 k s * N by positivity)]
  have hAddEqBy : (c : ℝ) ≤ 1 + 2 * mvPolyBound k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (rangeLeMul hk i.2.le) inlInr.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : mvPolyBound k s (i + 1) * N < max6 k s (i + 1) N + 1 := Nat.lt_floor_add_one _
  have s1 := mulLeAdd_8 hk i.2
  have s2 := lamBound_18 hk i.2
  have hMulLeMulOfNonnegRightEq_7 := mul_le_mul_of_nonneg_right s1 inlInr.le
  have hMulLeMulOfNonnegRightEq_8 := mul_le_mul_of_nonneg_right s2 inlInr.le
  obtain ⟨E, hE⟩ : ∃ E, max6 k s (i + 1) N = E + b + c := by
    have : b + c ≤ max6 k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ max6 k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨max6 k s (i + 1) N - (b + c), by omega⟩
  have hEImpl : (max6 k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have subalgebraAux_4 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have b0A : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [hEImpl, hq] at hqm
  have hle : ((Submodule.span _ {U i f} ⊔ sm15 p _ n k r ⊔ null p _ n k r τ γ U i) * smDep
      p _ _ 1 k) ^
      max6 k s (i + 1) N ≤ Z := by
    rw [hE]
    refine pSExpand (y := k * k) ?_ hI ((nullBound_3 i).trans (depBound_3 hkkImpl)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact depBound_3 (mul_le_mul_of_nonneg_right hCastLeEq (by linarith))
          (powDep (supEq_3.1 (logDetGt i i.2)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((hZImpl _).2 ?_)
      have hg : maxIntermediateField k s (i + 1) (g i) = g i *
          (mvPolyBound k s (i + 1) - 2 * mvPolyBound k s i - 4 * intermediateFieldAux_2 k s) - 4 * intermediateFieldAux_2 k s := by
        rw [maxIntermediateField, maxAux_7, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤
            mvPolyBound k s (i + 1) - 2 * mvPolyBound k s i - 4 * intermediateFieldAux_2 k s by linarith) hOneLeCastEq
        linarith
      have := submodSubfieldIffDep_2.2 (hπ i (maxIntermediateField k s (i + 1) (g i)) (g i * E) _ _ (le_max_left _ _) (by
        have h1 : (mvPolyBound k s (i + 1) - 2 * mvPolyBound k s i - 4 * intermediateFieldAux_2 k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i)
        rw [hg]; push_cast; linarith) (mulDep (supEq_3.2 hC) hR2Impl) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCastLeEq subalgebraAux_4)
            (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [submodSubfieldEq_3] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le hLeSupOfLeLeftEq_2 valueNonpos this
    · rw [sm15, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine zMembership_9 (ev (ResGeo.PFC p) (fun _ : κ => n) r)
          (Z := Z.comap (LinearMap.mulRight _ C))
        fun a ha => (hZImpl _).2 ?_
      have h1 := depIffSupp3.1 (powLeDep_2 inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (depIffSupp.1 (powLeDep inf_le_right b hB) a ha)
          (by linarith : (0 : ℝ) ≤ k)
      have := submodSubfieldIffDep_2.2 (hY i a _ _ (by linarith) (mulDep (supEq_3.2 hC) hR2Impl)
          (by push_cast; linarith))
      rw [submodSubfieldEq_3] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le hLeSupOfLeLeftEq_2 hLeSupOfLeLeftEq this
    · rw [hc]
      refine nullLeZ (fun a => max6 k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine powLeZ (Z := Z.comap (LinearMap.mulRight _ C)) (fun P' hP' => (hZImpl _).2 ?_) ha
      have hC' : C ∈ smDep p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine depBound_3 ?_ hC
        have := mul_le_mul_of_nonneg_left hkkImpl c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _ (by omega) hC' (mulDep (hprodA j P' hP') hR2Impl)
          (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (supId p n C), mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem fun J hJA => ?_)).1 (hLeSupOfLeLeftEq_2 (submodSubfieldIffDep_2.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine aevalEqAeval (submodSubfieldBound_3 x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ (⟨j, hjs⟩ : Fin s))) (intermediateFieldIoc k s (i + 1) * N) :=
            depIffSupp.2 fun a ha =>
          (suppLeSumLe (memFilterMemUnivLe (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans
              (depIffSupp.1 hR1 a ha)
        refine depBound_3 ?_ (mulDep ((hS J hJA).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (intermediateFieldBound_4 hk (show j + 1 < i + 1 by omega) i.2) inlInr.le
        show _ ≤ intermediateFieldIoc k s (j + 1) * N
        linarith
      · refine depBound_3 ?_ (mulDep (hS J hJA).2.1 hR2Impl)
        have := mul_le_mul_of_nonneg_right (leInductionBaseLe hk (show j + 1 ≤ i from hj) i.2.le) inlInr.le
        show _ ≤ intermediateFieldIoc_2 k s (j + 1) * N
        linarith
  exact hle (prodMemPow fun a => (Submodule.mem_iInf _).1 (hP a).2 f)

end Arithmetic.ConstTuple.RuleSystem.Over
end
end

/- P.M17534 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF.PPM (sm6 UFRep)
variable [CardAbs]

namespace CardPrimeCond_5
variable {ι κ : Type} {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem subfieldValues [Fintype ι] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (i : Fin s)
    (F : psIdl (ResGeo.PFC p) fun _ : ι => n) :
    ev (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s) (valuesAux (s := s) (k := k) n z ρ pl (.inr (.inl i)))
        (supId (κ := κ) (φ := Unit) (s := s) p n F) = ev (ResGeo.PFC p) (fun _ : ι => n) z F := by
  unfold supId ev
  rw [MvPolynomial.aeval_rename]
  congr 2
  funext v
  simp [valuesAux, Pt.valBd3, elimTraceEnd_2, elimInrSubgroup, subgroupAux_11]

theorem valuesAux_3 [Fintype ι] [Fintype κ] (z : ι → WittVectorSubfieldCarrier p)
    (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (i j : Fin s)
    (hij : i ≤ j) : ∀ l ∈ subgroupAux_10 κ i, valuesAux (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      valuesAux (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
  intro l hl
  have key : elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
    rcases l with m | c | castGt | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [subgroupAux_10, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [elimTraceEnd_2, hl, le_trans hl hij]
    · rfl
  simp only [valuesAux, Pt.valBd3, key]

theorem sizePos (k : ℕ) : (0 : ℝ) < CardAbs.sz k := by
  exact_mod_cast (show 0 < CardAbs.sz k by have := CardAbs.facBd k; omega)

end CardPrimeCond_5

open CardPrimeCond_5 in
/-- 用反证法证明条件 CardPrimeCond_5。 -/
theorem leIffValLeVal : CardPrimeCond_5 := by
  intro h1 lamAux_79 hloc h2 h9Aux h10Aux ι κ _ _ n s k hι hκ hn0Aux hnk hAddLeL p _ z ρ pl g τ γ x N dp dq hρ
      hp hN hPowBd4
    hdpImpl hMatBd hOneBound_44 elimSym_2 F hF
  -- 假设相反的条件 hNeA，以下推出矛盾。
  by_contra hNeA
  obtain ⟨i, hi, G, hG, hG0Aux⟩ := nullNeSubfield p _ τ γ _ z s F hF hNeA
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  have hsk := hAddLeL.le
  have hθ := hAddLeL.pos
  have hCountEq := hAddLeL.count
  have hLeIffValLeVal_2 := oneStrictBound_12 k s hk hsk
  have hPowEqBy_19 : (4 * k ^ 2 + 2 * k + 1) * k ≤ CardAbs.sz k := by
    have := CardAbs.facBd k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have hNpos : 0 < N := lt_of_lt_of_le (sizePos k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have hiL : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  set eisensteinSeriesUpperHalfPlane := valuesAux (s := s) (k := k) n z ρ pl with hyv
  have hLeIffValLeVal := h9Aux ι κ n s k hι hκ hn0Aux hnk hAddLeL p z ρ pl g τ γ x N elimSym_2 (fun c => (hρ c).1) hp hN hPowBd4
    i' (fun _ => G) (fun _ => hG)
  have htRank : ev (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s) (eisensteinSeriesUpperHalfPlane (.inr (.inl L)))
      (∏ _a : Fin (max6 k s (i' + 1) N), supId (κ := κ) (φ := Unit) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [hyv, subfieldValues z ρ pl L G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hG0Aux
  have hE := lamAux_79 p (subgroupAux_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (.inr (.inl L)) (intermediateFieldAux_2 k s) (sgElim κ n x i')
    (∏ _a : Fin (max6 k s (i' + 1) N), supId (κ := κ) (φ := Unit) (s := s) p n G) htRank hθ
    (fun R hR => hLeIffValLeVal R
      (rMemSubmodDep p _ (subgroupAux_10 (ι := ι) (φ := Unit) κ i') hNpos.le (intermediateFieldBound_3 hθ _) hR).1
      (rMemSubmodDep p _ (subgroupAux_10 (ι := ι) (φ := Unit) κ i') hNpos.le (intermediateFieldBound_2 k s _) hR).2)
  have hL : (sm6.atom (IhCases.t (.inr (.inl L)) Finset.univ (intermediateFieldAux_2 k s)) :
      sm6 (IhCases (sgA ι κ Unit s) (elim6 ι s (trEnd ι n s k)))) = submodSubgroup_2 κ n L := by
    simp only [submodSubgroup_2, L, univMemFilter hs]
  rw [hL] at hE
  have hAddNonneg_4 := h10Aux h1 hloc h2 ι κ n s k hι hκ hn0Aux hnk hAddLeL p z ρ pl x N dp dq hρ hp hN hPowBd4
    hdpImpl hMatBd hOneBound_44 i'
  have hMem_22 : submodDep_8 p (subgroupAux_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (submodSubgroup_2 κ n i') ≤
      submodDep_8 p (subgroupAux_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (submodSubgroup_2 κ n L) := by
    have hsub : subgroupAux_10 (ι := ι) (φ := Unit) κ i' ⊆ subgroupAux_10 (ι := ι) (φ := Unit) κ L := by
      rw [show subgroupAux_10 (ι := ι) (φ := Unit) κ L = Finset.univ from univMemFilter hs]; exact
          Finset.subset_univ _
    have hc := hloc p (subgroupAux_11 ι κ Unit n s) (eisensteinSeriesUpperHalfPlane (.inr (.inl i'))) (eisensteinSeriesUpperHalfPlane (.inr (.inl L)))
      (subgroupAux_10 (ι := ι) (φ := Unit) κ i') (subgroupAux_10 (ι := ι) (φ := Unit) κ L) (intermediateFieldAux_2 k s * N)
      (fun l hl j _ => by rw [hyv, valuesAux_3 z ρ pl i' L hiL l hl]) hsub
    exact Submodule.comap_mono hc
  have hcomapA := h1 p (subgroupAux_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (submodSubgroup_2 κ n L) (submodSubgroup_2 κ n i') (sgElim κ n x i')
  have hzeroA := hcomapA.2.2.2.2.1 hMem_22
  have htriAux := hcomapA.2.2.2.2.2.1
  have hcard := cardLePow_7 (ι := ι) (κ := κ) (φ := Unit) hι hκ
      (by simp only [Fintype.card_unit]; omega) hnk hsk
  have hb : (Fintype.card (inrE (subgroupAux_11 ι κ Unit n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans hPowEqBy_19)).trans hN
  have hR := cardLeFinrank_2 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (K := ResGeo.PFC p) hθ hNpos hb
  have hD := finrankPos_2 p (subgroupAux_11 ι κ Unit n s) hNpos
  have hlowAux : (intermediateFieldAux_2 k s / 2) ^ Fintype.card (inrE (subgroupAux_11 ι κ Unit n s)) ≤
      (Module.finrank (ResGeo.PFC p) (smDep6 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) 1
          (intermediateFieldAux_2 k s * N)) : ℝ) /
        Module.finrank (ResGeo.PFC p) (DualCarrier p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have bAux_3 : arTuple k s (i' : ℕ) / (CardAbs.sz k : ℝ) ≤ arTuple k s s / (CardAbs.sz k : ℝ) :=
    div_le_div_of_nonneg_right (unfoldDivLeDivOfNonnegRightLe (by simp only [i']; omega)) (sizePos k).le
  linarith

end Arithmetic.ConstTuple.RuleSystem.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
  DivLeDivOfNonnegLeftHQTheory modularCard
open APF.PPM (sm6 UFRep)
variable [CardAbs]

namespace NumFieldCardCond_5

variable {F : Type} [Field F] [NumberField F]

theorem arithmeticEqLog (a : ℤ) : varLocalHeight (a : 𝓞 F) = intHt a := by
  unfold varLocalHeight intHt
  congr 2
  have h : ((a : 𝓞 F) : F) = ((a : ℤ) : F) := rfl
  rw [h, house_intCast, Int.cast_abs]

theorem valueEqZero_33 : varLocalHeight (0 : 𝓞 F) = 0 := by
  have h := arithmeticEqLog (F := F) 0
  rw [Int.cast_zero] at h
  rw [h, valueEqZero_128]

theorem logBound_133 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    varLocalHeight (a : 𝓞 F) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have e : varLocalHeight (a : 𝓞 F) = intHt (a : ℤ) := by rw [← arithmeticEqLog (F := F), Int.cast_natCast]
  rw [e]; exact logBound_44 k h

theorem mulLeJ {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (hJA : 0 ≤ J)
    (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

end NumFieldCardCond_5

open NumFieldCardCond_5 in
/-- 分情况证明条件 NumFieldCardCond_5。 -/
theorem cardConstantSizeC : NumFieldCardCond_5 := by
  intro mulNegOfNegOfPos F _ _ ι κ _ _ n s k c1 c2 c3A ofNatH hAddLeL Q J pl w g τ γ M q y e ρ x hJA hτ hw hyeImpl hρ hQQ_2 hA
  have hk : 1 ≤ k := by omega
  obtain ⟨hHQQ_5, he2Impl, hOneDivEq, hL⟩ := valEqZero23 hAddLeL hk
  have hIdealEqPosOfNeZero : (0:ℝ) < CardAbs.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (CardAbs.sz k : ℝ) ≤ J := by exact_mod_cast hJA
  have hAevalGtElim : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have hRLeJ : (CardAbs.sz k : ℝ) ≤ J := by nlinarith
  have hIdealEqBy : (0:ℝ) < J := by linarith
  have hJ0Aux : (0:ℝ) ≤ J := hIdealEqBy.le
  have he1 : 1 / (CardAbs.sz k : ℝ) ≤ eCImpl k / k := by
    have : 1 / (CardAbs.sz k : ℝ) ≤ 2 / (CardAbs.sz k : ℝ) := by gcongr; norm_num
    linarith
  have hAddEqLeRfl : ((Q:ℝ) + 1) * (CardAbs.sz k : ℝ) ≤ (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) := by
    push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) := by nlinarith
  have hQPos : 0 < (Q + 1) * CardAbs.sz k :=
      Nat.mul_pos (Nat.succ_pos Q) (by have := CardAbs.facBd k; omega)
  have inl57 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have htMImpl : ∀ m, 1 / (CardAbs.sz k : ℝ) ≤ (maxSubgroup x m : ℝ) := fun m => by linarith [(hA2 m).1, inl57 m]
  have htT : ∀ l, 1 / (CardAbs.sz k : ℝ) ≤ (subgroupAux_14 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (CardAbs.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one hIdealEqPosOfNeZero]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact htMImpl m
    · exact h1
    · exact h1
    · exact htMImpl m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (trEnd ι n s k + 1)) m, ((gp m : ℕ)) ≤ gBA (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have htLeRk : ∀ l, (Q:ℝ) * (varLocalHeight (y l) - e l * Real.log q) ≤ J := fun l =>
    mulLeJ hAevalGtElim hQQ' hJ0Aux (hyeImpl l).2
  have hz0Aux : ∀ l : sgA ι κ Unit s, ((0:ℕ):ℝ) * Real.log q ≤
      ((subgroupAux_14 (κ := κ) x l : ℝ) - 1 / (CardAbs.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) hJ0Aux
  have hs0 : ∀ a : 𝓞 F, (Q:ℝ) * varLocalHeight a ≤ J → (Q:ℝ) * (varLocalHeight a - ((0:ℕ):ℝ) * Real.log q) ≤ J :=
      fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have hNormStrictBound : (Q:ℝ) * varLocalHeight (0 : 𝓞 F) ≤ J := by rw [valueEqZero_33, mul_zero]; exact hJ0Aux
  have hnatImpl : ∀ a : ℕ, a ≤ gBA (Fintype.card ι) n k s → (Q:ℝ) * varLocalHeight (a : 𝓞 F) ≤ J := fun a ha =>
    intermediateFieldBound hAevalGtElim (logBound_133 k ha) hL hOneDivEq hIdealEqPosOfNeZero hJ'
  have hplAux : ∀ j, (e (pl j) : ℝ) * Real.log q ≤ J / 4 := fun j => by
    have h1 := (hyeImpl (pl j)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j)).2 hJ0Aux
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤
        ((subgroupAux_14 (κ := κ) x l : ℝ) - 1 / (CardAbs.sz k : ℝ)) * J ∧
      (Q : ℝ) * (varLocalHeight (elimTraceEnd (s := s) (k := k) n y ρ pl v l) -
        ((elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hasDerivAtGtAeval hJ0Aux (hyeImpl m).1 (hA2 m).1 he1, htLeRk m⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨arrEq NNReal.coe_one hJ0Aux (hplAux j) hHQQ_5, htLeRk (pl j)⟩
    · by_cases hji : j ≤ i
      · have hvAux : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          ite_eq_left hji
        have htRank : elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) =
            e m := ite_eq_left hji
        rw [hvAux, htRank]; exact ⟨hasDerivAtGtAeval hJ0Aux (hyeImpl m).1 (hA2 m).1 he1, htLeRk m⟩
      · have hvAux : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          ite_eq_right hji
        have htRank : elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [hvAux, htRank]; exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ (hnatImpl _ (hgp gp m))⟩
    · exact ⟨hz0Aux _, hs0 _ (valuationBound_18 hAevalGtElim (mulNegOfNegOfPos F ι k _ (gBA (Fintype.card ι) n k s) J (ρ c)
          (fun m => (gp m : ℕ)) c1
        hQPos (hgp gp) (hρ c)) hAddEqLeRfl hHQQ_5 hL hOneDivEq hJ')⟩
    · exact ⟨hz0Aux _, hs0 _ (hnatImpl _ (hgp gp _))⟩
    · by_cases hji : j ≤ i
      · have hvAux : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp)))
            (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : 𝓞 F) := ite_eq_left hji
        rw [hvAux]; exact ⟨hz0Aux _, hs0 _ (hnatImpl _ (hgp gp m))⟩
      · have hvAux : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp)))
            (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [hvAux]; exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
  · intro v hvAux
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (hvAux i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change subgroupAux_25 κ x i l = subgroupAux_14 (κ := κ) x l ∨
      (subgroupAux_25 κ x i l = 0 ∧ elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inl i)) l = 0)
    unfold subgroupAux_25
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [subgroupAux_10]) hl
      · exact absurd (by simp [subgroupAux_10]) hl
      · exact absurd (by simp [subgroupAux_10]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [subgroupAux_10, h])
        exact ite_eq_right hji
      · exact absurd (by simp [subgroupAux_10]) hl
  · intro r hr f hf
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
    change y (pl i) ∣ M ∧ 2 * logNorm (y (pl i)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (CardAbs.sz k : ℝ)) * J
    obtain ⟨-, hWMemM, hwJ⟩ := hw i i.2
    rw [hQQ_2 i i.2]
    exact ⟨hWMemM, mulBoundAux_16 NNReal.coe_one hJ0Aux hwJ hHQQ_5⟩

theorem memMapLengthMap : RulesCondSubgroupElimCond := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end Arithmetic.ConstTuple.RuleSystem.Over

end

end
end

/- P.M40608 -/
section
section

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCond.WinWt
open Arithmetic.E.MonicCond
open WVD WVD.Count

/-- 用反证法证明条件 LiftCountCond。 -/
theorem arithmeticBddDegree : LiftCountCond := by
  intro n q b c' hb hc' l p hp T hT
  classical
  have h1 : l + b ≤ 2 * ((l + b + 1) / 2) := by omega
  have h2 : 2 * ((l + b + 1) / 2) ≤ l + b + 1 := by omega
  unfold mBImpl at hT ⊢
  generalize (l + b + 1) / 2 = h at h1 h2 hT ⊢
  set m := 4 ^ h - 1 with hm
  have h4 : m + 1 = 4 ^ h := by have := Nat.one_le_pow h 4 (by norm_num); omega
  have h4Impl : (4 : ℕ) ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
  have hT0Aux : 0 < T := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos hp _)) hT
  set z : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((1 : ℝ) / ((2 * T : ℕ) : ℝ)) with ratFunc_83
  have hz : z ^ (2 * T) = 2⁻¹ := by
    rw [ratFunc_83, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have : (1 : ℝ) / ((2 * T : ℕ) : ℝ) * ((2 * T : ℕ) : ℝ) = 1 := by
      rw [div_mul_cancel₀]; exact_mod_cast (by omega : 2 * T ≠ 0)
    rw [this, ENNReal.rpow_one]
  have hz0Aux : 0 < z := ENNReal.rpow_pos (by simp) (by simp)
  have hz1Aux : z < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num))
    (div_pos one_pos (by exact_mod_cast (by omega : 0 < 2 * T)))
  have hx0 : 0 < z ^ 2 := pos_iff_ne_zero.2 (pow_ne_zero 2 hz0Aux.ne')
  have hx1 : z ^ 2 < 1 := pow_lt_one₀ (by positivity) hz1Aux two_ne_zero
  have hxTAux : (z ^ 2) ^ T = 2⁻¹ := by rw [← pow_mul]; exact hz
  obtain ⟨hF0, hFtImpl⟩ := valueNeZero_59 (n := n) (m := m) hp hx1
  set F := eNNRealLeMetric (n := n) (m := m) (z ^ 2) (wittVector_10 p) (fun _ => True) with hArgEq
  refine ⟨z ^ 2, hx0, hx1, ?_⟩
  have t1 : ∀ i : Fin n, 2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => a.wt (wittVector_8 p i) < l * T) ≤ 2 * F := by
    intro i
    have hl := addGeMul (l := l) hp hxTAux hT i
    apply equivEqZero l
    have hc : (2 : ℝ≥0∞) ^ (l + b) ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
      have : 2 ^ (l + b) ≤ m + 2 := by
        calc 2 ^ (l + b) ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) h1
          _ = m + 1 := by rw [h4, h4Impl]
          _ ≤ m + 2 := by omega
      exact_mod_cast this
    calc 2 ^ l * (2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T))
        = 2 ^ (l + b) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T) := by
          rw [pow_add, mul_assoc]
      _ ≤ ((m + 2 : ℕ) : ℝ≥0∞) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T) := by gcongr
      _ ≤ 2 * 2 ^ l * F := hl
      _ = 2 ^ l * (2 * F) := by ring
  have t2 : ∀ i : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) ≤ 2 * F := by
    intro i
    have hu := mat88 (u := h + c') hp hz h4.le i
    apply equivEqZero h
    have hmono := sumLeSumOfSubsetOfNonnegLogNonnegLe (m := m) (z ^ 2) (wittVector_10 p)
      (A := fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))
      (B := fun a => 2 * (h + c') * T < a.wt (wittVector_8 p i)) (fun a ha => lt_of_le_of_lt (by
        calc 2 * (h + c') * T = 2 * h * T + 2 * c' * T := by ring
          _ ≤ (l + b + 1) * T + 2 * c' * T := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T := by ring) ha)
    calc 2 ^ h * (2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)))
        = 2 ^ (h + c') * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) := by rw [pow_add, mul_assoc]
      _ ≤ 2 ^ (h + c') * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => 2 * (h + c') * T < a.wt (wittVector_8 p i)) := by gcongr
      _ ≤ 2 * 2 ^ h * F := hu
      _ = 2 ^ h * (2 * F) := by ring
  have hcast : ((m + 1 : ℕ) : ℝ≥0∞) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
    have : (m + 1) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
      rw [h4, h4Impl, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num)
        (le_of_le_of_eq (Nat.mul_le_mul_right n h2) (by ring))
    exact_mod_cast this
  have t3A : ∀ (e : Fin n → ℕ) (i0 : Fin n), 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))
      ≤ (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
    intro e i0
    set E := ∑ i, e i with hE
    have hu := wittVector_35 (u := h + c' + E) (l := l) hp hz h4.le i0
    have hmono := sumLeSumOfSubsetOfNonnegLogNonnegLe (m := m) (z ^ 2) (wittVector_18 p)
      (A := fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (wyA p i0))
      (B := fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (wyA p i0))
      (fun a ha => ⟨ha.1, lt_of_le_of_lt (by
        calc 2 * (h + c' + E) * T = 2 * h * T + (2 * c' * T + 2 * T * E) := by ring
          _ ≤ (l + b + 1) * T + (2 * c' * T + 2 * T * E) := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T + 2 * T * E := by ring) ha.2⟩)
    set S := eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (wyA p i0)) with hS
    have hE2Aux : 2 ^ E * (2 ^ c' * S) ≤ 2 * 2 ^ ((b + 1) * n) * F := by
      apply equivEqZero (h + l * n)
      calc 2 ^ (h + l * n) * (2 ^ E * (2 ^ c' * S)) = 2 ^ (h + c' + E) * 2 ^ (l * n) * S := by ring
        _ ≤ 2 ^ (h + c' + E) * 2 ^ (l * n) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (wyA p i0)) := by
          gcongr
        _ ≤ 2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * F := hu
        _ ≤ 2 * 2 ^ h * (2 ^ (l * n) * 2 ^ ((b + 1) * n)) * F := by gcongr
        _ = 2 ^ (h + l * n) * (2 * 2 ^ ((b + 1) * n) * F) := by ring
    calc 2 ^ c' * S = (2⁻¹) ^ E * (2 ^ E * (2 ^ c' * S)) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_pow, one_mul]
      _ ≤ _ := by gcongr
  have s1 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => a.wt (wittVector_8 p i) < l * T)) ≤ F := by
    apply equivEqZero b
    calc 2 ^ b * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T)))
        = 4 * q * ∑ i : Fin n, 2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T) := by rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t1 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ b * F := by gcongr; exact_mod_cast hb
  have s2 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))) ≤ F := by
    apply equivEqZero c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))))
        = 4 * q * ∑ i : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t2 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ c' * F := by
          gcongr
          exact_mod_cast le_trans (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
            (Nat.le_mul_of_pos_right _ (by positivity))) hc'
  have s3A : 4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))) ≤ F := by
    apply equivEqZero c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2)
          (wittVector_18 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))))
        = 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2)
          (wittVector_18 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0)) := by
          simp_rw [← Finset.mul_sum]; rw [ENNReal.tsum_mul_left]; ring
      _ ≤ 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n,
          (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
          gcongr 4 * q * ?_
          exact tsum_le_tsum fun e => Finset.sum_le_sum fun i0 _ => t3A e i0
      _ = 4 * q * (n * (2 * 2 ^ ((b + 1) * n) * F) *
          ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun e => by ring
      _ = ((8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) : ℕ) : ℝ≥0∞) * F := by
          rw [sumEqPow_3]; push_cast; ring
      _ ≤ 2 ^ c' * F := by gcongr; exact_mod_cast hc'
  have key := add_le_add (add_le_add s1 s2) s3A
  have ltTransPolyEqLt : 3 * F < 4 * F := by
    rw [mul_comm 3, mul_comm 4]; exact ENNReal.mul_lt_mul_right hF0 hFtImpl (by norm_num)
  -- 假设相反的条件 hNeA，以下推出矛盾。
  by_contra hNeA
  push Not at hNeA
  have : 4 * F ≤ 3 * F := by
    calc 4 * F ≤ 4 * ((q : ℝ≥0∞) * (∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T)
        + ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0)))) := by
          gcongr
      _ = _ := by ring
      _ ≤ F + F + F := key
      _ = 3 * F := by ring
  exact absurd ltTransPolyEqLt (not_lt.2 this)

end Arithmetic.E.MonicCond.WinWt

end

end

section

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCond.WinWt
open Arithmetic.E.MonicCond

open WVD WVD.EmbDomainInjectiveTsumSumTheory in
/-- 逐步推得条件 ArithMonicCondCond_3。 -/
theorem outPrime_3 : ArithMonicCondCond_3 := by
  classical
  intro n q c m l hm p _ T hT k _ _ B'
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := actEqY (A := ProjH n m) (C := Option (Fin q) × IsCMCond_2 p n m l c T)
    (k := k) (fun a => a.wt (wittVector_10 p)) (fun cc => subMemL p n m l c T cc.2) hx0 hx1
    (by rw [isCMCondEqSum]; simpa [eNNRealLeMetric] using hx)
    (fun cc a' => algebraMapLeMul p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => subMembershipBound_2 _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨starRingEndEqPadicAlgCl u, valueNeZero_61 hu0, supportedMembership_4 u, ?_, fun b i => polynomialCondArith (hsome b) i,
    fun b e i0 i => arithmeticActionChart (B' b) e i0 i (insertGtMul (hsome b) i),
    fun b e i0 => polynomialCondArith_2 (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := supEqEqD (supportedMembership_4 u) hd
  have hupAux : ∀ i, a.wt (wittVector_8 p i) ≤ (l + c) * T := fun i => by
    have := polynomialCondArith hnone i (supId a) (by rwa [arEqEval, depEqQ])
    rwa [finsuppEq_24] at this
  rw [finsuppEq_24, depEqSum]
  calc ∑ i, a.wt (wittVector_8 p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => hupAux i
    _ = n * ((l + c) * T) := by simp

open APF.PPM.WCP in
/-- 逐步推得条件 ArithMonicCondCond_2。 -/
theorem mulLeMulRightMatrix : ArithMonicCondCond_2 := by
  intro c m l hm p _ K _ _ _ r T hr hT
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K
      (XNeZeroWt.mat227 (WittVector p K))
  obtain ⟨Q, rfl⟩ := XNeZeroWt.elimInrIffLab hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hT0Aux : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), pMemSm.2 ⟨fun i => depIffSupp.2 fun a ha => ?_, ?_⟩⟩
  · have hupAux := hP.up 0 i
    rw [show XNeZeroWt.mat227 (WittVector p K) 0 = 1 from rfl, WVD.arEqEval, WVD.depEqQ] at hupAux
    have hinj : Function.Injective fun v : inrE (depA 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hupAux _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [XNeZeroWt.finsuppEq_14, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · intro v e he torsionPoints_2
    refine smIffSig.2 fun I a ha => ?_
    have h := XNeZeroWt.addLeSuccPos hP v (Nat.not_dvd_of_pos_of_lt he (torsionPoints_2.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg hT0Aux (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [XNeZeroWt.sum14, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _),
        div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end Arithmetic.E.MonicCond.WinWt

end

end
end

/- P.M58460 -/
section

open MvPolynomial Finsupp APF.PPM.WCP
noncomputable section
namespace Arithmetic.WittVan

/-- 用多项式估计证明条件 FactorialReduction。 -/
theorem submodDistinctSupportNonempty : FactorialReduction := by
  intro hE s m l hs hC p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hC p K r hr
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := submodDistinct hP hP0
  have hExpLeN : γ ≤ ((2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := depIffSupp.1 (submodLeAdd h1) a ha
    rw [depIffSupp2.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  have hN : 1 ≤ 2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) := by
    have : 0 < 8 * (m + 1) ^ 2 := by positivity
    have : 1 ≤ l + s := by omega
    nlinarith
  obtain ⟨h, δ, listHeightLog, hh, hδ, hI⟩ := hE p K 2 m _ P₁ γ hN hp h0 hγ hExpLeN
  refine ⟨h, δ, listHeightLog, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (rMemSm hγ (grpDep (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := submodMembership_23 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end Arithmetic.WittVan

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan

theorem monicCondInl : MonicReduction := by
  intro hc l
  have hpc : E.MonicCond.PrimeInfiniteCond_3 (E.MonicCond.isAdicIdeal2 + 2) (E.MonicCond.inlAux_6 l) l :=
    E.MonicCond.WinWt.mulLeMulRightMatrix _ _ _ (E.MonicCond.WinWt.outPrime_3 2 3 _ _ _ (E.MonicCond.WinWt.arithmeticBddDegree 2 4 E.MonicCond.boundedDegreeMvPoly_6 E.MonicCond.mvPolyBound
      (by norm_num [E.MonicCond.boundedDegreeMvPoly_6]) (by norm_num [E.MonicCond.boundedDegreeMvPoly_6, E.MonicCond.mvPolyBound]) l))
  refine hc (E.MonicCond.isAdicIdeal2 + 2) (E.MonicCond.inlAux_6 l) l (Nat.succ_pos _) fun p _ K _ _ _ r hr => ?_
  exact hpc p K r _ hr (by nlinarith)

end Arithmetic.WittVan

end

end

/- P.M36259 -/
section
section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP

section
variable {d n : ℕ}

end

section
variable {d n : ℕ}

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d n : ℕ}

end

end Arithmetic.WittVan

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

/-- 用反证法证明 Q = 0。 -/
private theorem qEqZero_11 {Q : psIdl K (depA 1 n)} {y : Pt p (Fin 1) K} {θ : ℝ}
    (hθ : 0 < θ)
    (hQ : Q ∈ smDep p _ K 1 0) (hy : Q ∈ smDep4 _ K y 1 θ) : Q = 0 := by
  have hC : Q = C (Q.coeff 0) := by
    refine totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff _ _).2 fun a ha v => ?_)
    by_contra hvAux
    have h1 := depIffSupp.1 hQ a ha
    have h2 : (a v : ℝ) * natBd p v ≤ idlEqP p 1 a := by
      rw [idlEqP, Finsupp.weight_apply, Finsupp.sum]
      have hmem : v ∈ a.support := Finsupp.mem_support_iff.2 hvAux
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun i => a i • ((1 : Fin 1 → ℝ) i.1.1 * natBd p i)) (fun i _ => ?_) hmem)
      · simp [nsmul_eq_mul]
      · exact nsmul_nonneg (by simpa using (valPos16 (p := p) i).le) _
    have h3 : 0 < (a v : ℝ) * natBd p v :=
      mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hvAux)) (valPos16 v)
    linarith
  have h0 := (depEqZero2.1 hy) 0 (by simpa [idlEqP] using hθ.le)
  rw [depEqOne, one_apply_eq_self, hC, ev, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply] at h0
  rw [hC, h0, C_0]

omit [Fact p.Prime] in
private theorem powMemDep_4 {ι : Type} {dep : ι → ℕ} {Q : psIdl K dep} {γ : ℝ}
    (h : Q ∈ smDep p dep K 1 γ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ smDep p dep K 1 (k * γ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mulDep ih h

omit [Fact p.Prime] in
private theorem powMemSubmodDep_5 {ι : Type} {dep : ι → ℕ} {Q : psIdl K dep} {θ : ℝ}
    (h : Q ∈ smDep7 p dep K 1 θ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ smDep7 p dep K 1 (k * θ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mulDep6 ih (depIffSupp3.2 fun a ha => (depIffSupp5.1 h a ha).le)

/-- 用反证法证明条件 Fac2。 -/
theorem leRflCastNonneg : Fac2 := by
  intro hZImpl hI hL n M p _ hB K _ _ _ θ Q hθ hQ hspecA
  have hg0 : ∀ i, (0 : ℤ) ≤ (0 : Fin 1 → ℤ) i ∧ (0 : Fin 1 → ℤ) i ≤ arIneq 1 n M := fun _ =>
    ⟨le_rfl, Nat.cast_nonneg _⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (inrE (depA 1 0)) := ⟨fun v => Nat.not_lt_zero _ v.2⟩
    refine qEqZero_11 hθ (depIffSupp.2 fun a _ => ?_) (hspecA 0 hg0)
    rw [Subsingleton.elim a 0]
    simp [idlEqP]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact qEqZero_11 hθ (by simpa using hQ) (hspecA 0 hg0)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- 假设相反的条件 hAevalGtElim，以下推出矛盾。
  by_contra hAevalGtElim
  set N : ℝ := 2 * ((m : ℝ) + 1) with hN
  have inlInr : 0 < N := by positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨i, hi⟩ : ∃ i : ℕ, N * M + 3 ≤ i * θ / N := by
    refine ⟨⌈(N * M + 3) * N / θ⌉₊, ?_⟩
    rw [le_div_iff₀ inlInr, ← div_le_iff₀ hθ]
    exact Nat.le_ceil _
  set x : ℝ := i * θ / N with hx
  have isIntegralAux_183 : N * x = i * θ := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := by linarith [show (0 : ℝ) ≤ N * M by positivity]
  have hi1 : 1 ≤ i := by
    by_contra h
    have : i = 0 := by omega
    rw [hx, this] at hi
    simp at hi
    linarith [show (0 : ℝ) ≤ N * M by positivity]
  set δ := ⌊x⌋₊ with hδ
  set γ := ⌈(M : ℝ) * (i * θ)⌉₊ with hγ
  obtain ⟨e, he⟩ : ∃ e, e = 2 * (m + 1) * M + 1 := ⟨_, rfl⟩
  have heR : (e : ℝ) = N * M + 1 := by rw [he, hN]; push_cast; ring
  have hdmemAux : (δ : ℝ) ≤ x := Nat.floor_le hx0
  have hDistEqTransLe : x - 1 < δ := Nat.sub_one_lt_floor x
  have hSubMemIdeal_2 : (M : ℝ) * (i * θ) ≤ γ := Nat.le_ceil _
  have vecVec : (γ : ℝ) < M * (i * θ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hδ1 : 0 < δ := Nat.le_floor (by push_cast; linarith [show (0 : ℝ) ≤ N * M by positivity])
  have hLe_74 : δ ≤ γ := by
    have h1 : x ≤ N * x := le_mul_of_one_le_left hx0
        (by rw [hN]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have h2 : i * θ ≤ (M : ℝ) * (i * θ) := le_mul_of_one_le_left (by positivity) hM1
    exact_mod_cast hdmemAux.trans (h1.trans (isIntegralAux_183.le.trans (h2.trans hSubMemIdeal_2)))
  have hNumFieldEqBy : γ + 1 ≤ e * δ := by
    have h1 : (e : ℝ) * (x - 1) < e * δ := mul_lt_mul_of_pos_left hDistEqTransLe (by rw [heR]; positivity)
    have h2 : (e : ℝ) * (x - 1) = M * (i * θ) + x - (N * M + 1) := by rw [heR, ← isIntegralAux_183]; ring
    have : ((γ + 1 : ℕ) : ℝ) < (e * δ : ℕ) := by push_cast; linarith
    exact_mod_cast this.le
  have hBe : arIneq 1 (m + 1) M = m.factorial * e ^ (m + 1) := by simp [arIneq, he]
  have hp : (1 * m).factorial * e ^ (1 * m) ≤ p := by
    rw [one_mul]
    refine le_trans ?_ (hBe ▸ hB).le
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hQi : Q ^ i ∈ smDep p _ K 1 (γ : ℝ) := by
    refine depIffSupp.2 fun a ha => (depIffSupp.1 (powMemDep_4 hQ hi1) a ha).trans ?_
    calc (i : ℝ) * (M * θ) = M * (i * θ) := by ring
      _ ≤ γ := hSubMemIdeal_2
  obtain ⟨ρ, R, hρ, hR0Aux, hRs, hNsmulMem, hDegLeMul⟩ :=
    hZImpl p K 1 m (Q ^ i) γ δ e (pow_ne_zero _ hAevalGtElim) hQi hδ1 hLe_74 hNumFieldEqBy hp
  refine hR0Aux (hL p K m (arIneq 1 (m + 1) M) (ρ * δ) R hB (by positivity) hRs ?_ fun ω hω => ?_)
  · refine depIffSupp.2 fun a ha => (depIffSupp.1 hDegLeMul a ha).trans ?_
    have hMulEq_197 : γ ≤ e * δ := by omega
    have : γ * (1 * m).factorial * e ^ (1 * m) * ρ ≤ arIneq 1 (m + 1) M * (ρ * δ) := by
      rw [hBe, one_mul]
      calc γ * m.factorial * e ^ m * ρ ≤ e * δ * m.factorial * e ^ m * ρ := by gcongr
        _ = m.factorial * e ^ (m + 1) * (ρ * δ) := by ring
    exact_mod_cast this
  ·
    set q := RingHom.ker (ev K (depA 1 (m + 1)) (wittVec2 p K ω)) with hq
    have hSubmodDepEqBy_10 : Q ^ i ∈ smDep4 _ K (wittVec2 p K ω) 1 (i * θ) := by
      refine Submodule.mem_comap.2 ?_
      rw [AlgHom.toLinearMap_apply, map_pow]
      exact powMemSubmodDep_5 (Submodule.mem_comap.1 (hspecA ω hω)) hi1
    have valuationSubringAux_116 : ∀ c : ℝ, c ≤ i * θ → idealDep p c (Q ^ i) ≤ q := by
      intro c hc
      refine Ideal.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact RingHom.mem_ker.2 ((depEqZero2.1 hSubmodDepEqBy_10) I (hI.trans hc))
    have hc : ((2 * (((1 : ℕ) : ℝ) * m) + 1) * δ : ℝ) + δ ≤ i * θ := by
      have h1 := mul_le_mul_of_nonneg_left hdmemAux inlInr.le
      calc _ = N * δ := by rw [hN]; push_cast; ring
        _ ≤ N * x := h1
        _ = i * θ := isIntegralAux_183
    have hix := hI p K 1 (m + 1) q (Q ^ i) R _ δ ρ hρ (valuationSubringAux_116 _ hc) hNsmulMem
    exact depEqZero2.2 fun I hI' => RingHom.mem_ker.1 (hix I hI')

end Arithmetic.WittVan

end

end
end

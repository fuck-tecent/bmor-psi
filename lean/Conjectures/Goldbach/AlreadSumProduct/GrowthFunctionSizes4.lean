import Conjectures.Goldbach.AlreadSumProduct.ParameterDependence
import Conjectures.Goldbach.AlreadSumProduct.GrowthFunctionSizes

set_option maxHeartbeats 2000000 in
section

/-
原证明由 Levent Alpöge、匿名合作者与 Claude 完成。
原版 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
原始项目 Arithmetic/project-03/src，节首 P.M 编号对应 P 目录内的原文件。
本版按证明依赖合并文件，重命名并适配 4.36.0，补充中文说明。
完整许可与声明见 AlreadSumProduct.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 用增长函数约束多项式的次数和系数。 -/

/- P.M75248 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open NumberField Module Arithmetic.V.DegreeOneTransfer Arithmetic.V.DegreeOneTransfer.NumFieldHeightOneSpectrum_3 Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Fintype (card)
/-- 选取 y 使 (m : 𝓞 F) ∣ x - y。 -/ private theorem subLePrimitiveElementConstant (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      varLocalHeight y ≤ intHt m + (2 * (d : ℝ) * (primitiveElementConstant d : ℝ) + d) * logDiscr F := by
  have bGt := finrankFinrankPos
  obtain ⟨θ, f, Δ, co, hT⟩ := arithmeticAux_88 F d hd
  have hD : 1 ≤ logDiscr F := oneBound_5 bGt
  have hK : varLocalHeight θ ≤ (primitiveElementConstant d : ℝ) * logDiscr F := hT.hθ
  have hΔ : intHt Δ ≤ (primitiveElementConstant d : ℝ) * logDiscr F := hT.hPrimitiveElementConstantBound
  have hMulNeMulNeZero_2 : Δ * m ≠ 0 := mul_ne_zero hT.ne hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) -
          ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.coord x, e2, hy]
    ring
  have hValueNonneg_26 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have h1 := finrankBound_26 bGt y hValueNonneg_26
  rw [hd, arithmeticEqLog bGt] at h1
  have htermA : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      varLocalHeight ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ intHt Δ + intHt m + d * varLocalHeight θ := by
    intro a _
    have r1 := addBound_42 bGt (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : intHt (co x a % (Δ * m)) ≤ intHt (Δ * m) := by
      apply unfoldLogLeLogLe
      have hn := Int.emod_nonneg (co x a) hMulNeMulNeZero_2
      have hl := Int.emod_lt (co x a) hMulNeMulNeZero_2
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have addBound := arithmeticBound Δ m
    have zMod_4 := powLeMul bGt θ a
    have hbdaryEq : (a : ℝ) * varLocalHeight θ ≤ d * varLocalHeight θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (valueNonneg_7 bGt θ)
    linarith
  have hB : 0 ≤ intHt Δ + intHt m + d * varLocalHeight θ := by
    have := valNonneg15 Δ; have := valNonneg15 m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (valueNonneg_7 bGt θ)
    linarith
  have h2 := sumLeLog bGt Finset.univ _ hB htermA
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have hd1Aux : ((d : ℝ) - 1) * intHt Δ ≤ d * intHt Δ := by nlinarith [valNonneg15 Δ]
  have hFinrankLeFactorial : (d : ℝ) * intHt Δ ≤ d * ((primitiveElementConstant d : ℝ) * logDiscr F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have hFinrankEq_4 : (d : ℝ) * varLocalHeight θ ≤ d * ((primitiveElementConstant d : ℝ) * logDiscr F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have hDBound : (d : ℝ) ≤ d * logDiscr F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith
/-- 以 81 * (((d + k : ℕ) : ℝ) + 1) ^ 4 作为左端的上界。 -/ private theorem primitiveElementConstantLePow_2 (d k : ℕ) :
    ((d : ℝ) + 1) * (primitiveElementConstant d : ℝ) + 2 * d + (k * d : ℕ) + 2 + d * (primitiveElementConstant d : ℝ) + 3 * (k * d : ℕ) +
      2 * d + max (2 * (d : ℝ) * (primitiveElementConstant d : ℝ) + d) 0 + 3 ≤ 81 * (((d + k : ℕ) : ℝ) + 1) ^ 4 := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [max_eq_left (by positivity)]
  simp only [primitiveElementConstant]
  push_cast
  have h1 : ((d : ℝ) + 1) ^ 4 + 4 * ((d : ℝ) + 1) ^ 3 * k ≤ ((d : ℝ) + k + 1) ^ 4 := by
    nlinarith [pow_nonneg hk 2, pow_nonneg hk 3, pow_nonneg hk 4, mul_nonneg hd hk,
      mul_nonneg (pow_nonneg hd 2) hk, mul_nonneg (pow_nonneg hd 2) (pow_nonneg hk 2),
      mul_nonneg hd (pow_nonneg hk 2), mul_nonneg hd (pow_nonneg hk 3)]
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4, mul_nonneg hd hk,
    mul_nonneg (pow_nonneg hd 2) hk, mul_nonneg (pow_nonneg hd 3) hk]
/-- 选取满足条件的实数 C。 -/ private theorem matrixNeLog (indep : submoduleMatrix.Core.AddSubgroupMatrixCond_5) (d : ℕ)
    (μ : Type) [Fintype μ] [DecidableEq μ] : ∃ C : ℝ, C ≤ 81 * (((d + card μ : ℕ) : ℝ) + 1) ^ 4 ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ),
    0 ≤ L → (∀ i, varLocalHeight (y i) ≤ Y) → L + Y + C * logDiscr F ≤ Real.log w →
    (∀ c : μ → 𝓞 F, (∀ i, varLocalHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
      ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
        (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧
        ∀ b i, varLocalHeight (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * logDiscr F ∧
          varLocalHeight (t b) ≤ 2 * Real.log w ∧ varLocalHeight (v b i) ≤ 2 * Real.log w := by
  classical
  have bGt := finrankFinrankPos
  set addSubgroupAux_2 : ℝ := 2 * (d : ℝ) * (primitiveElementConstant d : ℝ) + d with addSubgroupPrimitiveElement
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (primitiveElementConstant d : ℝ) with hK
  set C1 : ℝ := (d + 1) * K + 2 * d + M + 2 with hcomapA
  set maxAddSubgroup_2 : ℝ := max addSubgroupAux_2 0 with maxAddSubgroup
  refine ⟨C1 + d * K + 3 * M + 2 * d + maxAddSubgroup_2 + 3, ?_, ?_⟩
  · have hMk : M = card μ * d := by rw [hM, Fintype.card_prod, Fintype.card_fin]
    rw [hcomapA, hMk]
    exact primitiveElementConstantLePow_2 d (card            μ)
  intro F _ _ hd y w L Y hL hY hw hrel
  set C : ℝ := C1 + d * K + 3 * M + 2 * d + maxAddSubgroup_2 + 3 with hC
  set D : ℝ := logDiscr F with den12
  have hD : 1 ≤ D := oneBound_5 bGt
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hM0Aux : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hLeMaxRightEq_2 : 0 ≤ maxAddSubgroup_2 := le_max_right _ _
  have hAddSubgroupEqLeMaxLeft : addSubgroupAux_2 ≤ maxAddSubgroup_2 := le_max_left _ _
  have hAddEqBy_26 : (d + 1) * K * D + (2 * d + M + 2) ≤ C1 * D := by
    have := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 * d + M + 2 by positivity)
    rw [hcomapA]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0)
      (show (0 : ℝ) ≤ D - 1 by linarith)]
  have hMulEqBy_32 : 0 ≤ C1 * D := by
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0)
      (show (0 : ℝ) ≤ D by linarith)
    linarith
  have hMulEqAdd_4 : C * D = C1 * D + d * K * D + 3 * M * D + 2 * d * D + maxAddSubgroup_2 * D + 3 * D := by
    rw [hC]; ring
  have algebraMapAux_159 : (M : ℝ) ≤ M * D := le_mul_of_one_le_right hM0Aux hD
  have hDBound : (d : ℝ) ≤ d * D := le_mul_of_one_le_right hd0Aux hD
  have hMulEqMulNonneg_12 : 0 ≤ d * K * D := mul_nonneg (mul_nonneg hd0Aux hK0) (by linarith)
  have hAddSubgroupEqMulLeMulOfNonnegRight : addSubgroupAux_2 * D ≤ maxAddSubgroup_2 * D := mul_le_mul_of_nonneg_right hAddSubgroupEqLeMaxLeft (by linarith)
  have hMulEqMulNonneg_15 : 0 ≤ maxAddSubgroup_2 * D := mul_nonneg hLeMaxRightEq_2 (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i0⟩⟩
  · refine ⟨fun _ => 0, fun _ _ => 0, ?_, fun b => isEmptyElim b⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have hY0Aux : 0 ≤ Y := (valueNonneg_7 bGt (y i0)).trans (hY i0)
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exfalso
      rw [h, Nat.cast_zero, Real.log_zero] at hw
      linarith
    · exact h
  have hLogLeR : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have hExpEqExpLog_2 : Real.exp (Real.log w) = w := Real.exp_log (by linarith)
  have hw0 : (w : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have valuationAux_86 : varLocalHeight (w : 𝓞 F) = Real.log w := by
    have := arithmeticEqLog bGt (F := F) (w : ℤ)
    rwa [Int.cast_natCast, logEq_3 hw1] at this
  have hLogNonneg : 0 ≤ Real.log w := Real.log_nonneg hLogLeR
  set B : ℕ := ⌊Real.exp (L - C1 * D)⌋₊ with hBdefA
  rcases Nat.eq_zero_or_pos B with hB0 | hToRealEqENNReal_2
  ·
    have loc62 : L < C1 * D := by
      have h1 := Nat.floor_eq_zero.mp hB0
      have h2 : L - C1 * D < 0 := Real.exp_lt_exp.mp (by rw [Real.exp_zero]; exact h1)
      linarith
    refine ⟨fun _ => 0, fun b i => if b = i then 1 else 0, ?_, ?_⟩
    · have hdiag :
          (Matrix.of fun b i => (0 : 𝓞 F) * y i + (w : 𝓞 F) * (if b = i then 1 else 0)) =
          Matrix.diagonal (fun _ => (w : 𝓞 F)) := by
        ext b i
        by_cases hbiAux : b = i
        · simp [hbiAux]
        · simp [hbiAux]
      simp only
      rw [hdiag, Matrix.det_diagonal, Finset.prod_const]
      exact pow_ne_zero _ hw0
    · intro b i
      simp only
      refine ⟨?_, ?_, ?_⟩
      · by_cases hbiAux : b = i
        · rw [ite_eq_left hbiAux, zero_mul, zero_add, mul_one, valuationAux_86]
          linarith
        · rw [ite_eq_right hbiAux, zero_mul, zero_add, mul_zero, valueEqZero_33 bGt]
          linarith
      · rw [valueEqZero_33 bGt]
        linarith
      · by_cases hbiAux : b = i
        · rw [ite_eq_left hbiAux, endAux_5 bGt]
          linarith
        · rw [ite_eq_right hbiAux, valueEqZero_33 bGt]
          linarith
  have hB1 : 1 ≤ B := hToRealEqENNReal_2
  have integerAux_17 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hBle : (B : ℝ) ≤ Real.exp (L - C1 * D) := Nat.floor_le (Real.exp_pos _).le
  have hExpEqLtFloorAddOne : Real.exp (L - C1 * D) < B + 1 := Nat.lt_floor_add_one _
  have hLogBound_43 : Real.log B ≤ L - C1 * D := (Real.log_le_iff_le_exp (by linarith)).mpr hBle
  obtain ⟨θ, f, Δ, co, hT⟩ := arithmeticAux_88 F d hd
  have hθ : varLocalHeight θ ≤ K * D := hT.hθ
  have hValuePos_26 := valueNonneg_7 bGt θ
  have hind := NormMulLeNormSumLeTheory.linearIndependentGtPow_4 d θ hT.indep
  have finsuppSingle_53 : Real.log B + (d + 1) * primitiveElementConstant d * logDiscr F + 2 * d ≤ L := by
    have : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by linarith
    exact this
  have hsize :
      (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F) < w := by
    have h1 : (M : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp (M : ℝ)]
    have h2 : (M : ℝ) * B ≤ Real.exp M * Real.exp (L - C1 * D) :=
      mul_le_mul h1 hBle (by linarith) (Real.exp_pos _).le
    have h3 : (M : ℝ) + (L - C1 * D) + (Y + (d + 1) * K * D) < Real.log w := by linarith
    calc (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F)
        = (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) := rfl
      _ ≤ Real.exp M * Real.exp (L - C1 * D) * Real.exp (Y + (d + 1) * K * D) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (M + (L - C1 * D) + (Y + (d + 1) * K * D)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ < Real.exp (Real.log w) := Real.exp_lt_exp.mpr h3
      _ = w := hExpEqExpLog_2
  have hBGtEq_4 := submodMatrixCore bGt hT y w B hB1 hY hsize finsuppSingle_53 hrel
  have hU : ∀ m : μ × Fin d → ℤ,
      (w : ℤ) • m ∈ (addSubgroupAux_25 y w).comap (ofCoords (d := d) θ) := by
    intro m
    rw [AddSubgroup.mem_comap, addEq_168]
    refine ⟨0, ofCoords θ m, fun i => ?_⟩
    rw [zero_mul, zero_add, ofCoordsEqSum, ofCoordsEqSum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  obtain ⟨v, hNAux_3, hdetAux, hAlgOfSizeEq_4⟩ :=
    indep (μ × Fin d) ((addSubgroupAux_25 y w).comap (ofCoords (d := d) θ)) w B
    (by omega) (by omega) hU hBGtEq_4
  rw [← hM] at hAlgOfSizeEq_4
  obtain ⟨e, he⟩ := injectiveNeZero hind hd v hdetAux
  have hMvPoly_2 : ∀ k : μ, ∃ t : 𝓞 F, ∃ u : μ → 𝓞 F,
      ∀ i, t * y i + (w : 𝓞 F) * u i = ofCoords θ (v (e k)) i := by
    intro k
    have := hNAux_3 (e k)
    rwa [AddSubgroup.mem_comap, addEq_168] at this
  choose P U hP using hMvPoly_2
  have hres : ∀ k : μ, ∃ t : 𝓞 F,
      ((w : ℤ) : 𝓞 F) ∣ P k - t ∧ varLocalHeight t ≤ intHt (w : ℤ) + addSubgroupAux_2 * D :=
    fun k => subLePrimitiveElementConstant d F hd (P k) (w : ℤ) (by exact_mod_cast (by omega : w ≠ 0))
  choose T hentryAux hentryAux_2 using hres
  choose Q hQ using hentryAux
  have hentry : ∀ k i,
      T k * y i + (w : 𝓞 F) * (U k i + Q k * y i) = ofCoords θ (v (e k)) i := by
    intro k i
    have h1 := hP k i
    have h2 := hQ k
    rw [Int.cast_natCast] at h2
    rw [← h1]
    linear_combination (-(y i)) * h2
  have hdescAux_2 : ∀ k p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
    intro k p
    refine (hAlgOfSizeEq_4 (e k) p).trans ?_
    set z : ℝ := M + (C1 * D - L) / 2 with hz
    have hsq : Real.sqrt ((M : ℝ) / B) ≤ Real.exp z := by
      rw [← Real.sqrt_sq (Real.exp_pos z).le]
      apply Real.sqrt_le_sqrt
      have e1 : Real.exp z ^ 2 = Real.exp (2 * M) * Real.exp (C1 * D - L) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hz]
        ring
      have e2 : Real.exp (L - C1 * D) * Real.exp (C1 * D - L) = 1 := by
        rw [← Real.exp_add]
        simp
      have e3A : 2 * (M : ℝ) + 1 ≤ Real.exp (2 * M) := by
        linarith [Real.add_one_le_exp (2 * (M : ℝ))]
      have hu := Real.exp_pos (C1 * D - L)
      have h5 : 1 ≤ 2 * B * Real.exp (C1 * D - L) := by
        have hPowBound_96 : Real.exp (L - C1 * D) ≤ 2 * B := by linarith
        have hMulLeMulOfNonnegRightEq_5 := mul_le_mul_of_nonneg_right hPowBound_96 hu.le
        linarith
      rw [e1, div_le_iff₀ (by linarith)]
      have h6Aux : (M : ℝ) ≤ M * (2 * B * Real.exp (C1 * D - L)) := le_mul_of_one_le_right hM0Aux h5
      have h8Aux : 0 ≤ Real.exp (C1 * D - L) * B := by positivity
      have h7 : (2 * M + 1) * (Real.exp (C1 * D - L) * B) ≤
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) :=
        mul_le_mul_of_nonneg_right e3A h8Aux
      have e4 : (2 * (M : ℝ) + 1) * (Real.exp (C1 * D - L) * B) =
          M * (2 * B * Real.exp (C1 * D - L)) + Real.exp (C1 * D - L) * B := by ring
      have e5 : Real.exp (2 * M) * Real.exp (C1 * D - L) * B =
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) := by ring
      rw [e5]
      linarith
    have h1 : (M : ℝ) + 1 ≤ Real.exp M := Real.add_one_le_exp _
    have h2 : ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B) ≤ Real.exp M * Real.exp z :=
      mul_le_mul h1 hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
    calc (w : ℝ) * (((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B))
        ≤ Real.exp (Real.log w) * (Real.exp M * Real.exp z) := by
          rw [hExpEqExpLog_2]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hz]
          ring
  have hOfCoordsEqBy : ∀ k i, varLocalHeight (ofCoords θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) * D := by
    intro k i
    have hE0 : 0 ≤ Real.log w + 2 * M + (C1 * D - L) / 2 := by linarith
    have h1 := ofCoordsLeAdd bGt θ (v (e k)) i hE0 (fun a => hdescAux_2 k (i, a))
    have h2 : (d : ℝ) * varLocalHeight θ ≤ d * (K * D) := mul_le_mul_of_nonneg_left hθ hd0Aux
    have h3 : (C - 1) * D = C * D - D := by ring
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, ?_, ?_⟩
  · have hmat : (Matrix.of fun k i => T k * y i + (w : 𝓞 F) * (U k i + Q k * y i)) =
        Matrix.of fun k i => ofCoords θ (v (e k)) i := by
      exact Matrix.ext fun k i => hentry k i
    rw [hmat]
    exact he
  · intro k i
    have cofNorm : varLocalHeight (T k) ≤ Real.log w + addSubgroupAux_2 * D := by
      have := hentryAux_2 k
      rwa [logEq_3 hw1] at this
    have submodMatrix_214 : varLocalHeight (T k * y i) ≤ Real.log w + addSubgroupAux_2 * D + Y := by
      linarith [mulLeAdd_3 bGt (T k) (y i), hY i]
    refine ⟨?_, ?_, ?_⟩
    · rw [hentry]
      have := hOfCoordsEqBy k i
      have h3 : (C - 1) * D = C * D - D := by ring
      linarith
    · linarith
    · have hmul := mulBoundAux_52 bGt hw1 (U k i + Q k * y i)
      have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = ofCoords θ (v (e k)) i + -(T k * y i) := by
        rw [← hentry]
        ring
      have h1 := addLeMax_5 bGt (ofCoords θ (v (e k)) i) (-(T k * y i))
      rw [houseCanonicalEmbeddingEq bGt] at h1
      have h2 := hOfCoordsEqBy k i
      have h3 : (C - 1) * D = C * D - D := by ring
      have h4 : max (varLocalHeight (ofCoords θ (v (e k)) i)) (varLocalHeight (T k * y i)) ≤
          max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + addSubgroupAux_2 * D + Y) := max_le_max h2 submodMatrix_214
      rw [hsub] at hmul
      have h5 : max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + addSubgroupAux_2 * D + Y) + 1 ≤
          2 * Real.log w := by
        rcases max_cases (Real.log w - L / 2 + (C - 1) * D) (Real.log w + addSubgroupAux_2 * D + Y) with
          ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h] <;> linarith
      linarith
/-- 归纳得 x ≤ G^[j] x。 -/ private theorem xLePow_4 {G : ℕ → ℕ} (hG : ∀ x, x ≤ G x) (j x : ℕ) : x ≤ G^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hG _)
/-- 证明 81 * (n + 1) ^ 4 ≤ G' n。 -/ private theorem powBoundAux_315 {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (n : ℕ) :
    81 * (n + 1) ^ 4 ≤ G' n := by
  have hcastAux : ∀ b, (b + 2) ^ 4 * 2 ^ 96 ≤ G b := by
    intro b
    have h1 : (b + 2) ^ 100 ≤ arithmeticAux a b := by
      unfold arithmeticAux
      calc (b + 2) ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) _
        _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
          Nat.pow_le_pow_right (by omega)
            (by simpa using Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)
    have h2 : (b + 2) ^ 4 * 2 ^ 96 ≤ (b + 2) ^ 100 := by
      rw [show 100 = 4 + 96 from rfl, pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    exact h2.trans (h1.trans (h.1.2 b))
  have hidAux : ∀ x, x ≤ G x := by
    intro x
    have h1 : x ≤ (x + 2) ^ 4 * 2 ^ 96 :=
      (Nat.le_add_right x 2).trans ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_right _
        (by positivity)))
    exact h1.trans (hcastAux x)
  have h3 : G n ≤ G^[9] n := by
    rw [show 9 = 8 + 1 from rfl, Function.iterate_add_apply]
    exact xLePow_4 hidAux 8 _
  have h4 : 81 * (n + 1) ^ 4 ≤ (n + 2) ^ 4 * 2 ^ 96 := by
    have : (n + 1) ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
    calc 81 * (n + 1) ^ 4 ≤ 2 ^ 96 * (n + 2) ^ 4 := Nat.mul_le_mul (by norm_num) this
      _ = (n + 2) ^ 4 * 2 ^ 96 := by ring
  exact h4.trans ((hcastAux n).trans (h3.trans (h.2 n)))
/-- 证明在放宽增长界后成立的估计。 -/ theorem HeightResidueShortCoversData.submodMatrixPowBound : IntermediateFieldSubmodMatrixData CardNumFieldCond_4 := by
  intro a G G' h d μ _ _
  obtain ⟨C, hC, hP⟩ :=
    matrixNeLog (submoduleMatrix.ModelSubmodCond.cardKey submoduleMatrix.ModelSubmodCond.arithmeticSubmodMatrix_8) d μ
  exact ⟨C, hC.trans (by exact_mod_cast powBoundAux_315 h _), hP⟩
end Arithmetic.V.SubIffFam
end
end

/- P.M37245 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open Polynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.UniformlyEncardCond
section norm
variable {σ : Type}
/-- 取值为 ∑ a ∈ P.support, (P.coeff a).natAbs。 -/ private def supportCoeff_2 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 估计 supportCoeff_2 (P + Q) 的上界。 -/ private theorem supportCoeffBound_13 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  have hP : supportCoeff_2 P = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  have hQ : supportCoeff_2 Q = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  calc supportCoeff_2 (P + Q) = ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_subset MvPolynomial.support_add fun a _ ha => by
          rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = supportCoeff_2 P + supportCoeff_2 Q := by rw [Finset.sum_add_distrib, hP, hQ]
/-- 估计 supportCoeff_2 (∑ i ∈ s, f i) 的上界。 -/ private theorem supportCoeffBound_4 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff_2]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_13 _ _).trans (Nat.add_le_add_left ih _)
/-- 化简左端为 r.natAbs。 -/ private theorem supportCoeffLeNatAbs_2 (d : σ →₀ ℕ) (r : ℤ) :
    supportCoeff_2 (MvPolynomial.monomial d r) = r.natAbs := by
  classical
  by_cases h : r = 0 <;> simp [supportCoeff_2, MvPolynomial.support_monomial, h]
/-- 化简左端为 r.natAbs。 -/ private theorem supportCoeffEqNatAbs_2 (r : ℤ) :
    supportCoeff_2 (MvPolynomial.C r : MvPolynomial σ ℤ) = r.natAbs := by
  rw [MvPolynomial.C_apply, supportCoeffLeNatAbs_2]
/-- 化简左端为 1。 -/ private theorem supportCoeffEqOne_3 : supportCoeff_2 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← MvPolynomial.C_1, supportCoeffEqNatAbs_2]
  rfl
/-- 化简左端为 n。 -/ private theorem supportCoeffEqN (n : ℕ) : supportCoeff_2 (n : MvPolynomial σ ℤ) = n := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ), supportCoeffEqNatAbs_2, Int.natAbs_natCast]
/-- 证明 supportCoeff_2 (-P) = supportCoeff_2 P。 -/ private theorem supportCoeffEq_2 (P : MvPolynomial σ ℤ) : supportCoeff_2 (-P) = supportCoeff_2 P := by
  simp [supportCoeff_2, MvPolynomial.support_neg]
/-- 估计 supportCoeff_2 (P * Q) 的上界。 -/ private theorem supportCoeffBound_14 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P * Q) ≤ supportCoeff_2 P * supportCoeff_2 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [MvPolynomial.monomial_mul_monomial]
  rw [h]
  refine (supportCoeffBound_4 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => supportCoeffBound_4 _ _).trans_eq ?_
  simp only [supportCoeffLeNatAbs_2, Int.natAbs_mul]
  rw [supportCoeff_2, supportCoeff_2, Finset.sum_mul_sum]
/-- 估计 supportCoeff_2 (∏ i ∈ s, f i) 的上界。 -/ private theorem supportCoeffLeCard {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, supportCoeff_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, supportCoeffEqOne_3]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (supportCoeffBound_14 _ _).trans (Nat.mul_le_mul_left _ ih)
end norm
section esymmAux_2
variable (N : ℕ)
/-- 区分条件成立与否，分段定义 mvPolyAux_230。 -/ private def mvPolyAux_230 (j : ℕ) : MvPolynomial (Fin N) ℤ :=
  if h : j < N then MvPolynomial.X ⟨j, h⟩ else if j = N then 1 else 0
/-- 区分条件成立与否，分段定义 mvPolyAux_332。 -/ private def mvPolyAux_332 (j : ℕ) : MvPolynomial (Fin N) ℤ := if j ≤ N then mvPolyAux_230 N (N - j) else 0
/-- 按构造子分别给出 mvPolyAux_353 的值。 -/ private def mvPolyAux_353 : ℕ → MvPolynomial (Fin N) ℤ
  | 0 => N
  | m + 1 => -((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvPolyAux_332 N (m + 1) -
      ∑ i ∈ Finset.range m, mvPolyAux_332 N (i + 1) * mvPolyAux_353 (m - i)
/-- 用有限和定义 mvPolyAux_344。 -/ private def mvPolyAux_344 (E : ℕ) : MvPolynomial (Fin N) ℤ :=
  ∑ f : Fin E → Fin (N + 1),
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvPolyAux_230 N (f t + 1)) *
      mvPolyAux_353 N (∑ t, ((f t : ℕ) + 1))
end esymmAux_2
section evaluation
open Arithmetic.V.UniformlyEncardCond
variable {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S)
/-- 给出 (∏ i, (X - C (ε i))).coeff k 的等价表达式。 -/ private theorem coeffEqUniv {k : ℕ} (hk : k ≤ N) :
    (∏ i, (X - C (ε i))).coeff k =
      (-1) ^ (N - k) * (Finset.univ.val.map ε).esymm (N - k) := by
  have h : ∏ i, (X - C (ε i)) = ((Finset.univ.val.map ε).map fun t => X - C t).prod := by
    rw [Multiset.map_map]
    rfl
  rw [h, Multiset.prod_X_sub_C_coeff _ (by simpa using hk)]
  simp
/-- 证明 (∏ i, (X - C (ε i))).natDegree ≤ N。 -/ private theorem natDegreeLeN_5 : (∏ i, (X - C (ε i))).natDegree ≤ N :=
  (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun i _ => natDegree_X_sub_C_le (ε i)).trans (by simp)
/-- 化简左端为 (∏ i, (X - C (ε i))).coeff j。 -/ private theorem mvPolyEqCoeff_8 (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (mvPolyAux_230 N j) =
      (∏ i, (X - C (ε i))).coeff j := by
  unfold mvPolyAux_230
  split_ifs with h h'
  · simp
  · subst h'
    rw [coeffEqUniv ε le_rfl]
    simp
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt
      ((natDegreeLeN_5 ε).trans_lt (by omega))]
/-- 证明 (Finset.univ.val.map ε).esymm j = 0。 -/ private theorem univEqZero_3 {j : ℕ} (hj : N < j) : (Finset.univ.val.map ε).esymm j = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa using hj)]
  simp
/-- 给出代入值的等价表达式。 -/ private theorem mvPolyEqUniv (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (mvPolyAux_332 N j) =
      (-1) ^ j * (Finset.univ.val.map ε).esymm j := by
  unfold mvPolyAux_332
  split_ifs with h
  · rw [mvPolyEqCoeff_8, coeffEqUniv ε (Nat.sub_le N j), Nat.sub_sub_self h]
  · rw [map_zero, univEqZero_3 ε (by omega), mul_zero]
/-- 给出有限和的等价表达式。 -/ private theorem hasAntidiagonalEqRange {M : Type} [AddCommMonoid M] (m : ℕ) (F : ℕ × ℕ → M) :
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (m + 1) with a.1 ∈ Set.Ioo 0 (m + 1), F a =
      ∑ i ∈ Finset.range m, F (i + 1, m - i) := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [Set.mem_Ioo, lt_self_iff_false, false_and, and_false, ite_false, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.mem_range.mp hi]
/-- 给出 ∑ i, ε i ^ (m + 1) 的等价表达式。 -/ private theorem polynomialEq_7 (m : ℕ) :
    ∑ i, ε i ^ (m + 1) =
      -((m + 1 : ℕ) : S) * ((-1) ^ (m + 1) * (Finset.univ.val.map ε).esymm (m + 1)) -
        ∑ i ∈ Finset.range m,
          (-1) ^ (i + 1) * (Finset.univ.val.map ε).esymm (i + 1) * ∑ l, ε l ^ (m - i) := by
  have h := congrArg (MvPolynomial.aeval ε)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℤ (m + 1) m.succ_pos)
  rw [hasAntidiagonalEqRange] at h
  simp only [MvPolynomial.psum, map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
    MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm] at h
  rw [h]
  ring
/-- 化简左端为 ∑ i, ε i ^ k。 -/ private theorem mvPolyEqSum_7 (k : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (mvPolyAux_353 N k) =
      ∑ i, ε i ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [mvPolyAux_353]
    | succ m =>
      rw [mvPolyAux_353, polynomialEq_7 ε m]
      simp only [map_sub, map_mul, map_neg, map_natCast, map_sum, mvPolyEqUniv]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih (m - i) (by omega)]
/-- 给出 expBd ε j 的等价表达式。 -/ private theorem finsuppEqInl (j : Fin N) :
    expBd ε j = ∑ n : Fin (N + 1), (((n : ℕ) + 1 : ℕ) : S) *
      (∏ i, (X - C (ε i))).coeff ((n : ℕ) + 1) * ε j ^ ((n : ℕ) + 1) := by
  have hd : (derivative (∏ i, (X - C (ε i)))).natDegree < N + 1 :=
    (natDegree_derivative_le _).trans_lt (by have := natDegreeLeN_5 ε; omega)
  rw [expBd, eval_eq_sum_range' hd, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_derivative]
  push_cast
  ring
/-- 证明条件 MvPolyAevalCond_6 E (mvPolyAux_344 N E)。 -/ private theorem mvPolyAux_312 (E : ℕ) : MvPolyAevalCond_6 E (mvPolyAux_344 N E) := by
  intro S _ ε
  simp only [mvPolyAux_344, map_sum, map_mul, map_prod, map_natCast, mvPolyEqCoeff_8,
    mvPolyEqSum_7, finsuppEqInl, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.prod_const E, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
end evaluation
section normLeEval
variable (N : ℕ)
/-- 化简左端为 0。 -/ private theorem mvPolyEqZero_9 (n : ℕ) : (n : MvPolynomial (Fin N) ℤ).totalDegree = 0 := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin N) ℤ), MvPolynomial.totalDegree_C]
/-- 证明 (mvPolyAux_230 N j).totalDegree ≤ 1。 -/ private theorem mvPolyLeOne_9 (j : ℕ) : (mvPolyAux_230 N j).totalDegree ≤ 1 := by
  unfold mvPolyAux_230
  split_ifs
  · exact (MvPolynomial.totalDegree_X _).le
  · simp
  · simp
/-- 证明 supportCoeff_2 (mvPolyAux_230 N j) ≤ 1。 -/ private theorem supportCoeffLeOne_4 (j : ℕ) : supportCoeff_2 (mvPolyAux_230 N j) ≤ 1 := by
  unfold mvPolyAux_230
  split_ifs
  · rw [MvPolynomial.X, supportCoeffLeNatAbs_2]
    rfl
  · rw [supportCoeffEqOne_3]
  · simp [supportCoeff_2]
/-- 证明 (mvPolyAux_332 N j).totalDegree ≤ 1。 -/ private theorem mvPolyLeOne_7 (j : ℕ) : (mvPolyAux_332 N j).totalDegree ≤ 1 := by
  unfold mvPolyAux_332
  split_ifs
  · exact mvPolyLeOne_9 N _
  · simp
/-- 证明 supportCoeff_2 (mvPolyAux_332 N j) ≤ 1。 -/ private theorem supportCoeffLeOne_3 (j : ℕ) : supportCoeff_2 (mvPolyAux_332 N j) ≤ 1 := by
  unfold mvPolyAux_332
  split_ifs
  · exact supportCoeffLeOne_4 N _
  · simp [supportCoeff_2]
/-- 归纳得 (mvPolyAux_353 N k).totalDegree ≤ k。 -/ private theorem mvPolyLeK (k : ℕ) : (mvPolyAux_353 N k).totalDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [mvPolyAux_353, mvPolyEqZero_9]
    | succ m =>
      rw [mvPolyAux_353]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_neg, mvPolyEqZero_9]
        have := mvPolyLeOne_7 N (m + 1)
        omega
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := mvPolyLeOne_7 N (i + 1)
        have h2 := ih (m - i) (by omega)
        omega
/-- 估计 supportCoeff_2 (mvPolyAux_353 N k) 的上界。 -/ private theorem supportCoeffLeFactorial (k : ℕ) :
    supportCoeff_2 (mvPolyAux_353 N k) ≤ (N + 1) * (k + 1).factorial := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [mvPolyAux_353, supportCoeffEqN]
    | succ m =>
      have hsum : supportCoeff_2 (∑ i ∈ Finset.range m, mvPolyAux_332 N (i + 1) * mvPolyAux_353 N (m - i)) ≤
          m * ((N + 1) * (m + 1).factorial) := by
        refine (supportCoeffBound_4 _ _).trans ((Finset.sum_le_card_nsmul _ _
          ((N + 1) * (m + 1).factorial) fun i hi => ?_).trans (by simp))
        refine (supportCoeffBound_14 _ _).trans ?_
        calc supportCoeff_2 (mvPolyAux_332 N (i + 1)) * supportCoeff_2 (mvPolyAux_353 N (m - i))
            ≤ 1 * ((N + 1) * (m - i + 1).factorial) :=
              Nat.mul_le_mul (supportCoeffLeOne_3 N _) (ih _ (by omega))
          _ ≤ (N + 1) * (m + 1).factorial := by
              rw [one_mul]
              exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
      have hOneBd24 :
          supportCoeff_2 (-((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvPolyAux_332 N (m + 1)) ≤ m + 1 := by
        refine (supportCoeffBound_14 _ _).trans ?_
        rw [supportCoeffEq_2, supportCoeffEqN]
        simpa using Nat.mul_le_mul_left (m + 1) (supportCoeffLeOne_3 N (m + 1))
      rw [mvPolyAux_353, sub_eq_add_neg]
      refine (supportCoeffBound_13 _ _).trans ?_
      rw [supportCoeffEq_2, Nat.factorial_succ (m + 1)]
      have hf := Nat.self_le_factorial (m + 1)
      generalize (m + 1).factorial = F at hf hsum ⊢
      nlinarith
/-- 证明所列各项总次数条件。 -/ private theorem mvPolyLeSupportCoeff {E : ℕ} (f : Fin E → Fin (N + 1)) :
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvPolyAux_230 N (f t + 1)).totalDegree ≤ E ∧
      supportCoeff_2 (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvPolyAux_230 N (f t + 1)) ≤
        (N + 1) ^ E ∧ ∑ t, ((f t : ℕ) + 1) ≤ E * (N + 1) := by
  refine ⟨(MvPolynomial.totalDegree_finsetProd _ _).trans ?_,
    (supportCoeffLeCard _ _).trans ?_, (Finset.sum_le_card_nsmul _ _ (N + 1) fun t _ => ?_).trans ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans (by simp)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [mvPolyEqZero_9, zero_add]
    exact mvPolyLeOne_9 N _
  · refine (Finset.prod_le_pow_card _ _ (N + 1) fun t _ => ?_).trans (by simp)
    refine (supportCoeffBound_14 _ _).trans ?_
    rw [supportCoeffEqN]
    have := (f t).isLt
    have := supportCoeffLeOne_4 N ((f t : ℕ) + 1)
    nlinarith
  · exact Nat.succ_le_of_lt (f t).isLt
  · simp
/-- 估计 (mvPolyAux_344 N E).totalDegree 的上界。 -/ private theorem mvPolyLeAdd_2 (E : ℕ) :
    (mvPolyAux_344 N E).totalDegree ≤ E + E * (N + 1) := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun f _ => ?_)
  obtain ⟨h1, -, h3⟩ := mvPolyLeSupportCoeff N f
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := mvPolyLeK N (∑ t, ((f t : ℕ) + 1))
  omega
/-- 估计 supportCoeff_2 (mvPolyAux_344 N E) 的上界。 -/ private theorem supportCoeffLeFactorial_2 (E : ℕ) :
    supportCoeff_2 (mvPolyAux_344 N E) ≤
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) := by
  refine (supportCoeffBound_4 _ _).trans ((Finset.sum_le_card_nsmul _ _
    ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) fun f _ => ?_).trans (by simp))
  obtain ⟨-, h2, h3⟩ := mvPolyLeSupportCoeff N f
  refine (supportCoeffBound_14 _ _).trans (Nat.mul_le_mul h2 ?_)
  exact (supportCoeffLeFactorial N _).trans
    (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.succ_le_succ h3)))
/-- 证明 E + E * (N + 1) ≤ (N + E + 2) ^ 5 等条件。 -/ private theorem addLeFactorial_2 (N E : ℕ) :
    E + E * (N + 1) ≤ (N + E + 2) ^ 5 ∧
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) ≤
        2 ^ (N + E + 2) ^ 5 := by
  have hN : N + 1 ≤ N + E + 2 := by omega
  have hE : E + 1 ≤ N + E + 2 := by omega
  have hA : (N + 1) * E ≤ (N + E + 2) * (N + E + 2) := Nat.mul_le_mul hN (by omega)
  have hK : E * (N + 1) + 1 ≤ (N + E + 2) * (N + E + 2) := by nlinarith
  have hKInclusion : (E * (N + 1) + 1) * (E * (N + 1) + 1) ≤
      (N + E + 2) * (N + E + 2) * ((N + E + 2) * (N + E + 2)) := Nat.mul_le_mul hK hK
  generalize hc : N + E + 2 = c at hN hE hA hK hKInclusion ⊢
  have hc2Aux : 2 ≤ c := by omega
  have memComplSingletonIff_2 : 2 * 2 ≤ c * c := Nat.mul_le_mul hc2Aux hc2Aux
  have hcc : 2 * c ≤ c * c := Nat.mul_le_mul_right c hc2Aux
  have hLogEq_13 : 4 * (c * c) ≤ c * c * (c * c) := Nat.mul_le_mul_right (c * c) memComplSingletonIff_2
  have h4 : 2 * (c * c) + c ≤ c * c * (c * c) := by linarith
  have h5 : c * c * (c * c) * 2 ≤ c ^ 5 := by
    have : c ^ 5 = c * c * (c * c) * c := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ hc2Aux
  refine ⟨by nlinarith, ?_⟩
  have h2 : ∀ n : ℕ, n ≤ 2 ^ n := fun n => Nat.lt_two_pow_self.le
  calc _ ≤ (2 ^ (N + 1)) ^ E * ((2 ^ (N + 1)) ^ E *
        (2 ^ (N + 1) * (2 ^ (E * (N + 1) + 1)) ^ (E * (N + 1) + 1))) := by
        gcongr
        · exact h2 _
        · exact h2 _
        · exact h2 _
        · exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (h2 _) _)
    _ = 2 ^ ((N + 1) * E + ((N + 1) * E +
        ((N + 1) + (E * (N + 1) + 1) * (E * (N + 1) + 1)))) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ c ^ 5 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
/-- 证明 (b + 2) ^ 5 ≤ arithmeticAux a b。 -/ private theorem powBoundAux_488 (a b : ℕ) : (b + 2) ^ 5 ≤ arithmeticAux a b := by
  unfold arithmeticAux
  calc (b + 2) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by norm_num : 5 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
/-- 证明 G b ≤ G' b。 -/ private theorem hmonoLeTransLe {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (b : ℕ) : G b ≤ G' b := by
  obtain ⟨⟨hmono, hcastAux⟩, h9Aux⟩ := h
  have hle : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (hcastAux x)
    unfold arithmeticAux
    exact (by omega : x ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
  have hiterImpl := hmono.monotone_iterate_of_le_map (hle b)
  calc G b = G^[1] b := rfl
    _ ≤ G^[9] b := hiterImpl (by norm_num : 1 ≤ 9)
    _ ≤ G' b := h9Aux b
end normLeEval
/-- 证明在放宽增长界后成立的估计。 -/ theorem HeightResidueShortCoversData.powBoundHnorm : IntermediateFieldSubmodMatrixData MvPolyBddDegreeCond_5 := by
  intro a G G' hS N E
  have hG : (N + E + 2) ^ 5 ≤ G' (N + E) :=
    (powBoundAux_488 a (N + E)).trans ((hS.1.2 (N + E)).trans (hmonoLeTransLe hS (N + E)))
  obtain ⟨hdegAux, hnorm⟩ := addLeFactorial_2 N E
  refine ⟨mvPolyAux_344 N E, ⟨?_, ?_⟩, mvPolyAux_312 E⟩
  · exact (mvPolyLeAdd_2 N E).trans (hdegAux.trans hG)
  · exact (supportCoeffLeFactorial_2 N E).trans
      (hnorm.trans (Nat.pow_le_pow_right (by norm_num) hG))
end Arithmetic.V.SubIffFam
end
end

/- P.M99727 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.V Arithmetic.V.DegreeOneTransfer
open Arithmetic.V.DegreeOneTransfer.DenCofCond Arithmetic.V.UniformlyEncardCond Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld
open ResGeo (PFC)
variable {p : ℕ} [Fact p.Prime]
/-- 给出 specialize c (X i ^ e * f) 的等价表达式。 -/ private lemma powEqElim {γ α R : Type} [CommRing R] (c : γ → R) (i : γ ⊕ α) (e : ℕ)
    (f : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (X i ^ e * f) = Sum.elim (fun j => C (c j)) X i ^ e * specialize c f := by
  simp [specialize]
/-- 以 s.degree 作为总次数的上界。 -/ private lemma monomialLeDegree {γ α R : Type} [CommRing R] (c : γ → R)
    (s : γ ⊕ α →₀ ℕ) (k : ℤ) : (specialize c (monomial s k)).totalDegree ≤ s.degree := by
  induction s using Finsupp.induction with
  | zero =>
    rw [monomial_zero', specialize, aeval_C, MvPolynomial.algebraMap_apply, totalDegree_C]
    exact Nat.zero_le _
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, powEqElim, map_add, Finsupp.degree_single]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, totalDegree_C]
      exact Nat.zero_le _
    · rw [Sum.elim_inr, X_pow_eq_monomial]
      exact (totalDegree_monomial_le _ _).trans (by simp)
/-- 估计 (specialize c f).totalDegree 的上界。 -/ private lemma totalDegreeBound_8 {γ α R : Type} [CommRing R] (c : γ → R)
    (f : MvPolynomial (γ ⊕ α) ℤ) : (specialize c f).totalDegree ≤ f.totalDegree := by
  classical
  rw [f.as_sum, specialize, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  refine (monomialLeDegree c s _).trans (le_totalDegree ?_)
  rwa [← f.as_sum]
/-- 证明 n * k + 2 + g ≤ G' g。 -/ private lemma addBound_256 {a : ℕ} {G G' : ℕ → ℕ} (hG : MatIsSymmCases a G G') {n k g : ℕ} (hn : n ≤ g)
    (hk : k ≤ g) : n * k + 2 + g ≤ G' g := by
  have hcastAux : ∀ b, (b + 2) ^ 2 ≤ G b := fun b => calc
    (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
    _ = arithmeticAux a b := rfl
    _ ≤ G b := hG.1.2 b
  have hidAux : id ≤ G := fun b => calc
    b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ G b := hcastAux b
  calc n * k + 2 + g ≤ (g + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hn hk]
    _ ≤ G g := hcastAux g
    _ ≤ G^[8] (G g) := Function.id_le_iterate_of_id_le hidAux 8 (G g)
    _ ≤ G' g := by rw [← Function.iterate_succ_apply]; exact hG.2 g
open Classical in
/-- 证明所列各项多项式取值条件。 -/ private theorem subfieldEq_8 {γ σ ν ζ φ : Type} [Finite σ] [Finite ν] [Finite ζ] [Fintype φ]
    {𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ} {n k e : ℕ} {den cof : MvPolynomial (Option γ ⊕ LeadInlCarrier (σ ⊕ ν) φ) ℤ}
    {num : InrInlCarrier ζ φ → MvPolynomial (Option γ ⊕ LeadInlCarrier (σ ⊕ ν) φ) ℤ} (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1)
    (hP : XEqGetCond 𝒜 (n * k) e den cof num) {c' : Option γ → WittVector p (PFC p)}
    {c : γ → WittVector p (PFC p)} (hc : ∀ g, c' (some g) = c' none * c g) {m : ℕ}
    {A : Fin m → psIdl (PFC p) fun _ : σ => n} {R : Fin m → φ → psIdl (PFC p) fun _ : ζ => n}
    {h : MvPolynomial σ (PFC p)} (he : h.totalDegree ≤ e)
    (hvalAux : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PFC p) S] (x : Pt p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → Pt p ζ S),
      let c' := fun g => WittVector.map (algebraMap (PFC p) S) (c g)
      (derivationAux_2 c' x 𝒜.D).coeff 0 ≠ 0 → evalDerivation c' x Θ 𝒜.W = 0 →
      (∀ f i, derivationAux_2 c' x 𝒜.D * Z f i = evalDerivation c' x Θ (𝒜.z f i)) →
      (∀ f, derivationAux_2 c' x 𝒜.D * β f = evalDerivation c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = mvPolyIteratedPreimage (β f) (R i f) (Z f)) ∧
        ev (PFC p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ h) =
          ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) * q i)
    (hpullImpl : InjectiveSubmodDepCond p (PFC p) n)
    {R' : Fin m → φ → MatCoeffCarrier (PFC p) n (Option ζ)} {A' : Fin m → MatCoeffCarrier (PFC p) n (Option σ)}
    (hR' : ∀ i f, ∀ (S : Type) [Field S] [Algebra (PFC p) S] (x : Pt p (Option ζ) S) (y : Pt p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (PFC p) _ x (R' i f) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (PFC p) _ y (R i f))
    (hA' : ∀ i, ∀ (S : Type) [Field S] [Algebra (PFC p) S] (x : Pt p (Option σ) S) (y : Pt p σ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (PFC p) _ x (A' i) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (PFC p) _ y (A i))
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (PFC p) S]
    (x : Pt p (LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ) S)
    (h0 : (mvPolyWittVector p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0)
    (hrel : ∀ l, mvPolyWittVector p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
      mvPolyWittVector p _ (x ∘ Sum.inl) (specialize c' (num l))) :
    (∀ i, ev (PFC p) _ x (inlInr_32 p _ n (R' i) -
      grpOverInr p _ n (.inl (.inr (.inr 0))) * cexpInr p _ n (R' i)) = 0) ∧
    ev (PFC p) _ x (aevalEqInl p _ n (β := InrInlCarrier ζ φ) (specialize c' den) *
        grpOver p _ _ (rename (fun s => Sum.inl (LeadInlCarrier.isOfFinOrderEqValEq s)) (aevalEq_19 e h)) -
      ∑ i, pull p _ n Sum.inl (aevalEqCof p _ n c' cof (A' i)) * inlInr_32 p _ n (R' i)) =
        0 := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ν
  have := Fintype.ofFinite ζ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PFC p) S).injective p
  simp only [derivationEq_4] at h0 hrel
  set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (PFC p) S) (c' g)
    with hcSImpl
  set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (PFC p) S) (c g) with hcc
  have hden : IsUnit (derivationAux_2 cS (x ∘ Sum.inl) den) := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
  obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
  obtain ⟨hExistsLeftInv, hSubringEq_4⟩ := hN.exists_left_inv
  have hInlEq_9 : hExistsLeftInv * x (.inl (.inl none)) = 1 := hSubringEq_4
  set t : σ ⊕ ν → WittVector p S := fun l => hExistsLeftInv * x (.inl (.inl (some l))) with adicAbvAddLeMax_2
  have hMaxEqLeMaxLeft : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
  have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
    simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * hInlEq_9
  have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
  set Θ : WittVector p S := -derivationAux_2 cc t (𝒜.W.coeff 0) with wittVectorDerivation
  have hΘ : evalDerivation cc t Θ 𝒜.W = 0 := by
    rw [evalDerivation, 𝒜.monic.eq_X_add_C hW]
    simp [wittVectorDerivation]
  obtain ⟨hunit, hidAux, hEval6⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ hMaxEqLeMaxLeft ht hΘ
  obtain ⟨-, -, hD, hB, hnuImpl, -, -⟩ := hunit.1 hden
  obtain ⟨hz, hE1⟩ := (hEval6 hden (x ∘ Sum.inr)).1 hrel
  simp only [Function.comp_apply] at hz hE1 hidAux hnuImpl
  obtain ⟨hMvPolySpecialises, hHahnSeriesEq_2⟩ := hD.exists_left_inv
  obtain ⟨q, hq, hEvalDerivation⟩ := hvalAux S t Θ (fun f => hMvPolySpecialises * evalDerivation cc t Θ (𝒜.β f))
    (fun f j => hMvPolySpecialises * evalDerivation cc t Θ (𝒜.z f j)) (coeffNeZero hD) hΘ
    (fun f j => mulEqY hHahnSeriesEq_2 _) (fun f => mulEqY hHahnSeriesEq_2 _)
  have hQ : ∀ i f, q i = wittVector_19 p n S (hMvPolySpecialises * evalDerivation cc t Θ (𝒜.β f)) *
      ev (PFC p) _ (fun j => hMvPolySpecialises * evalDerivation cc t Θ (𝒜.z f j)) (R i f) := fun i f => by
    rw [hq i f, mvPolyIteratedPreimage, wittVectorEqCoeff_2]
  have complexAux_13 : ∀ f b j, x (.inr (some (f, b, j))) =
      x (.inl (LeadInlCarrier.polynomialMvPoly_5 f b)) * (hMvPolySpecialises * evalDerivation cc t Θ (𝒜.z f j)) := fun f b j => by
    linear_combination hMvPolySpecialises * hz f b j - x (.inr (some (f, b, j))) * hHahnSeriesEq_2
  have hValueEqZero_16 : ∀ i f b, ev (PFC p) _ x (pull p _ n (inlInr_26 b f) (R' i f)) =
      wittVector_19 p n S (x (.inl (LeadInlCarrier.polynomialMvPoly_5 f b))) ^ (n * k) *
        ev (PFC p) _ (fun j => hMvPolySpecialises * evalDerivation cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
    rw [(hpullImpl _ (injectiveInlInr b f)).2.2.1 S x]
    exact hR' i f S (x ∘ inlInr_26 b f) _ (coeffNeZero (hnuImpl f b)) (fun j => complexAux_13 f b j)
  have hd : wittVector_19 p n S hMvPolySpecialises * wittVector_19 p n S (derivationAux_2 cc t 𝒜.D) = 1 := by
    rw [← map_mul, hHahnSeriesEq_2, map_one]
  have hcoordEach : ∀ i f b, ev (PFC p) _ x (pull p _ n (inlInr_26 b f) (R' i f)) *
      wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) =
        wittVector_19 p n S (x (.inl (LeadInlCarrier.polynomialMvPoly_5 f b))) ^ (n * k) *
          wittVector_19 p n S (derivationAux_2 cc t 𝒜.D) * q i :=
      fun i f b => by
    rw [hValueEqZero_16, hQ i f, map_mul]
    linear_combination -(wittVector_19 p n S (x (.inl (LeadInlCarrier.polynomialMvPoly_5 f b))) ^ (n * k) *
      wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) *
      ev (PFC p) _ (fun j => hMvPolySpecialises * evalDerivation cc t Θ (𝒜.z f j)) (R i f)) * hd
  have hL : ∀ i (j : Fin 4) b, (∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
      ev (PFC p) _ x (pull p _ n (inlInr_26 b f) (R' i f))) *
        ∏ f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) =
      wittVector_19 p n S (inrInl_2 (n * k) (x ∘ Sum.inl) (derivationAux_2 cc t 𝒜.D)
          (fun f => evalDerivation cc t Θ (𝒜.β f)) j b) * q i := fun i j b => by
    simp only [inrInl_2, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    linear_combination (wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
      ∏ f' ∈ Finset.univ.erase f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f'))) * hcoordEach i f b
  have hprodA : ∏ f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (wittVector_19 p n S)).ne_zero
  have hPowBoundEqZero := congrArg (wittVector_19 p n S) hE1
  have hidImpl_2 := congrArg (wittVector_19 p n S) hidAux
  simp only [map_mul, map_add, map_pow, map_prod] at hPowBoundEqZero hidImpl_2
  have hEquivPerm : ∀ i (j : Fin 4) b, ev (PFC p) _ x (cexpAux_3 p _ n (ι := σ ⊕ ν) j b (R' i)) =
      ∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (PFC p) _ x (pull p _ n (inlInr_26 b f) (R' i f)) := fun i j b => by
    simp only [cexpAux_3, map_sum, map_mul, coeffEq_9 hn]
  refine ⟨fun i => ?_, ?_⟩
  · rw [map_sub, map_mul, inlInr_32, cexpInr, map_mul, map_add, map_mul, hEquivPerm, hEquivPerm,
      coeffEq_9 hn, coeffEq_9 hn, coeffEq_9 hn]
    refine (mul_left_inj' hprodA).1 ?_
    rw [zero_mul]
    linear_combination wittVector_19 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
      wittVector_19 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
      wittVector_19 p n S (x (.inl (.inr (.inr 0)))) * wittVector_19 p n S (x (.inr none)) * hL i 2 true +
      q i * hPowBoundEqZero
  ·
    have hSubfieldEq_3 : ev (PFC p) _ x (aevalEqInl p _ n (β := InrInlCarrier ζ φ) (specialize c' den)) =
        wittVector_19 p n S (derivationAux_2 cS (x ∘ Sum.inl) den) := by
      rw [aevalEqInl, map_pow, aevalEqEqCoeff_2 hn Sum.inl, derivationEq_4]
      rfl
    have tendsto16 := grpOverEqAeval (K := PFC p) hn (fun l => t (.inl l)) h
    have hSubfieldGt : ev (PFC p) (fun _ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ => n) x
        (grpOver p _ _ (rename (fun s => Sum.inl (LeadInlCarrier.isOfFinOrderEqValEq s)) (aevalEq_19 e h))) =
        wittVector_19 p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (PFC p) _ (fun l => t (.inl l)) (A i) *
          q i := by
      rw [grpOverEqAeval hn, aeval_rename,
        aevalEq_38 he _ (fun l => wittVector_19 p n S (t (.inl l))) (fun l => by
        change wittVector_19 p n S (x (.inl (.inl (some (.inl l))))) =
          wittVector_19 p n S (x (.inl (.inl none))) * wittVector_19 p n S (t (.inl l))
        rw [ht', map_mul])]
      rw [← tendsto16, hEvalDerivation]
      rfl
    have hAv : ∀ i, ev (PFC p) _ x (pull p _ n Sum.inl (aevalEqCof p _ n c' cof (A' i))) =
        wittVector_19 p n S (derivationAux_2 cS (x ∘ Sum.inl) cof) *
          (wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (PFC p) _ (fun l => t (.inl l)) (A i)) := fun i => by
      rw [(hpullImpl _ Sum.inl_injective).2.2.1, aevalEqCof, map_mul, map_pow,
        aevalEqEqCoeff_2 hn (fun a => a), (hpullImpl _ injectiveAux_22).2.2.1,
        derivationEq_4,
        hA' i S ((x ∘ Sum.inl) ∘ LeadInlCarrier.isOfFinOrderEqValEq) (fun l => t (.inl l)) (coeffNeZero hN)
          (fun l => ht' (.inl l))]
      rfl
    rw [map_sub, map_mul, hSubfieldEq_3, hSubfieldGt, map_sum]
    simp only [map_mul, hAv, inlInr_32, coeffEq_9 hn, hEquivPerm]
    refine (mul_left_inj' hprodA).1 ?_
    rw [zero_mul]
    have hs : (∑ i, wittVector_19 p n S (derivationAux_2 cS (x ∘ Sum.inl) cof) *
          (wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (PFC p) _ (fun l => t (.inl l)) (A i)) * (wittVector_19 p n S (x (.inl (.inr (.inr 1)))) *
          ∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, 2))))) *
            ev (PFC p) _ x (pull p _ n (inlInr_26 true f) (R' i f)))) *
          ∏ f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) =
        wittVector_19 p n S (derivationAux_2 cS (x ∘ Sum.inl) cof) * wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
          wittVector_19 p n S (x (.inl (.inr (.inr 1)))) * wittVector_19 p n S (inrInl_2 (n * k) (x ∘ Sum.inl)
            (derivationAux_2 cc t 𝒜.D) (fun f => evalDerivation cc t Θ (𝒜.β f)) 2 true) *
          ∑ i, ev (PFC p) _ (fun l => t (.inl l)) (A i) * q i := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (wittVector_19 p n S (derivationAux_2 cS (x ∘ Sum.inl) cof) *
        wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) * ev (PFC p) _ (fun l => t (.inl l)) (A i) *
        wittVector_19 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
    linear_combination (∑ i, ev (PFC p) _ (fun l => t (.inl l)) (A i) * q i) * hidImpl_2 - hs
/-- 证明在放宽增长界后成立的估计。 -/ theorem HeightResidueShortCoversData.denCof : IntermediateFieldSubmodMatrixData DenCofCond_2 := by
  intro a G G' hG γ σ ν ζ φ _ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ hValuedStrictBound _
    p _ c' c hc kHk τ s s' hs hτ k'' hk''
  obtain ⟨m, A, R, h, h0, he, supportCoeff_37, hvalAux⟩ := kHk
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by
    exact_mod_cast (addBound_256 hG (by omega) (by omega)).trans hk''
  have hpullImpl : InjectiveSubmodDepCond p (PFC p) n := Arithmetic.submoduleMatrix.ConstSaturation.primeCharP_2 p (PFC p) n
  have hclear : AvoidsCenters p (PFC p) n := Arithmetic.submoduleMatrix.ConstSaturation.clear p (PFC p) n
  choose R' hR' using fun i f => hclear (ζ := ζ) k (R i f) hn ((supportCoeff_37 i).2 f)
  choose A' hA' using fun i => hclear (ζ := σ) k (A i) hn (supportCoeff_37 i).1
  have key := subfieldEq_8 hn hW hP hc he hvalAux hpullImpl
    (fun i f => (hR' i f).2.2) (fun i => (hA' i).2.2)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have inlInr : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPullMembership_2 : ∀ i f b, pull p _ n (inlInr_26 (ι := σ ⊕ ν) b f) (R' i f) ∈
      smDep p (fun _ => n) (PFC p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (hpullImpl _ (injectiveInlInr b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact SuppWt.qDep (hR' i f).1)
  have hInrMembership : ∀ i j b, cexpAux_3 p (PFC p) n (ι := σ ⊕ ν) j b (R' i) ∈
      smDep p (fun _ => n) (PFC p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mulDep (submodDepMembership_2 hn _) (hPullMembership_2 i f b)
  have hPullMembership : ∀ i f, pull p _ n (inlInr_26 (ι := σ ⊕ ν) true f) (R' i f) ∈
      smDep p (fun _ => n) (PFC p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (hpullImpl _ (injectiveInlInr true f)).1 τ _ _ (pMemSubmodDep (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  refine ⟨m, fun i => inlInr_32 p _ n (R' i), fun i => cexpInr p _ n (R' i),
    fun i => aevalEqCof p _ n c' cof (A' i), aevalEq_19 e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    aevalEqNeZero_2 he h0, aevalEqIsHomog he,
    evalCondDen fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine qMemDep (mulDep (submodDepMembership hn τ _) (Submodule.sum_mem _ fun f _ =>
      mulDep (qMemDep (submodDepMembership hn τ _) (hτ f).2.1) (hPullMembership i f))) (le_of_eq ?_)
    ring
  · exact qMemDep (mulDep (submodDepMembership_2 hn _) (hInrMembership i 2 true)) (by linarith)
  · exact add_mem (qMemDep (hInrMembership i 3 false) (by linarith))
      (qMemDep (mulDep (submodDepMembership_2 hn _) (hInrMembership i 2 true)) (by linarith))
  · refine qMemDep (mulDep (aevalEqMemTotalDegree hn _)
      ((hpullImpl _ injectiveAux_22).1 1 _ _ (by
        rw [Pi.one_comp]; exact SuppWt.qDep (hA' i).1))) ?_
    have : ((specialize c' cof).totalDegree : ℝ) ≤ g := by
      exact_mod_cast (totalDegreeBound_8 c' cof).trans hValuedStrictBound.1
    linarith
  · exact evalCondDen fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i
end Arithmetic.V.SubIffFam
end
end

/- P.M51844 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm
/-- 以 M ^ totalWeight K 作为左端的上界。 -/ private theorem mulHeightLeTotalWeight_3 {K : Type} [Field K] [AdmissibleAbsValues K] {ι : Type}
    (n : ι → ℤ) {M : ℝ} (hM : 1 ≤ M) (hn : ∀ i, ((n i).natAbs : ℝ) ≤ M) :
    mulHeight (fun i => (n i : K)) ≤ M ^ totalWeight K := by
  rcases eq_or_ne (fun i => (n i : K)) 0 with h | h
  · rw [h, mulHeight_zero]
    exact one_le_pow₀ hM
  have : Nonempty ι := ⟨(Function.ne_iff.mp h).choose⟩
  rw [mulHeight_eq h]
  have hExpBound_8 (v : AbsoluteValue K ℝ) : ⨆ i, v (n i : K) ≤ M := by
    refine ciSup_le fun i => ?_
    refine le_trans ?_ (hn i)
    obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (n i)
    · rw [hk, Int.cast_natCast, Int.natAbs_natCast]
      exact v.apply_nat_le_self k
    · rw [hk, Int.cast_neg, Int.cast_natCast, map_neg_eq_map, Int.natAbs_neg,
        Int.natAbs_natCast]
      exact v.apply_nat_le_self k
  have hnon (v : AdmissibleAbsValues.nonarchAbsVal (K := K)) : ⨆ i, v.val (n i : K) ≤ 1 := by
    refine ciSup_le fun i => ?_
    exact (AdmissibleAbsValues.isNonarchimedean _ v.prop).apply_intCast_le_one
      (by simp) (by simp) (fun x => map_neg_eq_map v.val x)
  have hsumAux : (AdmissibleAbsValues.archAbsVal.map fun v : AbsoluteValue K ℝ =>
      ⨆ i, v (n i : K)).prod ≤ M ^ totalWeight K := by
    calc _ ≤ (AdmissibleAbsValues.archAbsVal.map fun _ : AbsoluteValue K ℝ => M).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) fun v _ => hExpBound_8 v
      _ = M ^ totalWeight K := by
          rw [Multiset.map_const', Multiset.prod_replicate]
          rfl
  have hAdmissibleAbsValuesEqBy : ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i, v.val (n i : K) ≤ 1 := by
    by_cases hfin : (Function.mulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
        ⨆ i, v.val (n i : K)).Finite
    · rw [finprod_eq_prod _ hfin]
      exact Finset.prod_le_one₀ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v.val _)
        fun v _ => hnon v
    · rw [finprod_of_infinite_mulSupport hfin]
  have hM0Aux : 0 ≤ M ^ totalWeight K := by positivity
  calc _ ≤ M ^ totalWeight K * 1 := by
        gcongr
        · exact finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _
    _ = M ^ totalWeight K := mul_one _
/-- 证明 P.support.card ≤ 2 ^ g。 -/ private theorem supportLeTotalDegree {ι : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA g P) :
    P.support.card ≤ 2 ^ g := by
  refine le_trans ?_ hP.2
  simpa using Finset.card_nsmul_le_sum P.support (fun m => (P.coeff m).natAbs) 1
    fun m hm => Int.natAbs_pos.mpr (mem_support_iff.mp hm)
/-- 分类得 (P.coeff m).natAbs ≤ 2 ^ g。 -/ private theorem coeffLeSupport {ι : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA g P)
    (m : ι →₀ ℕ) : (P.coeff m).natAbs ≤ 2 ^ g := by
  by_cases hm : m ∈ P.support
  · exact (Finset.single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _)
      hm).trans hP.2
  · rw [notMem_support_iff.mp hm]
    simp
/-- 化简左端为 u ^ n。 -/ private theorem prodEqPow_2 {K : Type} [CommMonoid K] (u : K) {n g : ℕ} (h : n ≤ g) :
    ∏ k : Fin g, (if (k : ℕ) < n then u else 1) = u ^ n := by
  rw [Fin.prod_univ_eq_prod_range (fun k => if k < n then u else 1) g, ← Finset.prod_filter]
  have hs : (Finset.range g).filter (· < n) = Finset.range n := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs, Finset.prod_const, Finset.card_range]
/-- 以 g * ∑ l, logHeight₁ (w l) 作为对数高度的上界。 -/ private theorem logHeightBound_28 {K : Type} [Field K] [AdmissibleAbsValues K] {ι : Type}
    [Fintype ι] (w : ι → K) {g : ℕ} (S : Finset (ι →₀ ℕ)) (hS : ∀ m ∈ S, ∀ l, m l ≤ g) :
    logHeight (fun m : S => ∏ l, w l ^ (m : ι →₀ ℕ) l) ≤ g * ∑ l, logHeight₁ (w l) := by
  classical
  let x : ι → Fin 2 → K := fun l => ![w l, 1]
  let y : (ι → Fin 2) → K := fun i => ∏ l, x l (i l)
  let f : S → Fin g → ι → Fin 2 := fun m k l => if (k : ℕ) < (m : ι →₀ ℕ) l then 0 else 1
  have hx : ∀ l, x l ≠ 0 := fun l => Function.ne_iff.mpr ⟨1, by simp [x]⟩
  have hy : y ≠ 0 := Function.ne_iff.mpr ⟨fun _ => 1, by simp [y, x]⟩
  have hz : (fun m : S => ∏ l, w l ^ (m : ι →₀ ℕ) l) =
      (fun I : Fin g → ι → Fin 2 => ∏ k, y (I k)) ∘ f := by
    funext m
    simp only [Function.comp_apply, y, f]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← prodEqPow_2 (w l) (hS m m.2 l)]
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs <;> simp [x]
  have hY : logHeight y = ∑ l, logHeight₁ (w l) := by
    rw [logHeight_fun_prod_eq (x := x) hx]
    exact Finset.sum_congr rfl fun l _ => (logHeight₁_eq_logHeight (w l)).symm
  rw [hz]
  refine (logHeight_comp_le f _).trans (le_of_eq ?_)
  rw [logHeight_fun_prod_eq (x := fun _ : Fin g => y) fun _ => hy, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hY]
/-- 估计 logHeight₁ (aeval w a / aeval w b) 的上界。 -/ private theorem logHeightLeTotalWeight_4 {K : Type} [Field K] [AdmissibleAbsValues K] {ι : Type}
    [Fintype ι] (w : ι → K) {g : ℕ} {a b : MvPolynomial ι ℤ} (ha : BddDegA g a)
    (hb : BddDegA g b) :
    logHeight₁ (aeval w a / aeval w b) ≤
      totalWeight K * (2 * g + 1) + g * ∑ l, logHeight₁ (w l) := by
  classical
  let S := a.support ∪ b.support
  let P : Fin 2 → MvPolynomial ι ℤ := ![a, b]
  have hP : ∀ j, BddDegA g (P j) := by
    intro j
    fin_cases j
    · exact ha
    · exact hb
  have err14 : ∀ j, (P j).support ⊆ S := by
    intro j
    fin_cases j
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  let A : Fin 2 × S → K := fun q => (((P q.1).coeff (q.2 : ι →₀ ℕ) : ℤ) : K)
  let z : S → K := fun m => ∏ l, w l ^ (m : ι →₀ ℕ) l
  have hsum : ∀ j, aeval w (P j) = ∑ m : S, A (j, m) * z m := by
    intro j
    rw [show aeval w (P j) = ∑ m ∈ (P j).support, ((P j).coeff m : K) * ∏ l, w l ^ m l by
      simp [aeval_def, eval₂_eq']]
    rw [Finset.sum_subset (err14 j) fun m _ hm => by simp [notMem_support_iff.mp hm]]
    exact (Finset.sum_coe_sort S fun m => ((P j).coeff m : K) * ∏ l, w l ^ m l).symm
  have periodPair : ![aeval w a, aeval w b] = fun j => ∑ m : S, A (j, m) * z m := by
    funext j
    rw [← hsum j]
    fin_cases j <;> rfl
  have hdegAux : ∀ m ∈ S, ∀ l, m l ≤ g := by
    intro m hm l
    rcases Finset.mem_union.mp hm with hm | hm
    · exact ((Finsupp.le_degree l m).trans (le_totalDegree hm)).trans ha.1
    · exact ((Finsupp.le_degree l m).trans (le_totalDegree hm)).trans hb.1
  have hLog3 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hcard : (Nat.card S : ℝ) ≤ 2 ^ (g + 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have := (Finset.card_union_le a.support b.support).trans
      (add_le_add (supportLeTotalDegree ha) (supportLeTotalDegree hb))
    rw [pow_succ]
    exact_mod_cast this.trans (by omega)
  have hLogBound_40 : Real.log (Nat.card S) ≤ g + 1 := by
    rcases (Nat.card S).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    · calc Real.log (Nat.card S) ≤ Real.log (2 ^ (g + 1)) :=
            Real.log_le_log (by exact_mod_cast h0) hcard
        _ = (g + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
        _ ≤ (g + 1) * 1 := by gcongr
        _ = g + 1 := mul_one _
  have hA : logHeight A ≤ totalWeight K * g := by
    have hM := mulHeightLeTotalWeight_3 (K := K) (fun q : Fin 2 × S => (P q.1).coeff (q.2 : ι →₀ ℕ))
      (M := 2 ^ g) (one_le_pow₀ (by norm_num)) fun q => by
        exact_mod_cast coeffLeSupport (hP q.1) q.2
    rw [logHeight_eq_log_mulHeight]
    calc Real.log (mulHeight A) ≤ Real.log ((2 ^ g) ^ totalWeight K) :=
          Real.log_le_log (mulHeight_pos A) hM
      _ = totalWeight K * (g * Real.log 2) := by rw [Real.log_pow, Real.log_pow]
      _ ≤ totalWeight K * (g * 1) := by gcongr
      _ = totalWeight K * g := by rw [mul_one]
  have hz := logHeightBound_28 w S hdegAux
  have hw : (0 : ℝ) ≤ totalWeight K := Nat.cast_nonneg _
  rw [logHeight₁_div_eq_logHeight, periodPair]
  refine (logHeight_linearMap_apply_le A z).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hLogBound_40 hw]
/-- 证明 2 * b + 1 ≤ G' b。 -/ private theorem addBound_240 {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (b : ℕ) :
    2 * b + 1 ≤ G' b := by
  have hcastAux (c : ℕ) : (c + 2) ^ 2 ≤ arithmeticAux a c := by
    unfold arithmeticAux
    calc (c + 2) ^ 2 ≤ (a + c + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (a + c + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by
        calc 2 ≤ 10 ^ 2 := by norm_num
          _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2)
  have hidAux : id ≤ G := fun c => by
    have : c ≤ (c + 2) ^ 2 := by nlinarith
    exact this.trans ((hcastAux c).trans (h.1.2 c))
  calc 2 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ G b := (hcastAux b).trans (h.1.2 b)
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le hidAux 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := h.2 b
/-- 证明在放宽增长界后成立的估计。 -/ theorem HeightResidueShortCoversData.hstepAeval : IntermediateFieldSubmodMatrixData NumFieldQuotOfSizeCond := by
  intro a G G' hstepA g F ι _ _ _ w x ⟨p, q, hp, hq, hq0Aux, hx⟩
  have hXEqDivMulCancel : x = aeval w p / aeval w q :=
    eq_div_of_mul_eq hq0Aux (by rw [mul_comm, hx])
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hmainA := logHeightLeTotalWeight_4 w hp hq
  rw [totalWeight_eq_finrank, ← hXEqDivMulCancel] at hmainA
  have hK : (2 * g + 1 : ℝ) ≤ G' g := by exact_mod_cast addBound_240 hstepA g
  set H := ∑ l, logHeight₁ (w l) with hP3
  have hH : 0 ≤ H := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ (w l)
  unfold ht
  rw [← Finset.sum_div, div_le_iff₀ hd]
  have he : (G' g : ℝ) * (1 + H / finrank ℚ F) * finrank ℚ F =
      G' g * finrank ℚ F + G' g * H := by
    field_simp
  rw [he]
  have hg : (g : ℝ) ≤ G' g := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hK hd.le, mul_le_mul_of_nonneg_right hg hH]
end Arithmetic.V.SubIffFam
end
end

/- P.M06822 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial NumberField Module
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Fintype (card)
/-- 证明 1 ≤ logDiscr F。 -/ private theorem oneBound_5 (F : Type) [Field F] [NumberField F] : 1 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  simp only [logDiscr]
  linarith
/-- 证明 varLocalHeight x 非负。 -/ private theorem valueNonneg_7 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ varLocalHeight x :=
  Real.log_nonneg (le_max_left _ _)
/-- 估计 intHt (Algebra.norm ℤ x) 的上界。 -/ private theorem normLeFinrank {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    intHt (Algebra.norm ℤ x) ≤ finrank ℚ F * varLocalHeight x := by
  set h := max 1 (house (x : F))
  have h1 : 1 ≤ h := le_max_left _ _
  have hw : ∀ w : InfinitePlace F, w (x : F) ≤ h := fun w => by
    rw [← w.norm_embedding_eq]
    exact (norm_embedding_le_house _ _).trans (le_max_right _ _)
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ h ^ finrank ℚ F := by
    have e : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
      push_cast
      rfl
    rw [e, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (by positivity) _)
      fun w _ => pow_le_pow_left₀ (by positivity) (hw w) _
  have hmax : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ h ^ finrank ℚ F :=
    max_le (one_le_pow₀ h1) hN
  calc intHt (Algebra.norm ℤ x) ≤ Real.log (h ^ finrank ℚ F) :=
        Real.log_le_log (by positivity) hmax
    _ = finrank ℚ F * varLocalHeight x := by rw [Real.log_pow]; rfl
/-- 证明 b + 2 ≤ G b。 -/ private theorem addBound_4 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : b + 2 ≤ G b := by
  have h : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (pow_pos (by omega : 0 < a + 10) 2).ne' _
  exact (by omega : b + 2 ≤ a + b + 2).trans (h.trans (hG.2 b))
/-- 证明 (m + 2) ^ 3 ≤ G m。 -/ private theorem cardLeAnalyticAt {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (m : ℕ) : (m + 2) ^ 3 ≤ G m := by
  have h3 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      ((by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  exact h3.trans (h4.trans (hG.2 m))
/-- 证明 (2 * y + 3) * G y + 1 ≤ G' y。 -/ private theorem logBound_6 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatIsSymmCases a G G') (y : ℕ) :
    (2 * y + 3) * G y + 1 ≤ G' y := by
  have hm := addBound_4 hS.1 y
  have hidAux : id ≤ G := fun x => (by omega : x ≤ x + 2).trans (addBound_4 hS.1 x)
  have h0 : (2 * y + 3) * G y ≤ 2 * G y * G y := by nlinarith
  have e : (G y + 2) ^ 3 = G y ^ 3 + 6 * (G y * G y) + 12 * G y + 8 := by ring
  have h1 : (2 * y + 3) * G y + 1 ≤ (G y + 2) ^ 3 := by rw [e]; nlinarith [Nat.zero_le (G y ^ 3)]
  calc (2 * y + 3) * G y + 1 ≤ G (G y) := h1.trans (cardLeAnalyticAt hS.1 _)
    _ = G^[2] y := rfl
    _ ≤ G^[7] (G^[2] y) := Function.id_le_iterate_of_id_le hidAux 7 _
    _ = G^[9] y := (Function.iterate_add_apply G 7 2 y).symm
    _ ≤ G' y := hS.2 y
/-- 估计 5 * k * (d + 1) * (y + k) + 2 的上界。 -/ private theorem cardLePow {d k y : ℕ} (hd : d ≤ y) (hk : 0 < k) :
    5 * k * (d + 1) * (y + k) + 2 ≤ (k + 2) ^ (2 * y + 3) := by
  have hA : y + 1 ≤ (k + 2) ^ y :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) y)
  have e : (k + 2) ^ (2 * y + 3) = (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hyk : y + k ≤ (y + 1) * (k + 1) := by nlinarith
  have hsq : 1 ≤ (y + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hk3 : 5 * k * (k + 1) + 2 ≤ (k + 2) ^ 3 := by
    have e3A : (k + 2) ^ 3 = k ^ 3 + 6 * (k * k) + 12 * k + 8 := by ring
    rw [e3A]
    nlinarith [Nat.zero_le (k ^ 3)]
  calc 5 * k * (d + 1) * (y + k) + 2 ≤ 5 * k * (y + 1) * ((y + 1) * (k + 1)) + 2 := by
        gcongr
    _ ≤ (5 * k * (k + 1) + 2) * (y + 1) ^ 2 := by nlinarith
    _ ≤ (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by gcongr
    _ = (k + 2) ^ (2 * y + 3) := e.symm
/-- 以 (k + 2) ^ G' y 作为左端的上界。 -/ private theorem finrankBound_8 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatIsSymmCases a G G') {d k y : ℕ} (hd : d ≤ y)
    (hk : 0 < k) : (5 * k * (d + 1) * (y + k) + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := by
  have h1 : (5 * k * (d + 1) * (y + k) + 2) ^ G y ≤ (k + 2) ^ ((2 * y + 3) * G y) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (cardLePow hd hk) _
  have h2 : (k + 2) ^ ((2 * y + 3) * G y) + 1 ≤ (k + 2) ^ ((2 * y + 3) * G y + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow ((2 * y + 3) * G y) (k + 2) (by omega)
    nlinarith
  exact (Nat.add_le_add_right h1 1).trans
    (h2.trans (Nat.pow_le_pow_right (by omega) (logBound_6 hS y)))
/-- 证明条件 ExplicitInequalitiesEffectiveForm_2。 -/ theorem hcalcCard_3 : ExplicitInequalitiesEffectiveForm_2 := by
  intro a G G' hS hcalc d ι κ _ _ n s k hn hk
  set y := d + card ι + card κ + n + s with cardAux_146
  set b := y + k with hcposAux_3
  set c := 5 * k * (d + 1) with submodAux_696
  have hc : 0 < c := by positivity
  have hkbAux : k ≤ b := by omega
  have hcb : ∀ x, x ≤ b → x ≤ c * b := fun x hx => hx.trans (Nat.le_mul_of_pos_left b hc)
  have hKBound : k ≤ c * b := hcb k hkbAux
  have hC := hcalc d ι κ n s y (c * b) le_rfl (hcb _ (by omega)) hn
  have hT : (c * b + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := finrankBound_8 hS (by omega) hk
  set Q : ℝ := (((c * b + 2) ^ G y : ℕ) : ℝ) with hcposAux_4
  have hAevalGtElim : 0 ≤ Q := Nat.cast_nonneg _
  have hQ : 0 < Q + 1 := by positivity
  refine ⟨1 / (Q + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul, hcposAux_4]
    exact_mod_cast hT
  intro F _ _ hd J z r u g τ γ M hOneLeLogDiscr hz hr hg hM hMJ
  have scale : ∀ x : ℝ, x ≤ 1 / (Q + 1) * J → (Q + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  have hD1 := oneBound_5 F
  have hValEqValLeOneIff := scale _ hOneLeLogDiscr
  have hJ1 : Q + 1 ≤ J := by nlinarith
  have hJ0Aux : 0 < J := by linarith
  have hk1Aux : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 5 * k * (d + 1) := by rw [submodAux_696]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hJJ : J ≤ c * J := by nlinarith
  have hbkAux : (k : ℝ) ≤ b := by exact_mod_cast hkbAux
  have hMulDistinct_2 : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  obtain ⟨p, hp, σ, hPDvdM, hkp, hnorm, hG⟩ :=
    hC F hd (c * J) z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (by linarith)
    (by
      have : Q * logDiscr F ≤ (Q + 1) * logDiscr F := by nlinarith
      have e : logDiscr F = 1 + Real.log |(discr F : ℝ)| := rfl
      rw [← e]
      linarith)
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨((hr i).1).trans hKBound, fun a => ?_, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 := valueNonneg_7 ((r i).coeff a)
      have h2 : Q * varLocalHeight ((r i).coeff a) ≤ J := by nlinarith
      exact h2.trans hJJ)
    (fun j hj => by
      obtain ⟨hg1, hValueNonneg_24, hγ⟩ := hg j hj
      have hn1 : intHt (Algebra.norm ℤ (z (u j))) ≤ d * varLocalHeight (z (u j)) := by
        have := normLeFinrank (z (u j))
        rwa [hd] at this
      have hz1Aux : varLocalHeight (z (u j)) ≤ k * J := by
        nlinarith [(hz (u j)).1, (hz (u j)).2]
      refine ⟨hg1.trans hKBound, ?_, div_nonneg hValueNonneg_24 hcpos.le, ?_⟩
      · rw [hcR]
        nlinarith [mul_le_mul_of_nonneg_left hz1Aux hd0Aux]
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (intHt (Algebra.norm ℤ (z (u j))) / (c * J)) =
            (g j * (intHt (Algebra.norm ℤ (z (u j))) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [hMulDistinct_2]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hbkAux hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [hMulDistinct_2]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) hJJ hJ0Aux.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, hPDvdM, lt_of_le_of_lt hKBound hkp, hnorm, fun Q hQ' =>
    hG Q (Arithmetic.submoduleMatrix.Core.nullBound_2 p _ n hKBound hcpos _ _ γ _ s hQ')⟩
end Arithmetic.V.SubIffFam
end
end

/- P.M74552 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField
open Arithmetic.modularCard (varLocalHeight)
open Arithmetic.V.DegreeOneTransfer (specialize)
open Arithmetic.V.EffectiveForm (BddDegA)
open Arithmetic.V.EffectiveForm.MatFld (MvPolyBddDegreeCond_2)
section Monomial
variable {γ α : Type}
/-- 给出 specialize c (X i ^ e * p) 的等价表达式。 -/ private lemma specializeVariablePowerMul {R : Type} [CommRing R] (c : γ → R) (i : γ ⊕ α) (e : ℕ)
    (p : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (X i ^ e * p) = Sum.elim (fun j => C (c j)) X i ^ e * specialize c p := by
  simp [specialize]
/-- 给出 specialize c (∑ i ∈ s, p i) 的等价表达式。 -/ private lemma sumEq_136 {R ι : Type} [CommRing R] (c : γ → R) (s : Finset ι)
    (p : ι → MvPolynomial (γ ⊕ α) ℤ) : specialize c (∑ i ∈ s, p i) = ∑ i ∈ s, specialize c (p i) :=
  map_sum _ _ _
/-- 以 s.degree 作为总次数的上界。 -/ private lemma specializedMonomialTotalDegree {R : Type} [CommRing R] (c : γ → R)
    (s : γ ⊕ α →₀ ℕ) (k : ℤ) : (specialize c (monomial s k)).totalDegree ≤ s.degree := by
  induction s using Finsupp.induction with
  | zero =>
    rw [monomial_zero', specialize, aeval_C, MvPolynomial.algebraMap_apply, totalDegree_C]
    exact Nat.zero_le _
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, specializeVariablePowerMul, map_add, Finsupp.degree_single]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, totalDegree_C]
      exact Nat.zero_le _
    · rw [Sum.elim_inr, X_pow_eq_monomial]
      exact (totalDegree_monomial_le _ _).trans (by simp)
variable {F : Type} [Field F] [NumberField F]
/-- 以 |(k : ℝ)| * H ^ s.degree 作为系数的上界。 -/ private lemma houseLeDegree_2 (c : γ → 𝓞 F) {H : ℝ} (hH : 1 ≤ H)
    (hc : ∀ j, house (c j : F) ≤ H) (s : γ ⊕ α →₀ ℕ) (k : ℤ) (a : α →₀ ℕ) :
    house ((specialize c (monomial s k)).coeff a : F) ≤ |(k : ℝ)| * H ^ s.degree := by
  classical
  induction s using Finsupp.induction generalizing a with
  | zero =>
    rw [monomial_zero', specialize, aeval_C, MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · simp
    · simp [house]
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, specializeVariablePowerMul, map_add, Finsupp.degree_single, pow_add]
    have hk : 0 ≤ |(k : ℝ)| * H ^ s.degree := by positivity
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, coeff_C_mul]
      push_cast
      calc _ ≤ house (c j : F) ^ e * house ((specialize c (monomial s k)).coeff a : F) :=
            (house_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (house_pow _ _).le (house_nonneg _))
        _ ≤ H ^ e * (|(k : ℝ)| * H ^ s.degree) :=
            mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (hc j) e) (ih a) (house_nonneg _)
              (by positivity)
        _ = _ := by ring
    · rw [Sum.elim_inr, X_pow_eq_monomial, coeff_monomial_mul']
      have hHe : 1 ≤ H ^ e := one_le_pow₀ hH
      split_ifs
      · rw [one_mul]
        nlinarith [ih (a - Finsupp.single l e)]
      · simpa [house] using by positivity
/-- 以 |(k : ℝ)| * H ^ s.degree 作为左端的上界。 -/ private lemma houseLeDegree (c : γ → 𝓞 F) (x : α → 𝓞 F) {H : ℝ}
    (hvAux : ∀ i, house ((Sum.elim c x i : 𝓞 F) : F) ≤ H) (s : γ ⊕ α →₀ ℕ) (k : ℤ) :
    house (Arithmetic.V.derivationAux_2 c x (monomial s k) : F) ≤ |(k : ℝ)| * H ^ s.degree := by
  induction s using Finsupp.induction with
  | zero => simp [Arithmetic.V.derivationAux_2]
  | single_add i e s _ _ ih =>
    have hX : Arithmetic.V.derivationAux_2 c x (X i) = Sum.elim c x i := by simp [Arithmetic.V.derivationAux_2]
    rw [monomial_single_add, map_mul, map_pow, hX, map_add, Finsupp.degree_single, pow_add]
    push_cast
    calc _ ≤ house ((Sum.elim c x i : 𝓞 F) : F) ^ e *
          house (Arithmetic.V.derivationAux_2 c x (monomial s k) : F) :=
          (house_mul_le _ _).trans (mul_le_mul_of_nonneg_right (house_pow _ _).le (house_nonneg _))
      _ ≤ H ^ e * (|(k : ℝ)| * H ^ s.degree) :=
          mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (hvAux i) e) ih (house_nonneg _)
            (pow_nonneg ((house_nonneg _).trans (hvAux i)) e)
      _ = _ := by ring
end Monomial
/-- 证明 ∑ s ∈ f.support, t s ≤ 2 ^ g * H ^ g。 -/ private lemma supportLePow {σ : Type} {f : MvPolynomial σ ℤ} {g : ℕ} (hf : BddDegA g f)
    {H : ℝ} (hH : 1 ≤ H) (t : (σ →₀ ℕ) → ℝ)
    (ht : ∀ s ∈ f.support, t s ≤ |(f.coeff s : ℝ)| * H ^ s.degree) :
    ∑ s ∈ f.support, t s ≤ 2 ^ g * H ^ g := by
  calc ∑ s ∈ f.support, t s ≤ ∑ s ∈ f.support, |(f.coeff s : ℝ)| * H ^ g :=
        Finset.sum_le_sum fun s hs => (ht s hs).trans <| mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hH ((le_totalDegree hs).trans hf.1)) (abs_nonneg _)
    _ = ((∑ s ∈ f.support, (f.coeff s).natAbs : ℕ) : ℝ) * H ^ g := by
        rw [← Finset.sum_mul]
        push_cast
        simp [Nat.cast_natAbs]
    _ ≤ 2 ^ g * H ^ g := by
        gcongr
        exact_mod_cast hf.2
variable {F : Type} [Field F] [NumberField F]
/-- 证明 house (y : F) ≤ Real.exp L。 -/ private lemma houseLeExp_3 {y : 𝓞 F} {L : ℝ} (h : varLocalHeight y ≤ L) :
    house (y : F) ≤ Real.exp L := by
  have hpos : 0 < max 1 (house (y : F)) := lt_max_of_lt_left one_pos
  calc house (y : F) ≤ max 1 (house (y : F)) := le_max_right _ _
    _ = Real.exp (varLocalHeight y) := (Real.exp_log hpos).symm
    _ ≤ Real.exp L := Real.exp_le_exp.mpr h
/-- 证明 2 * g ≤ G' g。 -/ private lemma mulBoundAux_117 {a : ℕ} {G G' : ℕ → ℕ} (hGG' : MatIsSymmCases a G G') (g : ℕ) :
    2 * g ≤ G' g := by
  have hcastAux : ∀ b, (b + 2) ^ 2 ≤ G b := fun b =>
    (Nat.pow_le_pow_left (by omega) 2).trans ((Nat.pow_le_pow_right (by omega)
      (by nlinarith [Nat.zero_le a] : 2 ≤ (a + 10) ^ 2)).trans (hGG'.1.2 b))
  have hlt : ∀ b, b ≤ G b := fun b => (by nlinarith : b ≤ (b + 2) ^ 2).trans (hcastAux b)
  have hidAux : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans (hlt _)
  calc 2 * g ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ G g := hcastAux g
    _ ≤ G (G^[8] g) := hGG'.1.1 (hidAux 8 g)
    _ = G^[9] g := (Function.iterate_succ_apply' G 8 g).symm
    _ ≤ G' g := hGG'.2 g
/-- 证明 varLocalHeight y ≤ G' g * L。 -/ private lemma logBound_21 {a : ℕ} {G G' : ℕ → ℕ} (hGG' : MatIsSymmCases a G G') {g : ℕ} {L : ℝ}
    (hL : 1 ≤ L)
    {y : 𝓞 F} (h : house (y : F) ≤ 2 ^ g * Real.exp L ^ g) : varLocalHeight y ≤ G' g * L := by
  have hB : 1 ≤ (2 : ℝ) ^ g * Real.exp L ^ g :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
      (one_le_pow₀ (Real.one_le_exp (by linarith)))
  have diffExp : Real.log ((2 : ℝ) ^ g * Real.exp L ^ g) = g * Real.log 2 + g * L := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) two_pos
    linarith
  have hG : (2 * g : ℝ) ≤ G' g := by exact_mod_cast mulBoundAux_117 hGG' g
  calc varLocalHeight y ≤ Real.log ((2 : ℝ) ^ g * Real.exp L ^ g) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)
    _ = g * Real.log 2 + g * L := diffExp
    _ ≤ 2 * g * L := by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    _ ≤ G' g * L := mul_le_mul_of_nonneg_right hG (by linarith)
/-- 证明在放宽增长界后成立的估计。 -/ theorem HeightResidueShortCoversData.hGGAsSum : IntermediateFieldSubmodMatrixData MvPolyBddDegreeCond_2 := by
  classical
  intro a G G' hGG' γ α f g hf
  refine ⟨fun R _ c => ?_, fun F _ _ c L hL hc => ?_⟩
  · rw [f.as_sum, sumEq_136]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    exact (specializedMonomialTotalDegree c s _).trans ((le_totalDegree hs).trans hf.1)
  have hH : 1 ≤ Real.exp L := Real.one_le_exp (by linarith)
  refine ⟨fun a => logBound_21 hGG' hL ?_, fun x hx => logBound_21 hGG' hL ?_⟩
  · rw [f.as_sum, sumEq_136, coeff_sum]
    push_cast
    exact (house_sum_le_sum_house _ _).trans (supportLePow hf hH _ fun s _ =>
      houseLeDegree_2 c hH (fun j => houseLeExp_3 (hc j)) s _ a)
  · rw [f.as_sum, map_sum]
    push_cast
    have hvAux : ∀ i, house ((Sum.elim c x i : 𝓞 F) : F) ≤ Real.exp L := fun i =>
      houseLeExp_3 (by cases i <;> simp [hc, hx])
    exact (house_sum_le_sum_house _ _).trans (supportLePow hf hH _ fun s _ =>
      houseLeDegree c x hvAux s _)
end Arithmetic.V.SubIffFam
end
end

/- P.M94383 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.V.DegreeOneTransfer
open Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveForm.MatFld
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Fintype (card)
/-- 证明 (x + 2) ^ 4 ≤ G x。 -/ private theorem MonotoneCond.powLeExp_8 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (x : ℕ) :
    (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))
/-- 证明 4 * x ≤ G x。 -/ private theorem MonotoneCond.mulBoundAux_26 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := hG.powLeExp_8 x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega
/-- 证明 P 满足规模界 g'。 -/ private theorem boundedDegree {ι : Type} {P : MvPolynomial ι ℤ} {g g' : ℕ} (h : BddDegA g P)
    (hg : g ≤ g') : BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩
/-- 证明给定的数量界。 -/ private theorem submodDepBound {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type}
    {k k' : ℕ} (h : k ≤ k') :
    smDep p (fun _ : ν => n) K 1 (k : ℝ) ≤ smDep p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  depIffSupp.2 fun b hb => (depIffSupp.1 hQ b hb).trans (Nat.cast_le.2 h)
/-- 证明 sm15 p K n k r ≤ sm15 p K n k' r。 -/ private theorem unfoldSubmodLe {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}
    {k k' : ℕ} (r : Pt p κ (psIdl K fun _ : ι => n)) (h : k ≤ k') :
    sm15 p K n k r ≤ sm15 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (submodDepBound h))
/-- 证明条件 SubmodDenCond。 -/ private theorem denNum_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α}
    {u : α} {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ}
    (h : SubmodDenCond p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    SubmodDenCond p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, hH0, hLogHeightEqLogHeightNonneg, hH⟩ := h
  refine ⟨𝒳, h1.trans (submodDepBound hk), h2, fun Q hQ => ?_, H, hH0, hLogHeightEqLogHeightNonneg,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (unfoldSubmodLe _ hk) _) (submodDepBound hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, submodDepBound hk hB,
    SetLike.le_def.1 (mul_le_mul' (unfoldSubmodLe _ hk) (submodDepBound hk)) hB'⟩
/-- 证明条件 NumFieldDenMvPolyCofData。 -/ private theorem denNum_8 {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : ℤ}
    (h : NumFieldDenMvPolyCofData den num k ρ J c z τ M) (hk : k ≤ k') (hJA : 0 ≤ J) :
    NumFieldDenMvPolyCofData den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  denNeZero := h.denNeZero
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hJA)⟩
/-- 证明 1 ≤ logDiscr F。 -/ private theorem oneLeLogDiscr_3 (F : Type) [Field F] [NumberField F] : 1 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  simp only [Arithmetic.modularCard.logDiscr]
  linarith
/-- 证明条件 EffectiveFormExplicitInequalities。 -/ theorem hstepNumBound : EffectiveFormExplicitInequalities := by
  intro a G G' hstepA numBoundAux bound filter2 γ α β σ _ _ _ _ den num e u n k d κ g Q r hσ hn hk hg
    hden hnum hr
  classical
  have hG := hstepA.1
  have hmono := hG.1
  have hNdImpl := (bound γ α den g hden).1
  have hNl := fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, hkill⟩ := numBoundAux n g hn
  set A : ℕ := k * (d * k * t + 1) with hA
  obtain ⟨E, k', naturalAux_42, hk'⟩ := hkill k κ A
  set valLtIsAlg : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + d + A + A + κ + E + card γ + card α + card β + card σ ≤ valLtIsAlg := by
    omega
  obtain ⟨ρ, hρ, hmainA⟩ := filter2 γ α β σ den num e u n (max k k') d A A κ E valLtIsAlg Q r hσ hn hsize
    (boundedDegree hden (by omega)) (fun l => boundedDegree (hnum l) (by omega)) hr
  have hg1 : 2 * g ≤ G g := by have := hG.mulBoundAux_26 g; omega
  have ht2Aux : t ≤ G (G g) := ht.trans (hmono (by omega))
  have hg2 : g ≤ G (G g) := by
    have h1 := hG.mulBoundAux_26 g
    have h2 := hG.mulBoundAux_26 (G g)
    omega
  have hA3 : A ≤ G (G (G g)) := by
    refine le_trans ?_ (hG.powLeExp_8 _)
    have hk2Aux : k ≤ G (G g) := by omega
    have hd2Impl : d ≤ G (G g) := by omega
    have h1 : d * k * t ≤ G (G g) * G (G g) * G (G g) :=
      Nat.mul_le_mul (Nat.mul_le_mul hd2Impl hk2Aux) ht2Aux
    have h2 : A ≤ G (G g) * (G (G g) * G (G g) * G (G g) + 1) :=
      Nat.mul_le_mul hk2Aux (by omega)
    refine h2.trans ?_
    set y := G (G g)
    nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]
  have hg3 : g ≤ G (G (G g)) := hg2.trans (by have := hG.mulBoundAux_26 (G (G g)); omega)
  have hAddEqHmono : E + k' ≤ G (G (G (G (G g)))) := by
    refine naturalAux_42.trans (hmono ?_)
    have := hG.mulBoundAux_26 (G (G (G g)))
    omega
  have hPosOfMulPosRight : valLtIsAlg ≤ G (G (G (G (G (G g))))) := by
    have h4 := hG.mulBoundAux_26 (G (G (G g)))
    have h5 := hG.mulBoundAux_26 (G (G (G (G g))))
    have h6Aux := hG.mulBoundAux_26 (G (G (G (G (G g)))))
    omega
  have coefficientNormAux_5 : G valLtIsAlg ≤ G' g := by
    refine (hmono hPosOfMulPosRight).trans ?_
    refine le_trans ?_ (hstepA.2 g)
    have h8Aux := hG.mulBoundAux_26 (G (G (G (G (G (G (G g)))))))
    have h7 := hG.mulBoundAux_26 (G (G (G (G (G (G g))))))
    have h9Aux := hG.mulBoundAux_26 (G (G (G (G (G (G (G (G g))))))))
    have intermediateFieldIndepConditionMap : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [intermediateFieldIndepConditionMap]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G valLtIsAlg := by positivity
  have kAux : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) coefficientNormAux_5) kAux.le), ?_⟩
  intro F _ _ hd J γ' c z τ M hP hγ hnorm hfam
  have hJA : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((oneLeLogDiscr_3 F).trans hP.discr)) kAux.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (Real.log_nonneg (le_max_left _ _)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have hk0Aux : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine hmainA F hd J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (denNum_8 hP (le_max_left _ _) hJA.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (A : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp hPDvdM s hProdEqDerivation
    exact denNum_2 (hk' p (ResGeo.PFC p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (hNdImpl _ _) (fun l => hNl l _ _) hProdEqDerivation
      hτ (hfam p (lt_of_le_of_lt (le_max_left _ _) hp) hPDvdM s)) (le_max_right _ _)
end Arithmetic.V.SubIffFam
end
end

end

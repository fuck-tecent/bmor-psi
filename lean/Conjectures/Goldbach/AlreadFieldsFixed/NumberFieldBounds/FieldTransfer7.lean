import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.BinaryForms5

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

/-! 逐层提升数域上的相依关系，以坐标和系数的大小控制高度转移的误差。 -/

/- P.M60544 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

open NumberField Module

private theorem powEq_110 {J : ℝ} (hJA : 0 ≤ J) (k : ℕ) :
    J ^ ((k : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hJA]
  congr 1
  ring

private theorem indicatorEqBound_3 (F : Type) [Field F] [NumberField F] (Ω : ValEqElimCond F) :
    Ω.r ≤ indicator2 F := by
  have h1 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Ω.r ≤ 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by
    calc 2 ^ Ω.r ≤ 4 * finrank ℚ F := Ω.card
      _ ≤ 4 * 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.mul_le_mul_left 4 h1
      _ = 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
/-- 分情况证明条件 ArithAllDegreesFormCond_21。 -/
theorem hQPowLePowLeft : ArithAllDegreesFormCond_21 := by
  intro A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨hc₀, -, -, hlam, -, isLtAux_6, hMaxBound_2, hη⟩ := h.above.eq
  have hb : 20 ≤ b := h.facBd.hBBd2
  have subIff_4 : 11 * (n : ℝ) + 20 ≤ t := h.facBd.hPowBd14.2.1
  have hLog12 : (20 : ℝ) ≤ t := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have ht1Aux : (1 : ℝ) ≤ t := by linarith
  have hByEq_5 : (20 : ℝ) ≤ J := h.facBd.hJBound
  have hJ0Aux : (0 : ℝ) < J := by linarith
  have hp : t ^ (10 * (b + 30)) ≤ J := h.facBd.hPowLeJ_3
  have hLamEq_12 : (S.lam : ℝ) = (S₀.lam : ℝ) := by rw [hlam]
  have hl1Aux : t ^ b ≤ (S.lam : ℝ) := by rw [hLamEq_12, h.num.lam]; exact Nat.le_ceil _
  have hl2Aux : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by
      rw [hLamEq_12, h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have hm : t ^ b * 2 ≤ t ^ b * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : t ^ (b + 1) = t ^ b * t := pow_succ t b
    nlinarith [one_le_pow₀ (n := b) ht1Aux]
  set c : ℝ := J ^ (1 / 20 : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hpowA (k : ℕ) (e : ℝ) (he : e = (k : ℝ) / 20) : J ^ e = c ^ k := by
    rw [he, powEq_110 hJ0Aux.le]
  have hJcAux : J = c ^ 20 := by
    rw [← hpowA 20 1 (by norm_num), Real.rpow_one]
  have hx : t ^ (b + 30) ≤ c ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (c ^ 2) ^ 10 :=
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ J := hp
        _ = (c ^ 2) ^ 10 := by rw [hJcAux]; ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  have hc2Aux : 4000 ≤ c ^ 2 := by
    have h3 : (20 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) hLog12 3
    have h4 : t ^ 3 ≤ t ^ (b + 30) := pow_le_pow_right₀ ht1Aux (by omega)
    linarith
  have hc1 : 2 ≤ c := by nlinarith
  have hPowEqBy_106 : (S.ratFuncSubmodule : ℝ) ≤ c ^ 5 := by
    rw [isLtAux_6, h.num.ratFuncSubmodule, ← hpowA 5 (1 / 4) (by norm_num)]
    exact Nat.floor_le (by positivity)
  have hPowEqBy_128 : c ^ 4 ≤ (S.ratFuncSubmodule : ℝ) := by
    have hf := Nat.lt_floor_add_one (c ^ 5)
    rw [← hpowA 5 (1 / 4) (by norm_num), ← h.num.ratFuncSubmodule, ← isLtAux_6, hpowA 5 (1 / 4) (by norm_num)] at hf
    have h4 : 1 ≤ c ^ 4 := one_le_pow₀ (by linarith)
    have e : c ^ 5 = c ^ 4 * c := pow_succ c 4
    nlinarith
  have hmgAux : S.lamBinEnt ≤ c ^ 12 := by
    have hsq : (S.ratFuncSubmodule : ℝ) ^ 2 ≤ (c ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) hPowEqBy_106 2
    have e : c ^ 12 = (c ^ 5) ^ 2 * c ^ 2 := by ring
    rw [SubRead.lamBinEnt, hc₀, e]
    nlinarith [mul_le_mul_of_nonneg_left hc2Aux (by positivity : (0 : ℝ) ≤ (c ^ 5) ^ 2)]
  have hLeTransEq_16 : 0 ≤ S.lamBinEnt := by rw [SubRead.lamBinEnt, hc₀]; positivity
  have hPowEqBy_140 : S.lamBinEnt ≤ J ^ 3 := by
    rw [hJcAux, ← pow_mul]
    exact hmgAux.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hByEq_26 : (S.ratFuncSubmodule : ℝ) ≤ J := by
    rw [hJcAux]; exact hPowEqBy_106.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hn : 0 < n := h.par.hLe_4.2.1
  have hcountA (r : ℕ) (hr : r ≤ 40 * n * indicator2 A.F) : Q ^ 100 * V * (r + 1) ≤ U := by
    have h1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow n (p + 1) (Nat.succ_pos p)
    have h2 : r + 1 ≤ (r + 1) ^ n := Nat.le_self_pow hn.ne' _
    calc Q ^ 100 * V * (r + 1) = Q ^ 100 * V * (1 * (r + 1)) := by ring
      _ ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ ≤ U := h.par.count r hr
  have hQV : 1 ≤ Q ^ 100 * V :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (by have := h.par.hLe_4.1; omega))
      (by have := h.par.hLe_4.2.2.2.1; omega))
  refine ⟨(pow_le_pow_right₀ ht1Aux hb).trans hl1Aux, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    subIff_4⟩
  ·
    rw [hpowA 2 (1 / 10) (by norm_num)]
    have hm : (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 :=
      mul_le_mul_of_nonneg_right hl2Aux (by positivity)
    have e : t ^ (b + 1) * t ^ 29 = t ^ (b + 30) := by ring
    linarith
  ·
    have hle : J ≤ Real.exp t :=
      calc J = Real.exp (Real.log J) := (Real.exp_log hJ0Aux).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 h.facBd.logBd7
    rw [Real.exp_neg]
    exact inv_anti₀ hJ0Aux hle
  ·
    simpa using hcountA 0 (Nat.zero_le _)
  ·
    calc G.r + 1 ≤ Q ^ 100 * V * (G.r + 1) := Nat.le_mul_of_pos_left _ hQV
      _ ≤ U := hcountA G.r G.r_le
  ·
    exact (indicatorEqBound_3 A.F Ω).trans h.par.degree.1
  ·
    rw [hpowA 12 (3 / 5) (by norm_num)]
    exact hmgAux
  ·
    rw [SubRead.lamBinEntropy_2, hMaxBound_2, hη, h.num.TrdegOverCondition, h.num.η]
    positivity
  ·
    rw [SubRead.lamBinEntropy_2, hMaxBound_2, hη, h.num.TrdegOverCondition, h.num.η, inv_pow, div_inv_eq_mul]
    have e : 24 * J ^ 5 = 12 * (J ^ 3 + J ^ 3) * J ^ 2 := by ring
    rw [e]
    gcongr
  ·
    rw [SubRead.algIndepEqZero, hη, h.num.η]
    have addBd7 : 8 * t ^ 2 ≤ J := by
      have h3 : t ^ 3 ≤ J := (pow_le_pow_right₀ ht1Aux (by omega)).trans hp
      have e : t ^ 3 = t ^ 2 * t := pow_succ t 2
      nlinarith [mul_le_mul_of_nonneg_left hLog12 (by positivity : (0 : ℝ) ≤ t ^ 2)]
    have h' : 8 * (S.ratFuncSubmodule : ℝ) * J⁻¹ ^ 2 ≤ (1 / t) ^ 2 :=
      calc 8 * (S.ratFuncSubmodule : ℝ) * J⁻¹ ^ 2 ≤ 8 * J * J⁻¹ ^ 2 := by gcongr
        _ = 8 / J := by field_simp
        _ ≤ (1 / t) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ hJ0Aux (by positivity)]
          linarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / t)]
    exact Real.sqrt_le_sqrt h'
  ·
    have h1 := h.above.card
    have h2 := h.num.card
    have h3 : logRootDiscr A.F ≤ J := by
      obtain ⟨hdiff, hfl, hsum⟩ := h.par.size.2
      have hToBlocksEqSym : 0 ≤ indicatorEq_3 A.F n := by unfold indicatorEq_3; positivity
      have hQ : (1 : ℝ) ≤ (Q : ℝ) ^ 100 :=
        one_le_pow₀ (by exact_mod_cast (by have := h.par.hLe_4.1; omega : 1 ≤ Q))
      by_cases hs : 0 ≤ logAux_4 A.F + logFinrank_2 A.F + indicatorEq_3 A.F n
      · nlinarith
      · linarith
    have hPowEqLeSelfPow_3 : J ≤ J ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
    have e : J ^ 9 = J ^ 8 * J := pow_succ J 8
    nlinarith [mul_le_mul_of_nonneg_left hByEq_5 (by positivity : (0 : ℝ) ≤ J ^ 8)]
  ·
    rw [hpowA 4 (1 / 5) (by norm_num)]
    exact hPowEqBy_128
  ·
    rw [hpowA 5 (1 / 4) (by norm_num)]
    exact hPowEqBy_106

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

section

open NumberField

namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

private theorem valueNonneg_153 (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

/-- 给出 100 * n ^ 2 * (6 * n * a + 1) * b 的上界。 -/
private theorem finsuppLeCard {n Q V a b : ℕ} (hn : 0 < n) (hNLeQ : n ≤ Q) (hQ : 100 ≤ Q) (hV : 1 ≤ V)
    (ha : 1 ≤ a) : 100 * n ^ 2 * (6 * n * a + 1) * b ≤ Q ^ 100 * V * (a * b) := by
  have h1 : n ^ 2 ≤ n ^ 3 * a := by
    calc n ^ 2 = n ^ 2 * 1 * 1 := by ring
      _ ≤ n ^ 2 * n * a := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) ha
      _ = n ^ 3 * a := by ring
  have h2 : 700 * n ^ 3 ≤ Q ^ 100 * V := by
    calc 700 * n ^ 3 ≤ Q ^ 2 * Q ^ 3 := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left hNLeQ 3)
      _ = Q ^ 5 := by ring
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  calc 100 * n ^ 2 * (6 * n * a + 1) * b ≤ 700 * n ^ 3 * a * b := by
        apply Nat.mul_le_mul_right
        nlinarith
    _ ≤ Q ^ 100 * V * a * b := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_right _ h2
    _ = Q ^ 100 * V * (a * b) := by ring

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
/-- 利用单调性证明条件 CardCondCond_8。 -/
theorem hcountPar : CardCondCond_8 := by
  intro logNonneg_4 finrankAux_26 baseAux_25 hInt A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨-, -, -, ⟨hLogNonneg_6, hrUImpl, -⟩, -⟩ := logNonneg_4 h
  obtain ⟨⟨hQ, hn, hNLeQ, hV, htU⟩, ⟨-, hpU, -⟩, hcountA, -, ⟨hH, hds, hFLNePoly, hJX⟩, ⟨-, htJ, -⟩⟩ := h.par
  have hc := hcountA G.r G.r_le
  have hcnt : 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n ≤ U :=
    (finsuppLeCard hn hNLeQ hQ (by omega) (Nat.one_le_pow _ _ (Nat.succ_pos p))).trans hc
  have hc₀ : 6 * n * (p + 1) ^ n ≤ U := by
    refine le_trans ?_ hcnt
    calc 6 * n * (p + 1) ^ n ≤ 6 * n * (p + 1) ^ n + 1 := Nat.le_succ _
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n :=
        Nat.le_mul_of_pos_right _ (by positivity)
  have extAux : (1 : ℝ) ≤ U := by
    have : 1 ≤ Q ^ 100 * V := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this.trans hLogNonneg_6
  have hSigma : (100 : ℝ) ≤ U := by
    have : 100 ≤ Q ^ 100 * V :=
      calc 100 ≤ Q := hQ
        _ ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) _
        _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast this.trans hLogNonneg_6
  have hPowEqPowLePowRight_76 : (U : ℝ) ^ 4 ≤ t := (pow_le_pow_right₀ extAux (by norm_num)).trans htU
  have hUt : (U : ℝ) ≤ t := (le_self_pow₀ extAux (by norm_num)).trans hPowEqPowLePowRight_76
  have ht : (100 : ℝ) ≤ t := hSigma.trans hUt
  have hK : 4 ≤ E.WidthExpThry.max5 n * 530 := by
    unfold E.WidthExpThry.max5
    omega
  have hPowEqPowLePowRight_64 : t ^ 4 ≤ J := (pow_le_pow_right₀ (by linarith) hK).trans htJ
  have hFLNeMonic : 0 ≤ logFinrank_2 A.F := (valueNonneg_153 A.F).trans hFLNePoly
  have hT0Aux : 0 ≤ indicatorEq_3 A.F n := by unfold indicatorEq_3; positivity
  have hQ1Aux : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hParEq : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have hJ0Aux : 0 ≤ J := (by positivity : (0 : ℝ) ≤ t ^ 4).trans hPowEqPowLePowRight_64
  have hMulEq_104 : 0 ≤ (V : ℝ) * J := by positivity
  refine ⟨⟨hH, hT0Aux, ?_, hds⟩, ⟨?_, hcnt⟩, baseAux_25 h _ ?_, fun i hi => ?_⟩
  ·
    have hPowEqLeTrans_12 : (n : ℝ) ^ 5 ≤ (Q : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hNLeQ) 5
    have hPowEqOneLePow_5 : 2 * (Q : ℝ) ^ 5 ≤ (Q : ℝ) ^ 100 := by
      have h1 : (Q : ℝ) ^ 5 * 2 ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := by
        gcongr
        calc (2 : ℝ) ≤ 100 := by norm_num
          _ ≤ (Q : ℝ) := by exact_mod_cast hQ
          _ ≤ (Q : ℝ) ^ 95 := le_self_pow₀ hQ1Aux (by norm_num)
      calc 2 * (Q : ℝ) ^ 5 = (Q : ℝ) ^ 5 * 2 := by ring
        _ ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := h1
        _ = (Q : ℝ) ^ 100 := by ring
    have hPowEqOneLePow_53 : (1 : ℝ) ≤ (Q : ℝ) ^ 5 := one_le_pow₀ hQ1Aux
    have hX : 0 ≤ logAux_4 A.F + logFinrank_2 A.F + indicatorEq_3 A.F n := by positivity
    have h1 : (n : ℝ) ^ 5 * logAux_4 A.F + logFinrank_2 A.F + 2 * indicatorEq_3 A.F n ≤
        2 * (Q : ℝ) ^ 5 * (logAux_4 A.F + logFinrank_2 A.F + indicatorEq_3 A.F n) := by
      nlinarith [mul_le_mul_of_nonneg_right hPowEqLeTrans_12 hds]
    have h2 : 2 * (Q : ℝ) ^ 5 * (logAux_4 A.F + logFinrank_2 A.F + indicatorEq_3 A.F n) ≤ J :=
      (mul_le_mul_of_nonneg_right hPowEqOneLePow_5 hX).trans hJX
    change 4 * ((n : ℝ) ^ 5 * logAux_4 A.F + logFinrank_2 A.F + 2 * indicatorEq_3 A.F n) ≤ (V : ℝ) * J
    nlinarith
  ·
    change 2 * 2 ^ G.r + 2 ≤ 2 ^ (U + 2)
    have h1 : 2 ^ (G.r + 1) ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) hrUImpl
    have h2 : 1 ≤ 2 ^ U := Nat.one_le_two_pow
    rw [pow_succ] at h1
    rw [pow_add]
    omega
  ·
    unfold insertRange
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  ·
    have hℓ := G.weight
    have hir : (i : ℝ) ≤ G.r := by exact_mod_cast hi
    have hrUImpl_2 : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast hrUImpl
    have hp : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hpU
    have hi0Aux : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have hMulEqMulLeMulOfNonnegLeft_2 : G.ℓ * i ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hir hℓ.1
    have ht2Aux : 0 ≤ t ^ 2 := by positivity
    have hti : t ^ 2 * i ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left (by linarith) ht2Aux
    have hptAux : (2 : ℝ) ^ p * (10 * t ^ 2) ≤ 80 * t ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right (hp.trans (by linarith : 8 * (U : ℝ) ^ 4 ≤ 8 * t)) ht2Aux]
    have addBd7 : 100 * t ^ 3 ≤ t ^ 4 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 3]
    have hVJ : 8 * J ≤ (V : ℝ) * J := mul_le_mul_of_nonneg_right hParEq hJ0Aux
    have hprodA : 0 ≤ (G.ℓ + 4 * t ^ 2) * i :=
      mul_nonneg (by linarith [hℓ.1]) hi0Aux
    refine hInt (expLogFinrank S V U J t) (finrankAux_26 h) p _ ?_ hc₀ ?_ ?_ fun z' hz' => baseAux_25 h z' ?_
    · change 2 ≤ 2 ^ (U + 2)
      have : 1 ≤ 2 ^ U := Nat.one_le_two_pow
      rw [pow_add]
      omega
    · change (2 : ℝ) ^ p * (10 * t ^ 2) ≤ (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i
      nlinarith
    · change (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i ≤ 2 * ((V : ℝ) * J)
      linarith
    · unfold insertRange
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), hz'⟩))

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField

private theorem sumBound_57 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    Ultralimits.eNNRealLeMetric n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold Ultralimits.eNNRealLeMetric
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

/-- 给出 ((W.filter fun P => P.1 ∈ B).card : ℝ) 的上界。 -/
private theorem filterLeCard_3 (sigma5 : NumFieldPrimesCond) {A : SmMask} (W : Finset A.PrA)
    (B : Finset Nat.Primes) : ((W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim := by
  classical
  have key : (W.filter fun P => P.1 ∈ B).card ≤ B.card * Module.finrank ℚ A.F := by
    have hmaps : ((W.filter fun P => P.1 ∈ B : Finset A.PrA) : Set A.PrA).MapsTo Sigma.fst B :=
      fun P hP => (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ q ∈ B, ((W.filter fun P => P.1 ∈ B).filter fun P => P.1 = q).card
        ≤ ∑ _q ∈ B, Module.finrank ℚ A.F := Finset.sum_le_sum fun q _ => ?_
      _ = B.card * Module.finrank ℚ A.F := by rw [Finset.sum_const, smul_eq_mul]
    have hinj : Function.Injective (Sigma.mk q : _ → A.PrA) := sigma_mk_injective
    refine le_trans (Finset.card_le_card (t := (W.preimage (Sigma.mk q)
      (hinj.injOn)).map ⟨Sigma.mk q, hinj⟩) ?_) ?_
    · rintro ⟨q', τ⟩ hx
      simp only [Finset.mem_filter] at hx
      obtain ⟨⟨hW, -⟩, rfl⟩ := hx
      exact Finset.mem_map_of_mem _ (Finset.mem_preimage.2 hW)
    · rw [Finset.card_map]
      exact (sigma5 A.F).1 q _
  unfold SmMask.dim
  exact_mod_cast key

/-- 给出 100 * Real.exp (-10 * t) 的上界。 -/
private theorem expLePow_11 {t J : ℝ} (hJA : 100 ≤ J) (hexpAux : Real.exp (-t) ≤ J⁻¹) :
    100 * Real.exp (-10 * t) ≤ J ^ (-1 / 3 : ℝ) := by
  have hIdealEqBy : 0 < J := by linarith
  have hInvNonnegEq_5 : 0 ≤ J⁻¹ := inv_nonneg.2 hIdealEqBy.le
  have hJi : J⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hJA
  have e1 : Real.exp (-10 * t) = Real.exp (-t) ^ 10 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (-t) ^ 10 ≤ J⁻¹ ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le hexpAux 10
  have e3A : 100 * J⁻¹ ^ 10 ≤ J⁻¹ :=
    calc 100 * J⁻¹ ^ 10 = 100 * (J⁻¹ * J⁻¹ ^ 9) := by ring
      _ ≤ 100 * (J⁻¹ * (1 / 100) ^ 9) := by gcongr
      _ ≤ J⁻¹ := by linarith
  have e4 : J⁻¹ ≤ J ^ (-1 / 3 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [e1]
  linarith

private theorem powBoundAux_120 {J : ℝ} (hJA : 4 ≤ J) : J ^ 5 ≤ J ^ (11 / 2 : ℝ) / 2 := by
  have hIdealEqBy : 0 < J := by linarith
  have hsJImpl : 2 ≤ √J := (Real.le_sqrt (by norm_num) hIdealEqBy.le).2 (by linarith)
  have e : J ^ (11 / 2 : ℝ) = J ^ 5 * √J := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hIdealEqBy]
    congr 1
    norm_num
  rw [e]
  nlinarith [pow_pos hIdealEqBy 5]

/-- 给出 4 / t ^ 3 + 2 / t ^ 4 + √(2 * n) / t ^ 2 的上界。 -/
private theorem numNonneg {t U n : ℝ} (hU : 100 ≤ U) (hMulLeU_2 : 10 * n ≤ U) (hUt : U ^ 60 ≤ t) :
    4 / t ^ 3 + 2 / t ^ 4 + √(2 * n) / t ^ 2 ≤ 1 / (2 * U ^ 5) := by
  have hInfinitePlaceEq_2 : 0 < U := by linarith
  have extAux : 1 ≤ U := by linarith
  have ht1Aux : 1 ≤ t := (one_le_pow₀ extAux).trans hUt
  have htposA : 0 < t := by linarith
  have hsq : √(2 * n) ≤ U :=
    Real.sqrt_le_iff.2
      ⟨hInfinitePlaceEq_2.le, (show 2 * n ≤ U by linarith).trans (le_self_pow₀ extAux (by norm_num))⟩
  have e1 : 4 / t ^ 3 ≤ 4 / t :=
    div_le_div_of_nonneg_left (by norm_num) htposA (le_self_pow₀ ht1Aux (by norm_num))
  have e2 : 2 / t ^ 4 ≤ 2 / t :=
    div_le_div_of_nonneg_left (by norm_num) htposA (le_self_pow₀ ht1Aux (by norm_num))
  have e3A : √(2 * n) / t ^ 2 ≤ U / t :=
    div_le_div₀ hInfinitePlaceEq_2.le hsq htposA (le_self_pow₀ ht1Aux (by norm_num))
  have hPowEqLeSelfPow_43 : (4 : ℝ) ≤ U ^ 54 := by linarith [le_self_pow₀ extAux (by norm_num : 54 ≠ 0)]
  have h5 : 0 < U ^ 5 := pow_pos hInfinitePlaceEq_2 5
  have f1 : (6 + U) * (2 * U ^ 5) ≤ 4 * U ^ 6 := by
    have e : U ^ 6 = U * U ^ 5 := by ring
    rw [e]
    nlinarith
  have f2 : 4 * U ^ 6 ≤ U ^ 60 :=
    calc 4 * U ^ 6 ≤ U ^ 54 * U ^ 6 := mul_le_mul_of_nonneg_right hPowEqLeSelfPow_43 (by positivity)
      _ = U ^ 60 := by ring
  have e4 : (6 + U) / t ≤ 1 / (2 * U ^ 5) := by
    rw [div_le_div_iff₀ htposA (by positivity)]
    linarith
  have e5 : 4 / t + 2 / t + U / t = (6 + U) / t := by ring
  linarith

/-- 给出 (1 + 3 / √t) * M + l ^ 2 * J / t ^ 13 的上界。 -/
private theorem exceptionalLeHt {t U n κ l J V z M : ℝ} (hU : 100 ≤ U) (hMulLeU_2 : 10 * n ≤ U) (hUt : U ≤ t)
    (hValueNonneg_22 : 0 ≤ κ) (hκ : κ ≤ 2 / 5 * l ^ 2) (hJA : 0 ≤ J) (hV : 1 ≤ V) (hz0Aux : 0 ≤ z)
    (hzUImpl : z ≤ V * J / U ^ 4) (hM : M ≤ n * κ * z) :
    (1 + 3 / √t) * M + l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 := by
  have hInfinitePlaceEq_2 : 0 < U := by linarith
  have ht1Aux : 1 ≤ t := by linarith
  have htposA : 0 < t := by linarith
  have hVJ : l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / t ^ 13 := by
    gcongr
    nlinarith
  suffices h : (1 + 3 / √t) * M + l ^ 2 * (V * J) / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 by linarith
  have hJA : 0 ≤ V * J := by positivity
  set X : ℝ := l ^ 2 * (V * J) with hX
  have hClBallMem : 0 ≤ X := by positivity
  have hY0Aux : 0 ≤ X / U ^ 3 := by positivity
  have hNNRealEqBy : 3 ≤ √t := (Real.le_sqrt (by norm_num) htposA.le).2 (by linarith)
  have hLogEq_29 : 0 ≤ 1 + 3 / √t := by positivity
  have hfac : 1 + 3 / √t ≤ 2 := by
    have : 3 / √t ≤ 1 := (div_le_one (by linarith)).2 hNNRealEqBy
    linarith
  have hCoefBound : n * κ * z ≤ 1 / 25 * (X / U ^ 3) :=
    calc n * κ * z ≤ (U / 10 * (2 / 5 * l ^ 2)) * (V * J / U ^ 4) :=
          mul_le_mul (mul_le_mul (by linarith) hκ hValueNonneg_22 (by positivity)) hzUImpl hz0Aux (by positivity)
      _ = 1 / 25 * (X / U ^ 3) := by rw [hX]; field_simp; ring
  have hLamEqZeroLe : 50 * U ^ 3 ≤ t ^ 13 :=
    calc 50 * U ^ 3 ≤ U * U ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = U ^ 4 := by ring
      _ ≤ t ^ 4 := pow_le_pow_left₀ hInfinitePlaceEq_2.le hUt 4
      _ ≤ t ^ 13 := pow_le_pow_right₀ ht1Aux (by norm_num)
  have hMonomEq_2 : X / t ^ 13 ≤ 1 / 50 * (X / U ^ 3) :=
    calc X / t ^ 13 ≤ X / (50 * U ^ 3) := div_le_div_of_nonneg_left hClBallMem (by positivity) hLamEqZeroLe
      _ = 1 / 50 * (X / U ^ 3) := by ring
  have h1 : (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_left (hM.trans hCoefBound) hLogEq_29
  have h2 : (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) ≤ 2 * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_right hfac (by positivity)
  linarith

/-- 利用外延性证明条件 ArithAllDegreesFormCond_51。 -/
theorem dsimpPar : ArithAllDegreesFormCond_51 := by
  classical
  intro sigma5 realAux_89 logNonneg_4 A n S₀ S b C Q V U p j₀ J t G Ω hpre z hz j Z hZImpl
  dsimp only [expLogFinrank, LiftData.h, LiftData.ε]
  obtain ⟨-, -, hexpAux, ⟨hLogNonneg_6, -, -⟩, -, -, -, -, -, -, -, -⟩ := logNonneg_4 hpre
  obtain ⟨hzt, -, hzUImpl⟩ := (realAux_89 A.F n Q V U p j₀ J t G hpre.par).1 z hz
  obtain ⟨hParEq_2, -, hNLeQ, hParEq, hUt⟩ := hpre.par.hLe_4
  have mvPowerSeriesPderiv_2 : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans hLogNonneg_6
  have hMulLeU_2 : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) hNLeQ
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ U := mvPowerSeriesPderiv_2
  have hleAux : Q ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
  have hSigma : (100 : ℝ) ≤ U := by exact_mod_cast (show 100 ≤ U by omega)
  have extAux : (1 : ℝ) ≤ U := by linarith
  have hMulEq_199 : 10 * (n : ℝ) ≤ U := by exact_mod_cast hMulLeU_2
  have hLeSelfPowEq_12 : (U : ℝ) ≤ t := (le_self_pow₀ extAux (by norm_num)).trans hUt
  have ht1Aux : (1 : ℝ) ≤ t := by linarith
  have hKW : E.WidthExpThry.max5 n * 530 ≠ 0 := by unfold E.WidthExpThry.max5; omega
  have htJ : t ≤ J := (le_self_pow₀ ht1Aux hKW).trans hpre.par.level.2.1
  have hSigma_2 : (100 : ℝ) ≤ J := by linarith
  have hIdealEqBy : (0 : ℝ) < J := by linarith
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1 with ha
  have hsum : ∑ x, (a x : ℝ) = 1 := by
    rw [← NNReal.coe_sum, ha, Finset.sum_pi_single']
    simp
  have hcnAux : (Fintype.card Unit : ℝ) * n ≤ t ^ 7 := by
    rw [Fintype.card_unit, Nat.cast_one, one_mul]
    exact (show (n : ℝ) ≤ t by linarith).trans (le_self_pow₀ ht1Aux (by norm_num))
  have hst : ∑ x, (a x : ℝ) ≤ t ^ 3 := by rw [hsum]; exact one_le_pow₀ ht1Aux
  have hSizesEq : z ∈ S₀.sizes := by rw [hpre.sizes]; exact hz
  obtain ⟨y₀, onePtD, cAux_3, -, hD, hunitAux_4⟩ := E.InlH.arithmeticArithFilter.2 S₀ b C J t Z (fun _ => z) 0 a hpre.num
    hpre.facBd (fun _ => ⟨hSizesEq, E.arithmeticElimInr.2.1 Z _ 0 hZImpl ()⟩) (Real.rpow_nonneg hIdealEqBy.le _) hcnAux hst
  obtain ⟨hHDBGt_2, hHDBGt, hD'⟩ := S.bGt.box.ext y₀ _ onePtD cAux_3
  have hlam : S.lam = S₀.lam := hpre.above.eq.2.2.2.1
  refine ⟨A.B.derivationAux_8 y₀, _, ⟨hHDBGt_2, hHDBGt, hD'.trans ?_⟩, ?_⟩
  · rw [hlam]
    have hz0Aux : 0 ≤ z := (sq_nonneg t).trans hzt
    have hENNRealGt : ∑ α : Unit, Ultralimits.eNNRealLeMetric n S₀.κ (fun j' => a (α, j')) * z ≤ n * S₀.κ * z := by
      rw [Fintype.sum_unique]
      have h1 : ∑ j', (a ((default : Unit), j') : ℝ) = 1 := by
        rw [← hsum, Fintype.sum_prod_type, Fintype.sum_unique fun x : Unit => ∑ y, (a (x, y) : ℝ)]
      have h2 := sumBound_57 S₀.hValueNonneg_3 (fun j' => a ((default : Unit), j'))
      rw [h1, mul_one] at h2
      exact mul_le_mul_of_nonneg_right h2 hz0Aux
    have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V by omega)
    exact hD.trans (exceptionalLeHt hSigma hMulEq_199 hLeSelfPowEq_12 S₀.hValueNonneg_3
      (hpre.num.zilberHeights.2.1.trans hpre.num.zilberHeights.2.2.2) hIdealEqBy.le hV1 hz0Aux hzUImpl hENNRealGt)
  · obtain ⟨B, hBcard, hB⟩ := hunitAux_4
    refine ⟨S.W.filter fun P => P.1 ∈ B, ?_, fun P hP logHt8 => ⟨?_, fun H hH => ?_⟩⟩
    · have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.one_le_dim
      calc ((S.W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim :=
            filterLeCard_3 sigma5 S.W B
        _ ≤ J ^ 5 * A.dim := mul_le_mul_of_nonneg_right hBcard hdim
        _ ≤ J ^ (11 / 2 : ℝ) / 2 * A.dim :=
            mul_le_mul_of_nonneg_right (powBoundAux_120 (by linarith)) hdim
    · unfold MatrixCond_2 IsFrame
      rw [linearIndependent_unique_iff]
      intro h
      have h1 := congrFun h ()
      simp at h1
    · have hP₀ : P.1 ∈ S₀.W := hpre.above.mem P hP
      have hMemInsertOfMemEq : P.1 ∉ B := fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)
      have hZModCondEq : E.ZMod2 ((P.1 : ℕ) ^ n) Z H (J ^ (-1 / 3 : ℝ)) :=
        ⟨hH.1, hH.2.trans (expLePow_11 hSigma_2 hexpAux)⟩
      have h1 : dist (A.A₀.reduceFil P.1 y₀) (S₀.ζ P.1 H a) ≤
          S₀.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4) :=
        hB P.1 hP₀ hMemInsertOfMemEq H hZModCondEq
      have h2 : dist (S₀.ζ' P.1 H a) (S₀.ζ P.1 H a) ≤ S₀.eXA * ∑ x, (a x : ℝ) :=
        S₀.opTgt P.1 hP₀ H a hH.1
      have hptAux : S.mvPEqEval (fun _ _ => (1 : A.psIdl)) a P H = S₀.ζ' P.1 H a := by
        have hmat : (Matrix.of fun (_ : Unit) (_ : Unit) => P.2 (1 : A.psIdl)) = 1 := by
          ext
          simp
        rw [SubRead.mvPEqEval, hmat, (S.cont P hP).matNeZero.base H a hH.1, hpre.above.zeta]
      rw [SmMask.resEq_27, hptAux, hlam]
      have h1Impl : dist (A.A₀.reduceFil P.1 y₀) (S₀.ζ P.1 H a) ≤ S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) :=
        h1.trans_eq (by rw [← Finset.sum_div, hsum]; ring)
      rw [hsum, mul_one] at h2
      have hX : S₀.eXA ≤ √(2 * n) * S₀.lam / t ^ 2 := hpre.num.eXA.2
      have hL0Aux : (0 : ℝ) ≤ S₀.lam := S₀.lam.2
      have key := mul_le_mul_of_nonneg_left (numNonneg hSigma hMulEq_199 hUt) hL0Aux
      have e : (S₀.lam : ℝ) * (4 / t ^ 3 + 2 / t ^ 4 + √(2 * (n : ℝ)) / t ^ 2) =
          S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) + √(2 * n) * S₀.lam / t ^ 2 := by ring
      have e' : (S₀.lam : ℝ) * (1 / (2 * (U : ℝ) ^ 5)) = S₀.lam / (U : ℝ) ^ 5 / 2 := by ring
      have h3 := dist_triangle (A.A₀.reduceFil P.1 y₀) (S₀.ζ P.1 H a) (S₀.ζ' P.1 H a)
      rw [dist_comm (S₀.ζ P.1 H a)] at h3
      linarith only [h1Impl, h2, hX, key, e, e', h3]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end
end

/- P.M95644 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submodAux_21)
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)

namespace RangeInclusionDepDepData

variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem rangeInclusionLePow {l : ι} (hτ : τ l ≤ 1) : rangeInc K τ l ≤ K.Q ^ 13 + 1 := by
  have h1 : (τ l : ℝ) * (K.Q : ℝ) ^ 13 ≤ ((K.Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h1)

theorem oneLeRangeInclusion {l : ι} (hτ : τ l ≤ 1) :
    1 ≤ rangeInc K τ l ∧ rangeInc K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ rangeInc K τ l ∧
      rangeInc K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_pos _, rangeInclusionLePow hτ, ?_, ?_⟩
  · show (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 1 ≤ ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ)
    push_cast
    linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 13)]
  · show ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ) ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 2
    push_cast
    linarith [Nat.ceil_lt_add_one hx]

theorem rangeInclusionEqAdd (l : ι) : ∃ c, rangeInc K τ l = c + 1 := ⟨_, rfl⟩

theorem depEqInl_2 (β : InrD dep) {i : ℕ} (hi : i ≤ K.Q ^ 13) :
    zModGtSub K dep β (i + 1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  show Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)])

theorem topSubmatrixEq {β β' : InrD dep} : ∀ {i i' : ℕ}, i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 →
    zModGtSub K dep β i = zModGtSub K dep β' i' → β = β' ∧ i = i'
  | 0, 0, _, _, h => by
    simp only [zModGtSub, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, rfl⟩
  | 0, _ + 1, _, _, h => by simp [zModGtSub] at h
  | _ + 1, 0, _, _, h => by simp [zModGtSub] at h
  | i + 1, i' + 1, hi, hi', h => by
    rw [depEqInl_2 β (Nat.le_of_succ_le_succ hi),
        depEqInl_2 β' (Nat.le_of_succ_le_succ hi')] at h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    exact ⟨h.1, by rw [h.2]⟩

theorem depNeInr (β β' : InrD dep) : ∀ i, zModGtSub K dep β i ≠ .inr (β', true)
  | 0 => by simp [zModGtSub]
  | _ + 1 => by simp [zModGtSub]

theorem depEqAdd_2 (β : InrD dep) : ∀ i, i ≤ K.Q ^ 13 + 1 → logLeRk2 K dep (zModGtSub K dep β i) =
    K.realAux_5 + i * K.L
  | 0, _ => by simp [zModGtSub, logLeRk2]
  | i + 1, hi => by
    rw [depEqInl_2 β (Nat.le_of_succ_le_succ hi)]
    rfl

theorem depEq_40 (hτ : ∀ l, τ l ≤ 1) (β : InrD dep) :
    ∀ (i : ℕ) (j : Fin n), i ≤ rangeInc K τ (G.InrD.submatId β) → depAux_5 K dep τ (zModGtSub K dep β i, j) =
        dep3 (G.InrD.matDep β) i j
  | 0, _, _ => rfl
  | i + 1, j, hi => by
    rw [depEqInl_2 β (Nat.le_of_succ_le_succ (hi.trans (rangeInclusionLePow (hτ _))))]
    exact ite_eq_left hi

theorem depEq_44 (hτ : ∀ l, τ l ≤ 1) (β : InrD dep) (j : Fin n) :
    aevalEqCoeff K dep τ (algMap K dep τ (β, false), j) = dep3 (G.InrD.matDep β) (rangeInc K τ (G.InrD.submatId β)) j := by
  obtain ⟨c, hc⟩ := rangeInclusionEqAdd (K := K) (τ := τ) (G.InrD.submatId β)
  have hBddDeg3 : c ≤ K.Q ^ 13 := by
    have := rangeInclusionLePow (K := K) (hτ (G.InrD.submatId β))
    rw [hc] at this
    exact Nat.le_of_succ_le_succ this
  show aevalEqCoeff K dep τ (zModGtSub K dep β (rangeInc K τ (G.InrD.submatId β)), j) = _
  rw [hc, depEqInl_2 β hBddDeg3]
  exact ite_eq_left hc.ge

theorem depAux_47 {o : ℕ} (ho : o < n) (i : ℕ) : (dep3 (n := n) o i : Fin n → ℝ≥0) =
    infA ⟨o, ho⟩ i := by
  funext j
  unfold dep3 infA
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

theorem depAux_60 (hS : DepTauDep K dep τ) (β : InrD dep) (i : ℕ) :
    SubMem (dep3 (n := n) (G.InrD.matDep β) (i + 1)) (dep3 (G.InrD.matDep β) i) := by
  have ho : G.InrD.matDep β < n := lt_of_lt_of_le β.2 (hS.hDepPos (G.InrD.submatId β)).2
  rw [depAux_47 ho, depAux_47 ho]
  exact leLtOrGe _ i

theorem injectiveDep_2 (hτ : ∀ l, τ l ≤ 1) : Function.Injective (algMap K dep τ) := by
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · change zModGtSub K dep β (rangeInc K τ (G.InrD.submatId β)) = zModGtSub K dep β' (rangeInc K τ (G.InrD.submatId β')) at h
    rw [(topSubmatrixEq (rangeInclusionLePow (hτ _)) (rangeInclusionLePow (hτ _)) h).1]
  · exact absurd h (depNeInr (K := K) β β' (rangeInc K τ (G.InrD.submatId β)))
  · exact absurd h.symm (depNeInr (K := K) β' β (rangeInc K τ (G.InrD.submatId β')))
  · change (Sum.inr (β, true) : toLexA K dep) = .inr (β', true) at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.1]

theorem depEqZero_8 (ω : ι → ℝ≥0) :
    (∀ α j, depAux_19 K dep τ ω (algMap K dep τ α, j) = polyMvP K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (algMap K dep τ) → depAux_19 K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j
    · obtain ⟨c, hc⟩ := rangeInclusionEqAdd (K := K) (τ := τ) (G.InrD.submatId β)
      show depAux_19 K dep τ ω (zModGtSub K dep β (rangeInc K τ (G.InrD.submatId β)), j) = polyMvP K dep τ ω ((β, false), j)
      rw [hc]
      rfl
    · rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx (Set.mem_range_self (f := algMap K dep τ) (β, true))).elim

theorem cardBound_58 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) :
    Fintype.card (toLexA K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (DepMatrixCarrier K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (mat2 dep) ≤ 2 * K.Q ^ 14 := by
  have hc := hS.card
  have hP : 100 ≤ K.Q ^ 13 := by simpa using hN.powBoundAux_13 (i := 0) (j := 13) (by norm_num)
  have key : Fintype.card (InrD dep) * (K.Q ^ 13 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (InrD dep) * (K.Q ^ 13 + 3) ≤ K.Q * (K.Q ^ 13 + 3) := Nat.mul_le_mul_right _ hc
      _ ≤ K.Q * (2 * K.Q ^ 13) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * K.Q ^ 14 := by ring
  have h1 : Fintype.card (InrD dep) * (K.Q ^ 13 + 1) ≤ Fintype.card (InrD dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : Fintype.card (InrD dep) * 2 ≤ Fintype.card (InrD dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : Fintype.card (InrD dep) * (K.Q ^ 13 + 1) + Fintype.card (InrD dep) * 2 =
      Fintype.card (InrD dep) * (K.Q ^ 13 + 3) := by ring
  simp only [toLexA, DepMatrixCarrier, mat2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact ⟨e ▸ key, h1.trans key, h2.trans key⟩

theorem depLeAdd_2 (o i : ℕ) (j : Fin n) : (dep3 o i j : ℝ) ≤
    (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold dep3
  split_ifs <;> simp

theorem depLeAdd (o i : ℕ) : ∑ j : Fin n, (dep3 o i j : ℝ) ≤ i + n := by
  have hr : ∑ j : Fin n, (if (j : ℕ) = o then (i : ℝ) else 0) =
      ∑ k ∈ Finset.range n, (if k = o then (i : ℝ) else 0) :=
    Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ) else 0) n
  calc ∑ j : Fin n, (dep3 o i j : ℝ) ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) :=
        Finset.sum_le_sum fun j _ => depLeAdd_2 o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, hr, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp

theorem depLePow_4 (hN : K.LamLowDepData) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (dep3 o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := depLeAdd (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 := hN.addBoundPowPosLe
  have h4 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.relLe (i := 1) (j := 13) (by norm_num)
  have h5 := hN.oneLeLam 13
  linarith

theorem sumLeCard_5 {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  calc ∑ y, ∑ j, (f (y, j) : ℝ) ≤ ∑ _y : σ, M := Finset.sum_le_sum fun y _ => h y
    _ = Fintype.card σ * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem depLePow_6 (hN : K.LamLowDepData) (y : DepMatrixCarrier K dep) : ∑ j, (rangeInclusionDep K dep τ (y, j) : ℝ) ≤
    3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ rangeInc K τ (G.InrD.submatId y.1)
  · simp only [rangeInclusionDep, ite_eq_left hc]
    exact depLePow_4 hN (Nat.succ_le_of_lt y.2.2)
  · simp only [rangeInclusionDep, ite_eq_right hc, NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem depLePow_3 (hN : K.LamLowDepData) : ∀ x : toLexA K dep, ∑ j, (depAux_5 K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | .inl y => depLePow_6 hN y
  | .inr (β, false) => depLePow_4 hN (Nat.zero_le _)
  | .inr (_, true) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem depLePow_5 (hN : K.LamLowDepData) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0) :
    ∀ x : mat2 dep, ∑ j, (polyMvP K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | (β, true) => by
    by_cases hc : ω (G.InrD.submatId β) = τ (G.InrD.submatId β)
    · simp only [polyMvP, ite_eq_left hc]
      exact depLePow_4 hN (rangeInclusionLePow (hτ _))
    · simp only [polyMvP, ite_eq_right hc, NNReal.coe_zero, Finset.sum_const_zero]
      positivity
  | (_, false) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem cardLeOne (hN : K.LamLowDepData) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) : (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤
    (K.Q : ℝ) ^ 28 :=
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := mul_le_mul_of_nonneg_right (by linarith [hN.leTransOnePosLe]) (by positivity)
    _ = (K.Q : ℝ) ^ 28 := by ring

/-- 逐步推得 RangeInclusionDepDepData K dep τ。 -/
theorem depAux_59 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) : RangeInclusionDepDepData K dep τ where
  ringHomMembership_2 _ := oneLeRangeInclusion (hS.tau _)
  inlInjEqEq _ _ _ _ hi hi' h := topSubmatrixEq hi hi' h
  hDepNeInr β β' i := depNeInr β β' i
  hDepEqInl x := depEqInl_2 x.1 (Nat.le_of_lt_succ x.2.2)
  hDepEqAdd β i hi := depEqAdd_2 β i hi
  hDepEq_2 β i j hi := depEq_40 hS.tau β i j hi
  hDepEqTop β j := depEq_44 hS.tau β j
  lamBound_6 β i := depAux_60 hS β i
  kind := ⟨fun _ i => by cases i <;> rfl, fun
    | (β, false) => by
      change IntMetricSpaceMulActionDepClass.int (zModGtSub K dep β (rangeInc K τ (G.InrD.submatId β))) = false
      cases rangeInc K τ (G.InrD.submatId β) <;> rfl
    | (_, true) => rfl⟩
  injectiveAux_2 := injectiveDep_2 hS.tau
  hDepEq ω := depEqZero_8 ω
  card := by
    obtain ⟨h1, h2, h3⟩ := cardBound_58 hN hS
    have dep131 : 2 * K.Q ^ 14 ≤ K.Q ^ 15 := by
      calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [hN.hLe_4])
        _ = K.Q ^ 15 := by ring
    exact ⟨h1.trans dep131, h2.trans dep131, h3.trans dep131⟩
  size x := by
    have hzs := hN.logDetEqMax
    have hJA : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hN.valuePos_3.le (hN.powBd2 12).le
    have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hN.logDetEqMax.2.2.2.2.2)
        (Nat.cast_nonneg _)
    have hW : K.realAux_2 ≤ K.realAux_5 := by linarith [hzs.1, hzs.2.2.2.1]
    match x with
    | .inl y =>
      have hy : (y.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := Nat.succ_le_of_lt y.2.2
      refine ⟨⟨_, hy, rfl⟩, ?_⟩
      show K.realAux_2 ≤ K.realAux_5 + (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
      have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L := mul_nonneg (Nat.cast_nonneg _) hN.valuePos_8.le
      linarith
    | .inr (_, false) =>
      exact ⟨⟨0, Nat.zero_le _, (by simp : K.realAux_5 = K.realAux_5 + (0 : ℕ) * K.L)⟩, hW⟩
    | .inr (_, true) => exact ⟨rfl, le_refl _⟩
  sum := by
    obtain ⟨hI, hY, hMatrixBound_9⟩ := cardBound_58 hN hS
    refine ⟨?_, ?_, fun ω => ?_⟩
    · exact (sumLeCard_5 _ _ (depLePow_6 hN)).trans (cardLeOne hN hY)
    · exact (sumLeCard_5 _ _ (depLePow_3 hN)).trans (cardLeOne hN hI)
    · exact (sumLeCard_5 _ _ (depLePow_5 hN hS.tau ω)).trans (cardLeOne hN hMatrixBound_9)

end RangeInclusionDepDepData

theorem depAux_33 : DepCondHeightTransferCond_3 := by
  intro _ _ _ _ _ _ _ _ hN hS
  exact RangeInclusionDepDepData.depAux_59 hN hS

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16)
open Arithmetic.G (InrD mat2)

private theorem sLeStep_4 {L : Type*} [CRL L] (c : ℝ≥0) (x : L2F L) {S : L}
    (h : S ≤ x.step 0) :
    S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [RMA.valEqZero3, L2F.stepEqBot]
    simp
  · rw [L2F.stepBd hc, zero_div]
    exact h

private theorem sLeStep_3 {L : Type*} [CRL L] (x y : L2F L) {S : L} (hx : S ≤ x.step 0)
    (hy : S ≤ y.step 0) : S ≤ (APF.RMA.box x y).step 0 := by
  have h := L2F.stepBd6 x y 0 0
  rw [add_zero] at h
  exact (le_inf hx hy).trans h

private theorem sumLeOne_2 (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h

private theorem depInsert {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}
    (r : InrD dep → ℝ≥0) (c : InrD dep) (s : Finset (InrD dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext q
  obtain ⟨⟨β, optionLeft2⟩, j⟩ := q
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp

/-- 构造满足基数条件的 y。 -/
private theorem sLeStep_5 {A : SmMask} {n : ℕ} {ι : Type} [Finite ι] [DecidableEq ι]
    {K : RealDep A n} {dep : ι → ℕ} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {F : 𝒜 → sm16}
    {w : mat2 dep → 𝒜 → A.psIdl} (hR : MonoSubgroupEquivLocBotData K F w) (hfr : ∀ P, MatrixCond_2 P w) (x : InrD dep → A.M.F)
    (r : InrD dep → ℕ) (N : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hx : ∀ b, K.ssrMvP F w (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1) (hr : ∀ b, r b ≤ N)
    (s : Finset (InrD dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.ssrMvP F w (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  -- 对 s 作归纳，分别处理初始情形与归纳步骤。
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => ?_⟩
    · have hw : (G.wt (n := n) dep 0 fun b =>
          if b ∈ (∅ : Finset (InrD dep)) then (r b : ℝ≥0) else 0) = 0 := by
        funext q
        simp [G.wt]
      rw [hw, Finset.card_empty]
      simpa using hR.zero 100 hfr
    · rw [L2F.stepEqBot]
      simp
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.ssrMvP F w ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c) (N * e) 100
        (N + 1) :=
      hR.mono _ _ _ _ _ _ _ _ (hR.smul _ _ _ _ _ (r c) (hx c))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr c) he) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    have h₂ := hR.box _ _ _ _ _ _ 100 _ _ h₁ hy hle
    refine ⟨(APF.RMA.box ((r c : ℝ≥0) • x c) y), ?_, fun S hS' => ?_⟩
    · rw [depInsert (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine hR.mono _ _ _ _ _ _ _ _ h₂ (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact sLeStep_3 _ _ (sLeStep_4 _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))

private theorem depLeOne {ι : Type} {dep : ι → ℕ} {n : ℕ} (N : ℕ)
    (t : InrD dep → ℝ≥0) (α : mat2 dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  classical
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sumLeOne_2 n (G.InrD.matDep α.1))
  obtain ⟨β, optionLeft2⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs with hj hb
  · have h₀ : 0 ≤ (N : ℝ) * t β := by positivity
    have h₁ := Nat.floor_le h₀
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · simp
  · simp

set_option maxRecDepth 5000 in
/-- 分情况证明条件 DepCondCond_16。 -/
theorem depMatrix_2 : DepCondCond_16 := by
  intro finishAux_9 liouvilleAux liouvilleAux_2 liouvilleAux_6 liouvilleAux_5 liouvilleAux_3 A n ι _ _ K dep τ a hN hS V t ht
  have injectiveAlgebraMap_25 := liouvilleAux K dep τ hN hS
  have hR : MonoSubgroupEquivLocBotData K a.F (K.mvPIffEval (mat2 dep)) := liouvilleAux_2 K hN a.F (K.mvPIffEval (mat2 dep))
  have hw : ∀ P, MatrixCond_2 P (K.mvPIffEval (mat2 dep)) := ((liouvilleAux_6 K).1 (mat2 dep)).frame
  have hMatrixBound_9 : Fintype.card (mat2 dep) ≤ K.Q ^ 15 := injectiveAlgebraMap_25.card.2.2
  have hCardEqBy_41 : Fintype.card (InrD dep) ≤ K.Q ^ 15 := by
    have h := hMatrixBound_9
    rw [Fintype.card_prod, Fintype.card_bool] at h
    omega
  set N : ℕ := K.Q ^ 20 with hXEq_2
  have hN1 : 1 ≤ N := hN.oneLePow 20
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hPowEqBy_81 : N + 2 ≤ K.Q ^ 21 := by
    have h₁ := hN.powBoundAux_13 (i := 20) (j := 21) (by norm_num)
    omega
  have hCardEqBy_60 : (Fintype.card (InrD dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have h₁ : Fintype.card (InrD dep) + 1 ≤ K.Q ^ 16 := by
      have := hN.powBoundAux_13 (i := 15) (j := 16) (by norm_num)
      have := hN.oneLePow 15
      omega
    calc (Fintype.card (InrD dep) + 1) * (N + 2) ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul h₁ hPowEqBy_81
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by have := hN.hLe_4; omega) (by norm_num)
  have hPowEqLeTrans_18 : Fintype.card (InrD dep) * (N + 2) ≤ K.Q ^ 60 :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
      (hCardEqBy_60.trans (Nat.pow_le_pow_right (by have := hN.hLe_4; omega) (by norm_num)))
  let r : InrD dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b => by
    have h : ((r b : ℕ) : ℝ) ≤ N :=
      (Nat.floor_le (by positivity)).trans
        (mul_le_of_le_one_right hNpos.le (by exact_mod_cast ht b))
    exact_mod_cast h
  have hx : ∀ b, K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep 0 (Pi.single b 1)) (V.x 0 (Pi.single b 1))
      (K.erA 60) 100 1 := fun b =>
    (V.rep 0 (Pi.single b 1) fun β => ⟨by simp, by by_cases h : β = b <;> simp [h]⟩).2.1
  obtain ⟨y, hy, hstepA⟩ := sLeStep_5 hR hw (fun b => V.x 0 (Pi.single b 1)) r N
    (K.erA 60) (hN.valPos4 60).le hx hr Finset.univ (by rw [Finset.card_univ]; exact hPowEqLeTrans_18)
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS' => ?_⟩
  ·
    have hxt : K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep 0 t) (V.x 0 t) (K.erA 60) 100 1 :=
      (V.rep 0 t fun β => ⟨by simp, ht β⟩).2.1
    have isIntegralAux_183 := hR.smul _ _ _ _ _ N hxt
    have evalEqZero_3 : K.S.FamA a.F ((10 : ℕ) * K.π) :=
      ((liouvilleAux_5 K hN).2 a.F a.wittVec4 a.hElimGt hMatrixBound_9).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hd := (liouvilleAux_3 K hN a.F _ _ _ _ _ _ _ _ _ _ _ evalEqZero_3 isIntegralAux_183 hy (by norm_num) (by norm_num)
      (by rw [Finset.card_univ]; nlinarith)).1
    have hdist := (abs_sub_le_iff.1 hd).1
    have hgd := (finishAux_9 K.S ((N : ℝ≥0) • G.wt dep 0 t)
      (G.wt dep 0 fun b => if b ∈ Finset.univ then (r b : ℝ≥0) else 0)).1
    simp only [Finset.mem_univ, ite_true] at hgd
    have hsum : ∑ α : mat2 dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ K.Q ^ 15 := by
      refine le_trans (Finset.sum_le_sum fun α _ =>
        pow_le_one₀ (Finset.sum_nonneg fun j _ => abs_nonneg _)
        (depLeOne N t α)) ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast hMatrixBound_9
    set u := K.erA 10 with hu
    have hu1 : 1 ≤ u := hN.oneBound_7 (by norm_num)
    have hlam : K.lam = (K.Q : ℝ) ^ 10 * u := by
      rw [hN.powEq_4 (a := 10) (i := 0) (j := 10) rfl, RealDep.LamLowDepData.lamEq_3]
    have hDepBound : valLtOne K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      have hM : 0 ≤ (K.Q : ℝ) ^ 18 * u := by positivity
      have hsq : valLtOne K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ^ 2 ≤
          ((K.Q : ℝ) ^ 18 * u) ^ 2 := by
        refine hgd.trans ?_
        have hk := hN.mulLeLam
        have h₁ : (n : ℝ) * K.S.κ * ∑ α : mat2 dep,
            (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
            (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤
            2 / 5 * K.Q * K.lam ^ 2 * (K.Q : ℝ) ^ 15 :=
          mul_le_mul hk hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        refine h₁.trans ?_
        rw [hlam]
        have hQ := hN.starPos
        have : 2 / 5 * (K.Q : ℝ) * ((K.Q : ℝ) ^ 10 * u) ^ 2 * (K.Q : ℝ) ^ 15 =
            2 / 5 * ((K.Q : ℝ) ^ 36 * u ^ 2) := by ring
        rw [this]
        have : ((K.Q : ℝ) ^ 18 * u) ^ 2 = (K.Q : ℝ) ^ 36 * u ^ 2 := by ring
        rw [this]
        have : 0 ≤ (K.Q : ℝ) ^ 36 * u ^ 2 := by positivity
        linarith
      exact (le_abs_self _).trans ((sq_le_sq.1 hsq).trans_eq (abs_of_nonneg hM))
    have hMulEq_110 : (N : ℝ) * K.erA 60 = K.erA 40 := by
      rw [hXEq_2, Nat.cast_pow]
      exact hN.powEq_4 (a := 20) rfl
    have hPowEqPowEq_5 : (K.Q : ℝ) ^ 15 * K.erA 40 = K.erA 25 := hN.powEq_4 (a := 15) rfl
    have hUnivEqHcard : (Fintype.card (InrD dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hCardEqBy_41
    have hE : ((Finset.univ : Finset (InrD dep)).card : ℝ) * (N * K.erA 60 + 1) ≤
        K.erA 25 + (K.Q : ℝ) ^ 15 := by
      rw [Finset.card_univ, hMulEq_110, ← hPowEqPowEq_5]
      have := mul_le_mul_of_nonneg_right hUnivEqHcard (by linarith [hN.valPos4 40] : (0 : ℝ) ≤ K.erA 40 + 1)
      linarith
    have hOrderBd : K.erA 40 ≤ u := hN.powLeLeOneInvPosLe (by norm_num)
    have memComplSingletonIff_5 : K.erA 25 ≤ u := hN.powLeLeOneInvPosLe (by norm_num)
    have hPowEq_179 : 1 ≤ (K.Q : ℝ) ^ 15 := hN.oneLeLam 15
    have hA : 100 * ((K.Q : ℝ) ^ 18 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.powLeF (i := 18) (j := 20) (by norm_num)
      nlinarith
    have hB : 100 * ((K.Q : ℝ) ^ 15 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.powLeF (i := 15) (j := 20) (by norm_num)
      nlinarith
    have hC : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_right (by linarith) hu1
    have hDle : dist ((N : ℝ≥0) • V.x 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      have hD : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) hPowEq_179
      have hLogEqHdist : dist ((N : ℝ≥0) • V.x 0 t) y ≤
          valLtOne K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) +
          ((N : ℝ) * K.erA 60 + ((Finset.univ : Finset (InrD dep)).card : ℝ) * (N * K.erA 60 + 1) +
            1) := by
        simp only [Finset.mem_univ, ite_true] at hdist
        linarith
      rw [hMulEq_110] at hLogEqHdist
      rw [hMulEq_110] at hE
      linarith
    have hx0 : V.x 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.x 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega) : (N : ℝ≥0) ≠ 0), one_smul]
    rw [hx0, RMA.distE, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hNpos]
    have real33 : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [hXEq_2, Nat.cast_pow]
    rw [real33]
    exact hDle
  ·
    refine sLeStep_4 _ _ (hstepA S fun b _ => ?_)
    have h := hS' b
    have hvalAux : V.val ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.x 0 (Pi.single b 1)).step (V.subMemL 0 (Pi.single b 1) 0) := by
      change A.cardPos2 (a.mv 0) _ = _
      rw [a.exFilter]
      exact A.arActA.one Unit _
    rw [hvalAux] at h
    have hl : (0 : ℝ) ≤ (V.subMemL 0 (Pi.single b 1) 0 : ℝ) := by
      have := (V.subA 0 (Pi.single b 1) 0).1
      simpa using this
    exact h.trans ((V.x 0 (Pi.single b 1)).anti hl)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end
end

/- P.M32780 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)

namespace DepOrderReductionHypothesesCond

theorem divLeIffLe_2 {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : a ≤ b)
    (hε : 3 * b ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem leDivIffLe {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : -b ≤ a)
    (hε : 3 * b ≤ ε * c) : -ε ≤ a / c :=
  (le_div_iff₀ hc).2 (by linarith)

theorem divLeIffLe {a b J c ε : ℝ} (hc : 0 < c) (h : a ≤ 3 * b * J)
    (hε : 3 * (b * J) ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem addBound_441 {a b b' c : ℝ} (hc : 0 < c) (h : a ≤ b + b') :
    a / c ≤ b / c + b' / c := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem addBound_320 {a b b' i c : ℝ} (hc : 0 < c) (h : a ≤ b + b' + i) :
    a / c ≤ b / c + b' / c + i / c := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem addBound_421 {p₁ p₂ i p₃ p₄ c ε : ℝ} (hc : 0 < c) (h : p₁ + p₂ + i ≤ p₃ + p₄ + 4)
    (hε : 4 ≤ ε * c) : p₁ / c + p₂ / c + i / c ≤ p₃ / c + p₄ / c + ε := by
  have h4 : 4 / c ≤ ε := (div_le_iff₀ hc).2 hε
  have h2 := div_le_div_of_nonneg_right h hc.le
  rw [add_div, add_div, add_div, add_div] at h2
  linarith

theorem mulBoundAux_381 {l lm g r σ J : ℝ} (hσ : 0 < σ) (hJA : 0 < J) (h : l ≤ lm * (g * σ) * r) :
    l / (σ * J) ≤ lm / J * g * r := by
  rw [div_le_iff₀ (mul_pos hσ hJA)]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem mulLeAdd_78 {Γ X io Ψ₁ matrixMvPoly_41 e σ J ε : ℝ} (hσ : 0 < σ) (hJA : 0 < J) (inl59 : 0 ≤ io)
    (hL : io ≤ Γ * σ * J * X - Ψ₁ - matrixMvPoly_41 + e) (he : e ≤ ε * (σ * J)) :
    (0 - Γ) * X ≤ 0 - Ψ₁ / (σ * J) - matrixMvPoly_41 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ hJA
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((0 - Γ) * X) = -(Γ * σ * J * X) := by ring
  have eRImpl : σ * J * (0 - Ψ₁ / (σ * J) - matrixMvPoly_41 / (σ * J) + ε) = -Ψ₁ - matrixMvPoly_41 + ε * (σ * J) := by
    field_simp
    ring
  rw [eL, eRImpl]
  linarith

/-- 给出 (submodCompletionLen / J * g - Γ) * X 的上界。 -/
theorem mulLeLen {submodCompletionLen g σ J smCompletion real18 hMem_40 len io X Γ Ψ₁ matrixMvPoly_41 e e' ε : ℝ} (hσ : 0 < σ) (hJA : 0 < J)
    (hClBallMem : 0 ≤ X) (hX1 : X ≤ 1) (hValueNonneg_33 : 0 ≤ submodCompletionLen) (hG : 0 ≤ smCompletion) (hValueNonneg_30 : 0 ≤ real18) (hx : g * σ ≤ smCompletion + 1)
    (hsh : smCompletion * (submodCompletionLen - real18) ≤ hMem_40) (hix : hMem_40 * X - len ≤ io) (hL : io ≤ Γ * σ * J * X - Ψ₁ - matrixMvPoly_41 + e)
    (hPowLeJ_5 : smCompletion * real18 + submodCompletionLen ≤ e') (hErrBd : e + e' ≤ ε * (σ * J)) :
    (submodCompletionLen / J * g - Γ) * X ≤ len / (σ * J) - Ψ₁ / (σ * J) - matrixMvPoly_41 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ hJA
  have h1 : submodCompletionLen * (g * σ) * X ≤ submodCompletionLen * (smCompletion + 1) * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hValueNonneg_33) hClBallMem
  have h2 : smCompletion * (submodCompletionLen - real18) * X ≤ hMem_40 * X := mul_le_mul_of_nonneg_right hsh hClBallMem
  have h3 : (smCompletion * real18 + submodCompletionLen) * X ≤ smCompletion * real18 + submodCompletionLen :=
    mul_le_of_le_one_right (add_nonneg (mul_nonneg hG hValueNonneg_30) hValueNonneg_33) hX1
  have e1 : submodCompletionLen * (smCompletion + 1) * X = smCompletion * (submodCompletionLen - real18) * X + (smCompletion * real18 + submodCompletionLen) * X := by ring
  have key : submodCompletionLen * (g * σ) * X - Γ * σ * J * X ≤ len - Ψ₁ - matrixMvPoly_41 + ε * (σ * J) := by linarith
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((submodCompletionLen / J * g - Γ) * X) = submodCompletionLen * (g * σ) * X - Γ * σ * J * X := by field_simp
  have eRImpl : σ * J * (len / (σ * J) - Ψ₁ / (σ * J) - matrixMvPoly_41 / (σ * J) + ε) =
      len - Ψ₁ - matrixMvPoly_41 + ε * (σ * J) := by field_simp
  rw [eL, eRImpl]
  exact key

section NumHt
variable {A : SmMask} {n : ℕ} {K : RealDep A n}

theorem sigLePow (h : K.LamLowDepData) : K.erA 2 / K.sig ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.lamLeSig.1
  have hl := h.lamStrictBd
  have hQ := h.powBd2 2
  have e : K.erA 2 * (K.Q : ℝ) ^ 2 = K.lam := by
    rw [RealDep.LamLowDepData.lamEq_4]
    exact div_mul_cancel₀ _ hQ.ne'
  rw [div_le_div_iff₀ h.sigPosAux hQ, e]
  linarith

theorem sigLePow_2 (h : K.LamLowDepData) : 4 / (K.sig * K.J) ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.lamLeSig.1
  have hl := h.lamBound_3
  have hQ := h.powBd2 2
  have hJA : 100 * (K.Q : ℝ) ^ 2 ≤ K.J := (h.powLeF (by norm_num : 2 < 60)).trans h.hJBound
  have hσ : (1 / 2 : ℝ) ≤ K.sig := by linarith
  have hSigEqMulLeMulOfNonnegRight : 1 / 2 * K.J ≤ K.sig * K.J := mul_le_mul_of_nonneg_right hσ h.valuePos_3.le
  rw [div_le_div_iff₀ (mul_pos h.sigPosAux h.valuePos_3) hQ]
  linarith

theorem powBoundAux_719 {m : ℕ} (h : K.LamLowDepData) (hQ : K.Q = 100 * m ^ 3) :
    3 * (2 / (K.Q : ℝ) ^ 2) ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.hLe_4
      rw [hQ, h0] at this
      norm_num at this
    · exact h0
  have negYAux : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
  have h6Aux : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
  have e : (100 * (m : ℝ) ^ 3) ^ 2 = 10000 * (m : ℝ) ^ 6 := by ring
  rw [negYAux, e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- 用线性估计证明乘方的比较关系。 -/
theorem mulLeSig {m : ℕ} (h : K.LamLowDepData) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.erA 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
  have a1 := sigLePow h
  have a2 := sigLePow_2 h
  have a3 := powBoundAux_719 h hQ
  have hσ := h.sigPosAux
  have hJA := h.valuePos_3
  have hc : 0 < K.sig * K.J := mul_pos hσ hJA
  have h2 : (0 : ℝ) ≤ 2 / (K.Q : ℝ) ^ 2 := by positivity
  constructor
  · have b1A : K.erA 2 ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig := (div_le_iff₀ hσ).1 a1
    have b2A : K.erA 2 * K.J ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig * K.J := mul_le_mul_of_nonneg_right b1A hJA.le
    have b3A : 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right a3 hc.le
    have e : 3 * (2 / (K.Q : ℝ) ^ 2 * K.sig * K.J) = 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) := by
      ring
    linarith
  · have b1A : 4 ≤ 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) := (div_le_iff₀ hc).1 a2
    have b2A : 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith

/-- 给出 K.Q * K.sig * K.S.real18 + K.J / 2 的上界。 -/
theorem sigLeMul (h : K.LamLowDepData) : K.Q * K.sig * K.S.real18 + K.J / 2 ≤ 2 * (K.erA 2 * K.J) := by
  have hσ : K.sig ≤ K.lam := by linarith [h.lamLeSig.2, h.lamStrictBd]
  have hValueNonneg_30 := h.logDetEqMax.2.1
  have hPowEq_727 : K.S.real18 ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [h.logDetEqMax.1, h.logDetEqMax.2.2.1]
  have hQ := h.starPos
  have a1 : K.Q * K.sig * K.S.real18 ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hσ hQ.le) hPowEq_727 hValueNonneg_30 (mul_nonneg hQ.le h.lamStrictBd.le)
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.Q * K.erA 60 * K.J := by
    rw [RealDep.LamLowDepData.lamEq_4]
    ring
  have a2 : K.Q * K.erA 60 = K.erA 59 := h.addEq_58 59
  have a3 : K.erA 59 ≤ K.erA 2 := h.powLeLeOneInvPosLe (by norm_num)
  have a4A : 1 ≤ K.erA 2 := h.oneBound_7 (by norm_num)
  have hJA := h.valuePos_3
  have ackBd2 : K.erA 59 * K.J ≤ K.erA 2 * K.J := mul_le_mul_of_nonneg_right a3 hJA.le
  have ackBd3 : K.J ≤ K.erA 2 * K.J := le_mul_of_one_le_left hJA.le a4A
  rw [e, a2] at a1
  linarith

end NumHt

section CMProps
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ}
  {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}

theorem finAux_14 (V : a.DepSubMembershipFinDepData) (x : G.DepTight dep (ι → K.C → ℤ)) : A.SubBotBotCases (V.val x) :=
  SmMask.actApp _ ((V.fin _ _).2 _)

theorem evalLeLevel {α : Type} {f : α → A.M.Sub Unit} (hf : ∀ i, A.SubBotBotCases (f i)) (x : sm6 α) :
    A.SubBotBotCases (x.eval f) := by
  induction x with
  | atom i => exact hf i
  | sup x y ih ih' => exact SmMask.smsSup ih ih'
  | inf x y ih ih' => exact SmMask.smsInf ih ih'

theorem relNonneg_2 (S S' : A.M.Sub Unit) : 0 ≤ RLat.rel S S' ∧ RLat.rel S S' ≤ 1 := by
  have h1 : RLat.val (S ⊓ S') ≤ RLat.val S := RLat.strict.monotone inf_le_left
  have h2 : RLat.val S ≤ RLat.val (⊤ : A.M.Sub Unit) := RLat.strict.monotone le_top
  have h3 : RLat.val (⊥ : A.M.Sub Unit) ≤ RLat.val (S ⊓ S') := RLat.strict.monotone bot_le
  have h4 : RLat.val (⊥ : A.M.Sub Unit) = 0 := CRL.val_bot
  have h5 : RLat.val (⊤ : A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  unfold RLat.rel
  constructor <;> linarith

end CMProps

section FinRules
variable {A : SmMask} {T : FinRules} {K : RealDep A T.n} {a : DepPrimesMatrixDepData K T.dep T.τ}
  (c : T.V → T.ι → K.C → ℤ)

def depAux_129 (x : E.AtomRulesTh.RelativeAt T) : G.DepTight T.dep (T.ι → K.C → ℤ) :=
  G.DepTight.map (fun v : E.AtomRulesTh.Pt T => c v.1) x

def elimAux_102 (o : Option T.V) : T.ι → K.C → ℤ := o.elim 0 c

variable {c}

theorem evalGtDep (V : a.DepSubMembershipFinDepData) (x : sm6 (E.AtomRulesTh.RelativeAt T)) :
    A.SubBotBotCases (x.eval fun b => V.val (depAux_129 c b)) :=
  evalLeLevel (fun _ => finAux_14 V _) x

theorem depEq_99 (hz : c T.o = 0) (s t : InrD T.dep → ℝ≥0) (β : ℝ) :
    depAux_129 c ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ :=
  congrArg (fun z => (⟨z, s, t, β⟩ : G.DepTight T.dep (T.ι → K.C → ℤ))) hz

theorem depEqSubmatrixEq (hz : c T.o = 0) (s : PPM.UFRep) (ϖ : T.ι) (g θ : ℝ) :
    depAux_129 c (G.UFRep.opTgt T.dep s (0 : E.AtomRulesTh.Pt T) {ϖ} (g + θ)) =
      ⟨0, fun β => if G.InrD.submatId β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
        G.sgEval T.dep {ϖ} * s.A - θ * s.N - g * s.N⟩ := by
  change (⟨c T.o, fun β => if G.InrD.submatId β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
      G.sgEval T.dep {ϖ} * s.A - (g + θ) * s.N⟩ : G.DepTight T.dep (T.ι → K.C → ℤ)) = _
  rw [hz]
  congr 1
  ring

theorem elimAux_101 (hadm : ∀ v, a.IntLog (c v)) : ∀ o, a.IntLog (elimAux_102 c o)
  | none => fun l I => by
    change |(((0 : T.ι → K.C → ℤ) l I : ℤ) : ℝ)| ≤ _
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  | some v => hadm v

theorem depAux_100 {m : ℕ} (hadm : ∀ v, a.IntLog (c v)) {b : E.AtomRulesTh.RelativeAt T}
    (hb : E.AtomRulesTh.RelativeAt.SrLam T m b) : a.SrLam (depAux_129 c b) :=
  And.intro (hadm _) (And.intro hb.1 hb.2.1)

theorem depForAllData_2 {m : ℕ} (hadm : ∀ v, a.IntLog (c v)) {x : sm6 (E.AtomRulesTh.RelativeAt T)}
    (hx : x.ForAllA (E.AtomRulesTh.RelativeAt.SrLam T m)) : (x.map (depAux_129 c)).ForAllA a.SrLam :=
  sm6.ForAllA.accCard (q' := a.SrLam) (g := fun b => sm6.atom (depAux_129 c b))
    (fun _ hb => depAux_100 hadm hb) hx

theorem relativeInequalityAtEqElim {m : ℕ} (hz : c T.o = 0) (finsuppSingle_53 : ∀ v ∈ T.small, ExpLogCond_2 K a.q a.PrimrecConstCond (c v)) :
    ∀ (o : Option T.V) (b : E.AtomRulesTh.RelativeAt T), E.AtomRulesTh.RelativeAt.SrLam T m b → E.AtomRulesTh.RelativeAt.relativeAt2 T o b →
      (depAux_129 c b).y = elimAux_102 c o ∨ ((depAux_129 c b).y = 0 ∧ (depAux_129 c b).s ≤ (depAux_129 c b).t) ∨
        (elimAux_102 c o = 0 ∧ ExpLogCond_2 K a.q a.PrimrecConstCond (depAux_129 c b).y)
  | none, _, hb, hf => Or.inr (Or.inr ⟨rfl, finsuppSingle_53 _ (hb.2.2.2 hf)⟩)
  | some v, b, _, hf => by
    rcases (hf : b.y = (v, true) ∨ E.AtomRulesTh.RelativeAt.DistH T b) with h | ⟨h0, hst⟩
    · left
      change c b.y.1 = c v
      rw [h]
    · right
      left
      refine ⟨?_, hst⟩
      change c b.y.1 = 0
      rw [h0]
      exact hz

theorem depBound_20 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x : sm6 (E.AtomRulesTh.RelativeAt T)}
    (hw : saMvP2 x ≤ 35 * m ^ 3) :
    saMvP2 (x.map (depAux_129 c)) ≤ K.Q := by
  rw [PPM.WittGeo.atomSupEq, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem depBound_21 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x x' : sm6 (E.AtomRulesTh.RelativeAt T)}
    (hw : saMvP2 x + saMvP2 x' ≤ 35 * m ^ 3) :
    saMvP2 (x.map (depAux_129 c)) + saMvP2 (x'.map (depAux_129 c)) ≤ K.Q := by
  rw [PPM.WittGeo.atomSupEq, PPM.WittGeo.atomSupEq, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

end FinRules

section primeAlgNumbers
variable {A : SmMask} {T : FinRules} {K : RealDep A T.n} {a : DepPrimesMatrixDepData K T.dep T.τ} {Q' : ℕ} {M : A.psIdl}
  {y : T.V → T.ι → A.psIdl} {e : T.V → T.ι → ℕ}

def sigAux_7 (s : PPM.UFRep) (K : RealDep A T.n) (f : Arithmetic.MatAct T.ι T.V) : ℕ := ⌊f.g * s.N * K.sig⌋₊

def sigAux_6 (y : T.V → T.ι → A.psIdl) (s : PPM.UFRep) (K : RealDep A T.n) (r : Arithmetic.SmRules T.ι T.V)
    (f : Arithmetic.MatAct T.ι T.V) : A.psIdl :=
  y r.z f.ϖ ^ sigAux_7 s K f

theorem mDivisibility_7 (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ∣ M :=
  ((hvAux.mvPIffVal r hr) f hf).1

theorem valueNeZero_570 (hM : M ≠ 0) (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) {r : Arithmetic.SmRules T.ι T.V}
    (hr : r ∈ T.rules) {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ≠ 0 := fun h =>
  hM (zero_dvd_iff.1 (h ▸ mDivisibility_7 hvAux hr hf))

theorem sigNeZero {s : PPM.UFRep} (hM : M ≠ 0) (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e)
    {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) :
    sigAux_6 y s K r f ≠ 0 :=
  pow_ne_zero _ (valueNeZero_570 hM hvAux hr hf)

theorem tauMulLeOfLeOneLeftLe {s : PPM.UFRep} {m : ℕ} (hK : K.LamLowDepData) (hT : E.AtomRulesTh.OrderHypotheses T s m)
    (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) : logNorm (y r.z f.ϖ) ≤ K.J / 2 := by
  have h := ((hvAux.mvPIffVal r hr) f hf).2
  have hτ : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hT.tau f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have hJA := hK.valuePos_3
  have h1 : ((T.τ f.ϖ : ℝ) - 1 / T.k) * K.J ≤ K.J :=
    mul_le_of_le_one_left hJA.le (by linarith)
  linarith

theorem sigBound_2 (s : PPM.UFRep) (K : RealDep A T.n) (f : Arithmetic.MatAct T.ι T.V)
    (h : 0 ≤ f.g * s.N * K.sig) :
    (sigAux_7 s K f : ℝ) ≤ f.g * s.N * K.sig ∧ f.g * s.N * K.sig ≤ sigAux_7 s K f + 1 :=
  ⟨Nat.floor_le h, (Nat.lt_floor_add_one _).le⟩

variable {m₀ : A.psIdl} {equivFin2 : List T.V} {c : T.V → T.ι → K.C → ℤ}

theorem valueEqZero_111 (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) (hc : DepAdmDepData a equivFin2 y e m₀ c) : c T.o = 0 :=
  funext fun l => hc.zero T.o l (congrFun hvAux.zero l)

theorem valueEqZero_661 (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) (hc : DepAdmDepData a equivFin2 y e m₀ c)
    {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) : ∀ l, r.ω l ≠ T.τ l → c r.z l = 0 := by
  intro l hl
  rcases hvAux.wt r hr l with h | ⟨-, h0⟩
  · exact absurd h hl
  · exact hc.zero r.z l h0

theorem mulNeZeroPowNeZeroNe (hM : M ≠ 0) (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) (hc : DepAdmDepData a equivFin2 y e m₀ c)
    {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) (hz : r.z ∈ equivFin2) {f : Arithmetic.MatAct T.ι T.V}
    (hf : f ∈ r.pl) : K.val (c r.z f.ϖ) ≠ 0 ∧ y r.z f.ϖ ∣ K.val (c r.z f.ϖ) := by
  rw [hc.val r.z hz f.ϖ]
  refine ⟨mul_ne_zero (mul_ne_zero hc.ne.1 (pow_ne_zero _ ?_)) (valueNeZero_570 hM hvAux hr hf),
    Dvd.intro_left _ rfl⟩
  exact Nat.cast_ne_zero.2 a.q.2.ne_zero

end primeAlgNumbers

section Laws
variable {A : SmMask} {T : FinRules} {K : RealDep A T.n} {a : DepPrimesMatrixDepData K T.dep T.τ} {Q' : ℕ} {M m₀ : A.psIdl}
  {equivFin2 : List T.V} {y : T.V → T.ι → A.psIdl} {e : T.V → T.ι → ℕ} {c : T.V → T.ι → K.C → ℤ}

/-- 逐步推得乘方的比较关系。 -/
theorem sumLeSig (V : a.DepSubMembershipFinDepData) (s : PPM.UFRep) (m : ℕ) (hK : K.LamLowDepData)
    (hT : E.AtomRulesTh.OrderHypotheses T s m) (honeA : RulesCond T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (hsh : NormFinrankDepCond K a.q M)
    (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ equivFin2 ∧ a.IntegralEqLogCond_2 r.ω)
    (hc : DepAdmDepData a equivFin2 y e m₀ c) (sigAux_8 : DepForAllDataCond_3 V) (diffExp : ∀ x : A.psIdl, 0 ≤ logNorm x)
    (hOneBound_44 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q)
    {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) (x x' : sm6 (E.AtomRulesTh.RelativeAt T))
    (hx : x.ForAllA (E.AtomRulesTh.RelativeAt.SrLam T m)) (hx' : x'.ForAllA (E.AtomRulesTh.RelativeAt.SrLam T m))
    (hw : saMvP2 x + saMvP2 x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (depAux_129 c b)) ≤
      V.val (depAux_129 c ⟨0, 0, Pi.single β 1, 0⟩))
    (hCutEqMin : ((x.eval fun b => V.val (depAux_129 c b)) ⊔ (x'.eval fun b => V.val (depAux_129 c b))) ⊓
      V.val (depAux_129 c (G.UFRep.evRange T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (depAux_129 c b))) :
    ((r.pl.map fun f => logNorm (y r.z f.ϖ) / K.J * (f.g * s.N)).sum - r.γ * s.N) *
        RLat.rel (x.eval fun b => V.val (depAux_129 c b)) (x'.eval fun b => V.val (depAux_129 c b)) ≤
      (r.pl.map fun f => A.B.indepCondNorm a.q (sigAux_6 y s K r f) (x.eval fun b => V.val (depAux_129 c b))
          (x'.eval fun b => V.val (depAux_129 c b)) / (K.sig * K.J)).sum -
        a.matDep2 (c r.z) (x.eval fun b => V.val (depAux_129 c b)) / (K.sig * K.J) -
        a.matDep2 0 (x'.eval fun b => V.val (depAux_129 c b)) / (K.sig * K.J) +
          1 / (1200 * (m : ℝ) ^ 6) := by
  have hz := valueEqZero_111 hvAux hc
  have hβ' : ∀ β, (x.map (depAux_129 c)).eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩ := by
    intro β
    rw [sm6.eval17, ← depEq_99 hz]
    exact hβ β
  have hEval_5 : ((x.map (depAux_129 c)).eval V.val ⊔ (x'.map (depAux_129 c)).eval V.val) ⊓
      V.val ⟨0, 0, fun β => r.ω (G.InrD.submatId β), r.γ * s.N⟩ ≤ (x'.map (depAux_129 c)).eval V.val := by
    rw [sm6.eval17, sm6.eval17, ← depEq_99 hz]
    exact hCutEqMin
  have hL := sigAux_8 (c r.z) r.ω (r.γ * s.N) (x.map (depAux_129 c)) (x'.map (depAux_129 c)) (hc.adm r.z)
    (hS r hr).2 (hOneBound_44 r hr).1 (valueEqZero_661 hvAux hc hr) (depForAllData_2 hc.adm hx)
    (depForAllData_2 hc.adm hx') (depBound_21 hQ hw) hβ' hEval_5
  rw [sm6.eval17, sm6.eval17] at hL
  have hW := evalGtDep (c := c) V x
  have hW' := evalGtDep (c := c) V x'
  have inl59 := (K.S.bGt.twist.fromColsBound a.q a.Λ _ _ hW hW').1
  have hErrBd := (mulLeSig hK hQ).1
  have torsionPoints_2 := mul_nonneg (hK.valPos4 2).le hK.valuePos_3.le
  have hlen := honeA r hr
  rcases hplAux : r.pl with _ | ⟨f, _ | ⟨f', l⟩⟩
  · simp only [List.map_nil, List.sum_nil]
    exact mulLeAdd_78 hK.sigPosAux hK.valuePos_3 inl59 hL (by linarith)
  · have hf : f ∈ r.pl := by
      rw [hplAux]
      exact List.mem_singleton_self f
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    obtain ⟨-, hg0, hgQImpl⟩ := (hOneBound_44 r hr).2 f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.sigPosAux.le
    obtain ⟨hG1Aux, hG2Aux⟩ := sigBound_2 s K f hx0
    have hG0Aux : (0 : ℝ) ≤ sigAux_7 s K f := Nat.cast_nonneg _
    have hValueNonneg_30 := hK.logDetEqMax.2.1
    have hEDistinct := (hsh _ (sigAux_7 s K f) (mDivisibility_7 hvAux hr hf)).2
    have hix := (K.S.bGt.len.index a.q (sigAux_6 y s K r f) _ _ ⊥
      (sigNeZero hM hvAux hr hf) hW hW').2.2
    have hValueNonneg_33 := tauMulLeOfLeOneLeftLe hK hT hvAux hr hf
    have hGLeLam : (sigAux_7 s K f : ℝ) * K.S.real18 ≤ K.Q * K.sig * K.S.real18 :=
      mul_le_mul_of_nonneg_right (hG1Aux.trans (mul_le_mul_of_nonneg_right hgQImpl hK.sigPosAux.le)) hValueNonneg_30
    have hPowLeJ_5 := sigLeMul hK
    obtain ⟨hClBallMem, hX1⟩ := relNonneg_2 (x.eval fun b => V.val (depAux_129 c b))
      (x'.eval fun b => V.val (depAux_129 c b))
    exact mulLeLen hK.sigPosAux hK.valuePos_3 hClBallMem hX1 (diffExp _) hG0Aux hValueNonneg_30 hG2Aux hEDistinct hix hL
      (e' := 2 * (K.erA 2 * K.J)) (by linarith) (by linarith)
  · rw [hplAux] at hlen
    simp at hlen

/-- 根据条件分段定义 subDep_5。 -/
def subDep_5 (V : a.DepSubMembershipFinDepData) (s : PPM.UFRep) (m : ℕ) (hK : K.LamLowDepData)
    (hT : E.AtomRulesTh.OrderHypotheses T s m) (honeA : RulesCond T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (hsh : NormFinrankDepCond K a.q M)
    (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ equivFin2 ∧ a.IntegralEqLogCond_2 r.ω)
    (hc : DepAdmDepData a equivFin2 y e m₀ c) (htop : DepForAllDataCond_4 V) (depCond_7 : DepCond_12 V) (hcon : DepSigCond V)
    (sigAux_8 : DepForAllDataCond_3 V) (diffExp : ∀ x : A.psIdl, 0 ≤ logNorm x)
    (hOneBound_44 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) :
    E.AtomRulesTh.RelativeAr T s m (fun v l => logNorm (y v l) / K.J) (35 * m ^ 3)
      (1 / (1200 * (m : ℝ) ^ 6)) where
  𝔏 := A.M.Sub Unit
  val b := V.val (depAux_129 c b)
  Ψ o S := a.matDep2 (elimAux_102 c o) S / (K.sig * K.J)
  io S S' := A.B.boundCondPrimesLog a.q S S' / (K.sig * K.J)
  ixA r f S S' := A.B.indepCondNorm a.q (sigAux_6 y s K r f) S S' / (K.sig * K.J)
  hEvalNonneg x x' := div_nonneg (K.S.bGt.twist.fromColsBound a.q a.Λ _ _ (evalGtDep V x)
      (evalGtDep V x')).1 (mul_pos hK.sigPosAux hK.valuePos_3).le
  finBd2 r hr f hf S S' := by
    have hle := (K.S.bGt.len.le a.q (sigAux_6 y s K r f) S S' (sigNeZero hM hvAux hr hf)).2
    rw [sigAux_6, (hsh _ _ (mDivisibility_7 hvAux hr hf)).1] at hle
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg ((hOneBound_44 r hr).2 f hf).2.1 hK.sigPosAux.le
    refine mulBoundAux_381 hK.sigPosAux hK.valuePos_3
      (hle.trans (mul_le_mul_of_nonneg_right ?_ (relNonneg_2 S S').1))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (sigBound_2 s K f hx0).1 (diffExp _)
  addBd25 r hr f hf S S' S'' := addBound_441 (mul_pos hK.sigPosAux hK.valuePos_3)
      (K.S.bGt.len.triA a.q _ S S' S'' (sigNeZero hM hvAux hr hf))
  valLeAdd2 r hr f hf x x' S := addBound_320 (mul_pos hK.sigPosAux hK.valuePos_3)
      (K.S.bGt.len.index a.q _ _ _ S (sigNeZero hM hvAux hr hf) (evalGtDep V x)
        (evalGtDep V x')).1
  valLeAdd r hr f hf x x' S := addBound_320 (mul_pos hK.sigPosAux hK.valuePos_3)
      (K.S.bGt.len.index a.q _ _ _ S (sigNeZero hM hvAux hr hf) (evalGtDep V x)
        (evalGtDep V x')).2.1
  top o x hx hw := by
    have h := htop (elimAux_102 c o) (x.map (depAux_129 c)) (elimAux_101 hc.adm o)
      (depForAllData_2 hc.adm hx) (depBound_20 hQ hw)
    rw [sm6.eval17] at h
    exact divLeIffLe_2 (mul_pos hK.sigPosAux hK.valuePos_3)
      (mul_nonneg (hK.valPos4 2).le hK.valuePos_3.le) h (mulLeSig hK hQ).1
  fromColsBound o x x' := addBound_421 (mul_pos hK.sigPosAux hK.valuePos_3)
      (K.S.bGt.twist.fromColsBound a.q (a.mv (elimAux_102 c o) • a.Λ) _ _ (evalGtDep V x)
        (evalGtDep V x')).2 (mulLeSig hK hQ).2
  valuationPrimesMulVecLin o b hb hf := leDivIffLe (mul_pos hK.sigPosAux hK.valuePos_3)
      (mul_nonneg (hK.valPos4 2).le hK.valuePos_3.le)
      (depCond_7 (elimAux_102 c o) (depAux_129 c b) (elimAux_101 hc.adm o) (depAux_100 hc.adm hb)
        (relativeInequalityAtEqElim (valueEqZero_111 hvAux hc) hc.small o b hb hf)) (mulLeSig hK hQ).1
  con r hr f hf := by
    obtain ⟨-, hplAux⟩ := hOneBound_44 r hr
    obtain ⟨hDepPos_3, hg0, hgQImpl⟩ := hplAux f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.sigPosAux.le
    obtain ⟨hNeA, hdvd⟩ := mulNeZeroPowNeZeroNe hM hvAux hc hr (hS r hr).1 hf
    have h := hcon (c r.z) f.ϖ (y r.z f.ϖ) (sigAux_7 s K f) (f.g * s.N)
      (G.sgEval T.dep {f.ϖ} * s.A - r.θ * s.N)
      (fun β => if G.InrD.submatId β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
      (hc.adm r.z) hDepPos_3 hNeA hdvd (hsh _ _ (mDivisibility_7 hvAux hr hf)).1 hgQImpl (sigBound_2 s K f hx0).1
      (sigBound_2 s K f hx0).2 (fun β => by simp only [Finset.mem_singleton])
    rw [← depEqSubmatrixEq (valueEqZero_111 hvAux hc) s f.ϖ f.g r.θ] at h
    exact divLeIffLe (mul_pos hK.sigPosAux hK.valuePos_3) h (mulLeSig hK hQ).1
  bLeFinrank r hr x x' hx hx' _ _ hw hβ hCutEqMin :=
    sumLeSig V s m hK hT honeA hQ hM hsh hvAux hS hc sigAux_8 diffExp hOneBound_44 hr x x' hx hx' hw hβ hCutEqMin

end Laws

end DepOrderReductionHypothesesCond

open DepOrderReductionHypothesesCond in
theorem hshapeEquivFin : DepCondLiouvilleCond_8 := by
  intro logMax_18 hshapeImpl A T K a V s m Q' M m₀ equivFin2 y e c hK hT honeA hQ hM hsh hvAux hS hc htop depCond_7 hcon
    sigAux_8
  obtain ⟨-, -, -, hOneBound_44, -⟩ := hshapeImpl T K s m hT hQ
  exact ⟨subDep_5 V s m hK hT honeA hQ hM hsh hvAux hS hc htop depCond_7 hcon sigAux_8
      (fun x => (logMax_18 x x).1) hOneBound_44,
    fun x => congrArg RLat.val (sm6.eval17 V.val (depAux_129 c) x).symm⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M90249 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard

private theorem linearIndependentAux_3 {K ι : Type} [Field K] [Finite ι]
    (c : ι → ℕ) (v : ι → ι → K) (hd : ∀ i, v i i = 1)
    (ho : ∀ i i', i' ≠ i → v i' i ≠ 0 → c i' < c i) : LinearIndependent K v := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg
  suffices h : ∀ m i, c i = m → g i = 0 from fun i => h _ i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi
    have hs := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
    rw [Finset.sum_eq_single i (fun i' _ hNeA => ?_) (by simp)] at hs
    · simpa [hd] using hs
    · by_cases hvAux : v i' i = 0
      · simp [hvAux]
      · rw [ih (c i') (hi ▸ ho i i' hNeA hvAux) i' rfl, zero_mul]

private theorem phaseGt {A : SmMask} {r : ℕ} (s : Fin r → A.psIdl) (T : Finset (Fin r))
    (P : A.PrA) : MatrixCond_2 P fun I I' : {I // I ⊆ T} => phaseAux s I.1 I'.1 := by
  refine linearIndependentAux_3 (fun I => I.1.card) _ (fun I => ?_)
    (fun I I' hNeA hvAux => ?_)
  · simp [Matrix.of_apply, phaseAux]
  · have hsub : I'.1 ⊆ I.1 := by
      by_contra h
      exact hvAux (by simp only [Matrix.of_apply, phaseAux, h, ↓reduceIte, map_zero,
        WittVector.zero_coeff])
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun h => hNeA (Subtype.ext h)⟩)

private def toFunSubset (r : ℕ) : Unit ≃ {I : Finset (Fin r) // I ⊆ ∅} where
  toFun _ := ⟨∅, Finset.Subset.refl _⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv I := Subtype.ext (Finset.subset_empty.mp I.2).symm

private def insertAux_6 {r : ℕ} (a : Fin r) (T : Finset (Fin r)) :
    {I // I ⊆ T} ⊕ {I // I ⊆ T} → {I // I ⊆ insert a T}
  | .inl I => ⟨I.1, I.2.trans (Finset.subset_insert a T)⟩
  | .inr I => ⟨insert a I.1, Finset.insert_subset_insert a I.2⟩

private theorem bijectiveInsert {r : ℕ} {a : Fin r} {T : Finset (Fin r)} (ha : a ∉ T) :
    Function.Bijective (insertAux_6 a T) := by
  have hI : ∀ I : {I // I ⊆ T}, a ∉ I.1 := fun I h => ha (I.2 h)
  constructor
  · rintro (I | I) (J | J) h <;> simp only [insertAux_6, Subtype.mk.injEq] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hI I (by rw [h]; exact Finset.mem_insert_self _ _)).elim
    · exact (hI J (by rw [← h]; exact Finset.mem_insert_self _ _)).elim
    · exact congrArg Sum.inr (Subtype.ext (by
        rw [← Finset.erase_insert (hI I), h, Finset.erase_insert (hI J)]))
  · intro K
    by_cases hK : a ∈ K.1
    · exact ⟨.inr ⟨K.1.erase a, Finset.subset_insert_iff.mp K.2⟩,
        Subtype.ext (Finset.insert_erase hK)⟩
    · exact ⟨.inl ⟨K.1, (Finset.subset_insert_iff_of_notMem hK).mp K.2⟩, rfl⟩

private def zModElim {r : ℕ} {a : Fin r} {T : Finset (Fin r)} (ha : a ∉ T) :
    {I // I ⊆ T} ⊕ {I // I ⊆ T} ≃ {I // I ⊆ insert a T} :=
  Equiv.ofBijective _ (bijectiveInsert ha)

private theorem phaseEq_3 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hI : a ∉ I) (hJA : a ∉ J) :
    phaseAux s I (insert a J) = s a * phaseAux s I J := by
  unfold phaseAux
  by_cases h : I ⊆ J
  · have h' : I ⊆ insert a J := (Finset.subset_insert_iff_of_notMem hI).mpr h
    simp only [h, h', ↓reduceIte, Finset.insert_sdiff_of_notMem _ hI]
    exact Finset.prod_insert fun h'' => hJA (Finset.mem_sdiff.mp h'').1
  · have h' : ¬I ⊆ insert a J := mt (Finset.subset_insert_iff_of_notMem hI).mp h
    simp only [h, h', ↓reduceIte, mul_zero]

private theorem phaseEq_4 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hI : a ∉ I) (hJA : a ∉ J) :
    phaseAux s (insert a I) (insert a J) = phaseAux s I J := by
  simp only [phaseAux, Finset.insert_subset_insert_iff hI, Finset.insert_sdiff_insert,
    Finset.sdiff_insert_of_notMem hJA]

private theorem phaseEqZero_2 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hJA : a ∉ J) : phaseAux s (insert a I) J = 0 := by
  have h : ¬insert a I ⊆ J := fun h => hJA (h (Finset.mem_insert_self a I))
  simp only [phaseAux, h, ↓reduceIte]

private theorem phaseEqInl {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {T : Finset (Fin r)} (ha : a ∉ T) (β l : {I // I ⊆ T} ⊕ {I // I ⊆ T}) :
    phaseAux s (zModElim ha β).1 (zModElim ha l).1 = matrixAux_31 Sum.inl Sum.inr (fun _ => s a)
      (inlInr_4 (fun I I' : {I // I ⊆ T} => phaseAux s I.1 I'.1)
        fun I I' : {I // I ⊆ T} => phaseAux s I.1 I'.1) β l := by
  have hI : ∀ I : {I // I ⊆ T}, a ∉ I.1 := fun I h => ha (I.2 h)
  simp only [zModElim, Equiv.ofBijective_apply, matrixAux_31]
  rcases β with I | I <;> rcases l with J | J <;>
    simp [insertAux_6, inlInr_4, phaseEq_3 s (hI I) (hI J),
      phaseEq_4 s (hI I) (hI J), phaseEqZero_2 s (hI J)]

/-- 逐点验证 L.CosDist z' w' o' D c。 -/
private theorem unfoldInjective (hB : BaseLiftCond) {A : SmMask} {n : ℕ} {L : LiftData A n}
    (hU : L.FieldEqSubmatrixCond) {𝒜 σ 𝒜' σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] (e : 𝒜 ≃ 𝒜') (f : σ ≃ σ')
    {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.psIdl} {o : σ → ℕ} {D : ℝ} {c : ℕ} (h : L.CosDist z w o D c)
    {z' : 𝒜' → ℝ} {w' : σ' → 𝒜' → A.psIdl} {o' : σ' → ℕ} (hz : ∀ l, z' (e l) = z l)
    (hw : ∀ α l, w' (f α) (e l) = w α l) (ho : ∀ α, o' (f α) = o α) :
    L.CosDist z' w' o' D c := by
  classical
  unfold LiftData.CosDist at h ⊢
  have h1 := (((hB L hU).2 z w).2 _ _ c h).2.1 f.symm f.symm.injective
    fun q hq => (hq (f.symm.surjective q.1)).elim
  have h2 := (((hB L hU).2 z (w ∘ f.symm)).2 _ _ c h1).2.2 e z' w' e.injective (funext hz)
    fun α v => (Fintype.sum_equiv e _ _ fun l => ?_).symm
  · have ha' : cardIffValEq (n := n) o' = fun q => cardIffValEq o (f.symm q.1, q.2) :=
      funext fun q => by simp only [cardIffValEq, ← ho, f.apply_symm_apply]
    rw [ha']
    exact h2
  · have := hw (f.symm α) l
    rw [f.apply_symm_apply] at this
    simp [this]

private theorem powBd35 (t j : ℕ) :
    (t + 1) ^ (j + 1) + (t + 1) ^ j ≤ (t + 1 + 1) ^ (j + 1) := by
  have h := Nat.pow_le_pow_left (Nat.le_succ (t + 1)) j
  rw [pow_succ, pow_succ]
  nlinarith

private theorem factorialBoundPolyEqLe (c₀ t k : ℕ) :
    (c₀ + 3) * (t + 1) ^ (k + 1) - 3 + ((c₀ + 3) * (t + 1) ^ k - 3) + 2 + 1 ≤
      (c₀ + 3) * (t + 1 + 1) ^ (k + 1) - 3 := by
  have h := Nat.mul_le_mul_left (c₀ + 3) (powBd35 t k)
  have h1 := Nat.one_le_pow k (t + 1) (by omega)
  have h2 : 3 ≤ (c₀ + 3) * (t + 1) ^ k := by nlinarith
  have h3 : 3 ≤ (c₀ + 3) * (t + 1) ^ (k + 1) := by
    have := Nat.one_le_pow (k + 1) (t + 1) (by omega)
    nlinarith
  rw [mul_add] at h
  generalize (c₀ + 3) * (t + 1) ^ (k + 1) = X at h h3 ⊢
  generalize (c₀ + 3) * (t + 1) ^ k = Y at h h2 ⊢
  generalize (c₀ + 3) * (t + 1 + 1) ^ (k + 1) = Z at h ⊢
  omega

/-- 以 (T.card + 1) ^ j 为上界。 -/
private theorem powersetLeCard {r : ℕ} (T : Finset (Fin r)) (j : ℕ) :
    (∑ I ∈ T.powerset, if I.card ≤ j then 1 else 0 : ℕ) ≤ (T.card + 1) ^ j := by
  induction T using Finset.induction_on generalizing j with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, zero_le,
      ↓reduceIte, zero_add, one_pow, le_refl]
  | insert a T ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha]
    have hc : (∑ I ∈ T.powerset, if (insert a I).card ≤ j then 1 else 0 : ℕ) =
        ∑ I ∈ T.powerset, if I.card + 1 ≤ j then 1 else 0 :=
      Finset.sum_congr rfl fun I hI => by
        rw [Finset.card_insert_of_notMem fun h => ha (Finset.mem_powerset.mp hI h)]
    rw [hc]
    cases j with
    | zero =>
      have h0 : (∑ I ∈ T.powerset, if I.card + 1 ≤ 0 then 1 else 0 : ℕ) = 0 :=
        Finset.sum_eq_zero fun I _ => by simp
      have h1 := ih 0
      rw [pow_zero] at h1 ⊢
      omega
    | succ j =>
      have h0 : (∑ I ∈ T.powerset, if I.card + 1 ≤ j + 1 then 1 else 0 : ℕ) =
          ∑ I ∈ T.powerset, if I.card ≤ j then 1 else 0 :=
        Finset.sum_congr rfl fun I _ => by simp only [Nat.add_le_add_iff_right]
      have h1 := ih (j + 1)
      have h2 := ih j
      have h3 := powBd35 T.card j
      omega

private theorem cardLePow_24 {r n : ℕ} (S : Finset (Fin r)) (j : ℕ) (hS : S.card ≤ r)
    (hj : j ≤ n) : ∑ I : {I // I ⊆ S}, (j - I.1.card) ≤ n * (r + 1) ^ n := by
  have h1 : ∀ I : {I // I ⊆ S}, j - I.1.card ≤ j * (if I.1.card ≤ j then 1 else 0) :=
    fun I => by split_ifs with h <;> omega
  calc ∑ I : {I // I ⊆ S}, (j - I.1.card)
      ≤ ∑ I : {I // I ⊆ S}, j * (if I.1.card ≤ j then 1 else 0) :=
        Finset.sum_le_sum fun I _ => h1 I
    _ = j * ∑ I ∈ S.powerset, (if I.card ≤ j then 1 else 0) := by
        rw [← Finset.mul_sum, Finset.sum_subtype S.powerset fun _ => Finset.mem_powerset]
    _ ≤ j * (S.card + 1) ^ j := Nat.mul_le_mul_left _ (powersetLeCard S j)
    _ ≤ n * (r + 1) ^ n := Nat.mul_le_mul hj
        ((Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_le_pow_right (by omega) hj))

private theorem cardEq_194 {r : ℕ} (S : Finset (Fin r)) :
    Fintype.card {I // I ⊆ S} = 2 ^ S.card := by
  rw [Fintype.card_of_subtype S.powerset fun _ => Finset.mem_powerset, Finset.card_powerset]

private theorem finsuppCountBound {n c₀ P U : ℕ} (hn : 0 < n) (hP : 1 ≤ P)
    (h : 100 * n ^ 2 * (c₀ + 1) * P ≤ U) : 8 * (n * P) + 12 + 2 * ((c₀ + 3) * P) ≤ U := by
  have hn2 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  have h1 : n * P ≤ n ^ 2 * (c₀ + 1) * P := by
    have : n ≤ n ^ 2 * (c₀ + 1) := hn2.trans (Nat.le_mul_of_pos_right _ (by omega))
    exact Nat.mul_le_mul_right _ this
  have h2 : (c₀ + 1) * P ≤ n ^ 2 * (c₀ + 1) * P := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h3 : 1 ≤ (c₀ + 1) * P := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h4 : (c₀ + 3) * P ≤ 3 * ((c₀ + 1) * P) := by nlinarith
  rw [mul_assoc, mul_assoc] at h
  rw [mul_assoc] at h1 h2
  omega

private theorem addBound_228 {A : SmMask} {n : ℕ} {L : LiftData A n} (hU : L.FieldEqSubmatrixCond) {H T : ℝ}
    {G : NumFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : SignVec L G c₀) : G.r + 1 ≤ L.U := by
  have h := hF.count.2
  have hn : n ≠ 0 := (hU.arithmeticAllDegreesFormLe.2.1).ne'
  have h1 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn _
  have h2 : 1 ≤ 100 * n ^ 2 * (c₀ + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc G.r + 1 ≤ (G.r + 1) ^ n := h1
    _ ≤ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ h2
    _ ≤ L.U := h

/-- 用多项式估计证明 L.x ≤ L.J - (G.ℓ + 4 * L.x) * m 等条件。 -/
private theorem smallBound {A : SmMask} {n : ℕ} {L : LiftData A n} (hU : L.FieldEqSubmatrixCond) {H T : ℝ}
    {G : NumFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : SignVec L G c₀) {m : ℕ} (hm : m ≤ G.r) :
    L.x ≤ L.J - (G.ℓ + 4 * L.x) * m ∧ L.J - (G.ℓ + 4 * L.x) * m ≤ L.J := by
  have hSigma : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithmeticAllDegreesFormLe.1
  have hxU : (L.U : ℝ) ≤ L.x := hU.size.2.2.2
  have hx0 : 0 ≤ L.x := by linarith
  have hH : 1 ≤ L.H := hU.size.2.2.1
  have pointsAux_13 : (L.U : ℝ) ^ 2 ≤ (L.U : ℝ) ^ 36 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hUx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have := hU.size.1
    have : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    nlinarith
  have hxJ : 4 * L.U * L.x ≤ 3 / 4 * L.J := by
    have h1 : (L.U : ℝ) ^ 2 * L.x ≤ (L.U : ℝ) ^ 36 * L.x := mul_le_mul_of_nonneg_right pointsAux_13 hx0
    have h2 : 100 * L.U * L.x ≤ (L.U : ℝ) ^ 2 * L.x := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSigma (by linarith)) hx0
    nlinarith
  have hℓ := G.weight
  have hSizeEq := hF.size.1
  have hm' : (m : ℝ) ≤ G.r := by exact_mod_cast hm
  have hr : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast addBound_228 hU hF
  have h1 : G.ℓ * m ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hm' hℓ.1
  have h2 : L.x * m ≤ L.x * G.r := mul_le_mul_of_nonneg_left hm' hx0
  have h3 : L.x * (G.r + 1) ≤ L.x * L.U := mul_le_mul_of_nonneg_left hr hx0
  have h4 : 0 ≤ (G.ℓ + 4 * L.x) * m := mul_nonneg (by linarith) (Nat.cast_nonneg m)
  constructor <;> nlinarith

private theorem submodEqBound {A : SmMask} {n : ℕ} {L : LiftData A n} (hU : L.FieldEqSubmatrixCond) {H T : ℝ}
    {G : NumFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : SignVec L G c₀) {i : ℕ}
    {I : Finset (Fin G.r)} (h : i + I.card ≤ G.r) :
    L.x ≤ smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I ∧
      smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I ≤ L.J := by
  have e : smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I =
      L.J - (G.ℓ + 4 * L.x) * ((i + I.card : ℕ) : ℝ) := by
    unfold smE
    push_cast
    ring
  rw [e]
  exact smallBound hU hF h

private theorem addLeTop_2Local90249 {ι : Type} [Fintype ι] (o : ι → ℕ) (z : ι → ℝ) (J : ℝ)
    (h0 : ∀ l, 0 ≤ z l) (hJA : ∀ l, z l ≤ J) :
    0 ≤ ∑ l, (o l : ℝ) * z l ∧ ∑ l, (o l : ℝ) * z l ≤ J * ((∑ l, o l : ℕ) : ℝ) := by
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (h0 l), ?_⟩
  rw [Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => by
    rw [mul_comm J]
    exact mul_le_mul_of_nonneg_left (hJA l) (Nat.cast_nonneg _)

private theorem lamBound_60 {κ lam J U D M c : ℝ} (hκ : κ ≤ 2 / 5 * lam ^ 2) (hJA : 0 ≤ J)
    (hU : 0 < U) (hD0 : 0 ≤ D) (hD : D ≤ J * (2 * M)) (hc : c ≤ U) (hM : 8 / 5 * M + 2 ≤ U) :
    2 * (κ * D + c * (lam ^ 2 * J / U)) ≤ U * lam ^ 2 * J := by
  have hΛ : 0 ≤ lam ^ 2 * J := mul_nonneg (sq_nonneg _) hJA
  have h1 : κ * D ≤ 2 / 5 * lam ^ 2 * (J * (2 * M)) :=
    mul_le_mul hκ hD hD0 (by positivity)
  have h2 : c * (lam ^ 2 * J / U) ≤ lam ^ 2 * J := by
    rw [← mul_div_assoc, div_le_iff₀ hU]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right hM hΛ
  nlinarith

/-- 用归纳法证明条件 CardCondHeightTransferCond_4。 -/
theorem sizeCastNonneg : CardCondHeightTransferCond_4 := by
  intro hB hO hM hSp hSB A n L hU H T G c₀ hF S
  have hx0 : 0 ≤ L.x := by linarith [hU.size.2.2.2, (show (0 : ℝ) ≤ L.U from Nat.cast_nonneg _)]
  have hJ0Aux : 0 ≤ L.J := by
    have := (smallBound hU hF (Nat.zero_le G.r)).1
    rw [Nat.cast_zero, mul_zero, sub_zero] at this
    linarith
  -- 对 S 作归纳，分别处理初始情形与归纳步骤。
  induction S using Finset.induction_on with
  | empty =>
    intro i j hi hj
    have hi' : i ≤ G.r := by simpa using hi
    have h1 := hF.base.2 i hi' j hj
    have hc : (c₀ + 3) * ((∅ : Finset (Fin G.r)).card + 1) ^ j - 3 = c₀ := by simp
    have hD : ∑ I : {I // I ⊆ (∅ : Finset (Fin G.r))}, ((j - I.1.card : ℕ) : ℝ) *
        smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1 =
        j * (L.J - (G.ℓ + 4 * L.x) * i) := by
      rw [← (toFunSubset G.r).sum_comp]
      simp [toFunSubset, smE]
    rw [hc, hD]
    exact unfoldInjective hB hU (toFunSubset G.r) (toFunSubset G.r) h1
      (fun _ => by simp [toFunSubset, smE])
      (fun _ _ => by simp [toFunSubset, phaseAux]) fun _ => by simp [toFunSubset]
  | insert a S ha ih =>
    intro i j hi hj
    have hct : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
    rw [hct] at hi ⊢
    rcases j with _ | k
    · have h0 := hSB L hU
        (fun I : {I // I ⊆ insert a S} => smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
        (fun I I' : {I // I ⊆ insert a S} => phaseAux G.s I.1 I'.1) 0 0 0
      have h1 := (h0.2 (h0.1 fun P => phaseGt G.s _ P)).1 0
        ((c₀ + 3) * (S.card + 1 + 1) ^ 0 - 3) le_rfl (Nat.zero_le _)
      simp only [Nat.zero_sub, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
      exact h1
    · have hX := ih i (k + 1) (by omega) hj
      have hY := ih (i + 1) k (by omega) (by omega)
      set realAux_2 := fun I : {I // I ⊆ S} =>
        smE (L.J - (G.ℓ + 4 * L.x) * (i : ℕ)) (G.ℓ + 4 * L.x) I.1 with maxNonneg_9
      set hLeSupOfLeLeftEq := fun I : {I // I ⊆ S} =>
        smE (L.J - (G.ℓ + 4 * L.x) * ((i + 1 : ℕ) : ℝ)) (G.ℓ + 4 * L.x) I.1 with hMap_293
      set hAsIdealEq := fun I I' : {I // I ⊆ S} => phaseAux G.s I.1 I'.1 with hwS
      set hImMono := fun I : {I // I ⊆ S} => k + 1 - I.1.card with hPrimrecSuccEqZero_7
      set hRatFuncEq := fun I : {I // I ⊆ S} => k - I.1.card with hAboveEqAboveBound
      set hElimEq_18 := ∑ I : {I // I ⊆ S}, ((k + 1 - I.1.card : ℕ) : ℝ) * realAux_2 I with hDX
      set ErgodicHeights := ∑ I : {I // I ⊆ S}, ((k - I.1.card : ℕ) : ℝ) * hLeSupOfLeLeftEq I with hPowEqLtTwoPowSelf_2
      set mvPBd4 := (c₀ + 3) * (S.card + 1) ^ (k + 1) - 3 with hcXImpl
      set ratFunc_6 := (c₀ + 3) * (S.card + 1) ^ k - 3 with hcY
      have hP1 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
      have hN := finsuppCountBound hU.arithmeticAllDegreesFormLe.2.1 hP1 hF.count.2
      have hSumSupp : ∑ I, hImMono I ≤ n * (G.r + 1) ^ n := cardLePow_24 S (k + 1) (by omega) hj
      have hsY : ∑ I, hRatFuncEq I ≤ n * (G.r + 1) ^ n := cardLePow_24 S k (by omega) (by omega)
      have hNLeAdd : n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_right _ hP1
      have hpX : (S.card + 1) ^ (k + 1) ≤ (G.r + 1) ^ n :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hj)
      have hSubLeMul : (S.card + 1) ^ k ≤ (G.r + 1) ^ n :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hPowEq_734 : mvPBd4 ≤ (c₀ + 3) * (G.r + 1) ^ n :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hpX)
      have hRatFuncEq_4 : ratFunc_6 ≤ (c₀ + 3) * (G.r + 1) ^ n :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hSubLeMul)
      have hcard : Fintype.card {I // I ⊆ S} ≤ 2 ^ G.r := by
        rw [cardEq_194]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hNBound_5 := hF.count.1
      have hRealEq_12 : ∀ I, L.x ≤ realAux_2 I ∧ realAux_2 I ≤ L.J := fun I =>
        submodEqBound hU hF (by have := Finset.card_le_card I.2; omega)
      have hPowerset : ∀ I, L.x ≤ hLeSupOfLeLeftEq I ∧ hLeSupOfLeLeftEq I ≤ L.J := fun I =>
        submodEqBound hU hF (by have := Finset.card_le_card I.2; omega)
      have hSumEq_66 : 0 ≤ hElimEq_18 ∧ hElimEq_18 ≤ L.J * ((∑ I, hImMono I : ℕ) : ℝ) :=
        addLeTop_2Local90249 hImMono realAux_2 L.J (fun I => hx0.trans (hRealEq_12 I).1) fun I => (hRealEq_12 I).2
      have hSumEq_88 : 0 ≤ ErgodicHeights ∧ ErgodicHeights ≤ L.J * ((∑ I, hRatFuncEq I : ℕ) : ℝ) :=
        addLeTop_2Local90249 hRatFuncEq hLeSupOfLeLeftEq L.J (fun I => hx0.trans (hPowerset I).1) fun I => (hPowerset I).2
      have hSumEqBy_10 : ((∑ I, hImMono I : ℕ) : ℝ) + ((∑ I, hRatFuncEq I : ℕ) : ℝ) ≤ 2 * (n * (G.r + 1) ^ n : ℕ) := by
        have : ∑ I, hImMono I + ∑ I, hRatFuncEq I ≤ 2 * (n * (G.r + 1) ^ n) := by omega
        exact_mod_cast this
      have hD : hElimEq_18 + ErgodicHeights ≤ L.J * (2 * (n * (G.r + 1) ^ n : ℕ)) := by nlinarith
      have unitAux_4 : (8 * (n * (G.r + 1) ^ n) + 12 : ℕ) ≤ (L.U : ℝ) := by
        exact_mod_cast (show 8 * (n * (G.r + 1) ^ n) + 12 ≤ L.U by omega)
      have hU0Aux : (0 : ℝ) < L.U := by exact_mod_cast (show 0 < L.U by omega)
      push_cast at unitAux_4
      have ep3 : L.SrLam (Sum.elim realAux_2 hLeSupOfLeLeftEq) (cardIffValEq (Sum.elim hImMono hRatFuncEq))
          (L.S.κ * (hElimEq_18 + ErgodicHeights) + ((mvPBd4 + ratFunc_6 + 1 : ℕ) : ℝ) * L.logA) (mvPBd4 + ratFunc_6) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [Fintype.card_sum]
          omega
        · rintro (I | I)
          · exact (hRealEq_12 I).1
          · exact (hPowerset I).1
        · have h := (hO L.S (Sum.elim hImMono hRatFuncEq) (by rintro (I | I) <;> simp [hPrimrecSuccEqZero_7, hAboveEqAboveBound] <;> omega)).2.1
          rw [Fintype.sum_sum_type] at h
          refine h.trans ?_
          exact_mod_cast (show ∑ I, hImMono I + ∑ I, hRatFuncEq I ≤ L.U by omega)
        · unfold LiftData.logA LiftData.top
          have hc : ((mvPBd4 + ratFunc_6 + 1 : ℕ) : ℝ) ≤ L.U := by
            exact_mod_cast (show mvPBd4 + ratFunc_6 + 1 ≤ L.U by omega)
          exact lamBound_60 hU.lam.2.2 hJ0Aux hU0Aux (add_nonneg hSumEq_66.1 hSumEq_88.1) hD hc
            (by push_cast; linarith)
        · omega
      have hclosedAux := ((hSB L hU realAux_2 hAsIdealEq hImMono hElimEq_18 mvPBd4).2 hX).2.2.2.2.2 hLeSupOfLeLeftEq hAsIdealEq hRatFuncEq ErgodicHeights ratFunc_6 ep3 hY
      have invLeInv : L.ParTest (Sum.elim realAux_2 hLeSupOfLeLeftEq) (Sum.elim hImMono hRatFuncEq) (hElimEq_18 + ErgodicHeights) (mvPBd4 + ratFunc_6 + 2) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Fintype.card_sum]
          omega
        · rintro (I | I)
          · exact (hRealEq_12 I).1
          · exact (hPowerset I).1
        · rintro (I | I) <;> simp [hPrimrecSuccEqZero_7, hAboveEqAboveBound] <;> omega
        · rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr]
          omega
        · rw [abs_of_nonneg (add_nonneg hSumEq_66.1 hSumEq_88.1)]
          have := mul_le_mul_of_nonneg_right
            (show (8 * (n * (G.r + 1) ^ n : ℕ) : ℝ) ≤ L.U by push_cast; linarith) hJ0Aux
          push_cast at hD this
          nlinarith
        · omega
      have hPl : InjectiveElimCond (Sum.inl : {I // I ⊆ S} → _) Sum.inr (Sum.elim hImMono hRatFuncEq) :=
        ⟨by rw [Sum.elim_inl_inr]; exact Function.injective_id,
          fun β => by simp only [Sum.elim_inl, Sum.elim_inr, hPrimrecSuccEqZero_7, hAboveEqAboveBound]; omega⟩
      have hZAux : L.MatAlg (Sum.elim realAux_2 hLeSupOfLeLeftEq) (inlInr_4 hAsIdealEq hAsIdealEq) Sum.inl Sum.inr (G.ℓ + 2 * L.x) :=
        hM L hU realAux_2 hLeSupOfLeLeftEq hAsIdealEq hAsIdealEq id id (G.ℓ + 2 * L.x) (by omega) fun N hN b =>
          ⟨fun l => if l = b then N else 0, fun l => by
            by_cases hl : l = b
            · subst hl
              simp only [↓reduceIte]
              calc |(N : ℝ)| * Real.exp (hLeSupOfLeLeftEq l + 2 * L.x)
                  ≤ Real.exp (G.ℓ + 2 * L.x) * Real.exp (hLeSupOfLeLeftEq l + 2 * L.x) :=
                    mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le
                _ = Real.exp (realAux_2 l) := by
                    rw [← Real.exp_add]
                    congr 1
                    simp only [maxNonneg_9, hMap_293, smE]
                    push_cast
                    ring
            · simp [hl, (Real.exp_pos _).le], fun α => by simp [natDeg, hwS, mul_comm]⟩
      have hlh : varLocalHeight (G.s a) ≤ G.ℓ := by
        unfold varLocalHeight
        rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
        exact max_le (Real.one_le_exp G.weight.1) (G.normLeHeight a)
      have hOneEq_12 : G.ℓ + 2 * L.x ≤ 2 * L.J := by
        have hr1 : (1 : ℝ) ≤ G.r := by exact_mod_cast Fin.pos a
        have h1 : G.ℓ ≤ G.ℓ * G.r := le_mul_of_one_le_right G.weight.1 hr1
        have h2 := (smallBound hU hF (le_refl G.r)).1
        have h3 : G.ℓ + 4 * L.x ≤ (G.ℓ + 4 * L.x) * G.r :=
          le_mul_of_one_le_right (by linarith [G.weight.1]) hr1
        linarith [G.weight.2, hF.size.1]
      have hElimEq_46 := hSp L hU (Sum.elim realAux_2 hLeSupOfLeLeftEq) (inlInr_4 hAsIdealEq hAsIdealEq) (Sum.elim hImMono hRatFuncEq) Sum.inl Sum.inr
        (G.s a) (G.ℓ + 2 * L.x) (hElimEq_18 + ErgodicHeights) (mvPBd4 + ratFunc_6 + 2) invLeInv hPl hZAux (by linarith) hOneEq_12
        (fun v hvAux => G.off a v (by exact_mod_cast hvAux)) hclosedAux
      have hmono := ((hSB L hU _ _ _ _ _).2 hElimEq_46).1 (hElimEq_18 + ErgodicHeights)
        ((c₀ + 3) * (S.card + 1 + 1) ^ (k + 1) - 3) le_rfl (factorialBoundPolyEqLe c₀ S.card k)
      have hI : ∀ I : {I // I ⊆ S}, (insert a I.1).card = I.1.card + 1 := fun I =>
        Finset.card_insert_of_notMem fun h => ha (I.2 h)
      have hz : ∀ l, smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) (zModElim ha l).1 =
          Sum.elim realAux_2 hLeSupOfLeLeftEq l := by
        rintro (I | I)
        · rfl
        · simp only [zModElim, Equiv.ofBijective_apply, insertAux_6, Sum.elim_inr, hMap_293,
            smE, hI]
          push_cast
          ring
      have ho : ∀ β, k + 1 - (zModElim ha β).1.card = Sum.elim hImMono hRatFuncEq β := by
        rintro (I | I)
        · rfl
        · simp only [zModElim, Equiv.ofBijective_apply, insertAux_6, Sum.elim_inr, hAboveEqAboveBound, hI]
          omega
      have hbalanced : ∑ K : {I // I ⊆ insert a S}, ((k + 1 - K.1.card : ℕ) : ℝ) *
          smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) K.1 = hElimEq_18 + ErgodicHeights := by
        rw [← (zModElim ha).sum_comp]
        simp_rw [ho, hz]
        rw [Fintype.sum_sum_type]
        rfl
      rw [hbalanced]
      exact unfoldInjective hB hU (zModElim ha) (zModElim ha) hmono hz
        (fun β l => phaseEqInl G.s ha β l) ho

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M15563 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard

private theorem houseLeExp {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    house (x : F) ≤ Real.exp (varLocalHeight x) := by
  unfold varLocalHeight
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem matrixCondGt_3 {A : SmMask} {C : Type} (ω : C → A.psIdl) (h : ∃ b, ω b = 1)
    (P : A.PrA) : MatrixCond_2 P (fun _ : Unit => ω) := by
  obtain ⟨b, hb⟩ := h
  unfold MatrixCond_2 IsFrame
  rw [linearIndependent_unique_iff]
  intro h0
  have h1 := congr_fun h0 b
  simp [hb] at h1

/-- 给出 a * Real.exp (z + 2 * x) 的上界。 -/
private theorem evalLeMax {a ℓ k r x z J H T Y f h : ℝ}
    (ha : a * Real.exp (ℓ * k) ≤ Real.exp T * h + Real.exp H) (hh : h ≤ Real.exp (Y + f))
    (hY : Y = J - z - f - T - (4 * r + 3) * x) (cardFinset : H + z + (4 * r + 3) * x ≤ J) (hx : 1 ≤ x)
    (hk : k ≤ r) :
    a * Real.exp (z + 2 * x) ≤ Real.exp (J - (ℓ + 4 * x) * k) := by
  have e1 : Real.exp T * Real.exp (Y + f) * Real.exp (z + 2 * x) =
      Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add, ← Real.exp_add, hY]
    ring_nf
  have e2 : Real.exp H * Real.exp (z + 2 * x) ≤ Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have e3A : 2 * Real.exp (J - (4 * r + 1) * x) ≤ Real.exp (J - 4 * x * k) := by
    have h2 : (2 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h3 : Real.exp (J - (4 * r + 1) * x) * Real.exp x ≤ Real.exp (J - 4 * x * k) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [Real.exp_pos (J - (4 * r + 1) * x)]
  have e4 : Real.exp (J - (ℓ + 4 * x) * k) = Real.exp (J - 4 * x * k) * Real.exp (-(ℓ * k)) := by
    rw [← Real.exp_add]
    ring_nf
  have e5 : a * Real.exp (z + 2 * x) =
      a * Real.exp (ℓ * k) * Real.exp (z + 2 * x) * Real.exp (-(ℓ * k)) := by
    rw [mul_assoc a, mul_assoc a, mul_comm (Real.exp (ℓ * k)), mul_assoc, ← Real.exp_add]
    simp
  have hT := Real.exp_pos T
  have hz := Real.exp_pos (z + 2 * x)
  rw [e5, e4]
  gcongr
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc a * Real.exp (ℓ * k) * Real.exp (z + 2 * x)
      ≤ (Real.exp T * h + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ (Real.exp T * Real.exp (Y + f) + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ Real.exp (J - 4 * x * k) := by nlinarith

/-- 用归纳法证明和的比较关系。 -/
private theorem elimGt_35 (cardFinset_4 : NumFieldExpCond_2) (cardFinset_2 : BaseCardCond) {A : SmMask} {n : ℕ}
    (L : LiftData A n) (hU : L.FieldEqSubmatrixCond) {H T : ℝ} (G : NumFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T)
    (hbase : L.Base (3 * L.x)) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.psIdl) (z D : ℝ)
    (c j : ℕ) (hcard : 2 ^ G.r + Fintype.card C + 2 ≤ L.N)
    (hbig : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (smE L.J (G.ℓ + 4 * L.x)) (fun _ => z) l)
    (hj : j + 1 ≤ n) (hn : 4 * n ≤ L.U) (hc : c + 7 * j + 10 ≤ L.U)
    (hJA : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J) (hx : 0 ≤ L.x) (realAux_118 : L.x ≤ (L.U : ℝ) ^ 15 * L.x)
    (hD : 0 ≤ D - j * (L.J - 5 * L.x)) (hDU : 4 * D ≤ L.U * L.J)
    (h0 : L.CosDist (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (inlInr_4 (fun _ : Unit => phaseAux G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j) fun _ : Unit => j + 1) D c) :
    ∀ k ≤ j, L.CosDist (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (inlInr_4 (fun _ : Unit => phaseAux G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1) (D - k * (L.J - 5 * L.x))
      (c + 7 * k) := by
  have hByEq_244 : varLocalHeight (1 : A.psIdl) ≤ L.J := by
    have h1 := (cardFinset_4 (1 : A.psIdl) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  have hcardS : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have isCM4 : 0 ≤ L.J - 5 * L.x := by linarith
  intro k
  -- 对 k 作归纳，分别处理初始情形与归纳步骤。
  induction k with
  | zero =>
    intro _
    simpa using h0
  | succ k succAux_15 =>
    intro hk
    have hValueEqZero_15 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
    have hLogEqBy_96 : 0 ≤ D - k * (L.J - 5 * L.x) := by
      have h1 := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ j by linarith) isCM4
      linarith
    have hValueEqZero_19 : D - k * (L.J - 5 * L.x) ≤ D := by
      have h1 : 0 ≤ (k : ℝ) * (L.J - 5 * L.x) := mul_nonneg (by positivity) isCM4
      linarith
    have h := cardFinset_2 L hU hbase (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (inlInr_4 (fun _ : Unit => phaseAux G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1) (.inl ()) 1 (L.J - 5 * L.x)
      (D - k * (L.J - 5 * L.x)) (c + 7 * k)
      ⟨by rw [hcardS]; omega, hbig, by rintro (_ | _) <;> simp <;> omega,
        by simp [Fintype.sum_sum_type]; omega, by rw [abs_of_nonneg hLogEqBy_96]; linarith, by omega⟩
      (by rw [hcardS]; omega) (by simp [Fintype.sum_sum_type]; omega) (by simp; omega)
      one_ne_zero hByEq_244 (by linarith) (by linarith) (fun N hN => ⟨Pi.single (.inl ∅) N,
        fun l => ?_, fun β => ?_⟩) (succAux_15 (by omega))
    · have hupd : Function.update (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1)
          (.inl ()) (Sum.elim (fun _ : Unit => j - k) (fun _ : Unit => j + 1) (.inl ()) - 1) =
          Sum.elim (fun _ : Unit => j - (k + 1)) fun _ : Unit => j + 1 := by
        funext β
        rcases β with ⟨⟩ | ⟨⟩
        · simp [Function.update]
          omega
        · simp [Function.update]
      rw [hupd] at h
      convert h using 1
      push_cast
      ring
    · by_cases hl : l = .inl ∅
      · subst hl
        have h1 : |(N : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (L.J - 5 * L.x) *
            Real.exp (5 * L.x) := by gcongr
        rw [← Real.exp_add, sub_add_cancel] at h1
        simpa [smE] using h1
      · simp [hl, Real.exp_nonneg]
    · rcases β with ⟨⟩ | ⟨⟩ <;>
        simp [natDeg, inlInr_4, Pi.single_apply, phaseAux]

private theorem addGt_178 (cardFinset_3 : MatrixCondCond_2) {A : SmMask} {n : ℕ} (L : LiftData A n)
    (hU : L.FieldEqSubmatrixCond) {H T : ℝ} (G : NumFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T) {C : Type} [Fintype C]
    [DecidableEq C] (ω : C → A.psIdl) (z D : ℝ) (c j : ℕ) (hcard : 2 ^ G.r + Fintype.card C ≤ L.N)
    (hbig : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (smE L.J (G.ℓ + 4 * L.x)) (fun _ => z) l)
    (hj : j + 1 ≤ n) (hn : 2 * n ≤ L.U)
    (h0 : L.CosDist (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (inlInr_4 (fun _ : Unit => phaseAux G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - j) fun _ : Unit => j + 1) D c) :
    L.CosDist (fun _ : C => z) (fun _ : Unit => ω) (fun _ => j + 1) D (c + 1) := by
  have hcardS : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have mulLeAdd := ((cardFinset_3 L hU _ _ _ _ _).2 h0).2.2.2.1 (τ := Unit) Sum.inr Sum.inr_injective (by
    rintro (⟨⟩ | ⟨⟩) h
    · simp
    · exact absurd ⟨(), rfl⟩ h)
  exact ((cardFinset_3 L hU _ _ _ _ _).2 mulLeAdd).2.2.2.2.1 (𝒜' := C) Sum.inr
    (fun _ : Unit => ω) Sum.inr_injective
    (by intro α v; simp [natDeg, Fintype.sum_sum_type, inlInr_4])
    hbig (by rw [hcardS]; omega) (by intro; simp; omega) (by simp; omega)

private theorem powBoundAux_652 {A : SmMask} {n : ℕ} (L : LiftData A n) (hU : L.FieldEqSubmatrixCond) :
    (100 : ℝ) ≤ L.U ∧ (1 : ℝ) ≤ n ∧ 10 * (n : ℝ) ≤ L.U ∧ (L.U : ℝ) ≤ L.x ∧
      100 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J ∧ (L.U : ℝ) * L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
  have hSigma : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithmeticAllDegreesFormLe.1
  have hUx : (L.U : ℝ) ≤ L.x := hU.size.2.2.2
  have hx0 : 0 ≤ L.x := by linarith
  have h1 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 36 := by
    have h2 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 21 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : (L.U : ℝ) ^ 36 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 21 := by ring
    rw [h3]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ L.U by linarith) 15]
  have h4 := mul_le_mul_of_nonneg_right h1 hx0
  have h5 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := mul_nonneg (by positivity) (by linarith [hU.size.2.2.1])
  have h6Aux : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  refine ⟨hSigma, by exact_mod_cast hU.arithmeticAllDegreesFormLe.2.1, by exact_mod_cast hU.arithmeticAllDegreesFormLe.2.2, hUx, ?_, ?_⟩
  · nlinarith [hU.size.1]
  · have h7 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
    exact mul_le_mul_of_nonneg_right h7 hx0

/-- 用归纳法证明条件 CardCondHeightTransferCond。 -/
theorem hcardPowBound : CardCondHeightTransferCond := by
  intro cardFinset_4 argumentAux_35 cardFinset_5 matrixCond_92 cardFinset_2 argumentAux_25 cardFinset_3 A n L hU H T G c₀ hScEqBy C _ _ ω z honeA
    hω hcard hxz hzJ
  obtain ⟨hSigma, hn1, hnU, hUx, hJx, hPowEqBy_27⟩ := powBoundAux_652 L hU
  have hx0 : 0 ≤ L.x := by linarith
  have hxU : L.x ≤ (L.U : ℝ) * L.x := by nlinarith
  have hJ0Aux : 0 ≤ L.J := by linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := hU.lam.2.2
  have hFLNePoly : 0 ≤ logFinrank_2 A.F := (cardFinset_4 (1 : A.psIdl) 1).2.2.2.2.2.2.2.1
  have hSizeEq : 4 * H ≤ L.J := hScEqBy.size.1
  have hT0Aux : 0 ≤ T := hScEqBy.size.2.1
  have hMap_7 : 4 * ((n : ℝ) ^ 5 * logAux_4 A.F + logFinrank_2 A.F + 2 * T) ≤ L.J :=
    hScEqBy.size.2.2.1
  have hdSImpl : 0 ≤ (n : ℝ) ^ 5 * logAux_4 A.F := mul_nonneg (by positivity) hScEqBy.size.2.2.2
  have hn0Aux : 0 < n := hU.arithmeticAllDegreesFormLe.2.1
  have hr : 100 * (G.r + 1) ≤ L.U := by
    have h1 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow (by omega) _
    have h2 : (G.r + 1) ^ n ≤ n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have h3 := hScEqBy.count.2
    nlinarith
  have hrx : 100 * (((G.r : ℝ) + 1) * L.x) ≤ L.U * L.x := by
    have h1 : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast hr
    nlinarith
  have hℓ : 0 ≤ G.ℓ ∧ G.ℓ * G.r ≤ H := G.weight
  obtain ⟨M, hM⟩ : ∃ M, n * (c₀ + 1) * (G.r + 1) ^ n = M := ⟨_, rfl⟩
  have hMaxEqMaxLe : n ≤ M := by
    rw [← hM, mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hMU : 100 * (n * M) ≤ L.U := by
    rw [← hM]
    linarith [hScEqBy.count.2]
  have hAddEqAddComm : 30 * n * (c₀ + 1) * (G.r + 1) ^ n = 30 * M := by rw [← hM]; ring
  have e12Impl : 12 * n * (c₀ + 1) * (G.r + 1) ^ n = 12 * M := by rw [← hM]; ring
  have hcardS : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have cardAux_137 : ∀ I : Finset (Fin G.r), (I.card : ℝ) ≤ G.r := fun I => by
    exact_mod_cast (by simpa using Finset.card_le_univ I)
  have maxNonneg_9 : ∀ I : Finset (Fin G.r), L.x ≤ smE L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have a1 := mul_le_mul_of_nonneg_left (cardAux_137 I) hℓ.1
    have a2 := mul_le_mul_of_nonneg_left (cardAux_137 I) hx0
    unfold smE
    nlinarith
  have hbig : ∀ l : Finset (Fin G.r) ⊕ C,
      L.x ≤ Sum.elim (smE L.J (G.ℓ + 4 * L.x)) (fun _ : C => z) l := by
    rintro (I | b)
    exacts [maxNonneg_9 I, hxz]
  have hByEq_244 : varLocalHeight (1 : A.psIdl) ≤ L.J := by
    have h1 := (cardFinset_4 (1 : A.psIdl) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  rw [hAddEqAddComm]
  intro j
  -- 对 j 作归纳，分别处理初始情形与归纳步骤。
  induction j with
  | zero =>
    intro _
    have h0 := (cardFinset_3 L hU (fun _ : C => z) (fun _ : Unit => ω) 0 0 0).1
      (matrixCondGt_3 ω honeA)
    simp only [Nat.cast_zero, zero_mul]
    exact h0
  | succ j ih =>
    intro hj
    have hjR : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hY := ih (by omega)
    rw [show j * (30 * M) = 30 * (j * M) by ring] at hY
    rw [show (j + 1) * (30 * M) = 30 * (j * M) + 30 * M by ring]
    have hX := argumentAux_25 L hU G c₀ hScEqBy (j + 1) hj
    rw [e12Impl] at hX
    have hJLeM : j * M + M ≤ n * M := by
      have := Nat.mul_le_mul_right M hj
      linarith [Nat.succ_mul j M]
    set E := (n : ℝ) ^ 5 * logAux_4 A.F + logFinrank_2 A.F + 2 * T with hE
    set logFinrank_13 := L.J - z - logFinrank_2 A.F - T - (4 * (G.r : ℝ) + 3) * L.x with hGerm
    have hAddEqMulNonneg_2 : 0 ≤ (4 * (G.r : ℝ) + 3) * L.x := by positivity
    have hPowEq_223 : L.U ^ 15 * L.x ≤ logFinrank_13 := by linarith
    have hMulEq_127 : logFinrank_13 ≤ 2 * L.J := by linarith
    have cardFinset : H + z + (4 * (G.r : ℝ) + 3) * L.x ≤ L.J := by linarith
    have hZAux := cardFinset_5 L hU (smE L.J (G.ℓ + 4 * L.x)) (fun _ : C => z)
      (fun _ : Unit => phaseAux G.s ∅) (fun _ : Unit => ω) (fun _ : Unit => ()) (fun _ : Unit => ())
      logFinrank_13 (by simp only [Fintype.card_finset, Fintype.card_fin]; omega) (by
        intro N hN b
        obtain ⟨c, hc, hwt⟩ := G.lift ((N : A.psIdl) * ω b)
        refine ⟨c, fun I => ?_, fun α => ?_⟩
        · have hlh : varLocalHeight ((N : A.psIdl) * ω b) ≤ logFinrank_13 + logFinrank_2 A.F := by
            have h1 := (cardFinset_4 (N : A.psIdl) (ω b)).2.2.1
            have h2 := (cardFinset_4 (1 : A.psIdl) 1).2.2.2.2.2.2.1 N logFinrank_13 (by linarith [hPowEq_223]) hN
            linarith [hω b]
          exact evalLeMax (hwt I) ((houseLeExp _).trans (Real.exp_le_exp.mpr hlh)) hGerm cardFinset
            (by linarith) (cardAux_137 I)
        · have h1 : natDeg (fun _ : Unit => phaseAux G.s ∅) α c = (N : A.psIdl) * ω b := by
            rw [← hc]
            exact Finset.sum_congr rfl fun l _ => mul_comm _ _
          rw [h1]
          simp)
    have real56 := mul_le_mul_of_nonneg_right hnU hJ0Aux
    have hMulLeMulOfNonnegRightEq_32 := mul_le_mul_of_nonneg_right hn1 hJ0Aux
    have hLogEqBy_288 : 0 ≤ ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logAux_4 A.F + T) := by
      positivity
    have hDX : ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logAux_4 A.F + T) ≤
        n * L.J + L.J / 4 := by
      push_cast
      linarith [mul_le_mul_of_nonneg_right hjR hJ0Aux]
    have hEEq_2 : z + E ≤ L.J / 2 := by linarith
    have hAddEqMulNonneg_10 : 0 ≤ (j : ℝ) * (z + E) := mul_nonneg (by positivity) (by linarith)
    have hPowEqLtTwoPowSelf_2 : (j : ℝ) * (z + E) ≤ n * (L.J / 2) :=
      mul_le_mul (by linarith) hEEq_2 (by linarith) (by linarith)
    have hDs : 4 * (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logAux_4 A.F + T) +
        (j : ℝ) * (z + E)) ≤ L.U * L.J := by
      linarith
    have hsum : L.CosDist (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
        (inlInr_4 (fun _ : Unit => phaseAux G.s ∅) fun _ : Unit => ω)
        (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j)
        (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logAux_4 A.F + T) + (j : ℝ) * (z + E))
        (12 * M + 30 * (j * M) + 2) := by
      refine ((cardFinset_3 L hU _ _ _ _ _).2 hX).2.2.2.2.2 _ _ _ _ _ ?_ hY
      refine ⟨?_, hbig, ?_, ?_, ?_⟩
      · rw [hcardS]
        omega
      · refine ((argumentAux_35 L.S (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j)
          (by rintro (_ | _) <;> simp <;> omega)).2.1).trans ?_
        have h1 : (∑ α, (Sum.elim (fun _ : Unit => j + 1) (fun _ : Unit => j) α) : ℕ) ≤ L.U := by
          simp [Fintype.sum_sum_type]
          omega
        exact_mod_cast h1
      · have hΛ : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by positivity
        have hc : ((12 * M + 30 * (j * M) + 1 : ℕ) : ℝ) ≤ 3 / 10 * L.U := by
          have h2 : ((10 * (12 * M + 30 * (j * M) + 1) : ℕ) : ℝ) ≤ ((3 * L.U : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 10 * (12 * M + 30 * (j * M) + 1) ≤ 3 * L.U)
          push_cast at h2 ⊢
          linarith
        have hInfinitePlaceEq_2 : (0 : ℝ) < L.U := by linarith
        have hl : ((12 * M + 30 * (j * M) + 1 : ℕ) : ℝ) * L.logA ≤
            3 / 10 * ((L.S.lam : ℝ) ^ 2 * L.J) := by
          unfold LiftData.logA
          calc _ ≤ 3 / 10 * L.U * ((L.S.lam : ℝ) ^ 2 * L.J / L.U) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
            _ = _ := by field_simp
        have hk := mul_le_mul_of_nonneg_right hκ
          (add_nonneg hLogEqBy_288 hAddEqMulNonneg_10)
        have hk' := mul_le_mul_of_nonneg_left hDs (show 0 ≤ (L.S.lam : ℝ) ^ 2 by positivity)
        have extAux := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L.U by linarith) hΛ
        unfold LiftData.top
        linarith
      · omega
    have hLogNonneg_4 : 0 ≤ ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logAux_4 A.F + T) +
        (j : ℝ) * (z + E) := add_nonneg hLogEqBy_288 hAddEqMulNonneg_10
    have hSphereMem := matrixCond_92 L hU (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (inlInr_4 (fun _ : Unit => phaseAux G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j) (.inl ()) (.inr ()) logFinrank_13
      (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logAux_4 A.F + T) + (j : ℝ) * (z + E))
      (12 * M + 30 * (j * M) + 2) ⟨by rw [hcardS]; omega, hbig,
      by rintro (_ | _) <;> simp <;> omega, by simp [Fintype.sum_sum_type]; omega,
      by rw [abs_of_nonneg hLogNonneg_4]; exact hDs, by omega⟩ rfl hZAux hPowEq_223 hMulEq_127 hsum
    have hswap : (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j) ∘
        Equiv.swap (Sum.inl ()) (Sum.inr ()) = Sum.elim (fun _ : Unit => j) fun _ => j + 1 := by
      funext β
      rcases β with ⟨⟩ | ⟨⟩ <;> simp
    rw [hswap] at hSphereMem
    have hDj : ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logAux_4 A.F + T) +
        (j : ℝ) * (z + E) - logFinrank_13 - j * (L.J - 5 * L.x) =
        ((j : ℝ) + 1) * (z + E) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x := by
      rw [hGerm, hE]
      push_cast
      ring
    have hAddEq_304 : 0 ≤ ((j : ℝ) + 1) * (z + E) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x :=
      (add_nonneg) (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) hx0)
    have hlowAux := elimGt_35 cardFinset_4 cardFinset_2 L hU G hScEqBy.base.1 ω z _ _ j (by omega) hbig hj
      (by omega) (by omega) (by linarith) hx0 (by linarith) (by rw [hDj]; exact hAddEq_304)
      (by linarith) hSphereMem j le_rfl
    have hvar := addGt_178 cardFinset_3 L hU G ω z _ _ j (by omega) hbig hj (by omega) hlowAux
    have hsub := ((cardFinset_3 L hU _ _ _ _ _).2 hvar).2.1
    refine ((cardFinset_3 L hU _ _ _ _ _).2 hsub).1 _ _ ?_ (by omega)
    have hPowBound_74 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by
      have h1 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
      have h2 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by
        have : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast hr
        linarith
      exact mul_le_mul_of_nonneg_right (h2.trans h1) hx0
    push_cast at hDj ⊢
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

import Conjectures.Goldbach.AlreadFourTerm.Abc.VanishingBounds
import Conjectures.Goldbach.AlreadFourTerm.Abc.TranslationWeights
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M63502 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
theorem xLtPow_2 : ∀ x : ℕ, x < 2 ^ x
  | 0 => Nat.one_pos
  | x + 1 => by
    have h := xLtPow_2 x
    rw [pow_succ]
    linarith
theorem powLeLog_30 (Q : ℕ) : Q ^ 19 ≤ 2 ^ (19 * (Nat.log 2 Q + 1)) := by
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) Q).le 19
theorem logLePow_69 {Q : ℕ} (hQ : 16 ≤ Q) : 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 ≤ Q ^ 50 := by
  have h1 : 2 ^ (Nat.log 2 Q + 1) ≤ 2 * Q := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h2 : 2 ^ 39 ≤ Q ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left hQ 12)
  have h3 : 2 * (19 * (Nat.log 2 Q + 1)) = (Nat.log 2 Q + 1) * 38 := by ring
  calc 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 = (2 ^ (Nat.log 2 Q + 1)) ^ 38 * 2 := by
        rw [h3, pow_mul]
    _ ≤ (2 * Q) ^ 38 * 2 := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left h1 38)
    _ = 2 ^ 39 * Q ^ 38 := by ring
    _ ≤ Q ^ 12 * Q ^ 38 := Nat.mul_le_mul_right _ h2
    _ = Q ^ 50 := by ring
theorem logLeMul_33 {Q : ℕ} (hQ : 1 ≤ Q) : 2 * (19 * (Nat.log 2 Q + 1)) ≤ 38 * Q := by
  have h : Nat.log 2 Q < Q := (xLtPow_2 _).trans_le (Nat.pow_log_le_self 2 (by omega))
  omega
set_option maxRecDepth 8192 in
theorem depUnfold : DepCondCond_4 := by
  intro varArith arithmeticCond liouvilleAux_15 liouvilleAux_11 liouvilleAux_16 A d n ι _ _ K dep τ hN hS R q m hG
  unfold LamMatrixCond_2
  intro y e separableAux_20 he mainAux_3
  have hML : LowMidMonoBotData K := arithmeticCond K hN
  obtain ⟨psumAux, -, -⟩ := liouvilleAux_15 K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := psumAux
  obtain ⟨-, -, -, -, argumentAux_49, -, -, argumentAux_53, -⟩ := varArith.cardBd
  have withTopAux_4 : UnivFilterH.SmBd2 K.S R.I (g • y) e ((K.Q : ℝ) ^ 10 * K.μ + 1) := by
    have h := argumentAux_53 K.S R.I R.F g⁻¹ y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) 1 mainAux_3
      (liouvilleAux_11 K dep τ hN hS R q m g hoff)
    rwa [inv_inv] at h
  have hk1Aux := powLeLog_30 K.Q
  have hk2Aux := logLePow_69 (le_trans (by norm_num) hN.hLe_4)
  have hk3 := logLeMul_33 (le_trans (by norm_num) hN.hLe_4)
  generalize 19 * (Nat.log 2 K.Q + 1) = k at hk1Aux hk2Aux hk3
  have hk1' : (K.Q : ℝ) ^ 19 ≤ 2 ^ k := by exact_mod_cast hk1Aux
  have hMapMulEq_2 : (2 : ℝ) ^ (2 * k) * 2 ≤ (K.Q : ℝ) ^ 50 := by exact_mod_cast hk2Aux
  have hAddEqHk : ((2 * k : ℕ) : ℝ) ≤ 38 * K.Q := by exact_mod_cast hk3
  have hNNRealEqBy : Real.sqrt 2 ^ (2 * k) = 2 ^ k := by
    rw [pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hZAux := hML.mv g y separableAux_20.1
  have hMain_2 : K.SubmodSubmodCondCond (g • y) := hZAux.2.2.2.2 separableAux_20
  have hY : 0 ≤ radius y.negShift := valNN _
  have isLtAux_6 : 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.S.ratFuncSubmodule :=
    calc 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 50 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ ((le_mul_of_one_le_right (Nat.zero_le _) (by norm_num)).trans hk2Aux)
      _ = K.Q ^ 60 * K.ρ := by ring
      _ ≤ K.S.ratFuncSubmodule := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.matrixZModEqPow
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.valuePos_12.le (one_le_mul_of_one_le_of_one_le (hN.oneLeLam 10) hρ)
  have hc : 2 * K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.lamBinEnt.trans (div_le_self hN.valuePos_3.le (hN.oneLeLam 60))).trans hN.low.2.2.1).trans hX
  have hMaxBound_2 : (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + 2 * K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) ^ 2) ≤ K.S.TrdegOverCondition :=
    calc (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + 2 * K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) ^ 2)
        ≤ (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + (K.Q : ℝ) ^ 10 * K.ρ * K.D₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((2 : ℝ) ^ (2 * k) * 2) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 50 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) :=
          mul_le_mul_of_nonneg_right hMapMulEq_2 (by linarith [hN.valuePos_12])
      _ = (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.TrdegOverCondition := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + 2 * ((2 * k : ℕ) : ℝ) * K.S.lamBinEntropy_2 < K.S.W.card := by
    apply hN.xLtCard
    have e1 : (K.Q : ℝ) ^ 10 + 1 + 76 * K.Q ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.powLeF (i := 1) (j := 10) (by norm_num)
      have a2 := hN.powLeF (i := 10) (j := 60) (by norm_num)
      have a3 := hN.oneLeLam 10
      rw [pow_one] at a1
      linarith [hN.starPos]
    have e2 : 2 * ((2 * k : ℕ) : ℝ) * K.S.lamBinEntropy_2 ≤ 2 * (38 * K.Q) * K.μ :=
      mul_le_mul (by linarith) hN.lamBinEntropy_2.2.1 hN.lamBinEntropy_2.1 (by positivity)
    have e3A := mul_le_mul_of_nonneg_right e1 hN.valueNonneg_10
    linarith [hN.oneBound_22]
  have ha : 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.powBd2 8).le hN.lamStrictBd.le) hN.valuePos_3.le
  have ha' : 0 ≤ K.erA 60 * K.J := mul_nonneg (hN.valPos4 60).le hN.valuePos_3.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.valuePos_3.le (hN.powBd2 60).le
  have main : -logAux_2 d q (R.homCoords q m) (g • y) ≤
      ((K.Q : ℝ) ^ 8 * K.lam * K.J / Real.sqrt 2 ^ (2 * k) + 2 * (K.erA 60 * K.J)) * radius (g • y).negShift +
        4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.erA 60 * K.J)) * (e + K.S.algIndepEqZero) +
        K.J / (K.Q : ℝ) ^ 60 :=
    argumentAux_49 K.S R.I _ _ _ _ (liouvilleAux_16 K dep τ hN hS R q m hG) ha ha' hμ hN.lamBinEntropy_2.1 (2 * k) (g • y)
      (K.Q ^ 10 * K.ρ) _ e _ hMain_2.1 hMain_2.2.1 hMain_2.2.2 isLtAux_6 hMaxBound_2 withTopAux_4 he hcard
  rw [hNNRealEqBy, hZAux.2.1] at main
  have hvol : (A.pl q).intE (R.homCoords q m) = 0 := ((A.pl q).intgIdL ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have hIntegralEqEq_2 : (A.pl q).intE (g • R.homCoords q m) = 0 := (A.intE3 q g _).1.trans hvol
  have cofNorm : logAux_2 d q (g • R.homCoords q m) (g • y) = logAux_2 d q (R.homCoords q m) y :=
    (varArith.exact.t1 A d q g (R.homCoords q m)).2.2.1 y separableAux_20.1
  have hT2Impl := (varArith.exact.t2 A d q (g • R.homCoords q m) (R.homCoords q m) hIntegralEqEq_2 hvol).2.1 (g • y)
  rw [hZAux.2.1] at hT2Impl
  have diffExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hLogLeL : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.logDetEqMax.1])
  have hLe : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.erA 11 * K.J := by
    have h1 := RealDep.LamLowDepData.mulEqAdd_2 (K := K) 0
    have h2 := hN.powEq_4 (a := 2) (i := 11) (j := 13) rfl
    rw [RealDep.LamLowDepData.lamEq_3] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.erA 13) * K.J := by rw [h1]; ring
      _ = 2 * K.erA 11 * K.J := by rw [h2]
  have homMove : Real.log (q : ℕ) * (radius y.negShift * dist (g • R.homCoords q m) (R.homCoords q m)) ≤ 2 * K.erA 11 * K.J * radius y.negShift :=
    calc Real.log (q : ℕ) * (radius y.negShift * dist (g • R.homCoords q m) (R.homCoords q m))
        ≤ Real.log (q : ℕ) * (radius y.negShift * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) diffExp
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * radius y.negShift := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * radius y.negShift :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLogLeL
            (mul_nonneg (by positivity) hN.lamStrictBd.le)) hY
      _ = 2 * K.erA 11 * K.J * radius y.negShift := by rw [hLe]
  have s1 : -logAux_2 d q (R.homCoords q m) y ≤ -logAux_2 d q (R.homCoords q m) (g • y) + 2 * K.erA 11 * K.J * radius y.negShift := by
    have := (abs_le.1 hT2Impl).1
    rw [cofNorm] at this
    linarith
  have hAevalGtElim : (K.Q : ℝ) ≠ 0 := hN.starPos.ne'
  have c0 : (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k ≤ K.erA 11 * K.J :=
    calc (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / (K.Q : ℝ) ^ 19 :=
          div_le_div_of_nonneg_left ha (hN.powBd2 19) hk1'
      _ = K.erA 11 * K.J := by
          rw [RealDep.LamLowDepData.lamEq_4]
          field_simp
  have c1 : ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k + 2 * (K.erA 60 * K.J) + 2 * K.erA 11 * K.J) * radius y.negShift ≤
      K.erA 10 * K.J * radius y.negShift := by
    apply mul_le_mul_of_nonneg_right _ hY
    have a1 := hN.mulBoundAux_6 (i := 11) (j := 60) (by norm_num)
    have a2 := hN.mulBoundAux_6 (i := 10) (j := 11) (by norm_num)
    have a3 : K.erA 60 * K.J ≤ K.erA 11 * K.J := mul_le_mul_of_nonneg_right (hN.powLeLeOneInvPosLe (by norm_num)) hN.valuePos_3.le
    have a4A : 100 * (K.erA 11 * K.J) ≤ K.erA 10 * K.J := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right a2 hN.valuePos_3.le
    have ackBd2 := hN.valPos4 11
    nlinarith [hN.valuePos_3]
  have hB : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.erA 60 * K.J)) ≤
      (K.Q : ℝ) ^ 11 * K.lam * K.J := by
    have hP : 0 < K.lam * K.J := mul_pos hN.lamStrictBd hN.valuePos_3
    have b1A : (K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.erA 60 * K.J) ≤ 3 * (K.Q : ℝ) ^ 8 * (K.lam * K.J) := by
      have f1 : K.erA 60 ≤ K.lam := (hN.powLeLeOneInvPosLe (Nat.zero_le 60)).trans_eq RealDep.LamLowDepData.lamEq_3
      have f2 : K.erA 60 * K.J ≤ K.lam * K.J := mul_le_mul_of_nonneg_right f1 hN.valuePos_3.le
      have f3A : K.lam * K.J ≤ (K.Q : ℝ) ^ 8 * (K.lam * K.J) := le_mul_of_one_le_left hP.le (hN.oneLeLam 8)
      linarith
    have b2A : 4 * ((2 * k : ℕ) : ℝ) ≤ 152 * K.Q := by linarith
    have b3A : 456 * (K.Q : ℝ) ^ 9 ≤ (K.Q : ℝ) ^ 11 := by
      have g1 := hN.powLeF (i := 9) (j := 10) (by norm_num)
      have g2 := hN.powLeF (i := 10) (j := 11) (by norm_num)
      have contMap := hN.powBd2 9
      linarith
    calc 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.erA 60 * K.J))
        ≤ (152 * K.Q) * (3 * (K.Q : ℝ) ^ 8 * (K.lam * K.J)) :=
          mul_le_mul b2A b1A (by positivity) (by positivity)
      _ = 456 * (K.Q : ℝ) ^ 9 * (K.lam * K.J) := by ring
      _ ≤ (K.Q : ℝ) ^ 11 * (K.lam * K.J) := mul_le_mul_of_nonneg_right b3A hP.le
      _ = (K.Q : ℝ) ^ 11 * K.lam * K.J := by ring
  have hB0 : 0 ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.erA 60 * K.J)) := by positivity
  have c2 := mul_le_mul_of_nonneg_right hB he
  have c3A : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.erA 60 * K.J)) * K.S.algIndepEqZero ≤ K.erA 49 * K.J :=
    calc 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.erA 60 * K.J)) * K.S.algIndepEqZero
        ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.erA 60 * K.J)) * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.tr.1 hB0
      _ ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = K.erA 49 * K.J := by
          rw [RealDep.LamLowDepData.lamEq_4]
          field_simp
  have ofNatH : K.erA 49 * K.J + K.J / (K.Q : ℝ) ^ 60 ≤ K.erA 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.erA 60 * K.J := by
      rw [RealDep.LamLowDepData.lamEq_4, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.valuePos_3.le hN.lamBound_3) (hN.powBd2 60).le
    have f2 : K.erA 49 * K.J ≤ K.erA 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.powLeLeOneInvPosLe (by norm_num)) hN.valuePos_3.le
    have f3A : K.erA 60 * K.J ≤ K.erA 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.powLeLeOneInvPosLe (by norm_num)) hN.valuePos_3.le
    have f4 : 100 * (K.erA 41 * K.J) ≤ K.erA 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.mulBoundAux_6 (by norm_num)) hN.valuePos_3.le
    have f5 : 0 ≤ K.erA 41 * K.J := mul_nonneg (hN.valPos4 41).le hN.valuePos_3.le
    linarith
  linarith [main, s1, c1, c2, c3A, ofNatH]
end Arithmetic.E.UFRep
end
end
/- P.M33512 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
theorem sumBound_57 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    Ultralimits.eNNRealLeMetric n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold Ultralimits.eNNRealLeMetric
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]
theorem ordNonneg {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) : 0 ≤ Ultralimits.eNNRealLeMetric n κ a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (a j).2 (by positivity)) hκ
theorem RealDep.affineHeightNonneg_5 {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) {B : ℝ} (hz : ∀ α, 0 ≤ z α ∧ z α ≤ B) :
    0 ≤ K.affHt z a ∧ K.affHt z a ≤ B * (n * K.S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := K.S.hValueNonneg_3
  unfold RealDep.affHt
  refine ⟨Finset.sum_nonneg fun α _ => mul_nonneg (ordNonneg hκ _) (hz α).1, ?_⟩
  calc ∑ α, Ultralimits.eNNRealLeMetric n K.S.κ (fun j => a (α, j)) * z α
      ≤ ∑ α, (n * K.S.κ * ∑ j, (a (α, j) : ℝ)) * B :=
        Finset.sum_le_sum fun α _ => mul_le_mul (sumBound_57 hκ _) (hz α).2 (hz α).1
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hκ) (Finset.sum_nonneg fun j _ => (a (α, j)).2))
    _ = B * (n * K.S.κ) * ∑ α, ∑ j, (a (α, j) : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
    _ = B * (n * K.S.κ) * ∑ x, (a x : ℝ) := by rw [Fintype.sum_prod_type]
set_option maxRecDepth 8192 in
theorem varArithRep : SubmodCondArith := by
  intro varArith logHt8 wittVector_115 A d n S b C J t Q hpre
  have hN : (insertRangeSubmod S b J t Q).LamLowDepData := wittVector_115 S b C J t Q hpre
  obtain ⟨hCasesm_2, -, hlt, htbAux, -⟩ := logHt8 S b C J t Q hpre
  obtain ⟨_, _, _, _, _, _, _, _, _, _, primesCond_5, _⟩ := varArith.rep
  obtain ⟨_, intermediateFieldAux_132⟩ := varArith.arithmeticArithFilter
  intro σ _ _ Z z a hz hcard hsum
  have hQ : (1 : ℝ) ≤ Q := hN.leTransOnePosLe_2
  have hQPos : (0 : ℝ) < Q := hN.starPos
  have hPowEq_950 : ∀ i : ℕ, (0 : ℝ) < (Q : ℝ) ^ i := hN.powBd2
  have honeA : ∀ i : ℕ, (1 : ℝ) ≤ (Q : ℝ) ^ i := hN.oneLeLam
  have hpleImpl : ∀ {i j : ℕ}, i ≤ j → (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hN.relLe
  have hPowEq_459 : ∀ {i j : ℕ}, i < j → 100 * (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hN.powLeF
  have hBall_7 : ∀ {x : ℝ}, 0 ≤ x → ∀ {i j : ℕ}, i < j → 100 * (x / (Q : ℝ) ^ j) ≤ x / (Q : ℝ) ^ i :=
    fun hx _ _ hij => hN.powBoundAux_20 hx hij
  have hPowEq_728 : ∀ (x : ℝ) {a i j : ℕ}, j = i + a → (Q : ℝ) ^ a * (x / (Q : ℝ) ^ j) = x / (Q : ℝ) ^ i :=
    fun x _ _ _ e => hN.powEq_15 x e
  have ht : (Q : ℝ) ^ 200 ≤ t := hpre.hPowBd14
  have ht1Aux : (1 : ℝ) ≤ t := by linarith
  have htposA : (0 : ℝ) < t := by linarith
  have hJ1 : (1 : ℝ) ≤ J := hN.oneBound_6
  have hIdealEqBy : (0 : ℝ) < J := by linarith
  have hL0Aux : (0 : ℝ) ≤ (S.lam : ℝ) := S.lam.2
  set L : ℝ := (S.lam : ℝ) with hLdef
  set s : ℝ := ∑ x, (a x : ℝ) with hsdef
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => (a x).2
  have hSMemQ : s ≤ (Q : ℝ) ^ 28 := hsum
  have elimAux_170 : ∀ i ≤ 200, (Q : ℝ) ^ i ≤ t := fun i hi => (hpleImpl hi).trans ht
  have hUnivEqHcard : (Fintype.card σ : ℝ) ≤ (Q : ℝ) ^ 15 := by exact_mod_cast hcard
  have hcnAux : (Fintype.card σ : ℝ) * n ≤ t ^ 7 := by
    calc (Fintype.card σ : ℝ) * n ≤ (Q : ℝ) ^ 15 * Q :=
          mul_le_mul hUnivEqHcard hN.addBoundPowPosLe (Nat.cast_nonneg n) (hPowEq_950 15).le
      _ = (Q : ℝ) ^ 16 := by ring
      _ ≤ t := elimAux_170 16 (by norm_num)
      _ ≤ t ^ 7 := le_self_pow₀ ht1Aux (by norm_num)
  have hst : s ≤ t ^ 3 := hSMemQ.trans ((elimAux_170 28 (by norm_num)).trans (le_self_pow₀ ht1Aux (by norm_num)))
  obtain ⟨y, onePtD, cAux_3, -, hD, hunitAux_4⟩ :=
    intermediateFieldAux_132 S b C J t Z z 0 a hpre.num hpre.facBd hz (Real.rpow_nonneg hIdealEqBy.le _) hcnAux hst
  have hErrBd : L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L / (Q : ℝ) ^ 60 := by
    have h1 : 4 * s / t ^ 3 ≤ 4 * (Q : ℝ) ^ 28 / t :=
      div_le_div₀ (by positivity) (by linarith) htposA (le_self_pow₀ ht1Aux (by norm_num))
    have h2 : (1 + s) / t ^ 4 ≤ 2 * (Q : ℝ) ^ 28 / t :=
      div_le_div₀ (by positivity) (by linarith [honeA 28]) htposA (le_self_pow₀ ht1Aux (by norm_num))
    have h3 : 6 * (Q : ℝ) ^ 28 / t ≤ 6 * (Q : ℝ) ^ 28 / (Q : ℝ) ^ 200 :=
      div_le_div_of_nonneg_left (by positivity) (hPowEq_950 200) ht
    have h4 : 6 * (Q : ℝ) ^ 28 / (Q : ℝ) ^ 200 ≤ 1 / (Q : ℝ) ^ 60 := by
      rw [div_le_div_iff₀ (hPowEq_950 200) (hPowEq_950 60)]
      calc 6 * (Q : ℝ) ^ 28 * (Q : ℝ) ^ 60 = 6 * (Q : ℝ) ^ 88 := by ring
        _ ≤ 100 * (Q : ℝ) ^ 88 := by linarith [hPowEq_950 88]
        _ ≤ (Q : ℝ) ^ 200 := hPowEq_459 (by norm_num)
        _ = 1 * (Q : ℝ) ^ 200 := (one_mul _).symm
    calc L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L * (1 / (Q : ℝ) ^ 60) := by
          refine mul_le_mul_of_nonneg_left ?_ hL0Aux
          have : 4 * (Q : ℝ) ^ 28 / t + 2 * (Q : ℝ) ^ 28 / t = 6 * (Q : ℝ) ^ 28 / t := by ring
          linarith
      _ = L / (Q : ℝ) ^ 60 := by ring
  have hPowEqBy_220 : (100 : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) := by
    have h1 : (4000 : ℝ) ≤ J ^ (1 / 10 : ℝ) :=
      hCasesm_2.trans ((le_self_pow₀ ht1Aux (by omega : b + 30 ≠ 0)).trans htbAux)
    have h2 : J ^ (1 / 10 : ℝ) ≤ J ^ (1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h3 : J ^ (-1 / 3 : ℝ) = J ^ (1 / 6 : ℝ) * J ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add hIdealEqBy]; norm_num
    rw [h3]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hIdealEqBy.le _)
  have hBBd8 : ∀ α, 0 ≤ z α ∧ z α ≤ 2 * J := fun α =>
    ⟨S.hZNonneg _ (hz α).1, (hpre.num.sizes _ (hz α).1).2⟩
  obtain ⟨hg0, hg⟩ := (insertRangeSubmod S b J t Q).affineHeightNonneg_5 z a hBBd8
  set X : ℝ := L ^ 2 * J with hAlgEqEval
  have hClBallMem : 0 ≤ X := by positivity
  have hSmSF2 : (insertRangeSubmod S b J t Q).affHt z a ≤ (Q : ℝ) ^ 29 * X := by
    have hnk : n * S.κ ≤ 2 / 5 * Q * L ^ 2 := hN.mulLeLam
    calc (insertRangeSubmod S b J t Q).affHt z a ≤ 2 * J * (n * S.κ) * s := hg
      _ ≤ 2 * J * (2 / 5 * Q * L ^ 2) * (Q : ℝ) ^ 28 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnk (by positivity)) hSMemQ hs0 (by positivity)
      _ = 4 / 5 * ((Q : ℝ) ^ 29 * X) := by rw [hAlgEqEval]; ring
      _ ≤ (Q : ℝ) ^ 29 * X := by linarith [mul_nonneg (hPowEq_950 29).le hClBallMem]
  have hNNRealEqBy : (Q : ℝ) ^ 100 ≤ √t := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact ht)
  have hAffineHeightEqBy : d.D y ≤ (insertRangeSubmod S b J t Q).affHt z a + X / (Q : ℝ) ^ 60 := by
    have e1 : 3 / √t * (insertRangeSubmod S b J t Q).affHt z a ≤ 3 * (X / (Q : ℝ) ^ 71) := by
      calc 3 / √t * (insertRangeSubmod S b J t Q).affHt z a ≤ 3 / (Q : ℝ) ^ 100 * ((Q : ℝ) ^ 29 * X) :=
            mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (hPowEq_950 100) hNNRealEqBy) hSmSF2 hg0 (by positivity)
        _ = 3 * ((Q : ℝ) ^ 29 * (X / (Q : ℝ) ^ 100)) := by ring
        _ = 3 * (X / (Q : ℝ) ^ 71) := by rw [hPowEq_728 X (by norm_num : 100 = 71 + 29)]
    have e2 : L ^ 2 * J / t ^ 13 ≤ X / (Q : ℝ) ^ 71 :=
      div_le_div_of_nonneg_left hClBallMem (hPowEq_950 71) ((elimAux_170 71 (by norm_num)).trans (le_self_pow₀ ht1Aux (by norm_num)))
    have e3A : 100 * (X / (Q : ℝ) ^ 71) ≤ X / (Q : ℝ) ^ 60 := hBall_7 hClBallMem (by norm_num)
    have e4 : 0 ≤ X / (Q : ℝ) ^ 71 := div_nonneg hClBallMem (hPowEq_950 71).le
    have hD' : d.D y ≤ (1 + 3 / √t) * (insertRangeSubmod S b J t Q).affHt z a + L ^ 2 * J / t ^ 13 := hD
    nlinarith
  have hD1 : d.D y ≤ J ^ (5 / 4 : ℝ) := by
    have hBlockTriangularEqBy : L * t ^ 29 ≤ J ^ (1 / 10 : ℝ) := hlt
    have hPowEqOneLePow_104 : 1 ≤ t ^ 29 := one_le_pow₀ ht1Aux
    have fieldRangeAux_3 : L ≤ J ^ (1 / 10 : ℝ) := le_trans (le_mul_of_one_le_right hL0Aux hPowEqOneLePow_104) hBlockTriangularEqBy
    have hMulLeQ_2 : 2 * (Q : ℝ) ^ 29 ≤ t ^ 29 := by
      calc 2 * (Q : ℝ) ^ 29 ≤ 100 * (Q : ℝ) ^ 29 := by linarith [hPowEq_950 29]
        _ ≤ (Q : ℝ) ^ 30 := hPowEq_459 (by norm_num)
        _ ≤ t := elimAux_170 30 (by norm_num)
        _ ≤ t ^ 29 := le_self_pow₀ ht1Aux (by norm_num)
    have finsuppSingle_53 : X / (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 29 * X := by
      calc X / (Q : ℝ) ^ 60 ≤ X := div_le_self hClBallMem (honeA 60)
        _ ≤ (Q : ℝ) ^ 29 * X := le_mul_of_one_le_left hClBallMem (honeA 29)
    calc d.D y ≤ (insertRangeSubmod S b J t Q).affHt z a + X / (Q : ℝ) ^ 60 := hAffineHeightEqBy
      _ ≤ 2 * (Q : ℝ) ^ 29 * X := by linarith
      _ = (2 * (Q : ℝ) ^ 29 * L) * L * J := by rw [hAlgEqEval]; ring
      _ ≤ (L * t ^ 29) * L * J := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hL0Aux) hIdealEqBy.le
          nlinarith
      _ ≤ J ^ (1 / 10 : ℝ) * J ^ (1 / 10 : ℝ) * J :=
          mul_le_mul_of_nonneg_right (mul_le_mul hBlockTriangularEqBy fieldRangeAux_3 hL0Aux (Real.rpow_nonneg hIdealEqBy.le _)) hIdealEqBy.le
      _ = J ^ (6 / 5 : ℝ) := by
          rw [← Real.rpow_add hIdealEqBy, ← Real.rpow_add_one hIdealEqBy.ne']
          norm_num
      _ ≤ J ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hD2Aux : d.D y ≤ J ^ 2 := by
    calc d.D y ≤ J ^ (5 / 4 : ℝ) := hD1
      _ ≤ J ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      _ = J ^ 2 := Real.rpow_two J
  have hρ : ⌊t ^ (b + 16)⌋₊ ≤ 1 * ⌊J ^ (1 / 10 : ℝ)⌋₊ := by
    rw [one_mul]
    exact Nat.floor_le_floor ((pow_le_pow_right₀ ht1Aux (by omega)).trans htbAux)
  refine ⟨y, ⟨cAux_3, hD1⟩, ⟨⟨onePtD, cAux_3.mono hρ, ?_⟩, ?_⟩, ?_⟩
  · show d.D y ≤ ((1 : ℕ) : ℝ) * J ^ 2
    rw [Nat.cast_one, one_mul]
    exact hD2Aux
  · have hErrLePow : L * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + s) / t ^ 4) ≤ L / (Q : ℝ) ^ 60 := by
      rw [← Finset.sum_div, ← mul_div_assoc]
      exact hErrBd
    refine primesCond_5 S Z (fun P E => S.ζ P E a) y _ _ _ _ _ _ hunitAux_4 hErrLePow ?_ ?_
    · show ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ)
      exact_mod_cast hPowEqBy_220
    · show J ^ 5 ≤ ((1 : ℕ) : ℝ) * J ^ 6
      rw [Nat.cast_one, one_mul]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
  · show d.D y ≤ (insertRangeSubmod S b J t Q).affHt z a + L / (Q : ℝ) ^ 60 * L * J
    have : L / (Q : ℝ) ^ 60 * L * J = X / (Q : ℝ) ^ 60 := by rw [hAlgEqEval]; ring
    rw [this]
    exact hAffineHeightEqBy
end Arithmetic.E.UFRep
end
end
/- P.M64576 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA
variable {A : AGG} {d : ArakDeg A} {n : ℕ}
theorem supportMonom_30 (U : A.M.Sub Unit) : BinFm.IntStep (L2F.ofLatEl U : A.M.F) 1 := by
  refine ⟨fun a => ?_, L2F.stepEqTop U (by norm_num), L2F.stepEqBot3 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [L2F.stepEqBot2, h₀, h₁]
theorem mulEq_426 (N : ℕ) (y : A.M.F) : d.D ((N : ℝ≥0) • y) = N * d.D y := by
  have e := d.natAbsEqMul2 (N : ℝ≥0) 0 y
  rw [L2F.natAbsEqX] at e
  rw [e, NNReal.coe_natCast]
theorem degBoundAux_13 {y : A.M.F} {R : ℕ} (xEqZero : A.IsFinGenerated y) (hy : BinFm.IntStep y R) (l : ℤ) :
    -d.deg (y.step l) ≤ d.D y := by
  have sum := d.ioc2 (AGG.CharZeroInj.triv A) xEqZero hy
  simp only [d.trivE, d.trivEqDeg] at sum
  rw [sum, ← Finset.sum_neg_distrib]
  by_cases hl : l ∈ Finset.Ioc (-(R : ℤ)) R
  · exact Finset.single_le_sum (f := fun i : ℤ => -d.deg (y.step i))
      (fun i _ => neg_nonneg.2 (d.nonpos _ (xEqZero.2 _))) hl
  · have zero : -d.deg (y.step l) = 0 := by
      rcases le_or_gt l (-(R : ℤ)) with hle | hgt
      · have mono := y.anti (show ((l : ℤ) : ℝ) ≤ -(R : ℝ) by exact_mod_cast hle)
        rw [hy.2.1] at mono
        rw [top_le_iff.1 mono, d.degEqZero2, neg_zero]
      · have hR : (R : ℤ) + 1 ≤ l := by
          by_contra hc
          exact hl (Finset.mem_Ioc.2 ⟨hgt, by omega⟩)
        have mono := y.anti (show (R : ℝ) + 1 ≤ ((l : ℤ) : ℝ) by exact_mod_cast hR)
        rw [hy.2.2] at mono
        rw [le_bot_iff.1 mono, d.degEqZero, neg_zero]
    rw [zero]
    exact Finset.sum_nonneg fun i _ => neg_nonneg.2 (d.nonpos _ (xEqZero.2 _))
theorem logBd70 {C : ℝ} (hC : d.LogLog C) {y z : A.M.F} {R : ℕ} (hR : 1 ≤ R) (xEqZero : A.IsFinGenerated y) (sr8 : A.IsFinGenerated z)
    (hy : BinFm.IntStep y R) (hz : BinFm.IntStep z R) :
    d.D ((APF.RMA.box (y) (z))) ≤ d.D y + d.D z + C * R * Real.log (2 * R / 1) := by
  have h := d.logBd30 (AGG.CharZeroInj.triv A) hC one_pos (by exact_mod_cast hR) xEqZero sr8 (suppMonomialIff.2 hy)
    (suppMonomialIff.2 hz)
  simpa only [d.trivE] using h
namespace RealDep.LamLowDepData
variable {K : RealDep d n} (h : K.LamLowDepData)
include h
theorem logBd9 : K.S.c₀ * K.S.ratFuncSubmodule * Real.log (2 * K.S.ratFuncSubmodule / 1) ≤ K.D₀ := by
  have c0 : 0 ≤ K.S.c₀ := K.S.hA.nonneg
  have R1A : (1 : ℝ) ≤ K.S.ratFuncSubmodule := by exact_mod_cast K.S.one_le
  have rank : Real.log (2 * K.S.ratFuncSubmodule / 1) ≤ 2 * K.S.ratFuncSubmodule := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hPowEqDivLeSelf_2 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self h.valuePos_3.le (h.oneLeLam 60)
  calc K.S.c₀ * K.S.ratFuncSubmodule * Real.log (2 * K.S.ratFuncSubmodule / 1) ≤ K.S.c₀ * K.S.ratFuncSubmodule * (2 * K.S.ratFuncSubmodule) :=
        mul_le_mul_of_nonneg_left rank (mul_nonneg c0 (Nat.cast_nonneg _))
    _ = 2 * K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) ^ 2 := by ring
    _ ≤ K.D₀ := h.lamBinEnt.trans (hPowEqDivLeSelf_2.trans h.low.2.2.1)
theorem supportMonomLevel {y : A.M.F} {c : ℕ} (hy : BinFm.IntStep y (c * K.ρ)) (hc : c ≤ K.Q ^ 60) : BinFm.IntStep y K.S.ratFuncSubmodule :=
  hy.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1)
theorem mulBoundAux_291 {c : ℕ} (hc : c ≤ K.Q ^ 60) : (c : ℝ) * K.D₀ ≤ K.S.TrdegOverCondition := by
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 60 := by exact_mod_cast hc
  have real37 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.matrixZModEqPow
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 60 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.valuePos_12.le
    _ ≤ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.powBd2 60).le real37) h.valuePos_12.le
    _ ≤ K.S.TrdegOverCondition := h.low.2.1
theorem valuePosAckBound : LowMidMonoBotData K := by
  have D0Aux := h.valuePos_12
  have ackBd4 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have real37 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.matrixZModEqPow
  refine ⟨?low, ?mid, ?hGt_56, ?mono, ?mv, ?box, ?smul, ?cardGt2, ?step, ?ind, ?zero⟩
  case low =>
    intro c y hy hc
    obtain ⟨xEqZero, hI, hD⟩ := hy
    exact ⟨xEqZero, h.supportMonomLevel hI hc, hD.trans (h.mulBoundAux_291 hc)⟩
  case mid =>
    intro c y hy hc
    obtain ⟨xEqZero, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨xEqZero, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' D0Aux.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.powBd2 10).le real37) D0Aux.le
  case hGt_56 =>
    intro y hy
    obtain ⟨xEqZero, hI, hD⟩ := hy
    have q : K.Q ^ 10 ≤ K.Q ^ 60 := Nat.pow_le_pow_right (by have := h.hLe_4; omega) (by norm_num)
    refine ⟨xEqZero, h.supportMonomLevel hI q, hD.trans ?_⟩
    calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.relLe (by norm_num)) ackBd4) D0Aux.le
      _ ≤ K.S.TrdegOverCondition := h.low.2.1
  case mono =>
    intro c c' y hy hcc
    obtain ⟨xEqZero, hI, hD⟩ := hy
    exact ⟨xEqZero, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) D0Aux.le)⟩
  case mv =>
    intro g y xEqZero
    have hD : d.D (g • y) = d.D y := d.actAbsEq g xEqZero
    refine ⟨hD, CastSeparable.isoEqEq3 g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, hDy⟩ := hy
      exact ⟨xEqZero.valStrictBd g, TransIsLtOne.mapTopBot hI g, hD ▸ hDy⟩
    · obtain ⟨hI, hDy⟩ := hy
      exact ⟨TransIsLtOne.mapTopBot hI g, hD ▸ hDy⟩
    · obtain ⟨-, hI, hDy⟩ := hy
      exact ⟨xEqZero.valStrictBd g, TransIsLtOne.mapTopBot hI g, hD ▸ hDy⟩
  case box =>
    intro c c' y y' hy hy' hcc
    obtain ⟨xEqZero, hI, hD⟩ := hy
    obtain ⟨closeA, hI', hD'⟩ := hy'
    have hc : c ≤ K.Q ^ 60 := le_trans (Nat.le_add_right _ _) hcc
    have hc' : c' ≤ K.Q ^ 60 := le_trans (Nat.le_add_left _ _) hcc
    have hB := logBd70 K.S.hA.box K.S.one_le xEqZero closeA (h.supportMonomLevel hI hc) (h.supportMonomLevel hI' hc')
    refine ⟨xEqZero.box closeA, (hI.box hI').mono (by rw [← add_mul]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)), ?_⟩
    have lamBinEnt := h.logBd9
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨xEqZero, hI, hD⟩ := hy
    refine ⟨xEqZero.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [mulEq_426, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case cardGt2 =>
    intro y xEqZero hy
    obtain ⟨hI, hD⟩ := hy
    refine ⟨xEqZero.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, mulEq_426]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2
  case step =>
    intro c y l hy
    obtain ⟨xEqZero, hI, hD⟩ := hy
    exact ⟨xEqZero.2 l, (degBoundAux_13 xEqZero hI l).trans hD⟩
  case ind =>
    intro N T x hT hdegAux hN hx
    obtain ⟨fx, hIdealDistinct, hDx⟩ := hx
    have prA : A.IsFinGenerated ((N : ℝ≥0) • L2F.ofLatEl T) := (AGG.IsFinGenerated.adjTop hT).smul _
    have hSupportMonomEq : BinFm.IntStep ((N : ℝ≥0) • L2F.ofLatEl T : A.M.F) (N * 1) := (supportMonom_30 T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have hSubmonoidEq : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.powBd2 9).le D0Aux.le
    have hValEqOne : d.D ((N : ℝ≥0) • L2F.ofLatEl T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [mulEq_426, d.degE]
      calc (N : ℝ) * -d.deg T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_left hdegAux (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' hSubmonoidEq
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have hMulEqZeroE : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.relLe (by norm_num)) ackBd4) D0Aux.le
    have hAevalNeZero_4 : 2 ≤ K.Q ^ 10 := le_trans (by norm_num) (h.powBoundAux_13 (i := 0) (j := 10) (by norm_num))
    have hPowEqLeMulOfPosLeft_2 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨⟨prA, hSupportMonomEq.mono (by rw [mul_one]; exact hN.trans hPowEqLeMulOfPosLeft_2), hValEqOne.trans hMulEqZeroE⟩, ?_⟩
    have hq : (1 : ℕ) ≤ K.Q ^ 60 := h.oneLePow 60
    have hLeTransEq_117 : K.ρ ≤ K.S.ratFuncSubmodule := le_trans (Nat.le_mul_of_pos_left _ hq) h.low.1
    have hB := logBd70 K.S.hA.box K.S.one_le fx prA (hIdealDistinct.mono (by rw [one_mul]; exact hLeTransEq_117))
      (hSupportMonomEq.mono (by rw [mul_one]; exact hN.trans hLeTransEq_117))
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ hAevalNeZero_4
    refine ⟨fx.box prA, (hIdealDistinct.box hSupportMonomEq).mono (by omega), ?_⟩
    have lamBinEnt := h.logBd9
    have colEqMemValSubring : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
      le_mul_of_one_le_left D0Aux.le (one_le_mul_of_one_le_of_one_le (h.oneLeLam 9) real37)
    have hPowEqBy_90 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
      have e := h.powLeF (i := 9) (j := 10) (by norm_num)
      calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
        _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e ackBd4) D0Aux.le
    rw [Nat.cast_one, one_mul] at hDx
    linarith
  case zero =>
    refine ⟨AGG.IsFinGenerated.aevalIff, by rw [zero_mul]; exact BinFm.IntStep.aevalIff, ?_⟩
    rw [d.depEqOne, Nat.cast_zero, zero_mul]
end RealDep.LamLowDepData
theorem arithmeticCond : ArithCond_8 := by
  intro A d n K h
  exact h.valuePosAckBound
theorem transferAux : HeightTransferDepCondCond_4 := fun _ => arithmeticCond
end Arithmetic.E.UFRep
end
end
/- P.M19687 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
theorem depFinrankBound (depCond_8 : DepCond_3) (ref : DepStdCond_4) (good : DepStdCond) (weierstrassPE : DepPrimesCond_4) (top : DepPrimesCond_3)
    (mvP4 : DepPrimesCond_7) (small : DepPrimesCond_9) (mvPEqLam : DepPrimesCond_6) (mvPDvdEval : DepPrimesCond_8) (atTopAlgebraMap : DepPrimesCond_10) :
    DepStdCond_3 := by
  intro A d n ι _ _ K dep τ hK sh rkBd7 M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, oneDivisibility, clean⟩ := good K dep τ hK sh R rkBd7 M hc hM hM'
  obtain ⟨valuationBound, mv, existsFull, off⟩ := atTopAlgebraMap K dep τ hK.num sh R q m hq
  have r := depCond_8 K dep τ hK.num sh
  have completionE : ∀ β, (logLeRk2 K dep ∘ algMap K dep τ) (β, true) + K.realAux_2 ≤ (logLeRk2 K dep ∘ algMap K dep τ) (β, false) := fun β => by
    have e := r.hDepEqAdd β _ (r.ringHomMembership_2 (G.InrD.submatId β)).2.1
    have hJA : 0 ≤ K.J := le_trans (by positivity) hK.num.hJBound
    have h₁ : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by positivity
    have h₂ : 0 ≤ (rangeInc K τ (G.InrD.submatId β) : ℝ) * K.L := by unfold RealDep.L; positivity
    change K.realAux_2 + K.realAux_2 ≤ logLeRk2 K dep (zModGtSub K dep β (rangeInc K τ (G.InrD.submatId β)))
    linarith [hK.num.logDetEqMax.2.2.2.1]
  refine ⟨⟨q, R.homCoords q m, R.F, logLeRk2 K dep ∘ algMap K dep τ, fun l => m * rangeInc K τ l, mv, hq.mem,
    ((A.pl q).intgIdL _ 0).2.1, R.depFilter, fun α => r.size _, completionE, valuationBound, existsFull, fun z hz => (off z hz).2,
    (weierstrassPE K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq, mvP4 K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, oneDivisibility, fun ω hω hτ => ⟨R.sub19 q m ω, ((A.pl q).intgIdL _ 0).2.1,
    mvPEqLam K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      mvPDvdEval K dep τ hK.num sh R q m hq ω z _ supp (off z hz).1⟩⟩
theorem varArith_2 (varArith : VarRepInlCondLiouvilleData) (st : BirationalData) {A : AGG} {d : ArakDeg A} {T : FinRules} {S : Frobenius d T.n} {b C m Q' : ℕ}
    {J t : ℝ} {s : PPM.UFRep} (pre : sm22 S b C J t (100 * m ^ 3)) (hyp : AtomRulesTh.OrderHypotheses T s m)
    (tol : (100 * m ^ 3) ^ 12 ≤ Q') : AtomRulesTh.ArithPrimeCond T s m Q' J := by
  have liouvilleAux_30 : LamExpCond := st.liouvilleAux_30 varArith
  have liouvilleAux_74 : SubmodCond_52 := st.liouvilleAux_74 varArith liouvilleAux_30
  have liouvilleAux_77 : SubmodCond_58 := st.liouvilleAux_77 varArith liouvilleAux_30 liouvilleAux_74
  have liouvilleAux_78 : SubmodCond_57 := st.liouvilleAux_78 varArith liouvilleAux_30 liouvilleAux_74
  have liouvilleAux_76 : SubmodCond_59 := st.liouvilleAux_76 varArith liouvilleAux_30 liouvilleAux_74
  have arithmeticCond : ArithCond_8 := st.arithmeticCond varArith
  have liouvilleAux_2 : ArithCond_7 := st.liouvilleAux_2 varArith arithmeticCond
  have liouvilleAux_44 : SubgroupEquivCardCond_2 := st.liouvilleAux_44 varArith
  have liouvilleAux_3 : FamDistCond := st.liouvilleAux_3 varArith arithmeticCond
  have liouvilleAux_75 : TopBotCond_5 := st.liouvilleAux_75 varArith
  have liouvilleAux_73 : TopBotCond_6 := st.liouvilleAux_73 varArith
  have liouvilleAux_9 : DepCond_10 := st.liouvilleAux_9 varArith liouvilleAux_73
  have liouvilleAux_13 : PrimesLocCond := st.liouvilleAux_13 varArith
  have liouvilleAux_17 : StdLogCond := st.liouvilleAux_17 varArith liouvilleAux_2 liouvilleAux_44 liouvilleAux_3
  have upperBound : PrimesSubCond_2 := st.upperBound varArith
  have linearIndependentFintypeCardLe : PrimesSubgroupEquivCond := st.linearIndependentFintypeCardLe varArith
  have liouvilleAux : DepCond_3 := st.liouvilleAux varArith
  have liouvilleAux_38 : DepCond_4 := st.liouvilleAux_38 varArith liouvilleAux
  have liouvilleAux_4 : DepCond_5 := st.liouvilleAux_4 varArith liouvilleAux
  have liouvilleAux_12 : DepCond_8 := st.liouvilleAux_12 varArith liouvilleAux liouvilleAux_4
  have liouvilleAux_41 : DepStdCond_4 := st.liouvilleAux_41 varArith liouvilleAux liouvilleAux_2
  have pointRep : DepStdCond := st.pointRep varArith liouvilleAux arithmeticCond liouvilleAux_17
  have liouvilleAux_14 : DepPrimesCond := st.liouvilleAux_14 varArith liouvilleAux liouvilleAux_13
  have liouvilleAux_15 : DepPrimesCond_4 := st.liouvilleAux_15 varArith liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_44 liouvilleAux_3 liouvilleAux_13 liouvilleAux_14
  have liouvilleAux_11 : DepPrimesCond_2 := st.liouvilleAux_11 varArith liouvilleAux liouvilleAux_38 liouvilleAux_44
  have liouvilleAux_16 : DepPrimesCond_5 := st.liouvilleAux_16 varArith liouvilleAux_15
  have liouvilleAux_40 : DepPrimesCond_3 := st.liouvilleAux_40 varArith arithmeticCond liouvilleAux_15 liouvilleAux_11 liouvilleAux_16
  have liouvilleAux_42 : DepPrimesCond_7 := st.liouvilleAux_42 varArith liouvilleAux liouvilleAux_4 liouvilleAux_12 liouvilleAux_2 liouvilleAux_44 liouvilleAux_3
  have liouvilleAux_36 : DepPrimesCond_9 := st.liouvilleAux_36 varArith liouvilleAux liouvilleAux_38 liouvilleAux_75 liouvilleAux_15
  have liouvilleAux_34 : DepPrimesCond_6 := st.liouvilleAux_34 varArith liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_44 liouvilleAux_3
  have liouvilleAux_39 : DepPrimesCond_8 := st.liouvilleAux_39 varArith liouvilleAux liouvilleAux_2 liouvilleAux_44 liouvilleAux_3 liouvilleAux_73
  have liouvilleAux_37 : DepPrimesCond_10 := st.liouvilleAux_37 varArith liouvilleAux liouvilleAux_38 liouvilleAux_75
  have liouvilleAux_72 : DepMatrixCond_6 := st.liouvilleAux_72 varArith
  have liouvilleAux_25 : DepMatrixCond_2 := st.liouvilleAux_25 varArith
  have liouvilleAux_32 : DepSpecialisesElimCond := st.liouvilleAux_32 varArith liouvilleAux_25
  have liouvilleAux_19 : DepMatrixCond_3 := st.liouvilleAux_19 varArith liouvilleAux liouvilleAux_4 arithmeticCond liouvilleAux_2 liouvilleAux_44 liouvilleAux_3
  have liouvilleAux_33 : DepMatrixCond_4 := st.liouvilleAux_33 varArith arithmeticCond liouvilleAux_2
  have liouvilleAux_22 : DepStdCond_5 := st.liouvilleAux_22 varArith liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_44 liouvilleAux_3 arithmeticCond liouvilleAux_33
  have liouvilleAux_20 : DepCond_7 := st.liouvilleAux_20 varArith liouvilleAux_4 arithmeticCond liouvilleAux_25
  have liouvilleAux_35 : DepSubCond_2 := st.liouvilleAux_35 varArith
  have liouvilleAux_8 : DepSubCond := st.liouvilleAux_8 varArith liouvilleAux liouvilleAux_44 liouvilleAux_35
  have liouvilleAux_7 : DepSubgroupEquivCond := st.liouvilleAux_7 varArith liouvilleAux_2 liouvilleAux_9 liouvilleAux_20 liouvilleAux_35
  have liouvilleAux_10 : DepForAllDataCond := st.liouvilleAux_10 varArith liouvilleAux_32 liouvilleAux_8 liouvilleAux_7
  have liouvilleAux_21 : DepIntegralEqCond := st.liouvilleAux_21 varArith arithmeticCond liouvilleAux_2 liouvilleAux_10 upperBound
  have corner : DepDist := st.corner varArith liouvilleAux liouvilleAux_2 liouvilleAux_44 liouvilleAux_3
  have liouvilleAux_23 : DepCond_9 := st.liouvilleAux_23 varArith arithmeticCond liouvilleAux_72 liouvilleAux_10
  have liouvilleAux_27 : DepDepCondCond := st.liouvilleAux_27 varArith liouvilleAux_8 liouvilleAux_7
  have congruence : ToBlocksCond := st.congruence varArith liouvilleAux liouvilleAux_4 arithmeticCond liouvilleAux_2 liouvilleAux_9 liouvilleAux_19 liouvilleAux_20 liouvilleAux_8 liouvilleAux_7
  have liouville : Liouville := st.liouville varArith liouvilleAux liouvilleAux_2 liouvilleAux_9 liouvilleAux_44 liouvilleAux_3 linearIndependentFintypeCardLe liouvilleAux_10 liouvilleAux_21 corner
  have reduction : NumRk := st.reduction varArith liouvilleAux liouvilleAux_44 liouvilleAux_8 liouvilleAux_7
  have liouvilleAux_28 : OrderReductionHypothesesDepCond := st.liouvilleAux_28 varArith
  have othersAux : DepStdCond_2 := st.othersAux varArith
  have liouvilleAux_24 : DepOrderReductionHypothesesCond := st.liouvilleAux_24 varArith liouvilleAux_28 othersAux
  have hPointRepEq : DepStdCond_3 := depFinrankBound liouvilleAux liouvilleAux_41 pointRep liouvilleAux_15 liouvilleAux_40 liouvilleAux_42
    liouvilleAux_36 liouvilleAux_34 liouvilleAux_39 liouvilleAux_37
  have liouvilleAux_43 : StdOrderReductionHypothesesCond := st.liouvilleAux_43 varArith liouvilleAux_28 othersAux liouvilleAux_25 hPointRepEq liouvilleAux_22 liouvilleAux_23 liouvilleAux_27 congruence liouville reduction liouvilleAux_24
  exact liouvilleAux_43 T (insertRangeSubmod S b J t (100 * m ^ 3)) s m Q' ⟨liouvilleAux_74 _ _ _ _ _ _ pre, liouvilleAux_77 _ _ _ _ _ _ pre,
    liouvilleAux_78 _ _ _ _ _ _ pre, liouvilleAux_76 _ _ _ _ _ _ pre⟩ hyp rfl tol
theorem powBoundAux_74 {T : FinRules} {s : PPM.UFRep} {m : ℕ} (hyp : AtomRulesTh.OrderHypotheses T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have maxLeMaxRightMap : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩
theorem arithmeticCondAux (model : HasBinModel) (varArith : VarRepInlCondLiouvilleData) (st : BirationalData) : AtomRulesTh.ArithCond_266 auxiliaryConstant := by
  obtain ⟨finsuppAntidiagIffDegree⟩ := model
  obtain ⟨A⟩ := nonempbinModel finsuppAntidiagIffDegree
  obtain ⟨d⟩ := nonempDeg A
  intro T s m wf tau hk hA he hN hmN J hJA
  have hyp : AtomRulesTh.OrderHypotheses T s m := ⟨wf, tau, hk, hA, he, hN, hmN⟩
  obtain ⟨nm, n0, hQ, hMulLeQ⟩ := powBoundAux_74 hyp
  obtain ⟨t₁, t₂, t₃⟩ := st.auxiliaryConstantUnfold varArith T.n m J nm hJA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, effectiveForm_2, subMemL, -⟩ := varArith.leAddRightGood
  obtain ⟨W, rfl, -⟩ := effectiveForm_2 d 2000 2000 (DoubleFactorialPiLeFourTheory.degLog_2 d) (by norm_num) T.n J t₁
  obtain ⟨s₁, s₂⟩ := st.liouvilleAux_18 varArith T.n W.b W.C _ W.c₀ W.J W.t W.containsSpecialLinearLog hQ hMulLeQ t₂
  obtain ⟨S, num, sizes, c₀, -⟩ := subMemL W _ s₁ s₂
  exact varArith_2 varArith st ⟨num, c₀ ▸ W.containsSpecialLinearLog, hQ, n0, hMulLeQ, t₂, sizes⟩ hyp t₃
end Arithmetic.E.UFRep
end
end
/- P.M92221 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
private theorem locGt_3 {σ : Type} [Fintype σ] (Z : σ → sm16) (hZImpl : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (ResGeo.Loc.prodSubms hZImpl).comp f
private theorem finrankEqEq_14 {ι : Type} {dep : ι → ℕ} (z : ι → ℤ) (E : mat2 dep → sm16) (α : mat2 dep) (ω : MSS) :
    G.rkE dep z E α ω = G.rkE dep z (fun α' => E α' ω) α := by
  rcases α with ⟨β, _ | _⟩ <;> rfl
private theorem depE6 {ι : Type} {dep : ι → ℕ} (z : ι → ℤ) (E : mat2 dep → sm16) :
    G.rkE dep z E = fun α ω => G.rkE dep z (fun α' => E α' ω) α :=
  funext fun α => funext fun ω => finrankEqEq_14 z E α ω
private theorem submodEqFinrankEq {ι : Type} {dep : ι → ℕ} (g : sgEquiv) (z : ι → ℤ) (E : mat2 dep → sm16) :
    submodAux_21 g (G.rkE dep z E) = G.rkE dep z (submodAux_21 g E) := by
  funext α
  rcases α with ⟨β, _ | _⟩ <;> rfl
set_option maxRecDepth 8192 in
theorem depHComp : DepCondCond_2 := by
  intro varArith _ coeUnitOfCoprime varArithDep_11 arithmeticCond_170 A d n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, hzAux_2, -, -, -, -, hHComp_2, hComp, -, -, -, -, -, -, -, -, -, -, -, -, liftCond_216, dvdTrans_2,
    -, -, -, -, -⟩ := varArith.var
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨continuousLinearMapProj_3, hDep_6, hDifferentiableOnStrictBound⟩, spanCond_9, -⟩ := arithmeticCond_170 K dep τ hN hS R q m hG
  have hSLImpl := coeUnitOfCoprime K dep τ hN hS
  have hZImpl : ∀ α, Loc (R.Z α) := R.hElimGt.1
  have hπ := hN.arithmeticOrder.1
  have iSupConstZero : SmLiftH (fun β : InrD dep => (Sum.inr (β, false) : toLexA K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have modelCond_11 : ∀ β : InrD dep, |((y (G.InrD.submatId β) : ℤ) : ℝ)| * Real.exp (logLeRk2 K dep (.inr (β, true)) + K.realAux_2) ≤
      Real.exp (logLeRk2 K dep (.inr (β, false))) := by
    intro β
    simp only [logLeRk2]
    calc |((y (G.InrD.submatId β) : ℤ) : ℝ)| * Real.exp (K.realAux_2 + K.realAux_2)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.realAux_2 + K.realAux_2) :=
          mul_le_mul_of_nonneg_right (hy _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.realAux_2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.realAux_5 := Real.exp_le_exp.2 hN.logDetEqMax.2.2.2.1
  obtain ⟨subalgebraEqTop, hIntegralLtIndicator⟩ := varArithDep_11 K hN (fun β : InrD dep => (Sum.inr (β, false) : toLexA K dep))
    (fun β => .inr (β, true)) (fun β => y (G.InrD.submatId β)) R.Z (logLeRk2 K dep) iSupConstZero hS.card R.hElimGt modelCond_11
  have hSubmodGtDep : saMvP (submodAux_21 subalgebraEqTop (R.Z ∘ Sum.inl)) (fun (x : DepMatrixCarrier K dep) (ω : MSS) => eNNRealId (depAux_21 K dep y) R.Z (.inl x) ω)
      (K.π / 4) := hzAux_2 _ _ _ hIntegralLtIndicator fun (x : DepMatrixCarrier K dep) v => v (.inl x)
  have hDepEqInl_4 : (fun (x : DepMatrixCarrier K dep) (ω : MSS) => eNNRealId (depAux_21 K dep y) R.Z (.inl x) ω) = R.Z ∘ Sum.inl := by
    funext x ω
    exact hSLImpl.hDepEqInl_2 y _ x
  rw [hDepEqInl_4] at hSubmodGtDep
  have hWEqPoly : dist (subalgebraEqTop • R.homCoords q m) (R.homCoords q m) ≤ m * (3 * K.erA 60) :=
    spanCond_9 subalgebraEqTop (le_trans hSubmodGtDep (by linarith))
  refine ⟨continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3, ?_, ?_⟩
  ·
    have hdist : dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • R.homCoords q m) (R.homCoords q m) ≤
        2 * dist (continuousLinearMapProj_3 • R.homCoords q m) (R.homCoords q m) + dist (subalgebraEqTop • R.homCoords q m) (R.homCoords q m) := by
      calc dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • R.homCoords q m) (R.homCoords q m)
          = dist (subalgebraEqTop • continuousLinearMapProj_3 • R.homCoords q m) (continuousLinearMapProj_3 • R.homCoords q m) := by
            rw [mul_smul, mul_smul, ← dist_smul continuousLinearMapProj_3, smul_inv_smul]
        _ ≤ dist (subalgebraEqTop • continuousLinearMapProj_3 • R.homCoords q m) (subalgebraEqTop • R.homCoords q m) + dist (subalgebraEqTop • R.homCoords q m) (R.homCoords q m) +
            dist (R.homCoords q m) (continuousLinearMapProj_3 • R.homCoords q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (continuousLinearMapProj_3 • R.homCoords q m) (R.homCoords q m) + dist (subalgebraEqTop • R.homCoords q m) (R.homCoords q m) := by
            rw [dist_smul, dist_comm (R.homCoords q m)]; ring
    have diffExp : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hLogBound_54 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.logDetEqMax.1])
    have hJA := hN.valuePos_3
    have e11 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.erA 11 * K.J := by
      have h1 : K.L * K.erA 0 = K.erA 13 * K.J := RealDep.LamLowDepData.mulEqAdd_2 0
      have h2 : (K.Q : ℝ) ^ 2 * K.erA 13 = K.erA 11 := hN.powEq_4 rfl
      rw [RealDep.LamLowDepData.lamEq_3] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.erA 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have hPowEqPowEq : K.L * K.erA 60 = K.erA 73 * K.J := RealDep.LamLowDepData.mulEqAdd_2 60
    have hLamEq_6 : K.erA 73 ≤ K.erA 11 := hN.powLeLeOneInvPosLe (by norm_num)
    have h11Aux : 100 * K.erA 11 ≤ K.erA 10 := hN.mulBoundAux_6 (by norm_num)
    have hValuePosEq_4 := hN.valPos4 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.erA 60 :=
      (add_nonneg) (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.starPos.le 2) hN.lamStrictBd.le))
        (mul_nonneg (by norm_num) (hN.valPos4 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • R.homCoords q m) (R.homCoords q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.erA 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) diffExp
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.erA 60) := by ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.erA 60) := mul_le_mul_of_nonneg_right hLogBound_54 hB
      _ = (4 * K.erA 11 + 3 * K.erA 73) * K.J := by
          linear_combination 4 * e11 + 3 * hPowEqPowEq
      _ ≤ K.erA 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) hJA.le
  ·
    have E1Impl : saMvP (submodAux_21 continuousLinearMapProj_3 R.F)
        (fun α ω => depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (algMap K dep τ α)) (K.π / 4) :=
      hzAux_2 _ _ _ hDep_6 fun α v => v (algMap K dep τ α)
    have hLocEq_4 : ∀ α, Loc (submodAux_21 continuousLinearMapProj_3 R.F α) := fun α => (hZImpl _).locA continuousLinearMapProj_3
    have hLocGt_3 : ∀ α, Loc ((fun α ω => depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω)
        (algMap K dep τ α) : mat2 dep → sm16) α) :=
      fun α => locGt_3 R.Z hZImpl fun v => depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m) v (algMap K dep τ α)
    have E2 := hHComp_2 _ _ _ subalgebraEqTop hLocEq_4 hLocGt_3 E1Impl
    have AdicIndexBounds : saMvP (submodAux_21 subalgebraEqTop (fun α ω => depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (algMap K dep τ α)))
        (fun α ω => depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m) (depAux_21 K dep y fun α' => R.Z α' ω) (algMap K dep τ α))
        (K.π / 4) :=
      hzAux_2 _ _ _ hIntegralLtIndicator fun α v => depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m) v (algMap K dep τ α)
    have GaloisRepresentations : (fun α (ω : MSS) => depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m) (depAux_21 K dep y fun α' => R.Z α' ω)
          (algMap K dep τ α)) =
        G.rkE dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l))
          (fun α ω => depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (algMap K dep τ α)) := by
      funext α ω
      rw [finrankEqEq_14]
      have h := congrFun (hSLImpl.hDepEq_4 (((q : ℕ) : ℤ) ^ m) y fun α' => R.Z α' ω) α
      simp only [Function.comp_apply] at h
      simp only [pow_mul]
      exact h
    rw [GaloisRepresentations] at AdicIndexBounds
    have E6 := hzAux_2 _ _ _ (liftCond_216 _ _ _ E1Impl) fun α v => G.rkE dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l)) v α
    rw [← depE6, ← depE6] at E6
    have T := dvdTrans_2 _ _ _ _ _ (dvdTrans_2 _ _ _ _ _ E2 AdicIndexBounds) E6
    have hLocEqBy : ∀ α, Loc (submodAux_21 subalgebraEqTop (submodAux_21 continuousLinearMapProj_3 R.F) α) := fun α => ((hZImpl _).locA continuousLinearMapProj_3).locA subalgebraEqTop
    have hLocGtRangeInclusion : ∀ α, Loc (G.rkE dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l)) (submodAux_21 continuousLinearMapProj_3 R.F) α) := by
      intro α
      rw [depE6]
      exact locGt_3 (submodAux_21 continuousLinearMapProj_3 R.F) hLocEq_4 fun v => G.rkE dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l)) v α
    have E7 := hHComp_2 _ _ _ continuousLinearMapProj_3⁻¹ hLocEqBy hLocGtRangeInclusion T
    have hInv : submodAux_21 continuousLinearMapProj_3⁻¹ (submodAux_21 continuousLinearMapProj_3 R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : submodAux_21 (continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) R.F = submodAux_21 continuousLinearMapProj_3⁻¹ (submodAux_21 subalgebraEqTop (submodAux_21 continuousLinearMapProj_3 R.F)) := by
      rw [hComp, hComp]
    rw [submodEqFinrankEq, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)
end Arithmetic.E.UFRep
end
end
/- P.M32902 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
private theorem negAddRevEq_4 {L : Type*} [CRL L] (u v : L2F L) : (APF.RMA.box (u.negShift) (v.negShift)) = ((APF.RMA.box (u) (v))).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]
private theorem addBound_382 {A : AGG} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    radius ((APF.RMA.box (y) ((k : ℝ≥0) • L2F.ofLatEl T))).negShift ≤ radius y.negShift + k := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have h₁ : radius (L2F.ofLatEl T) ≤ 1 := by
    have h₂ := (L2F.leTopNonnegLe T).trans_eq hm
    rw [← L2F.pow5] at h₂
    nlinarith [valNN (L2F.ofLatEl T)]
  have h₃ := (L2F.rBd2 hm (L2F.ofLatEl T)).trans h₁
  rw [← negAddRevEq_4, L2F.eqNeSimpEq]
  have h₄ : radius ((APF.RMA.box (y.negShift) ((k : ℝ≥0) • (L2F.ofLatEl T).negShift))) ≤ radius y.negShift + radius ((k : ℝ≥0) • (L2F.ofLatEl T).negShift) := by
    simpa [RMA.radius] using RMA.distBd y.negShift ((k : ℝ≥0) • (L2F.ofLatEl T).negShift) 0 0
  rw [val3, NNReal.coe_natCast] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) k)
  linarith
private theorem lamLeMul {A : AGG} {d : ArakDeg A} {n : ℕ} {K : RealDep d n} (hK : K.LamLowDepData) (k casesZero ny : ℝ)
    (hk₁ : K.erA 4 ≤ k) (hk₂ : k ≤ 2 * K.erA 4) (hnx : casesZero ≤ K.Q * K.lam) (hny : ny ≤ casesZero + k) :
    K.erA 10 * ny + (K.Q : ℝ) ^ 11 * K.lam * (K.erA 60 + k / (K.Q : ℝ) ^ 15 + K.S.algIndepEqZero) + K.erA 40 +
      2 * K.erA 9 * K.lam + k ^ 2 / 2 + K.erA 10 * (2 * casesZero + k) + 1 / (K.Q : ℝ) ^ 60 ≤ k * K.erA 3 := by
  have hlam := hK.lamStrictBd
  have hk0Aux : 0 ≤ k := (hK.valPos4 4).le.trans hk₁
  have e1 : (K.Q : ℝ) ^ 11 * K.erA 60 = K.erA 49 := hK.powEq_4 rfl
  have e2 : (K.Q : ℝ) ^ 11 * K.erA 19 = K.erA 8 := hK.powEq_4 rfl
  have e3A : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.erA 19 := by
    rw [div_le_iff₀ (hK.powBd2 15)]
    have : (K.Q : ℝ) ^ 15 * K.erA 19 = K.erA 4 := hK.powEq_4 rfl
    linarith
  have e4 : K.lam * K.S.algIndepEqZero ≤ K.erA 60 :=
    calc K.lam * K.S.algIndepEqZero ≤ K.lam * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hK.tr.1 hlam.le
      _ = K.erA 60 := by rw [RealDep.LamLowDepData.lamEq_4]; ring
  have f1 := mul_le_mul_of_nonneg_left e3A (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.lam)
  have f2 := mul_le_mul_of_nonneg_left e4 (hK.powBd2 11).le
  have f3A : (K.Q : ℝ) ^ 11 * K.lam * (2 * K.erA 19) = 2 * K.lam * K.erA 8 := by rw [← e2]; ring
  have f4 : (K.Q : ℝ) ^ 11 * K.lam * (K.erA 60 + k / (K.Q : ℝ) ^ 15 + K.S.algIndepEqZero) =
      K.lam * ((K.Q : ℝ) ^ 11 * K.erA 60) + (K.Q : ℝ) ^ 11 * K.lam * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.lam * K.S.algIndepEqZero) := by ring
  have subNeZero := (hK.valPos4 10).le
  have a1 := mul_le_mul_of_nonneg_left hny subNeZero
  have a2 := mul_le_mul_of_nonneg_left hnx subNeZero
  have hMulEqZeroE : (K.Q : ℝ) * K.erA 10 = K.erA 9 := hK.addEq_58 9
  have a3 : K.erA 10 * (K.Q * K.lam) = K.erA 9 * K.lam := by rw [← hMulEqZeroE]; ring
  have a4A := mul_le_mul_of_nonneg_left hk₂ hk0Aux
  have b1A : 1 / (K.Q : ℝ) ^ 60 ≤ K.erA 60 := by
    rw [RealDep.LamLowDepData.lamEq_4]; gcongr; exact hK.lamBound_3
  have c1 := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 3 < 4 by norm_num)) hk0Aux
  have c2 := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 3 < 10 by norm_num)) hk0Aux
  have c3A := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 8 < 9 by norm_num)) hlam.le
  have ofNatH := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 7 < 8 by norm_num)) hlam.le
  have ofNat2 := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 7 < 49 by norm_num)) hlam.le
  have dvdRflAlg := hK.mulBoundAux_6 (show 7 < 40 by norm_num)
  have dvdRflMk := hK.mulBoundAux_6 (show 7 < 49 by norm_num)
  have htRkBd := hK.mulBoundAux_6 (show 7 < 60 by norm_num)
  have mkHu : K.erA 7 ≤ K.lam * K.erA 7 := le_mul_of_one_le_left (hK.valPos4 7).le hK.lamBound_3
  have p1 : K.erA 4 * K.erA 3 = K.erA 7 * K.lam := RealDep.LamLowDepData.mulEqLam 4 3
  have p2 := mul_le_mul_of_nonneg_right hk₁ (hK.valPos4 3).le
  have valuePosOneNeZero : 0 ≤ K.lam * K.erA 7 := mul_nonneg hlam.le (hK.valPos4 7).le
  rw [f4, e1]
  linarith
set_option maxRecDepth 8192 in
theorem depMatrix_3 : DepCondCond_23 := by
  intro varArith hMk aevalCoeff_5 hBallMembership_2 hPolyEq_2 A d n ι _ _ K dep τ a hK hS V ω p x hω hp rulesAux_11 hx htLeRk
  have hM := hMk K hK
  have hR := aevalCoeff_5 K hK (mat2 dep)
  obtain ⟨-, -, -, -, -, -, -, -, -, shift6, -, -, primesCond_5, -⟩ := varArith.cardBd
  obtain ⟨-, hrp, -, hnx, hDx⟩ := V.rep 0 (fun β => ω (G.InrD.submatId β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.fin 0 (fun β => ω (G.InrD.submatId β))
  generalize V.x 0 (fun β => ω (G.InrD.submatId β)) = y at hrp hnx hDx hfin ⊢
  obtain ⟨hPtSmBd, hNatDegreeEq_2, hLam_21⟩ := hBallMembership_2 a hK hS V x hx htLeRk
  generalize x.eval V.val = T at hPtSmBd hNatDegreeEq_2 hLam_21 ⊢
  obtain ⟨hk₁, hk₂, hk₀, sqrt22⟩ := hK.mulBoundAux_13
  generalize ⌈K.erA 4⌉₊ = k at hk₁ hk₂ hk₀ sqrt22
  have hAevalNeZero_4 : 1 ≤ K.Q ^ 10 := hK.oneLePow 10
  have hSubmodCondEq : K.SubmodCond_8 1 y := hrp.1
  have hlowAux : K.S.SmH y := hM.submodCond_6 _ (hM.mid 1 y hSubmodCondEq hAevalNeZero_4)
  have hind := hM.ind k T y hPtSmBd hNatDegreeEq_2 sqrt22 hSubmodCondEq
  have hLevelEqLow : K.S.SmH ((k : ℝ≥0) • L2F.ofLatEl T) := hM.submodCond_6 _ hind.1
  have hrpImpl : K.ssrMvP a.F (G.wt dep 0 fun β => ω (G.InrD.submatId β)) y (K.erA 50) 10 (K.Q ^ 10) :=
    hR.mono a.F _ y _ _ _ _ _ _ hrp (hK.powLeLeOneInvPosLe (by norm_num : 50 ≤ 60)) (by norm_num) hAevalNeZero_4
  obtain ⟨hdist, hb⟩ := rulesAux_11 y hrpImpl
  have hπ : 0 ≤ K.π := hK.arithmeticOrder.1.le
  have hμ := hK.valueNonneg_10
  have hLevelEq_2 := primesCond_5 K.S a.F y _ _ _ (K.erA 60) (10 * K.π) K.μ (hR.levelAux a.F _ y _ _ _ hrp) le_rfl
    (by push_cast; linarith) (by simp)
  have hLevelEq_3 := primesCond_5 K.S a.F _ _ _ _ ((k : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ) (hLam_21 k) le_rfl
    (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.S.lamBinEntropy_2 ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (hK.powLeF (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (hK.oneLeLam 9) hμ
    linarith [hK.lamBinEntropy_2.2.1]
  have hsh := primesCond_5 K.S a.F _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (shift6 K.S a.F y _ _ _ _ _ _ hLevelEq_2 hLevelEq_3 hlowAux hLevelEqLow) le_rfl le_rfl hm
  have he0 : 0 ≤ K.erA 60 + (k : ℝ) / (K.Q : ℝ) ^ 15 + K.S.algIndepEqZero :=
    (add_nonneg) (add_nonneg (hK.valPos4 60).le (by positivity)) (Real.sqrt_nonneg _)
  have htop := a.top _ _ hind.2 he0 hsh
  have hValueEqZero_15 : k ≤ K.S.ratFuncSubmodule := sqrt22.trans ((Nat.le_mul_of_pos_left _ (hK.oneLePow 60)).trans hK.low.1)
  have hubAux := hPolyEq_2 d K.S.c₀ K.J (K.erA 10) _ _ a.q a.Λ p y T K.S.ratFuncSubmodule k K.S.hA.box K.S.one_le hValueEqZero_15 hfin hlowAux.2.1
    hPtSmBd a.intE hp hK.valuePos_3.le (hK.valPos4 10).le hdist (hb y) htop hDx
  have hC : K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) * Real.log (2 * K.S.ratFuncSubmodule) ≤ K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR1 : (1 : ℝ) ≤ K.S.ratFuncSubmodule := by exact_mod_cast K.S.one_le
    have diffExp : Real.log (2 * K.S.ratFuncSubmodule) ≤ 2 * K.S.ratFuncSubmodule :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) * Real.log (2 * K.S.ratFuncSubmodule) ≤ K.S.c₀ * K.S.ratFuncSubmodule * (2 * K.S.ratFuncSubmodule) :=
          mul_le_mul_of_nonneg_left diffExp (mul_nonneg K.S.hA.nonneg (by linarith))
      _ = 2 * K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := hK.lamBinEnt
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (lamLeMul hK k _ _ hk₁ hk₂ hnx
    (addBound_382 y T k)) hK.valuePos_3.le
  have hkAux : (0 : ℝ) < k := Nat.cast_pos.2 hk₀
  refine le_of_mul_le_mul_left ?_ hkAux
  linarith
end Arithmetic.E.UFRep
end
end
/- P.M14058 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
theorem varArithPre : SubmodCondArith_2 := by
  intro varArith liouvilleAux_30 liouvilleAux_74 A d n S b C J t Q pre
  have algebraMapEq_22 : PminBigOperatorsTheory.SubmodInjectiveCond := by
    have h := varArith.fib; unfold PminBigOperatorsTheory.SubmodCondCond at h; casesm* _ ∧ _; assumption
  have offData : PminBigOperatorsTheory.SubmodSupportMonomCond := by
    have h := varArith.fib; unfold PminBigOperatorsTheory.SubmodCondCond at h; casesm* _ ∧ _; assumption
  have kposIsCoprimeZeroLeft : PminBigOperatorsTheory.SubmodPrimesCond := by
    have h := varArith.fib; unfold PminBigOperatorsTheory.SubmodCondCond at h; casesm* _ ∧ _; assumption
  have submodCond_8 : SubmodCond_23 := by
    have h := varArith.rep; unfold HeightTransferSubmodCond at h; casesm* _ ∧ _; assumption
  have hSubmodCondEq_2 : SubmodCond_31 := by
    have h := varArith.rep; unfold HeightTransferSubmodCond at h; casesm* _ ∧ _; assumption
  have primesCond_2 : PrimesCond := by
    have h := varArith.leAddRightGood; unfold MaxCondCardCondCond at h; casesm* _ ∧ _; assumption
  have filterLeDivIff : PrimesLogCond_7 := by
    have h := varArith.leAddRightGood; unfold MaxCondCardCondCond at h; casesm* _ ∧ _; assumption
  have hVarArithEq_2 : PminBigOperatorsTheory.SubmodContainsSpecialLinear := varArith.arithmeticAux_71
  have hpb := liouvilleAux_30 S b C J t Q pre
  have hPreEq := liouvilleAux_74 S b C J t Q pre
  intro σ _ _ Z z α γ a y hc
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.hLe_4
  have hQ1Aux : (1 : ℝ) ≤ Q := by linarith
  have idealMembershipAddBound : 4000 ≤ t := hpb.1
  have ht1Aux : 1 ≤ t := by linarith
  have hJ1 : 1 ≤ J := by linarith [pre.facBd.hJBound]
  have hlam : t ^ b ≤ (S.lam : ℝ) := by rw [pre.num.lam]; exact Nat.le_ceil _
  have hPowEq_861 : 8 * (Q : ℝ) ^ 60 ≤ t :=
    calc 8 * (Q : ℝ) ^ 60 ≤ Q * (Q : ℝ) ^ 60 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (Q : ℝ) ^ 61 := by ring
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ hQ1Aux (by norm_num)
      _ ≤ t := pre.hPowBd14
  have htbAux : t ≤ t ^ b := le_self_pow₀ ht1Aux (by have := pre.facBd.hBBd2; omega)
  have zeroLeCardDistinct : ((Q ^ 122 : ℕ) : ℝ) ≤ t := by
    push_cast
    exact (pow_le_pow_right₀ hQ1Aux (by norm_num)).trans pre.hPowBd14
  have hk1Aux : (1 : ℝ) ≤ ((Q ^ 122 : ℕ) : ℝ) := by push_cast; exact one_le_pow₀ hQ1Aux
  have hρ : ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
  have torsionPoints_2 : (insertRangeSubmod S b J t Q).erA 60 = (S.lam : ℝ) / (Q : ℝ) ^ 60 := rfl
  have hkeyAux : 2 + √(12 * ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) + 8) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 :=
    addLeLam_3 pre.facBd.hBBd2 (one_le_pow₀ hQ1Aux) hPowEq_861 hlam hρ (Nat.cast_nonneg _)
  have hLamEqBy_27 : 1 + (S.lam : ℝ) * √((n : ℝ) / ((Q ^ 122 : ℕ) : ℝ)) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
    refine lamBound_36 (by positivity) (by linarith) (Nat.cast_nonneg _) ?_ (by linarith)
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast pre.addBd6
    have e1 : (((Q : ℝ) ^ 60) ^ 2) = (Q : ℝ) ^ 120 := by rw [← pow_mul]
    have e2 : ((Q ^ 122 : ℕ) : ℝ) = (Q : ℝ) ^ 120 * (Q * Q) := by push_cast; ring
    rw [e1, e2]
    have h0 : 0 ≤ (Q : ℝ) ^ 120 := by positivity
    generalize (Q : ℝ) ^ 120 = X at h0 ⊢
    have : (n : ℝ) * 4 ≤ Q * Q := by nlinarith
    nlinarith
  have hy : A.IsFinGenerated y := hc.residueEqZero.1.1
  let N : Fin (Q ^ 122) → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have hCasesm : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have hInjectiveEq_13 : Function.Injective N := fun v w hvw => by
    simp only [N] at hvw; exact Fin.ext (by omega)
  have hNle : ∀ v, |N v| ≤ ((Q ^ 122 : ℕ) : ℤ) := fun v => by
    have := v.isLt
    simp only [N]; rw [abs_le]; constructor <;> omega
  have exp149 : 1 ≤ Q ^ 122 := Nat.one_le_pow _ _ (by have := pre.hLe_4; omega)
  obtain ⟨F⟩ := algebraMapEq_22 Z z α γ y ⌊t ^ (b + 16)⌋₊ (Q ^ 122) (Q ^ 122) N 0 hc.hElimGt hc.ne hInjectiveEq_13 hNle exp149 hy hc.cardGt2.1
  have hok : ∀ u : ℕ, F.SrLam ((u : ℤ), 1) := fun u =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by have := hCasesm v; simp only [mul_one]; omega⟩
  have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
    hc.sum.trans (((pow_le_pow_right₀ hQ1Aux (by norm_num : 28 ≤ 200)).trans pre.hPowBd14).trans
      (le_self_pow₀ ht1Aux (by norm_num)))
  have hKBound_5 : 0 < Q ^ 122 ∧ ((Q ^ 122 : ℕ) : ℝ) ≤ t ^ 9 := ⟨exp149, zeroLeCardDistinct.trans (le_self_pow₀ ht1Aux (by norm_num))⟩
  have hPowEqLeSelfPow_44 : ((Q ^ 122 : ℕ) : ℝ) ≤ t ^ 10 := zeroLeCardDistinct.trans (le_self_pow₀ ht1Aux (by norm_num))
  have hnum := fun (u : ℕ) (hu : (u : ℝ) ≤ Real.exp J) =>
    hVarArithEq_2 F S b C J t a _ _ _ ((u : ℤ), 1) pre.num pre.facBd pre.nStrictBound hc.ne hc.hElimGt.1 hy hc.residueEqZero.2 hsum hc.ilImpl hKBound_5
      hPowEqLeSelfPow_44 hρ hc.cardGt2.2 (hok u) (powBoundAux_400 hJ1 hu)
  have hπ' : 2 * 0 + 2 * ((Q ^ 122 : ℕ) : ℝ) * Real.exp (z γ - z α) ≤ 2 * J ^ (-1 / 2 : ℝ) := by
    have hx : z γ - z α ≤ -t ^ 2 := by
      have := hc.completionE; change z γ + t ^ 2 ≤ z α at this; linarith
    have := expLePow_5 idealMembershipAddBound hJ1 hpb.2.2.2.2 zeroLeCardDistinct hx
    linarith
  refine ⟨fun u => F.fiber ((u : ℤ), 1), fun u hu => ?_, ?_⟩
  ·
    obtain ⟨-, hD, -, hrep⟩ := hnum u hu
    have hff := offData F S ((u : ℤ), 1) hy (hok u)
    refine ⟨⟨hff.1, BinFm.IntStep.mono hff.2.1 (le_trans hPreEq.nodes.2.1 (Nat.le_mul_of_pos_left _ (by norm_num))), ?_⟩, ?_⟩
    · change d.D _ ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast; nlinarith [sq_nonneg J]
    · have h1 := hSubmodCondEq_2 S _ a _ _ _ _ ((Q ^ 122 : ℕ) : ℝ≥0) hrep
      rw [smul_inv_smul₀ (by positivity)] at h1
      refine submodCond_8 S _ _ _ _ _ _ _ _ _ h1 ?_ ?_ ?_
      · rw [NNReal.coe_natCast, torsionPoints_2]
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      · change ((98 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) - _
        simp only [Nat.cast_ofNat]; linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        have : J ^ 5 ≤ J ^ 6 := pow_le_pow_right₀ hJ1 (by norm_num)
        push_cast; linarith
  ·
    obtain ⟨τ₀, inl57, hCasesm_4, hMon_2⟩ := kposIsCoprimeZeroLeft F S hy
      (le_trans (by have := pre.hLe_4; omega) (Nat.le_self_pow (by norm_num) Q)) hCasesm
    have coeff52 : F.suppLeUniv S ≤ J ^ (3 / 2 : ℝ) := (hnum 0 (by simp [Real.exp_nonneg])).1
    have hDepGtE := filterLeDivIff S τ₀ (J ^ (3 / 2 : ℝ)) 1 inl57 one_pos fun s => (hCasesm_4 s).trans coeff52
    have hμ : 2 * J ^ (3 / 2 : ℝ) / 1 ≤ J ^ 6 := by
      rw [div_one]
      have h1 : J ^ (3 / 2 : ℝ) ≤ J ^ 2 := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      have h2 : (2 : ℝ) ≤ J ^ 4 := le_trans (by linarith [pre.facBd.hJBound]) (le_self_pow₀ hJ1 (by norm_num))
      have e : J ^ 6 = J ^ 2 * J ^ 4 := by ring
      nlinarith [sq_nonneg J]
    have hX : radius (F.fiber (0, 1)).negShift ≤ ((Q ^ 122 * ⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) :=
      FromColsSubTh.rBd2 (offData F S (0, 1) hy (hok 0)).2.1
    rw [Nat.cast_mul] at hX
    have hBddDegreeEq : radius (F.fiber (0, 1)).negShift / ((Q ^ 122 : ℕ) : ℝ) ≤ ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; linarith [mul_comm ((Q ^ 122 : ℕ) : ℝ) ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ)]
    refine primesCond_2 S _ _ _ _ hDepGtE hμ fun q _ hq m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [RMA.zero_smul']
    · have hvAux : padicValInt (q : ℕ) (((q : ℕ) ^ m : ℕ) : ℤ) = m := by
        haveI := Fact.mk q.2
        rw [padicValInt.of_nat, padicValNat.prime_pow]
      have hs := hMon_2 q ((q : ℕ) ^ m) (pow_pos q.2.pos m)
      simp only [hvAux, NNReal.coe_natCast] at hs
      refine hs.trans ?_
      rw [torsionPoints_2]
      exact powLeMul_23 (Nat.one_le_cast.2 hm) hk1Aux hBddDegreeEq (Nat.cast_nonneg _) (inl57 q) hq hkeyAux
end Arithmetic.E.UFRep
end
end
/- P.M28604 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
section
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {K : RealDep d n}
set_option maxRecDepth 4096 in
theorem addLeLam (h : K.LamLowDepData) {ℓ N X₀ dstAux : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ) (hLe_97 : ℓ ≤ K.L) (hValEq_3 : 0 ≤ X₀)
    (hMulBound_39 : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2) (hValueNonneg_97 : 0 ≤ dstAux) (hLamBound_9 : dstAux ≤ N * (K.Q * K.lam)) :
    ℓ * (N * K.erA 50 * X₀ + K.erA 60 * (dstAux + 2 * (N * K.erA 50)) + 1) ≤
      N * ((K.erA 9 - 2 * K.erA 10) * K.lam * K.J) := by
  have hJA := h.valuePos_3
  have hlam := h.lamStrictBd
  have hQ := h.starPos
  have hL := h.valuePos_8
  have inlInr : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg inlInr (mul_nonneg hlam.le hJA.le)
  have hPowEqPowEq_2 : (K.Q : ℝ) ^ 8 * K.erA 50 = K.erA 42 := h.powEq_4 (a := 8) (i := 42) (j := 50) (by norm_num)
  have hPowEqPowEq : (K.Q : ℝ) ^ 31 * K.erA 73 = K.erA 42 := h.powEq_4 (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.erA 60 = K.erA 73 * K.J := RealDep.LamLowDepData.mulEqAdd_2 60
  have b₁ : ℓ * (N * K.erA 50 * X₀) ≤ K.erA 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 := (mul_le_mul_of_nonneg_right hLe_97 hValEq_3).trans hMulBound_39
    calc ℓ * (N * K.erA 50 * X₀) = (N * K.erA 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.erA 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg inlInr (h.valPos4 50).le)
      _ = K.erA 42 * (N * (K.lam * K.J)) / 2 := by rw [← hPowEqPowEq_2]; ring
  have b₂ : ℓ * (K.erA 60 * (dstAux + 2 * (N * K.erA 50))) ≤ K.erA 42 * (N * (K.lam * K.J)) := by
    have hLamEqZeroLe : K.erA 50 ≤ K.lam := (h.powLeLeOneInvPosLe (Nat.zero_le 50)).trans_eq RealDep.LamLowDepData.lamEq_3
    have hinAux : dstAux + 2 * (N * K.erA 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left hLamEqZeroLe inlInr
      linarith
    have hQ2Aux : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.powLeF (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.leTransOnePosLe_2]
    have relIndexAux_2 := (h.valPos4 60).le
    have hLamEq_6 := (h.valPos4 73).le
    calc ℓ * (K.erA 60 * (dstAux + 2 * (N * K.erA 50)))
        ≤ K.L * (K.erA 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) :=
          mul_le_mul hLe_97 (mul_le_mul_of_nonneg_left hinAux relIndexAux_2)
            (mul_nonneg relIndexAux_2 (add_nonneg hValueNonneg_97 (mul_nonneg zero_le_two (mul_nonneg inlInr (h.valPos4 50).le)))) hL.le
      _ = (K.erA 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.erA 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) =
            (K.L * K.erA 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.erA 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ2Aux hLamEq_6) hP
      _ = K.erA 42 * (N * (K.lam * K.J)) := by rw [← hPowEqPowEq]; ring
  have b₃ : ℓ ≤ K.erA 42 * (N * (K.lam * K.J)) := by
    have fieldRangeAux_3 : K.L ≤ K.J := div_le_self hJA.le (h.oneLeLam 13)
    have h1 : 1 ≤ K.erA 42 * N * K.lam :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (h.oneBound_7 (by norm_num)) hN) h.lamBound_3
    calc ℓ ≤ K.J := hLe_97.trans fieldRangeAux_3
      _ ≤ (K.erA 42 * N * K.lam) * K.J := le_mul_of_one_le_left hJA.le h1
      _ = K.erA 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.erA 10 + 3 * K.erA 42 ≤ K.erA 9 := by
    have c₁ := h.mulBoundAux_6 (i := 9) (j := 10) (by norm_num)
    have c₂ := h.mulBoundAux_6 (i := 41) (j := 42) (by norm_num)
    have c₃ := h.powLeLeOneInvPosLe (i := 9) (j := 41) (by norm_num)
    linarith [h.valPos4 9, h.valPos4 10, h.valPos4 42]
  have hMStrictBound_2 := mul_le_mul_of_nonneg_right hm hP
  have hLamEqMulNonneg : 0 ≤ K.erA 42 * (N * (K.lam * K.J)) := mul_nonneg (h.valPos4 42).le hP
  have hsplit : ℓ * (N * K.erA 50 * X₀ + K.erA 60 * (dstAux + 2 * (N * K.erA 50)) + 1) =
      ℓ * (N * K.erA 50 * X₀) + ℓ * (K.erA 60 * (dstAux + 2 * (N * K.erA 50))) + ℓ := by ring
  have hgoal : N * ((K.erA 9 - 2 * K.erA 10) * K.lam * K.J) =
      K.erA 9 * (N * (K.lam * K.J)) - 2 * (K.erA 10 * (N * (K.lam * K.J))) := by ring
  have hResEq_2 : 2 * (K.erA 10 * (N * (K.lam * K.J))) + 3 * (K.erA 42 * (N * (K.lam * K.J))) ≤
      K.erA 9 * (N * (K.lam * K.J)) := by
    have : (2 * K.erA 10 + 3 * K.erA 42) * (N * (K.lam * K.J)) =
        2 * (K.erA 10 * (N * (K.lam * K.J))) + 3 * (K.erA 42 * (N * (K.lam * K.J))) := by ring
    linarith
  rw [hsplit, hgoal]
  linarith
end
theorem depOneLt : DepCondCond_7 := by
  intro depHshape_2 liouvilleAux liouvilleAux_4 liouvilleAux_12 liouvilleAux_2 liouvilleAux_44 liouvilleAux_3
  intro A d n ι _ _ K dep τ h hs R q m hg N s t y hN hst hy
  have ratFuncEqTop := liouvilleAux K dep τ h hs
  have sub11 := liouvilleAux_4 K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have diffExp : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have hValueNonneg_25 : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) diffExp
  have hLe_97 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.logDetEqMax.1])
  obtain ⟨a, hDst_5, hDst_2, hDst_4, hDst_3⟩ :=
    liouvilleAux_12 K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have hDepEq_9 : K.ssrMvP R.Z a y (N * K.erA 50) 10 (K.Q ^ 10) :=
    (liouvilleAux_2 K h (toLexA K dep)).ext (algMap K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ ratFuncEqTop.injectiveAux_2 hDst_5 hDst_2 hy
  have evalEqZero_3 : FamA K.S R.Z (10 * K.π) 0 :=
    (liouvilleAux_44 K h R.Z R.Z (logLeRk2 K dep) 1 R.hElimGt (fun α => (ratFuncEqTop.size α).2) ratFuncEqTop.card.1).2.1
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.powBoundAux_13 (i := 10) (j := 59) (by norm_num)
    have h2 := h.oneLePow 10
    omega
  have dst := (liouvilleAux_3 K h R.Z a (aevalEqCoeff K dep τ) y R.y₀ (N * K.erA 50) (K.erA 60) 10 100 (K.Q ^ 10) 1 evalEqZero_3 hDepEq_9 R.depAux_9
    le_rfl (by norm_num) hc).2.1
  have limTop := ((A.pl q).matEqDist y ((m : ℝ≥0) • R.y₀)).1
  rw [L2F.eqNeSimpEq, RMA.matE2, NNReal.coe_natCast] at limTop
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * cPair y.negShift R.y₀.negShift) ≤ Real.log ((q : ℕ) : ℝ) * (A.pl q).b y (R.homCoords q m) :=
    mul_le_mul_of_nonneg_left limTop diffExp
  have hValEq_3 : 0 ≤ valLtOne K.S (aevalEqCoeff K dep τ) 0 := by unfold valLtOne; exact Real.sqrt_nonneg _
  have hValueNonneg_97 : 0 ≤ valLtOne K.S a 0 := by unfold valLtOne; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (sections K.S (fun x => (a x : ℝ)) (fun x => (aevalEqCoeff K dep τ x : ℝ)) -
      (N * K.erA 50 * valLtOne K.S (aevalEqCoeff K dep τ) 0 + K.erA 60 * (valLtOne K.S a 0 + 2 * (N * K.erA 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * cPair y.negShift R.y₀.negShift :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) hValueNonneg_25
  have hErrBd := addLeLam h (N := N) (Nat.one_le_cast.2 hN) hValueNonneg_25 hLe_97 hValEq_3 sub11.all hValueNonneg_97 hDst_4
  linarith [hDst_3, hI, hb, hErrBd]
end Arithmetic.E.UFRep
end
end
/- P.M10335 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits Arithmetic.E
open Arithmetic.G (InrD mat2)
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
set_option maxRecDepth 4096 in
theorem ValH.mulLeRangeInclusion (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) (hR : RangeInclusionDepDepData K dep τ) {R : DepSmDep K dep τ}
    {q : Nat.Primes} {m : ℕ} (hg : ValH R q m) (l : ι) :
    τ l * K.J ≤ (m * rangeInc K τ l : ℕ) * Real.log (q : ℕ) ∧ (m * rangeInc K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, -, h3, h4⟩ := hR.ringHomMembership_2 l
  have hcast : ((m * rangeInc K τ l : ℕ) : ℝ) * Real.log (q : ℕ) = (rangeInc K τ l : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) := by
    push_cast; ring
  rw [hcast]
  have hlo := hg.lo
  have hhi := hg.hi
  have maxNonneg_9 := hN.logDetEqMax.1
  have hp : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hN.powLeF (i := 0) (j := 13) (by norm_num)
  have hpL : (K.Q : ℝ) ^ 13 * K.L = K.J := hN.powEq_14
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 := hN.powEq_15 K.J (by norm_num)
  have hb2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.L := hN.powBoundAux_20 hN.valuePos_3.le (i := 13) (j := 47) (by norm_num)
  have ha0 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.valuePos_3.le (hN.powBd2 60).le
  have hL0Aux : 0 ≤ K.L := hN.valuePos_8.le
  have ht0Aux : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have ht1Aux : (τ l : ℝ) ≤ 1 := by exact_mod_cast hS.tau l
  have hRrNonneg : (0 : ℝ) ≤ rangeInc K τ l := Nat.cast_nonneg _
  generalize K.J / (K.Q : ℝ) ^ 60 = a at *
  generalize K.J / (K.Q : ℝ) ^ 47 = b at *
  generalize (K.Q : ℝ) ^ 13 = p at *
  generalize (m : ℝ) * Real.log (q : ℕ) = x at *
  generalize (rangeInc K τ l : ℝ) = r at *
  generalize (τ l : ℝ) = t at *
  have hb0Aux : 0 ≤ b := by rw [← hb]; exact mul_nonneg (by linarith) ha0
  have hab : a ≤ b := by rw [← hb]; exact le_mul_of_one_le_left ha0 (by linarith)
  have lamAux_78 : 0 ≤ K.L - a := by linarith
  constructor
  · have e1 : t * (p * K.L) = t * K.J := by rw [hpL]
    have e2 : t * (p * a) = t * b := by rw [hb]
    nlinarith [mul_le_mul_of_nonneg_left hlo hRrNonneg, mul_le_mul_of_nonneg_right h3 lamAux_78,
      mul_le_of_le_one_left hb0Aux ht1Aux]
  · have htp : t * p ≤ p := mul_le_of_le_one_left (by linarith) ht1Aux
    have hxL : x ≤ K.L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hxL hRrNonneg, mul_le_mul_of_nonneg_right (h4.trans (by linarith) : r ≤ p + 2) hL0Aux,
      mul_le_mul_of_nonneg_right hp hL0Aux]
theorem depGtInr_2 (hR : RangeInclusionDepDepData K dep τ) :
    SmLiftH (fun β : InrD dep => algMap K dep τ (β, false)) fun β => (Sum.inr (β, true) : toLexA K dep) := by
  refine ⟨fun β β' h => (Prod.mk.inj (hR.injectiveAux_2 h)).1, fun β β' h => ?_⟩
  exact Bool.false_ne_true (Prod.mk.inj (hR.injectiveAux_2 (show algMap K dep τ (β, false) = algMap K dep τ (β', true) from h))).2
theorem ValH.expDep (hN : K.LamLowDepData) (hR : RangeInclusionDepDepData K dep τ) {R : DepSmDep K dep τ} {q : Nat.Primes} {m : ℕ}
    (hg : ValH R q m) {z : ι → ℤ} (hz : ExpLogCond K q (fun l => m * rangeInc K τ l) z) (β : InrD dep) :
    |(z (G.InrD.submatId β) : ℝ)| * Real.exp (logLeRk2 K dep (Sum.inr (β, true)) + K.realAux_2) ≤
      Real.exp (logLeRk2 K dep (algMap K dep τ (β, false))) := by
  have hX : logLeRk2 K dep (Sum.inr (β, true)) = K.realAux_2 := rfl
  have hW : logLeRk2 K dep (algMap K dep τ (β, false)) = K.realAux_5 + (rangeInc K τ (G.InrD.submatId β) : ℕ) * K.L :=
    hR.hDepEqAdd β _ (hR.ringHomMembership_2 _).2.1
  rw [hX, hW]
  have hq : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.2 q.2.pos
  have maxNonneg_9 := hN.logDetEqMax.1
  have hzs := hN.logDetEqMax.2.2.2.1
  have hhi := hg.hi
  have hr1 : (1 : ℝ) ≤ (rangeInc K τ (G.InrD.submatId β) : ℕ) := by exact_mod_cast (hR.ringHomMembership_2 _).1
  have hpowA : ((q : ℕ) : ℝ) ^ (m * rangeInc K τ (G.InrD.submatId β)) ≤ Real.exp ((rangeInc K τ (G.InrD.submatId β) : ℕ) * K.L) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp]
    push_cast
    have h1 : (rangeInc K τ (G.InrD.submatId β) : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) ≤ (rangeInc K τ (G.InrD.submatId β) : ℝ) * K.L :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  calc |(z (G.InrD.submatId β) : ℝ)| * Real.exp (K.realAux_2 + K.realAux_2)
      ≤ Real.exp ((rangeInc K τ (G.InrD.submatId β) : ℕ) * K.L) * Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.realAux_2 + K.realAux_2) :=
        mul_le_mul_of_nonneg_right ((hz _).trans (mul_le_mul_of_nonneg_right hpowA (Real.exp_pos _).le))
          (Real.exp_pos _).le
    _ = Real.exp ((rangeInc K τ (G.InrD.submatId β) : ℕ) * K.L + K.J / (K.Q : ℝ) ^ 12 + (K.realAux_2 + K.realAux_2)) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (K.realAux_5 + (rangeInc K τ (G.InrD.submatId β) : ℕ) * K.L) := Real.exp_le_exp.2 (by linarith)
theorem submodDep_14 (hN : K.LamLowDepData) (Z : toLexA K dep → sm16) : saMvP (submodAux_21 1 Z) (eNNRealId (dep11 K dep τ 0) Z) K.π := by
  have e1 : submodAux_21 1 Z = Z := rfl
  have e2 : eNNRealId (dep11 K dep τ 0) Z = Z := by
    funext x ω
    simp [eNNRealId, dep11, topBot]
  rw [e1, e2]
  simp [saMvP, APF.ResGeo.eventProb, hN.arithmeticOrder.1.le]
theorem varArithDep : DepCondCond_3 := by
  intro varArith injectiveAlgebraMap_26 modMonomAux hSM A d n ι _ _ K dep τ hN hS R q m hg
  have hR := injectiveAlgebraMap_26 K dep τ hN hS
  have depAux_133 := modMonomAux K dep τ hN hS
  refine ⟨fun l => hg.mulLeRangeInclusion hN hS hR l, ?_⟩
  have hex : ∀ z : ι → ℤ, ∃ g : sgEquiv, ExpLogCond K q (fun l => m * rangeInc K τ l) z →
      saMvP (submodAux_21 g R.Z) (eNNRealId (dep11 K dep τ z) R.Z) K.π := by
    intro z
    by_cases hz : ExpLogCond K q (fun l => m * rangeInc K τ l) z
    · obtain ⟨g, hg'⟩ := hSM K hN (fun β : InrD dep => algMap K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.InrD.submatId β)) R.Z (logLeRk2 K dep) (depGtInr_2 hR) hS.card R.hElimGt (hg.expDep hN hR hz)
      refine ⟨g, fun _ => ?_⟩
      unfold saMvP at hg' ⊢
      exact hg'.trans (by linarith [hN.arithmeticOrder.1])
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else Classical.choose (hex z), if_pos rfl, fun z hz => ?_⟩
  have key : saMvP (submodAux_21 (if z = 0 then 1 else Classical.choose (hex z)) R.Z) (eNNRealId (dep11 K dep τ z) R.Z) K.π := by
    by_cases h0 : z = 0
    · subst h0
      rw [if_pos rfl]
      exact submodDep_14 hN R.Z
    · rw [if_neg h0]
      exact Classical.choose_spec (hex z) hz
  refine ⟨key, ?_⟩
  have hmapAux := varArith.var.2.2.2.2.1 _ _ _ key (fun α v => v (algMap K dep τ α))
  have e : (fun (α : mat2 dep) (ω : MSS) => eNNRealId (dep11 K dep τ z) R.Z (algMap K dep τ α) ω) = G.rkE dep z R.F := by
    funext α ω
    have h := congrFun (depAux_133.hDepEqFinrankEq z fun x => R.Z x ω) α
    simp only [Function.comp_apply] at h
    rw [show eNNRealId (dep11 K dep τ z) R.Z (algMap K dep τ α) ω = dep11 K dep τ z (fun x => R.Z x ω) (algMap K dep τ α) from rfl, h]
    rcases α with ⟨β, _ | _⟩ <;> rfl
  rw [← e]
  exact hmapAux
end Arithmetic.E.UFRep
end
end
/- P.M59977 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
section
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxRecDepth 4096 in
theorem addBound_196 {K : RealDep d n} (hK : K.LamLowDepData) : K.realAux_2 + K.S.real18 ≤ K.L := by
  have h1 := hK.logDetEqMax.2.2.1
  have h2 := hK.powBoundAux_20 hK.valuePos_3.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.valuePos_3.le (hK.powBd2 60).le
  show _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith
theorem divLeSelfValuePosLe {K : RealDep d n} (hK : K.LamLowDepData) : K.L ≤ K.J :=
  div_le_self hK.valuePos_3.le (hK.oneLeLam 13)
theorem depAux_114 {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.LamLowDepData) (pderivGt : RangeInclusionDepDepData K dep τ)
    (R : DepSmDep K dep τ) (β : InrD dep) (i : ℕ) (hi : i + 1 ≤ rangeInc K τ (G.InrD.submatId β)) :
    K.SubmodFactorialBoundCardSizesData R.Z (logLeRk2 K dep) (zModGtSub K dep β (i + 1)) (zModGtSub K dep β i) (depAux_5 K dep τ) R.yp := by
  have hi1 : i + 1 ≤ K.Q ^ 13 + 1 := hi.trans (pderivGt.ringHomMembership_2 (G.InrD.submatId β)).2.1
  have hi0Aux : i ≤ K.Q ^ 13 + 1 := (Nat.le_succ i).trans hi1
  refine ⟨R.hElimGt, fun δ => (pderivGt.size δ).2, pderivGt.card.1, ?_, ?_, R.toPDet.1, R.toPDet.2, ?_, pderivGt.sum.2.1⟩
  · intro h
    have := (pderivGt.inlInjEqEq β β (i + 1) i hi1 hi0Aux h).2
    omega
  · rw [pderivGt.hDepEqAdd β i hi0Aux, pderivGt.hDepEqAdd β (i + 1) hi1]
    have h1 := addBound_196 hK
    have h2 := hK.logDetEqMax.2.1
    push_cast
    linarith
  · have e1 : (fun j => depAux_5 K dep τ (zModGtSub K dep β (i + 1), j)) = dep3 (G.InrD.matDep β) (i + 1) :=
      funext fun j => pderivGt.hDepEq_2 β (i + 1) j hi
    have e0 : (fun j => depAux_5 K dep τ (zModGtSub K dep β i, j)) = dep3 (G.InrD.matDep β) i :=
      funext fun j => pderivGt.hDepEq_2 β i j (Nat.le_of_succ_le hi)
    rw [e1, e0]
    exact pderivGt.lamBound_6 β i
end
theorem varArithDep_2 : HeightTransferDepCondCond := by
  intro varArith liouvilleAux arithmeticCond liouvilleAux_17 A d n ι _ _ K dep τ hK hS R rkBd7 M hFinrankBoundBound hM hMb
  obtain ⟨-, -, -, -, -, -, -, primesCond_2, hBHq, primesCard, cardTransLt, arithmeticAux_110, -, filterPrimes_3, -⟩ := varArith.leAddRightGood
  obtain ⟨-, -, -, transfer, -⟩ := varArith.rep
  have hN := hK.num
  have pderivGt := liouvilleAux K dep τ hN hS
  have matE5 := arithmeticCond K hN
  have hμ := hN.valueNonneg_10
  have stepsA := primesCard K.S (Finset.univ : Finset (DepMatrixCarrier K dep)) K.μ
    (fun x P => (x.2 : ℕ) + 1 ≤ rangeInc K τ (G.InrD.submatId x.1) → ∀ m : ℕ,
      m * Real.log (P : ℕ) + logLeRk2 K dep (zModGtSub K dep x.1 x.2) + K.realAux_2 ≤ logLeRk2 K dep (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) →
      m * Real.log (P : ℕ) ≤ K.J → SgSm (A := A) (q := P) R.Z ((A.pl P).isUnitIffEval ((m : ℝ≥0) • R.yp))
        (fun v => Function.update v (zModGtSub K dep x.1 ((x.2 : ℕ) + 1))
          (v (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) + ((P : ℕ) : ℤ) ^ m * v (zModGtSub K dep x.1 x.2)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.erA 59))
    fun x _ => by
      by_cases hx : (x.2 : ℕ) + 1 ≤ rangeInc K τ (G.InrD.submatId x.1)
      · exact primesCond_2 K.S _ _ _ _ (liouvilleAux_17 K hK R.Z (logLeRk2 K dep) _ _ (depAux_5 K dep τ) R.yp
          (depAux_114 hN pderivGt R x.1 x.2 hx)) le_rfl fun P _ h _ => h
      · exact primesCond_2 K.S 0 _ _ _ (arithmeticAux_110 K.S _ fun P _ h => absurd h hx) hμ fun P _ h => h
  have hy₀ : K.S.SmH (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    refine matE5.low _ _ (matE5.smul (K.Q ^ 24) 1 R.y₀ R.depAux_9.1) ?_
    rw [mul_one]
    exact Nat.pow_le_pow_right (by have := hN.hLe_4; omega) (by norm_num)
  have argumentAux_3 := primesCard K.S rkBd7.toFinset K.S.lamBinEntropy_2
    (fun ω P => A.scalarIm P (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => primesCond_2 K.S _ _ _ _
      (transfer K.S _ _ hy₀ (matE5.low 1 _ (R.depMatrix ω).1 (hN.oneLePow 60))) le_rfl fun P _ h => h.1
  have hLevelEq := filterPrimes_3 K.S M (K.Q * K.J) hM (by simpa [Int.cast_abs] using hMb)
  have frobFp := hBHq K.S _ _ _ _ (hBHq K.S _ _ _ _ stepsA argumentAux_3) hLevelEq
  have hU : ((Finset.univ : Finset (DepMatrixCarrier K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast pderivGt.card.2.1
  have hPowEqBy_17 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.relLe (show 1 ≤ 15 by norm_num)
  have hC : (rkBd7.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le rkBd7).trans hFinrankBoundBound) hPowEqBy_17
  have hValSubringNonneg_3 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hN.relLe (show 1 ≤ 20 by norm_num)
  have realAux_73 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right hValSubringNonneg_3 hN.valuePos_3.le).trans hN.powBoundAux_83
  have h2 : (2 : ℝ) * K.μ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    mul_le_mul_of_nonneg_right (by linarith [hN.leTransOnePosLe]) hμ
  have hUnitsEq_2 := mul_le_mul_of_nonneg_right hU hμ
  have hClosureMembership := mul_le_mul hC hN.lamBinEntropy_2.2.1 hN.lamBinEntropy_2.1 (hN.powBd2 15).le
  have hmarkedImpl := mul_le_mul_of_nonneg_right (hN.powLeF (show 15 < 60 by norm_num)) hμ
  have mvPowerSeriesConstantCoeff_6 : 0 ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_nonneg (hN.powBd2 15).le hμ
  obtain ⟨q, hq, ⟨hqS, hqCImpl⟩, hMBd, -⟩ := cardTransLt K.S _ _ frobFp (hN.xLtCard (by linarith))
  have hlq : Real.log (q : ℕ) ≤ K.S.real18 := (K.S.hP q hq).2
  have hLqNonneg : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hIntermediateFieldMembership := addBound_196 hN
  have hLogEqLogNonneg_34 := hN.logDetEqMax.2.1
  have hzJ := hN.logDetEqMax.2.2.1
  have fieldRangeAux_3 := divLeSelfValuePosLe hN
  have hpos : 0 ≤ (K.L - K.realAux_2) / Real.log (q : ℕ) := div_nonneg (by linarith) hLqNonneg.le
  have hhi : (⌊(K.L - K.realAux_2) / Real.log (q : ℕ)⌋₊ : ℝ) * Real.log (q : ℕ) ≤ K.L - K.realAux_2 :=
    (le_div_iff₀ hLqNonneg).1 (Nat.floor_le hpos)
  have hlo : K.L - K.realAux_2 < ((⌊(K.L - K.realAux_2) / Real.log (q : ℕ)⌋₊ : ℝ) + 1) * Real.log (q : ℕ) :=
    (div_lt_iff₀ hLqNonneg).1 (Nat.lt_floor_add_one _)
  have hmpos : 0 < ⌊(K.L - K.realAux_2) / Real.log (q : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div hLqNonneg).2 (by linarith))
  refine ⟨q, ⌊(K.L - K.realAux_2) / Real.log (q : ℕ)⌋₊, ⟨hq, hmpos, by linarith, hhi, fun β i hi => ?_⟩, hMBd,
    fun ω hω => hqCImpl ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (pderivGt.ringHomMembership_2 (G.InrD.submatId β)).2.1)
  have hMatBd : (⌊(K.L - K.realAux_2) / Real.log (q : ℕ)⌋₊ : ℝ) * Real.log (q : ℕ) + logLeRk2 K dep (zModGtSub K dep β i) + K.realAux_2 ≤
      logLeRk2 K dep (zModGtSub K dep β (i + 1)) := by
    rw [pderivGt.hDepEqAdd β i hi1.le, pderivGt.hDepEqAdd β (i + 1) hi1]
    push_cast
    linarith
  exact hqS ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ hMatBd (by linarith [hN.logDetEqMax.1])
end Arithmetic.E.UFRep
end
end
/- P.M70092 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2 atomSupEq)
theorem expBound_17 {M : ℤ} {c : ℝ} (h : Arithmetic.intHt M ≤ c) : |(M : ℝ)| ≤ Real.exp c := by
  have hpos : (0 : ℝ) < max 1 |(M : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc |(M : ℝ)| ≤ max 1 |(M : ℝ)| := le_max_right _ _
    _ = Real.exp (Arithmetic.intHt M) := (Real.exp_log hpos).symm
    _ ≤ Real.exp c := Real.exp_le_exp.2 h
theorem zModEq_88 {N q k e : ℕ} {y y' : ℤ} (he : e ≤ k)
    (h : (q : ℤ) ^ e * y' ≡ y [ZMOD (N : ℤ)]) :
    (q : ZMod N) ^ k * ((y' : ℤ) : ZMod N) = ((y * (q : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
  have h₂ : (((q : ℤ) ^ e * y' : ℤ) : ZMod N) = ((y : ℤ) : ZMod N) :=
    (ZMod.intCast_eq_intCast_iff _ _ N).2 h
  have hk : (q : ZMod N) ^ k = (q : ZMod N) ^ (k - e) * (q : ZMod N) ^ e := by
    rw [← pow_add, Nat.sub_add_cancel he]
  push_cast at h₂ ⊢
  rw [hk, mul_assoc, h₂, mul_comm]
theorem congruenceLiouville : DepCondLiouvilleCond_7 := by
  intro varArith liouvilleAux_28 othersAux liouvilleAux_25 hPointRepEq liouvilleAux_22 liouvilleAux_23 liouvilleAux_27 congruence
    liouville reduction liouvilleAux_24
  intro A d T K s m Q' hK hT hQ hQ'
  have hN : K.LamLowDepData := hK.num
  obtain ⟨hsh, hlen, -⟩ := liouvilleAux_28 T K s m hT hQ
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have h := hT.subsetAdjoinInlMem
      rw [h0] at h
      norm_num at h
    · exact h0
  have hMLeIntermediateField : m ≤ K.Q := by
    rw [hQ]
    calc m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
      _ ≤ 100 * m ^ 3 := Nat.le_mul_of_pos_left _ (by norm_num)
  intro M hM hlpAux
  have hMatrixDistinct : |(M : ℝ)| ≤ Real.exp (K.Q * K.J) :=
    (expBound_17 hlpAux).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hMLeIntermediateField) hN.valuePos_3.le))
  obtain ⟨a, haM, rulesAux_11⟩ := hPointRepEq K T.dep T.τ hK hsh (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM hMatrixDistinct
  refine ⟨a.q, a.q.2, haM, (hN.subA a.q a.mem).2, ?_⟩
  intro y e hy
  obtain ⟨hle, hadm, -, -⟩ := othersAux T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := liouvilleAux_22 a hK hsh
  have hslAux : ∀ r ∈ T.rules, a.IntegralEqLogCond_2 r.ω := fun r hr =>
    rulesAux_11 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  obtain ⟨L, hL⟩ := liouvilleAux_24 T a V s m Q' y e hN hT hQ hQ' hy hslAux (liouvilleAux_23 a hN hsh V)
    (liouvilleAux_27 a hN hsh V) (congruence a hK hsh V) (liouville a hN hsh V)
  refine ⟨L, ?_⟩
  obtain ⟨hw, hsum, -⟩ := varArith.unifEqRoot T s m hT
  let g : AtomRulesTh.RelativeAt T → G.DepTight T.dep (T.ι → ℤ) :=
    G.DepTight.map fun v : AtomRulesTh.Pt T => polynomialMvPoly_4 a.q a.PrimrecConstCond y e v.1
  have hok : ∀ x ∈ (AtomRulesTh.unifEqRoot T s).map (fun x => x.map g), x.ForAllA a.SrLam := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact sm6.ForAllA.accCard (q := fun i => a.SrLam (g i)) (fun i hi => (sm6.atomIff _ _).2 hi)
      ((hw x₀ hx₀).1.mono fun i hi => ⟨hadm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have htLeRk : (((AtomRulesTh.unifEqRoot T s).map fun x => x.map g).map saMvP2).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (saMvP2 ∘ fun x : sm6 (AtomRulesTh.RelativeAt T) => x.map g) = saMvP2 := funext fun x => atomSupEq g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, hPW, realAux_31, hPowBound_76, E', hEImpl, hred⟩ :=
    reduction a hN hsh V ((AtomRulesTh.unifEqRoot T s).map fun x => x.map g) M hok htLeRk hM hMatrixDistinct
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  haveI : NeZero ((P : ℕ) ^ T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) := by
    have hcop : Nat.Coprime (a.q : ℕ) ((P : ℕ) ^ T.n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 fun h => realAux_31 (Subtype.ext h.symm))
    exact (ZMod.isUnit_iff_coprime _ _).2 hcop
  have hσ := hN.lamLeSig
  refine ⟨(P : ℕ), inferInstance, inferInstance, A.res P, K.S.ζ' P, K.sig, valuationEqAeval_2 a.q a.PrimrecConstCond 0 E',
    ?_, ?_, (liouvilleAux_25 ((P : ℕ) ^ T.n) a.q a.PrimrecConstCond 0 E' hunit).1 hEImpl, ?_, ?_, ?_⟩
  · intro hdvd
    have hPp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 P.2
    rcases hPp.dvd_or_dvd hdvd with h | h
    · exact realAux_31 (Subtype.ext ((Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 h)))
    · exact hPowBound_76 h
  · rw [hN.sigEq_2]
    exact K.S.exact P hPW
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast hMLeIntermediateField
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.powLeF (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.powBd15
    linarith [hσ.1, hN.starPos]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.sigPosAux.le (by linarith [hσ.2, hN.lamStrictBd]) 3
      _ ≤ _ := (hN.subA P hPW).1
  · intro y' hy'
    have hfr : ∀ v, G.rkE T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (valuationEqAeval_2 a.q a.PrimrecConstCond 0 E') =
        valuationEqAeval_2 a.q a.PrimrecConstCond (polynomialMvPoly_4 a.q a.PrimrecConstCond y e v) E' := fun v =>
      (liouvilleAux_25 ((P : ℕ) ^ T.n) a.q a.PrimrecConstCond (polynomialMvPoly_4 a.q a.PrimrecConstCond y e v) E' hunit).2 _ fun l =>
        zModEq_88 (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have negYAux : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have realAux_44 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.powBd2 4) (by positivity), negYAux]
      have e4 : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [e4]
      nlinarith [mul_le_mul_of_nonneg_left realAux_44 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    intro x hx
    have h1 := hred _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [atomSupEq] at h1
    have h2 : (x.map g).eval (fun i => a.specialisesElim i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.DepTight.map fun v : AtomRulesTh.Pt T => fun l => ((y' v.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n)))).eval
          (G.prodGt2 (K.S.ζ' P) (valuationEqAeval_2 a.q a.PrimrecConstCond 0 E') K.sig) := by
      rw [sm6.eval17, sm6.eval17]
      congr 1
      funext i
      show (K.S.ζ' P (valuationEqAeval_2 a.q a.PrimrecConstCond (polynomialMvPoly_4 a.q a.PrimrecConstCond y e i.y.1) E') (G.wt T.dep i.s i.t)).step (i.β * K.sig) =
        (K.S.ζ' P (G.rkE T.dep (fun l => ((y' i.y.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (valuationEqAeval_2 a.q a.PrimrecConstCond 0 E'))
          (G.wt T.dep i.s i.t)).step (i.β * K.sig)
      rw [hfr]
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb
end Arithmetic.E.UFRep
end
end
/- P.M95452 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2 oneBd17)
namespace DepPrimesMatrixDepData
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}
theorem succPowLePowRightLe (ops : DepSubCond_2) (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) {T : A.M.Sub Unit} {U : matrixDep_5 A n (mat2 dep)}
    {ϱ real38 : ℝ} {c c' : ℕ} (h : a.submodAux_47 T U ϱ c) (hLamBd3 : ϱ ≤ real38) (hc : c ≤ c') : a.submodAux_47 T U real38 c' :=
  (ops a hN hS T T U U ϱ real38 c c' h).1 hLamBd3 hc
theorem evalGt_27 (ops : DepSubCond_2) (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) {α : Type} (f : α → A.M.Sub Unit)
    (U : α → matrixDep_5 A n (mat2 dep)) (ϱ : ℝ) (c : ℕ) (x : sm6 α) (hx : x.ForAllA fun i => a.submodAux_47 (f i) (U i) ϱ c)
    (hc : saMvP2 x * (c + 1) ≤ K.Q ^ 9) :
    a.submodAux_47 (x.eval f) (fun P E => x.eval fun i => U i P E)
      (saMvP2 x * ϱ + ((saMvP2 x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (saMvP2 x * (c + 1) - 1) := by
  induction x with
  | atom i => exact succPowLePowRightLe ops hN hS hx (by simp [saMvP2]) (by simp [saMvP2])
  | sup x y ihx ihy =>
    have hw : saMvP2 (sm6.sup x y) = saMvP2 x + saMvP2 y := rfl
    have hpx : 0 < saMvP2 x * (c + 1) := Nat.mul_pos (oneBd17 x) c.succ_pos
    have hpy : 0 < saMvP2 y * (c + 1) := Nat.mul_pos (oneBd17 y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine succPowLePowRightLe ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).1 (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
  | inf x y ihx ihy =>
    have hw : saMvP2 (sm6.inf x y) = saMvP2 x + saMvP2 y := rfl
    have hpx : 0 < saMvP2 x * (c + 1) := Nat.mul_pos (oneBd17 x) c.succ_pos
    have hpy : 0 < saMvP2 y * (c + 1) := Nat.mul_pos (oneBd17 y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine succPowLePowRightLe ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).2 (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
theorem powBoundAux_857 (varArith : VarRepInlCondLiouvilleData) (hR : DepCond_3) (hF : SubgroupEquivCardCond_2) (ops : DepSubCond_2) (hN : K.LamLowDepData)
    (hS : DepTauDep K dep τ) {T T' : A.M.Sub Unit} {U : matrixDep_5 A n (mat2 dep)} {ϱ real38 : ℝ} {c c' : ℕ}
    (hT : a.submodAux_47 T U ϱ c) (hT' : a.submodAux_47 T' U real38 c') (hcc : c + c' ≤ K.Q ^ 9) :
    RLat.rkDist T T' ≤ 2 * (ϱ + real38 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨hsup, hinf⟩ := (ops a hN hS T T' U U ϱ real38 c c' hT).2 hT' hcc
  obtain ⟨-, -, B₁, hB₁, h₁⟩ := hsup
  obtain ⟨-, -, B₂, hB₂, h₂⟩ := hinf
  obtain ⟨B₃, hEncardLePow, h₃⟩ :=
    (hF K hN a.F a.F a.wittVec4 1 a.hElimGt (fun α => (a.size α).2) (hR K dep τ hN hS).card.2.2).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmono, -⟩ := varArith.var
  have hμ : 0 ≤ K.μ := hN.lamBinEntropy_2.1.trans hN.lamBinEntropy_2.2.1
  have hPowEqBy_176 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have hmarkedImpl := hN.powBoundAux_13 (i := 9) (j := 60) (by norm_num)
    have h1 := hN.oneLePow 9
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, hPW, logHt8⟩ : ∃ P ∈ K.S.W, P ∉ B₁ ∪ B₂ ∪ B₃ := by
    by_contra hNeA
    push_neg at hNeA
    have hsub : K.S.W.card ≤ (B₁ ∪ B₂ ∪ B₃).card := Finset.card_le_card fun P hP => hNeA P hP
    have hu₁ := Finset.card_union_le (B₁ ∪ B₂) B₃
    have hu₂ := Finset.card_union_le B₁ B₂
    have hcard : (K.S.W.card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      exact_mod_cast (by omega : K.S.W.card ≤ B₁.card + B₂.card + B₃.card)
    have hm := mul_le_mul_of_nonneg_right hPowEqBy_176 hμ
    linarith [hN.logBd]
  have hP₁ := h₁ P hPW fun h => logHt8 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hP₂ := h₂ P hPW fun h => logHt8 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  obtain ⟨E, hE⟩ := h₃ P hPW fun h => logHt8 (Finset.mem_union_right _ h)
  have hEImpl := hmono ((P : ℕ) ^ n) a.F E (10 * K.π) (90 * K.π) hE (by linarith [hN.arithmeticOrder.1])
  have hd₁ := hP₁.2 E hEImpl
  have hd₂ := hP₂.2 E hEImpl
  simp only [sup_idem] at hd₁
  simp only [inf_idem] at hd₂
  have v₁ := RLat.subBd (A.red P (T ⊔ T')) (U P E)
  have v₂ := RLat.subBd (A.red P (T ⊓ T')) (U P E)
  have r₁ : RLat.val (A.red P (T ⊔ T')) = RLat.val (T ⊔ T') := A.rank_red P _
  have r₂ : RLat.val (A.red P (T ⊓ T')) = RLat.val (T ⊓ T') := A.rank_red P _
  rw [r₁, abs_le] at v₁
  rw [r₂, abs_le] at v₂
  show RLat.val (T ⊔ T') - RLat.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]
end DepPrimesMatrixDepData
set_option maxRecDepth 8192 in
theorem boxOps : DepCondCond_26 := by
  intro varArith hR hF ops A d n ι _ _ K dep τ a hN hS
  refine ⟨fun f U ϱ c x hx hc => ?_, fun T T' U ϱ real38 c c' hT hT' hcc =>
    DepPrimesMatrixDepData.powBoundAux_857 varArith hR hF ops hN hS hT hT' hcc⟩
  have he : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  refine DepPrimesMatrixDepData.succPowLePowRightLe ops hN hS (DepPrimesMatrixDepData.evalGt_27 ops hN hS f U ϱ c x hx hc) ?_ (Nat.sub_le _ _)
  have hw : (1 : ℝ) ≤ saMvP2 x := by exact_mod_cast oneBd17 x
  nlinarith
end Arithmetic.E.UFRep
end
end
/- P.M31174 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM (sm6 mat7 UFRep FSF onePosLeRfl_2)
namespace PosMulAtTopSingleInductionTheory
open APF.PPM hiding IntLog DepTight InrD mat2 rkE wt rkBd PadicFrobenius Data existsFiniteDimensionalFinrank submatrixEq_2 zMembership_2 prodGt2 sgEval sm3 Pt TightCond SubmodForAllDataCond_2
open Ultralimits.IndepH RLat
section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
variable {R : UFTopUnif} {a b c : ℕ → ℕ}
structure MatrixDepFinrankEqDepData (R : UFTopUnif) (τ : ι → ℝ≥0) (W : DistGtValSubringFilterDepth R a b c) (Z : mat2 dep → smVarieties) : Prop where
  hElimGt : R.LocMeasureCond_2 Z (matrixDep_10 dep R τ)
  finrankEqDep_2 : ∀ y, NatAbsMin R τ y → R.LocMeasureCond_2 (rkE dep y Z) (matrixDep_10 dep R τ)
  finrankEqGt_2 : ∀ y E, R.FilterPrimesPrimes Z E → R.FilterPrimesPrimes (rkE dep y Z) fun p => rkE dep (residueFieldValSubring p.1 ((p.2 : ℕ) ^ R.n) y) (E p)
  depEq_26 : ∀ y, NatAbsMin R τ y → ∀ s s' t t',
    finrankEqDep dep W Z y (s + s') (t + t') = (APF.Ultralimits.MetricCone.box (finrankEqDep dep W Z y s t) (finrankEqDep dep W Z y s' t'))
  depEq_24 : ∀ y, NatAbsMin R τ y → ∀ (ξ : ℝ≥0) s t, finrankEqDep dep W Z y (ξ • s) (ξ • t) = ξ • finrankEqDep dep W Z y s t
  depIff_2 : ∀ y, NatAbsMin R τ y → ∀ s t, finrankEqDep dep W Z y s t = 0 ↔ s = 0 ∧ t = 0
  depEq_20 : ∀ y, NatAbsMin R τ y → ∀ s t, (∀ β, s β ≤ t β ∨ y (InrD.submatId β) = 0) → finrankEqDep dep W Z y s t = finrankEqDep dep W Z 0 s t
  depEq_21 : ∀ y, NatAbsMin R τ y → ∀ s t, W.D (finrankEqDep dep W Z y s t) = matA (finrankEqDep dep W Z y s t) (depSubmatrixEq dep W τ Z y)
  depEqZero_5 : ∀ y, NatAbsMin R τ y → ∀ s t, matA (finrankEqDep dep W Z y s 0) (finrankEqDep dep W Z y 0 t) = 0
  topDep : ∀ y, NatAbsMin R τ y → ∀ 𝔭 : valSr, 𝔭.SrLam R → 𝔭.depth R = 1 → W.toLimitGeometry.Top 𝔭 (depSubmatrixEq dep W τ Z y)
  depAux_44 : ∀ y, NatAbsMin R τ y → ∀ 𝔭 : valSr, 𝔭.SrLam R → 0 < 𝔭.depth R → ∀ s s' t t',
    W.toLimitGeometry.SmMat3 𝔭 (finrankEqDep dep W Z y s t) (finrankEqDep dep W Z y s' t')
  finEq_2 : ∀ y, NatAbsMin R τ y → ∀ (u : ℕ → ℕ) (l : ι), dep l = 1 → (valSr.fin u).SrLam R → 0 < (valSr.fin u).depth R →
    2 * (valSr.fin u).depth R < τ l → y l = coeffEqSupp u → ∀ s : InrD dep → ℝ≥0, (∀ β, s β = if InrD.submatId β = l then 1 else 0) →
    W.ν (.fin u) (finrankEqDep dep W Z y s 0) = W.ν (.fin u) (finrankEqDep dep W Z 0 s 0)
  infEq_2 : W.toLimitGeometry.UFRep → ∀ u : ℕ → ℕ, (valSr.inf u).SrLam R → (valSr.inf u).depth R = 1 → ∀ y, LogMaxCond R y →
    W.ν (.inf u) (depSubmatrixEq dep W τ Z y) = W.ν (.inf u) (depSubmatrixEq dep W τ Z 0)
end Frames
def DepMatrixCond_2 : Prop :=
  ∀ (R : UFTopUnif) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), 0 < R.n →
    (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    ∃ Z : mat2 dep → smVarieties, ∀ {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c), MatrixDepFinrankEqDepData dep R τ W Z
section PairUpper
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) {R : UFTopUnif}
structure Data (X : mat7) (R : UFTopUnif) (τ : ι → ℝ≥0) where
  S : FSF X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : mat2 dep → smVarieties
  vEqZero : MatrixDepFinrankEqDepData dep R τ (onePosLeRfl_2 S.toIndepH hn) Z
  E : ∀ p : ℕ × Nat.Primes, mat2 dep → ResGeo.MSS → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.FilterPrimesPrimes Z E
namespace Data
variable {dep} {X : mat7} {τ : ι → ℝ≥0} (d : Data dep X R τ)
abbrev T : IndepH R := d.S.toIndepH
def s : ℝ := √d.T.κ
def homCoords (y : ι → unifOnA) (s t : InrD dep → ℝ≥0) : d.T.X := finrankEqDep dep (onePosLeRfl_2 d.T d.hn) d.Z y s t
def valA2 (y : ι → unifOnA) : d.T.X := d.homCoords y (fun β => τ (InrD.submatId β)) 0
def val (x : DepTight dep (ι → unifOnA)) : d.T.SubGtCarrier := (d.T.supId (d.homCoords x.y x.s x.t)).step (x.β * d.s)
def valPrimes (z : ι → unifOnA) : Set d.T.SubGtCarrier := {U | ∃ V, d.T.idlInc V = U ∧ d.T.valPrimes (d.valA2 z) V}
def ixA (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.SubGtCarrier) : ℝ := d.T.lengthA u (g * d.s) (d.T.matAckMem U) (d.T.matAckMem U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.mvPolynomialIff p.1)
theorem valuePos_57 : 0 < d.s := Real.sqrt_pos.2 d.T.hValuePos_7
include d in
theorem transLt_3 {y : ι → unifOnA} (hy : LogMaxCond R y) : NatAbsMin R τ y :=
  fun l => ⟨(hy l).1, (hy l).2.trans_lt (by exact_mod_cast (d.hτ l).1)⟩
include d in
theorem depthAux_15 : NatAbsMin R τ 0 := by
  refine fun l => ⟨UFTopUnif.cGt _, ?_⟩
  have := (UFTopUnif.limsupReal (R := R) (APF.PPM.FramesWeightsTheory.tendstoGtLog_5 (R := R) (0 : ℤ))).trans_lt (d.hτ l).1
  exact this
variable {y z : ι → unifOnA} {u : ℕ → ℕ} {g : ℝ}
theorem top (hy : NatAbsMin R τ y) : d.T.valLePow3.Top (P₀ R) (d.valA2 y) :=
  d.vEqZero.topDep y hy _ valuationSubringEqOne.1 valuationSubringEqOne.2
theorem depEqEq_2 (hy : NatAbsMin R τ y) {s t : InrD dep → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y (InrD.submatId β) = 0) :
    d.homCoords y s t = d.homCoords 0 s t :=
  d.vEqZero.depEq_20 y hy s t h
theorem addEq_49 (hy : NatAbsMin R τ y) (s s' t t' : InrD dep → ℝ≥0) :
    d.homCoords y (s + s') (t + t') = (APF.Ultralimits.MetricCone.box (d.homCoords y s t) (d.homCoords y s' t')) :=
  d.vEqZero.depEq_26 y hy s s' t t'
theorem depIdEq (hy : NatAbsMin R τ y) (ξ : ℝ≥0) (s t : InrD dep → ℝ≥0) : d.homCoords y (ξ • s) (ξ • t) = ξ • d.homCoords y s t :=
  d.vEqZero.depEq_24 y hy ξ s t
theorem valuationEq_59 (hy : NatAbsMin R τ y) (s t : InrD dep → ℝ≥0) : d.T.D (d.homCoords y s t) = matA (d.homCoords y s t) (d.valA2 y) :=
  d.vEqZero.depEq_21 y hy s t
theorem logE10 (hy : NatAbsMin R τ y) (s t : InrD dep → ℝ≥0) : matA (d.homCoords y s 0) (d.homCoords y 0 t) = 0 :=
  d.vEqZero.depEqZero_5 y hy s t
theorem mvPEqLam (hy : NatAbsMin R τ y) (t : InrD dep → ℝ≥0) : d.T.valLePow3.SmMat3 (P₀ R) (d.valA2 y) (d.homCoords y 0 t) :=
  d.vEqZero.depAux_44 y hy _ valuationSubringEqOne.1 (valuationSubringEqOne.2.symm ▸ one_pos) _ _ _ _
theorem finrankEqGt (hy : NatAbsMin R τ y) (s t : InrD dep → ℝ≥0) :
    d.T.KillingSm (d.homCoords y s t) fun p => d.T.ζ p (rkE dep (residueFieldValSubring p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt dep s t) :=
  d.T.overEqUnfoldGt (fun α => ⟨_, (d.vEqZero.finrankEqDep_2 y hy).addGtLog α⟩) (d.vEqZero.finrankEqGt_2 y _ d.hat) _
theorem mvPolyEqSubtype {x : DepTight dep (ι → unifOnA)} (hy : NatAbsMin R τ x.y) (hx : x.ElimInr2) :
    Continuous fun c => APF.val ((d.T.supId (d.homCoords x.y x.s x.t)).step c) := by
  refine (d.finrankEqGt hy _ _).continuousGtSupEq (fun e => ?_) ?_
  · have := (d.vEqZero.depIff_2 x.y hy x.s x.t).1 e
    exact hx.elim (· this.1) (· this.2)
  · filter_upwards [d.S.normal, (d.vEqZero.finrankEqGt_2 x.y _ d.hat).1] with p hp hu using hp _ _ hu
theorem valuationPrimesMembership (x : DepTight dep (ι → unifOnA)) (hy : NatAbsMin R τ x.y) (hx : x.ElimInr2) : d.val x ∈ d.valPrimes x.y := by
  have e : d.T.indepCond (d.homCoords x.y x.s x.t) (d.valA2 x.y) = d.T.D (d.homCoords x.y x.s x.t) :=
    le_antisymm (d.top hy _) ((d.valuationEq_59 hy _ _).trans_le (d.T.valLePow3.matrixBound_9 _ _ _ valuationSubringEqOne.1))
  obtain ⟨V, hV, h⟩ := rkEqSpan _ (d.mvPolyEqSubtype hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩
theorem valuationPrimesMembership_2 (x : DepTight dep (ι → unifOnA)) (hy : LogMaxCond R x.y) (hx : x.ElimInr2) : d.val x ∈ d.valPrimes 0 := by
  have e : d.T.valLePow3.ν (P₀ R) (d.valA2 x.y) = d.T.valLePow3.ν (P₀ R) (d.valA2 0) :=
    d.vEqZero.infEq_2 d.T.evalIff _ valuationSubringEqOne.1 valuationSubringEqOne.2 x.y hy
  have h := d.valuationPrimesMembership x (d.transLt_3 hy) hx
  simpa only [valPrimes, valuationPrimesIff e] using h
theorem distBd6 (t : InrD dep → ℝ≥0) (U : d.T.SubGtCarrier) (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  simp only [val, zero_mul] at h ⊢
  have zero : d.homCoords 0 0 0 = 0 := (d.vEqZero.depIff_2 0 d.depthAux_15 0 0).2 ⟨rfl, rfl⟩
  induction t using Pi.single_induction with
  | zero => rw [zero, supEq_8.aevalIff, L2F.stepEqBot, ite_eq_left le_rfl]; exact le_top
  | add f g hf hg =>
    have := d.addEq_49 d.depthAux_15 0 0 f g
    rw [add_zero] at this
    rw [this, supEq_8.box]
    simpa using (le_inf hf hg).trans (L2F.stepBd6 _ _ 0 0)
  | single β ξ =>
    have := d.depIdEq d.depthAux_15 ξ 0 (Pi.single β 1)
    rw [smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
    rw [this, supEq_8.smul]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [RMA.zero_smul', L2F.stepEqBot, ite_eq_left le_rfl]
      exact le_top
    · rw [L2F.stepBd hξ, zero_div]
      exact h β
theorem mulEq_481 (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (V V' : d.T.sa3) :
    d.ixA u g (d.T.idlInc V) (d.T.idlInc V') = d.T.lengthA u (g * d.s) V V' / d.s := by
  rw [ixA, keyBdEq hu (mul_nonneg hg d.valuePos_57.le) (d.T.idealInclusionEqT _) (d.T.idealInclusionEqT _)]
theorem finBd2 (U U' : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) :
    d.ixA u g U U' ≤ (valSr.fin u).depth R * g * rel U U' := by
  have := finBd hu (mul_nonneg hg d.valuePos_57.le) (d.T.matAckMem U) (d.T.matAckMem U')
  rw [idealInclusionEqT, idealInclusionEqT] at this
  rw [ixA, div_le_iff₀ d.valuePos_57]
  linarith
theorem addBd25 (U U' hGt_10 : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) :
    d.ixA u g U hGt_10 ≤ d.ixA u g U U' + d.ixA u g U' hGt_10 := by
  rw [ixA, ixA, ixA, ← add_div]
  exact div_le_div_of_nonneg_right (tBound_2 hu (mul_nonneg hg d.valuePos_57.le) _ _ _) d.valuePos_57.le
theorem valLeAdd2 (U' : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (hz : NatAbsMin R τ z) :
    ∀ U₁ ∈ d.valPrimes z, ∀ U₂ ∈ d.valPrimes z, d.ixA u g (U₁ ⊔ U₂) U' ≤ d.ixA u g U₁ U' + d.ixA u g U₂ U' := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.hyperfilterNeMul.surj U'
  have := h₁.1.addBound_115 h₂.1 hu (mul_nonneg hg d.valuePos_57.le) V'
  rw [(h₁.valuationPrimesEqZero (d.top hz) h₂).2.2, add_zero] at this
  rw [← idealInc, d.mulEq_481 hu hg, d.mulEq_481 hu hg, d.mulEq_481 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.valuePos_57.le
theorem valLeAdd (U' : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (hz : NatAbsMin R τ z) :
    ∀ U₁ ∈ d.valPrimes z, ∀ U₂ ∈ d.valPrimes z, d.ixA u g U' (U₁ ⊓ U₂) ≤ d.ixA u g U' U₁ + d.ixA u g U' U₂ := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.hyperfilterNeMul.surj U'
  have := h₁.1.addBound_124 h₂.1 hu (mul_nonneg hg d.valuePos_57.le) V'
  rw [(h₁.valuationPrimesEqZero (d.top hz) h₂).2.2, add_zero] at this
  rw [← idealInc2, d.mulEq_481 hu hg, d.mulEq_481 hu hg, d.mulEq_481 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.valuePos_57.le
theorem intSubr (s : InrD dep → ℝ≥0) (β : ℝ) (l : ι) (hl : dep l = 1) (hu : (valSr.fin u).SrLam R)
    (hd : 0 < (valSr.fin u).depth R) (h2 : 2 * (valSr.fin u).depth R < τ l) (hg : 0 ≤ g) (hz : NatAbsMin R τ z)
    (e : z l = coeffEqSupp u) (hs : ∀ b, s b = if InrD.submatId b = l then 1 else 0) :
    d.ixA u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (valueNonpos_5 (x := d.homCoords z s 0) (x' := d.homCoords 0 s 0) (β := β * d.s) hu
    (mul_nonneg hg d.valuePos_57.le) (d.vEqZero.finEq_2 z hz u l hl hu hd h2 e s hs)
    (d.T.idealInclusionEqT _).le ?_) d.valuePos_57.le
  rw [idealInclusionEqT, ← sub_mul]
  rfl
theorem finLeSum {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) (ω : ι → ℝ≥0) (γ : ℝ) (U K : d.T.SubGtCarrier)
    (hu : ∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f')))
    (hz : NatAbsMin R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hU : U ∈ d.valPrimes z) (hK : K ∈ d.valPrimes 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω (InrD.submatId β), 0⟩) (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω (InrD.submatId β), γ⟩ ≤ K) :
    (∑ f, (valSr.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.ixA (u f) (g f) U K := by
  obtain ⟨V, rfl, hV⟩ := hU
  obtain ⟨V', rfl, hV'⟩ := hK
  have inv : d.homCoords z 0 (fun β => ω (InrD.submatId β)) = d.homCoords 0 0 fun β => ω (InrD.submatId β) := d.depEqEq_2 hz fun _ => .inl zero_le
  have e : ((APF.Ultralimits.MetricCone.box (d.valA2 z) (d.homCoords 0 0 (fun β => ω (InrD.submatId β)))) : d.T.X) = (APF.Ultralimits.MetricCone.box (d.valA2 0) (d.homCoords 0 0 fun β => ω (InrD.submatId β))) := by
    rw [valA2, valA2, ← d.addEq_49 d.depthAux_15, ← inv, ← d.addEq_49 hz]
    exact d.depEqEq_2 hz fun β => (hω (InrD.submatId β)).imp (fun h => by simp [h]) And.right
  have hi₀ := d.logE10 d.depthAux_15 (fun β => τ (InrD.submatId β)) fun β => ω (InrD.submatId β)
  have h := IndepH.finLeSum (d.top d.depthAux_15) ((d.valuationEq_59 d.depthAux_15 _ _).trans ((MetricCone.matE _ _).trans hi₀)) hi₀.ge
    (d.mvPEqLam d.depthAux_15 _) (inv ▸ d.mvPEqLam hz _) e hV hV' lo hi (u := u) (g := fun f => g f * d.s)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.valuePos_57.le⟩) hd
  simp only [fun f => d.mulEq_481 (hu f).1 (hu f).2 V V']
  rw [← Finset.sum_div, le_div_iff₀ d.valuePos_57]
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  linarith
theorem tendstoGtLam_24 : Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.filterPrimes (𝓝 d.s) := by
  refine (d.T.hTendstoGtLam.sqrt.comp R.tendstoFilterPrimes).congr fun p => ?_
  simp [σ, Real.sqrt_div']
theorem evalEq_145 {x : sm6 (DepTight dep (ι → unifOnA))} (hx : x.ForAllA fun a => NatAbsMin R τ a.y ∧ a.ElimInr2) :
    ∃ V, d.T.idlInc V = x.eval d.val ∧
      d.T.SubalgebraMatrixTendstoLamData V fun p => (x.map (DepTight.map (residueFieldValSubring p.1 _))).eval (prodGt2 (d.T.ζ p) (d.E p) (d.σ p)) := by
  induction x with
  | atom a =>
    obtain ⟨V, hV, h⟩ := d.valuationPrimesMembership a hx.1 hx.2
    refine ⟨V, hV, (d.finrankEqGt hx.1 a.s a.t).stepGt_5 (d.mvPolyEqSubtype hx.1 hx.2).continuousAt h.1 hV
      (b := fun p => a.β * d.σ p) ?_⟩
    simpa only [mul_div_assoc] using d.tendstoGtLam_24.const_mul a.β
  | sup x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊔ V', by rw [idealInc, hV, hV']; rfl, h.smEqTop h'⟩
  | inf x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊓ V', by rw [idealInc2, hV, hV']; rfl, h.degLeN h'⟩
theorem tendstoGtLam_3 : Tendsto (fun p : ℕ × Nat.Primes => (d.T.lam p.1 : ℝ)) R.filterPrimes atTop :=
  d.T.tendstoGtLam_3.comp R.tendstoFilterPrimes
theorem facBd : Tendsto d.σ R.filterPrimes atTop := by
  refine (d.tendstoGtLam_24.pos_mul_atTop d.valuePos_57 d.tendstoGtLam_3).congr' ?_
  filter_upwards [d.tendstoGtLam_3.eventually_gt_atTop 0] with p hp using div_mul_cancel₀ _ hp.ne'
theorem small (C : ℝ) : ∀ᶠ p in R.filterPrimes, (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ) := by
  have subA : ∀ᶠ p in R.filterPrimes, (p.2 : ℕ) ∈ R.subA p.1 := R.filterPrimesIffPrime.2 (R.aMembershipEventuallyMem.mono fun _ h _ => h)
  filter_upwards [d.tendstoGtLam_24.eventually_le_const (lt_add_one _), subA, d.tendstoGtLam_3.eventually_ge_atTop 1,
    d.tendstoGtLam_3.eventually_ge_atTop (|C| * (d.s + 1)), R.tendstoFilterPrimes.eventually d.T.lamLePow_3,
    R.tendstoFilterPrimes.eventually (UFTopUnif.tendstoFilter.eventually_ge_atTop 1)] with p h₁ h₂ h₃ h₄ h₅ h₆
  have h0 : 0 ≤ d.σ p := Real.sqrt_nonneg _
  rw [div_le_iff₀ (by linarith)] at h₁
  have h₇ : |C * d.σ p| ≤ R.J p.1 := by
    rw [abs_mul, abs_of_nonneg h0]
    calc |C| * d.σ p ≤ |C| * (d.s + 1) * d.T.lam p.1 := by rw [mul_assoc]; gcongr
      _ ≤ d.T.lam p.1 * d.T.lam p.1 := by gcongr
      _ ≤ R.J p.1 := by rw [← sq]; exact h₅.1.trans h₅.2
  calc (C * d.σ p) ^ 3 ≤ R.J p.1 ^ 3 := (pow_le_pow_left₀ (abs_nonneg _) h₇ 3).trans' (by
        rw [← abs_pow]; exact le_abs_self _)
    _ ≤ R.J p.1 ^ 10 := pow_le_pow_right₀ h₆ (by norm_num)
    _ ≤ _ := (R.prLePow h₂ h₆).2.1
theorem ex : ∀ᶠ p in R.filterPrimes, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧
    ResGeo.LocU fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1, d.facBd.eventually_gt_atTop 0] with p h₁ h₂ h₃
  rw [σ, Real.sq_sqrt (Real.sqrt_pos.1 h₃).le]
  exact ⟨h₁, h₂⟩
def depAux_99 : MatrixDepTightData dep X R τ where
  𝔏 := d.T.SubGtCarrier
  val := d.val
  Tight := d.valPrimes
  ixA := d.ixA
  val_inv _ _ _ _ hy h := by simp only [val, d.depEqEq_2 hy fun β => .inl (h β)]
  corner := d.distBd6
  valuationPrimesMembership := d.valuationPrimesMembership
  valuationPrimesMembership_2 := d.valuationPrimesMembership_2
  hTightMembership_2 _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.idealInc _ _, (h.valuationPrimesEqZero (d.top hz) h').1⟩
  hTightMembership _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.idealInc2 _ _, (h.valuationPrimesEqZero (d.top hz) h').2.1⟩
  finBd2 _ _ := d.finBd2
  addBd25 _ _ := d.addBd25
  valLeAdd2 _ _ _ := d.valLeAdd2
  valLeAdd _ _ _ := d.valLeAdd
  con _ _ _ s β l hl hu hd h2 hg hz e hs := d.intSubr s β l hl hu hd h2 hg hz e hs
  finLeSum u g _ ω γ U K hu hd hz hω _ _ := d.finLeSum u g ω γ U K hu hd hz hω
  W := d.T.A.res
  ζ := d.T.ζ
  σ := d.σ
  E := d.E
  ex := d.ex
  facBd := d.facBd
  small := d.small
  red _ _ hx hx' := by
    obtain ⟨V, hV, h⟩ := d.evalEq_145 hx
    obtain ⟨V', hV', h'⟩ := d.evalEq_145 hx'
    exact hV ▸ hV' ▸ h.tendstoGtRel h'
end Data
end PairUpper
theorem depTransLe (hF : DepMatrixCond_2) (X : mat7) : ArithCond_154 X := by
  intro h R ι _ _ dep τ hι hDepPos_3 hτ
  obtain ⟨l⟩ := hι
  have hn : 0 < R.n := (hDepPos_3 l).1.trans_le (hDepPos_3 l).2
  obtain ⟨S⟩ := h R hn
  obtain ⟨Z, hZImpl⟩ := hF R dep τ hn hDepPos_3 hτ
  have F := hZImpl (onePosLeRfl_2 S.toIndepH hn)
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow F.hElimGt.1 F.hElimGt.cardCompTendsto
  exact ⟨Data.depAux_99 ⟨S, hn, hτ, Z, F, E, hE⟩⟩
end PosMulAtTopSingleInductionTheory
theorem depDepEq_5 : PosMulAtTopSingleInductionTheory.DepMatrixCond_2 := by
  intro R ι _ _ dep τ hn hDepPos_3 hτ
  have hd : ∀ l, dep l ≤ R.n := fun l => (hDepPos_3 l).2
  obtain ⟨Z, hZImpl⟩ := existsMatrixDep dep R hτ
  refine ⟨Z, fun {a b c} W => ?_⟩
  exact
    { hElimGt := hZImpl
      finrankEqDep_2 := fun y hy => finrankEqDep_2 hZImpl hy
      finrankEqGt_2 := fun y E hE => finrankEqGt_2 hE
      depEq_26 := fun y hy s s' t t' => depEq_26 hn hd hτ hZImpl hy s s' t t'
      depEq_24 := fun y hy ξ s t => depEq_24 hn hd hτ hZImpl hy ξ s t
      depIff_2 := fun y hy s t => depIff_2 hn hd hτ hZImpl hy
      depEq_20 := fun y hy s t h => depEq_20 hn hd hτ hZImpl hy h
      depEq_21 := fun y hy s t => depEq_21 hn hd hτ hZImpl hy s t
      depEqZero_5 := fun y hy s t => depEqZero_5 hn hd hτ hZImpl hy s t
      topDep := fun y hy 𝔭 hWeightedHomogComponent hdpImpl => topDep hn hd hτ hZImpl hy hWeightedHomogComponent hdpImpl
      depAux_44 := fun y hy 𝔭 hWeightedHomogComponent hdpImpl s s' t t' => depAux_44 hn hd hZImpl hy hWeightedHomogComponent hdpImpl s s' t t'
      finEq_2 := fun y hy u l hl hu hdu h2 e s hs => finEq_2 hn hd hτ hZImpl hy hl hu hdu h2 e hs
      infEq_2 := fun hs u hu hdu y hy => infEq_2 hn hd hτ hZImpl hs hu hdu hy }
theorem dataAux_8 (X : mat7) : ArithCond_154 X := PosMulAtTopSingleInductionTheory.depTransLe depDepEq_5 X
end Arithmetic.G
end
end
/- P.M18306 -/
section
namespace Arithmetic
theorem cardHne : ComputableMonotoneCond :=
  G.cardEq_88 (G.depHne G.depDepE) (G.dataAux_8 _)
    (G.depHalfPos _) (G.depSmall _) (B.cardOneDivPos _)
end Arithmetic
end
/- P.M69823 -/
section
namespace Arithmetic
theorem iocLeB : AbcStatement.Uniform :=
  abcStatementUniform cardHne ConstTuple.constantSizeCAux_3 blockSizeAux F.arithmeticAux_48 A.arithmeticAux_39 modularCard.liE
end Arithmetic
end

import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbcConstants3
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps
import Conjectures.Goldbach.AlreadFieldsGeneral.ArtinHasseExponentials2
import Conjectures.Goldbach.AlreadFieldsGeneral.CharPElimination3
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives7
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations2
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations2Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations3
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations5
import Conjectures.Goldbach.AlreadFieldsGeneral.RelativeForm

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M27666 -/
/- 借助坐标重排研究随机变量的独立性。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 改写后证明APF.RMA.box恒等式。 -/
private theorem negAddRevEq_4 {L : Type*} [CRL L] (u v : L2F L) :
    (APF.RMA.box (u.negShift) (v.negShift)) = ((APF.RMA.box (u) (v))).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 由多项式不等式推出radius的上界。 -/
private theorem addBound_382 {A : SmMask} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    radius ((APF.RMA.box (y) ((k : ℝ≥0) • L2F.ofLatEl T))).negShift ≤ radius y.negShift + k := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have h₁ : radius (L2F.ofLatEl T) ≤ 1 := by
    have h₂ := (L2F.leTopNonnegLe T).trans_eq hm
    rw [← L2F.pow5] at h₂
    nlinarith [valNN (L2F.ofLatEl T)]
  have h₃ := (L2F.rBd2 hm (L2F.ofLatEl T)).trans h₁
  rw [← negAddRevEq_4, L2F.eqNeSimpEq]
  have h₄ : radius ((APF.RMA.box (y.negShift) ((k : ℝ≥0) • (L2F.ofLatEl T).negShift))) ≤
      radius y.negShift + radius ((k : ℝ≥0) • (L2F.ofLatEl T).negShift) := by
    simpa [RMA.radius] using RMA.distBd y.negShift ((k : ℝ≥0) • (L2F.ofLatEl T).negShift) 0 0
  rw [val3, NNReal.coe_natCast] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) k)
  linarith
/-- 由线性关系推出幂的上界。 -/
private theorem lamLeMul {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) (k casesZero ny : ℝ)
    (hk₁ : K.tiA 4 ≤ k) (hk₂ : k ≤ 2 * K.tiA 4) (hnx : casesZero ≤ K.Q * K.lam) (hny : ny ≤ casesZero + k) :
    K.tiA 10 * ny + (K.Q : ℝ) ^ 11 * K.lam * (K.tiA 60 + k / (K.Q : ℝ) ^ 15 + K.S.algIndepEqZero) + K.tiA 40 +
      2 * K.tiA 9 * K.lam + k ^ 2 / 2 + K.tiA 10 * (2 * casesZero + k) + 1 / (K.Q : ℝ) ^ 60 ≤
        k * K.tiA 3 := by
  have hlam := hK.lamStrictBd
  have hk0Aux : 0 ≤ k := (hK.valPos4 4).le.trans hk₁
  have e1 : (K.Q : ℝ) ^ 11 * K.tiA 60 = K.tiA 49 := hK.powEq_4 rfl
  have e2 : (K.Q : ℝ) ^ 11 * K.tiA 19 = K.tiA 8 := hK.powEq_4 rfl
  have e3A : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.tiA 19 := by
    rw [div_le_iff₀ (hK.powBd2 15)]
    have : (K.Q : ℝ) ^ 15 * K.tiA 19 = K.tiA 4 := hK.powEq_4 rfl
    linarith
  have e4 : K.lam * K.S.algIndepEqZero ≤ K.tiA 60 :=
    calc K.lam * K.S.algIndepEqZero ≤ K.lam * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hK.tr.1 hlam.le
      _ = K.tiA 60 := by rw [RealDep.LamLowDepData.lamEq_4]; ring
  have f1 := mul_le_mul_of_nonneg_left e3A (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.lam)
  have f2 := mul_le_mul_of_nonneg_left e4 (hK.powBd2 11).le
  have f3A : (K.Q : ℝ) ^ 11 * K.lam * (2 * K.tiA 19) = 2 * K.lam * K.tiA 8 := by rw [← e2]; ring
  have f4 : (K.Q : ℝ) ^ 11 * K.lam * (K.tiA 60 + k / (K.Q : ℝ) ^ 15 + K.S.algIndepEqZero) =
      K.lam * ((K.Q : ℝ) ^ 11 * K.tiA 60) + (K.Q : ℝ) ^ 11 * K.lam * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.lam * K.S.algIndepEqZero) := by ring
  have subNeZero := (hK.valPos4 10).le
  have a1 := mul_le_mul_of_nonneg_left hny subNeZero
  have a2 := mul_le_mul_of_nonneg_left hnx subNeZero
  have hMulEqZeroEq : (K.Q : ℝ) * K.tiA 10 = K.tiA 9 := hK.addEq_58 9
  have a3 : K.tiA 10 * (K.Q * K.lam) = K.tiA 9 * K.lam := by rw [← hMulEqZeroEq]; ring
  have a4A := mul_le_mul_of_nonneg_left hk₂ hk0Aux
  have b1A : 1 / (K.Q : ℝ) ^ 60 ≤ K.tiA 60 := by
    rw [RealDep.LamLowDepData.lamEq_4]; gcongr; exact hK.lamBound_3
  have c1 := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 3 < 4 by norm_num)) hk0Aux
  have c2 := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 3 < 10 by norm_num)) hk0Aux
  have c3A := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 8 < 9 by norm_num)) hlam.le
  have ofNatH := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 7 < 8 by norm_num)) hlam.le
  have ofNat2 := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 7 < 49 by norm_num)) hlam.le
  have dvdRflAlg := hK.mulBoundAux_6 (show 7 < 40 by norm_num)
  have dvdRflMk := hK.mulBoundAux_6 (show 7 < 49 by norm_num)
  have htRkBd := hK.mulBoundAux_6 (show 7 < 60 by norm_num)
  have mkHu : K.tiA 7 ≤ K.lam * K.tiA 7 := le_mul_of_one_le_left (hK.valPos4 7).le hK.lamBound_3
  have p1 : K.tiA 4 * K.tiA 3 = K.tiA 7 * K.lam := RealDep.LamLowDepData.mulEqLam 4 3
  have p2 := mul_le_mul_of_nonneg_right hk₁ (hK.valPos4 3).le
  have valuePosOneNeZero : 0 ≤ K.lam * K.tiA 7 := mul_nonneg hlam.le (hK.valPos4 7).le
  rw [f4, e1]
  linarith
set_option maxRecDepth 4096 in
/-- 由线性关系推出DepCondCond_23。 -/
theorem depMatrix_3 : DepCondCond_23 := by
  intro hCardEqCardLeUniv hMk aevalCoeff_5 hBallMembership_2 hPolyEq_2 A n ι _ _ K dep τ a hK hS V ω p x hω hp rulesAux_11 hx htLeRk
  have hM := hMk K hK
  have hR := aevalCoeff_5 K hK a.F (K.mvPIffEval (mat2 dep))
  have hSLCore := hCardEqCardLeUniv K.S a.F
  obtain ⟨-, hrp, -, hnx, hDx⟩ := V.rep 0 (fun β => ω (G.InrD.submatId β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.fin 0 (fun β => ω (G.InrD.submatId β))
  generalize V.x 0 (fun β => ω (G.InrD.submatId β)) = y at hrp hnx hDx hfin ⊢
  obtain ⟨hPtSmBd, hNatDegreeEq_2, hLam_21⟩ := hBallMembership_2 a hK hS V x hx htLeRk
  generalize x.eval V.val = T at hPtSmBd hNatDegreeEq_2 hLam_21 ⊢
  obtain ⟨hk₁, hk₂, hk₀, sqrtAux_22⟩ := hK.mulBoundAux_13
  generalize ⌈K.tiA 4⌉₊ = k at hk₁ hk₂ hk₀ sqrtAux_22
  have hAevalNeZero_4 : 1 ≤ K.Q ^ 10 := hK.oneLePow 10
  have hSubmCondEq : K.SubmCond_8 1 y := hrp.1
  have hlowAux : K.S.SmH y := hM.submCond_6 _ (hM.mid 1 y hSubmCondEq hAevalNeZero_4)
  have hind := hM.ind k T y hPtSmBd hNatDegreeEq_2 sqrtAux_22 hSubmCondEq
  have hLevelEqLow : K.S.SmH ((k : ℝ≥0) • L2F.ofLatEl T) := hM.submCond_6 _ hind.1
  have hrpCore : K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep 0 fun β => ω (G.InrD.submatId β)) y (K.tiA 50) 10
      (K.Q ^ 10) :=
    hR.mono _ y _ _ _ _ _ _ hrp (hK.powLeLeOneInvPosLe (by norm_num : 50 ≤ 60)) (by norm_num) hAevalNeZero_4
  obtain ⟨hdist, hb⟩ := rulesAux_11 y hrpCore
  have hπ : 0 ≤ K.π := hK.arithmeticOrder.1.le
  have hμ := hK.valueNonneg_10
  have hLevelEq_2 := hSLCore.mono y _ _ _ (K.tiA 60) (10 * K.π) K.μ (hR.levelAux _ y _ _ _ hrp) le_rfl
    (by push_cast; linarith) (by simp)
  have hLevelEq_3 := hSLCore.mono _ _ _ _ ((k : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (hLam_21 k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.S.lamBinEntropy_2 ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (hK.powLeF (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (hK.oneLeLam 9) hμ
    have h₃ := mul_le_mul_of_nonneg_right (hK.oneLeLam 20) hK.lamBinEntropy_2.1
    linarith [hK.lamBinEntropy_2.2.1]
  have hsh := hSLCore.mono _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (hSLCore.box y _ _ _ _ _ _ hLevelEq_2 hLevelEq_3 hlowAux hLevelEqLow) le_rfl le_rfl hm
  have he0 : 0 ≤ K.tiA 60 + (k : ℝ) / (K.Q : ℝ) ^ 15 + K.S.algIndepEqZero :=
    (add_nonneg) (add_nonneg (hK.valPos4 60).le (by positivity)) (Real.sqrt_nonneg _)
  have htop := a.top _ _ hind.2 he0 hsh
  have hValueEqZero_15 : k ≤ K.S.ratFuncSubmodule :=
    sqrtAux_22.trans ((Nat.le_mul_of_pos_left _ (hK.oneLePow 200)).trans hK.low.1)
  have hubAux := hPolyEq_2 K.S.c₀ K.J (K.tiA 10) _ _ a.q a.Λ p y T K.S.ratFuncSubmodule k K.S.bGt.twist K.S.one_le hValueEqZero_15 hfin
    hlowAux.2.1 hPtSmBd a.intE hp hK.valuePos_3.le (hK.valPos4 10).le hdist (hb y) htop hDx
  have hC : K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) * Real.log (2 * K.S.ratFuncSubmodule) ≤ K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR1 : (1 : ℝ) ≤ K.S.ratFuncSubmodule := by exact_mod_cast K.S.one_le
    have diffExp : Real.log (2 * K.S.ratFuncSubmodule) ≤ 2 * K.S.ratFuncSubmodule :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) * Real.log (2 * K.S.ratFuncSubmodule) ≤ K.S.c₀ * K.S.ratFuncSubmodule * (2 * K.S.ratFuncSubmodule) :=
          mul_le_mul_of_nonneg_left diffExp (mul_nonneg K.S.bGt.nonneg (by linarith))
      _ = 2 * K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := hK.lamBinEnt
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (lamLeMul hK k _ _ hk₁ hk₂ hnx
    (addBound_382 y T k)) hK.valuePos_3.le
  have hkAux : (0 : ℝ) < k := Nat.cast_pos.2 hk₀
  refine le_of_mul_le_mul_left ?_ hkAux
  linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M28988 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndex
open Arithmetic.AllDegreesForm.ColumnAxioms
/-- 由hyLeMaxLeft推出该结论。 -/
theorem goodKeyHSClosed : PrimesIntegralEqCond_2 :=
  hyLeMaxLeft (hyLeRfl valuationCondValuation (goodKey valuationCondValuation) hyLeRfl_2) SummableNeTopOfTsumNeTop.hSClosed
/-- 由box推出该结论。 -/
theorem boxAux_18 (box : LogLog) : PrimesIntegralEqCond_4 := logLogNatCastNonneg box goodKeyHSClosed
/-- 由submHN_2推出该结论。 -/
theorem submHN : PrimesSupportMonomialCond_2 := submHN_2 goodKeyHSClosed
end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndex
end

/- P.M36571 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA
namespace DepPrimesCond_3
/-- 改写后证明幂的上界。 -/
theorem powBoundAux_442 {Q : ℝ} {j : ℕ} (hQ : 0 ≤ Q) (h : Q ^ 42 ≤ 2 ^ j) :
    Q ^ 21 ≤ √2 ^ j := by
  have e : (√2 ^ j) ^ 2 = 2 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h' : (Q ^ 21) ^ 2 ≤ (√2 ^ j) ^ 2 := by
    rw [e, ← pow_mul]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h'
end DepPrimesCond_3
open DepPrimesCond_3 in
set_option maxRecDepth 4096 in
/-- 清分母后证明DepCondCond_4。 -/
theorem depUnfold : DepCondCond_4 := by
  intro finishAux_2 finishAux_7 arithCond liouvilleAux_15 liouvilleAux_11 liouvilleAux_16 A n ι _ _ K dep τ
    hN hS R q m hG
  unfold LamMatrixCond_2
  intro y e separableAux_20 he mainAux_3
  have hML : LowMidMonoBotData K := arithCond K hN
  obtain ⟨psumAux, -, -⟩ := liouvilleAux_15 K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := psumAux
  have withTopAux_4 : K.S.SmBd2 R.I (g • y) (2 * (radius y.negShift + e)) e ((K.Q : ℝ) ^ 10 * K.μ + 1) :=
    (finishAux_2 K.S R.F).sym R.I g y e (10 * K.π) _ 1 mainAux_3
      (liouvilleAux_11 K dep τ hN hS R q m g hoff)
  obtain ⟨hd1Core, hd2Core, hD3EqAdd⟩ := hN.depth
  have hFinrankEqFinrankPos : (K.Q : ℝ) ^ 42 ≤ 2 ^ K.j₀ := by exact_mod_cast hd1Core
  have hAevalNeRightNeZeroOfMul : (2 : ℝ) ^ K.j₀ ≤ 2 * (K.Q : ℝ) ^ 42 := by exact_mod_cast hd2Core
  have hNormEqMulLeMulOfNonnegRight : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hD3EqAdd
  have hs : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := powBoundAux_442 hN.starPos.le hFinrankEqFinrankPos
  have hs0 : 0 < √2 ^ K.j₀ := (hN.powBd2 21).trans_le hs
  have hZAux := hML.mv g y separableAux_20.1
  have hMain_2 : K.SubmSubmCondCond (g • y) := hZAux.2.2.2.2 separableAux_20
  have hY : 0 ≤ radius y.negShift := valNN _
  have hδ : 0 ≤ 2 * (radius y.negShift + e) := by positivity
  have isLtAux_6 : 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.S.ratFuncSubmodule := by
    have h2 : 2 * K.Q ^ 42 ≤ K.Q ^ 43 :=
      calc 2 * K.Q ^ 42 ≤ K.Q * K.Q ^ 42 := Nat.mul_le_mul_right _ (by have := hN.hLe_4; omega)
        _ = K.Q ^ 43 := by ring
    calc 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 43 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ (hd2Core.trans h2)
      _ = K.Q ^ 53 * K.ρ := by ring
      _ ≤ K.Q ^ 200 * K.ρ :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hN.hLe_4; omega) (by norm_num))
      _ ≤ K.S.ratFuncSubmodule := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.matrixZModEqPow
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.valuePos_12.le (one_le_mul_of_one_le_of_one_le (hN.oneLeLam 10) hρ)
  have hmgCore : K.S.lamBinEnt ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.lamBinEnt.trans (div_le_self hN.valuePos_3.le (hN.oneLeLam 60))).trans hN.low.2.2.1).trans hX
  have hLeTransEq_16 : 0 ≤ K.S.lamBinEnt := by
    have := K.S.bGt.nonneg
    unfold SubRead.lamBinEnt
    positivity
  have hMaxBound_2 : (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.lamBinEnt) ≤ K.S.TrdegOverCondition := by
    have hClosedBallMembership : 0 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := hN.valuePos_12.le.trans hX
    have h4 : 4 * (K.Q : ℝ) ^ 42 ≤ (K.Q : ℝ) ^ 190 :=
      le_trans (by linarith [hN.powBd2 42]) (hN.powLeF (i := 42) (j := 190) (by norm_num))
    calc (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.lamBinEnt)
        ≤ (2 * (K.Q : ℝ) ^ 42) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) :=
          mul_le_mul hAevalNeRightNeZeroOfMul (by linarith) (by linarith) (by positivity)
      _ = (4 * (K.Q : ℝ) ^ 42) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 190 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := mul_le_mul_of_nonneg_right h4 hClosedBallMembership
      _ = (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.TrdegOverCondition := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + ((K.j₀ : ℝ) + 1) * K.S.lamBinEntropy_2 < K.S.card := by
    apply hN.xLtCard
    have e1 : (K.Q : ℝ) ^ 10 + 1 + ((K.Q : ℝ) ^ 2 + 1) ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.powLeF (i := 2) (j := 10) (by norm_num)
      have a2 := hN.powLeF (i := 10) (j := 60) (by norm_num)
      have a3 := hN.oneLeLam 2
      linarith
    have e2 : ((K.j₀ : ℝ) + 1) * K.S.lamBinEntropy_2 ≤ ((K.Q : ℝ) ^ 2 + 1) * K.μ :=
      mul_le_mul (by linarith) hN.leMulOfOneLeLeftMulLeMulOfNonnegLe hN.lamBinEntropy_2.1 (by positivity)
    have e3A := mul_le_mul_of_nonneg_right e1 hN.valueNonneg_10
    linarith [hN.oneBound_22]
  have ha0 : 0 ≤ K.tiA 11 * K.J := mul_nonneg (hN.valPos4 11).le hN.valuePos_3.le
  have ha1Core : 0 ≤ (K.Q : ℝ) ^ 10 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.powBd2 10).le hN.lamStrictBd.le) hN.valuePos_3.le
  have ha' : 0 ≤ K.tiA 60 * K.J := mul_nonneg (hN.valPos4 60).le hN.valuePos_3.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.valuePos_3.le (hN.powBd2 60).le
  have main := finishAux_7 K.S R.I _ _ _ _ _ _ (liouvilleAux_16 K dep τ hN hS R q m hG) ha0 ha1Core ha' hμ
    K.j₀ (g • y) (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) (2 * (radius y.negShift + e)) e _
    hMain_2 isLtAux_6 hMaxBound_2 withTopAux_4 hδ he hcard
  simp only [hZAux.2.1] at main
  have hvol : (A.natNeEval2 q).intE (R.mvPEqEval q m) = 0 :=
    ((A.natNeEval2 q).intgIdL ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have hIntegralEqEq_2 : (A.natNeEval2 q).intE (g • R.mvPEqEval q m) = 0 := (A.intE3 q g _).1.trans hvol
  have coefficientNormAux : A.logAux_2 q (g • R.mvPEqEval q m) (g • y) = A.logAux_2 q (R.mvPEqEval q m) y :=
    (K.S.bGt.twist.inv q g (R.mvPEqEval q m)).2 y separableAux_20.1
  have hT2Core := (K.S.bGt.twist.evalBd q (g • R.mvPEqEval q m) (R.mvPEqEval q m) hIntegralEqEq_2 hvol).2.1 (g • y)
  rw [hZAux.2.1, coefficientNormAux] at hT2Core
  have diffExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hLogLeL : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.logDetEqMax.1])
  have hLe : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.tiA 11 * K.J := by
    have h1 := RealDep.LamLowDepData.mulEqAdd_2 (K := K) 0
    have h2 := hN.powEq_4 (a := 2) (i := 11) (j := 13) rfl
    rw [RealDep.LamLowDepData.lamEq_3] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.tiA 13) * K.J := by rw [h1]; ring
      _ = 2 * K.tiA 11 * K.J := by rw [h2]
  have homMove : Real.log (q : ℕ) * (radius y.negShift * dist (g • R.mvPEqEval q m) (R.mvPEqEval q m)) ≤
      2 * K.tiA 11 * K.J * radius y.negShift :=
    calc Real.log (q : ℕ) * (radius y.negShift * dist (g • R.mvPEqEval q m) (R.mvPEqEval q m))
        ≤ Real.log (q : ℕ) * (radius y.negShift * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) diffExp
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * radius y.negShift := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * radius y.negShift :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLogLeL
            (mul_nonneg (by positivity) hN.lamStrictBd.le)) hY
      _ = 2 * K.tiA 11 * K.J * radius y.negShift := by rw [hLe]
  have s1 : -A.logAux_2 q (R.mvPEqEval q m) y ≤
      -A.logAux_2 q (R.mvPEqEval q m) (g • y) + 2 * K.tiA 11 * K.J * radius y.negShift := by
    have := (abs_le.1 hT2Core).1
    linarith
  set P := (K.Q : ℝ) ^ 10 * K.lam * K.J with hP
  set s := √2 ^ K.j₀ with hs_defCore
  have hJY : 0 ≤ K.J * radius y.negShift := mul_nonneg hN.valuePos_3.le hY
  have c0 : P / s ≤ K.tiA 11 * K.J :=
    calc P / s ≤ P / (K.Q : ℝ) ^ 21 := div_le_div_of_nonneg_left ha1Core (hN.powBd2 21) hs
      _ = K.tiA 11 * K.J := by
          rw [hP, RealDep.LamLowDepData.lamEq_4]
          field_simp
  have c1 : (K.j₀ : ℝ) * (K.tiA 60 * K.J) * radius y.negShift ≤ K.tiA 11 * K.J * radius y.negShift := by
    have g1 : (K.j₀ : ℝ) * K.tiA 60 ≤ K.tiA 11 :=
      calc (K.j₀ : ℝ) * K.tiA 60 ≤ (K.Q : ℝ) ^ 2 * K.tiA 60 :=
            mul_le_mul_of_nonneg_right hNormEqMulLeMulOfNonnegRight (hN.valPos4 60).le
        _ = K.tiA 58 := hN.powEq_4 rfl
        _ ≤ K.tiA 11 := hN.powLeLeOneInvPosLe (by norm_num)
    calc (K.j₀ : ℝ) * (K.tiA 60 * K.J) * radius y.negShift = ((K.j₀ : ℝ) * K.tiA 60) * (K.J * radius y.negShift) := by
          ring
      _ ≤ K.tiA 11 * (K.J * radius y.negShift) := mul_le_mul_of_nonneg_right g1 hJY
      _ = K.tiA 11 * K.J * radius y.negShift := by ring
  have c2 : P * (2 * (2 * (radius y.negShift + e)) / s + 2 * (e + K.S.algIndepEqZero)) =
      4 * (P / s) * radius y.negShift + (4 * (P / s) + 2 * P) * e + 2 * (P * K.S.algIndepEqZero) := by ring
  have c3A : 4 * (P / s) * radius y.negShift ≤ 4 * (K.tiA 11 * K.J) * radius y.negShift :=
    mul_le_mul_of_nonneg_right (by linarith) hY
  have hMulEqBy_57 : K.tiA 11 * K.J ≤ P := by
    rw [hP, RealDep.LamLowDepData.lamEq_4, div_mul_eq_mul_div]
    exact (div_le_self (mul_nonneg hN.lamStrictBd.le hN.valuePos_3.le) (hN.oneLeLam 11)).trans
      (by nlinarith [hN.oneLeLam 10, mul_pos hN.lamStrictBd hN.valuePos_3])
  have ofNatH : (4 * (P / s) + 2 * P) * e ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * e := by
    apply mul_le_mul_of_nonneg_right _ he
    have b1A := hN.powLeF (i := 10) (j := 11) (by norm_num)
    have b2A : 100 * P ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J := by
      rw [hP]
      have := mul_le_mul_of_nonneg_right b1A (mul_nonneg hN.lamStrictBd.le hN.valuePos_3.le)
      linarith
    linarith
  have ofNat2 : P * K.S.algIndepEqZero ≤ K.tiA 50 * K.J :=
    calc P * K.S.algIndepEqZero ≤ P * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hN.tr.1 ha1Core
      _ = K.tiA 50 * K.J := by
          rw [hP, RealDep.LamLowDepData.lamEq_4]
          field_simp
  have dvdRflAlg : 8 * (K.tiA 11 * K.J) * radius y.negShift ≤ K.tiA 10 * K.J * radius y.negShift := by
    apply mul_le_mul_of_nonneg_right _ hY
    have := mul_le_mul_of_nonneg_right (hN.mulBoundAux_6 (i := 10) (j := 11) (by norm_num)) hN.valuePos_3.le
    linarith [ha0]
  have dvdRflMk : 2 * (K.tiA 50 * K.J) + K.J / (K.Q : ℝ) ^ 60 ≤ K.tiA 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.tiA 60 * K.J := by
      rw [RealDep.LamLowDepData.lamEq_4, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.valuePos_3.le hN.lamBound_3)
        (hN.powBd2 60).le
    have f2 : K.tiA 50 * K.J ≤ K.tiA 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.powLeLeOneInvPosLe (by norm_num)) hN.valuePos_3.le
    have f3A : K.tiA 60 * K.J ≤ K.tiA 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.powLeLeOneInvPosLe (by norm_num)) hN.valuePos_3.le
    have f4 : 100 * (K.tiA 41 * K.J) ≤ K.tiA 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.mulBoundAux_6 (by norm_num)) hN.valuePos_3.le
    have f5 : 0 ≤ K.tiA 41 * K.J := mul_nonneg (hN.valPos4 41).le hN.valuePos_3.le
    linarith
  rw [c2] at main
  linarith [main, s1, c1, c3A, ofNatH, ofNat2, dvdRflAlg, dvdRflMk]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes)
open Arithmetic.G (InrD mat2)
section
variable {A : SmMask} {n : ℕ} {K : RealDep A n}
set_option maxRecDepth 4096 in
/-- 由线性关系推出乘积的上界。 -/
private theorem addLeLam (h : K.LamLowDepData) {ℓ N X₀ dstAux : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ)
    (hLe_97 : ℓ ≤ K.L) (hValuationEq_3 : 0 ≤ X₀) (hMulBound_39 : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2)
    (hValueNonneg_97 : 0 ≤ dstAux) (hLamBound_9 : dstAux ≤ N * (K.Q * K.lam)) :
    ℓ * (N * K.tiA 50 * X₀ + K.tiA 60 * (dstAux + 2 * (N * K.tiA 50)) + 1) ≤
      N * ((K.tiA 9 - 2 * K.tiA 10) * K.lam * K.J) := by
  have hJA := h.valuePos_3
  have hlam := h.lamStrictBd
  have hQ := h.starPos
  have hL := h.valuePos_8
  have inlInr : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg inlInr (mul_nonneg hlam.le hJA.le)
  have hPowEqPowEq_2 : (K.Q : ℝ) ^ 8 * K.tiA 50 = K.tiA 42 :=
    h.powEq_4 (a := 8) (i := 42) (j := 50) (by norm_num)
  have hPowEqPowEq : (K.Q : ℝ) ^ 31 * K.tiA 73 = K.tiA 42 :=
    h.powEq_4 (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.tiA 60 = K.tiA 73 * K.J := RealDep.LamLowDepData.mulEqAdd_2 60
  have b₁ : ℓ * (N * K.tiA 50 * X₀) ≤ K.tiA 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 :=
      (mul_le_mul_of_nonneg_right hLe_97 hValuationEq_3).trans hMulBound_39
    calc ℓ * (N * K.tiA 50 * X₀) = (N * K.tiA 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.tiA 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg inlInr (h.valPos4 50).le)
      _ = K.tiA 42 * (N * (K.lam * K.J)) / 2 := by rw [← hPowEqPowEq_2]; ring
  have b₂ : ℓ * (K.tiA 60 * (dstAux + 2 * (N * K.tiA 50))) ≤ K.tiA 42 * (N * (K.lam * K.J)) := by
    have hLamEqZeroLe : K.tiA 50 ≤ K.lam := (h.powLeLeOneInvPosLe (Nat.zero_le 50)).trans_eq RealDep.LamLowDepData.lamEq_3
    have hinAux : dstAux + 2 * (N * K.tiA 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left hLamEqZeroLe inlInr
      linarith
    have hQ2Aux : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.powLeF (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.leTransOnePosLe_2]
    have relIndexAux_2 := (h.valPos4 60).le
    have hLamEq_6 := (h.valPos4 73).le
    calc ℓ * (K.tiA 60 * (dstAux + 2 * (N * K.tiA 50)))
        ≤ K.L * (K.tiA 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) :=
          mul_le_mul hLe_97 (mul_le_mul_of_nonneg_left hinAux relIndexAux_2)
            (mul_nonneg relIndexAux_2 (add_nonneg hValueNonneg_97
              (mul_nonneg zero_le_two (mul_nonneg inlInr (h.valPos4 50).le)))) hL.le
      _ = (K.tiA 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.tiA 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) =
            (K.L * K.tiA 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.tiA 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ2Aux hLamEq_6) hP
      _ = K.tiA 42 * (N * (K.lam * K.J)) := by rw [← hPowEqPowEq]; ring
  have b₃ : ℓ ≤ K.tiA 42 * (N * (K.lam * K.J)) := by
    have fieldRangeAux_3 : K.L ≤ K.J := div_le_self hJA.le (h.oneLeLam 13)
    have h1 : 1 ≤ K.tiA 42 * N * K.lam :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.oneBound_7 (by norm_num)) hN) h.lamBound_3
    calc ℓ ≤ K.J := hLe_97.trans fieldRangeAux_3
      _ ≤ (K.tiA 42 * N * K.lam) * K.J := le_mul_of_one_le_left hJA.le h1
      _ = K.tiA 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.tiA 10 + 3 * K.tiA 42 ≤ K.tiA 9 := by
    have c₁ := h.mulBoundAux_6 (i := 9) (j := 10) (by norm_num)
    have c₂ := h.mulBoundAux_6 (i := 41) (j := 42) (by norm_num)
    have c₃ := h.powLeLeOneInvPosLe (i := 9) (j := 41) (by norm_num)
    linarith [h.valPos4 9, h.valPos4 10, h.valPos4 42]
  have hMStrictBound_2 := mul_le_mul_of_nonneg_right hm hP
  have hLamEqMulNonneg : 0 ≤ K.tiA 42 * (N * (K.lam * K.J)) := mul_nonneg (h.valPos4 42).le hP
  have hsplit : ℓ * (N * K.tiA 50 * X₀ + K.tiA 60 * (dstAux + 2 * (N * K.tiA 50)) + 1) =
      ℓ * (N * K.tiA 50 * X₀) + ℓ * (K.tiA 60 * (dstAux + 2 * (N * K.tiA 50))) + ℓ := by ring
  have hgoal : N * ((K.tiA 9 - 2 * K.tiA 10) * K.lam * K.J) =
      K.tiA 9 * (N * (K.lam * K.J)) - 2 * (K.tiA 10 * (N * (K.lam * K.J))) := by ring
  have hResEq_2 : 2 * (K.tiA 10 * (N * (K.lam * K.J))) + 3 * (K.tiA 42 * (N * (K.lam * K.J))) ≤
      K.tiA 9 * (N * (K.lam * K.J)) := by
    have : (2 * K.tiA 10 + 3 * K.tiA 42) * (N * (K.lam * K.J)) =
        2 * (K.tiA 10 * (N * (K.lam * K.J))) + 3 * (K.tiA 42 * (N * (K.lam * K.J))) := by ring
    linarith
  rw [hsplit, hgoal]
  linarith
end
/-- 由线性关系推出DepCondCond_7。 -/
theorem depOneLt : DepCondCond_7 := by
  intro liouvilleAux liouvilleAux_4 liouvilleAux_12 liouvilleAux_26 liouvilleAux_5 liouvilleAux_3 A n ι _ _ K dep τ h hs R q m hg N s t y
    hN hst hy
  have ratFuncEqTop := liouvilleAux K dep τ h hs
  have sub11 := liouvilleAux_4 K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have diffExp : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have hValueNonneg_25 : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) diffExp
  have hLe_97 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.logDetEqMax.1])
  obtain ⟨a, hDst_5, hDst_2, hDst_4, hDst_3⟩ :=
    liouvilleAux_12 K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have hDepEq_9 : K.ssrMvP R.Z (K.mvPIffEval (toLexA K dep)) a y (N * K.tiA 50) 10 (K.Q ^ 10) :=
    liouvilleAux_26 K h (algMap K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ R.hElimGt.1 ratFuncEqTop.injectiveAux_2 ratFuncEqTop.kind.2
      hDst_5 hDst_2 hy
  have evalEqZero_3 : K.S.GradedFam R.Z ((10 : ℕ) * K.π) :=
    ((liouvilleAux_5 K h).2 R.Z (logLeRk2 K dep) R.hElimGt ratFuncEqTop.card.1).1 (fun α => (ratFuncEqTop.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.powBoundAux_13 (i := 10) (j := 59) (by norm_num)
    have h2 := h.oneLePow 10
    omega
  have dst := (liouvilleAux_3 K h R.Z (K.mvPIffEval (toLexA K dep)) a (aevalEqCoeff K dep τ) y R.y₀ (N * K.tiA 50) (K.tiA 60)
    10 100 (K.Q ^ 10) 1 evalEqZero_3 hDepEq_9 R.depAux_9 le_rfl (by norm_num) hc).2.1
  have limTop := ((A.natNeEval2 q).matEqDist y ((m : ℝ≥0) • R.y₀)).1
  rw [L2F.eqNeSimpEq, RMA.matE2, NNReal.coe_natCast] at limTop
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * cPair y.negShift R.y₀.negShift) ≤
      Real.log ((q : ℕ) : ℝ) * (A.natNeEval2 q).b y (R.mvPEqEval q m) :=
    mul_le_mul_of_nonneg_left limTop diffExp
  have hValuationEq_3 : 0 ≤ valLtOne K.S (aevalEqCoeff K dep τ) 0 := by unfold valLtOne; exact Real.sqrt_nonneg _
  have hValueNonneg_97 : 0 ≤ valLtOne K.S a 0 := by unfold valLtOne; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (sections K.S (fun x => (a x : ℝ))
      (fun x => (aevalEqCoeff K dep τ x : ℝ)) - (N * K.tiA 50 * valLtOne K.S (aevalEqCoeff K dep τ) 0 +
        K.tiA 60 * (valLtOne K.S a 0 + 2 * (N * K.tiA 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * cPair y.negShift R.y₀.negShift :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) hValueNonneg_25
  have hErrBd := addLeLam h (N := N) (Nat.one_le_cast.2 hN) hValueNonneg_25 hLe_97 hValuationEq_3 sub11.all hValueNonneg_97 hDst_4
  linarith [hDst_3, hI, hb, hErrBd]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21)
open Arithmetic.E.UFRep (eNNRealId SmLiftH)
open Arithmetic.G (InrD mat2)
/-- 由prodSubms推出Loc。 -/
private theorem locGt_3 {σ : Type} [Finite σ] (Z : σ → sm16) (hZImpl : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (ResGeo.Loc.prodSubms hZImpl).comp f
/-- 由定义得submAux_21恒等式。 -/
private theorem submEq_100 {σ τ : Type} (g : APF.Ultralimits.sgEquiv) (φ : (σ → ℤ) → τ → ℤ) (Z : σ → sm16) :
    submAux_21 g (eNNRealId φ Z) = eNNRealId φ (submAux_21 g Z) :=
  rfl
set_option maxRecDepth 4096 in
/-- 逐点验证DepCondCond_2。 -/
theorem depHComp : DepCondCond_2 := by
  intro hDepEq_6 coeUnitOfCoprime shiftAux_6 arithCond_170 A n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, hzAux_2, -, -, -, -, hHComp_2, hComp, -, -, -, -, -, -, -, -, -, -, -, -, liftCond_216,
    dvdTrans_2, -, -, -, -, -⟩ := Arithmetic.E.arithElimInr
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨continuousLinearMapProj_3, hDep_6, hDifferentiableOnStrictBound⟩, spanCond_9, -⟩ := arithCond_170 K dep τ hN hS R q m hG
  have injectiveAlgebraMap_25 := hDepEq_6 K dep τ hN hS
  have hSLCore := coeUnitOfCoprime K dep τ hN hS
  have hZImpl : ∀ α, Loc (R.Z α) := R.hElimGt.1
  have hπ := hN.arithmeticOrder.1
  have iSupConstZero : SmLiftH (fun β : InrD dep => (Sum.inr (β, false) : toLexA K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have modelCond_11 : ∀ (β : InrD dep) (I : K.C), |((y (G.InrD.submatId β) I : ℤ) : ℝ)| *
      Real.exp (logLeRk2 K dep (.inr (β, true)) + 2 * K.x * K.r + K.realAux_2) ≤
        Real.exp (logLeRk2 K dep (.inr (β, false))) := by
    intro β I
    simp only [logLeRk2]
    calc |((y (G.InrD.submatId β) I : ℤ) : ℝ)| * Real.exp (K.realAux_2 + 2 * K.x * K.r + K.realAux_2)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.realAux_2 + 2 * K.x * K.r + K.realAux_2) :=
          mul_le_mul_of_nonneg_right (hy _ _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.realAux_2 + 2 * K.x * K.r) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.realAux_5 := Real.exp_le_exp.2 (by linarith [hN.logDetEqMax.1, hN.logDetEqMax.2.2.2.1])
  obtain ⟨subalgebraEqTop, hIntegralLtIndicator⟩ := ((shiftAux_6 K hN).2 R.Z (logLeRk2 K dep) R.hElimGt injectiveAlgebraMap_25.card.1).2.2
    (fun β : InrD dep => (Sum.inr (β, false) : toLexA K dep)) (fun β => .inr (β, true))
    (fun β => y (G.InrD.submatId β)) iSupConstZero modelCond_11
  have hW : saMvP (submAux_21 subalgebraEqTop R.Z) (eNNRealId (depAux_21 K dep y) R.Z) (K.π / 4) := hIntegralLtIndicator
  have hSubmGtDep : saMvP (submAux_21 subalgebraEqTop (R.Z ∘ Prod.map Sum.inl id))
      (fun (x : DepMatrixCarrier K dep × K.C) (ω : MSS) => eNNRealId (depAux_21 K dep y) R.Z (.inl x.1, x.2) ω) (K.π / 4) :=
    hzAux_2 _ _ _ hW fun (x : DepMatrixCarrier K dep × K.C) v => v (.inl x.1, x.2)
  have hDepEqInl_4 : (fun (x : DepMatrixCarrier K dep × K.C) (ω : MSS) => eNNRealId (depAux_21 K dep y) R.Z (.inl x.1, x.2) ω) =
      R.Z ∘ Prod.map Sum.inl id := by
    funext x ω
    exact hSLCore.hDepEqInl_2 y _ x.1 x.2
  rw [hDepEqInl_4] at hSubmGtDep
  have hWEqPoly : dist (subalgebraEqTop • R.mvPEqEval q m) (R.mvPEqEval q m) ≤ m * (3 * K.tiA 60) :=
    spanCond_9 subalgebraEqTop (le_trans hSubmGtDep (by linarith))
  refine ⟨continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3, ?_, ?_⟩
  ·
    have hdist : dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • R.mvPEqEval q m) (R.mvPEqEval q m) ≤
        2 * dist (continuousLinearMapProj_3 • R.mvPEqEval q m) (R.mvPEqEval q m) + dist (subalgebraEqTop • R.mvPEqEval q m) (R.mvPEqEval q m) := by
      calc dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • R.mvPEqEval q m) (R.mvPEqEval q m)
          = dist (subalgebraEqTop • continuousLinearMapProj_3 • R.mvPEqEval q m) (continuousLinearMapProj_3 • R.mvPEqEval q m) := by
            rw [mul_smul, mul_smul, ← dist_smul continuousLinearMapProj_3, smul_inv_smul]
        _ ≤ dist (subalgebraEqTop • continuousLinearMapProj_3 • R.mvPEqEval q m) (subalgebraEqTop • R.mvPEqEval q m) + dist (subalgebraEqTop • R.mvPEqEval q m) (R.mvPEqEval q m) +
            dist (R.mvPEqEval q m) (continuousLinearMapProj_3 • R.mvPEqEval q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (continuousLinearMapProj_3 • R.mvPEqEval q m) (R.mvPEqEval q m) + dist (subalgebraEqTop • R.mvPEqEval q m) (R.mvPEqEval q m) := by
            rw [dist_smul, dist_comm (R.mvPEqEval q m)]; ring
    have diffExp : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hLogBound_54 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.logDetEqMax.1])
    have hJA := hN.valuePos_3
    have e11 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.tiA 11 * K.J := by
      have h1 : K.L * K.tiA 0 = K.tiA 13 * K.J := RealDep.LamLowDepData.mulEqAdd_2 0
      have h2 : (K.Q : ℝ) ^ 2 * K.tiA 13 = K.tiA 11 := hN.powEq_4 rfl
      rw [RealDep.LamLowDepData.lamEq_3] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.tiA 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have hPowEqPowEq : K.L * K.tiA 60 = K.tiA 73 * K.J := RealDep.LamLowDepData.mulEqAdd_2 60
    have hLamEq_6 : K.tiA 73 ≤ K.tiA 11 := hN.powLeLeOneInvPosLe (by norm_num)
    have h11Core : 100 * K.tiA 11 ≤ K.tiA 10 := hN.mulBoundAux_6 (by norm_num)
    have hValuePosEq_4 := hN.valPos4 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.tiA 60 :=
      (add_nonneg) (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.starPos.le 2) hN.lamStrictBd.le))
        (mul_nonneg (by norm_num) (hN.valPos4 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • R.mvPEqEval q m) (R.mvPEqEval q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.tiA 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) diffExp
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.tiA 60) := by
          ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.tiA 60) := mul_le_mul_of_nonneg_right hLogBound_54 hB
      _ = (4 * K.tiA 11 + 3 * K.tiA 73) * K.J := by
          linear_combination 4 * e11 + 3 * hPowEqPowEq
      _ ≤ K.tiA 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) hJA.le
  ·
    have E1Core : saMvP (submAux_21 continuousLinearMapProj_3 R.F) (fun (x : mat2 dep × K.C) (ω : MSS) =>
        powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algMap K dep τ x.1, x.2))
        (K.π / 4) :=
      hzAux_2 _ _ _ hDep_6 fun (x : mat2 dep × K.C) v => v (algMap K dep τ x.1, x.2)
    have hLocEq_4 : ∀ x, Loc (submAux_21 continuousLinearMapProj_3 R.F x) := fun x => (hZImpl _).locA continuousLinearMapProj_3
    have hLocGt_3 : ∀ x : mat2 dep × K.C, Loc (fun ω : MSS =>
        powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algMap K dep τ x.1, x.2)) :=
      fun x => locGt_3 R.Z hZImpl fun v =>
        powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) v (algMap K dep τ x.1, x.2)
    have E2 := hHComp_2 _ _ _ subalgebraEqTop hLocEq_4 hLocGt_3 E1Core
    have SubPairwiseCond : saMvP (submAux_21 subalgebraEqTop (fun (x : mat2 dep × K.C) (ω : MSS) =>
          powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algMap K dep τ x.1, x.2)))
        (fun (x : mat2 dep × K.C) (ω : MSS) =>
          powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (depAux_21 K dep y fun α => R.Z α ω)
            (algMap K dep τ x.1, x.2)) (K.π / 4) :=
      hzAux_2 _ _ _ hW fun (x : mat2 dep × K.C) v =>
        powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) v (algMap K dep τ x.1, x.2)
    have FullCond : (fun (x : mat2 dep × K.C) (ω : MSS) =>
          powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (depAux_21 K dep y fun α => R.Z α ω)
            (algMap K dep τ x.1, x.2)) =
        eNNRealId (matrixDep_3 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l))
          (fun (x : mat2 dep × K.C) (ω : MSS) =>
            powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algMap K dep τ x.1, x.2)) := by
      funext x ω
      have h := congrFun (hSLCore.hDepEq_4 (((q : ℕ) : ℤ) ^ m) y fun α => R.Z α ω) x
      simp only [pow_mul]
      exact h
    rw [FullCond] at SubPairwiseCond
    have E6 := hzAux_2 _ _ _ (liftCond_216 _ _ _ E1Core) fun (x : mat2 dep × K.C) v =>
      matrixDep_3 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l)) v x
    have T : saMvP (submAux_21 subalgebraEqTop (submAux_21 continuousLinearMapProj_3 R.F))
        (eNNRealId (matrixDep_3 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l)) (submAux_21 continuousLinearMapProj_3 R.F))
        (K.π / 4 + K.π / 4 + K.π / 4) :=
      dvdTrans_2 _ _ _ _ _ (dvdTrans_2 _ _ _ _ _ E2 SubPairwiseCond) E6
    have hLocEqBy : ∀ x, Loc (submAux_21 subalgebraEqTop (submAux_21 continuousLinearMapProj_3 R.F) x) := fun x => ((hZImpl _).locA continuousLinearMapProj_3).locA subalgebraEqTop
    have hLocGtRangeInclusion : ∀ x, Loc (eNNRealId (matrixDep_3 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l))
        (submAux_21 continuousLinearMapProj_3 R.F) x) := fun x =>
      locGt_3 (submAux_21 continuousLinearMapProj_3 R.F) hLocEq_4 fun v =>
        matrixDep_3 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l)) v x
    have E7 := hHComp_2 _ _ _ continuousLinearMapProj_3⁻¹ hLocEqBy hLocGtRangeInclusion T
    have hInv : submAux_21 continuousLinearMapProj_3⁻¹ (submAux_21 continuousLinearMapProj_3 R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : submAux_21 (continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) R.F = submAux_21 continuousLinearMapProj_3⁻¹ (submAux_21 subalgebraEqTop (submAux_21 continuousLinearMapProj_3 R.F)) := by
      rw [hComp, hComp]
    rw [submEq_100, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M25296 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
open Matrix
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId)
namespace CardCond_9
/-- 逐点验证LinearIndependent。 -/
theorem linearIndependentAux_13 {K σ σ' 𝒜 ι : Type} [Field K] [Finite σ] [Fintype σ']
    [Finite 𝒜] [Finite ι] [DecidableEq ι] [DecidableEq σ'] (u : σ ⊕ σ' → 𝒜 → K)
    (M : Matrix σ' σ' K)
    (r : σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → K) (hu : LinearIndependent K u) (hM : M.det ≠ 0)
    (h1 : ∀ α l, r (.inl α) (.inl l) = u (.inl α) l) (h2 : ∀ α m, r (.inl α) (.inr m) = 0)
    (h3 : ∀ i β l, r (.inr (i, β)) (.inl l) = u (.inr β) l)
    (h4 : ∀ i β i' β', r (.inr (i, β)) (.inr (i', β')) = if i' = i then M β β' else 0) :
    LinearIndependent K r := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite 𝒜
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg
  have col : ∀ m, ∑ α, g α * r α m = 0 := fun m => by
    simpa using congrFun hg m
  have hinr : ∀ i β, g (.inr (i, β)) = 0 := by
    intro i
    have hvAux : (fun β => g (.inr (i, β))) ᵥ* M = 0 := by
      funext β'
      have e := col (.inr (i, β'))
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
      simp only [h2, h4, mul_zero, Finset.sum_const_zero, zero_add, mul_ite] at e
      simpa [Matrix.vecMul, dotProduct] using e
    intro β
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hM hvAux) β
  have hinl : ∀ α, g (.inl α) = 0 := by
    have key := hu (Sum.elim (fun α => g (.inl α)) 0) ?_
    · intro α
      simpa using key (.inl α)
    funext l
    have e := col (.inl l)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
    simp only [h1, h3, hinr, zero_mul, Finset.sum_const_zero, add_zero] at e
    simpa [Fintype.sum_sum_type] using e
  rintro (α | ⟨i, β⟩)
  exacts [hinl α, hinr i β]
variable {R 𝒜 σ σ' ι : Type} [CommRing R] [Fintype 𝒜] [Fintype σ'] [DecidableEq ι]
/-- 定义inlInr_103的取值规则。 -/
def inlInr_103 (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → R
  | .inl α, .inl l => w α l
  | .inl _, .inr _ => 0
  | .inr (_, β), .inl l => w' β l
  | .inr (i, β), .inr (i', β') => if i' = i then natDeg w' β (k β') else 0
/-- 以求和定义shift。 -/
def shift (k : σ' → 𝒜 → ℤ) (i : ι) (v : 𝒜 ⊕ ι × σ' → ℤ) : 𝒜 → ℤ :=
  fun l => v (.inl l) + ∑ β, v (.inr (i, β)) * k β l
omit [DecidableEq ι] in
/-- 整理多项式得natDeg恒等式。 -/
theorem shiftEqInl (u : σ → 𝒜 → R) (k : σ' → 𝒜 → ℤ) (i : ι) (α : σ) (v : 𝒜 ⊕ ι × σ' → ℤ) :
    natDeg u α (shift k i v) =
      ∑ l, u α l * (v (.inl l) : R) + ∑ β, (v (.inr (i, β)) : R) * natDeg u α (k β) := by
  simp only [natDeg, shift, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => by ring
/-- 逐点验证TopBotCond。 -/
theorem shiftGt_3 [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ)
    (hk : ∀ α β, natDeg w α (k β) = 0) (i : ι) :
    TopBotCond (shift k i) (Sum.elim w w') fun α => inlInr_103 w w' k (Sum.map id (Prod.mk i) α) := by
  refine ⟨⟨fun v v' => ?_, fun u => ⟨Sum.elim u 0, ?_⟩⟩, ?_⟩
  · funext l
    simp only [shift, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  · funext l
    simp [shift]
  · rintro (α | β) v
    · have hk' : ∀ β, natDeg (Sum.elim w w') (.inl α) (k β) = 0 := fun β => hk α β
      rw [shiftEqInl]
      simp only [hk', mul_zero, Finset.sum_const_zero, add_zero]
      simp [natDeg, Fintype.sum_sum_type, inlInr_103]
    · rw [shiftEqInl]
      simp [natDeg, Fintype.sum_sum_type, Fintype.sum_prod_type, inlInr_103, mul_comm]
/-- 用外延性验证MatrixCond_2。 -/
theorem matrixCondInlInr {A : SmMask} (P : A.prodMes) [Finite σ] [Finite ι] [DecidableEq σ']
    (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜 → A.psIdl) (k : σ' → 𝒜 → ℤ) (hw : MatrixCond_2 P (Sum.elim w w'))
    (hu : IsUnit (P.2 (Matrix.of fun β β' => natDeg w' β (k β')).det)) :
    MatrixCond_2 P (inlInr_103 (ι := ι) w w' k) := by
  set f : A.psIdl →+* ResGeo.PFC P.1 := WittVector.constantCoeff.comp P.2 with hf
  have hdetAux : (Matrix.of fun β β' => f (natDeg w' β (k β'))).det ≠ 0 := by
    have e := f.map_det (Matrix.of fun β β' => natDeg w' β (k β'))
    have e' : f.mapMatrix (Matrix.of fun β β' => natDeg w' β (k β')) =
        Matrix.of fun β β' => f (natDeg w' β (k β')) := by
      ext β β'
      simp
    rw [e', hf] at e
    rw [← e]
    exact (hu.map WittVector.constantCoeff).ne_zero
  refine linearIndependentAux_13 (fun α l => (P.2 (Sum.elim w w' α l)).coeff 0) _ _ hw hdetAux
    (fun α l => rfl) (fun α m => ?_) (fun i β l => rfl) (fun i β i' β' => ?_)
  · simp [inlInr_103]
  · simp only [Matrix.of_apply, inlInr_103, hf, RingHom.comp_apply, WittVector.constantCoeff_apply]
    split_ifs <;> simp
variable {n : ℕ}
/-- 定义inlInr_93的取值规则。 -/
def inlInr_93 (a : (σ ⊕ σ') × Fin n → ℝ≥0) (i : ι) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (.inl α, j)
  | (.inr (i', β), j) => if i' = i then a (.inr β, j) else 0
/-- 定义inlInr_108的取值规则。 -/
def inlInr_108 (N : ℝ≥0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => N * a (.inl α, j)
  | (.inr _, _) => 0
/-- 逐步推得和式的上界。 -/
theorem inlInr_95 {A : SmMask} (S : SubRead A n) [Fintype σ] [DecidableEq σ] [DecidableEq σ']
    (hG : ArithAllDegreesFormCond_12) (N : ℕ) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (s : ℝ) (hs : ∑ x, (a x : ℝ) ≤ s) :
    valLtOne S (∑ i : Fin N, inlInr_93 a i) (inlInr_108 (ι := Fin N) (N : ℝ≥0) a) ^ 2 ≤
      n * S.κ * (N * s ^ 2) := by
  refine (hG S _ _).1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg n.cast_nonneg S.hValueNonneg_3))
  set t : σ' → ℝ := fun β => ∑ j, (a (.inr β, j) : ℝ)
  have t0 : ∀ β, 0 ≤ t β := fun β => Finset.sum_nonneg fun j _ => (a _).2
  have tsum : ∑ β, t β ≤ s := by
    refine le_trans ?_ hs
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ => (a _).2)
  have sq : ∑ β, t β ^ 2 ≤ s ^ 2 := by
    calc ∑ β, t β ^ 2 ≤ ∑ β, t β * ∑ β', t β' := Finset.sum_le_sum fun β _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun β' _ => t0 β') (Finset.mem_univ β)) (t0 β)
      _ = (∑ β, t β) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ s ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun β _ => t0 β) tsum 2
  have h1 : ∀ α j, ((∑ i : Fin N, inlInr_93 a i) (.inl α, j) : ℝ) -
      inlInr_108 (ι := Fin N) (N : ℝ≥0) a (.inl α, j) = 0 := by
    intro α j
    simp [Finset.sum_apply, inlInr_93, inlInr_108]
  have h2 : ∀ i β j, |((∑ i' : Fin N, inlInr_93 a i') (.inr (i, β), j) : ℝ) -
      inlInr_108 (ι := Fin N) (N : ℝ≥0) a (.inr (i, β), j)| = a (.inr β, j) := by
    intro i β j
    simp [Finset.sum_apply, inlInr_93, inlInr_108]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [h1, h2, abs_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left sq N.cast_nonneg
/-- 化简后证明TopBotCond。 -/
theorem elimGt_14 [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    TopBotCond (fun (v : 𝒜 ⊕ ι × σ' → ℤ) l => v (.inl l)) w (inlInr_103 (ι := ι) w w' k ∘ Sum.inl) :=
  ⟨⟨fun _ _ => rfl, fun u => ⟨Sum.elim u 0, rfl⟩⟩, fun α v => by
    simp [natDeg, Fintype.sum_sum_type, inlInr_103]⟩
/-- 由h.1推出S.MatrixCondZModCond。 -/
theorem botAux (arithElimInr_2 : Arithmetic.E.NeZeroSubmCond_2) {A : SmMask} {n : ℕ} {S : SubRead A n} {P : A.prodMes}
    {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → sm16} {w : σ → 𝒜 → A.psIdl}
    {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e e' p p' : ℝ} (h : S.MatrixCondZModCond P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.MatrixCondZModCond P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E (arithElimInr_2 _ _ _ _ _ hE hp)).trans he⟩
set_option maxRecDepth 4096 in
/-- 清分母后证明幂的上界。 -/
theorem topEqLam {A : SmMask} {n : ℕ} {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) :
    100 ≤ L.ε ∧ L.S.lamBinEnt ≤ L.h ∧ L.top = (L.U : ℝ) ^ 4 * L.h ∧ 0 ≤ L.h ∧
    (L.U : ℝ) ^ 14 * L.ε = (L.U : ℝ) ^ 9 * L.S.lam ∧ 25 * (n * L.S.κ) ≤ L.U * (L.S.lam : ℝ) ^ 2 ∧
    2 * L.J ^ 2 + (L.U : ℝ) ^ 14 * L.S.lamBinEntropy_2 ≤ L.μ₁ := by
  obtain ⟨⟨hU, hn0Aux, hnU⟩, ⟨hlam, -, realAux_51⟩, -, hZeroLeLogHeight, ⟨hByEq_2, -, hJ2, -⟩, -,
    ⟨hsize, -, hH, hUx⟩⟩ := hL
  have U1Core : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have U0A : (0 : ℝ) < L.U := by linarith
  have instIsUltrametricDistMatrix : 10 * (n : ℝ) ≤ L.U := by exact_mod_cast hnU
  have lamEqInl : (L.U : ℝ) ^ 6 ≤ L.S.lam := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hlam
  have primrecAux_3 : (100 : ℝ) * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 6 := by
    rw [pow_succ]; nlinarith [pow_pos U0A 5]
  have J0A : 0 ≤ L.J := by
    have : 0 ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) := mul_nonneg (by positivity) (by linarith)
    linarith
  have c0 := L.S.bGt.nonneg
  have hOneLeEq : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
  have hMap_41 := pow_pos U0A 5
  have submonoidAux_8 := pow_pos U0A 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LiftData.ε, le_div_iff₀ hMap_41]
    linarith
  · have hmgCore : L.S.lamBinEnt * (L.U : ℝ) ^ 3 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      have e1 : L.S.lamBinEnt ≤ 2 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) := by
        rw [SubRead.lamBinEnt]
        have : (L.S.ratFuncSubmodule : ℝ) ^ 2 ≤ (L.S.ratFuncSubmodule : ℝ) ^ 3 := pow_le_pow_right₀ hOneLeEq (by norm_num)
        nlinarith
      have e2 : (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have getAux_2 : (L.U : ℝ) ≤ L.S.lam := (le_self_pow₀ (by linarith) (by norm_num)).trans lamEqInl
      have e3A : (2 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by nlinarith
      have e4 : 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 := by positivity
      have e5 : 0 ≤ L.S.lamBinEnt := by rw [SubRead.lamBinEnt]; positivity
      calc L.S.lamBinEnt * (L.U : ℝ) ^ 3 ≤ 2 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) * (L.U : ℝ) ^ 60 :=
            mul_le_mul e1 e2 submonoidAux_8.le (by positivity)
        _ = 2 * ((L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) := by ring
        _ ≤ 2 * L.J := by linarith
        _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_right e3A J0A
    rw [LiftData.h, le_div_iff₀ submonoidAux_8]
    exact hmgCore
  · rw [LiftData.top, LiftData.h]
    field_simp
  · rw [LiftData.h]
    positivity
  · rw [LiftData.ε]
    field_simp
  · nlinarith
  · have szpiro_3 : (4 : ℝ) ≤ (L.U : ℝ) ^ 15 := by
      nlinarith [one_le_pow₀ (M₀ := ℝ) (a := (L.U : ℝ)) (n := 14) (by linarith),
        pow_succ (L.U : ℝ) 14]
    have e : (L.U : ℝ) ^ 15 = (L.U : ℝ) ^ 14 * L.U := pow_succ _ 14
    have hMap_56 := pow_pos U0A 14
    have NumberFieldIsCMCond := sq_nonneg L.J
    have a1 : 4 * L.J ^ 2 ≤ L.μ₁ := (mul_le_mul_of_nonneg_right szpiro_3 NumberFieldIsCMCond).trans hJ2
    rcases le_or_gt L.S.lamBinEntropy_2 0 with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hMap_56.le h]
    · have a2 : 2 * ((L.U : ℝ) ^ 14 * L.S.lamBinEntropy_2) ≤ (L.U : ℝ) ^ 15 * L.S.lamBinEntropy_2 := by
        rw [e]
        nlinarith [mul_pos hMap_56 h]
      nlinarith
/-- 由多项式不等式推出指数的上界。 -/
theorem expBound_94 {A : SmMask} {n : ℕ} {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) {m : ℕ}
    (hm : m ≤ L.N + L.U ^ 15) :
    2 * (m : ℝ) * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π ∧ 2 * (m : ℝ) * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨⟨hU, -, -⟩, -, -, -, -, ⟨-, -, hπ, hValueNonneg_30, hN, -⟩, -⟩ := hL
  have U1Core : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have submoduleMatrix : (1 : ℝ) ≤ L.N := by exact_mod_cast hN
  have hm' : (m : ℝ) ≤ L.N + (L.U : ℝ) ^ 15 := by exact_mod_cast hm
  have szpiro_3 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have hMap_41 : (4 : ℝ) ≤ (L.U : ℝ) ^ 5 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have hPowEqBy_312 : 4 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 20 := by
    rw [show (L.U : ℝ) ^ 20 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 5 by ring]
    nlinarith
  have key : 2 * (m : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have E := Real.exp_pos (n * L.S.memOfValuationLeOne - L.x)
  have first : 2 * (m : ℝ) * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right key E.le).trans hπ
  have e0 : Real.exp (-L.x) ≤ Real.exp (n * L.S.memOfValuationLeOne - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hValueNonneg_30])
  exact ⟨first, (mul_le_mul_of_nonneg_left e0 (by positivity)).trans first⟩
/-- 由线性关系推出所需的g存在。 -/
theorem existsSubgroupEquivSubm {A : SmMask} {n : ℕ} {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) (shiftAux_6 : SubmFamCond)
    (unfoldLeTrans : Arithmetic.E.SubmCond_30) {𝒜 σ' : Type} [Fintype 𝒜] [Fintype σ'] {N : ℕ}
    (z : 𝒜 → ℝ) (k : σ' → 𝒜 → ℤ) (Z : 𝒜 → sm16) (V : Fin N × σ' → sm16)
    (elimAux_171 : LocMes (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0) (hσ' : Fintype.card σ' ≤ L.U)
    (hk : ∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) (i : Fin N) :
    ∃ g : APF.Ultralimits.sgEquiv, saMvP (submAux_21 g Z) (eNNRealId (shift k i) (Sum.elim Z V))
      (2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
  classical
  have hCardEqBy_63 : (Fintype.card σ' : ℝ) ≤ Real.exp L.x := by
    have : (Fintype.card σ' : ℝ) ≤ L.U := by exact_mod_cast hσ'
    linarith [hL.size.2.2.2, Real.add_one_le_exp L.x]
  refine (fun ⟨g, hg⟩ => ⟨g, unfoldLeTrans _ _ _ hg fun l v => v (.inl l)⟩)
    ((shiftAux_6 (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x elimAux_171).2 (Set.range Sum.inl)
    (fun v => Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0) (fun α => ?_) (fun v α hα => ?_)
    (fun v hvAux α => ?_))
  · rcases α with l | m
    · intro v v' h
      exact Finset.sum_congr rfl fun β _ => by rw [h (.inr (i, β)) (by simp)]
    · intro v v' _
      rfl
  · rcases α with l | m
    · exact absurd ⟨l, rfl⟩ hα
    · rfl
  · rcases α with l | m
    · have hb : ∀ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| ≤ Real.exp (z l - 2 * L.x) := by
        intro β
        have h1 : |(v (.inr (i, β)) : ℝ)| ≤ Real.exp L.x := hvAux _
        have h2 : |(k β l : ℝ)| ≤ Real.exp (z l) / Real.exp (3 * L.x) :=
          (le_div_iff₀ (Real.exp_pos _)).2 (hk β l)
        have e3A : Real.exp (z l - 2 * L.x) =
            Real.exp L.x * (Real.exp (z l) / Real.exp (3 * L.x)) := by
          rw [← Real.exp_sub, ← Real.exp_add]
          ring_nf
        rw [Int.cast_mul, abs_mul, e3A]
        exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
      calc |((Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0 (.inl l) : ℤ) : ℝ)|
          = |∑ β, ((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := by simp
        _ ≤ ∑ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _β : σ', Real.exp (z l - 2 * L.x) := Finset.sum_le_sum fun β _ => hb β
        _ = Fintype.card σ' * Real.exp (z l - 2 * L.x) := by simp
        _ ≤ Real.exp L.x * Real.exp (z l - 2 * L.x) :=
          mul_le_mul_of_nonneg_right hCardEqBy_63 (Real.exp_pos _).le
        _ = Real.exp (Sum.elim z (fun _ => L.x) (.inl l) - L.x) := by
          rw [← Real.exp_add]
          simp only [Sum.elim_inl]
          ring_nf
    · simp
/-- 改写后证明S.MatrixCondZModCond。 -/
theorem elimInlInr (typCond_2 : TypCond_2) (lamAux_85 : SubmDecCond) {A : SmMask} {n : ℕ} {S : SubRead A n}
    {P : A.prodMes} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [Fintype σ'] [DecidableEq σ'] {N : ℕ} {Z : 𝒜 → sm16} (hZImpl : ∀ l, ResGeo.Loc (Z l))
    (V : Fin N × σ' → sm16) (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜 → A.psIdl) (k : σ' → 𝒜 → ℤ)
    (hkerAux : ∀ α β, natDeg w α (k β) = 0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (y : A.M.F) (e p p' : ℝ)
    (i : Fin N) (g : APF.Ultralimits.sgEquiv) (hrep : S.MatrixCondZModCond P Z (Sum.elim w w') a y e p)
    (hu : IsUnit (P.2 (Matrix.of fun β β' => natDeg w' β (k β')).det))
    (hoff : saMvP (submAux_21 g Z) (eNNRealId (shift k i) (Sum.elim Z V)) p') :
    S.MatrixCondZModCond P (Sum.elim Z V) (inlInr_103 w w' k) (inlInr_93 a i) (g • y) e (p - p') := by
  classical
  have hfr : MatrixCond_2 P (inlInr_103 (ι := Fin N) w w' k) := matrixCondInlInr P w w' k hrep.1 hu
  refine ⟨hfr, fun E hE => ?_⟩
  have hc := (lamAux_85 S P Z (Sum.elim w w') a y e p hP hrep).carry (Sum.elim Z V) (shift k i) _ g
    p' hZImpl hoff (shiftGt_3 w w' k hkerAux i)
  have hs := ((typCond_2 S P (inlInr_103 w w' k) E hP hfr hE.1).sub (Sum.map id (Prod.mk i))
    (inlInr_93 a i) a (Sum.map_injective.2 ⟨Function.injective_id, Prod.mk_right_injective i⟩)
    (fun β j => ?_) (fun x hx => ?_)).2
  · rw [hs]
    exact hc.2 E hE
  · rcases β with α | β
    · rfl
    · simp [inlInr_93]
  · rcases x with ⟨α | ⟨i', β⟩, j⟩
    · exact absurd ⟨.inl α, rfl⟩ hx
    · have : i' ≠ i := fun e => hx ⟨.inr β, by simp [e]⟩
      simp [inlInr_93, this]
/-- 逐步推得S.MatrixCondZModCond。 -/
theorem inlInrInl_2 (typCond_2 : TypCond_2) (arithElimInr_2 : Arithmetic.E.NeZeroSubmCond_2) {A : SmMask} {n : ℕ}
    {S : SubRead A n} {P : A.prodMes} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {N : ℕ}
    (Z : 𝒜 ⊕ Fin N × σ' → sm16) (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜 → A.psIdl) (k : σ' → 𝒜 → ℤ)
    (a : (σ ⊕ σ') × Fin n → ℝ≥0) (x : A.M.F) (e δ p p' : ℝ)
    (hrep : S.MatrixCondZModCond P Z (inlInr_103 w w' k) (∑ i : Fin N, inlInr_93 a i) x e p)
    (hgd : valLtOne S (∑ i : Fin N, inlInr_93 a i) (inlInr_108 (ι := Fin N) (N : ℝ≥0) a) ≤ δ)
    (hp : p' ≤ p) :
    S.MatrixCondZModCond P Z (inlInr_103 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) x (e + δ) p' := by
  refine ⟨hrep.1.comp Sum.inl Sum.inl_injective, fun E hE => ?_⟩
  have hEImpl := arithElimInr_2 _ _ _ _ _ hE hp
  have bGt := typCond_2 S P (inlInr_103 (ι := Fin N) w w' k) E hP hrep.1 hE.1
  have hs : S.mvPEqEval (inlInr_103 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) P E =
      S.mvPEqEval (inlInr_103 w w' k) (inlInr_108 (N : ℝ≥0) a) P E :=
    (bGt.sub (τ := σ) Sum.inl (inlInr_108 (N : ℝ≥0) a)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2))
      Sum.inl_injective (fun β j => by simp [inlInr_108]) fun x hx => ?_).2.symm
  · rw [hs]
    calc dist (A.reduceFil P x) (S.mvPEqEval (inlInr_103 w w' k) (inlInr_108 (N : ℝ≥0) a) P E)
        ≤ dist (A.reduceFil P x) (S.mvPEqEval (inlInr_103 w w' k) (∑ i, inlInr_93 a i) P E) +
          dist (S.mvPEqEval (inlInr_103 w w' k) (∑ i, inlInr_93 a i) P E)
            (S.mvPEqEval (inlInr_103 w w' k) (inlInr_108 (N : ℝ≥0) a) P E) := dist_triangle _ _ _
      _ ≤ e + δ := add_le_add (hrep.2 E hEImpl) (by rw [(bGt.metric _ _).1]; exact hgd)
  · rcases x with ⟨α | m, j⟩
    · exact absurd ⟨α, rfl⟩ hx
    · rfl
end CardCond_9
open CardCond_9 in
/-- 逐点验证该结论。 -/
theorem cardCond_10 : TypCondCardCondCond_3 := by
  intro parAux_21 fderivAux_19 typCond_2 lamAux_85 shiftAux_6 hclosedAux onePtD A n L hL 𝒜 σ _ _ _ _ σ' _ _ z w w' a k D c epAux_3 hσ'
    hkerAux hdetAux hDetEq_2 hk liftAux_39 Z hZImpl
  obtain ⟨y, hShift_5, hShift_7⟩ := liftAux_39 Z hZImpl
  obtain ⟨-, -, -, -, unfoldLeTrans, -, -, hShift_4, derivationDetLaw, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, arithElimInr_2, -, arithAux_377, -, -⟩ := Arithmetic.E.arithElimInr
  obtain ⟨hε, hmgCore, htop, hh, hMulNonnegEq_2, hκ, hμ⟩ := topEqLam hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithAllDegreesFormLe.1
  have htrAux : L.S.algIndepEqZero ≤ 1 := hL.low.2.2.1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = L.U ^ 14 := ⟨_, rfl⟩
  have inlInr : 0 < N := hN ▸ pow_pos (by have := hL.arithAllDegreesFormLe.1; omega) _
  have real33 : (N : ℝ) = (L.U : ℝ) ^ 14 := by rw [hN]; push_cast; ring
  choose mvPolyAux_205 hIndepEqMono_2 using hZImpl.1
  have submSize_26 : ∀ l, DependsOn (Z l) ((Finset.univ.biUnion mvPolyAux_205 : Finset MAI) : Set MAI) := fun l =>
    (hIndepEqMono_2 l).mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem mvPolyAux_205 (Finset.mem_univ l)))
  obtain ⟨V, I', disjointAux_23, hV⟩ := hShift_4 (τ := Fin N × σ') (Finset.univ.biUnion mvPolyAux_205) fun _ => L.x
  have elimAux_171 : LocMes (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0 := by
    have h := derivationDetLaw Z z 0 0 V 0 (fun _ => L.x) 0 _ I' hV disjointAux_23 (fun _ _ _ _ => rfl) submSize_26 hZImpl
      (fun _ => le_rfl) (ResGeo.ExpDep.valEqZero26 fun ω ⟨β, hβ⟩ => by simp at hβ).le
    have e : (fun β ω => V β ω + (0 : Fin N × σ' → sm16) β ω) = V := by
      funext β ω
      simp
    rw [e] at h
    exact arithAux_377 _ _ _ _ h (by simp)
  have hcard : Fintype.card (𝒜 ⊕ Fin N × σ') ≤ L.N + L.U ^ 15 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hN, pow_succ]
    exact Nat.add_le_add epAux_3.card (Nat.mul_le_mul_left _ hσ')
  obtain ⟨hExpBoundHcard, matrixAux_956⟩ := expBound_94 hL hcard
  have hfam := (shiftAux_6 (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x elimAux_171).1 L.S
    (by rintro (l | m); exacts [epAux_3.exists_ne_zero_ne_one l, le_rfl])
  choose g hoff using existsSubgroupEquivSubm hL shiftAux_6 unfoldLeTrans z k Z V elimAux_171 hσ' hk
  have hunit := (parAux_21 L.S).unit _ (L.J ^ 2) hdetAux hDetEq_2
  have hgood : L.S.EvalGtNcard (c * L.μ₁ + 2 * L.J ^ 2) fun P => MatrixCond_2 P (inlInr_103 (ι := Fin N) w w' k) ∧
      ∀ i, L.S.MatrixCondZModCond P (Sum.elim Z V) (inlInr_103 w w' k) (inlInr_93 a i) (g i • y) (c * L.ε)
        (100 * L.π - 2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
    refine (parAux_21 L.S).mono ((parAux_21 L.S).and hShift_7 hunit) le_rfl fun P hP ⟨hrep, hu⟩ =>
      ⟨matrixCondInlInr P w w' k hrep.1 hu, fun i => ?_⟩
    exact elimInlInr typCond_2 lamAux_85 hP hZImpl.1 V w w' k hkerAux a y _ _ _ i (g i) hrep hu (hoff i)
  have hAddEq_114 : ∀ i, A.FamInter L.ρ (D + c * L.h) (g i • y) := fun i =>
    ⟨hShift_5.1.valStrictBd _, TransIsLtOne.mapTopBot hShift_5.2.1 _, (A.actAbsEq _ hShift_5.1).trans_le hShift_5.2.2⟩
  have hUnivEqHcard : Fintype.card (Fin N) * L.ρ ≤ L.S.ratFuncSubmodule := by
    rw [Fintype.card_fin, hN]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hL.arithAllDegreesFormLe.1; omega)
      (by norm_num))) hL.low.1
  have hstepA : D + c * L.h + L.S.lamBinEnt ≤ L.top := by
    have hc : (c : ℝ) ≤ L.U := by exact_mod_cast epAux_3.logLeRk
    have hU2Core : 4 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 2 := by nlinarith
    have hPowEqPowLePowRight_110 : (L.U : ℝ) ^ 2 ≤ (L.U : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right hc hh
    have h2 : 2 * ((L.U : ℝ) + 1) * L.h ≤ (L.U : ℝ) ^ 4 * L.h :=
      mul_le_mul_of_nonneg_right (by linarith) hh
    have := epAux_3.ht
    rw [htop] at this ⊢
    nlinarith
  have hTopEqPosOfNeZero : 0 ≤ L.top := by rw [htop]; positivity
  have hDEqRange : ∑ _i : Fin N, (D + c * L.h + L.S.lamBinEnt) ≤ L.S.TrdegOverCondition := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, real33]
    have hPowEqPowLePowRight_20 : (L.U : ℝ) ^ 14 ≤ (L.U : ℝ) ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (L.U : ℝ) ^ 14 * (D + c * L.h + L.S.lamBinEnt) ≤ (L.U : ℝ) ^ 14 * L.top :=
          mul_le_mul_of_nonneg_left hstepA (by positivity)
      _ ≤ (L.U : ℝ) ^ 16 * L.top := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_20 hTopEqPosOfNeZero
      _ ≤ L.S.TrdegOverCondition := hL.low.2.1
  obtain ⟨x, hElimInlInr, hElimInlInr_2⟩ := hclosedAux L.S (Sum.elim Z V) (inlInr_103 w w' k) (inlInr_93 a)
    (fun i => g i • y) L.ρ (fun _ => D + c * L.h) (fun _ => c * L.ε) _ _ hAddEq_114 hUnivEqHcard hDEqRange hgood
  have hgd : valLtOne L.S (∑ i : Fin N, inlInr_93 a i) (inlInr_108 (ι := Fin N) (N : ℝ≥0) a) ≤
      N * (L.ε / 5) := by
    have h := inlInr_95 L.S fderivAux_19 N a L.U (by exact_mod_cast epAux_3.sum)
    have h0 : 0 ≤ valLtOne L.S (∑ i : Fin N, inlInr_93 a i) (inlInr_108 (ι := Fin N) (N : ℝ≥0) a) :=
      Real.sqrt_nonneg _
    have h1 : (n : ℝ) * L.S.κ * (N * (L.U : ℝ) ^ 2) ≤ (N * (L.ε / 5)) ^ 2 := by
      have e : (N * (L.ε / 5)) ^ 2 = (L.U : ℝ) ^ 18 * (L.S.lam : ℝ) ^ 2 / 25 := by
        rw [real33, mul_div_assoc', hMulNonnegEq_2]
        ring
      rw [e, real33]
      have hMap_42 : (0 : ℝ) ≤ (L.U : ℝ) ^ 16 := by positivity
      have U1Core : (L.U : ℝ) ^ 17 ≤ (L.U : ℝ) ^ 18 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hκ hMap_42, sq_nonneg (L.S.lam : ℝ)]
    nlinarith [h.trans h1, mul_pos (show (0 : ℝ) < N by exact_mod_cast inlInr)
      (show 0 < L.ε / 5 by linarith)]
  have spanUniv_33 : L.S.SmBd (Sum.elim Z V) (inlInr_103 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q => a (.inl q.1, q.2)) x ((N : ℝ≥0) * (c * L.ε + L.S.algIndepEqZero + L.ε / 5))
      (90 * L.π) (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.lamBinEntropy_2) := by
    refine (parAux_21 L.S).mono hElimInlInr_2 (by simp) fun P hP hrep => ?_
    have h := inlInrInl_2 typCond_2 arithElimInr_2 hP _ w w' k a x _ _ _ (90 * L.π) hrep hgd
      (by linarith [matrixAux_956, hL.arithmeticOrder.1])
    refine botAux arithElimInr_2 h (le_of_eq ?_) le_rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_natCast]
    ring
  have hD : A.D x ≤ ((N : ℝ≥0) : ℝ) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    have h1 : A.D x ≤ ∑ _i : Fin N, (D + c * L.h + L.S.lamBinEnt) := hElimInlInr.2.2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [NNReal.coe_natCast]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    push_cast
    linarith
  have hCardEqBy_49 : L.S.GradedFam (Sum.elim Z V) L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := hfam P hP
    exact ⟨E, arithElimInr_2 _ _ _ _ _ hE hExpBoundHcard⟩
  have hsum : ∑ q : σ × Fin n, (a (.inl q.1, q.2) : ℝ) ≤ L.U := by
    have := epAux_3.sum
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type] at this
    rw [Fintype.sum_prod_type]
    have h0 : 0 ≤ ∑ β : σ', ∑ j, (a (.inr β, j) : ℝ) := by positivity
    linarith
  obtain ⟨y', hElimInl, hElimInl_2⟩ := onePtD L hL (Sum.elim Z V) Z (fun v l => v (.inl l))
    (inlInr_103 (ι := Fin N) w w' k ∘ Sum.inl) w (fun q => a (.inl q.1, q.2)) x 1 (N : ℝ≥0)
    (D + ((c + 1 : ℕ) : ℝ) * L.h) (c * L.ε + L.S.algIndepEqZero + L.ε / 5)
    (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.lamBinEntropy_2) (by exact_mod_cast inlInr) hElimInlInr.1 hD spanUniv_33 hCardEqBy_49 elimAux_171.1
    ((ResGeo.ExpDep.valEqZero26 fun ω ⟨α, h⟩ => h rfl).le.trans hL.arithmeticOrder.1.le)
    (elimGt_14 w w' k) epAux_3.card hsum
  have hErrBd : c * L.ε + L.S.algIndepEqZero + L.ε / 5 + L.ε / 2 ≤ ((c + 1 : ℕ) : ℝ) * L.ε := by
    push_cast
    linarith
  have hm : c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.lamBinEntropy_2 ≤ ((c + 1 : ℕ) : ℝ) * L.μ₁ := by
    rw [real33]
    push_cast
    linarith
  exact ⟨y', hElimInl, (parAux_21 L.S).mono hElimInl_2 hm fun P _ h => botAux arithElimInr_2 h hErrBd le_rfl⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M20900 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 由线性关系推出L.x为正。 -/
private theorem completionEqPos (hU : L.FieldEqSubmatrixCond) : 0 < L.x := by
  have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithAllDegreesFormLe.1
  linarith [hU.size.2.2.2]
/-- 由多项式不等式推出L.J至少为一。 -/
private theorem oneLeLam_4 (hU : L.FieldEqSubmatrixCond) : 1 ≤ L.J := by
  have h1 : (1 : ℝ) ≤ L.U := by exact_mod_cast le_trans (by norm_num) hU.arithAllDegreesFormLe.1
  have h2 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ h1
  have h3 := hU.size.1
  have h4 := hU.size.2.2.1
  have h5 := completionEqPos hU
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ L.H + L.x)]
/-- 由线性关系推出L.logA非负。 -/
private theorem logNonneg_7 (hU : L.FieldEqSubmatrixCond) : 0 ≤ L.logA := by
  unfold LiftData.logA
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [oneLeLam_4 hU])) (Nat.cast_nonneg _)
/-- 由多项式不等式推出L.SrLam。 -/
private theorem logAux_31 (hU : L.FieldEqSubmatrixCond) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ] (z : 𝒜 → ℝ)
    (a : σ × Fin n → ℝ≥0) (D : ℝ) (k k' : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (hbig : ∀ l, L.x ≤ z l) (ha : ∑ q, (a q : ℝ) ≤ L.U) (hD : 4 * D ≤ L.U * L.J) (hk : k ≤ L.U)
    (hk' : k' ≤ L.U) : L.SrLam z a (L.S.κ * D + k' * L.logA) k := by
  refine ⟨hcard, hbig, ha, ?_, hk⟩
  have hSigma : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithAllDegreesFormLe.1
  have hJA := oneLeLam_4 hU
  have hValueNonneg_22 : 0 ≤ L.S.κ := le_trans (by positivity) hU.lam.2.1
  have hκ := hU.lam.2.2
  have hLeRflEq : (k' : ℝ) ≤ L.U := by exact_mod_cast hk'
  have hl : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_nonneg (sq_nonneg _) (by linarith)
  have h1 : L.S.κ * D ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
    rcases le_total D 0 with h | h
    · have h' : L.S.κ * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hValueNonneg_22 h
      have h'' : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
        have := mul_nonneg hl (by linarith : (0 : ℝ) ≤ L.U)
        linarith
      linarith
    · have e1 : L.S.κ * D ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 * D := mul_le_mul_of_nonneg_right hκ h
      have e2 : (L.S.lam : ℝ) ^ 2 * (4 * D) ≤ (L.S.lam : ℝ) ^ 2 * (L.U * L.J) :=
        mul_le_mul_of_nonneg_left hD (sq_nonneg _)
      nlinarith
  have h2 : k' * L.logA ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
    unfold LiftData.logA
    have hInfinitePlaceEq_2 : (0 : ℝ) < L.U := by linarith
    calc (k' : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U)
        = (L.S.lam : ℝ) ^ 2 * L.J * (k' / L.U) := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hLeRflEq hInfinitePlaceEq_2.le) hl
      _ = (L.S.lam : ℝ) ^ 2 * L.J := mul_one _
  unfold LiftData.top
  nlinarith [mul_le_mul_of_nonneg_left hSigma hl]
/-- 由order推出和式的上界。 -/
private theorem cardLePow_24 (order : RankInjOnCond) {σ : Type} [Fintype σ] (o : σ → ℕ)
    (ho : ∀ α, o α ≤ n) (hs : ∑ α, o α ≤ L.U) : ∑ q, (cardIffValuationEq (n := n) o q : ℝ) ≤ L.U := by
  classical
  exact (order L.S o ho).2.1.trans (by exact_mod_cast hs)
/-- 改写后证明MatrixCond_2。 -/
private theorem unfoldLinearIndependentUniqueIffGt (P : A.prodMes) : MatrixCond_2 P (fun _ _ : Unit => (1 : A.psIdl)) := by
  unfold MatrixCond_2 OrthonormalCond
  rw [linearIndependent_unique_iff]
  intro h
  have h1 := congrFun h ()
  simp at h1
/-- 分情形证明和式恒等式。 -/
private theorem singleAux_25 (j : Fin n) :
    cardIffValuationEq (n := n) (fun _ : Unit => (j : ℕ) + 1) = Pi.single ((), j) 1 := by
  funext q
  obtain ⟨u, i⟩ := q
  by_cases h : i = j
  · subst h
    simp [cardIffValuationEq]
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [cardIffValuationEq, h', h]
/-- 由线性关系推出L.CosDist。 -/
private theorem mulGt_69 (basic : BaseLiftCond) (basicAux_2 : MatrixCondCond_2) (hU : L.FieldEqSubmatrixCond)
    (hB : L.Base (3 * L.x)) (m : ℕ) (hm : m ≤ n) :
    L.CosDist (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.psIdl)) (fun _ => m) 0 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h0 :=
      (basicAux_2 L hU (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.psIdl)) (fun _ => 0) 0 0).1
        unfoldLinearIndependentUniqueIffGt
    exact ((basicAux_2 L hU _ _ (fun _ => 0) 0 0).2 h0).1 0 1 le_rfl zero_le_one
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hx := completionEqPos hU
    have hl := (basic L hU).1 (3 * L.x) (by linarith) hB ⟨k, by omega⟩
    rw [← singleAux_25] at hl
    unfold LiftData.CosDist
    refine (((basic L hU).2 _ _).2 _ _ _ hl).1 _ _ ?_ le_rfl
    have := logNonneg_7 hU
    push_cast
    linarith
/-- 逐点验证L.CosDist。 -/
private theorem mulGt_47 (basic : BaseLiftCond) (basicAux_2 : MatrixCondCond_2) (hU : L.FieldEqSubmatrixCond)
    (hB : L.Base (3 * L.x)) (hN : 1 ≤ L.N) (m : ℕ) (hm : m ≤ n) (δ : A.psIdl) (hδ : δ ≠ 0)
    (diffExp : normFinrank δ ≤ L.J) :
    L.CosDist (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => δ) (fun _ => m) 0 2 := by
  have h := mulGt_69 basic basicAux_2 hU hB m hm
  have hx := completionEqPos hU
  have hdetAux : (Matrix.of fun _ _ : Unit => δ).det = δ := by simp [Matrix.det_unique]
  have h2 := ((basicAux_2 L hU _ _ _ 0 1).2 h).2.2.1 (Matrix.of fun _ _ => δ) (fun _ => hm)
    (by rw [hdetAux]; exact hδ) (by rw [hdetAux]; exact diffExp)
    (fun _ _ _ => le_rfl) (fun _ => by linarith) (by simpa using hN)
  have he : (Matrix.of (fun _ _ : Unit => δ) * Matrix.of fun _ _ : Unit => (1 : A.psIdl)) =
      fun _ _ => δ := by
    funext a b
    simp [Matrix.mul_apply]
  rwa [he] at h2
/-- 逐点验证CardCondCond_13。 -/
theorem houseBasic : CardCondCond_13 := by
  intro house basic differentiableEq order move_coordinatePartition mvP4 basicAux_2 A n L hU hB 𝒜 σ _ _ _ _ z w o α δ Y D c hR
    hcard hsum hα hδ hlh hHahnSeriesEq hOneEq_12 hF hS
  obtain ⟨m, hm⟩ : ∃ m, m = o α - 1 := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : m + 1 = o α := by omega
  have ho := hR.order
  have hmn : m ≤ n := by have := ho α; omega
  have hx := completionEqPos hU
  have hJA := oneLeLam_4 hU
  have hY0Aux : 0 ≤ Y := le_trans (mul_nonneg (by positivity) hx.le) hHahnSeriesEq
  have diffExp : normFinrank δ ≤ L.J := (house δ δ).2.1.trans hlh
  have hcnt := hR.logLeRk
  have hW := mulGt_47 basic basicAux_2 hU hB (by omega) m hmn δ hδ diffExp
  have hbig : ∀ l, L.x ≤ Sum.elim z (fun _ : Unit => 3 * L.x) l := by
    rintro (l | l)
    · exact hR.exists_ne_zero_ne_one l
    · change L.x ≤ 3 * L.x
      linarith
  have hCardEqFinrank : Fintype.card (𝒜 ⊕ Unit) + 1 ≤ L.N := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have hLeTransEq_29 : ∀ β, Sum.elim o (fun _ : Unit => m) β ≤ n := by
    rintro (β | β)
    exacts [ho β, hmn]
  have hInfinitePlaceEqFinrank : ∑ β, Sum.elim o (fun _ : Unit => m) β + n ≤ L.U := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    omega
  have hok : L.SrLam (Sum.elim z fun _ : Unit => 3 * L.x) (cardIffValuationEq (Sum.elim o fun _ : Unit => m))
      (L.S.κ * (D + 0) + ((c + 2 + 1 : ℕ) : ℝ) * L.logA) (c + 2) :=
    logAux_31 hU _ _ _ _ _ (by omega) hbig (cardLePow_24 order _ hLeTransEq_29 (by omega))
      (by linarith [le_abs_self D, hR.ht]) (by omega) (by omega)
  have hFinitePlaceEqLog := ((basicAux_2 L hU z w o D c).2 hS).2.2.2.2.2 (fun _ : Unit => 3 * L.x)
    (fun _ _ : Unit => δ) (fun _ => m) 0 2 hok hW
  have algMap147 : L.MatAlg (Sum.elim z fun _ : Unit => 3 * L.x) (inlInr_4 w fun _ _ : Unit => δ)
      (fun _ : Unit => Sum.inl α) (fun _ => Sum.inr ()) Y := by
    refine move_coordinatePartition L hU z (fun _ : Unit => 3 * L.x) w (fun _ _ : Unit => δ) (fun _ : Unit => α)
      (fun _ : Unit => ()) Y (by simp only [Fintype.card_unit]; omega) ?_
    intro N hN b
    obtain ⟨F, hF1Core, hMap_2⟩ := hF N hN
    refine ⟨F, fun l => ?_, fun β => ?_⟩
    · have e : 3 * L.x + 2 * L.x = 5 * L.x := by ring
      change |(F l : ℝ)| * Real.exp (3 * L.x + 2 * L.x) ≤ Real.exp (z l)
      rw [e]
      exact hF1Core l
    · rw [hMap_2 β]
      simp
  have hAddLeFoldl : L.ParTest (Sum.elim z fun _ : Unit => 3 * L.x) (Sum.elim o fun _ : Unit => m) (D + 0)
      (c + 2 + 2 - 5) :=
    ⟨hCardEqFinrank, hbig, hLeTransEq_29, hInfinitePlaceEqFinrank, by rw [add_zero]; exact hR.ht, by omega⟩
  have hg := mvP4 L hU (Sum.elim z fun _ : Unit => 3 * L.x) (inlInr_4 w fun _ _ : Unit => δ)
    (Sum.elim o fun _ : Unit => m) (Sum.inl α) (Sum.inr ()) Y (D + 0) (c + 2 + 2) hAddLeFoldl hm1 algMap147
    hHahnSeriesEq hOneEq_12 hFinitePlaceEqLog
  have hrows : (inlInr_4 w fun _ _ : Unit => δ) =
      Sum.elim (fun β => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inl β))
        (fun b => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inr b)) := by
    funext x
    cases x <;> rfl
  unfold LiftData.CosDist at hg
  rw [hrows] at hg
  have hdetAux : (Matrix.of fun b b' : Unit => natDeg (fun b => inlInr_4 w (fun _ _ : Unit => δ)
      (Sum.inr b)) b ((fun _ : Unit => (Pi.single (Sum.inr ()) 1 : 𝒜 ⊕ Unit → ℤ)) b')).det = δ := by
    simp [Matrix.det_unique, natDeg, Fintype.sum_sum_type, inlInr_4]
  have hMulMemAdjoin :
      ∑ β, (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())) β ≤ L.U := by
    calc _ = ∑ β, Sum.elim o (fun _ : Unit => m) β := Equiv.sum_comp _ _
      _ ≤ L.U := by omega
  have hLogEq_166 := logAux_31 hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (cardIffValuationEq (n := n) (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (D + 0 - Y) (c + 2 + 2 + 1) (c + 2 + 2 + 1) (by omega) hbig
    (cardLePow_24 order _ (fun β => hLeTransEq_29 _) hMulMemAdjoin) (by linarith [le_abs_self D, hR.ht]) (by omega)
    (by omega)
  have hr := differentiableEq L hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (fun β => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inl β))
    (fun b : Unit => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inr b))
    (cardIffValuationEq (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (fun _ => Pi.single (Sum.inr ()) 1) _ _ hLogEq_166 (by simp only [Fintype.card_unit]; omega)
    (fun β b => by simp [natDeg, Fintype.sum_sum_type, inlInr_4])
    (by rw [hdetAux]; exact hδ)
    (by rw [hdetAux]; nlinarith)
    (by
      rintro b (l | l)
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, Int.cast_zero, abs_zero, zero_mul]
        positivity
      · simp)
    hg
  have hwt : (fun q : σ × Fin n =>
      cardIffValuationEq (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ()))
        (Sum.inl q.1, q.2)) = cardIffValuationEq (Function.update o α m) := by
    funext q
    obtain ⟨β, j⟩ := q
    rcases eq_or_ne β α with rfl | h
    · simp [cardIffValuationEq]
    · simp [cardIffValuationEq, Equiv.swap_apply_of_ne_of_ne, h]
  rw [hwt] at hr
  have hr' : L.CosDist (Sum.elim z fun _ : Unit => 3 * L.x)
      (fun β => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inl β)) (Function.update o α m) (D + 0 - Y)
      (c + 2 + 2 + 1 + 1) := by
    unfold LiftData.CosDist
    refine (((basic L hU).2 _ _).2 _ _ _ hr).1 _ _ ?_ le_rfl
    have := logNonneg_7 hU
    push_cast
    linarith
  have hupd : ∀ β, Function.update o α m β ≤ n := by
    intro β
    rcases eq_or_ne β α with rfl | h
    · simpa using hmn
    · simpa [Function.update_of_ne h] using ho β
  have hUpdateEqBy : ∑ β, Function.update o α m β ≤ ∑ β, o β := by
    refine Finset.sum_le_sum fun β _ => ?_
    rcases eq_or_ne β α with rfl | h
    · simp
      omega
    · simp [Function.update_of_ne h]
  have hfin := ((basicAux_2 L hU _ _ _ _ _).2 hr').2.2.2.2.1 Sum.inl w Sum.inl_injective
    (fun β v => by simp [natDeg, Fintype.sum_sum_type, inlInr_4]) hbig (by omega) hupd
    (by omega)
  have hz : (Sum.elim z fun _ : Unit => 3 * L.x) ∘ Sum.inl = z := Sum.elim_comp_inl _ _
  have e1 : D + 0 - Y = D - Y := by ring
  have e2 : c + 2 + 2 + 1 + 1 + 1 = c + 7 := by omega
  rw [hz, e1, e2] at hfin
  exact hfin
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId)
/-- 化简后证明saMvP。 -/
private theorem arithAllDegreesForm_14 {𝒜 : Type} (Z : 𝒜 → sm16) : saMvP Z Z 0 := by
  simp [saMvP, ResGeo.eventProb]
/-- 逐点验证TopBotCond。 -/
private theorem rowGt_2 {A : SmMask} {n : ℕ} (K : RealDep A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (α : σ) :
    TopBotCond (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) (fun _ : Unit => K.row (IntMetricSpaceMulActionDepClass.int α))
      (fun _ : Unit => K.mvPIffEval σ α) := by
  refine ⟨⟨fun v v' => rfl, fun u => ⟨fun l => if l.1 = α then u l.2 else 0, ?_⟩⟩, fun _ v => ?_⟩
  · funext I
    simp
  · simp only [natDeg, RealDep.mvPIffEval, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
    simp
/-- 分情形证明所需的y存在。 -/
private theorem pderivEqEval3 (typCond_2 : TypCond_2) (lamAux_85 : SubmDecCond) (lamAux_84 : DepMatrixDepCond) {A : SmMask}
    {n : ℕ} {K : RealDep A n} (hK : K.Std) {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ]
    (Z : σ × K.C → sm16) (z : σ → ℝ) (elimAux_171 : LocMes Z (K.filterAux_4 z) 0)
    (hsize : ∀ α, K.CardAbs (IntMetricSpaceMulActionDepClass.int α) (z α)) (i : σ × Fin n) (t : ℝ≥0) :
    ∃ y, A.FamInter (⌈(t : ℝ) * K.ρ₁⌉₊ + 1)
        ((t : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.tiA 90 * K.lam * K.J)) y ∧
      K.S.EvalGtNcard (K.μ / (K.Q : ℝ) ^ 20) fun P =>
        K.S.MatrixCondZModCond P Z (K.mvPIffEval σ) (Pi.single i t) y ((t : ℝ) * K.tiA 90 + 2) (100 * K.π) := by
  obtain ⟨α, j⟩ := i
  have hV : LocMes (fun I => Z (α, I)) (fun I => z α + cardAux_18 K.x I) 0 :=
    Arithmetic.E.inrE.unfoldMeasure Z (K.filterAux_4 z) 0 elimAux_171 ⟨Prod.mk α, Prod.mk_right_injective α⟩
  obtain ⟨y₁, ⟨hfin, hlab, hD⟩, B, hB, hrep⟩ := hK.one (IntMetricSpaceMulActionDepClass.int α) (z α) j _ (hsize α) hV
  obtain ⟨y, hRangeEqBy_5, hHdist_2, hyDCore, hdist⟩ := A.suppLeDist hfin hlab.exComputableCase t
  refine ⟨y, ⟨hRangeEqBy_5, hHdist_2, hyDCore.trans (mul_le_mul_of_nonneg_left hD t.2)⟩, B, hB,
    fun P hP logHt8 => ?_⟩
  have hframe : MatrixCond_2 P (K.mvPIffEval σ) := ((lamAux_84 K).1 σ).frame P
  have h1 : K.S.MatrixCondZModCond P Z (fun _ : Unit => K.mvPIffEval σ α) (Pi.single ((), j) 1) y₁ (K.tiA 90)
      (100 * K.π) := by
    have := (lamAux_85 K.S P _ _ _ _ _ _ hP (hrep P hP logHt8)).carry Z
      (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) _ 1 0 hV.1 (arithAllDegreesForm_14 _) (rowGt_2 K α)
    rwa [one_smul, sub_zero] at this
  have h2 := (lamAux_85 K.S P _ _ _ _ _ _ hP h1).smul t
  have h3 := (lamAux_85 K.S P _ _ _ _ _ _ hP h2).opTgt y ((t : ℝ) * K.tiA 90 + 2) (100 * K.π)
    (by linarith) le_rfl
  refine ⟨hframe, fun E hE => ?_⟩
  have hsub := (typCond_2 K.S P (K.mvPIffEval σ) E hP hframe hE.1).sub (fun _ : Unit => α)
    (Pi.single (α, j) t) (t • Pi.single ((), j) 1) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ j' => by by_cases h : j' = j <;> simp [h])
    (fun x hx => by
      rw [Pi.single_apply, ite_eq_right_iff]
      rintro rfl
      exact (hx ⟨(), rfl⟩).elim)
  rw [hsub.2]
  exact h3.2 E hE
set_option maxRecDepth 4096 in
/-- 由多项式不等式推出乘积非负。 -/
private theorem smallBound {A : SmMask} {n : ℕ} {K : RealDep A n} (hN : K.LamLowDepData) {b : Bool} {z : ℝ}
    (h : K.CardAbs b z) : 0 ≤ z ∧ z ≤ 2 * K.J := by
  obtain ⟨hX1, hValueNonneg_30, hLogLeAbcStatement, hW, hW2Core, hx⟩ := hN.logDetEqMax
  have hJA := hN.valuePos_3
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 12) ≤ K.J / (K.Q : ℝ) ^ 0 := hN.powBoundAux_20 hJA.le (by norm_num)
  have relIndexAux_2 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self hJA.le (hN.oneLeLam 60)
  have hr : (0 : ℝ) ≤ K.r := Nat.cast_nonneg _
  rw [pow_zero, div_one] at h12
  cases b with
  | true =>
    have hz : z = K.realAux_2 := by simpa [RealDep.CardAbs] using h
    subst hz
    constructor <;> linarith
  | false =>
    obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ z = K.realAux_5 + i * K.L := by
      simpa [RealDep.CardAbs] using h
    have hL := hN.valuePos_8
    have hSMembership_4 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
    have hiL : (i : ℝ) * K.L ≤ K.J + K.L := by
      calc (i : ℝ) * K.L ≤ ((K.Q : ℝ) ^ 13 + 1) * K.L := mul_le_mul_of_nonneg_right hSMembership_4 hL.le
        _ = K.J + K.L := by rw [add_mul, hN.powEq_14, one_mul]
    have hL' : K.L ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left hJA.le (hN.powBd2 12) (hN.relLe (by norm_num))
    have hxr : 0 ≤ 2 * K.x * K.r := by positivity
    have hPowEqDivNonneg : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hJA.le (hN.powBd2 12).le
    constructor
    · nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hL.le]
    · linarith
/-- 整理多项式得K.affHt恒等式。 -/
private theorem affineHeightEqSum {A : SmMask} {n : ℕ} (K : RealDep A n) {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) :
    K.affHt z a = ∑ i : σ × Fin n, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1) := by
  simp only [RealDep.affHt, Ultralimits.eNNRealLeMetric, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by ring
set_option maxRecDepth 4096 in
/-- 由多项式不等式推出HeightTransferCond_7。 -/
theorem hsizeHcard_2 : HeightTransferCond_7 := by
  intro parAux_21 typCond_2 lamAux_85 hclosedAux lamAux_84 A n K hK σ _ _ _ Z z a elimAux_171 hsize hcard hsum
  have hN := hK.num
  choose y hobj hrep using fun i : σ × Fin n =>
    pderivEqEval3 typCond_2 lamAux_85 lamAux_84 hK Z z elimAux_171 hsize i (a i)
  set N : ℕ := Fintype.card (σ × Fin n) with hXEq_2
  set R : ℕ := K.Q ^ 29 * K.ρ₁ with hSubmCondEqMaxSubm
  have idealAbsNorm_17 : N ≤ K.Q ^ 16 := by
    rw [hXEq_2, Fintype.card_prod, Fintype.card_fin, pow_succ]
    exact Nat.mul_le_mul hcard hN.addBd6
  have hPowEq_183 : (N : ℝ) ≤ (K.Q : ℝ) ^ 16 := by exact_mod_cast idealAbsNorm_17
  have hSizeLePow : 1 ≤ K.ρ₁ := hN.cardGt2.2.1
  have hk : 1 ≤ K.k := (hN.oneLePow 122).trans hN.nodes.1
  have hLeMulOfPosLeftEq_2 : K.ρ₀ ≤ K.ρ := (Nat.le_mul_of_pos_left _ hk).trans hN.nodes.2.1
  have real33 : N * R ≤ K.ρ₀ := by
    calc N * R ≤ K.Q ^ 16 * R := Nat.mul_le_mul_right _ idealAbsNorm_17
      _ = K.Q ^ 45 * K.ρ₁ := by rw [hSubmCondEqMaxSubm]; ring
      _ ≤ K.ρ₀ := hN.cardGt2.1
  have ha : ∀ i, (a i : ℝ) ≤ (K.Q : ℝ) ^ 28 := fun i =>
    (Finset.single_le_sum (fun x _ => (a x).2) (Finset.mem_univ i)).trans hsum
  have hrange : ∀ i, ⌈(a i : ℝ) * K.ρ₁⌉₊ + 1 ≤ R := by
    intro i
    have hc : ⌈(a i : ℝ) * K.ρ₁⌉₊ ≤ K.Q ^ 28 * K.ρ₁ := by
      refine Nat.ceil_le.2 ?_
      push_cast
      exact mul_le_mul_of_nonneg_right (ha i) (Nat.cast_nonneg _)
    have h1 : 1 ≤ K.Q ^ 28 * K.ρ₁ := Nat.mul_le_mul (hN.oneLePow 28) hSizeLePow
    have hQ := hN.hLe_4
    have : K.Q ^ 29 * K.ρ₁ = K.Q * (K.Q ^ 28 * K.ρ₁) := by ring
    rw [hSubmCondEqMaxSubm, this]
    nlinarith
  have hJA := hN.valuePos_3
  have hL := hN.lamStrictBd
  set c : σ × Fin n → ℝ := fun i => ((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.tiA 90 * K.lam * K.J
    with hCEqAdd
  have hMulEq_73 : ∀ i, A.FamInter R ((a i : ℝ) * c i) (y i) := fun i =>
    ⟨(hobj i).1, (hobj i).2.1.mono (hrange i), (hobj i).2.2⟩
  have hSLeMul_2 : ∑ i, ((a i : ℝ) * c i + K.S.lamBinEnt) =
      K.affHt z a + (∑ i, (a i : ℝ)) * (K.tiA 90 * K.lam * K.J) + N * K.S.lamBinEnt := by
    rw [affineHeightEqSum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [hCEqAdd, mul_add]
    rfl
  have hmgCore : (N : ℝ) * K.S.lamBinEnt ≤ K.J := by
    calc (N : ℝ) * K.S.lamBinEnt ≤ N * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.lamBinEnt (Nat.cast_nonneg _)
      _ ≤ (K.Q : ℝ) ^ 60 * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right (hPowEq_183.trans (hN.relLe (by norm_num)))
            (div_nonneg hJA.le (hN.powBd2 60).le)
      _ = K.J := mul_div_cancel₀ _ (hN.powBd2 60).ne'
  have hs0 : 0 ≤ ∑ i, (a i : ℝ) := Finset.sum_nonneg fun i _ => (a i).2
  have hLamEqBy_18 : (∑ i, (a i : ℝ)) * (K.tiA 90 * K.lam * K.J) ≤ K.tiA 62 * K.lam * K.J := by
    calc (∑ i, (a i : ℝ)) * (K.tiA 90 * K.lam * K.J)
        ≤ (K.Q : ℝ) ^ 28 * (K.tiA 90 * K.lam * K.J) :=
          mul_le_mul_of_nonneg_right hsum (by have := hN.valPos4 90; positivity)
      _ = ((K.Q : ℝ) ^ 28 * K.tiA 90) * K.lam * K.J := by ring
      _ = K.tiA 62 * K.lam * K.J := by rw [hN.powEq_4 (by norm_num : 90 = 62 + 28)]
  have hLogEq_14 : 100 * K.tiA 62 ≤ K.tiA 60 := hN.mulBoundAux_6 (by norm_num)
  have hmarkedCore : (100 : ℝ) ≤ K.lam := by
    have := hN.powLeF (i := 0) (j := 60) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact this.trans hN.powBd15
  have hLeRflEq_3 : 1 ≤ K.tiA 60 := hN.oneBound_7 le_rfl
  have formalMultilinearSeries_3 : 100 * K.J ≤ K.tiA 60 * K.lam * K.J := by
    have : (100 : ℝ) ≤ K.tiA 60 * K.lam := by nlinarith
    exact mul_le_mul_of_nonneg_right this hJA.le
  have hDEqRange : ∑ i, ((a i : ℝ) * c i + K.S.lamBinEnt) ≤ K.affHt z a + K.tiA 60 * K.lam * K.J := by
    have h1 : 100 * (K.tiA 62 * K.lam * K.J) ≤ K.tiA 60 * K.lam * K.J := by
      have := mul_le_mul_of_nonneg_right hLogEq_14 (by positivity : 0 ≤ K.lam * K.J)
      linarith
    rw [hSLeMul_2]
    linarith
  have htermA : ∀ i : σ × Fin n, ((i.2 : ℕ) + 1) * K.S.κ * z i.1 ≤
      K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J) := by
    intro i
    have hj : ((i.2 : ℕ) : ℝ) + 1 ≤ K.Q := by
      have : (i.2 : ℕ) + 1 ≤ n := i.2.isLt
      exact (by exact_mod_cast this : ((i.2 : ℕ) : ℝ) + 1 ≤ n).trans hN.addBoundPowPosLe
    obtain ⟨hz0Aux, hz2⟩ := smallBound hN (hsize i.1)
    have hκ := K.S.hValueNonneg_3
    exact mul_le_mul (mul_le_mul hj hN.zilberHeights.2 hκ hN.starPos.le) hz2 hz0Aux (by positivity)
  have affineHeightFinsupp : K.affHt z a ≤ (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by
    rw [affineHeightEqSum]
    calc ∑ i, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1)
        ≤ ∑ i, (a i : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (htermA i) (a i).2
      _ = (∑ i, (a i : ℝ)) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by have := hN.starPos; positivity)
  have hPowBd73 : K.affHt z a + K.tiA 60 * K.lam * K.J ≤ K.D₁ := by
    have hOneEq_13 : K.tiA 60 ≤ K.lam := (hN.powLeLeOneInvPosLe (Nat.zero_le 60)).trans_eq RealDep.LamLowDepData.lamEq_3
    have hW : 0 ≤ K.lam ^ 2 * K.J := by positivity
    have pointsAux_17 : 100 * (K.Q : ℝ) ^ 29 ≤ (K.Q : ℝ) ^ 30 := hN.powLeF (by norm_num)
    have h1 := hN.oneLeLam 29
    have hQ : (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) =
        4 / 5 * (K.Q : ℝ) ^ 29 * (K.lam ^ 2 * K.J) := by ring
    have hE : K.tiA 60 * K.lam * K.J ≤ K.lam ^ 2 * K.J := by
      have := mul_le_mul_of_nonneg_right hOneEq_13 (by positivity : 0 ≤ K.lam * K.J)
      nlinarith
    have hc : 4 / 5 * (K.Q : ℝ) ^ 29 + 1 ≤ (K.Q : ℝ) ^ 30 := by linarith
    have := mul_le_mul_of_nonneg_right hc hW
    have hs := hN.cardGt2.2.2.1
    nlinarith
  have hByEq_95 : K.D₁ ≤ K.D₀ := by
    have hLeTransEq_24 : 0 ≤ K.D₁ := le_trans (by positivity) hN.cardGt2.2.2.1
    have hValueEqZero_15 : (1 : ℝ) ≤ K.k := by exact_mod_cast hk
    exact (le_mul_of_one_le_left hLeTransEq_24 hValueEqZero_15).trans hN.nodes.2.2.1
  have hMaxBound_2 : ∑ i, ((a i : ℝ) * c i + K.S.lamBinEnt) ≤ K.S.TrdegOverCondition := by
    have h1 : (1 : ℝ) ≤ (K.Q : ℝ) ^ 200 * K.ρ := by
      have := hN.oneLeLam 200
      have : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.matrixZModEqPow
      nlinarith
    have h2 : K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := le_mul_of_one_le_left hN.valuePos_12.le h1
    linarith [hN.low.2.1]
  have isLtAux_6 : N * R ≤ K.S.ratFuncSubmodule :=
    (real33.trans hLeMulOfPosLeftEq_2).trans ((Nat.le_mul_of_pos_left _ (hN.oneLePow 200)).trans hN.low.1)
  have hDepGtEq : K.S.EvalGtNcard (N * (K.μ / (K.Q : ℝ) ^ 20)) fun P => MatrixCond_2 P (K.mvPIffEval σ) ∧
      ∀ i, K.S.MatrixCondZModCond P Z (K.mvPIffEval σ) (Pi.single i (a i)) (y i) ((a i : ℝ) * K.tiA 90 + 2)
        (100 * K.π) := by
    have := (parAux_21 K.S).all Finset.univ (K.μ / (K.Q : ℝ) ^ 20) _ fun i _ => hrep i
    rw [Finset.card_univ] at this
    exact (parAux_21 K.S).mono this le_rfl fun P _ hP =>
      ⟨((lamAux_84 K).1 σ).frame P, fun i => hP i (Finset.mem_univ i)⟩
  obtain ⟨x, ⟨hSingle_5, hSingle_6, hxD⟩, hSingle_7⟩ := hclosedAux K.S Z (K.mvPIffEval σ) (fun i => Pi.single i (a i)) y R
    (fun i => (a i : ℝ) * c i) (fun i => (a i : ℝ) * K.tiA 90 + 2) (100 * K.π) _ hMulEq_73 isLtAux_6 hMaxBound_2 hDepGtEq
  have hsa : ∑ i, Pi.single i (a i) = a := Finset.univ_sum_single a
  simp only [hsa] at hSingle_7
  have hErrBd : ∑ i, ((a i : ℝ) * K.tiA 90 + 2 + K.S.algIndepEqZero) ≤ K.tiA 60 := by
    have hsplit : ∑ i, ((a i : ℝ) * K.tiA 90 + 2 + K.S.algIndepEqZero) =
        (∑ i, (a i : ℝ)) * K.tiA 90 + N * (2 + K.S.algIndepEqZero) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_mul, ← hXEq_2]
      ring
    rw [hsplit]
    have hs1 : (∑ i, (a i : ℝ)) * K.tiA 90 ≤ K.tiA 62 :=
      (mul_le_mul_of_nonneg_right hsum (hN.valPos4 90).le).trans_eq
        (hN.powEq_4 (by norm_num : 90 = 62 + 28))
    have hOneBound_25 : K.Q ^ 44 ≤ K.ρ₀ :=
      ((Nat.pow_le_pow_right (by linarith [hN.hLe_4]) (by norm_num : 44 ≤ 45)).trans
        (Nat.le_mul_of_pos_right _ hSizeLePow)).trans hN.cardGt2.1
    have hsq : (K.Q : ℝ) ^ 22 ≤ √(K.ρ₀ : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact_mod_cast hOneBound_25)
    have h6Aux := hN.cardGt2.2.2.2
    have hPowEq_130 : (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 22 := hN.relLe (by norm_num)
    have htrAux : 0 ≤ K.S.algIndepEqZero := Real.sqrt_nonneg _
    have hPowBound_4 : (N : ℝ) * (2 + K.S.algIndepEqZero) ≤ (K.Q : ℝ) ^ 16 * 3 :=
      mul_le_mul hPowEq_183 (by linarith [hN.oneBound_26]) (by positivity) (hN.powBd2 16).le
    have := hN.valPos4 62
    linarith
  have hByEq_2 : N * (K.μ / (K.Q : ℝ) ^ 20) + N * K.S.lamBinEntropy_2 ≤ K.μ := by
    have hμ := hN.valueNonneg_10
    have hAlgNeZero := hN.lamBinEntropy_2.1
    have h1 : (N : ℝ) * (K.μ / (K.Q : ℝ) ^ 20) ≤ K.μ / (K.Q : ℝ) ^ 4 :=
      (mul_le_mul_of_nonneg_right hPowEq_183 (div_nonneg hμ (hN.powBd2 20).le)).trans_eq
        (hN.powEq_15 K.μ (by norm_num : 20 = 4 + 16))
    have h2 : 100 * (K.μ / (K.Q : ℝ) ^ 4) ≤ K.μ / (K.Q : ℝ) ^ 0 := hN.powBoundAux_20 hμ (by norm_num)
    rw [pow_zero, div_one] at h2
    have h3 : (N : ℝ) * K.S.lamBinEntropy_2 ≤ (K.Q : ℝ) ^ 16 * K.S.lamBinEntropy_2 := mul_le_mul_of_nonneg_right hPowEq_183 hAlgNeZero
    have h4 : 100 * (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 20 := hN.powLeF (by norm_num)
    have h5 := hN.lamBinEntropy_2.2.1
    have h6Aux : 100 * ((K.Q : ℝ) ^ 16 * K.S.lamBinEntropy_2) ≤ (K.Q : ℝ) ^ 20 * K.S.lamBinEntropy_2 := by
      have := mul_le_mul_of_nonneg_right h4 hAlgNeZero
      linarith
    linarith
  obtain ⟨B, hB, hq⟩ := hSingle_7
  refine ⟨x, ⟨hSingle_5, hSingle_6.mono real33, hxD.trans (hDEqRange.trans hPowBd73)⟩,
    ⟨⟨hSingle_5, hSingle_6.mono (by rw [one_mul]; exact real33.trans hLeMulOfPosLeftEq_2), ?_⟩, B, ?_, fun P hP logHt8 => ?_⟩,
    hxD.trans hDEqRange⟩
  · rw [Nat.cast_one, one_mul]
    exact (hxD.trans (hDEqRange.trans hPowBd73)).trans hByEq_95
  · rw [Nat.cast_one, one_mul]
    exact hB.trans (mul_le_mul_of_nonneg_right hByEq_2 (zero_le_one.trans A.one_le_dim))
  · obtain ⟨hfr, hd⟩ := hq P hP logHt8
    refine ⟨hfr, fun E hE => (hd E ?_).trans hErrBd⟩
    simpa using hE
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M33004 -/
/- 把素数幂层的滤过规则扩充到维特向量。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFact_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {dep : ι → ℕ}
/-- 逐点定义matrixFinrankEq。 -/
def matrixFinrankEq (ξ : SubmZModCarrier W n) (E : G.mat2 dep → MSS → ZMod (p ^ n)) (y : ι → WittField p)
    (T : Finset (WCP.inrE dep)) : W.M.F :=
  ξ E (Matrix.of (G.rkE dep y fun α => Pi.single α 1)) (G.wt dep (eval3 T) 0)
end Arithmetic.AllDegreesForm.DyadSample.DepFact_2
end
end

/- P.M55909 -/
/- 把素数幂层的滤过规则扩充到维特向量。 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFact_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm RMA
/-- 要求所需的c存在。 -/
def PrimeSubfieldCond_29 : Prop := ∀ (p : ℕ) [Fact p.Prime] {m : ℕ} {Ω M : FMS.{0} (ResGeo.PFC p)} {κ : ℝ}
  (X : SFModules m Ω κ) {Φ : Ω.toSMS.Hom M.toSMS} (h : FMS.SubAppH Φ), p ≠ 2 →
    ∃ c : ℝ, ∀ᶠ D in atTop, ∃ u : PrStab (n := m + 1) (fun z => (X.finsuppEqAdd z).map h) D c,
      ∀ ξ, u.U ξ = ofFnUnits (fun z => (X.finsuppEqAdd z).map h) D ξ
/-- 要求所需的w存在。 -/
def PrimeNeZeroCond_77 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n)
  (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → MSS → ZMod (p ^ n)) (d : CardSubMemH ζ κ j E)
  (D c : ℕ) (u : ∀ β, PrStab (d.prod5 β) D c),
    ∃ w : SACell d.midMem D (Fintype.card σ * c), ∀ ξ, (w.U ξ).1 = univList fun β => ((u β).U (ξ β)).1
/-- 要求OrthonormalCond。 -/
def PrimeDepCond_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → WittField p), OrthonormalCond (Matrix.of (G.rkE dep y fun α : G.mat2 dep => Pi.single α (1 : WittField p)))
/-- 要求matrixFinrankEq恒等式。 -/
def PrimeNeZeroCond_78 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n)
  (ξ : SubmZModCarrier W n) (κ : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (y : ι → WittField p) (hj : ∀ β : WCP.inrE dep, β.1.2 < n), BaseSubmZModBotData ζ ξ κ → LocU (fun ω α => E α ω) →
    OrthonormalCond (Matrix.of (G.rkE dep y fun α : G.mat2 dep => Pi.single α (1 : WittField p))) →
    matrixFinrankEq ξ E y ∅ = 0 ∧ ∀ (β : WCP.inrE dep) (T : Finset (WCP.inrE dep)), β ∉ T →
      matrixFinrankEq ξ E y (insert β T) =
        (APF.RMA.box (ξ E (matrixAux_177 β (y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1)) (matrixFinrankEq ξ E y T))
/-- 要求LocSm2。 -/
def PrimeNeZeroCond_79 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n) (κ : ℝ)
  {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → MSS → ZMod (p ^ n)) (d : CardSubMemH ζ κ j E) (D : ℕ)
  (c : ℝ) (u : ∀ β, PrStab (d.prod5 β) D c) (ξ : WCP.Pt p σ (midCl p)) (t : σ → W.M.F) (cone : Finset σ → W.M.F)
  (ε : ℝ), cone ∅ = 0 → (∀ β T, β ∉ T → cone (insert β T) = (APF.RMA.box (t β) (cone T))) →
    (∀ β, LocSm2 ((u β).U (ξ β)).1 (d.prod5 β 0).up (t β) ε) →
    ∀ T, LocSm2 (univList fun β => ((u β).U (ξ β)).1) (fractionSr ζ j E 0 (eval3 T) 0) (cone T) (T.card * ε)
/-- 要求PrimeNeZeroCond_57。 -/
def ArithAllDegreesFormCond_84 : Prop :=
  PrimeSubfieldCond_29 → PrimeNeZeroCond_77 → PrimeDepCond_16 → PrimeNeZeroCond_78 → PrimeNeZeroCond_79 → PrimeNeZeroCond_57
end Arithmetic.AllDegreesForm.DyadSample.DepFact_2
end
end

/- P.M06977 -/
/- 把素数幂层的滤过规则扩充到维特向量。 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFact_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm RMA
open FMS SMS APF.ResGeo
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → MSS → ZMod (p ^ n)}
omit [Fintype σ] in
/-- 分情形证明eval3恒等式。 -/
private theorem insertEqSingle {β : σ} {T : Finset σ} (h : β ∉ T) : eval3 (insert β T) = Pi.single β 1 + eval3 T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [eval3, e, h]
  · simp [eval3, e]
/-- 改写后证明fractionSr恒等式。 -/
private theorem insertShift (d : CardSubMemH ζ κ j E) (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    fractionSr ζ j E z (eval3 (insert β T)) 0 = (APF.RMA.box ((d.prod5 β (z β)).up) (fractionSr ζ j E z (eval3 T) 0)) := by
  rw [← d.singleEqProd2, ← d.add143, insertEqSingle h, add_zero]
/-- 用归纳法证明fractionSr恒等式。 -/
private theorem indOnEmptyEq2 (d : CardSubMemH ζ κ j E) {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    fractionSr ζ j E z (eval3 T) 0 = fractionSr ζ j E z' (eval3 T) 0 := by
  induction T using Finset.induction_on with
  | empty => exact (d.evalEqU z fun _ => le_rfl).trans (d.evalEqU z' fun _ => le_rfl).symm
  | insert β T hβ ih =>
    rw [insertShift d z hβ, insertShift d z' hβ, h β (Finset.mem_insert_self β T),
      ih fun β' hβ' => h β' (Finset.mem_insert_of_mem hβ')]
/-- 由d.prod15推出d.prod5等条件同时成立。 -/
private theorem prodEq_115 (d : CardSubMemH ζ κ j E) (β β' : σ) (h : β ≠ β') (w w') :
    (d.prod5 β w).DifferentiableIcc (d.prod5 β' w').up ∧ (d.prod5 β w).DifferentiableIcc (d.prod5 β' w').degEv := d.prod15 h w w'
section Product
variable {d : CardSubMemH ζ κ j E} {D : ℕ} {c : ℝ} (u : ∀ β, PrStab (d.prod5 β) D c)
/-- 逐点定义overAux_22。 -/
private def overAux_22 (ξ : WCP.Pt p σ (midCl p)) : (mvMat W.M)ˣ :=
  valInvMulE (prodEq_115 d) (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)
/-- 由定义得overAux_22恒等式。 -/
private theorem overEq_7 (ξ : WCP.Pt p σ (midCl p)) :
    (overAux_22 u ξ).1 = univList fun β => ((u β).U (ξ β)).1 := rfl
/-- 由定义得overAux_22恒等式。 -/
private theorem overEq_9 (ξ : WCP.Pt p σ (midCl p)) :
    (overAux_22 u ξ)⁻¹.1 = univList fun β => ((u β).U (ξ β))⁻¹.1 := rfl
/-- 用外延性验证overAux_22为一。 -/
private theorem overEqOne_2 : overAux_22 u 0 = 1 :=
  Units.ext (by simp only [overEq_7, Pi.zero_apply, PrStab.U_zero]; exact one48)
/-- 改写后证明SAEndSupp。 -/
private theorem cellOverGt {f : σ → WittVector p (midCl p) → mvMat W.M} {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → mvMat W.M}
    (hf : ∀ β ξ, Over (d.prod5 β) (f β ξ)) (grA : ∀ β, IsLocalIdeal (d.prod5 β 0) D (f β) (co β)) :
    d.midMem.SAEndSupp D fun ξ => univList fun β => f β (ξ β) := fun k k' => by
  have cell := d.midMem.max11 d.cellIff2.hCellEqProd d.cellIff2.hCellEqProd2 D
  have pr : ∀ (k : σ → ℤ) β, Over (d.prod5 β) ((d.prod5 β 0).degMinpoly p D (k β)) := fun _ _ => .instMulIdCard 0 _
  obtain ⟨x, wt, val⟩ := prodMemSMon (fun β => (grA β).mulMemSMon (k' β) (k β)) Finset.univ.toList
  refine ⟨x, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [wt I hI, Finset.sum_map_toList, Finset.univ_sum_single]
  · rw [cell, cell, mul210 (prodEq_115 d) (pr k') fun β => hf β _,
      mul210 (prodEq_115 d) (fun β => (pr k' β).mul (hf β _)) (pr k)]
    exact val ξ
/-- 由stabProd推出Stab。 -/
private theorem stabOver_2 {S : W.M.Sub Unit} (h : ∀ β w, (d.prod5 β w).MsSetCell S)
    (ξ : WCP.Pt p σ (midCl p)) : Stab (overAux_22 u ξ).1 S :=
  stabProd (fun β => (u β).stab10 _ (h β)) _
/-- 由commute16推出Commute。 -/
private theorem commuteOver_2 (ξ : WCP.Pt p σ (midCl p)) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    Commute (overAux_22 u ξ).1 (d.midMem.e (morGt ⁻¹' F)) :=
  d.midMem.commute16 (msMorGt hF) (stabOver_2 u (fun β w => d.prodCell β w hF) ξ)
    (stabOver_2 u (fun β w => d.prodCell β w hF.compl) ξ)
/-- 改写后证明d.C.cell恒等式。 -/
private theorem cellEq_17 (ξ : WCP.Pt p σ (midCl p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).sub3 (overAux_22 u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  rw [d.cellIff2.hCellEqStep, ← d.single38 0]
  exact aEqB4 (stabOver_2 u (fun β' w => d.lam4 β' w 0 rfl a) ξ) (appEnd _ _).ge
variable (hc : 0 ≤ c)
include hc
/-- 分情形证明LocSm2。 -/
private theorem overCard_2 (ξ ε : WCP.Pt p σ (midCl p)) (β : σ) :
    LocSm2 ((overAux_22 u ε)⁻¹ * (overAux_22 u ξ)⁻¹ * overAux_22 u (ξ + ε)).1 (d.prod5 β 0).up (d.prod5 β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have inv : ∀ (ξ : WCP.Pt p σ (midCl p)) β, Over (d.prod5 β) ((u β).U (ξ β))⁻¹.1 :=
    fun ξ β => ((u β).over _).fderivE
  rw [Units.val_mul, Units.val_mul, overEq_9, overEq_9, overEq_7,
    mul210 (prodEq_115 d) (inv ε) (inv ξ),
    mul210 (prodEq_115 d) (fun β => (inv ε β).mul (inv ξ β)) fun β => (u β).over _, ← Finset.card_univ,
    ← Finset.length_toList]
  refine prodA3 (fun β' => ?_) _
  by_cases h : β' = β
  · subst h
    exact (sgSubIff.1 ((u β').castGtNe (ξ β') (ε β'))).1
  · have comapBd := fun a w => (d.prod15 h w 0).1 a
    refine (LocSm2.subZeroSubmSys fun a => ?_).mono (by positivity)
    exact (((u β').stab3 _ (comapBd a)).mul ((u β').stab3 _ (comapBd a))).mul ((u β').stab10 _ (comapBd a))
/-- 分情形证明LocSm2。 -/
private theorem offEqRight {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0) (off : ∀ β', β' ≠ β → z' β' = z β')
    (T : Finset σ) : LocSm2 ((u β).U (z' β)).1 (fractionSr ζ j E z (eval3 T) 0) (fractionSr ζ j E z' (eval3 T) 0) (c / (p : ℝ) ^ D) := by
  have sumSm2 : ∀ T : Finset σ, β ∉ T → LocSm2 ((u β).U (z' β)).1 (fractionSr ζ j E z (eval3 T) 0) (fractionSr ζ j E z' (eval3 T) 0) 0 :=
    fun T hT => by
    rw [indOnEmptyEq2 d (z := z') (z' := z) fun β' hβ' => off β' fun e => hT (e ▸ hβ')]
    exact .subZeroSubmSys fun a => (u β).stab10 _ fun w => d.lam4 β w z (ite_eq_right hT) a
  by_cases hβ : β ∈ T
  · rw [← Finset.insert_erase hβ, insertShift d z (T.notMem_erase β), insertShift d z' (T.notMem_erase β), h₀,
      Int.cast_zero]
    simpa only [add_zero] using (sgSubIff.1 ((u β).pt (z' β))).1.box (sumSm2 _ (T.notMem_erase β))
  · exact (sumSm2 T hβ).mono (by positivity)
/-- 用归纳法证明LocSm2。 -/
private theorem prodGt25 (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    LocSm2 (l.map fun β => ((u β).U (z β)).1).prod (fractionSr ζ j E 0 (eval3 T) 0)
      (fractionSr ζ j E (fun β => if β ∈ l then z β else 0) (eval3 T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil => simpa [Pi.zero_def] using LocSm2.subZeroSubmSys fun a => Stab.ackMem ((fractionSr ζ j E 0 (eval3 T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have step := offEqRight u hc (z := fun β => if β ∈ l then z β else 0)
      (z' := fun β' => if β' ∈ β :: l then z β' else 0) (ite_eq_right hβ) (fun β' h => by simp [h]) T
    rw [ite_eq_left List.mem_cons_self] at step
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (step.mul (ih hl)).mono (add_comm _ _).le
/-- 化简后证明LocSm2。 -/
private theorem overCard (z : σ → ℤ) (T : Finset σ) :
    LocSm2 (overAux_22 u (WCP.wittVec2 p (midCl p) z)).1 (fractionSr ζ j E 0 (eval3 T) 0)
      (fractionSr ζ j E z (eval3 T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have all := prodGt25 u hc z T Finset.univ.nodup_toList
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Finset.length_toList, Finset.card_univ] at all
  exact all
end Product
/-- 改写后证明PrimeNeZeroCond_77。 -/
theorem castNonnegConst : PrimeNeZeroCond_77 := by
  intro p _ _ W n ζ κ σ _ _ j E d D c u
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have const : ((Fintype.card σ * c : ℕ) : ℝ) / (p : ℝ) ^ D = Fintype.card σ * ((c : ℝ) / (p : ℝ) ^ D) := by
    rw [Nat.cast_mul, mul_div_assoc]
  refine ⟨{ U := overAux_22 u
            zero := overEqOne_2 u
            poly := cellOverGt (fun β => (u β).over) fun β => (u β).smE
            hGt_5 := cellOverGt (fun β ξ => ((u β).over ξ).fderivE) fun β => (u β).hGt_6
            measurableSetCommute := fun ξ _ => commuteOver_2 u ξ
            hCell3 := cellEq_17 u
            castGtNe := fun ξ ε β a => ?_
            pt := fun z T a => const ▸ overCard u hc z T a }, fun ξ => overEq_7 u ξ⟩
  rw [const]
  exact (congrArg _ (d.cellIff2.hCellEqProd β a)).trans_le
    ((overCard_2 u hc ξ ε β a).trans_eq (d.cellIff2.hCellEqProd β _).symm)
end Arithmetic.AllDegreesForm.DyadSample.DepFact_2
end
end

/- P.M04718 -/
/- 把素数幂层的滤过规则扩充到维特向量。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFact_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm RMA
namespace PrimeNeZeroCond_79
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → MSS → ZMod (p ^ n)}
omit [Fintype σ] in
/-- 分情形证明eval3恒等式。 -/
theorem insertEqSingle {β : σ} {T : Finset σ} (h : β ∉ T) : eval3 (insert β T) = Pi.single β 1 + eval3 T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [eval3, e, h]
  · simp [eval3, e]
omit [Fintype σ] in
/-- 用外延性验证eval3为零。 -/
theorem aevalEqEqZero_18 : eval3 (∅ : Finset σ) = 0 := by
  ext β : 1
  simp [eval3]
/-- 逐点验证fractionSr为零。 -/
theorem valueEqZero_1065 (d : CardSubMemH ζ κ j E) : fractionSr ζ j E 0 0 0 = 0 := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  have h := zeta.smul (smZMod57 0 E) 0 (smZMod56 n j 0 0) (d.smModGt8 0)
  have w : smZMod56 n j (0 : σ → ℝ≥0) 0 = 0 := funext fun q => by simp [smZMod56]
  simp only [zero_smul, RMA.valEqZero3] at h
  change ζ (smZMod57 0 E) (smZMod56 n j 0 0) = 0
  rw [w]
  exact h
/-- 改写后证明fractionSr恒等式。 -/
theorem insert4 (d : CardSubMemH ζ κ j E) {β : σ} {T : Finset σ} (h : β ∉ T) :
    fractionSr ζ j E 0 (eval3 (insert β T)) 0 = (APF.RMA.box ((d.prod5 β 0).up) (fractionSr ζ j E 0 (eval3 T) 0)) := by
  have single := d.singleEqProd2 0 β
  simp only [Pi.zero_apply, Int.cast_zero] at single
  rw [← single, ← d.add143, insertEqSingle h, add_zero]
/-- 改写后证明LocSm2。 -/
theorem subZeroLeTop {K : Type} [Field K] {M : FMS.{0} K} (φ : mvMat M) : LocSm2 φ 0 0 0 := fun a => by
  rw [sub_zero, L2F.stepEqBot]
  split_ifs
  · exact le_top
  · exact (SMS.Sub.subEqBot5 φ).le
/-- 改写后证明LocSm2。 -/
theorem commuteEqOrNeGt (d : CardSubMemH ζ κ j E) {D : ℕ} {c : ℝ} (u : ∀ β, PrStab (d.prod5 β) D c)
    (ξ : WCP.Pt p σ (midCl p)) (β : σ) {y : W.M.F} {ε : ℝ}
    (h : LocSm2 ((u β).U (ξ β)).1 (d.prod5 β 0).up y ε) :
    LocSm2 (univList fun β => ((u β).U (ξ β)).1) (d.prod5 β 0).up y ε := by
  set f : σ → mvMat W.M := fun β => ((u β).U (ξ β)).1
  have mvPNeEval : ∀ a b, Commute (f a) (f b) := fun a b => by
    rcases eq_or_ne a b with rfl | ne
    · exact Commute.refl _
    · exact ((u a).over (ξ a)).commute6 (d.prod15 ne) ((u b).over (ξ b))
  have mem : β ∈ (Finset.univ : Finset σ).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  have nd := Finset.nodup_toList (Finset.univ : Finset σ)
  have split : univList f = f β * ((Finset.univ.toList.erase β).map f).prod := by
    rw [univList, ← List.prod_cons, ← List.map_cons]
    exact ((List.perm_cons_erase mem).map f).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun a b => mvPNeEval a b))
  have adjLeSm : ∀ a, ResGeo.Stab ((Finset.univ.toList.erase β).map f).prod ((d.prod5 β 0).up.step a) := fun a =>
    List.prod_induction (fun φ => ResGeo.Stab φ _) (fun _ _ h h' => h.mul h') (ResGeo.Stab.ackMem _) fun x hx => by
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hx
      have ne : β' ≠ β := (nd.mem_erase_iff.1 hβ').1
      exact (u β').stab10 (ξ β') fun z => (d.prod15 ne z 0).1 a
  rw [split]
  simpa using h.mul (LocSm2.subZeroSubmSys adjLeSm)
end PrimeNeZeroCond_79
open PrimeNeZeroCond_79 in
/-- 用归纳法证明PrimeNeZeroCond_79。 -/
theorem coneShift : PrimeNeZeroCond_79 := by
  intro p _ _ W n ζ κ σ _ _ j E d D c u ξ t cone ε coneShift_2 coneShift_3 shift T
  induction T using Finset.induction_on with
  | empty =>
    rw [aevalEqEqZero_18, valueEqZero_1065 d, coneShift_2, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact subZeroLeTop _
  | insert β T hβ ih =>
    rw [insert4 d hβ, coneShift_3 β T hβ, Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul]
    exact ((commuteEqOrNeGt d u ξ β (shift β)).box ih).mono (add_comm _ _).le
end Arithmetic.AllDegreesForm.DyadSample.DepFact_2
end
end

/- P.M36519 -/
/- 把素数幂层的滤过规则扩充到维特向量。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFact_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm RMA
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
/-- 按条件分段定义matrixDep_17。 -/
private def matrixDep_17 (n : ℕ) (β : WCP.inrE dep) : G.mat2 dep × Fin n → ℝ≥0 := fun q =>
  if q.1 = (β, false) ∧ (q.2 : ℕ) = β.1.2 then 1 else 0
/-- 逐点验证G.wt为零。 -/
private theorem depAux_108 (n : ℕ) :
    G.wt dep (n := n) (eval3 (∅ : Finset (WCP.inrE dep))) 0 = 0 := by
  funext q
  simp [G.wt, eval3]
/-- 分情形证明G.wt恒等式。 -/
private theorem depAux_101 (n : ℕ) {β : WCP.inrE dep} {T : Finset (WCP.inrE dep)}
    (hβ : β ∉ T) : G.wt dep (n := n) (eval3 (insert β T)) 0 = matrixDep_17 n β + G.wt dep (eval3 T) 0 := by
  funext q
  rcases q with ⟨⟨γ, b⟩, k⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.wt, eval3, matrixDep_17, hβ, G.InrD.matDep]
  · cases b <;> simp [G.wt, eval3, matrixDep_17, hγ, G.InrD.matDep]
/-- 分情形证明Matrix.of恒等式。 -/
private theorem matrixEq_1202 {p : ℕ} [Fact p.Prime] (y : ι → WittField p) (β : WCP.inrE dep) :
    (Matrix.of (G.rkE dep y fun α : G.mat2 dep => Pi.single α (1 : WittField p))).submatrix
      (fun _ : Unit => (β, false)) id = matrixAux_177 β (y β.1.1) := by
  ext _ x
  rcases x with ⟨γ, b⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.rkE, matrixAux_177, G.InrD.submatId]
  · cases b <;> simp [G.rkE, matrixAux_177, G.InrD.submatId, hγ]
/-- 逐点验证Unit恒等式。 -/
private theorem matrixDepEqSingle (n : ℕ) (β : WCP.inrE dep) (hβ : β.1.2 < n) :
    (fun q : Unit × Fin n => matrixDep_17 n β ((β, false), q.2)) = Pi.single ((), ⟨β.1.2, hβ⟩) 1 := by
  funext ⟨⟨⟩, k⟩
  simp [matrixDep_17, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]
/-- 逐步推得PrimeNeZeroCond_78。 -/
theorem depCone : PrimeNeZeroCond_78 := by
  intro p _ _ W n ζ ξ κ ι _ _ dep E y hj matNeZero hE hw
  have cone : ∀ T, matrixFinrankEq ξ E y T =
      ξ E (Matrix.of (G.rkE dep y fun α : G.mat2 dep => Pi.single α (1 : WittField p))) (G.wt dep (eval3 T) 0) := fun _ => rfl
  refine ⟨?_, fun β T hβ => ?_⟩
  · rw [cone, depAux_108]
    calc _ = ξ E _ ((0 : ℝ≥0) • (0 : G.mat2 dep × Fin n → ℝ≥0)) := by rw [zero_smul]
      _ = 0 := by rw [matNeZero.smul E _ 0 0 hE hw, RMA.valEqZero3]
  · rw [cone, cone, depAux_101 n hβ, matNeZero.add E _ _ _ hE hw]
    congr 1
    let i : Unit ↪ G.mat2 dep := ⟨fun _ => (β, false), fun _ _ _ => rfl⟩
    rw [matNeZero.sub E _ i _ hE hw]
    · rw [← matrixEq_1202 y β, ← matrixDepEqSingle n β (hj β)]
      rfl
    · rintro ⟨γ, k⟩ hγ
      rw [matrixDep_17]
      split_ifs with h
      · exact absurd ⟨(), h.1.symm⟩ hγ
      · rfl
end Arithmetic.AllDegreesForm.DyadSample.DepFact_2
end
end

/- P.M63359 -/
/- 把素数幂层的滤过规则扩充到维特向量。 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFact_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm RMA
/-- 沿滤子验证该结论。 -/
theorem depElimInr_2 : ArithAllDegreesFormCond_84 := by
  intro depAux_137 submZMod_29 hClosedBallCons hRootAux_3 submZModDep p _ _ W n ζ ξ κ l ι _ _ dep E s hp hDepPos_3 hC hE
  have hj : ∀ β : WCP.inrE dep, fIff dep β < n := fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1)
  obtain ⟨b, hb⟩ := hC.action (fIff dep) hj E hE
  let d : CardSubMemH ζ κ (fIff dep) E := ⟨hC.exact, hj, hE, b⟩
  choose c₁ hc₁ using fun β : WCP.inrE dep => depAux_137 p (b.X β) (b.logAbs β) hp
  let domDeg : (ι → WittField p) → ι → WittField p := fun y i => (WittVector.frobenius)^[dep i - 1] (y i)
  choose c₂ hc₂ using fun q : WCP.inrE dep × s => hb q.1 (domDeg q.2.1 q.1.1.1)
  obtain ⟨C, sizes6⟩ := (Set.finite_range (Sum.elim c₁ c₂)).bddAbove
  have hK₁ : ∀ β, c₁ β ≤ ⌈C⌉₊ := fun β => (sizes6 ⟨Sum.inl β, rfl⟩).trans (Nat.le_ceil C)
  have hK₂ : ∀ q, c₂ q ≤ ⌈C⌉₊ := fun q => (sizes6 ⟨Sum.inr q, rfl⟩).trans (Nat.le_ceil C)
  refine ⟨d, Fintype.card (WCP.inrE dep) * ⌈C⌉₊, ?_⟩
  filter_upwards [eventually_all.2 hc₁, eventually_all.2 hc₂] with D hPowBd73 hPowBd75
  choose u hu using hPowBd73
  let u' : ∀ β, PrStab (d.prod5 β) D (⌈C⌉₊ : ℕ) := fun β => (u β).mono (hK₁ β)
  obtain ⟨w, hw⟩ := submZMod_29 p W n ζ κ (fIff dep) E d D ⌈C⌉₊ u'
  refine ⟨w, fun y hy x hx T a => ?_⟩
  have hsplit := hRootAux_3 p W n ζ ξ κ dep E (domDeg y) hj hC.matNeZero hE (hClosedBallCons p dep (domDeg y))
  have hpD : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have ht : ∀ β, LocSm2 ((u' β).U (x β)).1 (d.prod5 β 0).up
      (ξ E (matrixAux_177 β (domDeg y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1)) ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) := by
    intro β
    have hn := (sgSubIff.1 (hPowBd75 ⟨β, y, hy⟩ (x β) (hx β))).1
    rw [← hu β (x β)] at hn
    exact hn.mono (div_le_div_of_nonneg_right (hK₂ _) hpD.le)
  have algMap147 := submZModDep p W n ζ κ (fIff dep) E d D _ u' x _ (matrixFinrankEq ξ E (domDeg y)) _ hsplit.1 hsplit.2 ht T
  have hcard : (T.card : ℝ) * ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) ≤
      ((Fintype.card (WCP.inrE dep) * ⌈C⌉₊ : ℕ) : ℝ) / (p : ℝ) ^ D := by
    rw [Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ T)) (by positivity)
  have key := algMap147.mono hcard a
  rw [hw x]
  simp only [subAux_29, mul_one]
  exact key
end Arithmetic.AllDegreesForm.DyadSample.DepFact_2
end
end

/- P.M16313 -/
/- 把素数幂层的滤过规则扩充到维特向量。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFact_2
open APF APF.PPM Arithmetic.AllDegreesForm
namespace PrimeDepCond_16
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
/-- 改写后证明系数恒等式。 -/
theorem singleMatrix_3 [DecidableEq ι] (a l : G.mat2 dep) :
    ((Pi.single a (1 : WittField p) : G.mat2 dep → WittField p) l).coeff 0 = (Pi.single a (1 : ResGeo.PFC p) : G.mat2 dep → _) l := by
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp [WittVector.one_coeff_zero, WittVector.zero_coeff]
/-- 按条件分段定义mvPDvdEval。 -/
def mvPDvdEval (c : ι → ResGeo.PFC p) : (G.mat2 dep → ResGeo.PFC p) →ₗ[ResGeo.PFC p] (G.mat2 dep → ResGeo.PFC p) where
  toFun x α := x α + if α.2 then c α.1.submatId * x (α.1, false) else 0
  map_add' x x' := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring
  map_smul' a x := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring
/-- 逐点验证LinearMap.ker恒等式。 -/
theorem linearMapKer_8 (c : ι → ResGeo.PFC p) : LinearMap.ker (mvPDvdEval (dep := dep) c) = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun x h => ?_
  have hf : ∀ β, x (β, false) = 0 := fun β => by simpa [mvPDvdEval] using congrFun h (β, false)
  funext ⟨β, b⟩
  cases b
  · exact hf β
  · simpa [mvPDvdEval, hf] using congrFun h (β, true)
end PrimeDepCond_16
open PrimeDepCond_16 in
/-- 逐点验证PrimeDepCond_16。 -/
theorem depKey_2 : PrimeDepCond_16 := by
  intro p _ ι _ _ dep y
  have key : (fun α l => (Matrix.of (G.rkE dep y fun α : G.mat2 dep => Pi.single α (1 : WittField p)) α l).coeff 0) =
      PrimeDepCond_16.mvPDvdEval (dep := dep) (fun i => (y i).coeff 0) ∘ Pi.basisFun (ResGeo.PFC p) (G.mat2 dep) := by
    funext α l
    rcases α with ⟨β, _ | _⟩ <;>
      simp only [Matrix.of_apply, G.rkE, Pi.add_apply, Pi.smul_apply, smul_eq_mul, WittVector.add_coeff_zero,
        WittVector.mul_coeff_zero, singleMatrix_3] <;>
      rcases l with ⟨γ, _ | _⟩ <;> simp [PrimeDepCond_16.mvPDvdEval, Pi.single_apply] <;> split_ifs <;> simp_all
  have h := (Pi.basisFun (ResGeo.PFC p) (G.mat2 dep)).linearIndependent.map'
    (PrimeDepCond_16.mvPDvdEval (dep := dep) fun i => (y i).coeff 0) (linearMapKer_8 _)
  rw [← key] at h
  exact h
end Arithmetic.AllDegreesForm.DyadSample.DepFact_2
end
end

/- P.M09936 -/
/- 把素数幂层的滤过规则扩充到维特向量。 -/
section
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFact_2
open APF APF.PPM APF.ResGeo RMA
variable {p : ℕ} [Fact p.Prime] {Ω M : FMS.{0} (PFC p)}
/-- 由定义得所需的u存在。 -/
private theorem existsHomogUnits {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → MatMod Ω) (hL : ∀ z, (L z).degEv = (L 0).degEv)
    {Φ : Ω.toSMS.Hom M.toSMS} (h : FMS.SubAppH Φ)
    (castGtNe : ∀ ξ ε, SuccH (sgSub ((ofFnUnits L D ε)⁻¹ * (ofFnUnits L D ξ)⁻¹ * ofFnUnits L D (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, SuccH (sgSub (ofFnUnits L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    ∃ u : PrStab (fun z => (L z).map h) D c, ∀ ξ, u.U ξ = ofFnUnits (fun z => (L z).map h) D ξ := by
  obtain ⟨co, optionEquivLeftCoeff, g, g', mvPNeEval, adjLeSm⟩ := exCommuteStab (fun z => (L z).map h) D fun z => congrArg (isHomA h) (hL z)
  refine ⟨⟨ofFnUnits _ D, one35 _ D, co, optionEquivLeftCoeff, g, g', mvPNeEval, adjLeSm, fun ξ ε => ?_, fun z => ?_⟩, fun _ => rfl⟩
  · have := (isHomIff h).2 (castGtNe ξ ε)
    have inv : ∀ η, Units.map (appIdSub Φ).toMonoidHom (ofFnUnits L D η)⁻¹ = (ofFnUnits (fun z => (L z).map h) D η)⁻¹ :=
      fun η => (map_inv _ _).trans (congrArg _ (unitsE L D h η))
    rwa [isHomEqSgSub, (Units.map _).map_mul, (Units.map _).map_mul, inv, inv, unitsE L D h] at this
  · have := (isHomIff h).2 (pt z)
    rwa [isHomEqSgSub, unitsE L D h] at this
/-- 借助单调性证明PrimeSubfieldCond_29。 -/
theorem maxFilterUpwards : PrimeSubfieldCond_29 := by
  intro p _ m Ω M κ X Φ h hp
  obtain ⟨c₁, castGtNe⟩ := X.wittSF3 hp
  obtain ⟨c₂, pt⟩ := X.neZeroNeZero hp
  refine ⟨max c₁ c₂, ?_⟩
  filter_upwards [castGtNe, pt] with D castGtNe pt
  refine existsHomogUnits X.finsuppEqAdd (fun z => (X.stabEq2 z).trans (X.stabEq2 0).symm) h (fun ξ ε => ?_) fun z => ?_
  · exact (castGtNe (ξ, ε)).mono (by gcongr; exact le_max_left _ _)
  · exact (pt z).mono (by gcongr; exact le_max_right _ _)
end Arithmetic.AllDegreesForm.DyadSample.DepFact_2
end
end

/- P.M74065 -/
/- 把素数幂层的滤过规则扩充到维特向量。 -/
section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFact_2
/-- 由h₁推出PrimeNeZeroCond_57。 -/
theorem arithAllDegreesForm_55 (h : ArithAllDegreesFormCond_84) (h₁ : PrimeSubfieldCond_29) (h₂ : PrimeNeZeroCond_77) (h₃ : PrimeDepCond_16)
    (h₄ : PrimeNeZeroCond_78) (h₅ : PrimeNeZeroCond_79) : Arithmetic.AllDegreesForm.PrimeNeZeroCond_57 :=
  h h₁ h₂ h₃ h₄ h₅
end Arithmetic.AllDegreesForm.DyadSample.DepFact_2
end

/- P.M79757 -/
/- 把素数幂层的滤过规则扩充到维特向量。 -/
section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFact_2
/-- 由depElimInr_2推出PrimeNeZeroCond_57。 -/
theorem arithAllDegreesForm_49 : Arithmetic.AllDegreesForm.PrimeNeZeroCond_57 :=
  arithAllDegreesForm_55 depElimInr_2 maxFilterUpwards castNonnegConst depKey_2 depCone coneShift
end Arithmetic.AllDegreesForm.DyadSample.DepFact_2
end

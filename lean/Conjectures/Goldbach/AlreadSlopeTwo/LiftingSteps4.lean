import Conjectures.Goldbach.AlreadSlopeTwo.ImageDefectEstimates4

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

/-! 从相依矩阵的一层提升到下一层，核对移位和坐标扩张所需的界。 -/

section -- P.M45384
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
namespace DepPrimesCond_3
/-- 改写后证明 Q ^ 21 ≤ √2 ^ j。 -/ theorem powBoundAux_442 {Q : ℝ} {j : ℕ} (hQ : 0 ≤ Q) (h : Q ^ 42 ≤ 2 ^ j) :
    Q ^ 21 ≤ √2 ^ j := by
  have e : (√2 ^ j) ^ 2 = 2 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h' : (Q ^ 21) ^ 2 ≤ (√2 ^ j) ^ 2 := by
    rw [e, ← pow_mul]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h'
end DepPrimesCond_3
set_option maxRecDepth 8192 in
open DepPrimesCond_3 in
/-- 清除分母后证明条件 DepCondCond_4。 -/ theorem depUnfold : DepCondCond_4 := by
  intro finishAux_2 finishAux_7 arithmeticCond liouvilleAux_15 liouvilleAux_11 liouvilleAux_16 A n ι _ _ K dep τ
    hN hS R q m hG
  unfold LamMatrixCond_2
  intro y e separableAux_20 he mainAux_3
  have hML : LowMidMonoBotData K := arithmeticCond K hN
  obtain ⟨psumAux, -, -⟩ := liouvilleAux_15 K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := psumAux
  have withTopAux_4 : K.S.SubmodFinrankBoundCond_3 R.I₀ R.I (g • y) (2 * (radius y.negShift + e)) e ((K.Q : ℝ) ^ 10 * K.μ + 1) := finishAux_2 K.S R.F R.I₀ R.I g y e (10 * K.π) _ 1 mainAux_3
      (liouvilleAux_11 K dep τ hN hS R q m g hoff)
  obtain ⟨hd1Aux, hd2Impl, hD3EqAdd⟩ := hN.depth
  have hFinrankEqFinrankPos : (K.Q : ℝ) ^ 42 ≤ 2 ^ K.j₀ := by exact_mod_cast hd1Aux
  have hAevalNeRightNeZeroOfMul : (2 : ℝ) ^ K.j₀ ≤ 2 * (K.Q : ℝ) ^ 42 := by exact_mod_cast hd2Impl
  have hNormEqMulLeMulOfNonnegRight : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hD3EqAdd
  have hs : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := powBoundAux_442 hN.starPos.le hFinrankEqFinrankPos
  have hs0 : 0 < √2 ^ K.j₀ := (hN.powBd2 21).trans_le hs
  have hZAux := hML.mv g y separableAux_20.1
  have hMain_2 : K.SubmodSubmodCondCond (g • y) := hZAux.2.2.2.2 separableAux_20
  have hY : 0 ≤ radius y.negShift := valNN _
  have hδ : 0 ≤ 2 * (radius y.negShift + e) := by positivity
  have isLtAux_6 : 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.S.ratFuncSubmodule := by
    have h2 : 2 * K.Q ^ 42 ≤ K.Q ^ 43 :=
      calc 2 * K.Q ^ 42 ≤ K.Q * K.Q ^ 42 := Nat.mul_le_mul_right _ (by have := hN.hLe_4; omega)
        _ = K.Q ^ 43 := by ring
    calc 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 43 * (K.Q ^ 10 * K.ρ) := Nat.mul_le_mul_right _ (hd2Impl.trans h2)
      _ = K.Q ^ 53 * K.ρ := by ring
      _ ≤ K.Q ^ 200 * K.ρ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hN.hLe_4; omega) (by norm_num))
      _ ≤ K.S.ratFuncSubmodule := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.matrixZModEqPow
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := le_mul_of_one_le_left hN.valuePos_12.le (one_le_mul_of_one_le_of_one_le (hN.oneLeLam 10) hρ)
  have hmgAux : K.S.lamBinEnt ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := ((hN.lamBinEnt.trans (div_le_self hN.valuePos_3.le (hN.oneLeLam 60))).trans hN.low.2.2.1).trans hX
  have hLeTransEq_16 : 0 ≤ K.S.lamBinEnt := by
    have := K.S.bGt.nonneg
    unfold SubRead.lamBinEnt
    positivity
  have hMaxBound_2 : (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.lamBinEnt) ≤ K.S.TrdegOverCondition := by
    have hClBallMem : 0 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := hN.valuePos_12.le.trans hX
    have h4 : 4 * (K.Q : ℝ) ^ 42 ≤ (K.Q : ℝ) ^ 190 := le_trans (by linarith [hN.powBd2 42]) (hN.powLeF (i := 42) (j := 190) (by norm_num))
    calc (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.lamBinEnt)
        ≤ (2 * (K.Q : ℝ) ^ 42) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) := mul_le_mul hAevalNeRightNeZeroOfMul (by linarith) (by linarith) (by positivity)
      _ = (4 * (K.Q : ℝ) ^ 42) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 190 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := mul_le_mul_of_nonneg_right h4 hClBallMem
      _ = (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.TrdegOverCondition := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + ((K.j₀ : ℝ) + 1) * K.S.lamBinEntropy_2 < K.S.card := by
    apply hN.xLtCard
    have e1 : (K.Q : ℝ) ^ 10 + 1 + ((K.Q : ℝ) ^ 2 + 1) ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.powLeF (i := 2) (j := 10) (by norm_num)
      have a2 := hN.powLeF (i := 10) (j := 60) (by norm_num)
      have a3 := hN.oneLeLam 2
      linarith
    have e2 : ((K.j₀ : ℝ) + 1) * K.S.lamBinEntropy_2 ≤ ((K.Q : ℝ) ^ 2 + 1) * K.μ := mul_le_mul (by linarith) hN.leMulOfOneLeLeftMulLeMulOfNonnegLe hN.lamBinEntropy_2.1 (by positivity)
    have e3A := mul_le_mul_of_nonneg_right e1 hN.valueNonneg_10
    linarith [hN.oneBound_22]
  have ha0 : 0 ≤ K.erA 11 * K.J := mul_nonneg (hN.valPos4 11).le hN.valuePos_3.le
  have ha1Aux : 0 ≤ (K.Q : ℝ) ^ 10 * K.lam * K.J := mul_nonneg (mul_nonneg (hN.powBd2 10).le hN.lamStrictBd.le) hN.valuePos_3.le
  have ha' : 0 ≤ K.erA 60 * K.J := mul_nonneg (hN.valPos4 60).le hN.valuePos_3.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.valuePos_3.le (hN.powBd2 60).le
  have main := finishAux_7 K.S R.I₀ R.I _ _ _ _ _ _ R.side.1 (fun l => R.side.2.2 l)
    (liouvilleAux_16 K dep τ hN hS R q m hG) ha0 ha1Aux ha' hμ
    K.j₀ (g • y) (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) (2 * (radius y.negShift + e)) e _
    hMain_2 isLtAux_6 hMaxBound_2 withTopAux_4 hδ he hcard
  simp only [hZAux.2.1] at main
  have hvol : (A.natNeEval2 q).intE (R.mvPEqEval q m) = 0 := ((A.natNeEval2 q).intgIdL ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have hIntegralEqEq_2 : (A.natNeEval2 q).intE (g • R.mvPEqEval q m) = 0 := (A.intE3 q g _).1.trans hvol
  have cofNorm : A.logAux_2 q (g • R.mvPEqEval q m) (g • y) = A.logAux_2 q (R.mvPEqEval q m) y := (K.S.bGt.twist.inv q g (R.mvPEqEval q m)).2 y separableAux_20.1
  have hT2Aux := (K.S.bGt.twist.evalBd q (g • R.mvPEqEval q m) (R.mvPEqEval q m) hIntegralEqEq_2 hvol).2.1 (g • y)
  rw [hZAux.2.1, cofNorm] at hT2Aux
  have diffExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hLogLeL : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.logDetEqMax.1])
  have hLe : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.erA 11 * K.J := by
    have h1 := RealDep.LamLowDepData.mulEqAdd_2 (K := K) 0
    have h2 := hN.powEq_4 (a := 2) (i := 11) (j := 13) rfl
    rw [RealDep.LamLowDepData.lamEq_3] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.erA 13) * K.J := by rw [h1]; ring
      _ = 2 * K.erA 11 * K.J := by rw [h2]
  have homMove : Real.log (q : ℕ) * (radius y.negShift * dist (g • R.mvPEqEval q m) (R.mvPEqEval q m)) ≤ 2 * K.erA 11 * K.J * radius y.negShift :=
    calc Real.log (q : ℕ) * (radius y.negShift * dist (g • R.mvPEqEval q m) (R.mvPEqEval q m))
        ≤ Real.log (q : ℕ) * (radius y.negShift * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) diffExp
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * radius y.negShift := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * radius y.negShift := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLogLeL
            (mul_nonneg (by positivity) hN.lamStrictBd.le)) hY
      _ = 2 * K.erA 11 * K.J * radius y.negShift := by rw [hLe]
  have s1 : -A.logAux_2 q (R.mvPEqEval q m) y ≤ -A.logAux_2 q (R.mvPEqEval q m) (g • y) + 2 * K.erA 11 * K.J * radius y.negShift := by
    have := (abs_le.1 hT2Aux).1
    linarith
  set P := (K.Q : ℝ) ^ 10 * K.lam * K.J with hP
  set s := √2 ^ K.j₀ with hs_defImpl
  have hJY : 0 ≤ K.J * radius y.negShift := mul_nonneg hN.valuePos_3.le hY
  have c0 : P / s ≤ K.erA 11 * K.J :=
    calc P / s ≤ P / (K.Q : ℝ) ^ 21 := div_le_div_of_nonneg_left ha1Aux (hN.powBd2 21) hs
      _ = K.erA 11 * K.J := by
          rw [hP, RealDep.LamLowDepData.lamEq_4]
          field_simp
  have c1 : (K.j₀ : ℝ) * (K.erA 60 * K.J) * radius y.negShift ≤ K.erA 11 * K.J * radius y.negShift := by
    have g1 : (K.j₀ : ℝ) * K.erA 60 ≤ K.erA 11 :=
      calc (K.j₀ : ℝ) * K.erA 60 ≤ (K.Q : ℝ) ^ 2 * K.erA 60 := mul_le_mul_of_nonneg_right hNormEqMulLeMulOfNonnegRight (hN.valPos4 60).le
        _ = K.erA 58 := hN.powEq_4 rfl
        _ ≤ K.erA 11 := hN.powLeLeOneInvPosLe (by norm_num)
    calc (K.j₀ : ℝ) * (K.erA 60 * K.J) * radius y.negShift = ((K.j₀ : ℝ) * K.erA 60) * (K.J * radius y.negShift) := by
          ring
      _ ≤ K.erA 11 * (K.J * radius y.negShift) := mul_le_mul_of_nonneg_right g1 hJY
      _ = K.erA 11 * K.J * radius y.negShift := by ring
  have c2 : P * (2 * (2 * (radius y.negShift + e)) / s + 2 * (e + K.S.algIndepEqZero)) = 4 * (P / s) * radius y.negShift + (4 * (P / s) + 2 * P) * e + 2 * (P * K.S.algIndepEqZero) := by ring
  have c3A : 4 * (P / s) * radius y.negShift ≤ 4 * (K.erA 11 * K.J) * radius y.negShift := mul_le_mul_of_nonneg_right (by linarith) hY
  have hMulEqBy_57 : K.erA 11 * K.J ≤ P := by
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
  have ofNat2 : P * K.S.algIndepEqZero ≤ K.erA 50 * K.J :=
    calc P * K.S.algIndepEqZero ≤ P * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hN.tr.1 ha1Aux
      _ = K.erA 50 * K.J := by
          rw [hP, RealDep.LamLowDepData.lamEq_4]
          field_simp
  have dvdRflAlg : 8 * (K.erA 11 * K.J) * radius y.negShift ≤ K.erA 10 * K.J * radius y.negShift := by
    apply mul_le_mul_of_nonneg_right _ hY
    have := mul_le_mul_of_nonneg_right (hN.mulBoundAux_6 (i := 10) (j := 11) (by norm_num)) hN.valuePos_3.le
    linarith [ha0]
  have dvdRflMk : 2 * (K.erA 50 * K.J) + K.J / (K.Q : ℝ) ^ 60 ≤ K.erA 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.erA 60 * K.J := by
      rw [RealDep.LamLowDepData.lamEq_4, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.valuePos_3.le hN.lamBound_3)
        (hN.powBd2 60).le
    have f2 : K.erA 50 * K.J ≤ K.erA 41 * K.J := mul_le_mul_of_nonneg_right (hN.powLeLeOneInvPosLe (by norm_num)) hN.valuePos_3.le
    have f3A : K.erA 60 * K.J ≤ K.erA 41 * K.J := mul_le_mul_of_nonneg_right (hN.powLeLeOneInvPosLe (by norm_num)) hN.valuePos_3.le
    have f4 : 100 * (K.erA 41 * K.J) ≤ K.erA 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.mulBoundAux_6 (by norm_num)) hN.valuePos_3.le
    have f5 : 0 ≤ K.erA 41 * K.J := mul_nonneg (hN.valPos4 41).le hN.valuePos_3.le
    linarith
  rw [c2] at main
  linarith [main, s1, c1, c3A, ofNatH, ofNat2, dvdRflAlg, dvdRflMk]
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M68215
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits APF.ResGeo
open Arithmetic.E (sm16 LocMes saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId)
namespace SubmodSubgroupEquivCond_2
/-- 求出 valLtOne S (inlInr_5 a a) 0 的等价表达式。 -/ private theorem inlInrEqMul {A : SmMask} {n : ℕ} (S : SubRead A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) : valLtOne S (inlInr_5 a a) 0 = √2 * valLtOne S a 0 := by
  unfold valLtOne singleLe
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, inlInr_5, cardEqT]
  ring
/-- 化简后得到 saMvP Z Z 0。 -/ private theorem arithmeticAllDegreesForm_14 {τ : Type} [Fintype τ] (Z : τ → sm16) : saMvP Z Z 0 := by
  simp [saMvP, ResGeo.eventProb]
/-- 逐点验证 MatrixCond_2 P (inlInr_4 w w')。 -/ private theorem matrixCond_42 {A : SmMask} {𝒜 𝒜' σ σ' : Type} (P : A.PrA) (w : σ → 𝒜 → A.psIdl)
    (w' : σ' → 𝒜' → A.psIdl) (hw : MatrixCond_2 P w) (hw' : MatrixCond_2 P w') : MatrixCond_2 P (inlInr_4 w w') := by
  unfold MatrixCond_2 IsFrame at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (ResGeo.PFC (P.1 : ℕ))
    (ResGeo.PFC (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, inlInr_4]
/-- 求出 (fun α => inlElim w α ∘ Sum.inr) 的等价表达式。 -/ private theorem inlElimEqInlInr {R 𝒮 𝒜 σ : Type} [Zero R] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    (fun α => inlElim w α ∘ Sum.inr) = inlInr_4 (fun α => w α ∘ Sum.inr) (fun α => w α ∘ Sum.inr) := by
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> rfl
/-- 改写后证明矩阵的等式。 -/ private theorem matrixCondGtInlElim {A : SmMask} {𝒮 𝒜 σ : Type} (P : A.PrA) (w : σ → 𝒮 ⊕ 𝒜 → A.psIdl)
    (h : MatrixCond_2 P fun α => w α ∘ Sum.inr) : MatrixCond_2 P fun α => inlElim w α ∘ Sum.inr := by
  rw [inlElimEqInlInr]
  exact matrixCond_42 P _ _ h h
/-- 证明 MatrixCond_2 P (inlElim w)。 -/ private theorem matrixCondInlElim {A : SmMask} {𝒮 𝒜 σ : Type} (P : A.PrA) (w : σ → 𝒮 ⊕ 𝒜 → A.psIdl)
    (h : MatrixCond_2 P fun α => w α ∘ Sum.inr) : MatrixCond_2 P (inlElim w) := by
  have h2 := matrixCondGtInlElim P w h
  unfold MatrixCond_2 IsFrame at h2 ⊢
  exact LinearIndependent.of_comp
    (LinearMap.funLeft (ResGeo.PFC (P.1 : ℕ)) (ResGeo.PFC (P.1 : ℕ)) (Sum.inr : 𝒜 ⊕ 𝒜 → 𝒮 ⊕ 𝒜 ⊕ 𝒜)) h2
/-- 逐点验证TopBotCond的等式。 -/ private theorem elimGt_14 {R 𝒮 𝒜 σ : Type} [CommRing R] [Fintype 𝒮] [Fintype 𝒜] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    TopBotCond (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inl α))))
      w (inlElim w ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => ?_, fun u => ⟨Sum.elim (fun s => u (.inl s)) (Sum.elim (fun α => u (.inr α)) 0), ?_⟩⟩, fun α v => ?_⟩
  · funext l; rcases l with l | l <;> rfl
  · funext l; rcases l with l | l <;> rfl
  · simp [natDeg, Fintype.sum_sum_type, inlElim]
/-- 逐点验证TopBotCond的等式。 -/ private theorem elimGt_28 {R 𝒮 𝒜 σ : Type} [CommRing R] [Fintype 𝒮] [Fintype 𝒜] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    TopBotCond (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
      w (inlElim w ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => ?_, fun u => ⟨Sum.elim (fun s => u (.inl s)) (Sum.elim 0 (fun α => u (.inr α))), ?_⟩⟩, fun α v => ?_⟩
  · funext l; rcases l with l | l <;> rfl
  · funext l; rcases l with l | l <;> rfl
  · simp [natDeg, Fintype.sum_sum_type, inlElim]
end SubmodSubgroupEquivCond_2
/-- 逐点验证条件 HeightTransferDepCondCond_6。 -/ theorem transferArith : HeightTransferDepCondCond_6 := by
  intro finishAux transfer finishAux_4 finishAux_3 arithmeticCond A n K hK 𝒮 𝒜 σ _ _ _ _ _ _ Z₀ Z z₀ z I₀ I w a y e i c
    hZImpl hIooEq dependsOnAux_13 submodSize_26 hLinearIndependentGt hy hc
  obtain ⟨hSubmodCondEq, hrep⟩ := hy
  obtain ⟨hComp, -, -, -, -, -, -, uXYAux, hArith_4, -, -, hHCompArith, -⟩ := Arithmetic.E.arithmeticElimInr
  obtain ⟨V, I'', hIAux_2, hV⟩ := uXYAux (I₀ ∪ I) z
  have hDepPos_3 : ∀ β, DependsOn (Sum.elim Z₀ Z β) ((I₀ ∪ I : Finset MAI) : Set MAI) := by
    rintro (s | α)
    · exact (dependsOnAux_13 s).mono (Finset.coe_subset.2 Finset.subset_union_left)
    · exact (submodSize_26 α).mono (Finset.coe_subset.2 Finset.subset_union_right)
  have elimAux_171 : LocMes (Sum.elim Z₀ (Sum.elim Z V)) (Sum.elim z₀ (Sum.elim z z)) 0 := by
    have h := hArith_4 (Sum.elim Z₀ Z) (Sum.elim z₀ z) 0 0 V (fun _ _ => 0) z (fun _ => 0) (I₀ ∪ I) I''
      hV hIAux_2 (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _)) hDepPos_3 hZImpl (fun _ => le_rfl)
      (by simp [eventProb])
    have h2 : LocMes (Sum.elim (Sum.elim Z₀ Z) V) (Sum.elim (Sum.elim z₀ z) z) 0 := by simpa using h
    have h3 := hComp _ _ _ h2 (Equiv.sumAssoc 𝒮 𝒜 𝒜).symm.toEmbedding
    convert h3 using 1 <;> funext x <;> rcases x with s | α | α <;> first | rfl | simp [Equiv.sumAssoc]
  have hZc : LocMes Z z 0 := hComp _ _ _ hZImpl Function.Embedding.inr
  obtain ⟨g, hEval4, hoff⟩ := hHCompArith Z V (I ∪ I'') 0
    (fun α => (submodSize_26 α).mono (Finset.coe_subset.2 Finset.subset_union_left))
    (fun α => (hV.1 α).mono (Finset.coe_subset.2 Finset.subset_union_right))
    (by rw [hV.2]; exact hZc.2)
  have hComapEq_6 : Disjoint I₀ (I ∪ I'') := Finset.disjoint_union_right.2 ⟨hIooEq, hIAux_2.mono_left Finset.subset_union_left⟩
  have edgeAux_6 : DifferentiableIcc I₀ g := ResGeo.Renaming.zId2 hEval4 hComapEq_6.symm (ResGeo.ExpDep.dependsSz I₀)
  have hk0Aux : ∀ s, moveVar g (Z₀ s) = Z₀ s := fun s => ResGeo.Renaming.zId2 hEval4 hComapEq_6.symm (dependsOnAux_13 s)
  have hDependsOnEqBy_5 : ∀ α, DependsOn (Sum.elim Z V α) ((I ∪ I'' : Finset MAI) : Set MAI) := by
    rintro (α | α)
    · exact (submodSize_26 α).mono (Finset.coe_subset.2 Finset.subset_union_left)
    · exact (hV.1 α).mono (Finset.coe_subset.2 Finset.subset_union_right)
  have existsMatrixPts : ∀ {τ : Type} [Fintype τ] (X : τ → sm16), submodAux_21 1 X = X := fun X => funext fun _ => ResGeo.ILeSqLe.locEqZ2 _
  have hQ : c ≤ K.Q ^ 200 := by
    have relIndexAux_2 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num)
    omega
  have bGt := arithmeticCond K hK
  have hSubmodCondEqBGt : K.SubmodCond_8 c (g • y) := (bGt.mv g y hSubmodCondEq.1).2.2.1 c hSubmodCondEq
  have ht := transfer K.S y (g • y) (bGt.low c y hSubmodCondEq hQ) (bGt.low c (g • y) hSubmodCondEqBGt hQ)
  refine ⟨g, V, I ∪ I'', edgeAux_6, hComapEq_6, hDependsOnEqBy_5, fun P => SubmodSubgroupEquivCond_2.matrixCondGtInlElim P w (hLinearIndependentGt P), elimAux_171, ⟨?_, ?_⟩,
    SubmodSubgroupEquivCond_2.inlInrEqMul K.S a⟩
  · have h := bGt.box c c y (g • y) hSubmodCondEq hSubmodCondEqBGt (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (finishAux K.S).mono ((finishAux K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.leMulOfOneLeLeftMulLeMulOfNonnegLe, hK.valueNonneg_10]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hF := SubmodSubgroupEquivCond_2.matrixCondInlElim P w (hLinearIndependentGt P)
      have mk := finishAux_3 K.S P (Sum.elim Z₀ Z) w a y e (i * K.π) hP hR
      have hl : K.S.MatrixCondZModCond P (Sum.elim Z₀ (Sum.elim Z V)) (inlElim w ∘ Sum.inl) a y e (i * K.π) := by
        have happ : eNNRealId (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inl α))))
            (Sum.elim Z₀ (Sum.elim Z V)) = Sum.elim Z₀ Z := by
          funext β ω; rcases β with s | α <;> rfl
        have := mk.carry (Sum.elim Z₀ (Sum.elim Z V)) _ _ 1 0 hZImpl.1
          (by rw [existsMatrixPts, happ]; exact SubmodSubgroupEquivCond_2.arithmeticAllDegreesForm_14 _) (SubmodSubgroupEquivCond_2.elimGt_14 w)
        simpa only [one_smul, sub_zero] using this
      have hr : K.S.MatrixCondZModCond P (Sum.elim Z₀ (Sum.elim Z V)) (inlElim w ∘ Sum.inr) a (g • y) e (i * K.π) := by
        have hoff' : saMvP (submodAux_21 g (Sum.elim Z₀ Z))
            (eNNRealId (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
              (Sum.elim Z₀ (Sum.elim Z V))) 0 := by
          have htRank : (fun ω => ∃ β, submodAux_21 g (Sum.elim Z₀ Z) β ω ≠ eNNRealId (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
                (Sum.elim Z₀ (Sum.elim Z V)) β ω) = fun ω => ∃ α, submodAux_21 g Z α ω ≠ V α ω := by
            funext ω
            apply propext
            constructor
            · rintro ⟨s | α, h⟩
              · exact (h (congrFun (hk0Aux s) ω)).elim
              · exact ⟨α, h⟩
            · rintro ⟨α, h⟩
              exact ⟨.inr α, h⟩
          unfold saMvP
          rw [htRank]
          exact hoff
        have := mk.carry (Sum.elim Z₀ (Sum.elim Z V)) _ _ g 0 hZImpl.1 hoff' (SubmodSubgroupEquivCond_2.elimGt_28 w)
        simpa only [sub_zero] using this
      have hL : K.S.MatrixCondZModCond P (Sum.elim Z₀ (Sum.elim Z V)) (inlElim w)
          (inlInr_5 a (0 : σ × Fin n → ℝ≥0)) y e (i * K.π) := by
        refine ⟨hF, fun E hE => ?_⟩
        rw [((finishAux_4 K.S P (inlElim w) E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
          (fun _ _ => rfl) ?_).2]
        · exact hl.2 E hE
        · rintro ⟨α | α, j⟩ hx
          · exact absurd ⟨α, rfl⟩ hx
          · rfl
      have hR' : K.S.MatrixCondZModCond P (Sum.elim Z₀ (Sum.elim Z V)) (inlElim w)
          (inlInr_5 (0 : σ × Fin n → ℝ≥0) a) (g • y) e (i * K.π) := by
        refine ⟨hF, fun E hE => ?_⟩
        rw [((finishAux_4 K.S P (inlElim w) E hP hF hE.1).sub Sum.inr _ a Sum.inr_injective
          (fun _ _ => rfl) ?_).2]
        · exact hr.2 E hE
        · rintro ⟨α | α, j⟩ hx
          · rfl
          · exact absurd ⟨α, rfl⟩ hx
      have hsum := (finishAux_3 K.S P _ _ _ y e (i * K.π) hP hL).box _ (g • y) e K.S.algIndepEqZero hR' hd
      have hw : inlInr_5 a (0 : σ × Fin n → ℝ≥0) + inlInr_5 0 a = inlInr_5 a a := by
        funext x
        rcases x with ⟨α | α, j⟩ <;> simp [inlInr_5]
      rw [hw] at hsum
      exact (finishAux_3 K.S P _ _ _ _ _ _ hP hsum).opTgt _ _ _
        (by rw [dist_self]; linarith [hK.oneBound_26]) le_rfl
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M67124
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (dep3)
open Arithmetic.G (InrD mat2)
namespace DepStdCond
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxRecDepth 8192 in
/-- 用线性估计证明 K.realAux_2 + K.S.real18 ≤ K.L。 -/ theorem addBound_196 {K : RealDep A n} (hK : K.LamLowDepData) : K.realAux_2 + K.S.real18 ≤ K.L := by
  have h1 := hK.logDetEqMax.2.2.1
  have h2 := hK.powBoundAux_20 hK.valuePos_3.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.valuePos_3.le (hK.powBd2 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith
set_option maxRecDepth 8192 in
/-- 用线性估计证明 2 * K.realAux_2 ≤ K.L。 -/ theorem mulBoundAux_128 {K : RealDep A n} (hK : K.LamLowDepData) : 2 * K.realAux_2 ≤ K.L := by
  have h1 := hK.logDetEqMax.2.2.1
  have h2 := hK.powBoundAux_20 hK.valuePos_3.le (show 13 < 60 by norm_num)
  have h3 := hK.logDetEqMax.2.1
  have h4 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.valuePos_3.le (hK.powBd2 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith
/-- 证明 K.L ≤ K.J。 -/ theorem divLeSelfValuePosLe {K : RealDep A n} (hK : K.LamLowDepData) : K.L ≤ K.J :=
  div_le_self hK.valuePos_3.le (hK.oneLeLam 13)
/-- 借助整数运算证明 K.S.SmH (((K.Q ^ c : ℕ) : ℝ≥0) • y)。 -/ theorem lowEq_8 {K : RealDep A n} (hK : K.LamLowDepData) (matE5 : LowMidMonoBotData K) {c : ℕ} (y : A.M.F)
    (hy : K.SubmodCond_8 (K.Q ^ 43) y) (hc : c ≤ 100) : K.S.SmH (((K.Q ^ c : ℕ) : ℝ≥0) • y) := by
  refine matE5.low _ _ (matE5.smul (K.Q ^ c) _ y hy) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by have := hK.hLe_4; omega) (by omega)
/-- 分情况证明对数的比较关系。 -/ theorem logBound_235 (liouvilleAux_17 : StdLogCond) {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    (hK : K.LamLowDepData) (matE5 : MonoAndAllPData K.S) (pderivGt : RangeInclusionDepDepData K dep τ) (R : DepSmDep K dep τ) (x : DepMatrixCarrier K dep) :
    K.S.EvalGtNcard K.μ fun P => (x.2 : ℕ) + 1 ≤ top K τ (G.InrD.submatId x.1) → ∀ m : ℕ, m * Real.log (P.1 : ℕ) + logLeRk2 K dep τ (zGtSub K dep τ x.1 x.2) + K.realAux_2 ≤
        logLeRk2 K dep τ (zGtSub K dep τ x.1 ((x.2 : ℕ) + 1)) → m * Real.log (P.1 : ℕ) ≤ K.J → SgSm (X := A.X P.1) R.Z ((A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • R.yp))
        (updateTopUpdate (updateTop (zGtSub K dep τ x.1 ((x.2 : ℕ) + 1)) (zGtSub K dep τ x.1 x.2)
          (((P.1 : ℕ) : ℤ) ^ m)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.erA 59) := by
  -- 按条件 hx 是否成立分支。
  by_cases hx : (x.2 : ℕ) + 1 ≤ top K τ (G.InrD.submatId x.1)
  · have hi0Aux := Nat.le_of_succ_le hx
    have hNeA : zGtSub K dep τ x.1 ((x.2 : ℕ) + 1) ≠ zGtSub K dep τ x.1 x.2 := by
      intro h
      have := (pderivGt.inlInjEqEq _ _ _ _ hx hi0Aux h).2
      omega
    have hMatBd : logLeRk2 K dep τ (zGtSub K dep τ x.1 x.2) + 2 * K.realAux_2 ≤ logLeRk2 K dep τ (zGtSub K dep τ x.1 ((x.2 : ℕ) + 1)) := by
      rw [pderivGt.hDepEqAdd _ _ hi0Aux, pderivGt.hDepEqAdd _ _ hx]
      have := mulBoundAux_128 hK
      push_cast
      linarith
    have e1 : (fun j => depAux_5 K dep τ (zGtSub K dep τ x.1 ((x.2 : ℕ) + 1), j)) = dep3 (G.InrD.matDep x.1) ((x.2 : ℕ) + 1) := funext fun j => pderivGt.hDepEq_2 _ _ j hx
    have e0 : (fun j => depAux_5 K dep τ (zGtSub K dep τ x.1 x.2, j)) = dep3 (G.InrD.matDep x.1) x.2 := funext fun j => pderivGt.hDepEq_2 _ _ j (Nat.le_of_succ_le hx)
    have hint : SubMem (fun j => depAux_5 K dep τ (zGtSub K dep τ x.1 ((x.2 : ℕ) + 1), j))
        (fun j => depAux_5 K dep τ (zGtSub K dep τ x.1 x.2, j)) := by
      rw [e1, e0]
      exact pderivGt.lamBound_6 x.1 x.2
    exact matE5.mono (liouvilleAux_17 K hK R.Z (logLeRk2 K dep τ) _ _ (depAux_5 K dep τ) R.yp R.hElimGt
      (fun δ => (pderivGt.size δ).2) pderivGt.card.1 hNeA (pderivGt.kind.1 _ _ hx) hMatBd R.toPDet.1 R.toPDet.2 hint) le_rfl
      fun P _ h _ => h
  · exact matE5.mono (matE5.of_forall (q := fun _ => True) fun _ _ => trivial) hK.valueNonneg_10
      fun _ _ _ h => absurd h hx
end DepStdCond
set_option maxRecDepth 8192 in
open DepStdCond in
/-- 逐步推得条件 HeightTransferDepCondCond。 -/ theorem varArithDep_2 : HeightTransferDepCondCond := by
  intro finishAux transfer liouvilleAux arithmeticCond liouvilleAux_17 A n ι _ _ K dep τ hN hS R rkBd7 M hFinrankBoundBound hM hMb
  have matE5 := finishAux K.S
  have pderivGt := liouvilleAux K dep τ hN hS
  have mk := arithmeticCond K hN
  have hμ := hN.valueNonneg_10
  have hAlgNeZero := hN.lamBinEntropy_2.1
  have hMemFilterDistinct := hN.leMulOfOneLeLeftMulLeMulOfNonnegLe
  have stepsA := matE5.all (Finset.univ : Finset (DepMatrixCarrier K dep)) K.μ _
    fun x _ => logBound_235 liouvilleAux_17 hN matE5 pderivGt R x
  have hMatrixEqEq_2 := matE5.all (Finset.range K.j₀) (K.S.lamBinEntropy_2 + K.S.lamBinEntropy_2)
    (fun l P => A.B.scalarIm P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧ A.B.scalarIm P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η)
    fun l hl => by
      have hU := (R.exMatDiagonal.2.2 l (Finset.mem_range.1 hl).le).1
      have hSm20 := (mk.mv (R.h l) (R.U l) hU.1).2.2.1 _ hU
      have hQ : 0 < K.Q := by have := hN.hLe_4; omega
      have hU' := mk.low _ _ hU (Nat.pow_le_pow_right hQ (by norm_num))
      have hLowEq_7 := mk.low _ _ hSm20 (Nat.pow_le_pow_right hQ (by norm_num))
      exact matE5.and
        (matE5.mono (transfer K.S _ _ (lowEq_8 hN mk _ hU le_rfl) hLowEq_7).2.2 le_rfl
          fun _ _ h => h.1)
        (matE5.mono (transfer K.S _ _ (lowEq_8 hN mk _ hSm20 le_rfl) hU').2.2 le_rfl
          fun _ _ h => h.1)
  have hy₀ : K.S.SmH (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    have h0 := (R.exMatDiagonal.2.2 0 (Nat.zero_le _)).1
    rw [R.exMatDiagonal.1] at h0
    exact lowEq_8 hN mk _ h0 (by norm_num)
  have argumentAux_3 := matE5.all rkBd7.toFinset K.S.lamBinEntropy_2
    (fun ω P => A.B.scalarIm P.1 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => matE5.mono (transfer K.S _ _ hy₀
      (mk.low 1 _ (R.depAux_16 ω).1 (hN.oneLePow 200))).2.2 le_rfl fun _ _ h => h.1
  have hLevelEq := matE5.depth M (K.Q * K.J) hM hMb
  have frobFp := matE5.and (matE5.and (matE5.and stepsA hMatrixEqEq_2) argumentAux_3) hLevelEq
  have hPowEqBy_17 := hN.powBd2 15
  have hU : ((Finset.univ : Finset (DepMatrixCarrier K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast pderivGt.card.2.1
  have hQ1Aux : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.relLe (show 1 ≤ 15 by norm_num)
  have hQ2Aux : 2 * (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 15 := le_trans (by linarith [hN.powBd2 2]) (hN.powLeF (show 2 < 15 by norm_num))
  have hC : (rkBd7.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 := le_trans (by exact_mod_cast (List.toFinset_card_le rkBd7).trans hFinrankBoundBound) hQ1Aux
  have hR : ((Finset.range K.j₀).card : ℝ) ≤ (K.Q : ℝ) ^ 2 := by
    rw [Finset.card_range]; exact_mod_cast hN.depth.2.2
  have realAux_73 : (K.Q : ℝ) * K.J ≤ K.μ := (mul_le_mul_of_nonneg_right (by simpa using hN.relLe (show 1 ≤ 20 by norm_num))
      hN.valuePos_3.le).trans hN.powBoundAux_83
  have t1 := mul_le_mul_of_nonneg_right hU hμ
  have t2 := mul_le_mul hC hMemFilterDistinct hAlgNeZero hPowEqBy_17.le
  have t3A : ((Finset.range K.j₀).card : ℝ) * (K.S.lamBinEntropy_2 + K.S.lamBinEntropy_2) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc ((Finset.range K.j₀).card : ℝ) * (K.S.lamBinEntropy_2 + K.S.lamBinEntropy_2)
        ≤ (K.Q : ℝ) ^ 2 * (K.μ + K.μ) := mul_le_mul hR (by linarith) (by linarith) (hN.powBd2 2).le
      _ = 2 * (K.Q : ℝ) ^ 2 * K.μ := by ring
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_le_mul_of_nonneg_right hQ2Aux hμ
  have univPiFinset : 2 * ((K.Q : ℝ) * K.J) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc 2 * ((K.Q : ℝ) * K.J) ≤ 2 * K.μ := by linarith
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_le_mul_of_nonneg_right (le_trans (by linarith [hN.leTransOnePosLe]) hQ1Aux) hμ
  have hmarkedImpl := mul_le_mul_of_nonneg_right (hN.powLeF (show 15 < 60 by norm_num)) hμ
  obtain ⟨P, hP, ⟨⟨hPs, hSubringGtMvPoly⟩, hPc⟩, hNatDegreeLeN⟩ := matE5.cardAux_4 frobFp (hN.xLtCard (by nlinarith))
  have hlq : Real.log (P.1 : ℕ) ≤ K.S.real18 := (K.S.hP P hP).2
  have hLqNonneg : 0 < Real.log (P.1 : ℕ) := Real.log_pos (by exact_mod_cast P.1.2.one_lt)
  have hIntermediateFieldMembership := addBound_196 hN
  have fieldRangeAux_3 := divLeSelfValuePosLe hN
  have hzJ := hN.logDetEqMax.2.2.1
  have hzs := hN.logDetEqMax.1
  have hpos : 0 ≤ (K.L - K.realAux_2) / Real.log (P.1 : ℕ) := div_nonneg (by linarith) hLqNonneg.le
  have hhi : (⌊(K.L - K.realAux_2) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) ≤ K.L - K.realAux_2 := (le_div_iff₀ hLqNonneg).1 (Nat.floor_le hpos)
  have hlo : K.L - K.realAux_2 < ((⌊(K.L - K.realAux_2) / Real.log (P.1 : ℕ)⌋₊ : ℝ) + 1) * Real.log (P.1 : ℕ) := (div_lt_iff₀ hLqNonneg).1 (Nat.lt_floor_add_one _)
  have hmpos : 0 < ⌊(K.L - K.realAux_2) / Real.log (P.1 : ℕ)⌋₊ := Nat.floor_pos.2 ((one_le_div hLqNonneg).2 (by linarith))
  refine ⟨P.1, ⌊(K.L - K.realAux_2) / Real.log (P.1 : ℕ)⌋₊, ⟨(hN.subA P hP).2, hmpos, by linarith, hhi, fun β i hi => ?_, fun l hl => hSubringGtMvPoly l (Finset.mem_range.2 hl)⟩, hNatDegreeLeN,
    fun ω hω => hPc ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (pderivGt.top_mem (G.InrD.submatId β)).2.2.1)
  have hMatBd : (⌊(K.L - K.realAux_2) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) + logLeRk2 K dep τ (zGtSub K dep τ β i) + K.realAux_2 ≤ logLeRk2 K dep τ (zGtSub K dep τ β (i + 1)) := by
    rw [pderivGt.hDepEqAdd β i (Nat.le_of_succ_le hi), pderivGt.hDepEqAdd β (i + 1) hi]
    push_cast
    linarith
  exact hPs ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ hMatBd (by linarith)
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M57309
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 用线性估计证明 (2 : ℝ) ≤ L.U。 -/ private theorem hmarkedLe (h : L.FieldEqSubmatrixCond) : (2 : ℝ) ≤ L.U := by
  have hmarkedImpl : (100 : ℝ) ≤ L.U := by exact_mod_cast h.arithmeticAllDegreesFormLe.1
  linarith
/-- 逐步推得 (2 : ℝ) ≤ (L.U : ℝ) ^ k。 -/ private theorem powBoundAux_917 (h : L.FieldEqSubmatrixCond) {k : ℕ} (hk : 0 < k) : (2 : ℝ) ≤ (L.U : ℝ) ^ k :=
  (hmarkedLe h).trans (le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (hmarkedLe h)) hk.ne')
/-- 逐步推得 (1 : ℝ) ≤ (L.U : ℝ) ^ k。 -/ private theorem oneLeLam (h : L.FieldEqSubmatrixCond) (k : ℕ) : (1 : ℝ) ≤ (L.U : ℝ) ^ k :=
  one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (hmarkedLe h))
/-- 逐步推得 (1 : ℝ) ≤ L.S.lam。 -/ private theorem lamBound_3 (h : L.FieldEqSubmatrixCond) : (1 : ℝ) ≤ L.S.lam := (oneLeLam h 30).trans h.lam.1
/-- 逐步推得 L.J 非负。 -/ private theorem valueNonneg_113 (h : L.FieldEqSubmatrixCond) : 0 ≤ L.J := by
  have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg _).trans h.size.2.2.2
  exact (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by linarith [h.size.2.2.1])).trans h.size.1
/-- 证明 L.h 非负。 -/ private theorem valueNonneg_58 (h : L.FieldEqSubmatrixCond) : 0 ≤ L.h :=
  div_nonneg (mul_nonneg (sq_nonneg _) (valueNonneg_113 h)) (pow_nonneg (Nat.cast_nonneg _) _)
/-- 证明 L.top 非负。 -/ private theorem topNonneg_2 (h : L.FieldEqSubmatrixCond) : 0 ≤ L.top :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (valueNonneg_113 h)
/-- 逐步推得 (c : ℝ) * L.h ≤ L.top。 -/ private theorem mulLeTop_7 (h : L.FieldEqSubmatrixCond) {c : ℕ} (hc : c ≤ L.U) :
    (c : ℝ) * L.h ≤ L.top := by
  have hh : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J := div_le_self (mul_nonneg (sq_nonneg _) (valueNonneg_113 h)) (oneLeLam h 3)
  calc (c : ℝ) * L.h ≤ L.U * ((L.S.lam : ℝ) ^ 2 * L.J) := mul_le_mul (by exact_mod_cast hc) hh (valueNonneg_58 h) (Nat.cast_nonneg _)
    _ = L.top := by rw [LiftData.top]; ring
/-- 逐步推得 L.S.SmH y。 -/ private theorem finLab_2 (h : L.FieldEqSubmatrixCond) {y : A.M.F} {E : ℝ} (hy : A.FamInter L.ρ E y)
    (hE : E ≤ 2 * L.top) : L.S.SmH y := by
  obtain ⟨fin, lab, hD⟩ := hy
  have hρ : L.ρ ≤ L.S.ratFuncSubmodule := (Nat.le_mul_of_pos_left _ (pow_pos (by linarith [h.arithmeticAllDegreesFormLe.1]) 15)).trans h.low.1
  have hMaxBound_2 : 2 * L.top ≤ L.S.TrdegOverCondition := (mul_le_mul_of_nonneg_right (powBoundAux_917 h (by norm_num : 0 < 16)) (topNonneg_2 h)).trans
      h.low.2.1
  exact ⟨fin, BinFm.IntStep.mono lab hρ, hD.trans (hE.trans hMaxBound_2)⟩
/-- 逐步推得 L.S.lamBinEnt ≤ L.h。 -/ private theorem leOrGtMulNonposOfNonposOfNonnegLe (h : L.FieldEqSubmatrixCond) : L.S.lamBinEnt ≤ L.h := by
  rcases le_or_gt L.S.c₀ 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans (valueNonneg_58 h)
  have hR : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
  have hNormLeExp : (0 : ℝ) < (L.U : ℝ) ^ 3 := pow_pos (by linarith [hmarkedLe h]) 3
  have hsq : (L.S.ratFuncSubmodule : ℝ) ^ 2 ≤ (L.S.ratFuncSubmodule : ℝ) ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have hAlgebraMapEqMulLeMul : 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := by
    have := powBoundAux_917 h (by norm_num : 0 < 57)
    calc 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 57 * (L.U : ℝ) ^ 3 := mul_le_mul_of_nonneg_right this hNormLeExp.le
      _ = (L.U : ℝ) ^ 60 := by ring
  have hc₀ : 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 := by positivity
  have hJA : L.J ≤ (L.S.lam : ℝ) ^ 2 * L.J := le_mul_of_one_le_left (valueNonneg_113 h) (one_le_pow₀ (lamBound_3 h))
  rw [LiftData.h, le_div_iff₀ hNormLeExp, SubRead.lamBinEnt]
  calc 2 * L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 2 * (L.U : ℝ) ^ 3
      ≤ 2 * (L.U : ℝ) ^ 3 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) := by
        have k : 0 ≤ 2 * L.S.c₀ * (L.U : ℝ) ^ 3 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsq k]
    _ ≤ (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hAlgebraMapEqMulLeMul hc₀
    _ ≤ L.J := h.powLeAdd
    _ ≤ _ := hJA
/-- 逐步推得 L.S.algIndepEqZero ≤ L.ε / 2。 -/ private theorem submatrixLeTrace (h : L.FieldEqSubmatrixCond) : L.S.algIndepEqZero ≤ L.ε / 2 := by
  have hMinGt_2 : (0 : ℝ) < (L.U : ℝ) ^ 5 := pow_pos (by linarith [hmarkedLe h]) 5
  have h2 : 2 ≤ L.ε := by
    rw [LiftData.ε, le_div_iff₀ hMinGt_2]
    calc 2 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 := mul_le_mul_of_nonneg_right (powBoundAux_917 h (by norm_num)) hMinGt_2.le
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := h.lam.1
  linarith [h.low.2.2.1]
/-- 逐步推得 L.S.lamBinEntropy_2 ≤ L.μ₁。 -/ private theorem addBound_132 (h : L.FieldEqSubmatrixCond) (h0 : 0 ≤ L.S.lamBinEntropy_2) : L.S.lamBinEntropy_2 ≤ L.μ₁ :=
  (le_mul_of_one_le_left h0 (oneLeLam h 15)).trans h.lamBinEntropy_2.1
/-- 以 L.π 为上界。 -/ private theorem spanLeW (h : L.FieldEqSubmatrixCond) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (n * L.S.real18 - L.x) ≤ L.π := by
  have hk' : (k : ℝ) ≤ L.N := by exact_mod_cast hk
  have he := (Real.exp_pos (n * L.S.real18 - L.x)).le
  calc 2 * (k : ℝ) * Real.exp (n * L.S.real18 - L.x)
      ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.real18 - L.x) := mul_le_mul_of_nonneg_right (mul_le_mul (powBoundAux_917 h (by norm_num)) hk' (Nat.cast_nonneg _)
          (pow_nonneg (Nat.cast_nonneg _) _)) he
    _ ≤ L.π := h.arithmeticOrder.2.2.1
/-- 用线性估计证明 2 * (k : ℝ) * Real.exp (-L.x) ≤ L.π。 -/ private theorem maxBound_18 (h : L.FieldEqSubmatrixCond) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (-L.x) ≤ L.π := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) (spanLeW h hk)
  have : 0 ≤ (n : ℝ) * L.S.real18 := mul_nonneg (Nat.cast_nonneg _) h.arithmeticOrder.2.2.2.1
  linarith
/-- 逐点验证条件 HeightTransferCond_25。 -/ theorem transferFinish : HeightTransferCond_25 := by
  intro finishAux transfer finishAux_6 finishAux_5 finish A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' _ _ _ _
    z z' w w' a a' D D' c c' hD hD' ok lift lift' Z hZImpl
  have K := finishAux L.S
  have hInlEqArith : LocMes (Z ∘ Sum.inl) z 0 := Arithmetic.E.arithmeticElimInr.1 Z _ 0 hZImpl .inl
  have hInrEqArith : LocMes (Z ∘ Sum.inr) z' 0 := Arithmetic.E.arithmeticElimInr.1 Z _ 0 hZImpl .inr
  obtain ⟨y₁, obj₁, hObjLift_2⟩ := lift _ hInlEqArith
  obtain ⟨y₂, obj₂, hObjLift⟩ := lift' _ hInrEqArith
  have hc : (c : ℝ) + c' ≤ L.U := by exact_mod_cast ok.logLeRk
  have hc₁ : c ≤ L.U := (Nat.le_add_right c c').trans ok.logLeRk
  have hc₂ : c' ≤ L.U := (Nat.le_add_left c' c).trans ok.logLeRk
  have ht := ok.ht
  have hLow4 : L.S.SmH y₁ := finLab_2 hL obj₁ (by linarith [mulLeTop_7 hL hc₁])
  have hLow5 : L.S.SmH y₂ := finLab_2 hL obj₂ (by linarith [mulLeTop_7 hL hc₂])
  obtain ⟨hZeroSmul, hTransfer_13, hTransfer_12⟩ := transfer L.S y₁ y₂ hLow4 hLow5
  have rep : L.S.SmBd Z (inlInr_4 w w') (inlInr_5 a a') (APF.RMA.box y₁ y₂)
      (c * L.ε + c' * L.ε + L.S.algIndepEqZero) (90 * L.π) (c * L.μ₁ + c' * L.μ₁ + L.S.lamBinEntropy_2) := by
    refine K.mono (K.and (K.and hObjLift_2 hObjLift) hTransfer_12) le_rfl fun P hP hq => ?_
    obtain ⟨⟨r₁, r₂⟩, -, t, -⟩ := hq
    have r := finishAux_5 L.S P (Z ∘ Sum.inl) (Z ∘ Sum.inr) w w' a a' y₁ y₂ _ _ _ _ hP
      (fun α => hZImpl.1 _) (fun α => hZImpl.1 _) r₁ r₂ t
    rw [Sum.elim_comp_inl_inr] at r
    obtain ⟨fr, opTgt⟩ := r
    refine ⟨fr, fun E hE => opTgt E ?_⟩
    obtain ⟨u, valLtOne3⟩ := hE
    exact ⟨u, valLtOne3.trans (by linarith [hL.arithmeticOrder.1])⟩
  have evalEqZero_3 : L.S.FamA Z L.π := by
    intro P hP
    obtain ⟨E, u, valLtOne3⟩ := (finishAux_6 Z _ L.x hZImpl).1 L.S ok.facBd P hP
    exact ⟨E, u, valLtOne3.trans (spanLeW hL ok.card)⟩
  obtain ⟨g, hg⟩ := (finishAux_6 Z _ L.x hZImpl).2 ∅ (fun _ _ => 0) (fun _ => by intro _ _ _; rfl)
    (fun _ _ _ => rfl) fun _ _ _ => by simpa using (Real.exp_pos _).le
  have e : eNNRealId (fun v => v + (fun _ _ => (0 : ℤ)) v) Z = Z := by
    funext β ω
    simp [eNNRealId]
  rw [e] at hg
  have off : saMvP (submodAux_21 g (eNNRealId id Z)) Z L.π := le_trans hg (maxBound_18 hL ok.card)
  have hDle : A.D (APF.RMA.box y₁ y₂) ≤ ((1 : ℝ≥0) : ℝ) * (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h) := by
    obtain ⟨-, -, d₁⟩ := obj₁
    obtain ⟨-, -, d₂⟩ := obj₂
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [leOrGtMulNonposOfNonposOfNonnegLe hL]
  obtain ⟨hIntegrableOnGtRel_2, -, -⟩ := obj₁
  obtain ⟨hIntegrableOnGtRel, -, -⟩ := obj₂
  obtain ⟨y, hFinishInlInr_2, hFinishInlInr⟩ := finish L hL Z Z id (inlInr_4 w w') (inlInr_4 w w')
    (inlInr_5 a a') (APF.RMA.box y₁ y₂) g 1 (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h)
    (c * L.ε + c' * L.ε + L.S.algIndepEqZero) (c * L.μ₁ + c' * L.μ₁ + L.S.lamBinEntropy_2)
    one_pos (hIntegrableOnGtRel_2.box hIntegrableOnGtRel) hDle (by rw [one_smul, NNReal.coe_one, one_mul]; exact rep) evalEqZero_3 hZImpl.1 off
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y, hFinishInlInr_2, K.mono hFinishInlInr (by push_cast; linarith [addBound_132 hL hTransfer_13]) fun P _ hq => ?_⟩
  obtain ⟨fr, opTgt⟩ := hq
  exact ⟨fr, fun E hE => (opTgt E hE).trans (by push_cast; linarith [submatrixLeTrace hL])⟩
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M54212
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH dep3 DepCond_2)
open Arithmetic.G (InrD mat2)
variable {ι : Type} [Finite ι] [DecidableEq ι]
/-- 分情况证明和式的比较关系。 -/ private theorem sumBound_64 {n : ℕ} {dep : ι → ℕ} (hDepPos_3 : ∀ l, dep l ≤ n) (κ : ℝ)
    (hκ : 0 ≤ κ) (s t : InrD dep → ℝ≥0) (β : InrD dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) : κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * cardEqT (mat2 dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * cardEqT (mat2 dep) n κ x y * G.wt dep s t y := by
    intro x y
    have : 0 ≤ cardEqT (mat2 dep) n κ x y := by
      unfold cardEqT
      split_ifs <;> positivity
    positivity
  have hj : G.InrD.matDep β < n := G.nBd2 hDepPos_3 β
  have key : ∀ (b : Bool) (u : ℝ≥0), 1 / 2 ≤ u → (u = if b then t β else s β) → κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * cardEqT (mat2 dep) n κ x y * G.wt dep s t y := by
    intro b u hu hubAux
    set x₀ : mat2 dep × Fin n := ((β, b), ⟨G.InrD.matDep β, hj⟩)
    have hw : (G.wt (n := n) dep s t x₀ : ℝ) = u := by
      cases b <;> simp [x₀, G.wt, hubAux]
    have hg : cardEqT (mat2 dep) n κ x₀ x₀ = ((G.InrD.matDep β : ℕ) + 1) * κ := by
      simp [cardEqT, x₀]
    have hu' : (1 / 2 : ℝ) ≤ u := by exact_mod_cast hu
    have hj1 : (1 : ℝ) ≤ (G.InrD.matDep β : ℕ) + 1 := by
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.InrD.matDep β : ℕ))]
    calc κ / 4 ≤ (u : ℝ) * (((G.InrD.matDep β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.InrD.matDep β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ hj1
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * cardEqT (mat2 dep) n κ x₀ x₀ * G.wt dep s t x₀ := by
          rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * cardEqT (mat2 dep) n κ x₀ y * G.wt dep s t y := Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) * cardEqT (mat2 dep) n κ x y * G.wt dep s t y)
            (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
            (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl
/-- 给出 RLat.rkDist (w.step x) (w.step x') 的上界。 -/ private theorem stepBoundAux_17 {L : Type*} [CRL L] (w : L2F L) (x x' : ℝ) :
    RLat.rkDist (w.step x) (w.step x') ≤ |RLat.val (w.step x) - RLat.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [RLat.supInfCommEq, RLat.subE3 (w.anti h)]
    exact le_abs_self _
  · rw [RLat.subE3 (w.anti h), abs_sub_comm]
    exact le_abs_self _
/-- 清除分母后证明条件 DepCondCond_15。 -/ theorem depVar : DepCondCond_15 := by
  intro depAux_142 _ _ varArithFamBox A n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, cardAux_125, hNV, hNS, -⟩ := Arithmetic.E.BdH.hUSupAtomDeg
  obtain ⟨hyAux_3, hunitAux_4⟩ := hy
  obtain ⟨hWEqPoly, hdegAux⟩ := (varArithFamBox K hK).step c y l hyAux_3
  have hlam := hK.lamStrictBd
  refine ⟨hWEqPoly, ?_, ?_⟩
  · have hmarkedImpl : (100 : ℝ) ≤ K.D₀ := by
      have := hK.powLeF (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.hJBound.trans hK.low.2.2.1)
    push_cast
    linarith
  refine (depAux_142 K.S).mono hunitAux_4 (by push_cast; nlinarith [hK.valueNonneg_10]) fun P hP hPR E hE => ?_
  obtain ⟨hF, hT⟩ := hPR
  have hEImpl : ZMod2 ((P.1 : ℕ) ^ n) a.F E ((90 : ℕ) * K.π) := by exact_mod_cast hE
  have hdy := hT E hEImpl
  have hU : LocU (fun ω α => E α ω) := hE.1
  have hJA := (K.S.cont P hP).matNeZero
  set w := K.S.mvPEqEval (matrixDep_4 K dep z) (G.wt dep s t) P E with starAux_8
  have hsmImpl : K.S.mvPEqEval (matrixDep_4 K dep z) ((N : ℝ≥0) • G.wt dep s t) P E = (N : ℝ≥0) • w := hJA.smul E _ _ _ hU hF
  have hNpos : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with depAux_148
  have hd : dist (A.reduceFil P y') w ≤ K.erA 52 := by
    have hw' : w = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • w) := (inv_smul_smul₀ hNpos.ne' w).symm
    rw [depAux_148, SmMask.resE, hw', ← hsmImpl, RMA.distE]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (A.reduceFil P y) (K.S.mvPEqEval (matrixDep_4 K dep z) ((N : ℝ≥0) • G.wt dep s t) P E)
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.erA 52) := mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.erA 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  have hnorm : w.rankMes = ProbabilityTheory.gaussianReal 0 (radius w ^ 2).toNNReal := hJA.normal E _ _ hU hF
  set v : ℝ≥0 := (radius w ^ 2).toNNReal with hvdef
  have hvAux : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    have transvectionAux_6 : radius w ^ 2 = ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * cardEqT (mat2 dep) n K.S.κ x y * G.wt dep s t y := by
      rw [← RMA.matEqPow]
      exact hJA.gram E _ _ _ hU hF
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := sumBound_64 (fun l => (hS.hDepPos l).2) K.S.κ K.S.hValueNonneg_3 s t β hβ
    rw [hvdef, Real.coe_toNNReal _ (sq_nonneg _), transvectionAux_6]
    obtain ⟨k1A, -⟩ := hK.zilberHeights
    linarith
  have hv0Aux : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) hvAux
  have hValEqZeroLtIff_3 : 0 < v := by exact_mod_cast hv0Aux
  have hsq : K.lam / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul hv0Aux.le]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_three]
  have hSqrtEqSqrtNonneg : K.lam / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul hv0Aux.le]
    exact hsq
  have hstepA : y'.step ((l : ℝ) / N) = y.step l := by
    rw [depAux_148, L2F.stepBd (inv_ne_zero hNpos.ne')]
    congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
  have hr := hK.valPos4 35
  have hR := hNS _ (A.reduceFil P y') w v (K.erA 52) (K.erA 35) ((l : ℝ) / N) hValEqZeroLtIff_3 hr hnorm hd
  rw [SmMask.resEqRed, hstepA] at hR
  have hshift : RLat.rkDist (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (stepBoundAux_17 w _ _).trans ?_
    rw [hNV _ w v hValEqZeroLtIff_3 hnorm, hNV _ w v hValEqZeroLtIff_3 hnorm]
    refine (cardAux_125 _ _ _ (Real.sqrt_pos.2 hv0Aux)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) hlam]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl hlam.le]
  have infPlace41 : K.erA 52 / K.erA 35 = 1 / (K.Q : ℝ) ^ 17 := by
    rw [div_eq_div_iff hr.ne' (hK.powBd2 17).ne', ← hK.powEq_4 (a := 17) (i := 35) (j := 52) rfl]
    ring
  have hsq2 : 2 * (K.erA 52 / K.erA 35) ^ 2 = 2 / (K.Q : ℝ) ^ 34 := by
    rw [infPlace41, div_pow, one_pow, ← pow_mul]
    ring
  have hradAux : 2 * K.erA 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hSqrtEqSqrtNonneg) (hK.powBd2 35)]
    have h1 := hK.powEq_4 (a := 35) (i := 0) (j := 35) rfl
    rw [RealDep.LamLowDepData.lamEq_3] at h1
    linarith
  have finsuppSingle_53 : 2 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.powBd2 32
    have hMaxEqBy_6 : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have hPowEq_73 : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have hQ2Aux : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.leTransOnePosLe hK.leTransOnePosLe (by norm_num) hK.starPos.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have hPowBound_80 : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul hQ2Aux hK.leTransOnePosLe (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [hMaxEqBy_6, hPowEq_73, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 2 / (K.Q : ℝ) ^ 2 ≤ 2 / 10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQ2Aux
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hPowBound_80
    linarith
  change RLat.rkDist (A.polyE P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc RLat.rkDist (A.polyE P (y.step l)) (w.step b)
      ≤ RLat.rkDist (A.polyE P (y.step l)) (w.step ((l : ℝ) / N)) + RLat.rkDist (w.step ((l : ℝ) / N)) (w.step b) := RLat.relBd4 _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M12103
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
namespace SubmodSubgroupEquivCond_3
variable {A : SmMask} {n : ℕ} {K : RealDep A n}
set_option maxRecDepth 8192 in
/-- 利用单调性证明平方根的比较关系。 -/ theorem mulBoundAux_151 (hK : K.LamLowDepData) :
    √(4 * (K.k * K.ρ₀) * K.S.η) ≤ K.k * K.erA 60 / 3 ∧ √(2 * K.k * (n * K.S.κ)) ≤ K.k * K.erA 60 / 3 := by
  obtain ⟨hLog18, -⟩ := hK.nodes
  obtain ⟨hPadicIntEqMul, hSizeLePow, -, hErrEqMulLeMulOfNonnegRight⟩ := hK.cardGt2
  have hQ := hK.leTransOnePosLe
  have hNodes := hK.powBd2 60
  have hPowEq_180 : (K.Q : ℝ) ^ 122 ≤ K.k := by exact_mod_cast hLog18
  have hk1Aux : (1 : ℝ) ≤ K.k := (hK.oneLeLam 122).trans hPowEq_180
  have he := hK.valPos4 60
  have kAux : (0 : ℝ) ≤ K.ρ₀ := Nat.cast_nonneg _
  have hsq : (36 : ℝ) * K.ρ₀ ≤ K.erA 60 ^ 2 := by
    have h6Aux := Real.sq_sqrt kAux
    nlinarith [Real.sqrt_nonneg (K.ρ₀ : ℝ)]
  have hη := K.S.hValuePos_2
  have hOneBd22 := hK.levelLeOne
  have hAddLeLog : 0 ≤ K.k * K.erA 60 / 3 := by positivity
  refine ⟨Real.sqrt_le_iff.2 ⟨hAddLeLog, ?_⟩, Real.sqrt_le_iff.2 ⟨hAddLeLog, ?_⟩⟩
  · have h1 : 4 * (K.k * K.ρ₀) * K.S.η ≤ 4 * (K.k * K.ρ₀) := by
      have : 0 ≤ 4 * ((K.k : ℝ) * K.ρ₀) := by positivity
      nlinarith
    have h2 : 4 * ((K.k : ℝ) * K.ρ₀) ≤ 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) := by
      have : (K.k : ℝ) ≤ (K.k : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h3 : 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) ≤ (K.k * K.erA 60 / 3) ^ 2 := by
      have : (0 : ℝ) ≤ (K.k : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  ·
    have hlam : K.lam = (K.Q : ℝ) ^ 60 * K.erA 60 := by
      rw [hK.powEq_4 (a := 60) (i := 0) (j := 60) rfl, RealDep.LamLowDepData.lamEq_3]
    have hnk := hK.mulLeLam
    rw [hlam] at hnk
    have hPowEq_307 : (K.Q : ℝ) ^ 122 = (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 := by ring
    have hQ2Aux : 18 * (2 / 5 * (K.Q : ℝ)) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
    have hE2Aux : 0 ≤ ((K.Q : ℝ) ^ 60 * K.erA 60) ^ 2 := sq_nonneg _
    have key : 18 * (n * K.S.κ) ≤ K.k * K.erA 60 ^ 2 := by
      calc 18 * (n * K.S.κ) ≤ 18 * (2 / 5 * K.Q * ((K.Q : ℝ) ^ 60 * K.erA 60) ^ 2) := by linarith
        _ = 18 * (2 / 5 * (K.Q : ℝ)) * ((K.Q : ℝ) ^ 60) ^ 2 * K.erA 60 ^ 2 := by ring
        _ ≤ (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 * K.erA 60 ^ 2 := by
          gcongr
        _ = (K.Q : ℝ) ^ 122 * K.erA 60 ^ 2 := by rw [hPowEq_307]
        _ ≤ K.k * K.erA 60 ^ 2 := by gcongr
    have hk0Aux : (0 : ℝ) ≤ K.k := by positivity
    calc 2 * K.k * (n * K.S.κ) = K.k * (18 * (n * K.S.κ)) / 9 := by ring
      _ ≤ K.k * (K.k * K.erA 60 ^ 2) / 9 := by gcongr
      _ = (K.k * K.erA 60 / 3) ^ 2 := by ring
/-- 以 K.μ 为上界。 -/ theorem addBound_132 (hK : K.LamLowDepData) :
    4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η + 2 * K.k * (5 * K.J) ≤ K.μ := by
  obtain ⟨-, sqrt22, -, -, -, -, -, hAckBoundEqMulLeOfLeOneLeft⟩ := hK.nodes
  have hMulEq_55 : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ K.ρ := by exact_mod_cast sqrt22
  push_cast at hMulEq_55
  have hη := K.S.hValuePos_2
  have hOneBd22 := hK.levelLeOne
  have hD := hK.valuePos_12
  have hValEqValLeOneIff := hK.low.2.2.1
  have hByEq_2 := hK.lamBinEntropy_2.2.2
  have hValSubringNonneg_3 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hK.powLeF (i := 0) (j := 20) (by norm_num)
  have kAux : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have hμ := hK.valueNonneg_10
  have hk : (K.k : ℝ) ≤ K.k * K.ρ₀ := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨hPadicIntEqMul, hSizeLePow, -⟩ := hK.cardGt2
      exact_mod_cast le_trans hSizeLePow (le_trans (Nat.le_mul_of_pos_left _ (hK.oneLePow 45)) hPadicIntEqMul)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  have hPowEqPowPos_7 : 100 * (K.ρ * K.D₀) ≤ K.S.η * K.μ := (mul_le_mul_of_nonneg_right hValSubringNonneg_3 (mul_nonneg kAux hD.le)).trans hByEq_2
  have hMulEqMulLeOfLeOneLeft_4 : K.S.η * K.μ ≤ K.μ := mul_le_of_le_one_left hμ hOneBd22
  have h1 : 4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η ≤ K.μ / 2 := by
    rw [div_le_iff₀ hη]
    nlinarith
  have h2 : 2 * K.k * (5 * K.J) ≤ K.μ / 2 := by
    have : (K.k : ℝ) * K.J ≤ K.ρ * K.D₀ := by
      have hJA := hK.valuePos_3
      nlinarith
    nlinarith
  linarith
end SubmodSubgroupEquivCond_3
set_option maxRecDepth 8192 in
open SubmodSubgroupEquivCond_3 in
/-- 逐步推得条件 HeightTransferCond_24。 -/ theorem fibreHframe : HeightTransferCond_24 := by
  intro algMapGt _ atTopAlgebraMap fibre A n K hK 𝒜 σ _ _ _ _ Z w w' α γ a y N g φ hloc hNeA hilAux hinj hNle hFilterGt
    hrep hframe algMap147
  obtain ⟨hfin, hlab, hDy⟩ := hFilterGt
  obtain ⟨hLog18, sqrt22, hAddBound_22, hPowEq_31, -, hAlgebraMapBound_9, hNodes_5, hAckBoundEqMulLeOfLeOneLeft⟩ := hK.nodes
  have hk1Aux : 1 ≤ K.k := le_trans (hK.oneLePow 122) hLog18
  have hzDImpl : ∀ v, A.D (g v • y) = A.D y := fun v => A.actAbsEq (g v) hfin
  obtain ⟨C⟩ := K.S.bGt.evalEqMap.cardAux_4 K.k K.ρ₀ K.k N (fun v => g v • y) hinj hNle hk1Aux
    fun v => ⟨hfin.valStrictBd (g v), TransIsLtOne.mapTopBot hlab (g v)⟩
  have hsum : ∑ v, A.D (g v • y) = K.k * A.D y := by simp [hzDImpl]
  refine ⟨C, hsum, fun s hs hsN => ?_⟩
  have hJA := hK.oneBound_6
  have hFacE := hK.valuePos_12
  have hValEqValLeOneIff := hK.low.2.2.1
  have algMap148 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hK.matrixZModEqPow
  have hMulEq_55 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast sqrt22
  have hMulEq_134 : (0 : ℝ) ≤ K.k * K.ρ₀ := by positivity
  have hPowEqPowLePowLeft_5 : (K.k : ℝ) * A.D y ≤ K.D₀ := (mul_le_mul_of_nonneg_left hDy (Nat.cast_nonneg _)).trans hAddBound_22
  have hFinrankEqBy_14 : (K.k : ℝ) ≤ K.J := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨hPadicIntEqMul, hSizeLePow, -⟩ := hK.cardGt2
      exact_mod_cast le_trans hSizeLePow (le_trans (Nat.le_mul_of_pos_left _ (hK.oneLePow 45)) hPadicIntEqMul)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨hf, hl, hd⟩ := K.S.bGt.evalEqMap.height C s hsN
    refine ⟨hf, hl.mono (sqrt22.trans (Nat.le_mul_of_pos_left _ two_pos)), hd.trans ?_⟩
    rw [hsum]
    have h1 : 4 * ((K.k : ℝ) * K.ρ₀) ^ 2 * varLocalHeight s ≤ 12 * (K.ρ : ℝ) ^ 2 * K.J := by
      have hsq : ((K.k : ℝ) * K.ρ₀) ^ 2 ≤ (K.ρ : ℝ) ^ 2 := pow_le_pow_left₀ hMulEq_134 hMulEq_55 2
      nlinarith [sq_nonneg ((K.k : ℝ) * K.ρ₀)]
    have h2 : 2 * ((K.k : ℝ) * K.ρ₀) * logFinrank_2 A.F ≤ 2 * K.ρ * K.J := by
      have := hK.field.1
      nlinarith
    have hMinLeLeftEq : (K.ρ : ℝ) ≤ (K.ρ : ℝ) ^ 2 := by nlinarith
    have hJ0Aux : (0 : ℝ) ≤ K.J := by linarith
    have h3 : 2 * (K.ρ : ℝ) * K.J ≤ 2 * (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right hMinLeLeftEq hJ0Aux]
    have h4 : K.J ≤ (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right (algMap148.trans hMinLeLeftEq) hJ0Aux]
    push_cast
    linarith
  ·
    have e : ((100 : ℕ) : ℝ) * K.π - K.π = (99 : ℕ) * K.π := by push_cast; ring
    have hallAux : K.S.EvalGtNcard ((1 : ℕ) * K.μ) fun P => MatrixCond_2 P w' ∧ ∀ v, K.S.MatrixCondZModCond P Z
        (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.psIdl)) w') a (g v • y) (K.erA 60)
          ((99 : ℕ) * K.π) := (algMapGt K.S).mono hrep.2 le_rfl fun P hP hR => ⟨hframe P, fun v => by
        simpa only [e] using (atTopAlgebraMap K.S P Z w a y _ _ hP hR).carry Z (φ v) _ (g v) K.π hloc
          (algMap147 v).1 (algMap147 v).2⟩
    have hinj2 : Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
      rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h
      · rfl
      · exact absurd h hNeA
      · exact absurd h.symm hNeA
      · rfl
    have hENNRealGt : ∑ _β : Unit, (eNNRealLeMetric n K.S.κ (fun j => a (α, j)) - eNNRealLeMetric n K.S.κ fun j => a (γ, j)) ≤ n * K.S.κ := by
      simpa using (Arithmetic.E.PminBigOperatorsTheory.offDataArith.2.2.2.2.2.2.2.2 n K.S.κ _ _ K.S.hValueNonneg_3 hilAux).2
    have hX : ∑ v, A.D (g v • y) + logAux_6 K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      rw [hsum]
      linarith
    have hT : varLocalHeight s + K.k + 1 ≤ 5 * K.J := by linarith
    have hFibreEq := fibre K.S Z w' a (fun _ : Unit => α) (fun _ => γ) C s (K.erA 60) ((99 : ℕ) * K.π)
      ((1 : ℕ) * K.μ) (2 * K.D₀) (5 * K.J) (n * K.S.κ) hinj2 (fun _ => hilAux) hENNRealGt hsN hPowEq_31 hX hT
      hallAux
    obtain ⟨hη₁, hη₂⟩ := mulBoundAux_151 hK
    have hm := SubmodSubgroupEquivCond_3.addBound_132 hK
    refine (algMapGt K.S).mono hFibreEq ?_ fun P _ hR => ⟨hR.1, fun E hE => (hR.2 E hE).trans ?_⟩
    · push_cast
      linarith
    · have : (0 : ℝ) ≤ K.k * K.erA 60 := mul_nonneg (Nat.cast_nonneg _) (hK.valPos4 60).le
      linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M32852
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits
open Arithmetic.E (sm16 saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId SmLiftH)
open Arithmetic.G (InrD mat2)
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
set_option maxRecDepth 8192 in
/-- 逐步推得对数的比较关系。 -/ private theorem mulLeRangeInclusion (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) (hR : RangeInclusionDepDepData K dep τ)
    {R : DepSmDep K dep τ} {q : Nat.Primes} {m : ℕ} (hg : ValH R q m) (l : ι) : τ l * K.J ≤ (m * rangeInc K τ l : ℕ) * Real.log (q : ℕ) ∧ (m * rangeInc K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, -, h3, h4⟩ := hR.ringHomMembership_2 l
  have hcast : ((m * rangeInc K τ l : ℕ) : ℝ) * Real.log (q : ℕ) = (rangeInc K τ l : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) := by
    push_cast; ring
  rw [hcast]
  have hlo := hg.lo
  have hhi := hg.hi
  have maxNonneg_9 := hN.logDetEqMax.1
  have hp : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.powLeF (i := 0) (j := 13) (by norm_num)
  have hpL : (K.Q : ℝ) ^ 13 * K.L = K.J := hN.powEq_14
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 := hN.powEq_15 K.J (by norm_num)
  have hb2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.L := hN.powBoundAux_20 hN.valuePos_3.le (i := 13) (j := 47) (by norm_num)
  have ha0 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.valuePos_3.le (hN.powBd2 60).le
  have hL0Aux : 0 ≤ K.L := hN.valuePos_8.le
  have ht0Aux : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have ht1Aux : (τ l : ℝ) ≤ 1 := by exact_mod_cast hS.tau l
  have hRrNonneg : (0 : ℝ) ≤ rangeInc K τ l := Nat.cast_nonneg _
  -- 用 a 代表上式，随后只需处理这个新变量。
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
    nlinarith [mul_le_mul_of_nonneg_left hlo hRrNonneg, mul_le_mul_of_nonneg_right h3 lamAux_78, mul_le_of_le_one_left hb0Aux ht1Aux]
  · have htp : t * p ≤ p := mul_le_of_le_one_left (by linarith) ht1Aux
    have hxL : x ≤ K.L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hxL hRrNonneg, mul_le_mul_of_nonneg_right (h4.trans (by linarith) : r ≤ p + 2) hL0Aux, mul_le_mul_of_nonneg_right hp hL0Aux]
omit [DecidableEq ι] in
/-- 证明SmLiftH的等式。 -/ private theorem depGtInr_2 (hR : RangeInclusionDepDepData K dep τ) :
    SmLiftH (fun β : InrD dep => algMap K dep τ (β, false)) fun β => (Sum.inr (β, true) : toLexA K dep) := by
  refine ⟨fun β β' h => (Prod.mk.inj (hR.injectiveAux_2 h)).1, fun β β' h => ?_⟩
  exact Bool.false_ne_true (Prod.mk.inj (hR.injectiveAux_2
    (show algMap K dep τ (β, false) = algMap K dep τ (β', true) from h))).2
/-- 逐步推得指数函数的比较关系。 -/ private theorem expDep (hN : K.LamLowDepData) (hR : RangeInclusionDepDepData K dep τ) {R : DepSmDep K dep τ}
    {q : Nat.Primes} {m : ℕ} (hg : ValH R q m) {z : ι → K.C → ℤ}
    (hz : ExpLogCond K q (fun l => m * rangeInc K τ l) 2 z) (β : InrD dep) (I : K.C) :
    |(z (G.InrD.submatId β) I : ℝ)| * Real.exp (logLeRk2 K dep τ (Sum.inr (β, true)) + K.realAux_2) ≤
      Real.exp (logLeRk2 K dep τ (algMap K dep τ (β, false)) - K.exMvPEval I) := by
  have hX : logLeRk2 K dep τ (Sum.inr (β, true)) = K.realAux_2 := rfl
  have hW : logLeRk2 K dep τ (algMap K dep τ (β, false)) = K.realAux_5 + (top K τ (G.InrD.submatId β) : ℕ) * K.L := hR.hDepEqAdd β _ le_rfl
  have htop := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (hR.top_mem (G.InrD.submatId β)).1) hN.valuePos_8.le
  rw [hX, hW]
  have hq : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.2 q.2.pos
  have maxNonneg_9 := hN.logDetEqMax.1
  have hzs := hN.logDetEqMax.2.2.2.1
  have hhi := hg.hi
  have hr0 : (0 : ℝ) ≤ (rangeInc K τ (G.InrD.submatId β) : ℕ) := Nat.cast_nonneg _
  have hpowA : ((q : ℕ) : ℝ) ^ (m * rangeInc K τ (G.InrD.submatId β)) ≤ Real.exp ((rangeInc K τ (G.InrD.submatId β) : ℕ) * K.L) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp]
    push_cast
    have h1 : (rangeInc K τ (G.InrD.submatId β) : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) ≤ (rangeInc K τ (G.InrD.submatId β) : ℝ) * K.L := mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast hr0)
    linarith
  have hz' : |(z (G.InrD.submatId β) I : ℝ)| ≤ 2 * (((q : ℕ) : ℝ) ^ (m * rangeInc K τ (G.InrD.submatId β)) * Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.exMvPEval I)) :=
    (hz (G.InrD.submatId β) I).trans (mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (hN.logBoundLePow _ I)) (by positivity)) (by positivity) (by norm_num))
  have h2 : (2 : ℝ) ≤ Real.exp K.realAux_2 := by linarith [Real.add_one_le_exp K.realAux_2]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc |(z (G.InrD.submatId β) I : ℝ)| * Real.exp (K.realAux_2 + K.realAux_2)
      ≤ Real.exp K.realAux_2 * (Real.exp ((rangeInc K τ (G.InrD.submatId β) : ℕ) * K.L) * Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.exMvPEval I)) * Real.exp (K.realAux_2 + K.realAux_2) :=
        mul_le_mul_of_nonneg_right (hz'.trans (mul_le_mul h2
          (mul_le_mul_of_nonneg_right hpowA (Real.exp_pos _).le) (by positivity)
          (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = Real.exp (K.realAux_2 + (rangeInc K τ (G.InrD.submatId β) : ℕ) * K.L + (K.J / (K.Q : ℝ) ^ 12 - K.exMvPEval I) + (K.realAux_2 + K.realAux_2)) := by
        simp only [Real.exp_add]; ring
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)
/-- 逐点验证关于saMvP的断言。 -/ private theorem submodDep_14 (hN : K.LamLowDepData) (Z : toLexA K dep × K.C → sm16) :
    saMvP (submodAux_21 1 Z) (eNNRealId (dep11 K dep τ 0) Z) K.π := by
  have e1 : submodAux_21 1 Z = Z := rfl
  have e2 : eNNRealId (dep11 K dep τ 0) Z = Z := by
    funext x ω
    simp [eNNRealId, dep11, topBot_2]
  rw [e1, e2]
  simp [saMvP, APF.ResGeo.eventProb, hN.arithmeticOrder.1.le]
/-- 逐点验证关于saMvP的断言。 -/ private theorem submodMatrixDep_2 (depAux_133 : DepFinrankEqInlDepData K dep τ) {R : DepSmDep K dep τ} {g : sgEquiv}
    {z : ι → K.C → ℤ} {p : ℝ} (h : saMvP (submodAux_21 g R.Z) (eNNRealId (dep11 K dep τ z) R.Z) p) : saMvP (submodAux_21 g R.F) (eNNRealId (matrixDep_3 K dep z) R.F) p := by
  have hmapAux := Arithmetic.E.arithmeticElimInr.2.2.2.2.1 _ _ _ h
    (fun (α : mat2 dep × K.C) v => v (Prod.map (algMap K dep τ) id α))
  have e : eNNRealId (matrixDep_3 K dep z) R.F = fun α ω => eNNRealId (dep11 K dep τ z) R.Z (Prod.map (algMap K dep τ) id α) ω := by
    funext α ω
    exact (congrFun (depAux_133.hDepEqFinrankEq z fun x => R.Z x ω) α).symm
  rw [e]
  exact hmapAux
/-- 分情况证明条件 DepCondCond_3。 -/ theorem varArithDep : DepCondCond_3 := by
  intro injectiveAlgebraMap_26 modMonomAux hMBound_8 A n ι _ _ K dep τ hN hS R q m hg
  have hR := injectiveAlgebraMap_26 K dep τ hN hS
  have depAux_133 := modMonomAux K dep τ hN hS
  refine ⟨fun l => mulLeRangeInclusion hN hS hR hg l, ?_⟩
  have hex : ∀ z : ι → K.C → ℤ, ∃ g : sgEquiv, ExpLogCond K q (fun l => m * rangeInc K τ l) 2 z → saMvP (submodAux_21 g R.Z) (eNNRealId (dep11 K dep τ z) R.Z) K.π := by
    intro z
    by_cases hz : ExpLogCond K q (fun l => m * rangeInc K τ l) 2 z
    · obtain ⟨g, hg'⟩ := ((hMBound_8 K hN).2 R.Z (logLeRk2 K dep τ) R.hElimGt hR.card.1).2.2
        (fun β : InrD dep => algMap K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.InrD.submatId β)) (depGtInr_2 hR) (fun _ => le_rfl) (expDep hN hR hg hz)
      refine ⟨g, fun _ => ?_⟩
      unfold saMvP at hg' ⊢
      exact hg'.trans (by linarith [hN.arithmeticOrder.1])
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else Classical.choose (hex z), by simp, fun z hz => ?_⟩
  have key : saMvP (submodAux_21 (if z = 0 then 1 else Classical.choose (hex z)) R.Z)
      (eNNRealId (dep11 K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      exact submodDep_14 hN R.Z
    · exact Classical.choose_spec (hex z) hz
  refine ⟨fun l hl => funext fun I => hN.zEqZero_2 (c := (2 : ℕ)) (I := I) (rangeInclusionLtMul hN hR hg hl)
    (by norm_num) ?_, key, submodMatrixDep_2 depAux_133 key⟩
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 q.2.pos)]
  exact hz l I
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M35322
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)
namespace BaseLiftCond
variable {A : SmMask} {n : ℕ}
/-- 证明 L.ε 非负。 -/ theorem valueNonneg_78 (L : LiftData A n) : 0 ≤ L.ε := by
  unfold LiftData.ε
  positivity
/-- 逐步推得 L.h 非负。 -/ theorem valueNonneg_58 {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : 0 ≤ L.h := by
  have hJA : 0 ≤ L.J := by
    have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg L.U).trans hL.size.2.2.2
    have hH : (0 : ℝ) ≤ L.H := zero_le_one.trans hL.size.2.2.1
    exact (mul_nonneg (by positivity) (add_nonneg hH hx)).trans hL.size.1
  unfold LiftData.h
  positivity
/-- 逐步推得 L.μ₁ 非负。 -/ theorem valueNonneg_10 {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.lamBinEntropy_2.2.2.1
/-- 逐步推得 S.SmBd Z w a y e' p' m'。 -/ theorem unfoldMulLeMulOfNonnegRight (S : SubRead A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → sm16} {w : σ → 𝒜 → A.psIdl} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.SmBd Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') : S.SmBd Z w a y e' p' m' := by
  unfold SubRead.SmBd SubRead.EvalGtNcard SubRead.MatrixCondZModCond at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.one_le_dim)), fun P hP logHt8 => ⟨(hq P hP logHt8).1, fun E hE => ((hq P hP logHt8).2 E ?_).trans he⟩⟩
  unfold ZMod2 at *
  exact ⟨hE.1, hE.2.trans hp⟩
/-- 逐步推得 L.Lift z w a D' c'。 -/ theorem mono {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.psIdl} {a : σ × Fin n → ℝ≥0} {D D' : ℝ} {c c' : ℕ}
    (h : L.Lift z w a D c) (hD : D + c * L.h ≤ D' + c' * L.h) (hc : c ≤ c') : L.Lift z w a D' c' := by
  intro Z hZImpl
  obtain ⟨y, ⟨xEqZero, isIntegralZMod, valueEqZero_14⟩, hr⟩ := h Z hZImpl
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨y, ⟨xEqZero, isIntegralZMod, valueEqZero_14.trans hD⟩, unfoldMulLeMulOfNonnegRight _ hr (mul_le_mul_of_nonneg_right hc' (valueNonneg_78 L))
    le_rfl (mul_le_mul_of_nonneg_right hc' (valueNonneg_10 hL))⟩
/-- 改写后证明 L.Lift z w 0 0 0。 -/ theorem aevalIff (hp : TypCond_2) (L : LiftData A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (hw : ∀ P, MatrixCond_2 P w) : L.Lift z w 0 0 0 := by
  classical
  intro Z _
  refine ⟨0, ⟨SmMask.IsFinGenerated.aevalIff, BinFm.IntStep.mono ResGeo.ExpectConst.ceilNonpos (Nat.zero_le _), by simp [A.depEqOne]⟩, ?_⟩
  unfold SubRead.SmBd SubRead.EvalGtNcard SubRead.MatrixCondZModCond
  refine ⟨∅, by simp, fun P hP _ => ⟨hw P, fun E hE => ?_⟩⟩
  have hptAux := ((hp L.S P w E hP (hw P) hE.1).metric 0 0).2.1
  have h0 : valLtOne L.S (0 : σ × Fin n → ℝ≥0) 0 = 0 := by simp [valLtOne, singleLe]
  rw [h0, iffEqZeroDist] at hptAux
  have hred : A.reduceFil P 0 = 0 := iffEqZeroDist.1 (by rw [SmMask.res3]; exact iffEqZeroDist.2 rfl)
  rw [hptAux, hred, dist_self]
  simp
/-- 改写后证明L.Lift的等式。 -/ theorem mvPIffEval (hp : TypCond_2) {L : LiftData A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.psIdl} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {τ : Type} [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ha : ∀ q, q.1 ∉ Set.range f → a q = 0) : L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c := by
  classical
  intro Z hZImpl
  obtain ⟨y, hy, hr⟩ := h Z hZImpl
  refine ⟨y, hy, ?_⟩
  unfold SubRead.SmBd SubRead.EvalGtNcard SubRead.MatrixCondZModCond at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP logHt8 => ⟨(hq P hP logHt8).1.comp f hf, fun E hE => ?_⟩⟩
  rw [← ((hp L.S P w E hP (hq P hP logHt8).1 hE.1).sub f a _ hf (fun _ _ => rfl) ha).2]
  exact (hq P hP logHt8).2 E hE
/-- 逐点验证 L.Lift z' w' a D c。 -/ theorem lift4 (hm : SubmodDecCond) {L : LiftData A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.psIdl} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜')
    (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.psIdl) (hf : Function.Injective f) (hz : z' ∘ f = z)
    (hw : ∀ α v, natDeg w' α v = natDeg w α (v ∘ f)) : L.Lift z' w' a D c := by
  classical
  intro Z' hZ'
  have hZImpl : LocMes (Z' ∘ f) z 0 := by
    have := Arithmetic.E.arithmeticElimInr.1 Z' z' 0 hZ' ⟨f, hf⟩
    rwa [show ((⟨f, hf⟩ : 𝒜 ↪ 𝒜') : 𝒜 → 𝒜') = f from rfl, hz] at this
  obtain ⟨y, hy, hr⟩ := h _ hZImpl
  refine ⟨y, hy, ?_⟩
  unfold SubRead.SmBd SubRead.EvalGtNcard at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP logHt8 => ?_⟩
  have off : saMvP (submodAux_21 1 (Z' ∘ f)) (eNNRealId (fun v => v ∘ f) Z') 0 := by
    change ResGeo.eventProb (fun ω => ∃ α, Z' (f α) ω ≠ Z' (f α) ω) ≤ 0
    simp [ResGeo.eventProb]
  have shiftGt_2 : TopBotCond (fun v : 𝒜' → ℤ => v ∘ f) w w' := ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf.extend_apply u 0 α⟩⟩, hw⟩
  simpa using (hm L.S P _ w a y _ _ hP (hq P hP logHt8)).carry Z' _ w' 1 0 (fun α => hZImpl.1 α) off shiftGt_2
/-- 逐步推得L.Lift的等式。 -/ theorem liftGtSingle (hf : SubmodSubgroupEquivCond) (hb : SubmodFamCond) {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) (z : ℝ)
    (hz : L.x ≤ z) (hB : L.Base z) (j : Fin n) : L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) 0 1 := by
  intro Z hZImpl
  obtain ⟨y, R, ⟨xEqZero, -, hy⟩, hr⟩ := hB j Z hZImpl
  have hπ : 0 < L.π := hL.arithmeticOrder.1
  have hfam : L.S.FamA Z L.π := by
    have h2 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by
      have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
      have h3 : (1 : ℝ) ≤ L.N := by exact_mod_cast hL.arithmeticOrder.2.2.2.2.1
      have h4 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    have hle : 2 * (Fintype.card Unit : ℝ) * Real.exp (n * L.S.real18 - L.x) ≤ L.π := by
      rw [Fintype.card_unit, Nat.cast_one, mul_one]
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.arithmeticOrder.2.2.1
    intro P hP
    obtain ⟨E, hE⟩ := (hb Z (fun _ => z) L.x hZImpl).1 L.S (fun _ => hz) P hP
    unfold ZMod2 at *
    exact ⟨E, hE.1, hE.2.trans hle⟩
  have hrep : L.S.SmBd Z (fun _ _ : Unit => 1) ((1 : ℝ≥0) • Pi.single ((), j) 1) y
      ((1 : ℝ≥0) * (L.ε / 2)) (90 * L.π) (L.μ₁ / 2) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact unfoldMulLeMulOfNonnegRight _ hr le_rfl (by linarith) le_rfl
  have hD : A.D y ≤ (1 : ℝ≥0) * (0 + ((1 : ℕ) : ℝ) * L.h) := by
    simp only [NNReal.coe_one, Nat.cast_one, one_mul, zero_add]
    linarith [valueNonneg_58 hL]
  have off : saMvP (submodAux_21 1 (eNNRealId id Z)) Z L.π := by
    change ResGeo.eventProb (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ L.π
    simpa [ResGeo.eventProb] using hπ.le
  have hsum : ∑ q, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q : ℝ) ≤ L.U := by
    have h1 : ∑ q, (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q = 1 := by simp
    rw [← NNReal.coe_sum, h1, NNReal.coe_one]
    exact_mod_cast (by have := hL.arithmeticAllDegreesFormLe.1; omega : 1 ≤ L.U)
  obtain ⟨y', hy', hr'⟩ := hf L hL Z Z id _ _ _ y 1 1 _ _ _ one_pos xEqZero hD hrep hfam
    (fun α => hZImpl.1 α) off ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    (by simpa using hL.arithmeticOrder.2.2.2.2.1) hsum
  refine ⟨y', hy', unfoldMulLeMulOfNonnegRight _ hr' ?_ le_rfl ?_⟩
  · simp only [Nat.cast_one, one_mul]
    linarith
  · simp only [Nat.cast_one, one_mul]
    linarith [valueNonneg_10 hL]
end BaseLiftCond
/-- 由 hp 推出 HeightTransferCond_21。 -/ theorem aevalIffMono : HeightTransferCond_21 := by
  intro _ hp hm hb hf A n L hL
  exact ⟨fun z hz hB j => BaseLiftCond.liftGtSingle hf hb hL z hz hB j, fun z w =>
    ⟨BaseLiftCond.aevalIff hp L z w, fun _ _ _ h =>
      ⟨fun _ _ hD hc => BaseLiftCond.mono hL h hD hc, fun f hf ha => BaseLiftCond.mvPIffEval hp h f hf ha, fun f z' w' hf hz hw => BaseLiftCond.lift4 hm h f z' w' hf hz hw⟩⟩⟩
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M03858
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
namespace SubmodSubgroupEquivCond
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 逐步推得 2 ≤ L.ρ。 -/ private theorem lamOneLePowLe (h : L.FieldEqSubmatrixCond) : 2 ≤ L.ρ := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.arithmeticAllDegreesFormLe.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h9Aux : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  exact_mod_cast h9Aux.trans hρ
/-- 利用单调性证明 2 ≤ L.ε / 10。 -/ private theorem lamLeTransLe (h : L.FieldEqSubmatrixCond) : 2 ≤ L.ε / 10 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.arithmeticAllDegreesFormLe.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h5 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  have memComplSingletonIff_5 : (20 : ℝ) ≤ (L.U : ℝ) ^ 25 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have key : 20 * (L.U : ℝ) ^ 5 ≤ L.S.lam := by
    calc 20 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 := by gcongr
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := hl
  rw [LiftData.ε, div_div, le_div_iff₀ (by positivity)]
  linarith
/-- 给出 2 * G / ((L.ρ - 1 : ℕ) : ℝ) 的上界。 -/ private theorem mulBoundAux_154 (h : L.FieldEqSubmatrixCond) {G : ℝ} (hG : G ≤ n * L.S.κ * (L.U : ℝ) ^ 2) :
    2 * G / ((L.ρ - 1 : ℕ) : ℝ) ≤ L.ε / 100 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.arithmeticAllDegreesFormLe.1
  have hn : (n : ℝ) ≤ L.U / 10 := by
    have : ((10 * n : ℕ) : ℝ) ≤ L.U := by exact_mod_cast h.arithmeticAllDegreesFormLe.2.2
    push_cast at this
    linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := h.lam.2.2
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have hLogEqMulPos : (0 : ℝ) < L.S.lam := lt_of_lt_of_le (by positivity) hl
  have two := lamOneLePowLe h
  have hc : ((L.ρ - 1 : ℕ) : ℝ) = (L.ρ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  have h9Aux : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have cpos : (0 : ℝ) < ((L.ρ - 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ L.ρ := by exact_mod_cast two
    rw [hc]; linarith
  have continuousAux_22 : (L.U : ℝ) ^ 9 * L.S.lam / 2 ≤ ((L.ρ - 1 : ℕ) : ℝ) := by rw [hc]; linarith
  have hNLeT_2 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  rw [div_le_iff₀ cpos]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc 2 * G ≤ 2 * ((L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) * (L.U : ℝ) ^ 2) := by
        have := L.S.hValueNonneg_3
        have : (n : ℝ) * L.S.κ ≤ (L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) := mul_le_mul hn hκ this (by positivity)
        nlinarith [sq_nonneg (L.U : ℝ)]
    _ = 2 / 25 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 3 := by ring
    _ ≤ (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 4 / 200 := by
        have : 2 / 25 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 4 / 200 := by
          have : 0 ≤ (L.U : ℝ) ^ 3 := by positivity
          nlinarith
        nlinarith [sq_nonneg (L.S.lam : ℝ)]
    _ = L.ε / 100 * ((L.U : ℝ) ^ 9 * L.S.lam / 2) := by
        rw [LiftData.ε]; field_simp; ring
    _ ≤ L.ε / 100 * ((L.ρ - 1 : ℕ) : ℝ) := by
        have : 0 ≤ L.ε / 100 := by rw [LiftData.ε]; positivity
        gcongr
end SubmodSubgroupEquivCond
open SubmodSubgroupEquivCond in
/-- 清除分母后证明条件 HeightTransferCond_5。 -/ theorem repLoc : HeightTransferCond_5 := by
  intro parAux_21 fderivAux_19 typCond_2 lamAux_85 A n L h 𝒜 σ _ _ _ _ 𝒜' _ _ Z Z' φ w w' a y g k D e m hk xEqZero hD
    rep evalEqZero_3 loc off shiftGt_2 card sum
  set c : ℝ≥0 := ((L.ρ - 1 : ℕ) : ℝ≥0) with hCEqAdd
  have two := lamOneLePowLe h
  have cpos : 0 < c := by rw [hCEqAdd]; exact_mod_cast (by omega : 0 < L.ρ - 1)
  have f1 : A.IsFinGenerated (k⁻¹ • y) := xEqZero.smul k⁻¹
  obtain ⟨y₃, f₃, hCposAux, D₃, d₃⟩ :=
    A.suppLeDist (f1.inlLeDist c) (L2F.lowEqLeft (k⁻¹ • y) c) 1
  have lab : BinFm.IntStep y₃ L.ρ := by
    have e1 : ⌈((1 : ℝ≥0) : ℝ) * (c : ℝ)⌉₊ + 1 = L.ρ := by
      rw [NNReal.coe_one, one_mul, hCEqAdd, NNReal.coe_natCast, Nat.ceil_natCast]
      omega
    rwa [e1] at hCposAux
  have hD1 : A.D (k⁻¹ • y) ≤ D := by
    have e1 := A.natAbsEqMul2 k⁻¹ 0 y
    rw [L2F.natAbsEqX] at e1
    rw [e1, NNReal.coe_inv]
    calc (k : ℝ)⁻¹ * A.D y ≤ (k : ℝ)⁻¹ * (k * D) := by gcongr
      _ = D := by field_simp
  refine ⟨g • y₃, ⟨f₃.valStrictBd g, TransIsLtOne.mapTopBot lab g, ?_⟩, ?_⟩
  · change A.D (A.toGsGeo.actFil g y₃) ≤ D
    rw [A.actAbsEq g f₃]
    calc A.D y₃ ≤ (1 : ℝ≥0) * A.D ((k⁻¹ • y).truncate c) := D₃
      _ ≤ A.D (k⁻¹ • y) := by rw [NNReal.coe_one, one_mul]; exact A.negLeNegMonoLe f1 c
      _ ≤ D := hD1
  refine (parAux_21 L.S).mono rep le_rfl fun P hP hR => ?_
  have hπ : 0 < L.π := h.arithmeticOrder.1
  have hπ' : L.π ≤ 1 / 1000 := h.arithmeticOrder.2.1
  have m1 := (lamAux_85 L.S P Z w (k • a) y (k * e) (90 * L.π) hP hR).smul k⁻¹
  rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at m1
  have algMap6 : ((k⁻¹ : ℝ≥0) : ℝ) * (k * e) = e := by
    rw [NNReal.coe_inv]; field_simp
  rw [algMap6] at m1
  have addBound : L.S.MatrixCondZModCond P Z w a y₃ (e + L.ε / 100 + 2) (90 * L.π) := by
    refine ⟨m1.1, fun E hE => ?_⟩
    have pl := typCond_2 L.S P w E hP m1.1 hE.1
    have intermediateFieldIff : 0 ≤ valLtOne L.S a 0 := Real.sqrt_nonneg _
    have hPowEqBy_182 : valLtOne L.S a 0 ^ 2 ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by
      have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
      have mul16 : 0 ≤ (n : ℝ) * L.S.κ := mul_nonneg n.cast_nonneg L.S.hValueNonneg_3
      calc valLtOne L.S a 0 ^ 2 ≤ (√(n * L.S.κ) * ∑ x, (a x : ℝ)) ^ 2 := pow_le_pow_left₀ intermediateFieldIff (fderivAux_19 L.S a 0).2.1 2
        _ = n * L.S.κ * (∑ x, (a x : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt mul16]
        _ ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by gcongr
    have hDistEqBy_25 : dist ((L.S.mvPEqEval w a P E).truncate c) (L.S.mvPEqEval w a P E) ≤ L.ε / 100 := by
      refine (pl.clip a c cpos).trans ?_
      have := mulBoundAux_154 h hPowEqBy_182
      rwa [hCEqAdd, NNReal.coe_natCast]
    have d1 : dist (A.reduceFil P y₃) (A.reduceFil P ((k⁻¹ • y).truncate c)) ≤ 2 := by
      refine ((A.distBd3 P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      simpa only [one_smul] using d₃
    have d2 : dist (A.reduceFil P ((k⁻¹ • y).truncate c)) ((L.S.mvPEqEval w a P E).truncate c) ≤ e := by
      rw [A.res10]
      refine ((L2F.lipschitzGtLam c).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact m1.2 E hE
    linarith [dist_triangle (A.reduceFil P y₃) (A.reduceFil P ((k⁻¹ • y).truncate c)) (L.S.mvPEqEval w a P E),
      dist_triangle (A.reduceFil P ((k⁻¹ • y).truncate c)) ((L.S.mvPEqEval w a P E).truncate c) (L.S.mvPEqEval w a P E)]
  have zMod_4 := (lamAux_85 L.S P Z w a y₃ _ _ hP addBound).opTgt y₃ _ L.π (by rw [dist_self, zero_add])
    (by linarith)
  obtain ⟨E, hE⟩ := evalEqZero_3 P hP
  have hbdaryEq := (lamAux_85 L.S P Z w a y₃ _ _ hP zMod_4).reset Z' φ w' g L.π (100 * L.π) loc ⟨E, hE⟩ off
    shiftGt_2 (by linarith)
  have hAddEqBy_79 : 0 ≤ L.S.binBd (L.π + L.π + 100 * L.π) := by
    unfold SubRead.binBd; positivity
  have hAddEq_184 := h.arithmeticOrder.2.2.2.2.2 (L.π + L.π + 100 * L.π) (by linarith) (by linarith)
  have hCardEqSqrt : (Fintype.card 𝒜' : ℝ) ≤ L.N := by exact_mod_cast card
  have step : (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * L.S.binBd (L.π + L.π + 100 * L.π) ≤ L.U * L.N * L.S.binBd (L.π + L.π + 100 * L.π) := by
    have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
    gcongr
  have e2 := lamLeTransLe h
  refine (lamAux_85 L.S P Z' w' a (g • y₃) _ _ hP hbdaryEq).opTgt (g • y₃) (e + L.ε / 2) _
    (by rw [dist_self, zero_add]; linarith) le_rfl
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M53739
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
namespace ArithCond_8
variable {A : SmMask} {n : ℕ}
/-- 改写后证明 BinFm.IntStep (L2F.ofLatEl U : A.M.F) 1。 -/ theorem supportMonom_30 (U : A.M.Sub Unit) : BinFm.IntStep (L2F.ofLatEl U : A.M.F) 1 := by
  refine ⟨fun a => ?_, L2F.stepEqTop U (by norm_num), L2F.stepEqBot3 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [L2F.stepEqBot2, h₀, h₁]
/-- 改写后证明 A.D ((N : ℝ≥0) • y) = N * A.D y。 -/ theorem mulEq_426 (N : ℕ) (y : A.M.F) : A.D ((N : ℝ≥0) • y) = N * A.D y := by
  have e := A.natAbsEqMul2 (N : ℝ≥0) 0 y
  rw [L2F.natAbsEqX] at e
  rw [e, NNReal.coe_natCast]
/-- 求出 radius (A.toGsGeo.actFil g y).negShift 的等价表达式。 -/ theorem isoEqEq3 (g : sgEquiv) (y : A.M.F) : radius (A.toGsGeo.actFil g y).negShift = radius y.negShift := by
  have e : (A.toGsGeo.actFil g y).negShift = A.toGsGeo.actFil g y.negShift := by
    rw [L2F.negShift, A.toGsGeo.sgMatEq]; rfl
  rw [e, RMA.radius, RMA.radius, ← (A.toGsGeo.isoAux2 g).dist_eq y.negShift 0, A.toGsGeo.exFilter]
end ArithCond_8
namespace RealDep.LamLowDepData
variable {A : SmMask} {n : ℕ} {K : RealDep A n} (h : K.LamLowDepData)
include h
/-- 逐步推得 K.S.lamBinEnt ≤ K.D₀。 -/ private theorem divLeSelfValuePosLe_2 : K.S.lamBinEnt ≤ K.D₀ :=
  h.lamBinEnt.trans ((div_le_self h.valuePos_3.le (h.oneLeLam 60)).trans h.low.2.2.1)
set_option maxRecDepth 8192 in
/-- 逐步推得 K.S.SmH y。 -/ private theorem hcMono {c : ℕ} {y : A.M.F} (hy : K.SubmodCond_8 c y) (hc : c ≤ K.Q ^ 200) :
    K.S.SmH y := by
  obtain ⟨xEqZero, hI, hD⟩ := hy
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 200 := by exact_mod_cast hc
  have real37 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.matrixZModEqPow
  refine ⟨xEqZero, hI.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1), hD.trans ?_⟩
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.valuePos_12.le
    _ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.powBd2 200).le real37) h.valuePos_12.le
    _ ≤ K.S.TrdegOverCondition := h.low.2.1
/-- 逐步推得 K.S.SmH y。 -/ private theorem ackBoundCastNonneg {y : A.M.F} (hy : K.SubmodSubmodCondCond y) : K.S.SmH y := by
  obtain ⟨xEqZero, hI, hD⟩ := hy
  have ackBd4 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have q : K.Q ^ 10 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.hLe_4; omega) (by norm_num)
  refine ⟨xEqZero, hI.mono ((Nat.mul_le_mul_right _ q).trans h.low.1), hD.trans ?_⟩
  calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.relLe (by norm_num)) ackBd4)
          h.valuePos_12.le
    _ ≤ K.S.TrdegOverCondition := h.low.2.1
/-- 逐步推得 LowMidMonoBotData K。 -/ private theorem valuePosAckBound (transfer : HtTransferA) : LowMidMonoBotData K := by
  have D0Aux := h.valuePos_12
  have ackBd4 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have real37 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.matrixZModEqPow
  have lamBinEnt := h.divLeSelfValuePosLe_2
  refine ⟨fun c y hy hc => h.hcMono hy hc, ?mid, fun y hy => h.ackBoundCastNonneg hy, ?mono, ?mv, ?box, ?smul, ?cardGt2, ?step, ?ind, ?zero⟩
  case mid =>
    intro c y hy hc
    obtain ⟨xEqZero, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨xEqZero, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' D0Aux.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.powBd2 10).le real37) D0Aux.le
  case mono =>
    intro c c' y hy hcc
    obtain ⟨xEqZero, hI, hD⟩ := hy
    exact ⟨xEqZero, hI.mono (Nat.mul_le_mul_right _ hcc), hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) D0Aux.le)⟩
  case mv =>
    intro g y xEqZero
    have hD : A.D (g • y) = A.D y := A.actAbsEq g xEqZero
    refine ⟨hD, ArithCond_8.isoEqEq3 g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, hDy⟩ := hy
      exact ⟨xEqZero.valStrictBd g, TransIsLtOne.mapTopBot hI g, hD ▸ hDy⟩
    · obtain ⟨-, hI, hDy⟩ := hy
      exact ⟨xEqZero.valStrictBd g, TransIsLtOne.mapTopBot hI g, hD ▸ hDy⟩
    · obtain ⟨-, hI, hDy⟩ := hy
      exact ⟨xEqZero.valStrictBd g, TransIsLtOne.mapTopBot hI g, hD ▸ hDy⟩
  case box =>
    intro c c' y y' hy hy' hcc
    have q : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.hLe_4; omega) (by norm_num)
    have hc : c ≤ K.Q ^ 200 := by omega
    have hc' : c' ≤ K.Q ^ 200 := by omega
    have hB := (transfer K.S y y' (h.hcMono hy hc) (h.hcMono hy' hc')).1
    obtain ⟨xEqZero, hI, hD⟩ := hy
    obtain ⟨closeA, hI', hD'⟩ := hy'
    refine ⟨xEqZero.box closeA, (hI.box hI').mono ?_, ?_⟩
    · rw [← add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨xEqZero, hI, hD⟩ := hy
    refine ⟨xEqZero.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [ArithCond_8.mulEq_426, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case cardGt2 =>
    intro y hy
    obtain ⟨xEqZero, hI, hD⟩ := hy
    refine ⟨xEqZero.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, ArithCond_8.mulEq_426]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2.1
  case step =>
    intro c y l hy
    obtain ⟨xEqZero, hI, hD⟩ := hy
    exact ⟨xEqZero.2 l, (K.S.bGt.box.step y _ l xEqZero hI).trans hD⟩
  case ind =>
    intro N T x hT hdegAux hN hx
    have hOneLeLog := h.hcMono hx (h.oneLePow 200)
    obtain ⟨fx, hIdealDistinct, hDx⟩ := hx
    have prA : A.IsFinGenerated ((N : ℝ≥0) • L2F.ofLatEl T) := (SmMask.IsFinGenerated.adjTop hT).smul _
    have hSupportMonomEq : BinFm.IntStep ((N : ℝ≥0) • L2F.ofLatEl T : A.M.F) (N * 1) := (ArithCond_8.supportMonom_30 T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have hSubmonoidEq : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.powBd2 9).le D0Aux.le
    have hValEqOne : A.D ((N : ℝ≥0) • L2F.ofLatEl T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [ArithCond_8.mulEq_426, A.degE]
      calc (N : ℝ) * -A.idlEqP T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_left hdegAux (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' hSubmonoidEq
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have hMulEqZeroE : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.relLe (by norm_num)) ackBd4) D0Aux.le
    have hAevalNeZero_4 : 2 ≤ K.Q ^ 10 := le_trans (by norm_num) (h.powBoundAux_13 (i := 0) (j := 10) (by norm_num))
    have hPowEqLeMulOfPosLeft_2 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    have boundedDegree_139 : K.SubmodSubmodCondCond ((N : ℝ≥0) • L2F.ofLatEl T) := ⟨prA, hSupportMonomEq.mono (by rw [mul_one]; exact hN.trans hPowEqLeMulOfPosLeft_2), hValEqOne.trans hMulEqZeroE⟩
    refine ⟨boundedDegree_139, ?_⟩
    have hB := (transfer K.S x _ hOneLeLog (h.ackBoundCastNonneg boundedDegree_139)).1
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ hAevalNeZero_4
    refine ⟨fx.box prA, (hIdealDistinct.box hSupportMonomEq).mono (by omega), ?_⟩
    have colEqMemValSubring : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := le_mul_of_one_le_left D0Aux.le (one_le_mul_of_one_le_of_one_le (h.oneLeLam 9) real37)
    have hPowEqBy_90 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
      have e := h.powLeF (i := 9) (j := 10) (by norm_num)
      calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
        _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e ackBd4) D0Aux.le
    rw [Nat.cast_one, one_mul] at hDx
    linarith
  case zero =>
    refine ⟨SmMask.IsFinGenerated.aevalIff, by rw [zero_mul]; exact BinFm.IntStep.aevalIff, ?_⟩
    rw [A.depEqOne, Nat.cast_zero, zero_mul]
end RealDep.LamLowDepData
/-- 由 transfer 推出 HeightTransferDepCondCond_4。 -/ theorem transferAux : HeightTransferDepCondCond_4 := fun transfer _ _ _ h => h.valuePosAckBound transfer
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M48327
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits
open Arithmetic.E (sm16 LocMes saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId SmLiftH)
namespace SubmodCardCond_5
variable {A : SmMask} {n : ℕ}
/-- 逐步推得 S.FamA Z p'。 -/ theorem famAux_5 {S : SubRead A n} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → sm16}
    {p p' : ℝ} (h : S.FamA Z p) (hp : p ≤ p') : S.FamA Z p' := fun P hP =>
  (h P hP).imp fun _ hE => ⟨hE.1, hE.2.trans hp⟩
/-- 求出 Fintype.card (σ × K.C) 的等价表达式。 -/ theorem cardEq_58 (K : RealDep A n) (σ : Type) [Fintype σ] :
    Fintype.card (σ × K.C) = Fintype.card σ * 2 ^ K.r := by
  simp [Fintype.card_prod, Fintype.card_finset]
/-- 以 K.π / 4 为上界。 -/ theorem expBound_78 {K : RealDep A n} (h : K.LamLowDepData) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r) :
    2 * c * Real.exp (n * K.S.real18 - K.realAux_2) ≤ K.π / 4 := by
  have he := (Real.exp_pos (n * K.S.real18 - K.realAux_2)).le
  have hQ : 8 * (K.Q : ℝ) ^ 60 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.powLeF (i := 60) (j := 80) (by norm_num), h.powBd2 60]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc 2 * c * Real.exp (n * K.S.real18 - K.realAux_2) * 4 = 8 * c * Real.exp (n * K.S.real18 - K.realAux_2) := by ring
    _ ≤ 8 * ((K.Q : ℝ) ^ 60 * 2 ^ K.r) * Real.exp (n * K.S.real18 - K.realAux_2) := by gcongr
    _ = 8 * (K.Q : ℝ) ^ 60 * (2 ^ K.r * Real.exp (n * K.S.real18 - K.realAux_2)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.real18 - K.realAux_2)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.real18 - K.realAux_2) := by ring
    _ ≤ K.π := h.arithmeticOrder.2
/-- 给出 2 * c * Real.exp (-K.realAux_2) 的上界。 -/ theorem expLePow_6 {K : RealDep A n} (h : K.LamLowDepData) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r) :
    2 * c * Real.exp (-K.realAux_2) ≤ K.π / (K.Q : ℝ) ^ 20 := by
  have hl : (0 : ℝ) ≤ n * K.S.real18 := mul_nonneg (Nat.cast_nonneg n) h.logDetEqMax.2.1
  have he : Real.exp (-K.realAux_2) ≤ Real.exp (n * K.S.real18 - K.realAux_2) := Real.exp_le_exp.2 (by linarith)
  have he0 := (Real.exp_pos (-K.realAux_2)).le
  have hQ : 2 * (K.Q : ℝ) ^ 35 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.powLeF (i := 35) (j := 80) (by norm_num), h.powBd2 35]
  rw [le_div_iff₀ (h.powBd2 20)]
  calc 2 * c * Real.exp (-K.realAux_2) * (K.Q : ℝ) ^ 20
        ≤ 2 * ((K.Q : ℝ) ^ 15 * 2 ^ K.r) * Real.exp (n * K.S.real18 - K.realAux_2) * (K.Q : ℝ) ^ 20 := by
          have := h.powBd2 20
          gcongr
    _ = 2 * (K.Q : ℝ) ^ 35 * (2 ^ K.r * Real.exp (n * K.S.real18 - K.realAux_2)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.real18 - K.realAux_2)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.real18 - K.realAux_2) := by ring
    _ ≤ K.π := h.arithmeticOrder.2
/-- 用线性估计证明 K.π / (K.Q : ℝ) ^ 20 ≤ K.π / 4。 -/ theorem powBoundAux_370 {K : RealDep A n} (h : K.LamLowDepData) : K.π / (K.Q : ℝ) ^ 20 ≤ K.π / 4 :=
  div_le_div_of_nonneg_left h.arithmeticOrder.1.le (by norm_num)
    (by linarith [h.powLeF (i := 0) (j := 20) (by norm_num)])
end SubmodCardCond_5
set_option maxRecDepth 8192 in
open SubmodCardCond_5 in
/-- 分情况证明条件 ArithCondTypCond_2。 -/ theorem submodCard_6 : ArithCondTypCond_2 := by
  intro hB A n K hK
  have hfam : ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → sm16) (z : 𝒜 → ℝ) (i : ℕ), LocMes Z z 0 → (∀ α, K.realAux_2 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i →
        K.S.FamA Z (i * K.π) ∧ K.S.FamA Z (K.π / 4) := by
    intro 𝒜 _ _ Z z i hZImpl hz hc hi
    have hc' : (Fintype.card 𝒜 : ℝ) ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r := by exact_mod_cast hc
    have h4 := famAux_5 ((hB Z z K.realAux_2 hZImpl).1 K.S hz) (expBound_78 hK hc')
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨famAux_5 h4 ?_, h4⟩
    nlinarith [hK.arithmeticOrder.1]
  refine ⟨hfam, ?_⟩
  intro σ _ _ Z z hZImpl hσ
  have hcard : ((Fintype.card (σ × K.C) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r := by
    rw [cardEq_58]
    push_cast
    gcongr
    exact_mod_cast hσ
  suffices mvPDvdEval : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), SmLiftH top bot → (∀ β, K.realAux_2 ≤ z (bot β)) →
      (∀ β I, |(c β I : ℝ)| * Real.exp (z (bot β) + K.realAux_2) ≤ Real.exp (z (top β) - K.exMvPEval I)) → ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (eNNRealId (topBot_2 top bot c) Z) (K.π / (K.Q : ℝ) ^ 20) by
    refine ⟨fun _ i hi => (hfam Z (K.filterAux_4 z) i hZImpl (fun _ => le_max_left _ _) ?_ hi).1, fun α γ u hαγ hγ hu => ?_,
      fun top bot c hs hz hc => (mvPDvdEval top bot c hs hz hc).imp fun _ hg => hg.trans (powBoundAux_370 hK)⟩
    · rw [cardEq_58]
      exact Nat.mul_le_mul_right _ (hσ.trans (Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num)))
    · have he : topBot_2 (fun _ : Unit => α) (fun _ => γ) (fun _ => (Pi.single ∅ u : K.C → ℤ)) = updateTopUpdate (updateTop α γ u) := by
        funext v ⟨a, I⟩
        by_cases hI : I = ∅ <;> by_cases hl : a = α <;> simp [topBot_2, updateTopUpdate, updateTop, hI, hl, eq_comm (a := α)]
      refine he ▸ mvPDvdEval _ _ _ ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩ (fun _ => hγ) fun _ I => ?_
      by_cases hI : I = ∅
      · simpa [hI, RealDep.exMvPEval] using hu
      · simpa [hI] using (Real.exp_pos _).le
  · intro B _ top bot c hs hz hc
    have hsum : ∀ (v : σ × K.C → ℤ) (l : σ × K.C) (β₀ : B), top β₀ = l.1 → (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = c β₀ l.2 * v (bot β₀, ∅) := by
      intro v l β₀ h₀
      rw [Finset.sum_eq_single β₀ (fun β _ hβ => ite_eq_right fun h => hβ (hs.1 (h.trans h₀.symm)))
        (by simp)]
      exact ite_eq_left h₀
    have hnone : ∀ (v : σ × K.C → ℤ) (l : σ × K.C), (¬∃ β, top β = l.1) → (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = 0 := fun v l h =>
      Finset.sum_eq_zero fun β _ => ite_eq_right fun hβ => h ⟨β, hβ⟩
    have hDepPos_3 : ∀ l : σ × K.C, DependsOn (fun v : σ × K.C → ℤ =>
        ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0)
          {l : σ × K.C | ∃ β, top β = l.1}ᶜ := by
      intro l v w hvw
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs
      · rw [hvw (bot β, ∅) (by simpa using fun β' => hs.2 β' β)]
      · rfl
    have hbdAux : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.filterAux_4 z β)) → ∀ l : σ × K.C,
        |((∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0 : ℤ) : ℝ)| ≤
          Real.exp (K.filterAux_4 z l - K.realAux_2) := by
      intro v hvAux l
      by_cases hl : ∃ β, top β = l.1
      · obtain ⟨β₀, h₀⟩ := hl
        rw [hsum v l β₀ h₀]
        have hb := hvAux (bot β₀, ∅)
        have hcb := hc β₀ l.2
        rw [show K.filterAux_4 z (bot β₀, ∅) = z (bot β₀) by simp [RealDep.filterAux_4, RealDep.exMvPEval, hz β₀]] at hb
        calc |((c β₀ l.2 * v (bot β₀, ∅) : ℤ) : ℝ)|
              = |(c β₀ l.2 : ℝ)| * |(v (bot β₀, ∅) : ℝ)| := by push_cast; exact abs_mul _ _
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀)) := by gcongr
          _ = |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + K.realAux_2) * Real.exp (-K.realAux_2) := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel_right]
          _ ≤ Real.exp (z (top β₀) - K.exMvPEval l.2) * Real.exp (-K.realAux_2) := by gcongr
          _ ≤ Real.exp (K.filterAux_4 z l - K.realAux_2) := by
              rw [← Real.exp_add, h₀]
              exact Real.exp_le_exp.2 (sub_le_sub_right (le_max_right _ _) _)
      · rw [hnone v l hl]; simpa using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.filterAux_4 z) K.realAux_2 hZImpl).2 {l | ∃ β, top β = l.1}
      (fun v l => ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) hDepPos_3
      (fun v l hl => hnone v l hl) hbdAux
    exact ⟨g, hg.trans (expLePow_6 hK hcard)⟩
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M50470
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.E (sm16)
open Arithmetic.G (InrD mat2)
namespace DepPrimesCond
variable {A : SmMask} {n : ℕ} {ι : Type}
/-- 分情况证明updateTopUpdate的等式。 -/ theorem depAux_106 {σ : Type} {r : ℕ} (φ ψ : (σ → ℤ) → σ → ℤ) : updateTopUpdate (r := r) (ψ ∘ φ) = updateTopUpdate ψ ∘ updateTopUpdate φ := by
  funext v l
  by_cases h : l.2 = ∅ <;> simp [updateTopUpdate, h]
/-- 分情况证明updateTopUpdate的等式。 -/ theorem depAux_121 {σ : Type} {r : ℕ} : updateTopUpdate (r := r) (id : (σ → ℤ) → σ → ℤ) = id := by
  funext v ⟨α, I⟩
  by_cases h : I = ∅ <;> simp [updateTopUpdate, h]
section
variable (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
/-- 用toLexA定义 depAux_54。 -/ def depAux_54 (u : ℤ) (c : InrD dep → ℕ) (v : toLexA K dep → ℤ) : toLexA K dep → ℤ
  | .inl x => if top K τ (G.InrD.submatId x.1) ≤ c x.1 + x.2 then depAux_8 K dep τ u v (.inl x) else v (.inl x)
  | .inr x => v (.inr x)
variable {K dep τ}
/-- 逐点验证 depAux_54 K dep τ u 0 = id。 -/ theorem depEqId (u : ℤ) : depAux_54 K dep τ u 0 = id := by
  funext v x
  cases x with
  | inl x => simp +contextual [depAux_54, depAux_8, not_lt.2]
  | inr x => rfl
/-- 逐点验证左端表达式等于 depAux_8 K dep τ u。 -/ theorem depEq_91 (u : ℤ) : depAux_54 K dep τ u (fun β => top K τ (G.InrD.submatId β)) = depAux_8 K dep τ u := by
  funext v x
  cases x with
  | inl x => exact if_pos (Nat.le_add_right _ _)
  | inr x => rfl
variable [Fintype ι] (bGt : RangeInclusionDepDepData K dep τ)
include bGt
/-- 借助整数运算证明和式的比较关系。 -/ theorem depEqRange_2 (u : ℤ) (c : InrD dep → ℕ) (v : toLexA K dep → ℤ) (β : InrD dep) {i : ℕ}
    (hT : i ≤ top K τ (G.InrD.submatId β)) : depAux_54 K dep τ u c v (zGtSub K dep τ β i) = if i ≤ c β then ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (zGtSub K dep τ β k) else v (zGtSub K dep τ β i) := by
  cases i with
  | zero => simp [depAux_54, zGtSub]
  | succ j =>
    obtain ⟨x, hx⟩ : ∃ x, zGtSub K dep τ β (j + 1) = .inl x := ⟨_, rfl⟩
    obtain ⟨rfl, -, e⟩ := bGt.hDepEqInl_3 _ _ x hT hx
    simp only [hx, depAux_54, depAux_8, ← e, Nat.add_le_add_iff_right, Nat.add_sub_cancel, show (x.2 : ℕ) < j + 1 + x.2 by omega, ↓reduceIte]
/-- 求出 depAux_54 K dep τ u (c + Pi.single β 1) 的等价表达式。 -/ theorem depEqUpdateTop [DecidableEq ι] (u : ℤ) (c : InrD dep → ℕ) (β : InrD dep)
    (hc : c β + 1 ≤ top K τ (G.InrD.submatId β)) : depAux_54 K dep τ u (c + Pi.single β 1) = updateTop (zGtSub K dep τ β (c β + 1)) (zGtSub K dep τ β (c β)) u ∘ depAux_54 K dep τ u c := by
  funext v x
  simp only [Function.comp_apply, updateTop]
  by_cases hx : x = zGtSub K dep τ β (c β + 1)
  · subst hx
    rw [Function.update_self, depEqRange_2 bGt u c v β hc, depEqRange_2 bGt u _ v β hc, depEqRange_2 bGt u c v β (by omega), if_pos (by simp), if_neg (by omega), if_pos le_rfl,
      Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      refine if_congr ?_ rfl rfl
      by_cases hb : x.1 = β
      · subst hb
        have hNeA : top K τ (G.InrD.submatId x.1) ≠ c x.1 + 1 + x.2 := fun he => hx (by
          rw [← bGt.hDepEqInl x (by omega), he, Nat.add_sub_cancel])
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      · simp [hb]
end
/-- 用归纳法证明和式的比较关系。 -/ theorem sumEqDep [Fintype ι] [DecidableEq ι] (depAux_138 : PrimesLocCond) {K : RealDep A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (bGt : RangeInclusionDepDepData K dep τ) {q : Nat.Primes}
    (Z : toLexA K dep × K.C → sm16) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (hZImpl : ∀ α, Loc (Z α))
    (hstepA : ∀ (β : InrD dep) (i : ℕ), i + 1 ≤ top K τ (G.InrD.submatId β) → SgSm Z pt (updateTopUpdate (updateTop (zGtSub K dep τ β (i + 1)) (zGtSub K dep τ β i) u)) p δ) :
    ∀ (N : ℕ) (c : InrD dep → ℕ), (∀ β, c β ≤ top K τ (G.InrD.submatId β)) → ∑ β, c β = N → SgSm Z pt (updateTopUpdate (depAux_54 K dep τ u c)) (N * p) (N * δ) := by
  obtain ⟨hidAux, -, hcomp, -⟩ := depAux_138 Z pt hZImpl
  intro N
  -- 对 N 作归纳，分别处理初始情形与归纳步骤。
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [depEqId, depAux_121] using hidAux
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra hallAux
      push Not at hallAux
      simp [hallAux] at hsum
    set c₀ := Function.update c β (c β - 1) with hc₀
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have hInfinitePlaceEqLog : ∑ β', c₀ β' = N := by
      have := hsum
      rw [hsplit] at this
      simpa [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using this
    have hTopEqBy : ∀ β', c₀ β' ≤ top K τ (G.InrD.submatId β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have hAddEq_53 : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ top K τ (G.InrD.submatId β) := hAddEq_53 ▸ hle β
    have algMap147 := hcomp _ _ _ _ _ _ (ih c₀ hTopEqBy hInfinitePlaceEqLog) (hstepA β (c₀ β) htop)
    rw [← depAux_106, ← depEqUpdateTop bGt u c₀ β htop, ← hsplit] at algMap147
    convert algMap147 using 1 <;> push_cast <;> ring
end DepPrimesCond
open DepPrimesCond in
/-- 逐步推得条件 DepCondCond_10。 -/ theorem depHshape : DepCondCond_10 := by
  intro hLtAux_13 depAux_138 A n ι _ _ K dep τ hPreEq hshapeImpl q Z pt u p δ hZImpl hp hδ hstepA
  have bGt := hLtAux_13 K dep τ hPreEq hshapeImpl
  obtain ⟨-, hmono, -, -⟩ := depAux_138 Z pt hZImpl
  have hN : ∑ β : InrD dep, top K τ (G.InrD.submatId β) ≤ K.Q ^ 15 :=
    calc ∑ β : InrD dep, top K τ (G.InrD.submatId β) ≤ ∑ _β : InrD dep, (K.Q ^ 13 + 1) := Finset.sum_le_sum fun β _ => (bGt.top_mem _).2.2.1
      _ = Fintype.card (DepMatrixCarrier K dep) := by simp [DepMatrixCarrier, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := bGt.card.2.1
  have hN' : ((∑ β : InrD dep, top K τ (G.InrD.submatId β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have algMap147 := sumEqDep depAux_138 bGt Z pt u hZImpl (fun β i hi => hstepA β i hi) _
    (fun β => top K τ (G.InrD.submatId β)) (fun _ => le_rfl) rfl
  rw [depEq_91] at algMap147
  exact hmono _ _ _ _ _ algMap147 (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M37487
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
omit [Fintype ι] in
/-- 改写后证明 algMap K dep τ (β, false) = .inl (β, 0)。 -/ private theorem depEqInl_9 (β : InrD dep) : algMap K dep τ (β, false) = .inl (β, 0) := by
  obtain ⟨c, hc⟩ : ∃ c, top K τ (G.InrD.submatId β) = c + 1 :=
    Nat.exists_eq_succ_of_ne_zero ((Nat.succ_pos _).trans_le (le_max_left _ _)).ne'
  show zGtSub K dep τ β (top K τ (G.InrD.submatId β)) = _
  rw [hc, zGtSub, hc, Nat.sub_self]
  rfl
omit [Fintype ι] in
/-- 求出 depAux_8 K dep τ u w (.inl (β, 0)) 的等价表达式。 -/ private theorem depEqRange_3 (u : ℤ) (β : InrD dep) (w : toLexA K dep → ℤ) :
    depAux_8 K dep τ u w (.inl (β, 0)) = (∑ k ∈ Finset.range (top K τ (G.InrD.submatId β)),
      u ^ (top K τ (G.InrD.submatId β) - (k + 1)) * w (zGtSub K dep τ β (k + 1))) + u ^ top K τ (G.InrD.submatId β) * w (.inr (β, false)) :=
  (if_pos ((Nat.succ_pos _).trans_le (le_max_left _ _))).trans (Finset.sum_range_succ' _ _)
section REqIsGaloisTheory
variable [DecidableEq ι]
/-- 求出 depAux_21 K dep y v (.inl x, c) 的等价表达式。 -/ private theorem depEqInl (y : ι → K.C → ℤ) (v : toLexA K dep × K.C → ℤ) (x : DepMatrixCarrier K dep)
    (c : K.C) : depAux_21 K dep y v (.inl x, c) = v (.inl x, c) := by
  simp [depAux_21, topBot_2]
/-- 求出 depAux_21 K dep y v (.inr (β, false), c) 的等价表达式。 -/ private theorem depEqInr (y : ι → K.C → ℤ) (v : toLexA K dep × K.C → ℤ)
    (β : InrD dep) (c : K.C) : depAux_21 K dep y v (.inr (β, false), c) = v (.inr (β, false), c) + y (G.InrD.submatId β) c * v (.inr (β, true), ∅) := by
  simp [depAux_21, topBot_2]
/-- 求出 depAux_21 K dep y v (.inr (β, true), c) 的等价表达式。 -/ private theorem depEqInr_2 (y : ι → K.C → ℤ) (v : toLexA K dep × K.C → ℤ)
    (β : InrD dep) (c : K.C) : depAux_21 K dep y v (.inr (β, true), c) = v (.inr (β, true), c) := by
  simp [depAux_21, topBot_2]
/-- 逐点验证dep11的等式。 -/ private theorem depEq_42 (hR : RangeInclusionDepDepData K dep τ) (z : ι → K.C → ℤ)
    (v : toLexA K dep × K.C → ℤ) : dep11 K dep τ z v ∘ Prod.map (algMap K dep τ) id = matrixDep_3 K dep z (v ∘ Prod.map (algMap K dep τ) id) := by
  funext ⟨α, c⟩
  simp only [Function.comp_apply, Prod.map, id, dep11, matrixDep_3, topBot_2, hR.injectiveAux_2.eq_iff]
  rfl
/-- 分情况证明乘方的等式。 -/ private theorem depEq_31 (u : ℤ) (y : ι → K.C → ℤ) (v : toLexA K dep × K.C → ℤ) (hy : ∀ l I, I ≠ ∅ → y l I = 0) :
    updateTopUpdate (depAux_8 K dep τ u) (depAux_21 K dep y v) ∘ Prod.map (algMap K dep τ) id =
      matrixDep_3 K dep (fun l I => y l I * u ^ top K τ l) (updateTopUpdate (depAux_8 K dep τ u) v ∘ Prod.map (algMap K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    have hsum : ∀ β' : InrD dep, ((β', false) : mat2 dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, updateTopUpdate, matrixDep_3, topBot_2, hsum, depEqInl_9, depEqRange_3, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hc : c = ∅
    · simp only [hc, ite_true, zGtSub, depEqInl, depEqInr, algMap, depAux_8]
      ring
    · simp [hc, depEqInl, hy _ c hc]
  | true =>
    simp only [Function.comp_apply, Prod.map, id, updateTopUpdate, matrixDep_3, topBot_2, algMap, depAux_8, depEqInr_2]
    simp
end REqIsGaloisTheory
/-- 由 hR 推出 DepCondHeightTransferCond_6。 -/ theorem depDepEq_2 : DepCondHeightTransferCond_6 := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : RangeInclusionDepDepData K dep τ := hR K dep τ hN hS
  exact ⟨depEq_42 h, fun y v x c => depEqInl y v x c, depEq_31, fun u β =>
    ⟨fun w => ∑ k ∈ Finset.range (top K τ (G.InrD.submatId β)), u ^ (top K τ (G.InrD.submatId β) - (k + 1)) *
      w (β, Fin.ofNat _ (top K τ (G.InrD.submatId β) - (k + 1))), fun v => depEqInl_9 (K := K) (τ := τ) β ▸ depEqRange_3 u β v⟩⟩
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

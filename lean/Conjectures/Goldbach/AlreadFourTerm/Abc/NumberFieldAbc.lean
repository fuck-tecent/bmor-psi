import Conjectures.Goldbach.AlreadFourTerm.Abc.ExclusionBounds
import Conjectures.Goldbach.AlreadFourTerm.Abc.IteratedWeights
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M67123 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
private theorem negAddRevEq_2 {L : Type*} [CRL L] (u w : L2F L) : (APF.RMA.box (u.negShift) (w.negShift)) = ((APF.RMA.box (u) (w))).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]
theorem mulLePow_29 {Q m t c : ℝ} (hQ : 0 < Q) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (hc : 2 * c ≤ 2 * m / Q ^ 60 + m ^ 2 * t ^ 2 / Q ^ 24) :
    √(2 * c) ≤ m * (2 / Q ^ 30 + t / Q ^ 12) := by
  set a : ℝ := 1 / Q ^ 30 with ha
  set b : ℝ := 1 / Q ^ 12 with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0Aux : 0 ≤ b := by positivity
  have e₁ : 2 * m / Q ^ 60 = 2 * m * a ^ 2 := by
    rw [ha, div_pow, one_pow, ← pow_mul]; ring
  have e₂ : m ^ 2 * t ^ 2 / Q ^ 24 = m ^ 2 * t ^ 2 * b ^ 2 := by
    rw [hb, div_pow, one_pow, ← pow_mul]; ring
  have e₃ : m * (2 / Q ^ 30 + t / Q ^ 12) = m * (2 * a + t * b) := by rw [ha, hb]; ring
  rw [e₃]
  have hm0 : 0 ≤ m := by linarith
  have hnn : 0 ≤ m * (2 * a + t * b) := by positivity
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hnn)
  rw [e₁, e₂] at hc
  have p₁ : 2 * m * a ^ 2 ≤ 4 * m ^ 2 * a ^ 2 := by
    have : m ≤ 2 * m ^ 2 := by nlinarith
    nlinarith [sq_nonneg a]
  have p₂ : 0 ≤ 4 * m ^ 2 * a * b * t := by positivity
  nlinarith [p₁, p₂]
theorem varArithDep_3 : DepCondCond_5 := by
  intro varArith liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_44 liouvilleAux_3
  intro A d n ι _ _ K dep τ hK hS R q m hg ω hω hclAux x hx
  have hR := liouvilleAux K dep τ hK hS
  have hG := liouvilleAux_4 K dep τ hK hS
  have L := liouvilleAux_2 K hK (mat2 dep)
  have evalEqZero_3 := (liouvilleAux_44 K hK R.F R.F (logLeRk2 K dep ∘ algMap K dep τ) 1 R.depFilter
    (fun α => (hR.size (algMap K dep τ α)).2) hR.card.2.2).2.1
  have hΘ : K.ssrMvP R.F (polyMvP K dep τ ω) (R.Θ ω) (K.erA 60) 100 1 := R.depMatrix ω
  have hxNAux := L.smul _ _ _ _ _ _ (K.Q ^ 13) hx
  have hLtOfLeOfLtEq_3 : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have h₁ := hK.powBoundAux_13 (i := 23) (j := 59) (by norm_num)
    have h₂ := hK.oneLePow 23
    have h₃ : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num)
    have h₄ : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    rw [h₄]; linarith
  have hMulEqZeroE : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.powBoundAux_13 (by norm_num)
  have q0 : 1 + 1 ≤ K.Q ^ 59 := le_trans (by norm_num) (le_trans hK.hLe_4 (Nat.le_self_pow (by norm_num) _))
  have hLiouvilleEq := liouvilleAux_3 K hK R.F _ _ _ _ _ _ 100 10 _ _ evalEqZero_3 hΘ hxNAux (by norm_num) (by norm_num) hLtOfLeOfLtEq_3
  have derivationRatFunc_2 := liouvilleAux_3 K hK R.F _ _ _ _ _ _ 10 10 _ _ evalEqZero_3 hx hx (by norm_num) (by norm_num) hMulEqZeroE
  have hTotalDegreeEqBy_2 := liouvilleAux_3 K hK R.F _ _ _ _ _ _ 100 100 _ _ evalEqZero_3 hΘ hΘ (by norm_num) (by norm_num) q0
  have hOneDistinct_2 : ∀ β : InrD dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.InrD.submatId β) ≤ 1 := fun β => by
    refine ⟨zero_le_one, ?_⟩
    rcases hω (G.InrD.submatId β) with h | h <;> rw [h]
    exacts [hS.tau _, zero_le_one]
  have subA6 := (hG.depAux_13 1 0 (fun β => ω (G.InrD.submatId β)) hOneDistinct_2).1
  simp only [Nat.cast_one, one_smul, one_mul] at subA6
  have hRealEq_3 := hG.realAux_19 ω hω
  have hLam_6 := hG.hDepLeLam ω
  have hQ := hK.leTransOnePosLe
  have hAevalGtElim : (K.Q : ℝ) ≠ 0 := hK.starPos.ne'
  have hlam := hK.lamBound_3
  have hJA := hK.valuePos_3
  have hL0Aux := hK.valuePos_8
  have hZeroLeEq := (hK.powLeLeOneInvPosLe (Nat.zero_le 60)).trans_eq RealDep.LamLowDepData.lamEq_3
  have hZeroLeEq_3 := (hK.powLeLeOneInvPosLe (Nat.zero_le 50)).trans_eq RealDep.LamLowDepData.lamEq_3
  have hZeroLeEq_4 := (hK.powLeLeOneInvPosLe (Nat.zero_le 37)).trans_eq RealDep.LamLowDepData.lamEq_3
  have hLamNonneg_2 : 0 ≤ K.lam := hK.lamStrictBd.le
  have hLamEqBy_10 : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := by
    have := hK.powLeF (i := 0) (j := 2) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this hLamNonneg_2
  have hLamEqBy_8 : 100 * K.lam ≤ (K.Q : ℝ) ^ 14 * K.lam := by
    have := hK.powLeF (i := 0) (j := 14) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this hLamNonneg_2
  have ctbleAlgNums : 100 * K.lam ≤ (K.Q : ℝ) * K.lam := mul_le_mul_of_nonneg_right hQ hLamNonneg_2
  have mat52 : ((K.Q ^ 13 : ℕ) : ℝ) * K.erA 50 = K.erA 37 := by
    rw [Nat.cast_pow]; exact hK.powEq_4 rfl
  have hnx : radius x.negShift ≤ K.Q * K.lam := by
    have := (abs_le.1 derivationRatFunc_2.2.2.1).2
    linarith
  have hnt : radius (R.Θ ω).negShift ≤ 8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) := by
    have := (abs_le.1 hTotalDegreeEqBy_2.2.2.1).2
    linarith
  have hD : dist (R.Θ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • x) ≤ 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have := (abs_le.1 hLiouvilleEq.1).2
    linarith
  have hdc : dist (R.Θ ω).negShift (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).negShift ≤ 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) :=
    (L2F.distBd2 (show APF.totalRank (A.M.Sub Unit) = 1 from A.mass) _ _).trans hD
  have isIntegralAux_183 : (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).negShift = ((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift := L2F.eqNeSimpEq _ _
  rw [isIntegralAux_183] at hdc
  have cN : (((K.Q ^ 13 : ℕ) : ℝ≥0) : ℝ) = (K.Q : ℝ) ^ 13 := by rw [NNReal.coe_natCast, Nat.cast_pow]
  have diffExp : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have hIntegrableEq : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (sub_le_self _ hK.logDetEqMax.1)
  have hValueNonneg_33 := hg.lo
  have real67 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.erA 11 * K.J := by
    simp only [RealDep.L, RealDep.LamLowDepData.lamEq_4]; field_simp <;> ring
  have hAddEqFromBlocks : K.L * (K.Q : ℝ) ^ 13 = K.J := by rw [mul_comm]; exact hK.powEq_14
  have hLam_3 : K.erA 11 ≤ K.erA 10 := hK.powLeLeOneInvPosLe (by norm_num)
  have hValuePosEq_2 := hK.valPos4 10
  have hValuePosEq := hK.valPos4 11
  have triA : radius (R.Θ ω).negShift ≤ (K.Q : ℝ) ^ 13 * radius x.negShift + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have h₁ : radius (R.Θ ω).negShift ≤ dist (R.Θ ω).negShift (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift) +
        radius (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift) := dist_triangle _ _ _
    rw [RMA.val3, cN] at h₁
    linarith
  refine ⟨?_, fun v => ?_⟩
  ·
    have hd : dist (R.sub19 q m ω) (R.homCoords q m) ≤ m * radius (R.Θ ω).negShift := by
      unfold DepSmDep.sub19 DepSmDep.homCoords
      rw [RMA.boxE]
      refine ((A.pl q).intgIdL _ _).1.trans_eq ?_
      rw [← negAddRevEq_2, dist_comm, RMA.dist4, L2F.eqNeSimpEq, RMA.val3, NNReal.coe_natCast]
    have h₁ := mul_le_mul_of_nonneg_left hd diffExp.le
    have h₂ : (m : ℝ) * Real.log (q : ℕ) * radius (R.Θ ω).negShift ≤ K.L * radius (R.Θ ω).negShift :=
      mul_le_mul_of_nonneg_right hIntegrableEq (valNN _)
    have h₃ := mul_le_mul_of_nonneg_left triA hL0Aux.le
    have h₄ : K.L * ((K.Q : ℝ) ^ 13 * radius x.negShift + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam)) =
        K.J * radius x.negShift + 8 / 10 * (K.erA 11 * K.J) := by
      rw [← real67, ← hAddEqFromBlocks]; ring
    have h₅ : K.erA 11 * K.J ≤ K.erA 10 * K.J := mul_le_mul_of_nonneg_right hLam_3 hJA.le
    have h₆ : 0 ≤ K.erA 11 * K.J := by positivity
    linarith
  ·
    unfold DepSmDep.sub19 DepSmDep.homCoords
    rw [RMA.boxE]
    have g1 := varArith.exact.g1 A q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [L2F.eqNeSimpEq, RMA.matE2, NNReal.coe_natCast] at g1
    have my : K.SubmodCond_8 1 R.y₀ := R.inlDep.1
    have mΘ : K.SubmodCond_8 1 (R.Θ ω) := (R.depMatrix ω).1
    have g2 := varArith.exact.g2 A d q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0) my.1 mΘ.1 my.2.1 mΘ.2.1
      (pow_pos (by linarith [hK.hLe_4]) _)
    rw [NNReal.coe_natCast] at g2
    have hLogEqBy_32 : ((K.Q ^ 24 : ℕ) : ℝ) = (K.Q : ℝ) ^ 24 := Nat.cast_pow _ _
    have hcol : A.scalarIm q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ 1 / (K.Q : ℝ) ^ 60 := hclAux.trans hK.tr.2
    have hm0 : (0 : ℝ) ≤ m := by linarith
    have hcd : 2 * contEqFderiv q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * radius (R.Θ ω).negShift ^ 2 / (K.Q : ℝ) ^ 24 := by
      have h₁ := g2.trans (mul_le_mul_of_nonneg_left (add_le_add hcol le_rfl) hm0)
      rw [hLogEqBy_32] at h₁
      have h₂ : (m : ℝ) * (1 / (K.Q : ℝ) ^ 60 + m * radius (R.Θ ω).negShift ^ 2 / (2 * (K.Q : ℝ) ^ 24)) * 2 =
          2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * radius (R.Θ ω).negShift ^ 2 / (K.Q : ℝ) ^ 24 := by
        field_simp <;> ring
      linarith
    have hsq := mulLePow_29 hK.starPos hm1 (valNN _) hcd
    have powEqMul : K.L * (2 / (K.Q : ℝ) ^ 30) = 2 * (K.J / (K.Q : ℝ) ^ 43) := by
      simp only [RealDep.L]; field_simp <;> ring
    have powEqMul2 : K.L * (8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12) = 8 / 10 * (K.erA 11 * K.J) := by
      simp only [RealDep.L, RealDep.LamLowDepData.lamEq_4]; field_simp <;> ring
    have hPowEqBy_48 : K.J / (K.Q : ℝ) ^ 43 ≤ K.erA 11 * K.J := by
      have h₁ : K.erA 43 * K.J = K.lam * (K.J / (K.Q : ℝ) ^ 43) := by rw [RealDep.LamLowDepData.lamEq_4]; ring
      have h₂ : 1 * (K.J / (K.Q : ℝ) ^ 43) ≤ K.lam * (K.J / (K.Q : ℝ) ^ 43) :=
        mul_le_mul_of_nonneg_right hlam (by positivity)
      have h₃ : K.erA 43 * K.J ≤ K.erA 11 * K.J := mul_le_mul_of_nonneg_right (hK.powLeLeOneInvPosLe (by norm_num)) hJA.le
      linarith
    have hS1 : 0 ≤ 2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12 := by
      have := valNN (R.Θ ω).negShift
      positivity
    have hS2 : (m : ℝ) * Real.log (q : ℕ) * (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12) ≤
        28 / 10 * (K.erA 11 * K.J) := by
      have h₁ := mul_le_mul_of_nonneg_right hIntegrableEq hS1
      have h₂ : radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12 ≤ 8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12 :=
        by gcongr
      have h₃ := mul_le_mul_of_nonneg_left h₂ hL0Aux.le
      have h₄ : K.L * (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12) =
          K.L * (2 / (K.Q : ℝ) ^ 30) + K.L * (radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12) := mul_add _ _ _
      linarith
    have hValLeOne := valNN v.negShift
    have hSquarefreeEq_2 : Real.log (q : ℕ) * (radius v.negShift * √(2 * contEqFderiv q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀))) ≤
        radius v.negShift * (28 / 10 * (K.erA 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg diffExp.le hValLeOne)
      have h₂ := mul_le_mul_of_nonneg_left hS2 hValLeOne
      calc Real.log (q : ℕ) * (radius v.negShift * √(2 * contEqFderiv q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀)))
          = Real.log (q : ℕ) * radius v.negShift * √(2 * contEqFderiv q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀)) := by ring
        _ ≤ Real.log (q : ℕ) * radius v.negShift *
            (m * (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12)) := h₁
        _ = radius v.negShift * ((m : ℝ) * Real.log (q : ℕ) *
            (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12)) := by ring
        _ ≤ _ := h₂
    have hip := RMA.matLeDist v.negShift (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).negShift (R.Θ ω).negShift
    rw [isIntegralAux_183, RMA.matE2, cN] at hip
    have hDistEqBy_5 : dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift) (R.Θ ω).negShift ≤ 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
      rw [dist_comm]; exact hdc
    have hI1 : (m : ℝ) * Real.log (q : ℕ) * (radius v.negShift * dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift) (R.Θ ω).negShift) ≤
        radius v.negShift * (8 / 10 * (K.erA 11 * K.J)) := by
      have h₁ := mul_le_mul hIntegrableEq (mul_le_mul_of_nonneg_left hDistEqBy_5 hValLeOne) (mul_nonneg hValLeOne dist_nonneg) hL0Aux.le
      calc _ ≤ K.L * (radius v.negShift * (8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam))) := h₁
        _ = radius v.negShift * (8 / 10 * (K.L * ((K.Q : ℝ) ^ 2 * K.lam))) := by ring
        _ = _ := by rw [real67]
    have hN1 : (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 ≤ K.J := by
      rw [← hAddEqFromBlocks]; exact mul_le_mul_of_nonneg_right hIntegrableEq (by positivity)
    have hN2 : K.J - K.J / (K.Q : ℝ) ^ 47 ≤ (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 := by
      have h₁ := mul_le_mul_of_nonneg_right hValueNonneg_33 (pow_pos hK.starPos 13).le
      have h₂ : (K.L - K.J / (K.Q : ℝ) ^ 60) * (K.Q : ℝ) ^ 13 = K.J - K.J / (K.Q : ℝ) ^ 47 := by
        simp only [RealDep.L]; field_simp <;> ring
      linarith
    have hPowEqDivPos : 0 < K.J / (K.Q : ℝ) ^ 47 := div_pos hJA (pow_pos hK.starPos 47)
    have hab : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hMatrixEq_19 := RMA.matLeMul v.negShift x.negShift
    have powEq_9 : -(radius v.negShift * (K.erA 46 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * cPair v.negShift x.negShift := by
      have h₁ : |((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * cPair v.negShift x.negShift| ≤
          K.J / (K.Q : ℝ) ^ 47 * (radius v.negShift * (K.Q * K.lam)) := by
        rw [abs_mul]
        exact mul_le_mul hab (hMatrixEq_19.trans (mul_le_mul_of_nonneg_left hnx hValLeOne)) (abs_nonneg _) hPowEqDivPos.le
      have h₂ : K.J / (K.Q : ℝ) ^ 47 * (radius v.negShift * (K.Q * K.lam)) = radius v.negShift * (K.erA 46 * K.J) := by
        rw [RealDep.LamLowDepData.lamEq_4]; field_simp <;> ring
      have := neg_abs_le (((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * cPair v.negShift x.negShift)
      linarith
    have hE : K.erA 46 * K.J + 36 / 10 * (K.erA 11 * K.J) ≤ K.erA 10 * K.J := by
      have h₁ : K.erA 46 * K.J ≤ K.erA 11 * K.J := mul_le_mul_of_nonneg_right (hK.powLeLeOneInvPosLe (by norm_num)) hJA.le
      have h₂ : 100 * K.erA 11 * K.J ≤ K.erA 10 * K.J :=
        mul_le_mul_of_nonneg_right (hK.mulBoundAux_6 (by norm_num)) hJA.le
      have h₃ : 0 ≤ K.erA 11 * K.J := by positivity
      linarith
    have hEImpl := mul_le_mul_of_nonneg_left hE hValLeOne
    have subalgebraCoreCondition := mul_le_mul_of_nonneg_left g1 diffExp.le
    have hIsIntegralEqBy_4 := mul_le_mul_of_nonneg_left hip hu0
    linarith
end Arithmetic.E.UFRep
end
end
/- P.M22957 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH
theorem expLePow_18 {J t k x : ℝ} (hJA : 1 ≤ J) (ht : 3 ≤ t) (hk : k ≤ t)
    (hexpAux : Real.exp (-t) ≤ J⁻¹) (hx : x ≤ -t ^ 2) : k * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have hJ0Aux : 0 < J := by linarith
  have h1 : Real.exp x ≤ Real.exp (-t) * Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : t * Real.exp (-t) ≤ 1 := by
    have := Real.add_one_le_exp t
    calc t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJA
  have hi0Aux : 0 ≤ J⁻¹ := inv_nonneg.2 hJ0Aux.le
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hJA (by norm_num)
  have e0 := (Real.exp_pos (-t)).le
  calc k * Real.exp x ≤ t * Real.exp x := mul_le_mul_of_nonneg_right hk (Real.exp_pos x).le
    _ ≤ t * (Real.exp (-t) * Real.exp (-t) * Real.exp (-t)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (t * Real.exp (-t)) * (Real.exp (-t) * Real.exp (-t)) := by ring
    _ ≤ 1 * (J⁻¹ * J⁻¹) := mul_le_mul h2 (mul_le_mul hexpAux hexpAux e0 hi0Aux) (by positivity) zero_le_one
    _ ≤ J⁻¹ := by nlinarith
    _ ≤ _ := h3
theorem powBoundAux_870 {J : ℝ} (hJA : 9 ≤ J) (s : ℕ) (hs : (s : ℝ) ≤ Real.exp (3 * J)) :
    ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have hJ0Aux : 0 < J := by linarith
  have e : ht (-(s : ℤ), 1) = Real.log ((max s 1 : ℕ) : ℝ) := by simp [ht]
  rw [e]
  have h3 : Real.log ((max s 1 : ℕ) : ℝ) ≤ 3 * J := by
    have hm : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
    rw [Real.log_le_iff_le_exp (by linarith), Nat.cast_max, Nat.cast_one]
    exact max_le hs (Real.one_le_exp (by linarith))
  have h32 : J ^ (3 / 2 : ℝ) = J * √J := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hJ0Aux, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsq : (3 : ℝ) ≤ √J := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  rw [h32]
  nlinarith
theorem logLeJ {J t : ℝ} {k X : ℕ} (ht : 186 ≤ t) (hk1Aux : 1 ≤ k) (hk : (k : ℝ) ≤ t)
    (hX : (X : ℝ) ≤ J ^ (1 / 10 : ℝ)) (hPowBound_74 : t ^ 30 ≤ J ^ (1 / 10 : ℝ)) (hexpAux : Real.exp (-t) ≤ J⁻¹)
    (hJA : 1 ≤ J) : 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ J := by
  have hJ0Aux : 0 < J := by linarith
  set w := J ^ (1 / 10 : ℝ) with hw
  have hValuePos_35 : J = w ^ 10 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux.le]
    norm_num
  have ht1Aux : 1 ≤ t := by linarith
  have ht2Aux : t ^ 2 ≤ w := (pow_le_pow_right₀ ht1Aux (by norm_num)).trans hPowBound_74
  have hw1 : 1 ≤ w := (one_le_pow₀ ht1Aux).trans ht2Aux
  have hLog9 : Real.log J ≤ t := by
    rw [Real.log_le_iff_le_exp hJ0Aux]
    rw [Real.exp_neg] at hexpAux
    exact (inv_le_inv₀ (Real.exp_pos t) hJ0Aux).1 hexpAux
  rcases Nat.eq_zero_or_pos X with hClBallMem | hXPos
  · subst hClBallMem
    have e : (186 : ℝ) * ((0 : ℕ) : ℝ) ^ 2 * Real.log (2 * k * ((0 : ℕ) : ℝ)) = 0 := by simp
    linarith
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1Aux
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hXPos
  have hMulEq_96 : (1 : ℝ) ≤ 2 * k * X := by nlinarith
  have a1 : 2 * (k : ℝ) ≤ t * t := by nlinarith
  have a2 : 2 * (k : ℝ) * X ≤ t * t * w := mul_le_mul a1 hX (Nat.cast_nonneg _) (by positivity)
  have a3 : t * t * w ≤ w * w := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have a4A : w * w ≤ w ^ 10 := by
    rw [← pow_two]
    exact pow_le_pow_right₀ hw1 (by norm_num)
  have diffExp : Real.log (2 * k * X) ≤ t :=
    (Real.log_le_log (by linarith) (by rw [hValuePos_35]; linarith)).trans hLog9
  have hLogNonneg : 0 ≤ Real.log (2 * k * X) := Real.log_nonneg hMulEq_96
  have hPowEqPowLePowLeft_27 : (X : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2
  calc 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ 186 * w ^ 2 * t :=
        mul_le_mul (by linarith) diffExp hLogNonneg (by positivity)
    _ ≤ t * w ^ 2 * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sq_nonneg w)) (by linarith)
    _ = t ^ 2 * w ^ 2 := by ring
    _ ≤ w * w ^ 2 := mul_le_mul_of_nonneg_right ht2Aux (sq_nonneg w)
    _ ≤ w ^ 10 := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hw1 (by norm_num)
    _ = J := hValuePos_35.symm
namespace RealDep
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {K : RealDep d n}
set_option maxRecDepth 4096 in
theorem lamLeMul_2 (h : K.LamLowDepData) (hlam : (K.Q : ℝ) ^ 61 ≤ K.lam) (hk : (K.k : ℝ) = (K.Q : ℝ) ^ 122) :
    K.erA 60 + 1 + K.S.lam * √(n / K.k) ≤ 2 * K.erA 60 := by
  have hOneLeDivEq : 1 ≤ K.erA 61 := (one_le_div (h.powBd2 61)).2 hlam
  have m := h.mulBoundAux_6 (i := 60) (j := 61) (by norm_num)
  have hQ := h.powBd2 120
  have relIndexAux_2 : (0 : ℝ) < 1 / (10 * (K.Q : ℝ) ^ 60) := div_pos one_pos (mul_pos (by norm_num) (h.powBd2 60))
  have hsq : (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 = 1 / (100 * (K.Q : ℝ) ^ 120) := by ring
  have hq : (n : ℝ) / K.k ≤ (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 := by
    rw [hsq, hk, div_le_div_iff₀ (h.powBd2 122) (mul_pos (by norm_num) hQ)]
    calc (n : ℝ) * (100 * (K.Q : ℝ) ^ 120) ≤ K.Q * (K.Q * (K.Q : ℝ) ^ 120) :=
          mul_le_mul h.addBoundPowPosLe (mul_le_mul_of_nonneg_right h.leTransOnePosLe hQ.le) (mul_pos (by norm_num) hQ).le h.starPos.le
      _ = 1 * (K.Q : ℝ) ^ 122 := by ring
  have hs : √((n : ℝ) / K.k) ≤ 1 / (10 * (K.Q : ℝ) ^ 60) :=
    (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq relIndexAux_2.le)
  have hl : K.S.lam * √((n : ℝ) / K.k) ≤ K.erA 60 / 10 := by
    calc K.S.lam * √((n : ℝ) / K.k) ≤ K.S.lam * (1 / (10 * (K.Q : ℝ) ^ 60)) :=
          mul_le_mul_of_nonneg_left hs h.lamStrictBd.le
      _ = K.erA 60 / 10 := by simp only [RealDep.erA]; ring
  linarith
end RealDep
theorem varArithFib : SubmodCondArith_3 := by
  intro varArith logHt8 wittVector_115 A d n S b C J t Q hpre
  have hWittVecGt : PminBigOperatorsTheory.SubmodInjectiveCond := by have k := varArith.fib; unfold PminBigOperatorsTheory.SubmodCondCond at k; casesm* _ ∧ _; assumption
  have oneInfty2 : PminBigOperatorsTheory.SubmodCond_14 := by have k := varArith.fib; unfold PminBigOperatorsTheory.SubmodCondCond at k; casesm* _ ∧ _; assumption
  have onePtD : PminBigOperatorsTheory.SubmodSupportMonomCond := by have k := varArith.fib; unfold PminBigOperatorsTheory.SubmodCondCond at k; casesm* _ ∧ _; assumption
  have primesCond_5 : SubmodCond_23 := by have k := varArith.rep; unfold HeightTransferSubmodCond at k; casesm* _ ∧ _; assumption
  have hVarArithEq : SubmodCond_31 := by have k := varArith.rep; unfold HeightTransferSubmodCond at k; casesm* _ ∧ _; assumption
  have hNF : PminBigOperatorsTheory.SubmodContainsSpecialLinear := varArith.arithmeticAux_71
  have toAffineAux_5 : ValMvP.evalNeEvalEval := varArith.exact.dvdRflAlg
  have hN := wittVector_115 S b C J t Q hpre
  obtain ⟨hCasesm_2, hCasesm_3, -, htJ, hexpAux⟩ := logHt8 S b C J t Q hpre
  set K := insertRangeSubmod S b J t Q with hK
  have hQ1Aux : (1 : ℝ) ≤ Q := by exact_mod_cast (le_trans (by norm_num) hpre.hLe_4 : 1 ≤ Q)
  have elimAux_170 : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi => (pow_le_pow_right₀ hQ1Aux hi).trans hpre.hPowBd14
  have ht1Aux : (1 : ℝ) ≤ t := by linarith
  have hValueEqZero_15 : (K.k : ℝ) = (Q : ℝ) ^ 122 := by show ((Q ^ 122 : ℕ) : ℝ) = _; push_cast; rfl
  have zeroLeCardDistinct : (K.k : ℝ) ≤ t := hValueEqZero_15 ▸ elimAux_170 122 (by norm_num)
  have hk2Aux : 2 ≤ K.k := hN.nodes.1
  have hkAux : 0 < K.k := by omega
  have isCoprimeIdeal_4 : (Q : ℝ) ^ 60 ≤ J := hN.hJBound
  have hJ1 : (1 : ℝ) ≤ J := (one_le_pow₀ hQ1Aux).trans isCoprimeIdeal_4
  have hByEq_76 : (9 : ℝ) ≤ J := by
    have hmarkedImpl : (100 : ℝ) ≤ Q := by exact_mod_cast hpre.hLe_4
    have := pow_le_pow_right₀ hQ1Aux (by norm_num : 1 ≤ 60)
    rw [pow_one] at this
    linarith
  have hLamEq_32 : (K.Q : ℝ) ^ 61 ≤ K.lam :=
    (elimAux_170 61 (by norm_num)).trans ((le_self_pow₀ ht1Aux (by norm_num)).trans hCasesm_3)
  intro σ _ _ Z z α γ a y hinAux
  have hfin : A.IsFinGenerated y := hinAux.residueEqZero.1.1
  obtain ⟨F⟩ := hWittVecGt Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => ((v : ℕ) : ℤ) + 1) 0 hinAux.hElimGt hinAux.ne
    (fun v w e => Fin.ext (by simpa using e))
    (fun v => by
      have := v.isLt
      rw [abs_of_nonneg (by positivity)]
      omega)
    hkAux hfin hinAux.cardGt2.1
  have hok : ∀ s : ℕ, F.SrLam (-(s : ℤ), 1) := fun s =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  refine ⟨fun s => F.fiber (-(s : ℤ), 1), fun s hs => ?_, fun s u G L a₀ hs hu hL => ?_⟩
  · have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π := by
      have hMatBd : z γ + t ^ 2 ≤ z α := hinAux.completionE
      exact expLePow_18 hJ1 (by linarith) zeroLeCardDistinct hexpAux (by linarith)
    have hRkE : ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := powBoundAux_870 hByEq_76 s hs
    have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
      hinAux.sum.trans ((elimAux_170 28 (by norm_num)).trans (le_self_pow₀ ht1Aux (by norm_num)))
    have hKBound_5 : (K.k : ℝ) ≤ t ^ 9 := zeroLeCardDistinct.trans (le_self_pow₀ ht1Aux (by norm_num))
    have hPowEqLeSelfPow_5 : (K.k : ℝ) ≤ t ^ 10 := zeroLeCardDistinct.trans (le_self_pow₀ ht1Aux (by norm_num))
    have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
    obtain ⟨-, hD, -, hrep⟩ := hNF F S b C J t a _ _ _ (-(s : ℤ), 1) hpre.num hpre.facBd hpre.nStrictBound hinAux.ne
      hinAux.hElimGt.1 hfin hinAux.residueEqZero.2 hsum hinAux.ilImpl ⟨hkAux, hKBound_5⟩ hPowEqLeSelfPow_5 hρ hinAux.cardGt2.2 (hok s) hRkE
    have fib := onePtD F S (-(s : ℤ), 1) hfin (hok s)
    have h2 := hVarArithEq S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast hkAux.ne' : (K.k : ℝ≥0) ≠ 0)] at h2
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · show J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      have := sq_nonneg J
      push_cast
      linarith
    · refine primesCond_5 S _ _ _ _ _ _ _ _ _ h2 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left (RealDep.lamLeMul_2 hN hLamEq_32 hValueEqZero_15) (Nat.cast_nonneg _)
      · push_cast
        linarith
      · have hPowEqLeTrans_6 : J ^ 5 ≤ J ^ 6 := pow_le_pow_right₀ hJ1 (by norm_num)
        show ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith
  · have starEqSubEqAddNeg : F.E.saMvP (0, 1) := by simpa [atTopElim] using oneInfty2 F (0, 1) (by simpa using hok 0)
    have hMap_291 : F.E.saMvP (((-(s : ℤ) : ℤ) : ℚ), 1) := by simpa [atTopElim] using oneInfty2 F _ (hok s)
    obtain ⟨c, hc1, hc2Aux, hc3⟩ := toAffineAux_5 A d K.k F.E (-(s : ℤ)) u G L a₀ hk2Aux (by omega)
      (dvd_neg.2 (Int.natCast_dvd_natCast.2  hu)) starEqSubEqAddNeg hMap_291 hL
    refine ⟨c, hc1, hc2Aux, ?_⟩
    have e0 : F.fiber (-((0 : ℕ) : ℤ),     1) = F.E.rHBd (0, 1) := by simp [PminBigOperatorsTheory.Datum.fiber, atTopElim]
    have mvPolySubring : F.fiber (-(s : ℤ), 1) = F.E.rHBd (((-(s : ℤ) : ℤ) : ℚ), 1) := by
      simp only [PminBigOperatorsTheory.Datum.fiber, atTopElim, Int.cast_one]
    show (L : ℝ) * BdH.logRel A u G     ((F.fiber (-((0 : ℕ) : ℤ), 1)).step c)
        ((F.fiber (-(s : ℤ), 1)).step      ((c : ℝ) - G * K.k)) ≤ K.k * d.D y - d.D (F.fiber (-((0 : ℕ) : ℤ), 1)) + K.J
    rw [e0, mvPolySubring]
    refine hc3.trans ?_
    have hz : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.lab v]
      exact d.actAbsEq (F.g v) hfin
    have hCardLeR : F.E.sumR = K.k * K.ρ₀ := by
      simp only [BinFm.Data.sumR, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hX : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) := by
      have h1 : K.k * K.ρ₀ ≤ K.ρ := hN.nodes.2.1
      have h2 : (K.ρ : ℝ) ≤ J ^ (1 / 10 : ℝ) := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
      exact (Nat.cast_le.2 h1).trans h2
    have hPowBound_74 : t ^ 30 ≤ J ^ (1 / 10 : ℝ) := (pow_le_pow_right₀ ht1Aux (by omega)).trans htJ
    have htail := logLeJ (by linarith) hkAux zeroLeCardDistinct hX hPowBound_74 hexpAux hJ1
    have hMulNonneg_4 : K.J = J := rfl
    unfold ValMvP.inrEqSubmod
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hCardLeR, F.diteEqLeftConstEq, hMulNonneg_4]
    linarith
end Arithmetic.E.UFRep
end
end
/- P.M88282 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
private theorem sLeStep_4 {L : Type*} [CRL L] (c : ℝ≥0) (x : L2F L) {S : L} (h : S ≤ x.step 0) :
    S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [RMA.valEqZero3, L2F.stepEqBot]
    simp
  · rw [L2F.stepBd hc, zero_div]
    exact h
private theorem sLeStep_3 {L : Type*} [CRL L] (x y : L2F L) {S : L} (hx : S ≤ x.step 0)
    (hy : S ≤ y.step 0) : S ≤ ((APF.RMA.box (x) (y))).step 0 := by
  have h := L2F.stepBd6 x y 0 0
  rw [add_zero] at h
  exact (le_inf hx hy).trans h
private theorem sumLeOne_2 (n c : ℕ) : ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h
private theorem depInsert {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}
    (r : InrD dep → ℝ≥0) (c : InrD dep) (s : Finset (InrD dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) + G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext q
  obtain ⟨⟨β, optionLeft2⟩, j⟩ := q
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, if_true, hc, if_false, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, if_false, Pi.zero_apply]
    split_ifs <;> simp
private theorem sLeStep_5 {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : RealDep d n} {dep : ι → ℕ} (hR : MonoSubgroupEquivLocBotData K (mat2 dep)) (F : mat2 dep → sm16) (x : InrD dep → A.M.F)
    (r : InrD dep → ℕ) (N : ℕ) (e : ℝ) (he : 0 ≤ e) (hx : ∀ b, K.ssrMvP F (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1)
    (hr : ∀ b, r b ≤ N) (hc : Fintype.card (InrD dep) * (N + 2) ≤ K.Q ^ 60) (s : Finset (InrD dep)) :
    ∃ y : A.M.F, K.ssrMvP F (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y (s.card * (N * e + 1)) 100
        (s.card * (N + 2)) ∧ ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => ?_⟩
    · have hw : (G.wt (n := n) dep 0 fun b => if b ∈ (∅ : Finset (InrD dep)) then (r b : ℝ≥0) else 0) = 0 := by
        funext q
        simp [G.wt]
      rw [hw, Finset.card_empty]
      simpa using hR.zero F 100
    · rw [L2F.stepEqBot]
      simp
  | @insert c s hcs ih =>
    obtain ⟨y, hy, hS⟩ := ih
    have hcard : s.card + 1 ≤ Fintype.card (InrD dep) := by
      have := Finset.card_le_univ (insert c s)
      rwa [Finset.card_insert_of_notMem hcs] at this
    have h₁ : K.ssrMvP F ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c) (N * e) 100 (N + 1) :=
      hR.mono _ _ _ _ _ _ _ _ _ (hR.smul F _ _ _ _ _ (r c) (hx c))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr c) he) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by
      have : (s.card + 1) * (N + 2) ≤ Fintype.card (InrD dep) * (N + 2) := Nat.mul_le_mul_right _ hcard
      nlinarith
    have h₂ := hR.box F _ _ _ _ _ _ 100 _ _ h₁ hy hle
    refine ⟨(APF.RMA.box ((r c : ℝ≥0) • x c) (y)), ?_, fun S hS' => ?_⟩
    · rw [depInsert (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine hR.mono _ _ _ _ _ _ _ _ _ h₂ (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact sLeStep_3 _ _ (sLeStep_4 _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))
private theorem depLeOne {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {n : ℕ} (N : ℕ)
    (t : InrD dep → ℝ≥0) (α : mat2 dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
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
set_option maxRecDepth 8192 in
theorem depMatrix_2 : DepCondCond_16 := by
  intro varArith liouvilleAux liouvilleAux_2 liouvilleAux_44 liouvilleAux_3
  intro A d n ι _ _ K dep τ a hN hS V t ht
  have injectiveAlgebraMap_25 := liouvilleAux K dep τ hN hS
  have hR : MonoSubgroupEquivLocBotData K (mat2 dep) := liouvilleAux_2 K hN (mat2 dep)
  have keyUnfold : ArithInlCondCond := varArith.rep.2.2.2.2.2.2.1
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
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (hCardEqBy_60.trans (Nat.pow_le_pow_right (by have := hN.hLe_4; omega) (by norm_num)))
  let r : InrD dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b => by
    have h : ((r b : ℕ) : ℝ) ≤ N :=
      (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_right hNpos.le (by exact_mod_cast ht b))
    exact_mod_cast h
  have hx : ∀ b, K.ssrMvP a.F (G.wt dep 0 (Pi.single b 1)) (V.x 0 (Pi.single b 1)) (K.erA 60) 100 1 := fun b =>
    (V.rep 0 (Pi.single b 1) fun β => ⟨by simp, by by_cases h : β = b <;> simp [Pi.single_apply, h]⟩).2.1
  obtain ⟨y, hy, hstepA⟩ := sLeStep_5 hR a.F (fun b => V.x 0 (Pi.single b 1)) r N (K.erA 60)
    (hN.valPos4 60).le hx hr hPowEqLeTrans_18 Finset.univ
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS' => ?_⟩
  ·
    have hxt : K.ssrMvP a.F (G.wt dep 0 t) (V.x 0 t) (K.erA 60) 100 1 :=
      (V.rep 0 t fun β => ⟨by simp, ht β⟩).2.1
    have isIntegralAux_183 := hR.smul _ _ _ _ _ _ N hxt
    have evalEqZero_3 : FamA K.S a.F (10 * K.π) 0 :=
      (liouvilleAux_44 K hN a.F a.F a.wittVec4 1 a.hElimGt (fun α => (a.size α).2) hMatrixBound_9).2.1
    have hd := (liouvilleAux_3 K hN a.F _ _ _ _ _ _ _ _ _ _ evalEqZero_3 isIntegralAux_183 hy (by norm_num) (by norm_num)
      (by rw [Finset.card_univ]; nlinarith)).1
    have hdist := (abs_sub_le_iff.1 hd).1
    have hgd := keyUnfold K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => if b ∈ Finset.univ then (r b : ℝ≥0) else 0)
    simp only [Finset.mem_univ, if_true] at hgd
    have hsum : ∑ α : mat2 dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ K.Q ^ 15 := by
      refine le_trans (Finset.sum_le_sum fun α _ => pow_le_one₀ (Finset.sum_nonneg fun j _ => abs_nonneg _)
        (depLeOne N t α)) ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast hMatrixBound_9
    set u := K.erA 10 with hu
    have hu1 : 1 ≤ u := hN.oneBound_7 (by norm_num)
    have hlam : K.lam = (K.Q : ℝ) ^ 10 * u := by
      rw [hN.powEq_4 (a := 10) (i := 0) (j := 10) rfl, RealDep.LamLowDepData.lamEq_3]
    have hDepBound : valLtOne K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ≤ (K.Q : ℝ) ^ 18 * u := by
      have hM : 0 ≤ (K.Q : ℝ) ^ 18 * u := by positivity
      have hsq : valLtOne K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ^ 2 ≤ ((K.Q : ℝ) ^ 18 * u) ^ 2 := by
        refine hgd.trans ?_
        have hk := hN.mulLeLam
        have h₁ : (n : ℝ) * K.S.κ * ∑ α : mat2 dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
            (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤
            2 / 5 * K.Q * K.lam ^ 2 * (K.Q : ℝ) ^ 15 :=
          mul_le_mul hk hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        refine h₁.trans ?_
        rw [hlam]
        have hQ := hN.starPos
        have : 2 / 5 * (K.Q : ℝ) * ((K.Q : ℝ) ^ 10 * u) ^ 2 * (K.Q : ℝ) ^ 15 = 2 / 5 * ((K.Q : ℝ) ^ 36 * u ^ 2) := by ring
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
    have hE : ((Finset.univ : Finset (InrD dep)).card : ℝ) * (N * K.erA 60 + 1) ≤ K.erA 25 + (K.Q : ℝ) ^ 15 := by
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
      have hLogEqHdist : dist ((N : ℝ≥0) • V.x 0 t) y ≤ valLtOne K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) +
          ((N : ℝ) * K.erA 60 + ((Finset.univ : Finset (InrD dep)).card : ℝ) * (N * K.erA 60 + 1) + 1) := by
        simp only [Finset.mem_univ, if_true] at hdist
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
      show (A.act.hom (a.mv 0)).app Unit _ = _
      rw [a.exFilter]
      exact A.act.one Unit _
    rw [hvalAux] at h
    have hl : (0 : ℝ) ≤ (V.subMemL 0 (Pi.single b 1) 0 : ℝ) := by
      have := (V.subA 0 (Pi.single b 1) 0).1
      simpa using this
    exact h.trans ((V.x 0 (Pi.single b 1)).anti hl)
end Arithmetic.E.UFRep
end
end
/- P.M07313 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem zModCondGtDep (hH : NeZeroSubmodCond_8) {dep : ι → ℕ} (N : ℕ) [NeZero N] (z : ι → ℤ) (F : mat2 dep → sm16)
    (E : mat2 dep → MSS → ZMod N) (p : ℝ) (hE : ZMod2 N F E p) :
    ZMod2 N (G.rkE dep z F) (fun α ω => G.matDep7 (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α) p :=
  hH N F E p (G.rkE dep z F) (G.matDep7 fun l => (z l : ZMod N)) hE (G.surjDep _) fun ω => by
    funext ⟨β, b⟩
    cases b <;> simp [G.matDep7, G.rkE]
theorem unitEq_2 {dep : ι → ℕ} {N q : ℕ} (hq : IsUnit (q : ZMod N)) (PrimrecConstCond : ι → ℕ) (z : ι → ℤ)
    (E : mat2 dep → MSS → ZMod N) :
    valuationEqAeval_2 q PrimrecConstCond z E = fun α ω => ((if α.2 then hq.unit ^ PrimrecConstCond (G.InrD.submatId α.1) else 1 : (ZMod N)ˣ) : ZMod N) *
      G.matDep7 (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α := by
  funext ⟨β, b⟩ ω
  cases b <;> simp [valuationEqAeval_2, G.matDep7, G.rkE]
theorem sumBound_64 {n : ℕ} {dep : ι → ℕ} (hDepPos_3 : ∀ l, dep l ≤ n) (κ : ℝ) (hκ : 0 ≤ κ)
    (s t : InrD dep → ℝ≥0) (β : InrD dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * cardEqT (mat2 dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * cardEqT (mat2 dep) n κ x y * G.wt dep s t y := by
    intro x y
    have : 0 ≤ cardEqT (mat2 dep) n κ x y := by
      unfold cardEqT
      split_ifs <;> positivity
    positivity
  have hj : G.InrD.matDep β < n := G.nBd2 hDepPos_3 β
  have key : ∀ (b : Bool) (u : ℝ≥0), 1 / 2 ≤ u → (u = if b then t β else s β) →
      κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * cardEqT (mat2 dep) n κ x y * G.wt dep s t y := by
    intro b u hu hubAux
    set x₀ : mat2 dep × Fin n := ((β, b), ⟨G.InrD.matDep β, hj⟩)
    have hw : (G.wt (n := n) dep s t x₀ : ℝ) = u := by
      cases b <;> simp [x₀, G.wt, hubAux]
    have hg : cardEqT (mat2 dep) n κ x₀ x₀ = ((G.InrD.matDep β : ℕ) + 1) * κ := by
      simp [cardEqT, x₀]
    have hu' : (1 / 2 : ℝ) ≤ u := by exact_mod_cast hu
    calc κ / 4 ≤ (u : ℝ) * (((G.InrD.matDep β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.InrD.matDep β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.InrD.matDep β : ℕ))])
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * cardEqT (mat2 dep) n κ x₀ x₀ * G.wt dep s t x₀ := by rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * cardEqT (mat2 dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) * cardEqT (mat2 dep) n κ x y *
            G.wt dep s t y) (fun x _ => Finset.sum_nonneg fun y _ => hnn x y) (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl
theorem stepBoundAux_17 {L : Type*} [CRL L] (w : L2F L) (x x' : ℝ) :
    RLat.rkDist (w.step x) (w.step x') ≤ |RLat.val (w.step x) - RLat.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [RLat.supInfCommEq, RLat.subE3 (w.anti h)]
    exact le_abs_self _
  · rw [RLat.subE3 (w.anti h), abs_sub_comm]
    exact le_abs_self _
set_option maxRecDepth 8192 in
theorem depVar : DepCondCond_15 := by
  intro varArith lieEqProd varArithFamBox famBox_6 A d n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := varArith.var
  obtain ⟨-, -, -, -, -, -, -, -, -, cardAux_125, hNV, -, real33⟩ := varArith.steps
  have hM := varArithFamBox K hK
  have hG := lieEqProd K dep τ hK hS
  obtain ⟨hyAux_3, B, hB, hT⟩ := hy
  obtain ⟨hWEqPoly, hdegAux⟩ := hM.step c y l hyAux_3
  have hlam := hK.lamStrictBd
  have hQ := hK.starPos
  unfold DepPrimesMatrixDepData.submodAux_47 Frobenius.EvalGtNcard
  refine ⟨hWEqPoly, ?_, insert a.q B, ?_, fun P hP logHt8 => ?_⟩
  · have hmarkedImpl : (100 : ℝ) ≤ K.D₀ := by
      have := hK.powLeF (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.hJBound.trans hK.low.2.2.1)
    push_cast
    linarith
  · calc ((insert a.q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
      _ ≤ c * K.μ + 1 := by linarith
      _ ≤ ((c + 2 : ℕ) : ℝ) * K.μ := by push_cast; nlinarith [hK.oneBound_22]
  rw [Finset.mem_insert, not_or] at logHt8
  refine ⟨logHt8.1, fun E hE => ?_⟩
  set E' : mat2 dep → MSS → ZMod ((P : ℕ) ^ n) := fun α ω => G.matDep7 (dep := dep) (fun l => (z l : ZMod ((P : ℕ) ^ n))) (fun α => E α ω) α with matrixDep_18
  have hEImpl : ZMod2 ((P : ℕ) ^ n) (G.rkE dep z a.F) E' (90 * K.π) := zModCondGtDep hH _ z a.F E _ hE
  have hdy : dist (A.reduceFil P y) (K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t)) ≤ N * K.erA 52 :=
    hT P hP logHt8.2 E' (by exact_mod_cast hEImpl)
  have hNeA : (a.q : ℕ) ≠ (P : ℕ) := fun e => logHt8.1 (Subtype.ext e.symm)
  have hq : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 hNeA))
  have hDifferentiableAtEq : LocU fun ω α => valuationEqAeval_2 (a.q : ℕ) a.PrimrecConstCond z E α ω := (famBox_6 _ _ a.PrimrecConstCond z E hq).1 hE.1
  have hunit : K.S.ζ P (valuationEqAeval_2 (a.q : ℕ) a.PrimrecConstCond z E) (G.wt dep s t) = K.S.ζ P E' (G.wt dep s t) := by
    rw [unitEq_2 hq]
    exact K.S.unit P hP E' _ _ hEImpl.1
  set w := K.S.ζ' P (valuationEqAeval_2 (a.q : ℕ) a.PrimrecConstCond z E) (G.wt dep s t) with starAux_8
  have valuationAlgebraMap_5 : dist w (K.S.ζ P E' (G.wt dep s t)) ≤ K.S.eXA * ∑ x, (G.wt (n := n) dep s t x : ℝ) := by
    rw [← hunit]
    exact K.S.opTgt P hP _ _ hDifferentiableAtEq
  have hNpos : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with depAux_148
  have hzs : K.S.ζ P E' (G.wt dep s t) = (N : ℝ≥0)⁻¹ • K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t) := by
    rw [← (K.S.lam3 P hP).smul E' _ _ hEImpl.1, inv_smul_smul₀ hNpos.ne']
  have hd1Aux : dist (A.reduceFil P y') (K.S.ζ P E' (G.wt dep s t)) ≤ K.erA 52 := by
    rw [hzs, depAux_148, AGG.resE, RMA.distE]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (A.reduceFil P y) (K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t))
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.erA 52) := mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.erA 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  set e := K.erA 52 + K.S.eXA * ∑ x, (G.wt (n := n) dep s t x : ℝ) with hedef
  have hd2Impl : dist (A.reduceFil P y') w ≤ e := by
    calc dist (A.reduceFil P y') w ≤ dist (A.reduceFil P y') (K.S.ζ P E' (G.wt dep s t)) + dist (K.S.ζ P E' (G.wt dep s t)) w :=
          dist_triangle _ _ _
      _ ≤ e := by rw [dist_comm] at valuationAlgebraMap_5; linarith
  have hex := K.S.exact P hP
  have hnorm : w.rankMes = ProbabilityTheory.gaussianReal 0 (radius w ^ 2).toNNReal := hex.normal _ _ hDifferentiableAtEq
  set v : ℝ≥0 := (radius w ^ 2).toNNReal with hvdef
  have hvAux : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have transvectionAux_6 : radius w ^ 2 = ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * cardEqT (mat2 dep) n K.S.κ' x y * G.wt dep s t y := by
      rw [← RMA.matEqPow]
      exact hz.gram _ _ _ hDifferentiableAtEq
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := sumBound_64 (fun l => (hS.hDepPos l).2) K.S.κ' (K.S.hValueNonneg_3.trans hK.zilberHeights.2.1) s t β hβ
    rw [hvdef, Real.coe_toNNReal _ (sq_nonneg _), transvectionAux_6]
    obtain ⟨k1A, k2A, -⟩ := hK.zilberHeights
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
  have hR := real33 A P y' w v e (K.erA 35) ((l : ℝ) / N) hValEqZeroLtIff_3 hr hnorm hd2Impl
  rw [hstepA] at hR
  have hshift : RLat.rkDist (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (stepBoundAux_17 w _ _).trans ?_
    rw [hNV _ w v hValEqZeroLtIff_3 hnorm, hNV _ w v hValEqZeroLtIff_3 hnorm]
    refine (cardAux_125 _ _ _ (Real.sqrt_pos.2 hv0Aux)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) hlam]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl hlam.le]
  have he : e ≤ 2 * K.erA 52 := by
    have hs := (hG.depAux_13 1 s t hw.1).2
    have relIndexAux_2 : 100 * K.erA 60 ≤ K.erA 52 := hK.mulBoundAux_6 (by norm_num)
    have hQ1Aux := hK.leTransOnePosLe_2
    have hX : K.S.eXA * (K.Q : ℝ) ≤ K.erA 60 := by
      refine le_trans ?_ hK.eXA.2
      have : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this hK.eXA.1
    have : K.S.eXA * ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ K.S.eXA * (2 * K.Q) := mul_le_mul_of_nonneg_left hs hK.eXA.1
    rw [hedef]
    linarith [(hK.valPos4 60).le]
  have infPlace41 : e / K.erA 35 ≤ 2 / (K.Q : ℝ) ^ 17 := by
    rw [div_le_div_iff₀ hr (hK.powBd2 17)]
    have := hK.powEq_4 (a := 17) (i := 35) (j := 52) rfl
    have h2 := mul_le_mul_of_nonneg_right he (hK.powBd2 17).le
    linarith
  have hsq2 : 2 * (e / K.erA 35) ^ 2 ≤ 8 / (K.Q : ℝ) ^ 34 := by
    have he0 : 0 ≤ e / K.erA 35 := div_nonneg (le_trans dist_nonneg hd2Impl) hr.le
    have h1 := pow_le_pow_left₀ he0 infPlace41 2
    have h2 : (2 / (K.Q : ℝ) ^ 17) ^ 2 = 4 / (K.Q : ℝ) ^ 34 := by rw [div_pow, ← pow_mul]; norm_num
    rw [h2] at h1
    have h3 : 8 / (K.Q : ℝ) ^ 34 = 2 * (4 / (K.Q : ℝ) ^ 34) := by ring
    rw [h3]
    linarith
  have hradAux : 2 * K.erA 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hSqrtEqSqrtNonneg) (hK.powBd2 35)]
    have h1 := hK.powEq_4 (a := 35) (i := 0) (j := 35) rfl
    rw [RealDep.LamLowDepData.lamEq_3] at h1
    linarith
  have finsuppSingle_53 : 8 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.powBd2 32
    have hMaxEqBy_6 : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have hPowEq_73 : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have hQ2Aux : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.leTransOnePosLe hK.leTransOnePosLe (by norm_num) hQ.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have hPowBound_80 : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul hQ2Aux hK.leTransOnePosLe (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [hMaxEqBy_6, hPowEq_73, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 8 / (K.Q : ℝ) ^ 2 ≤ 8 / 10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQ2Aux
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hPowBound_80
    linarith
  show RLat.rkDist (A.red P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  calc RLat.rkDist (A.red P (y.step l)) (w.step b)
      ≤ RLat.rkDist (A.red P (y.step l)) (w.step ((l : ℝ) / N)) + RLat.rkDist (w.step ((l : ℝ) / N)) (w.step b) :=
        RLat.relBd4 _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith
end Arithmetic.E.UFRep
end
end
/- P.M70733 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
namespace RangeInclusionDepDepData
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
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
    rw [depEqInl_2 β (Nat.le_of_succ_le_succ hi), depEqInl_2 β' (Nat.le_of_succ_le_succ hi')] at h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    exact ⟨h.1, by rw [h.2]⟩
theorem depNeInr (β β' : InrD dep) : ∀ i, zModGtSub K dep β i ≠ .inr (β', true)
  | 0 => by simp [zModGtSub]
  | _ + 1 => by simp [zModGtSub]
theorem depEqAdd_2 (β : InrD dep) : ∀ i, i ≤ K.Q ^ 13 + 1 → logLeRk2 K dep (zModGtSub K dep β i) = K.realAux_5 + i * K.L
  | 0, _ => by simp [zModGtSub, logLeRk2]
  | i + 1, hi => by
    rw [depEqInl_2 β (Nat.le_of_succ_le_succ hi)]
    rfl
theorem depEq_40 (hτ : ∀ l, τ l ≤ 1) (β : InrD dep) :
    ∀ (i : ℕ) (j : Fin n), i ≤ rangeInc K τ (G.InrD.submatId β) → depAux_5 K dep τ (zModGtSub K dep β i, j) = dep3 (G.InrD.matDep β) i j
  | 0, _, _ => rfl
  | i + 1, j, hi => by
    rw [depEqInl_2 β (Nat.le_of_succ_le_succ (hi.trans (rangeInclusionLePow (hτ _))))]
    exact if_pos hi
theorem depEq_44 (hτ : ∀ l, τ l ≤ 1) (β : InrD dep) (j : Fin n) :
    aevalEqCoeff K dep τ (algMap K dep τ (β, false), j) = dep3 (G.InrD.matDep β) (rangeInc K τ (G.InrD.submatId β)) j := by
  obtain ⟨c, hc⟩ := rangeInclusionEqAdd (K := K) (τ := τ) (G.InrD.submatId β)
  have hBddDeg3 : c ≤ K.Q ^ 13 := by
    have := rangeInclusionLePow (K := K) (hτ (G.InrD.submatId β))
    rw [hc] at this
    exact Nat.le_of_succ_le_succ this
  show aevalEqCoeff K dep τ (zModGtSub K dep β (rangeInc K τ (G.InrD.submatId β)), j) = _
  rw [hc, depEqInl_2 β hBddDeg3]
  exact if_pos hc.ge
theorem depAux_47 {o : ℕ} (ho : o < n) (i : ℕ) : (dep3 (n := n) o i : Fin n → ℝ≥0) = infA ⟨o, ho⟩ i := by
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
theorem depLeAdd_2 (o i : ℕ) (j : Fin n) : (dep3 o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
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
  have h4 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hN.relLe (i := 1) (j := 13) (by norm_num)
  have h5 := hN.oneLeLam 13
  linarith
theorem sumLeCard_5 {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  calc ∑ y, ∑ j, (f (y, j) : ℝ) ≤ ∑ _y : σ, M := Finset.sum_le_sum fun y _ => h y
    _ = Fintype.card σ * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
theorem depLePow_6 (hN : K.LamLowDepData) (y : DepMatrixCarrier K dep) : ∑ j, (rangeInclusionDep K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ rangeInc K τ (G.InrD.submatId y.1)
  · simp only [rangeInclusionDep, if_pos hc]
    exact depLePow_4 hN (Nat.succ_le_of_lt y.2.2)
  · simp only [rangeInclusionDep, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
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
    · simp only [polyMvP, if_pos hc]
      exact depLePow_4 hN (rangeInclusionLePow (hτ _))
    · simp only [polyMvP, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
      positivity
  | (_, false) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity
theorem cardLeOne (hN : K.LamLowDepData) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) : (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ (K.Q : ℝ) ^ 28 :=
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := mul_le_mul_of_nonneg_right (by linarith [hN.leTransOnePosLe]) (by positivity)
    _ = (K.Q : ℝ) ^ 28 := by ring
theorem depAux_59 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) : RangeInclusionDepDepData K dep τ where
  ringHomMembership_2 _ := oneLeRangeInclusion (hS.tau _)
  inlInjEqEq _ _ _ _ hi hi' h := topSubmatrixEq hi hi' h
  hDepNeInr β β' i := depNeInr β β' i
  hDepEqInl x := depEqInl_2 x.1 (Nat.le_of_lt_succ x.2.2)
  hDepEqAdd β i hi := depEqAdd_2 β i hi
  hDepEq_2 β i j hi := depEq_40 hS.tau β i j hi
  hDepEqTop β j := depEq_44 hS.tau β j
  lamBound_6 β i := depAux_60 hS β i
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
    have hW : K.realAux_2 ≤ K.realAux_5 := by linarith [hzs.1, hzs.2.2.2.1]
    match x with
    | .inl y =>
      have hy : (y.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := Nat.succ_le_of_lt y.2.2
      refine ⟨hN.sizes.2 _ hy, ?_⟩
      show K.realAux_2 ≤ K.realAux_5 + (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
      have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L := mul_nonneg (Nat.cast_nonneg _) hN.valuePos_8.le
      linarith
    | .inr (_, false) =>
      exact ⟨(by simpa using hN.sizes.2 0 (Nat.zero_le _) : K.realAux_5 ∈ K.S.sizes), hW⟩
    | .inr (_, true) => exact ⟨hN.sizes.1, le_refl _⟩
  sum := by
    obtain ⟨hI, hY, hMatrixBound_9⟩ := cardBound_58 hN hS
    refine ⟨?_, ?_, fun ω => ?_⟩
    · exact (sumLeCard_5 _ _ (depLePow_6 hN)).trans (cardLeOne hN hY)
    · exact (sumLeCard_5 _ _ (depLePow_3 hN)).trans (cardLeOne hN hI)
    · exact (sumLeCard_5 _ _ (depLePow_5 hN hS.tau ω)).trans (cardLeOne hN hMatrixBound_9)
end RangeInclusionDepDepData
theorem depAux_33 : DepCondHeightTransferCond_3 := by
  intro _ _ _ _ _ _ _ _ _ _ hN hS
  exact RangeInclusionDepDepData.depAux_59 hN hS
end Arithmetic.E.UFRep
end
end
/- P.M52282 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
open Function
namespace MapFstMapSndTheory
section Extend
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']
theorem extendEqSum {f : σ → σ'} (hf : Injective f) (g : σ → ℝ≥0) (F : σ' → ℝ) :
    ∑ x, ((Function.extend f g 0 x : ℝ≥0) : ℝ) * F x = ∑ p, (g p : ℝ) * F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hx]
    simp
  · rw [hf.extend_apply]
theorem mapFstMapSndEq {f : σ → σ'} (hf : Injective f) (κ : ℝ) (p q : σ × Fin n) :
    cardEqT σ' n κ (Prod.map f id p) (Prod.map f id q) = cardEqT σ n κ p q := by
  simp only [cardEqT, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]
theorem extendEqSum_2 (S : Frobenius d n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) (b : σ' × Fin n → ℝ) :
    sections S (fun x => ((Function.extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, cardEqT σ' n S.κ (Prod.map f id p) y * b y := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  unfold sections
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact extendEqSum hF w _
theorem extendEq_2 (S : Frobenius d n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    valLtOne S (Function.extend (Prod.map f id) w 0) 0 = valLtOne S w 0 := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  simp only [valLtOne, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  congr 1
  rw [extendEqSum_2 S hf]
  unfold sections
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := extendEqSum hF w fun y => cardEqT σ' n S.κ (Prod.map f id p) y
  simp_rw [mul_comm (cardEqT σ' n S.κ (Prod.map f id p) _)]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mapFstMapSndEq hf]
  ring
end Extend
section ComputableFactorialCond
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem affineHeightEqSum (K : RealDep d n) {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    K.affHt z a = ∑ p, (a p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * z p.1) := by
  rw [Fintype.sum_prod_type]
  unfold RealDep.affHt Ultralimits.eNNRealLeMetric
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring
theorem mulLeLam_5 {K : RealDep d n} (hK : K.LamLowDepData) {m z : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K.Q) (hz0Aux : 0 ≤ z)
    (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.S.κ * z ≤ K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by
  have hκ := K.S.hValueNonneg_3
  have hκ' : K.S.κ ≤ 2 / 5 * K.lam ^ 2 := hK.zilberHeights.2.1.trans hK.zilberHeights.2.2
  have h1 : m * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul hm hκ' hκ hK.starPos.le
  exact mul_le_mul h1 hz hz0Aux (mul_nonneg hK.starPos.le (by positivity))
set_option maxRecDepth 4096 in
theorem depBd2 {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.LamLowDepData) (R : RangeInclusionDepDepData K dep τ) {ℓ : ℝ}
    (hℓ : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : InrD dep → ℝ≥0) (p : mat2 dep × Fin n) :
    (G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * logLeRk2 K dep (algMap K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) *
        ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id p) y * (aevalEqCoeff K dep τ y : ℝ)) +
      (G.wt dep s t p : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := by
  have hκ := K.S.hValueNonneg_3
  have hJA := hK.valuePos_3.le
  have h12 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hJA (hK.powBd2 12).le
  have relIndexAux_2 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J / (K.Q : ℝ) ^ 12 :=
    div_le_div_of_nonneg_left hJA (hK.powBd2 12) (hK.relLe (by norm_num))
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.L :=
    div_le_div_of_nonneg_left hJA (hK.powBd2 13) (hK.relLe (by norm_num))
  have hValueNonneg_25 : 0 ≤ ℓ := by linarith
  have hDepEqBy : 0 ≤ ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id p) y * (aevalEqCoeff K dep τ y : ℝ) := by
    refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (aevalEqCoeff K dep τ y).2
    unfold cardEqT
    split_ifs
    · positivity
    · exact le_rfl
  obtain ⟨⟨β, b⟩, j⟩ := p
  by_cases hW : (G.wt dep s t ((β, b), j) : ℝ) = 0
  · rw [hW]
    simp
  have hj : (j : ℕ) = G.InrD.matDep β := by
    by_contra hj
    apply hW
    simp [G.wt, hj]
  have hPolyGtMap : 0 ≤ (G.wt dep s t ((β, b), j) : ℝ) := (G.wt dep s t ((β, b), j)).2
  have hm : ((j : ℕ) : ℝ) + 1 ≤ K.Q := by
    have : (j : ℕ) + 1 ≤ n := j.isLt
    exact le_trans (by exact_mod_cast this) hK.addBoundPowPosLe
  have hm0 : 0 ≤ ((j : ℕ) : ℝ) + 1 := by positivity
  suffices hc : (((j : ℕ) : ℝ) + 1) * K.S.κ * logLeRk2 K dep (algMap K dep τ (β, b)) ≤
      ℓ * ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id ((β, b), j)) y * (aevalEqCoeff K dep τ y : ℝ) +
        K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) by
    calc _ ≤ (G.wt dep s t ((β, b), j) : ℝ) * (ℓ * ∑ y, cardEqT (toLexA K dep) n K.S.κ
            (Prod.map (algMap K dep τ) id ((β, b), j)) y * (aevalEqCoeff K dep τ y : ℝ) +
          K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := mul_le_mul_of_nonneg_left hc hPolyGtMap
      _ = _ := by ring
  cases b with
  | true =>
    have maxNonneg_9 : logLeRk2 K dep (algMap K dep τ (β, true)) = K.realAux_2 := rfl
    rw [maxNonneg_9]
    have hz : K.realAux_2 ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have := hK.logDetEqMax.2.2.1
      have := hK.logDetEqMax.2.1
      linarith
    have := mulLeLam_5 hK hm0 hm hK.logDetEqMax.1 hz
    have := mul_nonneg hValueNonneg_25 hDepEqBy
    linarith
  | false =>
    have hrrAux := R.ringHomMembership_2 (G.InrD.submatId β)
    have htLeRk : logLeRk2 K dep (algMap K dep τ (β, false)) = K.realAux_5 + (rangeInc K τ (G.InrD.submatId β) : ℝ) * K.L :=
      R.hDepEqAdd β _ hrrAux.2.1
    rw [htLeRk]
    set r : ℝ := (rangeInc K τ (G.InrD.submatId β) : ℝ) with hr
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have htermA : (((j : ℕ) : ℝ) + 1) * K.S.κ * r ≤
        ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id ((β, false), j)) y * (aevalEqCoeff K dep τ y : ℝ) := by
      have hy := Finset.single_le_sum (f := fun y => cardEqT (toLexA K dep) n K.S.κ
        (Prod.map (algMap K dep τ) id ((β, false), j)) y * (aevalEqCoeff K dep τ y : ℝ))
        (fun y _ => by
          refine mul_nonneg ?_ (aevalEqCoeff K dep τ y).2
          unfold cardEqT
          split_ifs
          · positivity
          · exact le_rfl) (Finset.mem_univ (algMap K dep τ (β, false), j))
      refine le_trans (le_of_eq ?_) hy
      simp only [R.hDepEqTop, cardEqT, Prod.map_fst, Prod.map_snd, id_eq, if_true, min_self, dep3, hj, hr]
      push_cast
      ring
    have hMulEqMulLeMulOfNonnegLeft_2 : (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) ≤
        ℓ * ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id ((β, false), j)) y * (aevalEqCoeff K dep τ y : ℝ) :=
      mul_le_mul hℓ htermA (mul_nonneg (mul_nonneg hm0 hκ) hr0) hValueNonneg_25
    have hz0Aux : 0 ≤ K.realAux_5 + r * (K.J / (K.Q : ℝ) ^ 60) := by
      have := hK.logDetEqMax.2.2.2.1
      have := hK.logDetEqMax.1
      have := mul_nonneg hr0 (div_nonneg hJA (hK.powBd2 60).le)
      linarith
    have hz : K.realAux_5 + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have hW := hK.logDetEqMax.2.2.2.2
      have hr2Aux : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        have : (rangeInc K τ (G.InrD.submatId β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hrrAux.2.1
        have := hK.oneLeLam 13
        rw [hr]
        linarith
      have h1 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        calc r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) :=
              mul_le_mul_of_nonneg_right hr2Aux (div_nonneg hJA (hK.powBd2 60).le)
          _ = 2 * ((K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60)) := by ring
          _ = 2 * (K.J / (K.Q : ℝ) ^ 47) := by rw [hK.powEq_15 K.J (a := 13) (i := 47) (j := 60) rfl]
      have h2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.J / (K.Q : ℝ) ^ 12 := hK.powBoundAux_20 hJA (by norm_num)
      linarith
    have hc := mulLeLam_5 hK hm0 hm hz0Aux hz
    have hsplit : (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.realAux_5 + r * K.L) =
        (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) +
          (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.realAux_5 + r * (K.J / (K.Q : ℝ) ^ 60)) := by ring
    rw [hsplit]
    linarith
end ComputableFactorialCond
end MapFstMapSndTheory
open MapFstMapSndTheory in
theorem depInjective : DepCondHeightTransferCond_4 := by
  intro _ injectiveAlgebraMap_26 err15 A d n ι _ _ K dep τ hK hS N s t ℓ hst hℓ
  have R := injectiveAlgebraMap_26 K dep τ hK hS
  have hG := (err15 K dep τ hK hS).depAux_13 N s t hst
  have hF : Injective (Prod.map (algMap K dep τ) (id : Fin n → Fin n)) := R.injectiveAux_2.prodMap injective_id
  refine ⟨Function.extend (Prod.map (algMap K dep τ) id) ((N : ℝ≥0) • G.wt dep s t) 0, fun α j => ?_, fun x hx => ?_, ?_, ?_⟩
  · exact hF.extend_apply _ 0 (α, j)
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    · rintro ⟨p, rfl⟩
      exact hx ⟨p.1, rfl⟩
  · rw [extendEq_2 K.S R.injectiveAux_2]
    refine hG.1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
    have := mul_pos hK.starPos hK.lamStrictBd
    nlinarith
  · rw [extendEqSum_2 K.S R.injectiveAux_2]
    have hκ := K.S.hValueNonneg_3
    have hc0 : 0 ≤ (K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :=
      mul_nonneg (mul_nonneg hK.starPos.le (by positivity)) (mul_nonneg (by norm_num)
        (div_nonneg hK.valuePos_3.le (hK.powBd2 12).le))
    have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (N : ℝ) * K.affHt (logLeRk2 K dep ∘ algMap K dep τ) (G.wt dep s t) =
        ∑ p : mat2 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * logLeRk2 K dep (algMap K dep τ p.1))) := by
      rw [affineHeightEqSum, Finset.mul_sum]
      rfl
    have h2 : ℓ * ∑ p : mat2 dep × Fin n, ((((N : ℝ≥0) • G.wt dep s t) p : ℝ≥0) : ℝ) *
          ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id p) y * (aevalEqCoeff K dep τ y : ℝ) =
        ∑ p : mat2 dep × Fin n, (N : ℝ) * (ℓ * ((G.wt dep s t p : ℝ) *
          ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id p) y * (aevalEqCoeff K dep τ y : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
      ring
    have h3 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (depBd2 hK R hℓ s t p) inlInr
    simp_rw [mul_add] at h3
    rw [Finset.sum_add_distrib] at h3
    have h4 : ∑ p : mat2 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
          ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)))) ≤
        N * (2 * K.erA 10 * K.lam * K.J) := by
      calc _ = (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            ∑ p : mat2 dep × Fin n, (G.wt dep s t p : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
        _ ≤ (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) * (2 * K.Q) :=
            mul_le_mul_of_nonneg_left hG.2 (mul_nonneg inlInr hc0)
        _ = N * (2 * K.lam ^ 2 * ((K.Q : ℝ) ^ 2 * (K.J / (K.Q : ℝ) ^ 12))) := by ring
        _ = N * (2 * K.erA 10 * K.lam * K.J) := by
            rw [hK.powEq_15 K.J (a := 2) (i := 10) (j := 12) rfl, RealDep.LamLowDepData.lamEq_4]
            ring
    rw [mul_sub, h1, h2]
    linarith
end Arithmetic.E.UFRep
end
end
/- P.M18205 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
theorem polynomialBound_10 (t2 : T2A) {A : AGG} (d : ArakDeg A) {q : Nat.Primes} {p : A.X q}
    (hp : (A.pl q).intE p = 0) {T T' : A.M.Sub Unit} (hdegAux : d.deg T' = d.deg T) :
    poly2 d q p T - Real.log (q : ℕ) * (√(RLat.rkDist T T') * dist p L2Pt.o) ≤ poly2 d q p T' := by
  have h := (t2 A d q p p hp hp).2.2.1 T T'
  have diffExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 h).2 diffExp
  rw [mul_sub] at hb
  simp only [poly2, hdegAux]
  linarith
theorem logLeMul_7 {A : AGG} {d : ArakDeg A} {n : ℕ} {K : RealDep d n} (hN : K.LamLowDepData) {q : Nat.Primes}
    {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.erA 7 * K.J := by
  have hQ := hN.powBd2 15
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul]
    exact hδ
  have diffExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hJA := hN.valuePos_3
  have hl := hN.lamStrictBd
  have h8Aux : (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q : ℝ) ^ 7 := by rw [← pow_add]
  have hPowEqOnePow := (hN.powBd2 8).ne'
  have hMulLeMulOfNonnegLeftEq := (hN.powBd2 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lam * K.J) :=
        mul_le_mul hs hr (mul_nonneg diffExp hr0) (by positivity)
    _ = K.erA 7 * K.J := by
        rw [RealDep.erA, RealDep.lam, h8Aux]
        field_simp
theorem powBoundAux_258 (domDeg : DepSubCond) {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ) (hN : K.LamLowDepData)
    (hS : DepTauDep K dep τ) {T T' : A.M.Sub Unit} {U : matrixDep_5 A n (mat2 dep)}
    (h : a.submodAux_47 T U (1 / (K.Q : ℝ) ^ 32) 3) (h' : a.submodAux_47 T' U (1 / (K.Q : ℝ) ^ 32) 3) :
    RLat.rkDist T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := hN.powBoundAux_13 (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have hd := (domDeg a hN hS).2 T T' U _ _ 3 3 h h' hc
  have relIndexAux_2 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    div_le_div_of_nonneg_left zero_le_one (hN.powBd2 32) (hN.relLe (by norm_num))
  have h31 : 100 * (1 / (K.Q : ℝ) ^ 32) ≤ 1 / (K.Q : ℝ) ^ 31 := hN.powBoundAux_20 zero_le_one (by norm_num)
  have hPowBound_74 : 1 / (K.Q : ℝ) ^ 31 ≤ 1 / (K.Q : ℝ) ^ 30 :=
    div_le_div_of_nonneg_left zero_le_one (hN.powBd2 30) (hN.relLe (by norm_num))
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := (one_div_pos.2 (hN.powBd2 32)).le
  linarith
theorem addLeMul_7 {A : AGG} {d : ArakDeg A} {n : ℕ} {K : RealDep d n} (hN : K.LamLowDepData) :
    K.erA 4 * K.J + K.erA 7 * K.J + K.erA 10 * K.J ≤ K.erA 2 * K.J := by
  have h1 := hN.powLeLeOneInvPosLe (i := 4) (j := 7) (by norm_num)
  have h2 := hN.powLeLeOneInvPosLe (i := 7) (j := 10) (by norm_num)
  have h3 := hN.mulBoundAux_6 (i := 2) (j := 4) (by norm_num)
  have h4 := hN.valPos4 4
  have h := mul_le_mul_of_nonneg_right (show K.erA 4 + K.erA 7 + K.erA 10 ≤ K.erA 2 by linarith) hN.valuePos_3.le
  rw [add_mul, add_mul] at h
  exact h
theorem varArithDep_5 : DepCondLiouvilleCond_3 := by
  intro varArith domDeg fderivEqAdd A d n ι _ _ K dep τ a hN hS V z x hz hx hcaseA
  obtain ⟨hxa, hW⟩ := hx
  have hb : ∀ β, x.s β ≤ 1 ∧ x.t β ≤ 1 := hW.1
  set l := V.subMemL x.s x.t x.β
  set T₀ := (V.x x.s x.t).step l
  have depCond_7 : -(K.erA 4 * K.J) ≤ poly2 d a.q a.Λ T₀ := V.valuationPrimesMulVecLin _ _ _ hb
  have hadm0 : a.IntLog 0 := fun i => by
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨hv1, -⟩ := fderivEqAdd a hN hS V
  have honeA : ∀ T, cardPos2 A (a.mv 0) T = T := fun T => by
    rw [a.exFilter]
    exact A.act.one Unit T
  have injectiveWord : A.StepGen T₀ := by
    have := (hv1 (a.mv 0) 0 x.s x.t l hW (a.submodMatrixDep 0 hadm0)).1.1
    rwa [honeA] at this
  have hinv : ∀ g : sgEquiv, poly2 d a.q (g • a.Λ) (cardPos2 A g T₀) = poly2 d a.q a.Λ T₀ :=
    fun g => (varArith.exact.t1 A d a.q g a.Λ).2.1 T₀ injectiveWord
  have hdegAux : ∀ g : sgEquiv, d.deg (cardPos2 A g T₀) = d.deg T₀ := fun g => d.act g T₀ injectiveWord
  have hvol : ∀ g : sgEquiv, (A.pl a.q).intE (g • a.Λ) = 0 := fun g => (A.intE3 a.q g a.Λ).1.trans a.intE
  have hsum := addLeMul_7 hN
  have hJA := hN.valuePos_3
  have hValueNonneg_56 := hN.valPos4 7
  have hMulLeMulOfNonnegLeftEq_6 := hN.valPos4 10
  have hMulPosEq_5 := mul_pos hMulLeMulOfNonnegLeftEq_6 hJA
  show -(K.erA 2 * K.J) ≤ poly2 d a.q (a.mv z • a.Λ) (cardPos2 A (a.mv x.y) T₀)
  rcases hcaseA with hy | ⟨hy, hst⟩ | ⟨hz0Aux, hsmImpl⟩
  · rw [hy, hinv]
    nlinarith
  · rw [hy, honeA]
    have cofNorm := (hv1 (a.mv z) z x.s x.t l hW (a.submodMatrixDep z hz)).2 hst
    have hT0Aux := (hv1 (a.mv 0) 0 x.s x.t l hW (a.submodMatrixDep 0 hadm0)).2 hst
    rw [honeA] at hT0Aux
    have hd : RLat.rkDist (cardPos2 A (a.mv z) T₀) T₀ ≤ 1 / (K.Q : ℝ) ^ 30 := powBoundAux_258 domDeg a hN hS cofNorm hT0Aux
    have hc := polynomialBound_10 varArith.exact.t2 d (hvol (a.mv z)) (T := cardPos2 A (a.mv z) T₀) (T' := T₀)
      (hdegAux (a.mv z)).symm
    rw [hinv] at hc
    have hdist : dist (a.mv z • a.Λ) L2Pt.o = dist a.Λ L2Pt.o := by
      calc dist (a.mv z • a.Λ) L2Pt.o = dist (a.mv z • a.Λ) (a.mv z • (L2Pt.o : A.X a.q)) := by
            rw [(A.intE3 a.q (a.mv z) L2Pt.o).2]
        _ = dist a.Λ L2Pt.o := dist_smul _ _ _
    have hlip : Real.log (a.q : ℕ) * dist (a.mv z • a.Λ) L2Pt.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
      rw [hdist]
      exact a.evalBd
    have hm : Real.log (a.q : ℕ) * (√(RLat.rkDist (cardPos2 A (a.mv z) T₀) T₀) * dist (a.mv z • a.Λ) L2Pt.o) ≤
        K.erA 7 * K.J := logLeMul_7 hN hd dist_nonneg hlip
    have hc' : poly2 d a.q a.Λ T₀ - Real.log (a.q : ℕ) * (√(RLat.rkDist (cardPos2 A (a.mv z) T₀) T₀) *
        dist (a.mv z • a.Λ) L2Pt.o) ≤ poly2 d a.q (a.mv z • a.Λ) T₀ := hc
    clear hv1 cofNorm hT0Aux hc hlip hdist hinv hdegAux hvol honeA injectiveWord
    linarith
  · rw [hz0Aux, a.exFilter, one_smul]
    obtain ⟨h, hNatDegreeEqPoly, hoff⟩ := a.small x.y hsmImpl
    have intermediateFieldAux_131 := (hv1 h x.y x.s x.t l hW hoff).1
    have hExp3 := (hv1 (a.mv x.y) x.y x.s x.t l hW (a.submodMatrixDep x.y hxa)).1
    have hd : RLat.rkDist (cardPos2 A h T₀) (cardPos2 A (a.mv x.y) T₀) ≤ 1 / (K.Q : ℝ) ^ 30 :=
      powBoundAux_258 domDeg a hN hS intermediateFieldAux_131 hExp3
    have hc := polynomialBound_10 varArith.exact.t2 d a.intE (T := cardPos2 A h T₀) (T' := cardPos2 A (a.mv x.y) T₀)
      ((hdegAux (a.mv x.y)).trans (hdegAux h).symm)
    have hm := logLeMul_7 hN hd dist_nonneg a.evalBd
    have homMove := (varArith.exact.t2 A d a.q a.Λ (h • a.Λ) a.intE (hvol h)).1 (cardPos2 A h T₀)
    rw [hinv, dist_comm] at homMove
    have algMap147 := (abs_le.1 homMove).1
    clear hv1 intermediateFieldAux_131 hExp3 hoff hinv hdegAux hvol honeA injectiveWord homMove
    linarith
end Arithmetic.E.UFRep
end
end
/- P.M11885 -/
section
namespace Arithmetic.E.PminBigOperatorsTheory
open Arithmetic.E.InlH
theorem offDataArith : SubmodCondCond :=
  offData_2 arithmeticElimInr arithmeticAux_83 arithmeticFilter_2
    WinWt.Datum.arithmeticFilter_4
    WinWt.Datum.castAux_25
    WinWt.SubmodSupportMonomCond.arithmeticFilter_8
    WinWt.SubmodSupportMonomCond.offData_3
    WinWt.MassSqrtSqTheory.arithmeticFilter_5
    WinWt.SubmodPrimesCond.arithmeticFilter_7
    WinWt.NumFieldFinrankCond_14.formMonic
    WinWt.SubmodPminCond.completionEqGoodReduction
    WinWt.SubmodLocCond_3.arithmeticFilter_6
theorem arithmeticAux_71 : ArithCond_74 :=
  arithmeticAux_149 arithmeticElimInr arithmeticAux_83 arithmeticFilter_2 offDataArith WinWt.CastNonnegBigOperatorsTheory.arithmeticCond_56
end Arithmetic.E.PminBigOperatorsTheory
end
/- P.M65696 -/
section
namespace Arithmetic.E.UFRep
theorem varArith : VarRepInlCondLiouvilleData where
  var := arithmeticElimInr
  leAddRightGood := arithmeticAux_83
  rep := InlH.arithmeticFilter_2
  arithmeticArithFilter := InlH.arithmeticArithFilter
  fib := PminBigOperatorsTheory.offDataArith
  arithmeticAux_71 := PminBigOperatorsTheory.arithmeticAux_71
  steps :=
    let ⟨e1, e2, i1A, w1A, mk, isHomogEqSum, prodEqMul, r1, r2, _, sumSm2⟩ := BdH.hUSupAtomDeg
    ⟨e1, e2, i1A, w1A, mk, isHomogEqSum, prodEqMul, r1, r2, sumSm2⟩
  cardBd := UnivFilterH.indepTop arithmeticElimInr arithmeticAux_83 InlH.arithmeticFilter_2
  exact := ValMvP.bGt
  unifEqRoot := AtomRulesTh.WinWt.rulesForAllData AtomRulesTh.cardDep AtomRulesTh.relativeInequalityAtDistCond AtomRulesTh.hokRelativeInequalityAt AtomRulesTh.ruleUnfold AtomRulesTh.WinWt.ruleForAllData
end Arithmetic.E.UFRep
end
/- P.M94494 -/
section
namespace Arithmetic.E.UFRep
theorem filter2 : BirationalData where
  liouvilleAux_30 := hQPowLePowLeft
  liouvilleAux_74 := factorialBoundPowBound
  liouvilleAux_77 := varArithRep
  liouvilleAux_78 := varArithPre
  liouvilleAux_76 := varArithFib
  arithmeticCond := transferAux
  liouvilleAux_2 := transferPoint
  liouvilleAux_44 := varArithHcard
  liouvilleAux_3 := hyHi
  liouvilleAux_75 := varArithTop
  liouvilleAux_73 := varArithTop_2
  liouvilleAux_9 := depMatrixDep
  liouvilleAux_13 := varArithHComp
  liouvilleAux_17 := varArithVar
  upperBound := hdistLog
  linearIndependentFintypeCardLe := hxSub
  liouvilleAux := depAux_33
  liouvilleAux_38 := depDepEq_2
  liouvilleAux_4 := depPderivGt
  liouvilleAux_12 := depInjective
  liouvilleAux_41 := varArithDep_6
  pointRep := varArithDep_2
  liouvilleAux_14 := depHshape
  liouvilleAux_15 := depLoc
  liouvilleAux_11 := varArithDep_4
  liouvilleAux_16 := varArithLattice
  liouvilleAux_40 := depUnfold
  liouvilleAux_42 := depOneLt
  liouvilleAux_36 := depHComp
  liouvilleAux_34 := varArithDep_3
  liouvilleAux_39 := depLeTrans
  liouvilleAux_37 := varArithDep
  liouvilleAux_72 := varArithDep_10
  liouvilleAux_25 := depZMod
  liouvilleAux_32 := hframeDep
  liouvilleAux_19 := depMvPoly
  liouvilleAux_33 := varArithDep_7
  liouvilleAux_22 := hKDep
  liouvilleAux_20 := depVar
  liouvilleAux_35 := varArithDep_9
  liouvilleAux_8 := boxOps
  liouvilleAux_7 := depSubgroupEquiv
  liouvilleAux_10 := fixDep
  liouvilleAux_21 := depMatrix_3
  corner := depMatrix_2
  liouvilleAux_23 := depBGt
  liouvilleAux_27 := varArithDep_5
  congruence := varArithDep_8
  liouville := cornerDep
  reduction := varHouse
  liouvilleAux_28 := cardLtOfLtOfLe
  othersAux := oneLtOnePos
  liouvilleAux_24 := hshapeEquivFin
  liouvilleAux_43 := congruenceLiouville
  liouvilleAux_18 := depthSize_2
  auxiliaryConstantUnfold := arithmeticCond_120
theorem arithmeticCondAux_2 : AtomRulesTh.ArithCond_266 auxiliaryConstant := arithmeticCondAux G.nonempty_binaryGaussianModel varArith filter2
theorem constantMCondAux : ConstantMCond auxiliaryConstant := AtomRulesTh.cardDepRuleUnfold auxiliaryConstant arithmeticCondAux_2
end Arithmetic.E.UFRep
end
/- P.M37779 -/
section
namespace Arithmetic
open E
open ConstTuple in
theorem E.coeffEq_365 : ConstantCConstantHCond :=
  ConstStmt.leTransConstantSizeC coeffEqConstantCoeff depSubmodDep depAux_27 coeffEq_3 (constantSizeCAux_2 arithmeticConstantTuple_3) oneLePow_2 leTransMulNonneg (hkOneLeCast depAux_27 arithmeticConstantTuple_3 ltOfLtOfLeUnfold mvPolyCastRingHom sizedSupLeSupRight sizedSupLeSupRight_2 hcongSupEq) valuePosOneNeZero hcongAux arithmeticConstantTuple_3
    ConstStmt.constantSizeCUnfold ConstStmt.hJAux ConstStmt.arithmeticAux_68
theorem constantZeroAux : CardCond_5 constZeroA :=
  derivativeConstantAux ConstantFamily.arithmeticComparisonConstant UFRep.constantMCondAux AtomRulesTh.arithmeticAux_191 E.coeffEq_365 ConstStmt.evalNe2
theorem abcStatementRelativeInequalityAt_4 (d n : ℕ) : AbcStatement.RelativeAt d (1 / (n + 1)) (A0A d n) :=
  abcStatementRelativeInequalityAt_3 constantZeroAux blockSizeAux F.arithmeticAux_48 A.arithmeticAux_39 MonicCond.arithmeticAux_153 d n
theorem abcStatementNaturalInequalityAt_5 (n : ℕ) : AbcStatement.NaturalInequalityAt (1 / (n + 1)) (smMat5 n) := PosMatSubD.arithmeticAux_126 n _ (abcStatementRelativeInequalityAt_4 1 n)
theorem abcStatementRelativeAbcWithCoarse : AbcStatement.RelativeAbcWithCoarseTower := relativeAbcWithCoarseTower abcStatementRelativeInequalityAt_4
theorem abcStatementNaturalAbcWithCoarse : AbcStatement.NaturalAbcWithCoarseTower := naturalAbcWithCoarseTower abcStatementNaturalInequalityAt_5
theorem E.abcStatementComputableRelativeAbc_8 : AbcStatement.ComputableRelativeAbc ∧ AbcStatement.ComputableNaturalAbc ∧ AbcStatement.ComputableRelativeAbcFixedExponent :=
  PosMatSubD.abcStatementComputableRelativeAbc_4 ConstantFamily.arithmeticComparisonConstant UFRep.constantMCondAux AtomRulesTh.arithmeticAux_191 E.coeffEq_365 ConstStmt.evalNe2
    blockSizeAux F.arithmeticAux_48 A.arithmeticAux_39 MonicCond.arithmeticAux_153 ConstantFamily.ncardCard_2
theorem abcStatementComputableRelativeAbc_6 : AbcStatement.ComputableRelativeAbc := E.abcStatementComputableRelativeAbc_8.1
theorem abcStatementComputableNaturalAbc : AbcStatement.ComputableNaturalAbc := E.abcStatementComputableRelativeAbc_8.2.1
theorem abcStatementComputableRelativeAbc_2 : AbcStatement.ComputableRelativeAbcFixedExponent := E.abcStatementComputableRelativeAbc_8.2.2
end Arithmetic
end

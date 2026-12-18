import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps
import Conjectures.Goldbach.AlreadFieldsGeneral.ArtinHasseExponentials2
import Conjectures.Goldbach.AlreadFieldsGeneral.CharPElimination3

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

/- P.M91517 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits NumberField modularCard
namespace LogFinrankSubmCond
/-- 整理多项式得幂恒等式。 -/
private theorem powEq_50 {J : ℝ} (hJA : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast hJA]
  congr 1
  ring
/-- 改写后证明所需的v存在。 -/
private theorem powEq_279 {J : ℝ} (hJA : 0 ≤ J) :
    ∃ v : ℝ, 0 ≤ v ∧ J = v ^ 20 ∧ J ^ (1 / 10 : ℝ) = v ^ 2 ∧ J ^ (1 / 5 : ℝ) = v ^ 4 ∧
      J ^ (3 / 5 : ℝ) = v ^ 12 ∧ J ^ (5 / 4 : ℝ) = v ^ 25 := by
  refine ⟨J ^ (1 / 20 : ℝ), Real.rpow_nonneg hJA _, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [powEq_50 hJA] <;> norm_num
end LogFinrankSubmCond
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
/-- 清分母后证明该结论。 -/
theorem hcardPar_2 : ArithAllDegreesFormCond_36 := by
  intro hf pb A n S₀ S b C Q V U p j₀ J t G Ω hP
  obtain ⟨htlAux, hlt, -, ⟨hLogNonneg_6, -, hHcard_5⟩, hmgCore, hHcard, hByEq_2, htrAux, hcard, isLtAux_6, -, hnt⟩ := pb hP
  obtain ⟨hParEq_2, hn0Aux, hNLeQ, hParEq, hUt⟩ := hP.par.hLe_4
  obtain ⟨hc₀, hPowEq_31, hValueNonneg_30, hlam, hκ, -, hMaxBound_2, hη⟩ := hP.above.eq
  obtain ⟨-, -, -, hPowLeJ_5⟩ := hP.par.size
  have hByEq_5 : (20 : ℝ) ≤ J := hP.facBd.powBd9
  have hJ0Aux : 0 ≤ J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  obtain ⟨v, hv0Aux, hJvAux, h10Aux, h5, dualCond_5, hLogEqLogLeSubOneOfPos⟩ := LogFinrankSubmCond.powEq_279 hJ0Aux
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast hParEq_2
  have hq1Aux : (1 : ℝ) ≤ Q := by linarith
  have hq0Aux : (0 : ℝ) < Q := by linarith
  have hLogBound_46 : (Q : ℝ) ^ 100 ≤ U := by
    have mvPowerSeriesPderiv_2 : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans hLogNonneg_6
    exact_mod_cast mvPowerSeriesPderiv_2
  have hu : (100 : ℝ) ≤ U := hq.trans ((le_self_pow₀ hq1Aux (by norm_num)).trans hLogBound_46)
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hut : ∀ k ≤ 60, (U : ℝ) ^ k ≤ t := fun k hk => (pow_le_pow_right₀ hu1 hk).trans hUt
  have ht1Aux : 1 ≤ t := (one_le_pow₀ hu1).trans hUt
  have ht0Aux : 0 ≤ t := by linarith
  have hqt : ∀ k ≤ 300, (Q : ℝ) ^ k ≤ t := fun k hk =>
    calc (Q : ℝ) ^ k ≤ (Q : ℝ) ^ 300 := pow_le_pow_right₀ hq1Aux hk
      _ = ((Q : ℝ) ^ 100) ^ 3 := by ring
      _ ≤ (U : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hLogBound_46 3
      _ ≤ t := hut 3 (by norm_num)
  rw [h10Aux] at hlt
  have hLamNonneg_2 : (0 : ℝ) ≤ S.lam := S.lam.2
  have hLamLeOne : (1 : ℝ) ≤ S.lam := (one_le_pow₀ ht1Aux).trans htlAux
  have hPowEq_272 : ∀ k ≤ 49, t ^ k ≤ v ^ 2 := fun k hk =>
    calc t ^ k ≤ t ^ 49 := pow_le_pow_right₀ ht1Aux hk
      _ = t ^ 20 * t ^ 29 := by ring
      _ ≤ S.lam * t ^ 29 := by gcongr
      _ ≤ v ^ 2 := hlt
  have hLamEqLeMulOfOneLeRight : (S.lam : ℝ) ≤ v ^ 2 := (le_mul_of_one_le_right hLamNonneg_2 (one_le_pow₀ ht1Aux)).trans hlt
  have htv : t ≤ v := by
    have h2 : t ^ 2 ≤ v ^ 2 := hPowEq_272 2 (by norm_num)
    exact (pow_le_pow_iff_left₀ ht0Aux hv0Aux (by norm_num)).1 h2
  have hv1 : 1 ≤ v := ht1Aux.trans htv
  have hvv : ∀ {a c : ℕ}, a ≤ c → v ^ a ≤ v ^ c := fun h => pow_le_pow_right₀ hv1 h
  have hqv : ∀ k ≤ 300, ∀ m ≠ 0, (Q : ℝ) ^ k ≤ v ^ m := fun k hk m hm =>
    ((hqt k hk).trans htv).trans (le_self_pow₀ hv1 hm)
  have hPowEq_313 : t ≤ v ^ 2 := by simpa using hPowEq_272 1 (by norm_num)
  have hPowEq_314 : v ^ 2 ≤ J := hJvAux ▸ hvv (by norm_num)
  have htJ : t ≤ J := hPowEq_313.trans hPowEq_314
  have hLamEqFieldSimp : (S.lam : ℝ) ≤ J := hLamEqLeMulOfOneLeRight.trans hPowEq_314
  have real60 : ∀ k ≤ 300, (Q : ℝ) ^ k ≤ J := fun k hk => (hqt k hk).trans htJ
  have hρ : (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 2 := Nat.floor_le (by positivity)
  have kAux : (0 : ℝ) ≤ ⌊v ^ 2⌋₊ := Nat.cast_nonneg _
  have hLamEqOneLeMulOfOneLeOfOneLe : 1 ≤ (U : ℝ) ^ 9 * S.lam := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) hLamLeOne
  have isIntegralIntermediateField_3 : ((expLogFinrank S V U J t).ρ : ℝ) ≤ 2 * (U : ℝ) ^ 9 * S.lam := by
    have := Nat.ceil_lt_add_one (R := ℝ) (a := (U : ℝ) ^ 9 * S.lam) (by linarith)
    change ((⌈(U : ℝ) ^ 9 * S.lam⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  have hCeilPosEq_3 : 1 ≤ (expLogFinrank S V U J t).ρ := Nat.ceil_pos.2 (lt_of_lt_of_le one_pos hLamEqOneLeMulOfOneLeOfOneLe)
  have sqrtAux_22 : (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((expLogFinrank S V U J t).ρ : ℝ)) ≤ v ^ 2 :=
    calc (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((expLogFinrank S V U J t).ρ : ℝ))
          ≤ (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * (2 * (U : ℝ) ^ 9 * S.lam)) := by gcongr
      _ = S.lam * ((Q : ℝ) ^ 167 * (2 * (U : ℝ) ^ 9)) := by ring
      _ ≤ S.lam * (t * t) := by
          gcongr
          · exact hqt 167 (by norm_num)
          · calc 2 * (U : ℝ) ^ 9 ≤ U * (U : ℝ) ^ 9 := by gcongr; linarith
              _ = (U : ℝ) ^ 10 := by ring
              _ ≤ t := hut 10 (by norm_num)
      _ ≤ S.lam * t ^ 29 := by
          rw [← sq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1Aux (by norm_num)) hLamNonneg_2
      _ ≤ v ^ 2 := hlt
  have mvPowerSeriesPderiv : (Ω.r : ℝ) ≤ U := by exact_mod_cast hHcard_5
  obtain ⟨-, -, -, -, -, -, -, hPowEqCastNonneg, -⟩ := hf (0 : 𝓞 A.F) 0
  have hUnfoldEq_27 : 0 ≤ indicatorEq_3 A.F n := by unfold indicatorEq_3; positivity
  have hParEq_3 : 0 ≤ logAux_4 A.F := hP.par.size.2.1
  have hLogFinrankEq_8 : (Q : ℝ) * logFinrank_2 A.F ≤ J :=
    calc (Q : ℝ) * logFinrank_2 A.F ≤ (Q : ℝ) ^ 100 * logFinrank_2 A.F := by
          gcongr; exact le_self_pow₀ hq1Aux (by norm_num)
      _ ≤ (Q : ℝ) ^ 100 * (logAux_4 A.F + logFinrank_2 A.F + indicatorEq_3 A.F n) := by
          gcongr; linarith
      _ ≤ J := hPowLeJ_5
  have hLogFinrankEqBy_2 : logFinrank_2 A.F ≤ J / Q := by
    rw [le_div_iff₀ hq0Aux, mul_comm]; exact hLogFinrankEq_8
  refine
    { hLe_4 := hParEq_2
      nStrictBound := hn0Aux
      addBd6 := hNLeQ
      powBd9 := real60 60 (by norm_num)
      powBd15 := ?_
      zilberHeights := ?_
      tr := ?_
      lamBinEnt := ?_
      low := ?_
      lamBinEntropy_2 := ?_
      logBd := ?_
      arithmeticOrder := ?_
      logDetEqMax := ?_
      subA := ?_
      nodes := ?_
      cardGt2 := ?_
      field := ?_
      depth := hP.par.depth.2.2 }
  ·
    change (Q : ℝ) ^ 60 ≤ (S.lam : ℝ)
    exact (hqt 60 (by norm_num)).trans ((le_self_pow₀ ht1Aux (by norm_num)).trans htlAux)
  ·
    change (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2
    rw [hκ, hlam]
    obtain ⟨k1A, k2A, -, k4⟩ := hP.num.zilberHeights
    exact ⟨k1A.trans k2A, k4⟩
  ·
    change S.algIndepEqZero ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    refine ⟨htrAux.trans (one_div_le_one_div_of_le (by positivity) (hqt 60 (by norm_num))), ?_⟩
    rw [hη, hP.num.η, inv_pow, one_div]
    exact inv_anti₀ (by positivity) ((real60 60 (by norm_num)).trans (le_self_pow₀ hJ1 (by norm_num)))
  ·
    change S.lamBinEnt ≤ J / (Q : ℝ) ^ 60
    rw [dualCond_5] at hmgCore
    rw [le_div_iff₀ (by positivity)]
    have h8Aux : (Q : ℝ) ^ 60 ≤ v ^ 8 := hqv 60 (by norm_num) 8 (by norm_num)
    calc S.lamBinEnt * (Q : ℝ) ^ 60 ≤ v ^ 12 * v ^ 8 := mul_le_mul hmgCore h8Aux (by positivity) (by positivity)
      _ = J := by rw [hJvAux]; ring
  ·
    change Q ^ 200 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.ratFuncSubmodule ∧
      (Q : ℝ) ^ 200 * ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) * J ^ 2 ≤ S.TrdegOverCondition ∧ J ≤ J ^ 2 ∧
        (S.lam : ℝ) ≤ ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ)
    rw [h10Aux]
    have hPowEq_326 : (Q : ℝ) ^ 200 ≤ v ^ 2 := (hqt 200 (by norm_num)).trans hPowEq_313
    have h4 : (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 4 :=
      calc (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 2 * v ^ 2 := mul_le_mul hPowEq_326 hρ kAux (by positivity)
        _ = v ^ 4 := by ring
    refine ⟨?_, ?_, le_self_pow₀ hJ1 (by norm_num), ?_⟩
    · have : (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ S.ratFuncSubmodule := h4.trans (h5 ▸ isLtAux_6)
      exact_mod_cast this
    · rw [hMaxBound_2, hP.num.TrdegOverCondition]
      calc (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) * J ^ 2 ≤ v ^ 4 * J ^ 2 := by gcongr
        _ ≤ J * J ^ 2 := by gcongr; exact hJvAux ▸ hvv (by norm_num)
        _ = J ^ 3 := by ring
    · have hN : (S.lam : ℝ) = ((⌈t ^ b⌉₊ : ℕ) : ℝ) := by rw [hlam]; exact hP.num.lam
      rw [hN]
      exact_mod_cast Nat.le_floor (hN ▸ hLamEqLeMulOfOneLeRight)
  ·
    change 0 ≤ S.lamBinEntropy_2 ∧ (Q : ℝ) ^ 20 * S.lamBinEntropy_2 ≤ J ^ 6 ∧
      (Q : ℝ) ^ 20 * (((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) * J ^ 2) ≤ S.η * J ^ 6
    rw [h10Aux, hη, hP.num.η]
    have h21 : 24 * (Q : ℝ) ^ 20 ≤ J :=
      calc 24 * (Q : ℝ) ^ 20 ≤ Q * (Q : ℝ) ^ 20 := by gcongr; linarith
        _ = (Q : ℝ) ^ 21 := by ring
        _ ≤ J := real60 21 (by norm_num)
    have memComplSingletonIff : (Q : ℝ) ^ 20 ≤ v ^ 2 :=
      (hqt 20 (by norm_num)).trans hPowEq_313
    refine ⟨hHcard, ?_, ?_⟩
    · calc (Q : ℝ) ^ 20 * S.lamBinEntropy_2 ≤ (Q : ℝ) ^ 20 * (24 * J ^ 5) := by gcongr
        _ = (24 * (Q : ℝ) ^ 20) * J ^ 5 := by ring
        _ ≤ J * J ^ 5 := by gcongr
        _ = J ^ 6 := by ring
    · have extAux_18 : J⁻¹ ^ 2 * J ^ 6 = J ^ 4 := by
        have : J ≠ 0 := by linarith
        field_simp
      rw [extAux_18]
      calc (Q : ℝ) ^ 20 * ((⌊v ^ 2⌋₊ : ℝ) * J ^ 2) ≤ v ^ 2 * (v ^ 2 * J ^ 2) := by gcongr
        _ = v ^ 4 * J ^ 2 := by ring
        _ ≤ J ^ 2 * J ^ 2 := by
            gcongr; rw [hJvAux, ← pow_mul]; exact hvv (by norm_num)
        _ = J ^ 4 := by ring
  ·
    change (Q : ℝ) ^ 60 * J ^ 6 < S.card
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr; exact real60 60 (by norm_num)
      _ = J ^ 7 := by ring
      _ < J ^ 8 := pow_lt_pow_right₀ (by linarith) (by norm_num)
      _ ≤ S.card := hcard
  ·
    change 0 < Real.exp (-10 * t) ∧
      (Q : ℝ) ^ 80 * 2 ^ Ω.r * Real.exp (n * S.memOfValuationLeOne - t ^ 2) ≤ Real.exp (-10 * t)
    rw [hValueNonneg_30, hP.num.memOfValuationLeOne]
    refine ⟨Real.exp_pos _, ?_⟩
    have hrtCore : (Ω.r : ℝ) ≤ t := by linarith [hut 1 (by norm_num), pow_one (U : ℝ)]
    have hAddNeZero : (2 : ℝ) ^ Ω.r ≤ Real.exp t :=
      calc (2 : ℝ) ^ Ω.r ≤ Real.exp 1 ^ Ω.r :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
        _ = Real.exp (Ω.r * 1) := (Real.exp_nat_mul 1 Ω.r).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 (by linarith)
    have hExpEq_33 : (Q : ℝ) ^ 80 ≤ Real.exp t :=
      (hqt 80 (by norm_num)).trans (by linarith [Real.add_one_le_exp t])
    have hlinAux : (n : ℝ) * (11 * t) - t ^ 2 ≤ -20 * t :=
      calc (n : ℝ) * (11 * t) - t ^ 2 = t * (11 * n - t) := by ring
        _ ≤ t * (-20) := mul_le_mul_of_nonneg_left (by linarith) ht0Aux
        _ = -20 * t := by ring
    calc (Q : ℝ) ^ 80 * 2 ^ Ω.r * Real.exp (n * (11 * t) - t ^ 2)
          ≤ Real.exp t * Real.exp t * Real.exp (-20 * t) := by
          gcongr
      _ = Real.exp (-18 * t) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-10 * t) := Real.exp_le_exp.2 (by linarith)
  ·
    change 1 ≤ t ^ 2 ∧ 0 ≤ S.memOfValuationLeOne ∧ t ^ 2 + S.memOfValuationLeOne ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + 2 * 0 * (Ω.r : ℝ) ≤ J / (Q : ℝ) ^ 12 + 3 * t ^ 2 ∧
        J / (Q : ℝ) ^ 12 + 3 * t ^ 2 ≤ 2 * (J / (Q : ℝ) ^ 12) ∧ (0 : ℝ) ≤ 0
    rw [hValueNonneg_30, hP.num.memOfValuationLeOne]
    refine ⟨one_le_pow₀ ht1Aux, by linarith, ?_, by simp, ?_, le_rfl⟩
    · rw [le_div_iff₀ (by positivity)]
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ (12 * t ^ 2) * (Q : ℝ) ^ 60 := by
            gcongr; linarith [le_self_pow₀ ht1Aux two_ne_zero]
        _ = t ^ 2 * (12 * (Q : ℝ) ^ 60) := by ring
        _ ≤ t ^ 2 * t := by
            gcongr
            calc 12 * (Q : ℝ) ^ 60 ≤ Q * (Q : ℝ) ^ 60 := by gcongr; linarith
              _ = (Q : ℝ) ^ 61 := by ring
              _ ≤ t := hqt 61 (by norm_num)
        _ = t ^ 3 := by ring
        _ ≤ J := (hPowEq_272 3 (by norm_num)).trans hPowEq_314
    · have hkeyAux : 3 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        calc 3 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (3 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * (Q * (Q : ℝ) ^ 12) := by gcongr; linarith
          _ = t ^ 2 * (Q : ℝ) ^ 13 := by ring
          _ ≤ t ^ 2 * t := by gcongr; exact hqt 13 (by norm_num)
          _ = t ^ 3 := by ring
          _ ≤ J := (hPowEq_272 3 (by norm_num)).trans hPowEq_314
      linarith
  ·
    intro P hPW
    obtain ⟨p1, p2⟩ := hP.num.subA P.1 (hP.above.mem P hPW)
    refine ⟨?_, p2⟩
    change (S.lam : ℝ) ^ 3 ≤ ((P.1 : ℕ) : ℝ)
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := pow_le_pow_left₀ hLamNonneg_2 hLamEqFieldSimp 3
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    change Q ^ 122 ≤ Q ^ 122 ∧ Q ^ 122 * (Q ^ 45 * (expLogFinrank S V U J t).ρ) ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2 ∧ 2 * Q ^ 122 < S.pmin ∧
      ((Q ^ 122 : ℕ) : ℝ) ≤ Real.exp (t ^ 2) ∧
      logAux_6 S.c₀ (Q ^ 122) (Q ^ 45 * (expLogFinrank S V U J t).ρ) (Q ^ 122) ≤ J ∧
      20 * (((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ)) ^ 2 * J ≤ J ^ 2 ∧ ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) ≤ J
    rw [h10Aux, hLogEqLogLeSubOneOfPos]
    have hAckBoundEqMulLeOfLeOneLeft : (⌊v ^ 2⌋₊ : ℝ) ≤ J := hρ.trans hPowEq_314
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, hAckBoundEqMulLeOfLeOneLeft⟩
    · apply Nat.le_floor
      push_cast
      exact sqrtAux_22
    · push_cast
      have dep131 : (Q : ℝ) ^ 122 ≤ v ^ 15 := hqv 122 (by norm_num) 15 (by norm_num)
      calc (Q : ℝ) ^ 122 * v ^ 25 ≤ v ^ 15 * v ^ 25 := by gcongr
        _ = J ^ 2 := by rw [hJvAux]; ring
    · rw [hPowEq_31]
      have hp : (2 * (Q : ℝ) ^ 122) < S₀.pmin :=
        calc 2 * (Q : ℝ) ^ 122 < Q * (Q : ℝ) ^ 122 := by gcongr; linarith
          _ = (Q : ℝ) ^ 123 := by ring
          _ ≤ J := real60 123 (by norm_num)
          _ ≤ J ^ 10 := le_self_pow₀ hJ1 (by norm_num)
          _ ≤ S₀.pmin := hP.num.pmin
      exact_mod_cast hp
    · push_cast
      calc (Q : ℝ) ^ 122 ≤ t := hqt 122 (by norm_num)
        _ ≤ t ^ 2 := le_self_pow₀ ht1Aux (by norm_num)
        _ ≤ Real.exp (t ^ 2) := by linarith [Real.add_one_le_exp (t ^ 2)]
    · rw [hc₀]
      unfold logAux_6
      push_cast
      have hClosedBallMembership : (0 : ℝ) ≤ (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((expLogFinrank S V U J t).ρ : ℝ)) := by
        positivity
      generalize (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((expLogFinrank S V U J t).ρ : ℝ)) = X at hClosedBallMembership sqrtAux_22 ⊢
      have hc : 4000 * (Q : ℝ) ^ 122 ≤ v ^ 14 :=
        calc 4000 * (Q : ℝ) ^ 122 ≤ Q * Q * (Q : ℝ) ^ 122 := by gcongr; nlinarith
          _ = (Q : ℝ) ^ 124 := by ring
          _ ≤ v ^ 14 := hqv 124 (by norm_num) 14 (by norm_num)
      calc (2000 : ℝ) * X ^ 2 * Real.log (2 * (Q : ℝ) ^ 122 * X)
            ≤ 2000 * X ^ 2 * (2 * (Q : ℝ) ^ 122 * X) :=
            mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
        _ = (4000 * (Q : ℝ) ^ 122) * X ^ 3 := by ring
        _ ≤ v ^ 14 * (v ^ 2) ^ 3 := by gcongr
        _ = J := by rw [hJvAux]; ring
    · calc 20 * (⌊v ^ 2⌋₊ : ℝ) ^ 2 * J ≤ 20 * (v ^ 2) ^ 2 * J := by gcongr
        _ ≤ v ^ 20 * J := by
            gcongr
            calc 20 * (v ^ 2) ^ 2 ≤ v * v ^ 4 := by rw [← pow_mul]; gcongr; linarith
              _ = v ^ 5 := by ring
              _ ≤ v ^ 20 := hvv (by norm_num)
        _ = J ^ 2 := by rw [← hJvAux]; ring
  ·
    change Q ^ 45 * (expLogFinrank S V U J t).ρ ≤ Q ^ 45 * (expLogFinrank S V U J t).ρ ∧
      1 ≤ (expLogFinrank S V U J t).ρ ∧ (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 * J ≤ J ^ (5 / 4 : ℝ) ∧
      6 * √(((Q ^ 45 * (expLogFinrank S V U J t).ρ : ℕ) : ℝ)) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    refine ⟨le_rfl, hCeilPosEq_3, ?_, ?_⟩
    · rw [hLogEqLogLeSubOneOfPos]
      have h4 : (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 ≤ v ^ 4 :=
        calc (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 ≤ t ^ 58 * (S.lam : ℝ) ^ 2 := by
              gcongr; exact (hqt 30 (by norm_num)).trans (le_self_pow₀ ht1Aux (by norm_num))
          _ = ((S.lam : ℝ) * t ^ 29) ^ 2 := by ring
          _ ≤ (v ^ 2) ^ 2 := by gcongr
          _ = v ^ 4 := by ring
      calc (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 * J ≤ v ^ 4 * v ^ 20 := by rw [hJvAux]; gcongr
        _ = v ^ 24 := by ring
        _ ≤ v ^ 25 := hvv (by norm_num)
    · push_cast
      have hPowEq_29 : (0 : ℝ) < 6 * (Q : ℝ) ^ 60 := by positivity
      have hs : √((Q : ℝ) ^ 45 * ((expLogFinrank S V U J t).ρ : ℝ)) ≤
          (S.lam : ℝ) / (6 * (Q : ℝ) ^ 60) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [div_pow, le_div_iff₀ (by positivity)]
        have hLamEq_7 : 72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 ≤ S.lam :=
          calc 72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 ≤ Q * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 := by
                gcongr; linarith
            _ = (Q : ℝ) ^ 166 * (U : ℝ) ^ 9 := by ring
            _ ≤ t * t := by gcongr; exacts [hqt 166 (by norm_num), hut 9 (by norm_num)]
            _ = t ^ 2 := by ring
            _ ≤ t ^ 20 := pow_le_pow_right₀ ht1Aux (by norm_num)
            _ ≤ S.lam := htlAux
        calc (Q : ℝ) ^ 45 * ((expLogFinrank S V U J t).ρ : ℝ) * (6 * (Q : ℝ) ^ 60) ^ 2
              ≤ (Q : ℝ) ^ 45 * (2 * (U : ℝ) ^ 9 * S.lam) * (6 * (Q : ℝ) ^ 60) ^ 2 := by gcongr
          _ = S.lam * (72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9) := by ring
          _ ≤ S.lam * S.lam := by gcongr
          _ = (S.lam : ℝ) ^ 2 := by ring
      calc 6 * √((Q : ℝ) ^ 45 * ((expLogFinrank S V U J t).ρ : ℝ))
            ≤ 6 * ((S.lam : ℝ) / (6 * (Q : ℝ) ^ 60)) := by gcongr
        _ = (S.lam : ℝ) / (Q : ℝ) ^ 60 := by field_simp
  ·
    change logFinrank_2 A.F ≤ J ∧ (Ω.r : ℝ) ≤ J / (Q : ℝ) ∧ ∀ I, localHeight (Ω.mon I) ≤ J / (Q : ℝ)
    refine ⟨hLogFinrankEqBy_2.trans (div_le_self hJ0Aux hq1Aux), ?_, fun I => (Ω.le I).trans hLogFinrankEqBy_2⟩
    rw [le_div_iff₀ hq0Aux]
    calc (Ω.r : ℝ) * Q ≤ U * U := by
          gcongr; exact_mod_cast (le_self_pow₀ hq1Aux (by norm_num)).trans hLogBound_46
      _ = (U : ℝ) ^ 2 := by ring
      _ ≤ J := (hut 2 (by norm_num)).trans htJ
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M82094 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH dep3 DepCond_2)
open Arithmetic.G (InrD mat2)
namespace ToBlocksCond
/-- 由整数约束推出所需的b₀存在。 -/
private theorem existsDepSubmatrixEq {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ b₀ : InrD dep, G.InrD.submatId b₀ = l ∧ G.InrD.matDep b₀ = 0 ∧ ∀ β : InrD dep, G.InrD.submatId β = l → β = b₀ := by
  refine ⟨⟨(l, 0), by change 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj' : j < dep l' := hj
  have hj0 : j = 0 := by omega
  subst hj0
  rfl
/-- 分情形证明dep3恒等式。 -/
private theorem depAux_47 {n o : ℕ} (ho : o < n) (i : ℕ) :
    (dep3 (n := n) o i : Fin n → ℝ≥0) = infA ⟨o, ho⟩ i := by
  funext j
  unfold dep3 infA
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]
variable {A : SmMask} {n : ℕ}
/-- 化简后证明和式恒等式。 -/
private theorem addNeRat (K : RealDep A n) (c d : K.C → ℤ) : K.val (c + d) = K.val c + K.val d := by
  simp [RealDep.val, add_mul, Finset.sum_add_distrib]
/-- 化简后证明K.val为零。 -/
private theorem valEqZero2 (K : RealDep A n) : K.val (0 : K.C → ℤ) = 0 := by
  simp [RealDep.val]
/-- 化简后证明K.val恒等式。 -/
private theorem singleEq_48 (K : RealDep A n) (m : ℤ) : K.val (Pi.single (∅ : K.C) m) = (m : A.psIdl) := by
  simp [RealDep.val, Pi.single_apply, K.hMonEqOne]
/-- 分情形证明matrixAux_31恒等式。 -/
private theorem matrixEqMatrixDep {ι : Type} [DecidableEq ι] (K : RealDep A n) {dep : ι → ℕ} {l : ι}
    {b₀ : InrD dep} (hb₀ : G.InrD.submatId b₀ = l) (huniq : ∀ β : InrD dep, G.InrD.submatId β = l → β = b₀)
    (z z' : ι → K.C → ℤ) (c : A.psIdl) (hoff : ∀ l', l' ≠ l → z' l' = z l')
    (hvalAux : K.val (z' l) = K.val (z l) + c) :
    matrixAux_31 (fun _ : Unit => ((b₀, false) : mat2 dep)) (fun _ => (b₀, true)) (fun _ => c)
      (matrixDep_4 K dep z) = matrixDep_4 K dep z' := by
  funext x x'
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [matrixAux_31, matrixDep_4, G.rkE]
  | false =>
    by_cases hβ : β = b₀
    · subst hβ
      simp only [matrixAux_31, matrixDep_4, G.rkE, hb₀, hvalAux, Finset.univ_unique, Finset.sum_singleton,
        ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have hl : G.InrD.submatId β ≠ l := fun h => hβ (huniq β h)
      have hNeA : ((b₀, false) : mat2 dep) ≠ (β, false) := fun h => hβ (Prod.mk.inj h).1.symm
      simp [matrixAux_31, matrixDep_4, G.rkE, hNeA, hoff _ hl]
/-- 由线性关系推出RLat.rel至多为一。 -/
private theorem relLeOne (X Y : A.M.Sub Unit) : RLat.rel X Y ≤ 1 := by
  have mass : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have h₁ := CRL.leTopNonnegLe X
  have h₂ := CRL.padicNonneg (X ⊓ Y)
  rw [RLat.rel]
  linarith
/-- 由线性关系推出localHeight的上界。 -/
private theorem addBound_359 (house : NumberFieldExpCond_2) (K : RealDep A n) (hN : K.LamLowDepData) (c : K.C → ℤ) (X : ℝ)
    (hX : 0 ≤ X) (hc : ∀ I, |(c I : ℝ)| ≤ Real.exp X) :
    localHeight (K.val c) ≤ X + 2 * (K.J / K.Q) + 1 := by
  have isCoprimeIdeal_4 : 0 ≤ K.J / K.Q := div_nonneg hN.valuePos_3.le hN.starPos.le
  have htermA : ∀ I, localHeight ((c I : A.psIdl) * K.mon I) ≤ X + K.J / K.Q := fun I => by
    have h₁ := (house ((c I : ℤ) : A.psIdl) (K.mon I)).2.2.1
    have h₂ := (house (0 : A.psIdl) 0).2.2.2.2.2.2.1 (c I) X hX (hc I)
    have h₃ := hN.field.2.2 I
    linarith
  have hsum := ((house (0 : A.psIdl) 0).2.2.2.2.2.2.2.2 (fun I => (c I : A.psIdl) * K.mon I)
    (X + K.J / K.Q) (by positivity) htermA).1
  have hcard : Real.log (Fintype.card K.C + 1) ≤ K.J / K.Q + 1 := by
    rw [Fintype.card_finset, Fintype.card_fin]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have hpowA : ((2 ^ K.r : ℕ) : ℝ) + 1 ≤ Real.exp (K.r + 1) := by
      push_cast
      have h1 : (1 : ℝ) ≤ 2 ^ K.r := one_le_pow₀ (by norm_num)
      calc (2 : ℝ) ^ K.r + 1 ≤ 2 ^ (K.r + 1) := by rw [pow_succ]; linarith
        _ ≤ Real.exp 1 ^ (K.r + 1) := pow_le_pow_left₀ (by norm_num) h2 _
        _ = Real.exp (K.r + 1) := by rw [← Real.exp_nat_mul, mul_one]; push_cast; rfl
    have := (Real.log_le_iff_le_exp (by positivity)).2 hpowA
    have hr := hN.field.2.1
    linarith
  simp only [RealDep.val]
  linarith
set_option maxRecDepth 4096 in
/-- 清分母后证明len的上界。 -/
private theorem lenLeMul {K : RealDep A n} (hN : K.LamLowDepData) {len G lieSubalgebraLieSpan r : ℝ}
    (hlen : len ≤ G * lieSubalgebraLieSpan * r) (hG0Aux : 0 ≤ G) (hGLeLam : G ≤ K.Q * K.lam) (hValueNonneg_92 : 0 ≤ lieSubalgebraLieSpan)
    (hlu : lieSubalgebraLieSpan ≤ K.realAux_2) (hr : r ≤ 1) : len ≤ 3 * K.tiA 2 * K.J := by
  have hIdealEqBy := hN.valuePos_3
  have maxNonnegative_9 : K.realAux_2 ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [hN.logDetEqMax.2.1, hN.logDetEqMax.2.2.1]
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.tiA 59 * K.J := by
    rw [RealDep.LamLowDepData.lamEq_4]
    have := (hN.powBd2 59).ne'
    field_simp
  have h₁ : G * lieSubalgebraLieSpan * r ≤ G * K.realAux_2 := by
    have := mul_le_mul_of_nonneg_left hlu hG0Aux
    have h0 : 0 ≤ G * lieSubalgebraLieSpan := mul_nonneg hG0Aux hValueNonneg_92
    nlinarith
  have h₂ : G * K.realAux_2 ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul hGLeLam maxNonnegative_9 (by linarith [hN.logDetEqMax.1]) (mul_nonneg hN.starPos.le hN.lamStrictBd.le)
  have h₃ := mul_le_mul_of_nonneg_right (hN.powLeLeOneInvPosLe (i := 2) (j := 59) (by norm_num)) hIdealEqBy.le
  have h₄ := mul_pos (hN.valPos4 2) hIdealEqBy
  linarith
/-- 由线性关系推出mid的上界。 -/
private theorem midLeMul {K : RealDep A n} (hN : K.LamLowDepData) {mid Lw rangeNatDegree_2 logDet hg lamBinEnt : ℝ}
    (hk : (1 : ℝ) ≤ K.k) (h0 : 0 ≤ mid) (hL : K.k * K.tiA 4 ≤ Lw)
    (hAlgebraMapLeT : Lw * mid ≤ K.k * rangeNatDegree_2 - logDet + lamBinEnt) (hHL : K.k * (hg - 3 * K.tiA 9 * K.lam * K.J) ≤ logDet)
    (hDx : rangeNatDegree_2 ≤ hg + K.tiA 60 * K.lam * K.J) (hmgCore : lamBinEnt ≤ K.J) : mid ≤ 5 * K.tiA 5 * K.J := by
  have hValueEqZero_15 : (0 : ℝ) < K.k := one_pos.trans_le hk
  have hIdealEqBy := hN.valuePos_3
  have hprodA : K.tiA 4 * K.tiA 5 = K.tiA 9 * K.lam := RealDep.LamLowDepData.mulEqLam 4 5
  have hKBound_5 : K.J ≤ K.k * K.tiA 9 * K.lam * K.J := by
    have h₂ : (1 : ℝ) ≤ K.k * K.tiA 9 * K.lam :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk
        (hN.oneBound_7 (by norm_num))) hN.lamBound_3
    exact le_mul_of_one_le_left hIdealEqBy.le h₂
  have relIndexAux_2 : (K.k : ℝ) * (K.tiA 60 * K.lam * K.J) ≤ K.k * (K.tiA 9 * K.lam * K.J) := by
    have h₁ := hN.powLeLeOneInvPosLe (i := 9) (j := 60) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hN.lamStrictBd.le) hIdealEqBy.le
    exact mul_le_mul_of_nonneg_left h₂ hValueEqZero_15.le
  have hValueEqZero_19 := mul_le_mul_of_nonneg_left hDx hValueEqZero_15.le
  have primeFactorsAux_7 : (K.k : ℝ) * K.tiA 4 * mid ≤ Lw * mid := mul_le_mul_of_nonneg_right hL h0
  have key : (K.k : ℝ) * K.tiA 4 * mid ≤ (K.k : ℝ) * K.tiA 4 * (5 * K.tiA 5 * K.J) := by
    have e : (K.k : ℝ) * K.tiA 4 * (5 * K.tiA 5 * K.J) = 5 * (K.k * K.tiA 9 * K.lam * K.J) := by
      rw [show (K.k : ℝ) * K.tiA 4 * (5 * K.tiA 5 * K.J) = 5 * (K.k * (K.tiA 4 * K.tiA 5) * K.J) by
        ring, hprodA]
      ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_left key (mul_pos hValueEqZero_15 (hN.valPos4 4))
/-- 清分母后证明hValuationEqEq_6的上界。 -/
private theorem primrecSuccNonneg_7 {K : RealDep A n} (hN : K.LamLowDepData)
    {hValuationEqEq_6 shapeAux_4 shapeAux_3 shapeAux_2 shapeAux_5 G r₁ r₂ d₁ d₂ : ℝ} (t₁ : hValuationEqEq_6 ≤ shapeAux_4 + shapeAux_3) (t₂ : shapeAux_3 ≤ shapeAux_2 + shapeAux_5)
    (l₁ : shapeAux_4 ≤ G * r₁) (l₂ : shapeAux_5 ≤ G * r₂) (hmid : shapeAux_2 ≤ 5 * K.tiA 5 * K.J)
    (hG : G ≤ K.Q * K.lam * (3 * K.J)) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hd₁ : r₁ ≤ d₁)
    (hd₂ : r₂ ≤ d₂)
    (dA : d₁ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + (1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.tiA 4) / K.lam) +
      1 / (K.Q : ℝ) ^ 60))
    (dBCore : d₂ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + 2 * (5 * K.tiA 4) / K.lam + 1 / (K.Q : ℝ) ^ 32 +
      1 / (K.Q : ℝ) ^ 60)) : hValuationEqEq_6 ≤ 3 * K.tiA 2 * K.J := by
  have hIdealEqBy := hN.valuePos_3
  have hw : (1 : ℝ) / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.powBoundAux_20 (x := 1) zero_le_one (i := 4) (j := 32) (by norm_num)
    linarith
  have hw' : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.powBoundAux_20 (x := 1) zero_le_one (i := 4) (j := 60) (by norm_num)
    linarith
  have hq4 := (hN.powBd2 4).ne'
  have hAlgNeZero := hN.lamStrictBd.ne'
  have hr₁' : 2 * (2 * K.tiA 4) / K.lam = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [RealDep.LamLowDepData.lamEq_4]
    field_simp
    ring
  have hr₂' : 2 * (5 * K.tiA 4) / K.lam = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [RealDep.LamLowDepData.lamEq_4]
    field_simp
    ring
  rw [hr₁'] at dA
  rw [hr₂'] at dBCore
  have hw0 : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
  have hsum : r₁ + r₂ ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by linarith
  have realAux_73 : 0 ≤ K.Q * K.lam * (3 * K.J) := by
    have := hN.starPos
    have := hN.lamStrictBd
    positivity
  have h₂ := mul_le_mul hG hsum (add_nonneg hr₁ hr₂) realAux_73
  have e : K.Q * K.lam * (3 * K.J) * (30 * (1 / (K.Q : ℝ) ^ 4)) = 90 * K.tiA 3 * K.J := by
    rw [RealDep.LamLowDepData.lamEq_4]
    have := (hN.powBd2 3).ne'
    field_simp
    ring
  have hfin : 90 * K.tiA 3 * K.J + 5 * K.tiA 5 * K.J ≤ 3 * K.tiA 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (hN.mulBoundAux_6 (i := 2) (j := 3) (by norm_num)) hIdealEqBy.le
    have h₃ := mul_le_mul_of_nonneg_right (hN.mulBoundAux_6 (i := 2) (j := 5) (by norm_num)) hIdealEqBy.le
    have h₄ := mul_pos (hN.valPos4 2) hIdealEqBy
    linarith
  linarith
end ToBlocksCond
set_option maxRecDepth 4096 in
/-- 分情形证明该结论。 -/
theorem varArithDep_8 : DepCondLiouvilleCond_6 := by
  intro house arithCond liouvilleAux_2 liouvilleAux_6 liouvilleAux_9 liouvilleAux_29 liouvilleAux_19 liouvilleAux_20 liouvilleAux_8 liouvilleAux_7 A n ι
    _ _ K dep τ a hN shape V z l u G₀ g b s hz hDepPos_3 hvAux hu depShape hgQCore hG₁ hG₂ hs
  obtain ⟨b₀, hSigAux_3, hSigAux_4, hSigAux_5⟩ := ToBlocksCond.existsDepSubmatrixEq hDepPos_3
  have hsbAux : ∀ β, s β = if β = b₀ then 1 else 0 := by
    intro β
    rw [hs β]
    by_cases hβ : β = b₀
    · subst hβ
      simp [hSigAux_3]
    · have hFalseEq_2 : G.InrD.submatId β ≠ l := fun h => hβ (hSigAux_5 β h)
      simp [hβ, hFalseEq_2]
  have hwk : ∀ β, s β ≤ 1 ∧ (0 : InrD dep → ℝ≥0) β ≤ 1 := by
    intro β
    rw [hsbAux β]
    constructor
    · split_ifs <;> simp
    · simp
  have hInlEq_28 : DepCond_2 s (0 : InrD dep → ℝ≥0) := ⟨hwk, b₀, Or.inl (by rw [hsbAux b₀]; simp)⟩
  have mk := arithCond K hN
  obtain ⟨-, hframe⟩ := liouvilleAux_6 K
  have bGt := K.S.bGt
  obtain ⟨hFilterGt, hRep_4, hDx, -, -⟩ := V.rep s 0 hwk
  have hloc : ∀ α, APF.ResGeo.Loc (a.F α) := a.hElimGt.1
  have hQPos := hN.starPos
  have hIdealEqBy := hN.valuePos_3
  have hk2Aux : 2 ≤ K.k := by
    have h₁ := hN.nodes.1
    have h₂ := hN.powBoundAux_13 (i := 0) (j := 122) (by norm_num)
    simp at h₂
    omega
  have hkAux : 0 < K.k := by omega
  have hValueEqZero_15 : (0 : ℝ) < K.k := by exact_mod_cast hkAux
  have hExpEqNodes : (K.k : ℝ) ≤ Real.exp K.realAux_2 := hN.nodes.2.2.2.2.1
  have hRealEqBy_4 : K.realAux_2 ≤ K.J / (K.Q : ℝ) ^ 12 := by
    have := div_le_div_of_nonneg_left hIdealEqBy.le (hN.powBd2 12)
      (hN.relLe (i := 12) (j := 60) (by norm_num))
    linarith [hN.logDetEqMax.2.1, hN.logDetEqMax.2.2.1]
  have hsigAux : K.sig ≤ K.lam := by linarith [hN.lamLeSig.2, hN.lamStrictBd]
  have hSigPosEq := hN.sigPosAux
  have hGLeLam : (G₀ : ℝ) ≤ K.Q * K.lam := hG₁.trans (mul_le_mul hgQCore hsigAux hSigPosEq.le hQPos.le)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hvAux (zero_dvd_iff.1 hu)
  have huG : u ^ G₀ ≠ 0 := pow_ne_zero _ hu0
  have hBGtEq_8 := bGt.len.le a.q (u ^ G₀)
  have hSubAux : ∀ X Y : A.M.Sub Unit,
      A.B.indepCondNorm a.q (u ^ G₀) X Y ≤ G₀ * normFinrank u * RLat.rel X Y := by
    intro X Y
    rw [← depShape]
    exact (hBGtEq_8 X Y huG).2
  have hadm2 : ∀ z' : ι → K.C → ℤ, a.UnifDiff z' → ExpLogCond K a.q a.PrimrecConstCond 2 z' := by
    intro z' h l' I
    have h₁ := h l' I
    have h₂ : (0 : ℝ) ≤ ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l' * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
      positivity
    simp only [Nat.cast_one, one_mul] at h₁
    push_cast
    linarith
  have hValueNonneg_92 : 0 ≤ normFinrank u := (house u 0).1
  let toSubmAux : Fin K.k → ι → K.C → ℤ := fun v => z + Pi.single l (Pi.single ∅ ((v : ℤ) + 1))
  let ValRingRelativeInequality : Fin K.k → ℤ := fun v => (v : ℤ) + 1
  have inlInr : ∀ v, ValRingRelativeInequality v ≠ 0 := fun v => by simp only [ValRingRelativeInequality]; omega
  by_cases elimNode : ∃ v, -K.val (z l) = ((ValRingRelativeInequality v : ℤ) : A.psIdl)
  ·
    obtain ⟨v, hv'⟩ := elimNode
    have hval' : K.val (z l) = ((-(ValRingRelativeInequality v) : ℤ) : A.psIdl) := by rw [Int.cast_neg, ← hv', neg_neg]
    have finsuppSingle_53 : normFinrank u ≤ K.realAux_2 := by
      have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 hvAux hu
      have h₂ := (house (K.val (z l)) 0).2.1
      have h₃ := (house (0 : A.psIdl) 0).2.2.2.2.2.2.1 (-(ValRingRelativeInequality v)) K.realAux_2 (by linarith [hN.logDetEqMax.1]) (by
        have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
        simp only [ValRingRelativeInequality]
        push_cast
        rw [abs_neg, abs_of_nonneg (by positivity)]
        linarith)
      rw [hval'] at h₁ h₂
      linarith
    exact ToBlocksCond.lenLeMul hN (hSubAux _ _) (Nat.cast_nonneg G₀) hGLeLam hValueNonneg_92 finsuppSingle_53
      (ToBlocksCond.relLeOne _ _)
  simp only [not_exists] at elimNode
  have hzvCore : ∀ v, ExpLogCond K a.q a.PrimrecConstCond 2 (toSubmAux v) := by
    intro v l' I
    have h₁ := hz l' I
    have hq1Aux : (1 : ℝ) ≤ ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l' :=
      one_le_pow₀ (by exact_mod_cast a.q.2.one_lt.le)
    have he1 : Real.exp K.realAux_2 ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := Real.exp_le_exp.2 hRealEqBy_4
    have hB : (0 : ℝ) ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := (Real.exp_pos _).le
    have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
    have hsingle : |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| ≤
        ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l' * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
      by_cases hl' : l' = l
      · subst hl'
        by_cases hI : I = ∅
        · subst hI
          simp only [Pi.single_eq_same]
          push_cast
          rw [abs_of_nonneg (by positivity)]
          nlinarith
        · rw [Pi.single_eq_same, Pi.single_eq_of_ne hI, Int.cast_zero, abs_zero]
          positivity
      · rw [Pi.single_eq_of_ne hl', Pi.zero_apply, Int.cast_zero, abs_zero]
        positivity
    simp only [Nat.cast_one, one_mul] at h₁
    calc |((toSubmAux v l' I : ℤ) : ℝ)| ≤ |((z l' I : ℤ) : ℝ)| +
          |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| := by
          simp only [toSubmAux, Pi.add_apply]
          push_cast
          exact abs_add_le _ _
      _ ≤ 2 * (((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l' * Real.exp (K.J / (K.Q : ℝ) ^ 12)) := by linarith
  have hToSubmEqAdd : ∀ v, K.val (toSubmAux v l) = K.val (z l) + ((ValRingRelativeInequality v : ℤ) : A.psIdl) := by
    intro v
    simp only [toSubmAux, ValRingRelativeInequality, Pi.add_apply, Pi.single_eq_same]
    rw [ToBlocksCond.addNeRat, ToBlocksCond.singleEq_48]
  have hpullCore : ∀ v, saMvP (submAux_21 (a.mv (toSubmAux v)) a.F) (eNNRealId (matrixDep_3 K dep (toSubmAux v)) a.F) K.π ∧
      TopBotCond (matrixDep_3 K dep (toSubmAux v)) (K.mvPIffEval (mat2 dep))
        (matrixAux_31 (fun _ : Unit => ((b₀, false) : mat2 dep)) (fun _ => (b₀, true))
          (fun _ => ((ValRingRelativeInequality v : ℤ) : A.psIdl)) (matrixDep_4 K dep z)) := by
    intro v
    refine ⟨a.submMatrixDep _ (hzvCore v), ?_⟩
    have hp := (hframe dep (toSubmAux v) 0).2.2.2.1
    rw [(hframe dep 0 0).1, zero_add] at hp
    rwa [ToBlocksCond.matrixEqMatrixDep K hSigAux_3 hSigAux_5 z (toSubmAux v) _ (fun l' hl' => by
      simp [toSubmAux, Pi.single_eq_of_ne hl']) (hToSubmEqAdd v)]
  have hilAux : SubMem (fun j : Fin n => G.wt dep s 0 (((b₀, false) : mat2 dep), j))
      (fun j : Fin n => G.wt dep s 0 (((b₀, true) : mat2 dep), j)) := by
    have ho : G.InrD.matDep b₀ < n := by rw [hSigAux_4]; exact hN.nStrictBound
    have e₁ : (fun j : Fin n => G.wt dep s 0 (((b₀, false) : mat2 dep), j)) =
        dep3 (G.InrD.matDep b₀) (0 + 1) := by
      funext j
      simp [G.wt, dep3, hSigAux_4, hsbAux]
    have e₀ : (fun j : Fin n => G.wt dep s 0 (((b₀, true) : mat2 dep), j)) =
        dep3 (G.InrD.matDep b₀) 0 := by
      funext j
      simp [G.wt, dep3, hSigAux_4]
    rw [e₁, e₀, ToBlocksCond.depAux_47 ho, ToBlocksCond.depAux_47 ho]
    exact leLtOrGe _ 0
  obtain ⟨C, hCD, hLiouvilleMatrix⟩ := liouvilleAux_29 K hN a.F (K.mvPIffEval (mat2 dep)) (matrixDep_4 K dep z) (b₀, false)
    (b₀, true) (G.wt dep s 0) (V.x s 0) ValRingRelativeInequality (fun v => a.mv (toSubmAux v)) (fun v => matrixDep_3 K dep (toSubmAux v))
    hloc (by simp) hilAux (fun v w h => by simpa [ValRingRelativeInequality, Fin.ext_iff] using h)
    (fun v => by
      have := v.2
      simp only [ValRingRelativeInequality]
      rw [abs_of_nonneg (by positivity)]
      omega)
    hFilterGt hRep_4 (fun P => (hframe dep z z).2.2.2.2.1 P) hpullCore
  have hUnfoldEq_3 : localHeight (0 : A.psIdl) ≤ 3 * K.J := by
    have := (house (0 : A.psIdl) 0).2.2.2.2.2.2.1 0 0 le_rfl (by simp)
    simp only [Int.cast_zero] at this
    linarith
  have hShape_2 : ∀ v, (0 : A.psIdl) ≠ ((ValRingRelativeInequality v : ℤ) : A.psIdl) := fun v h => by
    have h' : ((ValRingRelativeInequality v : ℤ) : A.psIdl) = 0 := h.symm
    exact inlInr v (by exact_mod_cast h')
  have logAux_150 : 0 ≤ Real.log ((a.q : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hMulEqBy_89 : localHeight (K.val (z l)) ≤ 3 * K.J := by
    have hX : 0 ≤ a.PrimrecConstCond l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12 := by positivity
    have hb := ToBlocksCond.addBound_359 house K hN (z l) _ hX (fun I => by
      have h₁ := hz l I
      simp only [Nat.cast_one, one_mul] at h₁
      have hq : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
      rwa [Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hq _)])
    have h₁ := (a.valuationBound l).2
    have h₂ : K.J / K.Q ≤ K.J / 100 := div_le_div_of_nonneg_left hIdealEqBy.le (by norm_num) hN.leTransOnePosLe
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J / K.Q :=
      div_le_div_of_nonneg_left hIdealEqBy.le hQPos
        (by simpa using hN.relLe (i := 1) (j := 12) (by norm_num))
    have h₄ : (1 : ℝ) ≤ K.J / 100 := by
      rw [le_div_iff₀ (by norm_num)]
      have := hN.powBd9
      have := hN.powLeF (i := 1) (j := 60) (by norm_num)
      nlinarith [hN.leTransOnePosLe]
    linarith
  have logNumberField_4 : normFinrank u ≤ 3 * K.J := by
    have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 hvAux hu
    have h₂ := (house (K.val (z l)) 0).2.1
    linarith
  have hAddZeroEq_3 := ToBlocksCond.matrixEqMatrixDep K hSigAux_3 hSigAux_5 z z 0 (fun _ _ => rfl) (by rw [add_zero])
  have hUpdateEq_3 := ToBlocksCond.matrixEqMatrixDep K hSigAux_3 hSigAux_5 z (Function.update z l 0) (-K.val (z l))
    (fun l' hl' => Function.update_of_ne hl' _ _) (by
      rw [Function.update_self, ToBlocksCond.valEqZero2, add_neg_cancel])
  have hlhs : localHeight (-K.val (z l)) ≤ 3 * K.J := by
    rw [(house (K.val (z l)) 0).2.2.2.2.1]
    exact hMulEqBy_89
  have hFinrankEqGeDep := hLiouvilleMatrix 0 hUnfoldEq_3 hShape_2
  rw [hAddZeroEq_3] at hFinrankEqGeDep
  have hFrameGeDep := hLiouvilleMatrix (-K.val (z l)) hlhs elimNode
  rw [hUpdateEq_3] at hFrameGeDep
  have hcondCore : ∀ β, s β ≤ (0 : InrD dep → ℝ≥0) β ∨
      Function.update z l 0 (G.InrD.submatId β) = (0 : ι → K.C → ℤ) (G.InrD.submatId β) := by
    intro β
    by_cases hβ : G.InrD.submatId β = l
    · right
      rw [hβ]
      simp
    · left
      rw [hs β]
      simp [hβ]
  have hDepEqBy_2 := liouvilleAux_9 K hN a.F (Function.update z l 0) 0 s 0 _ _ _ _ _ hcondCore hFrameGeDep
  have rk := liouvilleAux_2 K hN a.F (matrixDep_4 K dep z)
  have finrankIntermediateField := liouvilleAux_2 K hN a.F (K.mvPIffEval (mat2 dep))
  have bMemV := liouvilleAux_2 K hN a.F (matrixDep_4 K dep 0)
  have hHframeEq := (hframe dep (-z) z).2.2.2.1
  rw [add_neg_cancel, (hframe dep 0 0).1] at hHframeEq
  have hback := rk.back (matrixDep_3 K dep z) (matrixDep_3 K dep (-z)) (K.mvPIffEval (mat2 dep)) (a.mv z) _ _ _ 98 _ hloc
    (a.submMatrixDep z (hadm2 z hz)) ((hframe dep z z).2.2.1) hHframeEq hFinrankEqGeDep
  have hExpPosEq_2 : (K.k : ℝ) * (2 * K.tiA 60) ≤ K.k * K.tiA 50 := by
    have h₁ := hN.mulBoundAux_6 (i := 50) (j := 60) (by norm_num)
    have h₂ := hN.valPos4 60
    exact mul_le_mul_of_nonneg_left (by linarith) hValueEqZero_15.le
  have hMulEqBy_21 : (K.k : ℝ) * (2 * K.tiA 60) ≤ K.k * K.tiA 52 := by
    have h₁ := hN.mulBoundAux_6 (i := 52) (j := 60) (by norm_num)
    have h₂ := hN.valPos4 60
    exact mul_le_mul_of_nonneg_left (by linarith) hValueEqZero_15.le
  have hAevalNeZero_4 : 2 ≤ K.Q ^ 10 := by
    have := hN.powBoundAux_13 (i := 0) (j := 10) (by norm_num)
    simp at this
    omega
  have hHL := liouvilleAux_19 a hN shape K.k s 0 ((a.mv z)⁻¹ • C.fiber 0) hkAux hwk
    (finrankIntermediateField.mono _ _ _ _ _ _ _ _ hback hExpPosEq_2 (by norm_num) hAevalNeZero_4)
  rw [(mk.mv (a.mv z)⁻¹ (C.fiber 0) hFinrankEqGeDep.1.1).1] at hHL
  have hce := hN.mulBoundAux_13
  obtain ⟨c, hc₁, hc₂, hAlgebraMapLeT⟩ := bGt.evalEqMap.level C a.q (-K.val (z l)) u G₀ (K.k * ⌈K.tiA 4⌉₊)
    ((K.k : ℤ) * V.subMemL s 0 b - ((K.k * ⌈K.tiA 4⌉₊ : ℕ) : ℤ)) hk2Aux (neg_ne_zero.2 hvAux)
    (dvd_neg.2 hu) inlInr elimNode (Nat.mul_pos hkAux hce.2.2.1)
  have hSLeMul_2 : ∑ v, A.D (a.mv (toSubmAux v) • V.x s 0) = K.k * A.D (V.x s 0) := hCD
  simp only [hSLeMul_2] at hAlgebraMapLeT
  have hMaxEqLeTrans_3 : (K.k : ℤ) * V.subMemL s 0 b - (K.k : ℤ) * (⌈K.tiA 4⌉₊ : ℤ) < c := by
    push_cast at hc₁
    linarith
  have hMaxEqLeTrans_4 : c ≤ (K.k : ℤ) * V.subMemL s 0 b := by
    push_cast at hc₂
    linarith
  have hLevelEqBy_2 : (K.k : ℝ) * (V.subMemL s 0 b : ℝ) - (K.k : ℝ) * (⌈K.tiA 4⌉₊ : ℝ) < c := by
    exact_mod_cast hMaxEqLeTrans_3
  have hLevelEqBy : (c : ℝ) ≤ (K.k : ℝ) * (V.subMemL s 0 b : ℝ) := by exact_mod_cast hMaxEqLeTrans_4
  have hAevalEq_42 : -(⌈K.tiA 4⌉₊ : ℝ) ≤ (c : ℝ) / K.k - V.subMemL s 0 b ∧
      (c : ℝ) / K.k - V.subMemL s 0 b ≤ 0 := by
    have e : (c : ℝ) / K.k - V.subMemL s 0 b = ((c : ℝ) - K.k * V.subMemL s 0 b) / K.k := by
      field_simp
    rw [e]
    constructor
    · rw [le_div_iff₀ hValueEqZero_15]
      linarith
    · rw [div_le_iff₀ hValueEqZero_15]
      linarith
  have hSubMembershipEqBy : |(c : ℝ) / K.k - V.subMemL s 0 b| ≤ 2 * K.tiA 4 := by
    rw [abs_le]
    constructor <;> linarith [hAevalEq_42.1, hAevalEq_42.2, hce.2.1]
  have hw₁ := V.subA s 0 b
  have hw₂ := V.subA s 0 (b - g)
  have hSigEq : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) = (c : ℝ) - G₀ * K.k := by
    push_cast
    ring
  have hSigEqBy : |(((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k - V.subMemL s 0 (b - g)| ≤
      5 * K.tiA 4 := by
    have e : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k = (c : ℝ) / K.k - G₀ := by
      rw [hSigEq]
      field_simp
    rw [e, abs_le]
    have hb : (b - g) * K.sig = b * K.sig - g * K.sig := by ring
    have h4 := hN.oneBound_7 (i := 4) (by norm_num)
    constructor <;> linarith [hAevalEq_42.1, hAevalEq_42.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2, hce.2.1]
  have ts₁ := liouvilleAux_20 a hN shape K.k 2 z s 0 (C.fiber 0) c (V.subMemL s 0 b) (2 * K.tiA 4) hkAux hInlEq_28
    (rk.mono _ _ _ _ _ _ _ _ hFinrankEqGeDep hMulEqBy_21 (by norm_num) le_rfl) hSubMembershipEqBy
  have ts₂ := liouvilleAux_20 a hN shape K.k 2 0 s 0 (C.fiber (-K.val (z l))) (c - (G₀ : ℤ) * (K.k : ℤ))
    (V.subMemL s 0 (b - g)) (5 * K.tiA 4) hkAux hInlEq_28
    (bMemV.mono _ _ _ _ _ _ _ _ hDepEqBy_2 hMulEqBy_21 (by norm_num) le_rfl) hSigEqBy
  rw [hSigEq] at ts₂
  have hadm0 : a.UnifDiff 0 := fun l' I => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have hShapeEq_2 := ((liouvilleAux_7 a hN shape V).2 ⟨z, s, 0, b⟩ ⟨hz, hInlEq_28⟩).1
  have hShapeEq := ((liouvilleAux_7 a hN shape V).2 ⟨0, s, 0, b - g⟩ ⟨hadm0, hInlEq_28⟩).1
  have hPowEqBy_38 : 3 + (2 + 2) ≤ K.Q ^ 9 ∧ (2 + 2) + 3 ≤ K.Q ^ 9 := by
    have := hN.powBoundAux_13 (i := 0) (j := 9) (by norm_num)
    simp at this
    omega
  have dA := (liouvilleAux_8 a hN shape).2 _ _ _ _ _ _ _ hShapeEq_2 ts₁ hPowEqBy_38.1
  have dBCore := (liouvilleAux_8 a hN shape).2 _ _ _ _ _ _ _ ts₂ hShapeEq hPowEqBy_38.2
  have hmid := ToBlocksCond.midLeMul hN (by exact_mod_cast hkAux) (hBGtEq_8 _ _ huG).1
    (by push_cast; exact mul_le_mul_of_nonneg_left hce.1 hValueEqZero_15.le) hAlgebraMapLeT hHL hDx
    hN.nodes.2.2.2.2.2.1
  have hLamEq_34 : (G₀ : ℝ) * normFinrank u ≤ K.Q * K.lam * (3 * K.J) :=
    mul_le_mul hGLeLam logNumberField_4 hValueNonneg_92 (mul_nonneg hQPos.le hN.lamStrictBd.le)
  have hd₁ := RLat.relBd10 (V.val ⟨z, s, 0, b⟩) ((C.fiber 0).step c)
  have hd₂ := RLat.relBd10 ((C.fiber (-K.val (z l))).step ((c : ℝ) - G₀ * K.k))
    (V.val ⟨0, s, 0, b - g⟩)
  exact ToBlocksCond.primrecSuccNonneg_7 hN (bGt.len.triA _ _ _ _ _ huG) (bGt.len.triA _ _ _ _ _ huG)
    (hSubAux _ _) (hSubAux _ _) hmid hLamEq_34 (RLat.relNonneg _ _) (RLat.relNonneg _ _) hd₁ hd₂
    dA dBCore
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M14574 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA Arithmetic.E
open Arithmetic.E.UFRep (eNNRealId)
open Arithmetic.G (InrD mat2)
namespace DepPrimesCond_2
/-- 用外延性验证IsUnit。 -/
theorem isUnitZMod_3 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have hNeA : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 hNeA)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _
end DepPrimesCond_2
/-- 用反证法证明DepCondCond_6。 -/
theorem varArithDep_4 : DepCondCond_6 := by
  intro parAux_21 hDepEq_6 coeUnitOfCoprime shiftAux_6 A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨hDep_7, -, -, -, hDep_8, -, -, -, -, -, -, -, -, -, -, -, -, resAux_22, hVarArithVar,
    -, -, -, -, submCond_68, -, varArithVar_2, -⟩ := arithElimInr
  have hFilterEq_6 : UnivFilterH.NeZeroSubmCond_3 := UnivFilterH.WinWt.FilterPrimesPrimes.existsDisjointRenaming_2 arithElimInr
  have pderivGt := hDepEq_6 K dep τ hN hS
  have sl := coeUnitOfCoprime K dep τ hN hS
  have hπ : 0 < K.π := hN.arithmeticOrder.1
  let e₀ : mat2 dep × K.C ↪ toLexA K dep × K.C :=
    Function.Embedding.inr.prodMap (Function.Embedding.refl _)
  have elimAux_171 : LocMes (R.Z ∘ e₀) (K.filterAux_4 (logLeRk2 K dep ∘ Sum.inr)) 0 :=
    hDep_7 R.Z (K.filterAux_4 (logLeRk2 K dep)) 0 R.hElimGt e₀
  have hfam := ((shiftAux_6 K hN).2 (R.Z ∘ e₀) (logLeRk2 K dep ∘ Sum.inr) elimAux_171 pderivGt.card.2.2).1
    (fun α => (pderivGt.size (.inr α)).2) 1 le_rfl
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : mat2 dep × K.C → sm16 := fun β ω => eNNRealId (powNeZero (depAux_8 K dep τ u)) R.Z (algMap K dep τ β.1, β.2) ω
  have hDepGt : saMvP L (submAux_21 g R.F) (K.π / 4) :=
    submCond_68 _ _ _ (hDep_8 _ _ _ hoff fun (β : mat2 dep × K.C) v => v (algMap K dep τ β.1, β.2))
  change K.S.EvalGtNcard 1 _
  refine (parAux_21 K.S).mono ((parAux_21 K.S).ne q) le_rfl fun P hP realAux_31 => ?_
  obtain ⟨E₀, dist12⟩ := hfam P hP
  obtain ⟨E, hE, hind⟩ :=
    hFilterEq_6 _ (R.Z ∘ e₀) R.I R.I' E₀ _ (fun α => R.dependsOnInr α.1 α.2) R.disjointSpan dist12
  have hq : IsUnit (((q : ℕ) : ZMod ((P.1 : ℕ) ^ n))) :=
    DepPrimesCond_2.isUnitZMod_3 realAux_31 n
  let U : (ZMod ((P.1 : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : InrD dep → (DepMatrixCarrier K dep → ℤ) → ℤ := fun β => (sl.hDepEq_3 u β).choose
  let Y : ResGeo.ExpDep.SzCarrier2 R.I → K.C → DepMatrixCarrier K dep → ℤ :=
    fun c I x => R.Z (.inl x, I) (extendZero R.I c)
  let w : mat2 dep × K.C → (ZMod ((P.1 : ℕ) ^ n))ˣ := fun α =>
    if α.1.2 then 1 else U ^ rangeInc K τ (G.InrD.submatId α.1.1)
  let s : ResGeo.ExpDep.SzCarrier2 R.I → mat2 dep × K.C → ZMod ((P.1 : ℕ) ^ n) := fun c α =>
    if α.1.2 then 0 else ((fs α.1.1 (Y c α.2) : ℤ) : ZMod ((P.1 : ℕ) ^ n))
  let e : ResGeo.ExpDep.SzCarrier2 R.I →
      (mat2 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) ≃ (mat2 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P.1 : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := ResGeo.Indep.mvPDvdEval hE.1 hind e
  let E₁ : mat2 dep × K.C → MSS → ZMod ((P.1 : ℕ) ^ n) := fun α ω =>
    e (ResGeo.smSz R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (e₀ α) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨⟨β, b⟩, I⟩ := β
    cases b
    · have hl := (sl.hDepEq_3 u β).choose_spec (fun α => R.Z (α, I) ω)
      have hY : Y (ResGeo.smSz R.I ω) I = (fun α => R.Z (α, I) ω) ∘ Sum.inl :=
        funext fun x => ResGeo.ExpDep.smSzE (R.dependsOnInl x I) ω
      have hw : ((w ((β, false), I) : (ZMod ((P.1 : ℕ) ^ n))ˣ) : ZMod ((P.1 : ℕ) ^ n)) =
          ((u ^ rangeInc K τ (G.InrD.submatId β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [w, U, u, Bool.false_eq_true, ite_false, Units.val_pow_eq_pow_val,
          IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (ResGeo.smSz R.I ω) ((β, false), I) =
          ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, ite_false, hY]
      calc E₁ ((β, false), I) ω = s (ResGeo.smSz R.I ω) ((β, false), I) +
            (w ((β, false), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, false), I) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) +
            ((u ^ rangeInc K τ (G.InrD.submatId β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          rw [hs, hw, h ((β, false), I)]
          rfl
        _ = ((L ((β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          change _ = ((depAux_8 K dep τ u (fun α => R.Z (α, I) ω) (algMap K dep τ (β, false)) : ℤ) :
            ZMod ((P.1 : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ ((β, true), I) ω = s (ResGeo.smSz R.I ω) ((β, true), I) +
            (w ((β, true), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, true), I) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          simp only [s, w, ite_true, Units.val_one, one_mul, zero_add, h ((β, true), I)]
          rfl
        _ = _ := rfl
  have hCoeffMemBd : ZModCond ((P.1 : ℕ) ^ n) L E₁ ((1 : ℕ) * K.π) := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have monicAux_35 : ZModCond ((P.1 : ℕ) ^ n) (submAux_21 g R.F) E₁ ((1 : ℕ) * K.π + K.π / 4) :=
    resAux_22 _ _ _ E₁ _ (K.π / 4) hCoeffMemBd hDepGt
  have hloc : ∀ β, Loc (submAux_21 g R.F β) := fun β => (R.hElimGt.1 (algMap K dep τ β.1, β.2)).locA g
  have hMonoEq := hVarArithVar _ (submAux_21 g R.F) E₁ _ monicAux_35 hloc g⁻¹
  have hback : submAux_21 g⁻¹ (submAux_21 g R.F) = R.F := by
    funext β
    change moveVar (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [hback] at hMonoEq
  refine ⟨fun α => moveVar g⁻¹ (E₁ α), varArithVar_2 _ _ _ _ _ hMonoEq (by push_cast; linarith), ?_⟩
  have hfix : (fun ω α => moveVar g ((fun α => moveVar g⁻¹ (E₁ α)) α) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change moveVar (g * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [mul_inv_cancel]
    rfl
  rw [hfix]
  exact hI
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA CAT0
namespace ExplicitInequalitiesCond
variable {A : SmMask} {q : Nat.Primes}
/-- 由多项式不等式推出乘积的上界。 -/
theorem mulBoundAux_265 (midpoint : PlaceMatrixCond) {c : ℝ} (domDeg : PrimesSubgroupEquivPolyData A c) {U T : A.M.F} {h : APF.Ultralimits.sgEquiv}
    {R N : ℕ} {μ : ℝ≥0}
    {B θ η ε : ℝ} (fin : A.IsFinGenerated U) (lab : BinFm.IntStep U R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hN : (N : ℝ) * θ ^ 4 = 1)
    (hB : μ * radius U.negShift ≤ B) (hη : μ * η ≤ B ^ 2 * θ ^ 4 / 2)
    (c₁ : A.B.scalarIm q ((N : ℝ≥0) • U) (h • U) ≤ η)
    (c₂ : A.B.scalarIm q ((N : ℝ≥0) • h • U) U ≤ η) (hT : dist T (h • T) ≤ ε) :
    (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval (μ • U)) - ε * B - 2 * θ * B * radius T.negShift ≤
      (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval ((2⁻¹ * μ) • ((APF.RMA.box (U) (h • U))))) := by
  have inlInr_2 : 0 < N := Nat.pos_of_ne_zero fun e => by simp [e] at hN
  have s0 : 0 ≤ μ * radius U.negShift := mul_nonneg μ.2 (valNN _)
  have constZeroA : 0 ≤ B := s0.trans hB
  have exMatFull : ∀ y z : A.M.F, (A.natNeEval2 q).isUnitIffEval (h • y) = h • (A.natNeEval2 q).isUnitIffEval y ∧
      (A.natNeEval2 q).b (h • z) (h • (A.natNeEval2 q).isUnitIffEval y) = (A.natNeEval2 q).b z ((A.natNeEval2 q).isUnitIffEval y) :=
          fun y z => A.placeEq q h y z _
  have norm : radius (h • U).negShift = radius U.negShift := by
    rw [← (A.natNeEval2 q).dist5, ← (A.natNeEval2 q).dist5, (exMatFull U U).1,
        ← dist_smul h ((A.natNeEval2 q).isUnitIffEval U),
      (A.intE3 q h L2Pt.o).2]
  have cross : ∀ w Θ : A.M.F, A.IsFinGenerated w → A.IsFinGenerated Θ → BinFm.IntStep w R → BinFm.IntStep Θ R → radius Θ.negShift =
      radius U.negShift →
      A.B.scalarIm q ((N : ℝ≥0) • w) Θ ≤ η → A.B.matrixSupportMonomial q (μ • Θ) (μ • w) ≤ B ^ 2 * θ ^ 4 :=
          fun w Θ f f' l l' e hc => by
    refine (domDeg.cross q w Θ R N μ f f' l l' inlInr_2).trans ?_
    have inv : (2 * N : ℝ)⁻¹ = θ ^ 4 / 2 := inv_eq_of_mul_eq_one_right (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hc μ.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 hB 2) (pow_pos hθ 4).le
    rw [e, div_eq_mul_inv, inv]
    linarith
  have main := midpoint (A.natNeEval2 q) (μ • U) (μ • h • U) T _
    (cross U (h • U) fin (fin.valStrictBd h) lab (TransIsLtOne.mapTopBot lab h) norm c₁)
    (cross (h • U) U (fin.valStrictBd h) fin (TransIsLtOne.mapTopBot lab h) lab rfl c₂)
  have err : √(2 * (B ^ 2 * θ ^ 4) + radius (μ • U).negShift * √(B ^ 2 * θ ^ 4)) ≤ 2 * θ * B := by
    rw [show B ^ 2 * θ ^ 4 = (B * θ ^ 2) ^ 2 by
        ring, Real.sqrt_sq (by positivity), L2F.eqNeSimpEq, val3]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right hB (show 0 ≤ B * θ ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁ (n := 2))
        (show 0 ≤ (θ * B) ^ 2 by positivity)
    nlinarith [sq_nonneg (θ * B)]
  have swap : (μ • h • U : A.M.F) = h • μ • U := (A.toGsGeo.sgAbsEq h μ U).symm
  have evalBd := (abs_le.1 (((A.natNeEval2 q).intgIdL T (h • T)).2.2.2.2 ((A.natNeEval2 q).isUnitIffEval (μ • h • U)) L2Pt.o
    ((A.natNeEval2 q).intgIdL _ T).2.1 (A.natNeEval2 q).intEqZero)).1
  rw [(A.natNeEval2 q).valEqZero16, (A.natNeEval2 q).valEqZero16, (A.natNeEval2 q).dist5, L2F.eqNeSimpEq, val3, norm] at evalBd
  have statement_eq_proof_type : (A.natNeEval2 q).b (h • T) ((A.natNeEval2 q).isUnitIffEval (μ • h • U)) =
      (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval (μ • U)) := by
    rw [swap, (exMatFull (μ • U) T).1, (exMatFull (μ • U) T).2]
  have prod := mul_le_mul ((L2F.distBd2 (L := A.M.Sub Unit) A.mass T (h • T)).trans hT) hB s0
      (dist_nonneg.trans hT)
  have e0 := mul_nonneg (dist_nonneg.trans hT) constZeroA
  have := mul_le_mul_of_nonneg_left err (valNN T.negShift)
  rw [mul_smul, boxE μ]
  linarith
end ExplicitInequalitiesCond
set_option maxRecDepth 4096 in
/-- 用归纳法证明DepCondCond_28。 -/
theorem midpointGram : DepCondCond_28 := by
  intro midpoint gram A n ι _ _ K dep τ hN hS R q m hG T ε ε0 hT
  obtain ⟨u₀, succ, isRelBind⟩ := R.exMatDiagonal
  have all := (gram K dep τ hN hS).all
  have g0A : 0 ≤ valLtOne K.S (aevalEqCoeff K dep τ) 0 := Real.sqrt_nonneg _
  generalize valLtOne K.S (aevalEqCoeff K dep τ) 0 = g at isRelBind all g0A
  have LatticeSubmoduleCondition := hN.starPos
  have valueNeZero_21 := hN.lamStrictBd
  have hValuePosEq_7 := hN.valPos4 60
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hG.pos
  have hg : g ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine le_of_mul_le_mul_left (all.trans_eq ?_) hN.valuePos_8
    rw [← hN.powEq_14]
    ring
  have torsionPoints_2 : 100 * K.tiA 60 ≤ K.lam := (hN.mulBoundAux_6 (by norm_num)).trans_eq RealDep.LamLowDepData.lamEq_3
  have hLamEqLeMulOfOneLeLeft : K.lam ≤ (K.Q : ℝ) ^ 21 * K.lam := le_mul_of_one_le_left valueNeZero_21.le (hN.oneLeLam 21)
  have root : ∀ l : ℕ, (1 : ℝ) ≤ √2 ^ l ∧ √2 ^ l * √2 ^ l = 2 ^ l := fun l =>
    ⟨one_le_pow₀ (Real.one_le_sqrt.2 one_le_two), by rw [← mul_pow, Real.mul_self_sqrt zero_le_two]⟩
  have size : ∀ l ≤ K.j₀, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * radius (R.U l).negShift ≤
      m * (g / √2 ^ l + 2 * K.tiA 60) := fun l hl => by
    have s0 := one_pos.trans_le (root l).1
    refine (mul_le_mul_of_nonneg_left (isRelBind l hl).2 (NNReal.coe_nonneg _)).trans_eq ?_
    push_cast
    rw [inv_pow, ← (root l).2]
    field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = m * ((K.Q : ℝ) ^ 21 * K.lam) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (K.Q : ℝ) ^ 25 := ⟨_, rfl⟩
  have valueNeZero_6 : 0 < θ := hθ ▸ by positivity
  have eta : ∀ l : ℕ, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * K.S.η ≤ B ^ 2 * θ ^ 4 / 2 := fun l => by
    have h₁ : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) ≤ m := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₂ : B ^ 2 * θ ^ 4 = (m * K.tiA 29) ^ 2 := by
      rw [hB, hθ, RealDep.LamLowDepData.lamEq_4]
      field_simp
    have h₃ : 100 ≤ K.tiA 29 := le_trans (by linarith [hN.oneBound_7 (i := 30) (by norm_num)])
      (hN.mulBoundAux_6 (i := 29) (j := 30) (by norm_num))
    have h₄ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans m1)) 2
    have h₅ := mul_le_mul h₁ hN.levelLeOne K.S.hValuePos_2.le (zero_le_one.trans m1)
    rw [h₂]
    nlinarith
  have steps : ∀ l ≤ K.j₀, (A.natNeEval2 q).b T (R.mvPEqEval q m) - l * (ε * B + 2 * θ * B * radius T.negShift) ≤
      (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval ((2⁻¹ ^ l * m : ℝ≥0) • R.U l)) := fun l hl => by
    induction l with
    | zero => simp [u₀, DepSmDep.mvPEqEval]
    | succ l ih =>
      have lt : l < K.j₀ := hl
      have bound : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * radius (R.U l).negShift ≤ B := by
        refine (size l lt.le).trans (hB ▸ mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans m1))
        linarith [div_le_self g0A (root l).1]
      have step := ExplicitInequalitiesCond.mulBoundAux_265 midpoint K.S.bGt.twist (isRelBind l lt.le).1.1
          (isRelBind l lt.le).1.2.1 valueNeZero_6
        (hθ ▸ (div_le_one (hN.powBd2 25)).2 (hN.oneLeLam 25)) (N := K.Q ^ 100)
        (by rw [hθ]; push_cast; field_simp) bound (eta l) (hG.merge l lt).1 (hG.merge l lt).2
            (hT l lt)
      rw [succ, pow_succ', mul_assoc (2⁻¹ : ℝ≥0), Nat.cast_succ]
      linarith [ih lt.le]
  have last := (abs_le.1 ((A.natNeEval2 q).distBd13 T ((A.natNeEval2 q).isUnitIffEval ((2⁻¹ ^ K.j₀ * m : ℝ≥0) • R.U K.j₀)))).2
  rw [(A.natNeEval2 q).dist5, L2F.eqNeSimpEq, val3] at last
  have deep : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := by
    refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 ?_
    rw [(root _).2, ← pow_add]
    exact_mod_cast hN.depth.1
  have small : g / √2 ^ K.j₀ + 2 * K.tiA 60 ≤ K.lam := by
    have : g / √2 ^ K.j₀ ≤ K.lam / 2 := by
      rw [div_le_iff₀ (one_pos.trans_le (root _).1)]
      nlinarith
    linarith
  have pSL := valNN T.negShift
  have j0A : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hN.depth.2.2
  have constZeroA : 0 ≤ B := hB ▸ by positivity
  have tot : (A.natNeEval2 q).b T (R.mvPEqEval q m) ≤ m *
      ((K.lam + 2 * K.tiA 2) * radius T.negShift + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
    have h₁ := mul_le_mul_of_nonneg_left
        ((size _ le_rfl).trans (mul_le_mul_of_nonneg_left small (zero_le_one.trans m1))) pSL
    have h₂ := mul_le_mul_of_nonneg_right j0A (show 0 ≤ ε * B + 2 * θ * B * radius T.negShift by positivity)
    have h₃ : (K.Q : ℝ) ^ 2 * (ε * B + 2 * θ * B * radius T.negShift) =
        m * (2 * K.tiA 2 * radius T.negShift + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
      rw [hB, hθ, RealDep.LamLowDepData.lamEq_4]
      field_simp
      ring
    linarith [steps _ le_rfl]
  have matE5 : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hN.logDetEqMax.1]
  have hValuePosEq_6 := hN.valPos4 2
  have fst : K.L * (K.lam + 2 * K.tiA 2) ≤ K.tiA 11 * K.J := by
    have h₁ : K.L * K.lam = K.tiA 13 * K.J := by rw [← RealDep.LamLowDepData.lamEq_3, RealDep.LamLowDepData.mulEqAdd_2]
    have h₂ : K.L * K.tiA 2 = K.tiA 15 * K.J := RealDep.LamLowDepData.mulEqAdd_2 2
    have h₃ := mul_le_mul_of_nonneg_right
        (hN.mulBoundAux_6 (i := 11) (j := 13) (by norm_num)) hN.valuePos_3.le
    have h₄ := mul_le_mul_of_nonneg_right
        (hN.mulBoundAux_6 (i := 11) (j := 15) (by norm_num)) hN.valuePos_3.le
    have h₅ := mul_pos (hN.valPos4 11) hN.valuePos_3
    linarith
  calc _ ≤ Real.log (q : ℕ) * (m * ((K.lam + 2 * K.tiA 2) * radius T.negShift +
        (K.Q : ℝ) ^ 23 * K.lam * ε)) :=
        mul_le_mul_of_nonneg_left tot (Real.log_natCast_nonneg _)
    _ ≤ K.L * ((K.lam + 2 * K.tiA 2) * radius T.negShift + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
        rw [← mul_assoc, mul_comm _ (m : ℝ)]
        exact mul_le_mul_of_nonneg_right matE5 (by positivity)
    _ = K.L * (K.lam + 2 * K.tiA 2) * radius T.negShift + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε := by
        rw [← hN.powEq_14]
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right fst pSL) le_rfl
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.E (saMvP submAux_21)
namespace DepPrimesCond_5
/-- 由线性关系推出对数的上界。 -/
theorem logLePow_20 {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have diffExp : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left diffExp hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring
end DepPrimesCond_5
set_option maxRecDepth 4096 in
/-- 逐点验证DepCondCond_17。 -/
theorem varArithLattice : DepCondCond_17 := by
  intro lattice denDom A n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, -⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.natNeEval2 q).intE (R.mvPEqEval q m) = 0 := ((A.natNeEval2 q).intgIdL _ 0).2.1
  have domDeg := K.S.bGt.twist
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := domDeg.box q (R.mvPEqEval q m) y z K.S.ratFuncSubmodule hvol K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := DepPrimesCond_5.logLePow_20 K.S.bGt.nonneg K.S.one_le
    have hmgCore := hK.lamBinEnt
    simp only [SubRead.lamBinEnt] at hmgCore
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, hAevalEq_4⟩ := hg
    have hZImpl : submAux_21 g (R.Z ∘ Prod.map Sum.inl id) = R.Z ∘ Prod.map Sum.inl id :=
      funext fun x => ResGeo.Renaming.zId2 hAevalEq_4 hdisj.symm (R.dependsOnInl x.1 x.2)
    have edgeAux_6 : saMvP (submAux_21 g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π := by
      rw [hZImpl]
      have h0 : saMvP (R.Z ∘ Prod.map Sum.inl id) (R.Z ∘ Prod.map Sum.inl id) 0 := by
        simp [saMvP, ResGeo.eventProb]
      exact h0.trans hK.arithmeticOrder.1.le
    have hd := hfix g edgeAux_6
    have e1 := (domDeg.inv q g (g⁻¹ • R.mvPEqEval q m)).2 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (domDeg.evalBd q (g⁻¹ • R.mvPEqEval q m) (R.mvPEqEval q m) ((A.intE3 q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.mvPEqEval q m) (R.mvPEqEval q m) = dist (g • R.mvPEqEval q m) (R.mvPEqEval q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have logAux_150 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ radius y.negShift := dist_nonneg
    have torsionPoints_2 : 0 ≤ K.tiA 60 := (hK.valPos4 60).le
    have hMBound : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
        simpa using hK.powLeF (i := 0) (j := 13) (by norm_num)
      have hL := hK.powEq_14
      have hLp := hK.valuePos_8
      have hPowEqMulLeMulOfNonnegRight_6 : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.logDetEqMax.1]
    have hstepA : Real.log ((q : ℕ) : ℝ) * (radius y.negShift * dist (g⁻¹ • R.mvPEqEval q m) (R.mvPEqEval q m)) ≤
        K.tiA 60 * K.J * radius y.negShift := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (radius y.negShift * dist (g • R.mvPEqEval q m) (R.mvPEqEval q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (radius y.negShift * (m * (3 * K.tiA 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) logAux_150
        _ = K.tiA 60 * radius y.negShift * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.tiA 60 * radius y.negShift * K.J := mul_le_mul_of_nonneg_left hMBound (mul_nonneg torsionPoints_2 hn)
        _ = K.tiA 60 * K.J * radius y.negShift := by ring
    rw [e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y ε hy hε hh
    have hb := denDom K dep τ hK hS R q m hG y ε hε fun l hl => hh ⟨l, hl⟩
    have hD := A.valNonneg4 hy.1
    simp only [SmMask.logAux_2]
    linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
/-- 由多项式不等式推出所需的y存在。 -/
private theorem matrixLeAffineHeight (hR : DepCond_3) (hG : DepCond_5) (hK' : StdSubmCond) (arithCond_166 : ArithCond_7)
    (hB : SubmCardCond_5) (hD : FamDistCond) {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ) (hK : K.Std)
    (hS : DepTauDep K dep τ) (s t : InrD dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∃ y : A.M.F, A.IsFinGenerated y ∧ K.SmSmH2 y ∧ K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep s t) y (K.tiA 60) 100 1 ∧
      A.D y ≤ K.affHt a.wittVec4 (G.wt dep s t) + K.tiA 60 * K.lam * K.J ∧ radius y.negShift ≤ K.Q * K.lam ∧
      A.logAux_2 a.q a.Λ y ≤ 2 * K.tiA 9 * K.lam * K.J := by
  have hN := hK.num
  have injectiveAlgebraMap_25 := hR K dep τ hN hS
  have hw := (hG K dep τ hN hS).depAux_13 1 s t hst
  have hsum : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    calc ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := hw.2
      _ ≤ 100 * (K.Q : ℝ) ^ 1 := by rw [pow_one]; linarith [hN.starPos]
      _ ≤ (K.Q : ℝ) ^ 28 := hN.powLeF (by norm_num)
  obtain ⟨y, hFilterGt, hrp, affineHeightFinsupp⟩ := hK' K hK a.F a.wittVec4 (G.wt dep s t) a.hElimGt
    (fun α => (a.size α).1) injectiveAlgebraMap_25.card.2.2 hsum
  have hfam : K.S.GradedFam a.F ((10 : ℕ) * K.π) :=
    ((hB K hN).2 a.F a.wittVec4 a.hElimGt injectiveAlgebraMap_25.card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
  have sqrtLog_7 := (hD K hN a.F (K.mvPIffEval (mat2 dep)) (G.wt dep s t) (G.wt dep s t) y y (K.tiA 60) (K.tiA 60)
    100 100 1 1 hfam hrp hrp (by norm_num) (by norm_num)
    (le_trans (by norm_num) (hN.powBoundAux_13 (i := 0) (j := 59) (by norm_num)))).2.2.1
  have hgd := hw.1
  simp only [Nat.cast_one, one_smul, one_mul] at hgd
  have hrpCore : K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.tiA 50) 10
      (K.Q ^ 10) := by
    simp only [Nat.cast_one, one_smul, one_mul]
    exact (arithCond_166 K hN a.F (K.mvPIffEval (mat2 dep))).mono _ y _ _ _ _ _ _ hrp (hN.powLeLeOneInvPosLe (by norm_num))
      (by norm_num) (hN.oneLePow 10)
  have hSphereMem := a.mvP4 1 s t y one_pos hst hrpCore
  simp only [Nat.cast_one, one_mul] at hSphereMem
  have relIndexAux_2 : K.tiA 60 ≤ K.lam := (hN.powLeLeOneInvPosLe (Nat.zero_le 60)).trans_eq RealDep.LamLowDepData.lamEq_3
  have hlam : K.lam ≤ 1 / 10 * K.Q * K.lam := by nlinarith [hN.leTransOnePosLe, hN.lamStrictBd]
  have hLamEq_23 : K.tiA 60 * K.lam * K.J ≤ K.tiA 9 * K.lam * K.J :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hN.powLeLeOneInvPosLe (by norm_num)) hN.lamStrictBd.le) hN.valuePos_3.le
  refine ⟨y, hrp.1.1, hFilterGt, hrp, affineHeightFinsupp, ?_, ?_⟩
  · have := (abs_le.1 sqrtLog_7).2
    linarith
  · unfold SmMask.logAux_2
    linarith
/-- 分情形证明DepCondCond_20。 -/
theorem hKDep : DepCondCond_20 := by
  intro hR hG hK' arithCond_166 hB hD hyAux_3 hT A n ι _ _ K dep τ a hK hS
  have hN := hK.num
  have hx : ∀ s t : InrD dep → ℝ≥0, ∃ y : A.M.F, A.IsFinGenerated y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.SmSmH2 y ∧ K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep s t) y (K.tiA 60) 100 1 ∧
      A.D y ≤ K.affHt a.wittVec4 (G.wt dep s t) + K.tiA 60 * K.lam * K.J ∧ radius y.negShift ≤ K.Q * K.lam ∧
      A.logAux_2 a.q a.Λ y ≤ 2 * K.tiA 9 * K.lam * K.J) := by
    intro s t
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨y, hf, h⟩ := matrixLeAffineHeight hR hG hK' arithCond_166 hB hD a hK hS s t hst
      exact ⟨y, hf, fun _ => h⟩
    · exact ⟨0, (hyAux_3 K hN).zero.1, fun h => absurd h hst⟩
  choose x hxf hxr using hx
  have hl : ∀ (s t : InrD dep → ℝ≥0) (b : ℝ), ∃ l : ℤ, b * K.sig ≤ l ∧
      (l : ℝ) ≤ b * K.sig + 2 * K.tiA 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.tiA 4 * K.J) ≤ A.poly2 a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hrp, -, hn, hd⟩ := hxr s t hst
      obtain ⟨l, h1, h2, h3⟩ := hT a hN hS (G.wt dep s t) (x s t) (b * K.sig) hrp hn hd
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨⌈b * K.sig⌉, Int.le_ceil _, ?_, fun h => absurd h hst⟩
      have h1 := Int.ceil_lt_add_one (b * K.sig)
      have h2 := hN.oneBound_7 (i := 4) (by norm_num)
      linarith
  choose subMemL hDep subMembership_52 subMembership_53 using hl
  exact ⟨⟨x, subMemL, hxf, hxr, fun s t b => ⟨hDep s t b, subMembership_52 s t b⟩, subMembership_53⟩⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M14314 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF NumberField
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 由线性关系推出幂非负。 -/
private theorem lamNonneg_4 (hN : L.FieldEqSubmatrixCond) : 0 ≤ L.κ₁ ∧ L.κ₁ ≤ (L.S.lam : ℝ) ^ 2 / 2 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.arithAllDegreesFormLe.1
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have hk := hN.lam.2.2
  have h1 : (L.S.lam : ℝ) ^ 2 / L.U ≤ (L.S.lam : ℝ) ^ 2 / 100 :=
    div_le_div_of_nonneg_left hl (by norm_num) hU
  unfold LiftData.κ₁
  exact ⟨add_nonneg L.S.hValueNonneg_3 (by positivity), by linarith⟩
/-- 由多项式不等式推出乘积非负。 -/
private theorem topNonneg (hN : L.FieldEqSubmatrixCond) :
    0 ≤ L.h ∧ n * L.κ₁ * (3 * L.x + 1) ≤ L.h ∧ 2 * (n * L.κ₁ * (2 * L.J) + L.h) ≤ L.top := by
  obtain ⟨hk0Aux, hk1Aux⟩ := lamNonneg_4 hN
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.arithAllDegreesFormLe.1
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.arithAllDegreesFormLe.2.2
  have hx : (L.U : ℝ) ≤ L.x := hN.size.2.2.2
  have hH : 1 ≤ L.H := hN.size.2.2.1
  have extAux : (1 : ℝ) ≤ L.U := by linarith
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have hNormLeExp : (0 : ℝ) < (L.U : ℝ) ^ 3 := by positivity
  have hxJ : (L.U : ℝ) ^ 4 * L.x ≤ L.J :=
    calc (L.U : ℝ) ^ 4 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
          mul_le_mul (pow_le_pow_right₀ extAux (by norm_num)) (by linarith) (by linarith)
            (by positivity)
      _ ≤ L.J := hN.size.1
  have hJA : 0 ≤ L.J := le_trans (mul_nonneg (by positivity) (by linarith)) hxJ
  have hx0 : 0 ≤ L.x := by linarith
  have listHeightLog : 0 ≤ L.h := by
    unfold LiftData.h
    exact div_nonneg (mul_nonneg hl hJA) (by positivity)
  refine ⟨listHeightLog, ?_, ?_⟩
  · unfold LiftData.h
    rw [le_div_iff₀ hNormLeExp]
    calc n * L.κ₁ * (3 * L.x + 1) * (L.U : ℝ) ^ 3
        ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (4 * L.x) * (L.U : ℝ) ^ 3 := by
          gcongr <;> linarith
      _ = (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) / 5 := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) :=
          div_le_self (mul_nonneg hl (mul_nonneg (by positivity) hx0)) (by norm_num)
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_left hxJ hl
  · have hh1Core : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      unfold LiftData.h
      exact div_le_self (by positivity) (one_le_pow₀ extAux)
    have h2 : n * L.κ₁ * (2 * L.J) ≤ L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 :=
      calc n * L.κ₁ * (2 * L.J) ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (2 * L.J) := by
            gcongr
            linarith
        _ = L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 := by ring
    have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * (4 / 5 * L.U - 2) :=
      mul_nonneg (mul_nonneg hl hJA) (by linarith)
    unfold LiftData.top
    nlinarith
/-- 由线性关系推出对数至少为一。 -/
private theorem oneLeFinInf {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ LiftData.finInf z ∧ Real.log (LiftData.finInf z) ≤ z / 2 ∧
      z / 2 ≤ Real.log (LiftData.finInf z) + 1 ∧ 0 ≤ Real.log (LiftData.finInf z) ∧
      (LiftData.finInf z : ℝ) ≤ Real.exp (z / 2) := by
  have hy : (1 : ℝ) ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hu : 1 ≤ LiftData.finInf z := Nat.le_floor (by simpa using hy)
  have hu' : (1 : ℝ) ≤ LiftData.finInf z := by exact_mod_cast hu
  have hle : (LiftData.finInf z : ℝ) ≤ Real.exp (z / 2) := Nat.floor_le (Real.exp_pos _).le
  have hlt : Real.exp (z / 2) < LiftData.finInf z + 1 := Nat.lt_floor_add_one _
  refine ⟨hu, ?_, ?_, Real.log_nonneg hu', hle⟩
  · calc Real.log (LiftData.finInf z) ≤ Real.log (Real.exp (z / 2)) :=
          Real.log_le_log (by linarith) hle
      _ = z / 2 := Real.log_exp _
  · have h2 : Real.exp (z / 2) ≤ 2 * LiftData.finInf z := by linarith
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp, Real.log_mul (by norm_num) (by positivity)] at h3
    linarith [Real.log_two_lt_d9]
/-- 改写后证明MatrixCond_2。 -/
private theorem unfoldLinearIndependentUniqueIffGt (P : A.prodMes) : MatrixCond_2 P (fun _ _ : Unit => (1 : A.psIdl)) := by
  unfold MatrixCond_2 OrthonormalCond
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this
/-- 由线性关系推出L.SrLam。 -/
private theorem logAux_31 (hN : L.FieldEqSubmatrixCond) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ]
    (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (hbig : ∀ α, L.x ≤ z α) (ha : ∀ q, a q ≤ 1) (hσ : Fintype.card σ ≤ 2) (hD : 2 * D ≤ L.top)
    (hc : c ≤ L.U) : L.SrLam z a D c := by
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.arithAllDegreesFormLe.2.2
  have hσ' : (Fintype.card σ : ℝ) ≤ 2 := by exact_mod_cast hσ
  refine ⟨hcard, hbig, ?_, hD, hc⟩
  calc ∑ q, (a q : ℝ) ≤ ∑ _q : σ × Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun q _ => by exact_mod_cast ha q
    _ = Fintype.card σ * n := by simp [Fintype.card_prod]
    _ ≤ 2 * n := by gcongr
    _ ≤ L.U := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
/-- 化简后证明至多为一。 -/
private theorem oneBound_200 {j : Fin n} (q : Bool × Fin n) : arithAllDegreesForm_4 j q ≤ 1 := by
  unfold arithAllDegreesForm_4
  split_ifs <;> simp
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addLeTop_2 {κ x z l h N top J j : ℝ} (hk : 0 ≤ κ) (hj : 0 ≤ j) (hAddLeN : j + 1 ≤ N)
    (hx : 0 ≤ x) (hl₁ : l ≤ z / 2) (hl₂ : z / 2 ≤ l + 1) (hz : 0 ≤ z) (hzJ : z ≤ 2 * J)
    (hh : N * κ * (3 * x + 1) ≤ h) (htop : 2 * (N * κ * (2 * J) + h) ≤ top) :
    (j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l ≤ (j + 1) * κ * z + h ∧
      2 * ((j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l) ≤ top := by
  have ht : -j ≤ (1 - j) * (z / 2 - l) := by
    nlinarith [mul_nonneg hj (show 0 ≤ 1 - (z / 2 - l) by linarith)]
  have h4 : κ * ((j + 1) * (3 * x + 1)) ≤ N * κ * (3 * x + 1) := by
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hAddLeN (by linarith : (0 : ℝ) ≤ 3 * x + 1)) hk
    linarith
  have h5 := mul_le_mul_of_nonneg_left (show -j - 3 * x * (j + 1) ≤
    (1 - j) * (z / 2 - l) - 3 * x * (j + 1) by linarith) hk
  have h6Aux : (j + 1) * κ * z ≤ N * κ * (2 * J) := by
    have := mul_le_mul hAddLeN hzJ hz (by linarith)
    nlinarith
  constructor <;> nlinarith
/-- 逐点验证L.Lift。 -/
private theorem liftGtCond (cardFinset_3 : BaseLiftCond) (hclosedAux : BddDeg) (hN : L.FieldEqSubmatrixCond) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] (realAux_2 hLeSupOfLeLeftEq : 𝒜 → ℝ) (w : 𝒜 → A.psIdl) (j : Fin n) (D D' : ℝ) (c c' : ℕ)
    (hD : 0 ≤ D) (hD' : 0 ≤ D') (hok : L.SrLam (Sum.elim realAux_2 hLeSupOfLeLeftEq) (inlInr_5 (Pi.single ((), j) 1)
      fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then 1 else 0) (D + D') (c + c'))
    (hX : L.Lift realAux_2 (fun _ : Unit => w) (Pi.single ((), j) 1) D c)
    (hY : L.Lift hLeSupOfLeLeftEq (fun _ : Unit => w) (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) D' c') :
    L.Lift (Sum.elim realAux_2 hLeSupOfLeLeftEq) (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (arithAllDegreesForm_4 j)
      (D + D') (c + c' + 1) := by
  have hS := hclosedAux L hN realAux_2 hLeSupOfLeLeftEq (fun _ : Unit => w) (fun _ : Unit => w) _ _ D D' c c' hD hD' hok hX hY
  have h1 := (((cardFinset_3 L hN).2 (Sum.elim realAux_2 hLeSupOfLeLeftEq) _).2 _ _ _ hS).2.1
    (fun b : Bool => cond b (Sum.inr ()) (Sum.inl ()))
    (by intro a b h; cases a <;> cases b <;> simp_all)
    (by rintro ⟨(⟨⟩ | ⟨⟩), k⟩ h; exacts [(h ⟨false, rfl⟩).elim, (h ⟨true, rfl⟩).elim])
  convert h1 using 1
  · funext b l
    cases b <;> cases l <;> rfl
  · funext ⟨b, k⟩
    cases b <;> simp [inlInr_5, arithAllDegreesForm_4, Pi.single_apply]
/-- 分情形证明L.Lift。 -/
private theorem liftGtElim (cardFinset_3 : BaseLiftCond) (cardCond_66 : CardCond_9) (hN : L.FieldEqSubmatrixCond)
    {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (realAux_2 hLeSupOfLeLeftEq : 𝒜 → ℝ) (w : 𝒜 → A.psIdl) (i₀ : 𝒜)
    (hw : w i₀ = 1) (j : Fin n) (u : ℕ) (D : ℝ) (c : ℕ) (hok : L.SrLam (Sum.elim realAux_2 hLeSupOfLeLeftEq)
      (fun q : (Unit ⊕ Unit) × Fin n =>
        arithAllDegreesForm_4 j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2)) D c)
    (hX : (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (realAux_2 i₀))
    (hY : Real.exp (3 * L.x) ≤ Real.exp (hLeSupOfLeLeftEq i₀))
    (h : L.Lift (Sum.elim realAux_2 hLeSupOfLeLeftEq)
      (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => (u : A.psIdl) * w l)) (arithAllDegreesForm_4 j) D c) :
    L.Lift (Sum.elim realAux_2 hLeSupOfLeLeftEq) (fun _ : Unit => Sum.elim w fun l => (u : A.psIdl) * w l)
      (fun q => arithAllDegreesForm_4 j (false, q.2)) D (c + 1) := by
  have h1 := (((cardFinset_3 L hN).2 (Sum.elim realAux_2 hLeSupOfLeLeftEq) _).2 _ _ _ h).2.1
    (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)
    (by rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all)
    (by rintro ⟨b, k⟩ h; cases b; exacts [(h ⟨.inl (), rfl⟩).elim, (h ⟨.inr (), rfl⟩).elim])
  have e1 : ((fun b => cond b (Sum.elim (0 : 𝒜 → A.psIdl) w) (Sum.elim w fun l => (u : A.psIdl) * w l)) ∘
      (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)) =
      Sum.elim (fun _ : Unit => Sum.elim w fun l => (u : A.psIdl) * w l)
        (fun _ : Unit => Sum.elim (0 : 𝒜 → A.psIdl) w) := by
    funext q
    rcases q with ⟨⟩ | ⟨⟩ <;> rfl
  rw [e1] at h1
  have hdetAux : (Matrix.of fun β β' : Unit => natDeg (fun _ : Unit => Sum.elim (0 : 𝒜 → A.psIdl) w) β
      (Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))).det = 1 := by
    rw [Matrix.det_unique]
    simp [natDeg, Fintype.sum_sum_type, Pi.single_apply, hw]
  refine cardCond_66 L hN (Sum.elim realAux_2 hLeSupOfLeLeftEq) (fun _ : Unit => Sum.elim w fun l => (u : A.psIdl) * w l)
    (fun _ : Unit => Sum.elim 0 w) (fun q : (Unit ⊕ Unit) × Fin n =>
      arithAllDegreesForm_4 j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2))
    (fun _ => Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))
    D c hok ?_ ?_ (by rw [hdetAux]; exact one_ne_zero) ?_ ?_ h1
  · simpa using le_trans (by norm_num) hN.arithAllDegreesFormLe.1
  · intro α β
    simp [natDeg, Fintype.sum_sum_type, Pi.single_apply, hw]
  · rw [hdetAux]
    simp only [normFinrank, intHt, map_one, Int.cast_one, abs_one, max_self, Real.log_one, zero_div]
    positivity
  · rintro - (l | l) <;> by_cases hl : l = i₀
    · subst hl
      simpa using hX
    · simp [hl, (Real.exp_pos _).le]
    · subst hl
      simpa using hY
    · simp [hl, (Real.exp_pos _).le]
/-- 逐点验证CardCondCond_9。 -/
theorem leTransSize : CardCondCond_9 := by
  intro cardFinset_3 hclosedAux coreAux_99 cardCond_66 lamAux_120 A n L hN z j c c' hN2 hz hzJ hcc hX hY
  have hx : (100 : ℝ) ≤ L.x := le_trans (by exact_mod_cast hN.arithAllDegreesFormLe.1) hN.size.2.2.2
  have hz0Aux : 0 ≤ z := by linarith
  obtain ⟨hu1, hLam_19, hLam_26, hValueNonneg_92, maxAux_112⟩ := oneLeFinInf hz0Aux
  generalize LiftData.finInf z = u at hY hu1 hLam_19 hLam_26 hValueNonneg_92 maxAux_112
  obtain ⟨hk0Aux, -⟩ := lamNonneg_4 hN
  obtain ⟨listHeightLog, hh1Core, hh2Core⟩ := topNonneg hN
  have hcard : Fintype.card (Unit ⊕ Unit) ≤ L.N := by simpa using hN2
  have hjn : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  obtain ⟨hmainA, htop⟩ := addLeTop_2 hk0Aux hj0 hjn (by linarith) hLam_19 hLam_26 hz0Aux hzJ hh1Core hh2Core
  have hD0 : 0 ≤ (((j : ℕ) : ℝ) + 1) * L.κ₁ * (z / 2 + 3 * L.x) := by positivity
  have hValueNonneg_52 : 0 ≤ ((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u) :=
    mul_nonneg (mul_nonneg hj0 hk0Aux) (by linarith)
  have hlk : 0 ≤ L.κ₁ * Real.log u := mul_nonneg hk0Aux hValueNonneg_92
  have log161 : L.Lift (fun _ : Unit => z - Real.log u) (fun _ _ : Unit => (1 : A.psIdl))
      (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) (((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u))
      c' := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · have h0 := ((cardFinset_3 L hN).2 (fun _ : Unit => z - Real.log u)
        (fun _ _ : Unit => (1 : A.psIdl))).1 unfoldLinearIndependentUniqueIffGt
      have ha : (fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then (1 : ℝ≥0) else 0) = 0 := by
        funext q
        simp [hj]
      rw [ha]
      refine (((cardFinset_3 L hN).2 _ _).2 0 0 0 h0).1 _ c' ?_ (Nat.zero_le _)
      simp only [hj]
      push_cast
      nlinarith
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, (i : ℕ) + 1 = j := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
      have h1 := hY i hi
      convert h1 using 1
      · funext ⟨_, k⟩
        rw [← hi]
        simp [Pi.single_apply, Fin.ext_iff]
      · rw [← hi]
        push_cast
        ring
  have hbig : ∀ α, L.x ≤ Sum.elim (fun _ : Unit => z / 2 + 3 * L.x)
      (fun _ : Unit => z - Real.log u) α := by
    rintro (_ | _) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> linarith
  have hB := liftGtCond cardFinset_3 hclosedAux hN _ _ (fun _ : Unit => (1 : A.psIdl)) j _ _ c c' hD0 hValueNonneg_52
    (logAux_31 hN _ _ _ _ hcard hbig (by
      rintro ⟨(_ | _), k⟩ <;> simp only [inlInr_5, Pi.single_apply] <;> split_ifs <;> simp)
      (by simp) (by linarith) (by omega)) hX log161
  have depAux_133 := coreAux_99 L hN _ _ (fun _ : Unit => (1 : A.psIdl)) j u _ (c + c' + 1)
    (logAux_31 hN _ _ _ _ hcard hbig oneBound_200 (by simp) (by linarith) (by omega))
    (fun _ => by linarith) (by omega) (by linarith) hB
  have isLtAux_6 := liftGtElim cardFinset_3 cardCond_66 hN _ _ (fun _ : Unit => (1 : A.psIdl)) () rfl j u _
    (c + c' + 1 + 1) (logAux_31 hN _ _ _ _ hcard hbig (fun q => oneBound_200 _) (by simp)
      (by linarith) (by omega))
    (calc (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (z / 2) * Real.exp (3 * L.x) := by gcongr
      _ = Real.exp (z / 2 + 3 * L.x) := (Real.exp_add _ _).symm)
    (Real.exp_le_exp.2 (by linarith)) depAux_133
  have hAsIdealIff := lamAux_120 L hN (fun _ : Unit => z) _ (fun _ : Unit => (1 : A.psIdl)) _ u _
    (c + c' + 1 + 1 + 1)
    (logAux_31 hN _ _ _ _ hcard hbig (fun q => oneBound_200 _) (by simp) (by linarith) (by omega))
    (by omega) (fun _ => ⟨by linarith, by linarith⟩) isLtAux_6
  have hfin := (((cardFinset_3 L hN).2 _ _).2 _ _ _ hAsIdealIff).1 (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
    (by push_cast; linarith) (by omega)
  convert hfin using 1
  funext ⟨_, k⟩
  simp [arithAllDegreesForm_4, Pi.single_apply]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open Arithmetic.E.UFRep (SmLiftH)
open Arithmetic.G (InrD mat2)
namespace DepMatrixDepCond
variable {A : SmMask} {n : ℕ} (K : RealDep A n)
/-- 化简后证明K.row为一。 -/
theorem rowEqOne (b : Bool) : K.row b ∅ = 1 := by
  cases b <;> simp [RealDep.row, K.hMonEqOne]
/-- 化简后证明K.mvPIffEval恒等式。 -/
theorem emptyEq_6 {σ : Type} [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (α γ : σ) :
    K.mvPIffEval σ α (γ, ∅) = if γ = α then 1 else 0 := by
  simp only [RealDep.mvPIffEval]
  split_ifs <;> simp [rowEqOne]
/-- 改写后证明natDeg恒等式。 -/
theorem rowEq_9 {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (α : σ) (v : σ × K.C → ℤ) :
    natDeg (K.mvPIffEval σ) α v = ∑ I, K.row (IntMetricSpaceMulActionDepClass.int α) I * (v (α, I) : A.psIdl) := by
  simp only [natDeg, RealDep.mvPIffEval, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single α (fun γ _ h => by simp [h]) (by simp)]
  simp
/-- 化简后证明natDeg恒等式。 -/
theorem emptyEq_5 {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] {α : σ}
    (h : IntMetricSpaceMulActionDepClass.int α = true) (v : σ × K.C → ℤ) : natDeg (K.mvPIffEval σ) α v = v (α, ∅) := by
  simp [rowEq_9, RealDep.row, h]
/-- 改写后证明natDeg恒等式。 -/
theorem matrixEqTop_4 {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (top bot : B → σ) (e : B → R) (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) :
    natDeg (matrixAux_31 top bot e w) α v = natDeg w α v + ∑ β with top β = α, e β * natDeg w (bot β) v := by
  simp only [natDeg, matrixAux_31, add_mul, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
/-- 化简后证明topBot_2恒等式。 -/
theorem topBotEq_2 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (c : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) {l : σ × Finset (Fin r)}
    (h : ∀ β, top β ≠ l.1) : topBot_2 top bot c v l = v l := by
  simp [topBot_2, h]
/-- 逐点验证topBot_2恒等式。 -/
theorem topBotEq {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c c' : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) :
    topBot_2 top bot c' (topBot_2 top bot c v) = topBot_2 top bot (c + c') v := by
  funext l
  simp only [topBot_2, h, ite_false, Finset.sum_const_zero, add_zero]
  simp only [← Finset.sum_filter, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring
/-- 逐点验证topBot_2恒等式。 -/
theorem topBotEqV {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (v : σ × Finset (Fin r) → ℤ) : topBot_2 top bot 0 v = v := by
  funext l
  simp [topBot_2]
/-- 逐点验证ValFinty。 -/
theorem topBotTop {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c : B → Finset (Fin r) → ℤ) : ValFinty (topBot_2 top bot c) := by
  refine ⟨fun v v' => ?_, fun u => ⟨topBot_2 top bot (-c) u, ?_⟩⟩
  · funext l
    simp only [topBot_2, ← Finset.sum_filter, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · rw [topBotEq h, neg_add_cancel, topBotEqV]
/-- 改写后证明top不等。 -/
theorem topNeBot {σ B : Type} [IntMetricSpaceMulActionDepClass σ] {top bot : B → σ}
    (hk : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true)
    (β β' : B) : top β ≠ bot β' := fun e => by
  have h := (hk β).1
  rw [e, (hk β').2] at h
  exact Bool.noConfusion h
variable {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] {B : Type} [Fintype B]
/-- 整理多项式得natDeg恒等式。 -/
theorem topBotEqTop {top bot : B → σ}
    (hk : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true) (c : B → K.C → ℤ) (α : σ)
    (v : σ × K.C → ℤ) : natDeg (K.mvPIffEval σ) α (topBot_2 top bot c v) =
      natDeg (K.mvPIffEval σ) α v + ∑ β with top β = α, K.val (c β) * (v (bot β, ∅) : A.psIdl) := by
  rw [rowEq_9, rowEq_9]
  simp only [topBot_2, ← Finset.sum_filter, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain rfl := (Finset.mem_filter.1 hβ).2
  simp only [RealDep.val, Finset.sum_mul, RealDep.row, (hk β).1]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  ring
/-- 整理多项式得TopBotCond。 -/
theorem topBotGtAdd {top bot : B → σ}
    (hk : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true) (c : B → K.C → ℤ)
    (e : B → A.psIdl) : TopBotCond (topBot_2 top bot c) (matrixAux_31 top bot e (K.mvPIffEval σ))
      (matrixAux_31 top bot (fun β => e β + K.val (c β)) (K.mvPIffEval σ)) := by
  refine ⟨topBotTop (topNeBot hk) c, fun α v => ?_⟩
  have hb : ∀ (β : B) (u : σ × K.C → ℤ), natDeg (K.mvPIffEval σ) (bot β) u = u (bot β, ∅) :=
    fun β u => emptyEq_5 K (hk β).2 u
  have hs : ∀ β, topBot_2 top bot c v (bot β, ∅) = v (bot β, ∅) := fun β =>
    topBotEq_2 top bot c v fun β' => topNeBot hk β' β
  rw [matrixEqTop_4, matrixEqTop_4, topBotEqTop K hk]
  simp only [hb, hs, add_mul, Finset.sum_add_distrib]
  ring
omit [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] in
/-- 化简后证明MatrixCond_2。 -/
theorem matrixCond_37 {𝒜 : Type} (P : A.prodMes) (w : σ → 𝒜 → A.psIdl)
    (h : ∀ g : σ → APF.ResGeo.PFC P.1,
      (∀ l, ∑ α, g α * (P.2 (w α l)).coeff 0 = 0) → ∀ α, g α = 0) :
    MatrixCond_2 P w := by
  refine Fintype.linearIndependent_iff.2 fun g hg => h g fun l => ?_
  simpa using congrFun hg l
/-- 改写后证明MatrixCond_2。 -/
theorem topBot_4 {σ : Type} [Finite σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] {top bot : B → σ}
    (hk : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true) (e : B → A.psIdl) (P : A.prodMes) :
    MatrixCond_2 P (matrixAux_31 top bot e (K.mvPIffEval σ)) := by
  have hbot : ∀ (β : B) (γ : σ), IntMetricSpaceMulActionDepClass.int γ = false → bot β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).2
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have htop : ∀ (β : B) (γ : σ), IntMetricSpaceMulActionDepClass.int γ = true → top β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).1
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have := Fintype.ofFinite σ
  refine matrixCond_37 P _ fun g hg => ?_
  have h1 : ∀ γ, IntMetricSpaceMulActionDepClass.int γ = false → g γ = 0 := by
    intro γ hγ
    have := hg (γ, ∅)
    simp only [matrixAux_31, emptyEq_6, fun β => (hbot β γ hγ).symm, ite_false,
      mul_zero] at this
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [Ne.symm hα]) (by simp)] at this
    simpa using this
  intro γ
  cases hγ : IntMetricSpaceMulActionDepClass.int γ
  · exact h1 γ hγ
  have := hg (γ, ∅)
  rw [Finset.sum_eq_single γ] at this
  · simpa [matrixAux_31, emptyEq_6, htop _ γ hγ] using this
  · intro α _ hα
    cases hα' : IntMetricSpaceMulActionDepClass.int α
    · simp [h1 α hα']
    · simp [matrixAux_31, emptyEq_6, Ne.symm hα, htop _ α hα']
  · simp
/-- 分情形证明frame。 -/
theorem frameMatrixCond : FrameInjectiveIntBotData K σ where
  frame P := by
    refine matrixCond_37 P _ fun g hg γ => ?_
    have := hg (γ, ∅)
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [emptyEq_6, Ne.symm hα]) (by simp)] at this
    simpa [emptyEq_6] using this
  comp {τ} _ _ _ f hf hk := by
    refine ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend (Prod.map f id) u 0,
      Function.extend_comp (hf.prodMap Function.injective_id) u 0⟩⟩, fun β v => ?_⟩
    change natDeg (K.mvPIffEval σ) (f β) v = _
    rw [rowEq_9, rowEq_9, hk]
    rfl
  add α γ u hNeA hk := by
    refine ⟨⟨fun v v' => ?_, fun w => ⟨powNeZero (updateTop α γ (-u)) w, ?_⟩⟩, fun β v => ?_⟩
    · funext l
      simp only [powNeZero, updateTop, Function.update_apply, Pi.add_apply]
      split_ifs <;> ring
    · funext ⟨a, I⟩
      by_cases h1 : a = α
      · subst h1
        simp [powNeZero, updateTop, Function.update_apply, hNeA.symm]
      · simp [powNeZero, updateTop, Function.update_apply, h1]
    · simp only [matrixEqTop_4, rowEq_9]
      by_cases hβ : β = α
      · subst hβ
        simp only [hk, Finset.filter_true, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.mul_sum, Finset.sum_const, Finset.card_singleton, one_smul, powNeZero, updateTop,
          Function.update_self, Int.cast_add, Int.cast_mul, mul_add, Finset.sum_add_distrib,
          (add_right_inj)]
        refine Finset.sum_congr rfl fun I _ => ?_
        ring
      · simp [powNeZero, updateTop, hβ, Ne.symm hβ]
  mvPDvdEval top bot c hsep := by
    refine ⟨fun v => ?_, topBotTop (fun β β' => hsep.2 β β') c, fun hk e => topBotGtAdd K hk c e⟩
    rw [topBotEq (fun β β' => hsep.2 β β'), add_neg_cancel, topBotEqV]
variable {ι : Type} [Finite ι] [DecidableEq ι] (dep : ι → ℕ)
/-- 逐点验证matrixDep_4恒等式。 -/
theorem matrixDepEqMatrix (z : ι → K.C → ℤ) : matrixDep_4 K dep z = matrixAux_31 (fun β : InrD dep => ((β, false) : mat2 dep))
    (fun β => (β, true)) (fun β => K.val (z (Arithmetic.G.InrD.submatId β))) (K.mvPIffEval (mat2 dep)) := by
  funext x l
  rcases x with ⟨β, b⟩
  cases b <;> simp [matrixDep_4, Arithmetic.G.rkE, matrixAux_31]
/-- 化简后证明和式恒等式。 -/
theorem addNeRat (c c' : K.C → ℤ) : K.val (c + c') = K.val c + K.val c' := by
  simp [RealDep.val, add_mul, Finset.sum_add_distrib]
end DepMatrixDepCond
open DepMatrixDepCond in
/-- 逐点验证DepCondCond_25。 -/
theorem depInt : DepCondCond_25 := by
  intro A n K
  refine ⟨fun σ _ _ _ => frameMatrixCond K, fun {ι} _ _ dep z z' => ?_⟩
  have hk : ∀ β : InrD dep, IntMetricSpaceMulActionDepClass.int (((β, false) : mat2 dep)) = false ∧
      IntMetricSpaceMulActionDepClass.int (((β, true) : mat2 dep)) = true := fun _ => ⟨rfl, rfl⟩
  have hsep := topNeBot hk
  refine ⟨?_, ?_, fun v => ?_, ?_, fun P => ?_, matrixDepEqMatrix K dep z⟩
  · funext x l
    rcases x with ⟨β, b⟩
    cases b <;> simp [matrixDep_4, Arithmetic.G.rkE, RealDep.val]
  · funext v l
    simp [matrixDep_3, topBot_2]
  · simp only [matrixDep_3]
    rw [topBotEq hsep]
    have h0 : ((fun β : InrD dep => z (Arithmetic.G.InrD.submatId β)) + fun β => (-z) (Arithmetic.G.InrD.submatId β)) = 0 := by
      funext β I
      simp
    rw [h0, topBotEqV]
  · have he : (fun β : InrD dep => K.val ((z' + z) (Arithmetic.G.InrD.submatId β))) =
        fun β => K.val (z' (Arithmetic.G.InrD.submatId β)) + K.val (z (Arithmetic.G.InrD.submatId β)) := by
      funext β
      rw [Pi.add_apply, addNeRat]
    rw [matrixDepEqMatrix, matrixDepEqMatrix, he]
    exact topBotGtAdd K hk _ _
  · rw [matrixDepEqMatrix]
    exact topBot_4 K hk _ P
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M53184 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (dep3)
open Arithmetic.G (InrD mat2)
namespace DepStdCond
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxRecDepth 4096 in
/-- 由线性关系推出和式的上界。 -/
theorem addBound_196 {K : RealDep A n} (hK : K.LamLowDepData) : K.realAux_2 + K.S.memOfValuationLeOne ≤ K.L := by
  have h1 := hK.logDetEqMax.2.2.1
  have h2 := hK.powBoundAux_20 hK.valuePos_3.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.valuePos_3.le (hK.powBd2 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith
set_option maxRecDepth 4096 in
/-- 由线性关系推出乘积的上界。 -/
theorem mulBoundAux_128 {K : RealDep A n} (hK : K.LamLowDepData) : 2 * K.realAux_2 ≤ K.L := by
  have h1 := hK.logDetEqMax.2.2.1
  have h2 := hK.powBoundAux_20 hK.valuePos_3.le (show 13 < 60 by norm_num)
  have h3 := hK.logDetEqMax.2.1
  have h4 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.valuePos_3.le (hK.powBd2 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith
/-- 由div_le_self推出K.L的上界。 -/
theorem divLeSelfValuePosLe {K : RealDep A n} (hK : K.LamLowDepData) : K.L ≤ K.J :=
  div_le_self hK.valuePos_3.le (hK.oneLeLam 13)
/-- 由整数约束推出K.S.SmH。 -/
theorem lowEq_8 {K : RealDep A n} (hK : K.LamLowDepData) (matE5 : LowMidMonoBotData K) {c : ℕ} (y : A.M.F)
    (hy : K.SubmCond_8 (K.Q ^ 43) y) (hc : c ≤ 100) : K.S.SmH (((K.Q ^ c : ℕ) : ℝ≥0) • y) := by
  refine matE5.low _ _ (matE5.smul (K.Q ^ c) _ y hy) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by have := hK.hLe_4; omega) (by omega)
/-- 分情形证明SgSm。 -/
theorem logBound_235 (liouvilleAux_17 : StdLogCond) {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    (hK : K.LamLowDepData) (matE5 : MonoAndAllPData K.S) (pderivGt : RangeInclusionDepDepData K dep τ) (R : DepSmDep K dep τ) (x : DepMatrixCarrier K dep) :
    K.S.EvalGtNcard K.μ fun P => (x.2 : ℕ) + 1 ≤ rangeInc K τ (G.InrD.submatId x.1) → ∀ m : ℕ,
      m * Real.log (P.1 : ℕ) + logLeRk2 K dep (zModGtSub K dep x.1 x.2) + K.realAux_2 ≤
        logLeRk2 K dep (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) → m * Real.log (P.1 : ℕ) ≤ K.J →
      SgSm (X := A.X P.1) R.Z ((A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • R.yp))
        (powNeZero (updateTop (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) (zModGtSub K dep x.1 x.2)
          (((P.1 : ℕ) : ℤ) ^ m)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.tiA 59) := by
  by_cases hx : (x.2 : ℕ) + 1 ≤ rangeInc K τ (G.InrD.submatId x.1)
  · have hi1 : (x.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := hx.trans (pderivGt.ringHomMembership_2 (G.InrD.submatId x.1)).2.1
    have hi0Aux : (x.2 : ℕ) ≤ K.Q ^ 13 + 1 := (Nat.le_succ _).trans hi1
    have hNeA : zModGtSub K dep x.1 ((x.2 : ℕ) + 1) ≠ zModGtSub K dep x.1 x.2 := by
      intro h
      have := (pderivGt.inlInjEqEq _ _ _ _ hi1 hi0Aux h).2
      omega
    have hSubalgebraMemArith : IntMetricSpaceMulActionDepClass.int (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) = IntMetricSpaceMulActionDepClass.int (zModGtSub K dep x.1 x.2) :=
      (pderivGt.kind.1 _ _).trans (pderivGt.kind.1 _ _).symm
    have hMatBd : logLeRk2 K dep (zModGtSub K dep x.1 x.2) + 2 * K.realAux_2 ≤
        logLeRk2 K dep (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) := by
      rw [pderivGt.hDepEqAdd _ _ hi0Aux, pderivGt.hDepEqAdd _ _ hi1]
      have := mulBoundAux_128 hK
      push_cast
      linarith
    have e1 : (fun j => depAux_5 K dep τ (zModGtSub K dep x.1 ((x.2 : ℕ) + 1), j)) =
        dep3 (G.InrD.matDep x.1) ((x.2 : ℕ) + 1) :=
      funext fun j => pderivGt.hDepEq_2 _ _ j hx
    have e0 : (fun j => depAux_5 K dep τ (zModGtSub K dep x.1 x.2, j)) = dep3 (G.InrD.matDep x.1) x.2 :=
      funext fun j => pderivGt.hDepEq_2 _ _ j (Nat.le_of_succ_le hx)
    have hint : SubMem (fun j => depAux_5 K dep τ (zModGtSub K dep x.1 ((x.2 : ℕ) + 1), j))
        (fun j => depAux_5 K dep τ (zModGtSub K dep x.1 x.2, j)) := by
      rw [e1, e0]
      exact pderivGt.lamBound_6 x.1 x.2
    exact matE5.mono (liouvilleAux_17 K hK R.Z (logLeRk2 K dep) _ _ (depAux_5 K dep τ) R.yp R.hElimGt
      (fun δ => (pderivGt.size δ).2) pderivGt.card.1 hNeA hSubalgebraMemArith hMatBd R.toPDet.1 R.toPDet.2 hint) le_rfl
      fun P _ h _ => h
  · exact matE5.mono (matE5.of_forall (q := fun _ => True) fun _ _ => trivial) hK.valueNonneg_10
      fun _ _ _ h => absurd h hx
end DepStdCond
open DepStdCond in
set_option maxRecDepth 4096 in
/-- 由多项式不等式推出该结论。 -/
theorem varArithDep_2 : HeightTransferDepCondCond := by
  intro finishAux transfer liouvilleAux arithCond liouvilleAux_17 A n ι _ _ K dep τ hN hS R rkBd7 M hFinrankBoundBound hM hMb
  have matE5 := finishAux K.S
  have pderivGt := liouvilleAux K dep τ hN hS
  have mk := arithCond K hN
  have hμ := hN.valueNonneg_10
  have hAlgNeZero := hN.lamBinEntropy_2.1
  have hMemFilterDistinct := hN.leMulOfOneLeLeftMulLeMulOfNonnegLe
  have stepsAux := matE5.all (Finset.univ : Finset (DepMatrixCarrier K dep)) K.μ _
    fun x _ => logBound_235 liouvilleAux_17 hN matE5 pderivGt R x
  have hMatrixEqEq_2 := matE5.all (Finset.range K.j₀) (K.S.lamBinEntropy_2 + K.S.lamBinEntropy_2)
    (fun l P => A.B.scalarIm P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
      A.B.scalarIm P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η)
    fun l hl => by
      have hU := (R.exMatDiagonal.2.2 l (Finset.mem_range.1 hl).le).1
      have hSubmEq_20 := (mk.mv (R.h l) (R.U l) hU.1).2.2.1 _ hU
      have hQ : 0 < K.Q := by have := hN.hLe_4; omega
      have hU' := mk.low _ _ hU (Nat.pow_le_pow_right hQ (by norm_num))
      have hLowEq_7 := mk.low _ _ hSubmEq_20 (Nat.pow_le_pow_right hQ (by norm_num))
      exact matE5.and
        (matE5.mono (transfer K.S _ _ (lowEq_8 hN mk _ hU le_rfl) hLowEq_7).2.2 le_rfl
          fun _ _ h => h.1)
        (matE5.mono (transfer K.S _ _ (lowEq_8 hN mk _ hSubmEq_20 le_rfl) hU').2.2 le_rfl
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
  have frobFp := matE5.and (matE5.and (matE5.and stepsAux hMatrixEqEq_2) argumentAux_3) hLevelEq
  have hPowEqBy_17 := hN.powBd2 15
  have hU : ((Finset.univ : Finset (DepMatrixCarrier K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast pderivGt.card.2.1
  have hQ1Aux : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.relLe (show 1 ≤ 15 by norm_num)
  have hQ2Aux : 2 * (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by linarith [hN.powBd2 2]) (hN.powLeF (show 2 < 15 by norm_num))
  have hC : (rkBd7.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le rkBd7).trans hFinrankBoundBound) hQ1Aux
  have hR : ((Finset.range K.j₀).card : ℝ) ≤ (K.Q : ℝ) ^ 2 := by
    rw [Finset.card_range]; exact_mod_cast hN.depth.2.2
  have realAux_73 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.relLe (show 1 ≤ 20 by norm_num))
      hN.valuePos_3.le).trans hN.powBoundAux_83
  have t1 := mul_le_mul_of_nonneg_right hU hμ
  have t2 := mul_le_mul hC hMemFilterDistinct hAlgNeZero hPowEqBy_17.le
  have t3A : ((Finset.range K.j₀).card : ℝ) * (K.S.lamBinEntropy_2 + K.S.lamBinEntropy_2) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc ((Finset.range K.j₀).card : ℝ) * (K.S.lamBinEntropy_2 + K.S.lamBinEntropy_2)
        ≤ (K.Q : ℝ) ^ 2 * (K.μ + K.μ) :=
          mul_le_mul hR (by linarith) (by linarith) (hN.powBd2 2).le
      _ = 2 * (K.Q : ℝ) ^ 2 * K.μ := by ring
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_le_mul_of_nonneg_right hQ2Aux hμ
  have univPiFinset : 2 * ((K.Q : ℝ) * K.J) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc 2 * ((K.Q : ℝ) * K.J) ≤ 2 * K.μ := by linarith
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith [hN.leTransOnePosLe]) hQ1Aux) hμ
  have hmarkedCore := mul_le_mul_of_nonneg_right (hN.powLeF (show 15 < 60 by norm_num)) hμ
  obtain ⟨P, hP, ⟨⟨hPs, hSubringGtMvPoly⟩, hPc⟩, hNatDegreeLeN⟩ := matE5.cardAux_4 frobFp (hN.xLtCard (by nlinarith))
  have hlq : Real.log (P.1 : ℕ) ≤ K.S.memOfValuationLeOne := (K.S.hP P hP).2
  have hLqNonneg : 0 < Real.log (P.1 : ℕ) := Real.log_pos (by exact_mod_cast P.1.2.one_lt)
  have hIntermediateFieldMembership := addBound_196 hN
  have fieldRangeAux_3 := divLeSelfValuePosLe hN
  have hzJ := hN.logDetEqMax.2.2.1
  have hzs := hN.logDetEqMax.1
  have hpos : 0 ≤ (K.L - K.realAux_2) / Real.log (P.1 : ℕ) := div_nonneg (by linarith) hLqNonneg.le
  have hhi : (⌊(K.L - K.realAux_2) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) ≤ K.L - K.realAux_2 :=
    (le_div_iff₀ hLqNonneg).1 (Nat.floor_le hpos)
  have hlo : K.L - K.realAux_2 <
      ((⌊(K.L - K.realAux_2) / Real.log (P.1 : ℕ)⌋₊ : ℝ) + 1) * Real.log (P.1 : ℕ) :=
    (div_lt_iff₀ hLqNonneg).1 (Nat.lt_floor_add_one _)
  have hmpos : 0 < ⌊(K.L - K.realAux_2) / Real.log (P.1 : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div hLqNonneg).2 (by linarith))
  refine ⟨P.1, ⌊(K.L - K.realAux_2) / Real.log (P.1 : ℕ)⌋₊,
    ⟨(hN.subA P hP).2, hmpos, by linarith, hhi, fun β i hi => ?_,
      fun l hl => hSubringGtMvPoly l (Finset.mem_range.2 hl)⟩, hNatDegreeLeN,
    fun ω hω => hPc ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (pderivGt.ringHomMembership_2 (G.InrD.submatId β)).2.1)
  have hMatBd : (⌊(K.L - K.realAux_2) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) +
      logLeRk2 K dep (zModGtSub K dep β i) + K.realAux_2 ≤ logLeRk2 K dep (zModGtSub K dep β (i + 1)) := by
    rw [pderivGt.hDepEqAdd β i hi1.le, pderivGt.hDepEqAdd β (i + 1) hi1]
    push_cast
    linarith
  exact hPs ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ hMatBd (by linarith)
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.E (sm16)
open Arithmetic.G (InrD mat2)
namespace DepPrimesCond
variable {A : SmMask} {n : ℕ} {ι : Type}
/-- 由定义得powNeZero恒等式。 -/
theorem depAux_92 {σ τ ρ C : Type} (φ : (σ → ℤ) → τ → ℤ)
    (ψ : (τ → ℤ) → ρ → ℤ) :
    powNeZero (C := C) (ψ ∘ φ) = powNeZero ψ ∘ powNeZero φ := rfl
/-- 由定义得powNeZero恒等式。 -/
theorem depAux_90 {σ C : Type} : powNeZero (C := C) (id : (σ → ℤ) → σ → ℤ) = id := rfl
section
variable (K : RealDep A n) (dep : ι → ℕ)
/-- 定义depAux_54的取值规则。 -/
def depAux_54 (u : ℤ) (c : InrD dep → ℕ) (v : toLexA K dep → ℤ) : toLexA K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (zModGtSub K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)
variable {K dep}
/-- 逐点验证depAux_54恒等式。 -/
theorem depEqId (u : ℤ) : depAux_54 K dep u 0 = id := by
  funext v x
  cases x with
  | inl x => simp [depAux_54]
  | inr x => rfl
/-- 逐点验证depAux_54恒等式。 -/
theorem depEq_54 (τ : ι → ℝ≥0) (u : ℤ) :
    depAux_54 K dep u (fun β => rangeInc K τ (G.InrD.submatId β)) = depAux_8 K dep τ u := by
  funext v x
  cases x <;> rfl
/-- 用外延性验证和式恒等式。 -/
theorem depEqInl_3 (β : InrD dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    zModGtSub K dep β (i + 1) = .inl (β, ⟨i, h⟩) := by
  change Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt h])
/-- 由整数约束推出depAux_54恒等式。 -/
theorem depEqRange_2 (u : ℤ) (c : InrD dep → ℕ) (v : toLexA K dep → ℤ)
    (β : InrD dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    depAux_54 K dep u c v (zModGtSub K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (zModGtSub K dep β k) := by
  cases i with
  | zero => simp [depAux_54, zModGtSub]
  | succ j =>
    rw [depEqInl_3 β (by omega)]
    simp only [depAux_54]
    simp only [hi, ↓reduceIte]
/-- 分情形证明和式恒等式。 -/
theorem depEqUpdateTop [DecidableEq ι] (u : ℤ) (c : InrD dep → ℕ) (β : InrD dep)
    (hc : c β < K.Q ^ 13 + 1) :
    depAux_54 K dep u (c + Pi.single β 1) =
      updateTop (zModGtSub K dep β (c β + 1)) (zModGtSub K dep β (c β)) u ∘ depAux_54 K dep u c := by
  funext v x
  have hr := depEqInl_3 (K := K) β hc
  simp only [Function.comp_apply, updateTop]
  by_cases hx : x = zModGtSub K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, depEqRange_2 u c v β le_rfl hc.le, hr]
    simp only [depAux_54, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) from by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      obtain ⟨β', i'⟩ := x
      have hcondCore : ((i' : ℕ) + 1 ≤ (c + Pi.single β 1 : InrD dep → ℕ) β') ↔
          ((i' : ℕ) + 1 ≤ c β') := by
        by_cases hb : β' = β
        · subst hb
          have hNeA : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [depAux_54]
      by_cases h1 : (i' : ℕ) + 1 ≤ c β'
      · simp only [h1, hcondCore.mpr h1, ↓reduceIte]
      · have h2 := mt hcondCore.mp h1
        simp only [h1, h2, ↓reduceIte]
end
/-- 用归纳法证明SgSm。 -/
theorem sumEqDep [Fintype ι] [DecidableEq ι] (depAux_138 : PrimesLocCond) {K : RealDep A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (bGt : RangeInclusionDepDepData K dep τ) {q : Nat.Primes}
    (Z : toLexA K dep × K.C → sm16) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (hZImpl : ∀ α, Loc (Z α))
    (hstepA : ∀ (β : InrD dep) (i : ℕ), i + 1 ≤ rangeInc K τ (G.InrD.submatId β) →
      SgSm Z pt (powNeZero (updateTop (zModGtSub K dep β (i + 1)) (zModGtSub K dep β i) u)) p δ) :
    ∀ (N : ℕ) (c : InrD dep → ℕ), (∀ β, c β ≤ rangeInc K τ (G.InrD.submatId β)) → ∑ β, c β = N →
      SgSm Z pt (powNeZero (depAux_54 K dep u c)) (N * p) (N * δ) := by
  obtain ⟨hidAux, -, hcomp, -⟩ := depAux_138 Z pt hZImpl
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [depEqId, depAux_90] using hidAux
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
    have hTopEqBy : ∀ β', c₀ β' ≤ rangeInc K τ (G.InrD.submatId β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have hAddEq_53 : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ rangeInc K τ (G.InrD.submatId β) := hAddEq_53 ▸ hle β
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (bGt.ringHomMembership_2 (G.InrD.submatId β)).2.1
      omega
    have algMap147 := hcomp _ _ _ _ _ _ (ih c₀ hTopEqBy hInfinitePlaceEqLog) (hstepA β (c₀ β) htop)
    rw [← depAux_92, ← depEqUpdateTop u c₀ β hQ, ← hsplit] at algMap147
    convert algMap147 using 1 <;> push_cast <;> ring
end DepPrimesCond
open DepPrimesCond in
/-- 逐步推得DepCondCond_10。 -/
theorem depHshape : DepCondCond_10 := by
  intro hLtAux_13 depAux_138 A n ι _ _ K dep τ hPreEq hshapeCore q Z pt u p δ hZImpl hp hδ hstepA
  have bGt := hLtAux_13 K dep τ hPreEq hshapeCore
  obtain ⟨-, hmono, -, -⟩ := depAux_138 Z pt hZImpl
  have hN : ∑ β : InrD dep, rangeInc K τ (G.InrD.submatId β) ≤ K.Q ^ 15 :=
    calc ∑ β : InrD dep, rangeInc K τ (G.InrD.submatId β) ≤ ∑ _β : InrD dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (bGt.ringHomMembership_2 _).2.1
      _ = Fintype.card (DepMatrixCarrier K dep) := by simp [DepMatrixCarrier, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := bGt.card.2.1
  have hN' : ((∑ β : InrD dep, rangeInc K τ (G.InrD.submatId β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have algMap147 := sumEqDep depAux_138 bGt Z pt u hZImpl (fun β i hi => hstepA β i hi) _
    (fun β => rangeInc K τ (G.InrD.submatId β)) (fun _ => le_rfl) rfl
  rw [depEq_54] at algMap147
  exact hmono _ _ _ _ _ algMap147 (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21)
open Arithmetic.E.UFRep (eNNRealId)
open Arithmetic.G (InrD mat2)
namespace DepPrimesCond_4
variable {A : SmMask} {q : Nat.Primes}
/-- 改写后证明距离的上界。 -/
theorem distBound_95 (m : ℕ) (y y' : A.M.F) :
    dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.natNeEval2 q).intgIdL _ _).1.trans ?_
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, RMA.distE, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (L2F.distBd2 (A.natNeEval2 q).totalRank_eq_one y y') (Nat.cast_nonneg m)
/-- 改写后证明距离的上界。 -/
theorem distBound_99 (g : APF.Ultralimits.sgEquiv) (m : ℕ) (y : A.M.F) :
    dist (g • (A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y) = (A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • (g • y)) :=
    (A.placeEq q g ((m : ℝ≥0) • y) y ((A.natNeEval2 q).isUnitIffEval y)).1.symm.trans
      (congrArg (A.natNeEval2 q).isUnitIffEval (A.toGsGeo.sgAbsEq g (m : ℝ≥0) y))
  rw [h]
  exact distBound_95 m (g • y) y
end DepPrimesCond_4
open DepPrimesCond_4 in
set_option maxRecDepth 4096 in
/-- 由多项式不等式推出DepCondCond_9。 -/
theorem depLoc : DepCondCond_9 := by
  intro liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_5 liouvilleAux_3 liouvilleAux_13 liouvilleAux_14 A n ι _ _ K dep τ hK hS R q m hG
  have hDepEq_6 := liouvilleAux K dep τ hK hS
  have fderivAux_19 := liouvilleAux_4 K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.hElimGt.1
  have hbig : ∀ α, K.realAux_2 ≤ logLeRk2 K dep α := fun α => (hDepEq_6.size α).2
  have hfam : K.S.GradedFam R.Z ((10 : ℕ) * K.π) :=
    ((liouvilleAux_5 K hK).2 R.Z (logLeRk2 K dep) R.hElimGt hDepEq_6.card.1).1 hbig 10 (by norm_num)
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.powBoundAux_13 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have hLeRflEq_3 : 1 ≤ K.tiA 60 := hK.oneBound_7 le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := liouvilleAux_14 K dep τ hK hS q R.Z ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.tiA 59) hloc (div_nonneg hK.arithmeticOrder.1.le (hK.powBd2 20).le)
      (mul_nonneg hm (hK.valPos4 59).le) hG.step
    have hB := (liouvilleAux_13 R.Z ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.mvPEqEval q m) hL
    have h5 := liouvilleAux_3 K hK R.Z (K.mvPIffEval _) (aevalEqCoeff K dep τ) (depAux_5 K dep τ) R.y₀ R.yp (K.tiA 60) (K.tiA 60)
      100 100 1 1 hfam R.depAux_9 R.toPDet.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.tiA 60 + K.tiA 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, fderivAux_19.topE]
    have hd : dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • R.yp)) (R.mvPEqEval q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.tiA 60 + K.tiA 60 + 1)) :=
      (distBound_95 m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.tiA 59) = m * K.tiA 44 := by
      rw [mul_left_comm, hK.powEq_4 (a := 15) (i := 44) (j := 59) (by norm_num)]
    have hQ2Aux : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.powLeF (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.tiA 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.tiA 60 + K.tiA 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have hLogEq_13 : K.tiA 44 ≤ K.lam :=
        (hK.powLeLeOneInvPosLe (i := 0) (j := 44) (by norm_num)).trans_eq RealDep.LamLowDepData.lamEq_3
      have relIndexAux_2 : K.tiA 60 ≤ K.lam :=
        (hK.powLeLeOneInvPosLe (i := 0) (j := 60) (by norm_num)).trans_eq RealDep.LamLowDepData.lamEq_3
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right hQ2Aux hK.lamStrictBd.le
      linarith [hK.lamBound_3]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.powEq_15 K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.powLeF (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.arithmeticOrder.1.le (by norm_num) (by linarith)
    refine (liouvilleAux_13 R.Z (R.mvPEqEval q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have hmuCore := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, hmuCore]
  ·
    intro g hoff
    have hElimEq_7 : LocMes (R.Z ∘ Prod.map Sum.inl id) (K.filterAux_4 (logLeRk2 K dep ∘ Sum.inl)) 0 :=
      Arithmetic.E.arithElimInr.1 R.Z _ 0 R.hElimGt
        ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
    have hFamEq_2 : K.S.GradedFam (R.Z ∘ Prod.map Sum.inl id) ((10 : ℕ) * K.π) :=
      ((liouvilleAux_5 K hK).2 _ (logLeRk2 K dep ∘ Sum.inl) hElimEq_7 hDepEq_6.card.2.1).1 (fun α => hbig _) 10
        (by norm_num)
    have hpullCore : TopBotCond id (K.mvPIffEval (DepMatrixCarrier K dep)) (K.mvPIffEval (DepMatrixCarrier K dep)) :=
      ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    have hoff' : saMvP (submAux_21 g (R.Z ∘ Prod.map Sum.inl id)) (eNNRealId id (R.Z ∘ Prod.map Sum.inl id))
        ((1 : ℕ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact hoff
    have h2 := (liouvilleAux_2 K hK (R.Z ∘ Prod.map Sum.inl id) (K.mvPIffEval (DepMatrixCarrier K dep))).carry
      (R.Z ∘ Prod.map Sum.inl id) id (K.mvPIffEval (DepMatrixCarrier K dep)) g (rangeInclusionDep K dep τ) R.y₀ (K.tiA 60) 99 1 1
      (fun α => hloc _) hoff' hpullCore R.inlDep
    have h3 := liouvilleAux_3 K hK (R.Z ∘ Prod.map Sum.inl id) (K.mvPIffEval (DepMatrixCarrier K dep)) (rangeInclusionDep K dep τ) (rangeInclusionDep K dep τ)
      (g • R.y₀) R.y₀ (K.tiA 60) (K.tiA 60) 99 100 1 1 hFamEq_2 h2 R.inlDep (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.tiA 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (distBound_99 g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := liouvilleAux_3 K hK R.Z (K.mvPIffEval _) (aevalEqCoeff K dep τ) (aevalEqCoeff K dep τ) R.y₀ R.y₀ (K.tiA 60) (K.tiA 60)
      100 100 1 1 hfam R.depAux_9 R.depAux_9 (by norm_num) (by norm_num) hc
    have hN : 0 ≤ radius R.y₀.negShift := by
      have h := dist_nonneg (x := (A.natNeEval2 q).isUnitIffEval R.y₀) (y := L2Pt.o)
      rwa [GeoPlace.dist5] at h
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.logDetEqMax.1]
    unfold LogDistCond DepSmDep.mvPEqEval
    rw [GeoPlace.dist5, L2F.eqNeSimpEq, val3, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * radius R.y₀.negShift) = (m * Real.log (q : ℕ)) * radius R.y₀.negShift := by ring
      _ ≤ K.L * radius R.y₀.negShift := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (valLtOne K.S (aevalEqCoeff K dep τ) 0 + K.tiA 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.valuePos_8.le
      _ = K.L * valLtOne K.S (aevalEqCoeff K dep τ) 0 + K.tiA 73 * K.J := by rw [mul_add, RealDep.LamLowDepData.mulEqAdd_2]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
          have hLamEq_6 : K.tiA 73 ≤ K.lam :=
            (hK.powLeLeOneInvPosLe (i := 0) (j := 73) (by norm_num)).trans_eq RealDep.LamLowDepData.lamEq_3
          have h8Aux := hK.powLeF (i := 0) (j := 8) (by norm_num)
          rw [pow_zero, mul_one] at h8Aux
          have hLamEqDivEqMulInv : K.tiA 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J :=
            mul_le_mul_of_nonneg_right (by nlinarith [hK.lamStrictBd]) hK.valuePos_3.le
          linarith [fderivAux_19.all]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

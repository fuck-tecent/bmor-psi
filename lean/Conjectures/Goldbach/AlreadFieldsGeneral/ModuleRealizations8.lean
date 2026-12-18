import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps10
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps11
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps2
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps3
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps5
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps6
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps8
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectBasics4
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations6
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations7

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

/- P.M74290 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA CAT0
open NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId)
set_option maxHeartbeats 800000 in
/-- 逐点验证CardCondCond_15。 -/
theorem houseMove : CardCondCond_15 := by
  intro algMapGt house move boxFrame metric gram finish order swap full aux liouvilleAux_31 A n L hN 𝒜 σ _ _ _ _ z
      w o α γ Y D c logBd step
    move_coordinatePartition Y₁ hY lift Z hElimGt
  obtain ⟨y, ⟨fin, lab, hD⟩, rep⟩ := lift Z hElimGt
  obtain ⟨K, k, un⟩ : ∃ K k, TopBotCond_2.NumHt L K k := ⟨_, _, TopBotCond_2.addLtCard hN⟩
  obtain ⟨coeffIffRange, TrdegOverCondition, hPowEq_41, errs, a, fact, rangeInclusionDep, analyticAtAux_76⟩ := BoundedDegreeCond_5.addLtCard hN
  have M := algMapGt L.S
  have ne : α ≠ γ := fun e => by rw [e] at step; omega
  have order' : ∀ β, (o ∘ Equiv.swap α γ) β ≤ n := fun β => logBd.order _
  have sum' : ∑ β, (o ∘ Equiv.swap α γ) β = ∑ β, o β := Equiv.sum_comp (Equiv.swap α γ) o
  obtain ⟨sq, -, -, prods, -⟩ := order L.S o logBd.order
  obtain ⟨sq', weights, -⟩ := order L.S _ order'
  obtain ⟨h0, hBelowErrs, hT, below, -, -, -, ArithActionSpanBoundCond⟩ := un.height
  obtain ⟨-, -, hObj, space⟩ := un.lamBinEntropy_2
  obtain ⟨-, -, ex, x1, hLeTransEq_7⟩ := un.range
  have hObj_2 := hN.arithAllDegreesFormLe.1
  have cUA : (c : ℝ) + 5 ≤ L.U := by exact_mod_cast (show c + 5 ≤ L.U by have := logBd.logLeRk; omega)
  have sqrtAux : ∑ β, o β ≤ L.U := le_of_add_le_left logBd.sum
  have hSumEqCastLe : ((∑ β, o β : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 sqrtAux
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left logBd.card
  have hAlgebraMapNeZero_2 := hN.arithmeticOrder.1
  have hMulLeftCancel := un.placeForm.1
  have valueNeZero_2 : 0 ≤ L.μ₁ := by linarith
  have mvPA := L.S.hValueNonneg_3
  have hAddEqAddMul : c * L.ε + 5 * L.ε ≤ L.U * L.ε :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right cUA (by linarith))
  have twoAux : c * L.μ₁ + 5 * L.μ₁ ≤ L.U * L.μ₁ :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right cUA valueNeZero_2)
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have evalEqZero_3 : ∀ p, L.π ≤ p → L.S.GradedFam Z p :=
      fun p hp P hP => ((boxFrame Z _ L.x hElimGt).1 L.S logBd.exists_ne_zero_ne_one P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.arithmeticOrder).trans hp)⟩
  have relativeInequalityAt_6 : ∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) < ∑ β, o β :=
    Finset.sum_lt_sum (fun β _ => min_le_left _ _)
        ⟨α, Finset.mem_univ α, by simp only [Function.comp, Equiv.swap_apply_left]; omega⟩
  have hScEq_2 : valLtOne L.S (cardIffValuationEq (o ∘ Equiv.swap α γ)) 0 = valLtOne L.S (cardIffValuationEq o) 0 :=
    (pow_left_inj₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1
        (sq'.trans (sum' ▸ sq.symm))
  obtain ⟨small, hSmallNorm, -⟩ := un.norm (valLtOne L.S (cardIffValuationEq o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left mvPA (by exact_mod_cast Nat.one_le_of_lt relativeInequalityAt_6))
        (sq ▸ mul_le_mul_of_nonneg_right hSumEqCastLe mvPA)
  have obj : A.FamInter L.ρ L.top y := ⟨fin, lab, hD.trans (below D c logBd.ht (by linarith))⟩
  have pSL := h0.trans hT
  have K0 : 0 < L.U ^ 13 := pow_pos (by omega) 13
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast K0
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 K0.ne'
  have split : (L.U : ℝ) ^ 45 * L.top = (L.U ^ 13 : ℕ) * ((L.U : ℝ) ^ 32 * L.top) := by
    push_cast; ring
  have low : ∀ {x : A.M.F}, A.FamInter L.ρ ((L.U : ℝ) ^ 32 * L.top) x → L.S.SmH x := fun h =>
    ⟨h.1, h.2.1.mono ((Nat.le_mul_of_pos_left _ K0).trans coeffIffRange),
      h.2.2.trans (((le_mul_of_one_le_left (by linarith) K1).trans_eq split.symm).trans TrdegOverCondition)⟩
  have statement_eq_proof_type : saMvP (submAux_21 1 (eNNRealId id Z)) Z L.π :=
    le_trans (show eventProb (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [ResGeo.eventProb]) hAlgebraMapNeZero_2.le
  have shiftGt_2 : TopBotCond id w w := ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, nullH⟩ := move_coordinatePartition Z hElimGt
  have quot : ∀ v : Fin (L.U ^ 13), ∃ t : ℤ, ((L.U ^ 13).factorial : ℤ) =
      -(((v : ℕ) : ℤ) + 1) * t := fun v =>
    neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v) v.2)
  choose t ht using quot
  have trdegBound_6 : ∀ v, |(t v : ℝ)| ≤ (L.U ^ 13).factorial := fun v => by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast Nat.factorial_pos _)
        ((abs_dvd _ _).2 (Dvd.intro_left _ (ht v).symm))
  have evalEqMap : ∀ Q : ℕ, 0 < Q → ((L.U ^ 13).factorial : ℝ) * Q ≤ Real.exp Y →
      ∃ C : A.SaturatedFil (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g (t v * Q) • y,
        A.FamInter (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.fiber 0) ∧
            L.S.SmBd Z w (((L.U ^ 13 : ℕ) : ℝ≥0) •
          cardIffValuationEq (o ∘ Equiv.swap α γ)) (C.fiber 0) (((L.U ^ 13 : ℕ) : ℝ≥0) * (c * L.ε + L.ε / 2))
              (90 * L.π)
          (c * L.μ₁ + L.μ₁) := fun Q LatticeSubmoduleCondition hQ => by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (L.U ^ 13).factorial * Q := ⟨_, rfl⟩
    have unit := M.mono (M.unit (m : A.psIdl) (2 * L.J)
        (by rw [hm]; exact_mod_cast (mul_pos (Nat.factorial_pos _) LatticeSubmoduleCondition).ne')
      ((house _ 0).2.1.trans ((house (0 : A.psIdl) 0).2.2.2.2.2.2.1 m _ (by linarith) (by
        rw [hm, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (by positivity)]
        exact hQ.trans (Real.exp_le_exp.2 hY))))) le_rfl
      (q' := fun P => IsUnit (m : WittField P.1) ∧ ∀ β,
          IsUnit (P.2 (Function.update (1 : σ → A.psIdl) γ m β))) fun P _ h =>
        ⟨map_intCast P.2 m ▸ h, fun β => by
          rcases eq_or_ne β γ with rfl | hβ
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hβ, Pi.one_apply, map_one]
            exact isUnit_one⟩
    obtain ⟨C, hC⟩ := full L hN Z (submEqCard (Function.update 1 γ m) w) _ (fun _ : Unit => γ)
        (fun _ => α) y
      (fun v => g (t v * Q)) c _ order' (sum' ▸ sqrtAux)
          ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ => by
        simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega⟩ obj
      (M.mono (M.and rep unit) le_rfl fun P hP ⟨h, u₁, lamSm⟩ =>
        ⟨(((swap L.S P Z w o y _ _ hP logBd.order).1 _ lamSm).2 h).1, fun v => by
          obtain ⟨φ, o₁, o₂⟩ := nullH (t v * Q) (by
            rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
            exact (mul_le_mul_of_nonneg_right (trdegBound_6 v) (Nat.cast_nonneg _)).trans hQ)
          have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t v * Q)) _ hElimGt.1 o₁ o₂
          exact (swap L.S P Z w o _ _ _ hP logBd.order).2 α γ _ _ m ne (by omega)
              (by rw [hm, ht v]; ring) u₁
            ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩⟩)
    obtain ⟨hHouse_15, hHouse_12⟩ := hC 0 (by simpa using (house (0 : A.psIdl) 0).2.2.2.2.2.2.1 0 (2 * L.J) (by linarith) (by simpa using (Real.exp_pos _).le)) fun v _ h => by
        have : (0 : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
        omega
    rw [show ∀ w' : σ → 𝒜 → A.psIdl, matrixAux_31 (fun _ : Unit => γ) (fun _ => α)
        (fun _ => (0 : A.psIdl)) w' = w' from
      fun w' => by funext β l; simp [matrixAux_31]] at hHouse_12
    refine ⟨C, hHouse_15, M.mono (M.and hHouse_12 unit) (by linarith) fun P hP ⟨h, _, lamSm⟩ => ?_⟩
    have h₁ := (move L.S P Z _ _ _ _ _ hP h).smul ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹
    rw [inv_smul_smul₀ Kne] at h₁
    have h₂ := (move L.S P Z _ _ _ _ _ hP (((swap L.S P Z w _ _ _ _ hP order').1 _ lamSm).1 h₁)).smul
        (L.U ^ 13 : ℕ)
    rw [← mul_smul, ← mul_assoc, ← NNReal.coe_mul, mul_inv_cancel₀ Kne, one_smul, NNReal.coe_one,
        one_mul] at h₂
    exact ⟨h₂.1, fun E hE => (h₂.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; rfl)⟩
  have scAux_2 : ∀ {b : ℝ}, 0 ≤ b → b ≤ Real.exp L.x → ((L.U ^ 13).factorial : ℝ) * b ≤ Real.exp Y :=
      fun b0A hb =>
    (mul_le_mul fact hb b0A (Real.exp_pos _).le).trans
        (by rw [← Real.exp_add, Real.exp_le_exp]; linarith)
  obtain ⟨C₀, hInlDepOff, inlDep⟩ := evalEqMap 1 one_pos
      (scAux_2 (Nat.cast_nonneg _) (by simpa using zero_le_one.trans x1))
  obtain ⟨y', obj', coeffEqAeval⟩ := finish L hN Z Z id _ _ _ _ 1 _ ((L.U : ℝ) ^ 32 * L.top) _ _
      (pos_iff_ne_zero.2 Kne) hInlDepOff.1
    (hInlDepOff.2.2.trans_eq (by rw [split, NNReal.coe_natCast])) inlDep
        (evalEqZero_3 _ le_rfl) hElimGt.1 statement_eq_proof_type shiftGt_2 card
    (weights.trans (sum' ▸ hSumEqCastLe))
  have hLow4 : L.S.SmH y := low ⟨fin, lab, obj.2.2.trans (by linarith)⟩
  obtain ⟨-, prod, ny, -⟩ := metric L.S Z _ _ _ y y' _ _ _ _ _ (evalEqZero_3 _ (by linarith)) hLow4
      (low obj') rep coeffEqAeval (by linarith)
  have hMetricEq_4 := (metric L.S Z _ _ _ y' y' _ _ _ _ _ (evalEqZero_3 _ (by linarith)) (low obj')
      (low obj') coeffEqAeval coeffEqAeval (by linarith)).2.2.1
  rw [prods _ order', hScEq_2, abs_le] at prod
  rw [hScEq_2, abs_le] at hMetricEq_4
  rw [abs_le] at ny
  obtain ⟨q, hTwistAux, qx, -, twist⟩ := aux L hN Z z w o (fun _ : Unit => α)
      (fun _ => γ) y y' g t 1 Y c hElimGt
    ⟨logBd.card, logBd.exists_ne_zero_ne_one, logBd.order, logBd.sum, le_trans (by simp) logBd.ht,
        le_of_add_le_right logBd.logLeRk⟩
    (by have := logBd.logLeRk; omega) ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ =>
        Nat.eq_sub_of_add_eq step⟩ obj rep
    nullH hY
    (Fintype.card_fin _).le (fun v => ⟨Dvd.intro_left _ (ht v).symm,
      (mul_le_mul_of_nonneg_right (trdegBound_6 v) (by positivity)).trans (scAux_2 (by positivity) ex)⟩) obj'
          (by linarith [hMetricEq_4.2])
    one_ne_zero (by simpa using (house (0 : A.psIdl) 0).2.2.2.2.2.2.1 1 (2 * L.J) (by linarith) (by
      simpa using zero_le_one.trans (x1.trans hLeTransEq_7)))
  have q1A : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  have pairEq : (0 : ℝ) < (L.U ^ 13).factorial := by exact_mod_cast Nat.factorial_pos _
  have first : ((q : ℕ) : ℝ) ≤ Real.exp Y / (L.U ^ 13).factorial :=
    (le_div_iff₀' pairEq).2 (scAux_2 (by linarith) ((Real.log_le_iff_le_exp (by linarith)).1 qx))
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (q1A.le.trans first) q1A
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by
    rw [e, zero_add, pow_one] at hi
    linarith
  rw [le_div_iff₀' pairEq] at lo
  have long : Y - (a + L.x) ≤ m * Real.log (q : ℕ) := by
    have := Real.log_le_log (by positivity) hi.le
    rw [Real.log_div (Real.exp_pos _).ne' pairEq.ne', Real.log_exp, Real.log_pow, Nat.cast_succ] at this
    linarith [(Real.log_le_iff_le_exp pairEq).2 fact]
  have mvP5 : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans
        lo).trans
      (Real.exp_le_exp.2 hY)
  have hLogEqMulNonneg_9 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨algebraMapPrimrecSucc, opTgt⟩ := twist m m0
  obtain ⟨C, hPowPosPos, hTopGtPow⟩ := evalEqMap ((q : ℕ) ^ m) (pow_pos q.2.pos m) (by rwa [Nat.cast_pow])
  have law := hN.elimA3.1.mvP4 C q 0 _ 0 ((m : ℝ≥0) • y) (fin.smul _) (lab.smul m) (by omega)
      (fun v => by omega)
    (by rw [pow_zero]; exact isCoprime_one_right) (by
      have : NumberField.house (0 : A.F) = 0 := by simpa using house_intCast (K := A.F) 0
      simp [this])
  rw [show arFm2 C 0 ((q : ℕ) ^ 0) = C.fiber
      0 by rw [arFm2, SmMask.SaturatedFil.fiber, pow_zero, Nat.cast_one], Nat.cast_zero, zero_mul,
    zero_mul, add_zero, add_assoc] at law
  have hLowEq_6 : L.S.SmH (((L.U ^ 13 : ℕ) : ℝ≥0) • y') := ⟨obj'.1.smul _, (obj'.2.1.smul _).mono coeffIffRange, by
    rw [← A.natAbs5 _ 0, A.natAbsEqMul2, NNReal.coe_natCast]
    exact ((mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _)).trans_eq split.symm).trans TrdegOverCondition⟩
  have mat15 := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (evalEqZero_3 _ (by linarith))
      ⟨hPowPosPos.1, hPowPosPos.2.1.mono coeffIffRange, hPowPosPos.2.2.trans TrdegOverCondition⟩
    hLowEq_6 hTopGtPow (M.mono coeffEqAeval le_rfl fun P hP h => (move L.S P Z _ _ y' _ _ hP
      ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul _) (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at mat15
  have ones : ∑ _v : Fin (L.U ^ 13), (1 : ℝ≥0) = (L.U ^ 13 : ℕ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have tr := hN.low.2.2.1
  have exMatFull : ∀ a : sgEquiv, A.D (a • y) = A.D y := fun a => A.actAbsEq a fin
  have total := liouvilleAux_31 q y y' _ _ (fun v => g (t v * ((q : ℕ) ^ m : ℕ))) (fun _ => 1) m _ _
      (5 * (L.U * L.ε)) 0 _
    (law.trans (add_le_add le_rfl errs)) rfl (fun v => by rw [one_smul, dist_self])
    (fun v => by rw [Nat.cast_pow]; exact opTgt v
                   ((mul_le_mul_of_nonneg_right (trdegBound_6 v) (by positivity)).trans lo)) (by
      rw [ones, NNReal.coe_natCast]
      linarith [mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (zero_le_one.trans K1)]) algebraMapPrimrecSucc
  rw [ones, NNReal.coe_natCast, mul_zero, zero_mul, add_zero,
      Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => exMatFull _, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul] at total
  have bracket : cPair y.negShift y'.negShift + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - radius y.negShift ^ 2 + 2 *
      (5 * (L.U * L.ε)) * radius y.negShift ≤
      -L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U / 10 := by
    have drop := mul_le_mul_of_nonneg_right
        (show ((∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) : ℕ) : ℝ) + 1 ≤ (∑ β, o β : ℕ) by
      exact_mod_cast relativeInequalityAt_6) mvPA
    rw [← sq] at drop
    generalize valLtOne L.S (cardIffValuationEq o) 0 = r at drop small hSmallNorm ny prod
    have e1 : 1 ≤ L.U * L.ε := by linarith
    have b₁ := mul_le_mul_of_nonneg_right (show c * L.ε ≤ L.U * L.ε by linarith)
        (show 0 ≤ r by linarith)
    have b₂ := mul_le_mul (show c * L.ε + L.ε / 2 + L.ε / 2 ≤ L.U * L.ε by linarith)
      (show r + 2 * (c * L.ε) ≤ 2 * r by linarith) (by linarith) (by linarith)
    have b₃ := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith)
        (show _ ≤ radius y.negShift by linarith [ny.1]) 2
    have b₄ := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith)
        (zero_le_one.trans e1)
    have hLe_60 := mul_le_mul_of_nonneg_right (show radius y.negShift ≤ L.U * L.S.lam by linarith [ny.2])
        (zero_le_one.trans e1)
    have b₆ := one_le_mul_of_one_le_of_one_le (show 1 ≤ (L.U : ℝ) * L.S.lam by linarith) e1
    have hPowEqPowLeOne : L.S.algIndepEqZero ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) tr
    linarith [prod.2, un.small.1, sq_nonneg (L.U * L.ε),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sq_nonneg (L.U * L.ε))]
  have height : A.D (C.fiber 0) ≤
      ((L.U ^ 13 : ℕ) : ℝ≥0) * (L.S.κ * (D - Y) + (c + 1 : ℕ) * L.logA + (c + 1 : ℕ) * L.h) := by
    have b₁ := mul_le_mul_of_nonneg_left bracket hLogEqMulNonneg_9
    have b₂ := mul_le_mul_of_nonneg_right mvP5 (show 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U by positivity)
    have b₃ := mul_le_mul_of_nonneg_left long mvPA
    have e : L.logA = L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by rw [LiftData.logA]; ring
    rw [mul_left_comm, ← mul_add, ← mul_add] at total
    rw [NNReal.coe_natCast, Nat.cast_succ]
    exact total.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  obtain ⟨x, hFinishOnePos, hFinishOnePos_2⟩ := finish L hN Z Z id _ _ _ _ 1 _ _ _ _
      (pos_iff_ne_zero.2 Kne) hPowPosPos.1 height hTopGtPow (evalEqZero_3 _ le_rfl) hElimGt.1
    statement_eq_proof_type shiftGt_2 card (weights.trans (sum' ▸ hSumEqCastLe))
  refine ⟨x, hFinishOnePos, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at hFinishOnePos_2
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
variable {A : SmMask} {n : ℕ}
/-- 由线性关系推出L.J的上界。 -/
private theorem sizeOneLePowLe {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : 101 ≤ L.J := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithAllDegreesFormLe.1
  have hx : (100 : ℝ) ≤ L.x := hU.trans hL.size.2.2.2
  have hH : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have hpowA : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have := mul_le_mul hpowA (le_refl (L.H + L.x)) (by linarith) (by linarith)
  linarith [hL.size.1]
/-- 由线性关系推出L.h非负。 -/
private theorem valueNonneg_58 {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : 0 ≤ L.h := by
  have := sizeOneLePowLe hL
  unfold LiftData.h
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
/-- 清分母后证明L.logA恒等式。 -/
private theorem logEq_70 {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : L.logA = (L.U : ℝ) ^ 2 * L.h := by
  have hU : (0 : ℝ) < L.U := by exact_mod_cast (by have := hL.arithAllDegreesFormLe.1; omega : 0 < L.U)
  unfold LiftData.logA LiftData.h
  field_simp
/-- 改写后证明L.logA非负。 -/
private theorem logNonneg_7 {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : 0 ≤ L.logA := by
  rw [logEq_70 hL]
  exact mul_nonneg (by positivity) (valueNonneg_58 hL)
/-- 由LiftData.ε推出L.ε非负。 -/
private theorem valueNonneg_78 (L : LiftData A n) : 0 ≤ L.ε := by
  unfold LiftData.ε
  positivity
/-- 由positivity推出L.μ₁非负。 -/
private theorem valueNonneg_10 {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.lamBinEntropy_2.2.2.1
/-- 由多项式不等式推出乘积的上界。 -/
private theorem mulBoundAux_192 {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : 2 * L.J ≤ L.μ₁ := by
  have hJA := sizeOneLePowLe hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithAllDegreesFormLe.1
  have hpowA : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have h1 : 2 * L.J ≤ L.J ^ 2 := by nlinarith
  have h2 : L.J ^ 2 ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := le_mul_of_one_le_left (by positivity) hpowA
  linarith [hL.lamBinEntropy_2.2.2.1]
/-- 由SubRead.SmBd推出S.SmBd。 -/
private theorem unfoldMulLeMulOfNonnegRight (S : SubRead A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → sm16} {w : σ → 𝒜 → A.psIdl} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.SmBd Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.SmBd Z w a y e' p' m' := by
  unfold SubRead.SmBd SubRead.EvalGtNcard SubRead.MatrixCondZModCond at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.one_le_dim)),
    fun P hP logHt8 => ⟨(hq P hP logHt8).1, fun E hE => ((hq P hP logHt8).2 E ?_).trans he⟩⟩
  unfold ZModCond at *
  exact ⟨hE.1, hE.2.trans hp⟩
/-- 由多项式不等式推出L.S.GradedFam。 -/
private theorem levelAux_3 (hb : SubmFamCond) {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → sm16} {z : 𝒜 → ℝ} (hZImpl : LocMes Z z 0)
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) : L.S.GradedFam Z L.π := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithAllDegreesFormLe.1
  have hpowA : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 := by
    have : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hcard : (Fintype.card 𝒜 : ℝ) ≤ L.N := by exact_mod_cast hN
  have inlInr : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
  have h2 : 2 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have hle : 2 * (Fintype.card 𝒜 : ℝ) * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.arithmeticOrder.2.2.1
  intro P hP
  obtain ⟨E, hE⟩ := (hb Z z L.x hZImpl).1 L.S hz P hP
  unfold ZModCond at *
  exact ⟨E, hE.1, hE.2.trans hle⟩
/-- 逐点验证inlInr_5恒等式。 -/
private theorem elimAux_119 {σ σ' : Type} (o : σ → ℕ) (o' : σ' → ℕ) :
    inlInr_5 (cardIffValuationEq (n := n) o) (cardIffValuationEq o') = cardIffValuationEq (Sum.elim o o') := by
  funext q
  rcases q with ⟨α | α, j⟩ <;> rfl
variable {L : LiftData A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.psIdl} {o : σ → ℕ} {D : ℝ} {c : ℕ}
/-- 逐点验证L.CosDist。 -/
private theorem unfoldAux_17 (hlb : BaseLiftCond) (hL : L.FieldEqSubmatrixCond) (hw : ∀ P, MatrixCond_2 P w) :
    L.CosDist z w 0 0 0 := by
  classical
  have h0 : cardIffValuationEq (n := n) (0 : σ → ℕ) = 0 := by
    funext q
    simp [cardIffValuationEq]
  unfold LiftData.CosDist
  rw [h0]
  simpa using ((hlb L hL).2 z w).1 hw
/-- 由线性关系推出L.CosDist。 -/
private theorem unfoldHc (hlb : BaseLiftCond) (hL : L.FieldEqSubmatrixCond) (h : L.CosDist z w o D c) {D' : ℝ}
    {c' : ℕ} (hD : D ≤ D') (hc : c ≤ c') : L.CosDist z w o D' c' := by
  classical
  unfold LiftData.CosDist at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ hc
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  have h1 := mul_le_mul_of_nonneg_left hD L.S.hValueNonneg_3
  have h2 := mul_le_mul_of_nonneg_right hc' (logNonneg_7 hL)
  have h3 := mul_le_mul_of_nonneg_right hc' (valueNonneg_58 hL)
  linarith
/-- 由线性关系推出L.CosDist。 -/
private theorem unfoldLeSucc (hlb : BaseLiftCond) (hL : L.FieldEqSubmatrixCond) (h : L.CosDist z w o D c) :
    L.CosDist z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) := by
  classical
  unfold LiftData.CosDist at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ (Nat.le_succ c)
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithAllDegreesFormLe.1
  have hx : (0 : ℝ) ≤ L.x := by linarith [hL.size.2.2.2]
  have hH : (0 : ℝ) ≤ L.H := by linarith [hL.size.2.2.1]
  have hpowA : (L.U : ℝ) ^ 31 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJx : (L.U : ℝ) ^ 30 * L.x * L.U ≤ L.J := by
    have e : (L.U : ℝ) ^ 30 * L.x * L.U = (L.U : ℝ) ^ 31 * L.x := by ring
    have h1 := mul_le_mul_of_nonneg_right hpowA hx
    have h2 : (L.U : ℝ) ^ 36 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hL.size.1]
  have hκ : L.S.κ ≤ (L.S.lam : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by positivity
    linarith [hL.lam.2.2]
  have hInfinitePlaceEq_2 : (0 : ℝ) < L.U := by linarith
  have key : L.S.κ * ((L.U : ℝ) ^ 30 * L.x) ≤ L.logA := by
    unfold LiftData.logA
    rw [le_div_iff₀ hInfinitePlaceEq_2]
    have := mul_le_mul hκ hJx (by positivity) (by positivity)
    linarith
  have e : L.S.κ * (D - (L.U : ℝ) ^ 30 * L.x) = L.S.κ * D - L.S.κ * ((L.U : ℝ) ^ 30 * L.x) := by
    ring
  push_cast
  rw [e]
  linarith [valueNonneg_58 hL]
/-- 化简后证明L.CosDist。 -/
private theorem unfoldAux_15 (hlb : BaseLiftCond) (hL : L.FieldEqSubmatrixCond) (h : L.CosDist z w o D c) {τ : Type}
    [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ho : ∀ α, α ∉ Set.range f → o α = 0) : L.CosDist z (w ∘ f) (o ∘ f) D c := by
  classical
  unfold LiftData.CosDist at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).2.1 f hf fun q hq => ?_
  simp [cardIffValuationEq, ho q.1 hq]
/-- 由线性关系推出L.CosDist。 -/
private theorem matrixAux_570 [DecidableEq σ] (hmkCore : NumberFieldCond_3) (hb : SubmFamCond) (sumBound : MatrixMatrixCondCond)
    (hL : L.FieldEqSubmatrixCond) (h : L.CosDist z w o D c) (g : Matrix σ σ A.psIdl) (ho : ∀ α, o α ≤ n)
    (hdetAux : g.det ≠ 0) (diffExp : normFinrank g.det ≤ L.J) (hg : ∀ α β, g α β ≠ 0 → o α ≤ o β)
    (hz : ∀ α, L.x ≤ z α)
    (hN : Fintype.card 𝒜 ≤ L.N) : L.CosDist z (g * Matrix.of w) o D (c + 1) := by
  unfold LiftData.CosDist LiftData.Lift SubRead.SmBd SubRead.MatrixCondZModCond at *
  intro Z hZImpl
  obtain ⟨y, ⟨xEqZero, isIntegralZMod, valueEqZero_14⟩, hr⟩ := h Z hZImpl
  have hfam := levelAux_3 hb hL hZImpl hz hN
  refine ⟨y, ⟨xEqZero, isIntegralZMod, ?_⟩, ?_⟩
  · push_cast
    linarith [logNonneg_7 hL, valueNonneg_58 hL]
  · have hunit := (hmkCore L.S).unit g.det L.J hdetAux diffExp
    refine (hmkCore L.S).mono ((hmkCore L.S).and hr hunit) ?_ ?_
    · push_cast
      linarith [mulBoundAux_192 hL]
    · intro P hP hq
      obtain ⟨⟨hfr, hrep⟩, hu⟩ := hq
      obtain ⟨E₀, dist12⟩ := hfam P hP
      refine ⟨(sumBound L.S P w E₀ o g hP hfr dist12.1 ho hu hg).1, fun E hE => ?_⟩
      rw [(sumBound L.S P w E o g hP hfr hE.1 ho hu hg).2]
      refine (hrep E hE).trans ?_
      push_cast
      linarith [valueNonneg_78 L]
/-- 逐点验证L.CosDist。 -/
private theorem arithUnfold_2 (hb : SubmFamCond) (hf : SubmSubgroupEquivCond) (algebraMapAdjoinRoot : RankInjOnCond) (hL : L.FieldEqSubmatrixCond)
    (h : L.CosDist z w o D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜)
    (w' : σ → 𝒜' → A.psIdl) (hf' : Function.Injective f) (hw : ∀ α v, natDeg w α v = natDeg w' α (v ∘ f))
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) (ho : ∀ α, o α ≤ n)
    (hs : ∑ α, o α ≤ L.U) : L.CosDist (z ∘ f) w' o D (c + 1) := by
  classical
  obtain ⟨unfoldMeasure, -, -, -, -, -, -, boxMeasureEq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hZLoc⟩ := Arithmetic.E.arithElimInr
  unfold LiftData.CosDist LiftData.Lift at *
  intro Z' hZ'
  obtain ⟨V, I, -, hV⟩ := boxMeasureEq ∅ z
  have hV0 : LocMes V z 0 := ⟨fun b => ⟨I, hV.1 b⟩, le_of_eq (by rw [hV.2, valEqZero39])⟩
  have hVfCore : LocMes (V ∘ f) (z ∘ f) 0 := unfoldMeasure V z 0 hV0 ⟨f, hf'⟩
  obtain ⟨g, hg⟩ := hZLoc (V ∘ f) Z' (z ∘ f) 0 0 hVfCore hZ'
  obtain ⟨y, ⟨xEqZero, -, valueEqZero_14⟩, hr⟩ := h V hV0
  have hD : A.D y ≤ ((1 : ℝ≥0) : ℝ) *
      (L.S.κ * D + ((c + 1 : ℕ) : ℝ) * L.logA + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [logNonneg_7 hL, valueNonneg_58 hL]
  have hrep : L.S.SmBd V w ((1 : ℝ≥0) • cardIffValuationEq o) y (((1 : ℝ≥0) : ℝ) * (c * L.ε)) (90 * L.π)
      (c * L.μ₁) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact unfoldMulLeMulOfNonnegRight _ hr le_rfl (by linarith [hL.arithmeticOrder.1]) le_rfl
  have hoff : saMvP (submAux_21 g (eNNRealId (fun v : 𝒜 → ℤ => v ∘ f) V)) Z' L.π := by
    unfold saMvP at hg ⊢
    exact hg.trans (by linarith [hL.arithmeticOrder.1])
  have hHf_2 : TopBotCond (fun v : 𝒜 → ℤ => v ∘ f) w' w :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf'.extend_apply u 0 α⟩⟩,
      hw⟩
  have hcard : Fintype.card 𝒜' ≤ L.N := (Fintype.card_le_of_injective f hf').trans hN
  have hsum : ∑ q, (cardIffValuationEq o q : ℝ) ≤ L.U := (algebraMapAdjoinRoot L.S o ho).2.1.trans (by exact_mod_cast hs)
  obtain ⟨y', hy', hr'⟩ := hf L hL V Z' (fun v => v ∘ f) w w' (cardIffValuationEq o) y g 1 _ _ _ one_pos xEqZero hD
    hrep (levelAux_3 hb hL hV0 hz hN) (fun α => hV0.1 α) hoff hHf_2 hcard hsum
  refine ⟨y', hy', unfoldMulLeMulOfNonnegRight _ hr' ?_ le_rfl ?_⟩
  · push_cast
    linarith [valueNonneg_78 L]
  · push_cast
    linarith [valueNonneg_10 hL]
/-- 由多项式不等式推出L.CosDist。 -/
private theorem elimAux_100 (hlb : BaseLiftCond) (hls : BddDeg) (hL : L.FieldEqSubmatrixCond) (h : L.CosDist z w o D c)
    {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] {z' : 𝒜' → ℝ}
    {w' : σ' → 𝒜' → A.psIdl} {o' : σ' → ℕ} {D' : ℝ} {c' : ℕ} (h' : L.CosDist z' w' o' D' c')
    (hok : L.SrLam (Sum.elim z z') (cardIffValuationEq (Sum.elim o o'))
      (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.logA) (c + c')) :
    L.CosDist (Sum.elim z z') (inlInr_4 w w') (Sum.elim o o') (D + D') (c + c' + 2) := by
  classical
  obtain ⟨unfoldMeasure, -⟩ := Arithmetic.E.arithElimInr
  have hU : (2 : ℝ) ≤ L.U := by exact_mod_cast (by have := hL.arithAllDegreesFormLe.1; omega : 2 ≤ L.U)
  have h0 := valueNonneg_58 hL
  have mulReal : ∀ k : ℕ, k ≤ L.U → (k : ℝ) * L.h ≤ L.logA / 2 := by
    intro k hk
    have hk' : (k : ℝ) ≤ L.U := by exact_mod_cast hk
    rw [logEq_70 hL]
    have h1 := mul_le_mul_of_nonneg_right hk' h0
    have h3 : 0 ≤ (L.U : ℝ) * ((L.U : ℝ) - 2) * L.h :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h0
    have h2 : (L.U : ℝ) * L.h ≤ (L.U : ℝ) ^ 2 * L.h / 2 := by nlinarith
    linarith
  have hc : c ≤ L.U := le_trans (Nat.le_add_right c c') hok.logLeRk
  have hc' : c' ≤ L.U := le_trans (Nat.le_add_left c' c) hok.logLeRk
  unfold LiftData.CosDist at *
  intro Z hZImpl
  have locAux_66 : LocMes (Z ∘ Sum.inl) z 0 := unfoldMeasure Z (Sum.elim z z') 0 hZImpl Function.Embedding.inl
  have hInrEqElim : LocMes (Z ∘ Sum.inr) z' 0 := unfoldMeasure Z (Sum.elim z z') 0 hZImpl Function.Embedding.inr
  obtain ⟨y₁, ⟨hHf_6, -, hShort⟩, -⟩ := h _ locAux_66
  obtain ⟨y₂, ⟨hHf_7, -, hShort_2⟩, -⟩ := h' _ hInrEqElim
  have n₁ := A.valNonneg4 hHf_6
  have n₂ := A.valNonneg4 hHf_7
  have hl₁ : L.Lift z w (cardIffValuationEq o) (L.S.κ * D + c * L.logA + L.logA / 2) c :=
    (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ (by linarith [logNonneg_7 hL]) le_rfl
  have hl₂ : L.Lift z' w' (cardIffValuationEq o') (L.S.κ * D' + c' * L.logA + L.logA / 2) c' :=
    (((hlb L hL).2 z' w').2 _ _ _ h').1 _ _ (by linarith [logNonneg_7 hL]) le_rfl
  have e : L.S.κ * D + c * L.logA + L.logA / 2 + (L.S.κ * D' + c' * L.logA + L.logA / 2) =
      L.S.κ * (D + D') + ((c + c' + 1 : ℕ) : ℝ) * L.logA := by
    push_cast
    ring
  have hok' := hok
  rw [← e, ← elimAux_119 o o'] at hok'
  have hsum := hls L hL z z' w w' _ _ _ _ c c' (by linarith [mulReal c hc])
    (by linarith [mulReal c' hc']) hok' hl₁ hl₂
  rw [e, elimAux_119 o o'] at hsum
  refine (((hlb L hL).2 _ _).2 _ _ _ hsum).1 _ _ ?_ (by omega) Z hZImpl
  push_cast
  linarith [logNonneg_7 hL]
/-- 由hmkCore推出CardCondCond_12。 -/
theorem sumBoundUnfold : CardCondCond_12 := by
  intro hmkCore _ hb hf hlb hls algebraMapAdjoinRoot sumBound A n L hL 𝒜 σ _ _ _ _ z w o D c
  exact ⟨unfoldAux_17 hlb hL, fun h => ⟨fun _ _ hD hc => unfoldHc hlb hL h hD hc,
    unfoldLeSucc hlb hL h,
    fun g ho hdetAux diffExp hg hz hN => matrixAux_570 hmkCore hb sumBound hL h g ho hdetAux diffExp hg hz hN,
    fun f hf' ho => unfoldAux_15 hlb hL h f hf' ho,
    fun f w' hf' hw hz hN ho hs => arithUnfold_2 hb hf algebraMapAdjoinRoot hL h f w' hf' hw hz hN ho hs,
    fun _ _ _ _ _ hok h' => elimAux_100 hlb hls hL h h' hok⟩⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M43746 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace SubmZModCond_24
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明Countable。 -/
theorem countableAux_15 : Countable (ResGeo.PFC p) := by
  have h := Algebra.IsAlgebraic.cardinalMk_le_max (ZMod p) (ResGeo.PFC p)
  rw [max_eq_right Cardinal.mk_le_aleph0] at h
  exact Cardinal.mk_le_aleph0_iff.1 h
/-- 改写后证明OrthonormalCond。 -/
theorem matrixAux_136 {σ : Type} [Fintype σ] [DecidableEq σ] : OrthonormalCond (1 : Matrix σ σ (WittField p)) := by
  rw [OrthonormalCond, Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrFun hg i
  simpa [Matrix.one_apply, apply_ite (fun x : WittField p => x.coeff 0), Finset.sum_apply] using h
/-- 分情形证明OrthonormalCond。 -/
theorem matrixAux_409 {A σ : Type} [Fintype σ] [DecidableEq σ] {w : Matrix σ A (WittField p)} {α γ : σ} (hαγ : α ≠ γ)
    (t : WittField p) (hw : OrthonormalCond w) : OrthonormalCond (matrixAux_163 α γ t w) := by
  rw [OrthonormalCond, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ x l, (matrixAux_163 α γ t w x l).coeff 0 =
      (w x l).coeff 0 + if x = α then t.coeff 0 * (w γ l).coeff 0 else 0 := fun x l => by
    simp [matrixAux_163, matrixAux_83, WittVector.add_coeff_zero, apply_ite (fun x : WittField p => x.coeff 0),
      WittVector.mul_coeff_zero, eq_comm]
  have key := hw (g + Pi.single γ (g α * t.coeff 0)) (by
    rw [← hg]
    funext l
    simp only [row, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.single_apply,
      ite_mul, zero_mul]
    ring)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using key α
  intro x
  by_cases hx : x = γ
  · subst hx; simpa [hα] using key x
  · simpa [Pi.single_apply, hx] using key x
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEq_811 {A σ : Type} [Fintype σ] [DecidableEq σ] (w : Matrix σ A (WittField p)) (α γ : σ) (t : WittField p) :
    matrixAux_163 α γ t (1 : Matrix σ σ (WittField p)) * w = matrixAux_163 α γ t w := by
  ext x l
  simp [matrixAux_163, matrixAux_83, Matrix.mul_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply, ite_mul]
/-- 由lintegral_mono推出c.hom的上界。 -/
theorem actBound {K : Type} [Field K] [Infinite K] {Λ : BinFm.Frobenius K} {M N : FMS.{0} K} (φ : M.toSMS.Hom N.toSMS)
    (hφ : ∀ A : M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) (c : BinFm.monEnd Λ M) :
    (c.hom φ hφ).mat16 ≤ c.mat16 :=
  MeasureTheory.lintegral_mono fun a => BinFm.monEnd2.genSubmonoidEndLe φ hφ (c.step a)
/-- 取elimAux_94为v.elim 0 y。 -/
def elimAux_94 {X : Type} [Zero X] (y : ResGeo.PFC p → X) (v : OnePoint (ResGeo.PFC p)) : X := v.elim 0 y
/-- 清分母后证明基数的上界。 -/
theorem oneLeCard {M : FMS.{0} (ResGeo.PFC p)} (T : Finset (ResGeo.PFC p)) (hT : T.Nonempty)
    (y : ResGeo.PFC p → M.F) {r δ D : ℝ} (hr : 0 ≤ r) (hy : ∀ t ∈ T, radius (y t) = r)
    {c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) M} (hc : c.MatEnd) (torsionPoints : c.rHEqSupp ≤ D) (hn : radius c = r)
    (hcon : ∀ t ∈ T, r ^ 2 - δ ≤ BinFm.monEnd.intSubr (t : OnePoint (ResGeo.PFC p)) (y t) c) :
    dist c (((T.card : ℝ≥0)⁻¹) • ResGeo.sm34 p (T.map ⟨((↑) : ResGeo.PFC p → OnePoint (ResGeo.PFC p)),
      OnePoint.coe_injective⟩) (elimAux_94 y)) ^ 2 ≤ 2 * δ + 2 * D / T.card := by
  set N := T.map ⟨((↑) : ResGeo.PFC p → OnePoint (ResGeo.PFC p)), OnePoint.coe_injective⟩
  set h := ResGeo.sm34 p N (elimAux_94 y)
  have H := ResGeo.sm52 p N (elimAux_94 y)
  have hm : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hsum : ∀ ξ : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) M,
      BinFm.monEnd.TotalTop N (elimAux_94 y) ξ = ∑ t ∈ T, BinFm.monEnd.intSubr (t : OnePoint (ResGeo.PFC p)) (y t) ξ - ξ.rHEqSupp := fun ξ => by
    simp only [BinFm.monEnd.TotalTop, N, Finset.sum_map]
    rfl
  have low : T.card * (r ^ 2 - δ) - D ≤ cPair c h := by
    have le := H.le c hc
    rw [hsum] at le
    have s := Finset.sum_le_sum hcon
    rw [Finset.sum_const, nsmul_eq_mul] at s
    linarith
  have up : radius h ≤ T.card * r := by
    have e := H.eq
    rw [hsum] at e
    have powNeZero : ∀ t ∈ T, BinFm.monEnd.intSubr (t : OnePoint (ResGeo.PFC p)) (y t) h ≤ r * radius h := fun t ht => by
      have l := BinFm.monEnd.subLeDist h (t : OnePoint (ResGeo.PFC p)) (y t) 0
      rw [BinFm.monEnd.valEqZero29, show dist (y t) 0 = radius (y t) from rfl, hy t ht] at l
      linarith
    have s := Finset.sum_le_sum powNeZero
    rw [Finset.sum_const, nsmul_eq_mul] at s
    have uniformPoints_18 : 0 ≤ h.rHEqSupp := ENNReal.toReal_nonneg
    have n0 := valNN h
    nlinarith [mul_nonneg hm.le hr]
  set u := ((T.card : ℝ≥0)⁻¹) • h
  have nu : radius u ≤ r := by
    rw [val3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hm]
    exact up
  have valuationEqOne_8 : cPair c u = (T.card : ℝ)⁻¹ * cPair c h := by
    rw [matE, mat4, NNReal.coe_inv, NNReal.coe_natCast, matE]
  have hCardEqBy_91 : r ^ 2 - δ - D / T.card ≤ cPair c u := by
    rw [valuationEqOne_8, le_inv_mul_iff₀ hm]
    have : (T.card : ℝ) * (r ^ 2 - δ - D / T.card) = T.card * (r ^ 2 - δ) - D := by field_simp
    linarith
  rw [intIoi, hn]
  have := pow_le_pow_left₀ (valNN u) nu 2
  have two : 2 * D / T.card = 2 * (D / T.card) := by ring
  linarith
section Rule
variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmZModCarrier W n} {κ : ℝ}
/-- 要求所需的c存在。 -/
def SubmZModCond_31 (ξ : SubmZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (α γ : A) (j : Fin n)
    (F : Finset (ResGeo.PFC p)), α ≠ γ → LocU (fun ω α => Z α ω) →
    ∃ c, IsUnitRelativeInequalityAtCond ξ κ Z (1 : Matrix A A (WittField p)) α γ (arithAllDegreesForm_8 α γ j) F c
/-- 改写后证明radius恒等式。 -/
theorem amEqSupp (hR : BaseSubmZModBotData ζ ξ κ) {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n)) (Z' : A' → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p))
    (w' : Matrix σ A' (WittField p)) (a : σ × Fin n → ℝ≥0) (hZImpl : LocU (fun ω α => Z α ω)) (hZ' : LocU (fun ω α => Z' α ω))
    (hw : OrthonormalCond w) (hw' : OrthonormalCond w') : radius (ξ Z w a) = radius (ξ Z' w' a) := by
  have e := (hR.gram Z w a a hZImpl hw).trans (hR.gram Z' w' a a hZ' hw').symm
  rw [matEqPow, matEqPow] at e
  exact (pow_left_inj₀ (valNN _) (valNN _) two_ne_zero).1 e
omit [NeZero p] in
/-- 由lim推出距离的上界。 -/
theorem distBd35 (lim : PrimeSubfieldCond_2) {x y : W.M.F} {ε : ℝ} (hε : 0 ≤ ε) (h : PPM.SuccH x y ε) :
    dist x y ≤ ε :=
  (lim p W.M fun _ => x).2.2 x y ε W.mass hε h
/-- 由线性关系推出matrixAux_163恒等式。 -/
theorem wittVectorEq_108 (lim : PrimeSubfieldCond_2) (htrAux : SubmZModCond_4 ξ) (hasFDerivAtEq : SubmZModCond_31 ξ κ) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p)) {α γ : σ}
    (j : Fin n) (hαγ : α ≠ γ) (hZImpl : LocU (fun ω α => Z α ω)) (hw : OrthonormalCond w) (t : ResGeo.PFC p) (t' : WittField p)
    (ht : t'.coeff 0 = t) :
    ξ Z (matrixAux_163 α γ t' w) (arithAllDegreesForm_8 α γ j) =
      ξ Z (matrixAux_163 α γ (WittVector.teichmuller p t) w) (arithAllDegreesForm_8 α γ j) := by
  obtain ⟨E, hE, opTgt⟩ := htrAux (I := Bool) (τ := fun _ => σ) Z w
    (fun b => matrixAux_163 α γ (if b then t' else WittVector.teichmuller p t) 1) (fun _ => arithAllDegreesForm_8 α γ j) hZImpl hw
    (fun _ => matrixAux_409 hαγ _ matrixAux_136)
  obtain ⟨c, -, -, B, hB, fib⟩ := hasFDerivAtEq E α γ j {t} hαγ hE
  have htBCore : t ∉ B := Finset.disjoint_singleton_right.1 hB
  have statement_eq_proof_type : ξ E (matrixAux_163 α γ t' 1) (arithAllDegreesForm_8 α γ j) =
      ξ E (matrixAux_163 α γ (WittVector.teichmuller p t) 1) (arithAllDegreesForm_8 α γ j) :=
    (fib t htBCore t' ht).1.symm.trans (fib t htBCore _ (WittVector.teichmuller_coeff_zero p t)).1
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨Φ, -, hΦ, -, -, h⟩ := opTgt (ε / 2) (half_pos hε)
  have h₁ := distBd35 lim (half_pos hε).le (h true)
  have h₂ := distBd35 lim (half_pos hε).le (h false)
  simp only [ite_true, ite_false, Bool.false_eq_true, matrixEq_811, statement_eq_proof_type] at h₁ h₂
  linarith [dist_triangle_left (ξ Z (matrixAux_163 α γ t' w) (arithAllDegreesForm_8 α γ j))
    (ξ Z (matrixAux_163 α γ (WittVector.teichmuller p t) w) (arithAllDegreesForm_8 α γ j))
    (PPM.isHomA hΦ (ξ E (matrixAux_163 α γ (WittVector.teichmuller p t) 1) (arithAllDegreesForm_8 α γ j)))]
/-- 改写后证明所需的c存在。 -/
theorem tendstoE (lim : PrimeSubfieldCond_2) (htrAux : SubmZModCond_4 ξ) (hR : BaseSubmZModBotData ζ ξ κ) (hasFDerivAtEq : SubmZModCond_31 ξ κ)
    {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittField p)) {α γ : σ} (j : Fin n) (hαγ : α ≠ γ) (hZImpl : LocU (fun ω α => Z α ω)) (hw : OrthonormalCond w)
    (T : Finset (ResGeo.PFC p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M, c.MatEnd ∧
      c.rHEqSupp ≤ eNNRealLeMetric n κ (fun i => arithAllDegreesForm_8 α γ j (α, i)) - eNNRealLeMetric n κ (fun i => arithAllDegreesForm_8 α γ j (γ, i)) ∧
      radius c = radius (ξ Z w (arithAllDegreesForm_8 α γ j)) ∧ ∀ t ∈ T,
        dist (c.rHBd t) (ξ Z (matrixAux_163 α γ (WittVector.teichmuller p t) w) (arithAllDegreesForm_8 α γ j)) ≤ ε ∧
        radius (ξ Z w (arithAllDegreesForm_8 α γ j)) ^ 2 ≤ c.intSubr t (c.rHBd t) := by
  obtain ⟨E, hE, opTgt⟩ := htrAux (I := T) (τ := fun _ => σ) Z w
    (fun t => matrixAux_163 α γ (WittVector.teichmuller p t.1) 1) (fun _ => arithAllDegreesForm_8 α γ j) hZImpl hw
    (fun _ => matrixAux_409 hαγ _ matrixAux_136)
  obtain ⟨c, fin, dg, B, hB, fib⟩ := hasFDerivAtEq E α γ j T hαγ hE
  obtain ⟨Φ, -, hΦ, -, -, h⟩ := opTgt ε hε
  have matrixEqEval_2 : ∀ t ∉ B, c.rHBd t = ξ E (matrixAux_163 α γ (WittVector.teichmuller p t) 1) (arithAllDegreesForm_8 α γ j) ∧
      radius (ξ E 1 (arithAllDegreesForm_8 α γ j)) ^ 2 ≤
        c.intSubr t (ξ E (matrixAux_163 α γ (WittVector.teichmuller p t) 1) (arithAllDegreesForm_8 α γ j)) :=
    fun t ht => fib t ht _ (WittVector.teichmuller_coeff_zero p t)
  have hMvPolyEq_56 : radius (ξ E 1 (arithAllDegreesForm_8 α γ j)) = radius (ξ Z w (arithAllDegreesForm_8 α γ j)) :=
    amEqSupp hR E Z 1 w _ hE hZImpl matrixAux_136 hw
  have Dg := actBound Φ (hΦ Unit) c
  refine ⟨c.hom Φ (hΦ Unit), ne_top_of_le_ne_top fin Dg, (ENNReal.toReal_mono fin Dg).trans dg, ?_,
    fun t ht => ⟨?_, ?_⟩⟩
  · obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset B
    have iso : ∀ x : W.M.F, radius (FMS.mapF Φ (hΦ Unit) x) = radius x := fun x => by
      have d := (FMS.isoCone Φ (hΦ Unit)).dist_eq x 0
      rw [FMS.coneEqZero] at d
      exact d
    rw [← BinFm.monEnd.matMatEq _ (t₀ : OnePoint (ResGeo.PFC p)), BinFm.monEnd.app5, iso, (matrixEqEval_2 t₀ ht₀).1]
    exact amEqSupp hR E Z _ w _ hE hZImpl (matrixAux_409 hαγ _ matrixAux_136) hw
  · have d := distBd35 lim hε.le (h ⟨t, ht⟩)
    rw [BinFm.monEnd.app5, (matrixEqEval_2 t (Finset.disjoint_right.1 hB ht)).1]
    simpa only [matrixEq_811] using d
  · rw [BinFm.monEnd.app5, BinFm.monEnd.monotoneZeroLeOneEq, ← hMvPolyEq_56]
    have f := matrixEqEval_2 t (Finset.disjoint_right.1 hB ht)
    rw [f.1]
    exact f.2
/-- 化简后证明Tendsto。 -/
theorem tendstoGtAtTop_73 (C : ℝ) : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat C)
  simpa only [Nat.cast_add, Nat.cast_one] using h
/-- 由线性关系推出所需的c存在。 -/
theorem admEqRange (lim : PrimeSubfieldCond_2) (htrAux : SubmZModCond_4 ξ) (hR : BaseSubmZModBotData ζ ξ κ) (hasFDerivAtEq : SubmZModCond_31 ξ κ)
    {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittField p)) {α γ : σ} (j : Fin n) (F : Finset (ResGeo.PFC p)) (hαγ : α ≠ γ)
    (hZImpl : LocU (fun ω α => Z α ω)) (hw : OrthonormalCond w) : ∃ c, IsUnitRelativeInequalityAtCond ξ κ Z w α γ (arithAllDegreesForm_8 α γ j) F c := by
  have := countableAux_15 (p := p)
  have : Denumerable (ResGeo.PFC p) := (nonempty_denumerable _).some
  have := L2F.completeSpace (L := BinFm.monEnd2 (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M)
  set q : ℕ ≃ ResGeo.PFC p := (Denumerable.eqv (ResGeo.PFC p)).symm
  set e := arithAllDegreesForm_8 α γ j
  set D := eNNRealLeMetric n κ (fun i => e (α, i)) - eNNRealLeMetric n κ (fun i => e (γ, i))
  set r := radius (ξ Z w e)
  set z : ResGeo.PFC p → W.M.F := fun t => ξ Z (matrixAux_163 α γ (WittVector.teichmuller p t) w) e
  set T : ℕ → Finset (ResGeo.PFC p) := fun k => (Finset.range (k + 1)).map q.toEmbedding
  have hr : 0 ≤ r := valNN _
  have hz : ∀ t, radius (z t) = r := fun t => amEqSupp hR Z Z _ w e hZImpl hZImpl (matrixAux_409 hαγ _ hw) hw
  have yMemT : ∀ t k, q.symm t ≤ k → t ∈ T k := fun t k h =>
    Finset.mem_map.2 ⟨q.symm t, Finset.mem_range.2 (by omega), q.apply_symm_apply t⟩
  choose c fin dg norm opTgt using fun k : ℕ =>
    tendstoE lim htrAux hR hasFDerivAtEq Z w j hαγ hZImpl hw (T k) (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  have con : ∀ k, ∀ t ∈ T k, r ^ 2 - r / ((k : ℝ) + 1) ≤ (c k).intSubr t (z t) := fun k t ht => by
    have l := BinFm.monEnd.subLeDist (c k) (t : OnePoint (ResGeo.PFC p)) ((c k).rHBd t) (z t)
    have d := mul_le_mul_of_nonneg_right (opTgt k t ht).1 (valNN (c k))
    rw [norm k] at d l
    have : 1 / ((k : ℝ) + 1) * r = r / ((k : ℝ) + 1) := by ring
    linarith [(opTgt k t ht).2]
  have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans (dg 0)
  have rangeBd2 : CauchySeq c := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * √((2 * r + 2 * D) / ((N : ℝ) + 1))) (fun k l N hk hl => ?_) ?_
    · have card : ((T N).card : ℝ) = (N : ℝ) + 1 := by simp [T]
      have bound : ∀ m, N ≤ m → dist (c m) (((T N).card : ℝ≥0)⁻¹ • ResGeo.sm34 p ((T N).map
          ⟨((↑) : ResGeo.PFC p → OnePoint (ResGeo.PFC p)), OnePoint.coe_injective⟩) (elimAux_94 z)) ≤
            √((2 * r + 2 * D) / ((N : ℝ) + 1)) := fun m hm => by
        refine Real.le_sqrt_of_sq_le ?_
        have le := oneLeCard (T N) ⟨q 0, yMemT _ N (by simp)⟩ z hr (fun t _ => hz t) (fin m) (dg m) (norm m)
          (δ := r / ((N : ℝ) + 1)) fun t ht => by
            have mono : r / ((m : ℝ) + 1) ≤ r / ((N : ℝ) + 1) :=
              div_le_div_of_nonneg_left hr (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
            have sub : T N ⊆ T m := Finset.map_subset_map.2 fun x hx => by
              simp only [Finset.mem_range] at hx ⊢; omega
            linarith [con m t (sub ht)]
        rw [card] at le
        have : 2 * (r / ((N : ℝ) + 1)) + 2 * D / ((N : ℝ) + 1) = (2 * r + 2 * D) / ((N : ℝ) + 1) := by ring
        linarith
      linarith [dist_triangle_right (c k) (c l) (((T N).card : ℝ≥0)⁻¹ • ResGeo.sm34 p ((T N).map
          ⟨((↑) : ResGeo.PFC p → OnePoint (ResGeo.PFC p)), OnePoint.coe_injective⟩) (elimAux_94 z)), bound k hk,
        bound l hl]
    · have h := ((Real.continuous_sqrt.tendsto 0).comp (tendstoGtAtTop_73 (2 * r + 2 * D))).const_mul 2
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using h
  obtain ⟨c', lim'⟩ := cauchySeq_tendsto_of_complete rangeBd2
  have Dg : c'.mat16 ≤ ENNReal.ofReal D := by
    refine (BinFm.monEnd.matLeLiminf c' c lim').trans (Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_))
    rw [← ENNReal.ofReal_toReal (fin k)]
    exact ENNReal.ofReal_le_ofReal (dg k)
  have powLeAck : c'.MatEnd := ne_top_of_le_ne_top ENNReal.ofReal_ne_top Dg
  have hTendstoIffDistTendstoZeroEq := tendsto_iff_dist_tendsto_zero.1 lim'
  have hTendstoEq_13 : ∀ s : OnePoint (ResGeo.PFC p), Tendsto (fun k => (c k).rHBd s) atTop (𝓝 (c'.rHBd s)) := fun s =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => BinFm.monEnd.distBd21 _ _ s) hTendstoIffDistTendstoZeroEq)
  have hSubfield : ∀ t : ResGeo.PFC p, c'.rHBd t = z t := fun t => by
    refine dist_le_zero.1 (le_of_tendsto_of_tendsto ((hTendstoEq_13 t).dist tendsto_const_nhds) (tendstoGtAtTop_73 1)
      (eventually_atTop.2 ⟨q.symm t, fun k hk => (opTgt k t (yMemT t k hk)).1⟩))
  have hPowEq_266 : ∀ t : ResGeo.PFC p, r ^ 2 ≤ c'.intSubr t (z t) := fun t => by
    have addBound_87 : Tendsto (fun k : ℕ => r ^ 2 - r / ((k : ℝ) + 1) - r * dist (c k) c') atTop (𝓝 (r ^ 2 - 0 - r * 0)) :=
      (tendsto_const_nhds.sub (tendstoGtAtTop_73 r)).sub (hTendstoIffDistTendstoZeroEq.const_mul r)
    rw [sub_zero, mul_zero, sub_zero] at addBound_87
    refine le_of_tendsto addBound_87 (eventually_atTop.2 ⟨q.symm t, fun k hk => ?_⟩)
    have l := BinFm.monEnd.subLeDist5 (c k) c' (t : OnePoint (ResGeo.PFC p)) (z t)
    rw [hz] at l
    linarith [con k t (yMemT t k hk)]
  refine ⟨c', powLeAck, ENNReal.toReal_le_of_le_ofReal hD Dg, ∅, Finset.disjoint_empty_left F, fun t _ t' ht => ?_⟩
  rw [wittVectorEq_108 lim htrAux hasFDerivAtEq Z w j hαγ hZImpl hw t t' ht]
  exact ⟨hSubfield t, hPowEq_266 t⟩
end Rule
end SubmZModCond_24
/-- 由lim推出SubmZModCond_24。 -/
theorem limAux_2 : SubmZModCond_24 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ _ htrAux hR hasFDerivAtEq A σ _ _ _ _ Z w α γ j F hαγ hZImpl hw
  exact SubmZModCond_24.admEqRange lim htrAux hR hasFDerivAtEq Z w j F hαγ hZImpl hw
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end

/- P.M62413 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
open ArithAllDegreesFormCond_56 in
/-- 分情形证明该结论。 -/
theorem limLevels : ArithAllDegreesFormCond_58 := by
  intro lim mvPIffEval levels faceAux p _ _ W _ D S U lam m hU hI ok o ho ξ finIdx ι Za c t hξ hAevalIffEval hred
      hoff hunif
  by_cases hc : o + 1 ≤ c ∨ t = 0
  · refine mvPIffEval p W D S U lam m hU hI ok o ho ξ finIdx hξ hAevalIffEval _ _ hunif (matrixFinrank_2 _) fun k => ?_
    cases k
    · exact ⟨1, by simp [matrixFinrank]⟩
    · refine ⟨0, ?_⟩
      simp only [matrixFinrank, Matrix.of_apply, ite_true, Int.cast_zero, sub_zero]
      rcases hc with hc | hc
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hc) _
      · simp [hc]
  push Not at hc
  obtain ⟨hc, ht⟩ := hc
  have hcoAux : c ≤ o := Nat.lt_succ_iff.1 hc
  set u : (PFC p)ˣ := Units.mk0 t ht
  set X := isHomE ι (bVec 1 : VecPow p m)
  set V := submZMod_20 Za X 0 with hV
  set V' : Bool → MSS → ZMod (p ^ (o + 1)) := fun b ω => ResGeo.lowDigits p (o + 1) (V b ω) with hV'
  set e : Unit × Fin (m + 1) → ℝ≥0 := Pi.single ((), ⟨o, ho⟩) 1
  set e' : Unit × Fin (o + 1) → ℝ≥0 := Pi.single ((), Fin.last o) 1 with heAux
  set finsuppStrictBd : Matrix Unit Bool (WittField p) := matrixFinrank ((p : WittField p) ^ c) with hw0
  have hHunifEq : LocU fun ω b => V' b ω := polyIdGt hunif (k := fun _ => o + 1) fun _ => by omega
  obtain ⟨⟨N, hN, hNu, hNdCore⟩, N', hN', hMulEqDivMulLeSelf, lamHunif_5⟩ :=
    levels p W D S U lam m hU hI ok o ho ξ finIdx ι Za hξ hAevalIffEval hred hoff hunif
  obtain ⟨C, hC⟩ := faceAux p W D S U lam m hU hI ok o ho ι c u Za N N' hcoAux hred hunif hNu hNdCore
      hMulEqDivMulLeSelf lamHunif_5
  have hint : finIdx V' finsuppStrictBd e' = ξ V finsuppStrictBd e :=
    mvPIffEval p W D S U lam m hU hI ok o ho ξ finIdx hξ hAevalIffEval V finsuppStrictBd hunif (matrixFinrank_2 _) fun k => by
      cases k
      · exact ⟨1, by simp [hw0, matrixFinrank]⟩
      · exact ⟨(p : ℤ) ^ c, by simp [hw0, matrixFinrank]⟩
  have hy : finIdx V' finsuppStrictBd e' = S.G (gam U) (o + 1) (o + 1)
      (fun ω => ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)) := by
    set L : Bool → ℤ := fun b => if b then (p : ℤ) ^ c else 1 with hL
    have hL1Aux : L false = 1 := rfl
    have mulLeAdd : (Matrix.of fun (_ : Unit) β => ((L β : ℤ) : WittField p)) = finsuppStrictBd := by
      ext _ b
      cases b <;> simp [hL, hw0, matrixFinrank]
    have hY := RuleZeroHom.zModGt_12 hHunifEq L hL1Aux
    rw [← mulLeAdd, RuleZeroHom.matrixEqZMod hAevalIffEval.2 hHunifEq L hL1Aux, heAux, S.finsupp3 ok.pf hY,
        Fin.val_last]
    congr 1
    funext ω
    have hle : o + 1 ≤ m + 1 := by omega
    simp only [Fintype.sum_bool, hL, hV', hV, submZMod_20, ite_true, Bool.false_eq_true, ite_false,
        zero_mul, add_zero,
      Int.cast_one, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [ResGeo.polyId2L hle, ResGeo.polyIdL hle, ResGeo.polyEqMod hle (_ ^ c), map_pow,
        map_natCast]
    ring
  have htu : ((u : (PFC p)ˣ) : PFC p) = t := rfl
  have hx : AtTopCond_2 p (fun D => sgSub (N.tor p D (adjoinRoot D u)) • S.G (gam U) (o + 1) (o + 1)
      (fun ω => ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (ξ V (matrixFinrank ((p : WittField p) ^ c * WittVector.teichmuller p t)) e) := by
    have h : AtTopCond_2 p (fun D => sgSub (N.tor p D (adjoinRoot D u)) • ξ V finsuppStrictBd e)
        (ξ V (matrixAux_90 true u finsuppStrictBd) e) :=
      hN.2 finsuppStrictBd e u (matrixFinrank_2 _)
    have hscAux : matrixAux_90 true u finsuppStrictBd = matrixFinrank ((p : WittField p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b <;> simp [matrixAux_90, hw0, matrixFinrank, htu, mul_comm]
    rw [hscAux, ← hint, hy] at h
    exact h
  have hx' : AtTopCond_2 p (fun D => sgSub (N'.tor p D (adjoinRoot D u⁻¹)) • S.G (gam U)
      (o + 1) (o + 1)
      (fun ω => ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (finIdx V' (matrixFinrank ((p : WittField p) ^ c * WittVector.teichmuller p t)) e') := by
    have h : AtTopCond_2 p (fun D => sgSub (N'.tor p D (adjoinRoot D u⁻¹)) • finIdx V' finsuppStrictBd e')
        (finIdx V' (matrixAux_90 false u⁻¹ finsuppStrictBd) e') :=
      hN'.2 finsuppStrictBd e' u⁻¹ (matrixFinrank_2 _)
    have hfr : OrthonormalCond (matrixAux_90 false u⁻¹ finsuppStrictBd) := by
      refine linearIndependent_unique_iff.2 fun h0 => ?_
      have := congrFun h0 false
      simp [matrixAux_90, hw0, matrixFinrank, htu, ht] at this
    have hunit : finIdx V' (Matrix.of fun α l =>
        WittVector.teichmuller p t * matrixAux_90 false u⁻¹ finsuppStrictBd α l) e' =
        finIdx V' (matrixAux_90 false u⁻¹ finsuppStrictBd) e' := hAevalIffEval.2.unit V' (matrixAux_90 false u⁻¹ finsuppStrictBd) e'
            (fun _ => WittVector.teichmuller p t) hHunifEq hfr
      fun _ => (Ne.isUnit ht).map (WittVector.teichmuller p)
    have mulLeAdd : (Matrix.of fun α l => WittVector.teichmuller p t * matrixAux_90 false u⁻¹ finsuppStrictBd α l) =
        matrixFinrank ((p : WittField p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b
      · simp [matrixAux_90, hw0, matrixFinrank, htu, ← map_mul, mul_inv_cancel₀ ht]
      · simp [matrixAux_90, hw0, matrixFinrank, mul_comm]
    rw [← hunit, mulLeAdd, hy] at h
    exact h
  exact RuleZeroHom.yEq_6 lim hx' hx ⟨C, hC⟩
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 要求ZModTorCond。 -/
def PrimeNeZeroCond_66 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n)
      (ξ : SubmZModCarrier W n) (κ : ℝ)
    (Z X : MSS → ZMod (p ^ n)) (L : ZMod (p ^ n) → MatMod W.M), BaseSubmZModBotData ζ ξ κ → BaseSubmZModRuleData ζ ξ →
    LocU (fun ω b => submZMod_20 Z X 0 b ω) → (∀ z, MatrixSubfieldCond ζ ξ (submZMod_20 Z X z) false (L z)) →
    ZModTorCond ξ (submZMod_20 Z X 0) L
/-- 要求该结论。 -/
def PrimeNeZeroCond_64 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmZModCarrier W n)
    (V : Bool → MSS → ZMod (p ^ n)) (L : ZMod (p ^ n) → MatMod W.M), p ≠ 2 → BaseSubmZModRuleData ζ ξ →
    LocU (fun ω b => V b ω) → ZModTorCond ξ V L → ZModMatrixFinrankCond ξ V L
/-- 要求所需的c存在。 -/
def PrimeNeZeroCond_60 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (m : ℕ) (ζ : BotCases W (m + 1))
      (ξ : SubmZModCarrier W (m + 1))
    (V : Bool → MSS → ZMod (p ^ (m + 1))) (L : ZMod (p ^ (m + 1)) → MatMod W.M), BaseSubmZModRuleData ζ ξ →
    LocU (fun ω b => V b ω) → ZModMatrixFinrankCond ξ V L → ∀ (z y : WittField p) (a : Unit × Fin (m + 1) → ℝ≥0),
      ∃ c : ℝ, ∀ᶠ D in atTop, ∀ x : WittField p, (WittVector.frobenius)^[D + m] x = z →
        SuccH (sgSub (ofFnUnits L D x) • ξ V (matrixFinrank y) a) (ξ V (matrixFinrank (y + z)) a) (c / (p : ℝ) ^ D)
/-- 要求LocU等条件同时成立。 -/
def LamSubfieldCond_2 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : SubmZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p))
      (X : SFModules o Ω (wtInner p (gam U) (gam U)))
    (φ : Ω.toSMS.Hom W.M.toSMS) (hφ : FMS.SubAppH φ), LamGamCond S U lam o ξ →
    (∀ N, ModulesH N → FMS.mapF φ (hφ Unit) (X.ζ N) = S.wittLow (gam U) lam ι N) →
    LocU (fun ω b => submZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0 b ω) ∧
    ∀ z, MatrixSubfieldCond (S.gramEqDet (gam U) (o + 1)) ξ
        (submZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) z) false
      ((X.finsuppEqAdd z).map hφ)
/-- 要求X.finsuppEqAdd恒等式。 -/
def LamSubfieldCond_3 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : SubmZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p))
      (X : SFModules o Ω (wtInner p (gam U) (gam U)))
    (φ : Ω.toSMS.Hom W.M.toSMS) (hφ : FMS.SubAppH φ), LamGamCond S U lam o ξ →
    (∀ N, ModulesH N → FMS.mapF φ (hφ Unit) (X.ζ N) = S.wittLow (gam U) lam ι N) →
    ((X.finsuppEqAdd 0).map hφ).up =
      ξ (submZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0) (matrixFinrank 0)
          (Pi.single ((), Fin.last o) 1)
/-- 要求SubmZModCond_8。 -/
def LamGamCond_5 : Prop := PrimeNeZeroCond_3 fun {p} _ _ _ _ S U lam m =>
  (∀ o, ∃ finIdx, LamGamCond S U lam o finIdx) → (LamSubmCond_2 S U lam m fun _ => True) →
      GamLamCond S U lam →
    ∀ ξ, LamGamCond S U lam m ξ → SubmZModCond_8 (S.gramEqDet (gam U) (m + 1)) ξ (wtInner p (gam U) (gam U))
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 由整数约束推出PrimeNeZeroCond_3。 -/
theorem lamGt_19 (faceAux : PrimeNeZeroCond_66) (zMod_57 : PrimeNeZeroCond_64)
    (product : PrimeNeZeroCond_60) (levels : LamSubfieldCond_2) (base : LamSubfieldCond_3) :
    PrimeNeZeroCond_3 fun S U lam _ => GamLamCond S U lam := by
  intro p _ _ W _ Dg S U lam _ hU hI ok o ξ ι Ω X φ hφ hξ e z
  have odd : p ≠ 2 := by have := S.seven_le; omega
  obtain ⟨valE2, subMemL⟩ := levels p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e
  have T := faceAux p W (o + 1) _ ξ _ (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o))
      (fun y => (X.finsuppEqAdd y).map hφ)
    hξ.2 hξ.1.1 valE2 subMemL
  have subfieldAux_2 := zMod_57 p W (o + 1) _ ξ _ _ odd hξ.1.1 valE2 T
  obtain ⟨c, hc⟩ := product p W o _ ξ _ _ hξ.1.1 valE2 subfieldAux_2 z 0 (Pi.single ((), Fin.last o) 1)
  refine ⟨c, hc.mono fun M hM x hx => ?_⟩
  rw [base p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e]
  simpa using hM x hx
/-- 由Dg推出LamGamCond_2。 -/
theorem lamFull_3 (faceAux : PrimeNeZeroCond_66) (zMod_57 : PrimeNeZeroCond_64)
    (product : PrimeNeZeroCond_60) (levels : LamSubfieldCond_2) (base : LamSubfieldCond_3)
    (ackGt_2 : LamGamCond_5) :
    LamGamCond_2 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ξ hξ
  exact ackGt_2 p W Dg S U lam m hU hI ok full agree
    (lamGt_19 faceAux zMod_57 product levels base p W Dg S U lam m hU hI ok) ξ hξ
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace PrimeNeZeroCond_66
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}
/-- 按条件分段定义matrixAux_259。 -/
def matrixAux_259 (r : ℤ) : Matrix Bool Bool ℤ :=
  Matrix.of fun α β => if α then (if β then 1 else 0) else (if β then r else 1)
omit [Fact p.Prime] in
/-- 逐点验证submZMod_20恒等式。 -/
theorem submZModEqMatrix_2 (Z X : MSS → ZMod (p ^ n)) (z : ZMod (p ^ n)) :
    submZMod_20 Z X z = fun α ω => ∑ β, ((matrixAux_259 (z.val : ℤ) α β : ℤ) : ZMod (p ^ n)) * submZMod_20 Z
        X 0 β ω := by
  funext α ω
  cases α <;> simp [submZMod_20, matrixAux_259]
  ring
omit [Fact p.Prime] in
/-- 改写后证明LocU。 -/
theorem submZModGt_6 {Z X : MSS → ZMod (p ^ n)} (h : LocU fun ω b => submZMod_20 Z X 0 b ω)
    (z : ZMod (p ^ n)) :
    LocU fun ω b => submZMod_20 Z X z b ω :=
  h.surjRightInverse fun ω ω' => by
    simp only [funext_iff, Bool.forall_bool, submZMod_20, zero_mul, add_zero, Bool.false_eq_true,
        ite_false, ite_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2] at h1; exact add_right_cancel h1, h2⟩
omit [NeZero p] in
/-- 化简后证明OrthonormalCond。 -/
theorem coeffBasisFun {w : Matrix Unit Bool (WittField p)} (h : (w () false).coeff 0 ≠ 0) :
    OrthonormalCond w := by
  refine linearIndependent_unique_iff.2 fun h0 => h ?_
  simpa using congrFun h0 false
omit [NeZero p] in
/-- 化简后证明OrthonormalCond。 -/
theorem matrixFinrank_2 (y : WittField p) : OrthonormalCond (matrixFinrank y) :=
  coeffBasisFun (by simp [matrixFinrank])
omit [NeZero p] in
/-- 用外延性验证秩恒等式。 -/
theorem matrixFinrankEq_3 (r : ℤ) (s : WittField p) :
    matrixFinrank s * (matrixAux_259 r).map (Int.cast : ℤ → WittField p) = matrixFinrank ((r : WittField p) + s) := by
  refine Matrix.ext fun α β => ?_
  cases β <;> simp [Matrix.mul_apply, matrixFinrank, matrixAux_259]
  ring
end PrimeNeZeroCond_66
open PrimeNeZeroCond_66 in
/-- 用外延性验证PrimeNeZeroCond_66。 -/
theorem pullSubmZMod : PrimeNeZeroCond_66 := by
  intro p _ _ W n ζ ξ κ Z X L hF _ hU hL z t y a
  have mvPolyEval_44 := submZModGt_6 hU z
  have pull : ∀ s, ξ (submZMod_20 Z X z) (matrixFinrank s) a =
      ξ (submZMod_20 Z X 0) (matrixFinrank ((z.val : WittField p) + s)) a := by
    intro s
    have e := hF.pull (submZMod_20 Z X 0) (matrixAux_259 (z.val : ℤ)) (matrixFinrank s) a hU
      (by rw [submZModEqMatrix_2 Z X z] at mvPolyEval_44; exact mvPolyEval_44) (matrixFinrank_2 s)
    rw [← submZModEqMatrix_2, matrixFinrankEq_3] at e
    simpa using e
  have hframe : OrthonormalCond (matrixAux_90 false t (matrixFinrank (y - (z.val : WittField p)))) :=
    coeffBasisFun (by simp [matrixAux_90, matrixFinrank])
  have e1 : ξ (submZMod_20 Z X 0) (matrixFinrank y) a =
      ξ (submZMod_20 Z X z) (matrixFinrank (y - (z.val : WittField p))) a := by
    rw [pull, add_sub_cancel]
  have e2 : ξ (submZMod_20 Z X 0) (matrixFinrank ((z.val : WittField p) + WittVector.teichmuller p
      ((t⁻¹ : (PFC p)ˣ) : PFC p) *
      (y - (z.val : WittField p)))) a = ξ (submZMod_20 Z X z)
          (matrixAux_90 false t (matrixFinrank (y - (z.val : WittField p)))) a := by
    rw [← pull, ← hF.unit (submZMod_20 Z X z) _ a
        (fun _ => WittVector.teichmuller p ((t⁻¹ : (PFC p)ˣ) : PFC p)) mvPolyEval_44 hframe
      fun _ => (Units.isUnit _).map (WittVector.teichmuller p)]
    congr 1
    ext α β
    cases β
    · simp [matrixAux_90, matrixFinrank, ← mul_assoc, ← map_mul]
    · simp [matrixAux_90, matrixFinrank]
  have h := (hL z).2 _ a t (matrixFinrank_2 (y - (z.val : WittField p)))
  beta_reduce at h ⊢
  rw [← e1, ← e2] at h
  exact h
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC ResGG)
namespace PrimeNeZeroCond_64
/-- 沿滤子验证AtTopCond_2。 -/
theorem hcFilterUpwardsGt {p : ℕ} {L : Type} [CRL L] {e f : ℕ → sg17 L} {x : ℕ → L2F L}
    {y z : L2F L}
    (h : AtTopCond_2 p (fun D => e D • x D) y) (h' : AtTopCond_2 p (fun D => f D • y) z) :
    AtTopCond_2 p (fun D => f D • e D • x D) z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD'
  exact add_div c c' _ ▸ (hD.smul (f D)).trans hD'
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明teichmuller恒等式。 -/
theorem wittVec42 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : PFC p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : PFC p) * WittVector.teichmuller p (-1 : PFC p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  refine (mul_self_eq_one_iff.1 sq).resolve_left fun h => ?_
  have h0 := congrArg (fun x : WittField p => x.coeff 0) h
  simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
  have two : ((2 : ℕ) : PFC p) = 0 := by push_cast; linear_combination -h0
  have dvd : p ∣ 2 := (CharP.cast_eq_zero_iff (PFC p) p 2).1 two
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 dvd)
/-- 用外延性验证adjoinRoot恒等式。 -/
theorem adjoinRootEq_3 (D : ℕ) : adjoinRoot D (-1 : (PFC p)ˣ) = -1 :=
  Units.ext (by simp [adjoinRoot])
variable {W : ResGG p} {n : ℕ}
/-- 用外延性验证sgSub恒等式。 -/
theorem torEqTor (L : ZMod (p ^ n) → MatMod W.M) (D : ℕ) (w : ZMod (p ^ n)) (u : (PFC p)ˣ) :
    sgSub (torUnits L D w (subfieldAux_7 D (u : PFC p))) =
      sgSub ((L 0).tor p D (adjoinRoot D u⁻¹)) * sgSub ((L (w * 2⁻¹)).tor p D (adjoinRoot D (-1))) *
        sgSub ((L 0).tor p D (adjoinRoot D (-1))) * sgSub ((L 0).tor p D (adjoinRoot D u)) := by
  have h : subfieldAux_7 D (u : PFC p) ≠ 0 := (adjoinRoot D u).ne_zero
  have hu : Units.mk0 (subfieldAux_7 D (u : PFC p)) h = adjoinRoot D u := Units.ext rfl
  have hi : adjoinRoot D u⁻¹ = (adjoinRoot D u)⁻¹ := map_inv (Units.map _) u
  unfold torUnits
  simp only [h, ↓reduceDIte]
  rw [hu, torZMod, hi, adjoinRootEq_3]
  simp only [map_mul, map_inv, mul_assoc]
end PrimeNeZeroCond_64
open PrimeNeZeroCond_64 in
/-- 分情形证明PrimeNeZeroCond_64。 -/
theorem hruleOfForall : PrimeNeZeroCond_64 := by
  intro p _ _ W n ζ ξ V L hp hrule hU hT w t y a
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, .of_forall fun D => ?_⟩
    have root : subfieldAux_7 D (0 : PFC p) = 0 := map_zero _
    beta_reduce
    simp only [root, torEqOne, map_one, one_smul, zero_div, WittVector.teichmuller_zero, zero_mul,
        (add_zero)]
    exact SuccH.reflA _ le_rfl
  · set u := Units.mk0 t ht
    have step := hcFilterUpwardsGt (hcFilterUpwardsGt
        (hcFilterUpwardsGt (hT 0 u y a) (hT 0 (-1) _ a))
      (hT (w * 2⁻¹) (-1) _ a)) (hT 0 u⁻¹ _ a)
    convert step using 1
    · funext D
      rw [show t = (u : PFC p) from rfl, torEqTor, mul_smul, mul_smul, mul_smul]
    · have hframe : OrthonormalCond (matrixFinrank (y + WittVector.teichmuller p t * (w.val : WittField p))) := by
        refine linearIndependent_unique_iff.2 fun h => ?_
        have h1 := congrFun h false
        simp [matrixFinrank] at h1
      refine hrule.congr V _ _ a hU hframe fun _ l => ?_
      cases l
      · simp [matrixFinrank]
      · simp only [matrixFinrank, Matrix.of_apply, ite_true, ZMod.val_zero, Nat.cast_zero, sub_zero,
            zero_add, inv_inv,
          Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, inv_neg, inv_one,
              wittVec42 hp]
        rw [show (u : PFC p) = t from rfl]
        have hTT : WittVector.teichmuller p t * WittVector.teichmuller p t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one]
        have hw : (p : WittField p) ^ n ∣ (w.val : WittField p) - 2 * ((w * 2⁻¹).val : WittField p) := by
          have hcop : Nat.Coprime 2 (p ^ n) :=
            ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp)).pow_right n
          have h2 : (2 : ZMod (p ^ n)) * 2⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hcop
          have hz : (((w.val : ℤ) - 2 * ((w * 2⁻¹).val : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by
            push_cast
            simp only [ZMod.natCast_val, ZMod.cast_id', id]
            rw [mul_left_comm, h2, mul_one, sub_self]
          have hd := map_dvd (Int.castRingHom (WittField p))
              ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
          rw [Int.coe_castRingHom] at hd
          push_cast at hd
          exact hd
        convert hw.mul_left (WittVector.teichmuller p t) using 1
        linear_combination (-y) * hTT
end Arithmetic.AllDegreesForm.FibreTransport
end
end
end

/- P.M81718 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC)
namespace PrimeNeZeroCond_60
variable {p : ℕ} [Fact p.Prime]
/-- 用归纳法证明幂恒等式。 -/
theorem frobeniusEquivEqS (j : ℕ) (s : PFC p) :
    (frobeniusEquiv (PFC p) p).symm^[j] (s ^ p ^ j) = s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, ih, ← frobenius_def,
        frobeniusEquiv_symm_apply_frobenius]
/-- 用归纳法证明系数恒等式。 -/
theorem wittEqCoeff13 (k j : ℕ) (x : WittField p) :
    ((WittVector.frobenius : WittField p →+* WittField p)^[k] x).coeff j = x.coeff j ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   ← pow_succ]
/-- 由整数约束推出系数恒等式。 -/
theorem frobeniusEquivEqCoeff {m D j : ℕ} (hj : j ≤ m) {x z : WittField p}
    (hx : (WittVector.frobenius : WittField p →+* WittField p)^[D + m] x = z) :
    subfieldAux_7 D ((frobeniusEquiv (PFC p) p).symm^[j] (z.coeff j)) = x.coeff j ^ p ^ (m - j) := by
  rw [subfieldAux_7, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hx,
    wittEqCoeff13, ← pow_mul, ← pow_add,
    show D + m = m - j + D + j by omega, pow_add, pow_mul, frobeniusEquivEqS]
/-- 改写后证明幂恒等式。 -/
theorem zModEqPow_10 {n j : ℕ} (hj : j < n) : (((p : ZMod (p ^ n)) ^ j).val : WittField p) =
    (p : WittField p) ^ j := by
  rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt
      (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hj),
    Nat.cast_pow]
/-- 化简后证明OrthonormalCond。 -/
theorem matrixFinrank_2 [NeZero p] (y : WittField p) : OrthonormalCond (matrixFinrank y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h0 := congrFun h false
  simp [matrixFinrank] at h0
variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ξ : SubmZModCarrier W n}
  {V : Bool → MSS → ZMod (p ^ n)}
  {L : ZMod (p ^ n) → MatMod W.M}
/-- 用归纳法证明所需的c存在。 -/
theorem atTopGtProd (hU : ZModMatrixFinrankCond ξ V L) (a : Unit × Fin n → ℝ≥0)
    (l : List (ZMod (p ^ n) × PFC p)) (y : WittField p) :
    ∃ c : ℝ, ∀ᶠ D in atTop, SuccH (sgSub (l.map fun q => torUnits L D q.1 (subfieldAux_7 D q.2)).prod • ξ V
        (matrixFinrank y) a)
      (ξ V (matrixFinrank (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : WittField p)).sum)) a)
          (c / (p : ℝ) ^ D) := by
  induction l generalizing y with
  | nil => exact ⟨0, .of_forall fun D => by simpa using SuccH.reflA _ le_rfl⟩
  | cons q l ih =>
    obtain ⟨c₁, h₁⟩ := ih y
    obtain ⟨c₂, h₂⟩ := hU q.1 q.2 (y + (l.map fun q =>
        WittVector.teichmuller p q.2 * (q.1.val : WittField p)).sum) a
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h₁, h₂] with D hPowBd73 hPowBd75
    rw [List.map_cons, List.prod_cons, map_mul, mul_smul, List.map_cons, List.sum_cons, add_div,
      show ∀ u v : WittField p, y + (u + v) = y + v + u from fun u v => by ring]
    exact (hPowBd73.smul _).trans hPowBd75
end PrimeNeZeroCond_60
open PrimeNeZeroCond_60 in
/-- 逐点验证PrimeNeZeroCond_60。 -/
theorem subfieldFrobeniusEquiv : PrimeNeZeroCond_60 := by
  intro p _ _ W m ζ ξ V L hT hV hU z y a
  set t : ℕ → PFC p := fun j => (frobeniusEquiv (PFC p) p).symm^[j] (z.coeff j) with ht
  obtain ⟨c, hc⟩ := atTopGtProd hU a (List.ofFn fun j : Fin (m + 1) =>
      ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)) y
  have sum_eq : ((List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)).map
      fun q => WittVector.teichmuller p q.2 * (q.1.val : WittField p)).sum =
      ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : WittField p) ^ i := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    rw [Finset.sum_congr rfl fun (j : Fin (m + 1)) _ => by rw [zModEqPow_10 j.2],
      Fin.sum_univ_eq_sum_range (fun i => WittVector.teichmuller p (t i) * (p : WittField p) ^ i)]
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  have sumEqMatrix_2 : ξ V (matrixFinrank (y + z)) a =
      ξ V (matrixFinrank (y + ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : WittField p) ^ i)) a := by
    refine hT.congr V _ _ a hV (matrixFinrank_2 _) fun _ b => ?_
    cases b
    · simp [matrixFinrank]
    · simpa [matrixFinrank, ht] using WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff z m
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  rw [sumEqMatrix_2, ← sum_eq]
  convert hD using 3
  rw [ofFnUnits, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, ht, frobeniusEquivEqCoeff (Nat.lt_succ_iff.1 j.2) hx,
      Nat.add_sub_cancel]
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
variable {p o : ℕ}
/-- 逐点验证LocU。 -/
private theorem submZModGt_6 [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    LocU (fun ω b => submZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0 b ω) := by
  have h := (matModGt (ι := ι) (1 : stabPow p o) 2).comp
    (ResGeo.uniqueSymmApply (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [submZMod_20, ResGeo.column, Equiv.arrowCongr, finTwoEquiv]
/-- 逐点验证和式恒等式。 -/
private theorem updateEqSubmZMod (ι : ℕ ↪ ℕ) (z : ZMod (p ^ (o + 1))) :
    Function.update (fun k : Bool => isHomE ι (bVec k.toNat : VecPow p o)) false
      (isHomE ι (∑ k : Bool, (if k then z else 1) • bVec k.toNat : VecPow p o)) =
      submZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) z := by
  funext b ω
  simp only [Fintype.sum_bool, isHomE, ResGeo.fmEqSym, ResGeo.mulEqMvP]
  cases b <;> simp [submZMod_20, add_comm]
/-- 化简后证明和式恒等式。 -/
private theorem smEqEval (z : ZMod (p ^ (o + 1))) :
    isHomMap (bVec 0 + z • bVec 1 : VecPow p o) (o + 1) =
             eval2 (∑ k : Bool, (if k then z else 1) • bVec k.toNat : VecPow p o) := by
  simp [isHomMap, eval2, add_comm]
/-- 用外延性验证LamSubfieldCond_2。 -/
theorem lamToNat : LamSubfieldCond_2 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ val
  refine ⟨submZModGt_6 ι, fun z => ?_⟩
  let i : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
  obtain ⟨N, hN, up, degEv⟩ := hξ.1.2 ι i false (fun k => if k then z else 1) rfl
  have hNX : N = (X.finsuppEqAdd z).map hφ := by
    refine MatMod.ext ?_ ?_
    · rw [up]
      change _ = isHomA hφ (X.finsuppEqAdd z).up
      rw [SFModules.algEqRk, isHomA, val _ (.inl (smSingleton _ _)), smEqEval]
      rfl
    · rw [degEv]
      change _ = isHomA hφ (X.finsuppEqAdd z).degEv
      rw [SFModules.stabEq2, isHomA, val _ (.inr (filterNeTop _ _))]
      rfl
  rw [← hNX, ← updateEqSubmZMod ι z]
  exact hN
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 逐点验证LocU。 -/
private theorem submZModGt_12 {p o : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    LocU (fun ω b => submZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0 b ω) := by
  have h := ResGeo.LocU.comp (matModGt (ι := ι) (1 : stabPow p o) 2)
    (ResGeo.uniqueSymmApply (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [submZMod_20, Equiv.arrowCongr, ResGeo.column] <;> rfl
/-- 逐点验证LamSubfieldCond_3。 -/
theorem lamGam : LamSubfieldCond_3 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ hX
  have hupAux : ((X.finsuppEqAdd 0).map hφ).up = S.G (gam U) (o + 1) (o + 1) (isHomE ι (bVec 0 : VecPow p o)) := by
    show isHomA hφ (X.finsuppEqAdd 0).up = _
    rw [X.algEqRk, zero_smul, add_zero]
    refine (hX _ (.inl (smSingleton _ _))).trans ?_
    rw [S.lamEqVec (smSingleton _ _), S.wittEqAdd ok.pf smSF7 le_rfl]
  rw [hupAux]
  have hE : LocU fun ω (_ : Unit) => isHomE ι (bVec 0 : VecPow p o) ω :=
    ResGeo.LocU.comp (lowDepends smSF7) (ResGeo.uniqueSymmApply (Equiv.funUnique Unit _).symm)
  have hvar : (fun (α : Unit) ω => ∑ β, (((Matrix.of fun (_ : Unit) (b : Bool) =>
      if b then (0 : ℤ) else 1) α β :
      ℤ) : ZMod (p ^ (o + 1))) * submZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0 β ω) =
      fun _ => isHomE ι (bVec 0 : VecPow p o) := by
    funext α ω
    simp [submZMod_20]
  have hframe : OrthonormalCond (1 : Matrix Unit Unit (WittField p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    simpa using congrFun h ()
  have hpullCore := hξ.2.pull (A := Unit) (σ := Unit)
    (submZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0)
    (Matrix.of fun _ b => if b then 0 else 1) 1 (Pi.single ((), Fin.last o) 1)
        (submZModGt_12 ι)
    (by rw [funext fun ω => funext fun α => congrFun (congrFun hvar α) ω]; exact hE) hframe
  have mulLeAdd : (1 : Matrix Unit Unit (WittField p)) *
      (Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1).map
      (Int.cast : ℤ → WittField p) = matrixFinrank 0 := by
    ext _ b
    cases b <;> simp [matrixFinrank]
  have hbase : ξ (fun _ : Unit => isHomE ι (bVec 0 : VecPow p o)) (1 : Matrix Unit Unit (WittField p))
      (Pi.single ((), Fin.last o) 1) =
      S.G (gam U) (o + 1) (o + 1) (isHomE ι (bVec 0 : VecPow p o)) := by
    refine (hξ.2.base _ _ hE).trans ?_
    rw [S.finsupp3 ok.pf hE, Fin.val_last]
  refine hbase.symm.trans ((congrArg (fun Z : Unit → MSS → ZMod (p ^ (o + 1)) =>
    ξ Z (1 : Matrix Unit Unit (WittField p)) (Pi.single ((), Fin.last o) 1)) hvar.symm).trans
        (hpullCore.trans ?_))
  exact congrArg (fun w : Matrix Unit Bool (WittField p) =>
    ξ (submZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0) w
        (Pi.single ((), Fin.last o) 1)) mulLeAdd
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
section Blocks
open APF.ResGeo
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {Dg : DigMod W} [W.IsDense] (S : PrSys Dg) {U : Set ℝ}
  {lam : ℝ≥0}
  (ok : SrLam p (gam U) lam)
include ok
/-- 改写后证明S.wittLow恒等式。 -/
private theorem gam5 {m : ℕ} (ι : ℕ ↪ ℕ) (g : ResGeo.MixRen) {a : VecPow p m}
    (ha : SgRk a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.wittLow (gam U) lam ι (isHomMap a i) =
        S.G (gam U) (m + 1) i (moveVar g (isHomE ι a)) := by
  rw [S.lamEqVec (smSingleton a i), S.wittEqAdd ok.pf ha hi, (S.eqvReflMat ok.pf hi).eqv g _ (lowDepends ha)]
/-- 由on推出cPair为零。 -/
private theorem matEqZero51 {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : sr5 p m}
    {N' : sr5 p m'}
    (hN : ModulesH N) (hN' : ModulesH N') : cPair (S.wittLow (gam U) lam ι N) (S.wittLow (gam U) lam ι' N') = 0 :=
  let ⟨_, _, on⟩ := S.lamIm ok hN
  let ⟨_, _, hcovA⟩ := S.lamIm ok hN'
  ResGeo.matEqZero6 (disjointA h _ _ _ _) (S.lamIm ok hN).1 on hcovA
variable [NeZero p]
/-- 改写后证明和式恒等式。 -/
private theorem gam16 {m n : ℕ} (hm : m < n) {L : MSS → ZMod (p ^ n)}
    (hL : LocU fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (gam U) (m + 1) (i + 1) (ResGeo.lowDigits p (m + 1) ∘ L) =
      S.gramEqDet (gam U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.finsupp3 ok.pf hL, ← S.addFilterEq (Nat.succ_le_succ hi) hm]
/-- 逐点定义gam_10。 -/
private def gam_10 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
    {E : σ × Bool → MSS → ZMod (p ^ n)}
    (hj : ∀ β, j β < n) (hE : LocU fun ω α => E α ω) (ι : σ → ℕ ↪ ℕ) (g : ResGeo.MixRen)
    (sep : ∀ β β' l l', ι β l = ι β' l' → β = β')
    (hg : ∀ β b, moveVar g (ResGeo.coordVar (p ^ (j β + 1)) (ι β (Bool.toNat b))) =
        ResGeo.lowDigits p (j β + 1) ∘ E (β, b))
    (Ω : σ → FMS.{0} (PFC p)) (X : ∀ β, SFModules (j β) (Ω β) (wtInner p (gam U) (gam U)))
    (φ : ∀ β, (Ω β).toSMS.Hom W.M.toSMS) (hφ : ∀ β, FMS.SubAppH (φ β))
    (e : ∀ β N, ModulesH N → FMS.mapF (φ β) (hφ β Unit) ((X β).ζ N) = S.wittLow (gam U) lam (ι β) N) :
    SmModules (S.gramEqDet (gam U) n) (wtInner p (gam U) (gam U)) j E :=
  have val : ∀ β N, ModulesH N → FMS.mapF ((W.act.hom g).comp (φ β)) (((hφ β).comp (W.rank_act g)) Unit)
      ((X β).ζ N) =
      g • S.wittLow (gam U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  { Ω := Ω, X := X, φ := fun β => (W.act.hom g).comp (φ β), logAbs := fun β => (hφ β).comp (W.rank_act g)
    suppE := fun β β' N N' ne hN hN' => by
      rw [val β N hN, val β' N' hN', mat11]
      exact matEqZero51 S ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
    zMod_27 := fun β y i hi => by
      rw [val β _ (.inl (smSingleton _ _)), gam5 S ok _ g (smSF16 _) (Nat.succ_le_succ hi),
        ← gam16 S ok (hj β) (addGt26 hE β y) hi]
      congr 1
      funext ω
      have Z := congrFun (hg β false) ω
      have X := congrFun (hg β true) ω
      simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
      simp only [isHomE, fmEqSym, mulEqMvP, finsuppEqCoord, Function.comp_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul,
        ResGeo.polyId2L (hj β), ResGeo.polyIdL (hj β), Z, X]
    pairA := fun β i hi => by
      rw [val β _ (.inl (smSingleton _ _)), gam5 S ok _ g smSF19 (Nat.succ_le_succ hi),
        ← gam16 S ok (hj β) (amHomGt hE β) hi, isHomE, finsuppEqCoord, ← hg β true, Bool.toNat_true] }
end Blocks
section Action
variable {p : ℕ} [Fact p.Prime]
/-- 化简后证明OrthonormalCond。 -/
private theorem matrixFinrank_2 (z : WittField p) : OrthonormalCond (matrixFinrank z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [matrixFinrank] at this
/-- 化简后证明OrthonormalCond。 -/
private theorem linearIndependentUniqueIff {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : WittField p) :
    OrthonormalCond (matrixAux_177 β z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h (β, false)
  simp [matrixAux_177] at this
/-- 按条件分段定义comapEqVal。 -/
private def comapEqVal {σ : Type} [DecidableEq σ] (β : σ) : Matrix Bool (σ × Bool) ℤ :=
  fun b α => if α = (β, b) then 1 else 0
/-- 分情形证明秩恒等式。 -/
private theorem matrixFinrankCast {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : WittField p) :
    matrixFinrank z * (comapEqVal β).map (Int.cast : ℤ → WittField p) = matrixAux_177 β z := by
  refine Matrix.ext fun u ⟨γ, b⟩ => ?_
  by_cases h : γ = β <;> cases b <;> simp [Matrix.mul_apply, matrixFinrank, matrixAux_177, comapEqVal, h]
/-- 化简后证明和式恒等式。 -/
private theorem zMod52 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} (β : σ)
    (Z : σ × Bool → MSS → ZMod q)
    (b : Bool) (ω : MSS) : ∑ α, ((comapEqVal β b α : ℤ) : ZMod q) * Z α ω = Z (β, b) ω := by
  simp [comapEqVal]
end Action
/-- 逐点验证LamGamCond_5。 -/
theorem lamFull : LamGamCond_5 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ackGt_2 ξ hξ σ _ _ j hj E hE
  obtain ⟨ι, g, sep, hg⟩ := pairwiseGtDisjoint hj hE
  choose Ω X φ hφ e using fun β => S.gam4 hU hI ok (j β) (ι β)
  refine ⟨gam_10 S ok hj hE ι g sep hg Ω X φ hφ e, fun β z => ?_⟩
  obtain ⟨finIdx, hAevalIffEval⟩ := full (j β)
  obtain ⟨c, hc⟩ := ackGt_2 (j β) finIdx (ι β) (Ω β) (X β) (φ β) (hφ β) hAevalIffEval (e β) z
  have hZImpl : LocU fun ω α => ResGeo.lowDigits p (j β + 1) (E α ω) := polyIdGt hE fun _ => hj β
  have pair27 : LocU fun ω b => ResGeo.lowDigits p (j β + 1) (E (β, b) ω) :=
    hZImpl.comp (ResGeo.cardEqSubtype (AddMonoidHom.pi fun b : Bool =>
      Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ (j β + 1))) (β, b)) fun c =>
        ⟨fun α => if α.1 = β then c α.2 else 0, funext fun b => by simp⟩)
  have hnAux : ∀ b ω, submZMod_20 (isHomE (ι β) (bVec 0 : VecPow p (j β))) (isHomE (ι β) (bVec 1 : VecPow p (j β))) 0 b
      (g.1.symm ω) =
      ResGeo.lowDigits p (j β + 1) (E (β, b) ω) := fun b ω => by
    have := congrFun (hg β b) ω
    cases b <;> simpa [submZMod_20, isHomE, ResGeo.finsuppEqCoord] using this
  have hV0 : LocU fun ω b => submZMod_20 (isHomE (ι β) (bVec 0 : VecPow p (j β)))
      (isHomE (ι β) (bVec 1 : VecPow p (j β))) 0 b ω := by
    convert pair27.locA g⁻¹ using 1
    funext ω b
    simp [← hnAux, Equiv.Perm.inv_def]
  have rhs : ξ E (matrixAux_177 β z) (Pi.single ((), ⟨j β, hj β⟩) 1) =
      g • finIdx (submZMod_20 (isHomE (ι β) (bVec 0 : VecPow p (j β))) (isHomE (ι β) (bVec 1 : VecPow p (j β))) 0) (matrixFinrank z)
        (Pi.single ((), Fin.last (j β)) 1) := by
    calc ξ E (matrixAux_177 β z) (Pi.single ((), ⟨j β, hj β⟩) 1)
        = finIdx (fun α ω => ResGeo.lowDigits p (j β + 1) (E α ω)) (matrixAux_177 β z)
            (Pi.single ((), Fin.last (j β)) 1) :=
          (agree (j β) (hj β) ξ finIdx hξ hAevalIffEval E (matrixAux_177 β z) hE (linearIndependentUniqueIff β z) trivial).symm
      _ = finIdx (fun α ω => ResGeo.lowDigits p (j β + 1) (E α ω))
          (matrixFinrank z * (comapEqVal β).map (Int.cast : ℤ → WittField p))
          (Pi.single ((), Fin.last (j β)) 1) := by rw [matrixFinrankCast]
      _ = finIdx (fun b ω => ∑ α, ((comapEqVal β b α : ℤ) : ZMod (p ^ (j β + 1))) * ResGeo.lowDigits p (j β + 1)
          (E α ω))
          (matrixFinrank z) (Pi.single ((), Fin.last (j β)) 1) :=
          (hAevalIffEval.2.pull _ _ _ _ hZImpl
              (by convert pair27 using 1; funext ω b; exact zMod52 β
                    (fun α ω => ResGeo.lowDigits p (j β + 1) (E α ω)) b ω) (matrixFinrank_2 z)).symm
      _ = finIdx (fun b => moveVar g (submZMod_20 (isHomE (ι β) (bVec 0 : VecPow p (j β)))
          (isHomE (ι β) (bVec 1 : VecPow p (j β))) 0 b))
          (matrixFinrank z) (Pi.single ((), Fin.last (j β)) 1) := by
          congr 1
          funext b ω
          exact (zMod52 β (fun α ω => ResGeo.lowDigits p (j β + 1) (E α ω)) b ω).trans
              (hnAux b ω).symm
      _ = _ := (hAevalIffEval.2.zMod_5 _ _ _ g hV0 (matrixFinrank_2 z)).symm
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  have opTgt := (isHomIff (W.rank_act g)).2 (hD x hx)
  rw [isHomEqSgSub (W.rank_act g), unitsE _ _ (W.rank_act g)] at opTgt
  beta_reduce
  rw [rhs]
  exact opTgt
end Arithmetic.AllDegreesForm.FibreTransport
end
end
end

/- P.M91103 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm
/-- 由limStandard推出LamCond_8。 -/
theorem lamCond_4 : LamCond_8 :=
  limStandard lamCoeff lamHunif lamHu lamHunif_2 lamElimBind
      limLevels
    lamCond_3 comapBoundTor lamSubmSubfield
end Arithmetic.AllDegreesForm.FibreTransport
end

/- P.M09841 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open APF APF.Ultralimits RMA APF.PPM APF.ResGeo
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil.SubmZModCond_23
variable {p : ℕ} [Fact p.Prime]
/-- 化简后证明c.hom的上界。 -/
theorem actBound {M M' : FMS.{0} (PFC p)} {Λ : BinFm.Frobenius (PFC p)} (φ : M.toSMS.Hom M'.toSMS)
    (hφ : FMS.SubAppH φ)
    (c : BinFm.monEnd Λ M) : (c.hom φ (hφ Unit)).mat16 ≤ c.mat16 :=
  MeasureTheory.lintegral_mono fun a => by
    simp only [BinFm.monEnd.hom, L2F.stepE2]
    exact BinFm.monEnd2.genSubmonoidEndLe _ _ _
/-- 用归纳法证明幂恒等式。 -/
theorem wittVectorEq_94 (k : ℕ) (u : PFC p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p u) =
        WittVector.teichmuller p (u ^ p ^ k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    rw [WittVector.coeff_frobenius_charP]
    rcases i with _ | i
    · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, ← pow_mul,
          ← pow_succ]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
          WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
        zero_pow (Fact.out : p.Prime).ne_zero]
/-- 改写后证明幂恒等式。 -/
theorem wittVectorEq_92 (k : ℕ) (t : PFC p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p (subfieldAux_7 k t)) =
        WittVector.teichmuller p t := by
  rw [wittVectorEq_94, subfieldAux_7, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]
/-- 化简后证明两项恒等式。 -/
theorem yEq_6 (lim : PrimeSubfieldCond_2) {M : FMS.{0} (PFC p)} {x y : M.F}
    (h : AtTopCond_2 p (fun _ => x) y) :
    x = y :=
  (lim p M fun _ => x).2.1 x y ⟨0, Eventually.of_forall
      fun _ => by simpa using SuccH.reflA x le_rfl⟩ h
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil.SubmZModCond_23
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open SubmZModCond_23 OmegaMulInvOfUnit OmegaSpanSingletonSmulEq AndCongrRightIffToNatFalse
open Classical in
/-- 分情形证明SubmZModCond_23。 -/
theorem limRule_4 : SubmZModCond_23 := by
  intro lim fixedFieldMemIcc p _ _ W n ζ ξ κ hn hp ex rule tr fr act A _ _ Z α γ j F hαγ hZImpl
  obtain ⟨b, hb⟩ := act (fun _ : Unit => (j : ℕ)) (fun _ => j.2) (submZMod_81 Z α γ)
      (submZModGt_10 hZImpl hαγ)
  set X := b.X ()
  have hX : SubmSubfieldSubfieldCond_2 X := fixedFieldMemIcc p _ _ _ X hp
  have cardLeMinpoly : ((X.finsuppEqAdd 0).map (b.logAbs ())).up = isHomA (b.logAbs ()) (X.ζ (eval2 (bVec 0))) := by
    simp [MatMod.map, SFModules.algEqRk, PPM.isHomMap]
  have fibre : ∀ t : PFC p, isHomA (b.logAbs ()) (ValNegSingleton.wfDvdComap X 0 1 (t : OnePoint (PFC p))) =
      ξ Z (matrixAux_163 α γ (WittVector.teichmuller p t) 1) (arithAllDegreesForm_8 α γ j) := by
    intro t
    rw [submZModEq_13 fr hZImpl hαγ, ← isHomogeneousEq_5 b fr hZImpl]
    obtain ⟨c₂, hc₂⟩ := hb () (WittVector.teichmuller p t)
    by_cases ht : t = 0
    · subst ht
      have h0 : isHomA (b.logAbs ()) (X.ζ (eval2 (bVec 0))) =
          ξ (submZMod_81 Z α γ) (matrixAux_177 () (WittVector.teichmuller p 0)) (Pi.single ((), j) 1) := by
        refine yEq_6 lim ⟨c₂, hc₂.mono fun D hD => ?_⟩
        have := hD 0 (by rw [WittVector.teichmuller_zero]; exact Function.iterate_fixed
                           (map_zero _) _)
        rwa [one35, map_one, one_smul, cardLeMinpoly] at this
      rw [subfieldEqAevalEq, isHomA, FMS.coneE, ← isHomA, ← isHomA, h0]
    · obtain ⟨c₁, hc₁⟩ := wittVectorGt_4 X hp hX (Units.mk0 t ht)
      refine (yEq_6 lim ⟨c₂ + c₁, (hc₂.and hc₁).mono fun D ⟨h₂, h₁⟩ => ?_⟩).symm
      have e₂ := (h₂ _ (wittVectorEq_92 (D + j) t)).symm.box (SuccH.reflA (isHomA (b.logAbs ())
        ((b.X ()).ζ (eval2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • bVec 1)))) le_rfl)
      have e₁ := (isHomIff (b.logAbs ())).2 h₁
      rw [isHomA, FMS.coneE, ← isHomA, ← isHomA, isHomogeneousEq_4, ← cardLeMinpoly] at e₁
      refine (e₂.trans e₁).mono (le_of_eq ?_)
      ring
  have submEqZero_3 : matrixAux_163 α γ (WittVector.teichmuller p (0 : PFC p)) (1 : Matrix A A (WittField p)) = 1 := by
    ext x l
    simp [matrixAux_163, matrixAux_83, WittVector.teichmuller_zero]
  have coeffEqEval : isHomA (b.logAbs ()) (ValNegSingleton.wfDvdComap X 0 1 ((0 : PFC p) : OnePoint (PFC p))) =
      ξ Z 1 (arithAllDegreesForm_8 α γ j) := by
    rw [fibre, submEqZero_3]
  have existsToHomUnitsRange : radius (OmegaSpanSingletonSmulEq.evalEqMap X) = radius (ξ Z 1 (arithAllDegreesForm_8 α γ j)) := by
    rw [← coeffEqEval, isHomA, distEqEq, ← OmegaSpanSingletonSmulEq.star7, BinFm.monEnd.matMatEq]
  have hMatrixEq_32 : ∀ x y : (b.Ω ()).F, cPair x y = cPair (isHomA (b.logAbs ()) x) (isHomA (b.logAbs ()) y) := fun x y =>
    (FMS.mat43 _ _ x y).symm
  obtain ⟨g₁, g₂, g₃⟩ := matrixEq_266 (j := j) fr hZImpl hαγ
  have hsum : cPair (X.nlA 0).up (ValNegSingleton.wfDvdComap X 0 1 ((0 : PFC p) : OnePoint (PFC p))) +
      cPair (X.nlA 0).degEv (ValNegSingleton.wfDvdComap X 0 1 ∞) ≤ κ := by
    have topA : cPair (ValNegSingleton.wfDvdComap X 0 1 ∞) (X.nlA 0).up + cPair (ValNegSingleton.wfDvdComap X 0 1 ∞)
        (X.nlA 0).degEv ≤ 0 := by
      have := matBd (ValNegSingleton.wfDvdComap X 0 1 ∞) (X.nlA 0).up (X.nlA 0).degEv
      rwa [(X.nlA 0).topA, matEqZero] at this
    rw [matE (X.nlA 0).degEv, hMatrixEq_32, SFModules.aevalId2L, isHomogeneousEqSingle b fr hZImpl, coeffEqEval, g₁]
    rw [matE, hMatrixEq_32 (X.nlA 0).up, SFModules.aevalId2L, isHomogeneousEqSingle b fr hZImpl, aevalEqEq_35, isHomogeneousEq_6 b fr hZImpl,
        g₂] at topA
    rw [aevalEqEq_35]
    linarith
  have hgen : ∃ a c : PFC p, a ≠ c ∧ a ≠ 0 ∧ a ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      κ ≤ radius (OmegaSpanSingletonSmulEq.evalEqMap X) ^ 2 - cPair (ValNegSingleton.wfDvdComap X 0 1 (a : PFC p))
          (ValNegSingleton.wfDvdComap X 0 1 (c : PFC p)) := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PFC p))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset (PFC p))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
    refine ⟨a, c, Ne.symm hc.2.2, ha.1, ha.2, hc.1, hc.2.1, ?_⟩
    rw [hMatrixEq_32, fibre, fibre, matrixEqMul_33 fr hZImpl hαγ (Ne.symm hc.2.2), existsToHomUnitsRange, g₃]
    linarith
  obtain ⟨fin, dg, con⟩ := OmegaSpanSingletonSmulEq.subfieldBound X (aevalEqEq_35 X) hsum hgen
  have hCastSuccEq := actBound (b.φ ()) (b.logAbs ()) (OmegaSpanSingletonSmulEq.evalEqMap X)
  refine ⟨(OmegaSpanSingletonSmulEq.evalEqMap X).hom (b.φ ()) (b.logAbs () Unit), ne_top_of_le_ne_top fin hCastSuccEq, ?_, ∅,
      Finset.disjoint_empty_left F,
    fun t _ t' ht' => ?_⟩
  · rw [subEq_57 hαγ]
    exact (ENNReal.toReal_mono fin hCastSuccEq).trans dg
  · have hf : ((OmegaSpanSingletonSmulEq.evalEqMap X).hom (b.φ ()) (b.logAbs () Unit)).rHBd (t : OnePoint (PFC p)) =
        ξ Z (matrixAux_163 α γ t' 1) (arithAllDegreesForm_8 α γ j) := by
      rw [BinFm.monEnd.app5, OmegaSpanSingletonSmulEq.star7, ← isHomA, fibre,
          wittVectorEq_47 fr hZImpl hαγ t', ht']
    refine ⟨hf, ?_⟩
    have key : radius (OmegaSpanSingletonSmulEq.evalEqMap X) ^ 2 ≤
        ((OmegaSpanSingletonSmulEq.evalEqMap X).hom (b.φ ()) (b.logAbs () Unit)).intSubr t
            (((OmegaSpanSingletonSmulEq.evalEqMap X).hom (b.φ ()) (b.logAbs () Unit)).rHBd t) := by
      rw [BinFm.monEnd.app5, BinFm.monEnd.monotoneZeroLeOneEq]
      exact con t
    rw [hf, existsToHomUnitsRange] at key
    exact key
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace ArithAllDegreesFormCond_67
variable {n : ℕ} {σ B : Type}
/-- 分情形证明subMemL恒等式。 -/
theorem subMembershipEq_13 (a : Fin n → ℝ≥0) (i : Fin n) : subMemL a i = a i + subMemL a ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then a j else 0) =
      (if i = j then a j else 0) + if (i : ℕ) + 1 ≤ j then a j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have hvAux : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [subMemL, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
/-- 由整数约束推出subMemL为零。 -/
theorem subMemEqZero2 (a : Fin n → ℝ≥0) {l : ℕ} (h : n ≤ l) : subMemL a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
/-- 逐点定义subMembershipTop。 -/
def subMembershipTop (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (β : B) (l : ℕ) : ℝ≥0 :=
  subMemL (fun j => a (top β, j)) l - subMemL (fun j => a (bot β, j)) l
/-- 以求和定义addEqMin。 -/
def addEqMin [DecidableEq σ] [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  ∑ x : B × Fin n, subMembershipTop top bot a x.1 x.2 • arithAllDegreesForm_8 (top x.1) (bot x.1) x.2
variable [DecidableEq σ] [Fintype B]
/-- 改写后证明addEqMin恒等式。 -/
theorem topEq_44 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : addEqMin top bot a (top β, i) = subMembershipTop top bot a β i := by
  simp only [addEqMin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (β, i)]
  · simp [arithAllDegreesForm_8]
  · rintro ⟨β', j⟩ _ hNeA
    simp only [arithAllDegreesForm_8]
    rw [ite_eq_right, ite_eq_right, mul_zero]
    · rintro ⟨h, _⟩
      exact Sum.inl_ne_inr (@hinj (.inl β) (.inr β') h)
    · rintro ⟨h, hj⟩
      have hb : β = β' := Sum.inl_injective (@hinj (.inl β) (.inl β') h)
      exact hNeA (by rw [← hb, ← hj])
  · intro h
    exact absurd (Finset.mem_univ _) h
/-- 分情形证明addEqMin恒等式。 -/
theorem topEq_53 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : addEqMin top bot a (bot β, i) = subMembershipTop top bot a β ((i : ℕ) + 1) := by
  classical
  simp only [addEqMin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have htermA : ∀ x : B × Fin n, subMembershipTop top bot a x.1 x.2 * arithAllDegreesForm_8 (top x.1) (bot x.1) x.2
      (bot β, i) =
      if x.1 = β ∧ (i : ℕ) + 1 = x.2 then subMembershipTop top bot a β ((i : ℕ) + 1) else 0 := by
    rintro ⟨β', j⟩
    simp only [arithAllDegreesForm_8]
    rw [ite_eq_right (fun h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h.1.symm))]
    by_cases h : β' = β ∧ (i : ℕ) + 1 = j
    · obtain ⟨rfl, hj⟩ := h
      simp [hj]
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      rintro ⟨hb, hj⟩
      exact h ⟨Sum.inr_injective (@hinj (.inr β') (.inr β) hb.symm), hj⟩
  simp only [htermA]
  by_cases hn : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (β, ⟨(i : ℕ) + 1, hn⟩)]
    · simp
    · rintro ⟨β', j⟩ _ hNeA
      rw [ite_eq_right]
      rintro ⟨rfl, hj⟩
      exact hNeA (by rw [Prod.mk.injEq]; exact ⟨rfl, Fin.ext hj.symm⟩)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, subMembershipTop, subMemEqZero2 _ (by omega), subMemEqZero2 _ (by omega), tsub_zero]
    rintro ⟨β', j⟩ _
    rw [ite_eq_right]
    rintro ⟨_, hj⟩
    have := j.isLt
    omega
/-- 改写后证明addEqMin为零。 -/
theorem topEqZero_6 (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (r : σ) (hr : ∀ β, r ≠ top β ∧ r ≠ bot β)
    (i : Fin n) : addEqMin top bot a (r, i) = 0 := by
  simp only [addEqMin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [arithAllDegreesForm_8]
  rw [ite_eq_right (fun h => (hr x.1).1 h.1), ite_eq_right (fun h => (hr x.1).2 h.1), mul_zero]
/-- 由线性关系推出差的上界。 -/
theorem completionEqLeSize {x y : Fin n → ℝ≥0} (hI : SubMem x y) (i : Fin n) :
    subMemL x i - subMemL y i ≤ x i ∧ x i - (subMemL x i - subMemL y i) = subMemL y i - subMemL x ((i : ℕ) + 1) ∧
    subMemL x ((i : ℕ) + 1) - subMemL y ((i : ℕ) + 1) ≤ y i ∧
    y i - (subMemL x ((i : ℕ) + 1) - subMemL y ((i : ℕ) + 1)) = subMemL y i - subMemL x ((i : ℕ) + 1) := by
  obtain ⟨h1, -, h3⟩ := hI i
  obtain ⟨h1Core, -, -⟩ := hI ((i : ℕ) + 1)
  have hx := subMembershipEq_13 x i
  have hy := subMembershipEq_13 y i
  have r1 : ((subMemL x i - subMemL y i : ℝ≥0) : ℝ) = subMemL x i - subMemL y i := NNReal.coe_sub h1
  have r2 : ((subMemL x ((i : ℕ) + 1) - subMemL y ((i : ℕ) + 1) : ℝ≥0) : ℝ) =
      subMemL x ((i : ℕ) + 1) - subMemL y ((i : ℕ) + 1) :=
    NNReal.coe_sub h1Core
  have addBound : ((subMemL y i - subMemL x ((i : ℕ) + 1) : ℝ≥0) : ℝ) = subMemL y i - subMemL x ((i : ℕ) + 1) :=
      NNReal.coe_sub h3
  have hx' : (subMemL x i : ℝ) = x i + subMemL x ((i : ℕ) + 1) := by rw [hx, NNReal.coe_add]
  have hy' : (subMemL y i : ℝ) = y i + subMemL y ((i : ℕ) + 1) := by rw [hy, NNReal.coe_add]
  have h3Aux : (subMemL x ((i : ℕ) + 1) : ℝ) ≤ subMemL y i := NNReal.coe_le_coe.mpr h3
  have hSubMembershipEqNNReal : (subMemL y ((i : ℕ) + 1) : ℝ) ≤ subMemL x ((i : ℕ) + 1) := NNReal.coe_le_coe.mpr h1Core
  have l1 : subMemL x i - subMemL y i ≤ x i := by
    rw [← NNReal.coe_le_coe, r1]; linarith
  have expLeNorm : subMemL x ((i : ℕ) + 1) - subMemL y ((i : ℕ) + 1) ≤ y i := by
    rw [← NNReal.coe_le_coe, r2]; linarith
  refine ⟨l1, ?_, expLeNorm, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_sub l1, r1, addBound]; linarith
  · apply NNReal.eq
    rw [NNReal.coe_sub expLeNorm, r2, addBound]; linarith
/-- 分情形证明addEqMin的上界。 -/
theorem topLeA (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, SubMem (fun i => a (top β, i)) fun i => a (bot β, i)) : addEqMin top bot a ≤ a := by
  rintro ⟨r, i⟩
  by_cases h : ∃ β, r = top β ∨ r = bot β
  · obtain ⟨β, rfl | rfl⟩ := h
    · rw [topEq_44 top bot hinj]
      exact (completionEqLeSize (hI β) i).1
    · rw [topEq_53 top bot hinj]
      exact (completionEqLeSize (hI β) i).2.2.1
  · push Not at h
    rw [topEqZero_6 top bot a r h]
    simp
/-- 改写后证明差恒等式。 -/
theorem topEq_45 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, SubMem (fun i => a (top β, i)) fun i => a (bot β, i)) (β : B) (i : Fin n) :
    (a - addEqMin top bot a) (top β, i) = (a - addEqMin top bot a) (bot β, i) := by
  rw [Pi.sub_apply, Pi.sub_apply, topEq_44 top bot hinj, topEq_53 top bot hinj]
  exact (completionEqLeSize (hI β) i).2.1.trans (completionEqLeSize (hI β) i).2.2.2.symm
end ArithAllDegreesFormCond_67
open ArithAllDegreesFormCond_67
/-- 用归纳法证明该结论。 -/
theorem topBot_15 : ArithAllDegreesFormCond_67 := by
  intro botAux_4 hFW shiftAux_6 iSupConstZero_3 hOW aevalSubalgebraCoe_3 dvdTrans_2 hCoeffAux_12 hNlt p _ _ W n ζ ξ κ hn hp2 hEx htraceAux hTr hSubMemIdeal hAMembership
  refine botAux_4 p W n ξ κ ζ hSubMemIdeal (hFW p W n ξ κ ζ hSubMemIdeal ?_)
  intro A σ B _ _ _ _ _ Z w a top bot k N s hU hF hinj hI hN hs
  classical
  have honeA : ∀ x : B × Fin n, ∃ c, SubmZModMatrixBotData ξ κ Z w top bot N s a
      (subMembershipTop top bot a x.1 x.2 • arithAllDegreesForm_8 (top x.1) (bot x.1) x.2) c := by
    rintro ⟨β, j⟩
    have hNeA : top β ≠ bot β := fun h => Sum.inl_ne_inr (@hinj (.inl β) (.inr β) h)
    obtain ⟨c, hc⟩ := dvdTrans_2 hNlt p W n ζ ξ κ hn hp2 hEx htraceAux hTr hSubMemIdeal
      (aevalSubalgebraCoe_3 hNlt hCoeffAux_12 p W n ζ ξ κ hn hp2 hEx htraceAux hTr hSubMemIdeal hAMembership) Z w (top β) (bot β) j
      (insert ((s.coeff 0 : ResGeo.PFC p))
          (Finset.univ.image fun v => ((N v : WittField p).coeff 0 : ResGeo.PFC p)))
      hNeA hU hF
    exact ⟨_, hOW p W n ξ κ ζ hSubMemIdeal Z w top bot k N s a β j _ c hU hF hinj hI hc⟩
  choose c hc using honeA
  have hsum : ∀ S : Finset (B × Fin n), ∃ d, SubmZModMatrixBotData ξ κ Z w top bot N s a
      (∑ x ∈ S, subMembershipTop top bot a x.1 x.2 • arithAllDegreesForm_8 (top x.1) (bot x.1) x.2 +
          (a - addEqMin top bot a)) d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, zero_add]
      exact ⟨_, iSupConstZero_3 p W n ξ κ ζ hSubMemIdeal Z w top bot k N s a _ hU hF hinj
          (topEq_45 top bot hinj a hI)⟩
    | insert x S hx ih =>
      obtain ⟨d, hd⟩ := ih
      rw [Finset.sum_insert hx, add_assoc]
      exact ⟨_, shiftAux_6 p W n ξ κ ζ hSubMemIdeal Z w top bot k N s a _ _ _ _ hU hF hinj hN (hc x) hd⟩
  obtain ⟨d, hd⟩ := hsum Finset.univ
  rw [← addEqMin, add_tsub_cancel_of_le (topLeA top bot hinj a hI)] at hd
  exact ⟨d, hd⟩
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_62
variable {p : ℕ} [Fact p.Prime] [NeZero p]
omit [NeZero p] in
/-- 逐点验证OrthonormalCond。 -/
theorem matrixAux_297 {A : Type} (t : WittField p) {w : Matrix Bool A (WittField p)} (hw : OrthonormalCond w) :
    OrthonormalCond (matrixAux_190 t w) := by
  unfold OrthonormalCond at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ α l, (matrixAux_190 t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
    intro α l
    cases α <;> simp [matrixAux_190, matrixAux_83, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
  have bindEqAdd := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have hl := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row] at hl ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hl ⊢
    linear_combination hl)
  intro α
  have h0 := bindEqAdd false
  have h1 := bindEqAdd true
  cases α
  · simpa using h0
  · simp only [↓reduceIte] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0, zero_mul, add_zero] at h1
    exact h1
/-- 改写后证明subMemL恒等式。 -/
theorem subMembershipEq_24 {n : ℕ} (j : Fin n) (l : ℕ) :
    subMemL (fun i => arithAllDegreesForm_4 j (false, i)) l = if l ≤ (j : ℕ) then 1 else 0 := by
  unfold subMemL arithAllDegreesForm_4
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp
/-- 用外延性验证subMemL恒等式。 -/
theorem subMembershipEqAdd_3 {n : ℕ} (j : Fin n) (l : ℕ) :
    subMemL (fun i => arithAllDegreesForm_4 j (true, i)) l = if l + 1 ≤ (j : ℕ) then 1 else 0 := by
  unfold subMemL arithAllDegreesForm_4
  simp only [↓reduceIte]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
    simp [hj]
  · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
    · simp only [show (i₀ : ℕ) = (j : ℕ) - 1 from rfl]
      split_ifs <;> first | rfl | omega
    · have hNeA : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
      simp [hNeA]
/-- 由整数约束推出SubMem。 -/
theorem falseEqTrueGt {n : ℕ} (j : Fin n) :
    SubMem (fun i => arithAllDegreesForm_4 j (false, i)) fun i => arithAllDegreesForm_4 j (true, i) := by
  intro l
  rw [subMembershipEq_24, subMembershipEq_24, subMembershipEqAdd_3]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp
/-- 用外延性验证差恒等式。 -/
theorem subEq_169 {n : ℕ} (j : Fin n) (κ : ℝ) :
    Ultralimits.eNNRealLeMetric n κ (fun i => arithAllDegreesForm_4 j (false, i)) - Ultralimits.eNNRealLeMetric n κ
        (fun i => arithAllDegreesForm_4 j (true, i)) = κ := by
  have hX : Ultralimits.eNNRealLeMetric n κ (fun i => arithAllDegreesForm_4 j (false, i)) = ((j : ℕ) + 1) * κ := by
    unfold Ultralimits.eNNRealLeMetric arithAllDegreesForm_4
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hY : Ultralimits.eNNRealLeMetric n κ (fun i => arithAllDegreesForm_4 j (true, i)) = (j : ℕ) * κ := by
    unfold Ultralimits.eNNRealLeMetric arithAllDegreesForm_4
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
      simp [hj]
    · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
      · have e : (i₀ : ℕ) + 1 = j := by simp only [i₀]; omega
        simp only [e, ↓reduceIte, NNReal.coe_one, one_mul]
        rw [← e]; push_cast; ring
      · have hNeA : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
        simp [hNeA]
  rw [hX, hY]; ring
/-- 改写后证明radius恒等式。 -/
theorem gramHwEq {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n}
    {ξ : SubmZModCarrier W n} {κ : ℝ}
    (hR : BaseSubmZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n))
    {w w' : Matrix Bool A (WittField p)} (j : Fin n) (hZImpl : LocU (fun ω α => Z α ω)) (hw : OrthonormalCond w)
    (hw' : OrthonormalCond w') :
    radius (ξ Z w (arithAllDegreesForm_4 j)) = radius (ξ Z w' (arithAllDegreesForm_4 j)) := by
  have h := hR.gram Z w (arithAllDegreesForm_4 j) (arithAllDegreesForm_4 j) hZImpl hw
  have h' := hR.gram Z w' (arithAllDegreesForm_4 j) (arithAllDegreesForm_4 j) hZImpl hw'
  rw [ZeroSpace.matEqPow] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (ZeroSpace.valNN _) (ZeroSpace.valNN _) two_ne_zero).1 h
/-- 整理多项式得距离恒等式。 -/
theorem distEqMul_4 {X : Type*} [MetricSpace X] [RMA X] {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * radius x := by
  have h := RMA.dist_smul_smul_eq_abs_sub c 1 x
  rw [one_smul] at h
  rw [h, RMA.radius, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring
end PrimeNeZeroCond_62
open PrimeNeZeroCond_62 in
/-- 整理多项式得PrimeNeZeroCond_62。 -/
theorem injInjective_3 : PrimeNeZeroCond_62 := by
  intro p _ _ W n ζ ξ κ hR hC A _ _ Z w j k N c s hZImpl hw hN hs hc
  have inj : Function.Injective (Sum.elim (fun _ : Unit => false) fun _ : Unit => true) := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all
  have law := hC Z w (arithAllDegreesForm_4 j) (fun _ : Unit => false) (fun _ => true) k N
    (fun v => c v • ξ Z (matrixAux_190 (N v : WittField p) w) (arithAllDegreesForm_4 j)) s hZImpl hw inj
    (fun _ => falseEqTrueGt j) hN hs
  have dualAux_3 : ∀ t : WittField p, radius (ξ Z (matrixAux_190 t w) (arithAllDegreesForm_4 j)) =
      radius (ξ Z w (arithAllDegreesForm_4 j)) :=
    fun t => gramHwEq hR Z j hZImpl (matrixAux_297 t hw) hw
  refine le_trans (le_of_eq ?_) law
  simp only [Fintype.sum_unique, subEq_169]
  change _ = ∑ v, radius (ξ Z w (arithAllDegreesForm_4 j)) * (radius (ξ Z w (arithAllDegreesForm_4 j)) -
    dist (c v • ξ Z (matrixAux_190 (N v : WittField p) w) (arithAllDegreesForm_4 j))
        (ξ Z (matrixAux_190 (N v : WittField p) w) (arithAllDegreesForm_4 j))) - κ
  simp only [distEqMul_4 (hc _), dualAux_3, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
end

/- P.M18427 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm
/-- 由lamFull_3推出LamGamCond_2。 -/
theorem lamFull_2 : LamGamCond_2 :=
  lamFull_3 pullSubmZMod hruleOfForall subfieldFrobeniusEquiv lamToNat
      lamGam
    lamFull
end Arithmetic.AllDegreesForm.FibreTransport
namespace Arithmetic.AllDegreesForm
/-- 由hunitDist推出PrimeNeZeroCond_50。 -/
theorem hunitDistKeyMatrix : PrimeNeZeroCond_50 :=
  FibreTransport.SaturatedFil.hunitDist FibreTransport.SaturatedFil.isUnitNeg FibreTransport.SaturatedFil.keyMatrix
      FibreTransport.SaturatedFil.distDistTriangle
    FibreTransport.SaturatedFil.injInjective_3 FibreTransport.SaturatedFil.injectiveZMod_4
end Arithmetic.AllDegreesForm
section
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC ResGG Core)
namespace PrimeNeZeroCond_63
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} (c : Core W) {n : ℕ}
/-- 由c.logAbs推出FMS.SubAppH。 -/
theorem torAux_7 : FMS.SubAppH c.φ := c.logAbs
/-- 改写后证明c.evalEqZero2恒等式。 -/
theorem torEq_8 (N : MatMod c.W'.M) (D : ℕ) (t : (PFC p)ˣ) (x : c.W'.M.F) :
    c.evalEqZero2 (sgSub (N.tor p D t) • x) = sgSub ((N.map (torAux_7 c)).tor p D t) • c.evalEqZero2 x := by
  rw [← N.unitsEqTor (torAux_7 c)]
  exact isHomEqSgSub (torAux_7 c) _ x
/-- 由isHomIff推出SuccH的等价刻画。 -/
theorem iffTor {x y : c.W'.M.F} {δ : ℝ} : SuccH (c.evalEqZero2 x) (c.evalEqZero2 y) δ ↔ SuccH x y δ :=
  isHomIff (torAux_7 c)
/-- 由ResGeo.cone4推出N.map。 -/
theorem coneAux_29 (N : MatMod c.W'.M) {x : c.W'.M.F} (h : N.DifferentiableIcc x) :
    (N.map (torAux_7 c)).DifferentiableIcc (c.evalEqZero2 x) :=
  (ResGeo.cone4 c.φ ((torAux_7 c) Unit)).2 h
/-- 改写后证明MatrixSubfieldCond。 -/
theorem coneMonoGt {ζ : BotCases c.W' n} {ξ : SubmZModCarrier c.W' n} {A : Type} [Fintype A]
    [DecidableEq A]
    {Z : A → MSS → ZMod (p ^ n)} {l : A} {N : MatMod c.W'.M} (h : MatrixSubfieldCond ζ ξ Z l N) :
    MatrixSubfieldCond (backA c ζ) (fun Z w a => c.evalEqZero2 (ξ Z w a)) Z l (N.map (torAux_7 c)) := by
  refine ⟨fun a => coneAux_29 c N (h.1 a), fun w a t hw => ?_⟩
  obtain ⟨C, hC⟩ := h.2 w a t hw
  refine ⟨C, hC.mono fun D hD => ?_⟩
  beta_reduce at hD ⊢
  rw [← torEq_8]
  exact (iffTor c).2 hD
variable [NeZero p]
/-- 由congrArg推出BaseSubmZModRuleData。 -/
theorem basePullGt {ζ : BotCases c.W' n} {ξ : SubmZModCarrier c.W' n} (h : BaseSubmZModRuleData ζ ξ) :
    BaseSubmZModRuleData (backA c ζ) fun Z w a => c.evalEqZero2 (ξ Z w a) where
  base E a hE := congrArg c.evalEqZero2 (h.base E a hE)
  pull Z L w a hZImpl hL hw := congrArg c.evalEqZero2 (h.pull Z L w a hZImpl hL hw)
  zMod_5 Z w a g hZImpl hw := (c.smLocEq g _).symm.trans (congrArg c.evalEqZero2 (h.zMod_5 Z w a g hZImpl hw))
  congr Z w w' a hZImpl hw hd := congrArg c.evalEqZero2 (h.congr Z w w' a hZImpl hw hd)
  smLeSum Z l hZImpl := by
    obtain ⟨_, hN⟩ := h.smLeSum Z l hZImpl
    exact ⟨_, coneMonoGt c hN⟩
  indepFunGt := by
    intro _ B _ _ _ _ Z Z' hZImpl hZ'
    obtain ⟨V, hV, hV', tor⟩ := h.indepFunGt (B := B) Z Z' hZImpl hZ'
    refine ⟨V, hV, hV', fun b => ?_⟩
    obtain ⟨_, k, k'⟩ := tor b
    exact ⟨_, coneMonoGt c k, coneMonoGt c k'⟩
  mvPDvdEval E a α γ i χ ne hE hl := congrArg c.evalEqZero2 (h.mvPDvdEval E a α γ i χ ne hE hl)
omit [NeZero p] in
/-- 用外延性验证FMS.mapF恒等式。 -/
theorem cone21 {Ω : FMS.{0} (PFC p)} {φ : Ω.toSMS.Hom c.W'.M.toSMS} (h : FMS.SubAppH φ)
    (x : Ω.F) :
    FMS.mapF (c.φ.comp φ) (h.comp (torAux_7 c) Unit) x = c.evalEqZero2 (FMS.mapF φ (h Unit) x) :=
        L2F.ext rfl
/-- 由b.Ω构造suppHN。 -/
def suppHN {ζ : BotCases c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → MSS → ZMod (p ^ n)}
    (b : SmModules ζ κ j E) : SmModules (backA c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  logAbs β := (b.logAbs β).comp (torAux_7 c)
  suppE β β' N N' ne hN hN' := by
    rw [cone21 c (b.logAbs β), cone21 c (b.logAbs β'), (c.isoEqEq2 _ _).1,
        b.suppE β β' N N' ne hN hN']
  zMod_27 β y i hi := by rw [cone21 c (b.logAbs β), b.zMod_27 β y i hi]; rfl
  pairA β i hi := by rw [cone21 c (b.logAbs β), b.pairA β i hi]; rfl
/-- 改写后证明SubmZModCond_8。 -/
theorem monoKeyGt {ζ : BotCases c.W' n} {ξ : SubmZModCarrier c.W' n} {κ : ℝ}
    (h : SubmZModCond_8 ζ ξ κ) :
    SubmZModCond_8 (backA c ζ) (fun Z w a => c.evalEqZero2 (ξ Z w a)) κ := by
  intro σ _ _ j hj E hE
  obtain ⟨b, hb⟩ := h j hj E hE
  refine ⟨suppHN c b, fun β z => ?_⟩
  obtain ⟨C, hC⟩ := hb β z
  refine ⟨C, hC.mono fun D hD x hx => ?_⟩
  have key := (isHomIff (torAux_7 c)).2 (hD x hx)
  rw [isHomEqSgSub (torAux_7 c), unitsE _ _ (torAux_7 c)] at key
  exact key
end PrimeNeZeroCond_63
/-- 由basePullGt推出PrimeNeZeroCond_63。 -/
theorem torAux_2 : PrimeNeZeroCond_63 := fun _ _ _ _ c _ _ _ _ =>
  ⟨PrimeNeZeroCond_63.basePullGt c, PrimeNeZeroCond_63.monoKeyGt c⟩
end Arithmetic.AllDegreesForm
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM RMA ResGeo
/-- 逐点定义towerA。 -/
private def towerA {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {D : DigMod W}
    {n : ℕ} {η l : ℝ}
    (T : SubRead D n η l) (h : ResGeo.WinOK p η l) : TowerConstsAux W n l η where
  G := T.G
  q := T.q
  f := T.f
  valEqZero21 E _ := T.valEqZero21 E
  eqvReflMat := T.eqvReflMat
  hLe_15 j hj := T.diffHj j j le_rfl hj
  hLe_22 j hj E hE := by simpa using T.mul30 j hj (-1) E hE
  zMod_24 j hj E E' _ _ := T.zMod_24 j hj E E'
  diffHj := T.lamGt2
  hPowEqMul j hj E hE := ⟨(T.matEqMul2 j hj E hE).2, SrcSrc.hELeRfl T (by linarith [h.seven_le]) hj hE⟩
  zModGt2 j hj α hα := by
    simpa only [SrcSrc.toNNRealId4 _ _ hα.1] using (T.zModGt2 j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  zModGt_5 j hj α hα := by
    simpa only [SrcSrc.toNNRealId4 _ _ hα.1] using (T.zModGt2 j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  toNNRealEqPow _ hj _ hα _ hE := SrcSrc.toNNRealEqPow T hj h hα hE
  hLt2 := T.hLt2
  diagonalLePow := T.diagonalLePow
  hLamBd := T.hLamBd
  eqvInd := T.eqvInd
  valuationLeOne_2 := T.eqvEqv
  hPowEqLog := T.hPowEqLog
  lam12 j hj E₁ E₂ hE := (T.spanGtIndicator j hj 1 le_rfl E₁ E₂ hE).2.2.2
  hSubDvd j hj _ _ _ _ hE hs := SrcSrc.OnePt.stepModEq (y := PPF.mul (hiEndNNReal η l) (T.G j))
      (T.hLt3 j hj) hE hs
  toNNRealSubm4 _ hj _ hr _ _ hE := SrcSrc.toNNRealSubm4 T hj hE h.seven_le hr
  hLamGt j hj ρ hρ E hE := ⟨(T.toNNRealLePow j hj ρ hρ).1.isCentered E hE,
      (T.toNNRealLePow j hj ρ hρ).2 E hE⟩
  lam13 j hj ϱ hLamBd3 E E' hE := by
    have line : ResGeo.isHomMap E E' p = fun ω => E ω + p * E' ω := funext fun ω => by
      rw [ResGeo.isHomMap, Int.cast_natCast]
    exact line ▸ T.submoduleZMod_38 j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 hLamBd3) E E' hE
  toNNRealDist _ hj _ _ s _ _ _ hk hc hα hα₁ hE := SrcSrc.toNNRealDist T hj hE hk hc h hα hα₁ s
  distLeMul6 _ hj _ _ s _ _ hk hc hE := SrcSrc.distLeMul6 T hj hE hk hc s
section Windows
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
/-- 取sm132为⋃ l ∈ Λ, window η l。 -/
private def sm132 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, window η l
/-- 由isOpen_biUnion推出IsOpen。 -/
private theorem isOpenSubm : IsOpen (sm132 η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo
omit [Fact p.Prime] [NeZero p] in
/-- 由hI推出sm132的包含关系。 -/
private theorem submInclusion (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) : sm132 η Λ ⊆ windowRange p :=
  Set.iUnion₂_subset hI
omit [Fact p.Prime] [NeZero p] in
/-- 由多项式不等式推出zetaA为正。 -/
private theorem valuePos_55 (h : IsDnsHj.ParSpan p η Λ) (hNeA : Λ.Nonempty) : 0 < zetaA η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) hNeA
  obtain ⟨-, eta_pos, eta_lt, two_le_l, -⟩ := h.par l hl
  have valPos9 : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have hLoLtHi : lo η l < hiEnd η l := by rw [lo, hiEnd]; nlinarith
  nlinarith
omit [NeZero p] in
/-- 由filterGam推出SrLam。 -/
private theorem gamSubm (h : IsDnsHj.ParSpan p η Λ) (hNeA : Λ.Nonempty)
    (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam) : SrLam p (gam (sm132 η Λ)) lam where
  pf := filterGam isOpenSubm.measurableSet (submInclusion hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, hSubmEq_14, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l hSubmEq_14))
  pos := (mesPr4 h hl).1 ▸ valuePos_55 h hNeA
omit [NeZero p] in
/-- 由mesPr4推出wtInner恒等式。 -/
private theorem gamEq_33 (h : IsDnsHj.ParSpan p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam) :
    wtInner p (gam (sm132 η Λ)) (gam (sm132 η Λ)) = zetaA η Λ ∧ wtMass p (gam (sm132 η Λ)) = zeta2 η Λ :=
  ⟨(mesPr4 h hl).1, (mesPr4 h hl).2.1⟩
open Classical in
/-- 改写后证明距离的上界。 -/
private theorem distLeLam_9 [W.IsDense] {D : DigMod W} (S : PrSys D) (h : IsDnsHj.ParSpan p η Λ)
    (L : ∀ l : Λ, GoodTower D η l) (𝒥 : ExpSr W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, LocU E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
          ((L l).G (j + 1)).up n E)
    (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) {lam : ℝ≥0} (ok : SrLam p (gam (sm132 η Λ)) lam)
    (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : LocU (fun ω α => E α ω)) :
    dist (S.gramEqDet (gam (sm132 η Λ)) n E a) (Ultralimits.limNe 𝒥 E a) ^ 2 ≤
      n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * winMass η)) := by
  obtain ⟨-, -, opTgt⟩ := mesPr4 h hl
  have link : ∀ (l : Λ) (j : Fin n) E, LocU E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (winInd η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (PrP3.poly4 j.2 hE)).symm
  have steps : WinWt p (∑ l ∈ Λ, (lo η l).toNNReal • winInd η l) :=
      WinWt.mprA fun l hl => (filterBase (hI l hl)).smul _
  rw [S.toNNRealId5 hI 𝒥 link hE a]
  exact (S.distLeSum ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left opTgt (by positivity))
end Windows
open Classical in
/-- 由整数约束推出该结论。 -/
theorem coreExpBound : ArithAllDegreesFormCond_71 := by
  intro sc p _ _ W n η Λ hn h0 h4 hl hd hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c⟩ := core6 (exAlgClosZMod p) W
  obtain ⟨D⟩ := nonempModel (W := c.W')
  obtain ⟨S⟩ := nonemple D hp
  have h : ∀ l ∈ Λ, ResGeo.WinOK p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, GoodTower D η l := fun l => (strictEqUniv (h l l.2)).some
  choose T hT using fun l : Λ => exZeta (h l l.2) (L l) (m + 1)
  obtain ⟨𝒥, hK, e⟩ := combEqAdd h hd T hp ⟨h0, h4⟩
  obtain ⟨zeta4, hK', e'⟩ := c.zEqComb 𝒥 hK
  have hw : IsDnsHj.ParSpan p η Λ := ⟨h, hd⟩
  refine ⟨zeta4, ⟨hK', fun hNeA hI lam hlam => ?_⟩, fun l =>
      ⟨⟨c.W', c.φ, c.logAbs Unit, c.g, c.F, towerA (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.evalEqZero2 (e l j E hE))⟩⟩
  have ok := gamSubm hw hNeA hI hlam
  obtain ⟨ξ, hξ⟩ := sc p W c D S (sm132 η Λ) lam m isOpenSubm (submInclusion hI) ok
  obtain ⟨zilberHeights, srMem3⟩ := gamEq_33 hw hlam
  have zeta := S.lam3 (n := m + 1) ok.pf ok.le
  rw [zilberHeights, srMem3] at zeta
  rw [zilberHeights] at hξ
  refine ⟨backA c (S.gramEqDet (gam (sm132 η Λ)) (m + 1)), ξ, smulGram c zeta, hξ, fun E a hE => ?_⟩
  have limNe : Ultralimits.limNe zeta4 E a = c.evalEqZero2 (Ultralimits.limNe 𝒥 E a) := e' _ _
  rw [limNe]
  exact (congrArg (· ^ 2) (c.isoA.dist_eq _ _)).trans_le
    (distLeLam_9 S hw L 𝒥 (fun l j E hE => by rw [e l j E hE, hT]) hI ok hlam E a hE)
end Arithmetic.AllDegreesForm
end
end
end

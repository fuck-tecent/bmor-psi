import Conjectures.Goldbach.AlreadFieldsDiscriminant.ImageDefectSums
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ImageDefectBasics2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ModuleRealizations7
import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesFormSteps3
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ImageDefectBasics3
import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesFormSteps5
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ImageDefectBasics4
import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesFormSteps11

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

/- P.M40349 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
/-- 由hR推出LogLog。 -/
theorem sumRed (sum : SupportMonomialScalarColumnImage) (red : SupportMonomialBelowCond) : LogLog :=
  fun A y z R hR xEqZero sr8 hy hz => ⟨sum A y z R hR xEqZero sr8 hy hz, (red A y z R hR xEqZero sr8 hy hz).1,
    (red A y z R hR xEqZero sr8 hy hz).2⟩
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end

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

/- P.M12978 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
namespace Arithmetic.AllDegreesForm.DyadSample
/-- 由depMax_3推出PrimeDepCond_14等条件同时成立。 -/
theorem depMax_2 :
    PrimeDepCond_14 ∧ PrimeSubfieldCond_20 ∧ PrimeNeZeroCond_58 ∧ PrimeNeZeroCond_57 ∧ ComparisonConstantDiagonalCond ∧ ComparisonConstantDiagonalCond_2 ∧
      ArithCond_53 :=
  ⟨DepWittVector_2.depSubfieldGoalOf, MatAlg.mulPosIffOfPosLeftPos, depHZDepTransport, DepFact_2.arithAllDegreesForm_49, arithAllDegreesForm_61,
    depMax_3, DepFrobenius.hzeroDepDepHcont⟩
end Arithmetic.AllDegreesForm.DyadSample
end

/- P.M59375 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.KeepKeep
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo DyadSample DyadSample.DepFrobenius
open E.ConstantFamilyCore in
/-- 由cardBd2推出该结论。 -/
theorem cardBoundCount : DepConstantFamilyCond :=
  have cardBd2 : DepElimInrCond := evalBoundDep_3 unfoldAddMul
  have count : DepGeneralPositionCond := cardBoundDep cardBd2
  have total : DepDepCondCond_4 := depCount_2 (evalBoundDep unfoldAddMul)
  have existsAlgebraicIndepOnInjective : DepMaxCond_2 := totDep total (depCount (evalBoundDep_2 unfoldAddMul))
  let ⟨h₁, h₂, h₃, h₄, h₅, h₆, _⟩ := depMax_2
  depHmarked h₃ (hzeroDep (depHcont_2 h₁ h₂ h₃ h₄ depRep depHcont depValuationEq depElimInr)
    depKey depWeight depMemFilter
    (h₆ depGeneralPosition (h₅ existsAlgebraicIndepOnInjective cardBd2 count) (depWide existsAlgebraicIndepOnInjective cardBd2 count) (depSubm_3 existsAlgebraicIndepOnInjective total count) existsAlgebraicIndepOnInjective total))
/-- 由线性关系推出所需的s存在。 -/
theorem addBound_198 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n a k : ℕ) (hNeA : Nonempty ι)
    (hDepPos_3 : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι ≤ a) (hn : n ≤ a) (hk : 1 ≤ k) :
    ∃ s : UFRep, s.A ≤ E.ConstantFamilyCore.comparisonConstantCore (a ^ 2) a k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ E.ConstantFamilyCore.comparisonConstantCore (a ^ 2) a k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : BotCases W n) (ξ : SubmZModCarrier W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (w : G.mat2 dep → A → WittField p) {V : Type}
      (y : V → ι → WittField p), FibreTransport ζ ξ (σ ^ 2) l → LocU (fun ω α => Z α ω) → OrthonormalCond (Matrix.of w) → E.ConstantFamilyCore.comparisonConstantCore (a ^ 2) a k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ E.ConstantFamilyCore.comparisonConstantCore (a ^ 2) a k * relDep_2 ξ Z w σ s ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) → x'.ForAllA (IhCases.SrLam k) →
        saMvP2 x + saMvP2 x' ≤ k →
        |RLat.rel (subAux_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (subAux_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          relDep_2 ξ Z w σ s * evalSubmSubfield p dep (s.N * σ) y x x'| ≤ 1 / k * relDep_2 ξ Z w σ s := by
  have hnum : E.ConstantFamilyCore.ComparisonConstantMaxCond := E.ConstantFamilyCore.oneLeMulOfOneLeOfOneLe_4 E.ConstantFamilyCore.maxNonneg
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hNeA
    exact le_trans (hDepPos_3 l).1 (hDepPos_3 l).2
  have : Nonempty (WCP.inrE dep) := by
    obtain ⟨l⟩ := hNeA
    exact ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩
  have hb1 : 1 ≤ E.ConstantFamilyCore.sgEval dep := Fintype.card_pos
  have hbkAux : E.ConstantFamilyCore.sgEval dep ≤ a ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : WCP.inrE dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.ConstantFamilyCore.sgEval dep ≤ Fintype.card ι * n := h
      _ ≤ a * a := Nat.mul_le_mul hι hn
      _ = a ^ 2 := (sq a).symm
  have hordAux : ∀ β : WCP.inrE dep, fIff dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨hε0, hSubMemPow, hDep_5, polynomialAux_120⟩ := E.ConstantFamilyCore.maxNonneg.2 (E.ConstantFamilyCore.sgEval dep) k hk
  obtain ⟨hA1, hN, hAF, hFAux_2, hIntermediateFieldEq_2⟩ := hnum (E.ConstantFamilyCore.sgEval dep) n k hb1 hn1 hk
  obtain ⟨hA, hvAux, par⟩ := E.ConstantFamilyCore.cardMulNonneg (WCP.inrE dep) (fIff dep) n
    (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k) hε0 hDep_5 hn1 hordAux
  have core := cardBoundCount dep n k hNeA hDepPos_3 hk (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k) hε0 hSubMemPow hDep_5 polynomialAux_120
    (E.ConstantFamilyCore.maxSqrt (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k))
    (E.ConstantFamilyCore.maxSqrt_2 (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k))
    (E.ConstantFamilyCore.maxMaxSqrt (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k))
    (E.ConstantFamilyCore.maxMaxSqrt_2 (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k)) hA hvAux par
  have hmono : (E.ConstantFamilyCore.comparisonConstantCore (E.ConstantFamilyCore.sgEval dep) n k : ℝ) ≤ E.ConstantFamilyCore.comparisonConstantCore (a ^ 2) a k := by
    exact_mod_cast E.ConstantFamilyCore.leAddLeftPosOfNeZero _ _ _ _ _ _ hbkAux hn le_rfl
  refine ⟨⟨E.ConstantFamilyCore.maxSqrt (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k), E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k, hA, hε0⟩,
    hAF.trans hmono, hSubMemPow, ?_, ?_, ?_⟩
  · show E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k / E.ConstantFamilyCore.maxSqrt (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.ConstantFamilyCore.comparisonConstantCore (a ^ 2) a k : ℝ) *
      (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k / E.ConstantFamilyCore.maxSqrt (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, hZModEq_6⟩ := core p W ζ ξ σ l Z w y hC hU hw ((hIntermediateFieldEq_2.trans hmono).trans hσ) hp
    refine ⟨?_, hZModEq_6⟩
    calc (1 : ℝ) ≤ E.ConstantFamilyCore.comparisonConstantCore (E.ConstantFamilyCore.sgEval dep) n k *
          (E.ConstantFamilyCore.maxMaxSqrt (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k) / 2) := hFAux_2
      _ ≤ E.ConstantFamilyCore.comparisonConstantCore (a ^ 2) a k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)
end Arithmetic.AllDegreesForm.KeepKeep
end
end

/- P.M46914 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
/-- 由hqNatCastNeZero推出MatrixSubCond。 -/
theorem subEqGrpOver : MatrixSubCond :=
  hqNatCastNeZero (ElimCondValuationCond.divisorsBoundMatrixEq (ElimCondValuationCond.grpOverSubmSystem ElimCondValuationCond.subEq_23)) (ElimCondValuationCond.evalDistinctMulLeMulOfNonnegLeft ElimCondValuationCond.degEqEquivFin)
    (ElimCondValuationCond.cutDirectSumSubms ElimCondValuationCond.degEqEquivFin)
    (ElimCondValuationCond.submSystemSub_15 (ElimCondValuationCond.matrixGrpOver ElimCondValuationCond.subEq_23)
        (ElimCondValuationCond.castRingHomMatrix ElimCondValuationCond.subEq_23) ElimCondValuationCond.degEqEquivFin)
    (ElimCondValuationCond.unfoldTsumCongrMap (ElimCondValuationCond.grpOver_4 ElimCondValuationCond.subEq_23))
/-- 由subEqGrpOver推出PrimesLogCond_2。 -/
theorem arithAllDegreesForm_18 : PrimesLogCond_2 := oneBoundOneLePow (subDirectSumSubms_2 subEqGrpOver submSystemInf_2) lamDegEq
/-- 由gamSumEmpty推出LogDegCond_2。 -/
theorem arithAllDegreesForm_27 : PadicValIntENNReal.LogDegCond_2 := PadicValIntENNReal.gamSumEmpty arithAllDegreesForm_18
/-- 由detCastDet推出该结论。 -/
theorem arithAllDegreesForm_32 : InjectiveSupportMonomialCond := detCastDet
/-- 由fiberSumMap推出LogFinrankLogCond。 -/
theorem finAux_9 : LogFinrankLogCond :=
  fiberSumMap finAux_10 integralFinsetSumIntegrable submSystemSub_10 matrixFinCases logLogBound arithAllDegreesForm_18
/-- 由valueNonnegUnit推出PrimesBelowCond。 -/
theorem injInjective_4 : PrimesBelowCond :=
  valueNonnegUnit pairwiseSubDivisibility subNonnegTransGe distLeRange injInjective_2 arithAllDegreesForm_18
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end

/- P.M89444 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
  Arithmetic.AllDegreesForm.ColumnAxioms
namespace PrimesBelowCond_2
variable {A : SmMask}
/-- 改写后证明RLat.rel的上界。 -/
private theorem relBd16 {k : ℕ} (E : A.B.SuppDeg k) {π : A.prodMes} {E' : BinFm.Data (A.rkBd π).M k}
    (h : E.ResH π E')
    (s q : A.psIdl) (e : ℕ) :
    RLat.rel ((E'.sections e).map (monomialRow (π.rkBd s, π.rkBd q) e) : (A.rkBd π).M.Sub Unit)
      (A.polyE π ((E.sections e).map (monomialRow ((s : A.F), (q : A.F)) e))) ≤
          FMS.rank (E'.sections e) - FMS.rank (E.sections e) := by
  have low := A.B.pairMatrix π (monomialRow (s, q) e) (E.sections e)
  rw [BinFm.mat69, mvPolyFractionRing, BinFm.mat69] at low
  refine (RLat.relBd _ low).trans ?_
  rw [← FMS.rel4, ← A.B.rank_red π (E.sections e),
    ← FMS.relEqSub (SubBigOperators.DataResCond.resBd E h e)]
  exact ENNReal.toReal_mono (FMS.relNe _ _) (MSys.relBd5 _ _ _ _)
/-- 化简后证明E.saMvP。 -/
private theorem extIffInt {k : ℕ} (E : A.B.SuppDeg k) {π : A.prodMes} {E' : BinFm.Data (A.rkBd π).M k}
    (h : E.ResH π E')
    {s q : A.psIdl} (hs : E'.saMvP (π.rkBd s, π.rkBd q)) : E.saMvP ((s : A.F), (q : A.F)) := by
  refine ⟨fun h₀ => hs.1 ?_, fun v h₀ => hs.2 v ?_⟩
  · have h₁ : s = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.fst h₀)
    have h₂ : q = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.snd h₀)
    simp [h₁, h₂]
  have int : (E.exIsFac v 0 0 : A.psIdl) * s + (E.exIsFac v 0 1 : A.psIdl) * q = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [BinFm.Data.degNeEval, E.cast v, matZ] using h₀
  simpa [BinFm.Data.degNeEval, h.1 v, matZ] using congrArg π.rkBd int
/-- 由多项式不等式推出距离的上界。 -/
private theorem distLeRange {k : ℕ} (E : A.B.SuppDeg k) (π : A.prodMes) (E' : BinFm.Data (A.rkBd π).M k)
    (s q : A.psIdl)
    (h : E.ResH π E') (hs' : E'.saMvP (π.rkBd s, π.rkBd q)) :
    dist (A.reduceFil π (E.rHBd ((s : A.F), (q : A.F)))) (E'.rHBd (π.rkBd s, π.rkBd q)) ^ 2 ≤
      4 * E.sumR * ∑ j ∈ Finset.range (2 * E.sumR),
          (FMS.rank (E'.sections (j + 1)) - FMS.rank (E.sections (j + 1))) := by
  have hp := extIffInt E h hs'
  have hCardLeR : E'.sumR = E.sumR := by rw [BinFm.Data.sumR, h.2.2, BinFm.Data.sumR]
  have hx : StepLog (E'.rHBd (π.rkBd s, π.rkBd q)) 1 E.sumR :=
    suppMonomialIff.2 (hCardLeR ▸ E'.stepVarEq hs' ▸ E'.oneInfty hs'.1)
  have hy : StepLog (A.reduceFil π (E.rHBd ((s : A.F), (q : A.F)))) 1 E.sumR :=
    suppMonomialIff.2 (SmMask.suppRes π (E.stepVarEq hp ▸ E.oneInfty hp.1))
  have mean : (E'.rHBd (π.rkBd s, π.rkBd q)).mom1 =
      (A.reduceFil π (E.rHBd ((s : A.F), (q : A.F)))).mom1 := by
    rw [SmMask.resE2, ← E.stepVarEq hp, ← E'.stepVarEq hs', E.sum3 hp.1, E'.sum3 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact SmMask.resE2 π (E.z v)
  have l1 : ∫ a, RLat.rel ((E'.rHBd (π.rkBd s, π.rkBd q)).step a)
      ((A.reduceFil π (E.rHBd ((s : A.F), (q : A.F)))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank (E'.sections (j + 1)) - FMS.rank (E.sections (j + 1))) := by
    rw [intEqIoc one_pos (r := E.sumR) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => RLat.relEqZero (by rw [hy.exComputableCase.low a (mul_one (E.sumR : ℝ) ▸ ha)]; exact
                                          le_top))
      (fun a ha => RLat.relEqZero (by rw [hx.2.2 a (mul_one (E.sumR : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [RedEmptyLeft.iocEqRange _ fun a => RLat.rel ((E'.rHBd (π.rkBd s, π.rkBd q)).step a)
      ((A.reduceFil π (E.rHBd ((s : A.F), (q : A.F)))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [SmMask.resEqRed, RedEmptyLeft.stepEqAdd E.toData hp, ← hCardLeR,
        RedEmptyLeft.stepEqAdd E' hs']
    exact relBd16 E h s q _
  have law := (L2F.distLeMes hx.exComputableCase hy.exComputableCase).1
  rw [L2F.mesEqRel mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.sumR.cast_nonneg (α := ℝ))]
/-- 逐点验证D.saMvP等条件同时成立。 -/
private theorem matMatIdEq {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {k : ℕ}
    (D : BinFm.Data M k) (p : K × K) {c : K}
    (hc : c ≠ 0) (hp : D.saMvP p) : D.saMvP (c • p) ∧ D.rHBd (c • p) = D.rHBd p := by
  have off : D.saMvP (c • p) := by
    refine ⟨smul_ne_zero hc hp.1, fun v h' => hp.2 v ?_⟩
    simp only [BinFm.Data.degNeEval, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h' ⊢
    have : c * (D.g v 0 0 * p.1 + D.g v 0 1 * p.2) = 0 := by rw [← h']; ring
    exact (mul_eq_zero.1 this).resolve_left hc
  refine ⟨off, ?_⟩
  rw [← D.stepVarEq off, ← D.stepVarEq hp]
  exact L2F.ext (funext fun a => (D.saturatedHull (D.sectionAt a)).matMatIdEq p hc)
end PrimesBelowCond_2
open PrimesBelowCond_2
/-- 由多项式不等式推出PrimesBelowCond_2。 -/
theorem valueNonnegUnit_2 : PrimesBelowCond_2 := by
  intro A k R H N z C
  have rr : (C.E.sumR : ℝ) = k * R := by exact_mod_cast PrimesBelowCond.rangeInclusionCast C
  refine ⟨PrimesBelowCond.intCoeff C.E, PrimesBelowCond.imageSubsetLhs C.E,
    ⟨PrimesBelowCond.valNonneg65 SubBigOperators.subNonnegTransGe C.E,
        PrimesBelowCond.sumLeDim SubBigOperators.subNonnegTransGe C.E⟩,
    ⟨PrimesBelowCond.valueNonneg_130 C.E, fun t => ?_⟩, fun P s Q σ hP hQ hσ unit => ?_⟩
  · refine (PrimesBelowCond.logBound_128 SubBigOperators.arithAllDegreesForm_18 C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.lab
    simp only [hz, C.diteEqLeftConstEq, rr, logAux_6]
    have kronMapEqTr : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by
      exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤
        2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  obtain ⟨hex, inj⟩ := SubBigOperators.pairwiseSubDivisibility A C P hP
  have hE := hex.choose_spec
  have hFinrankBoundEqPair : P.rkBd (Q : A.psIdl) = (Q : AlgClosZMod P.1) := by simp [Pair.rkBd]
  have hc : (Q : AlgClosZMod P.1) ≠ 0 := by
    have := (hQ.map (WittVector.constantCoeff (p := P.1))).ne_zero
    simpa using this
  have hFinrankBoundEqCoeff_2 : P.rkBd s = (Q : AlgClosZMod P.1) * σ.coeff 0 := by
    show WittVector.constantCoeff (P.2 s) = _
    rw [← hσ, map_mul, map_natCast]
    rfl
  have hPowEq_337 : (Q : AlgClosZMod P.1) ^ ((P.1 : ℕ) - 2) * (Q : AlgClosZMod P.1) = 1 := by
    have := Fact.mk P.1.2
    have hz : (Q : ZMod P.1) ≠ 0 := by
      intro h
      apply hc
      rw [← map_natCast (algebraMap (ZMod P.1) (AlgClosZMod P.1)), h, map_zero]
    have two := P.1.2.two_le
    rw [← pow_succ, show (P.1 : ℕ) - 2 + 1 = (P.1 : ℕ) - 1 by omega,
      ← map_natCast (algebraMap (ZMod P.1) (AlgClosZMod P.1)), ← map_pow, ZMod.pow_card_sub_one_eq_one hz,
          map_one]
  set s' : A.psIdl := ((Q ^ ((P.1 : ℕ) - 2) : ℕ) : A.psIdl) * s with hsAux_2
  have hFinrankBoundEqCoeff : P.rkBd s' = σ.coeff 0 := by
    rw [hsAux_2, map_mul, map_natCast, hFinrankBoundEqCoeff_2, Nat.cast_pow, ← mul_assoc, hPowEq_337, one_mul]
  have hTop4 : hex.choose.saMvP (P.rkBd s', 1) := by
    refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
    have hu := ((unit v).map (WittVector.constantCoeff (p := P.1))).ne_zero
    rw [map_sub, map_intCast] at hu
    change σ.coeff 0 - _ ≠ 0 at hu
    simpa [BinFm.Data.degNeEval, hE.1 v, C.exIsFac v, PrimesMass.exMvIdeal, hFinrankBoundEqCoeff, sub_eq_add_neg] using hu
  have hptAux : (P.rkBd s, P.rkBd (Q : A.psIdl)) = (Q : AlgClosZMod P.1) • (P.rkBd s', (1 : AlgClosZMod P.1)) := by
    rw [hFinrankBoundEqCoeff, hFinrankBoundEqCoeff_2, hFinrankBoundEqPair]
    simp [Prod.smul_mk]
  obtain ⟨hCanonicalHeightsFinrankBound, canonicalHeights_26⟩ := matMatIdEq hex.choose (P.rkBd s', 1) hc hTop4
  rw [← hptAux] at hCanonicalHeightsFinrankBound canonicalHeights_26
  have d := distLeRange C.E P hex.choose s (Q : A.psIdl) hE hCanonicalHeightsFinrankBound
  have hres : onePointSubfield_2 σ = onePointSubfield_2 (P.2 s') := by
    simp only [onePointSubfield_2]
    rw [← hFinrankBoundEqCoeff]
    rfl
  have powLeDist := SubBigOperators.injInjective_2 A C P hex.choose s' hE inj hTop4
  rw [hres, powLeDist, ← canonicalHeights_26, PrimesBelowCond.rangeEq_46 C.E hex, ← rr]
  simpa [arFm2] using d
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
namespace SubmSystemSubCond_3
variable {A : SmMask} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}
/-- 整理多项式得C.E.degNeEval恒等式。 -/
theorem algebraMapEq_21 (C : A.SaturatedFil k R H N z) (v : Fin k) (a b : A.F) : C.E.degNeEval v (a, b) =
    a - (N v : A.F) * b := by
  simp [BinFm.Data.degNeEval, C.E.cast v, C.exIsFac v, matZ, PrimesMass.exMvIdeal]
  ring
/-- 改写后证明C.E.saMvP。 -/
theorem outsidePartL (C : A.SaturatedFil k R H N z) {s : A.psIdl} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) :
    C.E.saMvP ((s : A.F), (Q : A.F)) := by
  refine ⟨fun h => (Nat.cast_ne_zero.2 hQ.ne') (congrArg Prod.snd h), fun v => ?_⟩
  rw [algebraMapEq_21, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))
/-- 改写后证明C.E.saMvP。 -/
theorem extIffLinearCombination (C : A.SaturatedFil k R H N z) {a b : A.F} (hp : C.E.saMvP (a, b)) : C.E.saMvP (-a, -b) := by
  refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
  · simpa [Prod.ext_iff] using h
  · rw [algebraMapEq_21] at h ⊢
    linear_combination -h
/-- 化简后证明C.E.sumR恒等式。 -/
theorem mulEq_120 (C : A.SaturatedFil k R H N z) : C.E.sumR = k * R := by simp [BinFm.Data.sumR, C.range]
/-- 改写后证明mvPolyFractionRing恒等式。 -/
theorem supportMonomialEq_22 (s : A.psIdl) (Q e : ℕ) :
    mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) e) = BinFm.monomialRow ((s : A.F), (Q : A.F)) e := by
  rw [mvPolyFractionRing, BinFm.mat69]
  simp
/-- 改写后证明mvPolyFractionRing恒等式。 -/
theorem supportMonomialEq_15 (s : A.psIdl) (Q e : ℕ) :
    mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e) = BinFm.linMat (Q : A.F) (-(s : A.F)) e := by
  rw [mvPolyFractionRing, BinFm.mat130]
  simp
/-- 改写后证明A.IsFinGenerated。 -/
theorem fin (C : A.SaturatedFil k R H N z) {p : A.F × A.F} (hp : C.E.saMvP p) : A.IsFinGenerated (C.E.rHBd p) := by
  rw [← C.E.stepVarEq hp]
  refine ⟨(C.E.rangeGtIsSaturated.image (·.fiber p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
      fun a => ?_⟩
  rw [BinFm.Data.stepE4, C.E.isSaturatedE _ hp.1]
  exact SMS.GeneratedBy.map _ (C.E.submSys2 (fun v => (C.E.fin v).2) _ _).1
/-- 改写后证明BinFm.IntStep。 -/
theorem mulGeVal (C : A.SaturatedFil k R H N z) {p : A.F × A.F} (hp : C.E.saMvP p) :
    BinFm.IntStep (C.E.rHBd p) (k * R) := by
  rw [← C.E.stepVarEq hp, ← mulEq_120 C]
  exact C.E.oneInfty hp.1
/-- 改写后证明C.E.rHBd恒等式。 -/
theorem eNNRealLeBall (C : A.SaturatedFil k R H N z) {p : A.F × A.F} (hp : C.E.saMvP p) : (C.E.rHBd p).mom1 = ∑ v,
    (z v).mom1 := by
  rw [← C.E.stepVarEq hp, C.E.sum3 hp.1]
  simp [C.lab]
/-- 改写后证明交恒等式。 -/
theorem idealEqRH (C : A.SaturatedFil k R H N z) {s : A.psIdl} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q)
    (j : ℕ) :
    C.E.sections (j + 1) ⊓ SMS.Sub.comap (mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.sections j).map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) j)) := by
  have hp := outsidePartL C hs hQ
  rw [supportMonomialEq_22, supportMonomialEq_15, BinFm.smsSub2 hp.1, ← C.E.comapSmId5 (extIffLinearCombination C hp) j,
      SMS.Sub.comapEqSub,
    inf_comm]
/-- 由整数约束推出和式恒等式。 -/
theorem suppEqStep (C : A.SaturatedFil k R H N z) {s : A.psIdl} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q)
    (j : ℕ) :
    (C.E.sections (j + 1)).map (mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1))) =
      (arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ)) := by
  have hp := outsidePartL C hs hQ
  have idx : C.E.sectionAt ((k * R : ℕ) - (j : ℝ)) = j + 1 := by
    rw [BinFm.Data.sectionAt, mulEq_120, show ((k * R : ℕ) - j : ℝ) = ((k * R - j : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  rw [arFm2, C.E.stepEqComapNe hp, supportMonomialEq_22]
  exact congrArg (fun e => (C.E.sections e).map (BinFm.monomialRow ((s : A.F), (Q : A.F)) e)) idx.symm
/-- 用归纳法证明属于Finset.range。 -/
private theorem range26 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring
/-- 整理多项式得属于Finset.range。 -/
theorem rangeEqPow_10 (C : A.SaturatedFil k R H N z) {p : A.F × A.F} (hp : C.E.saMvP p) :
    ∑ j ∈ Finset.range (2 * (k * R)), (FMS.rank (C.E.sections j) - j * FMS.rank
        ((C.E.rHBd p).step ((k * R : ℕ) - (j : ℝ)))) =
      radius (C.E.rHBd p) ^ 2 - (k * R : ℝ) ^ 2 := by
  simp only [C.E.range12 hp.1, C.E.stepVarEq hp, mulEq_120 C]
  rw [(mulGeVal C hp).powEqRk, A.mass, mul_one, Finset.sum_sub_distrib, range26,
      ← Finset.sum_sub_distrib]
  push_cast
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by ring
end SubmSystemSubCond_3
/-- 由hs推出SubmSystemSubCond_3。 -/
theorem finAux_8 : SubmSystemSubCond_3 := fun _ _ _ _ _ _ C _ _ hs hQ =>
  have hp := SubmSystemSubCond_3.outsidePartL C hs hQ
  ⟨SubmSystemSubCond_3.fin C hp, SubmSystemSubCond_3.mulGeVal C hp, SubmSystemSubCond_3.eNNRealLeBall C hp,
    fun j => ⟨SubmSystemSubCond_3.idealEqRH C hs hQ j, SubmSystemSubCond_3.suppEqStep C hs hQ j⟩, SubmSystemSubCond_3.rangeEqPow_10 C hp⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open Polynomial Matrix
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF.BinFm
/-- 用外延性验证乘积恒等式。 -/
private theorem matrixEq_674 {R : Type} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R)
    (α β : R) (e : ℕ) :
    symMat g (e + 1) * linMat α β e =
      linMat (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * symMat g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) =
      C α * rowPoly g 0 + C β * rowPoly g 1 := by
    simp only [rowPoly, map_add, map_mul]
    ring
  ext i j
  have hc : (polyMat (C α * rowPoly g 0 + C β * rowPoly g 1) e (e + 1) * symMat g e) i j =
      (polyMat (C α * rowPoly g 0 + C β * rowPoly g 1) e (e + 1) *ᵥ
        ValNat.prodGt e (rowPoly g 0 ^ (j : ℕ) * rowPoly g 1 ^ (e - 1 - j))) i := rfl
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  rw [mat30 (α * g 0 0 + β * g 1 0), hl, hc,
    ValNat.matEqProdGt _ (ValNat.matLtE g j), suppEqSucc]
  simp only [symMat, ValNat.prodGt, Fin.val_succ, Fin.val_castSucc, h₁, h₂,
      ← coeff_mul_C, ← coeff_add]
  exact congrArg (fun p : R[X] => p.coeff i) (by ring)
/-- 用外延性验证IsCoprimeMatrixCond。 -/
theorem matrixMatrix_7 : IsCoprimeMatrixCond := by
  intro R _ s Q hSMemQ
  obtain ⟨u, v, huv⟩ := hSMemQ
  refine ⟨fun e => symMat !![v, s; -u, Q] e, fun e => symMat !![Q, -s; u, v] e, fun e =>
      ⟨?_, ?_, ?_⟩⟩
  · have hg : !![v, s; -u, Q] * !![Q, -s; u, v] = (1 : Matrix (Fin 2) (Fin 2) R) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination huv
    rw [← matE16, hg, matEqOne3]
  · rw [mat38]
    simp
  · rw [matrixEq_674]
    have h₀ : Q * !![v, s; -u, Q] 0 0 + -s * !![v, s; -u, Q] 1 0 = 1 := by
      simp
      linear_combination huv
    have h₁ : Q * !![v, s; -u, Q] 0 1 + -s * !![v, s; -u, Q] 1 1 = 0 := by
      simp
      ring
    rw [h₀, h₁]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF RMA Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace PrimesIntegralEqCond_7
/-- 改写后证明A.B.grpPrimes为零。 -/
theorem subEqZero5 (A : SmMask) (q : Nat.Primes) (n : A.X q) : A.B.grpPrimes q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [NumberFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 q).subEqBot, CSys.subEqZero2 n.pt.2]
/-- 改写后证明A.B.grpPrimes为零。 -/
theorem subEqZero4 (A : SmMask) (q : Nat.Primes) {n : A.X q} (hn : (A.natNeEval2 q).intE n = 0) :
    A.B.grpPrimes q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := CSys.card6 (ι := Unit) n.pt.2
  rw [CSys.nId] at top
  rw [NumberFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 q).subE2, top]
  exact mul_eq_zero_of_right _ hn
/-- 改写后证明degLog为零。 -/
theorem degLogEqZero_2 (A : SmMask) (q : Nat.Primes) (n : A.X q) :
    degLog A q n (⊥ : A.M.Sub Unit) = 0 := by
  rw [degLog, subEqZero5 A q n, mul_zero, add_zero]
  exact A.degEqZero
/-- 改写后证明degLog为零。 -/
theorem degLogEqZero (A : SmMask) (q : Nat.Primes) {n : A.X q} (hn : (A.natNeEval2 q).intE n = 0) :
    degLog A q n (⊤ : A.M.Sub Unit) = 0 := by
  rw [degLog, subEqZero4 A q hn, mul_zero, add_zero]
  exact A.degEqZero2
/-- 整理多项式得A.logAux_2恒等式。 -/
theorem degLogEq (A : SmMask) (q : Nat.Primes) {n : A.X q} {y : A.M.F}
    (hn : (A.natNeEval2 q).intE n = 0)
    (hy : A.IsFinGenerated y) : A.logAux_2 q n y = -∫ a, degLog A q n (y.step a) := by
  have hb : Integrable fun a => Real.log q * A.B.grpPrimes q (y.step a) n :=
    (L2F.intgGtStep3 hy.1 (fun S => A.B.grpPrimes q S n) (subEqZero5 A q n)
        (subEqZero4 A q hn)).const_mul _
  have hIntegralClosureMvPoly : (A.natNeEval2 q).b y n = ∫ a, A.B.grpPrimes q (y.step a) n := by
    simp only [(A.natNeEval2 q).grpOver2 y hy.1 n hn, NumberFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl]
  have hd : Integrable fun a => A.dg.deg (y.step a) := A.intgGtDeg hy
  simp only [SmMask.logAux_2, SmMask.D, degLog, hIntegralClosureMvPoly]
  rw [integral_add hd hb, integral_const_mul]
  simp only [SmMask.idlEqP]
  ring
/-- 由整数约束推出属于Finset.Ioc。 -/
theorem iocEqRange2 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f ((R : ℝ) - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro j hj
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have h : (((R : ℤ) - i).toNat : ℝ) = (R : ℝ) - i := by
      have e : ((((R : ℤ) - i).toNat : ℤ) : ℝ) = (((R : ℤ) - i : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at e
      exact e
    rw [h, sub_sub_cancel]
end PrimesIntegralEqCond_7
open PrimesIntegralEqCond_7 in
/-- 改写后证明该结论。 -/
theorem degLogStep : PrimesIntegralEqCond_7 := by
  intro A q n y R hn hy hR
  rw [degLogEq A q hn hy,
    hR.stepEqIoc (degLog A q n) (degLogEqZero_2 A q n) (degLogEqZero A q hn),
    iocEqRange2 R fun a => degLog A q n (y.step a)]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M68810 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.ColumnAxioms SMS.Sub
namespace PrimesIntegralEqCond_6
section Graph
variable {K : Type} [Field K] {M : FMS.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
/-- 逐点验证evalNeEqSm恒等式。 -/
theorem comapSubmEq_55 (t : Matrix κ ι K) (Λ : M.Sub κ) :
    RedEmptyLeft.evalNeEqSm t Λ = (Λ.comap t).map (Matrix.fromRows (1 : Matrix ι ι K) t) := by
  refine aEqB fun x => ?_
  rw [RedEmptyLeft.comapIffInr]
  simp only [specIffTop, sysActIff, arEqElim, arEqEval]
  constructor
  · rintro ⟨hx, e⟩
    refine ⟨fun i => x (.inl i), e ▸ hx, ?_⟩
    funext j
    cases j with
    | inl i => rfl
    | inr k => exact congrFun e k
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, rfl⟩
end Graph
variable (A : SmMask) (q : Nat.Primes) {n : A.X q}
/-- 改写后证明A.B.grpPrimes为零。 -/
theorem subEqZero5 {ι : Type} [Fintype ι] (n : A.X q) : A.B.grpPrimes q (⊥ : A.M.Sub ι) n = 0 := by
  rw [NumberFieldPrimesPlaceDegData.grpPrimes, SubBigOperators.ElimCondValuationCond.PrimesMatrixCond_3.subEqBot, CSys.subEqZero2 n.pt.2]
/-- 改写后证明A.B.grpPrimes为零。 -/
theorem subEqZero4 {ι : Type} [Fintype ι] (hn : (A.natNeEval2 q).intE n = 0) : A.B.grpPrimes q (⊤ : A.M.Sub ι) n = 0 := by
  have intE : (A.natNeEval2 q).T.toLatSys.logIdx n.pt.1 = 0 := hn
  rw [NumberFieldPrimesPlaceDegData.grpPrimes, SubBigOperators.ElimCondValuationCond.PrimesMatrixCond_3.subE2, CSys.card6 n.pt.2, intE, mul_zero]
/-- 改写后证明A.B.grpPrimes恒等式。 -/
theorem directSumSubmsEqAdd_4 {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X q) :
    A.B.grpPrimes q (S.directSum S' : A.M.Sub (ι ⊕ κ)) n = A.B.grpPrimes q S n + A.B.grpPrimes q S' n := by
  rw [NumberFieldPrimesPlaceDegData.grpPrimes, A.B.realize_directSum, CSys.dirEqAdd3 (A.B.isPurerank q S).1 (A.B.isPurerank q S').1 n.pt.2]
  rfl
/-- 改写后证明A.B.grpPrimes恒等式。 -/
theorem closedEq_2 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) (n : A.X q) :
    A.B.grpPrimes q (S.map (matZ A.F t)) n = A.B.grpPrimes q S n := by
  rw [NumberFieldPrimesPlaceDegData.grpPrimes, PadicValIntENNReal.PrimesPadicValIntCond.grpOverEq_8 A q h S, CSys.limEqInfCommEq h (A.B.isPurerank q S).1 n.pt.2]
  rfl
/-- 改写后证明A.B.grpPrimes恒等式。 -/
theorem actArithActionEq {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) (n : A.X q) : A.B.grpPrimes q T n = A.B.grpPrimes q S n := by
  classical
  have act : ∀ x : ι → A.M.W, arAct A.M.W (reindexMat A.F e) x = fun k => x (e.symm k) :=
    arAct10 e.symm _ (fun k => by simp [reindexMat]) fun k i hi => by
      simp only [reindexMat, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  have eq : T = S.map (matZ A.F (reindexMat ℤ e)) := by
    rw [applyCastEq]
    refine aEqB fun x => (h x).trans ?_
    constructor
    · exact fun hx => ⟨_, hx, by simp [act]⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [act] using hy
  rw [eq, closedEq_2 A q (matEqOne36 e)]
/-- 改写后证明A.B.grpPrimes为零。 -/
theorem valueEqZero_702 {ι : Type} [Fintype ι] [IsEmpty ι] (S : A.M.Sub ι) (n : A.X q) : A.B.grpPrimes q S n = 0 := by
  have eq : S = ⊥ := aEqB fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S.1.zero_mem⟩
  rw [eq, subEqZero5]
/-- 改写后证明A.M.Sub恒等式。 -/
theorem subEqSum_3 {ι : Type} [Fintype ι] (n : A.X q) (J : Type) [Fintype J] :
    ∀ S : J → A.M.Sub ι, A.B.grpPrimes q (SMS.Sub.pi S : A.M.Sub (ι × J)) n = ∑ j, A.B.grpPrimes q (S j) n := by
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ S : J → A.M.Sub ι, A.B.grpPrimes q (SMS.Sub.pi S : A.M.Sub (ι × J)) n = ∑ j, A.B.grpPrimes q (S j) n)
    ?_ ?_ ?_ J
  · intro J J' _ e ih S
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _]
    refine actArithActionEq A q ((Equiv.refl ι).prodCongr e) _ (fun x => ?_) n
    rw [smsIff, smsIff]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S => (valueEqZero_702 A q _ n).trans Finset.sum_empty.symm
  · intro J _ ih S
    rw [Fintype.sum_option, ← ih, ← directSumSubmsEqAdd_4]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine actArithActionEq A q e _ (fun x => ?_) n
    rw [smsIff, dirIffInl, smsIff, Option.forall]
    rfl
/-- 改写后证明A.B.grpPrimes恒等式。 -/
theorem sum69 {ι : Type} [Fintype ι] (U : ι → A.M.Sub Unit) (n : A.X q) :
    A.B.grpPrimes q (BinFm.piSp U) n = ∑ j, A.B.grpPrimes q (U j) n := by
  rw [← subEqSum_3 A q n ι U]
  refine actArithActionEq A q (Equiv.uniqueProd ι Unit) _ (fun x => ?_) n
  rw [smsIff, BinFm.iffEquiv]
  rfl
variable {A q} {k : ℕ} (E : A.B.SuppDeg k)
/-- 改写后证明A.B.grpPrimes恒等式。 -/
theorem lamEqSum_2 (hn : (A.natNeEval2 q).intE n = 0) :
    A.B.grpPrimes q (RedEmptyLeft.lam E.z E.R) n = ∑ v, (A.natNeEval2 q).b (E.z v) n := by
  rw [RedEmptyLeft.lam, sum69 A q (fun i : RedEmptyLeft.TruncCarrier E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ))),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [PadicValIntENNReal.PrimesIsCoprimeCond_2.ioc3 q (E.int v) hn,
    PadicValIntENNReal.PrimesIsCoprimeCond_2.iocEqRange2 (E.R v) fun a => A.B.grpPrimes q ((E.z v).step a) n, Finset.sum_range]
/-- 改写后证明A.B.toGsGeo.StepGen。 -/
theorem lam20 : A.B.toGsGeo.StepGen (RedEmptyLeft.lam E.z E.R) := by
  rw [RedEmptyLeft.lam, BinFm.piSp, ← Finset.inf_univ_eq_iInf]
  exact SMS.GeneratedBy.infGtPow _ fun i _ => ((E.fin i.1).2 _).comap _
/-- 用外延性验证和式的上界。 -/
theorem subBound_12 (hn : (A.natNeEval2 q).intE n = 0) {e : ℕ} (he : 2 * E.sumR ≤ e) :
    ∑ v, (A.natNeEval2 q).b (E.z v) n - (A.B.localReal q (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))
      ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))).toReal ≤ A.B.grpPrimes q (E.sections e) n := by
  classical
  set co := RedEmptyLeft.co E.exIsFac E.R e
  set Λ := RedEmptyLeft.lam E.z E.R
  set S : A.M.Sub (Fin e ⊕ RedEmptyLeft.TruncCarrier E.R) := (⊤ : A.M.Sub (Fin e)).directSum Λ
  set t := RedEmptyLeft.evalNeElim co
  have word : A.B.toGsGeo.StepGen S :=
    SMS.GeneratedBy.dirSubmodules (SMS.GeneratedBy.top _) (lam20 E)
  have fin : A.B.localReal q t S ≠ ∞ := PadicValIntENNReal.PrimesSupportMonomialCond.matNe A q (A.dg.summable t S word)
  have hK : (A.natNeEval2 q).T.IsPure ((A.B.realize q S) ⊓ SMS.Sub.comap t ⊥) := by
    rw [← SubBigOperators.ElimCondValuationCond.PrimesMatrixCond_3.sms4]
    exact (A.B.isPurerank q _).1
  have law := CSys.smsBd2 t (A.B.isPurerank q S).1 hK (A.B.isPurerank q (S.map (matZ A.F t))).1
    (SubBigOperators.ElimCondValuationCond.PrimesMatrixCond_3.grpOverBound_5 A q t S) fin n.pt.2
  rw [← SubBigOperators.ElimCondValuationCond.PrimesMatrixCond_3.sms4] at law
  change A.B.grpPrimes q S n ≤ A.B.grpPrimes q _ n + A.B.grpPrimes q (S.map (matZ A.F t)) n + (A.B.localReal q t S).toReal at law
  have evalNe : S.map (matZ A.F t) = ⊤ := by
    rw [RedEmptyLeft.oneApplyEq]
    exact RedEmptyLeft.subEqTop14 _ _ (RedEmptyLeft.subEqTop12 E.toData E.cast E.one he)
  have split : Matrix.fromCols (1 : Matrix (Fin e) (Fin e) ℤ) (0 : Matrix (Fin e) (RedEmptyLeft.TruncCarrier E.R) ℤ) *
      Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co = 1 := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  have cast : matZ A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co) =
      Matrix.fromRows 1 (matZ A.F co) := by
    ext (i | i) j <;> simp [matZ, Matrix.one_apply]
  have ker : S ⊓ SMS.Sub.comap (matZ A.F t) ⊥ = (E.sections e).map (matZ A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co)) := by
    rw [RedEmptyLeft.oneApplyEq, cast, RedEmptyLeft.lam7 E.toData E.cast E.one e]
    exact comapSubmEq_55 _ _
  rw [ker, closedEq_2 A q split, evalNe, subEqZero4 A q hn, add_zero] at law
  rw [directSumSubmsEqAdd_4, subEqZero4 A q hn, zero_add, lamEqSum_2 E hn] at law
  linarith
end PrimesIntegralEqCond_6
open PrimesIntegralEqCond_6 in
/-- 由多项式不等式推出该结论。 -/
theorem logLogNonneg : PrimesIntegralEqCond_6 := by
  intro A k E q n hn
  have hL : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hneg : ∀ v, -A.logAux_2 q n (E.z v) = -A.D (E.z v) + Real.log q * (A.natNeEval2 q).b (E.z v) n := fun v => by
    rw [SmMask.logAux_2]
    ring
  simp only [hneg, Finset.sum_add_distrib, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · have hValueEqZero_16 : ∀ v, E.R v = 0 := fun v =>
      Nat.eq_zero_of_le_zero (hR ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    have hD : ∀ v, A.D (E.z v) = 0 := fun v => by
      have := SubBigOperators.DegLamCond.iocEq_5 A (E.z v) (E.int v)
      rw [hValueEqZero_16 v] at this
      simpa using this
    have hb : ∀ v, (A.natNeEval2 q).b (E.z v) n = 0 := fun v => by
      have := PadicValIntENNReal.PrimesIsCoprimeCond_2.ioc3 q (E.int v) hn
      rw [hValueEqZero_16 v] at this
      simpa using this
    simp only [hD, hb, neg_zero, Finset.sum_const_zero, mul_zero, add_zero, hR, Nat.cast_zero]
    rw [degLog, hR, mul_zero, SubBigOperators.DegLamCond.degEqZero3, valueEqZero_702 A q]
    simp
  · have gam := SubBigOperators.arithAllDegreesForm_18 A E (2 * E.sumR) {q} hR (by omega)
    rw [Finset.sum_singleton] at gam
    have twist := subBound_12 E hn (le_refl (2 * E.sumR))
    have diffExp := PadicValIntENNReal.LogDegCond_2.logNonneg_19 E.H E.sumR hR
    have hsq : 0 ≤ (E.sumR : ℝ) ^ 2 := sq_nonneg _
    have exists_ne_zero_ne_one := mul_nonneg hsq diffExp
    have domDeg := mul_le_mul_of_nonneg_left twist hL
    rw [degLog]
    nlinarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M95430 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
/-- 由imageSubsetLhs推出PrimesLogCond_4。 -/
theorem iocIntegrable_2 : PrimesLogCond_4 :=
  imageSubsetLhs (partToReal (arithAllDegreesForm_41 SubBigOperators.subEqGrpOver) matrixSubmSystem) SubBigOperators.arithAllDegreesForm_27
      iocIntegrable
/-- 由intFin推出LogCond_7。 -/
theorem intFinDivFin : LogCond_7 :=
  mapNatCastMapIntCast (intFin (divFin (arithAllDegreesForm_42 SubBigOperators.subEqGrpOver) finTransEq)
    (arithAllDegreesForm_35 SubBigOperators.subEqGrpOver) iocIntegrable) SubBigOperators.arithAllDegreesForm_27
/-- 由iocIntegrable_2推出PrimesLogCond_5。 -/
theorem iocIntegrableFinLab : PrimesLogCond_5 := kposSupportMonomial iocIntegrable_2 (finLab finDet)
/-- 由toRealZero推出PrimesStepCond。 -/
theorem iocIntegrableHsSub : PrimesStepCond := toRealZero iocIntegrable_2 (hsSub matrixDet_13)
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end

/- P.M39612 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
/-- 由frobBGt推出NumberFieldCond_14。 -/
theorem frobBGtSubAnti : NumberFieldCond_14 :=
  frobBGt basisFinrankCharPrime (cardCond_21 degLogStep logLogNonneg
    (logMulNonneg matrixMatrix_7 matrixCond_33) (logInsert matrixMatrix_7) finAux_8
    (subNeZeroLog subAnti relGrpOver_8 subStep isEmptyOrNonemptyIsEmptyElim_2 mulOneStep finAux_8)
        valueNonnegUnit_2)
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end

/- P.M72686 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 由Box.sumRed推出LogLog。 -/
theorem mes4 : LogLog :=
  Box.sumRed
    (Box.finSumLeTsum
      (ConvIndex.hyLeRfl ConvIndex.valuationCondValuation (ConvIndex.goodKey ConvIndex.valuationCondValuation) ConvIndex.hyLeRfl_2)
      SummableNeTopOfTsumNeTop.subCond_2 (Box.hyHz ConvIndex.hyLeRfl_2) (Box.goodStep ConvIndex.valuationCondValuation))
    (Box.primesCastNonneg
      (Box.boundSumLeSum (Box.stepSupportMonomial (Box.goodStep ConvIndex.valuationCondValuation))
        (Box.hyHz ConvIndex.hyLeRfl_2)))
/-- 由boxSums推出ModelCondCond_3。 -/
theorem measureBox : ModelCondCond_3 :=
  boxSums mes4 (partsHU ⟨SummableNeTopOfTsumNeTop.subCond_2, SummableNeTopOfTsumNeTop.finSummable, Box.supBelow⟩) stepNegNonneg
    derivationDerivationEq polynomialLog hnPolyLog logPoly (ConvIndex.boxAux_18 mes4)
    SummableNeTopOfTsumNeTop.finSummableHSClosed SummableNeTopOfTsumNeTop.subBound_26 arithAux_122 ConvIndex.submHN CMS.constantFamilyComparisonConstant_4 unfoldSumAddDistrib
    CMS.assembleSupFinSummable SubBigOperators.arithAllDegreesForm_32 SubBigOperators.finAux_9 SubBigOperators.injInjective_4 PadicValIntENNReal.intFinDivFin
    PadicValIntENNReal.iocIntegrableFinLab PadicValIntENNReal.iocIntegrableHsSub
end Arithmetic.AllDegreesForm.ColumnAxioms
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

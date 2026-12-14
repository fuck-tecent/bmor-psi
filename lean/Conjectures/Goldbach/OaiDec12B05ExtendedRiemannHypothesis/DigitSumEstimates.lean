import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ComparisonFrameExistence

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/DigitSum/Estimates.lean (part 1) -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Scalar estimates for accumulating digits

We use the manuscript's precision level at *each* index independently.
We don't need the additional reduction to just three circuits.
The tail is controlled directly: any polynomial in `log(k+log m)`
at depth `k = N - j ≥ 1` from the end
is absorbed by `c k + (log m)^(1/4)`, even leaving room for inexpensive
summation. We allow a bounded cumulative expenditure, charging both price
errors and log-width errors against the same `1/k^2` schedule.

`D` denotes the uniform digit size/error constant in `HasDigitCircuits`
(not a site). `Fits` says the width bounds can cover both initialization
and each step.

The estimates below use explicit deductions from the arithmetic comparison lemmas. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open Primes Real Filter

/- Extra digits, as in the paper. -/
def extra (m : ℕ) : ℕ := ⌊√(log m)⌋₊

/- A smaller log-width overhead. -/
def slack (m : ℕ) : ℝ := √(√(log m))

lemma slack_nonneg (m : ℕ) : 0 ≤ slack m :=
  sqrt_nonneg _

/- Credit at the start of step `j`: charge errors from that
step to the increment `credit (j + 1) - credit j`. -/
def credit (N j : ℕ) : ℝ := 2 / ((N : ℝ) - j + 1)

lemma credit_nonneg {N j : ℕ} (h : j ≤ N) : 0 ≤ credit N j :=
  div_nonneg (by norm_num) (add_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by norm_num))

lemma credit_end (N : ℕ) : credit N N = 2 := by simp [credit]

private lemma credit_step {N j : ℕ} (h : j < N) :
    credit N j + 1 / ((N : ℝ) - j) ^ 2 ≤ credit N (j + 1) := by
  have h' : (j : ℝ) + 1 ≤ N := by exact_mod_cast h
  unfold credit
  push_cast
  rw [← sub_sub, sub_add_cancel]
  have hpos : 0 < (N : ℝ) - j := by linarith
  field_simp
  linarith

/- Adding a vector/signal of log width `z` costs at most the credit increment. -/
lemma add_exp_le {N j : ℕ} (h : j < N) {w z : ℝ}
    (hz : z + log (((N : ℝ) - j) ^ 2) ≤ w) :
    exp (w + credit N j) + exp z ≤ exp (w + credit N (j + 1)) := by
  have ht : 0 < ((N : ℝ) - j) ^ 2 :=
    pow_pos (sub_pos.mpr (by exact_mod_cast h)) _
  let t := 1 / ((N : ℝ) - j) ^ 2
  have hz' : exp z ≤ exp (w + credit N j) * t := by
    dsimp [t]
    rw [← mul_div_assoc, mul_one, le_div_iff₀ ht]
    nth_rw 1 [← exp_log ht]
    rw [← Real.exp_add, exp_le_exp]
    exact hz.trans (le_add_of_nonneg_right (credit_nonneg h.le))
  calc
    _ ≤ exp (w + credit N j) + exp (w + credit N j) * t := by gcongr
    _ ≤ exp (w + credit N j) * exp t := by
      rw [← mul_one_add]
      gcongr
      linarith [Real.add_one_le_exp t]
    _ ≤ _ := by
      rw [← Real.exp_add, exp_le_exp, add_assoc]
      exact add_le_add le_rfl (credit_step h)

variable {sa : ScaleParams}

/- Pay one unit of normalized digit losses with a credit increment. -/
lemma credit_step_τ {q : ℕ} {s : Scale q sa} (d : Digit s) :
    credit s.N d.j + d.τ ≤ credit s.N (d.j + 1) := by
  apply le_trans _ (credit_step d.lt)
  rw [Digit.τ, ← one_div]
  have hk : 0 < (s.N : ℝ) - d.j := sub_pos.mpr (by exact_mod_cast d.lt)
  have hm : 1 ≤ (s.m : ℝ) := by exact_mod_cast s.m_pos
  have hr : (s.N : ℝ) - d.j ≤ d.r := by
    by_cases hd : d.low
    · rw [d.r_low hd]
      exact (sub_le_self _ (by positivity)).trans <|
        s.N_le.trans (pow_le_pow_right₀ hm (by decide))
    · rw [d.r_high hd]
      exact le_add_of_nonneg_right (Real.log_nonneg hm)
  refine add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) ?_)
  exact (pow_le_pow_left₀ hk.le hr 2).trans (pow_le_pow_right₀ d.one_le_r (by decide))

variable {K : Type} [Field K] [NumberField K]
variable (Q : DigitPrime K)

/- Log width of output `y`. -/
def outputWidth (m : ℕ) : ℝ :=
  ((m : ℝ) + extra m) * Q.c + 2 * Q.C + log 2

/- Log width for the accumulator `w`. -/
def accWidth (s : Scale Q.q sa) (j : ℕ) : ℝ :=
  s.N * Q.c + slack s.m + credit s.N j

/- Conditions ensuring that width bounds propagate. -/
structure Fits (D : ℕ) (s : Scale Q.q sa) : Prop where
  initial : outputWidth Q s.m ≤ accWidth Q s s.m
  step (d : Digit s) :
    exp (accWidth Q s d.j) +
      exp (d.j * Q.c + (if d.low then (s.m : ℝ) else 1) * (log d.R) ^ D) ≤
    exp (accWidth Q s (d.j + 1))

lemma initial_estimate {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ m : ℕ, b ≤ m →
      ((m : ℝ) + extra m) * c + C ≤ (m : ℝ) * b ^ 2 * c := by
  exact (let aux0_0 := @Internal.Event.empty ℝ atTop;
      let aux0_1 := @Internal.Event.merge ℝ atTop aux0_0 aux0_0;
      let aux0_2 := @Internal.Event.merge ℝ atTop aux0_1 aux0_1;
      @Internal.enter ℝ atTop (fun premise1 => ∀ (m : ℕ), premise1 ≤ ↑m → (↑m + ↑⌊√(log ↑m)⌋₊) * c + C ≤ ↑m * premise1 ^ 2 * c)
          (@Internal.Event.merge ℝ atTop aux0_0 (@Internal.Event.merge ℝ atTop (@Internal.Event.merge ℝ atTop
          (@Internal.Event.merge ℝ atTop (@Internal.Event.merge ℝ atTop (@Internal.Event.mk ℝ atTop
          (fun premise1 => @Asym.Wide false (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2))
          (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false c)) (@Asym.costOf 1048576 C))) 3 premise1) (@Asym.realTop false
          (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) (@Asym.envelope
          (@Asym.costOf 1048576 (@Rules.L false c)) (@Asym.costOf 1048576 C))) 3 ℝ atTop (fun premise1 => premise1)
          (@Asym.idTendsto ℝ atTop))) aux0_0) aux0_1) aux0_2) (@Internal.Event.merge ℝ atTop aux0_2 aux0_2)))
          (fun premise1 => fun premise2 => fun premise3 => fun premise4 => Classical.byContradiction
          (fun premise5 => let aux5_0 : ℝ := (↑premise3 * premise1 ^ 2 * c : ℝ);
      let aux5_1 : ℝ := @Rules.L false aux5_0;
      let aux5_2 : ℝ := (c * ↑premise3 : ℝ);
      let aux5_3 : ℝ := @Rules.L false aux5_2;
      let aux5_4 : ℝ := (↑premise3 * premise1 ^ 2 : ℝ);
      let aux5_5 := @Rules.mul_rules false aux5_4 c;
      let aux5_6 := @Rules.mul_rules false ((↑premise3 : ℝ)) (premise1 ^ 2);
      let aux5_7 : ℝ := @Asym.costOf 1048576 1;
      let aux5_8 : ℝ := @Asym.costOf 1048576 2;
      let aux5_9 : ℝ := @Asym.envelope aux5_7 aux5_8;
      let aux5_10 : ℝ := @Asym.costOf 1048576 (@Rules.L false c);
      let aux5_11 : ℝ := @Asym.costOf 1048576 C;
      let aux5_12 : ℝ := @Asym.envelope aux5_10 aux5_11;
      let aux5_13 : ℝ := @Asym.envelope aux5_9 aux5_12;
      let aux5_14 := @Asym.envelopeLeft aux5_13 aux5_9 aux5_12 (@RealTerm.reflex aux5_13);
      let aux5_15 := @Internal.here ℝ atTop (fun premise6 => @Asym.Wide false (@Asym.envelope (@Asym.envelope
          (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false c))
          (@Asym.costOf 1048576 C))) 3 premise6) (@Asym.realTop false aux5_13 3 ℝ atTop (fun premise6 => premise6)
          (@Asym.idTendsto ℝ atTop)) premise1 premise2.1.2.1.1.1.1;
      let aux5_16 := @chainWS ((0 : ℝ)) aux5_13 premise1 (@RealTerm.weaken ((0 : ℝ)) aux5_13
          (show (((0 : ℝ)) : ℝ) < aux5_13 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux5_13 from (@Asym.costSpecs aux5_13 1048576 1
          (@Asym.envelopeLeft aux5_13 aux5_7 aux5_8 aux5_14)).1)])) (@Asym.wideHead false aux5_13 3 premise1 aux5_15);
      let aux5_17 := @chainSW ((0 : ℝ)) premise1 ((↑premise3 : ℝ)) aux5_16 premise4;
      let aux5_18 := (@Rules.npowLit false premise1 2 rfl).2;
      let aux5_19 := aux5_6.1 aux5_17 (aux5_18.1 aux5_16);
      let aux5_20 := aux5_5.1 aux5_19 hc;
      let aux5_21 : ℝ := ((↑premise3 + ↑⌊√(log ↑premise3)⌋₊) * c + C : ℝ);
      let aux5_22 := @Asym.realNLe aux5_21 aux5_0 premise5;
      let aux5_23 : ℝ := @Rules.L false premise1;
      let aux5_24 : ℝ := @Rules.L false aux5_23;
      let aux5_25 := @Asym.wideTail false aux5_13 2 premise1 aux5_15;
      let aux5_26 := @Asym.wideTail false aux5_13 1 aux5_23 aux5_25;
      let aux5_27 := @Asym.wideHead false aux5_13 1 aux5_24 aux5_26;
      let aux5_28 : ℝ := ((↑premise3 + ↑⌊√(log ↑premise3)⌋₊) * c : ℝ);
      let aux5_29 : ℝ := @Rules.L false (premise1 ^ 2);
      let aux5_30 : ℝ := (c * ↑⌊√(log ↑premise3)⌋₊ : ℝ);
      let aux5_31 : ℝ := (↑premise3 + ↑⌊√(log ↑premise3)⌋₊ : ℝ);
      let aux5_32 : ℝ := (↑⌊√(log ↑premise3)⌋₊ : ℝ);
      let aux5_33 : ℝ := (c * ((↑premise3 + ↑⌊√(log ↑premise3)⌋₊) * 1) : ℝ);
      let aux5_34 : ℝ := ((↑premise3 + ↑⌊√(log ↑premise3)⌋₊) * 1 : ℝ);
      let aux5_35 := @Monomial.Proof.single c;
      let aux5_36 := @Monomial.Proof.single aux5_31;
      let aux5_37 := @Asym.envelopeRight aux5_13 aux5_9 aux5_12 (@RealTerm.reflex aux5_13);
      let aux5_38 : ℝ := @Rules.L false ((↑premise3 : ℝ));
      let aux5_39 := @liftLe false premise1 ((↑premise3 : ℝ)) premise4 aux5_16;
      let aux5_40 := @chainWS ((0 : ℝ)) aux5_13 aux5_23 (@RealTerm.weaken ((0 : ℝ)) aux5_13
          (show (((0 : ℝ)) : ℝ) < aux5_13 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux5_13 from (@Asym.costSpecs aux5_13 1048576 1
          (@Asym.envelopeLeft aux5_13 aux5_7 aux5_8 aux5_14)).1)])) (@Asym.wideHead false aux5_13 2 aux5_23 aux5_25);
      let aux5_41 := ((@Rules.log_rules false aux5_23).2).1 (@RealTerm.weaken ((0 : ℝ)) aux5_23 aux5_40);
      let aux5_42 : ℝ := @Rules.L false aux5_4;
      let aux5_43 := aux5_6.2.2.2.2.2.2.2.2.2.2.1 aux5_19;
      let aux5_44 := aux5_5.2.2.2.2.2.2.2.2.2.2.1 aux5_20;
      let aux5_45 : ℝ := @Rules.L false aux5_21;
      let aux5_46 : ℝ := @Rules.L false aux5_24;
      let aux5_47 := @chainWS ((0 : ℝ)) aux5_13 aux5_24 (@RealTerm.weaken ((0 : ℝ)) aux5_13
          (show (((0 : ℝ)) : ℝ) < aux5_13 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux5_13 from (@Asym.costSpecs aux5_13 1048576 1
          (@Asym.envelopeLeft aux5_13 aux5_7 aux5_8 aux5_14)).1)])) aux5_27;
      let aux5_48 := @Rules.log_two_false.2;
      let aux5_49 := @chainWS (2097152 * 1) aux5_13 aux5_46 (show ((2097152 * 1) : ℝ) ≤ aux5_13 from by linarith only [
          (show ((2 * 1) : ℝ) ≤ 2 from @RealTerm.eqGe 2 (2 * 1) (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))),
          (show ((1048576 * 2) : ℝ) ≤ aux5_13 from (@Asym.costSpecs aux5_13 1048576 2
          (@Asym.envelopeRight aux5_13 aux5_7 aux5_8 aux5_14)).1)]) (@Asym.wideHead false aux5_13 0 aux5_46
          (@Asym.wideTail false aux5_13 0 aux5_24 aux5_26));
      let aux5_50 : ℝ := @Rules.L false aux5_30;
      let aux5_51 : ℝ := @Rules.L false aux5_32;
      let aux5_52 : ℝ := (max (√(log ↑premise3)) 0 : ℝ);
      let aux5_53 : ℝ := @Rules.L false aux5_52;
      let aux5_54 : ℝ := (√(log ↑premise3) : ℝ);
      let aux5_55 := @Rules.nat_floor aux5_54;
      let aux5_56 : ℝ := (max 0 (log ↑premise3) ^ (1 / 2 : ℝ) : ℝ);
      let aux5_57 : ℝ := @Rules.L false aux5_56;
      let aux5_58 : ℝ := (1 / 2 * Transcendence.Arith.Scl.Rules.L false (max 0 (log ↑premise3)) : ℝ);
      let aux5_59 : ℝ := (max 0 (log ↑premise3) : ℝ);
      let aux5_60 : ℝ := @Rules.L false aux5_59;
      let aux5_61 : ℝ := @Rules.L false aux5_38;
      let aux5_62 := @liftLe false aux5_23 aux5_38 aux5_39 aux5_40;
      let aux5_63 : ℝ := (log ↑premise3 : ℝ);
      let aux5_64 := @Rules.max_rules 0 aux5_63;
      let aux5_65 := @chainSW ((0 : ℝ)) aux5_23 aux5_38 aux5_40 aux5_39;
      let aux5_66 := @Rules.Scale.linear aux5_58 aux5_60 false 1 1 (@Rules.Scale.left (1 / 2) aux5_60 false 1 2
          (@Rules.Scale.div 1 2 false 1 1 false 2 1 @Rules.Scale.one (@Rules.Scale.nat 2)));
      let aux5_67 := @Rules.rpow_rules false aux5_59 (1 / 2);
      let aux5_68 := aux5_67.2.2.1 aux5_64.1;
      let aux5_69 := aux5_67.1 aux5_64.1;
      let aux5_70 := @Rules.sqrt_rule aux5_63;
      let aux5_71 := show (((0 : ℝ)) : ℝ) < aux5_32 from by linarith only [(show ((4503565266583551 * 1) : ℝ) < aux5_32
          from by linarith only [(show ((4503565266583552 * 1) : ℝ) < aux5_54
          from @chainSW (4503565266583552 * 1) aux5_56 aux5_54 (show ((4503565266583552 * 1) : ℝ) < aux5_56 from by linarith only [
          (show ((68718952448 * 1) : ℝ) < aux5_57 from @chainSW (68718952448 * 1) aux5_58 aux5_57
          (show ((68718952448 * 1) : ℝ) < aux5_58 from by linarith only [(show ((137437904896 * 1) : ℝ) < aux5_60
          from @chainSW (137437904896 * 1) aux5_61 aux5_60 (@chainSW (137437904896 * 1) aux5_24 aux5_61
          (show ((137437904896 * 1) : ℝ) < aux5_24 from by linarith only [(show ((2097152 * 1) : ℝ) < aux5_46 from aux5_49),
          (show ((65536 * aux5_46) : ℝ) < (aux5_24 + (1048576 * 1)) from ((@Rules.log_rules false aux5_24).2).1
          (@RealTerm.weaken ((0 : ℝ)) aux5_24 aux5_47))]) aux5_62) (@liftLe false aux5_38 aux5_59 aux5_64.2.1 aux5_65)),
          (show ((2 * aux5_58) : ℝ) = aux5_60 from aux5_66)]) (@RealTerm.eqGe aux5_57 aux5_58 aux5_68)),
          (show ((65536 * aux5_57) : ℝ) < (aux5_56 + (1048576 * 1)) from ((@Rules.log_rules false aux5_56).2).1 aux5_69)])
          (@RealTerm.eqGe aux5_54 aux5_56 aux5_70)), (show (aux5_54 : ℝ) < (aux5_32 + 1) from aux5_55.2)]),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)];
      let aux5_72 := aux5_64.2.2.1 (@RealTerm.weaken ((0 : ℝ)) aux5_38 aux5_65);
      let aux5_73 := @Rules.mul_rules false c aux5_32;
      let aux5_74 := @Rules.mul_rules false c ((↑premise3 : ℝ));
      show False from by linarith only [(show (aux5_1 : ℝ) ≤ (aux5_3 + (2 *
          (@Rules.L false 2))) from @Rules.compareLe false false false 0 2 aux5_0 aux5_2 aux5_20
          (show (aux5_0 : ℝ) ≤ (4 * aux5_2) from by linarith only [(show (aux5_0 : ℝ) < aux5_21 from aux5_22),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux5_13 : ℝ) < aux5_24 from aux5_27),
          (show (aux5_21 : ℝ) = (aux5_28 + C) from @Rules.add_rule aux5_28 C),
          (show (aux5_29 : ℝ) = (2 * aux5_23) from aux5_18.2.1), (show (aux5_28 : ℝ) = (aux5_2 + aux5_30)
          from @Monomial.Proof.dist c aux5_31 (((↑premise3 : ℝ)) + aux5_32) aux5_28 (aux5_2 + aux5_30)
          (@Monomial.Proof.join ((c * (↑premise3 + ↑⌊√(log ↑premise3)⌋₊) : ℝ)) aux5_28 aux5_33
          (@Monomial.Proof.merge c aux5_31 (c * 1) aux5_34 aux5_33 aux5_35 aux5_36 (@Monomial.Proof.takeL c 1 aux5_34 aux5_34
          (@Monomial.Proof.left aux5_34))) (@Monomial.Proof.merge aux5_31 c aux5_34 (c * 1) aux5_33 aux5_36 aux5_35
          (@Monomial.Proof.takeR c aux5_34 1 aux5_34 (@Monomial.Proof.right aux5_34))))
          (@Monomial.Proof.add c ((↑premise3 : ℝ)) aux5_32 aux5_2 aux5_30 (@Monomial.Proof.rfl' aux5_2)
          (@Monomial.Proof.rfl' aux5_30)) (@Rules.add_rule ((↑premise3 : ℝ)) aux5_32)),
          (show ((1048576 * (-(@Rules.L false c))) : ℝ) ≤ aux5_13 from (@Asym.costSpecs aux5_13 1048576 (@Rules.L false c)
          (@Asym.envelopeLeft aux5_13 aux5_10 aux5_11 aux5_37)).2), (show ((1048576 * C) : ℝ) ≤ aux5_13 from
          (@Asym.costSpecs aux5_13 1048576 C (@Asym.envelopeRight aux5_13 aux5_10 aux5_11 aux5_37)).1),
          (show (aux5_23 : ℝ) ≤ aux5_38 from aux5_39), (show ((65536 * aux5_24) : ℝ) < (aux5_23 + (1048576 * 1)) from aux5_41),
          (show (aux5_42 : ℝ) = (aux5_38 + aux5_29) from aux5_43), (show (aux5_1 : ℝ) = (aux5_42 +
          (@Rules.L false c)) from aux5_44), (show ((65536 * aux5_45) : ℝ) < (aux5_21 + (1048576 * 1))
          from ((@Rules.log_rules false aux5_21).2).1 (@RealTerm.weaken ((0 : ℝ)) aux5_21
          (@chainWS ((0 : ℝ)) aux5_0 aux5_21 (aux5_5.2.2.2.2.1 (aux5_6.2.2.2.2.1 ((@Rules.nat_rules premise3).1)
          ((@Rules.powEvenRules premise1 2 (@Rules.powEven 1)).1)) (@RealTerm.weaken ((0 : ℝ)) c hc)) aux5_22))),
          (show (aux5_1 : ℝ) < aux5_45 from @liftLt false aux5_0 aux5_21 aux5_22 aux5_20),
          (show ((18446744073709551616 * 1) : ℝ) < aux5_24 from @RealTerm.notLe aux5_24 (18446744073709551616 * 1) (@revLe
          (@RealTerm.le aux5_24 (18446744073709551616 * 1)) aux5_46 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 64 aux5_24 1 aux5_47) (show (((@Rules.L false 1) + (64 *
          (@Rules.L false 2))) : ℝ) < aux5_46 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
          from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) (@Rules.log_one_rule false)),
          (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [(show ((100 *
          (@Rules.L false 2)) : ℝ) < (70 * 1) from aux5_48)]), (show ((2097152 * 1) : ℝ) < aux5_46 from aux5_49),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show ((4 * aux5_30) : ℝ) < aux5_0
          from @RealTerm.notLe aux5_0 (4 * aux5_30) (@revLe (@RealTerm.le aux5_0 (4 * aux5_30)) aux5_1 (aux5_50 + (2 *
          (@Rules.L false 2))) (@Rules.compareLe false false false 0 2 aux5_0 aux5_30 aux5_20)
          (show ((aux5_50 + (2 * (@Rules.L false 2))) : ℝ) < aux5_1 from by linarith only [
          (show (aux5_51 : ℝ) ≤ aux5_53 from @liftLe false aux5_32 aux5_52 aux5_55.1 aux5_71),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux5_48),
          (show (aux5_29 : ℝ) = (2 * aux5_23) from aux5_18.2.1), (show ((2 * aux5_58) : ℝ) = aux5_60 from aux5_66),
          (show (aux5_57 : ℝ) = aux5_58 from aux5_68), (show ((65536 * aux5_60) : ℝ) < (aux5_59 + (1048576 * 1))
          from ((@Rules.log_rules false aux5_59).2).1 aux5_64.1), (show ((65536 * aux5_24) : ℝ) < (aux5_23 + (1048576 * 1))
          from aux5_41), (show (aux5_42 : ℝ) = (aux5_38 + aux5_29) from aux5_43),
          (show (aux5_53 : ℝ) = aux5_57 from @Rules.compareEq false aux5_52 aux5_56
          (@eqComp aux5_52 aux5_54 aux5_56 ((((@Rules.max_rules aux5_54 0).2).2).2 (@chainWW ((0 : ℝ)) aux5_56 aux5_54 aux5_69
          (@RealTerm.eqGe aux5_54 aux5_56 aux5_70))) aux5_70)), (show (aux5_59 : ℝ) = aux5_38 from aux5_72),
          (show (aux5_60 : ℝ) = aux5_61 from @Rules.compareEq false aux5_59 aux5_38 aux5_72),
          (show (aux5_24 : ℝ) ≤ aux5_61 from aux5_62), (show (aux5_1 : ℝ) = (aux5_42 + (@Rules.L false c)) from aux5_44),
          (show (aux5_50 : ℝ) = ((@Rules.L false c) + aux5_51) from aux5_73.2.2.2.2.2.2.2.2.2.2.1 (aux5_73.1 hc aux5_71)),
          (show ((18446744073709551616 * 1) : ℝ) < aux5_24 from @RealTerm.notLe aux5_24 (18446744073709551616 * 1) (@revLe
          (@RealTerm.le aux5_24 (18446744073709551616 * 1)) aux5_46 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 64 aux5_24 1 aux5_47) (show (((@Rules.L false 1) + (64 *
          (@Rules.L false 2))) : ℝ) < aux5_46 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
          from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) (@Rules.log_one_rule false)),
          (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [(show ((100 *
          (@Rules.L false 2)) : ℝ) < (70 * 1) from aux5_48)]), (show ((2097152 * 1) : ℝ) < aux5_46 from aux5_49),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])))])))])), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux5_48), (show (aux5_29 : ℝ) = (2 * aux5_23) from aux5_18.2.1),
          (show ((65536 * aux5_24) : ℝ) < (aux5_23 + (1048576 * 1)) from aux5_41),
          (show (aux5_42 : ℝ) = (aux5_38 + aux5_29) from aux5_43), (show (aux5_3 : ℝ) = ((@Rules.L false c) + aux5_38)
          from aux5_74.2.2.2.2.2.2.2.2.2.2.1 (aux5_74.1 hc aux5_17)), (show (aux5_1 : ℝ) = (aux5_42 +
          (@Rules.L false c)) from aux5_44), (show ((18446744073709551616 * 1) : ℝ) < aux5_24
          from @RealTerm.notLe aux5_24 (18446744073709551616 * 1) (@revLe (@RealTerm.le aux5_24
          (18446744073709551616 * 1)) aux5_46 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 64 aux5_24 1 aux5_47) (show (((@Rules.L false 1) + (64 *
          (@Rules.L false 2))) : ℝ) < aux5_46 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
          from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) (@Rules.log_one_rule false)),
          (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [(show ((100 *
          (@Rules.L false 2)) : ℝ) < (70 * 1) from aux5_48)]), (show ((2097152 * 1) : ℝ) < aux5_46 from aux5_49),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])))])))

lemma high_polylog (D : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℝ, 1 ≤ k →
      (log ((k + log m) ^ 20)) ^ D + log (k ^ 2) ≤ c * k + slack m := by
  exact (let aux0_0 := @Internal.Event.empty ℕ atTop;
      let aux0_1 := @Internal.Event.merge ℕ atTop aux0_0 aux0_0;
      let aux0_2 := @Internal.Event.merge ℕ atTop aux0_1 aux0_1;
      @Internal.enter ℕ atTop (fun premise1 => ∀ (k : ℝ), 1 ≤ k → log ((k + log ↑premise1) ^ 20) ^ D + log
          (k ^ 2) ≤ c * k + √√(log ↑premise1)) (@Internal.Event.merge ℕ atTop aux0_0 (@Internal.Event.merge ℕ atTop
          (@Internal.Event.merge ℕ atTop (@Internal.Event.merge ℕ atTop (@Internal.Event.merge ℕ atTop
          (@Internal.Event.mk ℕ atTop (fun premise1 => @Asym.Wide false (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1)
          (@Asym.costOf 1048576 2)) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false c)) (@Asym.costOf 1048576
          (@Rules.L false ((↑D : ℝ)))))) 3 ((↑premise1 : ℝ))) (@Asym.natTop false (@Asym.envelope (@Asym.envelope
          (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false c))
          (@Asym.costOf 1048576 (@Rules.L false ((↑D : ℝ)))))) 3 ℕ atTop (fun premise1 => premise1)
          (@Asym.idTendsto ℕ atTop))) aux0_0) aux0_1) aux0_2) (@Internal.Event.merge ℕ atTop aux0_2 aux0_2)))
          (fun premise1 => fun premise2 => fun premise3 => fun premise4 => Classical.byContradiction (fun premise5 => @splitGuard
          ((log ((premise3 + log ↑premise1) ^ 20) ^ D : ℝ)) ((max 0 √(log ↑premise1) ^ (1 / 2 : ℝ) : ℝ))
          (fun premise6 => let aux6_0 : ℝ := @Asym.costOf 1048576 1;
      let aux6_1 : ℝ := @Asym.costOf 1048576 2;
      let aux6_2 : ℝ := @Asym.envelope aux6_0 aux6_1;
      let aux6_3 : ℝ := @Asym.costOf 1048576 (@Rules.L false c);
      let aux6_4 : ℝ := @Rules.L false ((↑D : ℝ));
      let aux6_5 : ℝ := @Asym.costOf 1048576 aux6_4;
      let aux6_6 : ℝ := @Asym.envelope aux6_3 aux6_5;
      let aux6_7 : ℝ := @Asym.envelope aux6_2 aux6_6;
      let aux6_8 : ℝ := @Rules.L false ((↑premise1 : ℝ));
      let aux6_9 : ℝ := @Rules.L false aux6_8;
      let aux6_10 := @Asym.wideTail false aux6_7 2 ((↑premise1 : ℝ)) (@Internal.here ℕ atTop (fun premise7 => @Asym.Wide false
          (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) (@Asym.envelope
          (@Asym.costOf 1048576 (@Rules.L false c)) (@Asym.costOf 1048576 (@Rules.L false ((↑D : ℝ)))))) 3 ((↑premise7 : ℝ)))
          (@Asym.natTop false aux6_7 3 ℕ atTop (fun premise7 => premise7) (@Asym.idTendsto ℕ atTop)) premise1 premise2.1.2.1.1.1.1);
      let aux6_11 := @Asym.wideTail false aux6_7 1 aux6_8 aux6_10;
      let aux6_12 := @Asym.wideHead false aux6_7 1 aux6_9 aux6_11;
      let aux6_13 : ℝ := (c * premise3 + √√(log ↑premise1) : ℝ);
      let aux6_14 : ℝ := (log ((premise3 + log ↑premise1) ^ 20) ^ D + log (premise3 ^ 2) : ℝ);
      let aux6_15 := @Asym.realNLe aux6_14 aux6_13 premise5;
      let aux6_16 : ℝ := (√√(log ↑premise1) : ℝ);
      let aux6_17 := @Rules.add_rule (c * premise3) aux6_16;
      let aux6_18 : ℝ := (log ((premise3 + log ↑premise1) ^ 20) ^ D : ℝ);
      let aux6_19 : ℝ := @Rules.L false (premise3 ^ 2);
      let aux6_20 := @Rules.add_rule aux6_18 (log (premise3 ^ 2));
      let aux6_21 : ℝ := (max 0 √(log ↑premise1) ^ (1 / 2 : ℝ) : ℝ);
      let aux6_22 : ℝ := (√(log ↑premise1) : ℝ);
      let aux6_23 := @Rules.sqrt_rule aux6_22;
      let aux6_24 : ℝ := @Rules.L false premise3;
      let aux6_25 := (((@Rules.npowLit false premise3 2 rfl).2).2).1;
      let aux6_26 : ℝ := (1 / 2 * Transcendence.Arith.Scl.Rules.L false (max 0 √(log ↑premise1)) : ℝ);
      let aux6_27 : ℝ := (max 0 √(log ↑premise1) : ℝ);
      let aux6_28 : ℝ := @Rules.L false aux6_27;
      let aux6_29 := @Rules.Scale.div 1 2 false 1 1 false 2 1 @Rules.Scale.one (@Rules.Scale.nat 2);
      let aux6_30 := @Rules.Scale.left (1 / 2) aux6_28 false 1 2 aux6_29;
      let aux6_31 := @Rules.Scale.linear aux6_26 aux6_28 false 1 1 aux6_30;
      let aux6_32 : ℝ := (1 / 2 * Transcendence.Arith.Scl.Rules.L false (max 0 (log ↑premise1)) : ℝ);
      let aux6_33 : ℝ := (max 0 (log ↑premise1) : ℝ);
      let aux6_34 : ℝ := @Rules.L false aux6_33;
      let aux6_35 := @Rules.Scale.left (1 / 2) aux6_34 false 1 2 aux6_29;
      let aux6_36 := @Rules.Scale.linear aux6_32 aux6_34 false 1 1 aux6_35;
      let aux6_37 := @Asym.envelopeRight aux6_7 aux6_2 aux6_6 (@RealTerm.reflex aux6_7);
      let aux6_38 := (@Asym.costSpecs aux6_7 1048576 (@Rules.L false c) (@Asym.envelopeLeft aux6_7 aux6_3 aux6_5 aux6_37)).2;
      let aux6_39 : ℝ := (max 0 (log ↑premise1) ^ (1 / 2 : ℝ) : ℝ);
      let aux6_40 : ℝ := @Rules.L false aux6_39;
      let aux6_41 := @Rules.rpow_rules false aux6_33 (1 / 2);
      let aux6_42 : ℝ := (log ↑premise1 : ℝ);
      let aux6_43 := @Rules.max_rules 0 aux6_42;
      let aux6_44 := aux6_41.2.2.1 aux6_43.1;
      let aux6_45 : ℝ := @Rules.L false (c * premise3);
      let aux6_46 := @Rules.mul_rules false c premise3;
      let aux6_47 := @chainSW ((0 : ℝ)) 1 premise3 @Rules.one_rule premise4;
      let aux6_48 := aux6_46.1 hc aux6_47;
      let aux6_49 := aux6_46.2.2.2.2.2.2.2.2.2.2.1 aux6_48;
      let aux6_50 := ((@Rules.log_rules false (c * premise3)).2).1 (@RealTerm.weaken ((0 : ℝ)) (c * premise3) aux6_48);
      let aux6_51 := @Asym.envelopeLeft aux6_7 aux6_2 aux6_6 (@RealTerm.reflex aux6_7);
      let aux6_52 := @chainWS ((0 : ℝ)) aux6_7 aux6_8 (@RealTerm.weaken ((0 : ℝ)) aux6_7
          (show (((0 : ℝ)) : ℝ) < aux6_7 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux6_7 from (@Asym.costSpecs aux6_7 1048576 1
          (@Asym.envelopeLeft aux6_7 aux6_0 aux6_1 aux6_51)).1)])) (@Asym.wideHead false aux6_7 2 aux6_8 aux6_10);
      let aux6_53 := @Rules.compareEq false aux6_33 aux6_8 (aux6_43.2.2.1 (@RealTerm.weaken ((0 : ℝ)) aux6_8 aux6_52));
      let aux6_54 := @Rules.max_rules 0 aux6_22;
      let aux6_55 := @Rules.sqrt_rule aux6_42;
      let aux6_56 := aux6_54.2.2.1 (@chainWW ((0 : ℝ)) aux6_39 aux6_22 (aux6_41.1 aux6_43.1) (@RealTerm.eqGe aux6_22 aux6_39 aux6_55));
      let aux6_57 := @Rules.compareEq false aux6_27 aux6_39 (@eqComp aux6_27 aux6_22 aux6_39 aux6_56 aux6_55);
      let aux6_58 : ℝ := @Rules.L false aux6_26;
      let aux6_59 := @chainWS ((0 : ℝ)) aux6_7 aux6_9 (@RealTerm.weaken ((0 : ℝ)) aux6_7
          (show (((0 : ℝ)) : ℝ) < aux6_7 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux6_7 from (@Asym.costSpecs aux6_7 1048576 1
          (@Asym.envelopeLeft aux6_7 aux6_0 aux6_1 aux6_51)).1)])) aux6_12;
      let aux6_60 := @chainSW ((0 : ℝ)) aux6_9 aux6_34 aux6_59 (@liftLe false aux6_8 aux6_33 aux6_43.2.1 aux6_52);
      let aux6_61 := @chainSW ((0 : ℝ)) aux6_40 aux6_28 (@chainSW ((0 : ℝ)) aux6_32 aux6_40
          (show (((0 : ℝ)) : ℝ) < aux6_32 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux6_34 from aux6_60),
          (show ((2 * aux6_32) : ℝ) = aux6_34 from aux6_36)]) (@RealTerm.eqGe aux6_40 aux6_32 aux6_44))
          (@RealTerm.eqGe aux6_28 aux6_40 aux6_57);
      let aux6_62 := show (((0 : ℝ)) : ℝ) < aux6_26 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux6_28 from aux6_61),
          (show ((2 * aux6_26) : ℝ) = aux6_28 from aux6_31)];
      let aux6_63 := @Rules.log_one_rule false;
      let aux6_64 := @Rules.log_two_false;
      let aux6_65 := show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
          (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux6_64.2)];
      let aux6_66 : ℝ := @Rules.L false aux6_28;
      let aux6_67 : ℝ := @Rules.L false aux6_32;
      let aux6_68 : ℝ := @Rules.L false aux6_34;
      let aux6_69 : ℝ := @Rules.L false aux6_9;
      let aux6_70 := @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2);
      let aux6_71 := (@Asym.costSpecs aux6_7 1048576 2 (@Asym.envelopeRight aux6_7 aux6_0 aux6_1 aux6_51)).1;
      let aux6_72 := @Asym.wideHead false aux6_7 0 aux6_69 (@Asym.wideTail false aux6_7 0 aux6_9 aux6_11);
      let aux6_73 := @chainWS (2097152 * 1) aux6_7 aux6_69 (show ((2097152 * 1) : ℝ) ≤ aux6_7 from by linarith only [
          (show ((2 * 1) : ℝ) ≤ 2 from @RealTerm.eqGe 2 (2 * 1) aux6_70), (show ((1048576 * 2) : ℝ) ≤ aux6_7
          from aux6_71)]) aux6_72;
      let aux6_74 : ℝ := @Rules.Scale.K false 1 2;
      let aux6_75 : ℝ := @Rules.Scale.K false 2 1;
      let aux6_76 := show ((-(7 * 1)) : ℝ) < (10 * aux6_74) from by linarith only [
          (show ((10 * aux6_75) : ℝ) < (7 * 1) from by linarith only [(show ((10 *
          (@Rules.L false 2)) : ℝ) < (7 * 1) from aux6_65), (show (aux6_75 : ℝ) =
          (@Rules.L false 2) from @Rules.Scale.K2 false)]), (show (aux6_74 : ℝ) = -aux6_75 from @Rules.Scale.Kinv false 2)];
      let aux6_77 := show ((10485753 * 1) : ℝ) < (5 * aux6_58) from by linarith only [
          (show ((20971513 * 1) : ℝ) < (10 * aux6_66) from by linarith only [(show ((20971513 * 1) : ℝ) < (10 * aux6_67)
          from by linarith only [(show ((2097152 * 1) : ℝ) < aux6_68 from @chainSW (2097152 * 1) aux6_69 aux6_68 aux6_73
          (@RealTerm.eqGe aux6_68 aux6_69 (@Rules.compareEq false aux6_34 aux6_9 aux6_53))),
          (show ((-(7 * 1)) : ℝ) < (10 * aux6_74) from aux6_76), (show (aux6_67 : ℝ) = (aux6_68 + aux6_74) from
          (@Rules.Scale.lift false aux6_32 aux6_34 false 1 2 aux6_35 rfl).1 aux6_60)]),
          (show (aux6_66 : ℝ) = aux6_67 from @Rules.compareEq false aux6_28 aux6_32
          (@eqComp aux6_28 aux6_40 aux6_32 aux6_57 aux6_44))]), (show ((-(7 * 1)) : ℝ) < (10 * aux6_74) from aux6_76),
          (show (aux6_58 : ℝ) = (aux6_66 + aux6_74) from (@Rules.Scale.lift false aux6_26 aux6_28 false 1 2 aux6_30 rfl).1
          aux6_61)];
      let aux6_78 : ℝ := (premise3 + log ↑premise1 : ℝ);
      let aux6_79 := @Rules.add_rule premise3 aux6_42;
      let aux6_80 : ℝ := @Rules.L false aux6_78;
      let aux6_81 : ℝ := @Rules.L false (((premise3 + log ↑premise1) ^ 20 : ℝ));
      let aux6_82 := (((@Rules.npowLit false aux6_78 20 rfl).2).2).1;
      let aux6_83 : ℝ := @Rules.L false aux6_81;
      let aux6_84 : ℝ := @Rules.L false aux6_83;
      let aux6_85 := show (((0 : ℝ)) : ℝ) < aux6_83 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤
          (@Rules.L false 1) from @RealTerm.eqGe (@Rules.L false 1) ((0 : ℝ)) aux6_63),
          (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L false 2) from @RealTerm.weaken ((0 : ℝ)) (@Rules.L false 2)
          (show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ 1
          from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 *
          (@Rules.L false 2)) from aux6_64.1)])), (show (((@Rules.L false 1) + (64 *
          (@Rules.L false 2))) : ℝ) < aux6_83 from @Rules.compareLt false false false 64 0 1 aux6_81 @Rules.one_rule
          (show ((18446744073709551616 * 1) : ℝ) < aux6_81 from by linarith only [
          (show ((368934881474191032320 * 1) : ℝ) < aux6_81 from by linarith only [
          (show ((18446744073709551616 * 1) : ℝ) < aux6_80 from @chainSW (18446744073709551616 * 1) aux6_9 aux6_80
          (@RealTerm.notLe aux6_9 (18446744073709551616 * 1) (@revLe (@RealTerm.le aux6_9 (18446744073709551616 * 1)) aux6_69
          ((@Rules.L false 1) + (64 * (@Rules.L false 2))) (@Rules.compareLe false false false 0 64 aux6_9 1 aux6_59)
          (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux6_69 from by linarith only [
          (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux6_63),
          (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux6_65), (show ((2097152 * 1) : ℝ) < aux6_69 from aux6_73),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))) (@Rules.compareLe false false false 0 0 aux6_8 aux6_78 aux6_52
          (show (aux6_8 : ℝ) ≤ aux6_78 from by linarith only [(show (aux6_78 : ℝ) = (premise3 + aux6_8) from aux6_79),
          (show (-premise3 : ℝ) ≤ ((0 : ℝ)) from by linarith only [(show (1 : ℝ) ≤ premise3 from premise4),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])]))), (show (aux6_81 : ℝ) = (20 * aux6_80) from aux6_82)]),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))];
      let aux6_86 : ℝ := (↑D * Transcendence.Arith.Scl.Rules.L false (log ((premise3 + log ↑premise1) ^ 20)) : ℝ);
      let aux6_87 : ℝ := @Rules.L false aux6_86;
      let aux6_88 : ℝ := (log ((premise3 + log ↑premise1) ^ 20) : ℝ);
      let aux6_89 := @Rules.mul_rules false ((↑D : ℝ)) (@Rules.L false aux6_88);
      let aux6_90 := ((@Rules.pow_rules false aux6_88 D).2).2;
      let aux6_91 : ℝ := @Rules.L false aux6_21;
      let aux6_92 : ℝ := @Rules.L false aux6_16;
      let aux6_93 := @Rules.compareEq false aux6_16 aux6_21 aux6_23;
      let aux6_94 := @Rules.rpow_rules false aux6_27 (1 / 2);
      let aux6_95 := aux6_94.2.2.1 aux6_54.1;
      let aux6_96 := aux6_94.1 aux6_54.1;
      let aux6_97 := ((@Rules.log_rules false aux6_21).2).1 aux6_96;
      let aux6_98 : ℝ := @Rules.L false aux6_13;
      let aux6_99 : ℝ := @Rules.L false aux6_14;
      let aux6_100 := show (((0 : ℝ)) : ℝ) < aux6_13 from by linarith only [(show (((0 : ℝ)) : ℝ) < (c * premise3) from aux6_48),
          (show (((0 : ℝ)) : ℝ) ≤ aux6_16 from @chainWW ((0 : ℝ)) aux6_21 aux6_16 aux6_96
          (@RealTerm.eqGe aux6_16 aux6_21 aux6_23)), (show (aux6_13 : ℝ) = ((c * premise3) + aux6_16) from aux6_17)];
      let aux6_101 := @liftLt false aux6_13 aux6_14 aux6_15 aux6_100;
      let aux6_102 := @chainWS ((0 : ℝ)) aux6_13 aux6_14 (@RealTerm.weaken ((0 : ℝ)) aux6_13 aux6_100) aux6_15;
      let aux6_103 := ((@Rules.log_rules false aux6_14).2).1 (@RealTerm.weaken ((0 : ℝ)) aux6_14 aux6_102);
      let aux6_104 := aux6_94.2.1 (@chainSW ((0 : ℝ)) aux6_22 aux6_27 (@chainSW ((0 : ℝ)) aux6_39 aux6_22 (aux6_41.2.1
          (@chainSW ((0 : ℝ)) aux6_8 aux6_33 aux6_52 aux6_43.2.1)) (@RealTerm.eqGe aux6_22 aux6_39 aux6_55))
          (@RealTerm.eqGe aux6_27 aux6_22 aux6_56));
      let aux6_105 := @Rules.compareLe false false false 0 0 aux6_16 aux6_13 (@chainSW ((0 : ℝ)) aux6_21 aux6_16 aux6_104
          (@RealTerm.eqGe aux6_16 aux6_21 aux6_23)) (show (aux6_16 : ℝ) ≤ aux6_13 from by linarith only [
          (show (aux6_13 : ℝ) = ((c * premise3) + aux6_16) from aux6_17), (show ((-(c * premise3)) : ℝ) ≤ ((0 : ℝ))
          from by linarith only [(show (((0 : ℝ)) : ℝ) < (c * premise3) from aux6_48)])]);
      let aux6_106 := aux6_89.1 (@RealTerm.notLe ((↑D : ℝ)) ((0 : ℝ)) (@revEq
          (@RealTerm.le ((↑D : ℝ)) ((0 : ℝ))) aux6_18 1 aux6_90.2.1 (show (1 : ℝ) < aux6_18 from by linarith only [
          (show (aux6_7 : ℝ) < aux6_9 from aux6_12), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux6_13 : ℝ) < aux6_14 from aux6_15), (show (aux6_13 : ℝ) = ((c * premise3) + aux6_16) from aux6_17),
          (show (aux6_14 : ℝ) = (aux6_18 + aux6_19) from aux6_20), (show (aux6_16 : ℝ) = aux6_21 from aux6_23),
          (show (aux6_92 : ℝ) = aux6_91 from aux6_93), (show (aux6_19 : ℝ) = (2 * aux6_24) from aux6_25),
          (show ((2 * aux6_26) : ℝ) = aux6_28 from aux6_31), (show ((2 * aux6_32) : ℝ) = aux6_34 from aux6_36),
          (show ((1048576 * (-(@Rules.L false c))) : ℝ) ≤ aux6_7 from aux6_38), (show (aux6_91 : ℝ) = aux6_26 from aux6_95),
          (show (aux6_40 : ℝ) = aux6_32 from aux6_44), (show (aux6_45 : ℝ) = ((@Rules.L false c) + aux6_24) from aux6_49),
          (show ((65536 * aux6_45) : ℝ) < ((c * premise3) + (1048576 * 1)) from aux6_50),
          (show ((65536 * aux6_91) : ℝ) < (aux6_21 + (1048576 * 1)) from aux6_97), (show (aux6_34 : ℝ) = aux6_9 from aux6_53),
          (show (aux6_28 : ℝ) = aux6_40 from aux6_57), (show (aux6_98 : ℝ) < aux6_99 from aux6_101),
          (show ((65536 * aux6_99) : ℝ) < (aux6_14 + (1048576 * 1)) from aux6_103),
          (show ((18446744073709551616 * 1) : ℝ) < aux6_26 from @RealTerm.notLe aux6_26 (18446744073709551616 * 1) (@revLe
          (@RealTerm.le aux6_26 (18446744073709551616 * 1)) aux6_58 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 64 aux6_26 1 aux6_62) (show (((@Rules.L false 1) + (64 *
          (@Rules.L false 2))) : ℝ) < aux6_58 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
          from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux6_63), (show ((10 *
          (@Rules.L false 2)) : ℝ) < (7 * 1) from aux6_65), (show ((10485753 * 1) : ℝ) < (5 * aux6_58) from aux6_77),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (aux6_92 : ℝ) ≤ aux6_98 from aux6_105)]))) aux6_85;
      let aux6_107 : ℝ := @Rules.L false aux6_18;
      let aux6_108 := @Rules.compareLt false false false 0 0 aux6_21 aux6_13 aux6_104
          (show (aux6_21 : ℝ) < aux6_13 from by linarith only [(show (aux6_13 : ℝ) = ((c * premise3) + aux6_16) from aux6_17),
          (show (aux6_16 : ℝ) = aux6_21 from aux6_23), (show (((0 : ℝ)) : ℝ) < (c * premise3) from aux6_48)]);
      show False from by linarith only [(show (aux6_7 : ℝ) < aux6_9 from aux6_12),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux6_13 : ℝ) < aux6_14 from aux6_15),
          (show (aux6_13 : ℝ) = ((c * premise3) + aux6_16) from aux6_17), (show (aux6_14 : ℝ) = (aux6_18 + aux6_19) from aux6_20),
          (show (aux6_16 : ℝ) = aux6_21 from aux6_23), (show (aux6_19 : ℝ) = (2 * aux6_24) from aux6_25),
          (show ((2 * aux6_26) : ℝ) = aux6_28 from aux6_31), (show ((2 * aux6_32) : ℝ) = aux6_34 from aux6_36),
          (show ((1048576 * (-(@Rules.L false c))) : ℝ) ≤ aux6_7 from aux6_38), (show (aux6_40 : ℝ) = aux6_32 from aux6_44),
          (show (aux6_45 : ℝ) = ((@Rules.L false c) + aux6_24) from aux6_49),
          (show ((65536 * aux6_45) : ℝ) < ((c * premise3) + (1048576 * 1)) from aux6_50),
          (show (aux6_34 : ℝ) = aux6_9 from aux6_53), (show (aux6_28 : ℝ) = aux6_40 from aux6_57),
          (show ((18446744073709551616 * 1) : ℝ) < aux6_26 from @RealTerm.notLe aux6_26 (18446744073709551616 * 1) (@revLe
          (@RealTerm.le aux6_26 (18446744073709551616 * 1)) aux6_58 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 64 aux6_26 1 aux6_62) (show (((@Rules.L false 1) + (64 *
          (@Rules.L false 2))) : ℝ) < aux6_58 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
          from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux6_63), (show ((10 *
          (@Rules.L false 2)) : ℝ) < (7 * 1) from aux6_65), (show ((10485753 * 1) : ℝ) < (5 * aux6_58) from aux6_77),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (aux6_18 : ℝ) ≤ aux6_21 from premise6),
          (show (aux6_9 : ℝ) ≤ aux6_24 from @Rules.compareLe false false false 0 0 aux6_8 premise3 aux6_52
          (show (aux6_8 : ℝ) ≤ premise3 from by linarith only [(show (aux6_78 : ℝ) = (premise3 + aux6_8) from aux6_79),
          (show ((2 * aux6_8) : ℝ) < aux6_78 from @RealTerm.notLe aux6_78 (2 * aux6_8) (@revLe
          (@RealTerm.le aux6_78 (2 * aux6_8)) aux6_80 (aux6_9 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 1 aux6_78 aux6_8 (show (((0 : ℝ)) : ℝ) < aux6_78 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < premise3 from aux6_47), (show (((0 : ℝ)) : ℝ) ≤ aux6_8
          from @RealTerm.weaken ((0 : ℝ)) aux6_8 aux6_52), (show (aux6_78 : ℝ) = (premise3 + aux6_8) from aux6_79)]))
          (show ((aux6_9 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) : ℝ) < aux6_80 from by
          simp only [Nat.cast_one]
          linarith only [(show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux6_64.2),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux6_81 : ℝ) = (20 * aux6_80) from aux6_82),
              (show ((2 * aux6_26) : ℝ) = aux6_28 from aux6_31), (show ((2 * aux6_32) : ℝ) = aux6_34 from aux6_36),
              (show (aux6_40 : ℝ) = aux6_32 from aux6_44), (show (aux6_34 : ℝ) = aux6_9 from aux6_53),
              (show (aux6_28 : ℝ) = aux6_40 from aux6_57), (show ((18446744073709551616 * 1) : ℝ) < aux6_26
              from @RealTerm.notLe aux6_26 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux6_26 (18446744073709551616 * 1)) aux6_58 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux6_26 1 aux6_62) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux6_58 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux6_63), (show ((10 *
              (@Rules.L false 2)) : ℝ) < (7 * 1) from aux6_65), (show ((10485753 * 1) : ℝ) < (5 * aux6_58) from aux6_77),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show ((256 * aux6_9) : ℝ) < aux6_81
              from @RealTerm.notLe aux6_81 (256 * aux6_9) (@revLe (@RealTerm.le aux6_81 (256 * aux6_9)) aux6_83 (aux6_69 + (8 *
              (@Rules.L false 2))) (@Rules.compareLe false false false 0 8 aux6_81 aux6_9
              (show (((0 : ℝ)) : ℝ) < aux6_81 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux6_80 from by linarith only [
              (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L false 1) from @RealTerm.eqGe (@Rules.L false 1) ((0 : ℝ)) aux6_63),
              (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L false 2) from @RealTerm.weaken ((0 : ℝ)) (@Rules.L false 2)
              (show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ 1
              from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 *
              (@Rules.L false 2)) from aux6_64.1)])), (show (((@Rules.L false 1) + (54 *
              (@Rules.L false 2))) : ℝ) < aux6_80 from @Rules.compareLt false false false 54 0 1 aux6_78 @Rules.one_rule
              (show ((18014398509481984 * 1) : ℝ) < aux6_78 from by linarith only [
              (show ((180142490440957957 * 1) : ℝ) < (5 * aux6_78) from by linarith only [(show (1 : ℝ) ≤ premise3 from premise4),
              (show ((180142490440957952 * 1) : ℝ) < (5 * aux6_8) from by linarith only [
              (show ((2748756262912 * 1) : ℝ) < (5 * aux6_9) from by linarith only [
              (show ((2748756262912 * 1) : ℝ) < (5 * aux6_34) from by linarith only [
              (show ((1374378131456 * 1) : ℝ) < (5 * aux6_32) from by linarith only [
              (show ((1374378131456 * 1) : ℝ) < (5 * aux6_40) from by linarith only [
              (show ((1374378131456 * 1) : ℝ) < (5 * aux6_28) from by linarith only [
              (show ((687189065728 * 1) : ℝ) < (5 * aux6_26) from by linarith only [
              (show ((10485753 * 1) : ℝ) < (5 * aux6_58) from aux6_77), (show ((65536 * aux6_58) : ℝ) < (aux6_26 +
              (1048576 * 1)) from ((@Rules.log_rules false aux6_26).2).1 (@RealTerm.weaken ((0 : ℝ)) aux6_26 aux6_62))]),
              (show ((2 * aux6_26) : ℝ) = aux6_28 from aux6_31)]), (show (aux6_28 : ℝ) = aux6_40 from aux6_57)]),
              (show (aux6_40 : ℝ) = aux6_32 from aux6_44)]), (show ((2 * aux6_32) : ℝ) = aux6_34 from aux6_36)]),
              (show (aux6_34 : ℝ) = aux6_9 from aux6_53)]), (show ((65536 * aux6_9) : ℝ) < (aux6_8 + (1048576 * 1))
              from ((@Rules.log_rules false aux6_8).2).1 (@RealTerm.weaken ((0 : ℝ)) aux6_8 aux6_52))]),
              (show (aux6_78 : ℝ) = (premise3 + aux6_8) from aux6_79)]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))]),
              (show (aux6_81 : ℝ) = (20 * aux6_80) from aux6_82)])) (show ((aux6_69 + (8 *
              (@Rules.L false 2))) : ℝ) < aux6_83 from by linarith only [(show ((100 *
              (@Rules.L false 2)) : ℝ) < (70 * 1) from aux6_64.2), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show (aux6_7 : ℝ) < aux6_69 from aux6_72), (show (2 : ℝ) = (2 * 1) from aux6_70),
              (show ((1048576 * 2) : ℝ) ≤ aux6_7 from aux6_71), (show ((1048576 * aux6_4) : ℝ) ≤ aux6_7 from
              (@Asym.costSpecs aux6_7 1048576 aux6_4 (@Asym.envelopeRight aux6_7 aux6_3 aux6_5 aux6_37)).1),
              (show ((65536 * aux6_84) : ℝ) < (aux6_83 + (1048576 * 1)) from ((@Rules.log_rules false aux6_83).2).1
              (@RealTerm.weaken ((0 : ℝ)) aux6_83 aux6_85)), (show (aux6_87 : ℝ) = (aux6_4 + aux6_84)
              from aux6_89.2.2.2.2.2.2.2.2.2.2.1 aux6_106), (show (aux6_69 : ℝ) < (aux6_87 + (3 *
              (@Rules.L false 2))) from @Rules.compareLt false false false 0 3 aux6_9 aux6_86 aux6_59
              (show (aux6_9 : ℝ) < (8 * aux6_86) from by
              have normalize0 := (show (aux6_99 : ℝ) < (aux6_107 + ((↑(1 : ℕ) : ℝ) *
                  (@Rules.L false 2))) from @Rules.compareLt false false false 0 1 aux6_14 aux6_18 aux6_102
                  (show (aux6_14 : ℝ) < (2 * aux6_18) from by linarith only [(show (aux6_13 : ℝ) < aux6_14 from aux6_15),
                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux6_7 : ℝ) < aux6_9 from aux6_12),
                  (show (aux6_13 : ℝ) = ((c * premise3) + aux6_16) from aux6_17),
                  (show (aux6_14 : ℝ) = (aux6_18 + aux6_19) from aux6_20), (show (aux6_16 : ℝ) = aux6_21 from aux6_23),
                  (show (aux6_19 : ℝ) = (2 * aux6_24) from aux6_25), (show ((2 * aux6_26) : ℝ) = aux6_28 from aux6_31),
                  (show ((2 * aux6_32) : ℝ) = aux6_34 from aux6_36), (show ((1048576 * (-(@Rules.L false c))) : ℝ) ≤ aux6_7
                  from aux6_38), (show (aux6_91 : ℝ) = aux6_26 from aux6_95), (show (aux6_40 : ℝ) = aux6_32 from aux6_44),
                  (show (aux6_45 : ℝ) = ((@Rules.L false c) + aux6_24) from aux6_49),
                  (show ((65536 * aux6_45) : ℝ) < ((c * premise3) + (1048576 * 1)) from aux6_50),
                  (show ((65536 * aux6_91) : ℝ) < (aux6_21 + (1048576 * 1)) from aux6_97),
                  (show (aux6_34 : ℝ) = aux6_9 from aux6_53), (show (aux6_28 : ℝ) = aux6_40 from aux6_57),
                  (show (aux6_98 : ℝ) < aux6_99 from aux6_101), (show ((65536 * aux6_99) : ℝ) < (aux6_14 + (1048576 * 1))
                  from aux6_103), (show ((18446744073709551616 * 1) : ℝ) < aux6_26
                  from @RealTerm.notLe aux6_26 (18446744073709551616 * 1) (@revLe
                  (@RealTerm.le aux6_26 (18446744073709551616 * 1)) aux6_58 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
                  (@Rules.compareLe false false false 0 64 aux6_26 1 aux6_62)
                  (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux6_58 from by linarith only [
                  (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux6_63),
                  (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux6_65),
                  (show ((10485753 * 1) : ℝ) < (5 * aux6_58) from aux6_77), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
                  (show (aux6_91 : ℝ) < aux6_98 from aux6_108)]))
              simp only [Nat.cast_one] at normalize0
              linarith only [(show (aux6_98 : ℝ) < aux6_99 from aux6_101), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                  (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux6_64.2),
                  (show (aux6_107 : ℝ) = aux6_86 from aux6_90.1), (show ((2 * aux6_26) : ℝ) = aux6_28 from aux6_31),
                  (show ((2 * aux6_32) : ℝ) = aux6_34 from aux6_36), (show (aux6_91 : ℝ) = aux6_26 from aux6_95),
                  (show (aux6_40 : ℝ) = aux6_32 from aux6_44), (show (aux6_34 : ℝ) = aux6_9 from aux6_53),
                  (show (aux6_28 : ℝ) = aux6_40 from aux6_57), (show (aux6_91 : ℝ) < aux6_98 from aux6_108), normalize0,
                  (show ((18446744073709551616 * 1) : ℝ) < aux6_86 from @RealTerm.notLe aux6_86 (18446744073709551616 * 1)
                  (@revLe (@RealTerm.le aux6_86 (18446744073709551616 * 1)) aux6_87 ((@Rules.L false 1) + (64 *
                  (@Rules.L false 2))) (@Rules.compareLe false false false 0 64 aux6_86 1 aux6_106)
                  (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux6_87 from by linarith only [
                  (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux6_63),
                  (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux6_65),
                  (show ((20971499 * 1) : ℝ) < (10 * aux6_87) from by linarith only [
                  (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux6_65),
                  (show ((2097152 * 1) : ℝ) < aux6_69 from aux6_73), (show (aux6_69 : ℝ) ≤ (aux6_87 + (3 *
                  (@Rules.L false 2))) from @Rules.compareLe false false false 0 3 aux6_9 aux6_86 aux6_59
                  (show (aux6_9 : ℝ) ≤ (8 * aux6_86) from by
                  have normalize0 := (show (aux6_99 : ℝ) ≤ (aux6_107 + ((↑(1 : ℕ) : ℝ) *
                      (@Rules.L false 2))) from @Rules.compareLe false false false 0 1 aux6_14 aux6_18 aux6_102
                      (show (aux6_14 : ℝ) ≤ (2 * aux6_18) from by linarith only [(show (aux6_7 : ℝ) < aux6_9 from aux6_12),
                      (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux6_13 : ℝ) < aux6_14 from aux6_15),
                      (show (aux6_13 : ℝ) = ((c * premise3) + aux6_16) from aux6_17),
                      (show (aux6_14 : ℝ) = (aux6_18 + aux6_19) from aux6_20), (show (aux6_16 : ℝ) = aux6_21 from aux6_23),
                      (show (aux6_92 : ℝ) = aux6_91 from aux6_93), (show (aux6_19 : ℝ) = (2 * aux6_24) from aux6_25),
                      (show ((2 * aux6_26) : ℝ) = aux6_28 from aux6_31), (show ((2 * aux6_32) : ℝ) = aux6_34 from aux6_36),
                      (show ((1048576 * (-(@Rules.L false c))) : ℝ) ≤ aux6_7 from aux6_38),
                      (show (aux6_91 : ℝ) = aux6_26 from aux6_95), (show (aux6_40 : ℝ) = aux6_32 from aux6_44),
                      (show (aux6_45 : ℝ) = ((@Rules.L false c) + aux6_24) from aux6_49),
                      (show ((65536 * aux6_45) : ℝ) < ((c * premise3) + (1048576 * 1)) from aux6_50),
                      (show ((65536 * aux6_91) : ℝ) < (aux6_21 + (1048576 * 1)) from aux6_97),
                      (show (aux6_34 : ℝ) = aux6_9 from aux6_53), (show (aux6_28 : ℝ) = aux6_40 from aux6_57),
                      (show (aux6_98 : ℝ) < aux6_99 from aux6_101), (show ((65536 * aux6_99) : ℝ) < (aux6_14 + (1048576 * 1))
                      from aux6_103), (show ((18446744073709551616 * 1) : ℝ) < aux6_26
                      from @RealTerm.notLe aux6_26 (18446744073709551616 * 1) (@revLe
                      (@RealTerm.le aux6_26 (18446744073709551616 * 1)) aux6_58 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
                      (@Rules.compareLe false false false 0 64 aux6_26 1 aux6_62)
                      (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux6_58 from by linarith only [
                      (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux6_63),
                      (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux6_65),
                      (show ((10485753 * 1) : ℝ) < (5 * aux6_58) from aux6_77),
                      (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (aux6_92 : ℝ) ≤ aux6_98 from aux6_105)]))
                  simp only [Nat.cast_one] at normalize0
                  linarith only [(show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux6_64.2),
                      (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux6_107 : ℝ) = aux6_86 from aux6_90.1),
                      (show ((2 * aux6_26) : ℝ) = aux6_28 from aux6_31), (show ((2 * aux6_32) : ℝ) = aux6_34 from aux6_36),
                      (show (aux6_91 : ℝ) = aux6_26 from aux6_95), (show (aux6_40 : ℝ) = aux6_32 from aux6_44),
                      (show (aux6_34 : ℝ) = aux6_9 from aux6_53), (show (aux6_28 : ℝ) = aux6_40 from aux6_57),
                      (show (aux6_98 : ℝ) < aux6_99 from aux6_101), (show ((18446744073709551616 * 1) : ℝ) < aux6_26
                      from @RealTerm.notLe aux6_26 (18446744073709551616 * 1) (@revLe
                      (@RealTerm.le aux6_26 (18446744073709551616 * 1)) aux6_58 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
                      (@Rules.compareLe false false false 0 64 aux6_26 1 aux6_62)
                      (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux6_58 from by linarith only [
                      (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux6_63),
                      (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux6_65),
                      (show ((10485753 * 1) : ℝ) < (5 * aux6_58) from aux6_77),
                      (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), normalize0,
                      (show (aux6_91 : ℝ) < aux6_98 from aux6_108)]))]), (show (((0 : ℝ)) : ℝ) < 1
                      from @Rules.one_rule)])))]))])))])))]))]) (fun premise6 => let aux6_0 : ℝ := @Rules.L false (premise3 ^ 2);
      let aux6_1 : ℝ := @Rules.L false aux6_0;
      let aux6_2 : ℝ := (↑D * Transcendence.Arith.Scl.Rules.L false (log ((premise3 + log ↑premise1) ^ 20)) : ℝ);
      let aux6_3 : ℝ := @Rules.L false aux6_2;
      let aux6_4 : ℝ := @Rules.L false premise3;
      let aux6_5 : ℝ := @Rules.L false ((↑premise1 : ℝ));
      let aux6_6 : ℝ := @Rules.L false aux6_5;
      let aux6_7 : ℝ := @Asym.costOf 1048576 1;
      let aux6_8 : ℝ := @Asym.costOf 1048576 2;
      let aux6_9 : ℝ := @Asym.envelope aux6_7 aux6_8;
      let aux6_10 : ℝ := @Asym.costOf 1048576 (@Rules.L false c);
      let aux6_11 : ℝ := @Rules.L false ((↑D : ℝ));
      let aux6_12 : ℝ := @Asym.costOf 1048576 aux6_11;
      let aux6_13 : ℝ := @Asym.envelope aux6_10 aux6_12;
      let aux6_14 : ℝ := @Asym.envelope aux6_9 aux6_13;
      let aux6_15 := @Asym.envelopeLeft aux6_14 aux6_9 aux6_13 (@RealTerm.reflex aux6_14);
      let aux6_16 := @Asym.wideTail false aux6_14 2 ((↑premise1 : ℝ)) (@Internal.here ℕ atTop (fun premise7 => @Asym.Wide false
          (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) (@Asym.envelope
          (@Asym.costOf 1048576 (@Rules.L false c)) (@Asym.costOf 1048576 (@Rules.L false ((↑D : ℝ)))))) 3 ((↑premise7 : ℝ)))
          (@Asym.natTop false aux6_14 3 ℕ atTop (fun premise7 => premise7) (@Asym.idTendsto ℕ atTop)) premise1
          premise2.1.2.1.1.1.1);
      let aux6_17 := @Asym.wideTail false aux6_14 1 aux6_5 aux6_16;
      let aux6_18 := @Asym.wideHead false aux6_14 1 aux6_6 aux6_17;
      let aux6_19 := @chainWS ((0 : ℝ)) aux6_14 aux6_6 (@RealTerm.weaken ((0 : ℝ)) aux6_14
          (show (((0 : ℝ)) : ℝ) < aux6_14 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux6_14 from (@Asym.costSpecs aux6_14 1048576 1
          (@Asym.envelopeLeft aux6_14 aux6_7 aux6_8 aux6_15)).1)])) aux6_18;
      let aux6_20 := @chainWS ((0 : ℝ)) aux6_14 aux6_5 (@RealTerm.weaken ((0 : ℝ)) aux6_14
          (show (((0 : ℝ)) : ℝ) < aux6_14 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux6_14 from (@Asym.costSpecs aux6_14 1048576 1
          (@Asym.envelopeLeft aux6_14 aux6_7 aux6_8 aux6_15)).1)])) (@Asym.wideHead false aux6_14 2 aux6_5 aux6_16);
      let aux6_21 : ℝ := (premise3 + log ↑premise1 : ℝ);
      let aux6_22 : ℝ := (log ↑premise1 : ℝ);
      let aux6_23 := @Rules.add_rule premise3 aux6_22;
      let aux6_24 : ℝ := @Rules.L false aux6_21;
      let aux6_25 := @chainSW ((0 : ℝ)) 1 premise3 @Rules.one_rule premise4;
      let aux6_26 := show (((0 : ℝ)) : ℝ) < aux6_21 from by linarith only [(show (((0 : ℝ)) : ℝ) < premise3 from aux6_25),
          (show (((0 : ℝ)) : ℝ) ≤ aux6_5 from @RealTerm.weaken ((0 : ℝ)) aux6_5 aux6_20),
          (show (aux6_21 : ℝ) = (premise3 + aux6_5) from aux6_23)];
      let aux6_27 := @Rules.log_two_false;
      let aux6_28 : ℝ := @Rules.L false (((premise3 + log ↑premise1) ^ 20 : ℝ));
      let aux6_29 := (((@Rules.npowLit false aux6_21 20 rfl).2).2).1;
      let aux6_30 : ℝ := (1 / 2 * Transcendence.Arith.Scl.Rules.L false (max 0 √(log ↑premise1)) : ℝ);
      let aux6_31 : ℝ := (max 0 √(log ↑premise1) : ℝ);
      let aux6_32 : ℝ := @Rules.L false aux6_31;
      let aux6_33 := @Rules.Scale.div 1 2 false 1 1 false 2 1 @Rules.Scale.one (@Rules.Scale.nat 2);
      let aux6_34 := @Rules.Scale.left (1 / 2) aux6_32 false 1 2 aux6_33;
      let aux6_35 := @Rules.Scale.linear aux6_30 aux6_32 false 1 1 aux6_34;
      let aux6_36 : ℝ := (1 / 2 * Transcendence.Arith.Scl.Rules.L false (max 0 (log ↑premise1)) : ℝ);
      let aux6_37 : ℝ := (max 0 (log ↑premise1) : ℝ);
      let aux6_38 : ℝ := @Rules.L false aux6_37;
      let aux6_39 := @Rules.Scale.left (1 / 2) aux6_38 false 1 2 aux6_33;
      let aux6_40 := @Rules.Scale.linear aux6_36 aux6_38 false 1 1 aux6_39;
      let aux6_41 : ℝ := (max 0 (log ↑premise1) ^ (1 / 2 : ℝ) : ℝ);
      let aux6_42 : ℝ := @Rules.L false aux6_41;
      let aux6_43 := @Rules.rpow_rules false aux6_37 (1 / 2);
      let aux6_44 := @Rules.max_rules 0 aux6_22;
      let aux6_45 := aux6_43.2.2.1 aux6_44.1;
      let aux6_46 := @Rules.compareEq false aux6_37 aux6_5 (aux6_44.2.2.1 (@RealTerm.weaken ((0 : ℝ)) aux6_5 aux6_20));
      let aux6_47 : ℝ := (√(log ↑premise1) : ℝ);
      let aux6_48 := @Rules.max_rules 0 aux6_47;
      let aux6_49 := @Rules.sqrt_rule aux6_22;
      let aux6_50 := aux6_48.2.2.1 (@chainWW ((0 : ℝ)) aux6_41 aux6_47 (aux6_43.1 aux6_44.1) (@RealTerm.eqGe aux6_47 aux6_41 aux6_49));
      let aux6_51 := @Rules.compareEq false aux6_31 aux6_41 (@eqComp aux6_31 aux6_47 aux6_41 aux6_50 aux6_49);
      let aux6_52 : ℝ := @Rules.L false aux6_30;
      let aux6_53 := @chainSW ((0 : ℝ)) aux6_6 aux6_38 aux6_19 (@liftLe false aux6_5 aux6_37 aux6_44.2.1 aux6_20);
      let aux6_54 := @chainSW ((0 : ℝ)) aux6_42 aux6_32 (@chainSW ((0 : ℝ)) aux6_36 aux6_42
          (show (((0 : ℝ)) : ℝ) < aux6_36 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux6_38 from aux6_53),
          (show ((2 * aux6_36) : ℝ) = aux6_38 from aux6_40)]) (@RealTerm.eqGe aux6_42 aux6_36 aux6_45))
          (@RealTerm.eqGe aux6_32 aux6_42 aux6_51);
      let aux6_55 := show (((0 : ℝ)) : ℝ) < aux6_30 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux6_32 from aux6_54),
          (show ((2 * aux6_30) : ℝ) = aux6_32 from aux6_35)];
      let aux6_56 := @Rules.log_one_rule false;
      let aux6_57 := show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
          (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux6_27.2)];
      let aux6_58 : ℝ := @Rules.L false aux6_32;
      let aux6_59 : ℝ := @Rules.L false aux6_36;
      let aux6_60 : ℝ := @Rules.L false aux6_38;
      let aux6_61 : ℝ := @Rules.L false aux6_6;
      let aux6_62 := @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2);
      let aux6_63 := (@Asym.costSpecs aux6_14 1048576 2 (@Asym.envelopeRight aux6_14 aux6_7 aux6_8 aux6_15)).1;
      let aux6_64 := @Asym.wideHead false aux6_14 0 aux6_61 (@Asym.wideTail false aux6_14 0 aux6_6 aux6_17);
      let aux6_65 := @chainWS (2097152 * 1) aux6_14 aux6_61 (show ((2097152 * 1) : ℝ) ≤ aux6_14 from by linarith only [
          (show ((2 * 1) : ℝ) ≤ 2 from @RealTerm.eqGe 2 (2 * 1) aux6_62), (show ((1048576 * 2) : ℝ) ≤ aux6_14
          from aux6_63)]) aux6_64;
      let aux6_66 : ℝ := @Rules.Scale.K false 1 2;
      let aux6_67 : ℝ := @Rules.Scale.K false 2 1;
      let aux6_68 := show ((-(7 * 1)) : ℝ) < (10 * aux6_66) from by linarith only [
          (show ((10 * aux6_67) : ℝ) < (7 * 1) from by linarith only [(show ((10 *
          (@Rules.L false 2)) : ℝ) < (7 * 1) from aux6_57), (show (aux6_67 : ℝ) =
          (@Rules.L false 2) from @Rules.Scale.K2 false)]), (show (aux6_66 : ℝ) = -aux6_67 from @Rules.Scale.Kinv false 2)];
      let aux6_69 := show ((10485753 * 1) : ℝ) < (5 * aux6_52) from by linarith only [
          (show ((20971513 * 1) : ℝ) < (10 * aux6_58) from by linarith only [(show ((20971513 * 1) : ℝ) < (10 * aux6_59)
          from by linarith only [(show ((2097152 * 1) : ℝ) < aux6_60 from @chainSW (2097152 * 1) aux6_61 aux6_60 aux6_65
          (@RealTerm.eqGe aux6_60 aux6_61 (@Rules.compareEq false aux6_38 aux6_6 aux6_46))),
          (show ((-(7 * 1)) : ℝ) < (10 * aux6_66) from aux6_68), (show (aux6_59 : ℝ) = (aux6_60 + aux6_66) from
          (@Rules.Scale.lift false aux6_36 aux6_38 false 1 2 aux6_39 rfl).1 aux6_53)]),
          (show (aux6_58 : ℝ) = aux6_59 from @Rules.compareEq false aux6_32 aux6_36
          (@eqComp aux6_32 aux6_42 aux6_36 aux6_51 aux6_45))]), (show ((-(7 * 1)) : ℝ) < (10 * aux6_66) from aux6_68),
          (show (aux6_52 : ℝ) = (aux6_58 + aux6_66) from (@Rules.Scale.lift false aux6_30 aux6_32 false 1 2 aux6_34 rfl).1
          aux6_54)];
      let aux6_70 : ℝ := @Rules.L false aux6_28;
      let aux6_71 := show (((0 : ℝ)) : ℝ) < aux6_28 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux6_24 from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L false 1) from @RealTerm.eqGe (@Rules.L false 1) ((0 : ℝ)) aux6_56),
          (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L false 2) from @RealTerm.weaken ((0 : ℝ)) (@Rules.L false 2)
          (show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ 1
          from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 *
          (@Rules.L false 2)) from aux6_27.1)])), (show (((@Rules.L false 1) + (54 *
          (@Rules.L false 2))) : ℝ) < aux6_24 from @Rules.compareLt false false false 54 0 1 aux6_21 @Rules.one_rule
          (show ((18014398509481984 * 1) : ℝ) < aux6_21 from by linarith only [(show ((180142490440957957 * 1) : ℝ) <
          (5 * aux6_21) from by linarith only [(show (1 : ℝ) ≤ premise3 from premise4),
          (show ((180142490440957952 * 1) : ℝ) < (5 * aux6_5) from by linarith only [
          (show ((2748756262912 * 1) : ℝ) < (5 * aux6_6) from by linarith only [(show ((2748756262912 * 1) : ℝ) <
          (5 * aux6_38) from by linarith only [(show ((1374378131456 * 1) : ℝ) < (5 * aux6_36) from by linarith only [
          (show ((1374378131456 * 1) : ℝ) < (5 * aux6_42) from by linarith only [(show ((1374378131456 * 1) : ℝ) <
          (5 * aux6_32) from by linarith only [(show ((687189065728 * 1) : ℝ) < (5 * aux6_30) from by linarith only [
          (show ((10485753 * 1) : ℝ) < (5 * aux6_52) from aux6_69), (show ((65536 * aux6_52) : ℝ) < (aux6_30 + (1048576 * 1))
          from ((@Rules.log_rules false aux6_30).2).1 (@RealTerm.weaken ((0 : ℝ)) aux6_30 aux6_55))]),
          (show ((2 * aux6_30) : ℝ) = aux6_32 from aux6_35)]), (show (aux6_32 : ℝ) = aux6_42 from aux6_51)]),
          (show (aux6_42 : ℝ) = aux6_36 from aux6_45)]), (show ((2 * aux6_36) : ℝ) = aux6_38 from aux6_40)]),
          (show (aux6_38 : ℝ) = aux6_6 from aux6_46)]), (show ((65536 * aux6_6) : ℝ) < (aux6_5 + (1048576 * 1))
          from ((@Rules.log_rules false aux6_5).2).1 (@RealTerm.weaken ((0 : ℝ)) aux6_5 aux6_20))]),
          (show (aux6_21 : ℝ) = (premise3 + aux6_5) from aux6_23)]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))]),
          (show (aux6_28 : ℝ) = (20 * aux6_24) from aux6_29)];
      let aux6_72 := @Asym.envelopeRight aux6_14 aux6_9 aux6_13 (@RealTerm.reflex aux6_14);
      let aux6_73 := (@Asym.costSpecs aux6_14 1048576 aux6_11 (@Asym.envelopeRight aux6_14 aux6_10 aux6_12 aux6_72)).1;
      let aux6_74 : ℝ := @Rules.L false aux6_70;
      let aux6_75 := show (((0 : ℝ)) : ℝ) < aux6_70 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤
          (@Rules.L false 1) from @RealTerm.eqGe (@Rules.L false 1) ((0 : ℝ)) aux6_56),
          (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L false 2) from @RealTerm.weaken ((0 : ℝ)) (@Rules.L false 2)
          (show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ 1
          from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 *
          (@Rules.L false 2)) from aux6_27.1)])), (show (((@Rules.L false 1) + (64 *
          (@Rules.L false 2))) : ℝ) < aux6_70 from @Rules.compareLt false false false 64 0 1 aux6_28 @Rules.one_rule
          (show ((18446744073709551616 * 1) : ℝ) < aux6_28 from by linarith only [
          (show ((368934881474191032320 * 1) : ℝ) < aux6_28 from by linarith only [
          (show ((18446744073709551616 * 1) : ℝ) < aux6_24 from @chainSW (18446744073709551616 * 1) aux6_6 aux6_24
          (@RealTerm.notLe aux6_6 (18446744073709551616 * 1) (@revLe (@RealTerm.le aux6_6 (18446744073709551616 * 1)) aux6_61
          ((@Rules.L false 1) + (64 * (@Rules.L false 2))) (@Rules.compareLe false false false 0 64 aux6_6 1 aux6_19)
          (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux6_61 from by linarith only [
          (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux6_56),
          (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux6_57), (show ((2097152 * 1) : ℝ) < aux6_61 from aux6_65),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))) (@Rules.compareLe false false false 0 0 aux6_5 aux6_21 aux6_20
          (show (aux6_5 : ℝ) ≤ aux6_21 from by linarith only [(show (aux6_21 : ℝ) = (premise3 + aux6_5) from aux6_23),
          (show (-premise3 : ℝ) ≤ ((0 : ℝ)) from by linarith only [(show (1 : ℝ) ≤ premise3 from premise4),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])]))), (show (aux6_28 : ℝ) = (20 * aux6_24) from aux6_29)]),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))];
      let aux6_76 := ((@Rules.log_rules false aux6_70).2).1 (@RealTerm.weaken ((0 : ℝ)) aux6_70 aux6_75);
      let aux6_77 : ℝ := (log ((premise3 + log ↑premise1) ^ 20) : ℝ);
      let aux6_78 := @Rules.mul_rules false ((↑D : ℝ)) (@Rules.L false aux6_77);
      let aux6_79 : ℝ := (log ((premise3 + log ↑premise1) ^ 20) ^ D : ℝ);
      let aux6_80 := ((@Rules.pow_rules false aux6_77 D).2).2;
      let aux6_81 : ℝ := (c * premise3 + √√(log ↑premise1) : ℝ);
      let aux6_82 : ℝ := (log ((premise3 + log ↑premise1) ^ 20) ^ D + log (premise3 ^ 2) : ℝ);
      let aux6_83 := @Asym.realNLe aux6_82 aux6_81 premise5;
      let aux6_84 : ℝ := (√√(log ↑premise1) : ℝ);
      let aux6_85 := @Rules.add_rule (c * premise3) aux6_84;
      let aux6_86 := @Rules.add_rule aux6_79 (log (premise3 ^ 2));
      let aux6_87 : ℝ := (max 0 √(log ↑premise1) ^ (1 / 2 : ℝ) : ℝ);
      let aux6_88 := @Rules.sqrt_rule aux6_47;
      let aux6_89 : ℝ := @Rules.L false aux6_87;
      let aux6_90 : ℝ := @Rules.L false aux6_84;
      let aux6_91 := (((@Rules.npowLit false premise3 2 rfl).2).2).1;
      let aux6_92 := (@Asym.costSpecs aux6_14 1048576 (@Rules.L false c) (@Asym.envelopeLeft aux6_14 aux6_10 aux6_12 aux6_72)).2;
      let aux6_93 := @Rules.rpow_rules false aux6_31 (1 / 2);
      let aux6_94 := aux6_93.2.2.1 aux6_48.1;
      let aux6_95 : ℝ := @Rules.L false (c * premise3);
      let aux6_96 := @Rules.mul_rules false c premise3;
      let aux6_97 := aux6_96.1 hc aux6_25;
      let aux6_98 := aux6_96.2.2.2.2.2.2.2.2.2.2.1 aux6_97;
      let aux6_99 := ((@Rules.log_rules false (c * premise3)).2).1 (@RealTerm.weaken ((0 : ℝ)) (c * premise3) aux6_97);
      let aux6_100 := aux6_93.1 aux6_48.1;
      let aux6_101 := ((@Rules.log_rules false aux6_87).2).1 aux6_100;
      let aux6_102 : ℝ := @Rules.L false aux6_81;
      let aux6_103 : ℝ := @Rules.L false aux6_82;
      let aux6_104 := show (((0 : ℝ)) : ℝ) < aux6_81 from by linarith only [(show (((0 : ℝ)) : ℝ) < (c * premise3) from aux6_97),
          (show (((0 : ℝ)) : ℝ) ≤ aux6_84 from @chainWW ((0 : ℝ)) aux6_87 aux6_84 aux6_100
          (@RealTerm.eqGe aux6_84 aux6_87 aux6_88)), (show (aux6_81 : ℝ) = ((c * premise3) + aux6_84) from aux6_85)];
      let aux6_105 := @liftLt false aux6_81 aux6_82 aux6_83 aux6_104;
      let aux6_106 := @chainWS ((0 : ℝ)) aux6_81 aux6_82 (@RealTerm.weaken ((0 : ℝ)) aux6_81 aux6_104) aux6_83;
      let aux6_107 := ((@Rules.log_rules false aux6_82).2).1 (@RealTerm.weaken ((0 : ℝ)) aux6_82 aux6_106);
      let aux6_108 := aux6_93.2.1 (@chainSW ((0 : ℝ)) aux6_47 aux6_31 (@chainSW ((0 : ℝ)) aux6_41 aux6_47 (aux6_43.2.1
          (@chainSW ((0 : ℝ)) aux6_5 aux6_37 aux6_20 aux6_44.2.1)) (@RealTerm.eqGe aux6_47 aux6_41 aux6_49))
          (@RealTerm.eqGe aux6_31 aux6_47 aux6_50));
      let aux6_109 := aux6_78.2.2.2.2.2.2.2.2.2.2.1 (aux6_78.1 (@RealTerm.notLe ((↑D : ℝ)) ((0 : ℝ)) (@revEq
          (@RealTerm.le ((↑D : ℝ)) ((0 : ℝ))) aux6_79 1 aux6_80.2.1 (show (1 : ℝ) < aux6_79 from by linarith only [
          (show (aux6_14 : ℝ) < aux6_6 from aux6_18), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux6_81 : ℝ) < aux6_82 from aux6_83), (show (aux6_81 : ℝ) = ((c * premise3) + aux6_84) from aux6_85),
          (show (aux6_82 : ℝ) = (aux6_79 + aux6_0) from aux6_86), (show (aux6_84 : ℝ) = aux6_87 from aux6_88),
          (show (aux6_90 : ℝ) = aux6_89 from @Rules.compareEq false aux6_84 aux6_87 aux6_88),
          (show (aux6_0 : ℝ) = (2 * aux6_4) from aux6_91), (show ((2 * aux6_30) : ℝ) = aux6_32 from aux6_35),
          (show ((2 * aux6_36) : ℝ) = aux6_38 from aux6_40), (show ((1048576 * (-(@Rules.L false c))) : ℝ) ≤ aux6_14
          from aux6_92), (show (aux6_89 : ℝ) = aux6_30 from aux6_94), (show (aux6_42 : ℝ) = aux6_36 from aux6_45),
          (show (aux6_95 : ℝ) = ((@Rules.L false c) + aux6_4) from aux6_98),
          (show ((65536 * aux6_95) : ℝ) < ((c * premise3) + (1048576 * 1)) from aux6_99),
          (show ((65536 * aux6_89) : ℝ) < (aux6_87 + (1048576 * 1)) from aux6_101), (show (aux6_38 : ℝ) = aux6_6 from aux6_46),
          (show (aux6_32 : ℝ) = aux6_42 from aux6_51), (show (aux6_102 : ℝ) < aux6_103 from aux6_105),
          (show ((65536 * aux6_103) : ℝ) < (aux6_82 + (1048576 * 1)) from aux6_107),
          (show ((18446744073709551616 * 1) : ℝ) < aux6_30 from @RealTerm.notLe aux6_30 (18446744073709551616 * 1) (@revLe
          (@RealTerm.le aux6_30 (18446744073709551616 * 1)) aux6_52 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 64 aux6_30 1 aux6_55) (show (((@Rules.L false 1) + (64 *
          (@Rules.L false 2))) : ℝ) < aux6_52 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
          from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux6_56), (show ((10 *
          (@Rules.L false 2)) : ℝ) < (7 * 1) from aux6_57), (show ((10485753 * 1) : ℝ) < (5 * aux6_52) from aux6_69),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (aux6_90 : ℝ) ≤ aux6_102
          from @Rules.compareLe false false false 0 0 aux6_84 aux6_81 (@chainSW ((0 : ℝ)) aux6_87 aux6_84 aux6_108
          (@RealTerm.eqGe aux6_84 aux6_87 aux6_88)) (show (aux6_84 : ℝ) ≤ aux6_81 from by linarith only [
          (show (aux6_81 : ℝ) = ((c * premise3) + aux6_84) from aux6_85), (show ((-(c * premise3)) : ℝ) ≤ ((0 : ℝ))
          from by linarith only [(show (((0 : ℝ)) : ℝ) < (c * premise3) from aux6_97)])]))]))) aux6_75);
      let aux6_110 : ℝ := @Rules.L false aux6_79;
      let aux6_111 := @Rules.compareLt false false false 0 1 aux6_82 aux6_79 aux6_106
          (show (aux6_82 : ℝ) < (2 * aux6_79) from by linarith only [(show (aux6_81 : ℝ) < aux6_82 from aux6_83),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux6_14 : ℝ) < aux6_6 from aux6_18),
          (show (aux6_81 : ℝ) = ((c * premise3) + aux6_84) from aux6_85), (show (aux6_82 : ℝ) = (aux6_79 + aux6_0) from aux6_86),
          (show (aux6_84 : ℝ) = aux6_87 from aux6_88), (show (aux6_0 : ℝ) = (2 * aux6_4) from aux6_91),
          (show ((2 * aux6_30) : ℝ) = aux6_32 from aux6_35), (show ((2 * aux6_36) : ℝ) = aux6_38 from aux6_40),
          (show ((1048576 * (-(@Rules.L false c))) : ℝ) ≤ aux6_14 from aux6_92), (show (aux6_89 : ℝ) = aux6_30 from aux6_94),
          (show (aux6_42 : ℝ) = aux6_36 from aux6_45), (show (aux6_95 : ℝ) = ((@Rules.L false c) + aux6_4) from aux6_98),
          (show ((65536 * aux6_95) : ℝ) < ((c * premise3) + (1048576 * 1)) from aux6_99),
          (show ((65536 * aux6_89) : ℝ) < (aux6_87 + (1048576 * 1)) from aux6_101), (show (aux6_38 : ℝ) = aux6_6 from aux6_46),
          (show (aux6_32 : ℝ) = aux6_42 from aux6_51), (show (aux6_102 : ℝ) < aux6_103 from aux6_105),
          (show ((65536 * aux6_103) : ℝ) < (aux6_82 + (1048576 * 1)) from aux6_107),
          (show ((18446744073709551616 * 1) : ℝ) < aux6_30 from @RealTerm.notLe aux6_30 (18446744073709551616 * 1) (@revLe
          (@RealTerm.le aux6_30 (18446744073709551616 * 1)) aux6_52 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 64 aux6_30 1 aux6_55) (show (((@Rules.L false 1) + (64 *
          (@Rules.L false 2))) : ℝ) < aux6_52 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
          from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux6_56), (show ((10 *
          (@Rules.L false 2)) : ℝ) < (7 * 1) from aux6_57), (show ((10485753 * 1) : ℝ) < (5 * aux6_52) from aux6_69),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (aux6_89 : ℝ) < aux6_102
          from @Rules.compareLt false false false 0 0 aux6_87 aux6_81 aux6_108 (show (aux6_87 : ℝ) < aux6_81 from by linarith only [
          (show (aux6_81 : ℝ) = ((c * premise3) + aux6_84) from aux6_85), (show (aux6_84 : ℝ) = aux6_87 from aux6_88),
          (show (((0 : ℝ)) : ℝ) < (c * premise3) from aux6_97)]))]);
      let aux6_112 := @Rules.compareLt false false false 0 0 (c * premise3) aux6_81 aux6_97
          (show ((c * premise3) : ℝ) < aux6_81 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux6_81 : ℝ) = ((c * premise3) + aux6_84) from aux6_85), (show (aux6_84 : ℝ) = aux6_87 from aux6_88),
          (show (aux6_89 : ℝ) = aux6_30 from aux6_94), (show ((65536 * aux6_89) : ℝ) < (aux6_87 + (1048576 * 1)) from aux6_101),
          (show ((18446744073709551616 * 1) : ℝ) < aux6_30 from @RealTerm.notLe aux6_30 (18446744073709551616 * 1) (@revLe
          (@RealTerm.le aux6_30 (18446744073709551616 * 1)) aux6_52 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 64 aux6_30 1 aux6_55) (show (((@Rules.L false 1) + (64 *
          (@Rules.L false 2))) : ℝ) < aux6_52 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
          from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux6_56), (show ((10 *
          (@Rules.L false 2)) : ℝ) < (7 * 1) from aux6_57), (show ((10485753 * 1) : ℝ) < (5 * aux6_52) from aux6_69),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])))]);
      let aux6_113 := @Rules.compareLt false false false 0 1 aux6_21 premise3 aux6_26
          (show (aux6_21 : ℝ) < (2 * premise3) from by linarith only [(show (aux6_21 : ℝ) = (premise3 + aux6_5) from aux6_23),
          (show ((2 * aux6_5) : ℝ) < aux6_21 from @RealTerm.notLe aux6_21 (2 * aux6_5) (@revLe
          (@RealTerm.le aux6_21 (2 * aux6_5)) aux6_24 (aux6_6 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 1 aux6_21 aux6_5 aux6_26) (show ((aux6_6 + ((↑(1 : ℕ) : ℝ) *
          (@Rules.L false 2))) : ℝ) < aux6_24 from by
          simp only [Nat.cast_one]
          linarith only [(show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux6_27.2),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux6_28 : ℝ) = (20 * aux6_24) from aux6_29),
              (show ((2 * aux6_30) : ℝ) = aux6_32 from aux6_35), (show ((2 * aux6_36) : ℝ) = aux6_38 from aux6_40),
              (show (aux6_42 : ℝ) = aux6_36 from aux6_45), (show (aux6_38 : ℝ) = aux6_6 from aux6_46),
              (show (aux6_32 : ℝ) = aux6_42 from aux6_51), (show ((18446744073709551616 * 1) : ℝ) < aux6_30
              from @RealTerm.notLe aux6_30 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux6_30 (18446744073709551616 * 1)) aux6_52 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux6_30 1 aux6_55) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux6_52 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux6_56), (show ((10 *
              (@Rules.L false 2)) : ℝ) < (7 * 1) from aux6_57), (show ((10485753 * 1) : ℝ) < (5 * aux6_52) from aux6_69),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show ((256 * aux6_6) : ℝ) < aux6_28
              from @RealTerm.notLe aux6_28 (256 * aux6_6) (@revLe (@RealTerm.le aux6_28 (256 * aux6_6)) aux6_70 (aux6_61 + (8 *
              (@Rules.L false 2))) (@Rules.compareLe false false false 0 8 aux6_28 aux6_6 aux6_71)
              (show ((aux6_61 + (8 * (@Rules.L false 2))) : ℝ) < aux6_70 from by linarith only [
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux6_27.2), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show (aux6_14 : ℝ) < aux6_61 from aux6_64), (show (2 : ℝ) = (2 * 1) from aux6_62),
              (show ((1048576 * 2) : ℝ) ≤ aux6_14 from aux6_63), (show ((1048576 * aux6_11) : ℝ) ≤ aux6_14 from aux6_73),
              (show ((65536 * aux6_74) : ℝ) < (aux6_70 + (1048576 * 1)) from aux6_76),
              (show (aux6_3 : ℝ) = (aux6_11 + aux6_74) from aux6_109), (show (aux6_61 : ℝ) < (aux6_3 + (2 *
              (@Rules.L false 2))) from @Rules.compareLt false false false 0 2 aux6_6 aux6_2 aux6_19
              (show (aux6_6 : ℝ) < (4 * aux6_2) from by linarith only [(show (aux6_110 : ℝ) = aux6_2 from aux6_80.1),
              (show ((2 * aux6_30) : ℝ) = aux6_32 from aux6_35), (show ((2 * aux6_36) : ℝ) = aux6_38 from aux6_40),
              (show (aux6_89 : ℝ) = aux6_30 from aux6_94), (show (aux6_42 : ℝ) = aux6_36 from aux6_45),
              (show (aux6_38 : ℝ) = aux6_6 from aux6_46), (show (aux6_32 : ℝ) = aux6_42 from aux6_51),
              (show (aux6_89 : ℝ) < aux6_110 from @Rules.compareLt false false false 0 0 aux6_87 aux6_79 aux6_108
              premise6)]))])))])))]);
      show False from by linarith only [(show (aux6_1 : ℝ) ≤ (aux6_3 + (8 *
          (@Rules.L false 2))) from @Rules.compareLe false false false 0 8 aux6_0 aux6_2
          (show (((0 : ℝ)) : ℝ) < aux6_0 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux6_4
          from @chainSW ((0 : ℝ)) aux6_6 aux6_4 aux6_19 (@Rules.compareLe false false false 0 0 aux6_5 premise3 aux6_20
          (show (aux6_5 : ℝ) ≤ premise3 from by linarith only [(show (aux6_21 : ℝ) = (premise3 + aux6_5) from aux6_23),
          (show ((2 * aux6_5) : ℝ) < aux6_21 from @RealTerm.notLe aux6_21 (2 * aux6_5) (@revLe
          (@RealTerm.le aux6_21 (2 * aux6_5)) aux6_24 (aux6_6 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 1 aux6_21 aux6_5 aux6_26) (show ((aux6_6 + ((↑(1 : ℕ) : ℝ) *
          (@Rules.L false 2))) : ℝ) < aux6_24 from by
          simp only [Nat.cast_one]
          linarith only [(show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux6_27.2),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux6_28 : ℝ) = (20 * aux6_24) from aux6_29),
              (show ((2 * aux6_30) : ℝ) = aux6_32 from aux6_35), (show ((2 * aux6_36) : ℝ) = aux6_38 from aux6_40),
              (show (aux6_42 : ℝ) = aux6_36 from aux6_45), (show (aux6_38 : ℝ) = aux6_6 from aux6_46),
              (show (aux6_32 : ℝ) = aux6_42 from aux6_51), (show ((18446744073709551616 * 1) : ℝ) < aux6_30
              from @RealTerm.notLe aux6_30 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux6_30 (18446744073709551616 * 1)) aux6_52 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux6_30 1 aux6_55) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux6_52 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux6_56), (show ((10 *
              (@Rules.L false 2)) : ℝ) < (7 * 1) from aux6_57), (show ((10485753 * 1) : ℝ) < (5 * aux6_52) from aux6_69),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show ((256 * aux6_6) : ℝ) < aux6_28
              from @RealTerm.notLe aux6_28 (256 * aux6_6) (@revLe (@RealTerm.le aux6_28 (256 * aux6_6)) aux6_70 (aux6_61 + (8 *
              (@Rules.L false 2))) (@Rules.compareLe false false false 0 8 aux6_28 aux6_6 aux6_71)
              (show ((aux6_61 + (8 * (@Rules.L false 2))) : ℝ) < aux6_70 from by linarith only [
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux6_27.2), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show (aux6_14 : ℝ) < aux6_61 from aux6_64), (show (2 : ℝ) = (2 * 1) from aux6_62),
              (show ((1048576 * 2) : ℝ) ≤ aux6_14 from aux6_63), (show ((1048576 * aux6_11) : ℝ) ≤ aux6_14 from aux6_73),
              (show ((65536 * aux6_74) : ℝ) < (aux6_70 + (1048576 * 1)) from aux6_76),
              (show (aux6_3 : ℝ) = (aux6_11 + aux6_74) from aux6_109), (show (aux6_61 : ℝ) < (aux6_3 + (2 *
              (@Rules.L false 2))) from @Rules.compareLt false false false 0 2 aux6_6 aux6_2 aux6_19
              (show (aux6_6 : ℝ) < (4 * aux6_2) from by linarith only [(show (aux6_110 : ℝ) = aux6_2 from aux6_80.1),
              (show ((2 * aux6_30) : ℝ) = aux6_32 from aux6_35), (show ((2 * aux6_36) : ℝ) = aux6_38 from aux6_40),
              (show (aux6_89 : ℝ) = aux6_30 from aux6_94), (show (aux6_42 : ℝ) = aux6_36 from aux6_45),
              (show (aux6_38 : ℝ) = aux6_6 from aux6_46), (show (aux6_32 : ℝ) = aux6_42 from aux6_51),
              (show (aux6_89 : ℝ) < aux6_110 from @Rules.compareLt false false false 0 0 aux6_87 aux6_79 aux6_108
              premise6)]))])))])))]))), (show (aux6_0 : ℝ) = (2 * aux6_4) from aux6_91)])
              (show (aux6_0 : ℝ) ≤ (256 * aux6_2) from by
          have normalize0 := (show (aux6_103 : ℝ) < (aux6_110 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) from aux6_111)
          simp only [Nat.cast_one] at normalize0
          have normalize1 := (show (aux6_24 : ℝ) < (aux6_4 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) from aux6_113)
          simp only [Nat.cast_one] at normalize1
          linarith only [(show (aux6_14 : ℝ) < aux6_6 from aux6_18), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux6_27.2), (show (aux6_110 : ℝ) = aux6_2 from aux6_80.1),
              (show (aux6_0 : ℝ) = (2 * aux6_4) from aux6_91), (show (aux6_28 : ℝ) = (20 * aux6_24) from aux6_29),
              (show ((2 * aux6_30) : ℝ) = aux6_32 from aux6_35), (show ((2 * aux6_36) : ℝ) = aux6_38 from aux6_40),
              (show ((1048576 * (-(@Rules.L false c))) : ℝ) ≤ aux6_14 from aux6_92), (show (aux6_42 : ℝ) = aux6_36 from aux6_45),
              (show (aux6_95 : ℝ) = ((@Rules.L false c) + aux6_4) from aux6_98), (show (aux6_38 : ℝ) = aux6_6 from aux6_46),
              (show (aux6_32 : ℝ) = aux6_42 from aux6_51), (show (aux6_102 : ℝ) < aux6_103 from aux6_105),
              (show ((18446744073709551616 * 1) : ℝ) < aux6_30 from @RealTerm.notLe aux6_30 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux6_30 (18446744073709551616 * 1)) aux6_52 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux6_30 1 aux6_55) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux6_52 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux6_56), (show ((10 *
              (@Rules.L false 2)) : ℝ) < (7 * 1) from aux6_57), (show ((10485753 * 1) : ℝ) < (5 * aux6_52) from aux6_69),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), normalize0,
              (show ((256 * aux6_6) : ℝ) < aux6_28 from @RealTerm.notLe aux6_28 (256 * aux6_6) (@revLe
              (@RealTerm.le aux6_28 (256 * aux6_6)) aux6_70 (aux6_61 + (8 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 8 aux6_28 aux6_6 aux6_71)
              (show ((aux6_61 + (8 * (@Rules.L false 2))) : ℝ) < aux6_70 from by linarith only [
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux6_27.2), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show (aux6_14 : ℝ) < aux6_61 from aux6_64), (show (2 : ℝ) = (2 * 1) from aux6_62),
              (show ((1048576 * 2) : ℝ) ≤ aux6_14 from aux6_63), (show ((1048576 * aux6_11) : ℝ) ≤ aux6_14 from aux6_73),
              (show ((65536 * aux6_74) : ℝ) < (aux6_70 + (1048576 * 1)) from aux6_76),
              (show (aux6_3 : ℝ) = (aux6_11 + aux6_74) from aux6_109), (show (aux6_61 : ℝ) < (aux6_3 + (2 *
              (@Rules.L false 2))) from @Rules.compareLt false false false 0 2 aux6_6 aux6_2 aux6_19
              (show (aux6_6 : ℝ) < (4 * aux6_2) from by linarith only [(show (aux6_110 : ℝ) = aux6_2 from aux6_80.1),
              (show ((2 * aux6_30) : ℝ) = aux6_32 from aux6_35), (show ((2 * aux6_36) : ℝ) = aux6_38 from aux6_40),
              (show (aux6_89 : ℝ) = aux6_30 from aux6_94), (show (aux6_42 : ℝ) = aux6_36 from aux6_45),
              (show (aux6_38 : ℝ) = aux6_6 from aux6_46), (show (aux6_32 : ℝ) = aux6_42 from aux6_51),
              (show (aux6_89 : ℝ) < aux6_110 from @Rules.compareLt false false false 0 0 aux6_87 aux6_79 aux6_108 premise6)]))]))),
              (show (aux6_95 : ℝ) < aux6_102 from aux6_112), normalize1])), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux6_27.1), (show (aux6_14 : ℝ) < aux6_61 from aux6_64),
              (show (2 : ℝ) = (2 * 1) from aux6_62), (show ((1048576 * 2) : ℝ) ≤ aux6_14 from aux6_63),
              (show ((1048576 * aux6_11) : ℝ) ≤ aux6_14 from aux6_73), (show ((65536 * aux6_74) : ℝ) < (aux6_70 +
              (1048576 * 1)) from aux6_76), (show (aux6_3 : ℝ) = (aux6_11 + aux6_74) from aux6_109),
              (show ((aux6_61 + (3 * (@Rules.L false 2))) : ℝ) < aux6_3 from @Rules.compareLt false false false 3 0 aux6_6 aux6_2
              aux6_19 (show ((8 * aux6_6) : ℝ) < aux6_2 from by
          have normalize0 := (show (aux6_103 : ℝ) < (aux6_110 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) from aux6_111)
          simp only [Nat.cast_one] at normalize0
          have normalize1 := (show (aux6_24 : ℝ) < (aux6_4 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) from aux6_113)
          simp only [Nat.cast_one] at normalize1
          linarith only [(show (aux6_14 : ℝ) < aux6_6 from aux6_18), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux6_27.2), (show (aux6_110 : ℝ) = aux6_2 from aux6_80.1),
              (show (aux6_28 : ℝ) = (20 * aux6_24) from aux6_29), (show ((2 * aux6_30) : ℝ) = aux6_32 from aux6_35),
              (show ((2 * aux6_36) : ℝ) = aux6_38 from aux6_40), (show ((1048576 * (-(@Rules.L false c))) : ℝ) ≤ aux6_14
              from aux6_92), (show (aux6_42 : ℝ) = aux6_36 from aux6_45), (show (aux6_95 : ℝ) = ((@Rules.L false c) + aux6_4)
              from aux6_98), (show (aux6_38 : ℝ) = aux6_6 from aux6_46), (show (aux6_32 : ℝ) = aux6_42 from aux6_51),
              (show (aux6_102 : ℝ) < aux6_103 from aux6_105), (show ((18446744073709551616 * 1) : ℝ) < aux6_30
              from @RealTerm.notLe aux6_30 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux6_30 (18446744073709551616 * 1)) aux6_52 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux6_30 1 aux6_55) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux6_52 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux6_56), (show ((10 *
              (@Rules.L false 2)) : ℝ) < (7 * 1) from aux6_57), (show ((10485753 * 1) : ℝ) < (5 * aux6_52) from aux6_69),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), normalize0,
              (show ((256 * aux6_6) : ℝ) < aux6_28 from @RealTerm.notLe aux6_28 (256 * aux6_6) (@revLe
              (@RealTerm.le aux6_28 (256 * aux6_6)) aux6_70 (aux6_61 + (8 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 8 aux6_28 aux6_6 aux6_71)
              (show ((aux6_61 + (8 * (@Rules.L false 2))) : ℝ) < aux6_70 from by linarith only [
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux6_27.2), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show (aux6_14 : ℝ) < aux6_61 from aux6_64), (show (2 : ℝ) = (2 * 1) from aux6_62),
              (show ((1048576 * 2) : ℝ) ≤ aux6_14 from aux6_63), (show ((1048576 * aux6_11) : ℝ) ≤ aux6_14 from aux6_73),
              (show ((65536 * aux6_74) : ℝ) < (aux6_70 + (1048576 * 1)) from aux6_76),
              (show (aux6_3 : ℝ) = (aux6_11 + aux6_74) from aux6_109), (show (aux6_61 : ℝ) < (aux6_3 + (2 *
              (@Rules.L false 2))) from @Rules.compareLt false false false 0 2 aux6_6 aux6_2 aux6_19
              (show (aux6_6 : ℝ) < (4 * aux6_2) from by linarith only [(show (aux6_110 : ℝ) = aux6_2 from aux6_80.1),
              (show ((2 * aux6_30) : ℝ) = aux6_32 from aux6_35), (show ((2 * aux6_36) : ℝ) = aux6_38 from aux6_40),
              (show (aux6_89 : ℝ) = aux6_30 from aux6_94), (show (aux6_42 : ℝ) = aux6_36 from aux6_45),
              (show (aux6_38 : ℝ) = aux6_6 from aux6_46), (show (aux6_32 : ℝ) = aux6_42 from aux6_51),
              (show (aux6_89 : ℝ) < aux6_110 from @Rules.compareLt false false false 0 0 aux6_87 aux6_79 aux6_108 premise6)]))]))),
              (show (aux6_95 : ℝ) < aux6_102 from aux6_112), normalize1])),
              (show (aux6_70 : ℝ) ≤ (aux6_1 + (8 * (@Rules.L false 2))) from @Rules.compareLe false false false 0 8 aux6_28 aux6_0
              aux6_71 (show (aux6_28 : ℝ) ≤ (256 * aux6_0) from by
          have normalize0 := (show (aux6_24 : ℝ) < (aux6_4 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) from aux6_113)
          simp only [Nat.cast_one] at normalize0
          linarith only [(show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux6_27.2),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux6_0 : ℝ) = (2 * aux6_4) from aux6_91),
              (show (aux6_28 : ℝ) = (20 * aux6_24) from aux6_29), (show ((2 * aux6_30) : ℝ) = aux6_32 from aux6_35),
              (show ((2 * aux6_36) : ℝ) = aux6_38 from aux6_40), (show (aux6_42 : ℝ) = aux6_36 from aux6_45),
              (show (aux6_38 : ℝ) = aux6_6 from aux6_46), (show (aux6_32 : ℝ) = aux6_42 from aux6_51),
              (show ((18446744073709551616 * 1) : ℝ) < aux6_30 from @RealTerm.notLe aux6_30 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux6_30 (18446744073709551616 * 1)) aux6_52 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux6_30 1 aux6_55) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux6_52 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux6_56), (show ((10 *
              (@Rules.L false 2)) : ℝ) < (7 * 1) from aux6_57), (show ((10485753 * 1) : ℝ) < (5 * aux6_52) from aux6_69),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show ((256 * aux6_6) : ℝ) < aux6_28
              from @RealTerm.notLe aux6_28 (256 * aux6_6) (@revLe (@RealTerm.le aux6_28 (256 * aux6_6)) aux6_70 (aux6_61 + (8 *
              (@Rules.L false 2))) (@Rules.compareLe false false false 0 8 aux6_28 aux6_6 aux6_71)
              (show ((aux6_61 + (8 * (@Rules.L false 2))) : ℝ) < aux6_70 from by linarith only [
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux6_27.2), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show (aux6_14 : ℝ) < aux6_61 from aux6_64), (show (2 : ℝ) = (2 * 1) from aux6_62),
              (show ((1048576 * 2) : ℝ) ≤ aux6_14 from aux6_63), (show ((1048576 * aux6_11) : ℝ) ≤ aux6_14 from aux6_73),
              (show ((65536 * aux6_74) : ℝ) < (aux6_70 + (1048576 * 1)) from aux6_76),
              (show (aux6_3 : ℝ) = (aux6_11 + aux6_74) from aux6_109), (show (aux6_61 : ℝ) < (aux6_3 + (2 *
              (@Rules.L false 2))) from @Rules.compareLt false false false 0 2 aux6_6 aux6_2 aux6_19
              (show (aux6_6 : ℝ) < (4 * aux6_2) from by linarith only [(show (aux6_110 : ℝ) = aux6_2 from aux6_80.1),
              (show ((2 * aux6_30) : ℝ) = aux6_32 from aux6_35), (show ((2 * aux6_36) : ℝ) = aux6_38 from aux6_40),
              (show (aux6_89 : ℝ) = aux6_30 from aux6_94), (show (aux6_42 : ℝ) = aux6_36 from aux6_45),
              (show (aux6_38 : ℝ) = aux6_6 from aux6_46), (show (aux6_32 : ℝ) = aux6_42 from aux6_51),
              (show (aux6_89 : ℝ) < aux6_110 from @Rules.compareLt false false false 0 0 aux6_87 aux6_79 aux6_108 premise6)]))]))),
              normalize0]))]))))

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/DigitSum/ExactSequence.lean -/
section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open Function
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {f : A →+ B} {g : B →+ C}
variable (hf : Injective f) (hg : Surjective g) (h : Exact f g)
include hf hg h

variable {ι : Type} [Finite ι] {E F : Type}
variable (V : View Plane E) (W : View Plane F)
variable (x : E → B) (y : F → A) (s : ι → Finset Plane)

/- Supply `B` shares by packing two layers of shares (separately
at each share, and losing no information). -/
private lemma pack :
    ∃ u : Shares ι (g ∘ x) → A,
      ∃ zip : Shares ι (fun ab => u ab.1 + y ab.2) → Shares ι (fun ab => x ab.1 + f (y ab.2)),
        ((V.read (g ∘ x) s).prod W).read _ s ≤
          ((V.prod W).read _ s).comap zip := by
  obtain ⟨lift, hlift⟩ := hg.hasRightInverse
  -- Choose carries.
  have (z : Shares ι (g ∘ x)) : ∃ a, f a = x z.base - ∑ᶠ i, lift (z.part i) := by
    apply (h _).mp
    rw [map_sub, map_finsum g (Set.toFinite _),
      finsum_congr (fun i => hlift (z.part i)), z.sum_part, comp_apply, sub_self]
  choose u hu using this
  -- Pack by `(c,a) ↦ lift c + f a`.
  have decode {c d : C} {a b : A} (eq : lift c + f a = lift d + f b) :
      c = d ∧ a = b := by
    have e := congrArg g eq
    simp only [map_add, hlift c, hlift d, h.apply_apply_eq_zero, add_zero] at e
    subst e
    exact ⟨rfl, hf (add_left_cancel eq)⟩
  refine ⟨u, fun z => {
    base := (z.base.1.base, z.base.2)
    part i := lift (z.base.1.part i) + f (z.part i)
    sum_part := by
      rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _),
        ← map_finsum f (Set.toFinite _), z.sum_part, map_add, hu, ← add_assoc, add_sub_cancel]
  }, ?_⟩
  -- Packed shares determine the two components at each site
  -- (see `View.rel_read`); at 0 we have all of them.
  rintro _ z z' ⟨⟨hv, hw⟩, h0, hz⟩
  refine ⟨⟨⟨hv, ?_, ?_⟩, hw⟩, ?_, ?_⟩
  · exact fun e => funext fun i => (decode (congrFun (h0 e) i)).1
  · exact fun i hi => (decode (hz i hi)).1
  · exact fun e => funext fun i => (decode (congrFun (h0 e) i)).2
  · exact fun i hi => (decode (hz i hi)).2

variable [FiniteRead] {K : Type} [Field K] (p : ColdPrice K)
variable [Finite A] [Finite B] [Finite C] [Nonempty ι]

private lemma baseline_add :
    p.baseline B s = p.baseline A s + p.baseline C s := by
  have card : Nat.card B = Nat.card A * Nat.card C := by
    have hA : Nat.card f.range = Nat.card A := Nat.card_range_of_injective hf
    rw [← g.ker.card_mul_index, AddSubgroup.index_ker,
      AddMonoidHom.range_eq_top.mpr hg, AddSubgroup.card_top, h.addMonoidHom_ker_eq, hA]
  rw [p.baseline_eq, p.baseline_eq, p.baseline_eq, card, Nat.cast_mul,
    Real.log_mul (Nat.cast_pos.mpr Nat.card_pos).ne' (Nat.cast_pos.mpr Nat.card_pos).ne', add_mul]

/- Lower bound the read cost by two successive reads. The second has
a carry, but the two summands come from independent contexts. -/
lemma exists_carry_readCost_le [Finite E] [Nonempty E] [Finite F] [Nonempty F] :
    ∃ u : Shares ι (g ∘ x) → A,
      p.readCost V (g ∘ x) (Profile.mask s) +
          p.readCost ((V.read (g ∘ x) s).prod W) (fun ab => u ab.1 + y ab.2) (Profile.mask s) ≤
        p.readCost (V.prod W) (fun ab => x ab.1 + f (y ab.2)) (Profile.mask s) := by
  obtain ⟨u, zip, hzip⟩ := pack hf hg h V W x y s
  -- Thus the two-read context costs no more than the packed one.
  have hcenter := (p.center_mono hzip).trans (p.center_comap_le ..)
  refine ⟨u, ?_⟩
  rw [p.readCost_mask, p.readCost_mask, p.readCost_mask]
  unfold Price.maskCost
  rw [p.center_prod, p.center_prod, baseline_add hf hg h]
  linear_combination hcenter

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/DigitSum/Triangular.lean -/
section

/- # Triangularity estimate

Adding a carry in an independent context to a saturated signal preserves
saturation up to controlled losses, when moving to full depth. This is
the triangularity estimate, here with the sign convention that we read `x+y`,
where `x` is the carry and `y` has standalone saturation. The lemma
compares read costs. The induction step uses the estimate to track saturation. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] (p : ColdPrice K)
variable {E F G : Type} [Finite E] [Nonempty E] [Finite F] [Nonempty F]
variable [AddCommGroup G] [Finite G]
variable {ι : Type} [Finite ι] [Nonempty ι]

section
variable [FiniteRead]

private lemma shallow (V : View Plane E) (x : E → G) (f : Profile)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    p.readCost V x (f.scale τ) ≤ τ * p.readCost V x f := by
  simpa [p.readCost_zero] using
    (p.convexOn_readCost V x f).2 (Set.mem_Ici.mpr zero_le_one) Set.self_mem_Ici
      hτ (sub_nonneg.mpr hτ') (add_sub_cancel ..)

/- Bound a read cost after an auxiliary read. -/
private lemma after_aux (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
    (y : E → G) (f : Profile) :
    p.readCost (V.read x s) (y ∘ Shares.base) f ≤
      p.readCost V y f + Real.log (Nat.card G) * (Profile.mask s).mass := by
  obtain ⟨_, _, _, t, rfl⟩ := f.exists_mask
  refine le_trans (le_add_of_nonneg_left (p.readCost_nonneg V x (Profile.mask s))) ?_
  rw [p.readCost_swap]
  exact add_le_add le_rfl (p.readCost_le ..)

end

variable [ReadKnowledge] (V : View Plane E) (W : View Plane F) (x : E → G) (y : F → G)

/- After providing the auxiliary read, a read at the same depth
costs as though we hadn't added any carry. -/
private lemma same_depth (s : ι → Finset Plane) :
    p.readCost ((V.prod W).read (fun a => x a.1) s)
        ((fun a => x a.1 + y a.2) ∘ Shares.base) (Profile.mask s) =
      p.readCost W y (Profile.mask s) := by
  -- First remove the carry by knowledge; then cancel an independent factor.
  trans p.readCost ((V.prod W).read (fun a => x a.1) s) (fun z => y z.base.2) (Profile.mask s)
  · apply p.readCost_eq_of_sub_valid
    convert ReadKnowledge.of_read p (V.prod W) (fun a => x a.1) s using 1
    exact funext fun _ => add_sub_cancel_right _ _
  rw [V.read_prod, p.readCost_mask, p.readCost_mask]
  exact (p.maskCost_comap _ (y ∘ Prod.snd) _ _ (Shares.prod ι x F).surjective).trans
    (p.maskCost_prod_snd _ _ _ _)

/- Use an auxiliary read (of the carry at depth `τ`) and extrapolate. -/
lemma readCost_add_lower_bound (f : Profile) {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    p.readCost W y (f.scale τ) ≤
      τ * (p.readCost (V.prod W) (fun a => x a.1 + y a.2) f +
        Real.log (Nat.card G) * (τ * f.mass)) := by
  obtain ⟨_, _, _, s, hs⟩ := (f.scale τ).exists_mask
  rw [← hs, ← same_depth p V W x y s, hs]
  refine (shallow p _ _ f hτ hτ').trans (mul_le_mul_of_nonneg_left ?_ hτ)
  rw [← f.mass_scale hτ, ← hs]
  exact after_aux ..

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

end

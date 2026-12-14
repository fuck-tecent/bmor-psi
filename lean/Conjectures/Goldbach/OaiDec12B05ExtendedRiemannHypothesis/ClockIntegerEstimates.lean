import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithScl
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ClockWindow

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Integer/Estimates.lean (part 1) -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Allowances for realizing a job

The anchor log-width is at most `B`. The low letters cost extra: we mark
them with a special log-width charge `η`. After running the expression
we want to be able to read off the saving from `m` pads (which incurred
no such charge), while controlling the overheads from splits, coefficients
and branching.

Running a formula needs a log-width allowance above that of its input.
`charge` computes the allowance from the mass and worst-case degrees.
All nodes count for degrees, not just those contributing to nonzero
coefficients, since even splitting a zero signal can produce nonzero pieces. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization

open Real

variable (p : Params)

/- Parameter for the fan-splitting estimate. Its inverse is the tolerance per split. -/
def Q : ℝ := exp ((p.B : ℝ) ^ 50)

/- Log-width overhead allowed per split. -/
def overhead : ℝ := 10000 * (log (Q p)) ^ 2

theorem base_le_Q : (p.B : ℝ) ≤ Q p := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := ((↑p.B : ℝ) ^ 50 : ℝ);
                              let aux1_1 : ℝ := @Rules.L false aux1_0;
                              let aux1_2 : ℝ := (rexp ((↑p.B : ℝ) ^ 50) : ℝ);
                              let aux1_3 : ℝ := @Rules.L false aux1_2;
                              let aux1_4 := @Rules.exp_false aux1_0;
                              let aux1_5 : ℝ := @Rules.L false (((↑p.B : ℝ) : ℝ));
                              let aux1_6 : ℝ := @Rules.Scale.K false 1000000 1;
                              let aux1_7 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
                              let aux1_8 : ℝ := @Rules.L false aux1_7;
                              let aux1_9 := @Rules.Scale.nat 1000000;
                              let aux1_10 : ℝ := @Rules.Scale.K false 2 1;
                              let aux1_11 : ℝ := @Rules.Scale.K false 15625 1;
                              let aux1_12 : ℝ := @Rules.Scale.K false 5 1;
                              let aux1_13 : ℝ := @Rules.L false (((↑p.q : ℝ) : ℝ));
                              let aux1_14 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
                              let aux1_15 := show (((0 : ℝ)) : ℝ) < aux1_7 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_7 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_7 1 false 1000000 0 aux1_9)];
                              show False from by linarith only [(show ((65536 * aux1_1) : ℝ) < (aux1_0 + (1048576 * 1))
                                  from ((@Rules.log_rules false aux1_0).2).1 ((@Rules.powEvenRules (((↑p.B : ℝ) : ℝ)) 50
                                  (@Rules.powEven 25)).1)), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from @Rules.log_two_false.1),
                                  (show (aux1_3 : ℝ) = aux1_0 from aux1_4.2),
                                  (show (aux1_1 : ℝ) = (50 * aux1_5) from (((@Rules.npowLit false
                                  (((↑p.B : ℝ) : ℝ)) 50 rfl).2).2).1), (show (aux1_8 : ℝ) = aux1_6
                                  from @Rules.Scale.liftUnit false aux1_7 false 1000000 1 aux1_9),
                                  (show (aux1_6 : ℝ) = ((6 * aux1_10) + aux1_11)
                                  from @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl),
                                  (show (aux1_10 : ℝ) = (@Rules.L false 2) from @Rules.Scale.K2 false),
                                  (show (aux1_11 : ℝ) = (6 * aux1_12) from @Rules.Scale.Kpower false 15625 6 5 rfl),
                                  (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_12) from
                                  (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1),
                                  (show (aux1_8 : ℝ) ≤ aux1_13 from @liftLe false aux1_7 (((↑p.q : ℝ) : ℝ)) aux1_14 aux1_15),
                                  (show (aux1_3 : ℝ) < aux1_5 from @liftLt false aux1_2 (((↑p.B : ℝ) : ℝ))
                                  (@Asym.realNLe (((↑p.B : ℝ) : ℝ)) aux1_2 premise1) aux1_4.1),
                                  (show (aux1_13 : ℝ) ≤ aux1_5 from @liftLe false (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ))
                                  (@Asym.natLe p.q p.B (((Params.lower p).2).1))
                                  (@chainSW ((0 : ℝ)) aux1_7 (((↑p.q : ℝ) : ℝ)) aux1_15 aux1_14))]))

theorem cells_le_Q : exp ((p.B : ℝ) ^ 4) ≤ Q p := by exact (Classical.byContradiction
    (fun premise1 => let aux1_0 : ℝ := @Rules.Scale.K false 5 1;
                              let aux1_1 : ℝ := @Rules.L false (((↑p.B : ℝ) : ℝ));
                              let aux1_2 : ℝ := ((↑p.B : ℝ) ^ 50 : ℝ);
                              let aux1_3 : ℝ := @Rules.L false aux1_2;
                              let aux1_4 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 50 rfl).2;
                              let aux1_5 : ℝ := ((↑p.B : ℝ) ^ 4 : ℝ);
                              let aux1_6 : ℝ := @Rules.L false aux1_5;
                              let aux1_7 : ℝ := @Rules.Scale.K false 1000000 1;
                              let aux1_8 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
                              let aux1_9 : ℝ := @Rules.L false aux1_8;
                              let aux1_10 := @Rules.Scale.nat 1000000;
                              let aux1_11 : ℝ := @Rules.Scale.K false 2 1;
                              let aux1_12 : ℝ := @Rules.Scale.K false 15625 1;
                              let aux1_13 : ℝ := @Rules.L false (((↑p.q : ℝ) : ℝ));
                              let aux1_14 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
                              let aux1_15 := show (((0 : ℝ)) : ℝ) < aux1_8 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_8 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_8 1 false 1000000 0 aux1_10)];
                              let aux1_16 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
                              let aux1_17 := @chainSW ((0 : ℝ)) aux1_8 (((↑p.q : ℝ) : ℝ)) aux1_15 aux1_14;
                              let aux1_18 : ℝ := (rexp ((↑p.B : ℝ) ^ 50) : ℝ);
                              let aux1_19 : ℝ := @Rules.L false aux1_18;
                              let aux1_20 := @Rules.exp_false aux1_2;
                              let aux1_21 : ℝ := (rexp ((↑p.B : ℝ) ^ 4) : ℝ);
                              let aux1_22 : ℝ := @Rules.L false aux1_21;
                              show False from by linarith only [(show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_0) from
                                  (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from @Rules.log_two_false.1),
                                  (show (aux1_3 : ℝ) = (50 * aux1_1) from aux1_4.2.1),
                                  (show (aux1_6 : ℝ) = (4 * aux1_1) from (((@Rules.npowLit false
                                  (((↑p.B : ℝ) : ℝ)) 4 rfl).2).2).1), (show (aux1_9 : ℝ) = aux1_7
                                  from @Rules.Scale.liftUnit false aux1_8 false 1000000 1 aux1_10),
                                  (show (aux1_7 : ℝ) = ((6 * aux1_11) + aux1_12)
                                  from @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl),
                                  (show (aux1_11 : ℝ) = (@Rules.L false 2) from @Rules.Scale.K2 false),
                                  (show (aux1_12 : ℝ) = (6 * aux1_0) from @Rules.Scale.Kpower false 15625 6 5 rfl),
                                  (show (aux1_9 : ℝ) ≤ aux1_13 from @liftLe false aux1_8 (((↑p.q : ℝ) : ℝ)) aux1_14 aux1_15),
                                  (show (aux1_13 : ℝ) ≤ aux1_1 from @liftLe false (((↑p.q : ℝ) : ℝ))
                                  (((↑p.B : ℝ) : ℝ)) aux1_16 aux1_17), (show (aux1_3 : ℝ) ≤ aux1_6
                                  from @Rules.compareLe false false false 0 0 aux1_2 aux1_5 (aux1_4.1
                                  (@chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_17 aux1_16))
                                  (show (aux1_2 : ℝ) ≤ aux1_5 from by linarith only [(show (aux1_19 : ℝ) = aux1_2 from aux1_20.2),
                                  (show (aux1_22 : ℝ) = aux1_5 from (@Rules.exp_false aux1_5).2),
                                  (show (aux1_19 : ℝ) < aux1_22 from @liftLt false aux1_18 aux1_21
                                  (@Asym.realNLe aux1_21 aux1_18 premise1) aux1_20.1)]))]))

set_option maxRecDepth 10000 in
theorem walls_le_Q : p.Z ≤ Q p := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.Scale.K false 5 1;
                              let aux1_1 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
                              let aux1_2 := @Rules.log_two_false;
                              let aux1_3 : ℝ := @Rules.L false (((↑p.B : ℝ) : ℝ));
                              let aux1_4 : ℝ := ((↑p.B : ℝ) ^ 50 : ℝ);
                              let aux1_5 : ℝ := @Rules.L false aux1_4;
                              let aux1_6 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 50 rfl).2;
                              let aux1_7 : ℝ := @Rules.Scale.K false 1000000 1;
                              let aux1_8 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
                              let aux1_9 : ℝ := @Rules.L false aux1_8;
                              let aux1_10 := @Rules.Scale.nat 1000000;
                              let aux1_11 := @Rules.Scale.liftUnit false aux1_8 false 1000000 1 aux1_10;
                              let aux1_12 : ℝ := @Rules.Scale.K false 2 1;
                              let aux1_13 : ℝ := @Rules.Scale.K false 15625 1;
                              let aux1_14 := @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl;
                              let aux1_15 := @Rules.Scale.K2 false;
                              let aux1_16 := @Rules.Scale.Kpower false 15625 6 5 rfl;
                              let aux1_17 : ℝ := @Rules.L false (((↑p.q : ℝ) : ℝ));
                              let aux1_18 := (Params.bounds p).1;
                              let aux1_19 := @Asym.natLe 1000000 p.q aux1_18.1;
                              let aux1_20 := show (((0 : ℝ)) : ℝ) < aux1_8 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_8 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_8 1 false 1000000 0 aux1_10)];
                              let aux1_21 := @liftLe false aux1_8 (((↑p.q : ℝ) : ℝ)) aux1_19 aux1_20;
                              let aux1_22 := @Asym.natLe p.q p.B aux1_18.2.1;
                              let aux1_23 := @chainSW ((0 : ℝ)) aux1_8 (((↑p.q : ℝ) : ℝ)) aux1_20 aux1_19;
                              let aux1_24 := @liftLe false (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_22 aux1_23;
                              let aux1_25 := aux1_6.1 (@chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_23 aux1_22);
                              let aux1_26 : ℝ := @Rules.L false (((↑p.m : ℝ) : ℝ));
                              let aux1_27 : ℝ := (rexp (↑p.B : ℝ) : ℝ);
                              let aux1_28 : ℝ := @Rules.L false aux1_27;
                              let aux1_29 := (Params.bounds p).2;
                              let aux1_30 : ℝ := ((↑p.m : ℝ) * p.M : ℝ);
                              let aux1_31 := ((((@Rules.mul_rules false (((↑p.m : ℝ) : ℝ)) p.M).2).2).2).2;
                              let aux1_32 : ℝ := (1000 * (↑p.q : ℝ) : ℝ);
                              let aux1_33 := @Rules.Scale.linear aux1_32 (((↑p.q : ℝ) : ℝ)) false 1000 0
                                  (@Rules.Scale.left 1000 (((↑p.q : ℝ) : ℝ)) false 1000 1 (@Rules.Scale.nat 1000));
                              let aux1_34 := @chainWW ((0 : ℝ)) aux1_32 p.M (show (((0 : ℝ)) : ℝ) ≤ aux1_32 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) ≤ (((↑p.q : ℝ) : ℝ)) from (@Rules.nat_rules p.q).1),
                                  (show (aux1_32 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ))) from aux1_33)]) aux1_18.2.2.2;
                              let aux1_35 : ℝ := (((↑p.m : ℝ) * p.M) ^ 60 : ℝ);
                              let aux1_36 := ((@Rules.npowLit false aux1_30 60 rfl).2).2;
                              let aux1_37 : ℝ := (rexp ((↑p.B : ℝ) ^ 50) : ℝ);
                              let aux1_38 := @Rules.exp_false aux1_4;
                              let aux1_39 := @Asym.realNLe aux1_35 aux1_37 premise1;
                              let aux1_40 : ℝ := @Rules.L false aux1_37;
                              let aux1_41 : ℝ := @Rules.L false aux1_35;
                              let aux1_42 : ℝ := @Rules.L false aux1_30;
                              show False from by linarith only [(show ((594 *
                                  (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_2.1),
                                  (show (aux1_5 : ℝ) = (50 * aux1_3) from aux1_6.2.1), (show (aux1_9 : ℝ) = aux1_7 from aux1_11),
                                  (show (aux1_7 : ℝ) = ((6 * aux1_12) + aux1_13) from aux1_14),
                                  (show (aux1_12 : ℝ) = (@Rules.L false 2) from aux1_15),
                                  (show (aux1_13 : ℝ) = (6 * aux1_0) from aux1_16), (show (aux1_9 : ℝ) ≤ aux1_17 from aux1_21),
                                  (show (aux1_17 : ℝ) ≤ aux1_3 from aux1_24),
                                  (show (aux1_5 : ℝ) ≤ (aux1_3 + (7 * (@Rules.L false 2)))
                                  from @Rules.compareLe false false false 0 7 aux1_4 (((↑p.B : ℝ) : ℝ)) aux1_25
                                  (show (aux1_4 : ℝ) ≤ (128 * (((↑p.B : ℝ) : ℝ))) from by linarith only [
                                  (show (aux1_26 : ℝ) ≤ aux1_28 from @liftLe false (((↑p.m : ℝ) : ℝ)) aux1_27 aux1_29.1
                                  (@RealTerm.notLe (((↑p.m : ℝ) : ℝ)) ((0 : ℝ)) (@revLe
                                  (@RealTerm.le (((↑p.m : ℝ) : ℝ)) ((0 : ℝ))) aux1_30 ((0 : ℝ)) (@skipGuard
                                  (@RealTerm.le (((↑p.m : ℝ) : ℝ)) ((0 : ℝ))) (@RealTerm.le ((0 : ℝ)) p.M)
                                  (@RealTerm.le aux1_30 ((0 : ℝ))) aux1_31.2.2.1 aux1_34) (@RealTerm.notLe aux1_30 ((0 : ℝ))
                                  (@revEq (@RealTerm.le aux1_30 ((0 : ℝ))) aux1_35 ((0 : ℝ)) (aux1_36.2 (aux1_31.1
                                  ((@Rules.nat_rules p.m).1) aux1_34)) (@chainWS ((0 : ℝ)) aux1_37 aux1_35
                                  (@RealTerm.weaken ((0 : ℝ)) aux1_37 aux1_38.1) aux1_39)))))),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_28 : ℝ) = (((↑p.B : ℝ) : ℝ)) from (@Rules.exp_false (((↑p.B : ℝ) : ℝ))).2),
                                  (show (aux1_40 : ℝ) = aux1_4 from aux1_38.2),
                                  (show (aux1_41 : ℝ) = (60 * aux1_42) from aux1_36.1),
                                  (show (aux1_40 : ℝ) < aux1_41 from @liftLt false aux1_37 aux1_35 aux1_39 aux1_38.1),
                                  (show ((@Rules.L false p.M) : ℝ) ≤ aux1_28 from @liftLe false p.M aux1_27 aux1_29.2
                                  (@chainSW ((0 : ℝ)) aux1_32 p.M (show (((0 : ℝ)) : ℝ) < aux1_32 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < (((↑p.q : ℝ) : ℝ)) from aux1_23),
                                  (show (aux1_32 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ))) from aux1_33)]) aux1_18.2.2.2)),
                                  (show (aux1_42 : ℝ) = (aux1_26 + (@Rules.L false p.M)) from aux1_31.2.2.2.2.2.2.1
                                  (@RealTerm.notLe aux1_30 ((0 : ℝ)) (@revEq
                                  (@RealTerm.le aux1_30 ((0 : ℝ))) aux1_35 ((0 : ℝ)) (aux1_36.2 (aux1_31.1
                                  ((@Rules.nat_rules p.m).1) aux1_34)) (@chainWS ((0 : ℝ)) aux1_37 aux1_35
                                  (@RealTerm.weaken ((0 : ℝ)) aux1_37 aux1_38.1) aux1_39)))),
                                  (show ((18446744073709551616 * 1) : ℝ) < aux1_4
                                  from @RealTerm.notLe aux1_4 (18446744073709551616 * 1) (@revLe
                                  (@RealTerm.le aux1_4 (18446744073709551616 * 1)) aux1_5 ((@Rules.L false 1) + (64 *
                                  (@Rules.L false 2))) (@Rules.compareLe false false false 0 64 aux1_4 1 aux1_25)
                                  (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux1_5 from by linarith only [
                                  (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ))
                                  (@Rules.log_one_rule false)), (show ((10 *
                                  (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
                                  (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux1_2.2)]),
                                  (show ((87975 * 1) : ℝ) < (128 * aux1_5) from by linarith only [
                                  (show ((3519 * 1) : ℝ) < (256 * aux1_3) from by linarith only [
                                  (show ((3519 * 1) : ℝ) < (256 * aux1_17) from by linarith only [
                                  (show ((3519 * 1) : ℝ) < (256 * aux1_9) from by linarith only [
                                  (show ((3519 * 1) : ℝ) < (256 * aux1_7) from by linarith only [
                                  (show ((69 * 1) : ℝ) < (100 * aux1_12) from by linarith only [
                                  (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_2.1),
                                  (show (aux1_12 : ℝ) = (@Rules.L false 2) from aux1_15)]),
                                  (show ((61479 * 1) : ℝ) < (6400 * aux1_13) from by linarith only [
                                  (show ((20493 * 1) : ℝ) < (12800 * aux1_0) from by linarith only [
                                  (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_2.1),
                                  (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1)]),
                                  (show (aux1_13 : ℝ) = (6 * aux1_0) from aux1_16)]),
                                  (show (aux1_7 : ℝ) = ((6 * aux1_12) + aux1_13) from aux1_14)]),
                                  (show (aux1_9 : ℝ) = aux1_7 from aux1_11)]), (show (aux1_9 : ℝ) ≤ aux1_17 from aux1_21)]),
                                  (show (aux1_17 : ℝ) ≤ aux1_3 from aux1_24)]),
                                  (show (aux1_5 : ℝ) = (50 * aux1_3) from aux1_6.2.1)]),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])))]))]))

theorem overhead_nonneg : 0 ≤ overhead p := by unfold overhead; positivity

/- One anchor split and one split for each letter occurrence (number of leaves). -/
theorem birth {n : ℕ} (hn : n ≤ exp ((p.B : ℝ) ^ 30)) :
    1 / Q p + n * (1 / Q p) ≤ p.tol := by
  exact (Classical.byContradiction (fun premise1 => @splitGuard (((rexp ((↑p.B : ℝ) ^ 50))⁻¹ : ℝ)) ((rexp (-(↑p.B : ℝ) ^ 40) : ℝ))
      (fun premise2 => let aux2_0 : ℝ := (rexp (-(↑p.B : ℝ) ^ 40) : ℝ);
      let aux2_1 : ℝ := @Rules.L false aux2_0;
      let aux2_2 : ℝ := ((rexp ((↑p.B : ℝ) ^ 50))⁻¹ : ℝ);
      let aux2_3 : ℝ := @Rules.L false aux2_2;
      let aux2_4 : ℝ := (-(↑p.B : ℝ) ^ 40 : ℝ);
      let aux2_5 := @Rules.exp_false aux2_4;
      let aux2_6 : ℝ := (1 / rexp ((↑p.B : ℝ) ^ 50) + (↑n : ℝ) * (1 / rexp ((↑p.B : ℝ) ^ 50)) : ℝ);
      let aux2_7 := @Asym.realNLe aux2_6 aux2_0 premise1;
      let aux2_8 : ℝ := (1 * (rexp ((↑p.B : ℝ) ^ 50))⁻¹ : ℝ);
      let aux2_9 : ℝ := ((↑n : ℝ) * (1 / rexp ((↑p.B : ℝ) ^ 50)) : ℝ);
      let aux2_10 : ℝ := (1 / rexp ((↑p.B : ℝ) ^ 50) : ℝ);
      let aux2_11 := @Rules.add_rule aux2_10 aux2_9;
      let aux2_12 := @Rules.Scale.linear aux2_8 aux2_2 false 1 0 (@Rules.Scale.left 1 aux2_2 false 1 1 @Rules.Scale.one);
      let aux2_13 : ℝ := ((↑n : ℝ) * (rexp ((↑p.B : ℝ) ^ 50))⁻¹ : ℝ);
      let aux2_14 : ℝ := ((↑n : ℝ) * (1 * (rexp ((↑p.B : ℝ) ^ 50))⁻¹ * 1) : ℝ);
      let aux2_15 : ℝ := (1 * (rexp ((↑p.B : ℝ) ^ 50))⁻¹ * 1 : ℝ);
      let aux2_16 := @Monomial.Proof.merge (((↑n : ℝ) : ℝ)) aux2_8 (((↑n : ℝ) * 1 : ℝ)) aux2_15 aux2_14
          (@Monomial.Proof.single (((↑n : ℝ) : ℝ))) (@Monomial.Proof.single aux2_8)
          (@Monomial.Proof.takeL (((↑n : ℝ) : ℝ)) 1 aux2_15 aux2_15 (@Monomial.Proof.left aux2_15));
      let aux2_17 := @Monomial.Proof.dist (((↑n : ℝ) : ℝ)) aux2_8 aux2_2 aux2_9 aux2_13
          (@Monomial.Proof.join (((↑n : ℝ) * (1 * (rexp ((↑p.B : ℝ) ^ 50))⁻¹) : ℝ)) aux2_9 aux2_14 aux2_16 aux2_16)
          (@Monomial.Proof.rfl' aux2_13) aux2_12;
      let aux2_18 : ℝ := @Rules.L false aux2_13;
      let aux2_19 := @Rules.log_two_false;
      let aux2_20 : ℝ := (rexp ((↑p.B : ℝ) ^ 30) : ℝ);
      let aux2_21 : ℝ := @Rules.L false aux2_20;
      let aux2_22 : ℝ := ((↑p.B : ℝ) ^ 30 : ℝ);
      let aux2_23 := (@Rules.exp_false aux2_22).2;
      let aux2_24 : ℝ := @Rules.L false aux2_8;
      let aux2_25 : ℝ := (rexp ((↑p.B : ℝ) ^ 50) : ℝ);
      let aux2_26 : ℝ := @Rules.L false aux2_25;
      let aux2_27 := (@Rules.inv_rules false aux2_25).1;
      let aux2_28 : ℝ := ((↑p.B : ℝ) ^ 50 : ℝ);
      let aux2_29 := (@Rules.exp_false aux2_28).2;
      let aux2_30 : ℝ := @Rules.L false aux2_9;
      let aux2_31 : ℝ := @Rules.L false aux2_22;
      let aux2_32 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 30 rfl).2;
      let aux2_33 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux2_34 := @Rules.Scale.nat 1000000;
      let aux2_35 := show (((0 : ℝ)) : ℝ) < aux2_33 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux2_33 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux2_33 1 false 1000000 0 aux2_34)];
      let aux2_36 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
      let aux2_37 := @chainSW ((0 : ℝ)) aux2_33 (((↑p.q : ℝ) : ℝ)) aux2_35 aux2_36;
      let aux2_38 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
      let aux2_39 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux2_37 aux2_38;
      let aux2_40 : ℝ := @Rules.L false (((↑p.B : ℝ) : ℝ));
      let aux2_41 : ℝ := @Rules.L false (((↑p.q : ℝ) : ℝ));
      let aux2_42 : ℝ := @Rules.L false aux2_33;
      let aux2_43 : ℝ := @Rules.Scale.K false 1000000 1;
      let aux2_44 : ℝ := @Rules.Scale.K false 2 1;
      let aux2_45 := @Rules.Scale.K2 false;
      let aux2_46 : ℝ := @Rules.Scale.K false 15625 1;
      let aux2_47 : ℝ := @Rules.Scale.K false 5 1;
      let aux2_48 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
      let aux2_49 := @Rules.Scale.Kpower false 15625 6 5 rfl;
      let aux2_50 := @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl;
      let aux2_51 := @Rules.Scale.liftUnit false aux2_33 false 1000000 1 aux2_34;
      let aux2_52 := @liftLe false aux2_33 (((↑p.q : ℝ) : ℝ)) aux2_36 aux2_35;
      let aux2_53 := @liftLe false (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux2_38 aux2_37;
      let aux2_54 := show ((3519 * 1) : ℝ) < (256 * aux2_40) from by linarith only [
          (show ((3519 * 1) : ℝ) < (256 * aux2_41) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_42)
          from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_43) from by linarith only [
          (show ((69 * 1) : ℝ) < (100 * aux2_44) from by linarith only [(show ((69 * 1) : ℝ) < (100 *
          (@Rules.L false 2)) from aux2_19.1), (show (aux2_44 : ℝ) = (@Rules.L false 2) from aux2_45)]),
          (show ((61479 * 1) : ℝ) < (6400 * aux2_46) from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux2_47)
          from by linarith only [(show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_19.1),
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_47) from aux2_48)]),
          (show (aux2_46 : ℝ) = (6 * aux2_47) from aux2_49)]), (show (aux2_43 : ℝ) = ((6 * aux2_44) + aux2_46) from aux2_50)]),
          (show (aux2_42 : ℝ) = aux2_43 from aux2_51)]), (show (aux2_42 : ℝ) ≤ aux2_41 from aux2_52)]),
          (show (aux2_41 : ℝ) ≤ aux2_40 from aux2_53)];
      let aux2_55 : ℝ := @Rules.L false (((↑n : ℝ) : ℝ));
      let aux2_56 : ℝ := @Rules.L false aux2_4;
      let aux2_57 : ℝ := ((↑p.B : ℝ) ^ 40 : ℝ);
      let aux2_58 : ℝ := @Rules.L false aux2_57;
      let aux2_59 := (((@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 40 rfl).2).2).1;
      let aux2_60 := @Rules.L_neg false aux2_57;
      let aux2_61 : ℝ := @Rules.L false aux2_28;
      let aux2_62 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 50 rfl).2;
      show False from by
          have normalize0 := (show (aux2_1 : ℝ) ≤ (aux2_3 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L false 2))) from @Rules.compareLe false false false 0 1 aux2_0 aux2_2 aux2_5.1
              (show (aux2_0 : ℝ) ≤ (2 * aux2_2) from by linarith only [(show (aux2_0 : ℝ) < aux2_6 from aux2_7),
              (show (aux2_6 : ℝ) = (aux2_8 + aux2_9) from aux2_11), (show (aux2_8 : ℝ) = aux2_2 from aux2_12),
              (show (aux2_9 : ℝ) = aux2_13 from aux2_17), (show ((2 * aux2_13) : ℝ) < aux2_0
              from @RealTerm.notLe aux2_0 (2 * aux2_13) (@revLe (@RealTerm.le aux2_0 (2 * aux2_13)) aux2_1 (aux2_18 +
              ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) (@Rules.compareLe false false false 0 1 aux2_0 aux2_13 aux2_5.1)
              (show ((aux2_18 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) : ℝ) < aux2_1 from by
              simp only [Nat.cast_zero, Nat.cast_one]
              linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                  (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux2_19.2), (show (aux2_21 : ℝ) = aux2_22 from aux2_23),
                  (show (aux2_1 : ℝ) = aux2_4 from aux2_5.2), (show (aux2_24 : ℝ) = aux2_3
                  from @Rules.compareEq false aux2_8 aux2_2 aux2_12), (show (aux2_3 : ℝ) = (-aux2_26) from aux2_27),
                  (show (aux2_26 : ℝ) = aux2_28 from aux2_29), (show (aux2_30 : ℝ) = aux2_18
                  from @Rules.compareEq false aux2_9 aux2_13 aux2_17), (show ((18446744073709551616 * 1) : ℝ) < aux2_22
                  from @RealTerm.notLe aux2_22 (18446744073709551616 * 1) (@revLe
                  (@RealTerm.le aux2_22 (18446744073709551616 * 1)) aux2_31 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
                  (@Rules.compareLe false false false 0 64 aux2_22 1 (aux2_32.1 aux2_39))
                  (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux2_31 from by linarith only [
                  (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ))
                  (@Rules.log_one_rule false)), (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
                  (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux2_19.2)]),
                  (show ((52785 * 1) : ℝ) < (128 * aux2_31) from by linarith only [
                  (show ((3519 * 1) : ℝ) < (256 * aux2_40) from aux2_54), (show (aux2_31 : ℝ) = (30 * aux2_40)
                  from aux2_32.2.1)]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
                  (show (aux2_55 : ℝ) ≤ aux2_21 from @Rules.weak_le false (((↑n : ℝ) : ℝ)) aux2_20 hn ((@Rules.nat_rules n).1)
                  (@chainWW ((0 : ℝ)) aux2_22 aux2_21 ((@Rules.powEvenRules (((↑p.B : ℝ) : ℝ)) 30 (@Rules.powEven 15)).1)
                  (@RealTerm.eqGe aux2_21 aux2_22 aux2_23))), (show (aux2_30 : ℝ) = (aux2_55 + aux2_24)
                  from (((((((((((@Rules.mul_rules false (((↑n : ℝ) : ℝ)) aux2_10).2).2).2).2).2).2).2).2).2).2).1
                  (show (((0 : ℝ)) : ℝ) < aux2_9 from by linarith only [(show (aux2_0 : ℝ) < aux2_6 from aux2_7),
                  (show (aux2_6 : ℝ) = (aux2_8 + aux2_9) from aux2_11), (show (aux2_8 : ℝ) = aux2_2 from aux2_12),
                  (show (aux2_2 : ℝ) ≤ aux2_0 from premise2)])), (show ((256 * aux2_22) : ℝ) < (-aux2_4)
                  from @RealTerm.notLe (-aux2_4) (256 * aux2_22) (@revLe (@RealTerm.le (-aux2_4) (256 * aux2_22)) aux2_56
                  (aux2_31 + (8 * (@Rules.L false 2))) (@Rules.compareLe false true false 0 8 aux2_4 aux2_22
                  (show (((0 : ℝ)) : ℝ) < (-aux2_4) from by linarith only [(show (aux2_4 : ℝ) < (-(34985984 * 1))
                  from by linarith only [(show ((34985984 * 1) : ℝ) < aux2_57 from by linarith only [
                  (show ((17595 * 1) : ℝ) < (32 * aux2_58) from by linarith only [
                  (show ((3519 * 1) : ℝ) < (256 * aux2_40) from aux2_54), (show (aux2_58 : ℝ) = (40 * aux2_40) from aux2_59)]),
                  (show ((65536 * aux2_58) : ℝ) < (aux2_57 + (1048576 * 1))
                  from ((@Rules.log_rules false aux2_57).2).1 ((@Rules.powEvenRules (((↑p.B : ℝ) : ℝ)) 40
                  (@Rules.powEven 20)).1))]), (show (aux2_4 : ℝ) = (-aux2_57) from @Rules.neg_rule aux2_57)]),
                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])) (show ((aux2_31 + (8 *
                  (@Rules.L false 2))) : ℝ) < aux2_56 from by linarith only [(show ((594 *
                  (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_47) from aux2_48), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                  (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_19.1),
                  (show (aux2_31 : ℝ) = (30 * aux2_40) from aux2_32.2.1), (show (aux2_56 : ℝ) = aux2_58 from aux2_60),
                  (show (aux2_58 : ℝ) = (40 * aux2_40) from aux2_59), (show (aux2_42 : ℝ) = aux2_43 from aux2_51),
                  (show (aux2_43 : ℝ) = ((6 * aux2_44) + aux2_46) from aux2_50),
                  (show (aux2_44 : ℝ) = (@Rules.L false 2) from aux2_45), (show (aux2_46 : ℝ) = (6 * aux2_47) from aux2_49),
                  (show (aux2_42 : ℝ) ≤ aux2_41 from aux2_52), (show (aux2_41 : ℝ) ≤ aux2_40 from aux2_53)]))),
                  (show ((256 * (-aux2_4)) : ℝ) < aux2_28 from @RealTerm.notLe aux2_28 (256 * (-aux2_4)) (@revLe
                  (@RealTerm.le aux2_28 (256 * (-aux2_4))) aux2_61 (aux2_56 + (8 * (@Rules.L false 2)))
                  (@Rules.compareLe false false true 0 8 aux2_28 aux2_4 (aux2_62.1 aux2_39))
                  (show ((aux2_56 + (8 * (@Rules.L false 2))) : ℝ) < aux2_61 from by linarith only [
                  (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_47) from aux2_48),
                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 *
                  (@Rules.L false 2)) from aux2_19.1), (show (aux2_56 : ℝ) = aux2_58 from aux2_60),
                  (show (aux2_58 : ℝ) = (40 * aux2_40) from aux2_59), (show (aux2_61 : ℝ) = (50 * aux2_40) from aux2_62.2.1),
                  (show (aux2_42 : ℝ) = aux2_43 from aux2_51), (show (aux2_43 : ℝ) = ((6 * aux2_44) + aux2_46) from aux2_50),
                  (show (aux2_44 : ℝ) = (@Rules.L false 2) from aux2_45), (show (aux2_46 : ℝ) = (6 * aux2_47) from aux2_49),
                  (show (aux2_42 : ℝ) ≤ aux2_41 from aux2_52), (show (aux2_41 : ℝ) ≤ aux2_40 from aux2_53)])))])))]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [normalize0, (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux2_19.2), (show (aux2_1 : ℝ) = aux2_4 from aux2_5.2),
              (show (aux2_3 : ℝ) = (-aux2_26) from aux2_27), (show (aux2_26 : ℝ) = aux2_28 from aux2_29),
              (show ((18446744073709551616 * 1) : ℝ) < aux2_22 from @RealTerm.notLe aux2_22 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux2_22 (18446744073709551616 * 1)) aux2_31 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux2_22 1 (aux2_32.1 aux2_39))
              (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux2_31 from by linarith only [
              (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ))
              (@Rules.log_one_rule false)), (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux2_19.2)]),
              (show ((52785 * 1) : ℝ) < (128 * aux2_31) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_40)
              from aux2_54), (show (aux2_31 : ℝ) = (30 * aux2_40) from aux2_32.2.1)]),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show ((256 * aux2_22) : ℝ) < (-aux2_4)
              from @RealTerm.notLe (-aux2_4) (256 * aux2_22) (@revLe (@RealTerm.le (-aux2_4) (256 * aux2_22)) aux2_56 (aux2_31 +
              (8 * (@Rules.L false 2))) (@Rules.compareLe false true false 0 8 aux2_4 aux2_22
              (show (((0 : ℝ)) : ℝ) < (-aux2_4) from by linarith only [(show (aux2_4 : ℝ) < (-(34985984 * 1))
              from by linarith only [(show ((34985984 * 1) : ℝ) < aux2_57 from by linarith only [
              (show ((17595 * 1) : ℝ) < (32 * aux2_58) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_40)
              from aux2_54), (show (aux2_58 : ℝ) = (40 * aux2_40) from aux2_59)]),
              (show ((65536 * aux2_58) : ℝ) < (aux2_57 + (1048576 * 1)) from ((@Rules.log_rules false aux2_57).2).1
              ((@Rules.powEvenRules (((↑p.B : ℝ) : ℝ)) 40 (@Rules.powEven 20)).1))]),
              (show (aux2_4 : ℝ) = (-aux2_57) from @Rules.neg_rule aux2_57)]),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])) (show ((aux2_31 + (8 *
              (@Rules.L false 2))) : ℝ) < aux2_56 from by linarith only [(show ((594 *
              (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_47) from aux2_48), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_19.1),
              (show (aux2_31 : ℝ) = (30 * aux2_40) from aux2_32.2.1), (show (aux2_56 : ℝ) = aux2_58 from aux2_60),
              (show (aux2_58 : ℝ) = (40 * aux2_40) from aux2_59), (show (aux2_42 : ℝ) = aux2_43 from aux2_51),
              (show (aux2_43 : ℝ) = ((6 * aux2_44) + aux2_46) from aux2_50),
              (show (aux2_44 : ℝ) = (@Rules.L false 2) from aux2_45), (show (aux2_46 : ℝ) = (6 * aux2_47) from aux2_49),
              (show (aux2_42 : ℝ) ≤ aux2_41 from aux2_52), (show (aux2_41 : ℝ) ≤ aux2_40 from aux2_53)]))),
              (show ((256 * (-aux2_4)) : ℝ) < aux2_28 from @RealTerm.notLe aux2_28 (256 * (-aux2_4)) (@revLe
              (@RealTerm.le aux2_28 (256 * (-aux2_4))) aux2_61 (aux2_56 + (8 * (@Rules.L false 2)))
              (@Rules.compareLe false false true 0 8 aux2_28 aux2_4 (aux2_62.1 aux2_39))
              (show ((aux2_56 + (8 * (@Rules.L false 2))) : ℝ) < aux2_61 from by linarith only [
              (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_47) from aux2_48),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_19.1),
              (show (aux2_56 : ℝ) = aux2_58 from aux2_60), (show (aux2_58 : ℝ) = (40 * aux2_40) from aux2_59),
              (show (aux2_61 : ℝ) = (50 * aux2_40) from aux2_62.2.1), (show (aux2_42 : ℝ) = aux2_43 from aux2_51),
              (show (aux2_43 : ℝ) = ((6 * aux2_44) + aux2_46) from aux2_50),
              (show (aux2_44 : ℝ) = (@Rules.L false 2) from aux2_45), (show (aux2_46 : ℝ) = (6 * aux2_47) from aux2_49),
              (show (aux2_42 : ℝ) ≤ aux2_41 from aux2_52), (show (aux2_41 : ℝ) ≤ aux2_40
              from aux2_53)])))]) (fun premise2 => let aux2_0 : ℝ := @Rules.Scale.K false 5 1;
      let aux2_1 : ℝ := ((↑p.B : ℝ) ^ 40 : ℝ);
      let aux2_2 : ℝ := @Rules.L false aux2_1;
      let aux2_3 : ℝ := @Rules.L false (((↑p.B : ℝ) : ℝ));
      let aux2_4 : ℝ := ((↑p.B : ℝ) ^ 50 : ℝ);
      let aux2_5 : ℝ := @Rules.L false aux2_4;
      let aux2_6 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 50 rfl).2;
      let aux2_7 : ℝ := @Rules.Scale.K false 1000000 1;
      let aux2_8 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux2_9 : ℝ := @Rules.L false aux2_8;
      let aux2_10 := @Rules.Scale.nat 1000000;
      let aux2_11 : ℝ := @Rules.Scale.K false 2 1;
      let aux2_12 : ℝ := @Rules.Scale.K false 15625 1;
      let aux2_13 : ℝ := @Rules.L false (((↑p.q : ℝ) : ℝ));
      let aux2_14 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
      let aux2_15 := show (((0 : ℝ)) : ℝ) < aux2_8 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux2_8 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux2_8 1 false 1000000 0 aux2_10)];
      let aux2_16 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
      let aux2_17 := @chainSW ((0 : ℝ)) aux2_8 (((↑p.q : ℝ) : ℝ)) aux2_15 aux2_14;
      let aux2_18 : ℝ := (-(↑p.B : ℝ) ^ 40 : ℝ);
      let aux2_19 : ℝ := (rexp (-(↑p.B : ℝ) ^ 40) : ℝ);
      let aux2_20 : ℝ := @Rules.L false aux2_19;
      let aux2_21 := @Rules.exp_false aux2_18;
      let aux2_22 : ℝ := ((rexp ((↑p.B : ℝ) ^ 50))⁻¹ : ℝ);
      let aux2_23 : ℝ := @Rules.L false aux2_22;
      let aux2_24 : ℝ := (rexp ((↑p.B : ℝ) ^ 50) : ℝ);
      let aux2_25 : ℝ := @Rules.L false aux2_24;
      show False from by linarith only [(show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_0) from
          (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from @Rules.log_two_false.1),
          (show (aux2_2 : ℝ) = (40 * aux2_3) from (((@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 40 rfl).2).2).1),
          (show (aux2_5 : ℝ) = (50 * aux2_3) from aux2_6.2.1), (show (aux2_9 : ℝ) = aux2_7
          from @Rules.Scale.liftUnit false aux2_8 false 1000000 1 aux2_10),
          (show (aux2_7 : ℝ) = ((6 * aux2_11) + aux2_12) from @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl),
          (show (aux2_11 : ℝ) = (@Rules.L false 2) from @Rules.Scale.K2 false),
          (show (aux2_12 : ℝ) = (6 * aux2_0) from @Rules.Scale.Kpower false 15625 6 5 rfl),
          (show (aux2_9 : ℝ) ≤ aux2_13 from @liftLe false aux2_8 (((↑p.q : ℝ) : ℝ)) aux2_14 aux2_15),
          (show (aux2_13 : ℝ) ≤ aux2_3 from @liftLe false (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux2_16 aux2_17),
          (show (aux2_5 : ℝ) ≤ aux2_2 from @Rules.compareLe false false false 0 0 aux2_4 aux2_1 (aux2_6.1
          (@chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux2_17 aux2_16))
          (show (aux2_4 : ℝ) ≤ aux2_1 from by linarith only [(show (aux2_20 : ℝ) = aux2_18 from aux2_21.2),
          (show (aux2_18 : ℝ) = (-aux2_1) from @Rules.neg_rule aux2_1), (show (aux2_23 : ℝ) = (-aux2_25) from
          (@Rules.inv_rules false aux2_24).1), (show (aux2_25 : ℝ) = aux2_4 from (@Rules.exp_false aux2_4).2),
          (show (aux2_20 : ℝ) < aux2_23 from @Rules.compareLt false false false 0 0 aux2_19 aux2_22 aux2_21.1 premise2)]))])))

variable (η : ℝ) {C : Type}

/- Charge for splits and letters. The ordinary degree counts the most splits
along any path; the `cost` degree counts the most low letters along any path. -/
def splitCharge (f : Expr C (Letter p.B)) : ℝ :=
  f.deg (fun _ => 1) * ((p.B : ℝ) ^ 3 + overhead p) + f.deg Letter.cost * η

/- Total charge, including coefficient / branching overhead. -/
def charge (f : Expr C (Letter p.B)) : ℝ :=
  log f.mass + splitCharge p η f

variable {η}

theorem charge_nonneg (hη : 0 ≤ η) (f : Expr C (Letter p.B)) : 0 ≤ charge p η f := by
  have hm : 0 ≤ log f.mass := log_nonneg (by exact_mod_cast f.mass_pos)
  have := overhead_nonneg p
  unfold charge splitCharge
  positivity

theorem exp_charge (f : Expr C (Letter p.B)) :
    exp (charge p η f) = f.mass * exp (splitCharge p η f) := by
  rw [charge, exp_add, exp_log (Nat.cast_pos.mpr f.mass_pos)]

variable (η)

theorem charge_diag (z : ℤ) (keep : C → Bool) (i : C) :
    |((if keep i then z else 0 : ℤ) : ℝ)| ≤ exp (charge p η (.diag z keep)) := by
  rw [exp_charge]
  split <;> simp [Expr.mass, splitCharge, Expr.deg]

theorem charge_block (i j : C) (l : Letter p.B) :
    charge p η (.block i j l) = ((p.B : ℝ) ^ 3 + l.cost * η) + overhead p := by
  simp [charge, splitCharge, Expr.mass, Expr.deg]
  ring

theorem charge_mul (f g : Expr C (Letter p.B)) :
    charge p η (.mul f g) = charge p η f + charge p η g := by
  have hm (e : Expr C (Letter p.B)) : (e.mass : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr e.mass_pos.ne'
  simp only [charge, splitCharge, Expr.mass, Expr.deg, Nat.cast_mul, Nat.cast_add]
  rw [log_mul (hm _) (hm _)]
  ring

variable {η}

/- With input log-width `h`, absolute widths of both branches add up to
no more than the charged absolute width for their sum. -/
theorem charge_add (hη : 0 ≤ η) (h : ℝ) (f g : Expr C (Letter p.B)) :
    exp (h + charge p η f) + exp (h + charge p η g) ≤
      exp (h + charge p η (.add f g)) := by
  have := overhead_nonneg p
  rw [exp_add, exp_add, exp_add, ← mul_add, exp_charge, exp_charge, exp_charge,
    Expr.mass, Nat.cast_add, add_mul]
  simp only [splitCharge, Expr.deg]
  gcongr <;> simp

/- Width available exceeds anchor + initial split overhead + total run charge +
final loss (log number of cells). -/
set_option maxRecDepth 10000 in
theorem width_with_charge [Fintype C] [DecidableEq C] {t : C → ℝ}
    (hη : 0 ≤ η) {f : Expr C (Letter p.B)} (hf : IsCorrection p t f) :
    p.B + overhead p + charge p η f + (p.B : ℝ) ^ 4 ≤
      ((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200 := by
  have hmd : p.m ≤ p.d := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := ((Nat.cast (2 * p.m * p.B) : ℝ) : ℝ);
                              let aux1_1 : ℝ := @Rules.L true aux1_0;
                              let aux1_2 : ℝ := @Rules.L true (((↑p.m : ℝ) : ℝ));
                              let aux1_3 := (@Asym.natNLe p.m (2 * p.m * p.B) premise1).1;
                              let aux1_4 : ℝ := ((Nat.cast (2 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
                              let aux1_5 : ℝ := ((Nat.cast (2 * p.m) : ℝ) : ℝ);
                              let aux1_6 : ℝ := ((Nat.cast 2 : ℝ) * (↑p.m : ℝ) : ℝ);
                              let aux1_7 := @chainWS ((0 : ℝ)) aux1_0 (((↑p.m : ℝ) : ℝ)) ((@Rules.nat_rules (2 * p.m * p.B)).1) aux1_3;
                              let aux1_8 := @Rules.Scale.left (((Nat.cast 2 : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ)) false 2 1
                                  (@Rules.Scale.nat 2);
                              let aux1_9 := show (((0 : ℝ)) : ℝ) < aux1_6 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < (((↑p.m : ℝ) : ℝ)) from aux1_7),
                                  (show (aux1_6 : ℝ) = (2 * (((↑p.m : ℝ) : ℝ)))
                                  from @Rules.Scale.linear aux1_6 (((↑p.m : ℝ) : ℝ)) false 2 0 aux1_8)];
                              let aux1_10 := @Rules.nat_mul 2 p.m;
                              let aux1_11 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
                              let aux1_12 := @Rules.Scale.nat 1000000;
                              let aux1_13 := show (((0 : ℝ)) : ℝ) < aux1_11 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_11 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_11 1 false 1000000 0 aux1_12)];
                              let aux1_14 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
                              let aux1_15 := @chainSW ((0 : ℝ)) aux1_11 (((↑p.q : ℝ) : ℝ)) aux1_13 aux1_14;
                              let aux1_16 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
                              let aux1_17 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_15 aux1_16;
                              let aux1_18 := @Rules.nat_mul (2 * p.m) p.B;
                              let aux1_19 : ℝ := @Rules.L true aux1_4;
                              let aux1_20 : ℝ := ((↑p.B : ℝ) * ((Nat.cast 2 : ℝ) * (↑p.m : ℝ)) : ℝ);
                              let aux1_21 : ℝ := @Rules.L true aux1_20;
                              let aux1_22 : ℝ := ((↑p.B : ℝ) * ((Nat.cast (2 * p.m) : ℝ) * 1) : ℝ);
                              let aux1_23 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
                              let aux1_24 : ℝ := ((Nat.cast (2 * p.m) : ℝ) * 1 : ℝ);
                              let aux1_25 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
                              let aux1_26 := @Monomial.Proof.single aux1_5;
                              let aux1_27 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_28 : ℝ := @Rules.Scale.K true 1000000 1;
                              let aux1_29 : ℝ := @Rules.L true aux1_11;
                              let aux1_30 : ℝ := @Rules.Scale.K true 15625 1;
                              let aux1_31 : ℝ := @Rules.Scale.K true 5 1;
                              let aux1_32 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
                              let aux1_33 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
                              let aux1_34 : ℝ := @Rules.L true aux1_6;
                              let aux1_35 := @Rules.mul_rules true (((↑p.B : ℝ) : ℝ)) aux1_6;
                              show False from by linarith only [(show (aux1_1 : ℝ) < aux1_2
                                  from @liftLt true aux1_0 (((↑p.m : ℝ) : ℝ)) aux1_3
                                  (@chainSW ((0 : ℝ)) aux1_4 aux1_0 ((@Rules.mul_rules true aux1_5 (((↑p.B : ℝ) : ℝ))).1
                                  (@chainSW ((0 : ℝ)) aux1_6 aux1_5 aux1_9 (@RealTerm.eqGe aux1_5 aux1_6 aux1_10)) aux1_17)
                                  (@RealTerm.eqGe aux1_0 aux1_4 aux1_18))), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                                  (show (aux1_1 : ℝ) = aux1_19 from @Rules.compareEq true aux1_0 aux1_4 aux1_18),
                                  (show (aux1_19 : ℝ) = aux1_21 from @Rules.compareEq true aux1_4 aux1_20
                                  (@Monomial.Proof.dist (((↑p.B : ℝ) : ℝ)) aux1_5 aux1_6 aux1_4 aux1_20
                                  (@Monomial.Proof.join (((↑p.B : ℝ) * (Nat.cast (2 * p.m) : ℝ) : ℝ)) aux1_4 aux1_22
                                  (@Monomial.Proof.merge (((↑p.B : ℝ) : ℝ)) aux1_5 aux1_23 aux1_24 aux1_22 aux1_25 aux1_26
                                  (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 aux1_24 aux1_24 (@Monomial.Proof.left aux1_24)))
                                  (@Monomial.Proof.merge aux1_5 (((↑p.B : ℝ) : ℝ)) aux1_24 aux1_23 aux1_22 aux1_26 aux1_25
                                  (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux1_24 1 aux1_24 (@Monomial.Proof.right aux1_24))))
                                  (@Monomial.Proof.rfl' aux1_20) aux1_10)),
                                  (show (aux1_27 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                                  (show (aux1_29 : ℝ) = aux1_28 from @Rules.Scale.liftUnit true aux1_11 false 1000000 1 aux1_12),
                                  (show (aux1_28 : ℝ) = ((6 * aux1_27) + aux1_30)
                                  from @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl),
                                  (show (aux1_30 : ℝ) = (6 * aux1_31) from @Rules.Scale.Kpower true 15625 6 5 rfl),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_31) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                                  (show (aux1_29 : ℝ) ≤ aux1_32 from @liftLe true aux1_11 (((↑p.q : ℝ) : ℝ)) aux1_14 aux1_13),
                                  (show (aux1_32 : ℝ) ≤ aux1_33 from @liftLe true (((↑p.q : ℝ) : ℝ))
                                  (((↑p.B : ℝ) : ℝ)) aux1_16 aux1_15), (show (aux1_34 : ℝ) = (aux1_2 + aux1_27) from
                                  (@Rules.Scale.lift true aux1_6 (((↑p.m : ℝ) : ℝ)) false 2 1 aux1_8 rfl).1 aux1_7),
                                  (show (aux1_21 : ℝ) = (aux1_33 + aux1_34)
                                  from aux1_35.2.2.2.2.2.2.2.2.2.2.1 (aux1_35.1 aux1_17 aux1_9))]))
  have hc : (f.deg Letter.cost : ℝ) ≤ (p.d : ℝ) - p.m := by exact_mod_cast hf.cost
  unfold charge splitCharge overhead Q
  rw [log_exp]
  exact (Classical.byContradiction (fun premise1 => @splitGuard (((↑p.m : ℝ) * (↑p.B : ℝ) ^ 200 : ℝ)) (8 * (((Nat.cast
      (Expr.deg Letter.cost f) : ℝ) * η : ℝ))) (fun premise2 => @splitGuard (((↑p.m : ℝ) * (↑p.B : ℝ) ^ 200 : ℝ)) (8 *
      (@Rules.L false (((↑f.mass : ℝ) : ℝ)))) (fun premise3 => let aux3_0 : ℝ := @Rules.Scale.K false 5 1;
      let aux3_1 : ℝ := ((↑p.B : ℝ) ^ 30 : ℝ);
      let aux3_2 : ℝ := @Rules.L false aux3_1;
      let aux3_3 : ℝ := @Rules.L false (((↑p.B : ℝ) : ℝ));
      let aux3_4 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 30 rfl).2;
      let aux3_5 : ℝ := ((↑p.B : ℝ) ^ 200 : ℝ);
      let aux3_6 : ℝ := @Rules.L false aux3_5;
      let aux3_7 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 200 rfl).2;
      let aux3_8 : ℝ := @Rules.Scale.K false 2 1;
      let aux3_9 : ℝ := @Rules.Scale.K false 1000000 1;
      let aux3_10 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux3_11 : ℝ := @Rules.L false aux3_10;
      let aux3_12 := @Rules.Scale.nat 1000000;
      let aux3_13 : ℝ := @Rules.Scale.K false 15625 1;
      let aux3_14 : ℝ := @Rules.L false (((↑p.q : ℝ) : ℝ));
      let aux3_15 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
      let aux3_16 := show (((0 : ℝ)) : ℝ) < aux3_10 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux3_10 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux3_10 1 false 1000000 0 aux3_12)];
      let aux3_17 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
      let aux3_18 := @chainSW ((0 : ℝ)) aux3_10 (((↑p.q : ℝ) : ℝ)) aux3_16 aux3_15;
      let aux3_19 : ℝ := ((↑p.m : ℝ) * (↑p.B : ℝ) ^ 30 : ℝ);
      let aux3_20 : ℝ := @Rules.L false aux3_19;
      let aux3_21 : ℝ := @Rules.L false (((↑p.m : ℝ) : ℝ));
      let aux3_22 := @Rules.mul_rules false (((↑p.m : ℝ) : ℝ)) aux3_1;
      let aux3_23 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
      let aux3_24 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
      let aux3_25 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux3_18 aux3_17;
      let aux3_26 := @chainSW ((0 : ℝ)) aux3_23 (((↑p.m : ℝ) : ℝ)) (@chainSW ((0 : ℝ)) aux3_24 aux3_23 (((@Rules.npowLit false
          (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1 aux3_25) (@RealTerm.eqGe aux3_23 aux3_24 (@Rules.nat_pow p.B 500)))
          (@Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1));
      let aux3_27 : ℝ := ((↑p.m : ℝ) * (↑p.B : ℝ) ^ 200 : ℝ);
      let aux3_28 : ℝ := @Rules.L false aux3_27;
      let aux3_29 := @Rules.mul_rules false (((↑p.m : ℝ) : ℝ)) aux3_5;
      let aux3_30 := aux3_29.1 aux3_26 (aux3_7.1 aux3_25);
      let aux3_31 : ℝ := ((↑f.mass : ℝ) : ℝ);
      let aux3_32 : ℝ := @Rules.L false aux3_31;
      let aux3_33 : ℝ := @Rules.L false aux3_32;
      let aux3_34 : ℝ := (rexp ((↑p.m : ℝ) * (↑p.B : ℝ) ^ 30) : ℝ);
      let aux3_35 : ℝ := @Rules.L false aux3_34;
      show False from by linarith only [(show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux3_0) from
          (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from @Rules.log_two_false.1),
          (show (aux3_2 : ℝ) = (30 * aux3_3) from aux3_4.2.1), (show (aux3_6 : ℝ) = (200 * aux3_3) from aux3_7.2.1),
          (show (aux3_8 : ℝ) = (@Rules.L false 2) from @Rules.Scale.K2 false),
          (show (aux3_11 : ℝ) = aux3_9 from @Rules.Scale.liftUnit false aux3_10 false 1000000 1 aux3_12),
          (show (aux3_9 : ℝ) = ((6 * aux3_8) + aux3_13) from @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl),
          (show (aux3_13 : ℝ) = (6 * aux3_0) from @Rules.Scale.Kpower false 15625 6 5 rfl),
          (show (aux3_11 : ℝ) ≤ aux3_14 from @liftLe false aux3_10 (((↑p.q : ℝ) : ℝ)) aux3_15 aux3_16),
          (show (aux3_14 : ℝ) ≤ aux3_3 from @liftLe false (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux3_17 aux3_18),
          (show (aux3_20 : ℝ) = (aux3_21 + aux3_2) from aux3_22.2.2.2.2.2.2.2.2.2.2.1 (aux3_22.1 aux3_26 (aux3_4.1 aux3_25))),
          (show (aux3_28 : ℝ) = (aux3_21 + aux3_6) from aux3_29.2.2.2.2.2.2.2.2.2.2.1 aux3_30),
          (show (aux3_28 : ℝ) ≤ (aux3_33 + (3 * (@Rules.L false 2))) from @Rules.compareLe false false false 0 3 aux3_27 aux3_32
          aux3_30 premise3), (show (aux3_33 : ℝ) ≤ aux3_20 from @Rules.compareLe false false false 0 0 aux3_32 aux3_19
          (show (((0 : ℝ)) : ℝ) < aux3_32 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_27 from aux3_30),
          (show (aux3_27 : ℝ) ≤ (8 * aux3_32) from premise3)]) (show (aux3_32 : ℝ) ≤ aux3_19 from by linarith only [
          (show (aux3_35 : ℝ) = aux3_19 from (@Rules.exp_false aux3_19).2),
          (show (aux3_32 : ℝ) ≤ aux3_35 from @liftLe false aux3_31 aux3_34 hf.mass
          (@chainWS ((0 : ℝ)) (((Nat.cast 0 : ℝ) : ℝ)) aux3_31 (@RealTerm.eqGe (((Nat.cast 0 : ℝ) : ℝ)) ((0 : ℝ))
          (@Rules.Scale.zeroLinear (((Nat.cast 0 : ℝ) : ℝ)) 1 false 1 (@Rules.Scale.nat 0))) ((@Asym.natLt 0 f.mass
          (Expr.mass_pos f)).1)))]))]) (fun premise3 => let aux3_0 : ℝ := @Rules.Scale.K false 5 1;
      let aux3_1 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
      let aux3_2 := @Rules.log_two_false;
      let aux3_3 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
      let aux3_4 : ℝ := @Rules.L false aux3_3;
      let aux3_5 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
      let aux3_6 : ℝ := @Rules.L false aux3_5;
      let aux3_7 := @Rules.nat_pow p.B 500;
      let aux3_8 := @Rules.compareEq false aux3_5 aux3_3 aux3_7;
      let aux3_9 : ℝ := @Rules.L false (((↑p.B : ℝ) : ℝ));
      let aux3_10 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 500 rfl).2;
      let aux3_11 : ℝ := ((↑p.B : ℝ) ^ 200 : ℝ);
      let aux3_12 : ℝ := @Rules.L false aux3_11;
      let aux3_13 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 200 rfl).2;
      let aux3_14 : ℝ := @Rules.Scale.K false 2 1;
      let aux3_15 := @Rules.Scale.K2 false;
      let aux3_16 : ℝ := @Rules.Scale.K false 1000000 1;
      let aux3_17 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux3_18 : ℝ := @Rules.L false aux3_17;
      let aux3_19 := @Rules.Scale.nat 1000000;
      let aux3_20 := @Rules.Scale.liftUnit false aux3_17 false 1000000 1 aux3_19;
      let aux3_21 : ℝ := @Rules.Scale.K false 15625 1;
      let aux3_22 := @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl;
      let aux3_23 := @Rules.Scale.Kpower false 15625 6 5 rfl;
      let aux3_24 : ℝ := @Rules.L false (((↑p.q : ℝ) : ℝ));
      let aux3_25 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
      let aux3_26 := show (((0 : ℝ)) : ℝ) < aux3_17 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux3_17 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux3_17 1 false 1000000 0 aux3_19)];
      let aux3_27 := @liftLe false aux3_17 (((↑p.q : ℝ) : ℝ)) aux3_25 aux3_26;
      let aux3_28 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
      let aux3_29 := @chainSW ((0 : ℝ)) aux3_17 (((↑p.q : ℝ) : ℝ)) aux3_26 aux3_25;
      let aux3_30 := @liftLe false (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux3_28 aux3_29;
      let aux3_31 : ℝ := @Rules.L false (((↑p.m : ℝ) : ℝ));
      let aux3_32 := @Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1);
      let aux3_33 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux3_29 aux3_28;
      let aux3_34 := @chainSW ((0 : ℝ)) aux3_3 aux3_5 (aux3_10.1 aux3_33) (@RealTerm.eqGe aux3_5 aux3_3 aux3_7);
      let aux3_35 := @liftLe false aux3_5 (((↑p.m : ℝ) : ℝ)) aux3_32 aux3_34;
      let aux3_36 : ℝ := ((↑p.m : ℝ) * (↑p.B : ℝ) ^ 200 : ℝ);
      let aux3_37 : ℝ := @Rules.L false aux3_36;
      let aux3_38 := @Rules.mul_rules false (((↑p.m : ℝ) : ℝ)) aux3_11;
      let aux3_39 := @chainSW ((0 : ℝ)) aux3_5 (((↑p.m : ℝ) : ℝ)) aux3_34 aux3_32;
      let aux3_40 := aux3_38.1 aux3_39 (aux3_13.1 aux3_33);
      let aux3_41 := aux3_38.2.2.2.2.2.2.2.2.2.2.1 aux3_40;
      let aux3_42 : ℝ := (((↑p.d : ℝ) - (↑p.m : ℝ)) * η + (↑p.m : ℝ) * (↑p.B : ℝ) ^ 200 : ℝ);
      let aux3_43 : ℝ := ((↑p.B : ℝ) + 10000 * ((↑p.B : ℝ) ^ 50) ^ 2 + (log (↑f.mass : ℝ) + ((Nat.cast (Expr.deg
          (fun x => 1) f) : ℝ) * ((↑p.B : ℝ) ^ 3 + 10000 * ((↑p.B : ℝ) ^ 50) ^ 2) + (Nat.cast
          (Expr.deg Letter.cost f) : ℝ) * η)) + (↑p.B : ℝ) ^ 4 : ℝ);
      let aux3_44 : ℝ := (((↑p.d : ℝ) - (↑p.m : ℝ)) * η : ℝ);
      let aux3_45 : ℝ := ((↑p.B : ℝ) + 10000 * ((↑p.B : ℝ) ^ 50) ^ 2 + (log (↑f.mass : ℝ) + ((Nat.cast (Expr.deg
          (fun x => 1) f) : ℝ) * ((↑p.B : ℝ) ^ 3 + 10000 * ((↑p.B : ℝ) ^ 50) ^ 2) + (Nat.cast
          (Expr.deg Letter.cost f) : ℝ) * η)) : ℝ);
      let aux3_46 : ℝ := ((↑p.B : ℝ) ^ 4 : ℝ);
      let aux3_47 : ℝ := ((↑p.B : ℝ) + 10000 * ((↑p.B : ℝ) ^ 50) ^ 2 : ℝ);
      let aux3_48 : ℝ := (log (↑f.mass : ℝ) + ((Nat.cast (Expr.deg (fun x => 1) f) : ℝ) * ((↑p.B : ℝ) ^ 3 + 10000 *
          ((↑p.B : ℝ) ^ 50) ^ 2) + (Nat.cast (Expr.deg Letter.cost f) : ℝ) * η) : ℝ);
      let aux3_49 : ℝ := (10000 * ((↑p.B : ℝ) ^ 50) ^ 2 : ℝ);
      let aux3_50 : ℝ := @Rules.L false (((↑f.mass : ℝ) : ℝ));
      let aux3_51 : ℝ := ((Nat.cast (Expr.deg (fun x => 1) f) : ℝ) * ((↑p.B : ℝ) ^ 3 + 10000 * ((↑p.B : ℝ) ^ 50) ^ 2) + (Nat.cast
          (Expr.deg Letter.cost f) : ℝ) * η : ℝ);
      let aux3_52 : ℝ := (((↑p.B : ℝ) ^ 50) ^ 2 : ℝ);
      let aux3_53 := @Rules.Scale.linear aux3_49 aux3_52 false 10000 0 (@Rules.Scale.left 10000 aux3_52 false 10000 1
          (@Rules.Scale.nat 10000));
      let aux3_54 : ℝ := ((Nat.cast (Expr.deg (fun x => 1) f) : ℝ) * ((↑p.B : ℝ) ^ 3 + 10000 * ((↑p.B : ℝ) ^ 50) ^ 2) : ℝ);
      let aux3_55 : ℝ := ((Nat.cast (Expr.deg Letter.cost f) : ℝ) * η : ℝ);
      let aux3_56 : ℝ := ((Nat.cast (Expr.deg (fun x => 1) f) : ℝ) * (↑p.B : ℝ) ^ 3 : ℝ);
      let aux3_57 : ℝ := ((Nat.cast (Expr.deg (fun x => 1) f) : ℝ) * (10000 * ((↑p.B : ℝ) ^ 50) ^ 2) : ℝ);
      let aux3_58 : ℝ := ((Nat.cast (Expr.deg (fun x => 1) f) : ℝ) : ℝ);
      let aux3_59 : ℝ := ((↑p.B : ℝ) ^ 3 : ℝ);
      let aux3_60 := @Monomial.Proof.rfl' aux3_57;
      let aux3_61 : ℝ := ((Nat.cast (Expr.deg (fun x => 1) f) : ℝ) * ((↑p.B : ℝ) ^ 50) ^ 2 : ℝ);
      let aux3_62 : ℝ := @Rules.L false aux3_52;
      let aux3_63 : ℝ := ((↑p.B : ℝ) ^ 50 : ℝ);
      let aux3_64 := (@Rules.npowLit false aux3_63 2 rfl).2;
      let aux3_65 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 50 rfl).2;
      let aux3_66 := aux3_64.1 (aux3_65.1 aux3_33);
      let aux3_67 := show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
          (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux3_2.2)];
      let aux3_68 : ℝ := @Rules.L false aux3_63;
      let aux3_69 := show ((3519 * 1) : ℝ) < (256 * aux3_9) from by linarith only [
          (show ((3519 * 1) : ℝ) < (256 * aux3_24) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux3_18)
          from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux3_16) from by linarith only [
          (show ((69 * 1) : ℝ) < (100 * aux3_14) from by linarith only [(show ((69 * 1) : ℝ) < (100 *
          (@Rules.L false 2)) from aux3_2.1), (show (aux3_14 : ℝ) = (@Rules.L false 2) from aux3_15)]),
          (show ((61479 * 1) : ℝ) < (6400 * aux3_21) from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux3_0)
          from by linarith only [(show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux3_2.1),
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux3_0) from aux3_1)]),
          (show (aux3_21 : ℝ) = (6 * aux3_0) from aux3_23)]), (show (aux3_16 : ℝ) = ((6 * aux3_14) + aux3_21) from aux3_22)]),
          (show (aux3_18 : ℝ) = aux3_16 from aux3_20)]), (show (aux3_18 : ℝ) ≤ aux3_24 from aux3_27)]),
          (show (aux3_24 : ℝ) ≤ aux3_9 from aux3_30)];
      let aux3_70 : ℝ := ((Nat.cast (Expr.deg Letter.cost f) : ℝ) : ℝ);
      let aux3_71 : ℝ := ((↑p.d : ℝ) - (↑p.m : ℝ) : ℝ);
      let aux3_72 : ℝ := (η * ((Nat.cast (Expr.deg Letter.cost f) : ℝ) * 1) : ℝ);
      let aux3_73 : ℝ := ((Nat.cast (Expr.deg Letter.cost f) : ℝ) * 1 : ℝ);
      let aux3_74 := @Monomial.Proof.single η;
      let aux3_75 := @Monomial.Proof.single aux3_70;
      let aux3_76 : ℝ := (η * (((↑p.d : ℝ) - (↑p.m : ℝ)) * 1) : ℝ);
      let aux3_77 : ℝ := (((↑p.d : ℝ) - (↑p.m : ℝ)) * 1 : ℝ);
      let aux3_78 := @Monomial.Proof.single aux3_71;
      let aux3_79 : ℝ := @Rules.L false aux3_56;
      let aux3_80 : ℝ := ((Nat.cast (2 * (4 * p.m * p.B)) : ℝ) : ℝ);
      let aux3_81 : ℝ := @Rules.L false aux3_80;
      let aux3_82 : ℝ := ((Nat.cast 2 : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
      let aux3_83 : ℝ := @Rules.L false aux3_82;
      let aux3_84 := @Rules.compareEq false aux3_80 aux3_82 (@Rules.nat_mul 2 (4 * p.m * p.B));
      let aux3_85 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
      let aux3_86 : ℝ := @Rules.L false aux3_85;
      let aux3_87 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
      let aux3_88 : ℝ := @Rules.L false aux3_87;
      let aux3_89 := @Rules.nat_mul (4 * p.m) p.B;
      let aux3_90 := @Rules.compareEq false aux3_85 aux3_87 aux3_89;
      let aux3_91 : ℝ := @Rules.L false aux3_59;
      let aux3_92 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 3 rfl).2;
      let aux3_93 : ℝ := ((↑p.B : ℝ) * ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
      let aux3_94 : ℝ := @Rules.L false aux3_93;
      let aux3_95 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
      let aux3_96 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
      let aux3_97 : ℝ := ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1) : ℝ);
      let aux3_98 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
      let aux3_99 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * 1 : ℝ);
      let aux3_100 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
      let aux3_101 := @Monomial.Proof.single aux3_95;
      let aux3_102 := @Rules.nat_mul 4 p.m;
      let aux3_103 := @Rules.compareEq false aux3_87 aux3_93 (@Monomial.Proof.dist
          (((↑p.B : ℝ) : ℝ)) aux3_95 aux3_96 aux3_87 aux3_93 (@Monomial.Proof.join (((↑p.B : ℝ) * (Nat.cast
          (4 * p.m) : ℝ) : ℝ)) aux3_87 aux3_97 (@Monomial.Proof.merge (((↑p.B : ℝ) : ℝ)) aux3_95 aux3_98 aux3_99 aux3_97 aux3_100
          aux3_101 (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 aux3_99 aux3_99 (@Monomial.Proof.left aux3_99)))
          (@Monomial.Proof.merge aux3_95 (((↑p.B : ℝ) : ℝ)) aux3_99 aux3_98 aux3_97 aux3_101 aux3_100
          (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux3_99 1 aux3_99 (@Monomial.Proof.right aux3_99))))
          (@Monomial.Proof.rfl' aux3_93) aux3_102);
      let aux3_104 : ℝ := @Rules.Scale.K false 4 1;
      let aux3_105 := @Rules.Scale.Kpower false 4 2 2 rfl;
      let aux3_106 : ℝ := @Rules.L false aux3_96;
      let aux3_107 := @Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4);
      let aux3_108 := (@Rules.Scale.lift false aux3_96 (((↑p.m : ℝ) : ℝ)) false 4 1 aux3_107 rfl).1 aux3_39;
      let aux3_109 := @Rules.mul_rules false (((↑p.B : ℝ) : ℝ)) aux3_96;
      let aux3_110 := show (((0 : ℝ)) : ℝ) < aux3_96 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.m : ℝ) : ℝ))
          from aux3_39), (show (aux3_96 : ℝ) = (4 * (((↑p.m : ℝ) : ℝ))) from @Rules.Scale.linear aux3_96
          (((↑p.m : ℝ) : ℝ)) false 4 0 aux3_107)];
      let aux3_111 := aux3_109.2.2.2.2.2.2.2.2.2.2.1 (aux3_109.1 aux3_33 aux3_110);
      let aux3_112 := (@Rules.Scale.lift false aux3_82 aux3_85 false 2 1 (@Rules.Scale.left
          (((Nat.cast 2 : ℝ) : ℝ)) aux3_85 false 2 1 (@Rules.Scale.nat 2)) rfl).1
          (@chainSW ((0 : ℝ)) aux3_87 aux3_85 ((@Rules.mul_rules false aux3_95 (((↑p.B : ℝ) : ℝ))).1
          (@chainSW ((0 : ℝ)) aux3_96 aux3_95 aux3_110 (@RealTerm.eqGe aux3_95 aux3_96 aux3_102)) aux3_33)
          (@RealTerm.eqGe aux3_85 aux3_87 aux3_89));
      let aux3_113 : ℝ := @Rules.L false aux3_58;
      let aux3_114 : ℕ := Expr.deg (fun x => 1) f;
      let aux3_115 := show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ 1 from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux3_2.1)];
      let aux3_116 := @chainSW ((0 : ℝ)) (@Rules.L false 2) aux3_14 aux3_115 (@RealTerm.eqGe aux3_14 (@Rules.L false 2) aux3_15);
      let aux3_117 := @chainSW ((0 : ℝ)) aux3_24 aux3_9 (@chainSW ((0 : ℝ)) aux3_18 aux3_24
          (@chainSW ((0 : ℝ)) aux3_16 aux3_18 (show (((0 : ℝ)) : ℝ) < aux3_16 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < aux3_14 from aux3_116), (show (((0 : ℝ)) : ℝ) ≤ aux3_21
          from @RealTerm.weaken ((0 : ℝ)) aux3_21 (show (((0 : ℝ)) : ℝ) < aux3_21 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < aux3_0 from by linarith only [(show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from aux3_115),
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux3_0) from aux3_1)]),
          (show (aux3_21 : ℝ) = (6 * aux3_0) from aux3_23)])), (show (aux3_16 : ℝ) = ((6 * aux3_14) + aux3_21) from aux3_22)])
          (@RealTerm.eqGe aux3_18 aux3_16 aux3_20)) aux3_27) aux3_30;
      let aux3_118 := @Rules.weak_le false aux3_58 aux3_80 (@Asym.natLe aux3_114 (2 * (4 * p.m * p.B)) hf.deg)
          ((@Rules.nat_rules aux3_114).1) (@RealTerm.weaken ((0 : ℝ)) aux3_81 (@chainSW ((0 : ℝ)) aux3_83 aux3_81
          (show (((0 : ℝ)) : ℝ) < aux3_83 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_86
          from @chainSW ((0 : ℝ)) aux3_88 aux3_86 (@chainSW ((0 : ℝ)) aux3_94 aux3_88
          (show (((0 : ℝ)) : ℝ) < aux3_94 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_9 from aux3_117),
          (show (((0 : ℝ)) : ℝ) ≤ aux3_106 from @RealTerm.weaken ((0 : ℝ)) aux3_106
          (show (((0 : ℝ)) : ℝ) < aux3_106 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_31
          from @chainSW ((0 : ℝ)) aux3_6 aux3_31 (@chainSW ((0 : ℝ)) aux3_4 aux3_6
          (show (((0 : ℝ)) : ℝ) < aux3_4 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_9 from aux3_117),
          (show (aux3_4 : ℝ) = (500 * aux3_9) from aux3_10.2.1)]) (@RealTerm.eqGe aux3_6 aux3_4 aux3_8)) aux3_35),
          (show (((0 : ℝ)) : ℝ) ≤ aux3_104 from @RealTerm.weaken ((0 : ℝ)) aux3_104
          (show (((0 : ℝ)) : ℝ) < aux3_104 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_14 from aux3_116),
          (show (aux3_104 : ℝ) = (2 * aux3_14) from aux3_105)])), (show (aux3_106 : ℝ) = (aux3_31 + aux3_104) from aux3_108)])),
          (show (aux3_94 : ℝ) = (aux3_9 + aux3_106) from aux3_111)]) (@RealTerm.eqGe aux3_88 aux3_94 aux3_103))
          (@RealTerm.eqGe aux3_86 aux3_88 aux3_90)), (show (((0 : ℝ)) : ℝ) ≤ aux3_14
          from @RealTerm.weaken ((0 : ℝ)) aux3_14 aux3_116), (show (aux3_83 : ℝ) = (aux3_86 + aux3_14) from aux3_112)])
          (@RealTerm.eqGe aux3_81 aux3_83 aux3_84)));
      let aux3_119 : ℝ := @Rules.L false aux3_61;
      let aux3_120 : ℝ := @Rules.L false aux3_46;
      show False from by linarith only [(show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux3_0) from aux3_1),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux3_2.1),
          (show (aux3_6 : ℝ) = aux3_4 from aux3_8), (show (aux3_4 : ℝ) = (500 * aux3_9) from aux3_10.2.1),
          (show (aux3_12 : ℝ) = (200 * aux3_9) from aux3_13.2.1), (show (aux3_14 : ℝ) = (@Rules.L false 2) from aux3_15),
          (show (aux3_18 : ℝ) = aux3_16 from aux3_20), (show (aux3_16 : ℝ) = ((6 * aux3_14) + aux3_21) from aux3_22),
          (show (aux3_21 : ℝ) = (6 * aux3_0) from aux3_23), (show (aux3_18 : ℝ) ≤ aux3_24 from aux3_27),
          (show (aux3_24 : ℝ) ≤ aux3_9 from aux3_30), (show (aux3_6 : ℝ) ≤ aux3_31 from aux3_35),
          (show (aux3_37 : ℝ) = (aux3_31 + aux3_12) from aux3_41), (show (aux3_37 : ℝ) ≤ (aux3_9 + (3 *
          (@Rules.L false 2))) from @Rules.compareLe false false false 0 3 aux3_36 (((↑p.B : ℝ) : ℝ)) aux3_40
          (show (aux3_36 : ℝ) ≤ (8 * (((↑p.B : ℝ) : ℝ))) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux3_42 : ℝ) < aux3_43 from @Asym.realNLe aux3_43 aux3_42 premise1),
          (show (aux3_42 : ℝ) = (aux3_44 + aux3_36) from @Rules.add_rule aux3_44 aux3_36),
          (show (aux3_43 : ℝ) = (aux3_45 + aux3_46) from @Rules.add_rule aux3_45 aux3_46),
          (show (aux3_45 : ℝ) = (aux3_47 + aux3_48) from @Rules.add_rule aux3_47 aux3_48),
          (show (aux3_47 : ℝ) = ((((↑p.B : ℝ) : ℝ)) + aux3_49) from @Rules.add_rule (((↑p.B : ℝ) : ℝ)) aux3_49),
          (show (aux3_48 : ℝ) = (aux3_50 + aux3_51) from @Rules.add_rule ((log (↑f.mass : ℝ) : ℝ)) aux3_51),
          (show (aux3_49 : ℝ) = (10000 * aux3_52) from aux3_53), (show (aux3_51 : ℝ) = (aux3_54 + aux3_55)
          from @Rules.add_rule aux3_54 aux3_55), (show (aux3_54 : ℝ) = (aux3_56 + aux3_57)
          from @Monomial.Proof.dist aux3_58 (((↑p.B : ℝ) ^ 3 + 10000 * ((↑p.B : ℝ) ^ 50) ^ 2 : ℝ)) (aux3_59 + aux3_49) aux3_54
          (aux3_56 + aux3_57) (@Monomial.Proof.rfl' aux3_54) (@Monomial.Proof.add aux3_58 aux3_59 aux3_49 aux3_56 aux3_57
          (@Monomial.Proof.rfl' aux3_56) aux3_60) (@Rules.add_rule aux3_59 aux3_49)),
          (show (aux3_57 : ℝ) = (10000 * aux3_61) from @Monomial.Proof.dist aux3_58 aux3_49 (10000 * aux3_52) aux3_57
          (10000 * aux3_61) aux3_60 (@Monomial.Proof.scale aux3_58 10000 aux3_52 aux3_61 (@Monomial.Proof.rfl' aux3_61)) aux3_53),
          (show ((18446744073709551616 * 1) : ℝ) < aux3_52 from @RealTerm.notLe aux3_52 (18446744073709551616 * 1) (@revLe
          (@RealTerm.le aux3_52 (18446744073709551616 * 1)) aux3_62 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 64 aux3_52 1 aux3_66) (show (((@Rules.L false 1) + (64 *
          (@Rules.L false 2))) : ℝ) < aux3_62 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
          from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) (@Rules.log_one_rule false)),
          (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux3_67), (show ((87975 * 1) : ℝ) < (64 * aux3_62)
          from by linarith only [(show ((87975 * 1) : ℝ) < (128 * aux3_68) from by linarith only [
          (show ((3519 * 1) : ℝ) < (256 * aux3_9) from aux3_69), (show (aux3_68 : ℝ) = (50 * aux3_9) from aux3_65.2.1)]),
          (show (aux3_62 : ℝ) = (2 * aux3_68) from aux3_64.2.1)]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
          (show ((131072 * aux3_52) : ℝ) < aux3_36 from @RealTerm.notLe aux3_36 (131072 * aux3_52) (@revLe
          (@RealTerm.le aux3_36 (131072 * aux3_52)) aux3_37 (aux3_62 + (17 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 17 aux3_36 aux3_52 aux3_40)
          (show ((aux3_62 + (17 * (@Rules.L false 2))) : ℝ) < aux3_37 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux3_2.1),
          (show (aux3_6 : ℝ) = aux3_4 from aux3_8), (show (aux3_4 : ℝ) = (500 * aux3_9) from aux3_10.2.1),
          (show (aux3_12 : ℝ) = (200 * aux3_9) from aux3_13.2.1), (show (aux3_62 : ℝ) = (2 * aux3_68) from aux3_64.2.1),
          (show (aux3_68 : ℝ) = (50 * aux3_9) from aux3_65.2.1), (show (aux3_14 : ℝ) = (@Rules.L false 2) from aux3_15),
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux3_0) from aux3_1), (show (aux3_18 : ℝ) = aux3_16 from aux3_20),
          (show (aux3_16 : ℝ) = ((6 * aux3_14) + aux3_21) from aux3_22), (show (aux3_21 : ℝ) = (6 * aux3_0) from aux3_23),
          (show (aux3_18 : ℝ) ≤ aux3_24 from aux3_27), (show (aux3_24 : ℝ) ≤ aux3_9 from aux3_30),
          (show (aux3_6 : ℝ) ≤ aux3_31 from aux3_35), (show (aux3_37 : ℝ) = (aux3_31 + aux3_12) from aux3_41)]))),
          (show (aux3_55 : ℝ) ≤ aux3_44 from @Project.posLe η aux3_70 aux3_71 aux3_55 aux3_44
          (@Monomial.Proof.join ((η * (Nat.cast (Expr.deg Letter.cost f) : ℝ) : ℝ)) aux3_55 aux3_72
          (@Monomial.Proof.merge η aux3_70 (η * 1) aux3_73 aux3_72 aux3_74 aux3_75 (@Monomial.Proof.takeL η 1 aux3_73 aux3_73
          (@Monomial.Proof.left aux3_73))) (@Monomial.Proof.merge aux3_70 η aux3_73 (η * 1) aux3_72 aux3_75 aux3_74
          (@Monomial.Proof.takeR η aux3_73 1 aux3_73 (@Monomial.Proof.right aux3_73))))
          (@Monomial.Proof.join ((η * ((↑p.d : ℝ) - (↑p.m : ℝ)) : ℝ)) aux3_44 aux3_76
          (@Monomial.Proof.merge η aux3_71 (η * 1) aux3_77 aux3_76 aux3_74 aux3_78 (@Monomial.Proof.takeL η 1 aux3_77 aux3_77
          (@Monomial.Proof.left aux3_77))) (@Monomial.Proof.merge aux3_71 η aux3_77 (η * 1) aux3_76 aux3_78 aux3_74
          (@Monomial.Proof.takeR η aux3_77 1 aux3_77 (@Monomial.Proof.right aux3_77)))) (@RealTerm.notLe η ((0 : ℝ)) (@revLe
          (@RealTerm.le η ((0 : ℝ))) aux3_55 ((0 : ℝ)) (((((((@Rules.mul_rules false aux3_70 η).2).2).2).2).2).1
          ((@Rules.nat_rules (Expr.deg Letter.cost f)).1)) (show (((0 : ℝ)) : ℝ) < aux3_55 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < aux3_36 from aux3_40), (show (aux3_36 : ℝ) ≤ (8 * aux3_55) from premise2)]))) hc),
          (show ((8 * aux3_56) : ℝ) < aux3_36 from @RealTerm.notLe aux3_36 (8 * aux3_56) (@revLe
          (@RealTerm.le aux3_36 (8 * aux3_56)) aux3_37 (aux3_79 + (3 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 3 aux3_36 aux3_56 aux3_40) (show ((aux3_79 + (3 *
          (@Rules.L false 2))) : ℝ) < aux3_37 from by linarith only [(show ((594 *
          (@Rules.L false 2)) : ℝ) ≤ (256 * aux3_0) from aux3_1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux3_2.1), (show (aux3_81 : ℝ) = aux3_83 from aux3_84),
          (show (aux3_86 : ℝ) = aux3_88 from aux3_90), (show (aux3_12 : ℝ) = (200 * aux3_9) from aux3_13.2.1),
          (show (aux3_91 : ℝ) = (3 * aux3_9) from aux3_92.2.1), (show (aux3_88 : ℝ) = aux3_94 from aux3_103),
          (show (aux3_104 : ℝ) = (2 * aux3_14) from aux3_105), (show (aux3_14 : ℝ) = (@Rules.L false 2) from aux3_15),
          (show (aux3_18 : ℝ) = aux3_16 from aux3_20), (show (aux3_16 : ℝ) = ((6 * aux3_14) + aux3_21) from aux3_22),
          (show (aux3_21 : ℝ) = (6 * aux3_0) from aux3_23), (show (aux3_18 : ℝ) ≤ aux3_24 from aux3_27),
          (show (aux3_24 : ℝ) ≤ aux3_9 from aux3_30), (show (aux3_37 : ℝ) = (aux3_31 + aux3_12) from aux3_41),
          (show (aux3_106 : ℝ) = (aux3_31 + aux3_104) from aux3_108), (show (aux3_94 : ℝ) = (aux3_9 + aux3_106) from aux3_111),
          (show (aux3_83 : ℝ) = (aux3_86 + aux3_14) from aux3_112), (show (aux3_79 : ℝ) ≤ (aux3_113 + aux3_91) from
          (@Rules.weak_mul_rules false aux3_58 aux3_59).1 (show (1 : ℝ) ≤ aux3_59 from by linarith only [
          (show ((288230376151711744 * 1) : ℝ) < aux3_59 from @RealTerm.notLe aux3_59 (288230376151711744 * 1) (@revLe
          (@RealTerm.le aux3_59 (288230376151711744 * 1)) aux3_91 ((@Rules.L false 1) + (58 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 58 aux3_59 1 (aux3_92.1 aux3_33))
          (show (((@Rules.L false 1) + (58 * (@Rules.L false 2))) : ℝ) < aux3_91 from by linarith only [
          (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ))
          (@Rules.log_one_rule false)), (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux3_67),
          (show ((10557 * 1) : ℝ) < (256 * aux3_91) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux3_9) from aux3_69),
          (show (aux3_91 : ℝ) = (3 * aux3_9) from aux3_92.2.1)]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])), (show (aux3_113 : ℝ) ≤ aux3_81 from aux3_118)]))),
          (show ((131072 * aux3_61) : ℝ) < aux3_36 from @RealTerm.notLe aux3_36 (131072 * aux3_61) (@revLe
          (@RealTerm.le aux3_36 (131072 * aux3_61)) aux3_37 (aux3_119 + (17 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 17 aux3_36 aux3_61 aux3_40)
          (show ((aux3_119 + (17 * (@Rules.L false 2))) : ℝ) < aux3_37 from by linarith only [
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux3_0) from aux3_1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux3_2.1), (show (aux3_81 : ℝ) = aux3_83 from aux3_84),
          (show (aux3_86 : ℝ) = aux3_88 from aux3_90), (show (aux3_12 : ℝ) = (200 * aux3_9) from aux3_13.2.1),
          (show (aux3_62 : ℝ) = (2 * aux3_68) from aux3_64.2.1), (show (aux3_68 : ℝ) = (50 * aux3_9) from aux3_65.2.1),
          (show (aux3_88 : ℝ) = aux3_94 from aux3_103), (show (aux3_104 : ℝ) = (2 * aux3_14) from aux3_105),
          (show (aux3_14 : ℝ) = (@Rules.L false 2) from aux3_15), (show (aux3_18 : ℝ) = aux3_16 from aux3_20),
          (show (aux3_16 : ℝ) = ((6 * aux3_14) + aux3_21) from aux3_22), (show (aux3_21 : ℝ) = (6 * aux3_0) from aux3_23),
          (show (aux3_18 : ℝ) ≤ aux3_24 from aux3_27), (show (aux3_24 : ℝ) ≤ aux3_9 from aux3_30),
          (show (aux3_37 : ℝ) = (aux3_31 + aux3_12) from aux3_41), (show (aux3_106 : ℝ) = (aux3_31 + aux3_104) from aux3_108),
          (show (aux3_94 : ℝ) = (aux3_9 + aux3_106) from aux3_111), (show (aux3_83 : ℝ) = (aux3_86 + aux3_14) from aux3_112),
          (show (aux3_119 : ℝ) ≤ (aux3_113 + aux3_62) from (@Rules.weak_mul_rules false aux3_58 aux3_52).1
          (show (1 : ℝ) ≤ aux3_52 from by linarith only [(show ((18446744073709551616 * 1) : ℝ) < aux3_52
          from @RealTerm.notLe aux3_52 (18446744073709551616 * 1) (@revLe (@RealTerm.le aux3_52
          (18446744073709551616 * 1)) aux3_62 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 64 aux3_52 1 aux3_66) (show (((@Rules.L false 1) + (64 *
          (@Rules.L false 2))) : ℝ) < aux3_62 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
          from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) (@Rules.log_one_rule false)),
          (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux3_67), (show ((87975 * 1) : ℝ) < (64 * aux3_62)
          from by linarith only [(show ((87975 * 1) : ℝ) < (128 * aux3_68) from by linarith only [
          (show ((3519 * 1) : ℝ) < (256 * aux3_9) from aux3_69), (show (aux3_68 : ℝ) = (50 * aux3_9) from aux3_65.2.1)]),
          (show (aux3_62 : ℝ) = (2 * aux3_68) from aux3_64.2.1)]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])), (show (aux3_113 : ℝ) ≤ aux3_81 from aux3_118)]))),
          (show ((8 * aux3_50) : ℝ) < aux3_36 from premise3), (show (aux3_46 : ℝ) < (16384 * aux3_52)
          from @RealTerm.notLe (16384 * aux3_52) aux3_46 (@revLe (@RealTerm.le (16384 * aux3_52) aux3_46) (aux3_62 + (14 *
          (@Rules.L false 2))) aux3_120 (@Rules.compareLe false false false 14 0 aux3_52 aux3_46 aux3_66)
          (show (aux3_120 : ℝ) < (aux3_62 + (14 * (@Rules.L false 2))) from by linarith only [
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux3_0) from aux3_1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux3_2.1),
          (show (aux3_120 : ℝ) = (4 * aux3_9) from (((@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 4 rfl).2).2).1),
          (show (aux3_62 : ℝ) = (2 * aux3_68) from aux3_64.2.1), (show (aux3_68 : ℝ) = (50 * aux3_9) from aux3_65.2.1),
          (show (aux3_14 : ℝ) = (@Rules.L false 2) from aux3_15), (show (aux3_18 : ℝ) = aux3_16 from aux3_20),
          (show (aux3_16 : ℝ) = ((6 * aux3_14) + aux3_21) from aux3_22), (show (aux3_21 : ℝ) = (6 * aux3_0) from aux3_23),
          (show (aux3_18 : ℝ) ≤ aux3_24 from aux3_27), (show (aux3_24 : ℝ) ≤ aux3_9
          from aux3_30)])))]))])) (fun premise2 => @splitGuard (((↑p.m : ℝ) * (↑p.B : ℝ) ^ 200 : ℝ)) (8 *
          (@Rules.L false (((↑f.mass : ℝ) : ℝ)))) (fun premise3 => let aux3_0 : ℝ := ((↑f.mass : ℝ) : ℝ);
      let aux3_1 : ℝ := @Rules.L false aux3_0;
      let aux3_2 : ℝ := @Rules.L false aux3_1;
      let aux3_3 : ℝ := ((↑p.m : ℝ) * (↑p.B : ℝ) ^ 30 : ℝ);
      let aux3_4 : ℝ := @Rules.L false aux3_3;
      let aux3_5 : ℝ := ((↑p.m : ℝ) * (↑p.B : ℝ) ^ 200 : ℝ);
      let aux3_6 : ℝ := ((↑p.B : ℝ) ^ 200 : ℝ);
      let aux3_7 := @Rules.mul_rules false (((↑p.m : ℝ) : ℝ)) aux3_6;
      let aux3_8 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
      let aux3_9 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
      let aux3_10 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux3_11 := @Rules.Scale.nat 1000000;
      let aux3_12 := show (((0 : ℝ)) : ℝ) < aux3_10 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux3_10 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux3_10 1 false 1000000 0 aux3_11)];
      let aux3_13 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
      let aux3_14 := @chainSW ((0 : ℝ)) aux3_10 (((↑p.q : ℝ) : ℝ)) aux3_12 aux3_13;
      let aux3_15 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
      let aux3_16 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux3_14 aux3_15;
      let aux3_17 := @chainSW ((0 : ℝ)) aux3_8 (((↑p.m : ℝ) : ℝ)) (@chainSW ((0 : ℝ)) aux3_9 aux3_8 (((@Rules.npowLit false
          (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1 aux3_16) (@RealTerm.eqGe aux3_8 aux3_9 (@Rules.nat_pow p.B 500)))
          (@Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1));
      let aux3_18 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 200 rfl).2;
      let aux3_19 := aux3_7.1 aux3_17 (aux3_18.1 aux3_16);
      let aux3_20 : ℝ := (rexp ((↑p.m : ℝ) * (↑p.B : ℝ) ^ 30) : ℝ);
      let aux3_21 : ℝ := @Rules.L false aux3_20;
      let aux3_22 : ℝ := ((↑p.B : ℝ) ^ 30 : ℝ);
      let aux3_23 : ℝ := @Rules.L false aux3_22;
      let aux3_24 : ℝ := @Rules.L false (((↑p.B : ℝ) : ℝ));
      let aux3_25 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 30 rfl).2;
      let aux3_26 : ℝ := @Rules.L false aux3_6;
      let aux3_27 : ℝ := @Rules.Scale.K false 2 1;
      let aux3_28 : ℝ := @Rules.Scale.K false 5 1;
      let aux3_29 : ℝ := @Rules.Scale.K false 1000000 1;
      let aux3_30 : ℝ := @Rules.L false aux3_10;
      let aux3_31 : ℝ := @Rules.Scale.K false 15625 1;
      let aux3_32 : ℝ := @Rules.L false (((↑p.q : ℝ) : ℝ));
      let aux3_33 : ℝ := @Rules.L false (((↑p.m : ℝ) : ℝ));
      let aux3_34 := @Rules.mul_rules false (((↑p.m : ℝ) : ℝ)) aux3_22;
      let aux3_35 : ℝ := @Rules.L false aux3_5;
      show False from by linarith only [(show (aux3_2 : ℝ) ≤ aux3_4 from @Rules.compareLe false false false 0 0 aux3_1 aux3_3
          (show (((0 : ℝ)) : ℝ) < aux3_1 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_5 from aux3_19),
          (show (aux3_5 : ℝ) ≤ (8 * aux3_1) from premise3)]) (show (aux3_1 : ℝ) ≤ aux3_3 from by linarith only [
          (show (aux3_21 : ℝ) = aux3_3 from (@Rules.exp_false aux3_3).2), (show (aux3_1 : ℝ) ≤ aux3_21
          from @liftLe false aux3_0 aux3_20 hf.mass (@chainWS ((0 : ℝ)) (((Nat.cast 0 : ℝ) : ℝ)) aux3_0
          (@RealTerm.eqGe (((Nat.cast 0 : ℝ) : ℝ)) ((0 : ℝ)) (@Rules.Scale.zeroLinear (((Nat.cast 0 : ℝ) : ℝ)) 1 false 1
          (@Rules.Scale.nat 0))) ((@Asym.natLt 0 f.mass (Expr.mass_pos f)).1)))])),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 *
          (@Rules.L false 2)) from @Rules.log_two_false.1), (show (aux3_23 : ℝ) = (30 * aux3_24) from aux3_25.2.1),
          (show (aux3_26 : ℝ) = (200 * aux3_24) from aux3_18.2.1), (show (aux3_27 : ℝ) =
          (@Rules.L false 2) from @Rules.Scale.K2 false), (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux3_28) from
          (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1), (show (aux3_30 : ℝ) = aux3_29
          from @Rules.Scale.liftUnit false aux3_10 false 1000000 1 aux3_11),
          (show (aux3_29 : ℝ) = ((6 * aux3_27) + aux3_31) from @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl),
          (show (aux3_31 : ℝ) = (6 * aux3_28) from @Rules.Scale.Kpower false 15625 6 5 rfl),
          (show (aux3_30 : ℝ) ≤ aux3_32 from @liftLe false aux3_10 (((↑p.q : ℝ) : ℝ)) aux3_13 aux3_12),
          (show (aux3_32 : ℝ) ≤ aux3_24 from @liftLe false (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux3_15 aux3_14),
          (show (aux3_4 : ℝ) = (aux3_33 + aux3_23) from aux3_34.2.2.2.2.2.2.2.2.2.2.1 (aux3_34.1 aux3_17 (aux3_25.1 aux3_16))),
          (show (aux3_35 : ℝ) = (aux3_33 + aux3_26) from aux3_7.2.2.2.2.2.2.2.2.2.2.1 aux3_19),
          (show (aux3_35 : ℝ) ≤ (aux3_2 + (3 * (@Rules.L false 2))) from @Rules.compareLe false false false 0 3 aux3_5 aux3_1
          aux3_19 premise3)]) (fun premise3 => let aux3_0 : ℝ := ((↑p.m : ℝ) * (↑p.B : ℝ) ^ 200 : ℝ);
      let aux3_1 : ℝ := @Rules.L false aux3_0;
      let aux3_2 : ℝ := @Rules.L false (((↑p.B : ℝ) : ℝ));
      let aux3_3 : ℝ := ((↑p.B : ℝ) ^ 200 : ℝ);
      let aux3_4 := @Rules.mul_rules false (((↑p.m : ℝ) : ℝ)) aux3_3;
      let aux3_5 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
      let aux3_6 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
      let aux3_7 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 500 rfl).2;
      let aux3_8 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux3_9 := @Rules.Scale.nat 1000000;
      let aux3_10 := show (((0 : ℝ)) : ℝ) < aux3_8 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux3_8 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux3_8 1 false 1000000 0 aux3_9)];
      let aux3_11 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
      let aux3_12 := @chainSW ((0 : ℝ)) aux3_8 (((↑p.q : ℝ) : ℝ)) aux3_10 aux3_11;
      let aux3_13 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
      let aux3_14 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux3_12 aux3_13;
      let aux3_15 := @Rules.nat_pow p.B 500;
      let aux3_16 := @chainSW ((0 : ℝ)) aux3_6 aux3_5 (aux3_7.1 aux3_14) (@RealTerm.eqGe aux3_5 aux3_6 aux3_15);
      let aux3_17 := @Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1);
      let aux3_18 := @chainSW ((0 : ℝ)) aux3_5 (((↑p.m : ℝ) : ℝ)) aux3_16 aux3_17;
      let aux3_19 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 200 rfl).2;
      let aux3_20 := aux3_4.1 aux3_18 (aux3_19.1 aux3_14);
      let aux3_21 : ℝ := (((↑p.d : ℝ) - (↑p.m : ℝ)) * η + (↑p.m : ℝ) * (↑p.B : ℝ) ^ 200 : ℝ);
      let aux3_22 : ℝ := ((↑p.B : ℝ) + 10000 * ((↑p.B : ℝ) ^ 50) ^ 2 + (log (↑f.mass : ℝ) + ((Nat.cast (Expr.deg
          (fun x => 1) f) : ℝ) * ((↑p.B : ℝ) ^ 3 + 10000 * ((↑p.B : ℝ) ^ 50) ^ 2) + (Nat.cast
          (Expr.deg Letter.cost f) : ℝ) * η)) + (↑p.B : ℝ) ^ 4 : ℝ);
      let aux3_23 : ℝ := (((↑p.d : ℝ) - (↑p.m : ℝ)) * η : ℝ);
      let aux3_24 : ℝ := ((↑p.B : ℝ) + 10000 * ((↑p.B : ℝ) ^ 50) ^ 2 + (log (↑f.mass : ℝ) + ((Nat.cast (Expr.deg
          (fun x => 1) f) : ℝ) * ((↑p.B : ℝ) ^ 3 + 10000 * ((↑p.B : ℝ) ^ 50) ^ 2) + (Nat.cast
          (Expr.deg Letter.cost f) : ℝ) * η)) : ℝ);
      let aux3_25 : ℝ := ((↑p.B : ℝ) ^ 4 : ℝ);
      let aux3_26 : ℝ := ((↑p.B : ℝ) + 10000 * ((↑p.B : ℝ) ^ 50) ^ 2 : ℝ);
      let aux3_27 : ℝ := (log (↑f.mass : ℝ) + ((Nat.cast (Expr.deg (fun x => 1) f) : ℝ) * ((↑p.B : ℝ) ^ 3 + 10000 *
          ((↑p.B : ℝ) ^ 50) ^ 2) + (Nat.cast (Expr.deg Letter.cost f) : ℝ) * η) : ℝ);
      let aux3_28 : ℝ := (10000 * ((↑p.B : ℝ) ^ 50) ^ 2 : ℝ);
      let aux3_29 : ℝ := @Rules.L false (((↑f.mass : ℝ) : ℝ));
      let aux3_30 : ℝ := ((Nat.cast (Expr.deg (fun x => 1) f) : ℝ) * ((↑p.B : ℝ) ^ 3 + 10000 * ((↑p.B : ℝ) ^ 50) ^ 2) + (Nat.cast
          (Expr.deg Letter.cost f) : ℝ) * η : ℝ);
      let aux3_31 : ℝ := (((↑p.B : ℝ) ^ 50) ^ 2 : ℝ);
      let aux3_32 := @Rules.Scale.linear aux3_28 aux3_31 false 10000 0 (@Rules.Scale.left 10000 aux3_31 false 10000 1
          (@Rules.Scale.nat 10000));
      let aux3_33 : ℝ := ((Nat.cast (Expr.deg (fun x => 1) f) : ℝ) * ((↑p.B : ℝ) ^ 3 + 10000 * ((↑p.B : ℝ) ^ 50) ^ 2) : ℝ);
      let aux3_34 : ℝ := ((Nat.cast (Expr.deg Letter.cost f) : ℝ) * η : ℝ);
      let aux3_35 : ℝ := ((Nat.cast (Expr.deg (fun x => 1) f) : ℝ) * (↑p.B : ℝ) ^ 3 : ℝ);
      let aux3_36 : ℝ := ((Nat.cast (Expr.deg (fun x => 1) f) : ℝ) * (10000 * ((↑p.B : ℝ) ^ 50) ^ 2) : ℝ);
      let aux3_37 : ℝ := ((Nat.cast (Expr.deg (fun x => 1) f) : ℝ) : ℝ);
      let aux3_38 : ℝ := ((↑p.B : ℝ) ^ 3 : ℝ);
      let aux3_39 := @Monomial.Proof.rfl' aux3_36;
      let aux3_40 : ℝ := ((Nat.cast (Expr.deg (fun x => 1) f) : ℝ) * ((↑p.B : ℝ) ^ 50) ^ 2 : ℝ);
      let aux3_41 : ℝ := ((↑p.d : ℝ) - (↑p.m : ℝ) : ℝ);
      let aux3_42 : ℝ := @Rules.L false aux3_31;
      let aux3_43 : ℝ := ((↑p.B : ℝ) ^ 50 : ℝ);
      let aux3_44 := (@Rules.npowLit false aux3_43 2 rfl).2;
      let aux3_45 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 50 rfl).2;
      let aux3_46 := @Rules.log_two_false;
      let aux3_47 := show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
          (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux3_46.2)];
      let aux3_48 : ℝ := @Rules.L false aux3_43;
      let aux3_49 : ℝ := @Rules.L false (((↑p.q : ℝ) : ℝ));
      let aux3_50 : ℝ := @Rules.L false aux3_8;
      let aux3_51 : ℝ := @Rules.Scale.K false 1000000 1;
      let aux3_52 : ℝ := @Rules.Scale.K false 2 1;
      let aux3_53 := @Rules.Scale.K2 false;
      let aux3_54 : ℝ := @Rules.Scale.K false 15625 1;
      let aux3_55 : ℝ := @Rules.Scale.K false 5 1;
      let aux3_56 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
      let aux3_57 := @Rules.Scale.Kpower false 15625 6 5 rfl;
      let aux3_58 := @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl;
      let aux3_59 := @Rules.Scale.liftUnit false aux3_8 false 1000000 1 aux3_9;
      let aux3_60 := @liftLe false aux3_8 (((↑p.q : ℝ) : ℝ)) aux3_11 aux3_10;
      let aux3_61 := @liftLe false (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux3_13 aux3_12;
      let aux3_62 := show ((3519 * 1) : ℝ) < (256 * aux3_2) from by linarith only [
          (show ((3519 * 1) : ℝ) < (256 * aux3_49) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux3_50)
          from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux3_51) from by linarith only [
          (show ((69 * 1) : ℝ) < (100 * aux3_52) from by linarith only [(show ((69 * 1) : ℝ) < (100 *
          (@Rules.L false 2)) from aux3_46.1), (show (aux3_52 : ℝ) = (@Rules.L false 2) from aux3_53)]),
          (show ((61479 * 1) : ℝ) < (6400 * aux3_54) from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux3_55)
          from by linarith only [(show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux3_46.1),
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux3_55) from aux3_56)]),
          (show (aux3_54 : ℝ) = (6 * aux3_55) from aux3_57)]), (show (aux3_51 : ℝ) = ((6 * aux3_52) + aux3_54) from aux3_58)]),
          (show (aux3_50 : ℝ) = aux3_51 from aux3_59)]), (show (aux3_50 : ℝ) ≤ aux3_49 from aux3_60)]),
          (show (aux3_49 : ℝ) ≤ aux3_2 from aux3_61)];
      let aux3_63 : ℝ := @Rules.L false aux3_6;
      let aux3_64 : ℝ := @Rules.L false aux3_5;
      let aux3_65 := @Rules.compareEq false aux3_5 aux3_6 aux3_15;
      let aux3_66 : ℝ := @Rules.L false aux3_3;
      let aux3_67 : ℝ := @Rules.L false (((↑p.m : ℝ) : ℝ));
      let aux3_68 := @liftLe false aux3_5 (((↑p.m : ℝ) : ℝ)) aux3_17 aux3_16;
      let aux3_69 := aux3_4.2.2.2.2.2.2.2.2.2.2.1 aux3_20;
      let aux3_70 : ℝ := @Rules.L false aux3_35;
      let aux3_71 : ℝ := @Rules.L false aux3_37;
      let aux3_72 : ℝ := ((Nat.cast (2 * (4 * p.m * p.B)) : ℝ) : ℝ);
      let aux3_73 : ℝ := @Rules.L false aux3_72;
      let aux3_74 : ℕ := Expr.deg (fun x => 1) f;
      let aux3_75 : ℝ := ((Nat.cast 2 : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
      let aux3_76 : ℝ := @Rules.L false aux3_75;
      let aux3_77 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
      let aux3_78 : ℝ := @Rules.L false aux3_77;
      let aux3_79 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
      let aux3_80 : ℝ := @Rules.L false aux3_79;
      let aux3_81 : ℝ := ((↑p.B : ℝ) * ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
      let aux3_82 : ℝ := @Rules.L false aux3_81;
      let aux3_83 := show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ 1 from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux3_46.1)];
      let aux3_84 := @chainSW ((0 : ℝ)) (@Rules.L false 2) aux3_52 aux3_83 (@RealTerm.eqGe aux3_52 (@Rules.L false 2) aux3_53);
      let aux3_85 := @chainSW ((0 : ℝ)) aux3_49 aux3_2 (@chainSW ((0 : ℝ)) aux3_50 aux3_49
          (@chainSW ((0 : ℝ)) aux3_51 aux3_50 (show (((0 : ℝ)) : ℝ) < aux3_51 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < aux3_52 from aux3_84), (show (((0 : ℝ)) : ℝ) ≤ aux3_54
          from @RealTerm.weaken ((0 : ℝ)) aux3_54 (show (((0 : ℝ)) : ℝ) < aux3_54 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < aux3_55 from by linarith only [(show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from aux3_83),
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux3_55) from aux3_56)]),
          (show (aux3_54 : ℝ) = (6 * aux3_55) from aux3_57)])), (show (aux3_51 : ℝ) = ((6 * aux3_52) + aux3_54) from aux3_58)])
          (@RealTerm.eqGe aux3_50 aux3_51 aux3_59)) aux3_60) aux3_61;
      let aux3_86 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
      let aux3_87 : ℝ := @Rules.L false aux3_86;
      let aux3_88 : ℝ := @Rules.Scale.K false 4 1;
      let aux3_89 := @Rules.Scale.Kpower false 4 2 2 rfl;
      let aux3_90 := @Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4);
      let aux3_91 := (@Rules.Scale.lift false aux3_86 (((↑p.m : ℝ) : ℝ)) false 4 1 aux3_90 rfl).1 aux3_18;
      let aux3_92 := @Rules.mul_rules false (((↑p.B : ℝ) : ℝ)) aux3_86;
      let aux3_93 := show (((0 : ℝ)) : ℝ) < aux3_86 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.m : ℝ) : ℝ))
          from aux3_18), (show (aux3_86 : ℝ) = (4 * (((↑p.m : ℝ) : ℝ))) from @Rules.Scale.linear aux3_86
          (((↑p.m : ℝ) : ℝ)) false 4 0 aux3_90)];
      let aux3_94 := aux3_92.2.2.2.2.2.2.2.2.2.2.1 (aux3_92.1 aux3_14 aux3_93);
      let aux3_95 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
      let aux3_96 : ℝ := ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1) : ℝ);
      let aux3_97 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
      let aux3_98 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * 1 : ℝ);
      let aux3_99 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
      let aux3_100 := @Monomial.Proof.single aux3_95;
      let aux3_101 := @Rules.nat_mul 4 p.m;
      let aux3_102 := @Rules.compareEq false aux3_79 aux3_81 (@Monomial.Proof.dist
          (((↑p.B : ℝ) : ℝ)) aux3_95 aux3_86 aux3_79 aux3_81 (@Monomial.Proof.join (((↑p.B : ℝ) * (Nat.cast
          (4 * p.m) : ℝ) : ℝ)) aux3_79 aux3_96 (@Monomial.Proof.merge (((↑p.B : ℝ) : ℝ)) aux3_95 aux3_97 aux3_98 aux3_96 aux3_99
          aux3_100 (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 aux3_98 aux3_98 (@Monomial.Proof.left aux3_98)))
          (@Monomial.Proof.merge aux3_95 (((↑p.B : ℝ) : ℝ)) aux3_98 aux3_97 aux3_96 aux3_100 aux3_99
          (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux3_98 1 aux3_98 (@Monomial.Proof.right aux3_98))))
          (@Monomial.Proof.rfl' aux3_81) aux3_101);
      let aux3_103 := @Rules.nat_mul (4 * p.m) p.B;
      let aux3_104 := @Rules.compareEq false aux3_77 aux3_79 aux3_103;
      let aux3_105 := (@Rules.Scale.lift false aux3_75 aux3_77 false 2 1 (@Rules.Scale.left
          (((Nat.cast 2 : ℝ) : ℝ)) aux3_77 false 2 1 (@Rules.Scale.nat 2)) rfl).1
          (@chainSW ((0 : ℝ)) aux3_79 aux3_77 ((@Rules.mul_rules false aux3_95 (((↑p.B : ℝ) : ℝ))).1
          (@chainSW ((0 : ℝ)) aux3_86 aux3_95 aux3_93 (@RealTerm.eqGe aux3_95 aux3_86 aux3_101)) aux3_14)
          (@RealTerm.eqGe aux3_77 aux3_79 aux3_103));
      let aux3_106 := @Rules.compareEq false aux3_72 aux3_75 (@Rules.nat_mul 2 (4 * p.m * p.B));
      let aux3_107 := @Rules.weak_le false aux3_37 aux3_72 (@Asym.natLe aux3_74 (2 * (4 * p.m * p.B)) hf.deg)
          ((@Rules.nat_rules aux3_74).1) (@RealTerm.weaken ((0 : ℝ)) aux3_73 (@chainSW ((0 : ℝ)) aux3_76 aux3_73
          (show (((0 : ℝ)) : ℝ) < aux3_76 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_78
          from @chainSW ((0 : ℝ)) aux3_80 aux3_78 (@chainSW ((0 : ℝ)) aux3_82 aux3_80
          (show (((0 : ℝ)) : ℝ) < aux3_82 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_2 from aux3_85),
          (show (((0 : ℝ)) : ℝ) ≤ aux3_87 from @RealTerm.weaken ((0 : ℝ)) aux3_87
          (show (((0 : ℝ)) : ℝ) < aux3_87 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_67
          from @chainSW ((0 : ℝ)) aux3_64 aux3_67 (@chainSW ((0 : ℝ)) aux3_63 aux3_64
          (show (((0 : ℝ)) : ℝ) < aux3_63 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_2 from aux3_85),
          (show (aux3_63 : ℝ) = (500 * aux3_2) from aux3_7.2.1)]) (@RealTerm.eqGe aux3_64 aux3_63 aux3_65)) aux3_68),
          (show (((0 : ℝ)) : ℝ) ≤ aux3_88 from @RealTerm.weaken ((0 : ℝ)) aux3_88
          (show (((0 : ℝ)) : ℝ) < aux3_88 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_52 from aux3_84),
          (show (aux3_88 : ℝ) = (2 * aux3_52) from aux3_89)])), (show (aux3_87 : ℝ) = (aux3_67 + aux3_88) from aux3_91)])),
          (show (aux3_82 : ℝ) = (aux3_2 + aux3_87) from aux3_94)]) (@RealTerm.eqGe aux3_80 aux3_82 aux3_102))
          (@RealTerm.eqGe aux3_78 aux3_80 aux3_104)), (show (((0 : ℝ)) : ℝ) ≤ aux3_52
          from @RealTerm.weaken ((0 : ℝ)) aux3_52 aux3_84), (show (aux3_76 : ℝ) = (aux3_78 + aux3_52) from aux3_105)])
          (@RealTerm.eqGe aux3_73 aux3_76 aux3_106)));
      let aux3_108 : ℝ := @Rules.L false aux3_38;
      let aux3_109 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 3 rfl).2;
      let aux3_110 : ℝ := @Rules.L false aux3_40;
      let aux3_111 : ℝ := @Rules.L false aux3_25;
      show False from by linarith only [(show (aux3_1 : ℝ) ≤ (aux3_2 + (3 *
          (@Rules.L false 2))) from @Rules.compareLe false false false 0 3 aux3_0 (((↑p.B : ℝ) : ℝ)) aux3_20
          (show (aux3_0 : ℝ) ≤ (8 * (((↑p.B : ℝ) : ℝ))) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux3_21 : ℝ) < aux3_22 from @Asym.realNLe aux3_22 aux3_21 premise1),
          (show (aux3_21 : ℝ) = (aux3_23 + aux3_0) from @Rules.add_rule aux3_23 aux3_0),
          (show (aux3_22 : ℝ) = (aux3_24 + aux3_25) from @Rules.add_rule aux3_24 aux3_25),
          (show (aux3_24 : ℝ) = (aux3_26 + aux3_27) from @Rules.add_rule aux3_26 aux3_27),
          (show (aux3_26 : ℝ) = ((((↑p.B : ℝ) : ℝ)) + aux3_28) from @Rules.add_rule (((↑p.B : ℝ) : ℝ)) aux3_28),
          (show (aux3_27 : ℝ) = (aux3_29 + aux3_30) from @Rules.add_rule ((log (↑f.mass : ℝ) : ℝ)) aux3_30),
          (show (aux3_28 : ℝ) = (10000 * aux3_31) from aux3_32), (show (aux3_30 : ℝ) = (aux3_33 + aux3_34)
          from @Rules.add_rule aux3_33 aux3_34), (show (aux3_33 : ℝ) = (aux3_35 + aux3_36)
          from @Monomial.Proof.dist aux3_37 (((↑p.B : ℝ) ^ 3 + 10000 * ((↑p.B : ℝ) ^ 50) ^ 2 : ℝ)) (aux3_38 + aux3_28) aux3_33
          (aux3_35 + aux3_36) (@Monomial.Proof.rfl' aux3_33) (@Monomial.Proof.add aux3_37 aux3_38 aux3_28 aux3_35 aux3_36
          (@Monomial.Proof.rfl' aux3_35) aux3_39) (@Rules.add_rule aux3_38 aux3_28)),
          (show (aux3_36 : ℝ) = (10000 * aux3_40) from @Monomial.Proof.dist aux3_37 aux3_28 (10000 * aux3_31) aux3_36
          (10000 * aux3_40) aux3_39 (@Monomial.Proof.scale aux3_37 10000 aux3_31 aux3_40 (@Monomial.Proof.rfl' aux3_40)) aux3_32),
          (show (((0 : ℝ)) : ℝ) ≤ aux3_23 from (((((@Rules.mul_rules false aux3_41 η).2).2).2).2).1
          (@chainWW ((0 : ℝ)) (((Nat.cast (Expr.deg Letter.cost f) : ℝ) : ℝ)) aux3_41 ((@Rules.nat_rules
          (Expr.deg Letter.cost f)).1) hc) hη), (show ((18446744073709551616 * 1) : ℝ) < aux3_31
          from @RealTerm.notLe aux3_31 (18446744073709551616 * 1) (@revLe (@RealTerm.le aux3_31
          (18446744073709551616 * 1)) aux3_42 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 64 aux3_31 1 (aux3_44.1 (aux3_45.1 aux3_14)))
          (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux3_42 from by linarith only [
          (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ))
          (@Rules.log_one_rule false)), (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux3_47),
          (show ((87975 * 1) : ℝ) < (64 * aux3_42) from by linarith only [(show ((87975 * 1) : ℝ) < (128 * aux3_48)
          from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux3_2) from aux3_62),
          (show (aux3_48 : ℝ) = (50 * aux3_2) from aux3_45.2.1)]), (show (aux3_42 : ℝ) = (2 * aux3_48) from aux3_44.2.1)]),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show ((131072 * aux3_31) : ℝ) < aux3_0
          from @RealTerm.notLe aux3_0 (131072 * aux3_31) (@revLe (@RealTerm.le aux3_0 (131072 * aux3_31)) aux3_1 (aux3_42 + (17 *
          (@Rules.L false 2))) (@Rules.compareLe false false false 0 17 aux3_0 aux3_31 aux3_20)
          (show ((aux3_42 + (17 * (@Rules.L false 2))) : ℝ) < aux3_1 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux3_46.1),
          (show (aux3_64 : ℝ) = aux3_63 from aux3_65), (show (aux3_63 : ℝ) = (500 * aux3_2) from aux3_7.2.1),
          (show (aux3_66 : ℝ) = (200 * aux3_2) from aux3_19.2.1), (show (aux3_42 : ℝ) = (2 * aux3_48) from aux3_44.2.1),
          (show (aux3_48 : ℝ) = (50 * aux3_2) from aux3_45.2.1), (show (aux3_52 : ℝ) = (@Rules.L false 2) from aux3_53),
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux3_55) from aux3_56), (show (aux3_50 : ℝ) = aux3_51 from aux3_59),
          (show (aux3_51 : ℝ) = ((6 * aux3_52) + aux3_54) from aux3_58), (show (aux3_54 : ℝ) = (6 * aux3_55) from aux3_57),
          (show (aux3_50 : ℝ) ≤ aux3_49 from aux3_60), (show (aux3_49 : ℝ) ≤ aux3_2 from aux3_61),
          (show (aux3_64 : ℝ) ≤ aux3_67 from aux3_68), (show (aux3_1 : ℝ) = (aux3_67 + aux3_66) from aux3_69)]))),
          (show ((8 * aux3_34) : ℝ) < aux3_0 from premise2), (show ((8 * aux3_35) : ℝ) < aux3_0
          from @RealTerm.notLe aux3_0 (8 * aux3_35) (@revLe (@RealTerm.le aux3_0 (8 * aux3_35)) aux3_1 (aux3_70 + (3 *
          (@Rules.L false 2))) (@Rules.compareLe false false false 0 3 aux3_0 aux3_35 aux3_20)
          (show ((aux3_70 + (3 * (@Rules.L false 2))) : ℝ) < aux3_1 from by linarith only [
          (show (aux3_71 : ℝ) ≤ aux3_73 from aux3_107), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux3_46.1), (show (aux3_73 : ℝ) = aux3_76 from aux3_106),
          (show (aux3_78 : ℝ) = aux3_80 from aux3_104), (show (aux3_66 : ℝ) = (200 * aux3_2) from aux3_19.2.1),
          (show (aux3_108 : ℝ) = (3 * aux3_2) from aux3_109.2.1), (show (aux3_80 : ℝ) = aux3_82 from aux3_102),
          (show (aux3_88 : ℝ) = (2 * aux3_52) from aux3_89), (show (aux3_52 : ℝ) = (@Rules.L false 2) from aux3_53),
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux3_55) from aux3_56), (show (aux3_50 : ℝ) = aux3_51 from aux3_59),
          (show (aux3_51 : ℝ) = ((6 * aux3_52) + aux3_54) from aux3_58), (show (aux3_54 : ℝ) = (6 * aux3_55) from aux3_57),
          (show (aux3_50 : ℝ) ≤ aux3_49 from aux3_60), (show (aux3_49 : ℝ) ≤ aux3_2 from aux3_61),
          (show (aux3_1 : ℝ) = (aux3_67 + aux3_66) from aux3_69), (show (aux3_87 : ℝ) = (aux3_67 + aux3_88) from aux3_91),
          (show (aux3_82 : ℝ) = (aux3_2 + aux3_87) from aux3_94), (show (aux3_76 : ℝ) = (aux3_78 + aux3_52) from aux3_105),
          (show (aux3_70 : ℝ) ≤ (aux3_71 + aux3_108) from (@Rules.weak_mul_rules false aux3_37 aux3_38).1
          (show (1 : ℝ) ≤ aux3_38 from by linarith only [(show ((288230376151711744 * 1) : ℝ) < aux3_38
          from @RealTerm.notLe aux3_38 (288230376151711744 * 1) (@revLe (@RealTerm.le aux3_38 (288230376151711744 * 1)) aux3_108
          ((@Rules.L false 1) + (58 * (@Rules.L false 2))) (@Rules.compareLe false false false 0 58 aux3_38 1
          (aux3_109.1 aux3_14)) (show (((@Rules.L false 1) + (58 * (@Rules.L false 2))) : ℝ) < aux3_108 from by linarith only [
          (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ))
          (@Rules.log_one_rule false)), (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux3_47),
          (show ((10557 * 1) : ℝ) < (256 * aux3_108) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux3_2) from aux3_62),
          (show (aux3_108 : ℝ) = (3 * aux3_2) from aux3_109.2.1)]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))]))), (show ((131072 * aux3_40) : ℝ) < aux3_0
          from @RealTerm.notLe aux3_0 (131072 * aux3_40) (@revLe (@RealTerm.le aux3_0 (131072 * aux3_40)) aux3_1 (aux3_110 + (17 *
          (@Rules.L false 2))) (@Rules.compareLe false false false 0 17 aux3_0 aux3_40 aux3_20)
          (show ((aux3_110 + (17 * (@Rules.L false 2))) : ℝ) < aux3_1 from by linarith only [
          (show (aux3_71 : ℝ) ≤ aux3_73 from aux3_107), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux3_46.1), (show (aux3_73 : ℝ) = aux3_76 from aux3_106),
          (show (aux3_78 : ℝ) = aux3_80 from aux3_104), (show (aux3_66 : ℝ) = (200 * aux3_2) from aux3_19.2.1),
          (show (aux3_42 : ℝ) = (2 * aux3_48) from aux3_44.2.1), (show (aux3_48 : ℝ) = (50 * aux3_2) from aux3_45.2.1),
          (show (aux3_80 : ℝ) = aux3_82 from aux3_102), (show (aux3_88 : ℝ) = (2 * aux3_52) from aux3_89),
          (show (aux3_52 : ℝ) = (@Rules.L false 2) from aux3_53), (show ((594 *
          (@Rules.L false 2)) : ℝ) ≤ (256 * aux3_55) from aux3_56), (show (aux3_50 : ℝ) = aux3_51 from aux3_59),
          (show (aux3_51 : ℝ) = ((6 * aux3_52) + aux3_54) from aux3_58), (show (aux3_54 : ℝ) = (6 * aux3_55) from aux3_57),
          (show (aux3_50 : ℝ) ≤ aux3_49 from aux3_60), (show (aux3_49 : ℝ) ≤ aux3_2 from aux3_61),
          (show (aux3_1 : ℝ) = (aux3_67 + aux3_66) from aux3_69), (show (aux3_87 : ℝ) = (aux3_67 + aux3_88) from aux3_91),
          (show (aux3_82 : ℝ) = (aux3_2 + aux3_87) from aux3_94), (show (aux3_76 : ℝ) = (aux3_78 + aux3_52) from aux3_105),
          (show (aux3_110 : ℝ) ≤ (aux3_71 + aux3_42) from (@Rules.weak_mul_rules false aux3_37 aux3_31).1
          (show (1 : ℝ) ≤ aux3_31 from by linarith only [(show ((18446744073709551616 * 1) : ℝ) < aux3_31
          from @RealTerm.notLe aux3_31 (18446744073709551616 * 1) (@revLe (@RealTerm.le aux3_31
          (18446744073709551616 * 1)) aux3_42 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 64 aux3_31 1 (aux3_44.1 (aux3_45.1 aux3_14)))
          (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux3_42 from by linarith only [
          (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ))
          (@Rules.log_one_rule false)), (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux3_47),
          (show ((87975 * 1) : ℝ) < (64 * aux3_42) from by linarith only [(show ((87975 * 1) : ℝ) < (128 * aux3_48)
          from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux3_2) from aux3_62),
          (show (aux3_48 : ℝ) = (50 * aux3_2) from aux3_45.2.1)]), (show (aux3_42 : ℝ) = (2 * aux3_48) from aux3_44.2.1)]),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))]))),
          (show ((8 * aux3_29) : ℝ) < aux3_0 from premise3), (show ((8 * aux3_25) : ℝ) < aux3_0
          from @RealTerm.notLe aux3_0 (8 * aux3_25) (@revLe (@RealTerm.le aux3_0 (8 * aux3_25)) aux3_1 (aux3_111 + (3 *
          (@Rules.L false 2))) (@Rules.compareLe false false false 0 3 aux3_0 aux3_25 aux3_20)
          (show ((aux3_111 + (3 * (@Rules.L false 2))) : ℝ) < aux3_1 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux3_46.1),
          (show (aux3_64 : ℝ) = aux3_63 from aux3_65), (show (aux3_63 : ℝ) = (500 * aux3_2) from aux3_7.2.1),
          (show (aux3_111 : ℝ) = (4 * aux3_2) from (((@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 4 rfl).2).2).1),
          (show (aux3_66 : ℝ) = (200 * aux3_2) from aux3_19.2.1), (show (aux3_52 : ℝ) = (@Rules.L false 2) from aux3_53),
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux3_55) from aux3_56), (show (aux3_50 : ℝ) = aux3_51 from aux3_59),
          (show (aux3_51 : ℝ) = ((6 * aux3_52) + aux3_54) from aux3_58), (show (aux3_54 : ℝ) = (6 * aux3_55) from aux3_57),
          (show (aux3_50 : ℝ) ≤ aux3_49 from aux3_60), (show (aux3_49 : ℝ) ≤ aux3_2 from aux3_61),
          (show (aux3_64 : ℝ) ≤ aux3_67 from aux3_68), (show (aux3_1 : ℝ) = (aux3_67 + aux3_66) from aux3_69)])))])),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux3_46.1),
          (show (aux3_64 : ℝ) = aux3_63 from aux3_65), (show (aux3_63 : ℝ) = (500 * aux3_2) from aux3_7.2.1),
          (show (aux3_66 : ℝ) = (200 * aux3_2) from aux3_19.2.1), (show (aux3_52 : ℝ) = (@Rules.L false 2) from aux3_53),
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux3_55) from aux3_56), (show (aux3_50 : ℝ) = aux3_51 from aux3_59),
          (show (aux3_51 : ℝ) = ((6 * aux3_52) + aux3_54) from aux3_58), (show (aux3_54 : ℝ) = (6 * aux3_55) from aux3_57),
          (show (aux3_50 : ℝ) ≤ aux3_49 from aux3_60), (show (aux3_49 : ℝ) ≤ aux3_2 from aux3_61),
          (show (aux3_64 : ℝ) ≤ aux3_67 from aux3_68), (show (aux3_1 : ℝ) = (aux3_67 + aux3_66) from aux3_69)]))))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization
end
end

end
